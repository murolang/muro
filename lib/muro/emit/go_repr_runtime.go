package repr

import (
	"encoding/json"
	"errors"
	"fmt"
	"math/big"
	"reflect"
	"sort"
	"strconv"
	"strings"
	"unicode/utf8"
)

// ReprAtom is an atom on the wire. The atoms true, false, and nil are the
// Go values true, false, and nil. ReprAtom("true"), ReprAtom("false"), and
// ReprAtom("nil") read as those values.
type ReprAtom string

// ReprTuple is a tuple on the wire. A slice that is not a ReprTuple is a list.
type ReprTuple []any

// ReprKey is the path step of a map_of key that did not decode.
type ReprKey struct {
	Key any
}

// ErrRepr is the sentinel for a refused decode or encode.
var ErrRepr = errors.New("muro: repr")

// ReprError is a refused decode or encode. Unwrap returns ErrRepr.
// Path is the position from the root: map keys as written, zero-based
// list and tuple indices, and ReprKey for a map_of key. Reason and Args
// are the reason the repr manual names, such as not_boolean and the value.
type ReprError struct {
	Fun    string
	Path   []any
	Reason string
	Args   []any
}

// Error describes the refusal.
func (e *ReprError) Error() string {
	if e == nil {
		return "muro: repr"
	}
	var b strings.Builder
	b.WriteString("muro: repr ")
	b.WriteString(e.Fun)
	b.WriteString(" at ")
	b.WriteString(muroReprShow(e.Path))
	b.WriteString(": ")
	b.WriteString(e.Reason)
	for _, arg := range e.Args {
		b.WriteString(" ")
		b.WriteString(muroReprShow(arg))
	}
	return b.String()
}

// Unwrap returns ErrRepr.
func (e *ReprError) Unwrap() error {
	if e == nil {
		return nil
	}
	return ErrRepr
}

// ReprTable is an interned-name table. Indices are dense from 0. A table
// is not changed after it is built: decode returns a new table when it
// interns a name. A nil table is the empty table.
type ReprTable struct {
	byName  map[string]int
	byIndex []string
}

// NewReprTable builds a table whose index is the position of each name.
// A repeated name is an error.
func NewReprTable(names ...string) (*ReprTable, error) {
	t := &ReprTable{byName: make(map[string]int, len(names)), byIndex: make([]string, 0, len(names))}
	for i, name := range names {
		if _, ok := t.byName[name]; ok {
			return nil, &ReprError{Fun: "NewReprTable", Path: []any{}, Reason: "duplicate_name", Args: []any{name}}
		}
		t.byName[name] = i
		t.byIndex = append(t.byIndex, name)
	}
	return t, nil
}

// Names returns the names in index order.
func (t *ReprTable) Names() []string {
	if t == nil {
		return []string{}
	}
	out := make([]string, len(t.byIndex))
	copy(out, t.byIndex)
	return out
}

// Len returns the number of names.
func (t *ReprTable) Len() int {
	if t == nil {
		return 0
	}
	return len(t.byIndex)
}

// Index returns the index of a name.
func (t *ReprTable) Index(name string) (int, bool) {
	if t == nil {
		return 0, false
	}
	i, ok := t.byName[name]
	return i, ok
}

// Name returns the name at an index.
func (t *ReprTable) Name(i int) (string, bool) {
	if t == nil || i < 0 || i >= len(t.byIndex) {
		return "", false
	}
	return t.byIndex[i], true
}

// muroReprNatMax bounds the names one table may hold.
const muroReprNatMax = 1000000

// muroReprNames is the table one decode threads. It copies the starting
// table before the first new name.
type muroReprNames struct {
	base    *ReprTable
	own     *ReprTable
	baseLen int
}

func muroReprBegin(t *ReprTable) *muroReprNames {
	n := 0
	if t != nil {
		n = len(t.byIndex)
	}
	return &muroReprNames{base: t, baseLen: n}
}

func (s *muroReprNames) cur() *ReprTable {
	if s.own != nil {
		return s.own
	}
	return s.base
}

func (s *muroReprNames) size() int {
	return s.cur().Len()
}

func (s *muroReprNames) add(name string) int {
	if s.own == nil {
		base := s.base
		own := &ReprTable{byName: make(map[string]int, base.Len()+1), byIndex: make([]string, 0, base.Len()+1)}
		if base != nil {
			for k, v := range base.byName {
				own.byName[k] = v
			}
			own.byIndex = append(own.byIndex, base.byIndex...)
		}
		s.own = own
	}
	i := len(s.own.byIndex)
	s.own.byName[name] = i
	s.own.byIndex = append(s.own.byIndex, name)
	return i
}

// cut drops the names interned after the first n.
func (s *muroReprNames) cut(n int) {
	if s.own == nil {
		return
	}
	for i := n; i < len(s.own.byIndex); i++ {
		delete(s.own.byName, s.own.byIndex[i])
	}
	if n < len(s.own.byIndex) {
		s.own.byIndex = s.own.byIndex[:n]
	}
	if len(s.own.byIndex) == s.baseLen {
		s.own = nil
	}
}

func (s *muroReprNames) done() *ReprTable {
	return s.cur()
}

func muroReprAt(path []any, step any) []any {
	out := make([]any, len(path)+1)
	copy(out, path)
	out[len(path)] = step
	return out
}

func muroReprFail(path []any, reason string, args ...any) *ReprError {
	p := make([]any, len(path))
	copy(p, path)
	if args == nil {
		args = []any{}
	}
	return &ReprError{Path: p, Reason: reason, Args: args}
}

func muroReprBad() *ReprError {
	return &ReprError{Path: []any{}, Reason: "bad_value", Args: []any{}}
}

func muroReprNorm(v any) any {
	if a, ok := v.(ReprAtom); ok {
		switch a {
		case "true":
			return true
		case "false":
			return false
		case "nil":
			return nil
		}
	}
	return v
}

func muroReprIsNil(v any) bool {
	return muroReprNorm(v) == nil
}

// muroReprAtomName is the name of an atom, including true, false, and nil.
func muroReprAtomName(v any) (string, bool) {
	switch x := muroReprNorm(v).(type) {
	case nil:
		return "nil", true
	case bool:
		if x {
			return "true", true
		}
		return "false", true
	case ReprAtom:
		return string(x), true
	}
	return "", false
}

// muroReprInt is the integer a wire value holds. A float is not an integer.
func muroReprInt(v any) (*big.Int, bool) {
	switch x := muroReprNorm(v).(type) {
	case int:
		return big.NewInt(int64(x)), true
	case int8:
		return big.NewInt(int64(x)), true
	case int16:
		return big.NewInt(int64(x)), true
	case int32:
		return big.NewInt(int64(x)), true
	case int64:
		return big.NewInt(x), true
	case uint:
		return new(big.Int).SetUint64(uint64(x)), true
	case uint8:
		return new(big.Int).SetUint64(uint64(x)), true
	case uint16:
		return new(big.Int).SetUint64(uint64(x)), true
	case uint32:
		return new(big.Int).SetUint64(uint64(x)), true
	case uint64:
		return new(big.Int).SetUint64(x), true
	case *big.Int:
		if x == nil {
			return nil, false
		}
		return new(big.Int).Set(x), true
	case json.Number:
		return new(big.Int).SetString(string(x), 10)
	}
	return nil, false
}

// muroReprNum is a number for ordering: its value and whether it is a float.
func muroReprNum(v any) (*big.Rat, bool, bool) {
	if n, ok := muroReprInt(v); ok {
		return new(big.Rat).SetInt(n), false, true
	}
	switch x := muroReprNorm(v).(type) {
	case float32:
		r := new(big.Rat).SetFloat64(float64(x))
		return r, true, r != nil
	case float64:
		r := new(big.Rat).SetFloat64(x)
		return r, true, r != nil
	case json.Number:
		r, ok := new(big.Rat).SetString(string(x))
		return r, true, ok
	}
	return nil, false, false
}

func muroReprIsFloat(v any) bool {
	_, f, ok := muroReprNum(v)
	return ok && f
}

func muroReprIsInt(v any) bool {
	_, ok := muroReprInt(v)
	return ok
}

func muroReprIsBool(v any) bool {
	_, ok := muroReprNorm(v).(bool)
	return ok
}

func muroReprTuple(v any) (ReprTuple, bool) {
	t, ok := muroReprNorm(v).(ReprTuple)
	return t, ok
}

func muroReprTupleIs(v any, n int) bool {
	t, ok := muroReprTuple(v)
	return ok && len(t) == n
}

func muroReprTupleAt(v any, i int) any {
	t, ok := muroReprTuple(v)
	if !ok || i < 0 || i >= len(t) {
		return nil
	}
	return t[i]
}

// muroReprList is the elements of a list. A ReprTuple and a []byte are not lists.
func muroReprList(v any) ([]any, bool) {
	switch x := muroReprNorm(v).(type) {
	case nil, ReprTuple, []byte, string:
		return nil, false
	case []any:
		return x, true
	}
	rv := reflect.ValueOf(v)
	if rv.Kind() != reflect.Slice && rv.Kind() != reflect.Array {
		return nil, false
	}
	out := make([]any, rv.Len())
	for i := range out {
		out[i] = rv.Index(i).Interface()
	}
	return out, true
}

func muroReprIsList(v any) bool {
	_, ok := muroReprList(v)
	return ok
}

// muroReprKV is one map entry. The key is normalized.
type muroReprKV struct {
	k any
	v any
}

// muroReprEntries is the entries of a map, in term order of the keys.
// Two keys that are the same term make the value not a map.
func muroReprEntries(v any) ([]muroReprKV, bool) {
	var out []muroReprKV
	switch m := v.(type) {
	case nil:
		return nil, false
	case map[string]any:
		out = make([]muroReprKV, 0, len(m))
		for k, x := range m {
			out = append(out, muroReprKV{k: k, v: x})
		}
	case map[any]any:
		out = make([]muroReprKV, 0, len(m))
		for k, x := range m {
			out = append(out, muroReprKV{k: muroReprNorm(k), v: x})
		}
	default:
		rv := reflect.ValueOf(v)
		if rv.Kind() != reflect.Map {
			return nil, false
		}
		out = make([]muroReprKV, 0, rv.Len())
		it := rv.MapRange()
		for it.Next() {
			out = append(out, muroReprKV{k: muroReprNorm(it.Key().Interface()), v: it.Value().Interface()})
		}
	}
	sort.Slice(out, func(i, j int) bool { return muroReprOrder(out[i].k, out[j].k, true) < 0 })
	for i := 1; i < len(out); i++ {
		if muroReprOrder(out[i-1].k, out[i].k, true) == 0 {
			return nil, false
		}
	}
	return out, true
}

func muroReprIsMap(v any) bool {
	_, ok := muroReprEntries(v)
	return ok
}

func muroReprLookup(es []muroReprKV, key any) (any, bool) {
	for _, kv := range es {
		if muroReprSame(kv.k, key) {
			return kv.v, true
		}
	}
	return nil, false
}

func muroReprMapTag(v any, key any, lit any) bool {
	es, ok := muroReprEntries(v)
	if !ok {
		return false
	}
	got, ok := muroReprLookup(es, key)
	return ok && muroReprSame(got, lit)
}

func muroReprRank(v any) int {
	switch v.(type) {
	case nil, bool, ReprAtom:
		return 1
	case string:
		return 5
	case ReprTuple:
		return 2
	}
	if _, _, ok := muroReprNum(v); ok {
		return 0
	}
	if _, ok := muroReprList(v); ok {
		return 4
	}
	if _, ok := muroReprEntries(v); ok {
		return 3
	}
	return 6
}

func muroReprSign(c int) int {
	if c < 0 {
		return -1
	}
	if c > 0 {
		return 1
	}
	return 0
}

// muroReprPtr is the identity of a map, a slice, or a pointer, for cycle checks.
func muroReprPtr(v any) (uintptr, bool) {
	if v == nil {
		return 0, false
	}
	rv := reflect.ValueOf(v)
	switch rv.Kind() {
	case reflect.Map, reflect.Slice, reflect.Ptr:
		if rv.IsNil() {
			return 0, false
		}
		return rv.Pointer(), true
	default:
		return 0, false
	}
}

// muroReprOrder is the term order. With exact, an integer sorts before the
// float that is equal to it, as map keys do.
func muroReprOrder(a, b any, exact bool) int {
	return muroReprOrderSeen(a, b, exact, map[uintptr]bool{})
}

func muroReprOrderSeen(a, b any, exact bool, seen map[uintptr]bool) int {
	a, b = muroReprNorm(a), muroReprNorm(b)
	pa, oka := muroReprPtr(a)
	pb, okb := muroReprPtr(b)
	if (oka && seen[pa]) || (okb && seen[pb]) {
		switch {
		case oka && okb && pa == pb:
			return 0
		case oka && seen[pa] && !(okb && seen[pb]):
			return -1
		case okb && seen[pb] && !(oka && seen[pa]):
			return 1
		default:
			return 0
		}
	}
	if oka {
		seen[pa] = true
		defer delete(seen, pa)
	}
	if okb && pb != pa {
		seen[pb] = true
		defer delete(seen, pb)
	}
	ra, rb := muroReprRank(a), muroReprRank(b)
	if ra != rb {
		return muroReprSign(ra - rb)
	}
	switch ra {
	case 0:
		x, xf, _ := muroReprNum(a)
		y, yf, _ := muroReprNum(b)
		if c := x.Cmp(y); c != 0 || !exact || xf == yf {
			return c
		}
		if xf {
			return 1
		}
		return -1
	case 1:
		x, _ := muroReprAtomName(a)
		y, _ := muroReprAtomName(b)
		return strings.Compare(x, y)
	case 2:
		x, _ := muroReprTuple(a)
		y, _ := muroReprTuple(b)
		if len(x) != len(y) {
			return muroReprSign(len(x) - len(y))
		}
		return muroReprOrderSeq(x, y, exact, seen)
	case 3:
		x, _ := muroReprEntries(a)
		y, _ := muroReprEntries(b)
		if len(x) != len(y) {
			return muroReprSign(len(x) - len(y))
		}
		for i := range x {
			if c := muroReprOrderSeen(x[i].k, y[i].k, true, seen); c != 0 {
				return c
			}
		}
		for i := range x {
			if c := muroReprOrderSeen(x[i].v, y[i].v, exact, seen); c != 0 {
				return c
			}
		}
		return 0
	case 4:
		x, _ := muroReprList(a)
		y, _ := muroReprList(b)
		n := len(x)
		if len(y) < n {
			n = len(y)
		}
		if c := muroReprOrderSeq(x[:n], y[:n], exact, seen); c != 0 {
			return c
		}
		return muroReprSign(len(x) - len(y))
	case 5:
		return strings.Compare(a.(string), b.(string))
	}
	return strings.Compare(fmt.Sprintf("%T", a), fmt.Sprintf("%T", b))
}

func muroReprOrderSeq(x, y []any, exact bool, seen map[uintptr]bool) int {
	for i := range x {
		if c := muroReprOrderSeen(x[i], y[i], exact, seen); c != 0 {
			return c
		}
	}
	return 0
}

// muroReprSame is term equality: an integer is not the float equal to it.
func muroReprSame(a, b any) bool {
	if x, ok := a.(ReprKey); ok {
		y, ok := b.(ReprKey)
		return ok && muroReprSame(x.Key, y.Key)
	}
	if _, ok := b.(ReprKey); ok {
		return false
	}
	return muroReprOrder(a, b, true) == 0
}

func muroReprSamePath(a, b []any) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if !muroReprSame(a[i], b[i]) {
			return false
		}
	}
	return true
}

func muroReprLitEq(v any, lit any) bool {
	return muroReprSame(v, lit)
}

// muroReprWireSort sorts map entries by key in term order, an integer
// before an equal float.
func muroReprWireSort(es []muroReprKV) {
	sort.SliceStable(es, func(i, j int) bool {
		if c := muroReprOrder(es[i].k, es[j].k, false); c != 0 {
			return c < 0
		}
		return !muroReprIsFloat(es[i].k) && muroReprIsFloat(es[j].k)
	})
}

func muroReprWireOrder(a, b any) (any, any) {
	c := muroReprOrder(a, b, false)
	if c < 0 || (c == 0 && (!muroReprIsFloat(a) || muroReprIsFloat(b))) {
		return a, b
	}
	return b, a
}

func muroReprFallback(e *ReprError, path []any) bool {
	return e.Reason != "ambiguous_key" && muroReprSamePath(e.Path, path)
}

func muroReprDecNat(value any, path []any) (*big.Int, *ReprError) {
	value = muroReprNorm(value)
	n, ok := muroReprInt(value)
	if !ok {
		return nil, muroReprFail(path, "not_integer", value)
	}
	if n.Sign() < 0 {
		return nil, muroReprFail(path, "negative_integer", value)
	}
	return n, nil
}

func muroReprEncNat(n *big.Int) (any, *ReprError) {
	if n == nil || n.Sign() < 0 {
		return nil, muroReprBad()
	}
	if n.IsInt64() {
		return n.Int64(), nil
	}
	return new(big.Int).Set(n), nil
}

func muroReprDecBool(value any, path []any) (bool, *ReprError) {
	value = muroReprNorm(value)
	b, ok := value.(bool)
	if !ok {
		return false, muroReprFail(path, "not_boolean", value)
	}
	return b, nil
}

func muroReprTag(es []muroReprKV, path []any, key any, lit any) *ReprError {
	got, ok := muroReprLookup(es, key)
	if !ok {
		return muroReprFail(path, "missing_key", key)
	}
	if !muroReprSame(got, lit) {
		return muroReprFail(muroReprAt(path, key), "expected", lit, muroReprNorm(got))
	}
	return nil
}

func muroReprNoExtra(es []muroReprKV, path []any, keys []any) *ReprError {
	for _, kv := range es {
		known := false
		for _, k := range keys {
			if muroReprSame(kv.k, k) {
				known = true
				break
			}
		}
		if !known {
			return muroReprFail(path, "unexpected_key", kv.k)
		}
	}
	return nil
}

// muroReprAmbiguous refuses an open map whose undeclared key names a
// declared key in the other host form, in declaration order.
func muroReprAmbiguous(es []muroReprKV, path []any, keys []any) *ReprError {
	declared := func(k any) bool {
		for _, d := range keys {
			if muroReprSame(d, k) {
				return true
			}
		}
		return false
	}
	for _, key := range keys {
		if s, ok := key.(string); ok {
			for _, kv := range es {
				if name, isAtom := muroReprAtomName(kv.k); isAtom && name == s && !declared(kv.k) {
					return muroReprFail(path, "ambiguous_key", kv.k)
				}
			}
			continue
		}
		name, _ := muroReprAtomName(key)
		if _, ok := muroReprLookup(es, name); ok && !declared(name) {
			return muroReprFail(path, "ambiguous_key", name)
		}
	}
	return nil
}

func muroReprIsStr(v any, reserved []string) bool {
	s, ok := muroReprNorm(v).(string)
	if !ok {
		return false
	}
	for _, r := range reserved {
		if s == r {
			return false
		}
	}
	return true
}

func muroReprIntern(value any, path []any, st *muroReprNames, reserved []string) (int, *ReprError) {
	value = muroReprNorm(value)
	s, ok := value.(string)
	if !ok || !utf8.ValidString(s) {
		return 0, muroReprFail(path, "not_string", value)
	}
	for _, r := range reserved {
		if s == r {
			return 0, muroReprFail(path, "not_string", value)
		}
	}
	if i, ok := st.cur().Index(s); ok {
		return i, nil
	}
	if st.size() > muroReprNatMax {
		return 0, muroReprFail(path, "too_many_names", muroReprNatMax)
	}
	return st.add(s), nil
}

func muroReprName(t *ReprTable, i *big.Int, reserved []string) (any, *ReprError) {
	if i == nil || i.Sign() < 0 {
		return nil, muroReprBad()
	}
	if !i.IsInt64() || i.Int64() >= int64(t.Len()) {
		return nil, &ReprError{Path: []any{}, Reason: "no_name", Args: []any{new(big.Int).Set(i)}}
	}
	name := t.byIndex[i.Int64()]
	for _, r := range reserved {
		if name == r {
			return nil, &ReprError{Path: []any{}, Reason: "reserved_name", Args: []any{name}}
		}
	}
	return name, nil
}

// muroReprBinDigits is the bijective base-2 digits of i, least significant
// first: true is the first unary constructor, false the second.
func muroReprBinDigits(i int) []bool {
	var ds []bool
	for i > 0 {
		if i%2 == 1 {
			ds = append(ds, true)
			i = (i - 1) / 2
		} else {
			ds = append(ds, false)
			i = (i - 2) / 2
		}
	}
	return ds
}

// muroReprBinFold is the index of digits collected outermost first.
func muroReprBinFold(ds []bool) *big.Int {
	acc := new(big.Int)
	for j := len(ds) - 1; j >= 0; j-- {
		acc.Lsh(acc, 1)
		if ds[j] {
			acc.Add(acc, big.NewInt(1))
		} else {
			acc.Add(acc, big.NewInt(2))
		}
	}
	return acc
}

// muroReprBuildMap is the wire map of encoded entries. Keys that are all
// strings are a map[string]any. A repeated key is an error, and so is a
// key a Go map cannot hold.
func muroReprBuildMap(kvs []muroReprKV) (any, *ReprError) {
	seen := make(map[string]bool, len(kvs))
	strs := true
	for _, kv := range kvs {
		id := muroReprShow(kv.k)
		if seen[id] {
			return nil, &ReprError{Path: []any{}, Reason: "duplicate_key", Args: []any{kv.k}}
		}
		seen[id] = true
		if _, ok := kv.k.(string); !ok {
			strs = false
		}
		if kv.k != nil && !reflect.TypeOf(kv.k).Comparable() {
			return nil, &ReprError{Path: []any{}, Reason: "unhashable_key", Args: []any{kv.k}}
		}
	}
	if strs {
		m := make(map[string]any, len(kvs))
		for _, kv := range kvs {
			m[kv.k.(string)] = kv.v
		}
		return m, nil
	}
	m := make(map[any]any, len(kvs))
	for _, kv := range kvs {
		m[kv.k] = kv.v
	}
	return m, nil
}

// muroReprValueKey is one string per run value, for the map_of key check.
func muroReprValueKey(v any) string {
	var b strings.Builder
	muroReprValueKeyTo(&b, reflect.ValueOf(v), map[uintptr]bool{})
	return b.String()
}

func muroReprValueKeyTo(b *strings.Builder, rv reflect.Value, seen map[uintptr]bool) {
	for rv.IsValid() && rv.Kind() == reflect.Interface {
		if rv.IsNil() {
			b.WriteString("~")
			return
		}
		rv = rv.Elem()
	}
	if !rv.IsValid() {
		b.WriteString("~")
		return
	}
	if rv.CanInterface() {
		if n, ok := rv.Interface().(*big.Int); ok {
			if n == nil {
				b.WriteString("~")
				return
			}
			b.WriteString("#")
			b.WriteString(n.String())
			return
		}
	}
	switch rv.Kind() {
	case reflect.Map, reflect.Slice, reflect.Ptr:
		if !rv.IsNil() {
			p := rv.Pointer()
			if seen[p] {
				b.WriteString("<cycle>")
				return
			}
			seen[p] = true
			defer delete(seen, p)
		}
	}
	switch rv.Kind() {
	case reflect.Struct:
		b.WriteString(rv.Type().String())
		b.WriteString("(")
		for i := 0; i < rv.NumField(); i++ {
			if i > 0 {
				b.WriteString(",")
			}
			muroReprValueKeyTo(b, rv.Field(i), seen)
		}
		b.WriteString(")")
	case reflect.Slice, reflect.Array:
		b.WriteString("[")
		for i := 0; i < rv.Len(); i++ {
			if i > 0 {
				b.WriteString(",")
			}
			muroReprValueKeyTo(b, rv.Index(i), seen)
		}
		b.WriteString("]")
	case reflect.String:
		b.WriteString(strconv.Quote(rv.String()))
	case reflect.Bool:
		b.WriteString(strconv.FormatBool(rv.Bool()))
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		b.WriteString(strconv.FormatInt(rv.Int(), 10))
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64:
		b.WriteString(strconv.FormatUint(rv.Uint(), 10))
	default:
		b.WriteString(rv.Type().String())
	}
}

// muroReprShow prints a wire value: atoms as :name, tuples in braces,
// lists in brackets, and maps with keys in term order. A cycle is "<cycle>".
func muroReprShow(v any) string {
	var b strings.Builder
	muroReprShowTo(&b, v, map[uintptr]bool{})
	return b.String()
}

func muroReprShowTo(b *strings.Builder, v any, seen map[uintptr]bool) {
	if k, ok := v.(ReprKey); ok {
		b.WriteString("{:key, ")
		muroReprShowTo(b, k.Key, seen)
		b.WriteString("}")
		return
	}
	if p, ok := muroReprPtr(v); ok {
		if seen[p] {
			b.WriteString("<cycle>")
			return
		}
		seen[p] = true
		defer delete(seen, p)
	}
	v = muroReprNorm(v)
	if name, ok := muroReprAtomName(v); ok {
		if _, isAtom := v.(ReprAtom); isAtom {
			b.WriteString(":")
		}
		b.WriteString(name)
		return
	}
	if n, ok := muroReprInt(v); ok {
		b.WriteString(n.String())
		return
	}
	switch x := v.(type) {
	case string:
		b.WriteString(strconv.Quote(x))
		return
	case float32:
		b.WriteString(strconv.FormatFloat(float64(x), 'g', -1, 32))
		return
	case float64:
		b.WriteString(strconv.FormatFloat(x, 'g', -1, 64))
		return
	case json.Number:
		b.WriteString(string(x))
		return
	case []string:
		b.WriteString("[")
		for i, s := range x {
			if i > 0 {
				b.WriteString(", ")
			}
			b.WriteString(strconv.Quote(s))
		}
		b.WriteString("]")
		return
	case ReprTuple:
		b.WriteString("{")
		for i, el := range x {
			if i > 0 {
				b.WriteString(", ")
			}
			muroReprShowTo(b, el, seen)
		}
		b.WriteString("}")
		return
	}
	if xs, ok := muroReprList(v); ok {
		b.WriteString("[")
		for i, el := range xs {
			if i > 0 {
				b.WriteString(", ")
			}
			muroReprShowTo(b, el, seen)
		}
		b.WriteString("]")
		return
	}
	if es, ok := muroReprEntries(v); ok {
		b.WriteString("%{")
		for i, kv := range es {
			if i > 0 {
				b.WriteString(", ")
			}
			muroReprShowTo(b, kv.k, seen)
			b.WriteString(" => ")
			muroReprShowTo(b, kv.v, seen)
		}
		b.WriteString("}")
		return
	}
	fmt.Fprintf(b, "%T", v)
}

// muro:repr-extra
func muroReprFloorDiv(a, b int64) int64 {
	q := a / b
	r := a % b
	if r != 0 && ((a < 0 && b > 0) || (a > 0 && b < 0)) {
		q--
	}
	return q
}

func muroReprDaysFromCivil(y, m, d int64) int64 {
	if m <= 2 {
		y--
	}
	era := muroReprFloorDiv(y, 400)
	yoe := y - era*400
	var mp int64
	if m > 2 {
		mp = m - 3
	} else {
		mp = m + 9
	}
	doy := muroReprFloorDiv(153*mp+2, 5) + d - 1
	doe := yoe*365 + muroReprFloorDiv(yoe, 4) - muroReprFloorDiv(yoe, 100) + doy
	return era*146097 + doe - 719468
}

func muroReprCivilFromDays(days int64) (int64, int64, int64) {
	z := days + 719468
	era := muroReprFloorDiv(z, 146097)
	doe := z - era*146097
	yoe := muroReprFloorDiv(doe-muroReprFloorDiv(doe, 1460)+muroReprFloorDiv(doe, 36524)-muroReprFloorDiv(doe, 146096), 365)
	y := yoe + era*400
	doy := doe - (365*yoe + muroReprFloorDiv(yoe, 4) - muroReprFloorDiv(yoe, 100))
	mp := muroReprFloorDiv(5*doy+2, 153)
	d := doy - muroReprFloorDiv(153*mp+2, 5) + 1
	var m int64
	if mp < 10 {
		m = mp + 3
	} else {
		m = mp - 9
	}
	if m <= 2 {
		y++
	}
	return y, m, d
}

func muroReprValidDate(y, m, d int) bool {
	if m < 1 || m > 12 || d < 1 {
		return false
	}
	leap := (y%4 == 0 && y%100 != 0) || y%400 == 0
	md := [...]int{0, 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31}
	if m == 2 && leap {
		return d <= 29
	}
	return d <= md[m]
}

func muroReprFixedDigits(s string) (int, bool) {
	if s == "" {
		return 0, false
	}
	n := 0
	for _, c := range s {
		if c < '0' || c > '9' {
			return 0, false
		}
		n = n*10 + int(c-'0')
	}
	return n, true
}

func muroReprOffset(s string) (int64, bool) {
	if s == "Z" || s == "z" {
		return 0, true
	}
	if len(s) != 6 || (s[0] != '+' && s[0] != '-') || s[3] != ':' {
		return 0, false
	}
	h, ok1 := muroReprFixedDigits(s[1:3])
	mi, ok2 := muroReprFixedDigits(s[4:6])
	if !ok1 || !ok2 || h > 23 || mi > 59 {
		return 0, false
	}
	secs := int64(h)*3600 + int64(mi)*60
	if s[0] == '-' {
		secs = -secs
	}
	return secs, true
}

func muroReprCivilSeconds(y, m, d, h, mi, s int) int64 {
	days := muroReprDaysFromCivil(int64(y), int64(m), int64(d))
	return days*86400 + int64(h)*3600 + int64(mi)*60 + int64(s)
}

func muroReprTimestampMax() int64 {
	return muroReprCivilSeconds(9999, 12, 31, 23, 59, 59)
}

func muroReprParseTimestamp(s string) (int64, bool) {
	if len(s) < 20 || s[4] != '-' || s[7] != '-' || s[10] != 'T' || s[13] != ':' || s[16] != ':' {
		return 0, false
	}
	y, okY := muroReprFixedDigits(s[0:4])
	mo, okMo := muroReprFixedDigits(s[5:7])
	d, okD := muroReprFixedDigits(s[8:10])
	h, okH := muroReprFixedDigits(s[11:13])
	mi, okMi := muroReprFixedDigits(s[14:16])
	sec, okS := muroReprFixedDigits(s[17:19])
	if !okY || !okMo || !okD || !okH || !okMi || !okS {
		return 0, false
	}
	rest := s[19:]
	if len(rest) > 0 && rest[0] == '.' {
		i := 1
		if i >= len(rest) {
			return 0, false
		}
		for i < len(rest) && rest[i] >= '0' && rest[i] <= '9' {
			if rest[i] != '0' {
				return 0, false
			}
			i++
		}
		if i == 1 {
			return 0, false
		}
		rest = rest[i:]
	}
	off, ok := muroReprOffset(rest)
	if !ok || h > 23 || mi > 59 || sec > 59 || !muroReprValidDate(y, mo, d) {
		return 0, false
	}
	utc := muroReprCivilSeconds(y, mo, d, h, mi, sec) - off
	if utc < 0 || utc > muroReprTimestampMax() {
		return 0, false
	}
	return utc, true
}

func muroReprFormatTimestamp(utc int64) string {
	days := utc / 86400
	rem := utc % 86400
	h := rem / 3600
	rem = rem % 3600
	mi := rem / 60
	s := rem % 60
	y, m, d := muroReprCivilFromDays(days)
	return fmt.Sprintf("%04d-%02d-%02dT%02d:%02d:%02dZ", y, m, d, h, mi, s)
}

func muroReprDecTimestamp(value any, path []any) (*big.Int, *ReprError) {
	value = muroReprNorm(value)
	s, ok := value.(string)
	if !ok {
		return nil, muroReprFail(path, "not_timestamp", value)
	}
	n, ok := muroReprParseTimestamp(s)
	if !ok {
		return nil, muroReprFail(path, "not_timestamp", value)
	}
	return big.NewInt(n), nil
}

func muroReprEncTimestamp(n *big.Int) (any, *ReprError) {
	if n == nil || n.Sign() < 0 || !n.IsInt64() {
		return nil, muroReprBad()
	}
	v := n.Int64()
	if v > muroReprTimestampMax() {
		return nil, muroReprBad()
	}
	return muroReprFormatTimestamp(v), nil
}

func muroReprDecTimestampMinutes(value any, path []any) (*big.Int, *ReprError) {
	n, e := muroReprDecTimestamp(value, path)
	if e != nil {
		return nil, e
	}
	if new(big.Int).Mod(n, big.NewInt(60)).Sign() != 0 {
		return nil, muroReprFail(path, "not_timestamp", muroReprNorm(value))
	}
	return new(big.Int).Quo(n, big.NewInt(60)), nil
}

func muroReprEncTimestampMinutes(n *big.Int) (any, *ReprError) {
	if n == nil || n.Sign() < 0 {
		return nil, muroReprBad()
	}
	return muroReprEncTimestamp(new(big.Int).Mul(n, big.NewInt(60)))
}

func muroReprDigits(s string) bool {
	if s == "" {
		return false
	}
	for _, c := range s {
		if c < '0' || c > '9' {
			return false
		}
	}
	return true
}

func muroReprDecIntegerString(value any, path []any) (*big.Int, *ReprError) {
	value = muroReprNorm(value)
	s, ok := value.(string)
	if !ok || !muroReprDigits(s) {
		return nil, muroReprFail(path, "not_integer_string", value)
	}
	n := new(big.Int)
	if _, ok := n.SetString(s, 10); !ok {
		return nil, muroReprFail(path, "not_integer_string", value)
	}
	return n, nil
}

func muroReprEncIntegerString(n *big.Int) (any, *ReprError) {
	if n == nil || n.Sign() < 0 {
		return nil, muroReprBad()
	}
	return n.String(), nil
}

func muroReprLe(path []any, ctor ReprAtom, index int, name any, a, b *big.Int) *ReprError {
	if a != nil && b != nil && a.Cmp(b) <= 0 {
		return nil
	}
	return muroReprFail(path, "constraint", ctor, index, name)
}

func muroReprCheckLe(a, b *big.Int) bool {
	return a != nil && b != nil && a.Cmp(b) <= 0
}

func muroReprConstraint(path []any, ctor ReprAtom, index int, name any, ok bool) *ReprError {
	if ok {
		return nil
	}
	return muroReprFail(path, "constraint", ctor, index, name)
}

func muroReprStrLen(s string) *big.Int {
	return big.NewInt(int64(utf8.RuneCountInString(s)))
}

func muroReprDecStr(value any, path []any) (string, *ReprError) {
	s, ok := value.(string)
	if !ok || !utf8.ValidString(s) {
		return "", muroReprFail(path, "not_string", value)
	}
	return s, nil
}

func muroReprEncStr(s string) (any, *ReprError) {
	if !utf8.ValidString(s) {
		return nil, muroReprBad()
	}
	return s, nil
}

// muro:repr-number

// muroReprDecNum reads one whole number or one decimal at scale.
// max nil means there is no cap. signed reports the sign; a magnitude of
// zero is never negative. The magnitude is units of 10^-scale.
func muroReprDecNum(value any, path []any, wire string, scale int, max *big.Int, signed bool) (*big.Int, bool, *ReprError) {
	mag, neg, reason := muroReprTakeNum(value, wire, scale)
	if reason != "" {
		return nil, false, muroReprFail(path, reason, value)
	}
	if neg && !signed {
		return nil, false, muroReprFail(path, "negative_integer", value)
	}
	if max != nil && mag.Cmp(max) > 0 {
		return nil, false, muroReprFail(path, "nat_too_large", value)
	}
	if wire == "dec" && !muroReprExactDec(mag, scale) {
		return nil, false, muroReprFail(path, "not_exact_decimal", value)
	}
	return mag, neg, nil
}

func muroReprEncNum(neg bool, mag *big.Int, wire string, scale int) (any, *ReprError) {
	if mag == nil || mag.Sign() < 0 {
		return nil, muroReprBad()
	}
	if mag.Sign() == 0 {
		neg = false
	}
	switch wire {
	case "int":
		return muroReprSignedInt(neg, mag), nil
	case "str":
		return muroReprSignedText(neg, mag.String()), nil
	case "dec_str":
		return muroReprSignedText(neg, muroReprFixedText(mag, scale)), nil
	case "dec":
		text := muroReprShortestText(mag, scale)
		if strings.Contains(text, ".") {
			if !muroReprExactDec(mag, scale) {
				return nil, muroReprFail(nil, "not_exact_decimal", mag)
			}
			f, err := strconv.ParseFloat(muroReprSignedText(neg, text), 64)
			if err != nil || !muroReprFinite(f) {
				return nil, muroReprFail(nil, "not_exact_decimal", mag)
			}
			return f, nil
		}
		n := new(big.Int)
		if _, ok := n.SetString(text, 10); !ok {
			return nil, muroReprBad()
		}
		return muroReprSignedInt(neg, n), nil
	default:
		return nil, muroReprBad()
	}
}

func muroReprTakeNum(value any, wire string, scale int) (*big.Int, bool, string) {
	switch wire {
	case "int":
		return muroReprTakeInt(value)
	case "str":
		return muroReprTakeIntString(value)
	case "dec", "dec_str":
		return muroReprTakeDec(value, wire, scale)
	default:
		return nil, false, "not_integer"
	}
}

func muroReprTakeInt(value any) (*big.Int, bool, string) {
	if n, ok := muroReprInt(value); ok {
		if n.Sign() < 0 {
			return new(big.Int).Neg(n), true, ""
		}
		return n, false, ""
	}
	switch x := muroReprNorm(value).(type) {
	case float32:
		if x == 0 {
			return big.NewInt(0), false, ""
		}
	case float64:
		if x == 0 {
			return big.NewInt(0), false, ""
		}
	case json.Number:
		if f, err := x.Float64(); err == nil && f == 0 {
			return big.NewInt(0), false, ""
		}
	}
	return nil, false, "not_integer"
}

func muroReprTakeIntString(value any) (*big.Int, bool, string) {
	s, ok := value.(string)
	if !ok {
		return nil, false, "not_integer_string"
	}
	neg, digits, ok := muroReprSplitSign(s)
	if !ok || digits == "" || !muroReprNumDigits(digits) {
		return nil, false, "not_integer_string"
	}
	mag := new(big.Int)
	if _, ok := mag.SetString(digits, 10); !ok {
		return nil, false, "not_integer_string"
	}
	if mag.Sign() == 0 {
		neg = false
	}
	return mag, neg, ""
}

func muroReprTakeDec(value any, wire string, scale int) (*big.Int, bool, string) {
	if s, ok := value.(string); ok {
		return muroReprUserDec(s, scale)
	}
	if wire == "dec_str" {
		return nil, false, "not_decimal"
	}
	if n, ok := muroReprInt(value); ok {
		neg := n.Sign() < 0
		mag := new(big.Int).Mul(new(big.Int).Abs(n), muroReprPow10(scale))
		if mag.Sign() == 0 {
			neg = false
		}
		return mag, neg, ""
	}
	switch x := muroReprNorm(value).(type) {
	case float32:
		return muroReprTakeFloat(float64(x), scale)
	case float64:
		return muroReprTakeFloat(x, scale)
	case json.Number:
		f, err := x.Float64()
		if err != nil {
			return nil, false, "not_decimal"
		}
		return muroReprTakeFloat(f, scale)
	}
	return nil, false, "not_decimal"
}

func muroReprTakeFloat(f float64, scale int) (*big.Int, bool, string) {
	if !muroReprFinite(f) {
		return nil, false, "not_decimal"
	}
	neg, intDigits, fracDigits, ok := muroReprParseHost(strconv.FormatFloat(f, 'g', -1, 64))
	if !ok {
		return nil, false, "not_decimal"
	}
	if len(fracDigits) > scale {
		return nil, false, "too_many_decimal_places"
	}
	mag := muroReprScaled(intDigits, fracDigits, scale)
	if mag.Sign() == 0 {
		neg = false
	}
	return mag, neg, ""
}

func muroReprIsExactInt(v any) bool {
	if muroReprIsInt(v) {
		return true
	}
	switch x := muroReprNorm(v).(type) {
	case float32:
		return x == 0
	case float64:
		return x == 0
	case json.Number:
		if _, ok := new(big.Int).SetString(string(x), 10); ok {
			return true
		}
		f, err := x.Float64()
		return err == nil && f == 0
	}
	return false
}

func muroReprIsDecimal(v any) bool {
	if muroReprIsInt(v) || muroReprIsExactInt(v) {
		return true
	}
	switch x := muroReprNorm(v).(type) {
	case string:
		return true
	case float32:
		return muroReprFinite(float64(x))
	case float64:
		return muroReprFinite(x)
	case json.Number:
		_, err := x.Float64()
		return err == nil
	}
	return false
}

func muroReprFinite(f float64) bool {
	if f != f {
		return false
	}
	return f <= 1.7976931348623157e+308 && f >= -1.7976931348623157e+308
}

func muroReprSplitSign(text string) (bool, string, bool) {
	if text == "" || text == "-" || strings.HasPrefix(text, "+") {
		return false, "", false
	}
	if strings.HasPrefix(text, "-") {
		return true, text[1:], true
	}
	return false, text, true
}

func muroReprNumDigits(text string) bool {
	if text == "" {
		return false
	}
	for i := 0; i < len(text); i++ {
		if text[i] < '0' || text[i] > '9' {
			return false
		}
	}
	return true
}

func muroReprUserDec(text string, scale int) (*big.Int, bool, string) {
	neg, body, ok := muroReprSplitSign(text)
	if !ok {
		return nil, false, "not_decimal"
	}
	intDigits, fracDigits, ok := muroReprDecBody(body)
	if !ok {
		return nil, false, "not_decimal"
	}
	if len(fracDigits) > scale {
		return nil, false, "too_many_decimal_places"
	}
	mag := muroReprScaled(intDigits, fracDigits, scale)
	if mag.Sign() == 0 {
		neg = false
	}
	return mag, neg, ""
}

func muroReprDecBody(body string) (string, string, bool) {
	i := 0
	for i < len(body) && body[i] >= '0' && body[i] <= '9' {
		i++
	}
	if i == 0 {
		return "", "", false
	}
	intDigits := body[:i]
	rest := body[i:]
	if rest == "" {
		return intDigits, "", true
	}
	if len(rest) < 2 || rest[0] != '.' {
		return "", "", false
	}
	frac := rest[1:]
	if !muroReprNumDigits(frac) {
		return "", "", false
	}
	return intDigits, frac, true
}

func muroReprScaled(intDigits, fracDigits string, scale int) *big.Int {
	pad := scale - len(fracDigits)
	if pad < 0 {
		pad = 0
	}
	n := new(big.Int)
	n.SetString(intDigits+fracDigits+strings.Repeat("0", pad), 10)
	return n
}

func muroReprPow10(n int) *big.Int {
	p := big.NewInt(1)
	ten := big.NewInt(10)
	for i := 0; i < n; i++ {
		p.Mul(p, ten)
	}
	return p
}

func muroReprParseHost(text string) (bool, string, string, bool) {
	neg, body, ok := muroReprSplitSign(text)
	if !ok {
		return false, "", "", false
	}
	sig, expText := muroReprSplitExp(body)
	intDigits, fracDigits, ok := muroReprDecBody(sig)
	if !ok {
		return false, "", "", false
	}
	exp, ok := muroReprExpInt(expText)
	if !ok {
		return false, "", "", false
	}
	intDigits, fracDigits = muroReprShiftPoint(intDigits, fracDigits, exp)
	intDigits, fracDigits = muroReprTrimDec(intDigits, fracDigits)
	if intDigits == "0" && fracDigits == "" {
		neg = false
	}
	return neg, intDigits, fracDigits, true
}

func muroReprSplitExp(body string) (string, string) {
	i := strings.IndexAny(body, "eE")
	if i < 0 {
		return body, ""
	}
	return body[:i], body[i+1:]
}

func muroReprExpInt(exp string) (int, bool) {
	if exp == "" {
		return 0, true
	}
	sign := 1
	rest := exp
	if exp[0] == '+' || exp[0] == '-' {
		if exp[0] == '-' {
			sign = -1
		}
		rest = exp[1:]
	}
	if !muroReprNumDigits(rest) {
		return 0, false
	}
	n := 0
	for i := 0; i < len(rest); i++ {
		n = n*10 + int(rest[i]-'0')
	}
	return sign * n, true
}

func muroReprShiftPoint(intDigits, fracDigits string, exp int) (string, string) {
	digits := intDigits + fracDigits
	point := len(intDigits) + exp
	if point >= len(digits) {
		return digits + strings.Repeat("0", point-len(digits)), ""
	}
	if point <= 0 {
		return "0", strings.Repeat("0", -point) + digits
	}
	return digits[:point], digits[point:]
}

func muroReprTrimDec(intDigits, fracDigits string) (string, string) {
	intDigits = strings.TrimLeft(intDigits, "0")
	if intDigits == "" {
		intDigits = "0"
	}
	return intDigits, strings.TrimRight(fracDigits, "0")
}

func muroReprExactDec(mag *big.Int, scale int) bool {
	text := muroReprShortestText(mag, scale)
	if !strings.Contains(text, ".") {
		return true
	}
	f, err := strconv.ParseFloat(text, 64)
	if err != nil || !muroReprFinite(f) {
		return false
	}
	short := strconv.FormatFloat(f, 'g', -1, 64)
	return muroReprNormText(text) == muroReprNormText(short)
}

func muroReprNormText(text string) string {
	_, intDigits, fracDigits, ok := muroReprParseHost(text)
	if !ok {
		return text
	}
	if fracDigits == "" {
		return intDigits
	}
	return intDigits + "." + fracDigits
}

func muroReprShortestText(mag *big.Int, scale int) string {
	if scale == 0 {
		return mag.String()
	}
	fixed := muroReprFixedText(mag, scale)
	dot := strings.LastIndex(fixed, ".")
	intDigits := fixed[:dot]
	fracDigits := strings.TrimRight(fixed[dot+1:], "0")
	if fracDigits == "" {
		return intDigits
	}
	return intDigits + "." + fracDigits
}

func muroReprFixedText(mag *big.Int, scale int) string {
	digits := mag.String()
	if len(digits) < scale+1 {
		digits = strings.Repeat("0", scale+1-len(digits)) + digits
	}
	cut := len(digits) - scale
	return digits[:cut] + "." + digits[cut:]
}

func muroReprSignedInt(neg bool, mag *big.Int) any {
	n := new(big.Int).Set(mag)
	if neg {
		n.Neg(n)
	}
	if n.IsInt64() {
		return n.Int64()
	}
	return n
}

func muroReprSignedText(neg bool, text string) string {
	if neg {
		return "-" + text
	}
	return text
}

// muro:repr-round

// muroReprDecRounded reads a host number by rounding half to even, and a
// decimal string exactly. Encode keeps a float only when rounding that
// float at the scale returns the same magnitude.
func muroReprDecRounded(value any, path []any, scale int, max *big.Int, signed bool) (*big.Int, bool, *ReprError) {
	switch x := muroReprNorm(value).(type) {
	case float32:
		return muroReprRoundedFloat(float64(x), value, path, scale, max, signed)
	case float64:
		return muroReprRoundedFloat(x, value, path, scale, max, signed)
	case json.Number:
		if _, ok := new(big.Int).SetString(string(x), 10); ok {
			return muroReprDecNum(value, path, "dec", scale, max, signed)
		}
		f, err := x.Float64()
		if err != nil || !muroReprFinite(f) {
			return nil, false, muroReprFail(path, "not_decimal", value)
		}
		return muroReprRoundedFloat(f, value, path, scale, max, signed)
	default:
		return muroReprDecNum(value, path, "dec", scale, max, signed)
	}
}

func muroReprRoundedFloat(f float64, value any, path []any, scale int, max *big.Int, signed bool) (*big.Int, bool, *ReprError) {
	mag, neg, reason := muroReprRoundFloat(f, scale)
	if reason != "" {
		return nil, false, muroReprFail(path, reason, value)
	}
	if neg && !signed {
		return nil, false, muroReprFail(path, "negative_integer", value)
	}
	if max != nil && mag.Cmp(max) > 0 {
		return nil, false, muroReprFail(path, "nat_too_large", value)
	}
	return mag, neg, nil
}

func muroReprRoundFloat(f float64, scale int) (*big.Int, bool, string) {
	if !muroReprFinite(f) {
		return nil, false, "not_decimal"
	}
	bits := math.Float64bits(f)
	sign := bits >> 63
	exp := (bits >> 52) & 0x7ff
	frac := bits & 0xfffffffffffff
	if exp == 0 && frac == 0 {
		return big.NewInt(0), false, ""
	}
	var numer, denom *big.Int
	if exp == 0 {
		numer = new(big.Int).SetUint64(frac)
		denom = new(big.Int).Lsh(big.NewInt(1), 1074)
	} else {
		mant := new(big.Int).SetUint64(frac | (uint64(1) << 52))
		e := int(exp) - 1075
		if e >= 0 {
			numer = new(big.Int).Lsh(mant, uint(e))
			denom = big.NewInt(1)
		} else {
			numer = mant
			denom = new(big.Int).Lsh(big.NewInt(1), uint(-e))
		}
	}
	numer = new(big.Int).Mul(numer, muroReprPow10(scale))
	mag := muroReprHalfEven(numer, denom)
	return mag, sign == 1 && mag.Sign() != 0, ""
}

func muroReprEncRounded(neg bool, mag *big.Int, scale int) (any, *ReprError) {
	wire, err := muroReprEncNum(neg, mag, "dec", scale)
	if err != nil {
		return nil, err
	}
	f, ok := wire.(float64)
	if !ok {
		return wire, nil
	}
	rounded, _, reason := muroReprRoundFloat(f, scale)
	if reason != "" || rounded.Cmp(mag) != 0 {
		return nil, muroReprFail(nil, "not_exact_decimal", mag)
	}
	return f, nil
}

func muroReprHalfEven(numer, denom *big.Int) *big.Int {
	q, r := new(big.Int).QuoRem(numer, denom, new(big.Int))
	twice := new(big.Int).Lsh(r, 1)
	cmp := twice.Cmp(denom)
	if cmp < 0 {
		return q
	}
	if cmp > 0 {
		return q.Add(q, big.NewInt(1))
	}
	if q.Bit(0) == 0 {
		return q
	}
	return q.Add(q, big.NewInt(1))
}
