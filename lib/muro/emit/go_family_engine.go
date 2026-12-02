package engine

import (
	"errors"
	"fmt"
	"sort"
)

// Phase is the phase of one live or retained row.
type Phase uint8

const (
	// PhaseOpen is Agda opened. The row can be resolved.
	PhaseOpen Phase = iota
	// PhaseHeld is waiting on another row of the same key.
	PhaseHeld
	// PhaseResolved is kept only when the family may revert.
	PhaseResolved
)

// String returns open, held, or resolved.
func (p Phase) String() string {
	switch p {
	case PhaseOpen:
		return "open"
	case PhaseHeld:
		return "held"
	case PhaseResolved:
		return "resolved"
	default:
		return "phase"
	}
}

// Outcome selects resolve or rerun for Finish.
type Outcome uint8

const (
	// OutcomeResolve drops an open row and releases what that opens.
	OutcomeResolve Outcome = iota
	// OutcomeRerun checks that the row is open and leaves it.
	OutcomeRerun
)

// String returns resolve or rerun.
func (o Outcome) String() string {
	switch o {
	case OutcomeResolve:
		return "resolve"
	case OutcomeRerun:
		return "rerun"
	default:
		return "outcome"
	}
}

// Released is one row that moved from held to open. A once step has Once
// set, Key "once", and the step name in Kind.
type Released struct {
	ID   int
	Key  string
	Kind string
	Once bool
}

// Row is one dispatcher row. View returns rows sorted by key, index, then id.
type Row struct {
	Key   string
	Index int
	ID    int
	Kind  string
	Phase Phase
}

// SnapshotWait is what still blocks a held row. A held once step sets
// Closed and Keys, the member keys that have not yet resolved its kind, and
// leaves Kinds and IDs empty.
type SnapshotWait struct {
	Kinds  []string
	IDs    []int
	Closed bool
	Keys   []string
}

// SnapshotRow is one retained row. Snapshot sorts by ascending id.
// Phase is open, held, resolved, or withdrawn. WaitingOn is set only while held.
// A once step has Once set, Key "once", the step name in Kind, and Index 0.
type SnapshotRow struct {
	ID        int
	Key       string
	Kind      string
	Index     int
	Phase     string
	WaitingOn *SnapshotWait
	Once      bool
}

// ErrFamily is the parent of every dispatcher sentinel.
var ErrFamily = errors.New("muro: family")

// Dispatcher sentinels. errors.Is matches the sentinel and ErrFamily.
var (
	ErrDuplicate  = muroSentinel(ErrFamily, "muro: duplicate")
	ErrDeparted   = muroSentinel(ErrFamily, "muro: departed")
	ErrUnknown    = muroSentinel(ErrFamily, "muro: unknown")
	ErrHeld       = muroSentinel(ErrFamily, "muro: held")
	ErrOpened     = muroSentinel(ErrFamily, "muro: opened")
	ErrResolved   = muroSentinel(ErrFamily, "muro: resolved")
	ErrWithdrawn  = muroSentinel(ErrFamily, "muro: withdrawn")
	ErrHeldBy     = muroSentinel(ErrFamily, "muro: held by")
	ErrLive       = muroSentinel(ErrFamily, "muro: live")
	ErrKind       = muroSentinel(ErrFamily, "muro: kind")
	ErrBadState   = muroSentinel(ErrFamily, "muro: bad state")
	ErrIndex      = muroSentinel(ErrFamily, "muro: index")
	ErrUnmarked   = muroSentinel(ErrFamily, "muro: unmarked")
	ErrUnfinished = muroSentinel(ErrFamily, "muro: unfinished")
	ErrClosed     = muroSentinel(ErrFamily, "muro: closed")
)

type muroCode struct {
	text   string
	parent error
}

func (e *muroCode) Error() string { return e.text }
func (e *muroCode) Unwrap() error { return e.parent }

func muroSentinel(parent error, text string) error {
	return &muroCode{text: text, parent: parent}
}

// FamilyError is a refused dispatcher step. Unwrap yields the sentinel.
type FamilyError struct {
	Code  error
	Key   string
	Index int
	ID    int
	Kind  string
	IDs   []int
}

// Error describes the refused step.
func (e *FamilyError) Error() string {
	if e == nil || e.Code == nil {
		return "muro: family"
	}
	switch {
	case errors.Is(e.Code, ErrDuplicate):
		return fmt.Sprintf("muro: duplicate key %s index %d", e.Key, e.Index)
	case errors.Is(e.Code, ErrDeparted):
		return fmt.Sprintf("muro: departed key %s index %d", e.Key, e.Index)
	case errors.Is(e.Code, ErrIndex):
		return fmt.Sprintf("muro: index %d", e.Index)
	case errors.Is(e.Code, ErrKind):
		return fmt.Sprintf("muro: kind %s", e.Kind)
	case errors.Is(e.Code, ErrHeldBy):
		return fmt.Sprintf("muro: held by %v", e.IDs)
	case errors.Is(e.Code, ErrLive):
		return fmt.Sprintf("muro: live key %s", e.Key)
	case errors.Is(e.Code, ErrClosed):
		return fmt.Sprintf("muro: closed key %s", e.Key)
	case e.ID >= 0:
		return fmt.Sprintf("%s id %d", e.Code.Error(), e.ID)
	default:
		return e.Code.Error()
	}
}

// Unwrap returns the sentinel.
func (e *FamilyError) Unwrap() error {
	if e == nil {
		return nil
	}
	return e.Code
}

func famErr(code error) *FamilyError {
	return &FamilyError{Code: code, Index: -1, ID: -1}
}

func famErrAt(code error, key string, index int) *FamilyError {
	return &FamilyError{Code: code, Key: key, Index: index, ID: -1}
}

func famErrID(code error, id int) *FamilyError {
	return &FamilyError{Code: code, Index: -1, ID: id}
}

func famErrIDs(code error, ids []int) *FamilyError {
	return &FamilyError{Code: code, Index: -1, ID: -1, IDs: ids}
}

func famErrKind(kind string) *FamilyError {
	return &FamilyError{Code: ErrKind, Index: -1, ID: -1, Kind: kind}
}

const (
	holdNever uint8 = iota
	holdEarlier
	holdAny
	holdNamed
	holdMissing uint8 = 255
)

type holdRule struct {
	mode  uint8
	while []uint8
	until []uint8
}

type famRow struct {
	key      string
	index    int
	id       int
	born     int
	openedAt int
	kind     uint8
	phase    Phase
}

type famDep struct {
	prefix int
	gaps   map[int]struct{}
}

type famLeft struct {
	key   string
	index int
	kind  uint8
}

// famOnce is one step of the family, not of a key. until is the kind every
// member key must resolve before a held step opens, or -1 for a step with
// no hold. Step i has id i, and its name is names[len(rules)+i].
type famOnce struct {
	until int
	phase Phase
	never bool
}

type famState struct {
	ready     bool
	next      int
	tick      int
	floor     int
	rows      []famRow
	departed  map[string]famDep
	kinds     map[string]map[uint8]struct{}
	withdrawn map[int]famLeft
	once      []famOnce
	closed    bool
	members   map[string]struct{}
}

type famRel struct {
	id    int
	key   string
	kind  uint8
	index int
	once  bool
}

func muroFamFresh(rows []famRow, key string, index int) bool {
	for _, row := range rows {
		if row.key == key && row.index == index {
			return false
		}
	}
	return true
}

func muroFamRecord(st famState, key string) (int, map[int]struct{}) {
	if st.departed == nil {
		return -1, nil
	}
	rec, ok := st.departed[key]
	if !ok {
		return -1, nil
	}
	return rec.prefix, rec.gaps
}

func muroFamGone(st famState, key string, index int) bool {
	prefix, gaps := muroFamRecord(st, key)
	if index <= st.floor || index <= prefix {
		return true
	}
	_, hit := gaps[index]
	return hit
}

func muroFamHold(rules []holdRule, kind uint8) (holdRule, bool) {
	if int(kind) >= len(rules) {
		return holdRule{}, false
	}
	rule := rules[kind]
	if rule.mode == holdMissing {
		return holdRule{}, false
	}
	return rule, true
}

func muroFamBlocked(rows []famRow, key string, index int) bool {
	for _, row := range rows {
		if row.key == key && row.index < index && row.phase != PhaseResolved {
			return true
		}
	}
	return false
}

func muroFamAnyBlocked(rows []famRow, key string, index int) bool {
	for _, row := range rows {
		if row.key == key && row.index != index && row.phase == PhaseOpen {
			return true
		}
	}
	return false
}

func muroFamKindLive(rows []famRow, key string, kind uint8) bool {
	for _, row := range rows {
		if row.key == key && row.kind == kind && (row.phase == PhaseOpen || row.phase == PhaseHeld) {
			return true
		}
	}
	return false
}

func muroFamFacts(st famState, key string) map[uint8]struct{} {
	if st.kinds == nil {
		return nil
	}
	return st.kinds[key]
}

// muroFamMet is true when an until name is met. A kind below len(rules) is a
// fact of the key. A name at or above it is a once step, met only once that
// step has resolved. Opening it is not enough.
func muroFamMet(st famState, nk int, facts map[uint8]struct{}, name uint8) bool {
	if int(name) >= nk {
		i := int(name) - nk
		return i < len(st.once) && st.once[i].phase == PhaseResolved
	}
	_, ok := facts[name]
	return ok
}

func muroFamNamedBlocked(st famState, rules []holdRule, rule holdRule, rows []famRow, key string, facts map[uint8]struct{}) bool {
	for _, kind := range rule.while {
		if muroFamKindLive(rows, key, kind) {
			return true
		}
	}
	for _, kind := range rule.until {
		if !muroFamMet(st, len(rules), facts, kind) {
			return true
		}
	}
	return false
}

func muroFamDecide(st famState, rows []famRow, key string, index int, kind uint8, rules []holdRule, facts map[uint8]struct{}) Phase {
	rule, _ := muroFamHold(rules, kind)
	switch rule.mode {
	case holdEarlier:
		if muroFamBlocked(rows, key, index) {
			return PhaseHeld
		}
		return PhaseOpen
	case holdAny:
		if muroFamAnyBlocked(rows, key, index) {
			return PhaseHeld
		}
		return PhaseOpen
	case holdNamed:
		if muroFamNamedBlocked(st, rules, rule, rows, key, facts) {
			return PhaseHeld
		}
		return PhaseOpen
	default:
		return PhaseOpen
	}
}

func muroFamArrive(st famState, key string, kind uint8, index int, rules []holdRule, names []string) (famState, Phase, int, *FamilyError) {
	if index < 0 {
		return st, 0, -1, &FamilyError{Code: ErrIndex, Index: index, ID: -1}
	}
	if _, ok := muroFamHold(rules, kind); !ok {
		label := "kind"
		if int(kind) < len(names) {
			label = names[kind]
		}
		return st, 0, -1, famErrKind(label)
	}
	if !muroFamFresh(st.rows, key, index) {
		return st, 0, -1, famErrAt(ErrDuplicate, key, index)
	}
	if muroFamGone(st, key, index) {
		return st, 0, -1, famErrAt(ErrDeparted, key, index)
	}
	st, ferr := muroFamAdmit(st, key)
	if ferr != nil {
		return st, 0, -1, ferr
	}
	phase := muroFamDecide(st, st.rows, key, index, kind, rules, muroFamFacts(st, key))
	id := st.next
	row := famRow{
		key:      key,
		index:    index,
		id:       id,
		born:     st.tick,
		openedAt: st.tick,
		kind:     kind,
		phase:    phase,
	}
	rows := make([]famRow, 0, len(st.rows)+1)
	rows = append(rows, row)
	rows = append(rows, st.rows...)
	st.next = id + 1
	st.tick = st.tick + 1
	st.rows = rows
	return st, phase, id, nil
}

func muroFamFind(rows []famRow, id int) (famRow, bool) {
	for _, row := range rows {
		if row.id == id {
			return row, true
		}
	}
	return famRow{}, false
}

func muroFamRemove(rows []famRow, id int) []famRow {
	out := make([]famRow, 0, len(rows))
	for _, row := range rows {
		if row.id != id {
			out = append(out, row)
		}
	}
	return out
}

func muroFamSetPhase(rows []famRow, id int, phase Phase) []famRow {
	out := make([]famRow, len(rows))
	copy(out, rows)
	for i := range out {
		if out[i].id == id {
			out[i].phase = phase
		}
	}
	return out
}

func muroFamIsAny(rules []holdRule, kind uint8) bool {
	rule, ok := muroFamHold(rules, kind)
	return ok && rule.mode == holdAny
}

func muroFamIsEarlier(rules []holdRule, kind uint8) bool {
	rule, ok := muroFamHold(rules, kind)
	return ok && rule.mode == holdEarlier
}

func muroFamIsNamed(rules []holdRule, kind uint8) bool {
	rule, ok := muroFamHold(rules, kind)
	return ok && rule.mode == holdNamed
}

func muroFamCandidate(st famState, key string, rows []famRow, row famRow, rules []holdRule, facts map[uint8]struct{}) bool {
	if row.key != key || row.phase != PhaseHeld {
		return false
	}
	switch {
	case muroFamIsEarlier(rules, row.kind):
		return !muroFamBlocked(rows, row.key, row.index)
	case muroFamIsAny(rules, row.kind):
		return !muroFamAnyBlocked(rows, row.key, row.index)
	case muroFamIsNamed(rules, row.kind):
		rule, _ := muroFamHold(rules, row.kind)
		return !muroFamNamedBlocked(st, rules, rule, rows, key, facts)
	default:
		return false
	}
}

func muroFamMin(rows []famRow) famRow {
	best := rows[0]
	for _, row := range rows[1:] {
		if row.index < best.index || (row.index == best.index && row.id < best.id) {
			best = row
		}
	}
	return best
}

func muroFamOneOfAny(cands []famRow, rules []holdRule) []famRow {
	var anys, rest []famRow
	for _, row := range cands {
		if muroFamIsAny(rules, row.kind) {
			anys = append(anys, row)
		} else {
			rest = append(rest, row)
		}
	}
	if len(anys) == 0 {
		return rest
	}
	if len(rest) == 0 {
		return []famRow{muroFamMin(anys)}
	}
	return rest
}

func muroFamOpenAll(st famState, key string, rows []famRow, tick int, rules []holdRule, facts map[uint8]struct{}) ([]famRow, []famRel) {
	var cands []famRow
	for _, row := range rows {
		if muroFamCandidate(st, key, rows, row, rules, facts) {
			cands = append(cands, row)
		}
	}
	chosen := muroFamOneOfAny(cands, rules)
	ids := map[int]struct{}{}
	for _, row := range chosen {
		ids[row.id] = struct{}{}
	}
	out := make([]famRow, len(rows))
	copy(out, rows)
	for i := range out {
		if _, ok := ids[out[i].id]; ok {
			out[i].openedAt = tick
			out[i].phase = PhaseOpen
		}
	}
	sort.Slice(chosen, func(i, j int) bool {
		if chosen[i].index != chosen[j].index {
			return chosen[i].index < chosen[j].index
		}
		return chosen[i].id < chosen[j].id
	})
	rel := make([]famRel, len(chosen))
	for i, row := range chosen {
		rel[i] = famRel{id: row.id, key: row.key, kind: row.kind, index: row.index}
	}
	return out, rel
}

func muroFamRecords(st famState, rules []holdRule, kind uint8) bool {
	for _, rule := range rules {
		for _, until := range rule.until {
			if until == kind {
				return true
			}
		}
	}
	for _, step := range st.once {
		if step.until == int(kind) {
			return true
		}
	}
	return false
}

func muroFamNoteResolved(st famState, key string, kind uint8, rules []holdRule) famState {
	if !muroFamRecords(st, rules, kind) {
		return st
	}
	kinds := muroFamCopyKinds(st.kinds)
	inner := map[uint8]struct{}{}
	if kinds[key] != nil {
		for k, v := range kinds[key] {
			inner[k] = v
		}
	}
	inner[kind] = struct{}{}
	kinds[key] = inner
	st.kinds = kinds
	return st
}

func muroFamCopyKinds(kinds map[string]map[uint8]struct{}) map[string]map[uint8]struct{} {
	out := map[string]map[uint8]struct{}{}
	for key, inner := range kinds {
		cp := map[uint8]struct{}{}
		for k, v := range inner {
			cp[k] = v
		}
		out[key] = cp
	}
	return out
}

func muroFamCopyDeps(deps map[string]famDep) map[string]famDep {
	out := map[string]famDep{}
	for key, rec := range deps {
		out[key] = famDep{prefix: rec.prefix, gaps: muroFamCopyGaps(rec.gaps)}
	}
	return out
}

func muroFamCopyGaps(gaps map[int]struct{}) map[int]struct{} {
	out := map[int]struct{}{}
	for ix := range gaps {
		out[ix] = struct{}{}
	}
	return out
}

func muroFamCopyWithdrawn(in map[int]famLeft) map[int]famLeft {
	out := map[int]famLeft{}
	for id, left := range in {
		out[id] = left
	}
	return out
}

func muroFamFold(prefix int, gaps map[int]struct{}) (int, map[int]struct{}) {
	for {
		next := prefix + 1
		if _, ok := gaps[next]; !ok {
			return prefix, gaps
		}
		delete(gaps, next)
		prefix = next
	}
}

func muroFamPack(prefix, floor int, gaps map[int]struct{}) (bool, int, map[int]struct{}) {
	if prefix < floor {
		prefix = floor
	}
	kept := map[int]struct{}{}
	for ix := range gaps {
		if ix > prefix {
			kept[ix] = struct{}{}
		}
	}
	prefix, kept = muroFamFold(prefix, kept)
	if prefix <= floor && len(kept) == 0 {
		return false, 0, nil
	}
	return true, prefix, kept
}

func muroFamNoteDeparted(st famState, key string, index int) famState {
	if index <= st.floor {
		return st
	}
	prefix, gaps := muroFamRecord(st, key)
	deps := muroFamCopyDeps(st.departed)
	keep, packedP, packedG := muroFamPack(prefix, st.floor, gaps)
	if !keep {
		p, g := muroFamFold(st.floor, map[int]struct{}{index: {}})
		deps[key] = famDep{prefix: p, gaps: g}
		st.departed = deps
		return st
	}
	if index <= packedP {
		deps[key] = famDep{prefix: packedP, gaps: packedG}
		st.departed = deps
		return st
	}
	if _, ok := packedG[index]; ok {
		deps[key] = famDep{prefix: packedP, gaps: packedG}
		st.departed = deps
		return st
	}
	packedG[index] = struct{}{}
	p, g := muroFamFold(packedP, packedG)
	deps[key] = famDep{prefix: p, gaps: g}
	st.departed = deps
	return st
}

func muroFamNoteWithdrawn(st famState, row famRow) famState {
	out := muroFamCopyWithdrawn(st.withdrawn)
	out[row.id] = famLeft{key: row.key, index: row.index, kind: row.kind}
	st.withdrawn = out
	return st
}

func muroFamRelease(st famState, id int, rules []holdRule, record, revert bool) (famState, []famRel, *FamilyError) {
	row, ok := muroFamFind(st.rows, id)
	if !ok {
		return st, nil, famErrID(ErrUnknown, id)
	}
	depart := true
	if record && revert {
		st.rows = muroFamSetPhase(st.rows, id, PhaseResolved)
		depart = false
	} else {
		st.rows = muroFamRemove(st.rows, id)
	}
	if record {
		st = muroFamNoteResolved(st, row.key, row.kind, rules)
	}
	facts := muroFamFacts(st, row.key)
	var rel []famRel
	st.rows, rel = muroFamOpenAll(st, row.key, st.rows, st.tick, rules, facts)
	st.tick = st.tick + 1
	if depart {
		st = muroFamNoteDeparted(st, row.key, row.index)
		if !record && revert {
			st = muroFamNoteWithdrawn(st, row)
		}
	}
	st, more := muroFamOpenReady(st, len(rules))
	return st, append(rel, more...), nil
}

func muroFamResolve(st famState, id int, rules []holdRule, revert bool) (famState, []famRel, *FamilyError) {
	if id >= 0 && id < len(st.once) {
		return muroFamResolveOnce(st, id, rules)
	}
	row, ok := muroFamFind(st.rows, id)
	if !ok {
		return st, nil, famErrID(ErrUnknown, id)
	}
	switch row.phase {
	case PhaseHeld:
		return st, nil, famErrID(ErrHeld, id)
	case PhaseResolved:
		return st, nil, famErrID(ErrResolved, id)
	case PhaseOpen:
		return muroFamRelease(st, id, rules, true, revert)
	default:
		return st, nil, famErr(ErrBadState)
	}
}

func muroFamLeft(st famState, id int) bool {
	return id >= 0 && id < st.next
}

func muroFamWithdraw(st famState, id int, rules []holdRule, revert bool) (famState, []famRel, *FamilyError) {
	row, ok := muroFamFind(st.rows, id)
	if !ok {
		if muroFamLeft(st, id) {
			return st, nil, famErrID(ErrResolved, id)
		}
		return st, nil, famErrID(ErrUnknown, id)
	}
	switch row.phase {
	case PhaseOpen:
		return st, nil, famErrID(ErrOpened, id)
	case PhaseResolved:
		return st, nil, famErrID(ErrResolved, id)
	case PhaseHeld:
		return muroFamRelease(st, id, rules, false, revert)
	default:
		return st, nil, famErr(ErrBadState)
	}
}

func muroFamLivePairs(rows []famRow, want uint8) [][2]int {
	var hits [][2]int
	for _, row := range rows {
		if row.kind == want && (row.phase == PhaseOpen || row.phase == PhaseHeld) {
			hits = append(hits, [2]int{row.index, row.id})
		}
	}
	sort.Slice(hits, func(i, j int) bool {
		if hits[i][0] != hits[j][0] {
			return hits[i][0] < hits[j][0]
		}
		return hits[i][1] < hits[j][1]
	})
	return hits
}

func muroFamUntilFamily(rules []holdRule) bool {
	for _, rule := range rules {
		if len(rule.until) > 0 {
			return true
		}
	}
	return false
}

func muroFamClassic(rows []famRow, key string, index int, mode uint8) ([]uint8, []int, bool) {
	var hits []famRow
	for _, row := range rows {
		if row.key != key {
			continue
		}
		switch mode {
		case holdEarlier:
			if row.index < index && (row.phase == PhaseOpen || row.phase == PhaseHeld) {
				hits = append(hits, row)
			}
		case holdAny:
			if row.index != index && row.phase == PhaseOpen {
				hits = append(hits, row)
			}
		}
	}
	sort.Slice(hits, func(i, j int) bool {
		if hits[i].index != hits[j].index {
			return hits[i].index < hits[j].index
		}
		return hits[i].id < hits[j].id
	})
	var kinds []uint8
	var ids []int
	seen := map[uint8]struct{}{}
	for _, row := range hits {
		if _, ok := seen[row.kind]; !ok {
			seen[row.kind] = struct{}{}
			kinds = append(kinds, row.kind)
		}
		ids = append(ids, row.id)
	}
	return kinds, ids, true
}

func muroFamNamedHits(st famState, rows []famRow, row famRow, rule holdRule, rules []holdRule) ([]uint8, []int, bool) {
	var keyRows []famRow
	for _, other := range rows {
		if other.key == row.key {
			keyRows = append(keyRows, other)
		}
	}
	var kinds []uint8
	var pairs [][2]int
	for _, kind := range rule.while {
		hits := muroFamLivePairs(keyRows, kind)
		if len(hits) > 0 {
			kinds = append(kinds, kind)
			pairs = append(pairs, hits...)
		}
	}
	if muroFamUntilFamily(rules) {
		facts := muroFamFacts(st, row.key)
		listed := map[uint8]struct{}{}
		for _, kind := range kinds {
			listed[kind] = struct{}{}
		}
		for _, kind := range rule.until {
			if muroFamMet(st, len(rules), facts, kind) {
				continue
			}
			if _, already := listed[kind]; already {
				continue
			}
			kinds = append(kinds, kind)
			listed[kind] = struct{}{}
			pairs = append(pairs, muroFamLivePairs(keyRows, kind)...)
		}
	}
	sort.Slice(pairs, func(i, j int) bool {
		if pairs[i][0] != pairs[j][0] {
			return pairs[i][0] < pairs[j][0]
		}
		return pairs[i][1] < pairs[j][1]
	})
	var ids []int
	seen := map[int]struct{}{}
	for _, pair := range pairs {
		if _, ok := seen[pair[1]]; ok {
			continue
		}
		seen[pair[1]] = struct{}{}
		ids = append(ids, pair[1])
	}
	return kinds, ids, true
}

func muroFamWaiting(st famState, id int, rules []holdRule, names []string) ([]string, []int, *FamilyError) {
	if id >= 0 && id < len(st.once) {
		step := st.once[id]
		switch step.phase {
		case PhaseOpen:
			return nil, nil, famErrID(ErrOpened, id)
		case PhaseResolved:
			return nil, nil, famErrID(ErrResolved, id)
		case PhaseHeld:
			label := ""
			if step.until >= 0 && step.until < len(names) {
				label = names[step.until]
			}
			return []string{label}, []int{}, nil
		default:
			return nil, nil, famErr(ErrBadState)
		}
	}
	row, ok := muroFamFind(st.rows, id)
	if !ok {
		return nil, nil, famErrID(ErrUnknown, id)
	}
	switch row.phase {
	case PhaseOpen:
		return nil, nil, famErrID(ErrOpened, id)
	case PhaseResolved:
		return nil, nil, famErrID(ErrUnknown, id)
	case PhaseHeld:
		rule, good := muroFamHold(rules, row.kind)
		if !good {
			return nil, nil, famErr(ErrBadState)
		}
		var kindIDs []uint8
		var ids []int
		switch rule.mode {
		case holdEarlier:
			kindIDs, ids, _ = muroFamClassic(st.rows, row.key, row.index, holdEarlier)
		case holdAny:
			kindIDs, ids, _ = muroFamClassic(st.rows, row.key, row.index, holdAny)
		case holdNamed:
			kindIDs, ids, _ = muroFamNamedHits(st, st.rows, row, rule, rules)
		default:
			return nil, nil, famErr(ErrBadState)
		}
		if len(kindIDs) == 0 && len(ids) == 0 {
			return nil, nil, famErr(ErrBadState)
		}
		labels := make([]string, len(kindIDs))
		for i, kind := range kindIDs {
			if int(kind) < len(names) {
				labels[i] = names[kind]
			}
		}
		return labels, ids, nil
	default:
		return nil, nil, famErr(ErrBadState)
	}
}

func muroFamSnapshot(st famState, rules []holdRule, names []string, marked bool) ([]SnapshotRow, *FamilyError) {
	seen := map[int]struct{}{}
	out := []SnapshotRow{}
	for i, step := range st.once {
		phase, ok := muroFamSnapshotPhase(step.phase, true)
		if !ok || len(rules)+i >= len(names) {
			return nil, famErr(ErrBadState)
		}
		seen[i] = struct{}{}
		item := SnapshotRow{ID: i, Key: "once", Kind: names[len(rules)+i], Index: 0, Phase: phase, Once: true}
		if step.phase == PhaseHeld {
			item.WaitingOn = &SnapshotWait{Kinds: []string{}, IDs: []int{}, Closed: st.closed, Keys: muroFamOnceKeys(st, step.until)}
		}
		out = append(out, item)
	}
	for _, row := range st.rows {
		phase, ok := muroFamSnapshotPhase(row.phase, marked)
		if !ok || row.index < 0 || row.id < 0 || row.id >= st.next || int(row.kind) >= len(names) {
			return nil, famErr(ErrBadState)
		}
		if _, dup := seen[row.id]; dup {
			return nil, famErr(ErrBadState)
		}
		seen[row.id] = struct{}{}
		item := SnapshotRow{
			ID:    row.id,
			Key:   row.key,
			Kind:  names[row.kind],
			Index: row.index,
			Phase: phase,
		}
		if row.phase == PhaseHeld {
			kinds, ids, ferr := muroFamWaiting(st, row.id, rules, names)
			if ferr != nil {
				return nil, famErr(ErrBadState)
			}
			if kinds == nil {
				kinds = []string{}
			}
			if ids == nil {
				ids = []int{}
			}
			item.WaitingOn = &SnapshotWait{Kinds: kinds, IDs: ids}
		}
		out = append(out, item)
	}
	for id, left := range st.withdrawn {
		if id < 0 || id >= st.next || left.index < 0 || int(left.kind) >= len(names) {
			return nil, famErr(ErrBadState)
		}
		if _, dup := seen[id]; dup {
			return nil, famErr(ErrBadState)
		}
		seen[id] = struct{}{}
		out = append(out, SnapshotRow{
			ID:    id,
			Key:   left.key,
			Kind:  names[left.kind],
			Index: left.index,
			Phase: "withdrawn",
		})
	}
	sort.Slice(out, func(i, j int) bool { return out[i].ID < out[j].ID })
	return out, nil
}

func muroFamSnapshotPhase(phase Phase, marked bool) (string, bool) {
	switch phase {
	case PhaseOpen:
		return "open", true
	case PhaseHeld:
		return "held", true
	case PhaseResolved:
		if marked {
			return "resolved", true
		}
		return "", false
	default:
		return "", false
	}
}

func muroFamSkip(st famState, key string, index int) (famState, *FamilyError) {
	if index < 0 {
		return st, &FamilyError{Code: ErrIndex, Index: index, ID: -1}
	}
	if !muroFamFresh(st.rows, key, index) {
		return st, famErrAt(ErrDuplicate, key, index)
	}
	if index <= st.floor {
		return st, nil
	}
	return muroFamNoteDeparted(st, key, index), nil
}

func muroFamLiveKey(rows []famRow, key string) bool {
	for _, row := range rows {
		if row.key == key && row.phase != PhaseResolved {
			return true
		}
	}
	return false
}

func muroFamDropKey(st famState, key string) (famState, *FamilyError) {
	next, _, ferr := muroFamDropKeyOnce(st, key, 0)
	return next, ferr
}

// muroFamDropKeyOnce is muroFamDropKey for a family with a held once step.
// Dropping the last key that had not resolved the step's kind can open it.
// A step that is open or resolved freezes the key set, and the call is then a
// no-op that does not read the rows.
func muroFamDropKeyOnce(st famState, key string, nk int) (famState, []famRel, *FamilyError) {
	if muroFamFrozen(st) {
		return st, nil, nil
	}
	if muroFamLiveKey(st.rows, key) {
		return st, nil, &FamilyError{Code: ErrLive, Key: key, Index: -1, ID: -1}
	}
	if st.departed != nil {
		deps := muroFamCopyDeps(st.departed)
		delete(deps, key)
		st.departed = deps
	}
	if st.kinds != nil {
		kinds := muroFamCopyKinds(st.kinds)
		delete(kinds, key)
		st.kinds = kinds
	}
	var keep []famRow
	for _, row := range st.rows {
		if row.key == key && row.phase == PhaseResolved {
			continue
		}
		keep = append(keep, row)
	}
	st.rows = keep
	if st.withdrawn != nil {
		out := map[int]famLeft{}
		for id, left := range st.withdrawn {
			if left.key != key {
				out[id] = left
			}
		}
		st.withdrawn = out
	}
	if _, ok := st.members[key]; ok {
		members := map[string]struct{}{}
		for member := range st.members {
			if member != key {
				members[member] = struct{}{}
			}
		}
		st.members = members
	}
	st, rel := muroFamOpenReady(st, nk)
	return st, rel, nil
}

func muroFamDropFact(st famState, key string, kind uint8) famState {
	if st.kinds == nil {
		return st
	}
	for _, row := range st.rows {
		if row.key == key && row.kind == kind && row.phase == PhaseResolved {
			return st
		}
	}
	kinds := muroFamCopyKinds(st.kinds)
	inner := kinds[key]
	if inner == nil {
		delete(kinds, key)
		st.kinds = kinds
		return st
	}
	delete(inner, kind)
	if len(inner) == 0 {
		delete(kinds, key)
	} else {
		kinds[key] = inner
	}
	st.kinds = kinds
	return st
}

func muroFamSkipBelow(st famState, index int) (famState, *FamilyError) {
	if index < 0 {
		return st, &FamilyError{Code: ErrIndex, Index: index, ID: -1}
	}
	if index <= st.floor {
		return st, nil
	}
	deps := map[string]famDep{}
	keys := make([]string, 0, len(st.departed))
	for key := range st.departed {
		keys = append(keys, key)
	}
	sort.Strings(keys)
	for _, key := range keys {
		rec := st.departed[key]
		keep, prefix, gaps := muroFamPack(rec.prefix, index, rec.gaps)
		if keep {
			deps[key] = famDep{prefix: prefix, gaps: gaps}
		}
	}
	st.departed = deps
	st.floor = index
	if st.withdrawn != nil {
		out := map[int]famLeft{}
		for id, left := range st.withdrawn {
			if left.index > index {
				out[id] = left
			}
		}
		st.withdrawn = out
	}
	var drop []famRow
	var keepRows []famRow
	for _, row := range st.rows {
		if row.phase == PhaseResolved && row.index <= index {
			drop = append(drop, row)
			continue
		}
		keepRows = append(keepRows, row)
	}
	if len(drop) > 0 {
		st.rows = keepRows
		for _, row := range drop {
			st = muroFamDropFact(st, row.key, row.kind)
		}
	}
	return st, nil
}

func muroFamBehind(target, other famRow, rules []holdRule) bool {
	if other.key != target.key || other.id == target.id {
		return false
	}
	if other.phase != PhaseOpen && other.phase != PhaseResolved {
		return false
	}
	rule, ok := muroFamHold(rules, other.kind)
	if !ok {
		return false
	}
	switch rule.mode {
	case holdNever:
		return false
	case holdEarlier, holdAny:
		return other.index > target.index
	case holdNamed:
		for _, kind := range rule.while {
			if kind == target.kind {
				return true
			}
		}
		for _, kind := range rule.until {
			if kind == target.kind {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func muroFamBlockers(rows []famRow, target famRow, rules []holdRule) []int {
	type hit struct {
		index int
		id    int
	}
	var hits []hit
	for _, other := range rows {
		if muroFamBehind(target, other, rules) {
			hits = append(hits, hit{index: other.index, id: other.id})
		}
	}
	sort.Slice(hits, func(i, j int) bool {
		if hits[i].index != hits[j].index {
			return hits[i].index < hits[j].index
		}
		return hits[i].id < hits[j].id
	})
	ids := make([]int, len(hits))
	for i, h := range hits {
		ids[i] = h.id
	}
	return ids
}

func muroFamWithdrawn(st famState, id int) bool {
	if st.withdrawn == nil {
		return false
	}
	_, ok := st.withdrawn[id]
	return ok
}

func muroFamRevert(st famState, id int, rules []holdRule, marked bool) (famState, *FamilyError) {
	if !marked {
		return st, famErr(ErrUnmarked)
	}
	if id >= 0 && id < len(st.once) && st.once[id].until < 0 {
		return muroFamRevertOnce(st, id, rules)
	}
	row, ok := muroFamFind(st.rows, id)
	if !ok {
		if !muroFamLeft(st, id) {
			return st, famErrID(ErrUnknown, id)
		}
		if muroFamWithdrawn(st, id) {
			return st, famErrID(ErrWithdrawn, id)
		}
		return st, famErrID(ErrUnknown, id)
	}
	switch row.phase {
	case PhaseOpen:
		return st, famErrID(ErrOpened, id)
	case PhaseHeld:
		return st, famErrID(ErrHeld, id)
	case PhaseResolved:
		locks := append(muroFamOnceLocks(st, row.kind), muroFamBlockers(st.rows, row, rules)...)
		if len(locks) > 0 {
			return st, famErrIDs(ErrHeldBy, locks)
		}
		st.rows = muroFamSetPhase(st.rows, row.id, PhaseOpen)
		st.tick = st.tick + 1
		st = muroFamDropFact(st, row.key, row.kind)
		return st, nil
	default:
		return st, famErr(ErrBadState)
	}
}

func muroFamRerun(st famState, id int) (famState, *FamilyError) {
	row, ok := muroFamFind(st.rows, id)
	if !ok {
		return st, famErrID(ErrUnknown, id)
	}
	switch row.phase {
	case PhaseHeld:
		return st, famErrID(ErrHeld, id)
	case PhaseResolved:
		return st, famErrID(ErrResolved, id)
	case PhaseOpen:
		return st, nil
	default:
		return st, famErr(ErrBadState)
	}
}

func muroFamLive(st famState, id int) (Phase, string, uint8, *FamilyError) {
	row, ok := muroFamFind(st.rows, id)
	if !ok {
		return 0, "", 0, famErrID(ErrUnknown, id)
	}
	switch row.phase {
	case PhaseResolved:
		return 0, "", 0, famErrID(ErrResolved, id)
	case PhaseOpen, PhaseHeld:
		return row.phase, row.key, row.kind, nil
	default:
		return 0, "", 0, famErr(ErrBadState)
	}
}

func muroFamView(st famState, names []string) []Row {
	out := make([]Row, len(st.rows))
	for i, row := range st.rows {
		kind := ""
		if int(row.kind) < len(names) {
			kind = names[row.kind]
		}
		out[i] = Row{Key: row.key, Index: row.index, ID: row.id, Kind: kind, Phase: row.phase}
	}
	sort.Slice(out, func(i, j int) bool {
		if out[i].Key != out[j].Key {
			return out[i].Key < out[j].Key
		}
		if out[i].Index != out[j].Index {
			return out[i].Index < out[j].Index
		}
		return out[i].ID < out[j].ID
	})
	return out
}

func muroFamGaps(gaps map[int]struct{}) []int {
	out := make([]int, 0, len(gaps))
	for ix := range gaps {
		out = append(out, ix)
	}
	sort.Ints(out)
	return out
}

func muroFamReleased(rel []famRel, names []string) []Released {
	out := make([]Released, len(rel))
	for i, row := range rel {
		kind := ""
		if int(row.kind) < len(names) {
			kind = names[row.kind]
		}
		out[i] = Released{ID: row.id, Key: row.key, Kind: kind, Once: row.once}
	}
	return out
}

func muroFamReady(st famState) *FamilyError {
	if !st.ready || st.floor < -1 {
		return famErr(ErrBadState)
	}
	return nil
}

// muroFamAdmit records a key as a member of a family that has a once step.
// A known member may arrive after the key set is closed. A new key may not.
func muroFamAdmit(st famState, key string) (famState, *FamilyError) {
	if len(st.once) == 0 {
		return st, nil
	}
	if _, ok := st.members[key]; ok {
		return st, nil
	}
	if st.closed {
		return st, &FamilyError{Code: ErrClosed, Key: key, Index: -1, ID: -1}
	}
	members := make(map[string]struct{}, len(st.members)+1)
	for member := range st.members {
		members[member] = struct{}{}
	}
	members[key] = struct{}{}
	st.members = members
	return st, nil
}

// muroFamFrozen is true once a once step with a hold is open or resolved.
func muroFamFrozen(st famState) bool {
	for _, step := range st.once {
		if step.until >= 0 && (step.phase == PhaseOpen || step.phase == PhaseResolved) {
			return true
		}
	}
	return false
}

func muroFamMemberDone(st famState, key string, kind int) bool {
	if _, ok := st.kinds[key][uint8(kind)]; ok {
		return true
	}
	for _, row := range st.rows {
		if row.key == key && int(row.kind) == kind && row.phase == PhaseResolved {
			return true
		}
	}
	return false
}

// muroFamOnceKeys lists the member keys that have not resolved kind, sorted.
func muroFamOnceKeys(st famState, kind int) []string {
	keys := []string{}
	for key := range st.members {
		if !muroFamMemberDone(st, key, kind) {
			keys = append(keys, key)
		}
	}
	sort.Strings(keys)
	return keys
}

func muroFamSetOnce(once []famOnce, id int, phase Phase) []famOnce {
	out := make([]famOnce, len(once))
	copy(out, once)
	out[id].phase = phase
	return out
}

// muroFamOpenReady opens every held once step whose key set is closed and
// whose kind every member has resolved. There is no reopen.
func muroFamOpenReady(st famState, nk int) (famState, []famRel) {
	if !st.closed {
		return st, nil
	}
	var ready []int
	for i, step := range st.once {
		if step.phase == PhaseHeld && len(muroFamOnceKeys(st, step.until)) == 0 {
			ready = append(ready, i)
		}
	}
	if len(ready) == 0 {
		return st, nil
	}
	once := make([]famOnce, len(st.once))
	copy(once, st.once)
	rel := make([]famRel, len(ready))
	for n, i := range ready {
		once[i].phase = PhaseOpen
		rel[n] = famRel{id: i, key: "once", kind: uint8(nk + i), index: 0, once: true}
	}
	st.once = once
	st.tick = st.tick + 1
	return st, rel
}

func muroFamCloseKeys(st famState, nk int) (famState, []famRel, *FamilyError) {
	if st.closed {
		return st, nil, nil
	}
	st.closed = true
	st, rel := muroFamOpenReady(st, nk)
	return st, rel, nil
}

// muroFamResolveOnce resolves an open once step. Rows held on it open in
// this same call, key by key in sorted order. The step is not in the list.
func muroFamResolveOnce(st famState, id int, rules []holdRule) (famState, []famRel, *FamilyError) {
	switch st.once[id].phase {
	case PhaseHeld:
		return st, nil, famErrID(ErrHeld, id)
	case PhaseResolved:
		return st, nil, famErrID(ErrResolved, id)
	case PhaseOpen:
		st.once = muroFamSetOnce(st.once, id, PhaseResolved)
		seen := map[string]struct{}{}
		var keys []string
		for _, row := range st.rows {
			if _, ok := seen[row.key]; !ok {
				seen[row.key] = struct{}{}
				keys = append(keys, row.key)
			}
		}
		sort.Strings(keys)
		rows := st.rows
		var rel []famRel
		for _, key := range keys {
			var more []famRel
			rows, more = muroFamOpenAll(st, key, rows, st.tick, rules, muroFamFacts(st, key))
			rel = append(rel, more...)
		}
		st.rows = rows
		st.tick = st.tick + 1
		return st, rel, nil
	default:
		return st, nil, famErr(ErrBadState)
	}
}

func muroFamWaitingOnce(st famState, id int) (bool, []string, *FamilyError) {
	if id < 0 || id >= len(st.once) {
		return false, nil, famErrID(ErrUnknown, id)
	}
	step := st.once[id]
	switch step.phase {
	case PhaseOpen:
		return false, nil, famErrID(ErrOpened, id)
	case PhaseResolved:
		return false, nil, famErrID(ErrResolved, id)
	case PhaseHeld:
		return st.closed, muroFamOnceKeys(st, step.until), nil
	default:
		return false, nil, famErr(ErrBadState)
	}
}

// muroFamOnceNever is true for a resolved once step with no hold that is
// marked never reverted.
func muroFamOnceNever(st famState, id int) bool {
	if id < 0 || id >= len(st.once) {
		return false
	}
	step := st.once[id]
	return step.until < 0 && step.never && step.phase == PhaseResolved
}

// muroFamRevertOnce reopens a resolved once step with no hold. A row of any
// key that waits until the step, and is open or resolved, refuses it.
func muroFamRevertOnce(st famState, id int, rules []holdRule) (famState, *FamilyError) {
	switch st.once[id].phase {
	case PhaseOpen:
		return st, famErrID(ErrOpened, id)
	case PhaseResolved:
		name := uint8(len(rules) + id)
		var ids []int
		for _, row := range st.rows {
			if row.phase != PhaseOpen && row.phase != PhaseResolved {
				continue
			}
			rule, ok := muroFamHold(rules, row.kind)
			if !ok || rule.mode != holdNamed {
				continue
			}
			for _, until := range rule.until {
				if until == name {
					ids = append(ids, row.id)
					break
				}
			}
		}
		if len(ids) > 0 {
			sort.Ints(ids)
			return st, famErrIDs(ErrHeldBy, ids)
		}
		st.once = muroFamSetOnce(st.once, id, PhaseOpen)
		st.tick = st.tick + 1
		return st, nil
	default:
		return st, famErr(ErrBadState)
	}
}

// muroFamOnceLocks lists the once steps held on kind that are open or resolved.
func muroFamOnceLocks(st famState, kind uint8) []int {
	ids := []int{}
	for i, step := range st.once {
		if step.until == int(kind) && (step.phase == PhaseOpen || step.phase == PhaseResolved) {
			ids = append(ids, i)
		}
	}
	return ids
}
