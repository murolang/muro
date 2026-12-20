---
title: Host representations
slug: repr
order: 15
summary: A repr states the host shape of a data type. Emit writes strict decode and encode, including interned names, maps keyed by data, and an opt-in fallback.
---

# Host representations

In brief: a `repr` states how a data type looks in the host. `mix muro.emit` writes `decode_<type>/1`, `decode_<type>/2`, and `encode_<type>/2` next to the run functions. Decode is total and strict, and it returns the value together with one name table. An ambiguous repr is refused at `mix muro.check`, and the error names the two constructors.

A host calls decode, then the proved function, then encode. The translation is the statement in the book, not a function written beside it. One decode shape covers every type, so a host does not have to know which types contain names.

`repr` is host-side. It is not a kernel term, it has no Agda rule, and it never enters a run image. `Muro.Repr` checks it and emits it. JavaScript emit writes `decode_<type>` and `encode_<type>` beside the runs. Decode returns `{ok: {value, table}}` or `{error: {path, reason}}`. Encode returns `{ok: wire}` or `{error}`. Neither throws. Go writes `Decode<T>` and `Encode<T>` beside the runs ([Go](go.md#host-representations)). Rust, Zig, asm, OTP, and `--node` ignore it. C writes no codec. A session payload whose type has a `repr` is refused. `else` does not change `Muro.Check` or the kernel.

The books are `examples/repr.muro` and `examples/repr_names.muro`.

## Syntax

`repr` is a keyword only in `repr Name :=`. A constructor `repr : Box` and `def repr : run Nat := 0` stay names. The words `boolean`, `string`, `integer`, `nil`, `list`, `optional`, `nullable`, `tuple`, `map`, `open`, `interned`, `map_of`, `else`, `timestamp`, `minutes`, `decimal`, and `signed` are keywords only inside a repr body. A type with one of those names cannot be named in a shape. `string` is a standalone shape for `String`, and also appears in `interned string`, `integer string`, `decimal string`, and `signed string`. `wide` and `to` are keywords only as the bound of a number shape. `rounded` is a keyword only after the scale of `decimal`. Outside a repr body, `string`, `interned`, `map_of`, `else`, `timestamp`, `minutes`, `decimal`, `signed`, `wide`, `to`, and `rounded` are ordinary names: `def else`, `def string`, `def timestamp`, `def decimal`, `def signed`, `def wide`, `def to`, `def rounded`, a constructor `interned`, and `data map_of` are definitions.

```
repr       ::= "repr" ident ":=" (shape | variant ("|" variant)*)
variant    ::= ident "=>" shape
shape      ::= tight ("else" fallback)*
tight      ::= "boolean" | "string" | number | "nil" | atom-lit | string-lit
             | "timestamp" | "timestamp" "minutes"
             | "interned" "string"
             | ident
             | "list" tight | "optional" tight | "nullable" tight
             | "map_of" tight "=>" tight
             | "tuple" "{" [shape ("," shape)*] "}"
             | "map" ["open"] "{" [entry ("," entry)*] "}"
             | "(" shape ")"
number     ::= ("integer" | "signed") ["string"] bound
             | ("decimal" | "signed" "decimal") "string" scale bound
             | ("decimal" | "signed" "decimal") scale ["rounded"] bound
bound      ::= ["wide" | "to" numeral]
scale      ::= numeral
fallback   ::= numeral | ident
entry      ::= (string-lit | atom-lit) "=>" shape
```

`else` binds looser than `list`, `optional`, `nullable`, and `map_of`. `list boolean else false` is a fallback on the whole list. Write the parentheses you mean: `optional (boolean else false)`. A parenthesised shape is that shape. It adds no node.

`nil =>` at the start of a variant names the constructor `nil`. Anywhere else `nil` is the host nil. A string is the import string: no escapes, no newline, no `"` inside. An atom literal is `:name`.

```
repr Bool  := boolean
repr Entry := map { "id" => integer, "enabled" => optional Bool }
repr Key   := wild => "*" | named => interned string
repr Template := map_of Key => list Entry
```

The subject is a declared `data` type with no parameters and no indices, `Nat`, or `String`. One repr per type. A second one is `duplicate repr`, and the error names both lines.

## Vocabulary

| Shape | Host value | Muro value |
| --- | --- | --- |
| `boolean` | `true` / `false` | `:true` / `:false` |
| `string` | a valid UTF-8 binary | `String`, the same string |
| `integer` | a non-negative integer | `Nat`, the same integer |
| `integer string` | a string of decimal digits | `Nat`, that integer |
| `integer wide` | a non-negative integer, with no cap | `Nat`, the same integer |
| `integer to N` | a non-negative integer up to `N` | `Nat`, the same integer |
| `decimal s` | a number or a decimal string | `Nat`, units of one over 10^s |
| `decimal s rounded` | the same host values; a number is rounded to `s` places | the same |
| `decimal string s` | a decimal string | the same |
| `signed` | the number shape after it, with a sign | the first constructor when negative, the second otherwise |
| `timestamp` | an ISO-8601 string with an offset | `Nat`, seconds since the Unix epoch |
| `timestamp minutes` | the same string | `Nat`, minutes since the Unix epoch |
| `nil` | `nil` | the constructor the shape is bound to |
| `:circle` | the atom `:circle` | that constructor, or a fixed tag |
| `"circle"` | the string `"circle"` | that constructor, or a fixed tag |
| `interned string` | a UTF-8 binary, of any length including empty | the name's index, as `Nat` or as a binary numeral |
| `Entry` | that type's host shape | that type's Muro value |
| `list S` | a proper list | the list-like type's own constructors |
| `nullable S` | `nil` or `S` | the maybe-like type's nullary constructor, or its one field |
| `optional S` | a missing map key, or `S` | the same, and only as a map entry |
| `tuple {…}` | a tuple of that arity | one constructor's fields |
| `map {…}` | a map with those keys | one constructor's fields |
| `map_of K => V` | a map whose keys are data | a list of pairs, or of a two-field record, sorted by the wire key |
| `S else v` | `S`, or a present value `S` rejects at this position | the value `S` decoded, or the fallback |

`boolean` is valid only for a type with exactly two constructors, both nullary, named `true` and `false`. Any other pair is a choice: `on => :true | off => :false`. The refusal says so.

`integer` is valid for `Nat`: a field of type `Nat`, or `repr Nat := integer`. A bare name `Nat` in a shape means `integer`. `string` is valid for `String`: a field of type `String`, or `repr String := string`. A bare name `String` in a shape means `string`. `timestamp`, `timestamp minutes`, `integer string`, `integer wide`, `integer to N`, `decimal`, `decimal rounded`, and `decimal string` are valid for the same `Nat`. `signed` is valid for a type with two constructors that each take one `Nat`, not for `Nat` itself. `repr Nat := timestamp` is that codec for the whole type. The number shapes are [Decimals, wide integers, and signs](#decimals-wide-integers-and-signs).

A bare name other than `Nat` or `String` is a type that has its own repr. A reference to a type with no repr is refused, and the error names the type. A type may refer to itself, and two types may refer to each other. Decoding terminates because the input is finite, but only after a shape has matched a host class. `repr Loop := Loop` is refused: a cycle of bare names would decode the same term forever. The message says the repr must match nil, a boolean, an integer, a literal, a list, a tuple, or a map before it refers to itself. `string`, `interned string`, `map_of`, `timestamp`, `timestamp minutes`, `integer string`, `decimal`, `decimal rounded`, `decimal string`, `integer wide`, and `signed` consume a host value, so they break such a cycle the way a list does.

`list S` is valid for a field whose type is list-like, by shape rather than by name: one parameter, exactly two constructors, one nullary, one with two fields, the first of the parameter's type and the second the type applied to that parameter. The emitted code uses that type's constructor names. `S` is the element. An improper list is `{:not_list, v}`.

`optional S` and `nullable S` are valid for a field whose type is maybe-like: one parameter, exactly two constructors, one nullary, one with a single field of the parameter's type. The emitted code uses that type's constructor names. `optional` anywhere but a map entry is refused, and the message says to use `nullable`.

## Fields

A `tuple` or a `map` is the whole body of a single-constructor repr, or the shape after `ctor =>`. A constant component (`nil`, an atom literal, a string literal) is a tag: decode checks it, encode emits it, and it consumes no field. Every other component binds the constructor's fields in declaration order, apart from an evidence field of the form below, which binds nothing. The number of binding components must equal the number of fields that bind a host key. The error names the constructor and both counts.

A component must suit the field. `integer`, `integer wide`, `integer to N`, `integer string`, `timestamp`, `timestamp minutes`, `decimal`, `decimal rounded`, and `decimal string` suit `Nat`. `string` suits `String`. `signed` suits a field whose type has two constructors that each take one `Nat`. `boolean` suits the `true` / `false` type. A type name suits a field of that type. `list`, `optional`, and `nullable` suit a list-like or maybe-like field. `interned string`, `map_of`, and `else` have their own suits, below. A mismatch names the constructor, the field index, and the type.

Do not nest a `tuple`, a `map`, or a choice inside a component. Name another type and give that type a repr. `map_of K => V` compiles `K` and `V` with the same rule, so a nested tuple, map, or choice inside them is refused the same way.

A single-constructor type with a bare shape (not a tuple, a map, or a choice) is a newtype: exactly one field, unwrapped. In a choice, a constructor with exactly one field may also be unwrapped (`named => interned string`). A `tuple` or `map` after `ctor =>` always wraps every field. A nullary constructor's shape is a constant. `repr Template := map_of Key => list Entry` is that newtype rule when `Template` has one constructor whose field is such a list. It needs no special case.

A choice names every constructor of the type exactly once. A missing, unknown, or repeated constructor is refused, and the error names it.

## Evidence fields

An evidence field of a constructor binds no host key when its type is one of the decidable constraint shapes below, written directly or through a `spec` helper that unfolds to one. Both non-erased (`Π (ord : …)`) and erased (`Π (- ord : …)`) evidence fields are checked on decode and omitted on encode. An erased evidence field takes no slot in the runtime value on any backend, and a `run` can also construct the value after `compare` / `compare-sound` using a convoy `match` whose motive takes `Π (- h : CompareAt a b o) → …`.

The supported constraint shapes are:

- **Inequalities (`Le a b` from `std:le.muro`).** Each of `a` and `b` is a numeral (closed `0`, closed decimal, or closed `suc` chain), an earlier `Nat` field of that same constructor, a `suc` chain over an earlier `Nat` field, a `Nat` binder opened by a constructor `match` below (the magnitude of a `signed` number, the field of a newtype, or the payload of `Maybe Nat`), or `strLen` of an earlier `String` field (or of a string literal), optionally wrapped in `suc`. Both ends may be earlier fields. A local definition named `Le` is not recognised as a constraint. An evidence field whose type is such a local `Le a b` is refused at `mix muro.check` with a message that names the field and says a local definition named `Le` is not recognised as a constraint, instead of a field-count mismatch or the unsupported match message. So does an end that is a computed term such as `Le (suc (plus 0 n)) 5`, or an erased `Nat` field.
  - **Numeric scales.** Comparing two fields whose repr shapes carry different numeric units (`decimal s1` vs `decimal s2`, `decimal s` vs `integer`, or `timestamp` vs `timestamp minutes`, including under `nullable` or `optional`) is refused at `mix muro.check` (`use the same scale on both fields`). Two fields with the same scale are compared in that unit. A numeral literal compared with a `decimal s` field is in scaled units (10^-s).
- **Constructor `match`.** A `match` whose scrutinee is an earlier field of the same constructor, and whose arms are constraints, `Unit`, or `Empty`. The scrutinee's decoded value is a constructor Elixir, JavaScript, Go, and Python can tell apart:
  - a `signed` number, whose one field is the `Nat` magnitude, so an arm may be `Le` on that magnitude;
  - `boolean`;
  - an enum `repr`, a choice of constant arms;
  - `nullable` or `optional` of any of those, and of `Nat` or `String`, including a nested `match` on the `just` payload;
  - another data type with no parameters and no indices whose fields are `Nat`, `String`, or one of those shapes, including a newtype (`repr Wrap := integer` decodes to the `wrap` constructor, and the arm binds that `Nat`).
  `Maybe Nat` and `Maybe String` are this rule. A `spec` helper such as `Ok x` unfolds to the `match`. Decode selects the arm for the value's constructor. `Empty`, or an arm whose constraint does not hold, is the constraint error. Encode drops the field. A `match` on a value the repr cannot discriminate, such as a recursive type, a type with parameters that is not maybe-like, a constructor with an erased field, or an arm that is not itself a constraint, is refused at `mix muro.check`. The message names the evidence field and says the match evidence field is not supported. It is not a field-count mismatch. A `match` on `Nat`, including a nested `match` on the `Nat` payload opened by an outer `match` on `Maybe Nat`, is refused the same way, with the same message naming the evidence field. A local definition named `Le` is not a `match`; see the inequality rule above.
- **Disjunctions (`Or` / `Either` / `⊎`).** Any declared two-parameter, two-constructor sum type (`left : A → Or A B`, `right : B → Or A B`) whose arms are constraints or `Unit`. Decode tests the left arm first; when neither holds, decode fails with the constraint error.
- **Text constraints over `String` fields (`string` shape).** In addition to `strLen` inside `Le`:
  - String equality and inequality: `{a ≡ b : String}`, `{strEq a b ≡ wtrue : WBool}`, and `{strEq a b ≡ wfalse : WBool}`, where `a` and `b` are earlier `String` fields or string literals.
  - Membership in a closed list of string literals via `spec` recursion (such as `Elem` from `std:list.muro`, which unfolds to a disjunction of `{s ≡ lit : String}` arms).
  - Byte-prefix checks: `{sliceEq (slice (strBytes s) (toU64 0) (toU64 k)) (strBytes pfx) ≡ wtrue : WBool}` (or `wfalse`, `asU64`, or `b"pfx"`), where `k` equals the byte length of `pfx`.

The shape binds the non-evidence fields, and the count in `fields but the shape binds` counts only those fields. When a constraint does not hold, the reason is `{:constraint, ctor, index, name}` at that constructor's path in Elixir (`{k: "constraint", ctor, field: index, name}` in JavaScript, `{"k": "constraint", "ctor": ctor, "field": index, "name": name}` in Python, and `*ReprError{Reason: "constraint", Args: [ReprAtom(ctor), index, name]}` in Go). `index` counts the non-erased fields of the constructor in declaration order from 0 (for an erased constraint, the count of preceding non-erased fields); `name` is the evidence binder's name, or `nil` (`null` / `None`) when the binder is `_`. A host-field error is reported before any constraint, so a value that is not an integer stays `{:not_integer, v}`. Encode drops the evidence field and writes no key or tuple slot for it.

```
import "std:le.muro"
data Recipe : Type where
  recipe : Π (base : Nat) → Π (pos : Le 1 base) → Recipe
repr Recipe := map { "baseQuantity" => integer }
```

`%{"baseQuantity" => 0}` is `{:error, {[], {:constraint, :recipe, 1, "pos"}}}`. `%{"baseQuantity" => 360}` decodes, and encode writes `%{"baseQuantity" => 360}`.

```
import "std:le.muro"
data Span : Type where
  span : Π (lo : Nat) → Π (hi : Nat) → Π (- ord : Le lo hi) → Span
repr Span := map { "lo" => integer, "hi" => integer }
```

`ord` is an erased evidence field checked at index 2 with name `"ord"`. `%{"lo" => 1, "hi" => 4}` decodes to `{:span, 1, 4}` (no runtime slot for `ord`), and encode writes `%{"lo" => 1, "hi" => 4}`. `%{"lo" => 5, "hi" => 2}` is `{:error, {[], {:constraint, :span, 2, "ord"}}}`.

For a non-erased evidence field, the decoded Elixir value carries `:tt` for `Le` / `Unit` / equality constraints (or `{left_ctor, val}` / `{right_ctor, val}` for a disjunction, deciding left first). JavaScript carries `null` for `Le` / `Unit` / equality, Go carries `nil`, and Python carries `None`. Encode does not read that position. An erased evidence field carries no runtime slot in any backend.

Map keys are the string or atom literals as written. A repeated key is refused. Without `open`, a key the repr does not list is `{:unexpected_key, key}`. With `open`, a key that names no declared key is ignored, whether it is an atom or a string. It is not kept, so `decode(encode(v), table)` is still `{:ok, v, table}`.

An open map refuses a key that is not declared when that key names a declared key in the other host form. An atom is that form when `Atom.to_string` of the atom equals a declared string key. A string is that form when it equals the name of a declared atom key. The decoder compares those names with `Atom.to_string`. It does not build an atom from a string. The error is `{:error, {path, {:ambiguous_key, key}}}`, and `key` is the form that was not declared. `path` is the map's path, the same path `{:unexpected_key, key}` uses. A declared key that is also present in the other form is the same error.

`map open { "read" => optional Bool }` decodes `%{"relation" => "x", :source => :preset}` and `%{"relation" => "x", "token_id" => 7}`, and ignores those extra keys. `%{"relation" => "x", :read => false}` is `{:error, {[], {:ambiguous_key, :read}}}`. So is a map that carries both `"read"` and `:read`. The mirror, a declared `:read` and a host key `"read"`, is `{:ambiguous_key, "read"}`. When both `"read"` and `:read` are declared keys, both are fields, and neither form is ambiguous.

The check walks declared keys in the order written, before any field value is decoded. Several collisions report the one whose declared key comes first. A bad field does not hide the collision, and the host map's iteration order does not change the error. A nested open map, as a field or as a list element, reports that inner map's path. `S else v` does not replace `{:ambiguous_key, key}`: a fallback is a default, and this error is the key the sender wrote. `map_of` has no declared keys, so the rule does not apply to it. A closed `map { … }` is unchanged.

## Names and the table

`interned string` maps an arbitrary UTF-8 binary to an index. The wire value is a binary that `String.valid?/1` accepts, of any length including empty. Anything else, `nil` included, is `{:not_string, v}` at that path.

One table serves the whole decode, whatever the target type of each position is. A name has one index. Each position builds that index as its own target's numeral. A type that uses no names still returns the table it was given, unchanged. A failed decode returns no table.

The table hosts may rely on has exactly two keys:

```elixir
%{by_name: %{String.t() => non_neg_integer()}, by_index: %{non_neg_integer() => String.t()}}
```

Indices are dense from 0. `map_size(by_name)` equals `map_size(by_index)`, and `by_index` is the inverse of `by_name`. The table is opaque by contract. A host builds one only with the helpers every repr module exports:

| Helper | Meaning |
| --- | --- |
| `muro_repr_table_new/0` | the empty table |
| `muro_repr_table_new/1` | a list of distinct binaries; the position is the index |
| `muro_repr_table_names/1` | the names in index order |

A duplicate name, a non-binary, or a value that is not a list raises `ArgumentError` and names the cause. The helper does not require UTF-8: a host may store a binary it will not decode. A table passed to `decode_<type>/2` or `encode_<type>/2` that does not have this shape raises `ArgumentError` naming the function: `decode_bool table must be %{by_name: %{}, by_index: %{}}`.

`decode_<type>(value)` starts from the empty table. `decode_<type>(value, table)` starts from the table the host passes. Both return `{:ok, value, table}` or `{:error, {path, reason}}`. A host passes a fixed table so a name it already knows, such as its own, has a known index. Functions that compare against the caller's own name depend on that.

The table grows in first-seen order. First-seen order is the order in which decode visits `interned string` positions. That traversal is fixed by the repr, never by map iteration: fixed-key maps and tuples in the order the repr lists their entries, lists in element order, a `map_of` in sorted wire-key order and, inside one pair, the key before the value. A name already in the table, from the host's starting table or from earlier in the same decode, keeps its index. The same wire value decoded twice yields the same value and the same table. Two maps built by inserting the same pairs in opposite orders do too, including a map of more than 32 keys, where the VM's iteration order changes.

The next index is `map_size(by_name)`. An index above `@muro_repr_nat_max` (`1_000_000`) is `{:too_many_names, max}` at the position being decoded. The guard bounds the size of a name table. The attribute is emitted only when the book interns a name.

Encode looks the index up in `by_index`. An index the table does not have raises `ArgumentError` naming the index and the function: `encode_wrap: no name for index 1`. Encode never extends a table.

### Where a name may sit

`interned string` may sit in any component the other shapes can sit in: a field, a `list` element, an `optional` or `nullable` payload, a `map_of` key or value, and the unwrapped single field of a choice arm (`named => interned string`).

It is valid only when the field type is exactly one of these:

1. `Nat`. The name with index `i` is the integer `i`, the same value `integer` decodes.
2. A binary-numeral type, recognised by shape and not by name. It is a declared `data` type with no parameters and no indices and exactly three constructors: one nullary, and two that each have exactly one field of the type itself. The nullary constructor may sit in any declaration position. In declaration order the first unary constructor is `d1` and the second is `d2`. The index `i` is the bijective base-2 numeral: `i = 0` is the nullary constructor; an odd `i` is `d1` of the numeral for `(i - 1) / 2`; an even `i > 0` is `d2` of the numeral for `(i - 2) / 2`. Every index has exactly one term, and every term of the type has exactly one index, so encode is total on values of the type. The codec builds and reads the term with loops no deeper than the number of bits.

Every other type is refused at `mix muro.check`. The message names the constructor, the field index, the type, and the allowed targets:

```
constructor named field 0 has type Bool, which does not suit interned string; a name is Nat or a binary numeral type (a nullary constructor and two constructors that each take one field of the type itself)
```

`Atom`, `Unit`, `I64`, a list, a pair, and any type with parameters or indices are refused. `repr Nat := interned string` is refused with the existing message `Nat is represented by integer`. `interned string` as the whole body of a repr whose subject has more than one constructor is refused, including when that subject is itself a binary-numeral type: a repr names a type through its fields. A one-field newtype `repr Wrap := interned string` over `wrap : Nat → Wrap`, or over a binary numeral, is the ordinary newtype rule and is accepted. The target type does not need its own repr. `interned string` is the codec for the field.

### Reserved literals

A choice tries its arms in constructor declaration order. An `interned string` arm accepts every string except the string literals that sibling arms of the same choice name as their whole shape. The guard excludes those literals whatever the declaration order is. `named` declared before `wild` still sends `"*"` to `wild`:

```
repr Key := named => interned string | wild => "*"
```

`"*"` is not entered in the table. Encode of a host-supplied table that contains such a literal raises `ArgumentError`: `encode_key: name "*" is reserved by a sibling constructor`. The decoded table never contains one.

Only a direct string literal of the same choice is reserved. A literal reached through a type reference is not. `named => interned string | lit => Other` overlaps when `repr Other := "hello"`, and the check refuses it. Two `interned string` arms in one choice overlap, and the error names both constructors. An `interned string` arm and an arm whose class is not string stay disjoint.

A binary that is not valid UTF-8 still enters the interned arm, because it is a binary and it is not the reserved literal, and that arm returns `{:not_string, v}`. A non-binary that matches no arm stays `{:no_variant, names, v}`. A bare interned field, not a choice, reports `{:not_string, nil}` for `nil`.

## Maps keyed by data

`map_of K => V` is valid where the field type is list-like and the list's element is either a pair `K' × V'` or a declared single-constructor type with no parameters, no indices, and exactly two fields `K'` and `V'`. A pair element is `{k, v}`. A record element is `{ctor, k, v}`. The list is built with the list type's own constructors, as `list S` does. `K` and `V` are checked against `K'` and `V'` with the same rules as any other field shape. A list element of any other type is refused, and the message names the constructor, the field, and the type. A field that is not a list is refused the same way.

The wire value is a map. A non-map is `{:not_map, v}` at the map's path. `%{}` is the empty list, and the empty list encodes as `%{}`. `map_of` declares no keys. The open-map rule that refuses a key in the other host form does not apply. An atom and a string are two wire keys, and each is decoded as `K`.

Key order is not part of the meaning. Decode produces the list sorted by the wire key in host term order: the order `Enum.sort_by(pairs, fn {k, _} -> {k, is_float(k)} end)` gives. Numbers come before atoms, then tuples, lists, and binaries. An integer sorts before the float that compares equal to it, so `1` comes before `1.0`. The order is never map iteration order. Inside one pair, decode visits the key first and then the value, and the table is threaded through both.

A failure while decoding a key has path `path ++ [{:key, wire_key}]`. A failure while decoding a value has path `path ++ [wire_key]`.

Decode of `K` must be injective on the map's keys. Two different wire keys that decode to the same Muro key, compared with `===`, are an error, never a silent merge: `{:error, {path, {:keys_collide, wire_a, wire_b}}}` at the map's path, with the two wire keys in that same host term order. This can only happen when `K` is not injective, for example a key shape with an `else` fallback. Such a shape is legal at check time and is policed at decode.

Encode turns each element into `{wire_k, wire_v}` and builds a map. A duplicate wire key, the same `K` twice or two `K` values that encode to one wire key, raises `ArgumentError` naming the function and `inspect/1` of the key: `encode_bag: duplicate map key 0`. A list that is not already sorted by wire key is not an error. Encode succeeds, and decode of that map returns the sorted list. `decode(encode(v), table)` equals `{:ok, v, table}` only for a list that was already in that order.

The ambiguity check treats `map_of` as the class of a map that accepts any keys. It overlaps another map shape unless the existing rules separate them. An unknown case is refused.

## Fallbacks

`S else v` is opt-in. Strict decoding stays the default. The fallback is visible in the book.

`else` may follow only `boolean`, `integer`, or a bare type name that has its own repr. It is refused after `list`, `optional`, `nullable`, `tuple`, `map`, `map_of`, `string`, `interned string`, `timestamp`, `timestamp minutes`, `integer string`, `integer wide`, `integer to N`, `decimal`, `signed`, a choice, or another `else`. It is refused as the whole body of a repr and as the whole shape of a choice arm (`ctor => boolean else false`). The enclosing container must already have decided the host class, so the fallback can only sit in a component: a tuple or map entry, a `list` element, an `optional` or `nullable` payload, or a `map_of` key or value. Each refusal names the constructor and the field.

The fallback value is written in the book. It is a nullary constructor of the field's type, or, for a `Nat` field, a numeral. An unknown name, a constructor that takes fields, or a numeral on a non-Nat field is refused. The message names the type and lists its nullary constructors. `Nat`'s nullary constructor is `0`. The codec writes the value: the integer for a numeral, the atom for a constructor.

The fallback replaces an error whose path equals the position of that shape. It does not replace an error deeper inside, or a missing map key.

| Shape | Replaced by the fallback | Left as an error |
| --- | --- | --- |
| `boolean else v` | every present value that is not `true` or `false`, including `nil`, `1`, `"yes"`, and a map | — |
| `integer else v`, or `Nat else v` | a present value that is not an integer, or a negative integer | — |
| `Name else v` | a present value for which `decode_name` fails at its own root: a wrong host class, `{:no_variant, …}`, `{:expected, …}`, a missing or unexpected key of that type's map | an error whose path is deeper than that root, and `{:ambiguous_key, key}` |
| any `S else v` written as a map entry | — | the entry is absent: `{:missing_key, key}` |

`optional (S else v)` does not change the missing-key rule. An absent key is still the nullary constructor. `optional (boolean else false)` decodes a missing key to `nothing`, `true` to `just true`, and every other present value, `nil` included, to `just false`. A present `nil` is routed to the inner shape only when that inner shape is an `else`. A present `nil` under a plain `optional S` stays `{:nil_not_allowed, nil}`.

`nullable (boolean else false)` decodes `nil` to the nullary constructor first. Every other non-boolean becomes `just false`.

Encode ignores the fallback. `just false` encodes as `false`. Decode of an encoded value is the identity. Encode of a decoded fallback value is not the original wire value.

The ambiguity check and the nil clash see the inner shape, not the fallback. Encode never emits the unexpected values, so `optional (boolean else false)` is not refused for sharing nil with `nothing`.

## Strictness

`decode_<type>/1` and `decode_<type>/2` return `{:ok, value, table}` or `{:error, {path, reason}}`. Decode does not raise for a value the repr rejects. A table that is not a table raises `ArgumentError` before decode looks at the value. `path` is a list of the keys as written and the zero-based list or tuple indices, from the root. `[]` is the root. A `map_of` key failure uses `{:key, wire_key}` as the step.

The first error in a fixed order is the one returned: for an open map, an ambiguous key, in declaration order, before any field; then map keys in the order the repr lists them; then unexpected keys of a closed map in Erlang term order; then list elements in order. A `map_of` walks keys in host term order.

| Reason | When |
| --- | --- |
| `{:not_boolean, v}` | `boolean`, and `v` is not `true` or `false` |
| `{:not_integer, v}` | `integer`, and `v` is not an integer |
| `{:negative_integer, v}` | a negative integer for a `Nat` |
| `{:not_string, v}` | `string` or `interned string`, and `v` is not a valid UTF-8 binary |
| `{:too_many_names, max}` | a new name would need an index above `@muro_repr_nat_max` |
| `{:not_map, v}` | a map or `map_of` shape, and `v` is not a map |
| `{:not_list, v}` | a list shape, and `v` is not a proper list |
| `{:not_tuple, v}` | a tuple shape, and `v` is not a tuple |
| `{:wrong_tuple_size, expected, v}` | a tuple of the wrong arity |
| `{:missing_key, key}` | a required key is absent; the path is the map's path |
| `{:unexpected_key, key}` | a key the repr does not list, and the map is not `open` |
| `{:ambiguous_key, key}` | an open map has a key that is not declared and names a declared key in the other host form; `key` is that other form |
| `{:keys_collide, a, b}` | two wire keys of a `map_of` decoded to one Muro key |
| `{:nil_not_allowed, nil}` | `nil` where the shape is not nullable and has no fallback |
| `{:expected, literal, v}` | a constant tag did not match |
| `{:no_variant, names, v}` | no constructor of the choice matched |
| `{:constraint, ctor, index, name}` | an evidence field constraint (`Le`, constructor `match`, disjunction, or text constraint) does not hold; `index` is the field position among non-erased fields from 0, and `name` is the binder name or `nil` |
| `{:not_timestamp, v}` | `timestamp` or `timestamp minutes`, and `v` is not an accepted instant |
| `{:not_integer_string, v}` | `integer string`, and `v` is not a string of decimal digits |
| `{:not_decimal, v}` | `decimal` or `decimal string`, and `v` is not a decimal of that shape |
| `{:too_many_decimal_places, v}` | the text, or the shortest decimal of an exact host number, states more fractional digits than the scale |
| `{:not_exact_decimal, v}` | `decimal` (not `decimal string`), and the scaled value is not a float64. A rounded host number is not refused this way on decode |

A choice tries constructors in declaration order. A constructor whose host class and constant tags match is committed to. An error inside its fields is that error, with its own path, not `no_variant`. If none matches, the reason is `{:no_variant, names, v}`.

There is no arity-1 `encode_<type>`. `encode_<type>(value, table)` takes the table for every type, also in a book with no names. An arity-1 encode would be unambiguous only until the book gained one `interned string`, and that gain would change what every caller writes. One arity keeps decode, then the proved function, then encode a single idiom. A type that uses no names ignores the table it is given, after checking that the table has the documented shape.

Encode returns the host value directly. It does not return an `:ok` tuple. A term that is not a value of the type raises `FunctionClauseError`. An index missing from the table, a name reserved by a sibling constructor, and a duplicate map key raise `ArgumentError` with a message that names the cause.

## Missing keys, nil, extra keys

| Written | Missing key | Key set to `nil` | Extra key |
| --- | --- | --- | --- |
| `S` | `{:missing_key, key}` | `{:nil_not_allowed, nil}`, unless `S` itself accepts nil | `{:unexpected_key, key}` |
| `S else v` | `{:missing_key, key}` | the fallback, when `nil` fails `S` at this position | `{:unexpected_key, key}` |
| `optional S` | the nullary constructor | `{:nil_not_allowed, nil}`, unless `S` is `nullable` | `{:unexpected_key, key}` |
| `optional (S else v)` | the nullary constructor | the fallback wrapped in the unary constructor | `{:unexpected_key, key}` |
| `optional nullable S` | the nullary constructor | the nullary constructor; encode omits the key | `{:unexpected_key, key}` |
| `nullable S` | not a map entry by itself | the nullary constructor | — |
| `nullable (S else v)` | not a map entry by itself | the nullary constructor; the fallback is not used | — |
| `map open {…}` | as the entry says | as the entry says | `{:ambiguous_key, key}` when the key names a declared key in the other form; any other extra key is ignored, not kept |

`1` is not `true`. A missing key is not `false`. Both are errors unless the repr says otherwise.

## Ambiguity

`mix muro.check` refuses a repr where two constructors can share a host value. The error names both constructors and the type:

```
3:1: repr Shape: constructors circle and square share a host shape (map with "kind" => "circle")
```

The check is conservative. A type name is replaced by the classes of that type's repr. `nullable S` adds nil. An unknown or recursive case overlaps, so it is refused. `else` is transparent: the check sees the inner shape. `interned string` is the string class minus the string literals sibling arms of the same choice name directly. `map_of` is the class of a map that accepts any keys.

Two shapes are disjoint when their classes differ, or both are constants of one class with different values. Two tuples are disjoint when their arities differ or some position is disjoint. Two maps are disjoint when some key is required in both and those value shapes are disjoint, as with `"kind" => "circle"` and `"kind" => "square"`. Two open maps overlap, even when a required key holds different constants. Close the map when that key is the tag. Two integers, two lists, two nils, or two `interned string` arms overlap. `string`, `timestamp`, `timestamp minutes`, `integer string`, and `decimal string` are the string class. They overlap one another, a string literal, and `interned string`. `decimal` and `decimal rounded` are both an integer and a decimal string, so each overlaps `integer` and those string shapes. `signed` has the host class of the shape after it. An `integer` arm and a `timestamp` arm are disjoint. A `decimal string` arm and an `integer` arm are disjoint.

The same check applies inside a shape that has to pick, such as `nullable` of a type whose shape accepts nil.

## Nat

`Nat` is a non-negative integer in the emitted module, so decode of an integer is that integer and encode returns it. Neither walks the value, and there is no upper bound, so a host that decodes untrusted input bounds the integer itself. A negative integer is `{:negative_integer, v}`. A float, a string, or `nil` is `{:not_integer, v}`.

An interned name whose target is `Nat` is its index. `@muro_repr_nat_max`, set to `1_000_000` in the generated code, bounds how many names one table holds. A binary-numeral target, described above, is the other numeral a name may use. Its terms are as deep as the bit count, not as deep as the index. `std:suc_bin.muro` is a library successor on `List Bit`; it is not an interned-name target.

## Time and digit strings

`timestamp` reads an ISO-8601 string with an offset as `Nat` seconds since the Unix epoch, and writes UTC with `Z` and no fraction. `2026-12-09T23:00:00Z` is `1796857200`. Encode of that nat is the same string. `2025-12-09T23:00:00Z` is `1765321200`.

The letter `T` is required. An offset is `Z`, `z`, or `±hh:mm` with a colon. `Z` and `-00:00` are UTC. The offset's hours are `00` through `23` and its minutes are `00` through `59`, so `+14:00` is accepted and `+24:00` is refused. `+02` and `+0200` are refused. A missing offset, a date with no time, and a time before the epoch are `{:not_timestamp, v}`. `1970-01-01T00:00:00Z` is `0`. `1970-01-01T00:00:00+01:00` is before the epoch. `1969-12-31T23:00:00-02:00` is `3600`, because the offset lands after the epoch. `2026-12-09T23:00:00+02:00` is `1796850000` and encodes as `2026-12-09T21:00:00Z`. `2026-12-09T23:00:00-06:00` is `1796878800` and encodes as `2026-12-10T05:00:00Z`.

Hours are `00` through `23`. Minutes and seconds are `00` through `59`. A leap second `60` is refused. The date is a Gregorian date: `2024-02-29` and `2000-02-29` are accepted, and `2025-02-29` and `1900-02-29` are refused. The UTC instant is bounded below by the Unix epoch: the decoded seconds are never negative, so `utc >= 0` and `1970-01-01T00:00:00Z` is the earliest accepted instant, including when an offset moves the UTC instant. The UTC instant must also fall in the years `0000` through `9999`. The last accepted instant is `9999-12-31T23:59:59Z`, which is `253402300799`.

A fraction is a dot and one or more digits. It is accepted only when every digit is `0`, so `.0` and `.000` are that instant and `.500` is refused. A dot with no digits is refused.

`timestamp minutes` is that instant in minutes. `2026-12-09T23:00:00Z` is `29947620`. Decode refuses an instant whose seconds are not zero, including `2026-12-09T23:00:30Z`, and the reason stays `{:not_timestamp, v}`. A zero fraction on a whole minute is accepted. Encode writes seconds `:00` and the offset `Z`.

`integer string` reads a string of decimal digits as `Nat`. One or more digits, with no sign, no space, no fraction, and no leading `+`. `"360"` and `"000360"` both decode to `360`. `"00"` decodes to `0`. `"360.000 "` is `{:not_integer_string, v}`. Encode writes the canonical digits, and writes `"0"` for zero.

`else` does not follow these shapes. `repr Nat := timestamp else 0` stays `Nat is represented by integer`.

In JavaScript and Python, plain `integer` and `integer string` decode values up to 1_000_000. `integer wide`, `decimal wide`, and `signed wide` do not. `timestamp` decodes to a JavaScript bigint or a Python `int`. On Elixir a plain `integer string` has no numeric cap. The cap, the scale, and the sign are [Decimals, wide integers, and signs](#decimals-wide-integers-and-signs).

Elixir accounts the instant with `:calendar`. JavaScript and Go use the same civil-day conversion, and neither calls the host clock.

## Decimals, wide integers, and signs

`integer` and `integer string` stay as they are. On Elixir and Go a plain `integer` has no numeric cap. On JavaScript and Python it refuses a value above 1_000_000 with `{:nat_too_large, v}`. An interned name's index keeps that cap on every host. The shapes in this section agree on Elixir, JavaScript, Go, and Python.

```
integer-form ::= "integer" ["string"] bound
decimal-form ::= "decimal" "string" scale bound
               | "decimal" scale ["rounded"] bound
signed-form  ::= "signed" (["string"] bound | "decimal" "string" scale bound | "decimal" scale ["rounded"] bound)
bound        ::= ["wide" | "to" numeral]
scale        ::= numeral
```

`integer wide` and `integer string wide` read a whole number with no cap. `integer to N` and `integer string to N` refuse a value above `N` with `{:nat_too_large, v}`. `N` is a numeral of at least 1, and there is no upper bound on `N`. `wide` and `to` together is `wide and to are not combined`. `string` comes before the bound, so `integer wide string` is `string comes before wide`.

`decimal s` reads a host number or a decimal string as a `Nat` of units of one over 10^s. `s` is a numeral from 1 through 18. Scale 0 is `decimal scale is 0; a whole number is integer`. A larger scale is `decimal scale is s; the scale is 1 through 18`. `0.35` and `"0.350"` at scale 3 are both 350. `"12.5"` at scale 2 is 1250. A whole number is scaled too: `2` and `"2"` at scale 3 are 2000, and encode writes `2`. Fewer fractional digits are padded with zeros. More fractional digits than the scale are `{:too_many_decimal_places, v}`. The value is not rounded. Trailing zeros in text the caller wrote count, so `"0.3500"` at scale 3 is that same reason. A host number is read as the shortest decimal that prints back to the same float64, and trailing fractional zeros in that shortest form are dropped before the scale check. The number `0.35` is 350 at scale 3. An exponent form such as `1e-7` is that shortest decimal. `1e-7` at scale 7 is 1.

`decimal s rounded` is that shape for a host number that states no scale. `rounded` is written once, after the scale and before `wide` or `to`. `decimal 2 wide rounded` is `rounded comes before wide`. `decimal 2 to 10 rounded` is `rounded comes before to`. `decimal 2 rounded rounded` is `rounded is written once, after the scale`. `decimal string s rounded` is `rounded is for a host number; a decimal string is exact`. `signed`, `wide`, and `to N` compose as they do with `decimal`: `signed decimal 2 rounded`, `decimal 2 rounded wide`, and `decimal 2 rounded to 800`.

A host number is the real value the float64 holds, an integer significand times a power of two. It is multiplied by 10^s and that product is rounded to an integer, half to even. A tie, when the product is exactly halfway between two integers, chooses the even integer. An integer host value is exact, so it is scaled by 10^s and no rounding happens. `7.5` at scale 2 is 750. `23 / 3`, the float64 `7.666666666666667`, at scale 2 is 767. `0.1 + 0.2`, the float64 `0.30000000000000004`, at scale 2 is 30, and at scale 18 it is `300000000000000044`. `1.2345678901234568e-5` at scale 18 is `12345678901235`. `1.25` at scale 1 is 12, and `1.375` at scale 2 is 138: both products are ties, and the even integer wins. A negative number rounds its magnitude the same way, so `-1.25` at scale 1 is the negative constructor over 12, and `-1.375` at scale 2 is the negative constructor over 138.

NaN and the infinities are `{:not_decimal, v}`, as they are for `decimal s`. A decimal string is not rounded. It keeps the exact reading, because the text states its own places. `"7.666"` at scale 2 is `{:too_many_decimal_places, v}`. `"0.30"` at scale 2 is 30. `"1e-7"` is `{:not_decimal, v}`. A rounded host number is not refused with `{:not_exact_decimal, v}`: the shape has already said the places are rounded. The cap still applies to the rounded magnitude, and `v` in that error is the wire value.

Encode writes the rounded magnitude the way `decimal s` writes a magnitude. Decode of a successful encode is that magnitude, so decode after encode is the identity. Encode after decode is the rounded number, which may differ from the original host number: decode of `23 / 3` at scale 2 is 767, and encode of 767 is `7.67`. A magnitude whose shortest decimal is not a float64 is still `{:not_exact_decimal, v}` on encode. `300000000000000044` at scale 18 is that case. A float is written only when rounding that float half to even at the scale returns the same magnitude. `100000000000000000` at scale 18 would print as `0.1`, and that float rounds to `100000000000000006`, so encode is `{:not_exact_decimal, v}`. `76700000000000000` at scale 16 is the same refusal: its shortest float is `7.67`, which rounds to `76699999999999999`. Elixir encode raises `ArgumentError` with the message `not_exact_decimal`. JavaScript, Go, and Python encode return the same reason they return for `decimal s`.

`decimal string s` reads only the decimal string. A number is `{:not_decimal, v}`. The string is digits, optionally a dot and one or more digits. No exponent, no leading `+`, no space, and no empty side of the dot. `"1e-7"`, `" 1"`, `"+1"`, and `"1."` are `{:not_decimal, v}`. `decimal s` accepts that same string, and it also accepts a host number.

The scaled `Nat` uses the cap 1_000_000 unless the shape says `wide` or `to N`. The bound counts scaled units. `1200` at scale 3 is 1_200_000, which is past 1_000_000, so that column is `decimal 3 wide` or `decimal 3 to N`. `decimal 3` of `1200` is `{:nat_too_large, v}`, and `v` is the wire value, not the scaled magnitude. A plain `signed` and a plain `decimal` use this cap on Elixir, Go, JavaScript, and Python. A plain `integer` does not use it on Elixir or Go.

`decimal string 3 wide` and `decimal string 3 to N` are the string form with that same bound. `signed decimal 2`, `signed decimal string 3 wide`, and `signed string wide` follow the same words an unsigned shape would take after its keyword.

Encode of `decimal s` writes a host number in the shortest form. 350 at scale 3 is `0.35`. 2000 at scale 3 is the integer `2`. Encode of `decimal string s` writes every digit of the scale. 350 at scale 3 is `"0.350"`. 2000 at scale 3 is `"2.000"`. A fraction is a float64 only when that float's shortest decimal is the canonical decimal. Otherwise the reason is `{:not_exact_decimal, v}`. Elixir encode raises `ArgumentError` with the message `not_exact_decimal`. JavaScript encode returns `{error}`, Go encode returns a `*ReprError`, and Python encode returns `{"error"}`. The value is the scaled magnitude. `decimal string` does not use a float, so a long digit string stays exact. A whole value, including one past the float64 range, is an integer: a JavaScript number when it is a safe integer and a bigint otherwise, a Go `int64` when it fits and a `*big.Int` otherwise, and a Python `int`. Decode of encode is the same value for every accepted value except the negative constructor over 0, below.

`signed` is that number shape with a sign. The type has no parameters and no indices, and exactly two constructors, each with one `Nat` field. The first constructor is the negative magnitude. The second is zero and above. Any other type is `signed is only for a type with two constructors that each take one Nat; the first is negative and the second is non-negative`. A field of another type names the constructor, the field, and the type, and then that same sentence. `-3` is the first constructor over 3. `3` and `0` are the second constructor. The cap applies to the magnitude.

Negative zero is zero. `-0`, `"-0"`, `"-0.00"`, and a host `-0.0` decode as the second constructor over 0 when the rest of the text fits the scale. `"-0.000"` at scale 2 is `{:too_many_decimal_places, v}`, because the text states more places than the scale, and that check comes before the zero. On an unsigned shape in this section, a well-formed negative zero is 0, and any greater negative magnitude is `{:negative_integer, v}`. `signed` on a number wire refuses the string `"-0"` with `{:not_integer, v}`. `signed string` accepts it. The older `integer string` shape still refuses `"-0"` and `"-3"` with `{:not_integer_string, v}`.

On `signed decimal s rounded`, the sign is negative only when the rounded magnitude is not zero. A negative host number whose magnitude rounds to zero, such as `-0.0000004` at scale 6, decodes as the non-negative constructor over 0. A `match` that accepts only that constructor accepts the value. The host sign is not kept. This is the same rule as negative zero.

Encoding the first constructor over 0 writes non-negative `0`, `"0"`, or `"0.000"` at the scale. Decoding that wire yields the second constructor. `signed decimal 2` reads `"-12.50"` as the first constructor over 1250 and writes `-12.5`. `signed decimal string 2` writes `"-12.50"`.

A JavaScript number on `integer wide`, `integer to N`, and a signed whole number is an integer only when it is a bigint or `Number.isSafeInteger` accepts it, which includes `-0`. `9007199254740992` is 2^53 and is not a safe integer, so that number is `{:not_integer, v}`. The same magnitude as a bigint is accepted. Elixir, Go, and Python refuse a non-zero float on those wires, so `1.0` is `{:not_integer, v}` there. JavaScript accepts `1.0` as 1. On `decimal`, `1.0` is the integer 1 on every host, and then it is scaled. Python does not treat `True` or `False` as an integer. `-0.0` is zero.

The refusal order is the grammar first (`not_integer`, `not_integer_string`, `not_decimal`, `too_many_decimal_places`), then a negative unsigned value, then the cap (`nat_too_large`), then `not_exact_decimal`. A rounded host number skips `too_many_decimal_places` and `not_exact_decimal` on decode. Its string reading does not.

`else` does not follow these shapes.

## In a host

`<type>` is the type name in snake case. `Entry` is `entry`. `HttpRequest` is `http_request`. `-` and `'` become `_`. A snake form that is not a function name, or that contains `__`, uses the Elixir function spelling instead. The functions are public. A name that collides with a run, with another type's snake case, or with a codec helper is refused, and the error names both. The table helpers (`muro_repr_table_new`, `muro_repr_table_names`, and the private helpers they use) are on that list in every repr, including a book that interns nothing.

Reprs from imported books are emitted in book order, the same way runs from imports are. A book with no repr emits the same module text as before. A feature's private helpers are emitted only when the book uses that feature, so a boolean repr does not carry the name table guard or the name decoder.

`mix muro.emit path.muro` prints the module. `mix muro.gen` writes it at the path the manifest names, and the codec is part of that file. `mix muro.gen --check` fails when the repr changes, because the book hash changed, and it fails when the codec is edited by hand. See [Committed modules](gen.md).

```
mix muro.check examples/repr.muro
mix muro.check examples/repr_names.muro
mix muro.emit examples/repr.muro
```

## End to end

`examples/repr.muro` defines `Entry`, `toggle : run Entry → Entry`, and `describe : run Entry → Outcome`. The book has no interned name. The table is empty, and encode still takes it.

```elixir
{:ok, v, table} = Host.Repr.decode_entry(%{"id" => 3, "enabled" => true})
table
# %{by_name: %{}, by_index: %{}}

Host.Repr.encode_entry(Host.Repr.toggle(v), table)
# %{"id" => 3, "enabled" => false}

Host.Repr.encode_outcome(Host.Repr.describe(v), table)
# %{"status" => "on", "id" => 3}

{:ok, missing, table} = Host.Repr.decode_entry(%{"id" => 3})
Host.Repr.encode_outcome(Host.Repr.describe(missing), table)
# nil

Host.Repr.decode_entry(%{"id" => 3, "enabled" => 1})
# {:error, {["enabled"], {:not_boolean, 1}}}
```

The host terms on both ends are maps, booleans, and integers. Nothing in the call builds `{:just, _}`.

`examples/repr_names.muro` is the wire whose keys are data. `Key` is `wild` for the literal `"*"` and `named` of an interned `Nat` for every other string. `Entry` is a map. A missing `"read"` is `nothing`. Any other present value that is not a boolean, including `nil`, is `just false`. `Template` is a one-field newtype over a list of bindings, and the wire is a map from a key to a list of entries.

```elixir
wire = %{
  "*" => [%{"relation" => "*", "read" => true}],
  "auth" => [%{"relation" => "token", "read" => false}]
}

{:ok, v, table} = Host.ReprNames.decode_template(wire)
Host.ReprNames.muro_repr_table_names(table)
# ["auth", "token"]

v
# {:template,
#  {:cons,
#   {:binding, :wild, {:cons, {:entry, :wild, {:just, true}}, nil}},
#   {:cons,
#    {:binding, {:named, 0},
#     {:cons, {:entry, {:named, 1}, {:just, false}}, nil}},
#    nil}}}
```

`"*"` sorts before `"auth"`. `wild` takes the literal, so `"*"` is not a name. `"auth"` is seen as the map key and is index 0. `"token"` is seen as the relation and is index 1.

`reads_off` turns every `read` flag to `just false`. `count_entries` of this value is `2`.

```elixir
Host.ReprNames.encode_template(Host.ReprNames.reads_off(v), table)
# %{
#   "*" => [%{"relation" => "*", "read" => false}],
#   "auth" => [%{"relation" => "token", "read" => false}]
# }

Host.ReprNames.count_entries(v)
# 2

Host.ReprNames.decode_template(Host.ReprNames.encode_template(v, table), table)
# {:ok, v, table}
```

A starting table keeps the indices the host already assigned. `"*"` is still `wild`.

```elixir
preset = Host.ReprNames.muro_repr_table_new(["token", "auth"])
{:ok, known, ^preset} = Host.ReprNames.decode_template(wire, preset)
# "auth" is {:named, 1} and "token" is {:named, 0}
Host.ReprNames.encode_template(known, preset) == wire
# true
```

`"read" => 1`, `"read" => nil`, and `"read" => "yes"` each decode as `just false`. The same entry with `optional Bool` and no fallback is `{:error, {["*", 0, "read"], {:not_boolean, 1}}}`.

## Not in this version

- `flatten`, one item per element of a `%{k => [v1, v2]}`. A book states the item type as a record of key and value, as `Binding` does, and decodes with `map_of`.
- A parameterised or indexed type as the subject of a repr. `optional`, `nullable`, and `list` are how a field uses a parameterised type.
- A field whose type is a pair, `Unit`, `Atom`, a stream, a function, `I64`, `F32`, or a tensor. The error names the field. A list of pairs, or of a two-field record, is what `map_of` decodes. An `Atom` field is refused: model the closed set as a type and give it a repr, or intern a name as `Nat` or a binary numeral.
- Parsing JSON. The codec starts from Elixir terms.
- Keeping the unknown keys of an `open` map.
- Emitting a round-trip property test for a project's own reprs.

Next: [Packages](packages.md).
