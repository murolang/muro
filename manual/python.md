---
title: Python
slug: python
order: 35
summary: Run definitions as one Python module a host can call, plus a .pyi stub. Values match the pytest literals. A standard-library module or a hard keyword is <name>_muro. A repr writes decode and encode.
---

# Python

`muro emit path.muro --backend python` checks the book and writes one module beside it, and a `.pyi` stub of the same stem. The file name is the stem folded the way [Pytest](pytest.md) imports it. `rounding.muro` is `rounding.py` and `rounding.pyi`. `word-kind.muro` is `word_kind.py` and `word_kind.pyi`. A hard keyword, or a folded name that is a Python standard-library module, is `<name>_muro`, so `class.muro` is `class_muro.py` and `string.muro` is `string_muro.py`. A file named `string.py` would be imported in place of the standard library, and pytest would fail before any test. The module imports only the standard library. `from __future__ import annotations` is the first statement of both files.

`muro gen` writes the same module and the `.pyi` beside it when an entry sets `kind: :python`. The entry omits `module`. The target ends with `.py`. A pytest target also ends with `.py`. The kind tells them apart. The header comment is `#`. `muro gen --check` compares both files.

```
{"priv/muro/room.muro", "src/room.py", [kind: :python]}
```

There is no verified compilation. After the proved fragment, tests and trust take over.

## Values

Arguments and results are the literals [Pytest](pytest.md#values) compares with `==`.

| Muro value | Python |
| --- | --- |
| `Nat`, including `0` and `suc` | a non-negative `int` |
| `U8`, `U32`, `U64` | an `int`, the residue `0` … `2ʷ − 1` |
| `I64` | an `int`, the signed value |
| constructor with no fields | the muro name as a `str` |
| constructor with fields | a tuple, the name first |
| pair | a 2-tuple |
| `tt` | `None` |
| atom | the name as a `str` |
| string | a `str` |
| bytes | a `bytes` value |

`WBool` is `"wtrue"` or `"wfalse"`. `Opt` is `"wnone"` or `("wsome", payload)`. A declared `Bool` whose constructors are `true` and `false` is the string `"true"` or `"false"`. It is not a Python bool. A Python bool is not a `Nat`.

A `Nat` parameter is annotated with the alias of `int` (`_muro_int`, or the next free suffix when the book already took that spelling). A result whose data declaration has only nullary constructors is annotated with the alias of `str`. A constructor with fields is annotated with the alias of `object`. A pair is annotated with the alias of `tuple`. Unit is `None`.

## Calls

Each `run` is one function. The name is the identifier pytest calls. The parameters are the run parameters, in order, and none of them has a default. `pred` and `plus` from the prelude are integer operations when the book does not replace them.

A direct self-tail call compiles to a loop. Any other named recursive call that sits outside a lambda is trampolined, including mutual recursion and a call under a constructor, so a deep `Nat` recursion stays within the Python stack. A host closure (a lambda) that recurses on itself uses the host stack. The file does not change the interpreter's recursion limit.

```
data Verdict : Type where
  fits : Verdict
  over : Verdict

def room : run Π (quantity : Nat) → Π (capacity : Nat) → Verdict :=
  λ (quantity : Nat) → λ (capacity : Nat) →
    match quantity motive (λ _ → Verdict)
      | 0 => fits
      | suc a =>
          (match capacity motive (λ _ → Verdict)
            | 0 => over
            | suc b => room a b)
```

`room(3000, 3000)` is `"fits"`. `room(3000, 10)` is `"over"`. `room(10, 3000)` is `"fits"`. `room(300, 320)` is `"fits"`. `room(321, 320)` is `"over"`.

A run that recurses on `Nat` and builds a `cons` spine returns that spine. A spine of 5000 cells is that many `("cons", 1, rest)` tuples ending in `"nil"`.

## Host data

A `repr` writes `decode_<type>` and `encode_<type>`. The host wire is a dict, a list, or a scalar. Decode returns `{"ok": {"value": ..., "table": ...}}` or `{"error": {"path": ..., "reason": ...}}`. The value is the book value in the table above. Decode with no table starts from an empty name table. Encode returns `{"ok": wire}` or `{"error": ...}`. Encode with no table returns `bad_table`. Decode or encode with `None` for the table returns `bad_table`. The message is `<fun> table must be %{by_name: %{}, by_index: %{}}`.

`decode` of `True`, `False`, or `1.0` where an integer is required fails with `not_integer`. `decode` of `0` or `1` where a boolean is required fails with `not_boolean`. A `Nat` above `1000000` fails with `nat_too_large`. The same call also reports `negative_integer`, `not_decimal`, `too_many_decimal_places`, `not_exact_decimal`, `not_map`, `missing_key`, `unexpected_key`, `nil_not_allowed`, `no_variant`, `constraint`, `keys_collide`, `duplicate_key`, and `unhashable_key` for the shapes those names describe. The reason field is `"k"`.

An evidence field `Le a b` from `std:le.muro` is checked on decode and omitted on encode, including `Le (suc start) end`, a constant bound, and more than one evidence field. The decoded tuple carries `None` in that position. A bound that does not hold is `{"k": "constraint", "ctor": "<tag>", "field": <index>}`. `<index>` is the evidence field's position among the constructor's fields. `field` here is that index. The first failing bound is the one returned. Encode does not read `None` and does not check the bound again. A negative integer, a non-integer, or a missing key fails as that error before the constraint.

`map_of K => V` decodes a dict and encodes a dict. `%{}` in the host is the empty list, and the empty list encodes as `{}`. Keys are walked in host term order: numbers first, an `int` before a `float` of the same magnitude, then `None` and atoms, then lists, then dicts, then strings. A value that is not a dict is `not_map`. A key that fails names `{"k": "key", "key": <wire key>}` on the path. A value that fails uses the shown wire key as the path step. Two wire keys that decode to one Muro key are `keys_collide`, with `a` and `b` in that term order. Encode of a repeated Muro key returns `duplicate_key`. The message is `<encode fun>: duplicate map key <shown>`. An atom is shown as `:<name>`. A key Python cannot store in a dict, such as a list, or a tuple that contains a list, returns `unhashable_key` with the same message shape and the words `unhashable map key`. Python dicts collapse `1` with `1.0` and `True` with `1`. Encode treats that collapse as `duplicate_key`. A tuple or a dict is not a wire key that round-trips through a Python dict. String keys and `int` keys do.

The `.py` annotates `decode_<type>` and `encode_<type>` with the aliases of `object` and `dict`. The `.pyi` gives the wire type and the tuple type. A closed map of string keys is a `TypedDict`. An open map's parameter is `dict[str, Any]`, and the stub also defines a `total=False` `TypedDict` of the known keys. `map_of` with string keys is `dict[str, V]`. `map_of` with integer keys is `dict[int, V]`. Any other key is `dict[Any, V]`. A frozen dataclass in the stub names the fields of a constructor that has fields, evidence included. The functions return tuples, not instances of that class.

Python lowers `decimal`, `decimal string`, `wide`, `to N`, and `signed`, including `integer string wide` and `signed string`. A plain `integer string`, a `timestamp`, and `interned` stay refused. Python refuses a non-zero float on a whole-number wire, so `1.0` is `not_integer`. `True` and `False` are not integers. `-0.0` is zero. A whole value encodes as an `int`, including one past the float64 range. A fraction encodes as a `float` when that float's shortest decimal is the canonical decimal, and otherwise encode returns `not_exact_decimal` with the scaled magnitude. The shapes and the refusal order are [Decimals, wide integers, and signs](repr.md#decimals-wide-integers-and-signs).

`decode` of a list of integers is a `cons` spine. `decode` of a tuple is the constructor applied to those fields. `decode` of `null` for a nullable field is `"nothing"`.

A repr form this backend does not lower is refused. The message is `c:unsupported in <name> (repr <form>)`. `repr interned` is that refusal.

## What this backend refuses

A session, a conformance, a meeting, an endpoint, a choreography, and the other session forms are `c:session in <name> (<kind>)`. A keyed family entry is `c:unsupported in <name> (family)`. A temporal declaration is `c:unsupported in <name> (temporal)`. The book is refused at the first of these entries. A stream is `c:stream in <name> (<form>)`. An F32 parameter, an F32 result, or an F32 operator is `c:machine in <name> (F32)`. A run whose type names `Tensor`, including `addt` and `packI`, is `c:machine in <name> (Tensor)`. A host cross is `c:host (cross)`. A book marked `may fail` is

```
c:mayfail
may fail is checked and not emitted
```

Nothing from that book is written.

## Pytest

`--backend pytest` imports this module when `MURO_IMPL_<STEM>` is unset. The host puts the module and the test file on the same path. A host that keeps its own functions sets `MURO_IMPL_<STEM>`, and the same tests call that module. The variable is the book stem, not the `_muro` suffix: `string.muro` is `MURO_IMPL_STRING`. `muro gen` writes a `kind: :python` target at the path in the manifest. Name that file `<module>.py` when the host imports the default. A pytest entry imports that same module name.

A book with a session is refused here. `--backend pytest` still writes the order checker for that book. The checker imports only the standard library. It does not import this module.
