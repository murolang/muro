---
title: JavaScript
slug: javascript
order: 19
summary: Closed runs, TypeScript declarations (.d.ts and .d.mts), repr codecs, and create(host) for cross-node calls as an ES module (--backend js) for Node and browsers.
---

# JavaScript

In brief: `muro emit path.muro --backend js` (or `mix muro.emit path.muro --backend js`) writes an ES module (`<name>.mjs`) and two TypeScript declaration files (`<name>.d.ts` and `<name>.d.mts`) next to the book. It emits closed `run` definitions, `repr` codecs, session steppers, and `create(host)` for cross-node calls, ready to import in Node or a browser.

## Quick start

Emit a JavaScript ES module and TypeScript declaration files:

```
muro emit examples/half_ok.muro --backend js
```

To manage generated JavaScript modules in a Node or web project, add `muro.toml` at the project root and run `muro gen`:

```toml
muro = "0.29.63"
backend = "js"

[[modules]]
book = "muro/rounding.muro"
target = "src/rounding.mjs"
```

Run `muro gen --check` in CI to verify the generated `.mjs`, `.d.ts`, and `.d.mts` files stay in sync with their books. See [The executable](binary.md).

## What is emitted

`--backend js` writes `<name>.mjs`, `<name>.d.ts`, and `<name>.d.mts` next to the file and prints those paths. `<name>.d.mts` is the declaration file TypeScript uses for `import { f } from "./<name>.mjs"` under `moduleResolution` `bundler`, `node16`, and `nodenext`. `<name>.d.ts` is the declaration file an extensionless import uses. Both files carry the same declarations. It emits `run` and `run internal`, and each session endpoint the machine can represent as a stepper. `run internal` is a function the module does not export. `Nat` is a JavaScript bigint: `0` is `0n` and `suc` adds one. The library runs `pred`, `plus`, `times`, `max`, `min`, `minus`, `quot`, `rem`, and `compare` are one bigint operation when the body is the one the library pins. `quot` and `rem` are `0n` when the divisor is `0n`. The host passes `4n`, not `4`. `Unit` is `null`. At the host boundary `U8`, `U32`, and `U64` are unsigned bigints (`BigInt.asUintN`), and `I64` is a signed bigint: the host sees `-1n` for `I64` −1 and `-(2n**63n)` for the minimum, and a signed input is accepted. Inside the module, `U8` and `U32` are unsigned JavaScript `Number` residues (`& 255`, `>>> 0`, `Math.imul`), while `U64` and `I64` stay unsigned `BigInt` residues; word operations compute the same integer the Elixir backend computes. Exported runs convert `U8` and `U32` values between `BigInt` and `Number` at the host boundary (including inside `Opt`, pairs, data constructors, closures, and streams). The host API stays `BigInt`. A spec alias is reduced before that conversion, including a nullary alias, an alias of an alias, a spec function of any arity, and a beta redex. When that type is `U8` or `U32`, the declaration files name `U8` or `U32`. A type that does not reduce stays a host bigint, and a type the declaration cannot name stays `unknown`. A constructor field of `I64` stays that unsigned `BigInt` residue. `match` on `Nat` tests `0n`. `match` on `WBool` tests the boolean. `match` on `Opt` tests `k === "some"` and reads `v`. `wsome` of ordinary data is `{ k: "some", v }` of that value. `match` on data switches on the constructor name. A `match` whose result is a `Uint8Array` returns that array, and a sub-slice is a `subarray` of the same buffer. A constructor is `{tag, fields}`. Declared `Bool` stays that tagged object (`{tag: "true", fields: []}` or `{tag: "false", fields: []}`), and the declaration file types it as the union of those two objects so a host checks `.tag`. A word bool is a JavaScript boolean. An atom is the source name as a string. A string is `{ string: "hello" }`. `strLen` is the number of scalars, and `strCat` concatenates. The declaration file types `String` as `{ readonly string: string }` and `Atom` as `string`. `muro__canon` prints `"hello"` for the string and `hello` for the atom. `Bytes` and `Slice` are a `Uint8Array`. A view is `subarray`, so it shares the buffer. An out-of-range view is a fresh empty array. `muro__canon` prints a `Uint8Array` as `b"…"`, with the same escapes as a bytes literal. `strBytes` of a string value encodes UTF-8. A closed string literal is already those octets.

A `match` may scrutinize a variable the enclosing arm binds. The element of a list is that variable. The inner match may be the arm or an argument of a constructor, and the function may recurse on the tail. A refusal names the definition it stopped on, and names the construct when it has one.

A lambda is a JavaScript closure. A definition is one function of its live arguments, so the host calls `plus(2n, 3n)`. A function value is curried, so a parameter of type `Nat → Nat` is called as `f(n)`. An unapplied lambda, a definition passed as a value, and a call of a local function are emitted. A wrapper that only passes its one argument on to a function of one argument is that function: `ident` passed as a value is `ident`, and `λ (n : Nat) → f n` is `f`. A partial of a function of several arguments stays an arrow, `(m) => plus(n, m)`, because `plus` takes both arguments at once and the arrow closes over `n`. C, Rust, and Zig still refuse an unapplied lambda, a definition passed as a value, and a call of a local function (`c:lambda: run <name>`). A `gfold2` run from `std:gpu.muro` lowers to nested `for` loops over `Vec` in `j = 0..n - 1` order using `Float32Array`/`Uint32Array` bitcast helpers and `Math.fround` matching `Muro.F32`, and exports `type F32 = number;` in the `.d.ts` and `.d.mts` files when present. A type `F32` with no operator, `Tensor`, `addt`, and `packI` are refused (`c:machine: run <name>`). Any other F32 operator is `c:machine in <def> (<op>)`. A raw `ν`, `Always`, or `~` inside a `run` is refused (`c:stream: run <name>`). A gone variable used as a value is refused (`c:erased`). A string is emitted. A `move cross` and a `read cross` are host effects. The module exports `create` when the book has at least one. The host passes an object of those functions, and `create` does not store it: an ES module is one instance, so two callers pass two objects. The caller invokes `effects.cross_local_at_away()`. The wrapper calls `host.cross_local_at_away({ scheme, place, node })` and returns that value. `node` is the node the place declares, or `null` when the place is ambient. A stay writes no call. A place, a scheme, and a link write no call. A book with no cross is the same bytes as that book with those declarations removed. The name is the one `--node` uses, so a second cross of `local` at `away` is `cross_local_at_away_2`. A run that already took the name keeps it. `create` throws `Error("missing host effects")` when the argument is `null`, an array, or not an object, and `Error("missing host effect <name>")` for the first binding that is missing or not a function, before any call. The declaration files export `HostBoundary`, `HostEffects`, and `create`. The host function takes the boundary and the wrapper takes nothing. A `read cross` whose endpoint is not in the book is refused (`c:host in pong (read): unknown endpoint ping-home`), and a cross with no scheme or no place names that gap. Nothing is written for that refusal. A session endpoint the machine can represent is a synchronous stepper (`init`, `send`, `recv`, `done`, `expected`, `check_trace`). The host owns the transport. A protocol the machine cannot represent, and a session whose payload type has a `repr`, is omitted, and the runs are still written. A run that names a session is refused, and nothing is written. A `repr` emits `decode_<type>` and `encode_<type>` beside the runs. Decode returns `{ok: {value, table}}` or `{error: {path, reason}}` and does not throw. Encode takes the value and the name table and returns `{ok: wire}` or `{error}`. The stepper does not use those codecs. A book data type whose name is an alias this image exports is spelled with `_k`. Those aliases are the `export type` names of the run prelude, the host block, the stepper block, and the repr block.

An exported run also exports `<name>__js` when every argument and the result are host values the backend can name. `<name>__js` calls `<name>`. A `Nat` there is `number | bigint`: a number is an integer from 0 through `Number.MAX_SAFE_INTEGER`, and a larger `Nat` is a bigint. A declared `Bool` is a boolean. A `List` is an array. `String`, and a `Name` whose constructors are `nobits`, `bit0`, and `bit1`, are strings. A `repr` on the type is that boundary. The image export stays `<name>`. A host that wants the run image passes `4n`. A bad value throws `TypeError`. The backend leaves out a function, a stream, a session stepper, and an erased parameter.

A `run` stream is an object: the seed, an environment for values the step closes over, and the step. `uncons` calls the step and returns the head together with a new object for the tail. The original seed stays in place. The step is a function of the module. `half(4n)` is `2n` and `plus(2n, 3n)` is `5n`, the same integers the Nat NIF returns.

A hyphen in a source name folds to `_`. `golden-silence` is `golden_silence`. A name that is already a JavaScript identifier stays, including `zeros`, `fromMaybe`, and `Bit`. A keyword, a host name such as `Array` or `undefined`, or a TypeScript word the declaration file cannot reuse gains `_k`. A character outside that alphabet is an injective `$` escape. The module and the declaration file use that same spelling. Two source names that reach one identifier are refused before any file is written, and the message names both. `a-b` and `a_b` are that refusal. C, Rust, and Zig keep the injective encoding, so `a-b`, `a_b`, and `a_b_2` stay three functions there. A binder is claimed against the function names in the file. A parameter `_` stays `_`, and a second one is `_2`. A helper or a step is `muro__` plus a tag.

The declaration file names the exported runs, the data they build, and each session stepper. A data type with a parameter of sort Type is generic: `List (A : Type)` is `List<A>`, a field `List A` is `List<A>`, a field `List (List A)` is `List<List<A>>`, and a field `List Nat` is `List<Nat>`. An index is not a parameter, so `Vec A n` is `Vec<A>`. `Stream` carries its element. A `Stream Nat` is `Stream<Nat>`, and `muro__uncons` returns a head of that element and a stream of the same element. The seed stays unknown, because the seed is not the element. An erased type parameter of an exported run is a generic of that function. The module does not take it. A type the declaration cannot name stays `unknown`. `I64` in that file is the signed bigint the host sees. Internal runs and steps are not exported. Node and browsers run the module. There is no verified compilation. After the proved fragment, tests and trust take over.

A self-tail call compiles to a loop. Other named recursion is trampolined, so a deep `Nat` recursion stays within the JavaScript stack. A host closure that recurses on itself uses the host stack.

## Limits

- A meeting that marks a party `may fail` is refused with `c:mayfail`.
- There is no verified compilation to JavaScript; after the proved fragment, tests and trust take over.
- `spec` and `evidence` definitions are erased and omitted from the emitted module.

## Related pages

- [Start](start.md) for a walkthrough that checks a book, emits JavaScript, and runs it in Node.
- [Host representations](repr.md) for `repr` codec semantics.
- [The executable](binary.md) for `muro.toml` and `muro gen`.
- [Emit](emit.md) for the backend overview, `--node`, and shared value rules.
