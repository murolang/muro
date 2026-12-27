# JavaScript backend

v1 emits a checked book's `run` terms as one ES module and two declaration files. A session endpoint the machine can represent is a synchronous stepper in the same module. A session it cannot represent is omitted, and the runs are still written. A `repr` emits `decode_<type>` and `encode_<type>` beside those runs. A `move cross` and a `read cross` are `create(host)`. A stay writes no call. Spec and evidence are omitted. There is no verified compilation. After the proved fragment, tests and trust take over. The host translation is not the book.

`mix muro.emit path.muro --backend js` writes `<stem>.mjs`, `<stem>.d.ts`, and `<stem>.d.mts` beside the book and prints those paths, one per line. `Muro.emit_js/1` returns `{:ok, [mjs, dts, dmts]}`. The two declaration files carry the same declarations. `<stem>.d.mts` is the file TypeScript attaches to `import { f } from "./<stem>.mjs"` under `moduleResolution` `bundler`, `node16`, and `nodenext`. `<stem>.d.ts` is the file an extensionless import reads (`import type { F } from "./<stem>"`). `node` runs the module. A `.mjs` file is an ES module without a `package.json`.

C, Rust, and Zig keep the default closed image. JavaScript elaborates with `Muro.IR.elaborate(book, closures: true)`. That flag is the only fork. The default image still refuses an unapplied lambda, a definition passed as a value, and a call of a local function (`c:lambda`).

## Target model

The module is plain JavaScript. Exported runs are `export function` with one parameter per live argument. `run internal` is `function` and is not exported. Generated stream steps are `function` and are not exported. Function declarations are hoisted. `even` and `odd` reach each other through the trampoline.

A lambda is a native arrow function and closes over the bindings in scope. A definition is uncurried. A function value is curried, one argument at a time. The host calls `plus(2n, 3n)`. The host passes a curried function into a higher-order parameter: `map((n) => n + 1n, xs)`. At a definition boundary every leading Π becomes a parameter, including a definition whose body names fewer λs than its type has Πs. `adder := plus`, whose type is `Π (n : Nat) → Π (_ : Nat) → Nat`, is `adder(n, _)`. A second binder of that name is `_2`.

A unary wrapper that only passes its argument on is the function it calls. `tabulate ident` passes `ident`, and `measure (length Nat)` passes `length`. The same rule applies to a function value already in scope and to an internal function. `map (λ (n : Nat) → f n)` passes `f`. The contracted name is the function the wrapper called, so a word boundary stays the residue function the module already used. A partial of a function of several arguments stays an arrow. `map (plus 2)` is `(m) => plus(2n, m)`. That arrow closes over `2n`. The export `plus` takes both arguments at once, so it is not a stand-in for the arrow. `(n) => (m) => plus(n, m)` stays two arrows for the same reason. `(n) => (m) => f(n)(m)` stays two arrows as well: the wrapper applied once must not run `f`.

An immediately applied λ is still a `let`. The argument is evaluated once.

## Values

| Muro | JavaScript |
| --- | --- |
| `Nat` | bigint. `0` is `0n`. `suc` adds one. The host passes `4n`, not `4`. |
| `Unit` | `null` |
| data | `{tag, fields}`. `tag` is the source constructor name. `fields` is the live fields, in order, and is `[]` for a nullary constructor. |
| atom | a string of the source name, with no colon. `:asc` is `"asc"`. |
| pair | a two-element array |
| stream | `{seed, env, step}`. `step(env, seed)` returns `[head, nextSeed]`. |
| `U8` `U32` | at the host boundary, unsigned bigint residues in `0 .. 2^w-1` (`BigInt.asUintN`). Inside the module, unsigned JavaScript `Number` residues in `0 .. 2^w-1` (`& 255`, `>>> 0`, `Math.imul`), converted at the export boundary (including inside `Opt`, pairs, data constructors, closures, and streams). |
| `U64` | unsigned bigint residues in `0 .. 2^64-1` (`BigInt.asUintN`). |
| `I64` | at the host boundary, a signed bigint (`BigInt.asIntN(64)`). `-1n` is `I64` −1. The minimum is `-(2n**63n)`. A signed input is accepted, and the unsigned residue is accepted too. Inside the module the value is that residue, so word operations match `Muro.Word`. `toNat` of `I64` −1 is `2^64−1`. A constructor field stays the residue. |
| word `Opt` | `{k: "none"}` or `{k: "some", v}`. `Unit` is already `null`, so `none` is not `null`. An exported `Opt` of a word is converted at the boundary. |
| word bool | a JavaScript boolean |
| function | a JavaScript function |
| erased field | `undefined`, for the `let` the image marks `:erased`. The payload is ignored. |

An opaque field is not boxed. `erase` and `reveal` are the identity, so a `Nat` stored in a polymorphic field stays a bigint. `fromMaybe` of a `Nat` returns a bigint.

Data constructor tags stay the source strings. Declared `Bool` stays a tagged object, `{tag: "true", fields: []}` or `{tag: "false", fields: []}`, so the canon and the Elixir backend agree: both print `true` or `false`. The declaration file types `Bool` as `{ readonly tag: "true"; readonly fields: readonly [] } | { readonly tag: "false"; readonly fields: readonly [] }`, and a TypeScript host checks `.tag`. `Bool` is not a JavaScript boolean. A word bool is a JavaScript boolean (`WordBool`). `muro__canon` prints both shapes as `true` or `false`, and a single run returns one of the two shapes.

A host representation decodes into this image and encodes it back out. A `boolean` shape is a JavaScript boolean on the wire and the tagged `Bool` object in the value. The run image stays the table above. The wire, the name table, and the results are under Host representations.

## Words

Word operations follow `Muro.Word`. The residue, the shift guards, signed comparison, checked arithmetic, and `div` / `rem` are the same integers the Elixir backend returns.

A shift whose amount is negative or at least the width yields `0`, except a signed `shri` at or past the width: `0` when the word is below `2^63`, and `2^64−1` when it is not. `div` and `rem` are empty on division by zero, and on `I64` minimum divided by −1. Checked `I64` arithmetic succeeds only when the signed result lies in `[−2^63, 2^63−1]`. The payload inside the module is still the unsigned residue: a JavaScript `Number` for `U8` and `U32` (using `& 255`, `>>> 0`, and `Math.imul`, with exact shift, checked-arithmetic, division, and remainder helpers) and a `BigInt` (`BigInt.asUintN(64, ...)`) for `U64` and `I64`. Mixed-width casts and `toU8` / `toU32` / `toU64` / `toI64` / `toNat` convert between `Number` and `BigInt` without losing bits. Byte reads (`muro__bget`, `muro__bunc`, and `sliceFold`) yield `U8` values directly as `Number`, and `muro__btil` / `muro__baft` accept `U8` directly as `Number`. The export wrapper converts host `U8` and `U32` values between `BigInt` and `Number`. `U64` and `I64` residues use `BigInt.asUintN(64, ...)` inside the module, and `toU8`, `toU32`, and the cast helpers also apply `BigInt.asUintN` when a `BigInt` becomes a `Number`. Recursive and internal functions stay on their internal representation.

A type `F32` with no operator, `Tensor`, `addt`, and `packI` are `c:machine`. An F32 operator is `c:machine in <def> (<op>)`. The table is [Machine numbers](../manual/machine.md#f32-and-tensor). `addi` on a word is the word `add`, and it is emitted. `toU8`, `toU32`, `toU64`, and `toI64` are word `of`. They are emitted.

## Match and data

`match` on `Nat` tests `=== 0n` and otherwise binds the predecessor. `match` on data switches on `.tag` and binds `.fields` in order. `match` on an atom switches on the string. A branch that the image marks empty throws `Error("Empty")`. Erased constructor fields are omitted from `fields` and bound as `undefined` where the body names them. The image marks that `let` with layout `:erased`.

A `match` may scrutinize a variable bound by the enclosing arm. The element a list arm binds is that variable. The inner match may be the whole arm or an argument of a constructor, and the function may recurse on the tail. A `run internal` helper is not required for that shape.

The closure image tags a `match` with `:nat`, `{:data, name}`, or `:atom`. The default image stays `{:match, scrut, arms}`, which is what C, Rust, and Zig match on. That image does not instantiate the element a parameter stands for, so C, Rust, and Zig still refuse the same books.

## Recursion

Named recursion is stack-safe. A self-tail call, the call that sits directly on the pure `match` or `let` spine of its own function, compiles to a loop: the arguments are bound, the parameters are assigned, and the loop continues. Other named recursion, including a call under `suc` and a mutual tail call, is trampolined. A trampoline step is a tagged object, `{ muro__go: f }`. A function value the book returns stays a function. Calls inside one recursive function to another function in the same set pass the trampoline stack. A call from outside that set enters through one bounce.

A host closure that recurses on itself uses the host stack. The trampoline covers the functions the book names.

A self-tail `count` of one million steps returns the same nat as the Elixir backend. On one machine, five JavaScript calls took 23 ms altogether and three Elixir calls took 80 ms, after 33 ms to build the Peano argument. Two hundred calls of `count` at one thousand took 2.2 ms in JavaScript and 1.2 ms in Elixir. Mutual `even` at twenty thousand, five times, took 2.6 ms in JavaScript and 0.2 ms in Elixir: each JavaScript step is a trampoline thunk, and the Elixir call is a tail call. The emitter before this loop overflowed the JavaScript stack on the million-step call.

`let` and `match` that contain no named recursion stay immediately invoked functions, so a branch stays an expression.

## Strings

`String` is a sequence of Unicode scalars. A literal is `"hello"`, with escapes `\\`, `\"`, `\n`, and `\u{…}`. The module boxes it as `{ string: "hello" }`. An atom stays a JavaScript string of the source name, so a host that already passes `"asc"` keeps doing that. `muro__canon` prints the box as `"hello"` and the atom as `hello`. Length is the number of scalars: `muro__slen` counts code points. `strCat` concatenates and `strEq` compares the text. A string and an atom stay distinct.

`Bytes` and `Slice` are a `Uint8Array`. A literal is `new Uint8Array([...])`. A view is `subarray`, which shares the buffer. An out-of-range view is a fresh empty array. Length is `BigInt(arr.length)`. An octet index is a bigint, and `sliceGet` returns `{k: "some", v}` or `{k: "none"}`. `muro__canon` prints the array as `b"…"`, including `\xHH` for an octet that is not printable ASCII. The declaration file types both as `Uint8Array`. A data type the book names `Bytes` or `Slice` takes the `_k` suffix, the same way `String` does. `strBytes` of a computed string is `TextEncoder.encode`. A closed string literal is already the array.

The declaration file types `String` as `{ readonly string: string }` and `Atom` as `string`. A data type the book names `String` is `String_k`, the same suffix a reserved word takes. This backend emits a string. It is not one of the refusals below.

## Host boundary

`muro__data(tag, ...fields)` builds a constructor value. `muro__uncons` forces one step and returns `[head, tail]`. `muro__canon` prints a value for tests: a bigint or number as decimal, a negative bigint as its unsigned 64-bit residue, `null` as `tt`, a boolean or an atom string as that text, a string box as a quoted literal, a pair as `(a,b)` with no spaces, data as `tag` or `tag(a,b)`, `none` / `some(v)`, a stream as `stream`, and a function as `fn`. An atom string prints unquoted. The canon string of `I64` −1 is `18446744073709551615`, which is what the Elixir walker prints for the residue. A host that calls the export reads `-1n`.

The host boundary is the exported function. `I64` parameters and results use `BigInt.asIntN(64)` on the way out and `BigInt.asUintN(64)` on the way in, so `-1n` and the residue `2^64−1` are the same word. `U64` uses `BigInt.asUintN(64)` in both directions. `U8` and `U32` accept a `Number` or a bigint on the way in. A bigint is `Number(BigInt.asUintN(w, x))` and a `Number` is masked (`& 255` or `>>> 0`). The way out is a bigint. A spec alias is reduced before that conversion, including a nullary alias, an alias of an alias, a spec function of any arity, and a beta redex. The conversion covers exported `Opt`, pair, data constructor, closure, and stream shapes. An exported `Opt` or pair of `U64` or `I64` is converted the same way, and the call result is bound once. Internal functions, workers, and stream steps see the internal residue.

Both declaration files export the runs the module exports, plus `muro__data`, `muro__uncons`, and `muro__canon`. They also export `<name>__js` for each run under JavaScript values. A book with a `repr` also exports the codecs, `ReprDecode<T>`, and `ReprEncode`. Parameter names are the same spellings as the module. A function parameter whose layout is an arrow is a curried TypeScript arrow. Data is a union of `{tag, fields}`. A data type with a parameter of sort Type is generic, in the order written. `List (A : Type)` is `List<A>`. A field `A` is `A`, a field `List A` is `List<A>`, a field `List (List A)` is `List<List<A>>`, and a field `List Nat` is `List<Nat>`. An index is not a parameter: `Vec A n` is `Vec<A>`, and `Fin` stays a plain alias. A type the declaration cannot name stays `unknown`.

`Stream` carries its element. The seed and the environment stay `unknown`, because the seed is not the element. The step returns `[A, unknown]`. `muro__uncons<A>` takes `Stream<A>` and returns `[A, Stream<A>]`. An erased type parameter of an exported run is a generic of that function, and the module does not take it. `length` is `length<A>(xs: List<A>)` in the declaration and `length(xs)` in the module. `Bool` stays the tagged union of `true` and `false`. The file documents `I64` as the signed bigint the host sees. Internal runs and steps are omitted. Type names that TypeScript reserves (`string`, `String`, `Nat`, a keyword) gain the same `_k` suffix as a colliding value spelling, including a type parameter. The kernel string keeps the name `String`.

A source name folds `-` to `_`. `golden-silence` is `golden_silence`. A name that is already a JavaScript identifier stays as written: `zeros`, `a_b`, `a_b_2`, `fromMaybe`, and `Bit`. `Bit` is a legal JavaScript identifier. A strict-mode keyword, a host name (`undefined`, `Array`, `NaN`, `eval`, `arguments`), or a TypeScript word the declaration file cannot reuse gains `_k` (`function` is `function_k`, a type named `string` is `string_k`, and a type named `String` is `String_k`). A character that is not in the identifier alphabet after that fold (`?`, `!`, `'`, a leading digit, any other scalar) is an injective `$` escape. The module and the declaration file use that same spelling. A binder is claimed against the function names and the step names in the file, so a parameter `id` does not hide a function `id`. A parameter `_` stays `_`, and a second one is `_2`. A helper or a step is `muro__` plus a tag (`muro__step_0`).

Two source names that reach one identifier are refused before any file is written, and the error names both. `golden-silence` and `golden_silence` are one identifier. `a-b` and `a_b` are one identifier. A reserved-word rewrite collides the same way: `function` becomes `function_k`, so a book that also defines `function_k` is refused. C, Rust, and Zig keep the injective encoding, where `z` doubles, `_` is `zu`, and `-` is `zd`, so `a-b`, `a_b`, and `a_b_2` spell three ways (`azdb`, `azub`, `azubzu2`).

## Host effects

A `move cross` and a `read cross` are host effects. The module exports `create` when the book has at least one. The host passes an object of those functions. `create` does not store the object. An ES module is one instance, so a module-level binding would be shared by every importer. Two callers pass two objects.

```js
import { create, kept } from "./place.mjs";

const fx = create({
  cross_local_at_away(boundary) {
    // boundary is { scheme: "local", place: "away", node: "a" }
    return 7n;
  }
});

fx.cross_local_at_away(); // 7n
kept();                   // 0n
```

The wrapper takes no arguments. It calls `host.cross_local_at_away({ scheme, place, node })` and returns that value. `scheme` and `place` are the source names. `node` is the node the place declares, or `null` when the place is ambient. The name is the one `--node` uses. `examples/place.muro` has one cross, `cross_local_at_away`. `examples/located.muro` has three readings of `local` at `away`, so the names are `cross_local_at_away`, `cross_local_at_away_2`, and `cross_local_at_away_3`. A stay writes no call. A place, a scheme, a link, and an endpoint with no cross do not add `create`. A book with no cross is the same bytes as that book with those declarations removed. A run has no seat, so `kept` stays `export function kept`. A run that already took `create` keeps that export, and the factory is `create_2`.

`create` throws before any call. An argument that is `null`, an array, or not an object throws `Error("missing host effects")`. The first binding that is missing or not a function throws `Error("missing host effect <name>")`. Extra keys are ignored. There is no timeout. The reply is whatever the host function returns. The declaration file types it as `unknown`, because a move carries no payload. The payload stays on the session.

```ts
export type HostBoundary = {
  readonly scheme: string;
  readonly place: string;
  readonly node: string | null;
};
export type HostEffects = {
  readonly cross_local_at_away: (boundary: HostBoundary) => unknown;
};
export function create(host: HostEffects): {
  readonly cross_local_at_away: () => unknown;
};
```

A book data type whose name is an alias this image exports is spelled with `_k`. Those aliases are the `export type` names of the run prelude, the host block, the stepper block, and the repr block. The emitter renames a book type that would collide with one of them, so each image alias is exported once.

The `.d.ts` and the `.d.mts` carry that same text. A `read cross` uses the scheme the endpoint names, not the reading's name. A `read cross` whose endpoint is not in the book is refused, and nothing is written: `c:host in pong (read): unknown endpoint ping-home`. A cross with no scheme is `c:host (move): unknown scheme`. A cross with no place is `c:host (move): unknown place`. A reading with no place is `c:host in <name> (read): unknown place`.

`examples/session-calls.muro` declares places and endpoints and no cross, so it emits its session steppers and does not export `create`. `examples/seated.muro` links across places. A link writes no call. The session there is not a stepper, the runs are written, and there is no `create`.

## Unsupported

A book that contains one of these is refused before any file is written. The message names the definition, and the construct when the refusal has one. The first matching declaration in the book wins. A cross that cannot name its binding is refused before a session is planned. A run that names a session is refused before a session is planned.

`c:host in pong (read): unknown endpoint ping-home` is a reading whose endpoint is not in the book. `c:machine in addT (Tensor)` is `addT` in `examples/nx_add.muro`. An F32 operator is `c:machine in <def> (<op>)`, for example `c:machine in saxpy (fadd)`. A type `F32` with no operator stays `c:machine in <def> (F32)`. `c:stream in bad (ν)` is a raw `ν`. `c:erased in use` and `c:unsupported in bad` name the definition and have no construct. A declaration with no name still names the construct: `c:host (move): unknown scheme`. `c:session in use (session)` is a run that names a session.

- `c:machine`. A type `F32` with no operator, `Tensor`, `addt`, and `packI`, including `examples/nx_add.muro`. An F32 operator is `c:machine in <def> (<op>)`. `addi` on a word is emitted.
- `c:stream`. A raw `ν`, `Always`, or `~` inside a `run`. A `run` whose type is `Stream` is emitted. An `evidence` `Always` or `~` is omitted with the other evidence.
- `c:erased`. A gone variable used as a value.
- `c:session`. A run that names a session, a conformance, a meeting, an endpoint, a reading, a choreography, a talk, a seat, a link, or a relay. The book is refused and nothing is written. A session the machine cannot represent is omitted when no run names it, and the runs are written. The default Elixir emit omits order checks for a session it cannot prepare and still writes the runs. A conformance or a meeting on its own does not refuse the book: a representable endpoint is the stepper.
- `c:host`. A `move cross` or a `read cross` that cannot name the binding. The message names the gap: `unknown scheme`, `unknown place`, or `unknown endpoint <name>`. A place, a scheme, a stay, and a link are written. A book with no cross is unchanged. The default Elixir emit still writes the sessions in that book.
- A session payload whose type has a `repr`, including a field of a payload data type and a `Nat` bound when `Nat` has a `repr`. That session is omitted when no run names it, and the runs are written. The stepper uses the run image. The `repr` declarations are still `decode_*` and `encode_*` in the same module. The default Elixir emit still writes that book.

OTP and `--node` are not this backend. A lambda is a closure, and this backend emits it. A `repr` is a codec in this module.

## Committed modules

`mix muro.gen` and `mix muro.init` accept `backend: js`. A JavaScript entry names a target ending in `.mjs`, omits the module, and also writes the `.d.ts` and the `.d.mts` beside it. Both declaration paths are reserved the way a C header is reserved. The files are not formatted. The comment mark is `// `. `mix muro.gen --check` compares the module and both declaration files with the book. A hand-edited body, a header version that is not the running Muro, a body that is not what the book emits, a book that changed under the file, or a missing file fails the check for that path.

## Out of scope

- the browser DOM. The module does not read or write the DOM. A page may import the module and pass host functions to `create`. `test/muro_emit_js_host_test.exs` loads that module under Chromium headless (`--dump-dom` on a local file) and checks the text the page writes. The probe accepts `/usr/bin/chromium`, then `chromium`, `chromium-browser`, `google-chrome`, `google-chrome-stable`, and `chrome` on `PATH`, then `/Applications/Google Chrome.app/Contents/MacOS/Google Chrome` and `/Applications/Chromium.app/Contents/MacOS/Chromium`. When none of those is installed, that test skips with `chromium/chrome is not installed; Node still runs the same module`. The Node run of the same module always runs, including in CI, where Node is installed and Chromium is not. This backend does not provide a DOM API.

## Differential testing

Tests elaborate the same book twice. Elixir comes from `Muro.emit_file/3`, compiled in the test, and walked to the canon string above. JavaScript is the emitted module, imported by a driver, and printed with `muro__canon`. Streams are compared by forcing a prefix with `Enum.take` on one side and `muro__uncons` on the other. The original seed is forced twice to check that `uncons` does not mutate it. CI installs Node and runs these differentials. When `CI` is set and `node` is missing, the file fails. When `CI` is unset and `node` is missing, the differentials are skipped.

A layout-directed Elixir walk treats `{:suc, _}` as a `Nat` before it treats an atom-headed tuple as a constructor. A pair of `Nat`s is printed as a pair. Atoms and nullary constructors print without a colon, so the atom `:b0` and the JavaScript string `"b0"` that carries it both print `b0`. A string prints as a quoted literal, so the atom `b0` and the string `"b0"` do not print the same text. `:nil` and `{tag: "nil", fields: []}` both print `nil`.

## Sessions

A session endpoint is one exported object. The name is the session's JavaScript spelling (`grant-end` is `grant_end`). A host name gains `_k`, so the session `window` is `window_k`. `done?` is the method `done`. The generated code is synchronous. It does not start a process, and it does not talk to a peer. The host sends and receives on its own transport.

```js
let state = ping.init();
ping.expected(state);                 // { k: "recv", type: "nat" }
const step = ping.recv(state, 0n);   // { ok: state } or { error }
state = step.ok;
ping.done(state);                     // true or false
ping.check_trace([{ k: "recv", value: 0n }, { k: "send", value: 1n }], { complete: true });
```

`init` returns the state. A parameterized session takes one bigint nat per parameter: `stream.init(0n)`. The wrong arity, or a nat that is not a non-negative bigint, returns `{ error: { message } }` and does not throw.

`send` and `recv` return `{ ok: state }` or `{ error: { unexpected: true, step, expected, value } }`. `value` is the host value unchanged. `step` is the string the Elixir order checker uses: the book path, the line, the session, the ordinal, and the action.

`expected` is `"done"`, `{ k: "send", type }` or `{ k: "recv", type }`, or `{ k: "send_pick", labels: ["b0", "b1"] }` or `{ k: "recv_pick", labels: ["b0", "b1"] }`. A type is `"nat"`, `"bit"`, `"unit"`, `{ k: "pair", left, right }`, `{ k: "record", fields }`, `{ k: "vec", elem, len }`, `{ k: "data", name, args }`, or `{ k: "nat_at_most", max }`.

A payload is the run image. A nat is a bigint. A bit is `"b0"` or `"b1"`. Unit is `null`. A pair is a two-element array. A record is an object whose keys are the field names. A vector is an array. Data is `{ tag, fields }`, including declared `Bool`. A choice is `{ k: "pick", label: "b0" }` or `"b1"`, passed to `send` on a chooser and to `recv` on a brancher.

`check_trace` replays `{ k: "send", value }` and `{ k: "recv", value }`. A prefix is valid and returns `{ ok: true }`. A bad step returns `{ error: { index, unexpected: true, step, expected, value } }`. `{ complete: true }` also requires `done`, or `{ error: { index, incomplete: true, step, expected } }`. A parameterized session takes `{ args: [0n] }`. A missing or wrong-length `args` list returns `{ error: { message } }`.

A book may declare runs and sessions together. The runs stay exported functions. A state is opaque. `muro__session` is the only field the declaration file names.

A session that is not a stepper is omitted. The runs stay. That is a protocol the machine cannot represent, a payload type that has a `repr`, or a declaration that is not an endpoint. The codecs for those representations are still written. The stepper does not call them, and its payload stays the run image. A book that imports the session emits when its own runs do not name it. A representable endpoint the book imports is still a stepper in that module.

The declaration file exports `SessionStepper` and one `export const` per session. `init` may return a state or `{ error: { message } }`. `send` and `recv` return `{ ok }` or `{ error }`.

An `async` wrapper that loops on `expected` and waits for the host is not emitted.

## Host representations

A `repr` emits `decode_<type>` and `encode_<type>` after the runs and the session steppers. The names are the snake case the Elixir module uses: `decode_entry`, `encode_entry`. A book with no `repr` emits no codec. The declaration file types each codec. A run may still export `<name>__js`, as [JavaScript values](#javascript-values) describes.

Decode takes the host value and an optional name table. One argument starts from an empty table. Encode takes the value and the table. There is no one-argument encode. A missing or malformed table is `{ error }`. Decode and encode do not throw on host input. `muro_repr_table_new` and `muro_repr_table_names` throw when the caller builds a table wrong.

```js
const decoded = decode_entry({ id: 3, enabled: true });
// { ok: { value, table } } or { error: { path, reason } }
if (Object.hasOwn(decoded, "ok")) {
  const wire = encode_entry(decoded.ok.value, decoded.ok.table);
  // { ok: wire } or { error: { path, reason } }
}
```

`ok` may be `null`. A host tests `Object.hasOwn(result, "ok")`.

The value is the run image. A decoded `Nat` is a bigint. Declared `Bool` is `{tag: "true", fields: []}` or `{tag: "false", fields: []}`. Unit is `null`. A pair is a two-element array. Data is `{tag, fields}`. The name table is `{ by_name, by_index }`. `by_index` keys are the decimal index (`"0"`, `"1"`). `muro_repr_table_new()` builds an empty table, and `muro_repr_table_new(names)` interns a list of strings in order. `muro_repr_table_names(table)` reads the names back. A book with no `interned string` keeps the table empty. Decode copies the table when it interns a name and returns the same table object when it does not. Encode does not extend the table.

The host wire is the shape the `repr` names. A `boolean` is a JavaScript boolean. An `integer` is a number `Number.isInteger` accepts, or a bigint. A decoded nat at most `Number.MAX_SAFE_INTEGER` encodes as a number. A larger bigint encodes as a bigint. Encode does not apply the nat guard. A string is a JavaScript string. A string-key map is an object with a null prototype, so `"__proto__"` is an own key. Decode accepts that object, and an object whose prototype is `Object.prototype`. A date or a class instance is not a map. A map that uses an atom, a number, or `null` as a key is a `Map`. An atom on the wire is `muro_repr_atom(name)`: `{ atom: name }` with `Symbol.for("muro.repr.atom")`. A plain `{ atom: "yes" }` without that symbol is a map. `null` is nil.

`path` is an array. A field name is a string. A tuple index is a number. An atom key is `{ atom: name }`. A `map_of` key failure is `{ k: "key", key }`. `reason.k` is `not_boolean`, `not_integer`, `negative_integer`, `nat_too_large`, `not_map`, `not_list`, `not_tuple`, `not_string`, `missing_key`, `unexpected_key`, `nil_not_allowed`, `no_variant`, `wrong_tuple_size`, `expected`, `ambiguous_key`, `too_many_names`, `keys_collide`, `bad_table`, `bad_value`, `no_name`, `reserved_name`, `duplicate_key`, `constraint`, `not_timestamp`, `not_integer_string`, `not_decimal`, `too_many_decimal_places`, or `not_exact_decimal`. `constraint` names the constructor and the field index. The declaration file adds a reason only when the book uses it. The original host value stays on the reason. `no_variant` names the constructor tags in declaration order.

A plain `integer` above `1_000_000`, and a negative integer, fail on decode. Plain `integer string` uses that same cap. `integer wide`, `integer to N`, `decimal`, `decimal rounded`, and `signed` are the shapes [Host representations](../manual/repr.md#decimals-wide-integers-and-signs) states. `decimal s rounded` rounds a host number half to even and reads a decimal string exactly. The exact shapes: `wide` has no cap, a number is an integer only when it is a bigint or `Number.isSafeInteger` accepts it, and `1.0` is `1` on this host. `timestamp` and `timestamp minutes` do not use the cap: a decoded instant is a bigint, including one above `1_000_000`, and encode writes the UTC string. An evidence field `Le a b` from `std:le.muro`, each end a numeral or an earlier `Nat` field, is `null` in `fields`. Encode drops it. `1` and `1.0` are the same JavaScript number, so a host value that is an integer decodes as that integer. A list and a tuple are both arrays. A choice that accepts both tries the constructors in declaration order, and the first match wins. JavaScript has no improper list and no invalid UTF-8 string. `JSON.stringify` drops the atom symbol, so a stored atom comes back as a plain object and is a map. `else` replaces a failure at that position. It does not replace `ambiguous_key`. Encode ignores a fallback.

A session stepper does not use these codecs. Its payload stays the run image. A session whose payload type has a `repr` is still omitted. The runs of that book are written, and so are `decode_*` and `encode_*`.

The declaration file exports `ReprPath`, `ReprReason`, `ReprTable`, `ReprDecode<T>`, and `ReprEncode`. `decode_<type>` returns `ReprDecode` of the run-image type. `encode_<type>` takes that type and a `ReprTable` and returns `ReprEncode`.

## JavaScript values

An exported run whose arguments and result this backend can name also exports `<name>__js`. The image export stays `<name>`. `<name>__js` calls `<name>`. The host passes ordinary JavaScript values and gets them back. The run image, the cons spine, and the `bit0` / `bit1` tree stay on `<name>`.

| Muro | `<name>__js` |
| --- | --- |
| `Nat` | `number \| bigint`. A number is an integer from 0 through `Number.MAX_SAFE_INTEGER`. A larger `Nat` is a bigint. Zero is `0` or `0n`. A negative value is refused. A number that is not an integer in that range is refused, and the host passes that magnitude as a bigint. The image export still takes a bigint, so a host that calls `<name>` passes `4n`. |
| declared `Bool` | a JavaScript boolean. The type is named `Bool`, has no parameters, and its constructors are nullary `true` and `false`. The image stays `{tag, fields}`. |
| `List` | an array, in order. The element is converted by the same rules. A type parameter is returned as the host passed it. `length` is `length__js<A>(xs: readonly A[]): number \| bigint`. |
| `String` | a JavaScript string of well-formed Unicode. The image stays `{ string }`. |
| `Name` | a JavaScript string, when the type is named `Name`, has no parameters or indices, and its constructors are nullary `nobits`, unary `bit0`, and unary `bit1`. The bits are the UTF-8 bytes of the string, eight bits to a byte. The most significant bit of the first byte is the outermost constructor. `bit1` is 1 and `bit0` is 0. `nobits` ends the spine. The empty string is `nobits`. A tree whose length is not a multiple of eight, or whose bytes are not UTF-8, is refused. |
| `Unit` | `null` |
| atom | a string of the source name |
| `U8` `U32` `U64` `I64` | a bigint. The wrapper calls the image export, so `BigInt.asUintN` or `BigInt.asIntN` runs once, on that export. |
| word `Opt` | `{k: "none"}` or `{k: "some", v}`, and `v` is converted |
| word bool | a JavaScript boolean |
| pair | a two-element array |
| `Bytes` `Slice` | a `Uint8Array` |

A `repr` on a type is the boundary for that type, including a field and a list element. The wrapper calls `decode_<type>` and `encode_<type>`. One name table is created inside the wrapper and threaded from the first argument through the result. The host does not pass the table. `repr Nat := integer` uses that codec, so an integer above `1_000_000` fails on the way in. The builtin `Nat` row above has no such cap. `Key` is a string where a `repr` says so: a literal such as `"*"` and an interned string. A `Key` with no `repr` is left unwrapped.

`else` is typed as the inner shape. The codec still applies the fallback when the inner shape does not match. An open map (`map open { … }`) is omitted. A `map_of` whose keys are strings, string literals, or a union of those is `{ readonly [key: string]: … }`, which is the object `encode_<type>` returns for string keys. A `map_of` whose keys are not strings is omitted. A `repr` wire that refers to itself with no host shape in between is omitted. An atom constant is omitted, because that wire value is `muro_repr_atom`.

Both declaration files spell these wrappers with the host shapes. `Nat` is `number | bigint` on `<name>__js`. A caller passes a number or a bigint with no cast. The result is that same union, so a binding of the result uses `number | bigint`. The image declaration stays `Nat`, and its comment still says that a host of the image passes `4n`.

A bad value throws `TypeError`. The message is `<name>__js: <reason>`. `reason` is `not_integer`, `negative_integer`, `not_boolean`, `not_list`, `not_string`, `not_tuple`, `not_null`, `not_bytes`, `bad_name`, `nat_too_large`, `bad_value`, or the `reason.k` returned by the codec. The TypeScript return type stays the host value.

The wrapper is omitted when a parameter or the result is a function, a stream, a data type this backend cannot name, or an erased value. A session stepper is omitted. `Maybe` is omitted unless a `repr` covers that type. The image export of the run remains. A generated step is omitted. When `<name>__js` is already the name of another binding in the module, that one wrapper is omitted. When a helper in this section would reuse a name the module already bound, the section is omitted.

The section is appended after the image, the steppers, and the codecs. A book that gains no wrapper is byte-identical to the module this backend wrote for the image alone.
