---
title: Cortex-M
slug: cortex-m
order: 17
summary: Zero-heap ARM Cortex-M Thumb assembly (--backend asm) for Nat runs, zero-heap protocol runs, and session steppers, with partial-book filtering, symbol prefixes, and QEMU verification.
---

# Cortex-M

In brief: `muro emit path.muro --backend asm` (or `mix muro.emit path.muro --backend asm`) writes `<name>.s` next to the book for ARM Cortex-M targets with zero heap allocation. It emits `Nat` runs, zero-heap protocol runs, and a zero-heap stepper for each session in the supported fragment; a session outside the fragment is omitted with a comment.

## Quick start

Emit Cortex-M assembly:

```
muro emit path.muro --backend asm
muro emit path.muro --backend asm --asm-skip-unsupported --asm-prefix ws_
```

To manage generated assembly in an embedded project, configure `muro.toml` with `backend = "asm"` and run `muro gen`:

```toml
muro = "0.28.41"
backend = "asm"

[[modules]]
book = "muro/frame.muro"
target = "src/frame.s"
```

See [The executable](binary.md) for `muro.toml` and `muro gen`.

## What is emitted

`--backend asm` writes `<name>.s` next to the file and prints that path. The text is GNU assembler, unified syntax, Thumb, for Cortex-M0 (`.arch armv6-m`, `.cpu cortex-m0`). A Cortex-M3 or Cortex-M4 can run this M0 image as a subset. High-throughput servers stay on `--backend c` and `--backend rust`. This backend is the zero-dependency bare-metal image: no C compiler and no libc sit between the emitter and the chip. The trusted base is the emitter, the GNU assembler and linker, and the core. The emitted text is tested against `Muro.IR.Eval` on QEMU, not proved. There is no verified compilation. After the proved fragment, tests and trust take over.

The file is one of two images, chosen from the book's live layouts. A book that stays in the **Nat fragment** is unchanged. Every exported or internal `run` returns `Nat` and takes at most four `Nat` parameters. The body is `var`, `ze`, a closed numeral, `suc`, a call of at most four Nat arguments, a `let` of `Nat`, or `match` on `zero` / `suc`. Evidence is omitted. `run internal` is a non-exported label. `half(4)` is `2` and `plus(2, 3)` is `5`, the same integers the Nat NIF returns. `Nat` is a boxed Peano object in an 8 KiB `.bss` arena: a tag word and a predecessor pointer. `muro_suc` bumps the arena cursor; exhaustion traps (`bkpt`, then a tight loop). `muro_from_u64` and `muro_to_u64` convert to and from a host integer for the test harness.

A book whose live layouts are words (including `I64`), `Nat`, all-nullary data, `Opt` of a one-word payload or of `U64` or `I64`, byte slices, single-constructor `unboxed data` of words, tags, that `Opt`, and slices, and a non-recursive single-constructor boxed type whose fields are words, `Nat`, `I64`, or those same layouts is the **protocol fragment**. `I64` uses the `U64` layout. `Nat` there is a checked 64-bit word, not a Peano chain. The image does not call `muro_suc`, does not touch the arena, does not call libc, and does not use semihosting. `suc`, the library `plus`, the standard `times`, and `bytesCat` trap on overflow by calling `muro_trap` (`bkpt`, then a tight loop). A protocol book that does not use those four contains no `bkpt`. Print and exit stay in the test harness, as they do for a Nat run. The host owns every buffer: the generated code only reads input slices, and a run that reaches `bytesCat` writes into a caller-provided output buffer. A book in which every run stays in the Nat fragment is still the arena image above.

### ABI

The calling convention follows AAPCS, and where it does not cost anything it follows the C image in `Muro.Emit.C`, so a C host on the same chip can call the generated labels.

The first four words of arguments arrive in `r0`-`r3`. Arguments past those registers go on the stack. An 8-byte-aligned value (`U64`, `I64`, or `Nat`) starts at an even register or an 8-byte-aligned stack slot, and may be split when it starts in registers. A composite parameter is read from where it arrived: a register word is saved, and a stack word is loaded at the use. A spilled stack argument stays in the slot where it arrived, and the function reads that slot. A composite result is written through the hidden pointer. A call copies one outgoing stack word at a time, and it does not store a word the outgoing slot already holds, including a word stored for an earlier call in the same function, when the callee is a function this image emits or a runtime helper that takes only register arguments. Those helpers push before they write, so every stack store they do sits below the stack pointer they were entered with; `muro_bytes_put` stores only into the caller's local cursor and caller-provided output buffer, never into outgoing stack slots, and the other helpers do not store through a pointer argument. Any other call stores the word again, including a call whose name this image does not emit and a call written in a fixed instruction sequence. A call whose result is the function result passes that pointer on. A virtual register is assigned one of `r0`-`r6`, then `r12`, then `r8`-`r11`. `r0`-`r3` and `r12` are caller-saved. `r4`-`r6` and `r8`-`r11` are callee-saved, so a value that is live across a call takes one of those, and a high register is moved with `mov`. A copy from one low register to another is `movs` (the ARMv6-M encoding); those copies run only where the flags are dead. What still does not fit is spilled to the stack. `r7` is scratch: it builds an address past 1020 bytes (`add r7, sp, r7`, or `add r7, sp, #1020` when the slot is in 1024..1144) and breaks a copy cycle. A fixed sequence keeps that window when none of its instructions write `r7`. A `bl` keeps it when the callee is a helper the image emits and that helper either never writes `r7` or pushes `r7` and pops it before returning. Any other write, and any other `bl`, drops the window. A label drops it too. On a far frame a load or store of `r8`-`r12` uses `r6`, so the window stays. A near frame still stages that word in `r7`. `r6` is reserved as that auxiliary when the frame is far. The prologue pushes the callee-saved low registers the function uses (`r4`-`r6`, and `r7` when it is scratch or a high register is saved), and `lr` when the body calls or leaves a block with `bl`. Each callee-saved high register the function uses (`r8`-`r11`) is then moved into one of those low registers and pushed, and restored with `pop` and `mov` before the low registers are restored. Thumb-1 `push` cannot name `r8`-`r11`. `r12` is caller-saved and is not saved. The frame does not reserve a slot for those saves. A leaf that does neither returns with `bx lr`. The local frame is allocated either way, so a leaf that spills or builds a composite still subtracts that frame before it returns. Those registers are restored on the way out. The frame subtraction is chosen so `bl` sees an 8-byte-aligned `sp`. A single `sub` encodes at most 508 (Thumb `imm7` in units of 4); a wider frame is several of them.

Layouts, in words:

- **Words.** `U8`, `U32`, and `WBool` occupy one register (`U8` is zero-extended). `U64` and `I64` are 64-bit AAPCS values (the low word then the high word, in an even-odd register pair or two stack slots). A 64-bit multiply, compare, or bitwise op is a small software sequence or helper; it does not allocate or call libc. `I64` addition, subtraction, multiplication, bitwise ops, equality, and `shli` are those bit patterns. `lti` and `lei` compare the high words as signed and, when those agree, the low words as unsigned. `shri` of `I64` is an arithmetic shift: an amount of 64 or more is 0 when the sign bit is clear and all-ones when it is set. `divi` and `remi` of `U8`, `U32`, and `U64` call `muro_udiv64` or `muro_urem64`, emitted only when the book uses them. A zero divisor is `wnone`. `divi` and `remi` of `I64` call `muro_sdiv64` or `muro_srem64`. A zero divisor is `wnone`, and so is the minimum over -1. The quotient truncates toward zero and the remainder takes the sign of the dividend. `addi`, `subi`, and `muli` wrap, so `subi (toI64 0) n` negates, and the minimum negates to itself. `addc`, `subc`, and `mulc` of `I64` are `Opt I64`, and `wnone` when the signed result lies outside [-2^63, 2^63-1]. A cast between `U64` and `I64` keeps both words. `asU8` and `asU32` keep the low bits. `asI64` of `U8` or `U32` zero-extends. `toI64` of a closed `Nat` is the low 64 bits. Do not silently truncate: a WebSocket 64-bit length is built with `muli (be32 s i) (toU64 4294967296)`. `U64` `muli` wraps. It is `muro_umul64`, and it is not the checked `Nat` multiply.
- **`Nat`.** Two words, low then high, the same alignment and registers as `U64`. A result is `r0`/`r1`. `suc` and the library `plus` are `adds`/`adcs` and call `muro_trap` when the add overflows 2^64-1. The standard `times` (the body in `std:word.muro`, including a copy under another name, while `plus` is still the library definition) calls `muro_nmul64`. That helper traps when the 64 by 64 product does not fit in 64 bits. Cortex-M0 has no widening multiply. The helper multiplies 16-bit halves and keeps the low 64 bits only when the high 64 bits are zero, so `(2^32-1)^2` is kept and `2^32 * 2^32` traps. A `match` on `zero` then `suc` compares the word with 0 and decrements it, borrowing from the high word. The predecessor is bound only on the `suc` arm, so a `zero` arm that names the same variable still sees the outer binding. `toU64` of a `Nat` and `toNat` of a `U64` are moves. `toU32` and `toU8` keep the low bits. `toNat` of a `U8` or `U32` zero-extends. `toNat` of `I64` is refused. A numeral above 2^64-1 is `nat: numeral does not fit in u64`. A different body of `plus` or `times` stays the recursive term. `pred` is that one match. `max`, `min`, `minus`, and `compare` are not rewritten on this image. A book that stays entirely in the Nat fragment still uses the Peano arena, not this word.
- **All-nullary `data`.** An enum tag in one register, constructors in book order, the same idea as C's enum. `match` is a compare-and-branch.
- **`Opt` of a one-word payload** (for example `sliceGet`). A tag and a value, returned in `r0`/`r1`. `wnone` is tag 0; `wsome` is tag 1. **`Opt U64`** and **`Opt I64`** are four words: the tag, a zero pad, then the 64-bit value on an even word. It is returned through the hidden result pointer, like a struct of that size.
- **`Slice`.** Two words `(p, n)`, matching C's `typedef struct { const uint8_t *p; size_t n; } muro__slice`. `p` is never null. Only an empty literal and an out-of-range or missed view (`sliceSub` out of range, `sliceAfter` with no hit) point at the one-byte `.rodata` label `muro_empty_bytes`. An in-range empty view (for example `sliceUntil` when the first octet matches) is `{p + off, 0}` and points into the host buffer, and an empty slice the host passes keeps the host's pointer, so a host must test `n == 0`, never the pointer. A view (`sliceSub`, `sliceUntil`, `sliceAfter`) is pointer arithmetic and shares the host buffer. A slice argument or result is two consecutive AAPCS slots (`r0`/`r1` when it is the result).
- **Unboxed structs, and flat boxed structs.** `unboxed data` whose fields are words, all-nullary tags, slices, or `Opt` of a one-word payload or of `U64` or `I64`, and a non-recursive single-constructor boxed type whose fields are all live and have those layouts or `Nat`. `Head` in a WebSocket frame book (seven `U64` fields, 56 bytes) is the unboxed shape. Each live field occupies at least one whole word (a `U8` field is a word, not a packed byte), a `U64`, `I64`, or `Nat` field starts on an even word, and the size is rounded up to 8 bytes when the struct holds a `U64`, an `I64`, or a `Nat`. Padding words are zero. A product of words such as `Head` matches C; a C struct of packed bytes does not match, so a host declares word-sized fields. A composite of 4 bytes or less, which here is a struct of one one-word field, is passed and returned in `r0`, as AAPCS does. A larger composite is returned the AAPCS way: the caller allocates a stack slot and passes a hidden result pointer as the first argument; the callee writes the struct and returns that pointer in `r0`. A two-field `U8` product is 8 bytes in this layout, so it is returned through the hidden pointer. A recursive product, a boxed type with more than one constructor, and a constructor with an erased field are refused with `asm:scope: run <name>: <reason>`.

A slice or an `Opt` result is those two registers by this ABI's own rule (as the issue that introduced the target fixed it), not an AAPCS composite return; a C host reads `r0`/`r1` directly. A C host can call a label whose result is a word, a tag, or a `U64` as it would a C function of that type; a slice or `Opt` result is read from `r0`/`r1`.

`sliceFold` is a counted loop over the host buffer: load a byte, advance `p`/`n`, apply the step, and allocate nothing. The step is a generated run named `stepN` in the image. When a source run already has that name, the emitted label is `muro_fold_stepN`, and a call of the source run stays on the source label.

#### Byte concatenation (`bytesCat`)

A run that does not reach `bytesCat` (directly or through a call or `sliceFold` step) keeps the exact ABI above, with no buffer argument.

An exported run that reaches `bytesCat` must return `Bytes` or `Slice`. It takes a caller-provided output slice `(out_p, out_cap)` as a hidden leading argument (`r0 = out_p`, `r1 = out_cap`), followed by the run's declared parameters laid out by AAPCS starting at `r2` (so an 8-byte-aligned first parameter such as `U64`, `I64`, or `Nat` starts at `r2`/`r3`, and further words go on the stack). It returns the resulting slice `(res_p, res_n)` in `r0`/`r1`. The caller's output buffer must be writable and must not alias any input slice passed to the call.

Each concatenation writes pieces left to right through `muro_bytes_put`, reading byte literals from the weak COMDAT `.rodata` labels `muro_b_<sha256>`. Before copying `n` octets, `muro_bytes_put` compares `n` against the remaining capacity `rem` as an unsigned 32-bit integer; when `n > rem`, it calls `muro_trap` (`bkpt #0`, then a tight loop) and does not return. Appending an empty piece (including calling a builder with `out_cap == 0` when zero bytes are written) succeeds without trapping and without dereferencing the buffer pointer.

Internally, the entry wrapper initializes a two-word `{p, rem}` cursor on its stack frame and passes its pointer (`r0`, or `r1` after a hidden struct return pointer for an internal run returning a struct such as a `sliceFold` accumulator). When an exported builder is also called internally or recursively, the emitter writes the exported `(out_p, out_cap)` wrapper and a non-exported internal cursor body `muro_buf_<label>`.

A direct-streaming builder (one whose body only appends pieces and calls direct-streaming builders, without scratch concatenations in a local, match scrutinee, call argument, or non-streaming subexpression) writes its output contiguously from `out_p` with zero scratch (`res_p == out_p` and minimum capacity equal to the output length). Intermediate concatenations (such as a concatenation bound in a local, narrowed with `slice` / `sliceUntil` / `sliceAfter`, inspected with `bytesLen` / `sliceEq` inside a `Bytes`- or `Slice`-returning run, passed as an argument to another builder, or accumulated inside a `sliceFold` step) advance the same monotonic `{p, rem}` cursor so earlier slices stay live without overlapping later writes. Because scratch bytes may precede the final slice, or a branch may return a `.rodata` or input slice without copying, the host must always read the returned `(r0, r1)` rather than assuming `r0 == out_p`.

When the emitter can statically bound both the buffer capacity and output length of an exported builder from byte literals, closed `U64` slice lengths, bounded views (`slice`, `sliceUntil`, `sliceAfter`), single-constructor structs, non-recursive calls (up to depth 8), and `sliceFold` loops over bounded slices (up to 256 octets), it writes a comment above the function:

```
@ buffer parts: at most 5 bytes
@ buffer httpCode: at most 210 bytes (output at most 20 bytes)
```

(`1 byte` when the bound is 1, and omitting the parenthetical when the buffer and output bounds are equal). `muro emit` and `mix muro.emit` print each such bound on standard error as `asm: buffer <name>: ...` while standard output stays the `.s` path. Runs with unbounded slice parameters or recursion emit no bound comment.

### Sessions

Each `session` of the book is a step function in the same file, after the runs, in either image. It is zero-heap in both: it does not touch the arena, call libc, or use semihosting. A book with sessions and no run is the protocol image, so its file carries no arena and no Nat runtime. The states are the checked machine of `Muro.IR.Session.machine/2`, the lowering the Rust stepper and the choreography monitors read. A session `s` is three global labels. The `s` in a label is the session name with every character outside `[A-Za-z0-9_]` written `_`. A label a run already takes, or another session's label, gains `_2`, `_3`, and so on after `muro_sess_s`.

```c
uint32_t muro_sess_s_init(uint32_t *st);
uint32_t muro_sess_s_step(uint32_t *st, uint32_t dir, uint32_t kind, uint32_t word);
uint32_t muro_sess_s_expect(const uint32_t *st);
```

The host owns the state: one word, 0 when the session is done and otherwise the state id plus one. `init` writes the start and returns 0. `step` takes one event and returns a status. A refusal leaves the state word as it was. `expect` returns what the state takes next, `dir | kind << 8 | count << 16`, or 0 when the session is done. There is no protocol loop: the host keeps the transport and calls `step` for each message it sends or receives.

The numbers are the C stepper's (`--backend c`): `dir` is 1 for send and 2 for recv. `kind` is 1 Nat, 2 Bit, 3 Unit, 4 Pick (a `choose` or `branch`), and 8 Data. The status is 0 ok, 1 unexpected, and 2 bad. A Bit and a Pick word is 0 for the left continuation and 1 for the right, and `count` is 2. A Nat and a Unit word is not read, and `count` is 0. The checks run in this order: a kind that is none of those, or a Bit or Pick word above 1, is bad; a done session, a direction, or a kind the state does not take is unexpected; a data word that is not a constructor of the state's type is bad.

A data word is the constructor's index in its own type, in declaration order, and `count` is the number of constructors. That is the tag a run of this image takes and returns, so a host passes what `parseHead` or `upgradeCheck` returned straight to `step`. It is also the value of the C enum of that type. It is not the book-wide number `muro__sess_<name>_step_word` takes on `--backend c`, where every constructor of the book has its own number so that the word alone names the type. This stepper knows the type from the state, so the per-type tag is checked against that type's constructor count.

A `case` follows the value just exchanged; the session checker requires it. The step compares the word it was given, or the result of a run of that word. That run is a label of the protocol image that takes the data type and returns all-nullary data, and the step calls it as AAPCS does. A jump to another session or a dual is followed when it rebinds no parameter.

A session outside this fragment is omitted, as the Rust and JavaScript steppers omit one, and the runs and the other sessions are still written. The file carries `@ session s is not emitted: reason`. That covers a session with parameters, a jump that rebinds one, an evidence (bounded Nat) action, a payload that is not Nat, Bit, Unit, or all-nullary data (a pair, a record, a vector, data with fields, fieldful `unboxed data`), an unguarded recursion, a run case on a run this image cannot call (any run case in the Nat image), and a protocol the machine cannot represent. Each emitted session starts with `@ session s: one state word`.

The tests check each emitted session of the session example books against the `--backend fsm` machine on seeded traces that include refused events. A C program compiled for Cortex-M0 calls the labels on QEMU and prints each status and `expect`. They also run a WebSocket server on QEMU. Its C host frames the HTTP request, computes `Sec-WebSocket-Accept`, and unmasks payloads. The generated code decides the handshake (`upgradeCheck`), each frame header (`parseHead`), and what the server owes next (the `ws-server` session). The transcript covers a text echo, a Ping and Pong, an unsolicited Pong, a binary echo, a Close, a refused frame after the Close, an unmasked frame that fails the connection with 1002, and a handshake refused with 426. Every run result in it is checked against `Muro.IR.Eval`.

### Refusals

Without `--asm-skip-unsupported`, a string is refused before a file is written (`c:string: run <name>`), naming the first such run. C, Rust, and Zig emit the string. `may fail` is refused (`c:mayfail`) with or without that flag. Anything that would allocate or leave both fragments is refused with `asm:scope: run <name>: <reason>`. `<name>` is the first such run in book order. `<reason>` is the check that failed. A parameter or a result names its place: `parameter p has layout pair`, `result has layout Unit`. A data type names that place and the type: `parameter c type Cell has 2 constructors`, `result type Cell has 2 constructors`, `parameter x type Loop is recursive`, `parameter h type Hold has an erased field n`, `parameter b field n of Box has layout Unit`. An `Opt` whose payload is not one word, `U64`, or `I64` names that payload: `parameter o has Opt of a pair, which has no protocol layout`, `result has Opt of Cell, which has no protocol layout`. A construct in the body names that construct: `bytesCat requires a Bytes or Slice result` (when an exported run whose result is not `Bytes` or `Slice` reaches `bytesCat`, directly or through a call or `sliceFold` step), `sliceUncons has no Cortex-M0 lowering`, `a let of a pair has no Cortex-M0 lowering`, `U64 shift amount is not a closed numeral`, `I64 shift amount is not a closed numeral`, `toNat has no Cortex-M0 lowering` for `toNat` of `I64`, `I64 of an open Nat has no Cortex-M0 lowering`, `U64 checked addition has no Cortex-M0 lowering`. A stream, an unapplied lambda, and a tensor are refused before that line, as `c:stream: run <name>`, `c:lambda: run <name>`, and `c:machine: run <name>`. A closed numeral in `toU8` / `toU64` / `toI64` is a literal and does not touch the arena. A closed `Nat` numeral in this image is the integer, and one above 2^64-1 is `nat: numeral does not fit in u64`. The refusal leaves the image well formed.

`--explain` prints one `asm:scope: run <name>: <reason>` line for every such run, in book order, and writes no file. Without the flag the refusal is only the first line. A book inside the fragment emits the same file either way.

### Partial books and prefixes

`--asm-skip-unsupported` emits each run that fits the fragment and skips each run that does not. Use it when a protocol book also carries a run outside the fragment, such as a run whose result has layout `Unit`, and several emitted books are assembled into one firmware image. It is a build convenience. The instructions of an emitted run are the ones a strict emit writes for that run. Nothing is emitted for a skipped run, not a label and not a symbol. Its name stays reserved for generated-step numbering, so a generated step never takes it. Skipping does not change a proof. Spec and evidence are still omitted, and the checker is unchanged.

A skipped run is one comment in the assembly file, `@ skipped: <name>: <reason>`, and one line on standard error, `asm: skipped <name>: <reason>`. The order is the book's run order, then a generated step that an emitted run reaches and that does not fit. An unreachable generated step of a skipped run is not listed.

The image is chosen from the source runs that stay. A `Nat` run beside a word or a slice is emitted on the protocol image and does not pull in the arena. A string in a Nat book does not refuse the Nat runs, and those stay on the arena. A generated step of a skipped run does not choose the image.

An emitted run, a fold step, a stream step, or a session that calls a skipped run refuses the book. The message is `asm: <caller> uses <callee>, skipped: <reason>`. `<reason>` is the same `asm:scope: run <callee>: <detail>` text, or `c:string: run <name>` or `c:lambda: run <name>` when that is the refusal. Nothing is written, and the skip lines are not printed. A book whose every run is skipped is `asm: nothing to emit`. Without the flag, one run outside the fragment still refuses the whole book, and the message names that run.

`--asm-prefix TEXT` prepends TEXT to every symbol the file defines, including the Nat runtime, the protocol helpers (such as `muro_bytes_put`), internal cursor bodies (`muro_buf_<name>`), and session labels. TEXT is joined as written, with no extra character: pass `ws_` to get `ws_has`. It must match `^[A-Za-z_][A-Za-z0-9_]*$`. A local label `.Lname` becomes `.LTEXTname`, so it stays local and out of the symbol table. A symbol is renamed only where a symbol stands: a label at the start of a line, the operands of `.global`, `.weak`, and `.local`, the first operand of `.type` and `.size`, the symbol terms of `.size`'s second operand and of `.word` and `.long` (`name`, `.-name`, `name+4`), the symbol part of a `.section .<kind>.<symbol>` name and its comdat group, a branch target (`b`, `bl`, `b<cond>`, `cbz`, `cbnz`), a term after `=` in an operand, and the label operand of `ldr` and `adr`. Every other word is left as written: a mnemonic, a register, any other directive operand (`.syntax unified`, `.cpu cortex-m0`, `%progbits`, `%function`, `comdat`), and a quoted string. So a run named `unified`, `comdat`, `cortex`, `function`, or `progbits` gets the prefix as a symbol and its directives stay intact. Two kinds of symbol keep their names, because they are the file's weak COMDAT literals and identical bytes in two books should be one copy at link time: `muro_b_<digest>`, a byte literal, and `muro_empty_bytes`, the one-byte empty view. `<digest>` is the 64 hex digits of the SHA-256 of the literal's bytes, so two different literals can share a name only by a SHA-256 collision. Within one book the emitter still stops if two different literals ever got the same label. The exempt set is exactly the symbols the file declares `.weak`, and those are the two kinds above. The file defines every symbol it mentions. `Reset_Handler` and the vector table stay in the host file under those names. The emitted file does not refer to them. Without the option the file is the same bytes as before.

A session layout that names an emitted stepper uses that same prefixed base.

Two books that both define `has` can be assembled separately and linked when each file has its own prefix:

```
muro emit http.muro --backend asm --asm-prefix http_
muro emit ws.muro --backend asm --asm-skip-unsupported --asm-prefix ws_
```

`http_has` and `ws_has` are different symbols. A skipped wrapper is absent from the symbol table.

### QEMU

The tests assemble with `arm-none-eabi-as -mcpu=cortex-m0 -mthumb`, link with `arm-none-eabi-ld --nmagic` and a no-libc script, and run `qemu-system-arm -M microbit` with ARM semihosting. CI already installs those tools. A typical script maps `FLASH` at `0x00000000` and `RAM` at `0x20000000` (16 KiB), places `_stack_top` at the end of RAM, and starts at `Reset_Handler`. The vector table, the reset handler, semihosting print, and exit live in the test harness, not in the generated file. A protocol image links with no undefined symbols and contains no arena and no `svc`. It contains `bkpt` only as the body of `muro_trap`, and only when a run uses `suc`, the library `plus`, the standard `times`, or `bytesCat`.

## Limits

- Only runs and sessions inside the zero-heap Cortex-M fragment are emitted; see [Refusals](#refusals) and [Partial books and prefixes](#partial-books-and-prefixes) above.
- `Reset_Handler` and the vector table stay in the host file.
- Repr codecs (`repr` declarations) are not emitted.
- A meeting that marks a party `may fail` is refused with `c:mayfail`.

## Related pages

- [C](c.md) for portable standalone C output (`--backend c`).
- [The executable](binary.md) for `--asm-skip-unsupported`, `--asm-prefix`, and `muro gen`.
- [Emit](emit.md) for the backend overview and shared rules.
