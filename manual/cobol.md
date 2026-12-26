---
title: COBOL
slug: cobol
order: 40
summary: One free-format GnuCOBOL file. Each exported run is a subprogram. An internal run it calls is a paragraph. Nat is a checked 64-bit word. A slice or a string is a length plus a fixed buffer of 4096 octets. A longer literal is refused at emit time. A concatenation past that stops the process with status 1. A session, a choreography, a keyed family, a temporal formula, a stream, a lambda, a fold, an F32 operator, polymorphic data, indexed data, and recursive data are refused.
---

# COBOL

`muro emit path.muro --backend cobol` checks the book and writes `<stem>.cob` beside it. The file is free-format GnuCOBOL (`>>SOURCE FORMAT FREE`). `cobc -free` translates the file.

```sh
muro emit half_ok.muro --backend cobol
cobc -x -free half_ok.cob
```

`Muro.emit_cobol/2` writes the same file and returns `{:ok, [path]}`. A refusal writes nothing and prints no path. `mix muro.gen` writes the file when an entry sets `kind: :cobol`. The target ends with `.cob` and names no module. The header comment is `*>`. `muro init --backend cobol` stores that backend on the manifest.

Spec and evidence are omitted. Each exported `run` is a subprogram. An internal `run` it calls is a paragraph of that program. A recursive run is `PROGRAM-ID ... IS RECURSIVE` with `LOCAL-STORAGE`. A non-recursive run, and a self-tail-recursive run, use `WORKING-STORAGE`. That storage is single-threaded: it is not re-entrant across threads within one OS process. A book with no `run` is `<file> has no run to emit`.

## What is emitted

| Muro | GnuCOBOL |
| --- | --- |
| `Nat` | a checked 64-bit binary word |
| `U8`, `U32`, `U64`, `I64`, `WBool` | native binary fields |
| `Slice`, `String` | a length plus a fixed `PIC X` buffer of 4096 octets |
| `data` | a group, when the declaration is not polymorphic, indexed, or recursive |

`Nat` is a checked 64-bit word. A closed numeral above 2^64−1 is refused (`cobol: nat literal`), and `suc` traps at 2^64−1 (`cobol: nat overflow`, then `STOP RUN RETURNING 1`).

A slice or a string is a length plus a fixed buffer of 4096 octets. A closed literal longer than 4096 octets is refused at emit time (`cobol: slice literal exceeds 4096`). A concatenation past 4096 octets stops the process with status 1: the image displays `cobol: slice capacity` on the standard error stream and executes `STOP RUN RETURNING 1`.

Each file that emits bitwise `and`, `or`, or `xor` defines a `MURO-BITOP` subprogram. Linking two such `.cob` files into one binary collides on that program id.

`cobc` accepting the file is GnuCOBOL's compiler. It is not a proof that Muro emit is correct. There is no verified compilation. After the proved fragment, tests and trust take over.

## What is refused

A session, a choreography, a keyed family, a temporal formula, a stream, a lambda, a fold, an F32 operator, polymorphic data, indexed data, and recursive data are refused. The messages are `cobol: session in <name>`, `cobol: choreography in <name>`, `cobol: keyed family in <name>`, `cobol: temporal formula in <name>`, `cobol: stream in <name>`, `cobol: lambda in <name>`, `cobol: fold in <name>`, `cobol: machine in <name> (f32)`, `cobol: polymorphic data <name>`, `cobol: indexed data <name>`, and `cobol: recursive data <name>`.
