---
title: Start
slug: start
order: 2
summary: Install the binary or the archive, check a file, emit JavaScript, and run it.
---

# Start

Install muro, check a file, break the program on purpose, emit JavaScript, run it, and check `examples/may-fail-free.muro`. The same steps are the tour in the repository README.

Current release: 0.28.25.

## Install

Three ways. Checking a book does not need `nx`, `makeup`, or `elixir_make`.

**Binary.** A machine without Elixir. The binary carries its own Erlang runtime:

```
mise use -g github:murolang/muro@0.28.25
muro check path.muro
```

If mise reports `No versions found` or a 404 from `mise-versions.jdx.dev`, run `mise settings set use_versions_host false` and install again. Commands, `muro.toml`, and `muro skills add` are in [The executable](binary.md).

**Mix archive.** In any directory, with or without a `mix.exs`:

```
mix archive.install hex muro
```

A pinned version: `mix archive.install hex muro 0.28.25`. From a checkout of this version: `mix archive.build && mix archive.install muro-0.28.25.ez`. From GitHub, Mix fetches the default branch and builds the archive: `mix archive.install github murolang/muro`. `mix archive.install` asks before it writes. `--force` skips the question.

The archive installs `mix muro.check`, `mix muro.run`, `mix muro.mutate`, `mix muro.synth`, `mix muro.fill`, `mix muro.trace`, `mix muro.lower`, `mix muro.emit`, `mix muro.gen`, `mix muro.init`, and `mix muro.deps.get`.

**Hex dependency**, inside a Mix project:

```elixir
def deps do
  [
    {:muro, "~> 0.28.25"}
  ]
end
```

`mix muro --version` prints `Muro v` and the version of the copy that ran. Inside a project that depends on muro, that project's copy runs after `app.start`. Inside any other project, or outside a project, the archive's copy runs and the host is neither compiled nor started.

A script run with `mix run --no-start` does not see the archive. Archives are on the code path only for Mix tasks. Use `mix muro.check` and `mix muro.emit`.

A book of `U8`, `U32`, `U64`, or `I64` emits calls to `Muro.Word`. Compiling that module needs `{:muro, ...}` in the host project. The archive does not put `Muro.Word` on the host's path. See [Machine numbers](machine.md).

A `repr` makes emit also write `decode_<type>/1`, `decode_<type>/2`, and `encode_<type>/2`. Decode returns `{:ok, value, table}`. Encode takes that table. See [Host representations](repr.md).

## Check, break, emit

The transcript below was run with muro 0.22.64. The first line of `muro check` is the version that ran. The acceptance line in this release is `All terms check. Design rule: evidence never becomes a run.`

```
curl -fsSL -o half_ok.muro https://raw.githubusercontent.com/murolang/muro/main/examples/half_ok.muro
muro check half_ok.muro
```

```
Muro v0.22.64
All terms check. Design rule: evidence never becomes a run.
```

`examples/half_ok.muro` in this repository is that file. `IsEven` is a spec. `half` is the program. `half_ok` is the proof that twice `half n` is `n` when `n` is even.

Break `half`. In the last arm, change `suc(half p)` to `half p`. Check again:

```
Muro v0.22.64
half_ok.muro:37:1: half_ok body: cannot convert suc(plus (half n) suc(half n)) ≁ match match n motive (λ x → Nat) | 0 => 0 | suc n => …
```

The process exits 1. Restore the arm. Emit JavaScript and run `half(8)`:

```
muro emit half_ok.muro --backend js
node -e 'import("./half_ok.mjs").then(m => console.log(m.half(8n)))'
```

```
./half_ok.mjs
./half_ok.d.ts
./half_ok.d.mts
4n
```

The proof is gone from the output. The program is what runs. Node on the machine that recorded this was v26.8.2.

From a Mix checkout the same check is `mix muro.check examples/half_ok.muro`. With no path, `mix muro.check` checks the built-in book (`Muro.Example.book/0`), the same book as `examples/half_ok.muro`.

Several paths are one check:

```
muro check examples/half_ok.muro examples/may-fail-free.muro
```

The results are printed in that order. Each path is under a header `# ` and the path, as given. A single path has no header, and that report is the report of the path alone. The exit code is 1 when any book is refused, and every refusal is printed. `--fuel` is the reduction bound for every file.

`muro check --expect-refused NAME path.muro` checks one book that must fail that requirement, and whose other declarations check. Repeat the flag for each name. `--against PATH` requires the same formula in both books. Success prints `refused as expected: <path> (<names>)` and does not print `All terms check`. The page is [Committed modules](gen.md).

The self-contained executable runs this check and skips Mix startup. `mix muro.check` is the same check inside Mix. Install it as above, or see [The executable](binary.md).

## Protocols in 15 lines

`examples/may-fail-free.muro` is a server and a task. The task may crash. The checker accepts that the server still finishes. Comments at the top of the file are omitted here.

```
data Report : Type where
  ok : Report

session task-work := send Report end
session server-wait := recv Report end

conform task : task-work := put ok done

conform server : server-wait :=
  get (r : Report) done
  fail
    done

meet free : server with task may fail buffer 1

temporal freed : free := (server at first get) leads_to (server done)
```

```
muro check may-fail-free.muro
```

```
Muro v0.22.64
temporal freed: holds in 5 reachable states, 6 transitions
All terms check. Design rule: evidence never becomes a run.
```

Both arms are `done`, so the server finishes on the report and on the crash. `leads_to` says that waiting is followed by done.

Several parties share one script in [`examples/two-phase-commit.muro`](../examples/two-phase-commit.muro): a coordinator and two participants prepare, then commit or abort together.

## What you write

Muro does not guess.

1. Every definition has a tag: `run`, `run internal`, `spec`, or `evidence`. See [The wall](wall.md).
2. Every binder is typed. There are no implicit arguments.
3. Every `match` writes its motive.
4. Recursion on `run`, `evidence`, or `spec` must pass a smaller variable from a `match`.
5. A `?` is a hole. It always fails, and it prints `expected` and `context`. `mix muro.fill` can search a body for one hole. A `?` is not an axiom.

Copy syntax from `examples/`, not from memory. The surface is [Grammar](grammar.md). ASCII aliases (`Pi` for `Π`, and the rest) are listed there.

A refused term starts with `line:col`. Failing definitions are listed in book order. `out of fuel` means the checker stopped reducing. It is not acceptance. Raise the bound with `mix muro.check --fuel 20000 path.muro` and check again.

## From a checkout

```
git clone https://github.com/murolang/muro.git
cd muro
mise install
mix deps.get
mix test
mix muro.check
```

`mix muro.init` writes `muro.exs` and `priv/muro/`, and prints a note that points at `muro skills add`. It does not write `AGENTS.md`. `mix muro.gen` writes the modules the manifest names. `mix muro.gen --check` fails when a committed file and its book disagree. `mix muro.deps.get` fetches `muro_deps/` and writes `muro.lock`. See [Committed modules](gen.md) and [Packages](packages.md).

`--backend c` from the archive writes `<name>.h` and `<name>.c`. A NIF is written when the Mix task runs inside the loaded Mix project and the project depends on `elixir_make`:

```elixir
{:elixir_make, "~> 0.10", runtime: false}
```

Outside that project the task writes the two C files only, and so does the executable. See [Emit](emit.md).

Changing the type theory is a different job. Follow [Extending the kernel](extending.md).
