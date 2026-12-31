---
title: Manual
slug: index
order: 1
summary: What Muro is, how to read this book, and the words on the front pages.
---

# Muro

<!-- muro:what-is:start -->
Muro is a programming language for programs that come with proofs. A .muro file holds three kinds of definition: spec (what something means), evidence (a proof about a program) and run (the program). `muro check` accepts the file or names each definition that fails; nothing is inferred. Proofs are checked at compile time and gone at run time: only run definitions are compiled, to Elixir, C, Rust, Zig, Go or JavaScript, among other targets. Muro also checks protocols between processes (sessions, choreographies, and temporal properties such as leads_to). It is designed for AI agents to write and for people to review.
<!-- muro:what-is:end -->

Every definition is tagged `spec`, `evidence`, or `run`. In the inductive judgment, `no-spec-def-in-evid` forbids a spec definition in evidence, `no-spec-def-in-run` forbids a spec definition in a run, and `no-evid-def-in-run` forbids an evidence definition in a run. `no-spec-head-⇒` and `no-spec-head-⇐` say that a `run` or `evidence` derivation, inferred or checked, has no subject whose outermost former belongs to spec, such as `Type` or Π. The declarative judgment states the same facts (`no-spec-head-⊨`, `no-spec-def-in-evid-⊨`, `no-spec-def-in-run-⊨`, `no-evid-def-in-run-⊨`, `no-erased-var-⊨`, `at-mode-⊨`). On the fragment `check-sound` covers, `infer-frag` and `check-frag` say the checker refuses a spec head outside spec. Emit's omission of spec and evidence is by construction and tests, trusted rather than proved. See [The wall](wall.md).

## How to read this

People who want a program today: [Start](start.md), then [Marks](marks.md), [The wall](wall.md), and [Terms](language.md).

How the three tags line up with a denotation, a representation, and the bridge between them: [Denotational Design](denotational-design.md).

Agents, and people pairing with one: [For agents](for-agents.md). Two jobs. Do not mix them. If [`AGENTS.md`](../AGENTS.md) and that page disagree, that page wins.

An editor reads [Check JSON](check-json.md) (`muro check --json`, schema `muro.check/v1`) or talks LSP over stdio with [Language server](lsp.md) (`muro lsp`).

Order tests for a session, a choreography, or a keyed family, in the pytest module: [Pytest](pytest.md).

Lower a pure subset of Rust into Muro so laws about the lowered terms can be checked and emitted back as Rust tests: [Lowering Rust](lower-rust.md).

A fact about a file you already write: [Grammar](grammar.md) and [Examples](examples.md). The ordinary library is [Library](library.md), imported as `std:`. Computable and classical reals are [Reals](reals.md) (`std:real-comp.muro`, `std:real-class.muro`, `examples/real_hybrid.muro`, and the projection and enclosure examples `examples/real_proj.muro`, `examples/exact_reals.muro`, and `examples/ramanujan.muro`). The U32 GPU fragment is [GPU](gpu.md). The checked kernels are `examples/gpu_kernels.muro`. `std:kernel.muro` and `examples/gpu_kernel_logic.muro` are the memory spaces and the showcase on that fragment. The verified Rust-subset syntax-tree translator is [Verified Rust lowering core](lower-rust-verified.md), checked in `examples/lower-rust-verified/rust-core.muro`.

To change the calculus, stop. That is [Extending the kernel](extending.md).

## Words on the front pages

- **Book.** One `.muro` file: the definitions the checker sees together.
- **Spec.** What something means. Not a program.
- **Evidence.** A proof about a program. Checked, then left out of the emitted code.
- **Run.** The program. The only definitions that are compiled.
- **Motive.** The type a `match` or `rewrite` is aiming at, written out on the term.
- **Session.** The protocol two processes follow.
- **Meet.** Those two processes, placed together, with a buffer size.
- **Conform.** One process written so that it follows a session.
- **Choreography.** One script for several parties. The checker projects it to a session for each pair.
- **Family.** Rows of one kind, held or released together, one row per key.
- **Cross.** A call from one place to a named node. JavaScript emits it as `create(host)`.
- **Repr.** The host shape of a data type. Emit writes decode and encode from it.
- **Fuel.** How long the checker may spend reducing. `out of fuel` means it stopped, not that the file checked.

## How we know the checker is right

The checker is the Elixir program `muro check` runs. Agda models a fragment of the same design. The Elixir checker is not proved to be that model. You do not install Agda to write a program. The plain account is [How we know the checker is right](proofs.md). What is outside that proof is [Limits](limits.md). Fractional buffer permissions beside the closed-run image are [Ownership](ownership.md).

This manual is the language book. Elixir API docs, when published, are `@moduledoc` and `mix docs`, not this folder.

Continue to [Start](start.md).
