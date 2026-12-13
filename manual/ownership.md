---
title: Ownership
slug: ownership
order: 34
summary: A fractional buffer permission algebra beside the closed-run image. Many readers, or one writer. Not a theorem about emitted code.
---

# Ownership

`agda/Muro/Own/` is a closed permission algebra for one buffer at a time. It is checked under `--safe --without-K`. It is separate from grades. `Muro.Grade`, `Muro.Base.Qty`, and the grades on the closed-run image are unchanged, and this algebra does not import them. A grade counts uses of a binder. A share says who may read or write one buffer. There is no user-defined algebra, and the module is not parameterized by the whole: each lemma takes the whole as a natural number `w`.

The checker and the emitters are unchanged. A `.muro` file cannot yet say any of this. There is no inference.

## The share

A share of a buffer whose whole is `w` is a natural number `k`. `k ≡ 0` is the unit. When `0 < w`, `k ≡ w` is the full permission, and it is the only share that may write or free. A proper reader is `0 < k` and `k < w`. The fraction is `k/w`: the denominator is the parameter `w`. Composition is addition. `k ·[ w ] m` is `just (k + m)` when `k + m ≤ w`, and `nothing` otherwise. Equality is equality of naturals.

This is a fixed denominator, not a canonical rational and not a count of readers placed beside a separate writer bit. Natural equality is decidable without a normal form. Definedness is the boolean test `(k + m) ≤ᵇ w`. A sum of three that fits forces each partial sum to fit, so associativity is that collapse plus associativity of addition. Two quarters and a half can rejoin to the whole. A count of readers cannot state that equation. When `w` is zero the full share and the unit are the same number. The exclusivity theorems assume `0 < w`. The worked example uses `w = 2`.

`defined?` decides whether a composite exists. `·-comm` says composition is commutative. `·-assoc` says

```
bind (k ·[ w ] m) (λ km → km ·[ w ] n)
  ≡ bind (m ·[ w ] n) (λ mn → k ·[ w ] mn)
```

`·-unitˡ` and `·-unitʳ` say `0` is a unit for any share that is at most `w`.

A map is a list of shares. An address past the end holds `0`. `p ⋆[ w ] q` composes pointwise and keeps the longer list. `⋆-comm`, `⋆-assoc`, `⋆-unitˡ`, and `⋆-unitʳ` are the share laws on that carrier. The unit laws need every stored share to be at most `w` (`All≤`). `defined-perm?` decides whether the map composite exists. `lookup-⋆` says the share at an address in a defined composite is the sum of the shares there.

## Writers and readers

`Writable w k` is `0 < w` and `k ≡ w`. `write-excl` says a writable share does not compose with a positive remainder. `reader-blocks` says a positive outstanding share blocks a write, whatever the local share is. `full-only-unit` says the whole composes with the unit and with nothing else. `full-excludes` lifts that to maps: if `p` holds `w` at an address and `p ⋆[ w ] q` is defined, then `q` holds `0` there. `not-full-if-rest` is the other direction.

On a run, `write-full` and `free-full` say a write or a free is authorized only from the whole local share. `auth-comp` and `auth-end-comp` say `held ⋆[ w ] p` and `held' ⋆[ w ] p'` are defined for every `Auth` derivation. `reader-excludes-write` says a positive complementary share rules out a writable local share, and `reader-excludes-write-end` says the same at the end maps. `held-blocks-write` says that share rules out a write. A live reader does not coexist with a writer. `overlap-refuted` is the closed refutation of `Auth 2 (1 ∷ []) (2 ∷ []) (wr 0 0 7 ∷ []) (1 ∷ []) (2 ∷ [])`. `overlap-step-refused` and `overlap-exec-refused` are that program on a live cell: `step` is `halt refused` of the heap it was given, and `exec` is `stop refused` of the same heap. A free of that address is `overlap-free-step-refused` and `overlap-free-exec-refused`.

## Split, join, and drop

Shares live in two maps. `p` is the local map. `held` is the complementary map: the reader shares that a split moved out of `p`. One map cannot hold two shares of the same address without composing them, and composing them would erase the live reader. Split requires the local share to be the whole, the complementary share to be `0`, and `k + m ≡ w`. It stores `m` in `held` and `k` in `p`. Join requires those two shares to still be there and moves them back to a local whole and a complementary `0`. `spl-no-gain` and `jn-no-gain` say the two maps add to the same total at the address they touch. Join cannot invent the complementary share.

`split-join` says shares that sum to `w` compose to `w`. `join-split` says a composite that is `w` was already the sum `w`. Nothing is gained or lost.

Drop is the relation `Drop1`, not a consequence of composition. `keep` changes nothing and is the only reflexive case. `lose` throws away a strictly smaller residual of a share that was already below the whole. `·-no-discard` says composition never shrinks a share. `drop-strict-not-comp` says a strict loss is not composition with anything. `drop1-keeps-full` says a drop of the whole share is still the whole share. `drop1-no-writer` says a share that is the whole after a drop was already the whole. `Drop` is that relation at every address. `drop-keeps-full` and `drop-no-writer` are the map forms. `drop-preserves-write` says a write authorized after a local drop was already a write on the map that was dropped. An unused token may be dropped. A live full permission does not disappear, and dropping a share does not create a writer.

Lifetimes and borrowing are not in the algebra.

## The footprint

`Muro.IR` has no store. `Muro.Own.Heap` is a finite list of slots beside the image. A slot is vacant (only past the end), live (a list of natural cells), or dead (freed). `readCell`, `writeCell`, and `freeCell` return `nothing` when the slot is not a live buffer or the cell is out of range. `allocBuf` appends one live slot and returns the old length as the address.

Addresses are not reused. Free replaces a live slot with `dead` and does not shorten the heap, so a later allocation cannot return an index that already exists, including an index that was freed (`alloc-fresh`, `no-reuse`). A stale share that names a dead slot does not name the buffer a later allocation creates, because that buffer has a new address. This is an assumption of the model. It is not a theorem about a C allocator, about reuse of physical pages, or about emitted code.

A positive share is not itself a proof that the slot is live. Authorization is the relation `Auth`. A successful write or free observes liveness because the heap step returns `nothing` otherwise. Allocation names its address. `do-alc` requires both maps to hold `0` there, and the continuation is authorized at `set p a w`. The machine appends the buffer when that address is the old length. Any other address is `missing`, and the heap is the one the step was given.

## The machine

`exec` threads the whole `w`, the complementary map `held`, the local map `p`, and the heap. One step is `step`. A write or a free whose local share is not the whole (`writable?`, that is `0 < w` and `lookup p a ≡ w`) stops with `refused` and returns the heap it was given. A write or a free also stops that way when the complementary share at the address is positive (`0 < lookup held a`), including when the local share is the whole. `held-refuses-write` and `held-refuses-free` are that step. `held-refuses-exec` and `held-refuses-exec-free` are a program that starts with the write or the free. A read of an empty local share, a split or a join whose shares do not match, a drop that is not `Drop`, and an allocation into a share that is already held stop the same way. `missing` is a heap failure: the cell is not live, the index is out of range, or the allocation address is not the old length. That stop also returns the heap it was given. Ghost steps (`spl`, `jn`, `drp`) are checked. They move maps and leave the heap as it was.

`safe` says that every `Auth` derivation, on every starting heap, finishes at the maps the derivation names (`safe-done`) or stops with `missing` (`safe-miss`). The accepted class is read, write, alloc, free, split, join, and drop. An authorized program does not stop with `refused`. An `Auth` write has `lookup held a ≡ 0` (`auth-write-clear`), from `reader-excludes-write` and `auth-comp`. An `Auth` free stores that equation. The complementary-share check does not refuse them.

`unauth-write` is the stuck write. If `writeCell` would update a live in-range cell and the local share is not the whole, `step` is `halt refused` of the starting heap. `unauth-exec` is that fact for a one-step program: `exec` is `stop refused` of the same heap. `unauth-free` is the same shape for a free.

`covered-safe` says that if a cell that already existed (`a < length h`) has a different slot in the heap `exec` returns, including a later `missing` stop, then `Auth` supplies a `Cause`: a chain of later steps ending at a write or a free of that address under the whole local share. Reads, writes of other addresses, allocation, split, join, and drop are the links of that chain.

## Frame

`frame` is the accepted class. From `Auth w held p acts held' p'`, a defined composite `p ⋆[ w ] f ≡ just pf`, and a defined composite `held ⋆[ w ] pf ≡ just hpf`, under the side conditions `Disj w f held p acts`, there is a physically matching program `acts'` and an end map `pf'` with

```
p' ⋆[ w ] f ≡ just pf'
```

and `Auth w held pf acts' held' pf'`. `SamePhys` is agreement of the physical actions. A framed drop may name a different residual, the composite of the dropped map with `f`. `held` is not extended by `f`. The complement must compose with the framed local map, because that result is an `Auth` derivation and `auth-comp` requires the composite. `p ⋆ f` alone does not give `held ⋆ pf`. `frame-comp-gap` is the closed pair: at whole 2, each half composes with the other half, and a half does not compose with the whole.

`Disj` carries three premises, and each one is required by the algebra:

- A join at `a` needs `lookup f a ≡ 0`. The whole share does not compose with a positive frame share, so the framed action would be a different join.
- An allocation at `a` needs `lookup f a ≡ 0`. A positive frame share there is a cell the program must not replace.
- A strict drop at `a`, where the residual differs from the source, needs `lookup p a + lookup f a < w`. `Drop1` cannot lose part of a full share, so a frame that completes a partial share to the whole cannot be dropped.

Reads, writes, and frees need no extra `Disj` fact. A full local share already forces `lookup f a ≡ 0` (`owned-excludes`, including the case `w ≡ 0`, where the full share and the unit are the same number). Split needs no extra `Disj` fact for the same reason. The empty frame is `disj-empty`, with no extra premise. A read/write program is `disj-only`, with no extra `Disj` premise, and `frame-rw` recovers the corollary: the maps at the end are the maps at the start, for any `f` that composes with the local map and whose composite still composes with the complement.

`frame-suffix` is the frame whose map is `pad (length p) s`, a zero prefix as long as `p` and then an arbitrary suffix `s` whose shares are at most `w`. The start map of the framed derivation is `p ++ s`, and the complement must compose with that map. The end equation is the composite with that same padded map. It is `p' ++ s` when the program does not change the length of `p`. Allocation and `set` can change that length, so the general theorem states the composite. `frame-suffix-rw` is the read/write case, and there the end map is the append.

`frame-outside` says an address the local map does not own is the frame's share in the composite. `frame-slot` says a cell where `f` holds a positive share is unchanged in the heap `exec` returns, for the same class and the same `Disj`, including a later `missing` stop. `held-slot` is the complementary fact for a read/write program: a positive share in `held` leaves that cell unchanged. Composition is an `Auth` invariant, so the fact does not take a separate composite. A join would move that share back into the local map, so the complementary fact stays on `OnlyRW`.

`rw-stable` is the read/write step underneath `held-slot`: a cell the local map does not fully own stays as it was.

## The image

`Muro.Own.Image` is the only module here that imports `Muro.IR.Soundness`. It does not import `Muro.Check`, `Muro.Judgement`, or `Muro.Soundness`, and it does not reprove `toIR-preserves`. The heap is a sidecar beside the closed-run image. `Muro.IR` has no buffer, load, store, or free, so a footprint action is not a `Term`.

A step is either one footprint action or one pure term. `execI` runs a footprint action with the same `step` as `exec`. A pure step records `ev` and leaves the maps and the heap unchanged. `pure-step-heap` is that equation for every `Term`. `ev` returns `nothing` for `Uncons`, `Abort`, and `Stream`, and for a term that gets stuck. That `nothing` is the observation. It is not a footprint failure. `ze-value` and `ze-heap` are the same fact for `Ze`, whose value is `natV 0`.

`heaps` deletes pure steps and keeps every footprint action, ghost steps included. `heap-of-run` says the sidecar agrees with `exec` of that projection: the same stop reason, the same two permission maps, and the same heap. A pure `ev` step does not invent or discard a buffer. The observation lists are not part of that agreement. `mixed-covered` and `mixed-stable` transport `covered-safe` and `rw-stable` across `heap-of-run`. The passes `Share`, `Loop`, `ANF`, and `Rep`, the session IR, and the emitters are outside it. An IR theorem here is not a theorem about emitted C, Rust, Zig, assembly, JavaScript, Go, Lean, Haskell, or V.

## Erasure

Permissions are checked, then absent from the residual run. For every program with an `Auth` derivation, the checked machine and a machine that never consults shares produce the same heap and the same outcome. A program with no such derivation can change the heap when a ghost step is deleted. `erase-changes-heap` is that program.

`exec0` is that erased machine. It takes a program and a heap. It does not take a share, a complementary map, or the whole. `step0` performs `readCell`, `writeCell`, `allocBuf`, and `freeCell`. A heap failure is the cell not live, the index out of range, or the allocation address not the old length, and that step returns the heap it was given. `spl`, `jn`, and `drp` are heap no-ops. `exec0` does not return `refused`.

`erase-agrees` (`Muro.Own.Run`):

```
Auth w held p acts held' p' →
∀ h → Agree0 (exec w acts held p h) (exec0 acts h)
```

`Agree0` has two constructors. `agree-miss` says both stop on a heap failure of the same heap: the checked stop is `missing`, and `stop0` is the only stop the erased machine has. `agree-done` says both finish with that same heap and the same observations. The permission maps are only on the checked result. A stop on either machine drops observations from earlier steps, and `agree0-cons` keeps that. The proof is structural recursion on `Auth`. It is the same reason as `safe`: an authorized step cannot take the `refused` branch, so the permission check succeeds and the residual footprint step is the step `exec0` takes. The class is read, write, alloc, free, split, join, and drop.

`erase` still deletes `spl`, `jn`, and `drp` from a list, and the checked machine can then be run on what remains. `erase-writes` says a write in that list was already a write in the original list. `erase-id` is the identity on a program with no ghost step. `still-rejected` is the half-share write after erasure: it still has no `Auth` derivation.

That deletion is not a heap equivalence for a program outside `Auth`. `erase-changes-heap` in `Muro.Own.Example` is the witness, and it is not a counterexample to `erase-agrees`. The program is a split of the full share followed by a write. `split-then-write` says it has no `Auth` derivation. `exec` of it is `stop refused` of the starting heap. Erasing the split leaves a write that still starts from the full share, and `exec` of that write stores 7. The ownership check is what stops the unauthorized write. The dropped token is not a resource the algebra still tracks. The evidence a muro book erases is the same idea only by analogy. This development does not connect the two. The heap is still a sidecar beside the closed-run image. `Muro.IR` has no store. There is no emitter bridge.

## The example

`Muro.Own.Example` fixes the whole at 2 and uses address 0. `(1 ∷ []) ⋆[ 2 ] (1 ∷ [])` is `just (2 ∷ [])`. `(2 ∷ []) ⋆[ 2 ] (1 ∷ [])` is `nothing`. A write of 7 from the full local share is an `Auth` derivation (`accepted`). `accepted-clear` is `lookup held a ≡ 0` for that derivation, by `auth-write-clear`. The same write from a half has no derivation (`rejected`), and `exec` returns `stop refused` of the heap it was given (`half-write-refused`). `half-write-class` is that refusal from `unauth-exec`, using the fact that `writeCell` on the live cell would have stored 7. The program that splits the full share and then writes is refused the same way (`split-write-refused`). `erase-changes-heap` is `exec` of that program beside `exec` of the list `erase` leaves behind: the split is gone, the write still starts from the full share, and the cell becomes 7. That program has no `Auth` derivation (`split-then-write`). The program that splits, joins the half back, and then writes is the accepted derivation again (`rejoined`), and `exec` stores 7 (`runs`). `erase-agrees-rejoined` is `erase-agrees rejoined buf`: checked `exec` and `exec0` agree on that derivation and the live heap.

`drop-half-not-full` says that any drop of the local half leaves a share at address 0 that is not the whole, by `drop-no-writer`. `half-dropped-not-writable` is that fact for the concrete residual `0 ∷ []`. `dropped-write-refused` is `exec` of that drop followed by the write: `stop refused` of the starting heap. `full-survives` says a full local share dropped to any `q` is still full at address 0.

`suffix-instance` frames the split-join-write program with a share of 1 at address 1, an address the program does not touch. The join and the split are at address 0, where that padded frame holds 0, so `Disj` holds. `outside-one` is `frame-outside` at address 1.

## What this does not prove

There is no emitter bridge. `heap-of-run`, `pure-step-heap`, and `erase-agrees` are theorems about the sidecar. They are not theorems about emitted C, Rust, Zig, assembly, JavaScript, Go, Lean, Haskell, or V. `Muro.IR` has no store. There is no surface syntax, no inference, and no change to what `muro check` accepts. There is no concurrency, no Iris-style invariant, no later modality, and no concurrent weakest precondition. Lifetimes and borrowing stay out. The algebra is not a general PCM plugged into grades. A positive share is not a proof that the slot is live. Reuse of an address after free is not proved. The freshness story above is the assumption that stands in for reuse. The three `Disj` premises above, and the requirement that the complement compose with the framed local map, are the frame restriction. A suffix frame whose address is a join, an allocation, or a strict drop that completes to the whole is outside `frame-suffix`.
