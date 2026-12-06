---
title: Ownership
slug: ownership
order: 34
summary: A fractional buffer permission algebra beside the closed-run image. Many readers, or one writer. Not a theorem about emitted code.
---

# Ownership

`agda/Muro/Own/` is a closed permission algebra for one buffer at a time. It is checked under `--safe`. It is separate from grades. `Muro.Grade`, `Muro.Base.Qty`, and the grades on the closed-run image are unchanged, and this algebra does not import them. A grade counts uses of a binder. A share says who may read or write one buffer. There is no user-defined algebra, and the module is not parameterized by the whole: each lemma takes the whole as a natural number `w`.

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

On a run, `write-full` and `free-full` say a write or a free is authorized only from the whole local share. `held-blocks-write` says a positive complementary share at that address, when the two maps compose, rules the write out.

## Split, join, and drop

Shares live in two maps. `p` is the local map. `held` is the complementary map: the reader shares that a split moved out of `p`. One map cannot hold two shares of the same address without composing them, and composing them would erase the live reader. Split requires the local share to be the whole, the complementary share to be `0`, and `k + m ≡ w`. It stores `m` in `held` and `k` in `p`. Join requires those two shares to still be there and moves them back to a local whole and a complementary `0`. `spl-no-gain` and `jn-no-gain` say the two maps add to the same total at the address they touch. Join cannot invent the complementary share.

`split-join` says shares that sum to `w` compose to `w`. `join-split` says a composite that is `w` was already the sum `w`. Nothing is gained or lost.

Drop is the relation `Drop1`, not a consequence of composition. `keep` changes nothing. `lose` throws away part of a share that was already below the whole. `·-no-discard` says composition never shrinks a share. `drop-strict-not-comp` says a strict loss is not composition with anything. `drop1-keeps-full` says a drop of the whole share is still the whole share. `drop1-no-writer` says a share that is the whole after a drop was already the whole. `Drop` is that relation at every address. `drop-keeps-full` and `drop-no-writer` are the map forms. `drop-preserves-write` says a write authorized after a local drop was already a write on the map that was dropped. An unused token may be dropped. A live full permission does not disappear, and dropping a share does not create a writer.

Lifetimes and borrowing are not in the algebra.

## The footprint

`Muro.IR` has no store. `Muro.Own.Heap` is a finite list of slots beside the image. A slot is vacant (only past the end), live (a list of natural cells), or dead (freed). `readCell`, `writeCell`, and `freeCell` return `nothing` when the slot is not a live buffer or the cell is out of range. `allocBuf` appends one live slot and returns the old length as the address.

Addresses are not reused. Free replaces a live slot with `dead` and does not shorten the heap, so a later allocation cannot return an index that already exists, including an index that was freed (`alloc-fresh`, `no-reuse`). A stale share that names a dead slot does not name the buffer a later allocation creates, because that buffer has a new address. This is an assumption of the model. It is not a theorem about a C allocator, about reuse of physical pages, or about emitted code.

A positive share is not itself a proof that the slot is live. Authorization is the relation `Auth`. A successful write or free observes liveness because the heap step returns `nothing` otherwise. Allocation appends the whole share at the end of the local map. That index is the new heap address when the permission list and the heap have the same length. `do-alc` also requires the complementary map to hold `0` at that index, so allocation does not overwrite a held share.

## Frame

`frame` says a read/write program authorized by `p`, with the same `p` and the same `held` at the end, stays authorized when `p` is replaced by any defined composite `p ⋆[ w ] f`. The extra permissions are not updated. `frame-slot` says a cell where `f` holds a positive share is unchanged. `held-slot` says the same of a positive complementary share. The larger heap in this theorem is extra composable permissions on the cells that are already there. A frame that only adds a longer suffix of slots is not proved.

`rw-stable` is the step underneath: a read or a write leaves every cell that the local map does not fully own as it was.

## What a run may touch

A program is a list of actions. `rd`, `wr`, `alc`, and `fre` are the physical steps. `spl`, `jn`, and `drp` are ghost steps. `exec` skips the ghost steps. It does not read permission tokens. An action list with no `Auth` derivation is rejected even when `exec` would still move the heap. Rejection is the missing derivation. It is not a runtime trap.

`covered-safe` says that if `exec` succeeds and a cell that already existed (`a < length h`) changes, then `Auth` supplies a `Cause`: a chain of later steps ending at a write or a free of that address under the whole local share. Reads, writes of other addresses, allocation, split, join, and drop are the links of that chain.

`Muro.Own.Image` is the only module here that imports `Muro.IR.Soundness`. It does not import `Muro.Check`, `Muro.Judgement`, or `Muro.Soundness`, and it does not reprove `toIR-preserves`. A step is either one footprint action or one pure term. `pure-step-heap` says that for every `Term`, a one-step pure program records `ev`'s result and leaves the footprint heap unchanged. `ev` returns `nothing` for `Uncons`, `Abort`, and `Stream`, and for a term that gets stuck. That `nothing` is the observation. It is not a footprint failure. `ze-value` and `ze-heap` are the same fact for `Ze`, whose value is `natV 0`.

`mixed-covered` lifts `covered-safe` through the footprint projection, so pure terms may be interleaved with the actions. `mixed-stable` is the read/write case: a cell the local map does not fully own stays as it was. The fragment is every `Term` constructor `ev` implements, plus the footprint commands, which are not IR terms. The passes `Share`, `Loop`, `ANF`, and `Rep`, the session IR, and the emitters are outside it.

## Erasure

`erase` deletes `spl`, `jn`, and `drp`. `erase-exec` says `exec acts h ≡ exec (erase acts) h`. The heap and the observations do not change. `erase-writes` says a write in the erased list was already a write in the original list. Erasure does not add a write, and it does not turn a rejected program into an accepted one: `still-rejected` in `Muro.Own.Example` is the half-share write after erasure, and it still has no `Auth` derivation. `eraseI-exec` is the same equation for a mixed run. Pure terms stay. The residual machine does not re-check permissions.

Erased permission tokens are ghost in that sense: `exec` never reads them, and deleting the ghost steps leaves the physical run. They are not ghost state. There is no ghost heap, and a dropped token is not a resource the algebra still tracks. The evidence a muro book erases is the same idea only by analogy. This development does not connect the two.

## The example

`Muro.Own.Example` fixes the whole at 2 and uses address 0. `(1 ∷ []) ⋆[ 2 ] (1 ∷ [])` is `just (2 ∷ [])`. `(2 ∷ []) ⋆[ 2 ] (1 ∷ [])` is `nothing`. A write of 7 from the full local share is an `Auth` derivation. The same write from a half, and the program that splits the full share and then writes, have no derivation. The program that splits, joins the half back, and then writes is the accepted derivation again. `exec` of that program on a live cell stores 7 and records the write. Erasing the split and the join leaves that write, and `exec` agrees. Dropping the local half does not produce a writer. A full local share dropped to any `q` is still full at address 0.

## What this does not prove

There is no emitter bridge. An IR theorem on this footprint is not a theorem about emitted C, Rust, Zig, assembly, JavaScript, Go, Lean, or Haskell. There is no surface syntax, no inference, and no change to what `muro check` accepts. There is no concurrency, no Iris-style invariant, no later modality, and no concurrent weakest precondition. Lifetimes and borrowing stay out. The algebra is not a general PCM plugged into grades. A list-longer frame, a proof that a positive share means the slot is live, and reuse of an address after free are not proved. The freshness story above is the assumption that stands in for reuse.
