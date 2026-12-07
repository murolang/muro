------------------------------------------------------------------------
-- The footprint layer beside the closed-run evaluator.
--
-- `Muro.IR` has no buffer, load, store, or free. The heap in this file
-- is a sidecar. A step is either one footprint action from
-- `Muro.Own.Run` or one pure term. `execI` runs footprint actions with
-- the same `step` as `exec`. A pure step records `ev` and leaves the
-- maps and the heap unchanged. That is `pure-step-heap`, for every
-- `Term`.
--
-- `heap-of-run` says the sidecar heap, the two permission maps, and the
-- stop reason after a mixed run are the result of `exec` on `heaps`,
-- which deletes pure steps and keeps every footprint action. A pure
-- `ev` step does not invent or discard a buffer. This is not a theorem
-- about emitted C, Rust, Zig, assembly, JavaScript, Go, Lean, Haskell,
-- or V, and it says nothing about session IR.
--
-- `ev` returns `nothing` for `Uncons`, `Abort`, and `Stream`, and for a
-- term that gets stuck. The observation is that `Maybe`. It is not a
-- footprint failure. `toIR-preserves` in `Muro.IR.Soundness` is a
-- different theorem: it relates source evaluation on the Core fragment
-- to `ev`. This file does not reprove it.
--
-- An authorized mixed run only changes a pre-existing cell when the
-- footprint projection has a `Cause` (`mixed-covered`). A read/write
-- projection leaves every cell that is not fully owned untouched
-- (`mixed-stable`).
--
-- Deleting a ghost step and running the checked machine on what remains
-- is not a heap equivalence. `erase-changes-heap` is that fact for an
-- unauthorized program. An `Auth` derivation agrees with the erased
-- machine `exec0` (`erase-agrees` in `Muro.Own.Run`).
--
-- This is the only ownership module that imports `Muro.IR.Soundness`.
-- It does not import `Muro.Check`, `Muro.Judgement`, or `Muro.Soundness`.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.Own.Image where

open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _<_)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; _≢_; refl; trans; cong)
open import Relation.Nullary.Negation.Core using (¬_)

open import Muro.IR using (Fun; Term; Ze)
open import Muro.IR.Soundness using (ev; Val; Env; natV)
open import Muro.Own.Perm using (Perm; lookup)
open import Muro.Own.Heap using (Heap; slot)
open import Muro.Own.Run

data IAct : Set where
  onHeap : Act → IAct
  pure   : ℕ → List Fun → Env → Term → IAct

data IObs : Set where
  heapObs : Obs → IObs
  pureObs : Maybe Val → IObs

data IOut : Set where
  istop : StopWhy → Heap → IOut
  idone : Perm → Perm → Heap → List IObs → IOut

icons : IObs → IOut → IOut
icons _ (istop why h) = istop why h
icons o (idone held p h os) = idone held p h (o ∷ os)

execI : ℕ → List IAct → Perm → Perm → Heap → IOut
execI _ [] held p h = idone held p h []
execI w (onHeap act ∷ xs) held p h with step w act held p h
... | halt why h' = istop why h'
... | go held' p' h' nothing = execI w xs held' p' h'
... | go held' p' h' (just o) =
  icons (heapObs o) (execI w xs held' p' h')
execI w (pure fuel prog env tm ∷ xs) held p h =
  icons (pureObs (ev fuel prog env tm)) (execI w xs held p h)

iheapOf : IOut → Heap
iheapOf (istop _ h) = h
iheapOf (idone _ _ h _) = h

-- Every pure step is `ev`. The maps and the footprint heap are the
-- maps and the heap of the continuation. For a one-step program they
-- are identical to the start.
pure-step-heap : ∀ w fuel prog env tm held p h →
  execI w (pure fuel prog env tm ∷ []) held p h
  ≡ idone held p h (pureObs (ev fuel prog env tm) ∷ [])
pure-step-heap _ _ _ _ _ _ _ _ = refl

ze-value : ∀ fuel prog env → ev fuel prog env Ze ≡ just (natV 0)
ze-value _ _ _ = refl

ze-heap : ∀ w h fuel prog env held p →
  execI w (pure fuel prog env Ze ∷ []) held p h
  ≡ idone held p h (pureObs (just (natV 0)) ∷ [])
ze-heap w h fuel prog env held p = pure-step-heap w fuel prog env Ze held p h

------------------------------------------------------------------------
-- The footprint projection. Pure steps disappear. Footprint actions,
-- ghost steps included, stay. `heap-of-run` says the sidecar agrees
-- with `exec` of that projection on the maps, the heap, and the stop.
------------------------------------------------------------------------

heaps : List IAct → List Act
heaps []                  = []
heaps (onHeap a ∷ xs)     = a ∷ heaps xs
heaps (pure _ _ _ _ ∷ xs) = heaps xs

data Agree : Out → IOut → Set where
  both-stop : ∀ {why h} → Agree (stop why h) (istop why h)
  both-done : ∀ {held p h os ios} →
    Agree (done held p h os) (idone held p h ios)

agree-cons : ∀ {o io out iout} →
  Agree out iout →
  Agree (cons o out) (icons io iout)
agree-cons both-stop = both-stop
agree-cons both-done = both-done

-- A pure observation is recorded beside a result the footprint
-- projection already decided. Maps, heap, and stop reason stay.
agree-icon : ∀ {io out iout} →
  Agree out iout →
  Agree out (icons io iout)
agree-icon both-stop = both-stop
agree-icon both-done = both-done

heap-of-run : ∀ w steps held p h →
  Agree (exec w (heaps steps) held p h) (execI w steps held p h)
heap-of-run _ [] _ _ _ = both-done
heap-of-run w (onHeap act ∷ xs) held p h with step w act held p h
... | halt _ _ = both-stop
... | go held' p' h' nothing = heap-of-run w xs held' p' h'
... | go held' p' h' (just _) = agree-cons (heap-of-run w xs held' p' h')
heap-of-run w (pure _ _ _ _ ∷ xs) held p h =
  agree-icon (heap-of-run w xs held p h)

agree-heap : ∀ {out iout} → Agree out iout → heapOf out ≡ iheapOf iout
agree-heap both-stop = refl
agree-heap both-done = refl

-- Read/write footprint, interleaved with pure terms: a cell that is
-- not fully owned stays as it was.
mixed-stable : ∀ {w held p steps h a} →
  Auth w held p (heaps steps) held p →
  OnlyRW (heaps steps) →
  lookup p a ≢ w →
  slot h a ≡ slot (iheapOf (execI w steps held p h)) a
mixed-stable {w = w} {held = held} {p = p} {steps = steps} {h = h} {a = a}
           auth orw neq =
  trans (rw-stable {w = w} {held = held} {p = p} {h = h} {a = a} auth orw neq)
    (cong (λ z → slot z a) (agree-heap (heap-of-run w steps held p h)))

-- Any authorized footprint, interleaved with pure terms: a pre-existing
-- cell that changes was written or freed under the whole local share.
mixed-covered : ∀ {w held p actsH actsP steps h a} →
  Auth w held p (heaps steps) actsH actsP →
  a < length h →
  slot h a ≢ slot (iheapOf (execI w steps held p h)) a →
  Cause w a held p (heaps steps)
mixed-covered {w = w} {held = held} {p = p} {steps = steps} {h = h} {a = a}
              auth a< diff =
  covered-safe {w = w} {held = held} {p = p} {h = h} {a = a} auth a<
    (λ eq → diff (trans eq
      (cong (λ z → slot z a) (agree-heap (heap-of-run w steps held p h)))))
