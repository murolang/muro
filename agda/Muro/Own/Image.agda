------------------------------------------------------------------------
-- The footprint layer beside the closed-run evaluator.
--
-- `Muro.IR` has no buffer, load, store, or free. A step here is either
-- one footprint action from `Muro.Own.Run` or one pure term. A pure step
-- records `ev`'s result and leaves the footprint heap unchanged. That is
-- `pure-step-heap`, and it is stated for every `Term`.
--
-- `ev` returns `nothing` for `Uncons`, `Abort`, and `Stream`, and for a
-- term that gets stuck. The observation is that `Maybe`. It is not a
-- footprint failure. `toIR-preserves` in `Muro.IR.Soundness` is a
-- different theorem: it relates source evaluation on the Core fragment
-- to `ev`. This file does not reprove it.
--
-- An authorized mixed run only changes a pre-existing cell when the
-- footprint projection has a `Cause`: a write or a free under the whole
-- local share (`mixed-covered`). A read/write projection leaves every
-- cell that is not fully owned untouched (`mixed-stable`).
--
-- Erasing ghost footprint actions leaves pure steps and physical
-- actions in place (`eraseI-exec`). This is not a theorem about emitted
-- C, Rust, Zig, assembly, JavaScript, Go, Lean, or Haskell, and it says
-- nothing about session IR.
--
-- This is the only ownership module that imports `Muro.IR.Soundness`.
-- It does not import `Muro.Check`, `Muro.Judgement`, or `Muro.Soundness`.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.Own.Image where

open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _<_)
open import Data.Product using (_×_; _,_; Σ; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary.Negation.Core using (¬_)

open import Muro.IR using (Fun; Term; Ze)
open import Muro.IR.Soundness using (ev; Val; Env; natV)
open import Muro.Own.Share using (nothing≢just; just-inj)
open import Muro.Own.Perm using (Perm; lookup)
open import Muro.Own.Heap
open import Muro.Own.Run

data IAct : Set where
  onHeap : Act → IAct
  pure   : ℕ → List Fun → Env → Term → IAct

data IObs : Set where
  heapObs : Obs → IObs
  pureObs : Maybe Val → IObs

mapI : IObs → Maybe (Heap × List IObs) → Maybe (Heap × List IObs)
mapI _ nothing         = nothing
mapI o (just (h , os)) = just (h , o ∷ os)

execI : List IAct → Heap → Maybe (Heap × List IObs)
execI [] h = just (h , [])
execI (onHeap (rd a i) ∷ xs) h with readCell a i h
... | nothing = nothing
... | just v  = mapI (heapObs (saw v)) (execI xs h)
execI (onHeap (wr a i v) ∷ xs) h with writeCell a i v h
... | nothing = nothing
... | just h1 = mapI (heapObs (wrote a i v)) (execI xs h1)
execI (onHeap (alc buf) ∷ xs) h =
  mapI (heapObs (allocated (proj₂ (allocBuf buf h))))
       (execI xs (proj₁ (allocBuf buf h)))
execI (onHeap (fre a) ∷ xs) h with freeCell a h
... | nothing = nothing
... | just h1 = mapI (heapObs (freed a)) (execI xs h1)
execI (onHeap (spl _ _ _) ∷ xs) h = execI xs h
execI (onHeap (jn _ _ _) ∷ xs) h = execI xs h
execI (onHeap (drp _) ∷ xs) h = execI xs h
execI (pure fuel prog env tm ∷ xs) h =
  mapI (pureObs (ev fuel prog env tm)) (execI xs h)

-- Every pure step is `ev`, and the footprint heap is the heap of the
-- continuation. For a one-step program the heap is identical.
pure-step-heap : ∀ fuel prog env tm h →
  execI (pure fuel prog env tm ∷ []) h
  ≡ just (h , pureObs (ev fuel prog env tm) ∷ [])
pure-step-heap _ _ _ _ _ = refl

ze-value : ∀ fuel prog env → ev fuel prog env Ze ≡ just (natV 0)
ze-value _ _ _ = refl

ze-heap : ∀ h fuel prog env →
  execI (pure fuel prog env Ze ∷ []) h
  ≡ just (h , pureObs (just (natV 0)) ∷ [])
ze-heap h fuel prog env = pure-step-heap fuel prog env Ze h

------------------------------------------------------------------------
-- The footprint projection. Pure steps disappear. Ghost actions stay,
-- and `exec` already skips them, so the heaps agree.
------------------------------------------------------------------------

heaps : List IAct → List Act
heaps []                      = []
heaps (onHeap a ∷ xs)         = a ∷ heaps xs
heaps (pure _ _ _ _ ∷ xs)     = heaps xs

execI-proj : ∀ steps h {h' os} →
  execI steps h ≡ just (h' , os) →
  Σ (List Obs) (λ hos → exec (heaps steps) h ≡ just (h' , hos))
execI-proj [] h eq with ×-inj (just-inj eq)
... | refl , refl = [] , refl
execI-proj (onHeap (rd a i) ∷ xs) h eq with readCell a i h
... | nothing = ⊥-elim (nothing≢just eq)
... | just v with execI xs h in rest
... | nothing = ⊥-elim (nothing≢just eq)
... | just (h1 , _) with just-inj eq
... | refl with execI-proj xs h rest
... | hos , heapEq = saw v ∷ hos , cong (mapObs (saw v)) heapEq
execI-proj (onHeap (wr a i v) ∷ xs) h eq with writeCell a i v h
... | nothing = ⊥-elim (nothing≢just eq)
... | just h1 with execI xs h1 in rest
... | nothing = ⊥-elim (nothing≢just eq)
... | just _ with just-inj eq
... | refl with execI-proj xs h1 rest
... | hos , heapEq = wrote a i v ∷ hos , cong (mapObs (wrote a i v)) heapEq
execI-proj (onHeap (alc buf) ∷ xs) h eq
  with execI xs (proj₁ (allocBuf buf h)) in rest
... | nothing = ⊥-elim (nothing≢just eq)
... | just _ with just-inj eq
... | refl with execI-proj xs (proj₁ (allocBuf buf h)) rest
... | hos , heapEq =
  allocated (proj₂ (allocBuf buf h)) ∷ hos
  , cong (mapObs (allocated (proj₂ (allocBuf buf h)))) heapEq
execI-proj (onHeap (fre a) ∷ xs) h eq with freeCell a h
... | nothing = ⊥-elim (nothing≢just eq)
... | just h1 with execI xs h1 in rest
... | nothing = ⊥-elim (nothing≢just eq)
... | just _ with just-inj eq
... | refl with execI-proj xs h1 rest
... | hos , heapEq = freed a ∷ hos , cong (mapObs (freed a)) heapEq
execI-proj (onHeap (spl _ _ _) ∷ xs) h eq = execI-proj xs h eq
execI-proj (onHeap (jn _ _ _) ∷ xs) h eq = execI-proj xs h eq
execI-proj (onHeap (drp _) ∷ xs) h eq = execI-proj xs h eq
execI-proj (pure _ _ _ _ ∷ xs) h eq with execI xs h in rest
... | nothing = ⊥-elim (nothing≢just eq)
... | just _ with just-inj eq
... | refl = execI-proj xs h rest

-- Read/write footprint, interleaved with pure terms: a cell that is
-- not fully owned stays as it was.
mixed-stable : ∀ {w held p steps h h' ios a} →
  Auth w held p (heaps steps) held p →
  OnlyRW (heaps steps) →
  execI steps h ≡ just (h' , ios) →
  lookup p a ≢ w →
  slot h a ≡ slot h' a
mixed-stable {steps = steps} {h = h} auth orw eq neq
  with execI-proj steps h eq
... | _ , heapEq = rw-stable auth orw heapEq neq

-- Any authorized footprint, interleaved with pure terms: a pre-existing
-- cell that changes was written or freed under the whole local share.
mixed-covered : ∀ {w held p actsH actsP steps h h' ios a} →
  Auth w held p (heaps steps) actsH actsP →
  execI steps h ≡ just (h' , ios) →
  a < length h →
  slot h a ≢ slot h' a →
  Cause w a held p (heaps steps)
mixed-covered {steps = steps} {h = h} auth eq a< diff
  with execI-proj steps h eq
... | _ , heapEq = covered-safe auth heapEq a< diff

------------------------------------------------------------------------
-- Erasure of ghost footprint actions. Pure terms stay. The heap result
-- and the observation list stay.
------------------------------------------------------------------------

eraseI : List IAct → List IAct
eraseI []                            = []
eraseI (onHeap (rd a i) ∷ xs)        = onHeap (rd a i) ∷ eraseI xs
eraseI (onHeap (wr a i v) ∷ xs)      = onHeap (wr a i v) ∷ eraseI xs
eraseI (onHeap (alc buf) ∷ xs)       = onHeap (alc buf) ∷ eraseI xs
eraseI (onHeap (fre a) ∷ xs)         = onHeap (fre a) ∷ eraseI xs
eraseI (onHeap (spl _ _ _) ∷ xs)     = eraseI xs
eraseI (onHeap (jn _ _ _) ∷ xs)      = eraseI xs
eraseI (onHeap (drp _) ∷ xs)         = eraseI xs
eraseI (pure f p e t ∷ xs)           = pure f p e t ∷ eraseI xs

eraseI-exec : ∀ steps h → execI steps h ≡ execI (eraseI steps) h
eraseI-exec [] h = refl
eraseI-exec (onHeap (rd a i) ∷ xs) h with readCell a i h
... | nothing = refl
... | just _ rewrite eraseI-exec xs h = refl
eraseI-exec (onHeap (wr a i v) ∷ xs) h with writeCell a i v h
... | nothing = refl
... | just h1 rewrite eraseI-exec xs h1 = refl
eraseI-exec (onHeap (alc buf) ∷ xs) h
  rewrite eraseI-exec xs (proj₁ (allocBuf buf h)) = refl
eraseI-exec (onHeap (fre a) ∷ xs) h with freeCell a h
... | nothing = refl
... | just h1 rewrite eraseI-exec xs h1 = refl
eraseI-exec (onHeap (spl _ _ _) ∷ xs) h = eraseI-exec xs h
eraseI-exec (onHeap (jn _ _ _) ∷ xs) h = eraseI-exec xs h
eraseI-exec (onHeap (drp _) ∷ xs) h = eraseI-exec xs h
eraseI-exec (pure _ _ _ _ ∷ xs) h rewrite eraseI-exec xs h = refl
