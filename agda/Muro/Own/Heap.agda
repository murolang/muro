------------------------------------------------------------------------
-- A heap of buffers beside the closed-run image.
--
-- `Muro.IR` has no store. This module is the footprint layer: a finite
-- list of slots. A slot is vacant (never allocated; only past the end),
-- live (a list of natural cells), or dead (freed).
--
-- Freshness. Allocation appends a live slot and returns `length` of the
-- heap it extended. Free replaces a live slot with `dead` and does not
-- shorten the heap. A later allocation therefore cannot return an
-- address that already exists, including an address that was freed.
-- The model does not reuse addresses. A stale share that names a dead
-- slot does not name the buffer a later allocation creates, because
-- that buffer has a new address.
--
-- Cells are natural numbers. This is not a C memory model, and it is
-- not a claim about an emitter.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.Own.Heap where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using (<⇒≢; _<?_; ≮⇒≥; ≤∧≢⇒<)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

open import Muro.Own.Share using (nothing≢just; just-inj)

data Slot : Set where
  vacant : Slot
  live   : List ℕ → Slot
  dead   : Slot

Heap : Set
Heap = List Slot

slot : Heap → ℕ → Slot
slot []       _       = vacant
slot (s ∷ _)  zero    = s
slot (_ ∷ h)  (suc a) = slot h a

setSlot : Heap → ℕ → Slot → Maybe Heap
setSlot []       _       _ = nothing
setSlot (_ ∷ h)  zero    s = just (s ∷ h)
setSlot (x ∷ h)  (suc a) s with setSlot h a s
... | nothing = nothing
... | just h' = just (x ∷ h')

update : ℕ → ℕ → List ℕ → Maybe (List ℕ)
update zero    v (_ ∷ xs) = just (v ∷ xs)
update (suc i) v (x ∷ xs) with update i v xs
... | nothing = nothing
... | just ys = just (x ∷ ys)
update _       _ []       = nothing

readBuf : ℕ → List ℕ → Maybe ℕ
readBuf zero    (x ∷ _)  = just x
readBuf (suc i) (_ ∷ xs) = readBuf i xs
readBuf _       []       = nothing

readCell : ℕ → ℕ → Heap → Maybe ℕ
readCell a i h with slot h a
readCell a i h | live buf = readBuf i buf
readCell a i h | vacant   = nothing
readCell a i h | dead     = nothing

writeCell : ℕ → ℕ → ℕ → Heap → Maybe Heap
writeCell a i v h with slot h a
writeCell a i v h | live buf with update i v buf
writeCell a i v h | live buf | just buf' = setSlot h a (live buf')
writeCell a i v h | live buf | nothing   = nothing
writeCell a i v h | vacant               = nothing
writeCell a i v h | dead                 = nothing

freeCell : ℕ → Heap → Maybe Heap
freeCell a h with slot h a
freeCell a h | live _ = setSlot h a dead
freeCell a h | vacant = nothing
freeCell a h | dead   = nothing

-- Append one live buffer. The address is the old length.
allocBuf : List ℕ → Heap → Heap × ℕ
allocBuf buf h = (h ++ (live buf ∷ []) , length h)

------------------------------------------------------------------------
-- What `setSlot` does to the slot it writes and to every other slot.
-- Recursion follows the heap, so the `with` inside `setSlot` is
-- instantiated by a concrete `nothing` or `just`.
------------------------------------------------------------------------

slot-set-eq : ∀ h a s h' → setSlot h a s ≡ just h' → slot h' a ≡ s
slot-set-eq [] _ _ _ eq = ⊥-elim (nothing≢just eq)
slot-set-eq (_ ∷ h) zero s .(s ∷ h) refl = refl
slot-set-eq (_ ∷ h) (suc a) s h' eq with setSlot h a s in p
... | nothing = ⊥-elim (nothing≢just eq)
... | just h0 with just-inj eq
... | refl = slot-set-eq h a s h0 p

slot-set-neq : ∀ h a b s h' →
  a ≢ b → setSlot h a s ≡ just h' → slot h' b ≡ slot h b
slot-set-neq [] _ _ _ _ _ eq = ⊥-elim (nothing≢just eq)
slot-set-neq (_ ∷ _) zero zero _ _ neq _ = ⊥-elim (neq refl)
slot-set-neq (_ ∷ h) zero (suc _) s .(s ∷ h) _ refl = refl
slot-set-neq (x ∷ h) (suc a) zero s h' _ eq with setSlot h a s
... | nothing = ⊥-elim (nothing≢just eq)
... | just h0 with just-inj eq
... | refl = refl
slot-set-neq (_ ∷ h) (suc a) (suc b) s h' neq eq with setSlot h a s in p
... | nothing = ⊥-elim (nothing≢just eq)
... | just h0 with just-inj eq
... | refl = slot-set-neq h a b s h0 (λ z → neq (cong suc z)) p

set-length : ∀ h a s h' → setSlot h a s ≡ just h' → length h' ≡ length h
set-length [] _ _ _ eq = ⊥-elim (nothing≢just eq)
set-length (_ ∷ h) zero s .(s ∷ h) refl = refl
set-length (_ ∷ h) (suc a) s h' eq with setSlot h a s in p
... | nothing = ⊥-elim (nothing≢just eq)
... | just h0 with just-inj eq
... | refl = cong suc (set-length h a s h0 p)

------------------------------------------------------------------------
-- Reads do not write. A write or a free touches one address.
------------------------------------------------------------------------

write-other : ∀ a b i v h h' →
  a ≢ b → writeCell a i v h ≡ just h' → slot h' b ≡ slot h b
write-other a b i v h h' neq eq with slot h a
write-other a b i v h h' neq eq | live buf with update i v buf
write-other a b i v h h' neq eq | live buf | just buf' =
  slot-set-neq h a b (live buf') h' neq eq
write-other a b i v h h' neq eq | live buf | nothing =
  ⊥-elim (nothing≢just eq)
write-other a b i v h h' neq eq | vacant = ⊥-elim (nothing≢just eq)
write-other a b i v h h' neq eq | dead   = ⊥-elim (nothing≢just eq)

write-length : ∀ a i v h h' → writeCell a i v h ≡ just h' → length h' ≡ length h
write-length a i v h h' eq with slot h a
write-length a i v h h' eq | live buf with update i v buf
write-length a i v h h' eq | live buf | just buf' =
  set-length h a (live buf') h' eq
write-length a i v h h' eq | live buf | nothing = ⊥-elim (nothing≢just eq)
write-length a i v h h' eq | vacant = ⊥-elim (nothing≢just eq)
write-length a i v h h' eq | dead   = ⊥-elim (nothing≢just eq)

free-other : ∀ a b h h' → a ≢ b → freeCell a h ≡ just h' → slot h' b ≡ slot h b
free-other a b h h' neq eq with slot h a
free-other a b h h' neq eq | live _ = slot-set-neq h a b dead h' neq eq
free-other a b h h' neq eq | vacant = ⊥-elim (nothing≢just eq)
free-other a b h h' neq eq | dead   = ⊥-elim (nothing≢just eq)

free-length : ∀ a h h' → freeCell a h ≡ just h' → length h' ≡ length h
free-length a h h' eq with slot h a
free-length a h h' eq | live _ = set-length h a dead h' eq
free-length a h h' eq | vacant = ⊥-elim (nothing≢just eq)
free-length a h h' eq | dead   = ⊥-elim (nothing≢just eq)

free-dead : ∀ a h h' → freeCell a h ≡ just h' → slot h' a ≡ dead
free-dead a h h' eq with slot h a
free-dead a h h' eq | live _ = slot-set-eq h a dead h' eq
free-dead a h h' eq | vacant = ⊥-elim (nothing≢just eq)
free-dead a h h' eq | dead   = ⊥-elim (nothing≢just eq)

------------------------------------------------------------------------
-- Allocation returns a fresh address and leaves the old prefix alone.
-- A dead slot stays dead: addresses are not reused.
------------------------------------------------------------------------

length-snoc : ∀ {A : Set} (xs : List A) (x : A) →
  length (xs ++ (x ∷ [])) ≡ suc (length xs)
length-snoc []       _ = refl
length-snoc (_ ∷ xs) x = cong suc (length-snoc xs x)

alloc-addr : ∀ buf h → proj₂ (allocBuf buf h) ≡ length h
alloc-addr buf h = refl

alloc-fresh : ∀ buf h a → a < length h → proj₂ (allocBuf buf h) ≢ a
alloc-fresh buf h a a< eq = <⇒≢ a< (sym eq)

alloc-longer : ∀ buf h → length (proj₁ (allocBuf buf h)) ≡ suc (length h)
alloc-longer buf h = length-snoc h (live buf)

slot-snoc-old : ∀ (h : Heap) s a → a < length h → slot (h ++ (s ∷ [])) a ≡ slot h a
slot-snoc-old (x ∷ h) s zero    _        = refl
slot-snoc-old (_ ∷ h) s (suc a) (s≤s a<) = slot-snoc-old h s a a<
slot-snoc-old []      _ _       ()

slot-snoc-new : ∀ (h : Heap) s → slot (h ++ (s ∷ [])) (length h) ≡ s
slot-snoc-new []      s = refl
slot-snoc-new (_ ∷ h) s = slot-snoc-new h s

alloc-old : ∀ buf h a → a < length h → slot (proj₁ (allocBuf buf h)) a ≡ slot h a
alloc-old buf h a a< = slot-snoc-old h (live buf) a a<

alloc-new : ∀ buf h → slot (proj₁ (allocBuf buf h)) (proj₂ (allocBuf buf h)) ≡ live buf
alloc-new buf h = slot-snoc-new h (live buf)

-- Past the end every slot is vacant. Allocation leaves every address
-- other than the fresh one alone, including those past the new end.
slot-vacant : ∀ h a → length h ≤ a → slot h a ≡ vacant
slot-vacant []      _       _        = refl
slot-vacant (_ ∷ _) zero    ()
slot-vacant (_ ∷ h) (suc a) (s≤s le) = slot-vacant h a le

slot-alloc-neq : ∀ buf h a → a ≢ length h →
  slot (proj₁ (allocBuf buf h)) a ≡ slot h a
slot-alloc-neq buf h a neq with a <? length h
... | yes a< = alloc-old buf h a a<
... | no ¬< =
  let len≤ = ≮⇒≥ ¬<
      len< = ≤∧≢⇒< len≤ (λ eq → neq (sym eq))
      ext≤ = subst (λ n → n ≤ a) (sym (alloc-longer buf h)) len<
  in trans (slot-vacant (proj₁ (allocBuf buf h)) a ext≤)
           (sym (slot-vacant h a len≤))

vacant≢dead : ¬ (vacant ≡ dead)
vacant≢dead ()

-- Allocating does not turn a dead slot into a live one, and it does
-- not hand that address out again (`alloc-fresh`).
no-reuse : ∀ buf h a → slot h a ≡ dead → slot (proj₁ (allocBuf buf h)) a ≡ dead
no-reuse buf []      a eq = ⊥-elim (vacant≢dead eq)
no-reuse buf (s ∷ h) zero eq rewrite eq = refl
no-reuse buf (_ ∷ h) (suc a) eq = no-reuse buf h a eq
