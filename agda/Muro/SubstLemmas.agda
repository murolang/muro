------------------------------------------------------------------------
-- The renaming / substitution algebra of Tm.
--
-- Every lemma is by induction on the term. Binder cases use the lemma
-- on the lifted map, so maps are compared pointwise (≗); there is no
-- function extensionality. The corollaries at the end are what the
-- metatheory uses: inst-wk, sub-inst, ren-inst, closed-*, inst-motSuc.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.SubstLemmas where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; cong; cong₂)

open import Muro.Base
open import Muro.Syntax
open import Muro.Subst

infix 4 _≗_
_≗_ : ∀ {A B : Set} → (A → B) → (A → B) → Set
f ≗ g = ∀ x → f x ≡ g x

------------------------------------------------------------------------
-- Pointwise equality is respected.
------------------------------------------------------------------------

lift-ext : ∀ {n m} {ρ ρ′ : Fin n → Fin m} → ρ ≗ ρ′ → lift ρ ≗ lift ρ′
lift-ext h zero    = refl
lift-ext h (suc i) = cong suc (h i)

lifts-ext : ∀ {n m} {σ σ′ : Fin n → Tm m} → σ ≗ σ′ → lifts σ ≗ lifts σ′
lifts-ext h zero    = refl
lifts-ext h (suc i) = cong wk (h i)

mutual
  ren-ext : ∀ {n m} {ρ ρ′ : Fin n → Fin m} → ρ ≗ ρ′ → (t : Tm n)
    → ren ρ t ≡ ren ρ′ t
  ren-ext h (var i) = cong var (h i)
  ren-ext h typ = refl
  ren-ext h (pi q A B) rewrite ren-ext h A | ren-ext (lift-ext h) B = refl
  ren-ext h (lam q A t) rewrite ren-ext h A | ren-ext (lift-ext h) t = refl
  ren-ext h (app f a) rewrite ren-ext h f | ren-ext h a = refl
  ren-ext h nat = refl
  ren-ext h ze = refl
  ren-ext h (su t) rewrite ren-ext h t = refl
  ren-ext h unit = refl
  ren-ext h one = refl
  ren-ext h empty = refl
  ren-ext h (dty i) = refl
  ren-ext h (ctor i j) = refl
  ren-ext h (mData e P ars bs)
    rewrite ren-ext h e | ren-ext (lift-ext h) P | renList-ext h bs = refl
  ren-ext h (mNat e P z s)
    rewrite ren-ext h e | ren-ext (lift-ext h) P | ren-ext h z
          | ren-ext (lift-ext h) s = refl
  ren-ext h (mEmp e P) rewrite ren-ext h e | ren-ext (lift-ext h) P = refl
  ren-ext h (mUnit e P u)
    rewrite ren-ext h e | ren-ext (lift-ext h) P | ren-ext h u = refl
  ren-ext h (idt A a b) rewrite ren-ext h A | ren-ext h a | ren-ext h b = refl
  ren-ext h rfl = refl
  ren-ext h (rwt e P t)
    rewrite ren-ext h e | ren-ext (lift-ext h) P | ren-ext h t = refl
  ren-ext h (def i) = refl
  ren-ext h (ann e A) rewrite ren-ext h e | ren-ext h A = refl
  ren-ext h (prod A B) rewrite ren-ext h A | ren-ext h B = refl
  ren-ext h (pair a b) rewrite ren-ext h a | ren-ext h b = refl
  ren-ext h (letp e t) rewrite ren-ext h e | ren-ext (lift-ext (lift-ext h)) t = refl
  ren-ext h (nu F) rewrite ren-ext (lift-ext h) F = refl
  ren-ext h (unf s f) rewrite ren-ext h s | ren-ext h f = refl
  ren-ext h (ucons s) rewrite ren-ext h s = refl
  ren-ext h i64 = refl
  ren-ext h f32ty = refl
  ren-ext h (tensor d s) rewrite ren-ext h d | ren-ext h s = refl
  ren-ext h (addi x y) rewrite ren-ext h x | ren-ext h y = refl
  ren-ext h (muli x y) rewrite ren-ext h x | ren-ext h y = refl
  ren-ext h (addt t u) rewrite ren-ext h t | ren-ext h u = refl
  ren-ext h (toi64 t) rewrite ren-ext h t = refl
  ren-ext h (packi x y) rewrite ren-ext h x | ren-ext h y = refl
  ren-ext h (word op ts) rewrite renList-ext h ts = refl
  ren-ext h (f32 op ts) rewrite renList-ext h ts = refl
  ren-ext h ivl = refl
  ren-ext h i0 = refl
  ren-ext h i1 = refl
  ren-ext h (pathP A a b) rewrite ren-ext (lift-ext h) A | ren-ext h a | ren-ext h b = refl
  ren-ext h (plam t) rewrite ren-ext (lift-ext h) t = refl
  ren-ext h (papp p r) rewrite ren-ext h p | ren-ext h r = refl
  ren-ext h (coe r s A e)
    rewrite ren-ext h r | ren-ext h s | ren-ext (lift-ext h) A | ren-ext h e = refl
  ren-ext h (hcom r s A x u0 u1 c)
    rewrite ren-ext h r | ren-ext h s | ren-ext (lift-ext h) A | ren-ext h x
          | ren-ext (lift-ext h) u0 | ren-ext (lift-ext h) u1 | ren-ext (lift-ext h) c = refl
  ren-ext h (trunc A) rewrite ren-ext h A = refl
  ren-ext h (tinc a) rewrite ren-ext h a = refl
  ren-ext h (tsquash x y r) rewrite ren-ext h x | ren-ext h y | ren-ext h r = refl
  ren-ext h (trec A B hp f e)
    rewrite ren-ext h A | ren-ext h B | ren-ext h hp | ren-ext h f | ren-ext h e = refl
  ren-ext h (quot A R) rewrite ren-ext h A | ren-ext h R = refl
  ren-ext h (qcls a) rewrite ren-ext h a = refl
  ren-ext h (qeq a b rel r)
    rewrite ren-ext h a | ren-ext h b | ren-ext h rel | ren-ext h r = refl
  ren-ext h (qsquash p q r)
    rewrite ren-ext h p | ren-ext h q | ren-ext h r = refl
  ren-ext h (qind A R B hp f resp e)
    rewrite ren-ext h A | ren-ext h R | ren-ext h B | ren-ext h hp
          | ren-ext h f | ren-ext h resp | ren-ext h e = refl
  ren-ext h (pdiscr b p) rewrite ren-ext h b | ren-ext h p = refl

  renList-ext : ∀ {n m} {ρ ρ′ : Fin n → Fin m} → ρ ≗ ρ′ → (ts : List (Tm n))
    → renList ρ ts ≡ renList ρ′ ts
  renList-ext h [] = refl
  renList-ext h (t ∷ ts) rewrite ren-ext h t | renList-ext h ts = refl

mutual
  sub-ext : ∀ {n m} {σ σ′ : Fin n → Tm m} → σ ≗ σ′ → (t : Tm n)
    → sub σ t ≡ sub σ′ t
  sub-ext h (var i) = h i
  sub-ext h typ = refl
  sub-ext h (pi q A B) rewrite sub-ext h A | sub-ext (lifts-ext h) B = refl
  sub-ext h (lam q A t) rewrite sub-ext h A | sub-ext (lifts-ext h) t = refl
  sub-ext h (app f a) rewrite sub-ext h f | sub-ext h a = refl
  sub-ext h nat = refl
  sub-ext h ze = refl
  sub-ext h (su t) rewrite sub-ext h t = refl
  sub-ext h unit = refl
  sub-ext h one = refl
  sub-ext h empty = refl
  sub-ext h (dty i) = refl
  sub-ext h (ctor i j) = refl
  sub-ext h (mData e P ars bs)
    rewrite sub-ext h e | sub-ext (lifts-ext h) P | subList-ext h bs = refl
  sub-ext h (mNat e P z s)
    rewrite sub-ext h e | sub-ext (lifts-ext h) P | sub-ext h z
          | sub-ext (lifts-ext h) s = refl
  sub-ext h (mEmp e P) rewrite sub-ext h e | sub-ext (lifts-ext h) P = refl
  sub-ext h (mUnit e P u)
    rewrite sub-ext h e | sub-ext (lifts-ext h) P | sub-ext h u = refl
  sub-ext h (idt A a b) rewrite sub-ext h A | sub-ext h a | sub-ext h b = refl
  sub-ext h rfl = refl
  sub-ext h (rwt e P t)
    rewrite sub-ext h e | sub-ext (lifts-ext h) P | sub-ext h t = refl
  sub-ext h (def i) = refl
  sub-ext h (ann e A) rewrite sub-ext h e | sub-ext h A = refl
  sub-ext h (prod A B) rewrite sub-ext h A | sub-ext h B = refl
  sub-ext h (pair a b) rewrite sub-ext h a | sub-ext h b = refl
  sub-ext h (letp e t) rewrite sub-ext h e | sub-ext (lifts-ext (lifts-ext h)) t = refl
  sub-ext h (nu F) rewrite sub-ext (lifts-ext h) F = refl
  sub-ext h (unf s f) rewrite sub-ext h s | sub-ext h f = refl
  sub-ext h (ucons s) rewrite sub-ext h s = refl
  sub-ext h i64 = refl
  sub-ext h f32ty = refl
  sub-ext h (tensor d s) rewrite sub-ext h d | sub-ext h s = refl
  sub-ext h (addi x y) rewrite sub-ext h x | sub-ext h y = refl
  sub-ext h (muli x y) rewrite sub-ext h x | sub-ext h y = refl
  sub-ext h (addt t u) rewrite sub-ext h t | sub-ext h u = refl
  sub-ext h (toi64 t) rewrite sub-ext h t = refl
  sub-ext h (packi x y) rewrite sub-ext h x | sub-ext h y = refl
  sub-ext h (word op ts) rewrite subList-ext h ts = refl
  sub-ext h (f32 op ts) rewrite subList-ext h ts = refl
  sub-ext h ivl = refl
  sub-ext h i0 = refl
  sub-ext h i1 = refl
  sub-ext h (pathP A a b) rewrite sub-ext (lifts-ext h) A | sub-ext h a | sub-ext h b = refl
  sub-ext h (plam t) rewrite sub-ext (lifts-ext h) t = refl
  sub-ext h (papp p r) rewrite sub-ext h p | sub-ext h r = refl
  sub-ext h (coe r s A e)
    rewrite sub-ext h r | sub-ext h s | sub-ext (lifts-ext h) A | sub-ext h e = refl
  sub-ext h (hcom r s A x u0 u1 c)
    rewrite sub-ext h r | sub-ext h s | sub-ext (lifts-ext h) A | sub-ext h x
          | sub-ext (lifts-ext h) u0 | sub-ext (lifts-ext h) u1 | sub-ext (lifts-ext h) c = refl
  sub-ext h (trunc A) rewrite sub-ext h A = refl
  sub-ext h (tinc a) rewrite sub-ext h a = refl
  sub-ext h (tsquash x y r) rewrite sub-ext h x | sub-ext h y | sub-ext h r = refl
  sub-ext h (trec A B hp f e)
    rewrite sub-ext h A | sub-ext h B | sub-ext h hp | sub-ext h f | sub-ext h e = refl
  sub-ext h (quot A R) rewrite sub-ext h A | sub-ext h R = refl
  sub-ext h (qcls a) rewrite sub-ext h a = refl
  sub-ext h (qeq a b rel r)
    rewrite sub-ext h a | sub-ext h b | sub-ext h rel | sub-ext h r = refl
  sub-ext h (qsquash p q r)
    rewrite sub-ext h p | sub-ext h q | sub-ext h r = refl
  sub-ext h (qind A R B hp f resp e)
    rewrite sub-ext h A | sub-ext h R | sub-ext h B | sub-ext h hp
          | sub-ext h f | sub-ext h resp | sub-ext h e = refl
  sub-ext h (pdiscr b p) rewrite sub-ext h b | sub-ext h p = refl

  subList-ext : ∀ {n m} {σ σ′ : Fin n → Tm m} → σ ≗ σ′ → (ts : List (Tm n))
    → subList σ ts ≡ subList σ′ ts
  subList-ext h [] = refl
  subList-ext h (t ∷ ts) rewrite sub-ext h t | subList-ext h ts = refl

------------------------------------------------------------------------
-- Identity and composition.
------------------------------------------------------------------------

lift-id : ∀ {n} → lift {n} (λ x → x) ≗ (λ x → x)
lift-id zero    = refl
lift-id (suc i) = refl

mutual
  ren-id : ∀ {n} (t : Tm n) → ren (λ x → x) t ≡ t
  ren-id (var i) = refl
  ren-id typ = refl
  ren-id (pi q A B) rewrite ren-id A | ren-ext lift-id B | ren-id B = refl
  ren-id (lam q A t) rewrite ren-id A | ren-ext lift-id t | ren-id t = refl
  ren-id (app f a) rewrite ren-id f | ren-id a = refl
  ren-id nat = refl
  ren-id ze = refl
  ren-id (su t) rewrite ren-id t = refl
  ren-id unit = refl
  ren-id one = refl
  ren-id empty = refl
  ren-id (dty i) = refl
  ren-id (ctor i j) = refl
  ren-id (mData e P ars bs)
    rewrite ren-id e | ren-ext lift-id P | ren-id P | renList-id bs = refl
  ren-id (mNat e P z s)
    rewrite ren-id e | ren-ext lift-id P | ren-id P | ren-id z
          | ren-ext lift-id s | ren-id s = refl
  ren-id (mEmp e P) rewrite ren-id e | ren-ext lift-id P | ren-id P = refl
  ren-id (mUnit e P u)
    rewrite ren-id e | ren-ext lift-id P | ren-id P | ren-id u = refl
  ren-id (idt A a b) rewrite ren-id A | ren-id a | ren-id b = refl
  ren-id rfl = refl
  ren-id (rwt e P t)
    rewrite ren-id e | ren-ext lift-id P | ren-id P | ren-id t = refl
  ren-id (def i) = refl
  ren-id (ann e A) rewrite ren-id e | ren-id A = refl
  ren-id (prod A B) rewrite ren-id A | ren-id B = refl
  ren-id (pair a b) rewrite ren-id a | ren-id b = refl
  ren-id (letp e t)
    rewrite ren-id e | ren-ext (lift-ext lift-id) t | ren-ext lift-id t | ren-id t = refl
  ren-id (nu F) rewrite ren-ext lift-id F | ren-id F = refl
  ren-id (unf s f) rewrite ren-id s | ren-id f = refl
  ren-id (ucons s) rewrite ren-id s = refl
  ren-id i64 = refl
  ren-id f32ty = refl
  ren-id (tensor d s) rewrite ren-id d | ren-id s = refl
  ren-id (addi x y) rewrite ren-id x | ren-id y = refl
  ren-id (muli x y) rewrite ren-id x | ren-id y = refl
  ren-id (addt t u) rewrite ren-id t | ren-id u = refl
  ren-id (toi64 t) rewrite ren-id t = refl
  ren-id (packi x y) rewrite ren-id x | ren-id y = refl
  ren-id (word op ts) rewrite renList-id ts = refl
  ren-id (f32 op ts) rewrite renList-id ts = refl
  ren-id ivl = refl
  ren-id i0 = refl
  ren-id i1 = refl
  ren-id (pathP A a b) rewrite ren-ext lift-id A | ren-id A | ren-id a | ren-id b = refl
  ren-id (plam t) rewrite ren-ext lift-id t | ren-id t = refl
  ren-id (papp p r) rewrite ren-id p | ren-id r = refl
  ren-id (coe r s A e)
    rewrite ren-id r | ren-id s | ren-ext lift-id A | ren-id A | ren-id e = refl
  ren-id (hcom r s A x u0 u1 c)
    rewrite ren-id r | ren-id s | ren-ext lift-id A | ren-id A | ren-id x
          | ren-ext lift-id u0 | ren-id u0 | ren-ext lift-id u1 | ren-id u1
          | ren-ext lift-id c | ren-id c = refl
  ren-id (trunc A) rewrite ren-id A = refl
  ren-id (tinc a) rewrite ren-id a = refl
  ren-id (tsquash x y r) rewrite ren-id x | ren-id y | ren-id r = refl
  ren-id (trec A B h f e)
    rewrite ren-id A | ren-id B | ren-id h | ren-id f | ren-id e = refl
  ren-id (quot A R) rewrite ren-id A | ren-id R = refl
  ren-id (qcls a) rewrite ren-id a = refl
  ren-id (qeq a b rel r)
    rewrite ren-id a | ren-id b | ren-id rel | ren-id r = refl
  ren-id (qsquash p q r)
    rewrite ren-id p | ren-id q | ren-id r = refl
  ren-id (qind A R B h f resp e)
    rewrite ren-id A | ren-id R | ren-id B | ren-id h
          | ren-id f | ren-id resp | ren-id e = refl
  ren-id (pdiscr b p) rewrite ren-id b | ren-id p = refl

  renList-id : ∀ {n} (ts : List (Tm n)) → renList (λ x → x) ts ≡ ts
  renList-id [] = refl
  renList-id (t ∷ ts) rewrite ren-id t | renList-id ts = refl

lift-∘ : ∀ {n m k} (ρ : Fin m → Fin k) (ρ′ : Fin n → Fin m)
  → (λ x → lift ρ (lift ρ′ x)) ≗ lift (λ x → ρ (ρ′ x))
lift-∘ ρ ρ′ zero    = refl
lift-∘ ρ ρ′ (suc i) = refl

mutual
  ren-ren : ∀ {n m k} (ρ : Fin m → Fin k) (ρ′ : Fin n → Fin m) (t : Tm n)
    → ren ρ (ren ρ′ t) ≡ ren (λ x → ρ (ρ′ x)) t
  ren-ren ρ ρ′ (var i) = refl
  ren-ren ρ ρ′ typ = refl
  ren-ren ρ ρ′ (pi q A B)
    rewrite ren-ren ρ ρ′ A | ren-ren (lift ρ) (lift ρ′) B
          | ren-ext (lift-∘ ρ ρ′) B = refl
  ren-ren ρ ρ′ (lam q A t)
    rewrite ren-ren ρ ρ′ A | ren-ren (lift ρ) (lift ρ′) t
          | ren-ext (lift-∘ ρ ρ′) t = refl
  ren-ren ρ ρ′ (app f a) rewrite ren-ren ρ ρ′ f | ren-ren ρ ρ′ a = refl
  ren-ren ρ ρ′ nat = refl
  ren-ren ρ ρ′ ze = refl
  ren-ren ρ ρ′ (su t) rewrite ren-ren ρ ρ′ t = refl
  ren-ren ρ ρ′ unit = refl
  ren-ren ρ ρ′ one = refl
  ren-ren ρ ρ′ empty = refl
  ren-ren ρ ρ′ (dty i) = refl
  ren-ren ρ ρ′ (ctor i j) = refl
  ren-ren ρ ρ′ (mData e P ars bs)
    rewrite ren-ren ρ ρ′ e | ren-ren (lift ρ) (lift ρ′) P
          | ren-ext (lift-∘ ρ ρ′) P | renList-ren ρ ρ′ bs = refl
  ren-ren ρ ρ′ (mNat e P z s)
    rewrite ren-ren ρ ρ′ e | ren-ren (lift ρ) (lift ρ′) P
          | ren-ext (lift-∘ ρ ρ′) P | ren-ren ρ ρ′ z
          | ren-ren (lift ρ) (lift ρ′) s | ren-ext (lift-∘ ρ ρ′) s = refl
  ren-ren ρ ρ′ (mEmp e P)
    rewrite ren-ren ρ ρ′ e | ren-ren (lift ρ) (lift ρ′) P
          | ren-ext (lift-∘ ρ ρ′) P = refl
  ren-ren ρ ρ′ (mUnit e P u)
    rewrite ren-ren ρ ρ′ e | ren-ren (lift ρ) (lift ρ′) P
          | ren-ext (lift-∘ ρ ρ′) P | ren-ren ρ ρ′ u = refl
  ren-ren ρ ρ′ (idt A a b)
    rewrite ren-ren ρ ρ′ A | ren-ren ρ ρ′ a | ren-ren ρ ρ′ b = refl
  ren-ren ρ ρ′ rfl = refl
  ren-ren ρ ρ′ (rwt e P t)
    rewrite ren-ren ρ ρ′ e | ren-ren (lift ρ) (lift ρ′) P
          | ren-ext (lift-∘ ρ ρ′) P | ren-ren ρ ρ′ t = refl
  ren-ren ρ ρ′ (def i) = refl
  ren-ren ρ ρ′ (ann e A) rewrite ren-ren ρ ρ′ e | ren-ren ρ ρ′ A = refl
  ren-ren ρ ρ′ (prod A B) rewrite ren-ren ρ ρ′ A | ren-ren ρ ρ′ B = refl
  ren-ren ρ ρ′ (pair a b) rewrite ren-ren ρ ρ′ a | ren-ren ρ ρ′ b = refl
  ren-ren ρ ρ′ (letp e t)
    rewrite ren-ren ρ ρ′ e | ren-ren (lift (lift ρ)) (lift (lift ρ′)) t
          | ren-ext (lift-∘ (lift ρ) (lift ρ′)) t | ren-ext (lift-ext (lift-∘ ρ ρ′)) t = refl
  ren-ren ρ ρ′ (nu F)
    rewrite ren-ren (lift ρ) (lift ρ′) F | ren-ext (lift-∘ ρ ρ′) F = refl
  ren-ren ρ ρ′ (unf s f) rewrite ren-ren ρ ρ′ s | ren-ren ρ ρ′ f = refl
  ren-ren ρ ρ′ (ucons s) rewrite ren-ren ρ ρ′ s = refl
  ren-ren ρ ρ′ i64 = refl
  ren-ren ρ ρ′ f32ty = refl
  ren-ren ρ ρ′ (tensor d s) rewrite ren-ren ρ ρ′ d | ren-ren ρ ρ′ s = refl
  ren-ren ρ ρ′ (addi x y) rewrite ren-ren ρ ρ′ x | ren-ren ρ ρ′ y = refl
  ren-ren ρ ρ′ (muli x y) rewrite ren-ren ρ ρ′ x | ren-ren ρ ρ′ y = refl
  ren-ren ρ ρ′ (addt t u) rewrite ren-ren ρ ρ′ t | ren-ren ρ ρ′ u = refl
  ren-ren ρ ρ′ (toi64 t) rewrite ren-ren ρ ρ′ t = refl
  ren-ren ρ ρ′ (packi x y) rewrite ren-ren ρ ρ′ x | ren-ren ρ ρ′ y = refl
  ren-ren ρ ρ′ (word op ts) rewrite renList-ren ρ ρ′ ts = refl
  ren-ren ρ ρ′ (f32 op ts) rewrite renList-ren ρ ρ′ ts = refl
  ren-ren ρ ρ′ ivl = refl
  ren-ren ρ ρ′ i0 = refl
  ren-ren ρ ρ′ i1 = refl
  ren-ren ρ ρ′ (pathP A a b)
    rewrite ren-ren (lift ρ) (lift ρ′) A | ren-ext (lift-∘ ρ ρ′) A
          | ren-ren ρ ρ′ a | ren-ren ρ ρ′ b = refl
  ren-ren ρ ρ′ (plam t)
    rewrite ren-ren (lift ρ) (lift ρ′) t | ren-ext (lift-∘ ρ ρ′) t = refl
  ren-ren ρ ρ′ (papp p r) rewrite ren-ren ρ ρ′ p | ren-ren ρ ρ′ r = refl
  ren-ren ρ ρ′ (coe r s A e)
    rewrite ren-ren ρ ρ′ r | ren-ren ρ ρ′ s
          | ren-ren (lift ρ) (lift ρ′) A | ren-ext (lift-∘ ρ ρ′) A
          | ren-ren ρ ρ′ e = refl
  ren-ren ρ ρ′ (hcom r s A x u0 u1 c)
    rewrite ren-ren ρ ρ′ r | ren-ren ρ ρ′ s
          | ren-ren (lift ρ) (lift ρ′) A | ren-ext (lift-∘ ρ ρ′) A
          | ren-ren ρ ρ′ x
          | ren-ren (lift ρ) (lift ρ′) u0 | ren-ext (lift-∘ ρ ρ′) u0
          | ren-ren (lift ρ) (lift ρ′) u1 | ren-ext (lift-∘ ρ ρ′) u1
          | ren-ren (lift ρ) (lift ρ′) c | ren-ext (lift-∘ ρ ρ′) c = refl
  ren-ren ρ ρ′ (trunc A) rewrite ren-ren ρ ρ′ A = refl
  ren-ren ρ ρ′ (tinc a) rewrite ren-ren ρ ρ′ a = refl
  ren-ren ρ ρ′ (tsquash x y r) rewrite ren-ren ρ ρ′ x | ren-ren ρ ρ′ y | ren-ren ρ ρ′ r = refl
  ren-ren ρ ρ′ (trec A B h f e)
    rewrite ren-ren ρ ρ′ A | ren-ren ρ ρ′ B | ren-ren ρ ρ′ h | ren-ren ρ ρ′ f | ren-ren ρ ρ′ e = refl
  ren-ren ρ ρ′ (quot A R) rewrite ren-ren ρ ρ′ A | ren-ren ρ ρ′ R = refl
  ren-ren ρ ρ′ (qcls a) rewrite ren-ren ρ ρ′ a = refl
  ren-ren ρ ρ′ (qeq a b rel r)
    rewrite ren-ren ρ ρ′ a | ren-ren ρ ρ′ b | ren-ren ρ ρ′ rel | ren-ren ρ ρ′ r = refl
  ren-ren ρ ρ′ (qsquash p q r)
    rewrite ren-ren ρ ρ′ p | ren-ren ρ ρ′ q | ren-ren ρ ρ′ r = refl
  ren-ren ρ ρ′ (qind A R B h f resp e)
    rewrite ren-ren ρ ρ′ A | ren-ren ρ ρ′ R | ren-ren ρ ρ′ B | ren-ren ρ ρ′ h
          | ren-ren ρ ρ′ f | ren-ren ρ ρ′ resp | ren-ren ρ ρ′ e = refl
  ren-ren ρ ρ′ (pdiscr b p) rewrite ren-ren ρ ρ′ b | ren-ren ρ ρ′ p = refl

  renList-ren : ∀ {n m k} (ρ : Fin m → Fin k) (ρ′ : Fin n → Fin m)
    (ts : List (Tm n)) → renList ρ (renList ρ′ ts) ≡ renList (λ x → ρ (ρ′ x)) ts
  renList-ren ρ ρ′ [] = refl
  renList-ren ρ ρ′ (t ∷ ts) rewrite ren-ren ρ ρ′ t | renList-ren ρ ρ′ ts = refl

lifts-lift : ∀ {n m k} (σ : Fin m → Tm k) (ρ : Fin n → Fin m)
  → (λ x → lifts σ (lift ρ x)) ≗ lifts (λ x → σ (ρ x))
lifts-lift σ ρ zero    = refl
lifts-lift σ ρ (suc i) = refl

mutual
  sub-ren : ∀ {n m k} (σ : Fin m → Tm k) (ρ : Fin n → Fin m) (t : Tm n)
    → sub σ (ren ρ t) ≡ sub (λ x → σ (ρ x)) t
  sub-ren σ ρ (var i) = refl
  sub-ren σ ρ typ = refl
  sub-ren σ ρ (pi q A B)
    rewrite sub-ren σ ρ A | sub-ren (lifts σ) (lift ρ) B
          | sub-ext (lifts-lift σ ρ) B = refl
  sub-ren σ ρ (lam q A t)
    rewrite sub-ren σ ρ A | sub-ren (lifts σ) (lift ρ) t
          | sub-ext (lifts-lift σ ρ) t = refl
  sub-ren σ ρ (app f a) rewrite sub-ren σ ρ f | sub-ren σ ρ a = refl
  sub-ren σ ρ nat = refl
  sub-ren σ ρ ze = refl
  sub-ren σ ρ (su t) rewrite sub-ren σ ρ t = refl
  sub-ren σ ρ unit = refl
  sub-ren σ ρ one = refl
  sub-ren σ ρ empty = refl
  sub-ren σ ρ (dty i) = refl
  sub-ren σ ρ (ctor i j) = refl
  sub-ren σ ρ (mData e P ars bs)
    rewrite sub-ren σ ρ e | sub-ren (lifts σ) (lift ρ) P
          | sub-ext (lifts-lift σ ρ) P | subList-ren σ ρ bs = refl
  sub-ren σ ρ (mNat e P z s)
    rewrite sub-ren σ ρ e | sub-ren (lifts σ) (lift ρ) P
          | sub-ext (lifts-lift σ ρ) P | sub-ren σ ρ z
          | sub-ren (lifts σ) (lift ρ) s | sub-ext (lifts-lift σ ρ) s = refl
  sub-ren σ ρ (mEmp e P)
    rewrite sub-ren σ ρ e | sub-ren (lifts σ) (lift ρ) P
          | sub-ext (lifts-lift σ ρ) P = refl
  sub-ren σ ρ (mUnit e P u)
    rewrite sub-ren σ ρ e | sub-ren (lifts σ) (lift ρ) P
          | sub-ext (lifts-lift σ ρ) P | sub-ren σ ρ u = refl
  sub-ren σ ρ (idt A a b)
    rewrite sub-ren σ ρ A | sub-ren σ ρ a | sub-ren σ ρ b = refl
  sub-ren σ ρ rfl = refl
  sub-ren σ ρ (rwt e P t)
    rewrite sub-ren σ ρ e | sub-ren (lifts σ) (lift ρ) P
          | sub-ext (lifts-lift σ ρ) P | sub-ren σ ρ t = refl
  sub-ren σ ρ (def i) = refl
  sub-ren σ ρ (ann e A) rewrite sub-ren σ ρ e | sub-ren σ ρ A = refl
  sub-ren σ ρ (prod A B) rewrite sub-ren σ ρ A | sub-ren σ ρ B = refl
  sub-ren σ ρ (pair a b) rewrite sub-ren σ ρ a | sub-ren σ ρ b = refl
  sub-ren σ ρ (letp e t)
    rewrite sub-ren σ ρ e | sub-ren (lifts (lifts σ)) (lift (lift ρ)) t
          | sub-ext (lifts-lift (lifts σ) (lift ρ)) t | sub-ext (lifts-ext (lifts-lift σ ρ)) t = refl
  sub-ren σ ρ (nu F)
    rewrite sub-ren (lifts σ) (lift ρ) F | sub-ext (lifts-lift σ ρ) F = refl
  sub-ren σ ρ (unf s f) rewrite sub-ren σ ρ s | sub-ren σ ρ f = refl
  sub-ren σ ρ (ucons s) rewrite sub-ren σ ρ s = refl
  sub-ren σ ρ i64 = refl
  sub-ren σ ρ f32ty = refl
  sub-ren σ ρ (tensor d s) rewrite sub-ren σ ρ d | sub-ren σ ρ s = refl
  sub-ren σ ρ (addi x y) rewrite sub-ren σ ρ x | sub-ren σ ρ y = refl
  sub-ren σ ρ (muli x y) rewrite sub-ren σ ρ x | sub-ren σ ρ y = refl
  sub-ren σ ρ (addt t u) rewrite sub-ren σ ρ t | sub-ren σ ρ u = refl
  sub-ren σ ρ (toi64 t) rewrite sub-ren σ ρ t = refl
  sub-ren σ ρ (packi x y) rewrite sub-ren σ ρ x | sub-ren σ ρ y = refl
  sub-ren σ ρ (word op ts) rewrite subList-ren σ ρ ts = refl
  sub-ren σ ρ (f32 op ts) rewrite subList-ren σ ρ ts = refl
  sub-ren σ ρ ivl = refl
  sub-ren σ ρ i0 = refl
  sub-ren σ ρ i1 = refl
  sub-ren σ ρ (pathP A a b)
    rewrite sub-ren (lifts σ) (lift ρ) A | sub-ext (lifts-lift σ ρ) A
          | sub-ren σ ρ a | sub-ren σ ρ b = refl
  sub-ren σ ρ (plam t)
    rewrite sub-ren (lifts σ) (lift ρ) t | sub-ext (lifts-lift σ ρ) t = refl
  sub-ren σ ρ (papp p r) rewrite sub-ren σ ρ p | sub-ren σ ρ r = refl
  sub-ren σ ρ (coe r s A e)
    rewrite sub-ren σ ρ r | sub-ren σ ρ s
          | sub-ren (lifts σ) (lift ρ) A | sub-ext (lifts-lift σ ρ) A
          | sub-ren σ ρ e = refl
  sub-ren σ ρ (hcom r s A x u0 u1 c)
    rewrite sub-ren σ ρ r | sub-ren σ ρ s
          | sub-ren (lifts σ) (lift ρ) A | sub-ext (lifts-lift σ ρ) A
          | sub-ren σ ρ x
          | sub-ren (lifts σ) (lift ρ) u0 | sub-ext (lifts-lift σ ρ) u0
          | sub-ren (lifts σ) (lift ρ) u1 | sub-ext (lifts-lift σ ρ) u1
          | sub-ren (lifts σ) (lift ρ) c | sub-ext (lifts-lift σ ρ) c = refl
  sub-ren σ ρ (trunc A) rewrite sub-ren σ ρ A = refl
  sub-ren σ ρ (tinc a) rewrite sub-ren σ ρ a = refl
  sub-ren σ ρ (tsquash x y r) rewrite sub-ren σ ρ x | sub-ren σ ρ y | sub-ren σ ρ r = refl
  sub-ren σ ρ (trec A B h f e)
    rewrite sub-ren σ ρ A | sub-ren σ ρ B | sub-ren σ ρ h | sub-ren σ ρ f | sub-ren σ ρ e = refl
  sub-ren σ ρ (quot A R) rewrite sub-ren σ ρ A | sub-ren σ ρ R = refl
  sub-ren σ ρ (qcls a) rewrite sub-ren σ ρ a = refl
  sub-ren σ ρ (qeq a b rel r)
    rewrite sub-ren σ ρ a | sub-ren σ ρ b | sub-ren σ ρ rel | sub-ren σ ρ r = refl
  sub-ren σ ρ (qsquash p q r)
    rewrite sub-ren σ ρ p | sub-ren σ ρ q | sub-ren σ ρ r = refl
  sub-ren σ ρ (qind A R B h f resp e)
    rewrite sub-ren σ ρ A | sub-ren σ ρ R | sub-ren σ ρ B | sub-ren σ ρ h
          | sub-ren σ ρ f | sub-ren σ ρ resp | sub-ren σ ρ e = refl
  sub-ren σ ρ (pdiscr b p) rewrite sub-ren σ ρ b | sub-ren σ ρ p = refl

  subList-ren : ∀ {n m k} (σ : Fin m → Tm k) (ρ : Fin n → Fin m)
    (ts : List (Tm n)) → subList σ (renList ρ ts) ≡ subList (λ x → σ (ρ x)) ts
  subList-ren σ ρ [] = refl
  subList-ren σ ρ (t ∷ ts) rewrite sub-ren σ ρ t | subList-ren σ ρ ts = refl

lift-lifts : ∀ {n m k} (ρ : Fin m → Fin k) (σ : Fin n → Tm m)
  → (λ x → ren (lift ρ) (lifts σ x)) ≗ lifts (λ x → ren ρ (σ x))
lift-lifts ρ σ zero    = refl
lift-lifts ρ σ (suc i) =
  trans (ren-ren (lift ρ) suc (σ i)) (sym (ren-ren suc ρ (σ i)))

mutual
  ren-sub : ∀ {n m k} (ρ : Fin m → Fin k) (σ : Fin n → Tm m) (t : Tm n)
    → ren ρ (sub σ t) ≡ sub (λ x → ren ρ (σ x)) t
  ren-sub ρ σ (var i) = refl
  ren-sub ρ σ typ = refl
  ren-sub ρ σ (pi q A B)
    rewrite ren-sub ρ σ A | ren-sub (lift ρ) (lifts σ) B
          | sub-ext (lift-lifts ρ σ) B = refl
  ren-sub ρ σ (lam q A t)
    rewrite ren-sub ρ σ A | ren-sub (lift ρ) (lifts σ) t
          | sub-ext (lift-lifts ρ σ) t = refl
  ren-sub ρ σ (app f a) rewrite ren-sub ρ σ f | ren-sub ρ σ a = refl
  ren-sub ρ σ nat = refl
  ren-sub ρ σ ze = refl
  ren-sub ρ σ (su t) rewrite ren-sub ρ σ t = refl
  ren-sub ρ σ unit = refl
  ren-sub ρ σ one = refl
  ren-sub ρ σ empty = refl
  ren-sub ρ σ (dty i) = refl
  ren-sub ρ σ (ctor i j) = refl
  ren-sub ρ σ (mData e P ars bs)
    rewrite ren-sub ρ σ e | ren-sub (lift ρ) (lifts σ) P
          | sub-ext (lift-lifts ρ σ) P | renList-sub ρ σ bs = refl
  ren-sub ρ σ (mNat e P z s)
    rewrite ren-sub ρ σ e | ren-sub (lift ρ) (lifts σ) P
          | sub-ext (lift-lifts ρ σ) P | ren-sub ρ σ z
          | ren-sub (lift ρ) (lifts σ) s | sub-ext (lift-lifts ρ σ) s = refl
  ren-sub ρ σ (mEmp e P)
    rewrite ren-sub ρ σ e | ren-sub (lift ρ) (lifts σ) P
          | sub-ext (lift-lifts ρ σ) P = refl
  ren-sub ρ σ (mUnit e P u)
    rewrite ren-sub ρ σ e | ren-sub (lift ρ) (lifts σ) P
          | sub-ext (lift-lifts ρ σ) P | ren-sub ρ σ u = refl
  ren-sub ρ σ (idt A a b)
    rewrite ren-sub ρ σ A | ren-sub ρ σ a | ren-sub ρ σ b = refl
  ren-sub ρ σ rfl = refl
  ren-sub ρ σ (rwt e P t)
    rewrite ren-sub ρ σ e | ren-sub (lift ρ) (lifts σ) P
          | sub-ext (lift-lifts ρ σ) P | ren-sub ρ σ t = refl
  ren-sub ρ σ (def i) = refl
  ren-sub ρ σ (ann e A) rewrite ren-sub ρ σ e | ren-sub ρ σ A = refl
  ren-sub ρ σ (prod A B) rewrite ren-sub ρ σ A | ren-sub ρ σ B = refl
  ren-sub ρ σ (pair a b) rewrite ren-sub ρ σ a | ren-sub ρ σ b = refl
  ren-sub ρ σ (letp e t)
    rewrite ren-sub ρ σ e | ren-sub (lift (lift ρ)) (lifts (lifts σ)) t
          | sub-ext (lift-lifts (lift ρ) (lifts σ)) t | sub-ext (lifts-ext (lift-lifts ρ σ)) t = refl
  ren-sub ρ σ (nu F)
    rewrite ren-sub (lift ρ) (lifts σ) F | sub-ext (lift-lifts ρ σ) F = refl
  ren-sub ρ σ (unf s f) rewrite ren-sub ρ σ s | ren-sub ρ σ f = refl
  ren-sub ρ σ (ucons s) rewrite ren-sub ρ σ s = refl
  ren-sub ρ σ i64 = refl
  ren-sub ρ σ f32ty = refl
  ren-sub ρ σ (tensor d s) rewrite ren-sub ρ σ d | ren-sub ρ σ s = refl
  ren-sub ρ σ (addi x y) rewrite ren-sub ρ σ x | ren-sub ρ σ y = refl
  ren-sub ρ σ (muli x y) rewrite ren-sub ρ σ x | ren-sub ρ σ y = refl
  ren-sub ρ σ (addt t u) rewrite ren-sub ρ σ t | ren-sub ρ σ u = refl
  ren-sub ρ σ (toi64 t) rewrite ren-sub ρ σ t = refl
  ren-sub ρ σ (packi x y) rewrite ren-sub ρ σ x | ren-sub ρ σ y = refl
  ren-sub ρ σ (word op ts) rewrite renList-sub ρ σ ts = refl
  ren-sub ρ σ (f32 op ts) rewrite renList-sub ρ σ ts = refl
  ren-sub ρ σ ivl = refl
  ren-sub ρ σ i0 = refl
  ren-sub ρ σ i1 = refl
  ren-sub ρ σ (pathP A a b)
    rewrite ren-sub (lift ρ) (lifts σ) A | sub-ext (lift-lifts ρ σ) A
          | ren-sub ρ σ a | ren-sub ρ σ b = refl
  ren-sub ρ σ (plam t)
    rewrite ren-sub (lift ρ) (lifts σ) t | sub-ext (lift-lifts ρ σ) t = refl
  ren-sub ρ σ (papp p r) rewrite ren-sub ρ σ p | ren-sub ρ σ r = refl
  ren-sub ρ σ (coe r s A e)
    rewrite ren-sub ρ σ r | ren-sub ρ σ s
          | ren-sub (lift ρ) (lifts σ) A | sub-ext (lift-lifts ρ σ) A
          | ren-sub ρ σ e = refl
  ren-sub ρ σ (hcom r s A x u0 u1 c)
    rewrite ren-sub ρ σ r | ren-sub ρ σ s
          | ren-sub (lift ρ) (lifts σ) A | sub-ext (lift-lifts ρ σ) A
          | ren-sub ρ σ x
          | ren-sub (lift ρ) (lifts σ) u0 | sub-ext (lift-lifts ρ σ) u0
          | ren-sub (lift ρ) (lifts σ) u1 | sub-ext (lift-lifts ρ σ) u1
          | ren-sub (lift ρ) (lifts σ) c | sub-ext (lift-lifts ρ σ) c = refl
  ren-sub ρ σ (trunc A) rewrite ren-sub ρ σ A = refl
  ren-sub ρ σ (tinc a) rewrite ren-sub ρ σ a = refl
  ren-sub ρ σ (tsquash x y r) rewrite ren-sub ρ σ x | ren-sub ρ σ y | ren-sub ρ σ r = refl
  ren-sub ρ σ (trec A B h f e)
    rewrite ren-sub ρ σ A | ren-sub ρ σ B | ren-sub ρ σ h | ren-sub ρ σ f | ren-sub ρ σ e = refl
  ren-sub ρ σ (quot A R) rewrite ren-sub ρ σ A | ren-sub ρ σ R = refl
  ren-sub ρ σ (qcls a) rewrite ren-sub ρ σ a = refl
  ren-sub ρ σ (qeq a b rel r)
    rewrite ren-sub ρ σ a | ren-sub ρ σ b | ren-sub ρ σ rel | ren-sub ρ σ r = refl
  ren-sub ρ σ (qsquash p q r)
    rewrite ren-sub ρ σ p | ren-sub ρ σ q | ren-sub ρ σ r = refl
  ren-sub ρ σ (qind A R B h f resp e)
    rewrite ren-sub ρ σ A | ren-sub ρ σ R | ren-sub ρ σ B | ren-sub ρ σ h
          | ren-sub ρ σ f | ren-sub ρ σ resp | ren-sub ρ σ e = refl
  ren-sub ρ σ (pdiscr b p) rewrite ren-sub ρ σ b | ren-sub ρ σ p = refl

  renList-sub : ∀ {n m k} (ρ : Fin m → Fin k) (σ : Fin n → Tm m)
    (ts : List (Tm n)) → renList ρ (subList σ ts) ≡ subList (λ x → ren ρ (σ x)) ts
  renList-sub ρ σ [] = refl
  renList-sub ρ σ (t ∷ ts) rewrite ren-sub ρ σ t | renList-sub ρ σ ts = refl

lifts-lifts : ∀ {n m k} (σ : Fin m → Tm k) (τ : Fin n → Tm m)
  → (λ x → sub (lifts σ) (lifts τ x)) ≗ lifts (λ x → sub σ (τ x))
lifts-lifts σ τ zero    = refl
lifts-lifts σ τ (suc i) =
  trans (sub-ren (lifts σ) suc (τ i)) (sym (ren-sub suc σ (τ i)))

mutual
  sub-sub : ∀ {n m k} (σ : Fin m → Tm k) (τ : Fin n → Tm m) (t : Tm n)
    → sub σ (sub τ t) ≡ sub (λ x → sub σ (τ x)) t
  sub-sub σ τ (var i) = refl
  sub-sub σ τ typ = refl
  sub-sub σ τ (pi q A B)
    rewrite sub-sub σ τ A | sub-sub (lifts σ) (lifts τ) B
          | sub-ext (lifts-lifts σ τ) B = refl
  sub-sub σ τ (lam q A t)
    rewrite sub-sub σ τ A | sub-sub (lifts σ) (lifts τ) t
          | sub-ext (lifts-lifts σ τ) t = refl
  sub-sub σ τ (app f a) rewrite sub-sub σ τ f | sub-sub σ τ a = refl
  sub-sub σ τ nat = refl
  sub-sub σ τ ze = refl
  sub-sub σ τ (su t) rewrite sub-sub σ τ t = refl
  sub-sub σ τ unit = refl
  sub-sub σ τ one = refl
  sub-sub σ τ empty = refl
  sub-sub σ τ (dty i) = refl
  sub-sub σ τ (ctor i j) = refl
  sub-sub σ τ (mData e P ars bs)
    rewrite sub-sub σ τ e | sub-sub (lifts σ) (lifts τ) P
          | sub-ext (lifts-lifts σ τ) P | subList-sub σ τ bs = refl
  sub-sub σ τ (mNat e P z s)
    rewrite sub-sub σ τ e | sub-sub (lifts σ) (lifts τ) P
          | sub-ext (lifts-lifts σ τ) P | sub-sub σ τ z
          | sub-sub (lifts σ) (lifts τ) s | sub-ext (lifts-lifts σ τ) s = refl
  sub-sub σ τ (mEmp e P)
    rewrite sub-sub σ τ e | sub-sub (lifts σ) (lifts τ) P
          | sub-ext (lifts-lifts σ τ) P = refl
  sub-sub σ τ (mUnit e P u)
    rewrite sub-sub σ τ e | sub-sub (lifts σ) (lifts τ) P
          | sub-ext (lifts-lifts σ τ) P | sub-sub σ τ u = refl
  sub-sub σ τ (idt A a b)
    rewrite sub-sub σ τ A | sub-sub σ τ a | sub-sub σ τ b = refl
  sub-sub σ τ rfl = refl
  sub-sub σ τ (rwt e P t)
    rewrite sub-sub σ τ e | sub-sub (lifts σ) (lifts τ) P
          | sub-ext (lifts-lifts σ τ) P | sub-sub σ τ t = refl
  sub-sub σ τ (def i) = refl
  sub-sub σ τ (ann e A) rewrite sub-sub σ τ e | sub-sub σ τ A = refl
  sub-sub σ τ (prod A B) rewrite sub-sub σ τ A | sub-sub σ τ B = refl
  sub-sub σ τ (pair a b) rewrite sub-sub σ τ a | sub-sub σ τ b = refl
  sub-sub σ τ (letp e t)
    rewrite sub-sub σ τ e | sub-sub (lifts (lifts σ)) (lifts (lifts τ)) t
          | sub-ext (lifts-lifts (lifts σ) (lifts τ)) t | sub-ext (lifts-ext (lifts-lifts σ τ)) t = refl
  sub-sub σ τ (nu F)
    rewrite sub-sub (lifts σ) (lifts τ) F | sub-ext (lifts-lifts σ τ) F = refl
  sub-sub σ τ (unf s f) rewrite sub-sub σ τ s | sub-sub σ τ f = refl
  sub-sub σ τ (ucons s) rewrite sub-sub σ τ s = refl
  sub-sub σ τ i64 = refl
  sub-sub σ τ f32ty = refl
  sub-sub σ τ (tensor d s) rewrite sub-sub σ τ d | sub-sub σ τ s = refl
  sub-sub σ τ (addi x y) rewrite sub-sub σ τ x | sub-sub σ τ y = refl
  sub-sub σ τ (muli x y) rewrite sub-sub σ τ x | sub-sub σ τ y = refl
  sub-sub σ τ (addt t u) rewrite sub-sub σ τ t | sub-sub σ τ u = refl
  sub-sub σ τ (toi64 t) rewrite sub-sub σ τ t = refl
  sub-sub σ τ (packi x y) rewrite sub-sub σ τ x | sub-sub σ τ y = refl
  sub-sub σ τ (word op ts) rewrite subList-sub σ τ ts = refl
  sub-sub σ τ (f32 op ts) rewrite subList-sub σ τ ts = refl
  sub-sub σ τ ivl = refl
  sub-sub σ τ i0 = refl
  sub-sub σ τ i1 = refl
  sub-sub σ τ (pathP A a b)
    rewrite sub-sub (lifts σ) (lifts τ) A | sub-ext (lifts-lifts σ τ) A
          | sub-sub σ τ a | sub-sub σ τ b = refl
  sub-sub σ τ (plam t)
    rewrite sub-sub (lifts σ) (lifts τ) t | sub-ext (lifts-lifts σ τ) t = refl
  sub-sub σ τ (papp p r) rewrite sub-sub σ τ p | sub-sub σ τ r = refl
  sub-sub σ τ (coe r s A e)
    rewrite sub-sub σ τ r | sub-sub σ τ s
          | sub-sub (lifts σ) (lifts τ) A | sub-ext (lifts-lifts σ τ) A
          | sub-sub σ τ e = refl
  sub-sub σ τ (hcom r s A x u0 u1 c)
    rewrite sub-sub σ τ r | sub-sub σ τ s
          | sub-sub (lifts σ) (lifts τ) A | sub-ext (lifts-lifts σ τ) A
          | sub-sub σ τ x
          | sub-sub (lifts σ) (lifts τ) u0 | sub-ext (lifts-lifts σ τ) u0
          | sub-sub (lifts σ) (lifts τ) u1 | sub-ext (lifts-lifts σ τ) u1
          | sub-sub (lifts σ) (lifts τ) c | sub-ext (lifts-lifts σ τ) c = refl
  sub-sub σ τ (trunc A) rewrite sub-sub σ τ A = refl
  sub-sub σ τ (tinc a) rewrite sub-sub σ τ a = refl
  sub-sub σ τ (tsquash x y r) rewrite sub-sub σ τ x | sub-sub σ τ y | sub-sub σ τ r = refl
  sub-sub σ τ (trec A B h f e)
    rewrite sub-sub σ τ A | sub-sub σ τ B | sub-sub σ τ h | sub-sub σ τ f | sub-sub σ τ e = refl
  sub-sub σ τ (quot A R) rewrite sub-sub σ τ A | sub-sub σ τ R = refl
  sub-sub σ τ (qcls a) rewrite sub-sub σ τ a = refl
  sub-sub σ τ (qeq a b rel r)
    rewrite sub-sub σ τ a | sub-sub σ τ b | sub-sub σ τ rel | sub-sub σ τ r = refl
  sub-sub σ τ (qsquash p q r)
    rewrite sub-sub σ τ p | sub-sub σ τ q | sub-sub σ τ r = refl
  sub-sub σ τ (qind A R B h f resp e)
    rewrite sub-sub σ τ A | sub-sub σ τ R | sub-sub σ τ B | sub-sub σ τ h
          | sub-sub σ τ f | sub-sub σ τ resp | sub-sub σ τ e = refl
  sub-sub σ τ (pdiscr b p) rewrite sub-sub σ τ b | sub-sub σ τ p = refl

  subList-sub : ∀ {n m k} (σ : Fin m → Tm k) (τ : Fin n → Tm m)
    (ts : List (Tm n)) → subList σ (subList τ ts) ≡ subList (λ x → sub σ (τ x)) ts
  subList-sub σ τ [] = refl
  subList-sub σ τ (t ∷ ts) rewrite sub-sub σ τ t | subList-sub σ τ ts = refl

------------------------------------------------------------------------
-- Renaming is substitution by variables; substitution by variables is
-- the identity.
------------------------------------------------------------------------

lift-var : ∀ {n m} (ρ : Fin n → Fin m)
  → (λ x → var (lift ρ x)) ≗ lifts (λ x → var (ρ x))
lift-var ρ zero    = refl
lift-var ρ (suc i) = refl

mutual
  ren-is-sub : ∀ {n m} (ρ : Fin n → Fin m) (t : Tm n)
    → ren ρ t ≡ sub (λ x → var (ρ x)) t
  ren-is-sub ρ (var i) = refl
  ren-is-sub ρ typ = refl
  ren-is-sub ρ (pi q A B)
    rewrite ren-is-sub ρ A | ren-is-sub (lift ρ) B | sub-ext (lift-var ρ) B = refl
  ren-is-sub ρ (lam q A t)
    rewrite ren-is-sub ρ A | ren-is-sub (lift ρ) t | sub-ext (lift-var ρ) t = refl
  ren-is-sub ρ (app f a) rewrite ren-is-sub ρ f | ren-is-sub ρ a = refl
  ren-is-sub ρ nat = refl
  ren-is-sub ρ ze = refl
  ren-is-sub ρ (su t) rewrite ren-is-sub ρ t = refl
  ren-is-sub ρ unit = refl
  ren-is-sub ρ one = refl
  ren-is-sub ρ empty = refl
  ren-is-sub ρ (dty i) = refl
  ren-is-sub ρ (ctor i j) = refl
  ren-is-sub ρ (mData e P ars bs)
    rewrite ren-is-sub ρ e | ren-is-sub (lift ρ) P | sub-ext (lift-var ρ) P
          | renList-is-sub ρ bs = refl
  ren-is-sub ρ (mNat e P z s)
    rewrite ren-is-sub ρ e | ren-is-sub (lift ρ) P | sub-ext (lift-var ρ) P
          | ren-is-sub ρ z | ren-is-sub (lift ρ) s | sub-ext (lift-var ρ) s = refl
  ren-is-sub ρ (mEmp e P)
    rewrite ren-is-sub ρ e | ren-is-sub (lift ρ) P | sub-ext (lift-var ρ) P = refl
  ren-is-sub ρ (mUnit e P u)
    rewrite ren-is-sub ρ e | ren-is-sub (lift ρ) P | sub-ext (lift-var ρ) P
          | ren-is-sub ρ u = refl
  ren-is-sub ρ (idt A a b)
    rewrite ren-is-sub ρ A | ren-is-sub ρ a | ren-is-sub ρ b = refl
  ren-is-sub ρ rfl = refl
  ren-is-sub ρ (rwt e P t)
    rewrite ren-is-sub ρ e | ren-is-sub (lift ρ) P | sub-ext (lift-var ρ) P
          | ren-is-sub ρ t = refl
  ren-is-sub ρ (def i) = refl
  ren-is-sub ρ (ann e A) rewrite ren-is-sub ρ e | ren-is-sub ρ A = refl
  ren-is-sub ρ (prod A B) rewrite ren-is-sub ρ A | ren-is-sub ρ B = refl
  ren-is-sub ρ (pair a b) rewrite ren-is-sub ρ a | ren-is-sub ρ b = refl
  ren-is-sub ρ (letp e t)
    rewrite ren-is-sub ρ e | ren-is-sub (lift (lift ρ)) t
          | sub-ext (lift-var (lift ρ)) t | sub-ext (lifts-ext (lift-var ρ)) t = refl
  ren-is-sub ρ (nu F)
    rewrite ren-is-sub (lift ρ) F | sub-ext (lift-var ρ) F = refl
  ren-is-sub ρ (unf s f) rewrite ren-is-sub ρ s | ren-is-sub ρ f = refl
  ren-is-sub ρ (ucons s) rewrite ren-is-sub ρ s = refl
  ren-is-sub ρ i64 = refl
  ren-is-sub ρ f32ty = refl
  ren-is-sub ρ (tensor d s) rewrite ren-is-sub ρ d | ren-is-sub ρ s = refl
  ren-is-sub ρ (addi x y) rewrite ren-is-sub ρ x | ren-is-sub ρ y = refl
  ren-is-sub ρ (muli x y) rewrite ren-is-sub ρ x | ren-is-sub ρ y = refl
  ren-is-sub ρ (addt t u) rewrite ren-is-sub ρ t | ren-is-sub ρ u = refl
  ren-is-sub ρ (toi64 t) rewrite ren-is-sub ρ t = refl
  ren-is-sub ρ (packi x y) rewrite ren-is-sub ρ x | ren-is-sub ρ y = refl
  ren-is-sub ρ (word op ts) rewrite renList-is-sub ρ ts = refl
  ren-is-sub ρ (f32 op ts) rewrite renList-is-sub ρ ts = refl
  ren-is-sub ρ ivl = refl
  ren-is-sub ρ i0 = refl
  ren-is-sub ρ i1 = refl
  ren-is-sub ρ (pathP A a b)
    rewrite ren-is-sub (lift ρ) A | sub-ext (lift-var ρ) A
          | ren-is-sub ρ a | ren-is-sub ρ b = refl
  ren-is-sub ρ (plam t)
    rewrite ren-is-sub (lift ρ) t | sub-ext (lift-var ρ) t = refl
  ren-is-sub ρ (papp p r) rewrite ren-is-sub ρ p | ren-is-sub ρ r = refl
  ren-is-sub ρ (coe r s A e)
    rewrite ren-is-sub ρ r | ren-is-sub ρ s
          | ren-is-sub (lift ρ) A | sub-ext (lift-var ρ) A
          | ren-is-sub ρ e = refl
  ren-is-sub ρ (hcom r s A x u0 u1 c)
    rewrite ren-is-sub ρ r | ren-is-sub ρ s
          | ren-is-sub (lift ρ) A | sub-ext (lift-var ρ) A
          | ren-is-sub ρ x
          | ren-is-sub (lift ρ) u0 | sub-ext (lift-var ρ) u0
          | ren-is-sub (lift ρ) u1 | sub-ext (lift-var ρ) u1
          | ren-is-sub (lift ρ) c | sub-ext (lift-var ρ) c = refl
  ren-is-sub ρ (trunc A) rewrite ren-is-sub ρ A = refl
  ren-is-sub ρ (tinc a) rewrite ren-is-sub ρ a = refl
  ren-is-sub ρ (tsquash x y r) rewrite ren-is-sub ρ x | ren-is-sub ρ y | ren-is-sub ρ r = refl
  ren-is-sub ρ (trec A B h f e)
    rewrite ren-is-sub ρ A | ren-is-sub ρ B | ren-is-sub ρ h | ren-is-sub ρ f | ren-is-sub ρ e = refl
  ren-is-sub ρ (quot A R) rewrite ren-is-sub ρ A | ren-is-sub ρ R = refl
  ren-is-sub ρ (qcls a) rewrite ren-is-sub ρ a = refl
  ren-is-sub ρ (qeq a b rel r)
    rewrite ren-is-sub ρ a | ren-is-sub ρ b | ren-is-sub ρ rel | ren-is-sub ρ r = refl
  ren-is-sub ρ (qsquash p q r)
    rewrite ren-is-sub ρ p | ren-is-sub ρ q | ren-is-sub ρ r = refl
  ren-is-sub ρ (qind A R B h f resp e)
    rewrite ren-is-sub ρ A | ren-is-sub ρ R | ren-is-sub ρ B | ren-is-sub ρ h
          | ren-is-sub ρ f | ren-is-sub ρ resp | ren-is-sub ρ e = refl
  ren-is-sub ρ (pdiscr b p) rewrite ren-is-sub ρ b | ren-is-sub ρ p = refl

  renList-is-sub : ∀ {n m} (ρ : Fin n → Fin m) (ts : List (Tm n))
    → renList ρ ts ≡ subList (λ x → var (ρ x)) ts
  renList-is-sub ρ [] = refl
  renList-is-sub ρ (t ∷ ts) rewrite ren-is-sub ρ t | renList-is-sub ρ ts = refl

sub-var : ∀ {n} (t : Tm n) → sub var t ≡ t
sub-var t = trans (sym (ren-is-sub (λ x → x) t)) (ren-id t)

------------------------------------------------------------------------
-- Corollaries used by the metatheory.
------------------------------------------------------------------------

-- wk then instantiate is the identity.
inst-wk : ∀ {n} (t : Tm n) (a : Tm n) → inst (wk t) a ≡ t
inst-wk t a = trans (sub-ren (instσ a) suc t) (sub-var t)

-- Substitution commutes with instantiation.
sub-inst : ∀ {n m} (σ : Fin n → Tm m) (t : Tm (suc n)) (a : Tm n)
  → sub σ (inst t a) ≡ inst (sub (lifts σ) t) (sub σ a)
sub-inst σ t a =
  trans (sub-sub σ (instσ a) t)
    (trans (sub-ext h t) (sym (sub-sub (instσ (sub σ a)) (lifts σ) t)))
  where
    h : (λ x → sub σ (instσ a x)) ≗ (λ x → sub (instσ (sub σ a)) (lifts σ x))
    h zero    = refl
    h (suc i) = sym (inst-wk (σ i) (sub σ a))

-- Renaming commutes with instantiation.
ren-inst : ∀ {n m} (ρ : Fin n → Fin m) (t : Tm (suc n)) (a : Tm n)
  → ren ρ (inst t a) ≡ inst (ren (lift ρ) t) (ren ρ a)
ren-inst ρ t a =
  trans (ren-sub ρ (instσ a) t)
    (trans (sub-ext h t) (sym (sub-ren (instσ (ren ρ a)) (lift ρ) t)))
  where
    h : (λ x → ren ρ (instσ a x)) ≗ (λ x → instσ (ren ρ a) (lift ρ x))
    h zero    = refl
    h (suc i) = refl

-- Weakening commutes with substitution and renaming under a binder.
sub-wk : ∀ {n m} (σ : Fin n → Tm m) (A : Tm n)
  → sub (lifts σ) (wk A) ≡ wk (sub σ A)
sub-wk σ A = trans (sub-ren (lifts σ) suc A) (sym (ren-sub suc σ A))

ren-wk : ∀ {n m} (ρ : Fin n → Fin m) (A : Tm n)
  → ren (lift ρ) (wk A) ≡ wk (ren ρ A)
ren-wk ρ A = trans (ren-ren (lift ρ) suc A) (sym (ren-ren suc ρ A))

-- Closed terms are fixed by renaming and substitution.
closed-ren : ∀ {n m} (ρ : Fin n → Fin m) (t : Tm 0) → ren ρ (closed t) ≡ closed t
closed-ren ρ t = trans (ren-ren ρ fromZero t) (ren-ext (λ ()) t)

closed-sub : ∀ {n m} (σ : Fin n → Tm m) (t : Tm 0) → sub σ (closed t) ≡ closed t
closed-sub σ t =
  trans (sub-ren σ fromZero t)
    (trans (sub-ext (λ ()) t) (sym (ren-is-sub fromZero t)))

inst-closed : ∀ {n} (t : Tm 0) (a : Tm n) → inst (closed t) a ≡ closed t
inst-closed t a = closed-sub (instσ a) t

wk-closed : ∀ {n} (t : Tm 0) → wk {n} (closed t) ≡ closed t
wk-closed t = closed-ren suc t

-- The successor motive.
inst-motSuc : ∀ {n} (P : Tm (suc n)) (u : Tm n) → inst (motSuc P) u ≡ inst P (su u)
inst-motSuc P u = trans (sub-sub (instσ u) motSucσ P) (sub-ext h P)
  where
    h : (λ x → sub (instσ u) (motSucσ x)) ≗ instσ (su u)
    h zero    = refl
    h (suc i) = refl

sub-motSuc : ∀ {n m} (σ : Fin n → Tm m) (P : Tm (suc n))
  → sub (lifts σ) (motSuc P) ≡ motSuc (sub (lifts σ) P)
sub-motSuc σ P =
  trans (sub-sub (lifts σ) motSucσ P)
    (trans (sub-ext h P) (sym (sub-sub motSucσ (lifts σ) P)))
  where
    h : (λ x → sub (lifts σ) (motSucσ x)) ≗ (λ x → sub motSucσ (lifts σ x))
    h zero    = refl
    h (suc i) = sym (trans (sub-ren motSucσ suc (σ i)) (sym (ren-is-sub suc (σ i))))

ren-motSuc : ∀ {n m} (ρ : Fin n → Fin m) (P : Tm (suc n))
  → ren (lift ρ) (motSuc P) ≡ motSuc (ren (lift ρ) P)
ren-motSuc ρ P =
  trans (ren-sub (lift ρ) motSucσ P)
    (trans (sub-ext h P) (sym (sub-ren motSucσ (lift ρ) P)))
  where
    h : (λ x → ren (lift ρ) (motSucσ x)) ≗ (λ x → motSucσ (lift ρ x))
    h zero    = refl
    h (suc i) = refl

-- Two binders at once (the tensor eliminator).
inst₂-wk₂ : ∀ {n} (C : Tm n) (a b : Tm n) → inst₂ (wk (wk C)) a b ≡ C
inst₂-wk₂ C a b rewrite inst-wk (wk C) (wk b) = inst-wk C a

sub-inst₂ : ∀ {n m} (σ : Fin n → Tm m) (t : Tm (suc (suc n))) (a b : Tm n)
  → sub σ (inst₂ t a b) ≡ inst₂ (sub (lifts (lifts σ)) t) (sub σ a) (sub σ b)
sub-inst₂ σ t a b
  rewrite sub-inst σ (inst t (wk b)) a | sub-inst (lifts σ) t (wk b) | sub-wk σ b = refl

ren-inst₂ : ∀ {n m} (ρ : Fin n → Fin m) (t : Tm (suc (suc n))) (a b : Tm n)
  → ren ρ (inst₂ t a b) ≡ inst₂ (ren (lift (lift ρ)) t) (ren ρ a) (ren ρ b)
ren-inst₂ ρ t a b
  rewrite ren-inst ρ (inst t (wk b)) a | ren-inst (lift ρ) t (wk b) | ren-wk ρ b = refl

------------------------------------------------------------------------
-- Partial renaming is sound: when renM ρ? t succeeds with u, and ρ is a
-- left inverse of ρ? where it is defined, ren ρ u is t again.
------------------------------------------------------------------------

Inv : ∀ {n m} → (Fin n → Result (Fin m)) → (Fin m → Fin n) → Set
Inv ρ? ρ = ∀ i j → ρ? i ≡ ok j → ρ j ≡ i

liftM-inv : ∀ {n m} (ρ? : Fin n → Result (Fin m)) (ρ : Fin m → Fin n)
  → Inv ρ? ρ → Inv (liftM ρ?) (lift ρ)
liftM-inv ρ? ρ h zero zero eq = refl
liftM-inv ρ? ρ h (suc i) j eq with ρ? i in e
liftM-inv ρ? ρ h (suc i) .(suc j′) refl | ok j′ = cong suc (h i j′ e)

mutual
  renM-sound : ∀ {n m} (ρ? : Fin n → Result (Fin m)) (ρ : Fin m → Fin n) → Inv ρ? ρ
    → (t : Tm n) {u : Tm m} → renM ρ? t ≡ ok u → ren ρ u ≡ t
  renM-sound ρ? ρ h (var i) eq with ρ? i in e
  renM-sound ρ? ρ h (var i) refl | ok j = cong var (h i j e)
  renM-sound ρ? ρ h typ refl = refl
  renM-sound ρ? ρ h (pi q A B) eq with renM ρ? A in eA | renM (liftM ρ?) B in eB
  renM-sound ρ? ρ h (pi q A B) refl | ok A′ | ok B′ = cong₂ (pi q) (renM-sound ρ? ρ h A eA) (renM-sound (liftM ρ?) (lift ρ) (liftM-inv ρ? ρ h) B eB)
  renM-sound ρ? ρ h (lam q A t) eq with renM ρ? A in eA | renM (liftM ρ?) t in et
  renM-sound ρ? ρ h (lam q A t) refl | ok A′ | ok t′ = cong₂ (lam q) (renM-sound ρ? ρ h A eA) (renM-sound (liftM ρ?) (lift ρ) (liftM-inv ρ? ρ h) t et)
  renM-sound ρ? ρ h (app f a) eq with renM ρ? f in ef | renM ρ? a in ea
  renM-sound ρ? ρ h (app f a) refl | ok f′ | ok a′ = cong₂ app (renM-sound ρ? ρ h f ef) (renM-sound ρ? ρ h a ea)
  renM-sound ρ? ρ h nat refl = refl
  renM-sound ρ? ρ h ze refl = refl
  renM-sound ρ? ρ h (su t) eq with renM ρ? t in et
  renM-sound ρ? ρ h (su t) refl | ok t′ = cong su (renM-sound ρ? ρ h t et)
  renM-sound ρ? ρ h unit refl = refl
  renM-sound ρ? ρ h one refl = refl
  renM-sound ρ? ρ h empty refl = refl
  renM-sound ρ? ρ h (dty i) refl = refl
  renM-sound ρ? ρ h (ctor i j) refl = refl
  renM-sound ρ? ρ h (mData e P ars bs) eq with renM ρ? e in ee | renM (liftM ρ?) P in eP | renMList ρ? bs in ebs
  renM-sound ρ? ρ h (mData e P ars bs) refl | ok e′ | ok P′ | ok bs′ rewrite (renM-sound ρ? ρ h e ee) | (renM-sound (liftM ρ?) (lift ρ) (liftM-inv ρ? ρ h) P eP) | (renMList-sound ρ? ρ h bs ebs) = refl
  renM-sound ρ? ρ h (mNat e P z s) eq with renM ρ? e in ee | renM (liftM ρ?) P in eP | renM ρ? z in ez | renM (liftM ρ?) s in es
  renM-sound ρ? ρ h (mNat e P z s) refl | ok e′ | ok P′ | ok z′ | ok s′ rewrite (renM-sound ρ? ρ h e ee) | (renM-sound (liftM ρ?) (lift ρ) (liftM-inv ρ? ρ h) P eP) | (renM-sound ρ? ρ h z ez) | (renM-sound (liftM ρ?) (lift ρ) (liftM-inv ρ? ρ h) s es) = refl
  renM-sound ρ? ρ h (mEmp e P) eq with renM ρ? e in ee | renM (liftM ρ?) P in eP
  renM-sound ρ? ρ h (mEmp e P) refl | ok e′ | ok P′ = cong₂ mEmp (renM-sound ρ? ρ h e ee) (renM-sound (liftM ρ?) (lift ρ) (liftM-inv ρ? ρ h) P eP)
  renM-sound ρ? ρ h (mUnit e P u) eq with renM ρ? e in ee | renM (liftM ρ?) P in eP | renM ρ? u in eu
  renM-sound ρ? ρ h (mUnit e P u) refl | ok e′ | ok P′ | ok u′ rewrite (renM-sound ρ? ρ h e ee) | (renM-sound (liftM ρ?) (lift ρ) (liftM-inv ρ? ρ h) P eP) | (renM-sound ρ? ρ h u eu) = refl
  renM-sound ρ? ρ h (idt A a b) eq with renM ρ? A in eA | renM ρ? a in ea | renM ρ? b in eb
  renM-sound ρ? ρ h (idt A a b) refl | ok A′ | ok a′ | ok b′ rewrite (renM-sound ρ? ρ h A eA) | (renM-sound ρ? ρ h a ea) | (renM-sound ρ? ρ h b eb) = refl
  renM-sound ρ? ρ h rfl refl = refl
  renM-sound ρ? ρ h (rwt e P t) eq with renM ρ? e in ee | renM (liftM ρ?) P in eP | renM ρ? t in et
  renM-sound ρ? ρ h (rwt e P t) refl | ok e′ | ok P′ | ok t′ rewrite (renM-sound ρ? ρ h e ee) | (renM-sound (liftM ρ?) (lift ρ) (liftM-inv ρ? ρ h) P eP) | (renM-sound ρ? ρ h t et) = refl
  renM-sound ρ? ρ h (def i) refl = refl
  renM-sound ρ? ρ h (ann e A) eq with renM ρ? e in ee | renM ρ? A in eA
  renM-sound ρ? ρ h (ann e A) refl | ok e′ | ok A′ = cong₂ ann (renM-sound ρ? ρ h e ee) (renM-sound ρ? ρ h A eA)
  renM-sound ρ? ρ h (prod A B) eq with renM ρ? A in eA | renM ρ? B in eB
  renM-sound ρ? ρ h (prod A B) refl | ok A′ | ok B′ = cong₂ prod (renM-sound ρ? ρ h A eA) (renM-sound ρ? ρ h B eB)
  renM-sound ρ? ρ h (pair a b) eq with renM ρ? a in ea | renM ρ? b in eb
  renM-sound ρ? ρ h (pair a b) refl | ok a′ | ok b′ = cong₂ pair (renM-sound ρ? ρ h a ea) (renM-sound ρ? ρ h b eb)
  renM-sound ρ? ρ h (letp e t) eq with renM ρ? e in ee | renM (liftM (liftM ρ?)) t in et
  renM-sound ρ? ρ h (letp e t) refl | ok e′ | ok t′ = cong₂ letp (renM-sound ρ? ρ h e ee) (renM-sound (liftM (liftM ρ?)) (lift (lift ρ)) (liftM-inv (liftM ρ?) (lift ρ) (liftM-inv ρ? ρ h)) t et)
  renM-sound ρ? ρ h (nu F) eq with renM (liftM ρ?) F in eF
  renM-sound ρ? ρ h (nu F) refl | ok F′ = cong nu (renM-sound (liftM ρ?) (lift ρ) (liftM-inv ρ? ρ h) F eF)
  renM-sound ρ? ρ h (unf s f) eq with renM ρ? s in es | renM ρ? f in ef
  renM-sound ρ? ρ h (unf s f) refl | ok s′ | ok f′ = cong₂ unf (renM-sound ρ? ρ h s es) (renM-sound ρ? ρ h f ef)
  renM-sound ρ? ρ h (ucons s) eq with renM ρ? s in es
  renM-sound ρ? ρ h (ucons s) refl | ok s′ = cong ucons (renM-sound ρ? ρ h s es)
  renM-sound ρ? ρ h i64 refl = refl
  renM-sound ρ? ρ h f32ty refl = refl
  renM-sound ρ? ρ h (tensor d s) eq with renM ρ? d in ed | renM ρ? s in es
  renM-sound ρ? ρ h (tensor d s) refl | ok d′ | ok s′ = cong₂ tensor (renM-sound ρ? ρ h d ed) (renM-sound ρ? ρ h s es)
  renM-sound ρ? ρ h (addi x y) eq with renM ρ? x in ex | renM ρ? y in ey
  renM-sound ρ? ρ h (addi x y) refl | ok x′ | ok y′ = cong₂ addi (renM-sound ρ? ρ h x ex) (renM-sound ρ? ρ h y ey)
  renM-sound ρ? ρ h (muli x y) eq with renM ρ? x in ex | renM ρ? y in ey
  renM-sound ρ? ρ h (muli x y) refl | ok x′ | ok y′ = cong₂ muli (renM-sound ρ? ρ h x ex) (renM-sound ρ? ρ h y ey)
  renM-sound ρ? ρ h (addt t u) eq with renM ρ? t in et | renM ρ? u in eu
  renM-sound ρ? ρ h (addt t u) refl | ok t′ | ok u′ = cong₂ addt (renM-sound ρ? ρ h t et) (renM-sound ρ? ρ h u eu)
  renM-sound ρ? ρ h (toi64 t) eq with renM ρ? t in et
  renM-sound ρ? ρ h (toi64 t) refl | ok t′ = cong toi64 (renM-sound ρ? ρ h t et)
  renM-sound ρ? ρ h (packi x y) eq with renM ρ? x in ex | renM ρ? y in ey
  renM-sound ρ? ρ h (packi x y) refl | ok x′ | ok y′ = cong₂ packi (renM-sound ρ? ρ h x ex) (renM-sound ρ? ρ h y ey)
  renM-sound ρ? ρ h (word op ts) eq with renMList ρ? ts in ets
  renM-sound ρ? ρ h (word op ts) refl | ok ts′ = cong (word op) (renMList-sound ρ? ρ h ts ets)
  renM-sound ρ? ρ h (f32 op ts) eq with renMList ρ? ts in ets
  renM-sound ρ? ρ h (f32 op ts) refl | ok ts′ = cong (f32 op) (renMList-sound ρ? ρ h ts ets)
  renM-sound ρ? ρ h ivl refl = refl
  renM-sound ρ? ρ h i0 refl = refl
  renM-sound ρ? ρ h i1 refl = refl
  renM-sound ρ? ρ h (pathP A a b) eq with renM (liftM ρ?) A in eA | renM ρ? a in ea | renM ρ? b in eb
  renM-sound ρ? ρ h (pathP A a b) refl | ok A′ | ok a′ | ok b′
    rewrite (renM-sound (liftM ρ?) (lift ρ) (liftM-inv ρ? ρ h) A eA)
          | (renM-sound ρ? ρ h a ea) | (renM-sound ρ? ρ h b eb) = refl
  renM-sound ρ? ρ h (plam t) eq with renM (liftM ρ?) t in et
  renM-sound ρ? ρ h (plam t) refl | ok t′ =
    cong plam (renM-sound (liftM ρ?) (lift ρ) (liftM-inv ρ? ρ h) t et)
  renM-sound ρ? ρ h (papp p r) eq with renM ρ? p in ep | renM ρ? r in er
  renM-sound ρ? ρ h (papp p r) refl | ok p′ | ok r′ =
    cong₂ papp (renM-sound ρ? ρ h p ep) (renM-sound ρ? ρ h r er)
  renM-sound ρ? ρ h (coe r s A e) eq
    with renM ρ? r in er | renM ρ? s in es | renM (liftM ρ?) A in eA | renM ρ? e in ee
  renM-sound ρ? ρ h (coe r s A e) refl | ok r′ | ok s′ | ok A′ | ok e′
    rewrite renM-sound ρ? ρ h r er | renM-sound ρ? ρ h s es
          | renM-sound (liftM ρ?) (lift ρ) (liftM-inv ρ? ρ h) A eA
          | renM-sound ρ? ρ h e ee = refl
  renM-sound ρ? ρ h (hcom r s A x u0 u1 c) eq
    with renM ρ? r in er | renM ρ? s in es | renM (liftM ρ?) A in eA | renM ρ? x in ex
       | renM (liftM ρ?) u0 in eu0 | renM (liftM ρ?) u1 in eu1 | renM (liftM ρ?) c in ec
  renM-sound ρ? ρ h (hcom r s A x u0 u1 c) refl | ok r′ | ok s′ | ok A′ | ok x′ | ok u0′ | ok u1′ | ok c′
    rewrite renM-sound ρ? ρ h r er | renM-sound ρ? ρ h s es
          | renM-sound (liftM ρ?) (lift ρ) (liftM-inv ρ? ρ h) A eA
          | renM-sound ρ? ρ h x ex
          | renM-sound (liftM ρ?) (lift ρ) (liftM-inv ρ? ρ h) u0 eu0
          | renM-sound (liftM ρ?) (lift ρ) (liftM-inv ρ? ρ h) u1 eu1
          | renM-sound (liftM ρ?) (lift ρ) (liftM-inv ρ? ρ h) c ec = refl
  renM-sound ρ? ρ h (trunc A) eq with renM ρ? A in eA
  renM-sound ρ? ρ h (trunc A) refl | ok A′ = cong trunc (renM-sound ρ? ρ h A eA)
  renM-sound ρ? ρ h (tinc a) eq with renM ρ? a in ea
  renM-sound ρ? ρ h (tinc a) refl | ok a′ = cong tinc (renM-sound ρ? ρ h a ea)
  renM-sound ρ? ρ h (tsquash x y r) eq
    with renM ρ? x in ex | renM ρ? y in ey | renM ρ? r in er
  renM-sound ρ? ρ h (tsquash x y r) refl | ok x′ | ok y′ | ok r′
    rewrite renM-sound ρ? ρ h x ex | renM-sound ρ? ρ h y ey | renM-sound ρ? ρ h r er = refl
  renM-sound ρ? ρ h (trec A B hp f e) eq
    with renM ρ? A in eA | renM ρ? B in eB | renM ρ? hp in eh | renM ρ? f in ef | renM ρ? e in ee
  renM-sound ρ? ρ h (trec A B hp f e) refl | ok A′ | ok B′ | ok h′ | ok f′ | ok e′
    rewrite renM-sound ρ? ρ h A eA | renM-sound ρ? ρ h B eB
          | renM-sound ρ? ρ h hp eh | renM-sound ρ? ρ h f ef | renM-sound ρ? ρ h e ee = refl
  renM-sound ρ? ρ h (quot A R) eq with renM ρ? A in eA | renM ρ? R in eR
  renM-sound ρ? ρ h (quot A R) refl | ok A′ | ok R′ =
    cong₂ quot (renM-sound ρ? ρ h A eA) (renM-sound ρ? ρ h R eR)
  renM-sound ρ? ρ h (qcls a) eq with renM ρ? a in ea
  renM-sound ρ? ρ h (qcls a) refl | ok a′ = cong qcls (renM-sound ρ? ρ h a ea)
  renM-sound ρ? ρ h (qeq a b rel r) eq
    with renM ρ? a in ea | renM ρ? b in eb | renM ρ? rel in erel | renM ρ? r in er
  renM-sound ρ? ρ h (qeq a b rel r) refl | ok a′ | ok b′ | ok rel′ | ok r′
    rewrite renM-sound ρ? ρ h a ea | renM-sound ρ? ρ h b eb
          | renM-sound ρ? ρ h rel erel | renM-sound ρ? ρ h r er = refl
  renM-sound ρ? ρ h (qsquash p q r) eq
    with renM ρ? p in ep | renM ρ? q in eq′ | renM ρ? r in er
  renM-sound ρ? ρ h (qsquash p q r) refl | ok p′ | ok q′ | ok r′
    rewrite renM-sound ρ? ρ h p ep | renM-sound ρ? ρ h q eq′ | renM-sound ρ? ρ h r er = refl
  renM-sound ρ? ρ h (qind A R B hp f resp e) eq
    with renM ρ? A in eA | renM ρ? R in eR | renM ρ? B in eB | renM ρ? hp in eh
       | renM ρ? f in ef | renM ρ? resp in eresp | renM ρ? e in ee
  renM-sound ρ? ρ h (qind A R B hp f resp e) refl
    | ok A′ | ok R′ | ok B′ | ok h′ | ok f′ | ok resp′ | ok e′
    rewrite renM-sound ρ? ρ h A eA | renM-sound ρ? ρ h R eR | renM-sound ρ? ρ h B eB
          | renM-sound ρ? ρ h hp eh | renM-sound ρ? ρ h f ef
          | renM-sound ρ? ρ h resp eresp | renM-sound ρ? ρ h e ee = refl
  renM-sound ρ? ρ h (pdiscr b p) eq with renM ρ? b in eb | renM ρ? p in ep
  renM-sound ρ? ρ h (pdiscr b p) refl | ok b′ | ok p′ =
    cong₂ pdiscr (renM-sound ρ? ρ h b eb) (renM-sound ρ? ρ h p ep)

  renMList-sound : ∀ {n m} (ρ? : Fin n → Result (Fin m)) (ρ : Fin m → Fin n) → Inv ρ? ρ
    → (ts : List (Tm n)) {us : List (Tm m)} → renMList ρ? ts ≡ ok us → renList ρ us ≡ ts
  renMList-sound ρ? ρ h [] refl = refl
  renMList-sound ρ? ρ h (t ∷ ts) eq with renM ρ? t in et | renMList ρ? ts in ets
  renMList-sound ρ? ρ h (t ∷ ts) refl | ok t′ | ok ts′ = cong₂ _∷_ (renM-sound ρ? ρ h t et) (renMList-sound ρ? ρ h ts ets)

unwk-inv : ∀ {n} → Inv (unwk {n}) suc
unwk-inv (suc i) j refl = refl

-- strengthen T = ok C means T is C weakened once.
strengthen-sound : ∀ {n} (T : Tm (suc n)) {C : Tm n}
  → strengthen T ≡ ok C → T ≡ wk C
strengthen-sound T eq = sym (renM-sound unwk suc unwk-inv T eq)

unwk₂-inv : ∀ {n} → Inv (unwk₂ {n}) (λ i → suc (suc i))
unwk₂-inv (suc (suc i)) j refl = refl

-- strengthen₂ T = ok C means T is C weakened twice.
strengthen₂-sound : ∀ {n} (T : Tm (suc (suc n))) {C : Tm n}
  → strengthen₂ T ≡ ok C → T ≡ wk (wk C)
strengthen₂-sound T {C} eq =
  trans (sym (renM-sound unwk₂ (λ i → suc (suc i)) unwk₂-inv T eq)) (sym (ren-ren suc suc C))

------------------------------------------------------------------------
-- Algebra of wk₁ and coePi.
------------------------------------------------------------------------

ren-wk₁ : ∀ {n m} (ρ : Fin n → Fin m) (B : Tm (suc n))
  → ren (lift (lift ρ)) (wk₁ B) ≡ wk₁ (ren (lift ρ) B)
ren-wk₁ ρ B =
  trans (ren-ren (lift (lift ρ)) (lift suc) B)
    (trans (ren-ext h B) (sym (ren-ren (lift suc) (lift ρ) B)))
  where
    h : (λ x → lift (lift ρ) (lift suc x)) ≗ (λ x → lift suc (lift ρ x))
    h zero    = refl
    h (suc i) = refl

sub-wk₁ : ∀ {n m} (σ : Fin n → Tm m) (B : Tm (suc n))
  → sub (lifts (lifts σ)) (wk₁ B) ≡ wk₁ (sub (lifts σ) B)
sub-wk₁ σ B =
  trans (sub-ren (lifts (lifts σ)) (lift suc) B)
    (trans (sub-ext h B) (sym (ren-sub (lift suc) (lifts σ) B)))
  where
    h : (λ x → lifts (lifts σ) (lift suc x)) ≗ (λ x → ren (lift suc) (lifts σ x))
    h zero    = refl
    h (suc i) =
      trans (ren-ren suc suc (σ i)) (sym (ren-ren (lift suc) suc (σ i)))

inst-wk₁ : ∀ {n} (B : Tm (suc n)) (u : Tm n)
  → inst (wk₁ B) (wk u) ≡ wk (inst B u)
inst-wk₁ B u =
  trans (sub-ren (instσ (wk u)) (lift suc) B)
    (trans (sub-ext h B) (sym (ren-sub suc (instσ u) B)))
  where
    h : (λ x → instσ (wk u) (lift suc x)) ≗ (λ x → wk (instσ u x))
    h zero    = refl
    h (suc i) = refl

sub-wk₁-inst : ∀ {n} (B : Tm (suc n)) (u : Tm (suc n))
  → sub (lifts (instσ u)) (wk₁ (wk₁ B)) ≡ wk₁ B
sub-wk₁-inst B u =
  trans (sub-ren (lifts (instσ u)) (lift suc) (wk₁ B))
    (trans (sub-ext h (wk₁ B)) (sub-var (wk₁ B)))
  where
    h : (λ x → lifts (instσ u) (lift suc x)) ≗ var
    h zero    = refl
    h (suc zero) = refl
    h (suc (suc i)) = refl

ren-coeFillDom : ∀ {n m} (ρ : Fin n → Fin m) (s : Tm n) (B : Tm (suc n))
  → ren (lift (lift ρ)) (coeFillDom s B) ≡ coeFillDom (ren ρ s) (ren (lift ρ) B)
ren-coeFillDom ρ s B
  rewrite ren-wk (lift ρ) (wk s) | ren-wk ρ s
        | ren-wk₁ (lift ρ) (wk₁ B) | ren-wk₁ ρ B = refl

sub-coeFillDom : ∀ {n m} (σ : Fin n → Tm m) (s : Tm n) (B : Tm (suc n))
  → sub (lifts (lifts σ)) (coeFillDom s B) ≡ coeFillDom (sub σ s) (sub (lifts σ) B)
sub-coeFillDom σ s B
  rewrite sub-wk (lifts σ) (wk s) | sub-wk σ s
        | sub-wk₁ (lifts σ) (wk₁ B) | sub-wk₁ σ B = refl

ren-coeCod : ∀ {n m} (ρ : Fin n → Fin m) (s : Tm n) (B : Tm (suc n)) (C : Tm (suc (suc n)))
  → ren (lift (lift ρ)) (coeCod s B C) ≡ coeCod (ren ρ s) (ren (lift ρ) B) (ren (lift (lift ρ)) C)
ren-coeCod ρ s B C =
  trans (ren-sub (lift (lift ρ)) (coeDomσ (coeFillDom s B)) C)
    (trans (sub-ext h C)
      (sym (sub-ren (coeDomσ (coeFillDom (ren ρ s) (ren (lift ρ) B))) (lift (lift ρ)) C)))
  where
    h : (λ x → ren (lift (lift ρ)) (coeDomσ (coeFillDom s B) x))
      ≗ (λ x → coeDomσ (coeFillDom (ren ρ s) (ren (lift ρ) B)) (lift (lift ρ) x))
    h zero          = ren-coeFillDom ρ s B
    h (suc zero)    = refl
    h (suc (suc v)) = refl

sub-coeCod : ∀ {n m} (σ : Fin n → Tm m) (s : Tm n) (B : Tm (suc n)) (C : Tm (suc (suc n)))
  → sub (lifts (lifts σ)) (coeCod s B C) ≡ coeCod (sub σ s) (sub (lifts σ) B) (sub (lifts (lifts σ)) C)
sub-coeCod σ s B C =
  trans (sub-sub (lifts (lifts σ)) (coeDomσ (coeFillDom s B)) C)
    (trans (sub-ext h C)
      (sym (sub-sub (coeDomσ (coeFillDom (sub σ s) (sub (lifts σ) B))) (lifts (lifts σ)) C)))
  where
    h : (λ x → sub (lifts (lifts σ)) (coeDomσ (coeFillDom s B) x))
      ≗ (λ x → sub (coeDomσ (coeFillDom (sub σ s) (sub (lifts σ) B))) (lifts (lifts σ) x))
    h zero          = sub-coeFillDom σ s B
    h (suc zero)    = refl
    h (suc (suc v)) =
      sym (trans (sub-ren (coeDomσ (coeFillDom (sub σ s) (sub (lifts σ) B))) suc (wk (σ v)))
        (trans (sub-ren (λ x → coeDomσ (coeFillDom (sub σ s) (sub (lifts σ) B)) (suc x)) suc (σ v))
          (sym (trans (ren-ren suc suc (σ v))
            (ren-is-sub (λ x → suc (suc x)) (σ v))))))

ren-coePi : ∀ {n m} (ρ : Fin n → Fin m) (r s : Tm n) q (B : Tm (suc n)) (C : Tm (suc (suc n))) (f : Tm n)
  → ren ρ (coePi r s q B C f)
  ≡ coePi (ren ρ r) (ren ρ s) q (ren (lift ρ) B) (ren (lift (lift ρ)) C) (ren ρ f)
ren-coePi ρ r s q B C f
  rewrite ren-inst ρ B s | ren-wk ρ r | ren-wk ρ s
        | ren-coeCod ρ s B C | ren-wk ρ f | ren-wk₁ ρ B = refl

sub-coePi : ∀ {n m} (σ : Fin n → Tm m) (r s : Tm n) q (B : Tm (suc n)) (C : Tm (suc (suc n))) (f : Tm n)
  → sub σ (coePi r s q B C f)
  ≡ coePi (sub σ r) (sub σ s) q (sub (lifts σ) B) (sub (lifts (lifts σ)) C) (sub σ f)
sub-coePi σ r s q B C f
  rewrite sub-inst σ B s | sub-wk σ r | sub-wk σ s
        | sub-coeCod σ s B C | sub-wk σ f | sub-wk₁ σ B = refl

sub-consσ-wk : ∀ {m n} (e : Tm n) (τ : Fin m → Tm n) (T : Tm m)
  → sub (consσ e τ) (wk T) ≡ sub τ T
sub-consσ-wk e τ T = sub-ren (consσ e τ) suc T

inst-lifts : ∀ {m n} (τ : Fin m → Tm n) (s₀ : Tm m) (u : Tm (suc m))
  → inst (sub (lifts τ) u) (sub τ s₀) ≡ sub (consσ (sub τ s₀) τ) u
inst-lifts τ s₀ u =
  trans (sub-sub (instσ (sub τ s₀)) (lifts τ) u) (sub-ext h u)
  where
    h : (λ x → sub (instσ (sub τ s₀)) (lifts τ x)) ≗ consσ (sub τ s₀) τ
    h zero    = refl
    h (suc v) = inst-wk (τ v) (sub τ s₀)

inst-wk₁-var0 : ∀ {n} (T : Tm (suc n)) → inst (wk₁ T) (var zero) ≡ T
inst-wk₁-var0 T =
  trans (sub-ren (instσ (var zero)) (lift suc) T)
    (trans (sub-ext h T) (sub-var T))
  where
    h : (λ x → instσ (var zero) (lift suc x)) ≗ var
    h zero    = refl
    h (suc _) = refl

inst-coeCod : ∀ {n} (s u : Tm n) (B : Tm (suc n)) (C : Tm (suc (suc n)))
  → inst (coeCod s B C) (wk u)
  ≡ inst (wk₁ (sub (lifts (instσ u)) C)) (coe (wk s) (wk u) (wk₁ B) (var zero))
inst-coeCod s u B C =
  trans (sub-sub (instσ (wk u)) (coeDomσ (coeFillDom s B)) C)
    (trans (sub-ext h C)
      (sym (trans (sub-ren (instσ xᵤ) (lift suc) (sub (lifts (instσ u)) C))
                  (sub-sub (λ x → instσ xᵤ (lift suc x)) (lifts (instσ u)) C))))
  where
    xᵤ = coe (wk s) (wk u) (wk₁ B) (var zero)
    h : (λ x → sub (instσ (wk u)) (coeDomσ (coeFillDom s B) x))
      ≗ (λ x → sub (λ y → instσ xᵤ (lift suc y)) (lifts (instσ u) x))
    h zero rewrite inst-wk (wk s) (wk u) | sub-wk₁-inst B (wk u) = refl
    h (suc zero) =
      sym (trans (sub-ren (λ y → instσ xᵤ (lift suc y)) suc u)
                 (sym (ren-is-sub suc u)))
    h (suc (suc v)) = refl

ren-fstTm : ∀ {n m} (ρ : Fin n → Fin m) (e : Tm n) → ren ρ (fstTm e) ≡ fstTm (ren ρ e)
ren-fstTm ρ e = refl

ren-sndTm : ∀ {n m} (ρ : Fin n → Fin m) (e : Tm n) → ren ρ (sndTm e) ≡ sndTm (ren ρ e)
ren-sndTm ρ e = refl

sub-fstTm : ∀ {n m} (σ : Fin n → Tm m) (e : Tm n) → sub σ (fstTm e) ≡ fstTm (sub σ e)
sub-fstTm σ e = refl

sub-sndTm : ∀ {n m} (σ : Fin n → Tm m) (e : Tm n) → sub σ (sndTm e) ≡ sndTm (sub σ e)
sub-sndTm σ e = refl

ren-isPropTy : ∀ {n m} (ρ : Fin n → Fin m) (B : Tm n)
  → ren ρ (isPropTy B) ≡ isPropTy (ren ρ B)
ren-isPropTy ρ B
  rewrite ren-wk (lift (lift ρ)) (wk (wk B))
        | ren-wk (lift ρ) (wk B)
        | ren-wk ρ B = refl

sub-isPropTy : ∀ {n m} (σ : Fin n → Tm m) (B : Tm n)
  → sub σ (isPropTy B) ≡ isPropTy (sub σ B)
sub-isPropTy σ B
  rewrite sub-wk (lifts (lifts σ)) (wk (wk B))
        | sub-wk (lifts σ) (wk B)
        | sub-wk σ B = refl

ren-truncPropTm : ∀ {n m} (ρ : Fin n → Fin m) (T : Tm n)
  → ren ρ (truncPropTm T) ≡ truncPropTm (ren ρ T)
ren-truncPropTm ρ T
  rewrite ren-wk ρ (trunc T) = refl

sub-truncPropTm : ∀ {n m} (σ : Fin n → Tm m) (T : Tm n)
  → sub σ (truncPropTm T) ≡ truncPropTm (sub σ T)
sub-truncPropTm σ T
  rewrite sub-wk σ (trunc T) = refl

ren-coeTrunc : ∀ {n m} (ρ : Fin n → Fin m) (r s : Tm n) (B : Tm (suc n)) (e : Tm n)
  → ren ρ (coeTrunc r s B e) ≡ coeTrunc (ren ρ r) (ren ρ s) (ren (lift ρ) B) (ren ρ e)
ren-coeTrunc ρ r s B e
  rewrite ren-wk ρ (trunc (inst B s))
        | ren-inst ρ B r
        | ren-inst ρ B s
        | ren-wk ρ r
        | ren-wk ρ s
        | ren-wk₁ ρ B = refl

sub-coeTrunc : ∀ {n m} (σ : Fin n → Tm m) (r s : Tm n) (B : Tm (suc n)) (e : Tm n)
  → sub σ (coeTrunc r s B e) ≡ coeTrunc (sub σ r) (sub σ s) (sub (lifts σ) B) (sub σ e)
sub-coeTrunc σ r s B e
  rewrite sub-wk σ (trunc (inst B s))
        | sub-inst σ B r
        | sub-inst σ B s
        | sub-wk σ r
        | sub-wk σ s
        | sub-wk₁ σ B = refl

ren-coePathSwap : ∀ {n m} (ρ : Fin n → Fin m) (B : Tm (suc (suc n)))
  → ren (lift (lift (lift ρ))) (ren coePathSwap B) ≡ ren coePathSwap (ren (lift (lift ρ)) B)
ren-coePathSwap ρ B =
  trans (ren-ren (lift (lift (lift ρ))) coePathSwap B)
    (trans (ren-ext h B) (sym (ren-ren coePathSwap (lift (lift ρ)) B)))
  where
    h : (λ x → lift (lift (lift ρ)) (coePathSwap x)) ≗ (λ x → coePathSwap (lift (lift ρ) x))
    h zero          = refl
    h (suc zero)    = refl
    h (suc (suc _)) = refl

sub-coePathSwap : ∀ {n m} (σ : Fin n → Tm m) (B : Tm (suc (suc n)))
  → sub (lifts (lifts (lifts σ))) (ren coePathSwap B) ≡ ren coePathSwap (sub (lifts (lifts σ)) B)
sub-coePathSwap σ B =
  trans (sub-ren (lifts (lifts (lifts σ))) coePathSwap B)
    (trans (sub-ext h B) (sym (ren-sub coePathSwap (lifts (lifts σ)) B)))
  where
    h : (λ x → lifts (lifts (lifts σ)) (coePathSwap x)) ≗ (λ x → ren coePathSwap (lifts (lifts σ) x))
    h zero          = refl
    h (suc zero)    = refl
    h (suc (suc v)) =
      trans (ren-ren suc suc (wk (σ v)))
        (trans (ren-ren (λ y → suc (suc y)) suc (σ v))
          (sym (trans (ren-ren coePathSwap suc (wk (σ v)))
                      (ren-ren (λ y → coePathSwap (suc y)) suc (σ v)))))

ren-sub-lifts-inst : ∀ {n m} (ρ : Fin n → Fin m) (s : Tm n) (B : Tm (suc (suc n)))
  → ren (lift ρ) (sub (lifts (instσ s)) B) ≡ sub (lifts (instσ (ren ρ s))) (ren (lift (lift ρ)) B)
ren-sub-lifts-inst ρ s B =
  trans (ren-sub (lift ρ) (lifts (instσ s)) B)
    (trans (sub-ext h B) (sym (sub-ren (lifts (instσ (ren ρ s))) (lift (lift ρ)) B)))
  where
    h : (λ x → ren (lift ρ) (lifts (instσ s) x)) ≗ (λ x → lifts (instσ (ren ρ s)) (lift (lift ρ) x))
    h zero          = refl
    h (suc zero)    = ren-wk ρ s
    h (suc (suc _)) = refl

sub-sub-lifts-inst : ∀ {n m} (σ : Fin n → Tm m) (s : Tm n) (B : Tm (suc (suc n)))
  → sub (lifts σ) (sub (lifts (instσ s)) B) ≡ sub (lifts (instσ (sub σ s))) (sub (lifts (lifts σ)) B)
sub-sub-lifts-inst σ s B =
  trans (sub-sub (lifts σ) (lifts (instσ s)) B)
    (trans (sub-ext h B) (sym (sub-sub (lifts (instσ (sub σ s))) (lifts (lifts σ)) B)))
  where
    h : (λ x → sub (lifts σ) (lifts (instσ s) x)) ≗ (λ x → sub (lifts (instσ (sub σ s))) (lifts (lifts σ) x))
    h zero          = refl
    h (suc zero)    = sub-wk σ s
    h (suc (suc v)) =
      sym (trans (sub-ren (lifts (instσ (sub σ s))) suc (wk (σ v)))
        (trans (sub-ren (λ y → lifts (instσ (sub σ s)) (suc y)) suc (σ v))
          (trans (sub-ext (λ _ → refl) (σ v)) (sym (ren-is-sub suc (σ v))))))

ren-coePathP : ∀ {n m} (ρ : Fin n → Fin m) (r s : Tm n)
    (B : Tm (suc (suc n))) (a0 a1 : Tm (suc n)) (p : Tm n)
  → ren ρ (coePathP r s B a0 a1 p)
  ≡ coePathP (ren ρ r) (ren ρ s) (ren (lift (lift ρ)) B) (ren (lift ρ) a0) (ren (lift ρ) a1) (ren ρ p)
ren-coePathP ρ r s B a0 a1 p
  rewrite ren-wk (lift ρ) (wk s)
        | ren-wk (lift ρ) (wk r)
        | ren-wk (lift ρ) (wk p)
        | ren-wk ρ r
        | ren-wk ρ s
        | ren-wk ρ p
        | ren-wk₁ ρ (sub (lifts (instσ s)) B)
        | ren-sub-lifts-inst ρ s B
        | ren-wk₁ (lift ρ) (wk₁ (inst B i0))
        | ren-wk₁ ρ (inst B i0)
        | ren-inst (lift ρ) B i0
        | ren-wk₁ (lift ρ) (wk₁ (inst B i1))
        | ren-wk₁ ρ (inst B i1)
        | ren-inst (lift ρ) B i1
        | ren-wk₁ ρ a0
        | ren-wk₁ ρ a1
        | ren-coePathSwap ρ B = refl

sub-coePathP : ∀ {n m} (σ : Fin n → Tm m) (r s : Tm n)
    (B : Tm (suc (suc n))) (a0 a1 : Tm (suc n)) (p : Tm n)
  → sub σ (coePathP r s B a0 a1 p)
  ≡ coePathP (sub σ r) (sub σ s) (sub (lifts (lifts σ)) B) (sub (lifts σ) a0) (sub (lifts σ) a1) (sub σ p)
sub-coePathP σ r s B a0 a1 p
  rewrite sub-wk (lifts σ) (wk s)
        | sub-wk (lifts σ) (wk r)
        | sub-wk (lifts σ) (wk p)
        | sub-wk σ r
        | sub-wk σ s
        | sub-wk σ p
        | sub-wk₁ σ (sub (lifts (instσ s)) B)
        | sub-sub-lifts-inst σ s B
        | sub-wk₁ (lifts σ) (wk₁ (inst B i0))
        | sub-wk₁ σ (inst B i0)
        | sub-inst (lifts σ) B i0
        | sub-wk₁ (lifts σ) (wk₁ (inst B i1))
        | sub-wk₁ σ (inst B i1)
        | sub-inst (lifts σ) B i1
        | sub-wk₁ σ a0
        | sub-wk₁ σ a1
        | sub-coePathSwap σ B = refl

inst-coePathSwap : ∀ {n} (B : Tm (suc (suc n))) (u : Tm n)
  → inst (ren coePathSwap B) (wk (wk u)) ≡ wk₁ (sub (lifts (instσ u)) B)
inst-coePathSwap B u =
  trans (sub-ren (instσ (wk (wk u))) coePathSwap B)
    (trans (sub-ext h B) (sym (ren-sub (lift suc) (lifts (instσ u)) B)))
  where
    h : (λ x → instσ (wk (wk u)) (coePathSwap x)) ≗ (λ x → ren (lift suc) (lifts (instσ u) x))
    h zero          = refl
    h (suc zero)    = sym (trans (ren-ren (lift suc) suc u) (sym (ren-ren suc suc u)))
    h (suc (suc _)) = refl

inst-sub-lifts-i0 : ∀ {n} (B : Tm (suc (suc n))) (u : Tm n)
  → inst (sub (lifts (instσ u)) B) i0 ≡ inst (inst B i0) u
inst-sub-lifts-i0 B u =
  trans (sub-sub (instσ i0) (lifts (instσ u)) B)
    (trans (sub-ext h B) (sym (sub-sub (instσ u) (instσ i0) B)))
  where
    h : (λ x → sub (instσ i0) (lifts (instσ u) x)) ≗ (λ x → sub (instσ u) (instσ i0 x))
    h zero          = refl
    h (suc zero)    = inst-wk u i0
    h (suc (suc _)) = refl

inst-sub-lifts-i1 : ∀ {n} (B : Tm (suc (suc n))) (u : Tm n)
  → inst (sub (lifts (instσ u)) B) i1 ≡ inst (inst B i1) u
inst-sub-lifts-i1 B u =
  trans (sub-sub (instσ i1) (lifts (instσ u)) B)
    (trans (sub-ext h B) (sym (sub-sub (instσ u) (instσ i1) B)))
  where
    h : (λ x → sub (instσ i1) (lifts (instσ u) x)) ≗ (λ x → sub (instσ u) (instσ i1 x))
    h zero          = refl
    h (suc zero)    = inst-wk u i1
    h (suc (suc _)) = refl

sub-lifts-inst-wk₁ : ∀ {n} (T : Tm (suc n)) (e : Tm n)
  → sub (lifts (instσ e)) (wk₁ T) ≡ T
sub-lifts-inst-wk₁ T e =
  trans (sub-ren (lifts (instσ e)) (lift suc) T)
    (trans (sub-ext h T) (sub-var T))
  where
    h : (λ x → lifts (instσ e) (lift suc x)) ≗ var
    h zero    = refl
    h (suc _) = refl

sub-lifts₂-inst-wk₁₂ : ∀ {n} (T : Tm (suc n)) (e : Tm n)
  → sub (lifts (lifts (instσ e))) (wk₁ (wk₁ T)) ≡ wk₁ T
sub-lifts₂-inst-wk₁₂ T e =
  trans (sub-wk₁ (instσ e) (wk₁ T)) (cong wk₁ (sub-lifts-inst-wk₁ T e))

sub-coePathSwap-i0 : ∀ {n} (B : Tm (suc (suc n)))
  → sub (lifts (instσ i0)) (ren coePathSwap B) ≡ wk₁ (inst B i0)
sub-coePathSwap-i0 B =
  trans (sub-ren (lifts (instσ i0)) coePathSwap B)
    (trans (sub-ext h B) (sym (ren-sub (lift suc) (instσ i0) B)))
  where
    h : (λ x → lifts (instσ i0) (coePathSwap x)) ≗ (λ x → ren (lift suc) (instσ i0 x))
    h zero          = refl
    h (suc zero)    = refl
    h (suc (suc _)) = refl

sub-coePathSwap-i1 : ∀ {n} (B : Tm (suc (suc n)))
  → sub (lifts (instσ i1)) (ren coePathSwap B) ≡ wk₁ (inst B i1)
sub-coePathSwap-i1 B =
  trans (sub-ren (lifts (instσ i1)) coePathSwap B)
    (trans (sub-ext h B) (sym (ren-sub (lift suc) (instσ i1) B)))
  where
    h : (λ x → lifts (instσ i1) (coePathSwap x)) ≗ (λ x → ren (lift suc) (instσ i1 x))
    h zero          = refl
    h (suc zero)    = refl
    h (suc (suc _)) = refl

ren-quotRelKind : ∀ {n m} (ρ : Fin n → Fin m) (A : Tm n)
  → ren ρ (quotRelKind A) ≡ quotRelKind (ren ρ A)
ren-quotRelKind ρ A rewrite ren-wk ρ A = refl

sub-quotRelKind : ∀ {n m} (σ : Fin n → Tm m) (A : Tm n)
  → sub σ (quotRelKind A) ≡ quotRelKind (sub σ A)
sub-quotRelKind σ A rewrite sub-wk σ A = refl

ren-qindMotKind : ∀ {n m} (ρ : Fin n → Fin m) (A R : Tm n)
  → ren ρ (qindMotKind A R) ≡ qindMotKind (ren ρ A) (ren ρ R)
ren-qindMotKind ρ A R = refl

sub-qindMotKind : ∀ {n m} (σ : Fin n → Tm m) (A R : Tm n)
  → sub σ (qindMotKind A R) ≡ qindMotKind (sub σ A) (sub σ R)
sub-qindMotKind σ A R = refl

ren-etaPathTm : ∀ {n m} (ρ : Fin n → Fin m) (p : Tm n)
  → ren ρ (etaPathTm p) ≡ etaPathTm (ren ρ p)
ren-etaPathTm ρ p rewrite ren-wk ρ p = refl

sub-etaPathTm : ∀ {n m} (σ : Fin n → Tm m) (p : Tm n)
  → sub σ (etaPathTm p) ≡ etaPathTm (sub σ p)
sub-etaPathTm σ p rewrite sub-wk σ p = refl

ren-isSetTy : ∀ {n m} (ρ : Fin n → Fin m) (X : Tm n)
  → ren ρ (isSetTy X) ≡ isSetTy (ren ρ X)
ren-isSetTy ρ X
  rewrite ren-wk (lift (lift (lift (lift (lift ρ))))) (wk (wk (wk (wk (wk X)))))
        | ren-wk (lift (lift (lift (lift ρ)))) (wk (wk (wk (wk X))))
        | ren-wk (lift (lift (lift ρ))) (wk (wk (wk X)))
        | ren-wk (lift (lift ρ)) (wk (wk X))
        | ren-wk (lift ρ) (wk X)
        | ren-wk ρ X = refl

sub-isSetTy : ∀ {n m} (σ : Fin n → Tm m) (X : Tm n)
  → sub σ (isSetTy X) ≡ isSetTy (sub σ X)
sub-isSetTy σ X
  rewrite sub-wk (lifts (lifts (lifts (lifts (lifts σ))))) (wk (wk (wk (wk (wk X)))))
        | sub-wk (lifts (lifts (lifts (lifts σ)))) (wk (wk (wk (wk X))))
        | sub-wk (lifts (lifts (lifts σ))) (wk (wk (wk X)))
        | sub-wk (lifts (lifts σ)) (wk (wk X))
        | sub-wk (lifts σ) (wk X)
        | sub-wk σ X = refl

ren-qindSetTy : ∀ {n m} (ρ : Fin n → Fin m) (A R B : Tm n)
  → ren ρ (qindSetTy A R B) ≡ qindSetTy (ren ρ A) (ren ρ R) (ren ρ B)
ren-qindSetTy ρ A R B
  rewrite ren-isSetTy (lift ρ) (app (wk B) (var zero))
        | ren-wk ρ B = refl

sub-qindSetTy : ∀ {n m} (σ : Fin n → Tm m) (A R B : Tm n)
  → sub σ (qindSetTy A R B) ≡ qindSetTy (sub σ A) (sub σ R) (sub σ B)
sub-qindSetTy σ A R B
  rewrite sub-isSetTy (lifts σ) (app (wk B) (var zero))
        | sub-wk σ B = refl

ren-qindClsTy : ∀ {n m} (ρ : Fin n → Fin m) (A B : Tm n)
  → ren ρ (qindClsTy A B) ≡ qindClsTy (ren ρ A) (ren ρ B)
ren-qindClsTy ρ A B rewrite ren-wk ρ B = refl

sub-qindClsTy : ∀ {n m} (σ : Fin n → Tm m) (A B : Tm n)
  → sub σ (qindClsTy A B) ≡ qindClsTy (sub σ A) (sub σ B)
sub-qindClsTy σ A B rewrite sub-wk σ B = refl

ren-qindRespTy : ∀ {n m} (ρ : Fin n → Fin m) (A R B f : Tm n)
  → ren ρ (qindRespTy A R B f) ≡ qindRespTy (ren ρ A) (ren ρ R) (ren ρ B) (ren ρ f)
ren-qindRespTy ρ A R B f
  rewrite ren-wk (lift (lift (lift ρ))) (wk (wk (wk B)))
        | ren-wk (lift (lift ρ)) (wk (wk B))
        | ren-wk (lift ρ) (wk B)
        | ren-wk ρ B
        | ren-wk (lift (lift ρ)) (wk (wk f))
        | ren-wk (lift ρ) (wk f)
        | ren-wk ρ f
        | ren-wk (lift ρ) (wk R)
        | ren-wk ρ R
        | ren-wk ρ A = refl

sub-qindRespTy : ∀ {n m} (σ : Fin n → Tm m) (A R B f : Tm n)
  → sub σ (qindRespTy A R B f) ≡ qindRespTy (sub σ A) (sub σ R) (sub σ B) (sub σ f)
sub-qindRespTy σ A R B f
  rewrite sub-wk (lifts (lifts (lifts σ))) (wk (wk (wk B)))
        | sub-wk (lifts (lifts σ)) (wk (wk B))
        | sub-wk (lifts σ) (wk B)
        | sub-wk σ B
        | sub-wk (lifts (lifts σ)) (wk (wk f))
        | sub-wk (lifts σ) (wk f)
        | sub-wk σ f
        | sub-wk (lifts σ) (wk R)
        | sub-wk σ R
        | sub-wk σ A = refl
