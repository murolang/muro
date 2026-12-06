------------------------------------------------------------------------
-- The derivative of a protocol by one move.
--
-- `δ m S` is the protocol that remains after the move `m`, or nothing
-- when `S` does not allow `m`. It is Brzozowski's derivative, read on
-- the session fragment `Muro.Prefix` covers: end, send, recv, choose,
-- and branch. The derivative by a word is `δ*`.
--
-- `Leg` (Muro.Prefix) is the specification: a list of moves is a
-- legal prefix. The derivative lemmas say a move is legal exactly
-- when its derivative exists, and the rest of the word is legal at
-- that derivative (`δ-sound`, `δ-complete`). `accept` is the
-- derivative test (`accept-δ*`), so `accept` is complete as well as
-- sound (`accept-complete`). The derivative commutes with `dual`
-- when the move changes direction (`δ-dual`). Each derivative is a
-- strictly smaller protocol (`δ-smaller`), so the derivatives of one
-- protocol are finitely many.
--
-- Recursion, a dependent payload, an evidence bound, an indexed bit,
-- and a case have no derivative here: those protocols allow no move
-- in this fragment, as in Muro.Prefix.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.Deriv where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; is-just; _>>=_)
  renaming (map to mapMaybe)
open import Data.Nat.Base using (ℕ; _<_; _+_; s≤s; z≤n) renaming (suc to nsuc; zero to nzero)
open import Data.Nat.Properties using (m≤m+n; m≤n+m; ≤-refl)
open import Data.Product using (Σ; _×_; _,_; ∃)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)
open import Relation.Nullary.Decidable.Core using () renaming (yes to yes′; no to no′)

open import Muro.Session using (
  Proto; Ty; Val; fits; end; send; recv; dsend; drecv; esend; erecv;
  isend; irecv; choose; branch; pcase; bit; b0; b1; ty≟)
open import Muro.Prefix using (
  Dir; out; inn; Mv; say; sel; Leg; halt; go-send; go-recv;
  go-c0; go-c1; go-b0; go-b1; accept; arm)
open import Muro.Dual using (dual)

------------------------------------------------------------------------
-- The derivative. A payload must have the declared type and fit it.
-- The bit is split only after the protocol matches, as in `accept`.
------------------------------------------------------------------------

keep : Bool → Proto → Maybe Proto
keep true S = just S
keep false _ = nothing

pick : Val bit → Proto → Proto → Maybe Proto
pick b0 S _ = just S
pick b1 _ T = just T

δ : Mv → Proto → Maybe Proto
δ (say out A v) (send B S) with ty≟ A B
... | yes′ refl = keep (fits v) S
... | no′ _ = nothing
δ (say inn A v) (recv B S) with ty≟ A B
... | yes′ refl = keep (fits v) S
... | no′ _ = nothing
δ (sel out b) (choose S T) = pick b S T
δ (sel inn b) (branch S T) = pick b S T
δ _ _ = nothing

δ* : List Mv → Proto → Maybe Proto
δ* [] S = just S
δ* (m ∷ ms) S = δ m S >>= δ* ms

------------------------------------------------------------------------
-- `accept` is the derivative test.
------------------------------------------------------------------------

-- The fit test and the rest of the word, read through `keep`.
keep-acc : ∀ b ms S → accept ms S ≡ is-just (δ* ms S) →
  (b ∧ accept ms S) ≡ is-just (keep b S >>= δ* ms)
keep-acc true _ _ ih = ih
keep-acc false _ _ _ = refl

accept-δ* : ∀ ms S → accept ms S ≡ is-just (δ* ms S)
accept-δ* [] _ = refl
accept-δ* (say out A v ∷ ms) (send B S) with ty≟ A B
... | yes′ refl = keep-acc (fits v) ms S (accept-δ* ms S)
... | no′ _ = refl
accept-δ* (say inn A v ∷ ms) (recv B S) with ty≟ A B
... | yes′ refl = keep-acc (fits v) ms S (accept-δ* ms S)
... | no′ _ = refl
accept-δ* (sel out b0 ∷ ms) (choose S T) = accept-δ* ms S
accept-δ* (sel out b1 ∷ ms) (choose S T) = accept-δ* ms T
accept-δ* (sel inn b0 ∷ ms) (branch S T) = accept-δ* ms S
accept-δ* (sel inn b1 ∷ ms) (branch S T) = accept-δ* ms T
accept-δ* (say out A v ∷ ms) end = refl
accept-δ* (say out A v ∷ ms) (recv _ _) = refl
accept-δ* (say out A v ∷ ms) (dsend _ _ _) = refl
accept-δ* (say out A v ∷ ms) (drecv _ _ _) = refl
accept-δ* (say out A v ∷ ms) (esend _ _ _) = refl
accept-δ* (say out A v ∷ ms) (erecv _ _ _) = refl
accept-δ* (say out A v ∷ ms) (isend _ _ _) = refl
accept-δ* (say out A v ∷ ms) (irecv _ _ _) = refl
accept-δ* (say out A v ∷ ms) (choose _ _) = refl
accept-δ* (say out A v ∷ ms) (branch _ _) = refl
accept-δ* (say out A v ∷ ms) (pcase _ _) = refl
accept-δ* (say inn A v ∷ ms) end = refl
accept-δ* (say inn A v ∷ ms) (send _ _) = refl
accept-δ* (say inn A v ∷ ms) (dsend _ _ _) = refl
accept-δ* (say inn A v ∷ ms) (drecv _ _ _) = refl
accept-δ* (say inn A v ∷ ms) (esend _ _ _) = refl
accept-δ* (say inn A v ∷ ms) (erecv _ _ _) = refl
accept-δ* (say inn A v ∷ ms) (isend _ _ _) = refl
accept-δ* (say inn A v ∷ ms) (irecv _ _ _) = refl
accept-δ* (say inn A v ∷ ms) (choose _ _) = refl
accept-δ* (say inn A v ∷ ms) (branch _ _) = refl
accept-δ* (say inn A v ∷ ms) (pcase _ _) = refl
accept-δ* (sel out b ∷ ms) end = refl
accept-δ* (sel out b ∷ ms) (send _ _) = refl
accept-δ* (sel out b ∷ ms) (recv _ _) = refl
accept-δ* (sel out b ∷ ms) (dsend _ _ _) = refl
accept-δ* (sel out b ∷ ms) (drecv _ _ _) = refl
accept-δ* (sel out b ∷ ms) (esend _ _ _) = refl
accept-δ* (sel out b ∷ ms) (erecv _ _ _) = refl
accept-δ* (sel out b ∷ ms) (isend _ _ _) = refl
accept-δ* (sel out b ∷ ms) (irecv _ _ _) = refl
accept-δ* (sel out b ∷ ms) (branch _ _) = refl
accept-δ* (sel out b ∷ ms) (pcase _ _) = refl
accept-δ* (sel inn b ∷ ms) end = refl
accept-δ* (sel inn b ∷ ms) (send _ _) = refl
accept-δ* (sel inn b ∷ ms) (recv _ _) = refl
accept-δ* (sel inn b ∷ ms) (dsend _ _ _) = refl
accept-δ* (sel inn b ∷ ms) (drecv _ _ _) = refl
accept-δ* (sel inn b ∷ ms) (esend _ _ _) = refl
accept-δ* (sel inn b ∷ ms) (erecv _ _ _) = refl
accept-δ* (sel inn b ∷ ms) (isend _ _ _) = refl
accept-δ* (sel inn b ∷ ms) (irecv _ _ _) = refl
accept-δ* (sel inn b ∷ ms) (choose _ _) = refl
accept-δ* (sel inn b ∷ ms) (pcase _ _) = refl


------------------------------------------------------------------------
-- The derivative lemma. A word that starts with `m` is a legal prefix
-- of `S` exactly when `δ m S` exists and the rest is a legal prefix
-- there. `δ-complete` is the direction from the specification.
------------------------------------------------------------------------

keep-true : ∀ {b} S → b ≡ true → keep b S ≡ just S
keep-true _ refl = refl

δ-complete : ∀ {m ms S} → Leg (m ∷ ms) S → ∃ λ S′ → δ m S ≡ just S′ × Leg ms S′
δ-complete (go-send {A} {v} {_} {S} fv l) with ty≟ A A
... | yes′ refl = S , keep-true S fv , l
... | no′ ¬eq = ⊥-elim (¬eq refl)
δ-complete (go-recv {A} {v} {_} {S} fv l) with ty≟ A A
... | yes′ refl = S , keep-true S fv , l
... | no′ ¬eq = ⊥-elim (¬eq refl)
δ-complete (go-c0 {_} {S} l) = S , refl , l
δ-complete (go-c1 {_} {_} {T} l) = T , refl , l
δ-complete (go-b0 {_} {S} l) = S , refl , l
δ-complete (go-b1 {_} {_} {T} l) = T , refl , l

-- Every legal prefix has a derivative.
leg-δ* : ∀ {ms S} → Leg ms S → ∃ λ T → δ* ms S ≡ just T
leg-δ* {[]} {S} halt = S , refl
leg-δ* {m ∷ ms} l with δ-complete l
... | S′ , eq , l′ with leg-δ* l′
... | T , eq′ rewrite eq = T , eq′

-- `accept` is complete. Muro.Prefix proves it sound (`accept-sound`).
accept-complete : ∀ {ms S} → Leg ms S → accept ms S ≡ true
accept-complete {ms} {S} l with leg-δ* l
... | T , eq rewrite accept-δ* ms S | eq = refl

------------------------------------------------------------------------
-- The other end. A move read from the other end changes direction,
-- and the derivative of the dual is the dual of the derivative.
------------------------------------------------------------------------

flip : Mv → Mv
flip (say out A v) = say inn A v
flip (say inn A v) = say out A v
flip (sel out b) = sel inn b
flip (sel inn b) = sel out b

keep-dual : ∀ b S → keep b (dual S) ≡ mapMaybe dual (keep b S)
keep-dual true _ = refl
keep-dual false _ = refl

pick-dual : ∀ b S T → pick b (dual S) (dual T) ≡ mapMaybe dual (pick b S T)
pick-dual b0 _ _ = refl
pick-dual b1 _ _ = refl

δ-dual : ∀ m S → δ (flip m) (dual S) ≡ mapMaybe dual (δ m S)
δ-dual (say out A v) (send B S) with ty≟ A B
... | yes′ refl = keep-dual (fits v) S
... | no′ _ = refl
δ-dual (say inn A v) (recv B S) with ty≟ A B
... | yes′ refl = keep-dual (fits v) S
... | no′ _ = refl
δ-dual (sel out b) (choose S T) = pick-dual b S T
δ-dual (sel inn b) (branch S T) = pick-dual b S T
δ-dual (say out A v) end = refl
δ-dual (say out A v) (recv _ _) = refl
δ-dual (say out A v) (dsend _ _ _) = refl
δ-dual (say out A v) (drecv _ _ _) = refl
δ-dual (say out A v) (esend _ _ _) = refl
δ-dual (say out A v) (erecv _ _ _) = refl
δ-dual (say out A v) (isend _ _ _) = refl
δ-dual (say out A v) (irecv _ _ _) = refl
δ-dual (say out A v) (choose _ _) = refl
δ-dual (say out A v) (branch _ _) = refl
δ-dual (say out A v) (pcase _ _) = refl
δ-dual (say inn A v) end = refl
δ-dual (say inn A v) (send _ _) = refl
δ-dual (say inn A v) (dsend _ _ _) = refl
δ-dual (say inn A v) (drecv _ _ _) = refl
δ-dual (say inn A v) (esend _ _ _) = refl
δ-dual (say inn A v) (erecv _ _ _) = refl
δ-dual (say inn A v) (isend _ _ _) = refl
δ-dual (say inn A v) (irecv _ _ _) = refl
δ-dual (say inn A v) (choose _ _) = refl
δ-dual (say inn A v) (branch _ _) = refl
δ-dual (say inn A v) (pcase _ _) = refl
δ-dual (sel out b) end = refl
δ-dual (sel out b) (send _ _) = refl
δ-dual (sel out b) (recv _ _) = refl
δ-dual (sel out b) (dsend _ _ _) = refl
δ-dual (sel out b) (drecv _ _ _) = refl
δ-dual (sel out b) (esend _ _ _) = refl
δ-dual (sel out b) (erecv _ _ _) = refl
δ-dual (sel out b) (isend _ _ _) = refl
δ-dual (sel out b) (irecv _ _ _) = refl
δ-dual (sel out b) (branch _ _) = refl
δ-dual (sel out b) (pcase _ _) = refl
δ-dual (sel inn b) end = refl
δ-dual (sel inn b) (send _ _) = refl
δ-dual (sel inn b) (recv _ _) = refl
δ-dual (sel inn b) (dsend _ _ _) = refl
δ-dual (sel inn b) (drecv _ _ _) = refl
δ-dual (sel inn b) (esend _ _ _) = refl
δ-dual (sel inn b) (erecv _ _ _) = refl
δ-dual (sel inn b) (isend _ _ _) = refl
δ-dual (sel inn b) (irecv _ _ _) = refl
δ-dual (sel inn b) (choose _ _) = refl
δ-dual (sel inn b) (pcase _ _) = refl


------------------------------------------------------------------------
-- Finitely many derivatives. Each derivative is strictly smaller, so
-- the derivatives of `S` by every word are at most `size S` protocols.
-- A case counts as one: it has no derivative in this fragment.
------------------------------------------------------------------------

size : Proto → ℕ
size end = 1
size (send _ S) = nsuc (size S)
size (recv _ S) = nsuc (size S)
size (dsend _ _ S) = nsuc (size S)
size (drecv _ _ S) = nsuc (size S)
size (esend _ _ S) = nsuc (size S)
size (erecv _ _ S) = nsuc (size S)
size (isend _ S T) = nsuc (size S + size T)
size (irecv _ S T) = nsuc (size S + size T)
size (choose S T) = nsuc (size S + size T)
size (branch S T) = nsuc (size S + size T)
size (pcase _ _) = 1

keep-just : ∀ {b S T} → keep b S ≡ just T → S ≡ T
keep-just {true} refl = refl
keep-just {false} ()

pick-smaller : ∀ b S T {U} → pick b S T ≡ just U → size U < nsuc (size S + size T)
pick-smaller b0 S T refl = s≤s (m≤m+n (size S) (size T))
pick-smaller b1 S T refl = s≤s (m≤n+m (size T) (size S))

δ-smaller : ∀ m S {T} → δ m S ≡ just T → size T < size S
δ-smaller (say out A v) (send B S) eq with ty≟ A B
δ-smaller (say out A v) (send B S) eq | yes′ refl with keep-just {fits v} eq
... | refl = ≤-refl
δ-smaller (say out A v) (send B S) () | no′ _
δ-smaller (say inn A v) (recv B S) eq with ty≟ A B
δ-smaller (say inn A v) (recv B S) eq | yes′ refl with keep-just {fits v} eq
... | refl = ≤-refl
δ-smaller (say inn A v) (recv B S) () | no′ _
δ-smaller (sel out b) (choose S T) eq = pick-smaller b S T eq
δ-smaller (sel inn b) (branch S T) eq = pick-smaller b S T eq
δ-smaller (say out A v) end ()
δ-smaller (say out A v) (recv _ _) ()
δ-smaller (say out A v) (dsend _ _ _) ()
δ-smaller (say out A v) (drecv _ _ _) ()
δ-smaller (say out A v) (esend _ _ _) ()
δ-smaller (say out A v) (erecv _ _ _) ()
δ-smaller (say out A v) (isend _ _ _) ()
δ-smaller (say out A v) (irecv _ _ _) ()
δ-smaller (say out A v) (choose _ _) ()
δ-smaller (say out A v) (branch _ _) ()
δ-smaller (say out A v) (pcase _ _) ()
δ-smaller (say inn A v) end ()
δ-smaller (say inn A v) (send _ _) ()
δ-smaller (say inn A v) (dsend _ _ _) ()
δ-smaller (say inn A v) (drecv _ _ _) ()
δ-smaller (say inn A v) (esend _ _ _) ()
δ-smaller (say inn A v) (erecv _ _ _) ()
δ-smaller (say inn A v) (isend _ _ _) ()
δ-smaller (say inn A v) (irecv _ _ _) ()
δ-smaller (say inn A v) (choose _ _) ()
δ-smaller (say inn A v) (branch _ _) ()
δ-smaller (say inn A v) (pcase _ _) ()
δ-smaller (sel out b) end ()
δ-smaller (sel out b) (send _ _) ()
δ-smaller (sel out b) (recv _ _) ()
δ-smaller (sel out b) (dsend _ _ _) ()
δ-smaller (sel out b) (drecv _ _ _) ()
δ-smaller (sel out b) (esend _ _ _) ()
δ-smaller (sel out b) (erecv _ _ _) ()
δ-smaller (sel out b) (isend _ _ _) ()
δ-smaller (sel out b) (irecv _ _ _) ()
δ-smaller (sel out b) (branch _ _) ()
δ-smaller (sel out b) (pcase _ _) ()
δ-smaller (sel inn b) end ()
δ-smaller (sel inn b) (send _ _) ()
δ-smaller (sel inn b) (recv _ _) ()
δ-smaller (sel inn b) (dsend _ _ _) ()
δ-smaller (sel inn b) (drecv _ _ _) ()
δ-smaller (sel inn b) (esend _ _ _) ()
δ-smaller (sel inn b) (erecv _ _ _) ()
δ-smaller (sel inn b) (isend _ _ _) ()
δ-smaller (sel inn b) (irecv _ _ _) ()
δ-smaller (sel inn b) (choose _ _) ()
δ-smaller (sel inn b) (pcase _ _) ()

