------------------------------------------------------------------------
-- The derivative of a protocol by one move.
--
-- `δ m S` is the protocol that remains after the move `m`, or nothing
-- when `S` does not allow `m`. It is Brzozowski's derivative, read on
-- the session fragment `Muro.Prefix` covers: end, send, recv, choose,
-- and branch. The derivative by a word is `δ*`.
--
-- `Leg` (Muro.Prefix) is the specification: a list of moves is a
-- legal prefix. A move is legal exactly when its derivative exists
-- and the rest of the word is legal at that derivative (`δ-sound`,
-- `δ-complete`). `legal⇔residual` packages the word form: `Leg ms S`
-- if and only if `Is-just (δ* ms S)`. `accept` is the derivative
-- test (`accept-δ*`), so `accept` is complete as well as sound
-- (`accept-complete`). The derivative commutes with `dual` when the
-- move changes direction (`δ-dual`). Each derivative is a strictly
-- smaller protocol (`δ-smaller`). The reachable residuals of `S`
-- are the list `residuals S`, of length at most `size S`
-- (`residual-len`, `δ*-closed`).
--
-- Recursion, a named continuation, a dependent payload, an evidence
-- bound, an indexed bit, and a case have no derivative here: those
-- protocols allow no move in this fragment, as in Muro.Prefix.
-- A guarded `rec` is `Muro.DerivRec`. `δ-smaller` stays in this
-- module: a jump back to `rec` is not a strictly smaller protocol.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.Deriv where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Empty using (⊥-elim)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (length-++)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing; is-just; Is-just; _>>=_)
  renaming (map to mapMaybe)
open import Data.Maybe.Relation.Unary.Any as MaybeAny using ()
open import Data.Nat.Base using (ℕ; _<_; _+_; _≤_; s≤s; z≤n) renaming (suc to nsuc)
open import Data.Nat.Properties using (m≤m+n; m≤n+m; ≤-refl; +-mono-≤)
open import Data.Product using (_×_; _,_; ∃)
open import Data.Unit.Base using (tt)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans)
open import Relation.Nullary.Decidable.Core using () renaming (yes to yes′; no to no′)

open import Muro.Session using (
  Proto; Val; fits; end; send; recv; dsend; drecv; esend; erecv;
  isend; irecv; choose; branch; pcase; bit; b0; b1; ty≟)
open import Muro.Prefix using (
  out; inn; Mv; say; sel; Leg; halt; go-send; go-recv;
  go-c0; go-c1; go-b0; go-b1; accept; accept-sound)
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
-- `δ-sound` is the direction from the residual.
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

is-just-true : ∀ {x : Maybe Proto} {y : Proto} → x ≡ just y → is-just x ≡ true
is-just-true refl = refl

-- A residual of the word is a legal prefix. This is `accept-δ*`
-- and `accept-sound`.
δ*-sound : ∀ {ms S T} → δ* ms S ≡ just T → Leg ms S
δ*-sound {ms} {S} eq =
  accept-sound ms S (trans (accept-δ* ms S) (is-just-true eq))

bind-just : ∀ {x : Maybe Proto} {y : Proto} {f : Proto → Maybe Proto} {z : Proto} →
  x ≡ just y → f y ≡ just z → (x >>= f) ≡ just z
bind-just refl q = q

δ-sound : ∀ {m ms S S′} → δ m S ≡ just S′ → Leg ms S′ → Leg (m ∷ ms) S
δ-sound {m} {ms} {S} {S′} eq l with leg-δ* l
... | T , eq′ = δ*-sound {m ∷ ms} {S} {T} (bind-just eq eq′)

Is-just⇒eq : ∀ {x : Maybe Proto} → Is-just x → ∃ λ y → x ≡ just y
Is-just⇒eq (MaybeAny.just {x = y} _) = y , refl

legal⇒residual : ∀ {ms S} → Leg ms S → Is-just (δ* ms S)
legal⇒residual l with leg-δ* l
... | T , eq rewrite eq = MaybeAny.just tt

residual⇒legal : ∀ {ms S} → Is-just (δ* ms S) → Leg ms S
residual⇒legal j with Is-just⇒eq j
... | T , eq = δ*-sound {T = T} eq

legal⇔residual : ∀ ms S → Leg ms S ⇔ Is-just (δ* ms S)
legal⇔residual _ _ = mk⇔ legal⇒residual residual⇒legal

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
-- Finitely many derivatives. Each one-move residual is strictly
-- smaller (`δ-smaller`). `residuals S` lists every protocol reachable
-- from `S` by `δ*`, including `S` itself, and `residual-len` says
-- that list has length at most `size S`. A case, and every form this
-- fragment does not step, counts as one: it has no derivative here.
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

∈-++ˡ : ∀ {x : Proto} {xs ys} → x ∈ xs → x ∈ (xs ++ ys)
∈-++ˡ (here e) = here e
∈-++ˡ (there p) = there (∈-++ˡ p)

∈-++ʳ : ∀ {x : Proto} xs {ys} → x ∈ ys → x ∈ (xs ++ ys)
∈-++ʳ [] p = p
∈-++ʳ (_ ∷ xs) p = there (∈-++ʳ xs p)

∈-++⁻′ : ∀ {x : Proto} xs {ys} → x ∈ (xs ++ ys) → (x ∈ xs) ⊎ (x ∈ ys)
∈-++⁻′ [] p = inj₂ p
∈-++⁻′ (_ ∷ xs) (here e) = inj₁ (here e)
∈-++⁻′ (_ ∷ xs) (there p) with ∈-++⁻′ xs p
... | inj₁ q = inj₁ (there q)
... | inj₂ q = inj₂ q

len-++-mono : ∀ {xs ys : List Proto} {m n} →
  length xs ≤ m → length ys ≤ n → length (xs ++ ys) ≤ m + n
len-++-mono {xs} {ys} le₁ le₂ rewrite length-++ xs {ys} = +-mono-≤ le₁ le₂

residuals : Proto → List Proto
residuals end = end ∷ []
residuals (send A S) = send A S ∷ residuals S
residuals (recv A S) = recv A S ∷ residuals S
residuals (dsend x A S) = dsend x A S ∷ []
residuals (drecv x A S) = drecv x A S ∷ []
residuals (esend x e S) = esend x e S ∷ []
residuals (erecv x e S) = erecv x e S ∷ []
residuals (isend x S T) = isend x S T ∷ []
residuals (irecv x S T) = irecv x S T ∷ []
residuals (choose S T) = choose S T ∷ residuals S ++ residuals T
residuals (branch S T) = branch S T ∷ residuals S ++ residuals T
residuals (pcase scrut arms) = pcase scrut arms ∷ []

∈-residuals-self : ∀ S → S ∈ residuals S
∈-residuals-self end = here refl
∈-residuals-self (send _ _) = here refl
∈-residuals-self (recv _ _) = here refl
∈-residuals-self (dsend _ _ _) = here refl
∈-residuals-self (drecv _ _ _) = here refl
∈-residuals-self (esend _ _ _) = here refl
∈-residuals-self (erecv _ _ _) = here refl
∈-residuals-self (isend _ _ _) = here refl
∈-residuals-self (irecv _ _ _) = here refl
∈-residuals-self (choose _ _) = here refl
∈-residuals-self (branch _ _) = here refl
∈-residuals-self (pcase _ _) = here refl

residual-len : ∀ S → length (residuals S) ≤ size S
residual-len end = ≤-refl
residual-len (send _ S) = s≤s (residual-len S)
residual-len (recv _ S) = s≤s (residual-len S)
residual-len (dsend _ _ _) = s≤s z≤n
residual-len (drecv _ _ _) = s≤s z≤n
residual-len (esend _ _ _) = s≤s z≤n
residual-len (erecv _ _ _) = s≤s z≤n
residual-len (isend _ _ _) = s≤s z≤n
residual-len (irecv _ _ _) = s≤s z≤n
residual-len (choose S T) = s≤s (len-++-mono {xs = residuals S} {ys = residuals T} (residual-len S) (residual-len T))
residual-len (branch S T) = s≤s (len-++-mono {xs = residuals S} {ys = residuals T} (residual-len S) (residual-len T))
residual-len (pcase _ _) = ≤-refl

∈-residuals-trans : ∀ S {S′ T} → S′ ∈ residuals S → T ∈ residuals S′ → T ∈ residuals S
∈-residuals-trans end (here refl) q = q
∈-residuals-trans end (there ())
∈-residuals-trans (send A S) (here refl) q = q
∈-residuals-trans (send A S) (there p) q = there (∈-residuals-trans S p q)
∈-residuals-trans (recv A S) (here refl) q = q
∈-residuals-trans (recv A S) (there p) q = there (∈-residuals-trans S p q)
∈-residuals-trans (dsend x A S) (here refl) q = q
∈-residuals-trans (dsend x A S) (there ())
∈-residuals-trans (drecv x A S) (here refl) q = q
∈-residuals-trans (drecv x A S) (there ())
∈-residuals-trans (esend x e S) (here refl) q = q
∈-residuals-trans (esend x e S) (there ())
∈-residuals-trans (erecv x e S) (here refl) q = q
∈-residuals-trans (erecv x e S) (there ())
∈-residuals-trans (isend x S T) (here refl) q = q
∈-residuals-trans (isend x S T) (there ())
∈-residuals-trans (irecv x S T) (here refl) q = q
∈-residuals-trans (irecv x S T) (there ())
∈-residuals-trans (choose S T) (here refl) q = q
∈-residuals-trans (choose S T) (there p) q with ∈-++⁻′ (residuals S) p
... | inj₁ pS = there (∈-++ˡ (∈-residuals-trans S pS q))
... | inj₂ pT = there (∈-++ʳ (residuals S) (∈-residuals-trans T pT q))
∈-residuals-trans (branch S T) (here refl) q = q
∈-residuals-trans (branch S T) (there p) q with ∈-++⁻′ (residuals S) p
... | inj₁ pS = there (∈-++ˡ (∈-residuals-trans S pS q))
... | inj₂ pT = there (∈-++ʳ (residuals S) (∈-residuals-trans T pT q))
∈-residuals-trans (pcase scrut arms) (here refl) q = q
∈-residuals-trans (pcase scrut arms) (there ())

pick-closed : ∀ b S T {U} → pick b S T ≡ just U → U ∈ residuals S ++ residuals T
pick-closed b0 S T refl = ∈-++ˡ (∈-residuals-self S)
pick-closed b1 S T refl = ∈-++ʳ (residuals S) (∈-residuals-self T)

δ-closed : ∀ m S {T} → δ m S ≡ just T → T ∈ residuals S
δ-closed (say out A v) (send B S) eq with ty≟ A B
δ-closed (say out A v) (send B S) eq | yes′ refl with keep-just {fits v} eq
... | refl = there (∈-residuals-self S)
δ-closed (say out A v) (send B S) () | no′ _
δ-closed (say inn A v) (recv B S) eq with ty≟ A B
δ-closed (say inn A v) (recv B S) eq | yes′ refl with keep-just {fits v} eq
... | refl = there (∈-residuals-self S)
δ-closed (say inn A v) (recv B S) () | no′ _
δ-closed (sel out b) (choose S T) eq = there (pick-closed b S T eq)
δ-closed (sel inn b) (branch S T) eq = there (pick-closed b S T eq)
δ-closed (say out A v) end ()
δ-closed (say out A v) (recv _ _) ()
δ-closed (say out A v) (dsend _ _ _) ()
δ-closed (say out A v) (drecv _ _ _) ()
δ-closed (say out A v) (esend _ _ _) ()
δ-closed (say out A v) (erecv _ _ _) ()
δ-closed (say out A v) (isend _ _ _) ()
δ-closed (say out A v) (irecv _ _ _) ()
δ-closed (say out A v) (choose _ _) ()
δ-closed (say out A v) (branch _ _) ()
δ-closed (say out A v) (pcase _ _) ()
δ-closed (say inn A v) end ()
δ-closed (say inn A v) (send _ _) ()
δ-closed (say inn A v) (dsend _ _ _) ()
δ-closed (say inn A v) (drecv _ _ _) ()
δ-closed (say inn A v) (esend _ _ _) ()
δ-closed (say inn A v) (erecv _ _ _) ()
δ-closed (say inn A v) (isend _ _ _) ()
δ-closed (say inn A v) (irecv _ _ _) ()
δ-closed (say inn A v) (choose _ _) ()
δ-closed (say inn A v) (branch _ _) ()
δ-closed (say inn A v) (pcase _ _) ()
δ-closed (sel out b) end ()
δ-closed (sel out b) (send _ _) ()
δ-closed (sel out b) (recv _ _) ()
δ-closed (sel out b) (dsend _ _ _) ()
δ-closed (sel out b) (drecv _ _ _) ()
δ-closed (sel out b) (esend _ _ _) ()
δ-closed (sel out b) (erecv _ _ _) ()
δ-closed (sel out b) (isend _ _ _) ()
δ-closed (sel out b) (irecv _ _ _) ()
δ-closed (sel out b) (branch _ _) ()
δ-closed (sel out b) (pcase _ _) ()
δ-closed (sel inn b) end ()
δ-closed (sel inn b) (send _ _) ()
δ-closed (sel inn b) (recv _ _) ()
δ-closed (sel inn b) (dsend _ _ _) ()
δ-closed (sel inn b) (drecv _ _ _) ()
δ-closed (sel inn b) (esend _ _ _) ()
δ-closed (sel inn b) (erecv _ _ _) ()
δ-closed (sel inn b) (isend _ _ _) ()
δ-closed (sel inn b) (irecv _ _ _) ()
δ-closed (sel inn b) (choose _ _) ()
δ-closed (sel inn b) (pcase _ _) ()

δ*-closed : ∀ ms S {T} → δ* ms S ≡ just T → T ∈ residuals S
δ*-closed [] S refl = ∈-residuals-self S
δ*-closed (m ∷ ms) S eq with δ m S in e
δ*-closed (m ∷ ms) S () | nothing
δ*-closed (m ∷ ms) S eq | just S′ =
  ∈-residuals-trans S (δ-closed m S e) (δ*-closed ms S′ eq)

