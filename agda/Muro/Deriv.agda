------------------------------------------------------------------------
-- The derivative of a finite protocol by one move.
--
-- `δ m S` is the protocol that remains after the move `m`, or nothing
-- when `S` does not allow `m`. It is Brzozowski's derivative on every
-- constructor of `Muro.Session.Proto`: `end`, `send`, `recv`,
-- `choose`, `branch`, a dependent payload, an evidence bound, an
-- indexed bit, and `pcase`. The derivative by a word is `δ*`.
--
-- A dependent `Nat` instantiates later vector lengths and evidence
-- bounds that name it. An evidence step requires a closed numeral
-- bound and a value at most that bound. An indexed bit steps on `b0`
-- to the left arm and on `b1` to the right arm. An immediate
-- `pcase (byVal _)` resolves as part of the exchange that bound the
-- scrutinee. A bare `pcase`, and a `byRun` or `bySplit` continuation,
-- allow no move.
--
-- `Leg` (Muro.Prefix) is the specification. A move is legal exactly
-- when its derivative exists and the rest of the word is legal at
-- that derivative (`δ-sound`, `δ-complete`). `legal⇔residual`
-- packages the word form: `Leg ms S` if and only if
-- `Is-just (δ* ms S)`. `δ*-++` is the word homomorphism and
-- `leg-prefix` proves legal prefixes are prefix-closed. `accept` is
-- the derivative test (`accept-δ*`), so `accept` is complete as well
-- as sound (`accept-complete`). The derivative commutes with `dual`
-- on one move (`δ-dual`) and on words (`δ*-dual`, `accept-dual`,
-- `leg-dual`, `leg-dual⇔`).
--
-- Each one-step residual is strictly smaller (`δ-smaller`): it is an
-- index instantiation of a strict syntactic position. `positions S`
-- lists those positions, including `S`, and `residual-len` says that
-- list has length at most `size S`. `δ*-closed` says a derivative by
-- a word is an index instantiation of one position. A dependent `Nat`
-- has one syntactic continuation and one residual per numeral, so the
-- closure is not a finite list of concrete protocols.
--
-- Guarded recursion stays in `Muro.DerivRec`. A jump back to `rec` is
-- not a strictly smaller protocol. `embed` in `Muro.DerivAdeq` embeds
-- every constructor of `Proto` into `∞Proto` and `prefix⇔∞` proves
-- `Leg ms S ⇔ Leg∞ ms (embed S)` for every finite `S`. The Elixir
-- checker does not compute this derivative, and it does not
-- instantiate a received name into a later evidence bound.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.Deriv where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Empty using (⊥-elim)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (length-++)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing; is-just; Is-just; _>>=_)
  renaming (map to mapMaybe)
open import Data.Maybe.Relation.Unary.Any as MaybeAny using ()
open import Data.Nat.Base using (ℕ; _<_; _+_; _≤_; s≤s; z≤n)
  renaming (zero to nzero; suc to nsuc)
open import Data.Nat.Properties using (
  m≤m+n; m≤n+m; ≤-refl; ≤-trans; +-mono-≤; n≤1+n)
  renaming (_≤?_ to _≤?ℕ_)
open import Data.Nat.Show using (show)
open import Data.Product using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.String.Base using (String)
open import Data.String.Properties using () renaming (_≟_ to _≟s_)
open import Data.Unit.Base using (tt)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary.Decidable.Core using () renaming (yes to yes′; no to no′)
open import Relation.Nullary.Negation using (¬_)

open import Muro.Session using (
  Proto; Ty; Val; NExp; nlit; nvar; fits; toℕ; valCtor;
  end; send; recv; dsend; drecv; esend; erecv;
  Scrut; byVal; byRun; bySplit;
  isend; irecv; choose; branch; pcase;
  nat; bit; unit; pair; vec; dat; b0; b1; ty≟;
  zero; suc; tt; con; Spine; snil)
  renaming (rec to trec)
open import Muro.Prefix using (
  out; inn; Mv; say; sel; Leg; halt;
  go-send; go-recv; go-dsend; go-drecv; go-esend; go-erecv;
  go-i0-out; go-i1-out; go-i0-inn; go-i1-inn;
  go-c0; go-c1; go-b0; go-b1; accept; accept-sound;
  CIdx; subProto; subProto-id; subProto-comp; subTy; subN; subArms; dropC;
  stepDep; stepDep-sub; afterLabel; afterNat; labelByVal;
  findArm; ArmAt; arm-here; arm-there;
  Landed; landed-same; landed-arm; afterLabel-landed; resolves-det;
  sizedProto; windowProto; caseProto; pieceTy; evCaseProto)
open import Muro.Dual using (dual; dualArms; dual-invol)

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
... | yes′ _ = keep (fits v) S
... | no′ _ = nothing
δ (say inn A v) (recv B S) with ty≟ A B
... | yes′ _ = keep (fits v) S
... | no′ _ = nothing
δ (sel out b) (choose S T) = pick b S T
δ (sel inn b) (branch S T) = pick b S T
δ (say out A v) (dsend x B S) with ty≟ A B
... | yes′ _ = keep (fits v) (stepDep x A v S)
... | no′ _ = nothing
δ (say inn A v) (drecv x B S) with ty≟ A B
... | yes′ _ = keep (fits v) (stepDep x A v S)
... | no′ _ = nothing
δ (say out A v) (esend x (nlit w) S) with ty≟ A nat
... | no′ _ = nothing
... | yes′ refl with toℕ v ≤?ℕ w
...   | no′ _ = nothing
...   | yes′ _ = just (afterNat x v S)
δ (say inn A v) (erecv x (nlit w) S) with ty≟ A nat
... | no′ _ = nothing
... | yes′ refl with toℕ v ≤?ℕ w
...   | no′ _ = nothing
...   | yes′ _ = just (afterNat x v S)
δ (say out A v) (isend _ S T) with ty≟ A bit
... | yes′ refl = pick v S T
... | no′ _ = nothing
δ (say inn A v) (irecv _ S T) with ty≟ A bit
... | yes′ refl = pick v S T
... | no′ _ = nothing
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
accept-δ* (say out A v ∷ ms) (dsend x B S) with ty≟ A B
... | yes′ refl = keep-acc (fits v) ms (stepDep x A v S) (accept-δ* ms (stepDep x A v S))
... | no′ _ = refl
accept-δ* (say inn A v ∷ ms) (drecv x B S) with ty≟ A B
... | yes′ refl = keep-acc (fits v) ms (stepDep x A v S) (accept-δ* ms (stepDep x A v S))
... | no′ _ = refl
accept-δ* (say out A v ∷ ms) (esend x (nlit w) S) with ty≟ A nat
... | no′ _ = refl
... | yes′ refl with toℕ v ≤?ℕ w
...   | no′ _ = refl
...   | yes′ _ = accept-δ* ms (afterNat x v S)
accept-δ* (say inn A v ∷ ms) (erecv x (nlit w) S) with ty≟ A nat
... | no′ _ = refl
... | yes′ refl with toℕ v ≤?ℕ w
...   | no′ _ = refl
...   | yes′ _ = accept-δ* ms (afterNat x v S)
accept-δ* (say out A v ∷ ms) (isend _ S T) with ty≟ A bit
... | no′ _ = refl
... | yes′ refl with v
... | b0 = accept-δ* ms S
... | b1 = accept-δ* ms T
accept-δ* (say inn A v ∷ ms) (irecv _ S T) with ty≟ A bit
... | no′ _ = refl
... | yes′ refl with v
... | b0 = accept-δ* ms S
... | b1 = accept-δ* ms T
accept-δ* (say out _ _ ∷ _) (esend _ (nvar _) _) = refl
accept-δ* (say inn _ _ ∷ _) (erecv _ (nvar _) _) = refl
accept-δ* (say out A v ∷ ms) end = refl
accept-δ* (say out A v ∷ ms) (recv _ _) = refl
accept-δ* (say out A v ∷ ms) (drecv _ _ _) = refl
accept-δ* (say out A v ∷ ms) (erecv _ _ _) = refl
accept-δ* (say out A v ∷ ms) (irecv _ _ _) = refl
accept-δ* (say out A v ∷ ms) (choose _ _) = refl
accept-δ* (say out A v ∷ ms) (branch _ _) = refl
accept-δ* (say out A v ∷ ms) (pcase _ _) = refl
accept-δ* (say inn A v ∷ ms) end = refl
accept-δ* (say inn A v ∷ ms) (send _ _) = refl
accept-δ* (say inn A v ∷ ms) (dsend _ _ _) = refl
accept-δ* (say inn A v ∷ ms) (esend _ _ _) = refl
accept-δ* (say inn A v ∷ ms) (isend _ _ _) = refl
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
... | yes′ _ = S , keep-true S fv , l
... | no′ ¬eq = ⊥-elim (¬eq refl)
δ-complete (go-recv {A} {v} {_} {S} fv l) with ty≟ A A
... | yes′ _ = S , keep-true S fv , l
... | no′ ¬eq = ⊥-elim (¬eq refl)
δ-complete (go-c0 {_} {S} l) = S , refl , l
δ-complete (go-c1 {_} {_} {T} l) = T , refl , l
δ-complete (go-b0 {_} {S} l) = S , refl , l
δ-complete (go-b1 {_} {_} {T} l) = T , refl , l
δ-complete (go-dsend {A = A} {S′ = R} fv r l) with ty≟ A A
... | yes′ _ rewrite resolves-det r = R , keep-true R fv , l
... | no′ ¬eq = ⊥-elim (¬eq refl)
δ-complete (go-drecv {A = A} {S′ = R} fv r l) with ty≟ A A
... | yes′ _ rewrite resolves-det r = R , keep-true R fv , l
... | no′ ¬eq = ⊥-elim (¬eq refl)
δ-complete (go-esend {w = w} {v = v} {S′ = R} le r l) with ty≟ nat nat
... | no′ ¬eq = ⊥-elim (¬eq refl)
... | yes′ refl with toℕ v ≤?ℕ w
...   | no′ ¬le = ⊥-elim (¬le le)
...   | yes′ _ rewrite resolves-det r = R , refl , l
δ-complete (go-erecv {w = w} {v = v} {S′ = R} le r l) with ty≟ nat nat
... | no′ ¬eq = ⊥-elim (¬eq refl)
... | yes′ refl with toℕ v ≤?ℕ w
...   | no′ ¬le = ⊥-elim (¬le le)
...   | yes′ _ rewrite resolves-det r = R , refl , l
δ-complete (go-i0-out {S = S} l) with ty≟ bit bit
... | yes′ refl = S , refl , l
... | no′ ¬eq = ⊥-elim (¬eq refl)
δ-complete (go-i1-out {T = T} l) with ty≟ bit bit
... | yes′ refl = T , refl , l
... | no′ ¬eq = ⊥-elim (¬eq refl)
δ-complete (go-i0-inn {S = S} l) with ty≟ bit bit
... | yes′ refl = S , refl , l
... | no′ ¬eq = ⊥-elim (¬eq refl)
δ-complete (go-i1-inn {T = T} l) with ty≟ bit bit
... | yes′ refl = T , refl , l
... | no′ ¬eq = ⊥-elim (¬eq refl)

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

-- Word concatenation and prefix closure.
δ*-++ : ∀ ms₁ ms₂ S → δ* (ms₁ ++ ms₂) S ≡ (δ* ms₁ S >>= δ* ms₂)
δ*-++ [] _ _ = refl
δ*-++ (m ∷ ms₁) ms₂ S with δ m S
... | nothing = refl
... | just S′ = δ*-++ ms₁ ms₂ S′

bind-is-justˡ : ∀ (m : Maybe Proto) {f : Proto → Maybe Proto} {T} →
  (m >>= f) ≡ just T → ∃ λ S′ → m ≡ just S′
bind-is-justˡ (just S′) _ = S′ , refl
bind-is-justˡ nothing ()

leg-prefix : ∀ {ms₁ ms₂ S} → Leg (ms₁ ++ ms₂) S → Leg ms₁ S
leg-prefix {ms₁} {ms₂} {S} l with leg-δ* l
... | T , eq with bind-is-justˡ (δ* ms₁ S) (trans (sym (δ*-++ ms₁ ms₂ S)) eq)
... | _ , eq₁ = δ*-sound eq₁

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

-- `dual` commutes with index instantiation and with the label step.
-- The payload type is not dualised, so a closed `Nat` binding is the
-- same environment at both ends.

mutual
  dual-sub : ∀ ρ S → dual (subProto ρ S) ≡ subProto ρ (dual S)
  dual-sub _ end = refl
  dual-sub ρ (send A S) = cong (λ T → recv (subTy ρ A) T) (dual-sub ρ S)
  dual-sub ρ (recv A S) = cong (λ T → send (subTy ρ A) T) (dual-sub ρ S)
  dual-sub ρ (dsend y A S) = cong (λ T → drecv y (subTy ρ A) T) (dual-sub (dropC y ρ) S)
  dual-sub ρ (drecv y A S) = cong (λ T → dsend y (subTy ρ A) T) (dual-sub (dropC y ρ) S)
  dual-sub ρ (esend y e S) = cong (λ T → erecv y (subN ρ e) T) (dual-sub ρ S)
  dual-sub ρ (erecv y e S) = cong (λ T → esend y (subN ρ e) T) (dual-sub ρ S)
  dual-sub ρ (isend y S T) =
    cong₂ (irecv y) (dual-sub (dropC y ρ) S) (dual-sub (dropC y ρ) T)
  dual-sub ρ (irecv y S T) =
    cong₂ (isend y) (dual-sub (dropC y ρ) S) (dual-sub (dropC y ρ) T)
  dual-sub ρ (choose S T) = cong₂ branch (dual-sub ρ S) (dual-sub ρ T)
  dual-sub ρ (branch S T) = cong₂ choose (dual-sub ρ S) (dual-sub ρ T)
  dual-sub ρ (pcase scrut as) = cong (pcase scrut) (arms-comm ρ as)

  arms-comm : ∀ ρ as → dualArms (subArms ρ as) ≡ subArms ρ (dualArms as)
  arms-comm _ [] = refl
  arms-comm ρ ((c , S) ∷ as) =
    cong₂ (λ S′ as′ → (c , S′) ∷ as′) (dual-sub ρ S) (arms-comm ρ as)

mapDual : Maybe Proto → Maybe Proto
mapDual nothing = nothing
mapDual (just T) = just (dual T)

findArm-dual : ∀ c as → findArm c (dualArms as) ≡ mapDual (findArm c as)
findArm-dual _ [] = refl
findArm-dual c ((d , _) ∷ as) with c ≟s d
... | yes′ _ = refl
... | no′ _ = findArm-dual c as

dual-label : ∀ x mc y as →
  dual (labelByVal x mc y as) ≡ labelByVal x mc y (dualArms as)
dual-label _ nothing _ _ = refl
dual-label x (just c) y as with x ≟s y
... | no′ _ = refl
... | yes′ _ rewrite findArm-dual c as with findArm c as
... | just _ = refl
... | nothing = refl

dual-after : ∀ x mc S → dual (afterLabel x mc S) ≡ afterLabel x mc (dual S)
dual-after _ _ end = refl
dual-after _ _ (send _ _) = refl
dual-after _ _ (recv _ _) = refl
dual-after _ _ (dsend _ _ _) = refl
dual-after _ _ (drecv _ _ _) = refl
dual-after _ _ (esend _ _ _) = refl
dual-after _ _ (erecv _ _ _) = refl
dual-after _ _ (isend _ _ _) = refl
dual-after _ _ (irecv _ _ _) = refl
dual-after _ _ (choose _ _) = refl
dual-after _ _ (branch _ _) = refl
dual-after x mc (pcase (byVal y) as) = dual-label x mc y as
dual-after _ _ (pcase (byRun _ _ _) _) = refl
dual-after _ _ (pcase (bySplit _ _ _) _) = refl

dual-step : ∀ x A v S → dual (stepDep x A v S) ≡ stepDep x A v (dual S)
dual-step x nat v S =
  trans (dual-after x (valCtor v) (subProto ((x , toℕ v) ∷ []) S))
        (cong (afterLabel x (valCtor v)) (dual-sub ((x , toℕ v) ∷ []) S))
dual-step x bit v S = dual-after x (valCtor v) S
dual-step x unit v S = dual-after x (valCtor v) S
dual-step x (pair _ _) v S = dual-after x (valCtor v) S
dual-step x (trec _) v S = dual-after x (valCtor v) S
dual-step x (vec _ _) v S = dual-after x (valCtor v) S
dual-step x (dat _ _) v S = dual-after x (valCtor v) S

dual-afterNat : ∀ x v S → dual (afterNat x v S) ≡ afterNat x v (dual S)
dual-afterNat x v S = dual-after x (just (show (toℕ v))) S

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
δ-dual (say out A v) (dsend x B S) with ty≟ A B
... | yes′ refl rewrite sym (dual-step x A v S) = keep-dual (fits v) (stepDep x A v S)
... | no′ _ = refl
δ-dual (say out A v) (drecv _ _ _) = refl
δ-dual (say out A v) (esend x (nlit w) S) with ty≟ A nat
... | no′ _ = refl
... | yes′ refl with toℕ v ≤?ℕ w
...   | no′ _ = refl
...   | yes′ _ rewrite sym (dual-afterNat x v S) = refl
δ-dual (say out _ _) (esend _ (nvar _) _) = refl
δ-dual (say out A v) (erecv _ _ _) = refl
δ-dual (say out A v) (isend _ S T) with ty≟ A bit
... | yes′ refl = pick-dual v S T
... | no′ _ = refl
δ-dual (say out A v) (irecv _ _ _) = refl
δ-dual (say out A v) (choose _ _) = refl
δ-dual (say out A v) (branch _ _) = refl
δ-dual (say out A v) (pcase _ _) = refl
δ-dual (say inn A v) end = refl
δ-dual (say inn A v) (send _ _) = refl
δ-dual (say inn A v) (dsend _ _ _) = refl
δ-dual (say inn A v) (drecv x B S) with ty≟ A B
... | yes′ refl rewrite sym (dual-step x A v S) = keep-dual (fits v) (stepDep x A v S)
... | no′ _ = refl
δ-dual (say inn A v) (esend _ _ _) = refl
δ-dual (say inn A v) (erecv x (nlit w) S) with ty≟ A nat
... | no′ _ = refl
... | yes′ refl with toℕ v ≤?ℕ w
...   | no′ _ = refl
...   | yes′ _ rewrite sym (dual-afterNat x v S) = refl
δ-dual (say inn _ _) (erecv _ (nvar _) _) = refl
δ-dual (say inn A v) (isend _ _ _) = refl
δ-dual (say inn A v) (irecv _ S T) with ty≟ A bit
... | yes′ refl = pick-dual v S T
... | no′ _ = refl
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

-- Word-level duality for `δ*`, `accept`, and `Leg`.
δ*-dual : ∀ ms S → δ* (map flip ms) (dual S) ≡ mapMaybe dual (δ* ms S)
δ*-dual [] _ = refl
δ*-dual (m ∷ ms) S rewrite δ-dual m S with δ m S
... | nothing = refl
... | just S′ = δ*-dual ms S′

is-just-mapMaybe : ∀ (f : Proto → Proto) (m : Maybe Proto) →
  is-just (mapMaybe f m) ≡ is-just m
is-just-mapMaybe _ (just _) = refl
is-just-mapMaybe _ nothing = refl

accept-dual : ∀ ms S → accept (map flip ms) (dual S) ≡ accept ms S
accept-dual ms S =
  trans (accept-δ* (map flip ms) (dual S))
        (trans (cong is-just (δ*-dual ms S))
               (trans (is-just-mapMaybe dual (δ* ms S))
                      (sym (accept-δ* ms S))))

leg-dual : ∀ {ms S} → Leg ms S → Leg (map flip ms) (dual S)
leg-dual {ms} {S} l =
  accept-sound (map flip ms) (dual S)
    (trans (accept-dual ms S) (accept-complete l))

flip-invol : ∀ m → flip (flip m) ≡ m
flip-invol (say out _ _) = refl
flip-invol (say inn _ _) = refl
flip-invol (sel out _) = refl
flip-invol (sel inn _) = refl

map-flip-invol : ∀ ms → map flip (map flip ms) ≡ ms
map-flip-invol [] = refl
map-flip-invol (m ∷ ms) = cong₂ _∷_ (flip-invol m) (map-flip-invol ms)

leg-dual⁻ : ∀ {ms S} → Leg (map flip ms) (dual S) → Leg ms S
leg-dual⁻ {ms} {S} l =
  subst₂ Leg (map-flip-invol ms) (dual-invol S) (leg-dual l)

leg-dual⇔ : ∀ ms S → Leg ms S ⇔ Leg (map flip ms) (dual S)
leg-dual⇔ _ _ = mk⇔ leg-dual leg-dual⁻


------------------------------------------------------------------------
-- Syntactic positions. A one-step residual is an index instantiation
-- of a strict position (`δ-pos`), so it is strictly smaller
-- (`δ-smaller`). `positions S` lists every position, including `S`.
-- `residual-len` says that list has length at most `size S`.
-- `δ*-closed` says a derivative by a word is an instantiation of one
-- position. The environment is part of the residual: a dependent
-- `Nat` does not yield a finite list of concrete protocols.
------------------------------------------------------------------------

mutual
  sizeArms : List (String × Proto) → ℕ
  sizeArms [] = 0
  sizeArms ((_ , S) ∷ as) = size S + sizeArms as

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
  size (pcase _ as) = nsuc (sizeArms as)

mutual
  size-sub : ∀ ρ S → size (subProto ρ S) ≡ size S
  size-sub _ end = refl
  size-sub ρ (send _ S) = cong nsuc (size-sub ρ S)
  size-sub ρ (recv _ S) = cong nsuc (size-sub ρ S)
  size-sub ρ (dsend y _ S) = cong nsuc (size-sub (dropC y ρ) S)
  size-sub ρ (drecv y _ S) = cong nsuc (size-sub (dropC y ρ) S)
  size-sub ρ (esend _ _ S) = cong nsuc (size-sub ρ S)
  size-sub ρ (erecv _ _ S) = cong nsuc (size-sub ρ S)
  size-sub ρ (isend y S T) = cong₂ (λ m n → nsuc (m + n)) (size-sub (dropC y ρ) S) (size-sub (dropC y ρ) T)
  size-sub ρ (irecv y S T) = cong₂ (λ m n → nsuc (m + n)) (size-sub (dropC y ρ) S) (size-sub (dropC y ρ) T)
  size-sub ρ (choose S T) = cong₂ (λ m n → nsuc (m + n)) (size-sub ρ S) (size-sub ρ T)
  size-sub ρ (branch S T) = cong₂ (λ m n → nsuc (m + n)) (size-sub ρ S) (size-sub ρ T)
  size-sub ρ (pcase _ as) = cong nsuc (size-arms-sub ρ as)

  size-arms-sub : ∀ ρ as → sizeArms (subArms ρ as) ≡ sizeArms as
  size-arms-sub _ [] = refl
  size-arms-sub ρ ((_ , S) ∷ as) = cong₂ _+_ (size-sub ρ S) (size-arms-sub ρ as)

mutual
  below : Proto → List Proto
  below end = []
  below (send _ S) = positions S
  below (recv _ S) = positions S
  below (dsend _ _ S) = positions S
  below (drecv _ _ S) = positions S
  below (esend _ _ S) = positions S
  below (erecv _ _ S) = positions S
  below (isend _ S T) = positions S ++ positions T
  below (irecv _ S T) = positions S ++ positions T
  below (choose S T) = positions S ++ positions T
  below (branch S T) = positions S ++ positions T
  below (pcase _ as) = posArms as

  positions : Proto → List Proto
  positions S = S ∷ below S

  posArms : List (String × Proto) → List Proto
  posArms [] = []
  posArms ((_ , S) ∷ as) = positions S ++ posArms as

∈-self : ∀ S → S ∈ positions S
∈-self _ = here refl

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

mutual
  residual-len : ∀ S → length (positions S) ≤ size S
  residual-len end = s≤s z≤n
  residual-len (send _ S) = s≤s (residual-len S)
  residual-len (recv _ S) = s≤s (residual-len S)
  residual-len (dsend _ _ S) = s≤s (residual-len S)
  residual-len (drecv _ _ S) = s≤s (residual-len S)
  residual-len (esend _ _ S) = s≤s (residual-len S)
  residual-len (erecv _ _ S) = s≤s (residual-len S)
  residual-len (isend _ S T) =
    s≤s (len-++-mono {xs = positions S} {ys = positions T} (residual-len S) (residual-len T))
  residual-len (irecv _ S T) =
    s≤s (len-++-mono {xs = positions S} {ys = positions T} (residual-len S) (residual-len T))
  residual-len (choose S T) =
    s≤s (len-++-mono {xs = positions S} {ys = positions T} (residual-len S) (residual-len T))
  residual-len (branch S T) =
    s≤s (len-++-mono {xs = positions S} {ys = positions T} (residual-len S) (residual-len T))
  residual-len (pcase _ as) = s≤s (len-arms as)

  len-arms : ∀ as → length (posArms as) ≤ sizeArms as
  len-arms [] = z≤n
  len-arms ((_ , S) ∷ as) =
    len-++-mono {xs = positions S} {ys = posArms as} (residual-len S) (len-arms as)

arm-∈ : ∀ {c as T} → ArmAt c as T → T ∈ posArms as
arm-∈ (arm-here _) = here refl
arm-∈ (arm-there {y = P} _ h) = ∈-++ʳ (positions P) (arm-∈ h)

landed-∈ : ∀ {S T} → Landed S T → T ∈ positions S
landed-∈ landed-same = here refl
landed-∈ (landed-arm refl h) = there (arm-∈ h)

keep-just : ∀ {b S T} → keep b S ≡ just T → S ≡ T
keep-just {true} refl = refl
keep-just {false} ()

-- One derivative is an instantiation of a strict position.
δ-pos : ∀ m S {T} → δ m S ≡ just T →
  ∃ λ P → P ∈ below S × ∃ λ ρ → T ≡ subProto ρ P
δ-pos (say out A v) (send B S) eq with ty≟ A B
δ-pos (say out A v) (send B S) eq | yes′ refl with keep-just {fits v} eq
... | refl = S , ∈-self S , [] , sym (subProto-id S)
δ-pos (say out A v) (send B S) () | no′ _
δ-pos (say inn A v) (recv B S) eq with ty≟ A B
δ-pos (say inn A v) (recv B S) eq | yes′ refl with keep-just {fits v} eq
... | refl = S , ∈-self S , [] , sym (subProto-id S)
δ-pos (say inn A v) (recv B S) () | no′ _
δ-pos (say out A v) (dsend x B S) eq with ty≟ A B
δ-pos (say out A v) (dsend x B S) eq | yes′ refl with keep-just {fits v} eq
... | refl with stepDep-sub x A v S
... | ρ , seq =
  afterLabel x (valCtor v) S , landed-∈ (afterLabel-landed x (valCtor v) S) , ρ , seq
δ-pos (say out A v) (dsend x B S) () | no′ _
δ-pos (say inn A v) (drecv x B S) eq with ty≟ A B
δ-pos (say inn A v) (drecv x B S) eq | yes′ refl with keep-just {fits v} eq
... | refl with stepDep-sub x A v S
... | ρ , seq =
  afterLabel x (valCtor v) S , landed-∈ (afterLabel-landed x (valCtor v) S) , ρ , seq
δ-pos (say inn A v) (drecv x B S) () | no′ _
δ-pos (say out A v) (esend x (nlit w) S) eq with ty≟ A nat
δ-pos (say out A v) (esend x (nlit w) S) () | no′ _
δ-pos (say out A v) (esend x (nlit w) S) eq | yes′ refl with toℕ v ≤?ℕ w
δ-pos (say out A v) (esend x (nlit w) S) refl | yes′ refl | yes′ _ =
  afterNat x v S , landed-∈ (afterLabel-landed x (just (show (toℕ v))) S) , [] , sym (subProto-id (afterNat x v S))
δ-pos (say out A v) (esend x (nlit w) S) () | yes′ refl | no′ _
δ-pos (say inn A v) (erecv x (nlit w) S) eq with ty≟ A nat
δ-pos (say inn A v) (erecv x (nlit w) S) () | no′ _
δ-pos (say inn A v) (erecv x (nlit w) S) eq | yes′ refl with toℕ v ≤?ℕ w
δ-pos (say inn A v) (erecv x (nlit w) S) refl | yes′ refl | yes′ _ =
  afterNat x v S , landed-∈ (afterLabel-landed x (just (show (toℕ v))) S) , [] , sym (subProto-id (afterNat x v S))
δ-pos (say inn A v) (erecv x (nlit w) S) () | yes′ refl | no′ _
δ-pos (say out _ _) (esend _ (nvar _) _) ()
δ-pos (say inn _ _) (erecv _ (nvar _) _) ()
δ-pos (say out A v) (isend _ S T) eq with ty≟ A bit
δ-pos (say out A v) (isend _ S T) () | no′ _
δ-pos (say out A v) (isend _ S T) eq | yes′ refl with v
δ-pos (say out A v) (isend _ S T) refl | yes′ refl | b0 =
  S , ∈-++ˡ (∈-self S) , [] , sym (subProto-id S)
δ-pos (say out A v) (isend _ S T) refl | yes′ refl | b1 =
  T , ∈-++ʳ (positions S) (∈-self T) , [] , sym (subProto-id T)
δ-pos (say inn A v) (irecv _ S T) eq with ty≟ A bit
δ-pos (say inn A v) (irecv _ S T) () | no′ _
δ-pos (say inn A v) (irecv _ S T) eq | yes′ refl with v
δ-pos (say inn A v) (irecv _ S T) refl | yes′ refl | b0 =
  S , ∈-++ˡ (∈-self S) , [] , sym (subProto-id S)
δ-pos (say inn A v) (irecv _ S T) refl | yes′ refl | b1 =
  T , ∈-++ʳ (positions S) (∈-self T) , [] , sym (subProto-id T)
δ-pos (sel out b) (choose S T) eq with b
δ-pos (sel out _) (choose S _) refl | b0 =
  S , ∈-++ˡ (∈-self S) , [] , sym (subProto-id S)
δ-pos (sel out _) (choose _ T) refl | b1 =
  T , ∈-++ʳ (positions _) (∈-self T) , [] , sym (subProto-id T)
δ-pos (sel inn b) (branch S T) eq with b
δ-pos (sel inn _) (branch S _) refl | b0 =
  S , ∈-++ˡ (∈-self S) , [] , sym (subProto-id S)
δ-pos (sel inn _) (branch _ T) refl | b1 =
  T , ∈-++ʳ (positions _) (∈-self T) , [] , sym (subProto-id T)
δ-pos (say out _ _) end ()
δ-pos (say out _ _) (recv _ _) ()
δ-pos (say out _ _) (drecv _ _ _) ()
δ-pos (say out _ _) (erecv _ (nlit _) _) ()
δ-pos (say out _ _) (erecv _ (nvar _) _) ()
δ-pos (say out _ _) (irecv _ _ _) ()
δ-pos (say out _ _) (choose _ _) ()
δ-pos (say out _ _) (branch _ _) ()
δ-pos (say out _ _) (pcase _ _) ()
δ-pos (say inn _ _) end ()
δ-pos (say inn _ _) (send _ _) ()
δ-pos (say inn _ _) (dsend _ _ _) ()
δ-pos (say inn _ _) (esend _ (nlit _) _) ()
δ-pos (say inn _ _) (esend _ (nvar _) _) ()
δ-pos (say inn _ _) (isend _ _ _) ()
δ-pos (say inn _ _) (choose _ _) ()
δ-pos (say inn _ _) (branch _ _) ()
δ-pos (say inn _ _) (pcase _ _) ()
δ-pos (sel out _) end ()
δ-pos (sel out _) (send _ _) ()
δ-pos (sel out _) (recv _ _) ()
δ-pos (sel out _) (dsend _ _ _) ()
δ-pos (sel out _) (drecv _ _ _) ()
δ-pos (sel out _) (esend _ _ _) ()
δ-pos (sel out _) (erecv _ _ _) ()
δ-pos (sel out _) (isend _ _ _) ()
δ-pos (sel out _) (irecv _ _ _) ()
δ-pos (sel out _) (branch _ _) ()
δ-pos (sel out _) (pcase _ _) ()
δ-pos (sel inn _) end ()
δ-pos (sel inn _) (send _ _) ()
δ-pos (sel inn _) (recv _ _) ()
δ-pos (sel inn _) (dsend _ _ _) ()
δ-pos (sel inn _) (drecv _ _ _) ()
δ-pos (sel inn _) (esend _ _ _) ()
δ-pos (sel inn _) (erecv _ _ _) ()
δ-pos (sel inn _) (isend _ _ _) ()
δ-pos (sel inn _) (irecv _ _ _) ()
δ-pos (sel inn _) (choose _ _) ()
δ-pos (sel inn _) (pcase _ _) ()

mutual
  pos-size : ∀ S {P} → P ∈ positions S → size P ≤ size S
  pos-size S (here refl) = ≤-refl
  pos-size end (there ())
  pos-size (send _ S) (there p) = ≤-trans (pos-size S p) (n≤1+n (size S))
  pos-size (recv _ S) (there p) = ≤-trans (pos-size S p) (n≤1+n (size S))
  pos-size (dsend _ _ S) (there p) = ≤-trans (pos-size S p) (n≤1+n (size S))
  pos-size (drecv _ _ S) (there p) = ≤-trans (pos-size S p) (n≤1+n (size S))
  pos-size (esend _ _ S) (there p) = ≤-trans (pos-size S p) (n≤1+n (size S))
  pos-size (erecv _ _ S) (there p) = ≤-trans (pos-size S p) (n≤1+n (size S))
  pos-size (isend _ S T) (there p) with ∈-++⁻′ (positions S) p
  ... | inj₁ q = ≤-trans (pos-size S q) (≤-trans (m≤m+n (size S) (size T)) (n≤1+n _))
  ... | inj₂ q = ≤-trans (pos-size T q) (≤-trans (m≤n+m (size T) (size S)) (n≤1+n _))
  pos-size (irecv _ S T) (there p) with ∈-++⁻′ (positions S) p
  ... | inj₁ q = ≤-trans (pos-size S q) (≤-trans (m≤m+n (size S) (size T)) (n≤1+n _))
  ... | inj₂ q = ≤-trans (pos-size T q) (≤-trans (m≤n+m (size T) (size S)) (n≤1+n _))
  pos-size (choose S T) (there p) with ∈-++⁻′ (positions S) p
  ... | inj₁ q = ≤-trans (pos-size S q) (≤-trans (m≤m+n (size S) (size T)) (n≤1+n _))
  ... | inj₂ q = ≤-trans (pos-size T q) (≤-trans (m≤n+m (size T) (size S)) (n≤1+n _))
  pos-size (branch S T) (there p) with ∈-++⁻′ (positions S) p
  ... | inj₁ q = ≤-trans (pos-size S q) (≤-trans (m≤m+n (size S) (size T)) (n≤1+n _))
  ... | inj₂ q = ≤-trans (pos-size T q) (≤-trans (m≤n+m (size T) (size S)) (n≤1+n _))
  pos-size (pcase _ as) (there p) = ≤-trans (arms-size as p) (n≤1+n (sizeArms as))

  arms-size : ∀ as {P} → P ∈ posArms as → size P ≤ sizeArms as
  arms-size [] ()
  arms-size ((_ , S) ∷ as) p with ∈-++⁻′ (positions S) p
  ... | inj₁ q = ≤-trans (pos-size S q) (m≤m+n (size S) (sizeArms as))
  ... | inj₂ q = ≤-trans (arms-size as q) (m≤n+m (sizeArms as) (size S))

below-strict : ∀ {S P} → P ∈ below S → size P < size S
below-strict {end} ()
below-strict {send _ S} p = s≤s (pos-size S p)
below-strict {recv _ S} p = s≤s (pos-size S p)
below-strict {dsend _ _ S} p = s≤s (pos-size S p)
below-strict {drecv _ _ S} p = s≤s (pos-size S p)
below-strict {esend _ _ S} p = s≤s (pos-size S p)
below-strict {erecv _ _ S} p = s≤s (pos-size S p)
below-strict {isend _ S T} p with ∈-++⁻′ (positions S) p
... | inj₁ q = s≤s (≤-trans (pos-size S q) (m≤m+n (size S) (size T)))
... | inj₂ q = s≤s (≤-trans (pos-size T q) (m≤n+m (size T) (size S)))
below-strict {irecv _ S T} p with ∈-++⁻′ (positions S) p
... | inj₁ q = s≤s (≤-trans (pos-size S q) (m≤m+n (size S) (size T)))
... | inj₂ q = s≤s (≤-trans (pos-size T q) (m≤n+m (size T) (size S)))
below-strict {choose S T} p with ∈-++⁻′ (positions S) p
... | inj₁ q = s≤s (≤-trans (pos-size S q) (m≤m+n (size S) (size T)))
... | inj₂ q = s≤s (≤-trans (pos-size T q) (m≤n+m (size T) (size S)))
below-strict {branch S T} p with ∈-++⁻′ (positions S) p
... | inj₁ q = s≤s (≤-trans (pos-size S q) (m≤m+n (size S) (size T)))
... | inj₂ q = s≤s (≤-trans (pos-size T q) (m≤n+m (size T) (size S)))
below-strict {pcase _ as} p = s≤s (arms-size as p)

δ-smaller : ∀ m S {T} → δ m S ≡ just T → size T < size S
δ-smaller m S eq with δ-pos m S eq
... | P , bel , ρ , teq rewrite teq | size-sub ρ P = below-strict bel

mutual
  pos-trans : ∀ S {P Q} → P ∈ positions S → Q ∈ positions P → Q ∈ positions S
  pos-trans _ (here refl) q = q
  pos-trans end (there ())
  pos-trans (send _ S) (there p) q = there (pos-trans S p q)
  pos-trans (recv _ S) (there p) q = there (pos-trans S p q)
  pos-trans (dsend _ _ S) (there p) q = there (pos-trans S p q)
  pos-trans (drecv _ _ S) (there p) q = there (pos-trans S p q)
  pos-trans (esend _ _ S) (there p) q = there (pos-trans S p q)
  pos-trans (erecv _ _ S) (there p) q = there (pos-trans S p q)
  pos-trans (isend _ S T) (there p) q with ∈-++⁻′ (positions S) p
  ... | inj₁ pS = there (∈-++ˡ (pos-trans S pS q))
  ... | inj₂ pT = there (∈-++ʳ (positions S) (pos-trans T pT q))
  pos-trans (irecv _ S T) (there p) q with ∈-++⁻′ (positions S) p
  ... | inj₁ pS = there (∈-++ˡ (pos-trans S pS q))
  ... | inj₂ pT = there (∈-++ʳ (positions S) (pos-trans T pT q))
  pos-trans (choose S T) (there p) q with ∈-++⁻′ (positions S) p
  ... | inj₁ pS = there (∈-++ˡ (pos-trans S pS q))
  ... | inj₂ pT = there (∈-++ʳ (positions S) (pos-trans T pT q))
  pos-trans (branch S T) (there p) q with ∈-++⁻′ (positions S) p
  ... | inj₁ pS = there (∈-++ˡ (pos-trans S pS q))
  ... | inj₂ pT = there (∈-++ʳ (positions S) (pos-trans T pT q))
  pos-trans (pcase _ as) (there p) q = there (arms-trans as p q)

  arms-trans : ∀ as {P Q} → P ∈ posArms as → Q ∈ positions P → Q ∈ posArms as
  arms-trans [] ()
  arms-trans ((_ , S) ∷ as) p q with ∈-++⁻′ (positions S) p
  ... | inj₁ pS = ∈-++ˡ (pos-trans S pS q)
  ... | inj₂ pA = ∈-++ʳ (positions S) (arms-trans as pA q)

mutual
  positions-sub : ∀ ρ S {R} → R ∈ positions (subProto ρ S) →
    ∃ λ Q → Q ∈ positions S × ∃ λ ρ′ → R ≡ subProto ρ′ Q
  positions-sub ρ S (here eq) = S , here refl , ρ , eq
  positions-sub ρ end (there ())
  positions-sub ρ (send _ S) (there p) =
    let Q , mem , ρ′ , eq = positions-sub ρ S p
    in Q , there mem , ρ′ , eq
  positions-sub ρ (recv _ S) (there p) =
    let Q , mem , ρ′ , eq = positions-sub ρ S p
    in Q , there mem , ρ′ , eq
  positions-sub ρ (dsend y _ S) (there p) =
    let Q , mem , ρ′ , eq = positions-sub (dropC y ρ) S p
    in Q , there mem , ρ′ , eq
  positions-sub ρ (drecv y _ S) (there p) =
    let Q , mem , ρ′ , eq = positions-sub (dropC y ρ) S p
    in Q , there mem , ρ′ , eq
  positions-sub ρ (esend _ _ S) (there p) =
    let Q , mem , ρ′ , eq = positions-sub ρ S p
    in Q , there mem , ρ′ , eq
  positions-sub ρ (erecv _ _ S) (there p) =
    let Q , mem , ρ′ , eq = positions-sub ρ S p
    in Q , there mem , ρ′ , eq
  positions-sub ρ (isend y S T) (there p) with ∈-++⁻′ (positions (subProto (dropC y ρ) S)) p
  ... | inj₁ q =
    let Q , mem , ρ′ , eq = positions-sub (dropC y ρ) S q
    in Q , there (∈-++ˡ mem) , ρ′ , eq
  ... | inj₂ q =
    let Q , mem , ρ′ , eq = positions-sub (dropC y ρ) T q
    in Q , there (∈-++ʳ (positions S) mem) , ρ′ , eq
  positions-sub ρ (irecv y S T) (there p) with ∈-++⁻′ (positions (subProto (dropC y ρ) S)) p
  ... | inj₁ q =
    let Q , mem , ρ′ , eq = positions-sub (dropC y ρ) S q
    in Q , there (∈-++ˡ mem) , ρ′ , eq
  ... | inj₂ q =
    let Q , mem , ρ′ , eq = positions-sub (dropC y ρ) T q
    in Q , there (∈-++ʳ (positions S) mem) , ρ′ , eq
  positions-sub ρ (choose S T) (there p) with ∈-++⁻′ (positions (subProto ρ S)) p
  ... | inj₁ q =
    let Q , mem , ρ′ , eq = positions-sub ρ S q
    in Q , there (∈-++ˡ mem) , ρ′ , eq
  ... | inj₂ q =
    let Q , mem , ρ′ , eq = positions-sub ρ T q
    in Q , there (∈-++ʳ (positions S) mem) , ρ′ , eq
  positions-sub ρ (branch S T) (there p) with ∈-++⁻′ (positions (subProto ρ S)) p
  ... | inj₁ q =
    let Q , mem , ρ′ , eq = positions-sub ρ S q
    in Q , there (∈-++ˡ mem) , ρ′ , eq
  ... | inj₂ q =
    let Q , mem , ρ′ , eq = positions-sub ρ T q
    in Q , there (∈-++ʳ (positions S) mem) , ρ′ , eq
  positions-sub ρ (pcase _ as) (there p) =
    let Q , mem , ρ′ , eq = posArms-sub ρ as p
    in Q , there mem , ρ′ , eq

  posArms-sub : ∀ ρ as {R} → R ∈ posArms (subArms ρ as) →
    ∃ λ Q → Q ∈ posArms as × ∃ λ ρ′ → R ≡ subProto ρ′ Q
  posArms-sub _ [] ()
  posArms-sub ρ ((_ , S) ∷ as) p with ∈-++⁻′ (positions (subProto ρ S)) p
  ... | inj₁ q =
    let Q , mem , ρ′ , eq = positions-sub ρ S q
    in Q , ∈-++ˡ mem , ρ′ , eq
  ... | inj₂ q =
    let Q , mem , ρ′ , eq = posArms-sub ρ as q
    in Q , ∈-++ʳ (positions S) mem , ρ′ , eq

δ*-closed : ∀ ms S {T} → δ* ms S ≡ just T →
  ∃ λ P → P ∈ positions S × ∃ λ ρ → T ≡ subProto ρ P
δ*-closed [] S refl = S , here refl , [] , sym (subProto-id S)
δ*-closed (m ∷ ms) S eq with δ m S in e
δ*-closed (m ∷ ms) S () | nothing
δ*-closed (m ∷ ms) S eq | just S′ =
  Q0 , pos-trans S (there pmem) q0 , (ρ′ ++ σ) , goal
  where
  step = δ-pos m S e
  P = proj₁ step
  pmem = proj₁ (proj₂ step)
  ρ = proj₁ (proj₂ (proj₂ step))
  s≡ = proj₂ (proj₂ (proj₂ step))
  rest = δ*-closed ms S′ eq
  Q = proj₁ rest
  qmem = proj₁ (proj₂ rest)
  σ = proj₁ (proj₂ (proj₂ rest))
  t≡ = proj₂ (proj₂ (proj₂ rest))
  moved = positions-sub ρ P (subst (λ Z → Q ∈ positions Z) s≡ qmem)
  Q0 = proj₁ moved
  q0 = proj₁ (proj₂ moved)
  ρ′ = proj₁ (proj₂ (proj₂ moved))
  q≡ = proj₂ (proj₂ (proj₂ moved))
  goal = trans t≡ (trans (cong (subProto σ) q≡) (subProto-comp σ ρ′ Q0))

------------------------------------------------------------------------
-- The same words the specification accepts, read off `δ`.
------------------------------------------------------------------------

sized-δ :
  δ (say inn nat (suc (suc zero))) sizedProto
    ≡ just (send (vec nat (nlit (nsuc (nsuc nzero)))) end)
sized-δ = refl

window-δ :
  δ* (say inn nat (suc (suc zero)) ∷ say out nat (suc zero) ∷ []) windowProto
    ≡ just end
window-δ = refl

case-δ :
  δ (say inn pieceTy (con "req" snil)) caseProto
    ≡ just (send bit end)
case-δ = refl

ev-δ :
  δ (say inn nat (suc zero)) evCaseProto
    ≡ just (send unit end)
ev-δ = refl
