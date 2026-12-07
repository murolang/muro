------------------------------------------------------------------------
-- The derivative of a guarded recursive protocol, by one move.
--
-- Muro.Deriv is the finite fragment: end, send, recv, choose, and
-- branch, as protocols of Muro.Session.Proto. A loop is not a
-- smaller protocol. `rec X. send Nat X` steps back to itself, so
-- `δ-smaller` does not survive a jump back to `rec`. This module
-- does not change Proto and does not change those theorems.
--
-- The syntax is the guarded one Muro.Rec already elaborates.
-- `elabC` refuses `rec X. X` and a free name. What remains is a
-- finite tree of guarded heads, with a variable as an edge to the
-- node of its binder. `load` compiles that tree to a table of
-- slots. The state of `δ` is an index into the table. One move
-- reads the slot and lands on the continuation index. A variable's
-- index is the index reserved for its binder before the body was
-- compiled, so the jump is one unfolding of that guarded head.
--
-- The edge is the one elaboration recorded. What that edge denotes
-- is `Muro.DerivAdeq`. A variable in `Muro.Rec` restores the
-- mu-frame of its binder and drops frames the path pushed later.
-- The old jump kept the caller's environment. That is not
-- substitution of a mu-binder under a shadowed name. `compiled`
-- says every successful closed elaboration of the derivative
-- fragment denotes a node bisimilar to `unfold` of `cont`. The six
-- closed protocols are that theorem, including a jump out of a
-- fresh inner binding, two names on one node, and the rebinding
-- `shadowS`. A process variable restores the same way (`pcont`,
-- `shadow-proc`). An inert slot is not that unfolding.
--
-- Every index `δ*` returns is strictly below the length of the
-- table (`δ*-in`), so it is a member of the finite list `closure`
-- (`δ*-closed`). `closure` is computable: it is `below (length t)`.
-- `residual-len` says that list has the same length as the table.
-- Acceptance is `accept`, and `accept-δ*` says it is the derivative
-- test, so a word is legal exactly when its residual exists
-- (`legal⇔residual`).
--
-- A dependent send or receive, an evidence bound, an indexed bit,
-- and a case are one inert slot. They have no derivative here.
-- `dualSlot` leaves that slot inert, so `δ-dual` does not implement
-- the dual of those forms. The Elixir checker is not this theorem.
------------------------------------------------------------------------

{-# OPTIONS --safe --guardedness #-}

module Muro.DerivRec where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (length-++; length-map)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing; is-just; _>>=_)
  renaming (map to mapMaybe)
open import Data.Maybe using (Is-just)
open import Data.Maybe.Relation.Unary.Any as MaybeAny using ()
open import Data.Unit.Base using (tt)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; _+_; s≤s; z≤n)
open import Data.Nat.Properties using (
  ≤-refl; ≤-trans; ≤-pred; <⇒≤; n≤1+n; n<1+n; ≤∧≢⇒<;
  +-suc; +-identityʳ; _<?_; _≟_)
open import Data.Product using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.String.Base using (String)
open import Data.String.Properties using () renaming (_≟_ to _≟s_)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Nullary.Decidable.Core
  using () renaming (yes to yes′; no to no′)

open import Muro.Session using (
  Ty; Val; nat; bit; b0; b1; fits; ty≟)
  renaming (zero to vzero)
open import Muro.Prefix using (out; inn; Mv; say; sel)
open import Muro.Rec using (
  SExp; GExp; CExp; Elab; SCtx; Stat;
  end; send; recv; dsend; drecv; esend; erecv; isend; irecv;
  choose; branch; pcase; svar; mu;
  g-end; g-send; g-recv; g-dsend; g-drecv; g-esend; g-erecv;
  g-isend; g-irecv; g-choose; g-branch; g-case;
  c-emb; c-var; c-mu;
  good; bad-free; bad-unguarded;
  elabC; elabNest; elabArms;
  guard; find; ung; gua)

------------------------------------------------------------------------
-- One node is one guarded head. The numbers are continuation
-- indices into the same table. An inert node has no continuation:
-- this module gives it no derivative.
------------------------------------------------------------------------

data Slot : Set where
  s-end    : Slot
  s-send   : Ty → ℕ → Slot
  s-recv   : Ty → ℕ → Slot
  s-choose : ℕ → ℕ → Slot
  s-branch : ℕ → ℕ → Slot
  s-inert  : Slot

Table : Set
Table = List Slot

lookup : Table → ℕ → Maybe Slot
lookup [] _ = nothing
lookup (s ∷ _) zero = just s
lookup (_ ∷ t) (suc i) = lookup t i

lookup-< : ∀ t i s → lookup t i ≡ just s → i < length t
lookup-< (_ ∷ _) zero _ refl = s≤s z≤n
lookup-< (_ ∷ t) (suc i) s eq = s≤s (lookup-< t i s eq)
lookup-< [] _ _ ()

lookup-out : ∀ t j → ¬ (j < length t) → lookup t j ≡ nothing
lookup-out [] _ _ = refl
lookup-out (_ ∷ _) zero ¬p = ⊥-elim (¬p (s≤s z≤n))
lookup-out (_ ∷ t) (suc j) ¬p = lookup-out t j (λ q → ¬p (s≤s q))

------------------------------------------------------------------------
-- Landing. An index is a residual only when it is inside the table.
-- `below n` is 0 .. n-1, the finite closure of a table of that length.
------------------------------------------------------------------------

landN : ℕ → ℕ → Maybe ℕ
landN n j with j <? n
... | yes′ _ = just j
... | no′ _ = nothing

land : Table → ℕ → Maybe ℕ
land t j = landN (length t) j

land-yes : ∀ n j → j < n → landN n j ≡ just j
land-yes n j p with j <? n
... | yes′ _ = refl
... | no′ ¬p = ⊥-elim (¬p p)

land-no : ∀ n j → ¬ (j < n) → landN n j ≡ nothing
land-no n j ¬p with j <? n
... | yes′ p = ⊥-elim (¬p p)
... | no′ _ = refl

just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
just-inj refl = refl

nothing≢just : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
nothing≢just ()

-- `j` and `k` are not definitionally the same. Matching `refl`
-- makes Agda invert `length`, which is a `foldr`, until it gives up.
land-in : ∀ {t j k} → land t j ≡ just k → j < length t × k ≡ j
land-in {t} {j} {k} eq with j <? length t
... | yes′ p = p , sym (just-inj eq)
... | no′ _ = ⊥-elim (nothing≢just eq)

below : ℕ → List ℕ
below zero = []
below (suc n) = n ∷ below n

below-len : ∀ n → length (below n) ≡ n
below-len zero = refl
below-len (suc n) = cong suc (below-len n)

-- Membership in `below n` recurses on `n`. The index is the
-- upper bound, which shrinks in the unequal branch, so the walk
-- is structural and does not need a well-founded order.
∈-below : ∀ {m n} → m < n → m ∈ below n
∈-below {m} {n} p = mem n m p
  where
  mem : ∀ n m → m < n → m ∈ below n
  mem (suc n) m p with m ≟ n
  ... | yes′ refl = here refl
  ... | no′ ¬eq = there (mem n m (≤∧≢⇒< (≤-pred p) ¬eq))
  mem zero _ ()

closure : Table → List ℕ
closure t = below (length t)

residual-len : ∀ t → length (closure t) ≡ length t
residual-len t = below-len (length t)

------------------------------------------------------------------------
-- One move. `keep` demands that the payload fits. A label selects
-- the arm the slot stores. Anything else, including an inert slot,
-- has no derivative.
------------------------------------------------------------------------

keep : Bool → Maybe ℕ → Maybe ℕ
keep true m = m
keep false _ = nothing

step : Table → Mv → Slot → Maybe ℕ
step t (say out A v) (s-send B j) with ty≟ A B
... | yes′ refl = keep (fits v) (land t j)
... | no′ _ = nothing
step t (say inn A v) (s-recv B j) with ty≟ A B
... | yes′ refl = keep (fits v) (land t j)
... | no′ _ = nothing
step t (sel out b0) (s-choose j _) = land t j
step t (sel out b1) (s-choose _ k) = land t k
step t (sel inn b0) (s-branch j _) = land t j
step t (sel inn b1) (s-branch _ k) = land t k
step _ _ _ = nothing

fromSlot : ∀ {A : Set} → Maybe Slot → (Slot → A) → A → A
fromSlot (just s) f _ = f s
fromSlot nothing _ e = e

δ : Table → Mv → ℕ → Maybe ℕ
δ t m i = fromSlot (lookup t i) (step t m) nothing

-- An index outside the table has no derivative, at any move.
δ-out : ∀ t m j → ¬ (j < length t) → δ t m j ≡ nothing
δ-out t m j ¬p rewrite lookup-out t j ¬p = refl

δ* : Table → List Mv → ℕ → Maybe ℕ
δ* t [] i = land t i
δ* t (m ∷ ms) i = δ t m i >>= δ* t ms

δ*-out : ∀ t ms j → ¬ (j < length t) → δ* t ms j ≡ nothing
δ*-out t [] j ¬p = land-no (length t) j ¬p
δ*-out t (m ∷ ms) j ¬p rewrite δ-out t m j ¬p = refl

-- The continuation a legal move names. A variable edge is the
-- binder's node, so this is one unfolding of the guarded head.
δ-send : ∀ t A v i j →
  lookup t i ≡ just (s-send A j) →
  fits v ≡ true →
  δ t (say out A v) i ≡ land t j
δ-send t A v i j eq fv rewrite eq with ty≟ A A
... | yes′ refl rewrite fv = refl
... | no′ ¬eq = ⊥-elim (¬eq refl)

δ-recv : ∀ t A v i j →
  lookup t i ≡ just (s-recv A j) →
  fits v ≡ true →
  δ t (say inn A v) i ≡ land t j
δ-recv t A v i j eq fv rewrite eq with ty≟ A A
... | yes′ refl rewrite fv = refl
... | no′ ¬eq = ⊥-elim (¬eq refl)

δ-c0 : ∀ t i j k → lookup t i ≡ just (s-choose j k) →
  δ t (sel out b0) i ≡ land t j
δ-c0 t i j k eq rewrite eq = refl

δ-c1 : ∀ t i j k → lookup t i ≡ just (s-choose j k) →
  δ t (sel out b1) i ≡ land t k
δ-c1 t i j k eq rewrite eq = refl

δ-b0 : ∀ t i j k → lookup t i ≡ just (s-branch j k) →
  δ t (sel inn b0) i ≡ land t j
δ-b0 t i j k eq rewrite eq = refl

δ-b1 : ∀ t i j k → lookup t i ≡ just (s-branch j k) →
  δ t (sel inn b1) i ≡ land t k
δ-b1 t i j k eq rewrite eq = refl

------------------------------------------------------------------------
-- `Leg t ms i` is a derivation that `ms` is a legal prefix from
-- node `i`. The empty list stops only at a node that exists. A
-- later constructor consumes one move and continues at the index
-- that move selects. A word may return to a node it has left.
------------------------------------------------------------------------

data Leg (t : Table) : List Mv → ℕ → Set where
  halt : ∀ {i} → i < length t → Leg t [] i

  go-send : ∀ {A v ms i j} →
    lookup t i ≡ just (s-send A j) →
    fits v ≡ true →
    Leg t ms j →
    Leg t (say out A v ∷ ms) i

  go-recv : ∀ {A v ms i j} →
    lookup t i ≡ just (s-recv A j) →
    fits v ≡ true →
    Leg t ms j →
    Leg t (say inn A v ∷ ms) i

  go-c0 : ∀ {ms i j k} →
    lookup t i ≡ just (s-choose j k) →
    Leg t ms j →
    Leg t (sel out b0 ∷ ms) i

  go-c1 : ∀ {ms i j k} →
    lookup t i ≡ just (s-choose j k) →
    Leg t ms k →
    Leg t (sel out b1 ∷ ms) i

  go-b0 : ∀ {ms i j k} →
    lookup t i ≡ just (s-branch j k) →
    Leg t ms j →
    Leg t (sel inn b0 ∷ ms) i

  go-b1 : ∀ {ms i j k} →
    lookup t i ≡ just (s-branch j k) →
    Leg t ms k →
    Leg t (sel inn b1 ∷ ms) i

leg-in : ∀ {t ms i} → Leg t ms i → i < length t
leg-in (halt p) = p
leg-in {t} (go-send {i = i} lk _ _) = lookup-< t i _ lk
leg-in {t} (go-recv {i = i} lk _ _) = lookup-< t i _ lk
leg-in {t} (go-c0 {i = i} lk _) = lookup-< t i _ lk
leg-in {t} (go-c1 {i = i} lk _) = lookup-< t i _ lk
leg-in {t} (go-b0 {i = i} lk _) = lookup-< t i _ lk
leg-in {t} (go-b1 {i = i} lk _) = lookup-< t i _ lk

------------------------------------------------------------------------
-- `accept` decides `Leg`. The empty word is accepted at an index
-- inside the table. A move is accepted when the slot allows it and
-- the rest of the word is accepted at the continuation.
------------------------------------------------------------------------

accept : Table → List Mv → ℕ → Bool
accept t [] i = is-just (land t i)
accept t (say out A v ∷ ms) i with lookup t i
accept t (say out A v ∷ ms) i | just (s-send B j) with ty≟ A B
accept t (say out A v ∷ ms) i | just (s-send B j) | yes′ refl =
  fits v ∧ accept t ms j
accept t (say out A v ∷ ms) i | just (s-send B j) | no′ _ = false
accept t (say out A v ∷ ms) i | just s-end = false
accept t (say out A v ∷ ms) i | just (s-recv _ _) = false
accept t (say out A v ∷ ms) i | just (s-choose _ _) = false
accept t (say out A v ∷ ms) i | just (s-branch _ _) = false
accept t (say out A v ∷ ms) i | just s-inert = false
accept t (say out A v ∷ ms) i | nothing = false
accept t (say inn A v ∷ ms) i with lookup t i
accept t (say inn A v ∷ ms) i | just (s-recv B j) with ty≟ A B
accept t (say inn A v ∷ ms) i | just (s-recv B j) | yes′ refl =
  fits v ∧ accept t ms j
accept t (say inn A v ∷ ms) i | just (s-recv B j) | no′ _ = false
accept t (say inn A v ∷ ms) i | just s-end = false
accept t (say inn A v ∷ ms) i | just (s-send _ _) = false
accept t (say inn A v ∷ ms) i | just (s-choose _ _) = false
accept t (say inn A v ∷ ms) i | just (s-branch _ _) = false
accept t (say inn A v ∷ ms) i | just s-inert = false
accept t (say inn A v ∷ ms) i | nothing = false
accept t (sel out b0 ∷ ms) i with lookup t i
accept t (sel out b0 ∷ ms) i | just (s-choose j _) = accept t ms j
accept t (sel out b0 ∷ ms) i | just s-end = false
accept t (sel out b0 ∷ ms) i | just (s-send _ _) = false
accept t (sel out b0 ∷ ms) i | just (s-recv _ _) = false
accept t (sel out b0 ∷ ms) i | just (s-branch _ _) = false
accept t (sel out b0 ∷ ms) i | just s-inert = false
accept t (sel out b0 ∷ ms) i | nothing = false
accept t (sel out b1 ∷ ms) i with lookup t i
accept t (sel out b1 ∷ ms) i | just (s-choose _ k) = accept t ms k
accept t (sel out b1 ∷ ms) i | just s-end = false
accept t (sel out b1 ∷ ms) i | just (s-send _ _) = false
accept t (sel out b1 ∷ ms) i | just (s-recv _ _) = false
accept t (sel out b1 ∷ ms) i | just (s-branch _ _) = false
accept t (sel out b1 ∷ ms) i | just s-inert = false
accept t (sel out b1 ∷ ms) i | nothing = false
accept t (sel inn b0 ∷ ms) i with lookup t i
accept t (sel inn b0 ∷ ms) i | just (s-branch j _) = accept t ms j
accept t (sel inn b0 ∷ ms) i | just s-end = false
accept t (sel inn b0 ∷ ms) i | just (s-send _ _) = false
accept t (sel inn b0 ∷ ms) i | just (s-recv _ _) = false
accept t (sel inn b0 ∷ ms) i | just (s-choose _ _) = false
accept t (sel inn b0 ∷ ms) i | just s-inert = false
accept t (sel inn b0 ∷ ms) i | nothing = false
accept t (sel inn b1 ∷ ms) i with lookup t i
accept t (sel inn b1 ∷ ms) i | just (s-branch _ k) = accept t ms k
accept t (sel inn b1 ∷ ms) i | just s-end = false
accept t (sel inn b1 ∷ ms) i | just (s-send _ _) = false
accept t (sel inn b1 ∷ ms) i | just (s-recv _ _) = false
accept t (sel inn b1 ∷ ms) i | just (s-choose _ _) = false
accept t (sel inn b1 ∷ ms) i | just s-inert = false
accept t (sel inn b1 ∷ ms) i | nothing = false

∧-true : ∀ {a b} → a ∧ b ≡ true → a ≡ true × b ≡ true
∧-true {true} {b} eq = refl , eq
∧-true {false} {_} ()

land-true : ∀ t i → is-just (land t i) ≡ true → i < length t
land-true t i eq with i <? length t
land-true t i refl | yes′ p = p
land-true t i () | no′ _

-- The rest of the word, read through `land`. Out of range, both
-- sides are false: `δ*` of an index outside the table is nothing.
land-acc : ∀ t j ms →
  accept t ms j ≡ is-just (δ* t ms j) →
  accept t ms j ≡ is-just (land t j >>= δ* t ms)
land-acc t j ms ih with j <? length t
land-acc t j ms ih | yes′ _ = ih
land-acc t j ms ih | no′ ¬p rewrite ih | δ*-out t ms j ¬p = refl

and-land : ∀ t b j ms →
  accept t ms j ≡ is-just (δ* t ms j) →
  (b ∧ accept t ms j) ≡ is-just (keep b (land t j) >>= δ* t ms)
and-land t true j ms ih = land-acc t j ms ih
and-land t false j ms ih = refl

accept-δ* : ∀ t ms i → accept t ms i ≡ is-just (δ* t ms i)
accept-δ* t [] i = refl
accept-δ* t (say out A v ∷ ms) i with lookup t i
accept-δ* t (say out A v ∷ ms) i | just (s-send B j) with ty≟ A B
accept-δ* t (say out A v ∷ ms) i | just (s-send B j) | yes′ refl =
  and-land t (fits v) j ms (accept-δ* t ms j)
accept-δ* t (say out A v ∷ ms) i | just (s-send B j) | no′ _ = refl
accept-δ* t (say out A v ∷ ms) i | just s-end = refl
accept-δ* t (say out A v ∷ ms) i | just (s-recv _ _) = refl
accept-δ* t (say out A v ∷ ms) i | just (s-choose _ _) = refl
accept-δ* t (say out A v ∷ ms) i | just (s-branch _ _) = refl
accept-δ* t (say out A v ∷ ms) i | just s-inert = refl
accept-δ* t (say out A v ∷ ms) i | nothing = refl
accept-δ* t (say inn A v ∷ ms) i with lookup t i
accept-δ* t (say inn A v ∷ ms) i | just (s-recv B j) with ty≟ A B
accept-δ* t (say inn A v ∷ ms) i | just (s-recv B j) | yes′ refl =
  and-land t (fits v) j ms (accept-δ* t ms j)
accept-δ* t (say inn A v ∷ ms) i | just (s-recv B j) | no′ _ = refl
accept-δ* t (say inn A v ∷ ms) i | just s-end = refl
accept-δ* t (say inn A v ∷ ms) i | just (s-send _ _) = refl
accept-δ* t (say inn A v ∷ ms) i | just (s-choose _ _) = refl
accept-δ* t (say inn A v ∷ ms) i | just (s-branch _ _) = refl
accept-δ* t (say inn A v ∷ ms) i | just s-inert = refl
accept-δ* t (say inn A v ∷ ms) i | nothing = refl
accept-δ* t (sel out b0 ∷ ms) i with lookup t i
accept-δ* t (sel out b0 ∷ ms) i | just (s-choose j _) =
  land-acc t j ms (accept-δ* t ms j)
accept-δ* t (sel out b0 ∷ ms) i | just s-end = refl
accept-δ* t (sel out b0 ∷ ms) i | just (s-send _ _) = refl
accept-δ* t (sel out b0 ∷ ms) i | just (s-recv _ _) = refl
accept-δ* t (sel out b0 ∷ ms) i | just (s-branch _ _) = refl
accept-δ* t (sel out b0 ∷ ms) i | just s-inert = refl
accept-δ* t (sel out b0 ∷ ms) i | nothing = refl
accept-δ* t (sel out b1 ∷ ms) i with lookup t i
accept-δ* t (sel out b1 ∷ ms) i | just (s-choose _ k) =
  land-acc t k ms (accept-δ* t ms k)
accept-δ* t (sel out b1 ∷ ms) i | just s-end = refl
accept-δ* t (sel out b1 ∷ ms) i | just (s-send _ _) = refl
accept-δ* t (sel out b1 ∷ ms) i | just (s-recv _ _) = refl
accept-δ* t (sel out b1 ∷ ms) i | just (s-branch _ _) = refl
accept-δ* t (sel out b1 ∷ ms) i | just s-inert = refl
accept-δ* t (sel out b1 ∷ ms) i | nothing = refl
accept-δ* t (sel inn b0 ∷ ms) i with lookup t i
accept-δ* t (sel inn b0 ∷ ms) i | just (s-branch j _) =
  land-acc t j ms (accept-δ* t ms j)
accept-δ* t (sel inn b0 ∷ ms) i | just s-end = refl
accept-δ* t (sel inn b0 ∷ ms) i | just (s-send _ _) = refl
accept-δ* t (sel inn b0 ∷ ms) i | just (s-recv _ _) = refl
accept-δ* t (sel inn b0 ∷ ms) i | just (s-choose _ _) = refl
accept-δ* t (sel inn b0 ∷ ms) i | just s-inert = refl
accept-δ* t (sel inn b0 ∷ ms) i | nothing = refl
accept-δ* t (sel inn b1 ∷ ms) i with lookup t i
accept-δ* t (sel inn b1 ∷ ms) i | just (s-branch _ k) =
  land-acc t k ms (accept-δ* t ms k)
accept-δ* t (sel inn b1 ∷ ms) i | just s-end = refl
accept-δ* t (sel inn b1 ∷ ms) i | just (s-send _ _) = refl
accept-δ* t (sel inn b1 ∷ ms) i | just (s-recv _ _) = refl
accept-δ* t (sel inn b1 ∷ ms) i | just (s-choose _ _) = refl
accept-δ* t (sel inn b1 ∷ ms) i | just s-inert = refl
accept-δ* t (sel inn b1 ∷ ms) i | nothing = refl

------------------------------------------------------------------------
-- Soundness of `accept`. A list it accepts has a derivation.
------------------------------------------------------------------------

mutual
  accept-sound : ∀ t ms i → accept t ms i ≡ true → Leg t ms i
  accept-sound t [] i eq = halt (land-true t i eq)
  accept-sound t (say out A v ∷ ms) i eq = say-out t A v ms i eq
  accept-sound t (say inn A v ∷ ms) i eq = say-inn t A v ms i eq
  accept-sound t (sel out b0 ∷ ms) i eq = sel-c0 t ms i eq
  accept-sound t (sel out b1 ∷ ms) i eq = sel-c1 t ms i eq
  accept-sound t (sel inn b0 ∷ ms) i eq = sel-b0 t ms i eq
  accept-sound t (sel inn b1 ∷ ms) i eq = sel-b1 t ms i eq

  say-out : ∀ t A v ms i →
    accept t (say out A v ∷ ms) i ≡ true → Leg t (say out A v ∷ ms) i
  say-out t A v ms i eq with lookup t i in lk
  say-out t A v ms i eq | just (s-send B j) with ty≟ A B
  say-out t A v ms i eq | just (s-send B j) | yes′ refl =
    go-send lk (proj₁ (∧-true eq)) (accept-sound t ms j (proj₂ (∧-true eq)))
  say-out t A v ms i () | just (s-send B j) | no′ _
  say-out t A v ms i () | just s-end
  say-out t A v ms i () | just (s-recv _ _)
  say-out t A v ms i () | just (s-choose _ _)
  say-out t A v ms i () | just (s-branch _ _)
  say-out t A v ms i () | just s-inert
  say-out t A v ms i () | nothing

  say-inn : ∀ t A v ms i →
    accept t (say inn A v ∷ ms) i ≡ true → Leg t (say inn A v ∷ ms) i
  say-inn t A v ms i eq with lookup t i in lk
  say-inn t A v ms i eq | just (s-recv B j) with ty≟ A B
  say-inn t A v ms i eq | just (s-recv B j) | yes′ refl =
    go-recv lk (proj₁ (∧-true eq)) (accept-sound t ms j (proj₂ (∧-true eq)))
  say-inn t A v ms i () | just (s-recv B j) | no′ _
  say-inn t A v ms i () | just s-end
  say-inn t A v ms i () | just (s-send _ _)
  say-inn t A v ms i () | just (s-choose _ _)
  say-inn t A v ms i () | just (s-branch _ _)
  say-inn t A v ms i () | just s-inert
  say-inn t A v ms i () | nothing

  sel-c0 : ∀ t ms i →
    accept t (sel out b0 ∷ ms) i ≡ true → Leg t (sel out b0 ∷ ms) i
  sel-c0 t ms i eq with lookup t i in lk
  sel-c0 t ms i eq | just (s-choose j _) =
    go-c0 lk (accept-sound t ms j eq)
  sel-c0 t ms i () | just s-end
  sel-c0 t ms i () | just (s-send _ _)
  sel-c0 t ms i () | just (s-recv _ _)
  sel-c0 t ms i () | just (s-branch _ _)
  sel-c0 t ms i () | just s-inert
  sel-c0 t ms i () | nothing

  sel-c1 : ∀ t ms i →
    accept t (sel out b1 ∷ ms) i ≡ true → Leg t (sel out b1 ∷ ms) i
  sel-c1 t ms i eq with lookup t i in lk
  sel-c1 t ms i eq | just (s-choose _ k) =
    go-c1 lk (accept-sound t ms k eq)
  sel-c1 t ms i () | just s-end
  sel-c1 t ms i () | just (s-send _ _)
  sel-c1 t ms i () | just (s-recv _ _)
  sel-c1 t ms i () | just (s-branch _ _)
  sel-c1 t ms i () | just s-inert
  sel-c1 t ms i () | nothing

  sel-b0 : ∀ t ms i →
    accept t (sel inn b0 ∷ ms) i ≡ true → Leg t (sel inn b0 ∷ ms) i
  sel-b0 t ms i eq with lookup t i in lk
  sel-b0 t ms i eq | just (s-branch j _) =
    go-b0 lk (accept-sound t ms j eq)
  sel-b0 t ms i () | just s-end
  sel-b0 t ms i () | just (s-send _ _)
  sel-b0 t ms i () | just (s-recv _ _)
  sel-b0 t ms i () | just (s-choose _ _)
  sel-b0 t ms i () | just s-inert
  sel-b0 t ms i () | nothing

  sel-b1 : ∀ t ms i →
    accept t (sel inn b1 ∷ ms) i ≡ true → Leg t (sel inn b1 ∷ ms) i
  sel-b1 t ms i eq with lookup t i in lk
  sel-b1 t ms i eq | just (s-branch _ k) =
    go-b1 lk (accept-sound t ms k eq)
  sel-b1 t ms i () | just s-end
  sel-b1 t ms i () | just (s-send _ _)
  sel-b1 t ms i () | just (s-recv _ _)
  sel-b1 t ms i () | just (s-choose _ _)
  sel-b1 t ms i () | just s-inert
  sel-b1 t ms i () | nothing

------------------------------------------------------------------------
-- The derivative lemma. A word that starts with `m` is a legal
-- prefix from `i` exactly when `δ m` exists and the rest is a legal
-- prefix at that residual.
------------------------------------------------------------------------

δ-complete : ∀ {t m ms i} → Leg t (m ∷ ms) i →
  ∃ λ j → δ t m i ≡ just j × Leg t ms j
δ-complete {t} (go-send {A} {v} {j = j} lk fv l)
  rewrite lk with ty≟ A A
... | yes′ refl rewrite fv | land-yes (length t) j (leg-in l) = j , refl , l
... | no′ ¬eq = ⊥-elim (¬eq refl)
δ-complete {t} (go-recv {A} {v} {j = j} lk fv l)
  rewrite lk with ty≟ A A
... | yes′ refl rewrite fv | land-yes (length t) j (leg-in l) = j , refl , l
... | no′ ¬eq = ⊥-elim (¬eq refl)
δ-complete {t} (go-c0 {j = j} lk l)
  rewrite lk = j , land-yes (length t) j (leg-in l) , l
δ-complete {t} (go-c1 {k = k} lk l)
  rewrite lk = k , land-yes (length t) k (leg-in l) , l
δ-complete {t} (go-b0 {j = j} lk l)
  rewrite lk = j , land-yes (length t) j (leg-in l) , l
δ-complete {t} (go-b1 {k = k} lk l)
  rewrite lk = k , land-yes (length t) k (leg-in l) , l

bind-just : ∀ {A B : Set} {x : Maybe A} {y : A} {f : A → Maybe B} {z : B} →
  x ≡ just y → f y ≡ just z → (x >>= f) ≡ just z
bind-just refl q = q

is-just-true : ∀ {A : Set} {x : Maybe A} {y : A} → x ≡ just y → is-just x ≡ true
is-just-true refl = refl

-- The index in these types is the continuation the `Leg` constructor
-- already names. `δ-complete` returns that index behind a `rewrite`,
-- so its first projection does not compute to the same variable.
send-just : ∀ {t A v i j} →
  lookup t i ≡ just (s-send A j) →
  fits v ≡ true →
  j < length t →
  δ t (say out A v) i ≡ just j
send-just {t} {A} {v} {i} {j} lk fv p =
  trans (δ-send t A v i j lk fv) (land-yes (length t) j p)

recv-just : ∀ {t A v i j} →
  lookup t i ≡ just (s-recv A j) →
  fits v ≡ true →
  j < length t →
  δ t (say inn A v) i ≡ just j
recv-just {t} {A} {v} {i} {j} lk fv p =
  trans (δ-recv t A v i j lk fv) (land-yes (length t) j p)

c0-just : ∀ {t i j k} →
  lookup t i ≡ just (s-choose j k) →
  j < length t →
  δ t (sel out b0) i ≡ just j
c0-just {t} {i} {j} {k} lk p =
  trans (δ-c0 t i j k lk) (land-yes (length t) j p)

c1-just : ∀ {t i j k} →
  lookup t i ≡ just (s-choose j k) →
  k < length t →
  δ t (sel out b1) i ≡ just k
c1-just {t} {i} {j} {k} lk p =
  trans (δ-c1 t i j k lk) (land-yes (length t) k p)

b0-just : ∀ {t i j k} →
  lookup t i ≡ just (s-branch j k) →
  j < length t →
  δ t (sel inn b0) i ≡ just j
b0-just {t} {i} {j} {k} lk p =
  trans (δ-b0 t i j k lk) (land-yes (length t) j p)

b1-just : ∀ {t i j k} →
  lookup t i ≡ just (s-branch j k) →
  k < length t →
  δ t (sel inn b1) i ≡ just k
b1-just {t} {i} {j} {k} lk p =
  trans (δ-b1 t i j k lk) (land-yes (length t) k p)

leg-δ* : ∀ {t ms i} → Leg t ms i → ∃ λ j → δ* t ms i ≡ just j
leg-δ* {t} (halt {i} p) = i , land-yes (length t) i p
leg-δ* {t} (go-send {A} {v} {ms} {i} {j} lk fv l) =
  let k , eq′ = leg-δ* l
  in k , bind-just (send-just {t} {A} {v} {i} {j} lk fv (leg-in l)) eq′
leg-δ* {t} (go-recv {A} {v} {ms} {i} {j} lk fv l) =
  let k , eq′ = leg-δ* l
  in k , bind-just (recv-just {t} {A} {v} {i} {j} lk fv (leg-in l)) eq′
leg-δ* {t} (go-c0 {ms} {i} {j} {k} lk l) =
  let r , eq′ = leg-δ* l
  in r , bind-just (c0-just {t} {i} {j} {k} lk (leg-in l)) eq′
leg-δ* {t} (go-c1 {ms} {i} {j} {k} lk l) =
  let r , eq′ = leg-δ* l
  in r , bind-just (c1-just {t} {i} {j} {k} lk (leg-in l)) eq′
leg-δ* {t} (go-b0 {ms} {i} {j} {k} lk l) =
  let r , eq′ = leg-δ* l
  in r , bind-just (b0-just {t} {i} {j} {k} lk (leg-in l)) eq′
leg-δ* {t} (go-b1 {ms} {i} {j} {k} lk l) =
  let r , eq′ = leg-δ* l
  in r , bind-just (b1-just {t} {i} {j} {k} lk (leg-in l)) eq′

accept-complete : ∀ {t ms i} → Leg t ms i → accept t ms i ≡ true
accept-complete {t} {ms} {i} l =
  let _ , eq = leg-δ* l
  in trans (accept-δ* t ms i) (is-just-true eq)

δ*-sound : ∀ {t ms i j} → δ* t ms i ≡ just j → Leg t ms i
δ*-sound {t} {ms} {i} eq =
  accept-sound t ms i (trans (accept-δ* t ms i) (is-just-true eq))

δ-sound : ∀ {t m ms i j} → δ t m i ≡ just j → Leg t ms j → Leg t (m ∷ ms) i
δ-sound {t} {m} {ms} {i} eq l with leg-δ* l
... | k , eq′ = δ*-sound (bind-just eq eq′)

Is-just⇒eq : ∀ {A : Set} {x : Maybe A} → Is-just x → ∃ λ y → x ≡ just y
Is-just⇒eq (MaybeAny.just {x = y} _) = y , refl

legal⇒residual : ∀ {t ms i} → Leg t ms i → Is-just (δ* t ms i)
legal⇒residual l =
  let _ , eq = leg-δ* l
  in subst Is-just (sym eq) (MaybeAny.just tt)

nothing-just : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
nothing-just ()

no-just : ∀ {A : Set} {x : Maybe A} → Is-just x → x ≡ nothing → ⊥
no-just (MaybeAny.just _) ()

residual⇒legal : ∀ {t ms i} → Is-just (δ* t ms i) → Leg t ms i
residual⇒legal j with Is-just⇒eq j
... | k , eq = δ*-sound eq

legal⇔residual : ∀ t ms i → Leg t ms i ⇔ Is-just (δ* t ms i)
legal⇔residual _ _ _ = mk⇔ legal⇒residual residual⇒legal

------------------------------------------------------------------------
-- Finiteness. A successful `δ*` returns an index inside the table,
-- and that index is a member of `closure`. The closure is the list
-- of those indices. It is computed by `below`, not by searching the
-- coinductive unfolding.
------------------------------------------------------------------------

-- The head of a successful word is `just`, and the tail is the
-- same success at that index. The equality is kept as a proof so
-- the table does not have to reduce.
bind-index : ∀ {A B : Set} {x : Maybe A} {f : A → Maybe B} {y : B} →
  (x >>= f) ≡ just y → ∃ λ z → x ≡ just z × f z ≡ just y
bind-index {A = A} {x = x} {f = f} {y = y} eq = go x eq
  where
  go : (w : Maybe A) → (w >>= f) ≡ just y → ∃ λ z → w ≡ just z × f z ≡ just y
  go (just z) eq′ = z , refl , eq′
  go nothing eq′ = ⊥-elim (nothing≢just eq′)

δ*-in : ∀ {t ms i j} → δ* t ms i ≡ just j → j < length t
δ*-in {t} {[]} {i} {j} eq =
  let p , e = land-in {t} {i} {j} eq
  in subst (λ n → n < length t) (sym e) p
δ*-in {t} {m ∷ ms} {i} {j} eq =
  let k , _ , rest = bind-index {x = δ t m i} {f = δ* t ms} eq
  in δ*-in {t} {ms} {k} {j} rest

δ*-closed : ∀ {t ms i j} → δ* t ms i ≡ just j → j ∈ closure t
δ*-closed {t} {ms} {i} {j} eq =
  ∈-below {j} {length t} (δ*-in {t} {ms} {i} {j} eq)

------------------------------------------------------------------------
-- The other end of a table. Send swaps with receive and choose
-- swaps with branch. The continuation indices stay. An inert slot
-- stays inert: this is not the dual of a dependent, evidence, or
-- indexed form, and not the dual of a case.
------------------------------------------------------------------------

dualSlot : Slot → Slot
dualSlot s-end = s-end
dualSlot (s-send A j) = s-recv A j
dualSlot (s-recv A j) = s-send A j
dualSlot (s-choose j k) = s-branch j k
dualSlot (s-branch j k) = s-choose j k
dualSlot s-inert = s-inert

dualTable : Table → Table
dualTable t = map dualSlot t

dual-len : ∀ t → length (dualTable t) ≡ length t
dual-len t = length-map dualSlot t

flip : Mv → Mv
flip (say out A v) = say inn A v
flip (say inn A v) = say out A v
flip (sel out b) = sel inn b
flip (sel inn b) = sel out b

lookup-dual : ∀ t i → lookup (dualTable t) i ≡ mapMaybe dualSlot (lookup t i)
lookup-dual [] i = refl
lookup-dual (s ∷ t) zero = refl
lookup-dual (s ∷ t) (suc i) = lookup-dual t i

land-dual : ∀ t j → land (dualTable t) j ≡ land t j
land-dual t j = cong (λ n → landN n j) (dual-len t)

step-dual : ∀ t m s → step (dualTable t) (flip m) (dualSlot s) ≡ step t m s
step-dual t (say out A v) (s-send B j) with ty≟ A B
... | yes′ refl = cong (keep (fits v)) (land-dual t j)
... | no′ _ = refl
step-dual t (say inn A v) (s-recv B j) with ty≟ A B
... | yes′ refl = cong (keep (fits v)) (land-dual t j)
... | no′ _ = refl
step-dual t (sel out b0) (s-choose j _) = land-dual t j
step-dual t (sel out b1) (s-choose _ k) = land-dual t k
step-dual t (sel inn b0) (s-branch j _) = land-dual t j
step-dual t (sel inn b1) (s-branch _ k) = land-dual t k
-- The other pairs are not a move this slot allows. `step` returns
-- nothing on both ends, but only after the move and the slot are
-- constructors. A catch-all leaves both sides stuck.
step-dual _ (say out _ _) s-end = refl
step-dual _ (say out _ _) (s-recv _ _) = refl
step-dual _ (say out _ _) (s-choose _ _) = refl
step-dual _ (say out _ _) (s-branch _ _) = refl
step-dual _ (say out _ _) s-inert = refl
step-dual _ (say inn _ _) s-end = refl
step-dual _ (say inn _ _) (s-send _ _) = refl
step-dual _ (say inn _ _) (s-choose _ _) = refl
step-dual _ (say inn _ _) (s-branch _ _) = refl
step-dual _ (say inn _ _) s-inert = refl
step-dual _ (sel out b0) s-end = refl
step-dual _ (sel out b0) (s-send _ _) = refl
step-dual _ (sel out b0) (s-recv _ _) = refl
step-dual _ (sel out b0) (s-branch _ _) = refl
step-dual _ (sel out b0) s-inert = refl
step-dual _ (sel out b1) s-end = refl
step-dual _ (sel out b1) (s-send _ _) = refl
step-dual _ (sel out b1) (s-recv _ _) = refl
step-dual _ (sel out b1) (s-branch _ _) = refl
step-dual _ (sel out b1) s-inert = refl
step-dual _ (sel inn b0) s-end = refl
step-dual _ (sel inn b0) (s-send _ _) = refl
step-dual _ (sel inn b0) (s-recv _ _) = refl
step-dual _ (sel inn b0) (s-choose _ _) = refl
step-dual _ (sel inn b0) s-inert = refl
step-dual _ (sel inn b1) s-end = refl
step-dual _ (sel inn b1) (s-send _ _) = refl
step-dual _ (sel inn b1) (s-recv _ _) = refl
step-dual _ (sel inn b1) (s-choose _ _) = refl
step-dual _ (sel inn b1) s-inert = refl

δ-dual : ∀ t m i → δ (dualTable t) (flip m) i ≡ δ t m i
δ-dual t m i rewrite lookup-dual t i = slot-dual (lookup t i)
  where
  slot-dual : ∀ mb →
    fromSlot (mapMaybe dualSlot mb) (step (dualTable t) (flip m)) nothing
      ≡ fromSlot mb (step t m) nothing
  slot-dual (just s) = step-dual t m s
  slot-dual nothing = refl

------------------------------------------------------------------------
-- The table. A continuation is compiled before the slot that names
-- it is written, except that a `rec` reserves its index first, so a
-- variable in the body can name that index. Children are appended,
-- so the reserved index stays put. An inert head does not compile
-- its children: they are not residuals of this derivative.
--
-- `setSlot` and `reserve` are structural on the table. `compileC`
-- and `fill` are structural on the guarded syntax.
------------------------------------------------------------------------

Ids : Set
Ids = List (String × ℕ)

lookupName : String → Ids → Maybe ℕ
lookupName x [] = nothing
lookupName x ((y , i) ∷ ids) with x ≟s y
... | yes′ _ = just i
... | no′ _ = lookupName x ids

bindIds : List String → ℕ → Ids → Ids
bindIds [] i ids = ids
bindIds (x ∷ xs) i ids = (x , i) ∷ bindIds xs i ids

reserve : Table → Table
reserve t = t ++ (s-inert ∷ [])

setSlot : ℕ → Slot → Table → Table
setSlot zero s [] = s ∷ []
setSlot zero s (_ ∷ t) = s ∷ t
setSlot (suc _) _ [] = []
setSlot (suc i) s (x ∷ t) = x ∷ setSlot i s t

reserve-len : ∀ t → length (reserve t) ≡ suc (length t)
reserve-len t =
  trans (length-++ t {ys = s-inert ∷ []})
        (trans (+-suc (length t) zero) (cong suc (+-identityʳ (length t))))

mutual
  compileC : Ids → CExp → Table → Maybe (Table × ℕ)
  compileC ids (c-var x) t with lookupName x ids
  ... | just i = just (t , i)
  ... | nothing = nothing
  compileC ids (c-emb g) t with fill ids g (reserve t)
  ... | just (t' , s) = just (setSlot (length t) s t' , length t)
  ... | nothing = nothing
  compileC ids (c-mu xs g) t with fill (bindIds xs (length t) ids) g (reserve t)
  ... | just (t' , s) = just (setSlot (length t) s t' , length t)
  ... | nothing = nothing

  fill : Ids → GExp → Table → Maybe (Table × Slot)
  fill ids g-end t = just (t , s-end)
  fill ids (g-send A c) t with compileC ids c t
  ... | just (t' , j) = just (t' , s-send A j)
  ... | nothing = nothing
  fill ids (g-recv A c) t with compileC ids c t
  ... | just (t' , j) = just (t' , s-recv A j)
  ... | nothing = nothing
  fill ids (g-choose c d) t with compileC ids c t
  ... | nothing = nothing
  ... | just (t1 , j) with compileC ids d t1
  ... | nothing = nothing
  ... | just (t2 , k) = just (t2 , s-choose j k)
  fill ids (g-branch c d) t with compileC ids c t
  ... | nothing = nothing
  ... | just (t1 , j) with compileC ids d t1
  ... | nothing = nothing
  ... | just (t2 , k) = just (t2 , s-branch j k)
  fill ids (g-dsend _ _ _) t = just (t , s-inert)
  fill ids (g-drecv _ _ _) t = just (t , s-inert)
  fill ids (g-esend _ _ _) t = just (t , s-inert)
  fill ids (g-erecv _ _ _) t = just (t , s-inert)
  fill ids (g-isend _ _ _) t = just (t , s-inert)
  fill ids (g-irecv _ _ _) t = just (t , s-inert)
  fill ids (g-case _ _) t = just (t , s-inert)

-- A variable is the index its binder reserved.
var-jumps : ∀ ids x t i →
  lookupName x ids ≡ just i →
  compileC ids (c-var x) t ≡ just (t , i)
var-jumps ids x t i eq with lookupName x ids
var-jumps ids x t i refl | just .i = refl
var-jumps ids x t i () | nothing

------------------------------------------------------------------------
-- An edge written into the table points inside it. A name map
-- `Covers` the names in scope, and every index it stores is inside
-- the table (`IdsOk`). Compilation preserves both, so a scoped
-- guarded term becomes a table whose every residual is a real node.
------------------------------------------------------------------------

data Bnd (n : ℕ) : Slot → Set where
  bnd-end    : Bnd n s-end
  bnd-send   : ∀ {A j} → j < n → Bnd n (s-send A j)
  bnd-recv   : ∀ {A j} → j < n → Bnd n (s-recv A j)
  bnd-choose : ∀ {j k} → j < n → k < n → Bnd n (s-choose j k)
  bnd-branch : ∀ {j k} → j < n → k < n → Bnd n (s-branch j k)
  bnd-inert  : Bnd n s-inert

data AllB (n : ℕ) : Table → Set where
  all-[] : AllB n []
  all-∷  : ∀ {s t} → Bnd n s → AllB n t → AllB n (s ∷ t)

data IdsOk : Ids → ℕ → Set where
  ids-[] : ∀ {n} → IdsOk [] n
  ids-∷  : ∀ {x i ids n} → i < n → IdsOk ids n → IdsOk ((x , i) ∷ ids) n

data Covers : Ids → List String → Set where
  cov-[] : ∀ {ids} → Covers ids []
  cov-∷  : ∀ {ids x ns i} →
    lookupName x ids ≡ just i →
    Covers ids ns →
    Covers ids (x ∷ ns)

<-≤ : ∀ {i m n} → i < m → m ≤ n → i < n
<-≤ p q = ≤-trans p q

bnd-≤ : ∀ {m n s} → m ≤ n → Bnd m s → Bnd n s
bnd-≤ le bnd-end = bnd-end
bnd-≤ le (bnd-send p) = bnd-send (<-≤ p le)
bnd-≤ le (bnd-recv p) = bnd-recv (<-≤ p le)
bnd-≤ le (bnd-choose p q) = bnd-choose (<-≤ p le) (<-≤ q le)
bnd-≤ le (bnd-branch p q) = bnd-branch (<-≤ p le) (<-≤ q le)
bnd-≤ le bnd-inert = bnd-inert

all-≤ : ∀ {m n t} → m ≤ n → AllB m t → AllB n t
all-≤ le all-[] = all-[]
all-≤ le (all-∷ b rest) = all-∷ (bnd-≤ le b) (all-≤ le rest)

all-++ : ∀ {n} xs {ys} → AllB n xs → AllB n ys → AllB n (xs ++ ys)
all-++ [] p q = q
all-++ (_ ∷ xs) (all-∷ b p) q = all-∷ b (all-++ xs p q)

all-cast : ∀ {n n' t} → n ≡ n' → AllB n t → AllB n' t
all-cast {t = t} eq a = subst (λ k → AllB k t) eq a

<-cast : ∀ {i n n'} → n ≡ n' → i < n → i < n'
<-cast refl p = p

set-len : ∀ i s t → i < length t → length (setSlot i s t) ≡ length t
set-len zero s (_ ∷ _) (s≤s _) = refl
set-len (suc i) s (_ ∷ t) (s≤s p) = cong suc (set-len i s t p)
set-len zero _ [] ()
set-len (suc _) _ [] ()

set-all : ∀ n i s t → i < length t → Bnd n s → AllB n t → AllB n (setSlot i s t)
set-all n zero s (_ ∷ _) (s≤s _) b (all-∷ _ rest) = all-∷ b rest
set-all n (suc i) s (_ ∷ t) (s≤s p) b (all-∷ bx rest) =
  all-∷ bx (set-all n i s t p b rest)
set-all _ zero _ [] () _ _
set-all _ (suc _) _ [] () _ _

reserve-≤ : ∀ t → length t ≤ length (reserve t)
reserve-≤ t = subst (λ n → length t ≤ n) (sym (reserve-len t)) (n≤1+n (length t))

reserve-all : ∀ t → AllB (length t) t → AllB (length (reserve t)) (reserve t)
reserve-all t ok =
  subst (λ n → AllB n (reserve t)) (sym (reserve-len t))
        (all-++ t (all-≤ (n≤1+n (length t)) ok) (all-∷ bnd-inert all-[]))

ids-≤ : ∀ {ids m n} → m ≤ n → IdsOk ids m → IdsOk ids n
ids-≤ _ ids-[] = ids-[]
ids-≤ le (ids-∷ p rest) = ids-∷ (<-≤ p le) (ids-≤ le rest)

ids-hit : ∀ {x i ids n} → IdsOk ids n → lookupName x ids ≡ just i → i < n
ids-hit ids-[] ()
ids-hit {x} (ids-∷ {x = y} p rest) eq with x ≟s y
ids-hit (ids-∷ p _) refl | yes′ _ = p
ids-hit (ids-∷ _ rest) eq | no′ _ = ids-hit rest eq

bind-ids-ok : ∀ xs i ids n → i < n → IdsOk ids n → IdsOk (bindIds xs i ids) n
bind-ids-ok [] _ _ _ _ ok = ok
bind-ids-ok (_ ∷ xs) i ids n lt ok = ids-∷ lt (bind-ids-ok xs i ids n lt ok)

lookup-here : ∀ x i ids → lookupName x ((x , i) ∷ ids) ≡ just i
lookup-here x i ids with x ≟s x
... | yes′ _ = refl
... | no′ ¬p = ⊥-elim (¬p refl)

lookup-there : ∀ x y i j ids →
  ¬ (y ≡ x) →
  lookupName y ids ≡ just j →
  lookupName y ((x , i) ∷ ids) ≡ just j
lookup-there x y i j ids ¬eq eq with y ≟s x
... | yes′ p = ⊥-elim (¬eq p)
... | no′ _ = eq

-- A new binding in front does not drop a name that was already
-- covered. If the name is the new one, lookup hits the new index.
covers-cons : ∀ x i ids ns → Covers ids ns → Covers ((x , i) ∷ ids) ns
covers-cons _ _ _ [] _ = cov-[]
covers-cons x i ids (y ∷ ns) (cov-∷ {i = j} p rest) with y ≟s x
... | yes′ refl =
  cov-∷ (lookup-here y i ids) (covers-cons y i ids ns rest)
... | no′ ¬eq =
  cov-∷ (lookup-there x y i j ids ¬eq p) (covers-cons x i ids ns rest)

bind-covers : ∀ xs i ids ns →
  Covers ids ns → Covers (bindIds xs i ids) (xs ++ ns)
bind-covers [] _ _ _ cov = cov
bind-covers (x ∷ xs) i ids ns cov =
  cov-∷ (lookup-here x i (bindIds xs i ids))
        (covers-cons x i (bindIds xs i ids) (xs ++ ns)
           (bind-covers xs i ids ns cov))

mem-lookup : ∀ {ids ns x} → Covers ids ns → x ∈ ns →
  ∃ λ i → lookupName x ids ≡ just i
mem-lookup (cov-∷ p _) (here refl) = _ , p
mem-lookup (cov-∷ _ rest) (there m) = mem-lookup rest m

no-cover : ∀ {ids ns x} → Covers ids ns → x ∈ ns → lookupName x ids ≡ nothing → ⊥
no-cover cov mem eq with mem-lookup cov mem
... | _ , p = nothing-just (trans (sym eq) p)

record Loaded (n : ℕ) (r : Maybe (Table × ℕ)) : Set where
  constructor loaded
  field
    tbl : Table
    idx : ℕ
    eq : r ≡ just (tbl , idx)
    inbound : idx < length tbl
    bounded : AllB (length tbl) tbl
    grew : n ≤ length tbl

record Filled (n : ℕ) (r : Maybe (Table × Slot)) : Set where
  constructor filled
  field
    tbl : Table
    slot : Slot
    eq : r ≡ just (tbl , slot)
    bnd : Bnd (length tbl) slot
    bounded : AllB (length tbl) tbl
    grew : n ≤ length tbl

-- Place the slot reserved at `length t`. The body was compiled in
-- `reserve t`, so that index is still inside the result.
emb-loaded : ∀ t t' s →
  length (reserve t) ≤ length t' →
  Bnd (length t') s →
  AllB (length t') t' →
  Loaded (length t) (just (setSlot (length t) s t' , length t))
emb-loaded t t' s grow b all =
  loaded u (length t) refl inb (all-cast (sym len≡) placed) (<⇒≤ inb)
  where
  room : length t < length t'
  room = subst (λ n → n ≤ length t') (reserve-len t) grow
  u : Table
  u = setSlot (length t) s t'
  len≡ : length u ≡ length t'
  len≡ = set-len (length t) s t' room
  inb : length t < length u
  inb = <-cast (sym len≡) room
  placed : AllB (length t') u
  placed = set-all (length t') (length t) s t' room b all

------------------------------------------------------------------------
-- Every name in scope is bound to an in-range index, and every edge
-- already in the table is in range. Compilation then returns a table
-- that is no shorter, whose entry is in range, and whose edges are
-- in range. The recursion is structural on the guarded syntax.
------------------------------------------------------------------------

data ScC : List String → CExp → Set
data ScG : List String → GExp → Set

data ScC where
  sc-emb : ∀ {ns g} → ScG ns g → ScC ns (c-emb g)
  sc-var : ∀ {ns x} → x ∈ ns → ScC ns (c-var x)
  sc-mu  : ∀ {ns xs g} → ScG (xs ++ ns) g → ScC ns (c-mu xs g)

data ScG where
  sc-end    : ∀ {ns} → ScG ns g-end
  sc-send   : ∀ {ns A c} → ScC ns c → ScG ns (g-send A c)
  sc-recv   : ∀ {ns A c} → ScC ns c → ScG ns (g-recv A c)
  sc-choose : ∀ {ns c d} → ScC ns c → ScC ns d → ScG ns (g-choose c d)
  sc-branch : ∀ {ns c d} → ScC ns c → ScC ns d → ScG ns (g-branch c d)
  sc-dsend  : ∀ {ns x A c} → ScG ns (g-dsend x A c)
  sc-drecv  : ∀ {ns x A c} → ScG ns (g-drecv x A c)
  sc-esend  : ∀ {ns x e c} → ScG ns (g-esend x e c)
  sc-erecv  : ∀ {ns x e c} → ScG ns (g-erecv x e c)
  sc-isend  : ∀ {ns x c d} → ScG ns (g-isend x c d)
  sc-irecv  : ∀ {ns x c d} → ScG ns (g-irecv x c d)
  sc-case   : ∀ {ns scrut as} → ScG ns (g-case scrut as)

mutual
  compileC-ok : ∀ ids c t ns →
    Covers ids ns →
    IdsOk ids (length t) →
    AllB (length t) t →
    ScC ns c →
    Loaded (length t) (compileC ids c t)

  compileC-ok ids (c-var x) t ns cov iok _ (sc-var mem) with lookupName x ids in lk
  compileC-ok ids (c-var x) t ns cov iok bok (sc-var mem) | just i =
    loaded t i refl (ids-hit iok lk) bok ≤-refl
  compileC-ok ids (c-var x) t ns cov iok _ (sc-var mem) | nothing =
    ⊥-elim (no-cover cov mem lk)

  compileC-ok ids (c-emb g) t ns cov iok bok (sc-emb sg)
    with fill-ok ids g (reserve t) ns cov (ids-≤ (reserve-≤ t) iok) (reserve-all t bok) sg
  ... | filled t' s feq b all grow rewrite feq = emb-loaded t t' s grow b all

  compileC-ok ids (c-mu xs g) t ns cov iok bok (sc-mu sg)
    with fill-ok (bindIds xs (length t) ids) g (reserve t) (xs ++ ns)
           (bind-covers xs (length t) ids ns cov)
           (bind-ids-ok xs (length t) ids (length (reserve t))
              (subst (λ n → length t < n) (sym (reserve-len t)) (n<1+n (length t)))
              (ids-≤ (reserve-≤ t) iok))
           (reserve-all t bok) sg
  ... | filled t' s feq b all grow rewrite feq = emb-loaded t t' s grow b all

  fill-ok : ∀ ids g t ns →
    Covers ids ns →
    IdsOk ids (length t) →
    AllB (length t) t →
    ScG ns g →
    Filled (length t) (fill ids g t)

  fill-ok ids g-end t _ _ _ bok sc-end =
    filled t s-end refl bnd-end bok ≤-refl
  fill-ok ids (g-send A c) t ns cov iok bok (sc-send sc)
    with compileC-ok ids c t ns cov iok bok sc
  ... | loaded t' j ceq jb ja jg rewrite ceq =
    filled t' (s-send A j) refl (bnd-send jb) ja jg
  fill-ok ids (g-recv A c) t ns cov iok bok (sc-recv sc)
    with compileC-ok ids c t ns cov iok bok sc
  ... | loaded t' j ceq jb ja jg rewrite ceq =
    filled t' (s-recv A j) refl (bnd-recv jb) ja jg
  fill-ok ids (g-choose c d) t ns cov iok bok (sc-choose sc sd)
    with compileC-ok ids c t ns cov iok bok sc
  ... | loaded t1 j ceq jb ja jg
    with compileC-ok ids d t1 ns cov (ids-≤ jg iok) ja sd
  ... | loaded t2 k deq kb ka kg rewrite ceq | deq =
    filled t2 (s-choose j k) refl (bnd-choose (<-≤ jb kg) kb) ka (≤-trans jg kg)
  fill-ok ids (g-branch c d) t ns cov iok bok (sc-branch sc sd)
    with compileC-ok ids c t ns cov iok bok sc
  ... | loaded t1 j ceq jb ja jg
    with compileC-ok ids d t1 ns cov (ids-≤ jg iok) ja sd
  ... | loaded t2 k deq kb ka kg rewrite ceq | deq =
    filled t2 (s-branch j k) refl (bnd-branch (<-≤ jb kg) kb) ka (≤-trans jg kg)
  fill-ok _ (g-dsend _ _ _) t _ _ _ bok _ = filled t s-inert refl bnd-inert bok ≤-refl
  fill-ok _ (g-drecv _ _ _) t _ _ _ bok _ = filled t s-inert refl bnd-inert bok ≤-refl
  fill-ok _ (g-esend _ _ _) t _ _ _ bok _ = filled t s-inert refl bnd-inert bok ≤-refl
  fill-ok _ (g-erecv _ _ _) t _ _ _ bok _ = filled t s-inert refl bnd-inert bok ≤-refl
  fill-ok _ (g-isend _ _ _) t _ _ _ bok _ = filled t s-inert refl bnd-inert bok ≤-refl
  fill-ok _ (g-irecv _ _ _) t _ _ _ bok _ = filled t s-inert refl bnd-inert bok ≤-refl
  fill-ok _ (g-case _ _) t _ _ _ bok _ = filled t s-inert refl bnd-inert bok ≤-refl

------------------------------------------------------------------------
-- A successful elaboration is scoped. `allNames` keeps every binder,
-- guarded or not: a variable under an action can still refer to a
-- name that an ancestor `rec` has not guarded yet, and the `c-mu`
-- that binds it is wrapped by the caller. `Front` says the leading
-- binders of an `elabNest` context are exactly the names of that
-- `c-mu`, each still unguarded.
------------------------------------------------------------------------

allNames : SCtx → List String
allNames [] = []
allNames ((x , _) ∷ Γ) = x ∷ allNames Γ

allNames-guard : ∀ Γ → allNames (guard Γ) ≡ allNames Γ
allNames-guard [] = refl
allNames-guard ((x , _) ∷ Γ) = cong (x ∷_) (allNames-guard Γ)

data Front : List String → SCtx → SCtx → Set where
  front-[] : ∀ {Γ} → Front [] Γ Γ
  front-ung : ∀ {y xs Γ Γ0} →
    Front xs Γ Γ0 →
    Front (y ∷ xs) ((y , ung) ∷ Γ) Γ0

front-names : ∀ {xs Γ Γ0} → Front xs Γ Γ0 → allNames Γ ≡ xs ++ allNames Γ0
front-names front-[] = refl
front-names (front-ung fr) = cong (_ ∷_) (front-names fr)

find-in : ∀ {x Γ s} → find x Γ ≡ just s → x ∈ allNames Γ
find-in {x} {[]} ()
find-in {x} {(y , _) ∷ Γ} eq with x ≟s y
find-in {_} {(y , _) ∷ _} refl | yes′ p = here p
find-in {_} {(_ , _) ∷ Γ} eq | no′ _ = there (find-in eq)

find-gua-tail : ∀ {x xs Γ Γ0} → Front xs Γ Γ0 → find x Γ ≡ just gua → x ∈ allNames Γ0
find-gua-tail front-[] eq = find-in eq
find-gua-tail {x} (front-ung {y = y} fr) eq with x ≟s y
find-gua-tail (front-ung _) () | yes′ _
find-gua-tail (front-ung fr) eq | no′ _ = find-gua-tail fr eq

castC : ∀ {ns ns' c} → ns ≡ ns' → ScC ns c → ScC ns' c
castC refl sc = sc

mutual
  elabC-sc : ∀ Γ s {c} → elabC Γ s ≡ good c → ScC (allNames Γ) c
  elabC-sc Γ end refl = sc-emb sc-end
  elabC-sc Γ (send A s) eq with elabC (guard Γ) s in w
  elabC-sc Γ (send A s) refl | good _ =
    sc-emb (sc-send (castC (allNames-guard Γ) (elabC-sc (guard Γ) s w)))
  elabC-sc Γ (send _ _) () | bad-free _
  elabC-sc Γ (send _ _) () | bad-unguarded
  elabC-sc Γ (recv A s) eq with elabC (guard Γ) s in w
  elabC-sc Γ (recv A s) refl | good _ =
    sc-emb (sc-recv (castC (allNames-guard Γ) (elabC-sc (guard Γ) s w)))
  elabC-sc Γ (recv _ _) () | bad-free _
  elabC-sc Γ (recv _ _) () | bad-unguarded
  elabC-sc Γ (dsend _ _ s) eq with elabC (guard Γ) s
  elabC-sc Γ (dsend _ _ _) refl | good _ = sc-emb sc-dsend
  elabC-sc Γ (dsend _ _ _) () | bad-free _
  elabC-sc Γ (dsend _ _ _) () | bad-unguarded
  elabC-sc Γ (drecv _ _ s) eq with elabC (guard Γ) s
  elabC-sc Γ (drecv _ _ _) refl | good _ = sc-emb sc-drecv
  elabC-sc Γ (drecv _ _ _) () | bad-free _
  elabC-sc Γ (drecv _ _ _) () | bad-unguarded
  elabC-sc Γ (esend _ _ s) eq with elabC (guard Γ) s
  elabC-sc Γ (esend _ _ _) refl | good _ = sc-emb sc-esend
  elabC-sc Γ (esend _ _ _) () | bad-free _
  elabC-sc Γ (esend _ _ _) () | bad-unguarded
  elabC-sc Γ (erecv _ _ s) eq with elabC (guard Γ) s
  elabC-sc Γ (erecv _ _ _) refl | good _ = sc-emb sc-erecv
  elabC-sc Γ (erecv _ _ _) () | bad-free _
  elabC-sc Γ (erecv _ _ _) () | bad-unguarded
  elabC-sc Γ (isend _ s t) eq with elabC (guard Γ) s | elabC (guard Γ) t
  elabC-sc Γ (isend _ _ _) refl | good _ | good _ = sc-emb sc-isend
  elabC-sc Γ (isend _ _ _) () | good _ | bad-free _
  elabC-sc Γ (isend _ _ _) () | good _ | bad-unguarded
  elabC-sc Γ (isend _ _ _) () | bad-free _ | _
  elabC-sc Γ (isend _ _ _) () | bad-unguarded | _
  elabC-sc Γ (irecv _ s t) eq with elabC (guard Γ) s | elabC (guard Γ) t
  elabC-sc Γ (irecv _ _ _) refl | good _ | good _ = sc-emb sc-irecv
  elabC-sc Γ (irecv _ _ _) () | good _ | bad-free _
  elabC-sc Γ (irecv _ _ _) () | good _ | bad-unguarded
  elabC-sc Γ (irecv _ _ _) () | bad-free _ | _
  elabC-sc Γ (irecv _ _ _) () | bad-unguarded | _
  elabC-sc Γ (choose s t) eq with elabC (guard Γ) s in ws | elabC (guard Γ) t in wt
  elabC-sc Γ (choose s t) refl | good _ | good _ =
    sc-emb (sc-choose
      (castC (allNames-guard Γ) (elabC-sc (guard Γ) s ws))
      (castC (allNames-guard Γ) (elabC-sc (guard Γ) t wt)))
  elabC-sc Γ (choose _ _) () | good _ | bad-free _
  elabC-sc Γ (choose _ _) () | good _ | bad-unguarded
  elabC-sc Γ (choose _ _) () | bad-free _ | _
  elabC-sc Γ (choose _ _) () | bad-unguarded | _
  elabC-sc Γ (branch s t) eq with elabC (guard Γ) s in ws | elabC (guard Γ) t in wt
  elabC-sc Γ (branch s t) refl | good _ | good _ =
    sc-emb (sc-branch
      (castC (allNames-guard Γ) (elabC-sc (guard Γ) s ws))
      (castC (allNames-guard Γ) (elabC-sc (guard Γ) t wt)))
  elabC-sc Γ (branch _ _) () | good _ | bad-free _
  elabC-sc Γ (branch _ _) () | good _ | bad-unguarded
  elabC-sc Γ (branch _ _) () | bad-free _ | _
  elabC-sc Γ (branch _ _) () | bad-unguarded | _
  elabC-sc Γ (pcase _ as) eq with elabArms Γ as
  elabC-sc Γ (pcase _ _) refl | good _ = sc-emb sc-case
  elabC-sc Γ (pcase _ _) () | bad-free _
  elabC-sc Γ (pcase _ _) () | bad-unguarded
  elabC-sc Γ (svar x) eq with find x Γ in fd
  elabC-sc Γ (svar _) refl | just gua = sc-var (find-in fd)
  elabC-sc Γ (svar _) () | just ung
  elabC-sc Γ (svar _) () | nothing
  elabC-sc Γ (mu x s) eq =
    elabNest-sc (x ∷ []) ((x , ung) ∷ Γ) Γ (front-ung front-[]) s eq

  elabNest-sc : ∀ xs Γ Γ0 → Front xs Γ Γ0 → ∀ s {c} →
    elabNest xs Γ s ≡ good c → ScC (allNames Γ0) c
  elabNest-sc _ _ _ _ end refl = sc-emb sc-end
  elabNest-sc xs Γ Γ0 fr (send A s) eq with elabC (guard Γ) s in w
  elabNest-sc xs Γ Γ0 fr (send A s) refl | good _ =
    sc-mu (sc-send (castC (trans (allNames-guard Γ) (front-names fr))
                          (elabC-sc (guard Γ) s w)))
  elabNest-sc _ _ _ _ (send _ _) () | bad-free _
  elabNest-sc _ _ _ _ (send _ _) () | bad-unguarded
  elabNest-sc xs Γ Γ0 fr (recv A s) eq with elabC (guard Γ) s in w
  elabNest-sc xs Γ Γ0 fr (recv A s) refl | good _ =
    sc-mu (sc-recv (castC (trans (allNames-guard Γ) (front-names fr))
                          (elabC-sc (guard Γ) s w)))
  elabNest-sc _ _ _ _ (recv _ _) () | bad-free _
  elabNest-sc _ _ _ _ (recv _ _) () | bad-unguarded
  elabNest-sc _ Γ _ _ (dsend _ _ s) eq with elabC (guard Γ) s
  elabNest-sc _ _ _ _ (dsend _ _ _) refl | good _ = sc-mu sc-dsend
  elabNest-sc _ _ _ _ (dsend _ _ _) () | bad-free _
  elabNest-sc _ _ _ _ (dsend _ _ _) () | bad-unguarded
  elabNest-sc _ Γ _ _ (drecv _ _ s) eq with elabC (guard Γ) s
  elabNest-sc _ _ _ _ (drecv _ _ _) refl | good _ = sc-mu sc-drecv
  elabNest-sc _ _ _ _ (drecv _ _ _) () | bad-free _
  elabNest-sc _ _ _ _ (drecv _ _ _) () | bad-unguarded
  elabNest-sc _ Γ _ _ (esend _ _ s) eq with elabC (guard Γ) s
  elabNest-sc _ _ _ _ (esend _ _ _) refl | good _ = sc-mu sc-esend
  elabNest-sc _ _ _ _ (esend _ _ _) () | bad-free _
  elabNest-sc _ _ _ _ (esend _ _ _) () | bad-unguarded
  elabNest-sc _ Γ _ _ (erecv _ _ s) eq with elabC (guard Γ) s
  elabNest-sc _ _ _ _ (erecv _ _ _) refl | good _ = sc-mu sc-erecv
  elabNest-sc _ _ _ _ (erecv _ _ _) () | bad-free _
  elabNest-sc _ _ _ _ (erecv _ _ _) () | bad-unguarded
  elabNest-sc _ Γ _ _ (isend _ s t) eq with elabC (guard Γ) s | elabC (guard Γ) t
  elabNest-sc _ _ _ _ (isend _ _ _) refl | good _ | good _ = sc-mu sc-isend
  elabNest-sc _ _ _ _ (isend _ _ _) () | good _ | bad-free _
  elabNest-sc _ _ _ _ (isend _ _ _) () | good _ | bad-unguarded
  elabNest-sc _ _ _ _ (isend _ _ _) () | bad-free _ | _
  elabNest-sc _ _ _ _ (isend _ _ _) () | bad-unguarded | _
  elabNest-sc _ Γ _ _ (irecv _ s t) eq with elabC (guard Γ) s | elabC (guard Γ) t
  elabNest-sc _ _ _ _ (irecv _ _ _) refl | good _ | good _ = sc-mu sc-irecv
  elabNest-sc _ _ _ _ (irecv _ _ _) () | good _ | bad-free _
  elabNest-sc _ _ _ _ (irecv _ _ _) () | good _ | bad-unguarded
  elabNest-sc _ _ _ _ (irecv _ _ _) () | bad-free _ | _
  elabNest-sc _ _ _ _ (irecv _ _ _) () | bad-unguarded | _
  elabNest-sc xs Γ Γ0 fr (choose s t) eq with elabC (guard Γ) s in ws | elabC (guard Γ) t in wt
  elabNest-sc xs Γ Γ0 fr (choose s t) refl | good _ | good _ =
    sc-mu (sc-choose
      (castC (trans (allNames-guard Γ) (front-names fr)) (elabC-sc (guard Γ) s ws))
      (castC (trans (allNames-guard Γ) (front-names fr)) (elabC-sc (guard Γ) t wt)))
  elabNest-sc _ _ _ _ (choose _ _) () | good _ | bad-free _
  elabNest-sc _ _ _ _ (choose _ _) () | good _ | bad-unguarded
  elabNest-sc _ _ _ _ (choose _ _) () | bad-free _ | _
  elabNest-sc _ _ _ _ (choose _ _) () | bad-unguarded | _
  elabNest-sc xs Γ Γ0 fr (branch s t) eq with elabC (guard Γ) s in ws | elabC (guard Γ) t in wt
  elabNest-sc xs Γ Γ0 fr (branch s t) refl | good _ | good _ =
    sc-mu (sc-branch
      (castC (trans (allNames-guard Γ) (front-names fr)) (elabC-sc (guard Γ) s ws))
      (castC (trans (allNames-guard Γ) (front-names fr)) (elabC-sc (guard Γ) t wt)))
  elabNest-sc _ _ _ _ (branch _ _) () | good _ | bad-free _
  elabNest-sc _ _ _ _ (branch _ _) () | good _ | bad-unguarded
  elabNest-sc _ _ _ _ (branch _ _) () | bad-free _ | _
  elabNest-sc _ _ _ _ (branch _ _) () | bad-unguarded | _
  elabNest-sc _ Γ _ _ (pcase _ as) eq with elabArms Γ as
  elabNest-sc _ _ _ _ (pcase _ _) refl | good _ = sc-mu sc-case
  elabNest-sc _ _ _ _ (pcase _ _) () | bad-free _
  elabNest-sc _ _ _ _ (pcase _ _) () | bad-unguarded
  elabNest-sc xs Γ Γ0 fr (svar x) eq with find x Γ in fd
  elabNest-sc _ _ _ fr (svar _) refl | just gua = sc-var (find-gua-tail fr fd)
  elabNest-sc _ _ _ _ (svar _) () | just ung
  elabNest-sc _ _ _ _ (svar _) () | nothing
  elabNest-sc xs Γ Γ0 fr (mu y s) eq =
    elabNest-sc (y ∷ xs) ((y , ung) ∷ Γ) Γ0 (front-ung fr) s eq

load : CExp → Maybe (Table × ℕ)
load c = compileC [] c []

loadS : SExp → Maybe (Table × ℕ)
loadS s with elabC [] s
... | good c = load c
... | bad-free _ = nothing
... | bad-unguarded = nothing

loadS-good : ∀ s c → elabC [] s ≡ good c → loadS s ≡ load c
loadS-good s c eq with elabC [] s
loadS-good s c refl | good .c = refl
loadS-good s c () | bad-free _
loadS-good s c () | bad-unguarded

-- Every closed elaboration compiles. The entry is inside the table
-- and every edge the table stores is inside the table.
closed-load : ∀ s c → elabC [] s ≡ good c →
  ∃ λ t → ∃ λ i →
    loadS s ≡ just (t , i) × i < length t × AllB (length t) t
closed-load s c eq with
  compileC-ok [] c [] [] cov-[] ids-[] all-[] (elabC-sc [] s eq)
... | loaded t i eqc inb bok _ =
  t , i , trans (loadS-good s c eq) eqc , inb , bok

------------------------------------------------------------------------
-- Worked protocols. `loopS` is `rec X. send Nat X`: the residual of
-- a send is the same node, so the protocol is not strictly smaller.
-- `endS` unfolds one send and one receive and then stops. `rec X. X`
-- is refused by elaboration, so it has no derivative. `shadowS` pins
-- the lexical edge: after the inner send, `Z` returns to the outer
-- choice, and the inner `Y` is not the continuation. `compiled`
-- says that node is `unfold`.
------------------------------------------------------------------------

loopS : SExp
loopS = mu "X" (send nat (svar "X"))

loopT : Table
loopT = s-send nat 0 ∷ []

loop-load : loadS loopS ≡ just (loopT , 0)
loop-load = refl

loop-var : compileC (("X" , 0) ∷ []) (c-var "X") (s-inert ∷ [])
  ≡ just (s-inert ∷ [] , 0)
loop-var = var-jumps (("X" , 0) ∷ []) "X" (s-inert ∷ []) 0 refl

loop-once : δ loopT (say out nat vzero) 0 ≡ just 0
loop-once =
  trans (δ-send loopT nat vzero 0 0 refl refl) (land-yes 1 0 (s≤s z≤n))

loop-not-smaller : δ loopT (say out nat vzero) 0 ≡ just 0
loop-not-smaller = loop-once

loop-leg : Leg loopT (say out nat vzero ∷ say out nat vzero ∷ []) 0
loop-leg = δ-sound loop-once (δ-sound loop-once (halt (s≤s z≤n)))

loop-word : δ* loopT (say out nat vzero ∷ say out nat vzero ∷ []) 0 ≡ just 0
loop-word = refl

loop-closed : 0 ∈ closure loopT
loop-closed =
  δ*-closed {loopT} {say out nat vzero ∷ say out nat vzero ∷ []} {0} {0} loop-word

loop-acc : accept loopT (say out nat vzero ∷ say out nat vzero ∷ []) 0 ≡ true
loop-acc = accept-complete loop-leg

loop-residual : Is-just (δ* loopT (say out nat vzero ∷ []) 0)
loop-residual =
  legal⇒residual {loopT} {say out nat vzero ∷ []} {0}
    (δ-sound loop-once (halt (s≤s z≤n)))

loop-tot : ∃ λ t → ∃ λ i →
  loadS loopS ≡ just (t , i) × i < length t × AllB (length t) t
loop-tot = closed-load loopS _ refl

endS : SExp
endS = mu "X" (send nat (recv bit end))

endT : Table
endT = s-send nat 1 ∷ s-recv bit 2 ∷ s-end ∷ []

end-load : loadS endS ≡ just (endT , 0)
end-load = refl

end-word : δ* endT (say out nat vzero ∷ say inn bit b0 ∷ []) 0 ≡ just 2
end-word = refl

end-closed : 2 ∈ closure endT
end-closed =
  δ*-closed {endT} {say out nat vzero ∷ say inn bit b0 ∷ []} {0} {2} end-word

end-three : δ* endT (say out nat vzero ∷ say inn bit b0 ∷ say out nat vzero ∷ []) 0
  ≡ nothing
end-three = refl

end-illegal : ¬ Leg endT (say out nat vzero ∷ say inn bit b0 ∷ say out nat vzero ∷ []) 0
end-illegal l = no-just (legal⇒residual l) end-three

chS : SExp
chS = mu "X" (choose (send nat (svar "X")) end)

chT : Table
chT = s-choose 1 2 ∷ s-send nat 0 ∷ s-end ∷ []

ch-load : loadS chS ≡ just (chT , 0)
ch-load = refl

ch-back : δ* chT (sel out b0 ∷ say out nat vzero ∷ []) 0 ≡ just 0
ch-back = refl

ch-closed : 0 ∈ closure chT
ch-closed =
  δ*-closed {chT} {sel out b0 ∷ say out nat vzero ∷ []} {0} {0} ch-back

unguarded-no-deriv : loadS (mu "X" (svar "X")) ≡ nothing
unguarded-no-deriv = refl

free-no-deriv : loadS (svar "X") ≡ nothing
free-no-deriv = refl

inertS : SExp
inertS = dsend "n" nat end

inert-load : loadS inertS ≡ just (s-inert ∷ [] , 0)
inert-load = refl

inert-stuck : δ (s-inert ∷ []) (say out nat vzero) 0 ≡ nothing
inert-stuck = refl

shadowS : SExp
shadowS =
  mu "Z" (mu "Y"
    (choose (recv bit (svar "Y")) (mu "Y" (send nat (svar "Z")))))

shadowT : Table
shadowT = s-choose 1 2 ∷ s-recv bit 0 ∷ s-send nat 0 ∷ []

shadow-load : loadS shadowS ≡ just (shadowT , 0)
shadow-load = refl
