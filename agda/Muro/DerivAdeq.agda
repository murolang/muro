------------------------------------------------------------------------
-- Adequacy of the guarded-recursive derivative.
--
-- `Muro.DerivRec` compiles a guarded protocol to a finite table and
-- proves `Leg`, `accept`, and `δ*` against that table. This module
-- is the semantic map. `denote t i` is the coinductive protocol the
-- node names: the slot is the observation, and each stored index is
-- the continuation. `Leg∞` reads that observation. On a table whose
-- edges stay inside it, `Leg` and `Leg∞` are the same predicate, and
-- a successful `δ*` is the node `walk∞` reaches.
--
-- `leg⇔∞` identifies `Leg` with `Leg∞` when every edge lands inside
-- the table and the index is in range. `δ*-denote` says a successful
-- `δ*` is the node `walk∞` reaches, so that node is the residual.
-- `accept⇔∞` is the same test read off `accept`.
--
-- `embed` sends a finite `Proto` to an `∞Proto`. Forms this fragment
-- does not step embed as `vacant`. `prefix⇔∞` says `Muro.Prefix.Leg`
-- is `Leg∞` of that embedding, including the empty prefix of a
-- dependent, evidence, indexed, or case protocol.
--
-- An inert slot denotes `vacant`. `inert-not-unfold` says that
-- observation is not the unfolding of one of those heads.
-- `loop-sim`, `end-sim`, `ch-sim`, `flat-sim`, and `nest-sim` are
-- bisimulations of compiled nodes with `unfold`. `nest-sim` is the
-- jump out of an inner binding: `Y` stays in the environment and `X`
-- still reads the outer body. `shadow-disagree` is the refusal for
-- `shadowS`, which rebinds `Y`. After the inner send, `cont` keeps
-- that environment, and the next left arm is a choice on the table
-- and a send in `unfold`. There is no theorem that every successful
-- closed elaboration denotes `unfold`.
--
-- Nothing here is added to `Tm`. The Elixir checker does not compute
-- this derivative.
------------------------------------------------------------------------

{-# OPTIONS --safe --guardedness #-}

module Muro.DerivAdeq where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Nat.Base using (ℕ; suc; _<_; s≤s; z≤n) renaming (zero to nzero)
open import Data.Nat.Properties using (_≟_; _<?_)
open import Data.Product using (_×_; _,_; proj₁; proj₂; ∃; Σ; ∃-syntax)
open import Data.String.Base using (String)
open import Data.String.Properties using () renaming (_≟_ to _≟s_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Nullary.Decidable.Core
  using (Dec) renaming (yes to yes′; no to no′)

open import Muro.DerivRec
open import Muro.Session using
  ( Ty; Val; Proto; nat; bit; b0; b1; fits; ty≟
  ; zero
  )
  renaming
  ( end to Pend; send to Psend; recv to Precv
  ; choose to Pchoose; branch to Pbranch
  ; dsend to Pdsend; drecv to Pdrecv
  ; esend to Pesend; erecv to Perecv
  ; isend to Pisend; irecv to Pirecv
  ; pcase to Ppcase
  )

import Muro.Prefix as P
open P using (Mv; say; sel; out; inn)
import Muro.Rec as R

open R using
  ( GExp; CExp; SExp; Env; Elab
  ; g-end; g-send; g-recv; g-dsend; g-drecv; g-esend; g-erecv
  ; g-isend; g-irecv; g-choose; g-branch; g-case
  ; c-emb; c-var; c-mu
  ; end; send; recv; dsend; drecv; esend; erecv; isend; irecv
  ; choose; branch; pcase; svar; mu
  ; good; bad-free; bad-unguarded
  ; elabC; lookupG; bindAll; cont; unfold
  ; ∞Proto; Arms∞; _~_; _~S_; _~A_
  ; a-nil; a-cons
  ; ~end; ~send; ~recv; ~dsend; ~drecv; ~esend; ~erecv
  ; ~isend; ~irecv; ~choose; ~branch; ~case
  ; ~anil; ~acons
  )
open R.∞Proto using (observe)
open R.Arms∞ using (ahead)
open R._~_ using (obs)
open R._~A_ using (aobs)

------------------------------------------------------------------------
-- Denotation. The slot at `i` is one observation. Each continuation
-- index is this function again, so the clause is guarded.
--
-- `vacant` is the observation of an index the table does not have
-- and of an inert slot. It is `s-end` so the function is total. It
-- is not the meaning of `end`, and it is not the unfolding of a
-- dependent send or receive, an evidence bound, an indexed bit, or
-- a case. Those forms are not given a derivative here.
------------------------------------------------------------------------

vacant : ∞Proto
observe vacant = R.s-end

denote : Table → ℕ → ∞Proto
observe (denote t i) with lookup t i
... | just s-end = R.s-end
... | just (s-send A j) = R.s-send A (denote t j)
... | just (s-recv A j) = R.s-recv A (denote t j)
... | just (s-choose j k) = R.s-choose (denote t j) (denote t k)
... | just (s-branch j k) = R.s-branch (denote t j) (denote t k)
... | just s-inert = R.s-end
... | nothing = R.s-end

------------------------------------------------------------------------
-- A finite word on an infinite protocol. The empty word stops. A
-- move reads `observe` and continues on the protocol that
-- observation names. No clause steps a dependent, evidence, indexed,
-- or case observation, and none steps `vacant`.
------------------------------------------------------------------------

data Leg∞ : List Mv → ∞Proto → Set where
  halt∞ : ∀ {p} → Leg∞ [] p

  send∞ : ∀ {A v ms p q} →
    observe p ≡ R.s-send A q →
    fits v ≡ true →
    Leg∞ ms q →
    Leg∞ (say out A v ∷ ms) p

  recv∞ : ∀ {A v ms p q} →
    observe p ≡ R.s-recv A q →
    fits v ≡ true →
    Leg∞ ms q →
    Leg∞ (say inn A v ∷ ms) p

  c0∞ : ∀ {ms p q r} →
    observe p ≡ R.s-choose q r →
    Leg∞ ms q →
    Leg∞ (sel out b0 ∷ ms) p

  c1∞ : ∀ {ms p q r} →
    observe p ≡ R.s-choose q r →
    Leg∞ ms r →
    Leg∞ (sel out b1 ∷ ms) p

  b0∞ : ∀ {ms p q r} →
    observe p ≡ R.s-branch q r →
    Leg∞ ms q →
    Leg∞ (sel inn b0 ∷ ms) p

  b1∞ : ∀ {ms p q r} →
    observe p ≡ R.s-branch q r →
    Leg∞ ms r →
    Leg∞ (sel inn b1 ∷ ms) p

obs-end : ∀ {t i} → lookup t i ≡ just s-end →
  observe (denote t i) ≡ R.s-end
obs-end eq rewrite eq = refl

obs-send : ∀ {t i A j} → lookup t i ≡ just (s-send A j) →
  observe (denote t i) ≡ R.s-send A (denote t j)
obs-send eq rewrite eq = refl

obs-recv : ∀ {t i A j} → lookup t i ≡ just (s-recv A j) →
  observe (denote t i) ≡ R.s-recv A (denote t j)
obs-recv eq rewrite eq = refl

obs-choose : ∀ {t i j k} → lookup t i ≡ just (s-choose j k) →
  observe (denote t i) ≡ R.s-choose (denote t j) (denote t k)
obs-choose eq rewrite eq = refl

obs-branch : ∀ {t i j k} → lookup t i ≡ just (s-branch j k) →
  observe (denote t i) ≡ R.s-branch (denote t j) (denote t k)
obs-branch eq rewrite eq = refl

-- A table derivation is a semantic derivation. The continuation
-- index of a `Leg` step is in range (`leg-in`), and `denote` reads
-- that same index.
leg→∞ : ∀ {t ms i} → Leg t ms i → Leg∞ ms (denote t i)
leg→∞ (halt _) = halt∞
leg→∞ (go-send lk fv l) = send∞ (obs-send lk) fv (leg→∞ l)
leg→∞ (go-recv lk fv l) = recv∞ (obs-recv lk) fv (leg→∞ l)
leg→∞ (go-c0 lk l) = c0∞ (obs-choose lk) (leg→∞ l)
leg→∞ (go-c1 lk l) = c1∞ (obs-choose lk) (leg→∞ l)
leg→∞ (go-b0 lk l) = b0∞ (obs-branch lk) (leg→∞ l)
leg→∞ (go-b1 lk l) = b1∞ (obs-branch lk) (leg→∞ l)

at : ∀ {n s} t i → AllB n t → lookup t i ≡ just s → Bnd n s
at [] _ all-[] ()
at (x ∷ _) nzero (all-∷ b _) refl = b
at (_ ∷ t) (suc i) (all-∷ _ rest) eq = at t i rest eq

all-at : ∀ {n t i s} → AllB n t → lookup t i ≡ just s → Bnd n s
all-at {t = t} {i = i} bok eq = at t i bok eq

-- The other direction needs a table whose edges land inside it.
-- Otherwise a slot can name an index that `Leg` refuses and
-- `denote` still observes, and the empty word is a `Leg∞` prefix
-- of an index the table does not have.

lookup-go : ∀ t i → i < length t → Σ Slot (λ s → lookup t i ≡ just s)
lookup-go [] _ ()
lookup-go (s ∷ _) nzero _ = s , refl
lookup-go (_ ∷ t) (suc i) (s≤s p) = lookup-go t i p

lookup-some : ∀ {t i} → i < length t → Σ Slot (λ s → lookup t i ≡ just s)
lookup-some {t = t} {i = i} p = lookup-go t i p

send-inv : ∀ {t i A q s} →
  lookup t i ≡ just s →
  Bnd (length t) s →
  observe (denote t i) ≡ R.s-send A q →
  Σ ℕ (λ j → lookup t i ≡ just (s-send A j) × q ≡ denote t j × j < length t)
send-inv {s = s-send B j} lk (bnd-send jb) eq rewrite lk with eq
... | refl = j , refl , refl , jb
send-inv {s = s-end} lk _ eq rewrite lk with eq
... | ()
send-inv {s = s-recv _ _} lk _ eq rewrite lk with eq
... | ()
send-inv {s = s-choose _ _} lk _ eq rewrite lk with eq
... | ()
send-inv {s = s-branch _ _} lk _ eq rewrite lk with eq
... | ()
send-inv {s = s-inert} lk _ eq rewrite lk with eq
... | ()

recv-inv : ∀ {t i A q s} →
  lookup t i ≡ just s →
  Bnd (length t) s →
  observe (denote t i) ≡ R.s-recv A q →
  Σ ℕ (λ j → lookup t i ≡ just (s-recv A j) × q ≡ denote t j × j < length t)
recv-inv {s = s-recv B j} lk (bnd-recv jb) eq rewrite lk with eq
... | refl = j , refl , refl , jb
recv-inv {s = s-end} lk _ eq rewrite lk with eq
... | ()
recv-inv {s = s-send _ _} lk _ eq rewrite lk with eq
... | ()
recv-inv {s = s-choose _ _} lk _ eq rewrite lk with eq
... | ()
recv-inv {s = s-branch _ _} lk _ eq rewrite lk with eq
... | ()
recv-inv {s = s-inert} lk _ eq rewrite lk with eq
... | ()

choose-inv : ∀ {t i q r s} →
  lookup t i ≡ just s →
  Bnd (length t) s →
  observe (denote t i) ≡ R.s-choose q r →
  Σ ℕ (λ j → Σ ℕ (λ k →
    lookup t i ≡ just (s-choose j k) ×
    q ≡ denote t j × r ≡ denote t k ×
    j < length t × k < length t))
choose-inv {s = s-choose j k} lk (bnd-choose jb kb) eq rewrite lk with eq
... | refl = j , k , refl , refl , refl , jb , kb
choose-inv {s = s-end} lk _ eq rewrite lk with eq
... | ()
choose-inv {s = s-send _ _} lk _ eq rewrite lk with eq
... | ()
choose-inv {s = s-recv _ _} lk _ eq rewrite lk with eq
... | ()
choose-inv {s = s-branch _ _} lk _ eq rewrite lk with eq
... | ()
choose-inv {s = s-inert} lk _ eq rewrite lk with eq
... | ()

branch-inv : ∀ {t i q r s} →
  lookup t i ≡ just s →
  Bnd (length t) s →
  observe (denote t i) ≡ R.s-branch q r →
  Σ ℕ (λ j → Σ ℕ (λ k →
    lookup t i ≡ just (s-branch j k) ×
    q ≡ denote t j × r ≡ denote t k ×
    j < length t × k < length t))
branch-inv {s = s-branch j k} lk (bnd-branch jb kb) eq rewrite lk with eq
... | refl = j , k , refl , refl , refl , jb , kb
branch-inv {s = s-end} lk _ eq rewrite lk with eq
... | ()
branch-inv {s = s-send _ _} lk _ eq rewrite lk with eq
... | ()
branch-inv {s = s-recv _ _} lk _ eq rewrite lk with eq
... | ()
branch-inv {s = s-choose _ _} lk _ eq rewrite lk with eq
... | ()
branch-inv {s = s-inert} lk _ eq rewrite lk with eq
... | ()

-- `i < length t` is an index into a `foldr`. A `with` on
-- `lookup-go` asks Agda to invert that index and the inversion
-- gives up. The pair is an ordinary argument instead.
∞→leg : ∀ {t ms i} → AllB (length t) t → i < length t →
  Leg∞ ms (denote t i) → Leg t ms i
∞→leg {ms = []} _ ib halt∞ = halt ib
∞→leg {t} {ms = say out _ _ ∷ ms} {i = i} bok ib (send∞ eq fv l) =
  send-go (lookup-go t i ib)
  where
  send-go : Σ Slot (λ s → lookup t i ≡ just s) → Leg t (say out _ _ ∷ ms) i
  send-go (_ , lk) = send-done (send-inv lk (all-at bok lk) eq)
    where
    send-done :
      Σ ℕ (λ j → lookup t i ≡ just (s-send _ j) × _ ≡ denote t j × j < length t) →
      Leg t (say out _ _ ∷ ms) i
    send-done (j , lk′ , q≡ , jb) =
      go-send lk′ fv (∞→leg bok jb (subst (Leg∞ ms) q≡ l))
∞→leg {t} {ms = say inn _ _ ∷ ms} {i = i} bok ib (recv∞ eq fv l) =
  recv-go (lookup-go t i ib)
  where
  recv-go : Σ Slot (λ s → lookup t i ≡ just s) → Leg t (say inn _ _ ∷ ms) i
  recv-go (_ , lk) = recv-done (recv-inv lk (all-at bok lk) eq)
    where
    recv-done :
      Σ ℕ (λ j → lookup t i ≡ just (s-recv _ j) × _ ≡ denote t j × j < length t) →
      Leg t (say inn _ _ ∷ ms) i
    recv-done (j , lk′ , q≡ , jb) =
      go-recv lk′ fv (∞→leg bok jb (subst (Leg∞ ms) q≡ l))
∞→leg {t} {ms = sel out b0 ∷ ms} {i = i} bok ib (c0∞ eq l) =
  c0-go (lookup-go t i ib)
  where
  c0-go : Σ Slot (λ s → lookup t i ≡ just s) → Leg t (sel out b0 ∷ ms) i
  c0-go (_ , lk) = c0-done (choose-inv lk (all-at bok lk) eq)
    where
    c0-done :
      Σ ℕ (λ j → Σ ℕ (λ k →
        lookup t i ≡ just (s-choose j k) × _ ≡ denote t j × _ ≡ denote t k ×
        j < length t × k < length t)) →
      Leg t (sel out b0 ∷ ms) i
    c0-done (j , _ , lk′ , q≡ , _ , jb , _) =
      go-c0 lk′ (∞→leg bok jb (subst (Leg∞ ms) q≡ l))
∞→leg {t} {ms = sel out b1 ∷ ms} {i = i} bok ib (c1∞ eq l) =
  c1-go (lookup-go t i ib)
  where
  c1-go : Σ Slot (λ s → lookup t i ≡ just s) → Leg t (sel out b1 ∷ ms) i
  c1-go (_ , lk) = c1-done (choose-inv lk (all-at bok lk) eq)
    where
    c1-done :
      Σ ℕ (λ j → Σ ℕ (λ k →
        lookup t i ≡ just (s-choose j k) × _ ≡ denote t j × _ ≡ denote t k ×
        j < length t × k < length t)) →
      Leg t (sel out b1 ∷ ms) i
    c1-done (_ , k , lk′ , _ , r≡ , _ , kb) =
      go-c1 lk′ (∞→leg bok kb (subst (Leg∞ ms) r≡ l))
∞→leg {t} {ms = sel inn b0 ∷ ms} {i = i} bok ib (b0∞ eq l) =
  b0-go (lookup-go t i ib)
  where
  b0-go : Σ Slot (λ s → lookup t i ≡ just s) → Leg t (sel inn b0 ∷ ms) i
  b0-go (_ , lk) = b0-done (branch-inv lk (all-at bok lk) eq)
    where
    b0-done :
      Σ ℕ (λ j → Σ ℕ (λ k →
        lookup t i ≡ just (s-branch j k) × _ ≡ denote t j × _ ≡ denote t k ×
        j < length t × k < length t)) →
      Leg t (sel inn b0 ∷ ms) i
    b0-done (j , _ , lk′ , q≡ , _ , jb , _) =
      go-b0 lk′ (∞→leg bok jb (subst (Leg∞ ms) q≡ l))
∞→leg {t} {ms = sel inn b1 ∷ ms} {i = i} bok ib (b1∞ eq l) =
  b1-go (lookup-go t i ib)
  where
  b1-go : Σ Slot (λ s → lookup t i ≡ just s) → Leg t (sel inn b1 ∷ ms) i
  b1-go (_ , lk) = b1-done (branch-inv lk (all-at bok lk) eq)
    where
    b1-done :
      Σ ℕ (λ j → Σ ℕ (λ k →
        lookup t i ≡ just (s-branch j k) × _ ≡ denote t j × _ ≡ denote t k ×
        j < length t × k < length t)) →
      Leg t (sel inn b1 ∷ ms) i
    b1-done (_ , k , lk′ , _ , r≡ , _ , kb) =
      go-b1 lk′ (∞→leg bok kb (subst (Leg∞ ms) r≡ l))

-- In range, and only then: an index the table does not have still
-- has the empty word as a `Leg∞` prefix, and `Leg` refuses it.
leg⇔∞ : ∀ {t ms i} → AllB (length t) t → i < length t →
  Leg t ms i ⇔ Leg∞ ms (denote t i)
leg⇔∞ bok ib = mk⇔ leg→∞ (∞→leg bok ib)

------------------------------------------------------------------------
-- One step of an infinite protocol, then the node a finite word
-- reaches. `stepS` is the same case split as `step`, read off the
-- observation instead of a slot.
------------------------------------------------------------------------

keepP : Bool → ∞Proto → Maybe ∞Proto
keepP true q = just q
keepP false _ = nothing

stepS : Mv → R.SStep ∞Proto → Maybe ∞Proto
stepS (say out A v) (R.s-send B q) with ty≟ A B
... | yes′ refl = keepP (fits v) q
... | no′ _ = nothing
stepS (say out _ _) _ = nothing
stepS (say inn A v) (R.s-recv B q) with ty≟ A B
... | yes′ refl = keepP (fits v) q
... | no′ _ = nothing
stepS (say inn _ _) _ = nothing
stepS (sel out b0) (R.s-choose q _) = just q
stepS (sel out b0) _ = nothing
stepS (sel out b1) (R.s-choose _ r) = just r
stepS (sel out b1) _ = nothing
stepS (sel inn b0) (R.s-branch q _) = just q
stepS (sel inn b0) _ = nothing
stepS (sel inn b1) (R.s-branch _ r) = just r
stepS (sel inn b1) _ = nothing

step∞ : Mv → ∞Proto → Maybe ∞Proto
step∞ m p = stepS m (observe p)

walk∞ : List Mv → ∞Proto → Maybe ∞Proto
walk∞ [] p = just p
walk∞ (m ∷ ms) p = step∞ m p >>= walk∞ ms

-- The lookup equality stays a hypothesis. `rewrite` then still sees
-- `lookup` inside `δ` and inside `observe`. A `with` on that lookup
-- reduces the goal first, and the same rewrite no longer matches.

out-send : ∀ t i A v B j k →
  lookup t i ≡ just (s-send B j) →
  j < length t →
  δ t (say out A v) i ≡ just k →
  step∞ (say out A v) (denote t i) ≡ just (denote t k)
out-send t i A v B j k lk jb eq rewrite lk with ty≟ A B
... | no′ _ = ⊥-elim (nothing≢just eq)
... | yes′ refl with fits v
... | false = ⊥-elim (nothing≢just eq)
... | true rewrite land-yes (length t) j jb | just-inj eq = refl

inn-send : ∀ t i A v B j k →
  lookup t i ≡ just (s-recv B j) →
  j < length t →
  δ t (say inn A v) i ≡ just k →
  step∞ (say inn A v) (denote t i) ≡ just (denote t k)
inn-send t i A v B j k lk jb eq rewrite lk with ty≟ A B
... | no′ _ = ⊥-elim (nothing≢just eq)
... | yes′ refl with fits v
... | false = ⊥-elim (nothing≢just eq)
... | true rewrite land-yes (length t) j jb | just-inj eq = refl

c0-finish : ∀ {t i j k k′} →
  lookup t i ≡ just (s-choose j k) →
  j < length t →
  δ t (sel out b0) i ≡ just k′ →
  step∞ (sel out b0) (denote t i) ≡ just (denote t k′)
c0-finish {t} {j = j} lk jb eq rewrite lk | land-yes (length t) j jb | just-inj eq = refl

c1-finish : ∀ {t i j k k′} →
  lookup t i ≡ just (s-choose j k) →
  k < length t →
  δ t (sel out b1) i ≡ just k′ →
  step∞ (sel out b1) (denote t i) ≡ just (denote t k′)
c1-finish {t} {k = k} lk kb eq rewrite lk | land-yes (length t) k kb | just-inj eq = refl

b0-finish : ∀ {t i j k k′} →
  lookup t i ≡ just (s-branch j k) →
  j < length t →
  δ t (sel inn b0) i ≡ just k′ →
  step∞ (sel inn b0) (denote t i) ≡ just (denote t k′)
b0-finish {t} {j = j} lk jb eq rewrite lk | land-yes (length t) j jb | just-inj eq = refl

b1-finish : ∀ {t i j k k′} →
  lookup t i ≡ just (s-branch j k) →
  k < length t →
  δ t (sel inn b1) i ≡ just k′ →
  step∞ (sel inn b1) (denote t i) ≡ just (denote t k′)
b1-finish {t} {k = k} lk kb eq rewrite lk | land-yes (length t) k kb | just-inj eq = refl

out-step : ∀ t A v {i k} → AllB (length t) t →
  δ t (say out A v) i ≡ just k →
  step∞ (say out A v) (denote t i) ≡ just (denote t k)
out-step t A v {i} {k} bok eq = out-on (lookup t i) refl eq
  where
  out-on : (s : Maybe Slot) → lookup t i ≡ s →
    δ t (say out A v) i ≡ just k →
    step∞ (say out A v) (denote t i) ≡ just (denote t k)
  out-on (just (s-send _ j)) lk eq1 with all-at bok lk
  ... | bnd-send jb = out-send t i A v _ j k lk jb eq1
  out-on (just s-end) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  out-on (just (s-recv _ _)) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  out-on (just (s-choose _ _)) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  out-on (just (s-branch _ _)) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  out-on (just s-inert) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  out-on nothing lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)

inn-step : ∀ t A v {i k} → AllB (length t) t →
  δ t (say inn A v) i ≡ just k →
  step∞ (say inn A v) (denote t i) ≡ just (denote t k)
inn-step t A v {i} {k} bok eq = inn-on (lookup t i) refl eq
  where
  inn-on : (s : Maybe Slot) → lookup t i ≡ s →
    δ t (say inn A v) i ≡ just k →
    step∞ (say inn A v) (denote t i) ≡ just (denote t k)
  inn-on (just (s-recv _ j)) lk eq1 with all-at bok lk
  ... | bnd-recv jb = inn-send t i A v _ j k lk jb eq1
  inn-on (just s-end) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  inn-on (just (s-send _ _)) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  inn-on (just (s-choose _ _)) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  inn-on (just (s-branch _ _)) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  inn-on (just s-inert) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  inn-on nothing lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)

c0-step : ∀ t {i k} → AllB (length t) t →
  δ t (sel out b0) i ≡ just k →
  step∞ (sel out b0) (denote t i) ≡ just (denote t k)
c0-step t {i} {k} bok eq = c0-on (lookup t i) refl eq
  where
  c0-on : (s : Maybe Slot) → lookup t i ≡ s →
    δ t (sel out b0) i ≡ just k →
    step∞ (sel out b0) (denote t i) ≡ just (denote t k)
  c0-on (just (s-choose j _)) lk eq1 with all-at bok lk
  ... | bnd-choose jb _ = c0-finish lk jb eq1
  c0-on (just s-end) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  c0-on (just (s-send _ _)) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  c0-on (just (s-recv _ _)) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  c0-on (just (s-branch _ _)) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  c0-on (just s-inert) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  c0-on nothing lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)

c1-step : ∀ t {i k} → AllB (length t) t →
  δ t (sel out b1) i ≡ just k →
  step∞ (sel out b1) (denote t i) ≡ just (denote t k)
c1-step t {i} {k} bok eq = c1-on (lookup t i) refl eq
  where
  c1-on : (s : Maybe Slot) → lookup t i ≡ s →
    δ t (sel out b1) i ≡ just k →
    step∞ (sel out b1) (denote t i) ≡ just (denote t k)
  c1-on (just (s-choose _ j)) lk eq1 with all-at bok lk
  ... | bnd-choose _ kb = c1-finish lk kb eq1
  c1-on (just s-end) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  c1-on (just (s-send _ _)) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  c1-on (just (s-recv _ _)) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  c1-on (just (s-branch _ _)) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  c1-on (just s-inert) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  c1-on nothing lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)

b0-step : ∀ t {i k} → AllB (length t) t →
  δ t (sel inn b0) i ≡ just k →
  step∞ (sel inn b0) (denote t i) ≡ just (denote t k)
b0-step t {i} {k} bok eq = b0-on (lookup t i) refl eq
  where
  b0-on : (s : Maybe Slot) → lookup t i ≡ s →
    δ t (sel inn b0) i ≡ just k →
    step∞ (sel inn b0) (denote t i) ≡ just (denote t k)
  b0-on (just (s-branch j _)) lk eq1 with all-at bok lk
  ... | bnd-branch jb _ = b0-finish lk jb eq1
  b0-on (just s-end) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  b0-on (just (s-send _ _)) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  b0-on (just (s-recv _ _)) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  b0-on (just (s-choose _ _)) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  b0-on (just s-inert) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  b0-on nothing lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)

b1-step : ∀ t {i k} → AllB (length t) t →
  δ t (sel inn b1) i ≡ just k →
  step∞ (sel inn b1) (denote t i) ≡ just (denote t k)
b1-step t {i} {k} bok eq = b1-on (lookup t i) refl eq
  where
  b1-on : (s : Maybe Slot) → lookup t i ≡ s →
    δ t (sel inn b1) i ≡ just k →
    step∞ (sel inn b1) (denote t i) ≡ just (denote t k)
  b1-on (just (s-branch _ j)) lk eq1 with all-at bok lk
  ... | bnd-branch _ kb = b1-finish lk kb eq1
  b1-on (just s-end) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  b1-on (just (s-send _ _)) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  b1-on (just (s-recv _ _)) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  b1-on (just (s-choose _ _)) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  b1-on (just s-inert) lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)
  b1-on nothing lk eq1 rewrite lk = ⊥-elim (nothing≢just eq1)

δ-step : ∀ {t m i k} → AllB (length t) t →
  δ t m i ≡ just k →
  step∞ m (denote t i) ≡ just (denote t k)
δ-step {t} {say out A v} bok eq = out-step t A v bok eq
δ-step {t} {say inn A v} bok eq = inn-step t A v bok eq
δ-step {t} {sel out b0} bok eq = c0-step t bok eq
δ-step {t} {sel out b1} bok eq = c1-step t bok eq
δ-step {t} {sel inn b0} bok eq = b0-step t bok eq
δ-step {t} {sel inn b1} bok eq = b1-step t bok eq

>>=-just : ∀ {A B : Set} {m : Maybe A} {f : A → Maybe B} {b : B} →
  (m >>= f) ≡ just b → Σ A (λ a → (m ≡ just a) × (f a ≡ just b))
>>=-just {m = just a} eq = a , refl , eq
>>=-just {m = nothing} ()

-- `step∞` unfolds to `stepS` of an observation, so rewriting that
-- application in the goal does not see the name `step∞`. The
-- equality is a hypothesis of `shift`, and `m` is still the name
-- the goal uses.
shift : ∀ {A : Set} {m : Maybe A} {f : A → Maybe A} {x y : A} →
  m ≡ just x →
  f x ≡ just y →
  (m >>= f) ≡ just y
shift eq1 eq2 rewrite eq1 = eq2

-- `landN` returns the index it was given. Splitting `i <? n` here
-- stays on the two numbers. `land-in` packages that fact with a
-- bound, and inverting the bound walks `length`.
land-same : ∀ n i j → landN n i ≡ just j → i ≡ j
land-same n i j eq with i <? n
... | yes′ _ = just-inj eq
... | no′ _ = ⊥-elim (nothing≢just eq)

-- A residual index is the protocol `walk∞` returns, definitionally
-- the denotation of that index.
δ*-denote : ∀ {t ms i j} → AllB (length t) t →
  δ* t ms i ≡ just j →
  walk∞ ms (denote t i) ≡ just (denote t j)
δ*-denote {t} {[]} {i} {j} _ eq rewrite land-same (length t) i j eq = refl
δ*-denote {t} {m ∷ ms} {i} {j} bok eq = δ*-go (>>=-just eq)
  where
  δ*-go :
    Σ ℕ (λ k → (δ t m i ≡ just k) × (δ* t ms k ≡ just j)) →
    walk∞ (m ∷ ms) (denote t i) ≡ just (denote t j)
  δ*-go (k , eq1 , eq2) =
    shift {m = step∞ m (denote t i)} {f = walk∞ ms}
          (δ-step {t} {m} {i} {k} bok eq1)
          (δ*-denote {t} {ms} {k} {j} bok eq2)

mutual
  ~refl : (p : ∞Proto) → p ~ p
  ~reflA : (as : Arms∞) → as ~A as

  obs (~refl p) with observe p
  ... | R.s-end = ~end
  ... | R.s-send A q = ~send (~refl q)
  ... | R.s-recv A q = ~recv (~refl q)
  ... | R.s-dsend x A q = ~dsend (~refl q)
  ... | R.s-drecv x A q = ~drecv (~refl q)
  ... | R.s-esend x e q = ~esend (~refl q)
  ... | R.s-erecv x e q = ~erecv (~refl q)
  ... | R.s-isend x q r = ~isend (~refl q) (~refl r)
  ... | R.s-irecv x q r = ~irecv (~refl q) (~refl r)
  ... | R.s-choose q r = ~choose (~refl q) (~refl r)
  ... | R.s-branch q r = ~branch (~refl q) (~refl r)
  ... | R.s-case scrut as = ~case (~reflA as)

  aobs (~reflA as) with ahead as
  ... | a-nil = ~anil
  ... | a-cons c q qs = ~acons (~refl q) (~reflA qs)

-- The walked protocol is bisimilar to the residual node. The
-- equality above makes the two protocols the same node.
residual-denote : ∀ {t ms i j} →
  AllB (length t) t →
  δ* t ms i ≡ just j →
  Σ ∞Proto (λ q → walk∞ ms (denote t i) ≡ just q × (denote t j ~ q))
residual-denote {t = t} {ms = ms} {i = i} {j = j} bok eq =
  denote t j , δ*-denote {t} {ms} {i} {j} bok eq , ~refl (denote t j)

accept-sound∞ : ∀ t ms i → accept t ms i ≡ true → Leg∞ ms (denote t i)
accept-sound∞ t ms i eq = leg→∞ (accept-sound t ms i eq)

accept-complete∞ : ∀ t ms i →
  AllB (length t) t →
  i < length t →
  Leg∞ ms (denote t i) →
  accept t ms i ≡ true
accept-complete∞ t ms i bok ib l = accept-complete (∞→leg bok ib l)

accept⇔∞ : ∀ {t ms i} → AllB (length t) t → i < length t →
  (accept t ms i ≡ true) ⇔ Leg∞ ms (denote t i)
accept⇔∞ bok ib =
  mk⇔ (λ eq → accept-sound∞ _ _ _ eq) (accept-complete∞ _ _ _ bok ib)

------------------------------------------------------------------------
-- Finite protocols. `vacant` is the image of a head this fragment
-- does not step. `Prefix.Leg` allows only the empty word there, and
-- so does `Leg∞`.
------------------------------------------------------------------------

embed : Proto → ∞Proto
observe (embed Pend) = R.s-end
observe (embed (Psend A p)) = R.s-send A (embed p)
observe (embed (Precv A p)) = R.s-recv A (embed p)
observe (embed (Pchoose p q)) = R.s-choose (embed p) (embed q)
observe (embed (Pbranch p q)) = R.s-branch (embed p) (embed q)
observe (embed (Pdsend _ _ _)) = R.s-end
observe (embed (Pdrecv _ _ _)) = R.s-end
observe (embed (Pesend _ _ _)) = R.s-end
observe (embed (Perecv _ _ _)) = R.s-end
observe (embed (Pisend _ _ _)) = R.s-end
observe (embed (Pirecv _ _ _)) = R.s-end
observe (embed (Ppcase _ _)) = R.s-end

prefix→∞ : ∀ {ms S} → P.Leg ms S → Leg∞ ms (embed S)
prefix→∞ P.halt = halt∞
prefix→∞ (P.go-send fv l) = send∞ refl fv (prefix→∞ l)
prefix→∞ (P.go-recv fv l) = recv∞ refl fv (prefix→∞ l)
prefix→∞ (P.go-c0 l) = c0∞ refl (prefix→∞ l)
prefix→∞ (P.go-c1 l) = c1∞ refl (prefix→∞ l)
prefix→∞ (P.go-b0 l) = b0∞ refl (prefix→∞ l)
prefix→∞ (P.go-b1 l) = b1∞ refl (prefix→∞ l)

∞→prefix : ∀ {ms S} → Leg∞ ms (embed S) → P.Leg ms S
∞→prefix halt∞ = P.halt
∞→prefix {S = Psend _ _} (send∞ refl fv l) = P.go-send fv (∞→prefix l)
∞→prefix {S = Pend} (send∞ () _ _)
∞→prefix {S = Precv _ _} (send∞ () _ _)
∞→prefix {S = Pchoose _ _} (send∞ () _ _)
∞→prefix {S = Pbranch _ _} (send∞ () _ _)
∞→prefix {S = Pdsend _ _ _} (send∞ () _ _)
∞→prefix {S = Pdrecv _ _ _} (send∞ () _ _)
∞→prefix {S = Pesend _ _ _} (send∞ () _ _)
∞→prefix {S = Perecv _ _ _} (send∞ () _ _)
∞→prefix {S = Pisend _ _ _} (send∞ () _ _)
∞→prefix {S = Pirecv _ _ _} (send∞ () _ _)
∞→prefix {S = Ppcase _ _} (send∞ () _ _)
∞→prefix {S = Precv _ _} (recv∞ refl fv l) = P.go-recv fv (∞→prefix l)
∞→prefix {S = Pend} (recv∞ () _ _)
∞→prefix {S = Psend _ _} (recv∞ () _ _)
∞→prefix {S = Pchoose _ _} (recv∞ () _ _)
∞→prefix {S = Pbranch _ _} (recv∞ () _ _)
∞→prefix {S = Pdsend _ _ _} (recv∞ () _ _)
∞→prefix {S = Pdrecv _ _ _} (recv∞ () _ _)
∞→prefix {S = Pesend _ _ _} (recv∞ () _ _)
∞→prefix {S = Perecv _ _ _} (recv∞ () _ _)
∞→prefix {S = Pisend _ _ _} (recv∞ () _ _)
∞→prefix {S = Pirecv _ _ _} (recv∞ () _ _)
∞→prefix {S = Ppcase _ _} (recv∞ () _ _)
∞→prefix {S = Pchoose _ _} (c0∞ refl l) = P.go-c0 (∞→prefix l)
∞→prefix {S = Pend} (c0∞ () _)
∞→prefix {S = Psend _ _} (c0∞ () _)
∞→prefix {S = Precv _ _} (c0∞ () _)
∞→prefix {S = Pbranch _ _} (c0∞ () _)
∞→prefix {S = Pdsend _ _ _} (c0∞ () _)
∞→prefix {S = Pdrecv _ _ _} (c0∞ () _)
∞→prefix {S = Pesend _ _ _} (c0∞ () _)
∞→prefix {S = Perecv _ _ _} (c0∞ () _)
∞→prefix {S = Pisend _ _ _} (c0∞ () _)
∞→prefix {S = Pirecv _ _ _} (c0∞ () _)
∞→prefix {S = Ppcase _ _} (c0∞ () _)
∞→prefix {S = Pchoose _ _} (c1∞ refl l) = P.go-c1 (∞→prefix l)
∞→prefix {S = Pend} (c1∞ () _)
∞→prefix {S = Psend _ _} (c1∞ () _)
∞→prefix {S = Precv _ _} (c1∞ () _)
∞→prefix {S = Pbranch _ _} (c1∞ () _)
∞→prefix {S = Pdsend _ _ _} (c1∞ () _)
∞→prefix {S = Pdrecv _ _ _} (c1∞ () _)
∞→prefix {S = Pesend _ _ _} (c1∞ () _)
∞→prefix {S = Perecv _ _ _} (c1∞ () _)
∞→prefix {S = Pisend _ _ _} (c1∞ () _)
∞→prefix {S = Pirecv _ _ _} (c1∞ () _)
∞→prefix {S = Ppcase _ _} (c1∞ () _)
∞→prefix {S = Pbranch _ _} (b0∞ refl l) = P.go-b0 (∞→prefix l)
∞→prefix {S = Pend} (b0∞ () _)
∞→prefix {S = Psend _ _} (b0∞ () _)
∞→prefix {S = Precv _ _} (b0∞ () _)
∞→prefix {S = Pchoose _ _} (b0∞ () _)
∞→prefix {S = Pdsend _ _ _} (b0∞ () _)
∞→prefix {S = Pdrecv _ _ _} (b0∞ () _)
∞→prefix {S = Pesend _ _ _} (b0∞ () _)
∞→prefix {S = Perecv _ _ _} (b0∞ () _)
∞→prefix {S = Pisend _ _ _} (b0∞ () _)
∞→prefix {S = Pirecv _ _ _} (b0∞ () _)
∞→prefix {S = Ppcase _ _} (b0∞ () _)
∞→prefix {S = Pbranch _ _} (b1∞ refl l) = P.go-b1 (∞→prefix l)
∞→prefix {S = Pend} (b1∞ () _)
∞→prefix {S = Psend _ _} (b1∞ () _)
∞→prefix {S = Precv _ _} (b1∞ () _)
∞→prefix {S = Pchoose _ _} (b1∞ () _)
∞→prefix {S = Pdsend _ _ _} (b1∞ () _)
∞→prefix {S = Pdrecv _ _ _} (b1∞ () _)
∞→prefix {S = Pesend _ _ _} (b1∞ () _)
∞→prefix {S = Perecv _ _ _} (b1∞ () _)
∞→prefix {S = Pisend _ _ _} (b1∞ () _)
∞→prefix {S = Pirecv _ _ _} (b1∞ () _)
∞→prefix {S = Ppcase _ _} (b1∞ () _)

prefix⇔∞ : ∀ {ms S} → P.Leg ms S ⇔ Leg∞ ms (embed S)
prefix⇔∞ = mk⇔ prefix→∞ ∞→prefix

------------------------------------------------------------------------
-- Inert slots and indices past the end of the table. Both observe
-- `s-end`. That is `vacant`, not the unfolding of a head the table
-- refuses to differentiate.
------------------------------------------------------------------------

out-of-range-end : ∀ {t i} → lookup t i ≡ nothing →
  observe (denote t i) ≡ R.s-end
out-of-range-end eq rewrite eq = refl

data DepHead : GExp → Set where
  dh-dsend : ∀ {x A c} → DepHead (g-dsend x A c)
  dh-drecv : ∀ {x A c} → DepHead (g-drecv x A c)
  dh-esend : ∀ {x e c} → DepHead (g-esend x e c)
  dh-erecv : ∀ {x e c} → DepHead (g-erecv x e c)
  dh-isend : ∀ {x c d} → DepHead (g-isend x c d)
  dh-irecv : ∀ {x c d} → DepHead (g-irecv x c d)
  dh-case  : ∀ {scrut as} → DepHead (g-case scrut as)

inert-not-unfold : ∀ {t i ρ g} →
  lookup t i ≡ just s-inert →
  DepHead g →
  ¬ (denote t i ~ unfold ρ g)
inert-not-unfold {t = t} {i = i} {ρ = ρ} {g = g} eq dh-dsend r = clash eq (obs r)
  where
  clash : lookup t i ≡ just s-inert →
    observe (denote t i) ~S observe (unfold ρ g) → ⊥
  clash eq1 s rewrite eq1 with s
  ... | ()
inert-not-unfold {t = t} {i = i} {ρ = ρ} {g = g} eq dh-drecv r = clash eq (obs r)
  where
  clash : lookup t i ≡ just s-inert →
    observe (denote t i) ~S observe (unfold ρ g) → ⊥
  clash eq1 s rewrite eq1 with s
  ... | ()
inert-not-unfold {t = t} {i = i} {ρ = ρ} {g = g} eq dh-esend r = clash eq (obs r)
  where
  clash : lookup t i ≡ just s-inert →
    observe (denote t i) ~S observe (unfold ρ g) → ⊥
  clash eq1 s rewrite eq1 with s
  ... | ()
inert-not-unfold {t = t} {i = i} {ρ = ρ} {g = g} eq dh-erecv r = clash eq (obs r)
  where
  clash : lookup t i ≡ just s-inert →
    observe (denote t i) ~S observe (unfold ρ g) → ⊥
  clash eq1 s rewrite eq1 with s
  ... | ()
inert-not-unfold {t = t} {i = i} {ρ = ρ} {g = g} eq dh-isend r = clash eq (obs r)
  where
  clash : lookup t i ≡ just s-inert →
    observe (denote t i) ~S observe (unfold ρ g) → ⊥
  clash eq1 s rewrite eq1 with s
  ... | ()
inert-not-unfold {t = t} {i = i} {ρ = ρ} {g = g} eq dh-irecv r = clash eq (obs r)
  where
  clash : lookup t i ≡ just s-inert →
    observe (denote t i) ~S observe (unfold ρ g) → ⊥
  clash eq1 s rewrite eq1 with s
  ... | ()
inert-not-unfold {t = t} {i = i} {ρ = ρ} {g = g} eq dh-case r = clash eq (obs r)
  where
  clash : lookup t i ≡ just s-inert →
    observe (denote t i) ~S observe (unfold ρ g) → ⊥
  clash eq1 s rewrite eq1 with s
  ... | ()

inert-node : ¬ (denote (s-inert ∷ []) 0 ~ unfold [] (g-dsend "n" nat (c-emb g-end)))
inert-node = inert-not-unfold refl dh-dsend

------------------------------------------------------------------------
-- Compiled nodes. The five protocols are the ones `Muro.DerivRec`
-- already loads, plus the jump out of a fresh inner binding.
-- `shadowS` is not among them.
------------------------------------------------------------------------

loopG : GExp
loopG = g-send nat (c-var "X")

loopC : CExp
loopC = c-mu ("X" ∷ []) loopG

loop-elab : elabC [] loopS ≡ good loopC
loop-elab = refl

loopρ : Env
loopρ = bindAll ("X" ∷ []) loopG []

loop-lu : lookupG "X" loopρ ≡ loopG
loop-lu = refl

loop-sim : denote loopT 0 ~ unfold loopρ loopG
obs loop-sim rewrite loop-lu = ~send loop-sim

loop-node : denote loopT 0 ~
  unfold (proj₁ (cont [] loopC)) (proj₂ (cont [] loopC))
loop-node = loop-sim

loop-bnd : AllB (length loopT) loopT
loop-bnd = all-∷ (bnd-send (s≤s z≤n)) all-[]

loop-pref : Leg∞ (say out nat zero ∷ say out nat zero ∷ []) (denote loopT 0)
loop-pref = leg→∞ loop-leg

loop-walk : walk∞ (say out nat zero ∷ []) (denote loopT 0) ≡ just (denote loopT 0)
loop-walk = δ*-denote {loopT} {say out nat zero ∷ []} {0} {0} loop-bnd refl

endG : GExp
endG = g-send nat (c-emb (g-recv bit (c-emb g-end)))

endC : CExp
endC = c-mu ("X" ∷ []) endG

end-elab : elabC [] endS ≡ good endC
end-elab = refl

endρ : Env
endρ = bindAll ("X" ∷ []) endG []

mutual
  end-sim : denote endT 0 ~ unfold endρ endG
  end-recv : denote endT 1 ~ unfold endρ (g-recv bit (c-emb g-end))
  end-stop : denote endT 2 ~ unfold endρ g-end

  obs end-sim = ~send end-recv
  obs end-recv = ~recv end-stop
  obs end-stop = ~end

end-node : denote endT 0 ~
  unfold (proj₁ (cont [] endC)) (proj₂ (cont [] endC))
end-node = end-sim

chG : GExp
chG = g-choose (c-emb (g-send nat (c-var "X"))) (c-emb g-end)

chC : CExp
chC = c-mu ("X" ∷ []) chG

ch-elab : elabC [] chS ≡ good chC
ch-elab = refl

chρ : Env
chρ = bindAll ("X" ∷ []) chG []

ch-lu : lookupG "X" chρ ≡ chG
ch-lu = refl

mutual
  ch-sim : denote chT 0 ~ unfold chρ chG
  ch-send : denote chT 1 ~ unfold chρ (g-send nat (c-var "X"))
  ch-stop : denote chT 2 ~ unfold chρ g-end

  obs ch-sim = ~choose ch-send ch-stop
  obs ch-send rewrite ch-lu = ~send ch-sim
  obs ch-stop = ~end

ch-node : denote chT 0 ~
  unfold (proj₁ (cont [] chC)) (proj₂ (cont [] chC))
ch-node = ch-sim

flatS : SExp
flatS = mu "X" (mu "Y" (send nat (svar "X")))

flatG : GExp
flatG = g-send nat (c-var "X")

flatC : CExp
flatC = c-mu ("Y" ∷ "X" ∷ []) flatG

flat-elab : elabC [] flatS ≡ good flatC
flat-elab = refl

flatT : Table
flatT = s-send nat 0 ∷ []

flat-load : loadS flatS ≡ just (flatT , 0)
flat-load = refl

flatρ : Env
flatρ = bindAll ("Y" ∷ "X" ∷ []) flatG []

flat-lu : lookupG "X" flatρ ≡ flatG
flat-lu = refl

flat-sim : denote flatT 0 ~ unfold flatρ flatG
obs flat-sim rewrite flat-lu = ~send flat-sim

flat-node : denote flatT 0 ~
  unfold (proj₁ (cont [] flatC)) (proj₂ (cont [] flatC))
flat-node = flat-sim

-- `rec X. send (rec Y. recv X)`. `Y` is fresh, so a jump to `X`
-- still reads the outer body, in the environment that still holds `Y`.
nestS : SExp
nestS = mu "X" (send nat (mu "Y" (recv nat (svar "X"))))

nestInner : GExp
nestInner = g-recv nat (c-var "X")

nestG : GExp
nestG = g-send nat (c-mu ("Y" ∷ []) nestInner)

nestC : CExp
nestC = c-mu ("X" ∷ []) nestG

nest-elab : elabC [] nestS ≡ good nestC
nest-elab = refl

nestT : Table
nestT = s-send nat 1 ∷ s-recv nat 0 ∷ []

nest-load : loadS nestS ≡ just (nestT , 0)
nest-load = refl

x≢y : ¬ ("X" ≡ "Y")
x≢y eq with "X" ≟s "Y"
... | no′ neq = neq eq

x-skip : ∀ ρ g → lookupG "X" (bindAll ("Y" ∷ []) g ρ) ≡ lookupG "X" ρ
x-skip ρ g with "X" ≟s "Y"
... | yes′ p = ⊥-elim (x≢y p)
... | no′ _ = refl

mutual
  nest-sim : ∀ ρ → lookupG "X" ρ ≡ nestG → denote nestT 0 ~ unfold ρ nestG
  nest-recv : ∀ ρ → lookupG "X" ρ ≡ nestG →
    denote nestT 1 ~ unfold (bindAll ("Y" ∷ []) nestInner ρ) nestInner

  obs (nest-sim ρ eq) = ~send (nest-recv ρ eq)
  obs (nest-recv ρ eq) rewrite x-skip ρ nestInner | eq =
    ~recv (nest-sim (bindAll ("Y" ∷ []) nestInner ρ) (trans (x-skip ρ nestInner) eq))

nestρ : Env
nestρ = bindAll ("X" ∷ []) nestG []

nest-lu : lookupG "X" nestρ ≡ nestG
nest-lu = refl

nest-node : denote nestT 0 ~
  unfold (proj₁ (cont [] nestC)) (proj₂ (cont [] nestC))
nest-node = nest-sim nestρ nest-lu

------------------------------------------------------------------------
-- `shadowS` rebinds `Y`. The table edge for `Z` is the outer choice.
-- `cont` of the variable keeps the inner environment, so the next
-- left arm unfolds the inner send.
------------------------------------------------------------------------

shadowG : GExp
shadowG = g-choose
  (c-emb (g-recv bit (c-var "Y")))
  (c-mu ("Y" ∷ []) (g-send nat (c-var "Z")))

shadowC : CExp
shadowC = c-mu ("Y" ∷ "Z" ∷ []) shadowG

shadow-elab : elabC [] shadowS ≡ good shadowC
shadow-elab = refl

shadowρ : Env
shadowρ = bindAll ("Y" ∷ "Z" ∷ []) shadowG []

g2 : GExp
g2 = g-send nat (c-var "Z")

ρ2 : Env
ρ2 = bindAll ("Y" ∷ []) g2 shadowρ

shadow-disagree : ¬ (denote shadowT 0 ~ unfold shadowρ shadowG)
shadow-disagree r with obs r
... | ~choose _ right with obs right
... | ~send back with obs back
... | ~choose left _ with obs left
... | ~recv bad with obs bad
... | ()
