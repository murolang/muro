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
-- `embed` sends every finite `Proto` (including dependent payloads,
-- evidence bounds, indexed bits, and `pcase` arms via `embedArms`)
-- directly to its coinductive `∞Proto` counterpart (`dual∞-embed`),
-- and `prefix⇔∞` says `Muro.Prefix.Leg ms S ⇔ Leg∞ ms (embed S)` for
-- every finite `S`. `leg∞-~` (`leg∞-⇔~`) proves `Leg∞` is invariant
-- under `_~_`, and `compiled-leg⇔∞` / `compiled-accept⇔∞` compose
-- `closed-load`, `compiled`, and `leg⇔∞` / `accept⇔∞` end to end on
-- `LiveC`. Guarded `rec` over dependent, evidence, indexed, and
-- `case` heads remains open in `Muro.DerivRec`.
--
-- An inert slot denotes `vacant`. `inert-not-unfold` says that
-- observation is not the unfolding of one of those heads.
-- `compiled` is the general fact. A successful closed elaboration
-- of the derivative fragment (`LiveC`: end, send, recv, choose,
-- branch, and guarded rec) compiles to a node bisimilar to `unfold`
-- of `cont`. The scoped invariant is `Sync`: one `c-mu` is one
-- frame, the name map and the frame were pushed together, and a
-- variable restores that frame and drops frames the path pushed
-- later. `IdsOk`, `Covers`, `AllB`, and `ScC` / `ScG` are the
-- invariants a scoped compilation already carries. Inert,
-- dependent, evidence, indexed, and case heads stay out
-- (`inert-not-unfold`).
--
-- `loop-node`, `end-node`, `ch-node`, `flat-node`, `nest-node`, and
-- `shadow-node` are that theorem at six closed protocols. The jump
-- to `X` in `nest-node` drops the inner frame. The jump to `Z` in
-- `shadow-node` restores the outer frame, which binds both `Y` and
-- `Z` to the choice, so the next left arm is the receive.
-- The same bug was the process jump. `pcont` in `Muro.Rec` kept
-- the caller's environment. One `pc-mu` is one frame, and a jump
-- drops frames the path pushed later. `shadow-proc` is the put
-- that jumps to `Z` and continues as the outer cover, whose left
-- arm is the get.
--
-- Nothing here is added to `Tm`. The Elixir checker does not compute
-- this derivative.
------------------------------------------------------------------------

{-# OPTIONS --safe --guardedness #-}

module Muro.DerivAdeq where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Nat.Base using (ℕ; suc; _<_; _≤_; s≤s; z≤n) renaming (zero to nzero)
open import Data.Nat.Properties using (
  _≟_; _<?_; ≤-refl; ≤-trans; <⇒≤; n<1+n; n≤1+n)
open import Data.Nat.Show using (show)
open import Data.Product using (_×_; _,_; proj₁; proj₂; ∃; Σ; ∃-syntax)
open import Data.String.Base using (String)
open import Data.String.Properties using () renaming (_≟_ to _≟s_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Nullary.Decidable.Core
  using (Dec) renaming (yes to yes′; no to no′)

open import Muro.DerivRec
open import Muro.Dual using (dual; dualArms)
open import Muro.Session using
  ( Ty; Val; Proto; NExp; nlit; nvar
  ; Scrut; byVal; byRun; bySplit
  ; nat; bit; unit; pair; vec; dat
  ; b0; b1; fits; toℕ; valCtor; ty≟
  ; zero
  )
  renaming
  ( rec to trec
  ; end to Pend; send to Psend; recv to Precv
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
  ; restore; InName; in-here; in-there; in-names
  ; ∞Proto; Arms∞; _~_; _~S_; _~A_; _~AS_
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
-- observation names, including guarded index instantiation (`sub∞`)
-- and immediate `byVal` case resolution (`Resolves∞`). None steps
-- `vacant`.
------------------------------------------------------------------------

mutual
  sub∞ : P.CIdx → ∞Proto → ∞Proto
  observe (sub∞ ρ p) = mapSub ρ (observe p)

  mapSub : P.CIdx → R.SStep ∞Proto → R.SStep ∞Proto
  mapSub _ R.s-end = R.s-end
  mapSub ρ (R.s-send A q) = R.s-send (P.subTy ρ A) (sub∞ ρ q)
  mapSub ρ (R.s-recv A q) = R.s-recv (P.subTy ρ A) (sub∞ ρ q)
  mapSub ρ (R.s-dsend y A q) = R.s-dsend y (P.subTy ρ A) (sub∞ (P.dropC y ρ) q)
  mapSub ρ (R.s-drecv y A q) = R.s-drecv y (P.subTy ρ A) (sub∞ (P.dropC y ρ) q)
  mapSub ρ (R.s-esend y e q) = R.s-esend y (P.subN ρ e) (sub∞ ρ q)
  mapSub ρ (R.s-erecv y e q) = R.s-erecv y (P.subN ρ e) (sub∞ ρ q)
  mapSub ρ (R.s-isend y q r) = R.s-isend y (sub∞ (P.dropC y ρ) q) (sub∞ (P.dropC y ρ) r)
  mapSub ρ (R.s-irecv y q r) = R.s-irecv y (sub∞ (P.dropC y ρ) q) (sub∞ (P.dropC y ρ) r)
  mapSub ρ (R.s-choose q r) = R.s-choose (sub∞ ρ q) (sub∞ ρ r)
  mapSub ρ (R.s-branch q r) = R.s-branch (sub∞ ρ q) (sub∞ ρ r)
  mapSub ρ (R.s-case scrut as) = R.s-case scrut (subArms∞ ρ as)

  subArms∞ : P.CIdx → Arms∞ → Arms∞
  ahead (subArms∞ ρ as) = mapSubArms ρ (ahead as)

  mapSubArms : P.CIdx → R.ArmF ∞Proto Arms∞ → R.ArmF ∞Proto Arms∞
  mapSubArms _ a-nil = a-nil
  mapSubArms ρ (a-cons c q rest) = a-cons c (sub∞ ρ q) (subArms∞ ρ rest)

subDep∞ : String → (A : Ty) → Val A → ∞Proto → ∞Proto
subDep∞ x nat v p = sub∞ ((x , toℕ v) ∷ []) p
subDep∞ _ bit _ p = p
subDep∞ _ unit _ p = p
subDep∞ _ (pair _ _) _ p = p
subDep∞ _ (trec _) _ p = p
subDep∞ _ (vec _ _) _ p = p
subDep∞ _ (dat _ _) _ p = p

data ArmAt∞ (c : String) : Arms∞ → ∞Proto → Set where
  arm∞-here : ∀ {as d q rest} →
    ahead as ≡ a-cons d q rest → c ≡ d → ArmAt∞ c as q
  arm∞-there : ∀ {as d y rest q} →
    ahead as ≡ a-cons d y rest → c ≢ d → ArmAt∞ c rest q → ArmAt∞ c as q

data NoArm∞ (c : String) : Arms∞ → Set where
  no∞-nil : ∀ {as} → ahead as ≡ a-nil → NoArm∞ c as
  no∞-cons : ∀ {as d y rest} →
    ahead as ≡ a-cons d y rest → c ≢ d → NoArm∞ c rest → NoArm∞ c as

data NotValCase∞ : R.SStep ∞Proto → Set where
  nvc∞-end     : NotValCase∞ R.s-end
  nvc∞-send    : ∀ {A q} → NotValCase∞ (R.s-send A q)
  nvc∞-recv    : ∀ {A q} → NotValCase∞ (R.s-recv A q)
  nvc∞-dsend   : ∀ {x A q} → NotValCase∞ (R.s-dsend x A q)
  nvc∞-drecv   : ∀ {x A q} → NotValCase∞ (R.s-drecv x A q)
  nvc∞-esend   : ∀ {x e q} → NotValCase∞ (R.s-esend x e q)
  nvc∞-erecv   : ∀ {x e q} → NotValCase∞ (R.s-erecv x e q)
  nvc∞-isend   : ∀ {x q r} → NotValCase∞ (R.s-isend x q r)
  nvc∞-irecv   : ∀ {x q r} → NotValCase∞ (R.s-irecv x q r)
  nvc∞-choose  : ∀ {q r} → NotValCase∞ (R.s-choose q r)
  nvc∞-branch  : ∀ {q r} → NotValCase∞ (R.s-branch q r)
  nvc∞-byRun   : ∀ {f x T as} → NotValCase∞ (R.s-case (byRun f x T) as)
  nvc∞-bySplit : ∀ {f ts T as} → NotValCase∞ (R.s-case (bySplit f ts T) as)

data Resolves∞ (x : String) : Maybe String → ∞Proto → ∞Proto → Set where
  res∞-plain : ∀ {mc p} →
    NotValCase∞ (observe p) →
    Resolves∞ x mc p p
  res∞-hit : ∀ {c y p as q} →
    observe p ≡ R.s-case (byVal y) as →
    x ≡ y →
    ArmAt∞ c as q →
    Resolves∞ x (just c) p q
  res∞-miss-arm : ∀ {c y p as} →
    observe p ≡ R.s-case (byVal y) as →
    x ≡ y →
    NoArm∞ c as →
    Resolves∞ x (just c) p p
  res∞-miss-name : ∀ {c y p as} →
    observe p ≡ R.s-case (byVal y) as →
    x ≢ y →
    Resolves∞ x (just c) p p
  res∞-no-label : ∀ {y p as} →
    observe p ≡ R.s-case (byVal y) as →
    Resolves∞ x nothing p p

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

  dsend∞ : ∀ {x A v ms p q q′} →
    observe p ≡ R.s-dsend x A q →
    fits v ≡ true →
    Resolves∞ x (valCtor v) (subDep∞ x A v q) q′ →
    Leg∞ ms q′ →
    Leg∞ (say out A v ∷ ms) p

  drecv∞ : ∀ {x A v ms p q q′} →
    observe p ≡ R.s-drecv x A q →
    fits v ≡ true →
    Resolves∞ x (valCtor v) (subDep∞ x A v q) q′ →
    Leg∞ ms q′ →
    Leg∞ (say inn A v ∷ ms) p

  esend∞ : ∀ {x w v ms p q q′} →
    observe p ≡ R.s-esend x (nlit w) q →
    toℕ v ≤ w →
    Resolves∞ x (just (show (toℕ v))) q q′ →
    Leg∞ ms q′ →
    Leg∞ (say out nat v ∷ ms) p

  erecv∞ : ∀ {x w v ms p q q′} →
    observe p ≡ R.s-erecv x (nlit w) q →
    toℕ v ≤ w →
    Resolves∞ x (just (show (toℕ v))) q q′ →
    Leg∞ ms q′ →
    Leg∞ (say inn nat v ∷ ms) p

  i0-out∞ : ∀ {x ms p q r} →
    observe p ≡ R.s-isend x q r →
    Leg∞ ms q →
    Leg∞ (say out bit b0 ∷ ms) p

  i1-out∞ : ∀ {x ms p q r} →
    observe p ≡ R.s-isend x q r →
    Leg∞ ms r →
    Leg∞ (say out bit b1 ∷ ms) p

  i0-inn∞ : ∀ {x ms p q r} →
    observe p ≡ R.s-irecv x q r →
    Leg∞ ms q →
    Leg∞ (say inn bit b0 ∷ ms) p

  i1-inn∞ : ∀ {x ms p q r} →
    observe p ≡ R.s-irecv x q r →
    Leg∞ ms r →
    Leg∞ (say inn bit b1 ∷ ms) p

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

data ExtObs : R.SStep ∞Proto → Set where
  eo-dsend : ∀ {x B q} → ExtObs (R.s-dsend x B q)
  eo-drecv : ∀ {x B q} → ExtObs (R.s-drecv x B q)
  eo-esend : ∀ {x e q} → ExtObs (R.s-esend x e q)
  eo-erecv : ∀ {x e q} → ExtObs (R.s-erecv x e q)
  eo-isend : ∀ {x q r} → ExtObs (R.s-isend x q r)
  eo-irecv : ∀ {x q r} → ExtObs (R.s-irecv x q r)

denote-no-ext : ∀ {A : Set} t i → ExtObs (observe (denote t i)) → A
denote-no-ext t i h with lookup t i
denote-no-ext _ _ () | just s-end
denote-no-ext _ _ () | just (s-send _ _)
denote-no-ext _ _ () | just (s-recv _ _)
denote-no-ext _ _ () | just (s-choose _ _)
denote-no-ext _ _ () | just (s-branch _ _)
denote-no-ext _ _ () | just s-inert
denote-no-ext _ _ () | nothing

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
∞→leg {t} {i = i} _ _ (dsend∞ eq _ _ _) = denote-no-ext t i (subst ExtObs (sym eq) eo-dsend)
∞→leg {t} {i = i} _ _ (drecv∞ eq _ _ _) = denote-no-ext t i (subst ExtObs (sym eq) eo-drecv)
∞→leg {t} {i = i} _ _ (esend∞ eq _ _ _) = denote-no-ext t i (subst ExtObs (sym eq) eo-esend)
∞→leg {t} {i = i} _ _ (erecv∞ eq _ _ _) = denote-no-ext t i (subst ExtObs (sym eq) eo-erecv)
∞→leg {t} {i = i} _ _ (i0-out∞ eq _) = denote-no-ext t i (subst ExtObs (sym eq) eo-isend)
∞→leg {t} {i = i} _ _ (i1-out∞ eq _) = denote-no-ext t i (subst ExtObs (sym eq) eo-isend)
∞→leg {t} {i = i} _ _ (i0-inn∞ eq _) = denote-no-ext t i (subst ExtObs (sym eq) eo-irecv)
∞→leg {t} {i = i} _ _ (i1-inn∞ eq _) = denote-no-ext t i (subst ExtObs (sym eq) eo-irecv)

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
-- Bisimulation invariance of `Leg∞` and coinductive embedding of every
-- finite `Proto` into `∞Proto` (`prefix⇔∞`, `dual∞-embed`).
------------------------------------------------------------------------

mutual
  ~sym : ∀ {p q} → p ~ q → q ~ p
  ~symA : ∀ {as bs} → as ~A bs → bs ~A as
  ~symS : ∀ {s₁ s₂} → s₁ ~S s₂ → s₂ ~S s₁
  ~symAS : ∀ {a₁ a₂} → a₁ ~AS a₂ → a₂ ~AS a₁

  obs (~sym r) = ~symS (obs r)
  aobs (~symA r) = ~symAS (aobs r)

  ~symS ~end = ~end
  ~symS (~send s) = ~send (~sym s)
  ~symS (~recv s) = ~recv (~sym s)
  ~symS (~dsend s) = ~dsend (~sym s)
  ~symS (~drecv s) = ~drecv (~sym s)
  ~symS (~esend s) = ~esend (~sym s)
  ~symS (~erecv s) = ~erecv (~sym s)
  ~symS (~isend s₁ s₂) = ~isend (~sym s₁) (~sym s₂)
  ~symS (~irecv s₁ s₂) = ~irecv (~sym s₁) (~sym s₂)
  ~symS (~choose s₁ s₂) = ~choose (~sym s₁) (~sym s₂)
  ~symS (~branch s₁ s₂) = ~branch (~sym s₁) (~sym s₂)
  ~symS (~case s) = ~case (~symA s)

  ~symAS ~anil = ~anil
  ~symAS (~acons s₁ s₂) = ~acons (~sym s₁) (~symA s₂)

mutual
  sub∞-~ : ∀ ρ {p q} → p ~ q → sub∞ ρ p ~ sub∞ ρ q
  subArms∞-~ : ∀ ρ {as bs} → as ~A bs → subArms∞ ρ as ~A subArms∞ ρ bs
  subS-~ : ∀ ρ {s₁ s₂} → s₁ ~S s₂ → mapSub ρ s₁ ~S mapSub ρ s₂
  subAS-~ : ∀ ρ {a₁ a₂} → a₁ ~AS a₂ → mapSubArms ρ a₁ ~AS mapSubArms ρ a₂

  obs (sub∞-~ ρ r) = subS-~ ρ (obs r)
  aobs (subArms∞-~ ρ r) = subAS-~ ρ (aobs r)

  subS-~ _ ~end = ~end
  subS-~ ρ (~send s) = ~send (sub∞-~ ρ s)
  subS-~ ρ (~recv s) = ~recv (sub∞-~ ρ s)
  subS-~ ρ (~dsend {x = y} s) = ~dsend (sub∞-~ (P.dropC y ρ) s)
  subS-~ ρ (~drecv {x = y} s) = ~drecv (sub∞-~ (P.dropC y ρ) s)
  subS-~ ρ (~esend s) = ~esend (sub∞-~ ρ s)
  subS-~ ρ (~erecv s) = ~erecv (sub∞-~ ρ s)
  subS-~ ρ (~isend {x = y} s₁ s₂) = ~isend (sub∞-~ (P.dropC y ρ) s₁) (sub∞-~ (P.dropC y ρ) s₂)
  subS-~ ρ (~irecv {x = y} s₁ s₂) = ~irecv (sub∞-~ (P.dropC y ρ) s₁) (sub∞-~ (P.dropC y ρ) s₂)
  subS-~ ρ (~choose s₁ s₂) = ~choose (sub∞-~ ρ s₁) (sub∞-~ ρ s₂)
  subS-~ ρ (~branch s₁ s₂) = ~branch (sub∞-~ ρ s₁) (sub∞-~ ρ s₂)
  subS-~ ρ (~case s) = ~case (subArms∞-~ ρ s)

  subAS-~ _ ~anil = ~anil
  subAS-~ ρ (~acons s₁ s₂) = ~acons (sub∞-~ ρ s₁) (subArms∞-~ ρ s₂)

subDep∞-~ : ∀ x A v {p q} → p ~ q → subDep∞ x A v p ~ subDep∞ x A v q
subDep∞-~ x nat v r = sub∞-~ ((x , toℕ v) ∷ []) r
subDep∞-~ _ bit _ r = r
subDep∞-~ _ unit _ r = r
subDep∞-~ _ (pair _ _) _ r = r
subDep∞-~ _ (trec _) _ r = r
subDep∞-~ _ (vec _ _) _ r = r
subDep∞-~ _ (dat _ _) _ r = r

~send-inv : ∀ {s₂ A q₁} → R.s-send A q₁ ~S s₂ → ∃ λ q₂ → s₂ ≡ R.s-send A q₂ × (q₁ ~ q₂)
~send-inv (~send r) = _ , refl , r

~recv-inv : ∀ {s₂ A q₁} → R.s-recv A q₁ ~S s₂ → ∃ λ q₂ → s₂ ≡ R.s-recv A q₂ × (q₁ ~ q₂)
~recv-inv (~recv r) = _ , refl , r

~dsend-inv : ∀ {s₂ x A q₁} → R.s-dsend x A q₁ ~S s₂ → ∃ λ q₂ → s₂ ≡ R.s-dsend x A q₂ × (q₁ ~ q₂)
~dsend-inv (~dsend r) = _ , refl , r

~drecv-inv : ∀ {s₂ x A q₁} → R.s-drecv x A q₁ ~S s₂ → ∃ λ q₂ → s₂ ≡ R.s-drecv x A q₂ × (q₁ ~ q₂)
~drecv-inv (~drecv r) = _ , refl , r

~esend-inv : ∀ {s₂ x e q₁} → R.s-esend x e q₁ ~S s₂ → ∃ λ q₂ → s₂ ≡ R.s-esend x e q₂ × (q₁ ~ q₂)
~esend-inv (~esend r) = _ , refl , r

~erecv-inv : ∀ {s₂ x e q₁} → R.s-erecv x e q₁ ~S s₂ → ∃ λ q₂ → s₂ ≡ R.s-erecv x e q₂ × (q₁ ~ q₂)
~erecv-inv (~erecv r) = _ , refl , r

~isend-inv : ∀ {s₂ x q₁ r₁} → R.s-isend x q₁ r₁ ~S s₂ →
  ∃ λ q₂ → ∃ λ r₂ → s₂ ≡ R.s-isend x q₂ r₂ × (q₁ ~ q₂) × (r₁ ~ r₂)
~isend-inv (~isend r₁ r₂) = _ , _ , refl , r₁ , r₂

~irecv-inv : ∀ {s₂ x q₁ r₁} → R.s-irecv x q₁ r₁ ~S s₂ →
  ∃ λ q₂ → ∃ λ r₂ → s₂ ≡ R.s-irecv x q₂ r₂ × (q₁ ~ q₂) × (r₁ ~ r₂)
~irecv-inv (~irecv r₁ r₂) = _ , _ , refl , r₁ , r₂

~choose-inv : ∀ {s₂ q₁ r₁} → R.s-choose q₁ r₁ ~S s₂ →
  ∃ λ q₂ → ∃ λ r₂ → s₂ ≡ R.s-choose q₂ r₂ × (q₁ ~ q₂) × (r₁ ~ r₂)
~choose-inv (~choose r₁ r₂) = _ , _ , refl , r₁ , r₂

~branch-inv : ∀ {s₂ q₁ r₁} → R.s-branch q₁ r₁ ~S s₂ →
  ∃ λ q₂ → ∃ λ r₂ → s₂ ≡ R.s-branch q₂ r₂ × (q₁ ~ q₂) × (r₁ ~ r₂)
~branch-inv (~branch r₁ r₂) = _ , _ , refl , r₁ , r₂

~case-inv : ∀ {s₂ sc as₁} → R.s-case sc as₁ ~S s₂ →
  ∃ λ as₂ → s₂ ≡ R.s-case sc as₂ × (as₁ ~A as₂)
~case-inv (~case r) = _ , refl , r

~anil-inv : ∀ {a₂} → a-nil ~AS a₂ → a₂ ≡ a-nil
~anil-inv ~anil = refl

~acons-inv : ∀ {a₂ d q₁ rest₁} → a-cons d q₁ rest₁ ~AS a₂ →
  ∃ λ q₂ → ∃ λ rest₂ → a₂ ≡ a-cons d q₂ rest₂ × (q₁ ~ q₂) × (rest₁ ~A rest₂)
~acons-inv (~acons r₁ r₂) = _ , _ , refl , r₁ , r₂

nvc∞-~ : ∀ {s₁ s₂} → s₁ ~S s₂ → NotValCase∞ s₁ → NotValCase∞ s₂
nvc∞-~ ~end nvc∞-end = nvc∞-end
nvc∞-~ (~send _) nvc∞-send = nvc∞-send
nvc∞-~ (~recv _) nvc∞-recv = nvc∞-recv
nvc∞-~ (~dsend _) nvc∞-dsend = nvc∞-dsend
nvc∞-~ (~drecv _) nvc∞-drecv = nvc∞-drecv
nvc∞-~ (~esend _) nvc∞-esend = nvc∞-esend
nvc∞-~ (~erecv _) nvc∞-erecv = nvc∞-erecv
nvc∞-~ (~isend _ _) nvc∞-isend = nvc∞-isend
nvc∞-~ (~irecv _ _) nvc∞-irecv = nvc∞-irecv
nvc∞-~ (~choose _ _) nvc∞-choose = nvc∞-choose
nvc∞-~ (~branch _ _) nvc∞-branch = nvc∞-branch
nvc∞-~ (~case _) nvc∞-byRun = nvc∞-byRun
nvc∞-~ (~case _) nvc∞-bySplit = nvc∞-bySplit

armAt∞-~ : ∀ {c as₁ as₂ q₁} → as₁ ~A as₂ → ArmAt∞ c as₁ q₁ →
  ∃ λ q₂ → ArmAt∞ c as₂ q₂ × (q₁ ~ q₂)
armAt∞-~ {as₂ = as₂} asim (arm∞-here eq c≡d) =
  let q₂ , _ , eq₂ , qr , _ = ~acons-inv (subst (λ a → a ~AS ahead as₂) eq (aobs asim))
  in q₂ , arm∞-here eq₂ c≡d , qr
armAt∞-~ {as₂ = as₂} asim (arm∞-there eq c≢d h) =
  let _ , _ , eq₂ , _ , rr = ~acons-inv (subst (λ a → a ~AS ahead as₂) eq (aobs asim))
      q₂ , h₂ , qr = armAt∞-~ rr h
  in q₂ , arm∞-there eq₂ c≢d h₂ , qr

noArm∞-~ : ∀ {c as₁ as₂} → as₁ ~A as₂ → NoArm∞ c as₁ → NoArm∞ c as₂
noArm∞-~ {as₂ = as₂} asim (no∞-nil eq) =
  no∞-nil (~anil-inv (subst (λ a → a ~AS ahead as₂) eq (aobs asim)))
noArm∞-~ {as₂ = as₂} asim (no∞-cons eq c≢d h) =
  let _ , _ , eq₂ , _ , rr = ~acons-inv (subst (λ a → a ~AS ahead as₂) eq (aobs asim))
  in no∞-cons eq₂ c≢d (noArm∞-~ rr h)

resolves∞-~ : ∀ {x mc p₁ p₂ p₁′} → p₁ ~ p₂ → Resolves∞ x mc p₁ p₁′ →
  ∃ λ p₂′ → Resolves∞ x mc p₂ p₂′ × (p₁′ ~ p₂′)
resolves∞-~ sim (res∞-plain nvc) = _ , res∞-plain (nvc∞-~ (obs sim) nvc) , sim
resolves∞-~ {p₂ = p₂} sim (res∞-hit eq x≡y arm) =
  let _ , eq₂ , asim = ~case-inv (subst (λ s → s ~S observe p₂) eq (obs sim))
      q₂ , arm₂ , qr = armAt∞-~ asim arm
  in q₂ , res∞-hit eq₂ x≡y arm₂ , qr
resolves∞-~ {p₂ = p₂} sim (res∞-miss-arm eq x≡y noarm) =
  let _ , eq₂ , asim = ~case-inv (subst (λ s → s ~S observe p₂) eq (obs sim))
  in p₂ , res∞-miss-arm eq₂ x≡y (noArm∞-~ asim noarm) , sim
resolves∞-~ {p₂ = p₂} sim (res∞-miss-name eq x≢y) =
  let _ , eq₂ , _ = ~case-inv (subst (λ s → s ~S observe p₂) eq (obs sim))
  in p₂ , res∞-miss-name eq₂ x≢y , sim
resolves∞-~ {p₂ = p₂} sim (res∞-no-label eq) =
  let _ , eq₂ , _ = ~case-inv (subst (λ s → s ~S observe p₂) eq (obs sim))
  in p₂ , res∞-no-label eq₂ , sim

leg∞-~ : ∀ {ms p₁ p₂} → p₁ ~ p₂ → Leg∞ ms p₁ → Leg∞ ms p₂
leg∞-~ _ halt∞ = halt∞
leg∞-~ {p₂ = p₂} sim (send∞ eq fv l) =
  let _ , eq₂ , r = ~send-inv (subst (λ s → s ~S observe p₂) eq (obs sim))
  in send∞ eq₂ fv (leg∞-~ r l)
leg∞-~ {p₂ = p₂} sim (recv∞ eq fv l) =
  let _ , eq₂ , r = ~recv-inv (subst (λ s → s ~S observe p₂) eq (obs sim))
  in recv∞ eq₂ fv (leg∞-~ r l)
leg∞-~ {p₂ = p₂} sim (dsend∞ {x = x} {A = A} {v = v} eq fv res l) =
  let _ , eq₂ , r = ~dsend-inv (subst (λ s → s ~S observe p₂) eq (obs sim))
      _ , res₂ , r′ = resolves∞-~ (subDep∞-~ x A v r) res
  in dsend∞ eq₂ fv res₂ (leg∞-~ r′ l)
leg∞-~ {p₂ = p₂} sim (drecv∞ {x = x} {A = A} {v = v} eq fv res l) =
  let _ , eq₂ , r = ~drecv-inv (subst (λ s → s ~S observe p₂) eq (obs sim))
      _ , res₂ , r′ = resolves∞-~ (subDep∞-~ x A v r) res
  in drecv∞ eq₂ fv res₂ (leg∞-~ r′ l)
leg∞-~ {p₂ = p₂} sim (esend∞ eq le res l) =
  let _ , eq₂ , r = ~esend-inv (subst (λ s → s ~S observe p₂) eq (obs sim))
      _ , res₂ , r′ = resolves∞-~ r res
  in esend∞ eq₂ le res₂ (leg∞-~ r′ l)
leg∞-~ {p₂ = p₂} sim (erecv∞ eq le res l) =
  let _ , eq₂ , r = ~erecv-inv (subst (λ s → s ~S observe p₂) eq (obs sim))
      _ , res₂ , r′ = resolves∞-~ r res
  in erecv∞ eq₂ le res₂ (leg∞-~ r′ l)
leg∞-~ {p₂ = p₂} sim (i0-out∞ eq l) =
  let _ , _ , eq₂ , r₁ , _ = ~isend-inv (subst (λ s → s ~S observe p₂) eq (obs sim))
  in i0-out∞ eq₂ (leg∞-~ r₁ l)
leg∞-~ {p₂ = p₂} sim (i1-out∞ eq l) =
  let _ , _ , eq₂ , _ , r₂ = ~isend-inv (subst (λ s → s ~S observe p₂) eq (obs sim))
  in i1-out∞ eq₂ (leg∞-~ r₂ l)
leg∞-~ {p₂ = p₂} sim (i0-inn∞ eq l) =
  let _ , _ , eq₂ , r₁ , _ = ~irecv-inv (subst (λ s → s ~S observe p₂) eq (obs sim))
  in i0-inn∞ eq₂ (leg∞-~ r₁ l)
leg∞-~ {p₂ = p₂} sim (i1-inn∞ eq l) =
  let _ , _ , eq₂ , _ , r₂ = ~irecv-inv (subst (λ s → s ~S observe p₂) eq (obs sim))
  in i1-inn∞ eq₂ (leg∞-~ r₂ l)
leg∞-~ {p₂ = p₂} sim (c0∞ eq l) =
  let _ , _ , eq₂ , r₁ , _ = ~choose-inv (subst (λ s → s ~S observe p₂) eq (obs sim))
  in c0∞ eq₂ (leg∞-~ r₁ l)
leg∞-~ {p₂ = p₂} sim (c1∞ eq l) =
  let _ , _ , eq₂ , _ , r₂ = ~choose-inv (subst (λ s → s ~S observe p₂) eq (obs sim))
  in c1∞ eq₂ (leg∞-~ r₂ l)
leg∞-~ {p₂ = p₂} sim (b0∞ eq l) =
  let _ , _ , eq₂ , r₁ , _ = ~branch-inv (subst (λ s → s ~S observe p₂) eq (obs sim))
  in b0∞ eq₂ (leg∞-~ r₁ l)
leg∞-~ {p₂ = p₂} sim (b1∞ eq l) =
  let _ , _ , eq₂ , _ , r₂ = ~branch-inv (subst (λ s → s ~S observe p₂) eq (obs sim))
  in b1∞ eq₂ (leg∞-~ r₂ l)

leg∞-⇔~ : ∀ {ms p₁ p₂} → p₁ ~ p₂ → Leg∞ ms p₁ ⇔ Leg∞ ms p₂
leg∞-⇔~ sim = mk⇔ (leg∞-~ sim) (leg∞-~ (~sym sim))

mutual
  embed : Proto → ∞Proto
  observe (embed Pend) = R.s-end
  observe (embed (Psend A p)) = R.s-send A (embed p)
  observe (embed (Precv A p)) = R.s-recv A (embed p)
  observe (embed (Pdsend x A p)) = R.s-dsend x A (embed p)
  observe (embed (Pdrecv x A p)) = R.s-drecv x A (embed p)
  observe (embed (Pesend x e p)) = R.s-esend x e (embed p)
  observe (embed (Perecv x e p)) = R.s-erecv x e (embed p)
  observe (embed (Pisend x p q)) = R.s-isend x (embed p) (embed q)
  observe (embed (Pirecv x p q)) = R.s-irecv x (embed p) (embed q)
  observe (embed (Pchoose p q)) = R.s-choose (embed p) (embed q)
  observe (embed (Pbranch p q)) = R.s-branch (embed p) (embed q)
  observe (embed (Ppcase scrut arms)) = R.s-case scrut (embedArms arms)

  embedArms : List (String × Proto) → Arms∞
  ahead (embedArms []) = a-nil
  ahead (embedArms ((c , p) ∷ as)) = a-cons c (embed p) (embedArms as)

mutual
  dual∞-embed : (S : Proto) → R.dual∞ (embed S) ~ embed (dual S)
  dual∞-embedArms : (as : List (String × Proto)) → R.dualArms∞ (embedArms as) ~A embedArms (dualArms as)

  obs (dual∞-embed Pend) = ~end
  obs (dual∞-embed (Psend _ S)) = ~recv (dual∞-embed S)
  obs (dual∞-embed (Precv _ S)) = ~send (dual∞-embed S)
  obs (dual∞-embed (Pdsend _ _ S)) = ~drecv (dual∞-embed S)
  obs (dual∞-embed (Pdrecv _ _ S)) = ~dsend (dual∞-embed S)
  obs (dual∞-embed (Pesend _ _ S)) = ~erecv (dual∞-embed S)
  obs (dual∞-embed (Perecv _ _ S)) = ~esend (dual∞-embed S)
  obs (dual∞-embed (Pisend _ S T)) = ~irecv (dual∞-embed S) (dual∞-embed T)
  obs (dual∞-embed (Pirecv _ S T)) = ~isend (dual∞-embed S) (dual∞-embed T)
  obs (dual∞-embed (Pchoose S T)) = ~branch (dual∞-embed S) (dual∞-embed T)
  obs (dual∞-embed (Pbranch S T)) = ~choose (dual∞-embed S) (dual∞-embed T)
  obs (dual∞-embed (Ppcase _ as)) = ~case (dual∞-embedArms as)

  aobs (dual∞-embedArms []) = ~anil
  aobs (dual∞-embedArms ((_ , S) ∷ as)) = ~acons (dual∞-embed S) (dual∞-embedArms as)

mutual
  sub∞-embed : ∀ ρ S → sub∞ ρ (embed S) ~ embed (P.subProto ρ S)
  subArms∞-embed : ∀ ρ as → subArms∞ ρ (embedArms as) ~A embedArms (P.subArms ρ as)

  obs (sub∞-embed _ Pend) = ~end
  obs (sub∞-embed ρ (Psend _ S)) = ~send (sub∞-embed ρ S)
  obs (sub∞-embed ρ (Precv _ S)) = ~recv (sub∞-embed ρ S)
  obs (sub∞-embed ρ (Pdsend y _ S)) = ~dsend (sub∞-embed (P.dropC y ρ) S)
  obs (sub∞-embed ρ (Pdrecv y _ S)) = ~drecv (sub∞-embed (P.dropC y ρ) S)
  obs (sub∞-embed ρ (Pesend _ _ S)) = ~esend (sub∞-embed ρ S)
  obs (sub∞-embed ρ (Perecv _ _ S)) = ~erecv (sub∞-embed ρ S)
  obs (sub∞-embed ρ (Pisend y S T)) = ~isend (sub∞-embed (P.dropC y ρ) S) (sub∞-embed (P.dropC y ρ) T)
  obs (sub∞-embed ρ (Pirecv y S T)) = ~irecv (sub∞-embed (P.dropC y ρ) S) (sub∞-embed (P.dropC y ρ) T)
  obs (sub∞-embed ρ (Pchoose S T)) = ~choose (sub∞-embed ρ S) (sub∞-embed ρ T)
  obs (sub∞-embed ρ (Pbranch S T)) = ~branch (sub∞-embed ρ S) (sub∞-embed ρ T)
  obs (sub∞-embed ρ (Ppcase _ as)) = ~case (subArms∞-embed ρ as)

  aobs (subArms∞-embed _ []) = ~anil
  aobs (subArms∞-embed ρ ((_ , S) ∷ as)) = ~acons (sub∞-embed ρ S) (subArms∞-embed ρ as)

subDep∞-embed : ∀ x A v S → subDep∞ x A v (embed S) ~ embed (P.subDep x A v S)
subDep∞-embed x nat v S = sub∞-embed ((x , toℕ v) ∷ []) S
subDep∞-embed _ bit _ S = ~refl (embed S)
subDep∞-embed _ unit _ S = ~refl (embed S)
subDep∞-embed _ (pair _ _) _ S = ~refl (embed S)
subDep∞-embed _ (trec _) _ S = ~refl (embed S)
subDep∞-embed _ (vec _ _) _ S = ~refl (embed S)
subDep∞-embed _ (dat _ _) _ S = ~refl (embed S)

nvc→∞ : ∀ {S} → P.NotValCase S → NotValCase∞ (observe (embed S))
nvc→∞ P.nvc-end = nvc∞-end
nvc→∞ P.nvc-send = nvc∞-send
nvc→∞ P.nvc-recv = nvc∞-recv
nvc→∞ P.nvc-dsend = nvc∞-dsend
nvc→∞ P.nvc-drecv = nvc∞-drecv
nvc→∞ P.nvc-esend = nvc∞-esend
nvc→∞ P.nvc-erecv = nvc∞-erecv
nvc→∞ P.nvc-isend = nvc∞-isend
nvc→∞ P.nvc-irecv = nvc∞-irecv
nvc→∞ P.nvc-choose = nvc∞-choose
nvc→∞ P.nvc-branch = nvc∞-branch
nvc→∞ P.nvc-byRun = nvc∞-byRun
nvc→∞ P.nvc-bySplit = nvc∞-bySplit

∞→nvc : ∀ S → NotValCase∞ (observe (embed S)) → P.NotValCase S
∞→nvc Pend _ = P.nvc-end
∞→nvc (Psend _ _) _ = P.nvc-send
∞→nvc (Precv _ _) _ = P.nvc-recv
∞→nvc (Pdsend _ _ _) _ = P.nvc-dsend
∞→nvc (Pdrecv _ _ _) _ = P.nvc-drecv
∞→nvc (Pesend _ _ _) _ = P.nvc-esend
∞→nvc (Perecv _ _ _) _ = P.nvc-erecv
∞→nvc (Pisend _ _ _) _ = P.nvc-isend
∞→nvc (Pirecv _ _ _) _ = P.nvc-irecv
∞→nvc (Pchoose _ _) _ = P.nvc-choose
∞→nvc (Pbranch _ _) _ = P.nvc-branch
∞→nvc (Ppcase (byRun _ _ _) _) _ = P.nvc-byRun
∞→nvc (Ppcase (bySplit _ _ _) _) _ = P.nvc-bySplit
∞→nvc (Ppcase (byVal _) _) ()

armAt→∞ : ∀ {c as T} → P.ArmAt c as T → ArmAt∞ c (embedArms as) (embed T)
armAt→∞ (P.arm-here c≡d) = arm∞-here refl c≡d
armAt→∞ (P.arm-there c≢d h) = arm∞-there refl c≢d (armAt→∞ h)

∞→armAt : ∀ {c} as {q} → ArmAt∞ c (embedArms as) q →
  ∃ λ T → P.ArmAt c as T × (q ≡ embed T)
∞→armAt [] (arm∞-here () _)
∞→armAt [] (arm∞-there () _ _)
∞→armAt ((_ , U) ∷ _) (arm∞-here refl c≡d) = U , P.arm-here c≡d , refl
∞→armAt ((_ , _) ∷ rest) (arm∞-there refl c≢d h) =
  let T , arm , eq = ∞→armAt rest h
  in T , P.arm-there c≢d arm , eq

noArm→∞ : ∀ {c as} → P.NoArm c as → NoArm∞ c (embedArms as)
noArm→∞ P.no-nil = no∞-nil refl
noArm→∞ (P.no-cons c≢d h) = no∞-cons refl c≢d (noArm→∞ h)

∞→noArm : ∀ {c} as → NoArm∞ c (embedArms as) → P.NoArm c as
∞→noArm [] _ = P.no-nil
∞→noArm (_ ∷ _) (no∞-nil ())
∞→noArm (_ ∷ rest) (no∞-cons refl c≢d h) = P.no-cons c≢d (∞→noArm rest h)

resolves→∞ : ∀ {x mc S T} → P.Resolves x mc S T → Resolves∞ x mc (embed S) (embed T)
resolves→∞ (P.res-plain nvc) = res∞-plain (nvc→∞ nvc)
resolves→∞ (P.res-hit x≡y arm) = res∞-hit refl x≡y (armAt→∞ arm)
resolves→∞ (P.res-miss-arm x≡y noarm) = res∞-miss-arm refl x≡y (noArm→∞ noarm)
resolves→∞ (P.res-miss-name x≢y) = res∞-miss-name refl x≢y
resolves→∞ P.res-no-label = res∞-no-label refl

embed-case-inv : ∀ S {y as} → observe (embed S) ≡ R.s-case (byVal y) as →
  ∃ λ arms → S ≡ Ppcase (byVal y) arms × (as ≡ embedArms arms)
embed-case-inv (Ppcase (byVal _) arms) refl = arms , refl , refl
embed-case-inv (Ppcase (byRun _ _ _) _) ()
embed-case-inv (Ppcase (bySplit _ _ _) _) ()
embed-case-inv Pend ()
embed-case-inv (Psend _ _) ()
embed-case-inv (Precv _ _) ()
embed-case-inv (Pdsend _ _ _) ()
embed-case-inv (Pdrecv _ _ _) ()
embed-case-inv (Pesend _ _ _) ()
embed-case-inv (Perecv _ _ _) ()
embed-case-inv (Pisend _ _ _) ()
embed-case-inv (Pirecv _ _ _) ()
embed-case-inv (Pchoose _ _) ()
embed-case-inv (Pbranch _ _) ()

∞→resolves : ∀ {x mc q} S → Resolves∞ x mc (embed S) q →
  ∃ λ T → P.Resolves x mc S T × (q ≡ embed T)
∞→resolves S (res∞-plain nvc) = S , P.res-plain (∞→nvc S nvc) , refl
∞→resolves S (res∞-hit eq x≡y arm) =
  let arms , s≡ , as≡ = embed-case-inv S eq
      T , parm , q≡ = ∞→armAt arms (subst (λ z → ArmAt∞ _ z _) as≡ arm)
  in T , subst (λ Z → P.Resolves _ _ Z T) (sym s≡) (P.res-hit x≡y parm) , q≡
∞→resolves S (res∞-miss-arm eq x≡y noarm) =
  let arms , s≡ , as≡ = embed-case-inv S eq
      pno = ∞→noArm arms (subst (NoArm∞ _) as≡ noarm)
  in S , subst (λ Z → P.Resolves _ _ Z Z) (sym s≡) (P.res-miss-arm x≡y pno) , refl
∞→resolves S (res∞-miss-name eq x≢y) =
  let _ , s≡ , _ = embed-case-inv S eq
  in S , subst (λ Z → P.Resolves _ _ Z Z) (sym s≡) (P.res-miss-name x≢y) , refl
∞→resolves S (res∞-no-label eq) =
  let _ , s≡ , _ = embed-case-inv S eq
  in S , subst (λ Z → P.Resolves _ _ Z Z) (sym s≡) P.res-no-label , refl

prefix→∞ : ∀ {ms S} → P.Leg ms S → Leg∞ ms (embed S)
prefix→∞ P.halt = halt∞
prefix→∞ (P.go-send fv l) = send∞ refl fv (prefix→∞ l)
prefix→∞ (P.go-recv fv l) = recv∞ refl fv (prefix→∞ l)
prefix→∞ (P.go-dsend {x = x} {A = A} {v = v} {S = S} fv res l) =
  let _ , res∞ , r′ = resolves∞-~ (~sym (subDep∞-embed x A v S)) (resolves→∞ res)
  in dsend∞ refl fv res∞ (leg∞-~ r′ (prefix→∞ l))
prefix→∞ (P.go-drecv {x = x} {A = A} {v = v} {S = S} fv res l) =
  let _ , res∞ , r′ = resolves∞-~ (~sym (subDep∞-embed x A v S)) (resolves→∞ res)
  in drecv∞ refl fv res∞ (leg∞-~ r′ (prefix→∞ l))
prefix→∞ (P.go-esend le res l) = esend∞ refl le (resolves→∞ res) (prefix→∞ l)
prefix→∞ (P.go-erecv le res l) = erecv∞ refl le (resolves→∞ res) (prefix→∞ l)
prefix→∞ (P.go-i0-out l) = i0-out∞ refl (prefix→∞ l)
prefix→∞ (P.go-i1-out l) = i1-out∞ refl (prefix→∞ l)
prefix→∞ (P.go-i0-inn l) = i0-inn∞ refl (prefix→∞ l)
prefix→∞ (P.go-i1-inn l) = i1-inn∞ refl (prefix→∞ l)
prefix→∞ (P.go-c0 l) = c0∞ refl (prefix→∞ l)
prefix→∞ (P.go-c1 l) = c1∞ refl (prefix→∞ l)
prefix→∞ (P.go-b0 l) = b0∞ refl (prefix→∞ l)
prefix→∞ (P.go-b1 l) = b1∞ refl (prefix→∞ l)

embed-send-inv : ∀ S {A q} → observe (embed S) ≡ R.s-send A q →
  ∃ λ S₀ → S ≡ Psend A S₀ × (q ≡ embed S₀)
embed-send-inv (Psend _ S₀) refl = S₀ , refl , refl
embed-send-inv Pend ()
embed-send-inv (Precv _ _) ()
embed-send-inv (Pdsend _ _ _) ()
embed-send-inv (Pdrecv _ _ _) ()
embed-send-inv (Pesend _ _ _) ()
embed-send-inv (Perecv _ _ _) ()
embed-send-inv (Pisend _ _ _) ()
embed-send-inv (Pirecv _ _ _) ()
embed-send-inv (Pchoose _ _) ()
embed-send-inv (Pbranch _ _) ()
embed-send-inv (Ppcase _ _) ()

embed-recv-inv : ∀ S {A q} → observe (embed S) ≡ R.s-recv A q →
  ∃ λ S₀ → S ≡ Precv A S₀ × (q ≡ embed S₀)
embed-recv-inv (Precv _ S₀) refl = S₀ , refl , refl
embed-recv-inv Pend ()
embed-recv-inv (Psend _ _) ()
embed-recv-inv (Pdsend _ _ _) ()
embed-recv-inv (Pdrecv _ _ _) ()
embed-recv-inv (Pesend _ _ _) ()
embed-recv-inv (Perecv _ _ _) ()
embed-recv-inv (Pisend _ _ _) ()
embed-recv-inv (Pirecv _ _ _) ()
embed-recv-inv (Pchoose _ _) ()
embed-recv-inv (Pbranch _ _) ()
embed-recv-inv (Ppcase _ _) ()

embed-dsend-inv : ∀ S {x A q} → observe (embed S) ≡ R.s-dsend x A q →
  ∃ λ S₀ → S ≡ Pdsend x A S₀ × (q ≡ embed S₀)
embed-dsend-inv (Pdsend _ _ S₀) refl = S₀ , refl , refl
embed-dsend-inv Pend ()
embed-dsend-inv (Psend _ _) ()
embed-dsend-inv (Precv _ _) ()
embed-dsend-inv (Pdrecv _ _ _) ()
embed-dsend-inv (Pesend _ _ _) ()
embed-dsend-inv (Perecv _ _ _) ()
embed-dsend-inv (Pisend _ _ _) ()
embed-dsend-inv (Pirecv _ _ _) ()
embed-dsend-inv (Pchoose _ _) ()
embed-dsend-inv (Pbranch _ _) ()
embed-dsend-inv (Ppcase _ _) ()

embed-drecv-inv : ∀ S {x A q} → observe (embed S) ≡ R.s-drecv x A q →
  ∃ λ S₀ → S ≡ Pdrecv x A S₀ × (q ≡ embed S₀)
embed-drecv-inv (Pdrecv _ _ S₀) refl = S₀ , refl , refl
embed-drecv-inv Pend ()
embed-drecv-inv (Psend _ _) ()
embed-drecv-inv (Precv _ _) ()
embed-drecv-inv (Pdsend _ _ _) ()
embed-drecv-inv (Pesend _ _ _) ()
embed-drecv-inv (Perecv _ _ _) ()
embed-drecv-inv (Pisend _ _ _) ()
embed-drecv-inv (Pirecv _ _ _) ()
embed-drecv-inv (Pchoose _ _) ()
embed-drecv-inv (Pbranch _ _) ()
embed-drecv-inv (Ppcase _ _) ()

embed-esend-inv : ∀ S {x w q} → observe (embed S) ≡ R.s-esend x (nlit w) q →
  ∃ λ S₀ → S ≡ Pesend x (nlit w) S₀ × (q ≡ embed S₀)
embed-esend-inv (Pesend _ (nlit _) S₀) refl = S₀ , refl , refl
embed-esend-inv (Pesend _ (nvar _) _) ()
embed-esend-inv Pend ()
embed-esend-inv (Psend _ _) ()
embed-esend-inv (Precv _ _) ()
embed-esend-inv (Pdsend _ _ _) ()
embed-esend-inv (Pdrecv _ _ _) ()
embed-esend-inv (Perecv _ _ _) ()
embed-esend-inv (Pisend _ _ _) ()
embed-esend-inv (Pirecv _ _ _) ()
embed-esend-inv (Pchoose _ _) ()
embed-esend-inv (Pbranch _ _) ()
embed-esend-inv (Ppcase _ _) ()

embed-erecv-inv : ∀ S {x w q} → observe (embed S) ≡ R.s-erecv x (nlit w) q →
  ∃ λ S₀ → S ≡ Perecv x (nlit w) S₀ × (q ≡ embed S₀)
embed-erecv-inv (Perecv _ (nlit _) S₀) refl = S₀ , refl , refl
embed-erecv-inv (Perecv _ (nvar _) _) ()
embed-erecv-inv Pend ()
embed-erecv-inv (Psend _ _) ()
embed-erecv-inv (Precv _ _) ()
embed-erecv-inv (Pdsend _ _ _) ()
embed-erecv-inv (Pdrecv _ _ _) ()
embed-erecv-inv (Pesend _ _ _) ()
embed-erecv-inv (Pisend _ _ _) ()
embed-erecv-inv (Pirecv _ _ _) ()
embed-erecv-inv (Pchoose _ _) ()
embed-erecv-inv (Pbranch _ _) ()
embed-erecv-inv (Ppcase _ _) ()

embed-isend-inv : ∀ S {x q r} → observe (embed S) ≡ R.s-isend x q r →
  ∃ λ S₀ → ∃ λ T₀ → S ≡ Pisend x S₀ T₀ × (q ≡ embed S₀) × (r ≡ embed T₀)
embed-isend-inv (Pisend _ S₀ T₀) refl = S₀ , T₀ , refl , refl , refl
embed-isend-inv Pend ()
embed-isend-inv (Psend _ _) ()
embed-isend-inv (Precv _ _) ()
embed-isend-inv (Pdsend _ _ _) ()
embed-isend-inv (Pdrecv _ _ _) ()
embed-isend-inv (Pesend _ _ _) ()
embed-isend-inv (Perecv _ _ _) ()
embed-isend-inv (Pirecv _ _ _) ()
embed-isend-inv (Pchoose _ _) ()
embed-isend-inv (Pbranch _ _) ()
embed-isend-inv (Ppcase _ _) ()

embed-irecv-inv : ∀ S {x q r} → observe (embed S) ≡ R.s-irecv x q r →
  ∃ λ S₀ → ∃ λ T₀ → S ≡ Pirecv x S₀ T₀ × (q ≡ embed S₀) × (r ≡ embed T₀)
embed-irecv-inv (Pirecv _ S₀ T₀) refl = S₀ , T₀ , refl , refl , refl
embed-irecv-inv Pend ()
embed-irecv-inv (Psend _ _) ()
embed-irecv-inv (Precv _ _) ()
embed-irecv-inv (Pdsend _ _ _) ()
embed-irecv-inv (Pdrecv _ _ _) ()
embed-irecv-inv (Pesend _ _ _) ()
embed-irecv-inv (Perecv _ _ _) ()
embed-irecv-inv (Pisend _ _ _) ()
embed-irecv-inv (Pchoose _ _) ()
embed-irecv-inv (Pbranch _ _) ()
embed-irecv-inv (Ppcase _ _) ()

embed-choose-inv : ∀ S {q r} → observe (embed S) ≡ R.s-choose q r →
  ∃ λ S₀ → ∃ λ T₀ → S ≡ Pchoose S₀ T₀ × (q ≡ embed S₀) × (r ≡ embed T₀)
embed-choose-inv (Pchoose S₀ T₀) refl = S₀ , T₀ , refl , refl , refl
embed-choose-inv Pend ()
embed-choose-inv (Psend _ _) ()
embed-choose-inv (Precv _ _) ()
embed-choose-inv (Pdsend _ _ _) ()
embed-choose-inv (Pdrecv _ _ _) ()
embed-choose-inv (Pesend _ _ _) ()
embed-choose-inv (Perecv _ _ _) ()
embed-choose-inv (Pisend _ _ _) ()
embed-choose-inv (Pirecv _ _ _) ()
embed-choose-inv (Pbranch _ _) ()
embed-choose-inv (Ppcase _ _) ()

embed-branch-inv : ∀ S {q r} → observe (embed S) ≡ R.s-branch q r →
  ∃ λ S₀ → ∃ λ T₀ → S ≡ Pbranch S₀ T₀ × (q ≡ embed S₀) × (r ≡ embed T₀)
embed-branch-inv (Pbranch S₀ T₀) refl = S₀ , T₀ , refl , refl , refl
embed-branch-inv Pend ()
embed-branch-inv (Psend _ _) ()
embed-branch-inv (Precv _ _) ()
embed-branch-inv (Pdsend _ _ _) ()
embed-branch-inv (Pdrecv _ _ _) ()
embed-branch-inv (Pesend _ _ _) ()
embed-branch-inv (Perecv _ _ _) ()
embed-branch-inv (Pisend _ _ _) ()
embed-branch-inv (Pirecv _ _ _) ()
embed-branch-inv (Pchoose _ _) ()
embed-branch-inv (Ppcase _ _) ()

∞→prefix-go : ∀ ms S → Leg∞ ms (embed S) → P.Leg ms S
∞→prefix-go [] _ halt∞ = P.halt
∞→prefix-go (say out _ _ ∷ ms) S (send∞ eq fv l) =
  let S₀ , s≡ , q≡ = embed-send-inv S eq
  in subst (P.Leg _) (sym s≡) (P.go-send fv (∞→prefix-go ms S₀ (subst (Leg∞ ms) q≡ l)))
∞→prefix-go (say inn _ _ ∷ ms) S (recv∞ eq fv l) =
  let S₀ , s≡ , q≡ = embed-recv-inv S eq
  in subst (P.Leg _) (sym s≡) (P.go-recv fv (∞→prefix-go ms S₀ (subst (Leg∞ ms) q≡ l)))
∞→prefix-go (say out A v ∷ ms) S (dsend∞ {x = x} eq fv res l) =
  let S₀ , s≡ , q≡ = embed-dsend-inv S eq
      res₁ = subst (λ z → Resolves∞ x (valCtor v) (subDep∞ x A v z) _) q≡ res
      _ , res₂ , r′ = resolves∞-~ (subDep∞-embed x A v S₀) res₁
      T , pres , q₂≡ = ∞→resolves (P.subDep x A v S₀) res₂
      l₂ = subst (Leg∞ ms) q₂≡ (leg∞-~ r′ l)
  in subst (P.Leg _) (sym s≡) (P.go-dsend fv pres (∞→prefix-go ms T l₂))
∞→prefix-go (say inn A v ∷ ms) S (drecv∞ {x = x} eq fv res l) =
  let S₀ , s≡ , q≡ = embed-drecv-inv S eq
      res₁ = subst (λ z → Resolves∞ x (valCtor v) (subDep∞ x A v z) _) q≡ res
      _ , res₂ , r′ = resolves∞-~ (subDep∞-embed x A v S₀) res₁
      T , pres , q₂≡ = ∞→resolves (P.subDep x A v S₀) res₂
      l₂ = subst (Leg∞ ms) q₂≡ (leg∞-~ r′ l)
  in subst (P.Leg _) (sym s≡) (P.go-drecv fv pres (∞→prefix-go ms T l₂))
∞→prefix-go (say out .nat v ∷ ms) S (esend∞ {x = x} eq le res l) =
  let S₀ , s≡ , q≡ = embed-esend-inv S eq
      res₁ = subst (λ z → Resolves∞ x (just (show (toℕ v))) z _) q≡ res
      T , pres , q₂≡ = ∞→resolves S₀ res₁
  in subst (P.Leg _) (sym s≡) (P.go-esend le pres (∞→prefix-go ms T (subst (Leg∞ ms) q₂≡ l)))
∞→prefix-go (say inn .nat v ∷ ms) S (erecv∞ {x = x} eq le res l) =
  let S₀ , s≡ , q≡ = embed-erecv-inv S eq
      res₁ = subst (λ z → Resolves∞ x (just (show (toℕ v))) z _) q≡ res
      T , pres , q₂≡ = ∞→resolves S₀ res₁
  in subst (P.Leg _) (sym s≡) (P.go-erecv le pres (∞→prefix-go ms T (subst (Leg∞ ms) q₂≡ l)))
∞→prefix-go (say out .bit .b0 ∷ ms) S (i0-out∞ eq l) =
  let S₀ , _ , s≡ , q≡ , _ = embed-isend-inv S eq
  in subst (P.Leg _) (sym s≡) (P.go-i0-out (∞→prefix-go ms S₀ (subst (Leg∞ ms) q≡ l)))
∞→prefix-go (say out .bit .b1 ∷ ms) S (i1-out∞ eq l) =
  let _ , T₀ , s≡ , _ , r≡ = embed-isend-inv S eq
  in subst (P.Leg _) (sym s≡) (P.go-i1-out (∞→prefix-go ms T₀ (subst (Leg∞ ms) r≡ l)))
∞→prefix-go (say inn .bit .b0 ∷ ms) S (i0-inn∞ eq l) =
  let S₀ , _ , s≡ , q≡ , _ = embed-irecv-inv S eq
  in subst (P.Leg _) (sym s≡) (P.go-i0-inn (∞→prefix-go ms S₀ (subst (Leg∞ ms) q≡ l)))
∞→prefix-go (say inn .bit .b1 ∷ ms) S (i1-inn∞ eq l) =
  let _ , T₀ , s≡ , _ , r≡ = embed-irecv-inv S eq
  in subst (P.Leg _) (sym s≡) (P.go-i1-inn (∞→prefix-go ms T₀ (subst (Leg∞ ms) r≡ l)))
∞→prefix-go (sel out .b0 ∷ ms) S (c0∞ eq l) =
  let S₀ , _ , s≡ , q≡ , _ = embed-choose-inv S eq
  in subst (P.Leg _) (sym s≡) (P.go-c0 (∞→prefix-go ms S₀ (subst (Leg∞ ms) q≡ l)))
∞→prefix-go (sel out .b1 ∷ ms) S (c1∞ eq l) =
  let _ , T₀ , s≡ , _ , r≡ = embed-choose-inv S eq
  in subst (P.Leg _) (sym s≡) (P.go-c1 (∞→prefix-go ms T₀ (subst (Leg∞ ms) r≡ l)))
∞→prefix-go (sel inn .b0 ∷ ms) S (b0∞ eq l) =
  let S₀ , _ , s≡ , q≡ , _ = embed-branch-inv S eq
  in subst (P.Leg _) (sym s≡) (P.go-b0 (∞→prefix-go ms S₀ (subst (Leg∞ ms) q≡ l)))
∞→prefix-go (sel inn .b1 ∷ ms) S (b1∞ eq l) =
  let _ , T₀ , s≡ , _ , r≡ = embed-branch-inv S eq
  in subst (P.Leg _) (sym s≡) (P.go-b1 (∞→prefix-go ms T₀ (subst (Leg∞ ms) r≡ l)))

∞→prefix : ∀ {ms S} → Leg∞ ms (embed S) → P.Leg ms S
∞→prefix {ms} {S} = ∞→prefix-go ms S

prefix⇔∞ : ∀ {ms S} → P.Leg ms S ⇔ Leg∞ ms (embed S)
prefix⇔∞ = mk⇔ prefix→∞ ∞→prefix

-- Worked embeddings on dependent, evidence, indexed, and `pcase` protocols.
sized-two∞ : Leg∞ _ (embed P.sizedProto)
sized-two∞ = prefix→∞ P.sized-two

window-ok∞ : Leg∞ _ (embed P.windowProto)
window-ok∞ = prefix→∞ P.window-ok

case-req∞ : Leg∞ _ (embed P.caseProto)
case-req∞ = prefix→∞ P.case-req

evCase-one∞ : Leg∞ _ (embed P.evCaseProto)
evCase-one∞ = prefix→∞ P.evCase-one

idx-left∞ : Leg∞ _ (embed P.idxProto)
idx-left∞ = prefix→∞ P.idx-left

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
-- Six closed protocols. The direct simulations below read the
-- concrete tables. `loop-node` and the other five nodes, after
-- `compiled`, are that general theorem at these protocols.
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
obs loop-sim = ~send loop-sim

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
  obs ch-send = ~send ch-sim
  obs ch-stop = ~end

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
obs flat-sim = ~send flat-sim

-- `rec X. send (rec Y. recv X)`. The jump to `X` restores the outer
-- frame and drops `Y`.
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

nestρ : Env
nestρ = bindAll ("X" ∷ []) nestG []

mutual
  nest-sim : denote nestT 0 ~ unfold nestρ nestG
  nest-recv : denote nestT 1 ~
    unfold (bindAll ("Y" ∷ []) nestInner nestρ) nestInner

  obs nest-sim = ~send nest-recv
  obs nest-recv = ~recv nest-sim

------------------------------------------------------------------------
-- `shadowS` rebinds `Y`. The jump to `Z` restores the outer frame,
-- which binds `Y` and `Z` to the choice, so the next left arm is
-- the receive. The inner send is not that arm.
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

mutual
  shadow-sim : denote shadowT 0 ~ unfold shadowρ shadowG
  shadow-recv : denote shadowT 1 ~ unfold shadowρ (g-recv bit (c-var "Y"))
  shadow-send : denote shadowT 2 ~ unfold ρ2 g2

  obs shadow-sim = ~choose shadow-recv shadow-send
  obs shadow-recv = ~recv shadow-sim
  obs shadow-send = ~send shadow-sim

------------------------------------------------------------------------
-- Derivative fragment. Dependent, evidence, indexed, and case heads
-- are not in it: `fill` writes one inert slot for each of them, and
-- `inert-not-unfold` says that slot is not `unfold`.
------------------------------------------------------------------------

data LiveC : CExp → Set
data LiveG : GExp → Set

data LiveC where
  lv-emb : ∀ {g} → LiveG g → LiveC (c-emb g)
  lv-var : ∀ {x} → LiveC (c-var x)
  lv-mu  : ∀ {xs g} → LiveG g → LiveC (c-mu xs g)

data LiveG where
  lv-end    : LiveG g-end
  lv-send   : ∀ {A c} → LiveC c → LiveG (g-send A c)
  lv-recv   : ∀ {A c} → LiveC c → LiveG (g-recv A c)
  lv-choose : ∀ {c d} → LiveC c → LiveC d → LiveG (g-choose c d)
  lv-branch : ∀ {c d} → LiveC c → LiveC d → LiveG (g-branch c d)

------------------------------------------------------------------------
-- Slot lookup after `reserve` and `setSlot`. The index is a
-- constructor of the table, so the recursion is structural.
------------------------------------------------------------------------

set-here : ∀ i s t → i < length t → lookup (setSlot i s t) i ≡ just s
set-here nzero s (_ ∷ _) (s≤s _) = refl
set-here (suc i) s (_ ∷ t) (s≤s p) = set-here i s t p
set-here nzero _ [] ()
set-here (suc _) _ [] ()

set-else : ∀ i j s t → i ≢ j → lookup (setSlot i s t) j ≡ lookup t j
set-else nzero nzero _ _ neq = ⊥-elim (neq refl)
set-else nzero (suc _) _ [] _ = refl
set-else nzero (suc _) _ (_ ∷ _) _ = refl
set-else (suc _) nzero _ [] _ = refl
set-else (suc _) nzero _ (_ ∷ _) _ = refl
set-else (suc _) (suc _) _ [] _ = refl
set-else (suc i) (suc j) s (_ ∷ t) neq =
  set-else i j s t (λ eq → neq (cong suc eq))

lookup-++ˡ : ∀ xs {ys} j → j < length xs → lookup (xs ++ ys) j ≡ lookup xs j
lookup-++ˡ (_ ∷ _) nzero (s≤s _) = refl
lookup-++ˡ (_ ∷ xs) (suc j) (s≤s p) = lookup-++ˡ xs j p
lookup-++ˡ [] nzero ()
lookup-++ˡ [] (suc _) ()

reserve-look : ∀ t j → j < length t → lookup (reserve t) j ≡ lookup t j
reserve-look t j p = lookup-++ˡ t {ys = s-inert ∷ []} j p

------------------------------------------------------------------------
-- A name in a binder list is the shared index. A name that misses
-- the list is the lookup in the older map.
------------------------------------------------------------------------

bind-find : ∀ x xs i ids → InName x xs →
  lookupName x (bindIds xs i ids) ≡ just i
bind-find x (y ∷ ys) i ids (in-here refl) = lookup-here y i (bindIds ys i ids)
bind-find x (y ∷ ys) i ids (in-there p) with x ≟s y
... | yes′ _ = refl
... | no′ _ = bind-find x ys i ids p

bind-skip : ∀ x xs i ids → ¬ InName x xs →
  lookupName x (bindIds xs i ids) ≡ lookupName x ids
bind-skip x [] i ids _ = refl
bind-skip x (y ∷ ys) i ids np with x ≟s y
... | yes′ eq = ⊥-elim (np (in-here eq))
... | no′ _ = bind-skip x ys i ids (λ q → np (in-there q))

-- Hitting the frame just pushed restores that frame. Missing it
-- drops the frame, which is what `lookupG` and `restore` compute.
lookup-hit : ∀ x xs g ρ → InName x xs →
  lookupG x (bindAll xs g ρ) ≡ g
lookup-hit x xs g ρ q with in-names x xs
... | yes′ _ = refl
... | no′ np = ⊥-elim (np q)

restore-hit : ∀ x xs g ρ → InName x xs →
  restore x (bindAll xs g ρ) ≡ bindAll xs g ρ
restore-hit x xs g ρ q with in-names x xs
... | yes′ _ = refl
... | no′ np = ⊥-elim (np q)

lookup-miss : ∀ x xs g ρ → ¬ InName x xs →
  lookupG x (bindAll xs g ρ) ≡ lookupG x ρ
lookup-miss x xs g ρ np with in-names x xs
... | yes′ q = ⊥-elim (np q)
... | no′ _ = refl

restore-miss : ∀ x xs g ρ → ¬ InName x xs →
  restore x (bindAll xs g ρ) ≡ restore x ρ
restore-miss x xs g ρ np with in-names x xs
... | yes′ q = ⊥-elim (np q)
... | no′ _ = refl

------------------------------------------------------------------------
-- Pending mu-frames. One `c-mu` pushes one frame. A variable is a
-- hit in this stack: the first frame that contains the name, which
-- is the frame `restore` keeps.
------------------------------------------------------------------------

record Open : Set where
  constructor op
  field
    ix  : ℕ
    env : Env
    bd  : GExp

data HasP : List Open → ℕ → Env → GExp → Set where
  hp-hd : ∀ {j ρ g i ρ0 g0 ps} →
    j ≡ i → ρ ≡ ρ0 → g ≡ g0 →
    HasP (op i ρ0 g0 ∷ ps) j ρ g
  hp-tl : ∀ {p ps j ρ g} →
    HasP ps j ρ g →
    HasP (p ∷ ps) j ρ g

data Sync : List Open → Ids → Env → Set where
  sy-[] : Sync [] [] []
  sy-∷  : ∀ xs i g {ps ids ρ} →
    Sync ps ids ρ →
    Sync (op i (bindAll xs g ρ) g ∷ ps)
         (bindIds xs i ids)
         (bindAll xs g ρ)

here-hit : ∀ xs i g x j ids ρ ps →
  InName x xs →
  lookupName x (bindIds xs i ids) ≡ just j →
  HasP (op i (bindAll xs g ρ) g ∷ ps) j
       (restore x (bindAll xs g ρ))
       (lookupG x (bindAll xs g ρ))
here-hit xs i g x j ids ρ ps q lk
  rewrite lookup-hit x xs g ρ q
        | restore-hit x xs g ρ q
        | bind-find x xs i ids q
  = hp-hd (sym (just-inj lk)) refl refl

sync-find : ∀ {ps ids ρ} x j →
  Sync ps ids ρ →
  lookupName x ids ≡ just j →
  HasP ps j (restore x ρ) (lookupG x ρ)
sync-find x j sy-[] ()
sync-find x j (sy-∷ xs i g {ps = ps} {ids = ids} {ρ = ρ} sy) lk =
  sync-arm (in-names x xs) lk
  where
  -- Case on the decision without a `with`, so the goal keeps
  -- `restore` and `lookupG` rather than a stuck with-abstraction.
  sync-arm : Dec (InName x xs) →
    lookupName x (bindIds xs i ids) ≡ just j →
    HasP (op i (bindAll xs g ρ) g ∷ ps) j
         (restore x (bindAll xs g ρ))
         (lookupG x (bindAll xs g ρ))
  sync-arm (yes′ q) lk′ = here-hit xs i g x j ids ρ ps q lk′
  sync-arm (no′ np) lk′
    rewrite lookup-miss x xs g ρ np
          | restore-miss x xs g ρ np
          | bind-skip x xs i ids np
    = hp-tl (sync-find x j sy lk′)

------------------------------------------------------------------------
-- A successful `compileC` / `fill` on the derivative fragment, as a
-- tree. The tree is the scoped derivation the bisimulation follows.
------------------------------------------------------------------------

data Run (ids : Ids) : CExp → Table → Table → ℕ → Set
data Fill (ids : Ids) : GExp → Table → Table → Slot → Set

data Run ids where
  run-var : ∀ {x t j} →
    lookupName x ids ≡ just j →
    Run ids (c-var x) t t j
  run-emb : ∀ {g t t' s} →
    Fill ids g (reserve t) t' s →
    Run ids (c-emb g) t (setSlot (length t) s t') (length t)
  run-mu : ∀ {xs g t t' s} →
    Fill (bindIds xs (length t) ids) g (reserve t) t' s →
    Run ids (c-mu xs g) t (setSlot (length t) s t') (length t)

data Fill ids where
  fil-end : ∀ {t} → Fill ids g-end t t s-end
  fil-send : ∀ {A c t u j} →
    Run ids c t u j →
    Fill ids (g-send A c) t u (s-send A j)
  fil-recv : ∀ {A c t u j} →
    Run ids c t u j →
    Fill ids (g-recv A c) t u (s-recv A j)
  fil-choose : ∀ {c d t u1 j u2 k} →
    Run ids c t u1 j →
    Run ids d u1 u2 k →
    Fill ids (g-choose c d) t u2 (s-choose j k)
  fil-branch : ∀ {c d t u1 j u2 k} →
    Run ids c t u1 j →
    Run ids d u1 u2 k →
    Fill ids (g-branch c d) t u2 (s-branch j k)

mutual
  run-of : ∀ ids c t u i → LiveC c →
    compileC ids c t ≡ just (u , i) →
    Run ids c t u i
  -- The `Maybe` is an argument, not a `with`. A `with` on
  -- `lookupName` would freeze `compileC`, and the equality we still
  -- need for `run-var` would be rewritten away.
  run-of ids (c-var x) t u i lv-var eq = var-arm (lookupName x ids) refl eq
    where
    var-arm : (m : Maybe ℕ) → lookupName x ids ≡ m →
      compileC ids (c-var x) t ≡ just (u , i) →
      Run ids (c-var x) t u i
    var-arm (just j) lq eq1 = var-body (just-inj (reduce eq1))
      where
      reduce : compileC ids (c-var x) t ≡ just (u , i) →
        just (t , j) ≡ just (u , i)
      reduce eq2 rewrite lq = eq2
      var-body : (t , j) ≡ (u , i) → Run ids (c-var x) t u i
      var-body refl = run-var lq
    var-arm nothing lq eq1 rewrite lq = ⊥-elim (nothing≢just eq1)
  run-of ids (c-emb g) t u i (lv-emb lg) eq =
    emb-run ids g t u i lg eq
  run-of ids (c-mu xs g) t u i (lv-mu lg) eq =
    mu-run ids xs g t u i lg eq

  emb-run : ∀ ids g t u i → LiveG g →
    compileC ids (c-emb g) t ≡ just (u , i) →
    Run ids (c-emb g) t u i
  emb-run ids g t u i lg eq = emb-arm (fill ids g (reserve t)) refl eq
    where
    emb-arm : (m : Maybe (Table × Slot)) →
      fill ids g (reserve t) ≡ m →
      compileC ids (c-emb g) t ≡ just (u , i) →
      Run ids (c-emb g) t u i
    emb-arm (just (t' , s)) fq eq1 = emb-body (just-inj (reduce eq1))
      where
      reduce : compileC ids (c-emb g) t ≡ just (u , i) →
        just (setSlot (length t) s t' , length t) ≡ just (u , i)
      reduce eq2 rewrite fq = eq2
      emb-body : (setSlot (length t) s t' , length t) ≡ (u , i) →
        Run ids (c-emb g) t u i
      emb-body refl = run-emb (fill-of ids g (reserve t) t' s lg fq)
    emb-arm nothing fq eq1 rewrite fq = ⊥-elim (nothing≢just eq1)

  mu-run : ∀ ids xs g t u i → LiveG g →
    compileC ids (c-mu xs g) t ≡ just (u , i) →
    Run ids (c-mu xs g) t u i
  mu-run ids xs g t u i lg eq =
    mu-arm (fill (bindIds xs (length t) ids) g (reserve t)) refl eq
    where
    mu-arm : (m : Maybe (Table × Slot)) →
      fill (bindIds xs (length t) ids) g (reserve t) ≡ m →
      compileC ids (c-mu xs g) t ≡ just (u , i) →
      Run ids (c-mu xs g) t u i
    mu-arm (just (t' , s)) fq eq1 = mu-body (just-inj (reduce eq1))
      where
      reduce : compileC ids (c-mu xs g) t ≡ just (u , i) →
        just (setSlot (length t) s t' , length t) ≡ just (u , i)
      reduce eq2 rewrite fq = eq2
      mu-body : (setSlot (length t) s t' , length t) ≡ (u , i) →
        Run ids (c-mu xs g) t u i
      mu-body refl =
        run-mu (fill-of (bindIds xs (length t) ids) g (reserve t) t' s lg fq)
    mu-arm nothing fq eq1 rewrite fq = ⊥-elim (nothing≢just eq1)

  fill-of : ∀ ids g t u s → LiveG g →
    fill ids g t ≡ just (u , s) →
    Fill ids g t u s
  fill-of ids g-end t .t .s-end lv-end refl = fil-end
  fill-of ids (g-send A c) t u s (lv-send lc) eq =
    send-fill ids A c t u s lc eq
  fill-of ids (g-recv A c) t u s (lv-recv lc) eq =
    recv-fill ids A c t u s lc eq
  fill-of ids (g-choose c d) t u s (lv-choose lc ld) eq =
    choose-fill ids c d t u s lc ld eq
  fill-of ids (g-branch c d) t u s (lv-branch lc ld) eq =
    branch-fill ids c d t u s lc ld eq

  send-fill : ∀ ids A c t u s → LiveC c →
    fill ids (g-send A c) t ≡ just (u , s) →
    Fill ids (g-send A c) t u s
  send-fill ids A c t u s lc eq = send-arm (compileC ids c t) refl eq
    where
    send-arm : (m : Maybe (Table × ℕ)) →
      compileC ids c t ≡ m →
      fill ids (g-send A c) t ≡ just (u , s) →
      Fill ids (g-send A c) t u s
    send-arm (just (t' , j)) ceq eq1 = send-body (just-inj (reduce eq1))
      where
      reduce : fill ids (g-send A c) t ≡ just (u , s) →
        just (t' , s-send A j) ≡ just (u , s)
      reduce eq2 rewrite ceq = eq2
      send-body : (t' , s-send A j) ≡ (u , s) →
        Fill ids (g-send A c) t u s
      send-body refl = fil-send (run-of ids c t t' j lc ceq)
    send-arm nothing ceq eq1 rewrite ceq = ⊥-elim (nothing≢just eq1)

  recv-fill : ∀ ids A c t u s → LiveC c →
    fill ids (g-recv A c) t ≡ just (u , s) →
    Fill ids (g-recv A c) t u s
  recv-fill ids A c t u s lc eq = recv-arm (compileC ids c t) refl eq
    where
    recv-arm : (m : Maybe (Table × ℕ)) →
      compileC ids c t ≡ m →
      fill ids (g-recv A c) t ≡ just (u , s) →
      Fill ids (g-recv A c) t u s
    recv-arm (just (t' , j)) ceq eq1 = recv-body (just-inj (reduce eq1))
      where
      reduce : fill ids (g-recv A c) t ≡ just (u , s) →
        just (t' , s-recv A j) ≡ just (u , s)
      reduce eq2 rewrite ceq = eq2
      recv-body : (t' , s-recv A j) ≡ (u , s) →
        Fill ids (g-recv A c) t u s
      recv-body refl = fil-recv (run-of ids c t t' j lc ceq)
    recv-arm nothing ceq eq1 rewrite ceq = ⊥-elim (nothing≢just eq1)

  choose-fill : ∀ ids c d t u s → LiveC c → LiveC d →
    fill ids (g-choose c d) t ≡ just (u , s) →
    Fill ids (g-choose c d) t u s
  choose-fill ids c d t u s lc ld eq = choose-arm (compileC ids c t) refl eq
    where
    choose-arm : (m : Maybe (Table × ℕ)) →
      compileC ids c t ≡ m →
      fill ids (g-choose c d) t ≡ just (u , s) →
      Fill ids (g-choose c d) t u s
    choose-arm nothing ceq eq1 rewrite ceq = ⊥-elim (nothing≢just eq1)
    choose-arm (just (t1 , j)) ceq eq1 =
      choose-arm2 (compileC ids d t1) refl
      where
      choose-arm2 : (m : Maybe (Table × ℕ)) →
        compileC ids d t1 ≡ m →
        Fill ids (g-choose c d) t u s
      choose-arm2 nothing deq rewrite ceq | deq = ⊥-elim (nothing≢just eq1)
      choose-arm2 (just (t2 , k)) deq = choose-body (just-inj (reduce eq1))
        where
        reduce : fill ids (g-choose c d) t ≡ just (u , s) →
          just (t2 , s-choose j k) ≡ just (u , s)
        reduce eq2 rewrite ceq | deq = eq2
        choose-body : (t2 , s-choose j k) ≡ (u , s) →
          Fill ids (g-choose c d) t u s
        choose-body refl =
          fil-choose (run-of ids c t t1 j lc ceq)
                     (run-of ids d t1 t2 k ld deq)

  branch-fill : ∀ ids c d t u s → LiveC c → LiveC d →
    fill ids (g-branch c d) t ≡ just (u , s) →
    Fill ids (g-branch c d) t u s
  branch-fill ids c d t u s lc ld eq = branch-arm (compileC ids c t) refl eq
    where
    branch-arm : (m : Maybe (Table × ℕ)) →
      compileC ids c t ≡ m →
      fill ids (g-branch c d) t ≡ just (u , s) →
      Fill ids (g-branch c d) t u s
    branch-arm nothing ceq eq1 rewrite ceq = ⊥-elim (nothing≢just eq1)
    branch-arm (just (t1 , j)) ceq eq1 =
      branch-arm2 (compileC ids d t1) refl
      where
      branch-arm2 : (m : Maybe (Table × ℕ)) →
        compileC ids d t1 ≡ m →
        Fill ids (g-branch c d) t u s
      branch-arm2 nothing deq rewrite ceq | deq = ⊥-elim (nothing≢just eq1)
      branch-arm2 (just (t2 , k)) deq = branch-body (just-inj (reduce eq1))
        where
        reduce : fill ids (g-branch c d) t ≡ just (u , s) →
          just (t2 , s-branch j k) ≡ just (u , s)
        reduce eq2 rewrite ceq | deq = eq2
        branch-body : (t2 , s-branch j k) ≡ (u , s) →
          Fill ids (g-branch c d) t u s
        branch-body refl =
          fil-branch (run-of ids c t t1 j lc ceq)
                     (run-of ids d t1 t2 k ld deq)

<-irr : ∀ {n} → ¬ (n < n)
<-irr {nzero} ()
<-irr {suc n} (s≤s p) = <-irr {n} p

<⇒≢ : ∀ {i n} → i < n → i ≢ n
<⇒≢ p refl = <-irr p

mutual
  run-grew : ∀ {ids c t u i} → Run ids c t u i → length t ≤ length u
  fill-grew : ∀ {ids g t u s} → Fill ids g t u s → length t ≤ length u

  run-grew (run-var _) = ≤-refl
  run-grew (run-emb {t = t} {t' = t'} {s = s} f) =
    <⇒≤ (subst (λ n → length t < n)
               (sym (set-len (length t) s t' body-room))
               body-room)
    where
    body-room : length t < length t'
    body-room = subst (λ n → n ≤ length t') (reserve-len t) (fill-grew f)
  run-grew (run-mu {t = t} {t' = t'} {s = s} f) =
    <⇒≤ (subst (λ n → length t < n)
               (sym (set-len (length t) s t' body-room))
               body-room)
    where
    body-room : length t < length t'
    body-room = subst (λ n → n ≤ length t') (reserve-len t) (fill-grew f)

  fill-grew fil-end = ≤-refl
  fill-grew (fil-send r) = run-grew r
  fill-grew (fil-recv r) = run-grew r
  fill-grew (fil-choose r1 r2) = ≤-trans (run-grew r1) (run-grew r2)
  fill-grew (fil-branch r1 r2) = ≤-trans (run-grew r1) (run-grew r2)

  run-keep : ∀ {ids c t u i} → Run ids c t u i →
    ∀ j → j < length t → lookup u j ≡ lookup t j
  fill-keep : ∀ {ids g t u s} → Fill ids g t u s →
    ∀ j → j < length t → lookup u j ≡ lookup t j

  run-keep (run-var _) _ _ = refl
  run-keep (run-emb {t = t} {t' = t'} {s = s} f) j lt =
    trans (set-else (length t) j s t' (λ eq → <⇒≢ lt (sym eq)))
          (trans (fill-keep f j (<-≤ lt (reserve-≤ t)))
                 (reserve-look t j lt))
  run-keep (run-mu {t = t} {t' = t'} {s = s} f) j lt =
    trans (set-else (length t) j s t' (λ eq → <⇒≢ lt (sym eq)))
          (trans (fill-keep f j (<-≤ lt (reserve-≤ t)))
                 (reserve-look t j lt))

  fill-keep fil-end _ _ = refl
  fill-keep (fil-send r) j lt = run-keep r j lt
  fill-keep (fil-recv r) j lt = run-keep r j lt
  fill-keep (fil-choose r1 r2) j lt =
    trans (run-keep r2 j (<-≤ lt (run-grew r1))) (run-keep r1 j lt)
  fill-keep (fil-branch r1 r2) j lt =
    trans (run-keep r2 j (<-≤ lt (run-grew r1))) (run-keep r1 j lt)

fill-room : ∀ {ids g t t' s} →
  Fill ids g (reserve t) t' s → length t < length t'
fill-room {t = t} {t' = t'} f =
  subst (λ n → n ≤ length t') (reserve-len t) (fill-grew f)

------------------------------------------------------------------------
-- `Agree W u hs` says the final table and `u` carry the same slot
-- below `length u`, except at holes still waiting for `setSlot`.
-- Every hole is strictly below the next index this compilation
-- will reserve (`Below`).
------------------------------------------------------------------------

data InH (j : ℕ) : List ℕ → Set where
  inH-hd : ∀ {k hs} → j ≡ k → InH j (k ∷ hs)
  inH-tl : ∀ {k hs} → InH j hs → InH j (k ∷ hs)

data Below : List ℕ → ℕ → Set where
  bw-[] : ∀ {n} → Below [] n
  bw-∷  : ∀ {k hs n} → k < n → Below hs n → Below (k ∷ hs) n

below-not : ∀ {j hs n} → Below hs n → n ≤ j → ¬ InH j hs
below-not bw-[] _ ()
below-not (bw-∷ p _) le (inH-hd refl) = <-irr (<-≤ p le)
below-not (bw-∷ _ rest) le (inH-tl h) = below-not rest le h

below-raise : ∀ {hs n} → Below hs n → Below hs (suc n)
below-raise bw-[] = bw-[]
below-raise (bw-∷ p rest) = bw-∷ (<-≤ p (n≤1+n _)) (below-raise rest)

below-push : ∀ {hs i} → Below hs i → Below (i ∷ hs) (suc i)
below-push {i = i} b = bw-∷ (n<1+n i) (below-raise b)

below-≤ : ∀ {hs m n} → Below hs m → m ≤ n → Below hs n
below-≤ bw-[] _ = bw-[]
below-≤ (bw-∷ p rest) le = bw-∷ (<-≤ p le) (below-≤ rest le)

split-not : ∀ {j i hs} → ¬ InH j (i ∷ hs) → j ≢ i × ¬ InH j hs
split-not {j} {i} nh = (λ eq → nh (inH-hd eq)) , (λ h → nh (inH-tl h))

Agree : Table → Table → List ℕ → Set
Agree W u hs = ∀ j → j < length u → ¬ InH j hs → lookup W j ≡ lookup u j

agree-id : ∀ u → Agree u u []
agree-id _ _ _ _ = refl

agree-prefix : ∀ {W u1 u2 hs} →
  Agree W u2 hs →
  length u1 ≤ length u2 →
  (∀ j → j < length u1 → lookup u2 j ≡ lookup u1 j) →
  Agree W u1 hs
agree-prefix ag le keep j lt nh = trans (ag j (<-≤ lt le) nh) (keep j lt)

agree-unseat : ∀ {W t' s hs} i →
  i < length t' →
  Agree W (setSlot i s t') hs →
  Agree W t' (i ∷ hs)
agree-unseat {W} {t'} {s} {hs} i room ag j lt nh =
  trans (ag j j<u (proj₂ (split-not nh)))
        (set-else i j s t' (λ eq → proj₁ (split-not nh) (sym eq)))
  where
  j<u : j < length (setSlot i s t')
  j<u = subst (λ n → j < n) (sym (set-len i s t' room)) lt

------------------------------------------------------------------------
-- The reserved index of a `c-mu` is a hole until `setSlot`. The
-- body's back-edges name that hole. `body-below` puts the hole under
-- the length of the reserved table.
------------------------------------------------------------------------

body-below : ∀ {hs} (t : Table) →
  Below hs (length t) →
  Below (length t ∷ hs) (length (reserve t))
body-below {hs} t bw =
  subst (λ n → Below (length t ∷ hs) n)
        (sym (reserve-len t))
        (below-push bw)

------------------------------------------------------------------------
-- A node of the final table. The slot is what `denote` observes.
-- Links to other nodes live outside the record, so the graph stays
-- strictly positive. A link is either a node already sealed or a
-- mu-frame still open. Sealing a frame turns the second into the
-- first and drops every frame the path pushed after that binder.
------------------------------------------------------------------------

module Graph (W : Table) where

  record Node : Set where
    constructor nd
    field
      idx  : ℕ
      env  : Env
      bd   : GExp
      slot : Slot
      fit  : lookup W idx ≡ just slot

  data HasN : List Node → ℕ → Env → GExp → Set where
    hn-hd : ∀ {n ns j ρ g} →
      j ≡ Node.idx n → ρ ≡ Node.env n → g ≡ Node.bd n →
      HasN (n ∷ ns) j ρ g
    hn-tl : ∀ {n ns j ρ g} →
      HasN ns j ρ g →
      HasN (n ∷ ns) j ρ g

  data HasD (gr : List Node) (ps : List Open) : ℕ → Env → GExp → Set where
    hd-node : ∀ {j ρ g} → HasN gr j ρ g → HasD gr ps j ρ g
    hd-pend : ∀ {j ρ g} → HasP ps j ρ g → HasD gr ps j ρ g

  data Tied (gr : List Node) (ps : List Open) (ρ : Env) : GExp → Slot → Set where
    td-end : Tied gr ps ρ g-end s-end
    td-send : ∀ {A c j} →
      HasD gr ps j (proj₁ (cont ρ c)) (proj₂ (cont ρ c)) →
      Tied gr ps ρ (g-send A c) (s-send A j)
    td-recv : ∀ {A c j} →
      HasD gr ps j (proj₁ (cont ρ c)) (proj₂ (cont ρ c)) →
      Tied gr ps ρ (g-recv A c) (s-recv A j)
    td-choose : ∀ {c d j k} →
      HasD gr ps j (proj₁ (cont ρ c)) (proj₂ (cont ρ c)) →
      HasD gr ps k (proj₁ (cont ρ d)) (proj₂ (cont ρ d)) →
      Tied gr ps ρ (g-choose c d) (s-choose j k)
    td-branch : ∀ {c d j k} →
      HasD gr ps j (proj₁ (cont ρ c)) (proj₂ (cont ρ c)) →
      HasD gr ps k (proj₁ (cont ρ d)) (proj₂ (cont ρ d)) →
      Tied gr ps ρ (g-branch c d) (s-branch j k)

  data Cover (gr : List Node) : List Open → List Node → Set where
    cv-[] : ∀ {ps} → Cover gr ps []
    cv-∷  : ∀ {ps n ns} →
      Tied gr ps (Node.env n) (Node.bd n) (Node.slot n) →
      Cover gr ps ns →
      Cover gr ps (n ∷ ns)

  open-dest : ∀ {gr j ρ g} → HasD gr [] j ρ g → HasN gr j ρ g
  open-dest (hd-node h) = h
  open-dest (hd-pend ())

  record Found (gr : List Node) (j : ℕ) (ρ : Env) (g : GExp) : Set where
    constructor found
    field
      n   : Node
      td  : Tied gr [] (Node.env n) (Node.bd n) (Node.slot n)
      eqi : j ≡ Node.idx n
      eqρ : ρ ≡ Node.env n
      eqg : g ≡ Node.bd n

  take : ∀ {gr ns j ρ g} →
    Cover gr [] ns → HasN ns j ρ g → Found gr j ρ g
  take (cv-∷ {n = n} td _) (hn-hd refl refl refl) = found n td refl refl refl
  take (cv-∷ _ rest) (hn-tl h) = take rest h
  take cv-[] ()

  -- The recursive call sits under the bisimulation constructor.
  -- `take` only finds the continuation node in the finite graph.
  sim : ∀ {gr ρ g s i} →
    Cover gr [] gr →
    Tied gr [] ρ g s →
    lookup W i ≡ just s →
    denote W i ~ unfold ρ g
  obs (sim _ td-end lk) rewrite lk = ~end
  obs (sim cv (td-send h) lk) rewrite lk with take cv (open-dest h)
  ... | found n td eqi eqρ eqg rewrite eqi | eqρ | eqg =
    ~send (sim cv td (Node.fit n))
  obs (sim cv (td-recv h) lk) rewrite lk with take cv (open-dest h)
  ... | found n td eqi eqρ eqg rewrite eqi | eqρ | eqg =
    ~recv (sim cv td (Node.fit n))
  obs (sim cv (td-choose h1 h2) lk) rewrite lk
    with take cv (open-dest h1) | take cv (open-dest h2)
  ... | found n1 td1 i1 ρ1 g1 | found n2 td2 i2 ρ2 g2
      rewrite i1 | ρ1 | g1 | i2 | ρ2 | g2 =
      ~choose (sim cv td1 (Node.fit n1)) (sim cv td2 (Node.fit n2))
  obs (sim cv (td-branch h1 h2) lk) rewrite lk
    with take cv (open-dest h1) | take cv (open-dest h2)
  ... | found n1 td1 i1 ρ1 g1 | found n2 td2 i2 ρ2 g2
      rewrite i1 | ρ1 | g1 | i2 | ρ2 | g2 =
      ~branch (sim cv td1 (Node.fit n1)) (sim cv td2 (Node.fit n2))

  sim-at : ∀ {gr j ρ g} →
    Cover gr [] gr →
    HasN gr j ρ g →
    denote W j ~ unfold ρ g
  sim-at cov h with take cov h
  ... | found n td eqi eqρ eqg rewrite eqi | eqρ | eqg =
    sim cov td (Node.fit n)

  liftN : ∀ {ns j ρ g} extra → HasN ns j ρ g → HasN (extra ++ ns) j ρ g
  liftN [] h = h
  liftN (_ ∷ extra) h = hn-tl (liftN extra h)

  liftD : ∀ {ns ps j ρ g} extra →
    HasD ns ps j ρ g → HasD (extra ++ ns) ps j ρ g
  liftD extra (hd-node h) = hd-node (liftN extra h)
  liftD _ (hd-pend h) = hd-pend h

  liftT : ∀ {ns ps ρ g s} extra →
    Tied ns ps ρ g s → Tied (extra ++ ns) ps ρ g s
  liftT _ td-end = td-end
  liftT extra (td-send h) = td-send (liftD extra h)
  liftT extra (td-recv h) = td-recv (liftD extra h)
  liftT extra (td-choose h1 h2) = td-choose (liftD extra h1) (liftD extra h2)
  liftT extra (td-branch h1 h2) = td-branch (liftD extra h1) (liftD extra h2)

  liftC : ∀ {ns ps ms} extra →
    Cover ns ps ms → Cover (extra ++ ns) ps ms
  liftC _ cv-[] = cv-[]
  liftC extra (cv-∷ td rest) = cv-∷ (liftT extra td) (liftC extra rest)

  -- The frame being sealed is the head of the pending stack. A link
  -- to that frame becomes a link to the node. A link to an older
  -- frame stays pending. A link to a node already sealed is kept.
  sealD : ∀ {ns ps j ρ g i ρ0 g0 s} →
    (fit : lookup W i ≡ just s) →
    HasD ns (op i ρ0 g0 ∷ ps) j ρ g →
    HasD (nd i ρ0 g0 s fit ∷ ns) ps j ρ g
  sealD _ (hd-node h) = hd-node (hn-tl h)
  sealD _ (hd-pend (hp-hd eqj eqρ eqg)) = hd-node (hn-hd eqj eqρ eqg)
  sealD _ (hd-pend (hp-tl h)) = hd-pend h

  sealT : ∀ {ns ps ρ g s0 i ρ0 g0 s} →
    (fit : lookup W i ≡ just s) →
    Tied ns (op i ρ0 g0 ∷ ps) ρ g s0 →
    Tied (nd i ρ0 g0 s fit ∷ ns) ps ρ g s0
  sealT _ td-end = td-end
  sealT fit (td-send h) = td-send (sealD fit h)
  sealT fit (td-recv h) = td-recv (sealD fit h)
  sealT fit (td-choose h1 h2) = td-choose (sealD fit h1) (sealD fit h2)
  sealT fit (td-branch h1 h2) = td-branch (sealD fit h1) (sealD fit h2)

  sealC : ∀ {ns ps ms i ρ0 g0 s} →
    (fit : lookup W i ≡ just s) →
    Cover ns (op i ρ0 g0 ∷ ps) ms →
    Cover (nd i ρ0 g0 s fit ∷ ns) ps ms
  sealC _ cv-[] = cv-[]
  sealC fit (cv-∷ td rest) = cv-∷ (sealT fit td) (sealC fit rest)

  moveD : ∀ {ns ns' ps j ρ g} →
    ns ≡ ns' → HasD ns ps j ρ g → HasD ns' ps j ρ g
  moveD {ps = ps} {j = j} {ρ = ρ} {g = g} eq h =
    subst (λ ns → HasD ns ps j ρ g) eq h

  moveT : ∀ {ns ns' ps ρ g s} →
    ns ≡ ns' → Tied ns ps ρ g s → Tied ns' ps ρ g s
  moveT {ps = ps} {ρ = ρ} {g = g} {s = s} eq td =
    subst (λ ns → Tied ns ps ρ g s) eq td

  moveC : ∀ {ns ns' ps ms} →
    ns ≡ ns' → Cover ns ps ms → Cover ns' ps ms
  moveC {ps = ps} {ms = ms} eq c =
    subst (λ ns → Cover ns ps ms) eq c

  cv-++ : ∀ {gr ps xs ys} →
    Cover gr ps xs → Cover gr ps ys → Cover gr ps (xs ++ ys)
  cv-++ cv-[] c2 = c2
  cv-++ (cv-∷ td rest) c2 = cv-∷ td (cv-++ rest c2)

  -- The index just reserved is not one of the holes, and `setSlot`
  -- writes the slot the final table still has there.
  place : ∀ {t' s hs} i →
    i < length t' →
    Agree W (setSlot i s t') hs →
    Below hs i →
    lookup W i ≡ just s
  place {t' = t'} {s = s} i room ag bw =
    trans (ag i i< (below-not bw ≤-refl))
          (set-here i s t' room)
    where
    i< : i < length (setSlot i s t')
    i< = subst (λ n → i < n) (sym (set-len i s t' room)) room

  record GotC (gr : List Node) (ps : List Open) (ρ : Env)
              (c : CExp) (j : ℕ) : Set where
    constructor gotC
    field
      extra : List Node
      dest  : HasD (extra ++ gr) ps j
                (proj₁ (cont ρ c)) (proj₂ (cont ρ c))
      cov   : Cover (extra ++ gr) ps extra

  record GotG (gr : List Node) (ps : List Open) (ρ : Env)
              (g : GExp) (s : Slot) : Set where
    constructor gotG
    field
      extra : List Node
      td    : Tied (extra ++ gr) ps ρ g s
      cov   : Cover (extra ++ gr) ps extra

  -- `Sync` is the agreement of the name map with the frames.
  -- `Agree` says the final table still has every slot this
  -- sub-compilation wrote, except holes waiting for `setSlot`.
  -- `Below` says those holes sit before the next index. The
  -- recursion follows `Run` and `Fill`, which are the derivative
  -- fragment of a successful `compileC`.
  mutual
    buildC : ∀ {ids ρ ps gr hs c t u j} →
      Sync ps ids ρ →
      Run ids c t u j →
      Agree W u hs →
      Below hs (length t) →
      GotC gr ps ρ c j
    buildC sy (run-var {x = x} {j = j} lk) _ _ =
      gotC [] (hd-pend (sync-find x j sy lk)) cv-[]
    buildC {ids = ids} {ρ = ρ} {ps = ps} {gr = gr} {hs = hs} sy
      (run-emb {g = g} {t = t} {t' = t'} {s = s} f) ag bw =
      gotC (n ∷ GotG.extra rec)
           (hd-node (hn-hd refl refl refl))
           (cv-∷ (liftT (n ∷ []) (GotG.td rec))
                 (liftC (n ∷ []) (GotG.cov rec)))
      where
      i = length t
      room = fill-room f
      rec : GotG gr ps ρ g s
      rec = buildF {ids = ids} {ρ = ρ} {ps = ps} {gr = gr} {hs = i ∷ hs}
                   {g = g} {t = reserve t} {u = t'} {s = s}
                   sy f
                   (agree-unseat {W = W} {t' = t'} {s = s} {hs = hs} i room ag)
                   (body-below {hs = hs} t bw)
      fit = place {t' = t'} {s = s} {hs = hs} i room ag bw
      n = nd i ρ g s fit
    buildC {ids = ids} {ρ = ρ} {ps = ps} {gr = gr} {hs = hs} sy
      (run-mu {xs = xs} {g = g} {t = t} {t' = t'} {s = s} f) ag bw =
      gotC (n ∷ GotG.extra rec)
           (hd-node (hn-hd refl refl refl))
           (cv-∷ (sealT fit (GotG.td rec))
                 (sealC fit (GotG.cov rec)))
      where
      i = length t
      room = fill-room f
      ρμ = bindAll xs g ρ
      rec : GotG gr (op i ρμ g ∷ ps) ρμ g s
      rec = buildF {ids = bindIds xs i ids} {ρ = ρμ}
                   {ps = op i ρμ g ∷ ps} {gr = gr} {hs = i ∷ hs}
                   {g = g} {t = reserve t} {u = t'} {s = s}
                   (sy-∷ xs i g sy) f
                   (agree-unseat {W = W} {t' = t'} {s = s} {hs = hs} i room ag)
                   (body-below {hs = hs} t bw)
      fit = place {t' = t'} {s = s} {hs = hs} i room ag bw
      n = nd i ρμ g s fit

    buildF : ∀ {ids ρ ps gr hs g t u s} →
      Sync ps ids ρ →
      Fill ids g t u s →
      Agree W u hs →
      Below hs (length t) →
      GotG gr ps ρ g s
    buildF _ fil-end _ _ = gotG [] td-end cv-[]
    buildF sy (fil-send r) ag bw =
      gotG (GotC.extra rec) (td-send (GotC.dest rec)) (GotC.cov rec)
      where rec = buildC sy r ag bw
    buildF sy (fil-recv r) ag bw =
      gotG (GotC.extra rec) (td-recv (GotC.dest rec)) (GotC.cov rec)
      where rec = buildC sy r ag bw
    buildF {ids = ids} {ρ = ρ} {ps = ps} {gr = gr} {hs = hs} sy
      (fil-choose {c = c} {d = d} {t = t} {u1 = u1} {j = j} {u2 = u2} {k = k} r1 r2)
      ag bw = joined
      where
      rec1 : GotC gr ps ρ c j
      rec1 = buildC {ids = ids} {ρ = ρ} {ps = ps} {gr = gr} {hs = hs}
                    {c = c} {t = t} {u = u1} {j = j}
                    sy r1
                    (agree-prefix {W = W} {u1 = u1} {u2 = u2} {hs = hs}
                       ag (run-grew r2) (run-keep r2))
                    bw
      e1 = GotC.extra rec1
      rec2 : GotC (e1 ++ gr) ps ρ d k
      rec2 = buildC {ids = ids} {ρ = ρ} {ps = ps} {gr = e1 ++ gr} {hs = hs}
                    {c = d} {t = u1} {u = u2} {j = k}
                    sy r2 ag
                    (below-≤ {hs = hs} bw (run-grew r1))
      e2 = GotC.extra rec2
      assoc = ++-assoc e2 e1 gr
      dL = liftD e2 (GotC.dest rec1)
      dR = GotC.dest rec2
      td0 : Tied (e2 ++ (e1 ++ gr)) ps ρ (g-choose c d) (s-choose j k)
      td0 = td-choose dL dR
      cov0 : Cover (e2 ++ (e1 ++ gr)) ps (e2 ++ e1)
      cov0 = cv-++ (GotC.cov rec2) (liftC e2 (GotC.cov rec1))
      joined : GotG gr ps ρ (g-choose c d) (s-choose j k)
      joined = gotG (e2 ++ e1) (moveT (sym assoc) td0) (moveC (sym assoc) cov0)
    buildF {ids = ids} {ρ = ρ} {ps = ps} {gr = gr} {hs = hs} sy
      (fil-branch {c = c} {d = d} {t = t} {u1 = u1} {j = j} {u2 = u2} {k = k} r1 r2)
      ag bw = joined
      where
      rec1 : GotC gr ps ρ c j
      rec1 = buildC {ids = ids} {ρ = ρ} {ps = ps} {gr = gr} {hs = hs}
                    {c = c} {t = t} {u = u1} {j = j}
                    sy r1
                    (agree-prefix {W = W} {u1 = u1} {u2 = u2} {hs = hs}
                       ag (run-grew r2) (run-keep r2))
                    bw
      e1 = GotC.extra rec1
      rec2 : GotC (e1 ++ gr) ps ρ d k
      rec2 = buildC {ids = ids} {ρ = ρ} {ps = ps} {gr = e1 ++ gr} {hs = hs}
                    {c = d} {t = u1} {u = u2} {j = k}
                    sy r2 ag
                    (below-≤ {hs = hs} bw (run-grew r1))
      e2 = GotC.extra rec2
      assoc = ++-assoc e2 e1 gr
      dL = liftD e2 (GotC.dest rec1)
      dR = GotC.dest rec2
      td0 : Tied (e2 ++ (e1 ++ gr)) ps ρ (g-branch c d) (s-branch j k)
      td0 = td-branch dL dR
      cov0 : Cover (e2 ++ (e1 ++ gr)) ps (e2 ++ e1)
      cov0 = cv-++ (GotC.cov rec2) (liftC e2 (GotC.cov rec1))
      joined : GotG gr ps ρ (g-branch c d) (s-branch j k)
      joined = gotG (e2 ++ e1) (moveT (sym assoc) td0) (moveC (sym assoc) cov0)

-- A successful closed elaboration of the derivative fragment
-- compiles to a node bisimilar to `unfold` of `cont []`. The empty
-- `Sync` is the closed frame stack. `buildC` is the same fact under
-- an arbitrary stack.
compiled : ∀ {s c t i} →
  elabC [] s ≡ good c →
  compileC [] c [] ≡ just (t , i) →
  LiveC c →
  denote t i ~ unfold (proj₁ (cont [] c)) (proj₂ (cont [] c))
compiled {c = c} {t = t} {i = i} _ eq lv = sim-at cov dst
  where
  open Graph t
  rec = buildC {ids = []} {ρ = []} {ps = []} {gr = []} {hs = []}
               {c = c} {t = []} {u = t} {j = i}
               sy-[] (run-of [] c [] t i lv eq) (agree-id t) bw-[]
  e = GotC.extra rec
  cov = moveC (++-identityʳ e) (GotC.cov rec)
  dst = open-dest (moveD (++-identityʳ e) (GotC.dest rec))

loop-node : denote loopT 0 ~
  unfold (proj₁ (cont [] loopC)) (proj₂ (cont [] loopC))
loop-node = compiled {s = loopS} {c = loopC} {t = loopT} {i = nzero}
  loop-elab
  (trans (sym (loadS-good loopS loopC loop-elab)) loop-load)
  (lv-mu (lv-send lv-var))

end-node : denote endT 0 ~
  unfold (proj₁ (cont [] endC)) (proj₂ (cont [] endC))
end-node = compiled {s = endS} {c = endC} {t = endT} {i = nzero}
  end-elab
  (trans (sym (loadS-good endS endC end-elab)) end-load)
  (lv-mu (lv-send (lv-emb (lv-recv (lv-emb lv-end)))))

ch-node : denote chT 0 ~
  unfold (proj₁ (cont [] chC)) (proj₂ (cont [] chC))
ch-node = compiled {s = chS} {c = chC} {t = chT} {i = nzero}
  ch-elab
  (trans (sym (loadS-good chS chC ch-elab)) ch-load)
  (lv-mu (lv-choose (lv-emb (lv-send lv-var)) (lv-emb lv-end)))

flat-node : denote flatT 0 ~
  unfold (proj₁ (cont [] flatC)) (proj₂ (cont [] flatC))
flat-node = compiled {s = flatS} {c = flatC} {t = flatT} {i = nzero}
  flat-elab
  (trans (sym (loadS-good flatS flatC flat-elab)) flat-load)
  (lv-mu (lv-send lv-var))

nest-node : denote nestT 0 ~
  unfold (proj₁ (cont [] nestC)) (proj₂ (cont [] nestC))
nest-node = compiled {s = nestS} {c = nestC} {t = nestT} {i = nzero}
  nest-elab
  (trans (sym (loadS-good nestS nestC nest-elab)) nest-load)
  (lv-mu (lv-send (lv-mu (lv-recv lv-var))))

shadow-node : denote shadowT 0 ~
  unfold (proj₁ (cont [] shadowC)) (proj₂ (cont [] shadowC))
shadow-node = compiled {s = shadowS} {c = shadowC} {t = shadowT} {i = nzero}
  shadow-elab
  (trans (sym (loadS-good shadowS shadowC shadow-elab)) shadow-load)
  (lv-mu (lv-choose (lv-emb (lv-recv lv-var)) (lv-mu (lv-send lv-var))))

-- End-to-end adequacy of `loadS`, `Leg`, and `accept` against `unfold`
-- for every closed recursive protocol in `LiveC`.
compiled-leg⇔∞ : ∀ {s c ms} →
  elabC [] s ≡ good c →
  LiveC c →
  ∃ λ t → ∃ λ i →
    loadS s ≡ just (t , i) ×
    (Leg t ms i ⇔ Leg∞ ms (unfold (proj₁ (cont [] c)) (proj₂ (cont [] c))))
compiled-leg⇔∞ {s} {c} {ms} el lv =
  let t , i , lseq , ib , bok = closed-load s c el
      eqc = trans (sym (loadS-good s c el)) lseq
      sim = compiled {s = s} {c = c} {t = t} {i = i} el eqc lv
  in t , i , lseq ,
     mk⇔ (λ lg → leg∞-~ sim (leg→∞ lg))
          (λ lg∞ → ∞→leg bok ib (leg∞-~ (~sym sim) lg∞))

compiled-accept⇔∞ : ∀ {s c ms} →
  elabC [] s ≡ good c →
  LiveC c →
  ∃ λ t → ∃ λ i →
    loadS s ≡ just (t , i) ×
    ((accept t ms i ≡ true) ⇔ Leg∞ ms (unfold (proj₁ (cont [] c)) (proj₂ (cont [] c))))
compiled-accept⇔∞ {s} {c} {ms} el lv =
  let t , i , lseq , ib , bok = closed-load s c el
      eqc = trans (sym (loadS-good s c el)) lseq
      sim = compiled {s = s} {c = c} {t = t} {i = i} el eqc lv
  in t , i , lseq ,
     mk⇔ (λ eq → leg∞-~ sim (accept-sound∞ t ms i eq))
          (λ lg∞ → accept-complete∞ t ms i bok ib (leg∞-~ (~sym sim) lg∞))

