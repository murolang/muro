------------------------------------------------------------------------
-- Closed evidence of Empty, on the ⊢ fragment, under --safe.
--
-- The lemmas are stated for an arbitrary signature. σ-empty is the
-- case with no data and no definitions, and the names preservation,
-- Normalising, and Empty-evid-from are that case. Nothing downstream
-- has to change to keep using them.
--
-- Proved here, with conversion the relation ≈ of Muro.Convert:
--
--   Empty-intro      an introduction form (ze, su, one, λ, refl, pair)
--                    never checks against Empty, in any σ, Γ, and mode;
--   ctor-≠shape      a constructor spine is not inferred at a rigid
--                    shape (Empty, Nat, Unit, Π, ...). A bare nullary
--                    ground constructor is inferred at its data type,
--                    which has no shape; an applied spine is an
--                    application whose function converts to Π, and that
--                    function is the same clash;
--   ctor-no-⇐        a constructor spine does not check at a type of
--                    rigid shape. Checked, its type converts to a dty
--                    spine (≈-Spine-shape); inferred, ctor-≠shape;
--   dty-no-⇒         a dty spine is not an evidence term, in any σ.
--                    ⇒-dty and t-dty are spec. In spec a dty may be
--                    typed, and this file does not claim otherwise;
--   ne-untyped-⇒     a closed neutral evidence term is untyped. A def
--                    head that is allowed to unfold is not neutral:
--                    δ steps. A neutral def is one that may not unfold;
--   Empty-nf         no closed normal evidence term has type Empty,
--                    for ⊢ and for the declarative ⊨ of Muro.Typing.
--                    A normal term has no unfolding def head;
--   progress-raw⇐    a closed well-typed evidence term is normal, takes
--                    a ⟶ step, or exposes a closed Nat clash path
--                    plam t : {0 ≡ suc b : (_ : I) → Nat} (NatClash σ);
--   progress-⇐       progress under ClashFree σ (no NatClash σ).
--                    Empty⊨→NatClash⊨ constructs a NatClash⊨ σ from any
--                    closed evidence of Empty, so refuting NatClash⊨ σ
--                    without hypothesis is equivalent to Empty-evid;
--   preservation-σ   a ⟶ step keeps closed evidence at Empty (⊨) for
--                    any WfSig, a corollary of Muro.Typing.pres.
--                    preservation is the σ-empty case;
--   Empty-evid-fromσ normalisation of closed evidence (Normalisingσ)
--                    gives: no closed evidence of Empty. The hypothesis
--                    is an argument. Empty-evid-from is the σ-empty
--                    case. No axiom is added.
--
-- Not proved: Empty-evid itself. What is missing is exactly
-- Normalisingσ: normalisation of closed evidence terms. Type is
-- impredicative (Π (X : Type) → X : Type), so a set-theoretic model
-- in Agda is not available. Do not cite Empty-evid as a theorem.
-- GoodSig, WfData, and checker acceptance are Muro.WfData and
-- Muro.SigWf. This file does not assume them: the lemmas hold for
-- every signature.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.Consistency where

open import Data.Bool.Base using (true)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; ∃; Σ; proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst)

open import Muro.Base
open import Muro.Syntax
open import Muro.Subst using (appsFrom; wk)
open import Muro.SubstLemmas using (inst-wk)
open import Muro.Env
open import Muro.Spine
open import Muro.Reduction
open import Muro.Convert
open import Muro.Data using (Kan; kan-base; kan-prod; kan-pi; kan-pathP; kan-trunc)
open import Muro.Check using (unfStepOf; unfSpine)
open import Muro.Frag using (us-pair; us-id; us-step)
open import Muro.Judgement
open import Muro.Typing

fail≢ok : ∀ {A : Set} {e} {d : A} → fail e ≡ ok d → ⊥
fail≢ok ()

------------------------------------------------------------------------
-- A constructor spine is not inferred at a rigid shape. A bare nullary
-- ground constructor is inferred at its data type (⇒-ctor). An applied
-- spine is an application, so the function's inferred type converts to
-- Π, and that function is a shorter constructor spine.
------------------------------------------------------------------------

ctor-≠shape : ∀ {σ n} {Γ : Ctx n} {m i j as e B A u s}
  → Spine (ctor i j) as e
  → σ , Γ ⊢[ m ] e ⇒ B ⊣ u
  → HasShape A s
  → σ ⊢[ spec ] B ≈ A
  → ⊥
ctor-≠shape sp-[] (⇒-ctor _ _ _ _ _) hs c =
  ≈-Spine-shape dh-dty sp-[] hs c
ctor-≠shape (sp-snoc sp) (⇒-app-aff D cF _ _) _ _ =
  ctor-≠shape sp D h-pi cF
ctor-≠shape (sp-snoc sp) (⇒-app-era D cF _) _ _ =
  ctor-≠shape sp D h-pi cF
ctor-≠shape (sp-snoc sp) (⇒-app-reuse D cF _ _ _) _ _ =
  ctor-≠shape sp D h-pi cF
ctor-≠shape (sp-snoc sp) (⇒-app-copy D cF _ _ _) _ _ =
  ctor-≠shape sp D h-pi cF

ctor-no-⇐ : ∀ {σ n} {Γ : Ctx n} {m i j as e A u s}
  → Spine (ctor i j) as e → HasShape A s → σ , Γ ⊢[ m ] e ⇐ A ⊣ u → ⊥
ctor-no-⇐ sp hs (⇐-conv D c) = ctor-≠shape sp D hs c
ctor-no-⇐ _ hs (⇐-ctor {di = di} {ps = ps} {idxs = idxs} _ cA _ _ _ _ _ _ _) =
  ≈-Spine-shape dh-dty (Spine-appsFrom (dty di) (ps ++ idxs)) hs (≈-sym cA)
ctor-no-⇐ () _ (⇐-lam _ _ _ _ _ _ _)
ctor-no-⇐ () _ (⇐-refl _ _ _)
ctor-no-⇐ () _ (⇐-plam _ _ _ _ _ _)
ctor-no-⇐ () _ (⇐-tinc _ _ _)
ctor-no-⇐ () _ (⇐-tsquash _ _ _ _ _ _)
ctor-no-⇐ () _ (⇐-qcls _ _ _)
ctor-no-⇐ () _ (⇐-qeq _ _ _ _ _ _ _)
ctor-no-⇐ () _ (⇐-qsquash _ _ _ _ _ _)
ctor-no-⇐ () _ (⇐-pair _ _ _ _ _ _)
ctor-no-⇐ () _ (⇐-letp _ _ _ _ _ _)
ctor-no-⇐ () _ (⇐-unf _ _ _ _ _ _ _ _)
ctor-no-⇐ () _ (⇐-unfR _ _ _ _ _ _ _ _)
ctor-no-⇐ () _ (⇐-unfA _ _ _ _ _ _ _)
ctor-no-⇐ () _ (⇐-unfRA _ _ _ _ _ _ _)
ctor-no-⇐ () _ (⇐-unfS _ _ _ _ _)
ctor-no-⇐ () _ (⇐-unfC _ _ _ _ _ _)

dty-no-⇒ : ∀ {σ n} {Γ : Ctx n} {i as e B u}
  → Spine (dty i) as e → σ , Γ ⊢[ evid ] e ⇒ B ⊣ u → ⊥
dty-no-⇒ sp-[] ()
dty-no-⇒ (sp-snoc sp) (⇒-app-aff D _ _ _) = dty-no-⇒ sp D
dty-no-⇒ (sp-snoc sp) (⇒-app-era D _ _) = dty-no-⇒ sp D
dty-no-⇒ (sp-snoc sp) (⇒-app-reuse D _ _ _ _) = dty-no-⇒ sp D
dty-no-⇒ (sp-snoc sp) (⇒-app-copy D _ _ _ _) = dty-no-⇒ sp D

dty-no-⇐ : ∀ {σ n} {Γ : Ctx n} {i as e A u}
  → Spine (dty i) as e → σ , Γ ⊢[ evid ] e ⇐ A ⊣ u → ⊥
dty-no-⇐ sp (⇐-conv D _) = dty-no-⇒ sp D
dty-no-⇐ sp (⇐-ctor sp′ _ _ _ _ _ _ _ _) with Spine-unique head-dty head-ctor sp sp′
... | () , _
dty-no-⇐ () (⇐-lam _ _ _ _ _ _ _)
dty-no-⇐ () (⇐-refl _ _ _)
dty-no-⇐ () (⇐-plam _ _ _ _ _ _)
dty-no-⇐ () (⇐-tinc _ _ _)
dty-no-⇐ () (⇐-tsquash _ _ _ _ _ _)
dty-no-⇐ () (⇐-qcls _ _ _)
dty-no-⇐ () (⇐-qeq _ _ _ _ _ _ _)
dty-no-⇐ () (⇐-qsquash _ _ _ _ _ _)
dty-no-⇐ () (⇐-pair _ _ _ _ _ _)
dty-no-⇐ () (⇐-letp _ _ _ _ _ _)
dty-no-⇐ () (⇐-unf _ _ _ _ _ _ _ _)
dty-no-⇐ () (⇐-unfR _ _ _ _ _ _ _ _)
dty-no-⇐ () (⇐-unfA _ _ _ _ _ _ _)
dty-no-⇐ () (⇐-unfRA _ _ _ _ _ _ _)
dty-no-⇐ () (⇐-unfS _ _ _ _ _)
dty-no-⇐ () (⇐-unfC _ _ _ _ _ _)

ctor-no⊨ : ∀ {σ n} {Γ : Ctx n} {m i j as e A s}
  → Spine (ctor i j) as e → HasShape A s → σ , Γ ⊨⁰[ m ] e ∶ A → ⊥
ctor-no⊨ sp hs D with ctor-inv sp D
... | ca {i = i} {ps = ps} {idxs = idxs} _ _ _ _ _ _ =
  Spine-shape dh-dty (Spine-appsFrom (dty i) (ps ++ idxs)) hs

dty-no⊨ : ∀ {σ n} {Γ : Ctx n} {i as e A}
  → Spine (dty i) as e → σ , Γ ⊨⁰[ evid ] e ∶ A → ⊥
dty-no⊨ sp (t-ctor sp′ _) with Spine-unique head-dty head-ctor sp sp′
... | () , _
-- A bare dty is not an empty pattern: t-ctor's term is whatever the
-- spine says, so Spine-unique is the clash. t-dty is spec. Every
-- other evid introduction has a different head, and an application
-- is the three clauses below.
dty-no⊨ (sp-snoc sp) (t-app-aff (conv D _) _) = dty-no⊨ sp D
dty-no⊨ (sp-snoc sp) (t-app-era (conv D _) _) = dty-no⊨ sp D
dty-no⊨ (sp-snoc sp) (t-app-reuse (conv D _) _ _) = dty-no⊨ sp D

------------------------------------------------------------------------
-- The term `empty` is spec-only.
------------------------------------------------------------------------

no-evid-empty-⇒ : ∀ {σ n} {Γ : Ctx n} {A u} →
  σ , Γ ⊢[ evid ] empty ⇒ A ⊣ u → ⊥
no-evid-empty-⇒ ()

no-evid-empty-⇐ : ∀ {σ n} {Γ : Ctx n} {A u} →
  σ , Γ ⊢[ evid ] empty ⇐ A ⊣ u → ⊥
no-evid-empty-⇐ (⇐-conv D _) = no-evid-empty-⇒ D
no-evid-empty-⇐ (⇐-ctor () _ _ _ _ _ _ _ _)

------------------------------------------------------------------------
-- Introduction forms are never evidence of Empty: they infer a canonical
-- type former other than Empty, and ≈ separates distinct normal forms.
------------------------------------------------------------------------

data Intro {n} : Tm n → Set where
  i-ze   : Intro ze
  i-su   : ∀ {t} → Intro (su t)
  i-one  : Intro one
  i-lam  : ∀ {q A t} → Intro (lam q A t)
  i-rfl  : Intro rfl
  i-pair : ∀ {a b} → Intro (pair a b)
  i-i0   : Intro i0
  i-i1   : Intro i1
  i-plam : ∀ {t} → Intro (plam t)
  i-tinc : ∀ {a} → Intro (tinc a)
  i-qcls : ∀ {a} → Intro (qcls a)

Empty-intro-⇒ : ∀ {σ n} {Γ : Ctx n} {m e B u} →
  Intro e → σ , Γ ⊢[ m ] e ⇒ B ⊣ u → σ ⊢[ spec ] B ≈ empty → ⊥
Empty-intro-⇒ i-ze ⇒-ze c with ≈-shape h-nat h-empty c
... | ()
Empty-intro-⇒ i-su (⇒-su _) c with ≈-shape h-nat h-empty c
... | ()
Empty-intro-⇒ i-one ⇒-one c with ≈-shape h-unit h-empty c
... | ()
Empty-intro-⇒ i-lam (⇒-lam _ _ _ _ _) c with ≈-shape h-pi h-empty c
... | ()
Empty-intro-⇒ i-rfl () _
Empty-intro-⇒ i-pair (⇒-pair _ _ _ _ _) c with ≈-shape h-prod h-empty c
... | ()
Empty-intro-⇒ i-i0 (⇒-i0 _) c with ≈-shape h-ivl h-empty c
... | ()
Empty-intro-⇒ i-i1 (⇒-i1 _) c with ≈-shape h-ivl h-empty c
... | ()
Empty-intro-⇒ i-plam () _
Empty-intro-⇒ i-tinc () _
Empty-intro-⇒ i-qcls () _

Empty-intro : ∀ {σ n} {Γ : Ctx n} {m e u} →
  Intro e → σ , Γ ⊢[ m ] e ⇐ empty ⊣ u → ⊥
Empty-intro i (⇐-conv D c) = Empty-intro-⇒ i D c
Empty-intro i-lam (⇐-lam _ c _ _ _ _ _) with ≈-shape h-empty h-pi c
... | ()
Empty-intro i-rfl (⇐-refl c _ _) with ≈-shape h-empty h-idt c
... | ()
Empty-intro i-plam (⇐-plam c _ _ _ _ _) with ≈-shape h-empty h-pathP c
... | ()
Empty-intro i-pair (⇐-pair c _ _ _ _ _) with ≈-shape h-empty h-prod c
... | ()
Empty-intro i-ze (⇐-ctor () _ _ _ _ _ _ _ _)
Empty-intro i-su (⇐-ctor () _ _ _ _ _ _ _ _)
Empty-intro i-one (⇐-ctor () _ _ _ _ _ _ _ _)
Empty-intro i-lam (⇐-ctor () _ _ _ _ _ _ _ _)
Empty-intro i-rfl (⇐-ctor () _ _ _ _ _ _ _ _)
Empty-intro i-pair (⇐-ctor () _ _ _ _ _ _ _ _)
Empty-intro i-i0 (⇐-ctor () _ _ _ _ _ _ _ _)
Empty-intro i-i1 (⇐-ctor () _ _ _ _ _ _ _ _)
Empty-intro i-plam (⇐-ctor () _ _ _ _ _ _ _ _)
Empty-intro i-tinc (⇐-tinc c _ _) with ≈-shape h-empty h-trunc c
... | ()
Empty-intro i-tinc (⇐-ctor () _ _ _ _ _ _ _ _)
Empty-intro i-qcls (⇐-qcls c _ _) with ≈-shape h-empty h-quot c
... | ()
Empty-intro i-qcls (⇐-ctor () _ _ _ _ _ _ _ _)

------------------------------------------------------------------------
-- Closed neutral terms are not evidence. There is no variable in the
-- empty context. A def head that may unfold is not neutral (δ steps);
-- a neutral def is one the mode does not unfold. There is no ⊢ rule
-- for a foreign head in evidence mode.
------------------------------------------------------------------------

ne-untyped-⇒ : ∀ {σ e B u} →
  Ne σ evid e → σ , ε ⊢[ evid ] e ⇒ B ⊣ u → ⊥
ne-untyped-⇐ : ∀ {σ e A u} →
  Ne σ evid e → σ , ε ⊢[ evid ] e ⇐ A ⊣ u → ⊥

ne-untyped-⇒ (ne-var {x = ()}) _
ne-untyped-⇒ (ne-def stuck) (⇒-def lk al) = stuck lk al
ne-untyped-⇒ (ne-app ne) (⇒-app-aff D _ _ _) = ne-untyped-⇒ ne D
ne-untyped-⇒ (ne-app ne) (⇒-app-era D _ _) = ne-untyped-⇒ ne D
ne-untyped-⇒ (ne-app ne) (⇒-app-reuse D _ _ _ _) = ne-untyped-⇒ ne D
ne-untyped-⇒ (ne-app ne) (⇒-app-copy D _ _ _ _) = ne-untyped-⇒ ne D
ne-untyped-⇒ (ne-mNat ne) (⇒-mNat D _ _ _ _ _) = ne-untyped-⇐ ne D
ne-untyped-⇒ (ne-mUnit ne) (⇒-mUnit D _ _ _) = ne-untyped-⇐ ne D
ne-untyped-⇒ (ne-mEmp ne) (⇒-mEmp D _) = ne-untyped-⇐ ne D
ne-untyped-⇒ (ne-rwt ne) (⇒-rwt D _ _ _) = ne-untyped-⇒ ne D
ne-untyped-⇒ (ne-mData ne) (⇒-mData D _ _ _ _ _ _ _ _) = ne-untyped-⇒ ne D
ne-untyped-⇒ (ne-letp ne) (⇒-letp D _ _ _ _ _ _) = ne-untyped-⇒ ne D
ne-untyped-⇒ (ne-ucons ne) (⇒-ucons D _ _) = ne-untyped-⇒ ne D
ne-untyped-⇒ (ne-papp ne) (⇒-papp _ D _ _ _) = ne-untyped-⇒ ne D
ne-untyped-⇒ (ne-coe-r ne) (⇒-coe _ _ _ Dr _ _ _ _ _ _) = ne-untyped-⇐ ne Dr
ne-untyped-⇒ (ne-coe-s0 ne) (⇒-coe _ _ _ _ Ds _ _ _ _ _) = ne-untyped-⇐ ne Ds
ne-untyped-⇒ (ne-coe-s1 ne) (⇒-coe _ _ _ _ Ds _ _ _ _ _) = ne-untyped-⇐ ne Ds
ne-untyped-⇒ (ne-hcom-r ne) (⇒-hcom _ Dr _ _ _ _ _ _ _ _ _ _ _ _ _ _) = ne-untyped-⇐ ne Dr
ne-untyped-⇒ (ne-hcom-s0 ne) (⇒-hcom _ _ Ds _ _ _ _ _ _ _ _ _ _ _ _ _) = ne-untyped-⇐ ne Ds
ne-untyped-⇒ (ne-hcom-s1 ne) (⇒-hcom _ _ Ds _ _ _ _ _ _ _ _ _ _ _ _ _) = ne-untyped-⇐ ne Ds
ne-untyped-⇒ (ne-hcom-x _ ne) (⇒-hcom _ _ _ _ Dx _ _ _ _ _ _ _ _ _ _ _) = ne-untyped-⇐ ne Dx
ne-untyped-⇒ (ne-trec ne) (⇒-trec _ _ _ _ _ De _ _) = ne-untyped-⇐ ne De
ne-untyped-⇒ (ne-qind ne) (⇒-qind _ _ _ _ _ _ _ De _ _) = ne-untyped-⇐ ne De
ne-untyped-⇒ (ne-pdiscr ne) (⇒-pdiscr _ _ Dp) = ne-untyped-⇐ ne Dp
ne-untyped-⇒ (ne-foreign f-i64) ()

ne-untyped-⇒ (ne-foreign f-tensor) ()
ne-untyped-⇒ (ne-foreign f-addi) ()
ne-untyped-⇒ (ne-foreign f-muli) ()
ne-untyped-⇒ (ne-foreign f-addt) ()
ne-untyped-⇒ (ne-foreign f-toi64) ()
ne-untyped-⇒ (ne-foreign f-packi) ()

ne-untyped-⇐ ne (⇐-conv D _) = ne-untyped-⇒ ne D
ne-untyped-⇐ ne (⇐-ctor sp _ _ _ _ _ _ _ _) = ne-Spine ne sp
ne-untyped-⇐ (ne-foreign ()) (⇐-lam _ _ _ _ _ _ _)
ne-untyped-⇐ (ne-foreign ()) (⇐-refl _ _ _)
ne-untyped-⇐ (ne-foreign ()) (⇐-plam _ _ _ _ _ _)
ne-untyped-⇐ (ne-foreign ()) (⇐-tinc _ _ _)
ne-untyped-⇐ (ne-tsquash ne) (⇐-tsquash _ _ _ _ Dr _) = ne-untyped-⇐ ne Dr
ne-untyped-⇐ (ne-foreign ()) (⇐-qcls _ _ _)
ne-untyped-⇐ (ne-qeq ne) (⇐-qeq _ _ _ _ _ Dr _) = ne-untyped-⇐ ne Dr
ne-untyped-⇐ (ne-qsquash ne) (⇐-qsquash _ _ _ _ Dr _) = ne-untyped-⇐ ne Dr
ne-untyped-⇐ (ne-foreign ()) (⇐-pair _ _ _ _ _ _)
ne-untyped-⇐ (ne-letp ne) (⇐-letp D _ _ _ _ _) = ne-untyped-⇒ ne D
ne-untyped-⇐ (ne-foreign ()) (⇐-unf _ _ _ _ _ _ _ _)
ne-untyped-⇐ (ne-foreign ()) (⇐-unfR _ _ _ _ _ _ _ _)
ne-untyped-⇐ (ne-foreign ()) (⇐-unfA _ _ _ _ _ _ _)
ne-untyped-⇐ (ne-foreign ()) (⇐-unfRA _ _ _ _ _ _ _)
ne-untyped-⇐ (ne-foreign ()) (⇐-unfS _ _ _ _ _)
ne-untyped-⇐ (ne-foreign ()) (⇐-unfC _ _ _ _ _ _)

-- unfStepOf on an application succeeds only when the head is ν, so the
-- application is a ν spine and stays one under reduction.
ok-nu-app : ∀ {n} {S G fam} {f a : Tm n}
  → unfStepOf S (app f a) ≡ ok (G , fam)
  → Σ (NuSpine (app f a)) (λ p → appish p ≡ true)
ok-nu-app {S = S} {G = G} {fam = fam} {f = f} {a = a} eq = go f a [] eq
  where
  go : ∀ h i is → unfSpine S (unspine-go h (i ∷ is)) ≡ ok (G , fam)
    → Σ (NuSpine (appsFrom h (i ∷ is))) (λ p → appish p ≡ true)
  go (app h′ b) i is eq′ = go h′ b (i ∷ is) eq′
  go (nu F) i is _ = ns-apps F i is , appish-apps F i is
  go (var _) _ _ ()
  go typ _ _ ()
  go (pi _ _ _) _ _ ()
  go (lam _ _ _) _ _ ()
  go nat _ _ ()
  go ze _ _ ()
  go (su _) _ _ ()
  go unit _ _ ()
  go one _ _ ()
  go empty _ _ ()
  go (dty _) _ _ ()
  go (ctor _ _) _ _ ()
  go (mData _ _ ars _) _ _ ()
  go (mNat _ _ _ _) _ _ ()
  go (mEmp _ _) _ _ ()
  go (mUnit _ _ _) _ _ ()
  go (idt _ _ _) _ _ ()
  go rfl _ _ ()
  go (rwt _ _ _) _ _ ()
  go (def _) _ _ ()
  go (ann _ _) _ _ ()
  go (prod _ _) _ _ ()
  go (pair _ _) _ _ ()
  go (letp _ _) _ _ ()
  go (unf _ _) _ _ ()
  go (ucons _) _ _ ()
  go i64 _ _ ()
  go f32ty _ _ ()
  go (tensor _ _) _ _ ()
  go (addi _ _) _ _ ()
  go (muli _ _) _ _ ()
  go (addt _ _) _ _ ()
  go (toi64 _) _ _ ()
  go (packi _ _) _ _ ()
  go (word _ _) _ _ ()
  go (f32 _ _) _ _ ()
  go ivl _ _ ()
  go i0 _ _ ()
  go i1 _ _ ()
  go (pathP _ _ _) _ _ ()
  go (plam _) _ _ ()
  go (papp _ _) _ _ ()
  go (coe _ _ _ _) _ _ ()
  go (hcom _ _ _ _ _ _ _) _ _ ()
  go (trunc _) _ _ ()
  go (tinc _) _ _ ()
  go (tsquash _ _ _) _ _ ()
  go (trec _ _ _ _ _) _ _ ()
  go (quot _ _) _ _ ()
  go (qcls _) _ _ ()
  go (qeq _ _ _ _) _ _ ()
  go (qsquash _ _ _) _ _ ()
  go (qind _ _ _ _ _ _ _) _ _ ()
  go (pdiscr _ _) _ _ ()

-- An application is not a shaped term. A bare ν is.
shape-app : ∀ {n s} {t : Tm n}
  → HasShape t s → (h : NuSpine t) → appish h ≡ true → ⊥
shape-app _ ns-nu ()
shape-app () (ns-app _) _

-- The type a ν step reads is not a shaped term of a different head.
-- A bare ν keeps shape s-nu. An application of one stays an application.
rigid-spine : ∀ {σ n} {S T′ G : Tm n} {fam s} {A : Tm n}
  → HasShape A s → (s ≡ s-nu → ⊥)
  → unfStepOf S T′ ≡ ok (G , fam)
  → σ ⊢[ spec ] A ≈ T′ → ⊥
rigid-spine {σ = σ} {S = S} {G = G} {fam = fam} {s = s} hs diff eq c with ≈→join c
... | v , rv , uv = side eq uv (shape-⇛* hs rv)
  where
  side : ∀ {T′} → unfStepOf S T′ ≡ ok (G , fam)
    → σ ⊢[ spec ] T′ ⇛* v → HasShape v s → ⊥
  side {nu _} _ r hv with nu-⇛* r
  ... | _ , refl , _ = diff (shape-unique hv h-nu)
  side {app _ _} eq′ r hv =
    let p , q = ok-nu-app eq′ in
    shape-app hv (ns-star p r) (ns-keep* p q r)
  side {var _} () _ _
  side {typ} () _ _
  side {pi _ _ _} () _ _
  side {lam _ _ _} () _ _
  side {nat} () _ _
  side {ze} () _ _
  side {su _} () _ _
  side {unit} () _ _
  side {one} () _ _
  side {empty} () _ _
  side {dty _} () _ _
  side {ctor _ _} () _ _
  side {mData _ _ ars _} () _ _
  side {mNat _ _ _ _} () _ _
  side {mEmp _ _} () _ _
  side {mUnit _ _ _} () _ _
  side {idt _ _ _} () _ _
  side {rfl} () _ _
  side {rwt _ _ _} () _ _
  side {def _} () _ _
  side {ann _ _} () _ _
  side {prod _ _} () _ _
  side {pair _ _} () _ _
  side {letp _ _} () _ _
  side {unf _ _} () _ _
  side {ucons _} () _ _
  side {i64} () _ _
  side {f32ty} () _ _
  side {tensor _ _} () _ _
  side {addi _ _} () _ _
  side {muli _ _} () _ _
  side {addt _ _} () _ _
  side {toi64 _} () _ _
  side {packi _ _} () _ _
  side {word _ _} () _ _
  side {f32 _ _} () _ _
  side {ivl} () _ _
  side {i0} () _ _
  side {i1} () _ _
  side {pathP _ _ _} () _ _
  side {plam _} () _ _
  side {papp _ _} () _ _
  side {coe _ _ _ _} () _ _
  side {hcom _ _ _ _ _ _ _} () _ _
  side {trunc _} () _ _
  side {tinc _} () _ _
  side {tsquash _ _ _} () _ _
  side {trec _ _ _ _ _} () _ _
  side {quot _ _} () _ _
  side {qcls _} () _ _
  side {qeq _ _ _ _} () _ _
  side {qsquash _ _ _} () _ _
  side {qind _ _ _ _ _ _ _} () _ _
  side {pdiscr _ _} () _ _

-- The result of an F32 operator is f32ty or nullary WBool. Neither is
-- Empty, a Π, a Nat, a product, or an identity. No equation is used.
F32-has : ∀ {σ n} {Γ : Ctx n} {m op ts R u}
  → F32Shape σ Γ m op ts R u → ∃ λ s → HasShape R s
F32-has (f32-lit _) = s-f32ty , h-f32ty
F32-has (f32-un _ _) = s-f32ty , h-f32ty
F32-has (f32-bin _ _ _ _) = s-f32ty , h-f32ty
F32-has (f32-cmp _ _ _ _) = s-wbool , h-wbool

F32-≠shape : ∀ {σ n} {Γ : Ctx n} {m op ts R u} {B : Tm n} {s}
  → F32Shape σ Γ m op ts R u
  → HasShape B s
  → (s ≡ s-f32ty → ⊥)
  → (s ≡ s-wbool → ⊥)
  → σ ⊢[ spec ] R ≈ B
  → ⊥
F32-≠shape sh hB df dw c with F32-has sh
F32-≠shape sh hB df dw c | s-f32ty , h-f32ty with ≈-shape h-f32ty hB c
... | refl = df refl
F32-≠shape sh hB df dw c | s-wbool , h-wbool with ≈-shape h-wbool hB c
... | refl = dw refl

------------------------------------------------------------------------
-- No closed normal evidence of Empty.
------------------------------------------------------------------------

Empty-nf : ∀ {σ e u} →
  Nf σ evid e → σ , ε ⊢[ evid ] e ⇐ empty ⊣ u → ⊥
Empty-nf _ D@(⇐-ctor sp _ _ _ _ _ _ _ _) = ctor-no-⇐ sp h-empty D
Empty-nf (nf-ne ne) D = ne-untyped-⇐ ne D
Empty-nf (nf-ctor sp) D = ctor-no-⇐ sp h-empty D
Empty-nf (nf-dty sp) D = dty-no-⇐ sp D
Empty-nf nf-typ (⇐-conv () _)
Empty-nf nf-pi (⇐-conv () _)
Empty-nf nf-lam D = Empty-intro i-lam D
Empty-nf nf-nat (⇐-conv () _)
Empty-nf nf-ze D = Empty-intro i-ze D
Empty-nf nf-su D = Empty-intro i-su D
Empty-nf nf-unit (⇐-conv () _)
Empty-nf nf-one D = Empty-intro i-one D
Empty-nf nf-empty D = no-evid-empty-⇐ D
Empty-nf nf-idt (⇐-conv () _)
Empty-nf nf-rfl D = Empty-intro i-rfl D
Empty-nf nf-prod (⇐-conv () _)
Empty-nf nf-pair D = Empty-intro i-pair D
Empty-nf nf-nu (⇐-conv () _)
Empty-nf nf-unf (⇐-conv (⇒-unf _ _ _ _ _) c) with ≈-shape h-nu h-empty c
... | ()
Empty-nf nf-unf (⇐-unf _ _ c _ refl _ _ _) with ≈-shape h-empty h-nu c
... | ()
Empty-nf nf-unf (⇐-unfR _ _ cT st _ _ _ _) =
  ⊥-elim (rigid-spine h-empty (λ ()) st cT)
Empty-nf nf-unf (⇐-unfA _ c _ refl _ _ _) with ≈-shape h-empty h-nu c
... | ()
Empty-nf nf-unf (⇐-unfRA _ cT st _ _ _ _) =
  ⊥-elim (rigid-spine h-empty (λ ()) st cT)
Empty-nf nf-unf (⇐-unfS _ cT st _ _) =
  ⊥-elim (rigid-spine h-empty (λ ()) st cT)
Empty-nf nf-unf (⇐-unfC _ cT st _ _ _) =
  ⊥-elim (rigid-spine h-empty (λ ()) st cT)
Empty-nf nf-f32ty (⇐-conv () _)
Empty-nf nf-wbool (⇐-conv () _)
Empty-nf nf-f32 (⇐-conv (⇒-f32 sh) c) =
  ⊥-elim (F32-≠shape sh h-empty (λ ()) (λ ()) c)
Empty-nf nf-ivl (⇐-conv () _)
Empty-nf nf-i0 D = Empty-intro i-i0 D
Empty-nf nf-i1 D = Empty-intro i-i1 D
Empty-nf nf-pathP (⇐-conv () _)
Empty-nf nf-plam D = Empty-intro i-plam D
Empty-nf nf-trunc (⇐-conv () _)
Empty-nf nf-tinc D = Empty-intro i-tinc D
Empty-nf nf-quot (⇐-conv () _)
Empty-nf nf-qcls D = Empty-intro i-qcls D

-- A data type does not convert to a term unfStepOf accepts. The join
-- of dty is dty, and a ν spine does not reduce to a dty.
dty-no-unf : ∀ {σ n} {i : ℕ} {S T′ G : Tm n} {fam}
  → unfStepOf S T′ ≡ ok (G , fam)
  → σ ⊢[ spec ] dty i ≈ T′
  → ⊥
dty-no-unf {σ = σ} {i = i} {S = S} {G = G} {fam = fam} eq c with ≈→join c
... | v , rv , uv = side eq uv (dty-stay rv)
  where
  dty-stay : ∀ {u} → σ ⊢[ spec ] dty i ⇛* u → u ≡ dty i
  dty-stay ⇛*-refl = refl
  dty-stay (⇛*-step ⇛-dty r) = dty-stay r

  side : ∀ {T′} → unfStepOf S T′ ≡ ok (G , fam)
    → σ ⊢[ spec ] T′ ⇛* v → v ≡ dty i → ⊥
  side {nu _} _ r refl with nu-⇛* r
  ... | _ , () , _
  side {app _ _} eq′ r refl with ns-star (proj₁ (ok-nu-app eq′)) r
  ... | ()
  side {var _} () _ _
  side {typ} () _ _
  side {pi _ _ _} () _ _
  side {lam _ _ _} () _ _
  side {nat} () _ _
  side {ze} () _ _
  side {su _} () _ _
  side {unit} () _ _
  side {one} () _ _
  side {empty} () _ _
  side {dty _} () _ _
  side {ctor _ _} () _ _
  side {mData _ _ ars _} () _ _
  side {mNat _ _ _ _} () _ _
  side {mEmp _ _} () _ _
  side {mUnit _ _ _} () _ _
  side {idt _ _ _} () _ _
  side {rfl} () _ _
  side {rwt _ _ _} () _ _
  side {def _} () _ _
  side {ann _ _} () _ _
  side {prod _ _} () _ _
  side {pair _ _} () _ _
  side {letp _ _} () _ _
  side {unf _ _} () _ _
  side {ucons _} () _ _
  side {i64} () _ _
  side {f32ty} () _ _
  side {tensor _ _} () _ _
  side {addi _ _} () _ _
  side {muli _ _} () _ _
  side {addt _ _} () _ _
  side {toi64 _} () _ _
  side {packi _ _} () _ _
  side {word _ _} () _ _
  side {f32 _ _} () _ _
  side {ivl} () _ _
  side {i0} () _ _
  side {i1} () _ _
  side {pathP _ _ _} () _ _
  side {plam _} () _ _
  side {papp _ _} () _ _
  side {coe _ _ _ _} () _ _
  side {hcom _ _ _ _ _ _ _} () _ _
  side {trunc _} () _ _
  side {tinc _} () _ _
  side {tsquash _ _ _} () _ _
  side {trec _ _ _ _ _} () _ _
  side {quot _ _} () _ _
  side {qcls _} () _ _
  side {qeq _ _ _ _} () _ _
  side {qsquash _ _ _} () _ _
  side {qind _ _ _ _ _ _ _} () _ _
  side {pdiscr _ _} () _ _

-- uncons reads a ν. A bare constructor is inferred at a dty, and an
-- applied constructor spine is not inferred.
ctor-no-unf : ∀ {σ i j as e T T′ G fam u}
  → Spine (ctor i j) as e
  → σ , ε ⊢[ evid ] e ⇒ T ⊣ u
  → σ ⊢[ spec ] T ≈ T′
  → unfStepOf T T′ ≡ ok (G , fam)
  → ⊥
ctor-no-unf sp-[] (⇒-ctor _ _ _ _ _) c st = dty-no-unf st c
ctor-no-unf (sp-snoc sp) (⇒-app-aff D cF _ _) _ _ = ctor-≠shape sp D h-pi cF
ctor-no-unf (sp-snoc sp) (⇒-app-era D cF _) _ _ = ctor-≠shape sp D h-pi cF
ctor-no-unf (sp-snoc sp) (⇒-app-reuse D cF _ _ _) _ _ = ctor-≠shape sp D h-pi cF
ctor-no-unf (sp-snoc sp) (⇒-app-copy D cF _ _ _) _ _ = ctor-≠shape sp D h-pi cF

------------------------------------------------------------------------
-- Progress: a closed well-typed evidence term is normal or steps.
------------------------------------------------------------------------

Step : ∀ {σ} → Tm 0 → Set
Step {σ} e = ∃ λ e′ → σ ⊢[ evid ] e ⟶ e′

Prog : ∀ {σ} → Tm 0 → Set
Prog {σ} e = Nf σ evid e ⊎ Step {σ} e

-- uncons of a closed evidence term. An inferred unfold has UShape, so
-- the step is the stream wrap or the identity unfold. A neutral
-- scrutinee stays neutral. Any other canonical form has a type whose
-- shape is not a ν spine.
ucons-canon : ∀ {σ s T T′ G fam u} →
  Nf σ evid s →
  σ , ε ⊢[ evid ] s ⇒ T ⊣ u →
  σ ⊢[ spec ] T ≈ T′ →
  unfStepOf T T′ ≡ ok (G , fam) →
  Prog {σ} (ucons s)
ucons-canon (nf-ne ne) _ _ _ = inj₁ (nf-ne (ne-ucons ne))
ucons-canon nf-ze ⇒-ze c st = ⊥-elim (rigid-spine h-nat (λ ()) st c)
ucons-canon nf-su (⇒-su _) c st = ⊥-elim (rigid-spine h-nat (λ ()) st c)
ucons-canon nf-one ⇒-one c st = ⊥-elim (rigid-spine h-unit (λ ()) st c)
ucons-canon nf-lam (⇒-lam _ _ _ _ _) c st = ⊥-elim (rigid-spine h-pi (λ ()) st c)
ucons-canon nf-pair (⇒-pair _ _ _ _ _) c st = ⊥-elim (rigid-spine h-prod (λ ()) st c)
ucons-canon nf-unf (⇒-unf _ _ _ us-pair _) _ _ = inj₂ (_ , ι-ucons-p)
ucons-canon nf-unf (⇒-unf _ _ _ us-id _) _ _ = inj₂ (_ , ι-ucons-0)
ucons-canon nf-unf (⇒-unf _ _ _ us-step _) _ _ = inj₂ (_ , ι-ucons-r)
ucons-canon (nf-ctor sp) D c st = ⊥-elim (ctor-no-unf sp D c st)
ucons-canon (nf-dty sp) D _ _ = ⊥-elim (dty-no-⇒ sp D)
ucons-canon nf-typ ()
ucons-canon nf-pi ()
ucons-canon nf-nat ()
ucons-canon nf-unit ()
ucons-canon nf-empty ()
ucons-canon nf-idt ()
ucons-canon nf-rfl ()
ucons-canon nf-prod ()
ucons-canon nf-nu ()
ucons-canon nf-f32ty ()
ucons-canon nf-wbool ()
ucons-canon nf-f32 (⇒-f32 sh) c st with F32-has sh
ucons-canon nf-f32 (⇒-f32 sh) c st | s-f32ty , h-f32ty =
  ⊥-elim (rigid-spine h-f32ty (λ ()) st c)
ucons-canon nf-f32 (⇒-f32 sh) c st | s-wbool , h-wbool =
  ⊥-elim (rigid-spine h-wbool (λ ()) st c)
ucons-canon nf-ivl () _ _
ucons-canon nf-i0 (⇒-i0 _) c st = ⊥-elim (rigid-spine h-ivl (λ ()) st c)
ucons-canon nf-i1 (⇒-i1 _) c st = ⊥-elim (rigid-spine h-ivl (λ ()) st c)
ucons-canon nf-pathP () _ _
ucons-canon nf-plam () _ _
ucons-canon nf-trunc () _ _
ucons-canon nf-tinc () _ _
ucons-canon nf-quot () _ _
ucons-canon nf-qcls () _ _

data IsLam {n} : Tm n → Set where
  is-lam : ∀ {q A t} → IsLam (lam q A t)

-- Canonical forms, for normal closed evidence at each type former.

nf-fun : ∀ {σ f F q A B u} →
  Nf σ evid f → σ , ε ⊢[ evid ] f ⇒ F ⊣ u →
  σ ⊢[ spec ] F ≈ pi q A B → IsLam f
nf-fun (nf-ne ne) D _ = ⊥-elim (ne-untyped-⇒ ne D)
nf-fun (nf-ctor sp) D c = ⊥-elim (ctor-≠shape sp D h-pi c)
nf-fun (nf-dty sp) D _ = ⊥-elim (dty-no-⇒ sp D)
nf-fun nf-lam _ _ = is-lam
nf-fun nf-ze ⇒-ze c with ≈-shape h-nat h-pi c
... | ()
nf-fun nf-su (⇒-su _) c with ≈-shape h-nat h-pi c
... | ()
nf-fun nf-one ⇒-one c with ≈-shape h-unit h-pi c
... | ()
nf-fun nf-typ () _
nf-fun nf-pi () _
nf-fun nf-nat () _
nf-fun nf-unit () _
nf-fun nf-empty () _
nf-fun nf-idt () _
nf-fun nf-rfl () _
nf-fun nf-prod () _
nf-fun nf-pair (⇒-pair _ _ _ _ _) c with ≈-shape h-prod h-pi c
... | ()
nf-fun nf-nu ()
nf-fun nf-unf (⇒-unf _ _ _ _ _) c with ≈-shape h-nu h-pi c
... | ()
nf-fun nf-f32ty () _
nf-fun nf-wbool () _
nf-fun nf-f32 (⇒-f32 sh) c = ⊥-elim (F32-≠shape sh h-pi (λ ()) (λ ()) c)
nf-fun nf-ivl () _
nf-fun nf-i0 (⇒-i0 _) c with ≈-shape h-ivl h-pi c
... | ()
nf-fun nf-i1 (⇒-i1 _) c with ≈-shape h-ivl h-pi c
... | ()
nf-fun nf-pathP () _
nf-fun nf-plam () _
nf-fun nf-trunc () _
nf-fun nf-tinc () _
nf-fun nf-quot () _
nf-fun nf-qcls () _

nf-nat-prog : ∀ {σ e P z s u} →
  Nf σ evid e → σ , ε ⊢[ evid ] e ⇐ nat ⊣ u →
  Prog {σ} (mNat e P z s)
nf-nat-prog _ D@(⇐-ctor sp _ _ _ _ _ _ _ _) = ⊥-elim (ctor-no-⇐ sp h-nat D)
nf-nat-prog (nf-ne ne) D = ⊥-elim (ne-untyped-⇐ ne D)
nf-nat-prog (nf-ctor sp) D = ⊥-elim (ctor-no-⇐ sp h-nat D)
nf-nat-prog (nf-dty sp) D = ⊥-elim (dty-no-⇐ sp D)
nf-nat-prog nf-ze _ = inj₂ (_ , ιz)
nf-nat-prog nf-su _ = inj₂ (_ , ιs)
nf-nat-prog nf-lam (⇐-conv (⇒-lam _ _ _ _ _) c) with ≈-shape h-pi h-nat c
... | ()
nf-nat-prog nf-lam (⇐-lam _ c _ _ _ _ _) with ≈-shape h-nat h-pi c
... | ()
nf-nat-prog nf-rfl (⇐-refl c _ _) with ≈-shape h-nat h-idt c
... | ()
nf-nat-prog nf-one (⇐-conv ⇒-one c) with ≈-shape h-unit h-nat c
... | ()
nf-nat-prog nf-typ (⇐-conv () _)
nf-nat-prog nf-pi (⇐-conv () _)
nf-nat-prog nf-nat (⇐-conv () _)
nf-nat-prog nf-unit (⇐-conv () _)
nf-nat-prog nf-empty (⇐-conv () _)
nf-nat-prog nf-idt (⇐-conv () _)
nf-nat-prog nf-rfl (⇐-conv () _)
nf-nat-prog nf-prod (⇐-conv () _)
nf-nat-prog nf-pair (⇐-conv (⇒-pair _ _ _ _ _) c) with ≈-shape h-prod h-nat c
... | ()
nf-nat-prog nf-pair (⇐-pair c _ _ _ _ _) with ≈-shape h-nat h-prod c
... | ()
nf-nat-prog nf-nu (⇐-conv () _)
nf-nat-prog nf-unf (⇐-conv (⇒-unf _ _ _ _ _) c) with ≈-shape h-nu h-nat c
... | ()
nf-nat-prog nf-unf (⇐-unf _ _ c _ refl _ _ _) with ≈-shape h-nat h-nu c
... | ()
nf-nat-prog nf-unf (⇐-unfR _ _ cT st _ _ _ _) =
  ⊥-elim (rigid-spine h-nat (λ ()) st cT)
nf-nat-prog nf-unf (⇐-unfA _ c _ refl _ _ _) with ≈-shape h-nat h-nu c
... | ()
nf-nat-prog nf-unf (⇐-unfRA _ cT st _ _ _ _) =
  ⊥-elim (rigid-spine h-nat (λ ()) st cT)
nf-nat-prog nf-unf (⇐-unfS _ cT st _ _) =
  ⊥-elim (rigid-spine h-nat (λ ()) st cT)
nf-nat-prog nf-unf (⇐-unfC _ cT st _ _ _) =
  ⊥-elim (rigid-spine h-nat (λ ()) st cT)
nf-nat-prog nf-f32ty (⇐-conv () _)
nf-nat-prog nf-wbool (⇐-conv () _)
nf-nat-prog nf-f32 (⇐-conv (⇒-f32 sh) c) =
  ⊥-elim (F32-≠shape sh h-nat (λ ()) (λ ()) c)
nf-nat-prog nf-ivl (⇐-conv () _)
nf-nat-prog nf-i0 (⇐-conv (⇒-i0 _) c) with ≈-shape h-ivl h-nat c
... | ()
nf-nat-prog nf-i1 (⇐-conv (⇒-i1 _) c) with ≈-shape h-ivl h-nat c
... | ()
nf-nat-prog nf-pathP (⇐-conv () _)
nf-nat-prog nf-plam (⇐-conv () _)
nf-nat-prog nf-plam (⇐-plam c _ _ _ _ _) with ≈-shape h-nat h-pathP c
... | ()
nf-nat-prog nf-trunc (⇐-conv () _)
nf-nat-prog nf-tinc (⇐-conv () _)
nf-nat-prog nf-tinc (⇐-tinc c _ _) with ≈-shape h-nat h-trunc c
... | ()
nf-nat-prog nf-quot (⇐-conv () _)
nf-nat-prog nf-qcls (⇐-conv () _)
nf-nat-prog nf-qcls (⇐-qcls c _ _) with ≈-shape h-nat h-quot c
... | ()

nf-unit-prog : ∀ {σ e P t u} →
  Nf σ evid e → σ , ε ⊢[ evid ] e ⇐ unit ⊣ u →
  Prog {σ} (mUnit e P t)
nf-unit-prog _ D@(⇐-ctor sp _ _ _ _ _ _ _ _) = ⊥-elim (ctor-no-⇐ sp h-unit D)
nf-unit-prog (nf-ne ne) D = ⊥-elim (ne-untyped-⇐ ne D)
nf-unit-prog (nf-ctor sp) D = ⊥-elim (ctor-no-⇐ sp h-unit D)
nf-unit-prog (nf-dty sp) D = ⊥-elim (dty-no-⇐ sp D)
nf-unit-prog nf-one _ = inj₂ (_ , ιtt)
nf-unit-prog nf-ze (⇐-conv ⇒-ze c) with ≈-shape h-nat h-unit c
... | ()
nf-unit-prog nf-su (⇐-conv (⇒-su _) c) with ≈-shape h-nat h-unit c
... | ()
nf-unit-prog nf-lam (⇐-conv (⇒-lam _ _ _ _ _) c) with ≈-shape h-pi h-unit c
... | ()
nf-unit-prog nf-lam (⇐-lam _ c _ _ _ _ _) with ≈-shape h-unit h-pi c
... | ()
nf-unit-prog nf-rfl (⇐-refl c _ _) with ≈-shape h-unit h-idt c
... | ()
nf-unit-prog nf-typ (⇐-conv () _)
nf-unit-prog nf-pi (⇐-conv () _)
nf-unit-prog nf-nat (⇐-conv () _)
nf-unit-prog nf-unit (⇐-conv () _)
nf-unit-prog nf-empty (⇐-conv () _)
nf-unit-prog nf-idt (⇐-conv () _)
nf-unit-prog nf-rfl (⇐-conv () _)
nf-unit-prog nf-prod (⇐-conv () _)
nf-unit-prog nf-pair (⇐-conv (⇒-pair _ _ _ _ _) c) with ≈-shape h-prod h-unit c
... | ()
nf-unit-prog nf-pair (⇐-pair c _ _ _ _ _) with ≈-shape h-unit h-prod c
... | ()
nf-unit-prog nf-nu (⇐-conv () _)
nf-unit-prog nf-unf (⇐-conv (⇒-unf _ _ _ _ _) c) with ≈-shape h-nu h-unit c
... | ()
nf-unit-prog nf-unf (⇐-unf _ _ c _ refl _ _ _) with ≈-shape h-unit h-nu c
... | ()
nf-unit-prog nf-unf (⇐-unfR _ _ cT st _ _ _ _) =
  ⊥-elim (rigid-spine h-unit (λ ()) st cT)
nf-unit-prog nf-unf (⇐-unfA _ c _ refl _ _ _) with ≈-shape h-unit h-nu c
... | ()
nf-unit-prog nf-unf (⇐-unfRA _ cT st _ _ _ _) =
  ⊥-elim (rigid-spine h-unit (λ ()) st cT)
nf-unit-prog nf-unf (⇐-unfS _ cT st _ _) =
  ⊥-elim (rigid-spine h-unit (λ ()) st cT)
nf-unit-prog nf-unf (⇐-unfC _ cT st _ _ _) =
  ⊥-elim (rigid-spine h-unit (λ ()) st cT)
nf-unit-prog nf-f32ty (⇐-conv () _)
nf-unit-prog nf-wbool (⇐-conv () _)
nf-unit-prog nf-f32 (⇐-conv (⇒-f32 sh) c) =
  ⊥-elim (F32-≠shape sh h-unit (λ ()) (λ ()) c)
nf-unit-prog nf-ivl (⇐-conv () _)
nf-unit-prog nf-i0 (⇐-conv (⇒-i0 _) c) with ≈-shape h-ivl h-unit c
... | ()
nf-unit-prog nf-i1 (⇐-conv (⇒-i1 _) c) with ≈-shape h-ivl h-unit c
... | ()
nf-unit-prog nf-pathP (⇐-conv () _)
nf-unit-prog nf-plam (⇐-conv () _)
nf-unit-prog nf-plam (⇐-plam c _ _ _ _ _) with ≈-shape h-unit h-pathP c
... | ()
nf-unit-prog nf-trunc (⇐-conv () _)
nf-unit-prog nf-tinc (⇐-conv () _)
nf-unit-prog nf-tinc (⇐-tinc c _ _) with ≈-shape h-unit h-trunc c
... | ()
nf-unit-prog nf-quot (⇐-conv () _)
nf-unit-prog nf-qcls (⇐-conv () _)
nf-unit-prog nf-qcls (⇐-qcls c _ _) with ≈-shape h-unit h-quot c
... | ()

nf-eq-prog : ∀ {σ eq E A l r P t u} →
  Nf σ evid eq → σ , ε ⊢[ evid ] eq ⇒ E ⊣ u →
  σ ⊢[ spec ] E ≈ idt A l r → Prog {σ} (rwt eq P t)
nf-eq-prog (nf-ne ne) D _ = ⊥-elim (ne-untyped-⇒ ne D)
nf-eq-prog (nf-ctor sp) D c = ⊥-elim (ctor-≠shape sp D h-idt c)
nf-eq-prog (nf-dty sp) D _ = ⊥-elim (dty-no-⇒ sp D)
nf-eq-prog nf-rfl _ _ = inj₂ (_ , ιrfl)
nf-eq-prog nf-ze ⇒-ze c with ≈-shape h-nat h-idt c
... | ()
nf-eq-prog nf-su (⇒-su _) c with ≈-shape h-nat h-idt c
... | ()
nf-eq-prog nf-one ⇒-one c with ≈-shape h-unit h-idt c
... | ()
nf-eq-prog nf-lam (⇒-lam _ _ _ _ _) c with ≈-shape h-pi h-idt c
... | ()
nf-eq-prog nf-typ () _
nf-eq-prog nf-pi () _
nf-eq-prog nf-nat () _
nf-eq-prog nf-unit () _
nf-eq-prog nf-empty () _
nf-eq-prog nf-idt () _
nf-eq-prog nf-prod () _
nf-eq-prog nf-pair (⇒-pair _ _ _ _ _) c with ≈-shape h-prod h-idt c
... | ()
nf-eq-prog nf-nu ()
nf-eq-prog nf-unf (⇒-unf _ _ _ _ _) c with ≈-shape h-nu h-idt c
... | ()
nf-eq-prog nf-f32ty () _
nf-eq-prog nf-wbool () _
nf-eq-prog nf-f32 (⇒-f32 sh) c = ⊥-elim (F32-≠shape sh h-idt (λ ()) (λ ()) c)
nf-eq-prog nf-ivl () _
nf-eq-prog nf-i0 (⇒-i0 _) c with ≈-shape h-ivl h-idt c
... | ()
nf-eq-prog nf-i1 (⇒-i1 _) c with ≈-shape h-ivl h-idt c
... | ()
nf-eq-prog nf-pathP () _
nf-eq-prog nf-plam () _
nf-eq-prog nf-trunc () _
nf-eq-prog nf-tinc () _
nf-eq-prog nf-quot () _
nf-eq-prog nf-qcls () _

nf-prod-prog : ∀ {σ e E A B t u} →
  Nf σ evid e → σ , ε ⊢[ evid ] e ⇒ E ⊣ u →
  σ ⊢[ spec ] E ≈ prod A B → Prog {σ} (letp e t)
nf-prod-prog (nf-ne ne) D _ = ⊥-elim (ne-untyped-⇒ ne D)
nf-prod-prog (nf-ctor sp) D c = ⊥-elim (ctor-≠shape sp D h-prod c)
nf-prod-prog (nf-dty sp) D _ = ⊥-elim (dty-no-⇒ sp D)
nf-prod-prog nf-pair _ _ = inj₂ (_ , ι-letp)
nf-prod-prog nf-ze ⇒-ze c with ≈-shape h-nat h-prod c
... | ()
nf-prod-prog nf-su (⇒-su _) c with ≈-shape h-nat h-prod c
... | ()
nf-prod-prog nf-one ⇒-one c with ≈-shape h-unit h-prod c
... | ()
nf-prod-prog nf-lam (⇒-lam _ _ _ _ _) c with ≈-shape h-pi h-prod c
... | ()
nf-prod-prog nf-typ () _
nf-prod-prog nf-pi () _
nf-prod-prog nf-nat () _
nf-prod-prog nf-unit () _
nf-prod-prog nf-empty () _
nf-prod-prog nf-idt () _
nf-prod-prog nf-rfl () _
nf-prod-prog nf-prod () _
nf-prod-prog nf-nu ()
nf-prod-prog nf-unf (⇒-unf _ _ _ _ _) c with ≈-shape h-nu h-prod c
... | ()
nf-prod-prog nf-f32ty () _
nf-prod-prog nf-wbool () _
nf-prod-prog nf-f32 (⇒-f32 sh) c = ⊥-elim (F32-≠shape sh h-prod (λ ()) (λ ()) c)
nf-prod-prog nf-ivl () _
nf-prod-prog nf-i0 (⇒-i0 _) c with ≈-shape h-ivl h-prod c
... | ()
nf-prod-prog nf-i1 (⇒-i1 _) c with ≈-shape h-ivl h-prod c
... | ()
nf-prod-prog nf-pathP () _
nf-prod-prog nf-plam () _
nf-prod-prog nf-trunc () _
nf-prod-prog nf-tinc () _
nf-prod-prog nf-quot () _
nf-prod-prog nf-qcls () _

nf-path-prog : ∀ {σ p E A a0 a1 r u} →
  Nf σ evid p → σ , ε ⊢[ evid ] p ⇒ E ⊣ u →
  σ ⊢[ spec ] E ≈ pathP A a0 a1 → Prog {σ} (papp p r)
nf-path-prog (nf-ne ne) D _ = ⊥-elim (ne-untyped-⇒ ne D)
nf-path-prog (nf-ctor sp) D c = ⊥-elim (ctor-≠shape sp D h-pathP c)
nf-path-prog (nf-dty sp) D _ = ⊥-elim (dty-no-⇒ sp D)
nf-path-prog nf-plam _ _ = inj₂ (_ , pβ)
nf-path-prog nf-ze ⇒-ze c with ≈-shape h-nat h-pathP c
... | ()
nf-path-prog nf-su (⇒-su _) c with ≈-shape h-nat h-pathP c
... | ()
nf-path-prog nf-one ⇒-one c with ≈-shape h-unit h-pathP c
... | ()
nf-path-prog nf-lam (⇒-lam _ _ _ _ _) c with ≈-shape h-pi h-pathP c
... | ()
nf-path-prog nf-typ () _
nf-path-prog nf-pi () _
nf-path-prog nf-nat () _
nf-path-prog nf-unit () _
nf-path-prog nf-empty () _
nf-path-prog nf-idt () _
nf-path-prog nf-rfl () _
nf-path-prog nf-prod () _
nf-path-prog nf-pair (⇒-pair _ _ _ _ _) c with ≈-shape h-prod h-pathP c
... | ()
nf-path-prog nf-nu ()
nf-path-prog nf-unf (⇒-unf _ _ _ _ _) c with ≈-shape h-nu h-pathP c
... | ()
nf-path-prog nf-f32ty () _
nf-path-prog nf-wbool () _
nf-path-prog nf-f32 (⇒-f32 sh) c = ⊥-elim (F32-≠shape sh h-pathP (λ ()) (λ ()) c)
nf-path-prog nf-ivl () _
nf-path-prog nf-i0 (⇒-i0 _) c with ≈-shape h-ivl h-pathP c
... | ()
nf-path-prog nf-i1 (⇒-i1 _) c with ≈-shape h-ivl h-pathP c
... | ()
nf-path-prog nf-pathP () _
nf-path-prog nf-trunc () _
nf-path-prog nf-tinc () _
nf-path-prog nf-quot () _
nf-path-prog nf-qcls () _

-- Closed normal terms of interval sort I are i0 or i1.
nf-ivl-end : ∀ {σ r u} →
  Nf σ evid r → σ , ε ⊢[ evid ] r ⇐ ivl ⊣ u →
  (r ≡ i0) ⊎ (r ≡ i1)
nf-ivl-end _ D@(⇐-ctor sp _ _ _ _ _ _ _ _) = ⊥-elim (ctor-no-⇐ sp h-ivl D)
nf-ivl-end (nf-ne ne) D = ⊥-elim (ne-untyped-⇐ ne D)
nf-ivl-end (nf-ctor sp) D = ⊥-elim (ctor-no-⇐ sp h-ivl D)
nf-ivl-end (nf-dty sp) D = ⊥-elim (dty-no-⇐ sp D)
nf-ivl-end nf-i0 _ = inj₁ refl
nf-ivl-end nf-i1 _ = inj₂ refl
nf-ivl-end nf-ze (⇐-conv ⇒-ze c) with ≈-shape h-nat h-ivl c
... | ()
nf-ivl-end nf-su (⇐-conv (⇒-su _) c) with ≈-shape h-nat h-ivl c
... | ()
nf-ivl-end nf-one (⇐-conv ⇒-one c) with ≈-shape h-unit h-ivl c
... | ()
nf-ivl-end nf-lam (⇐-conv (⇒-lam _ _ _ _ _) c) with ≈-shape h-pi h-ivl c
... | ()
nf-ivl-end nf-lam (⇐-lam _ c _ _ _ _ _) with ≈-shape h-ivl h-pi c
... | ()
nf-ivl-end nf-rfl (⇐-refl c _ _) with ≈-shape h-ivl h-idt c
... | ()
nf-ivl-end nf-rfl (⇐-conv () _)
nf-ivl-end nf-typ (⇐-conv () _)
nf-ivl-end nf-pi (⇐-conv () _)
nf-ivl-end nf-nat (⇐-conv () _)
nf-ivl-end nf-unit (⇐-conv () _)
nf-ivl-end nf-empty (⇐-conv () _)
nf-ivl-end nf-idt (⇐-conv () _)
nf-ivl-end nf-prod (⇐-conv () _)
nf-ivl-end nf-pair (⇐-conv (⇒-pair _ _ _ _ _) c) with ≈-shape h-prod h-ivl c
... | ()
nf-ivl-end nf-pair (⇐-pair c _ _ _ _ _) with ≈-shape h-ivl h-prod c
... | ()
nf-ivl-end nf-nu (⇐-conv () _)
nf-ivl-end nf-unf (⇐-conv (⇒-unf _ _ _ _ _) c) with ≈-shape h-nu h-ivl c
... | ()
nf-ivl-end nf-unf (⇐-unf _ _ c _ refl _ _ _) with ≈-shape h-ivl h-nu c
... | ()
nf-ivl-end nf-unf (⇐-unfR _ _ cT st _ _ _ _) =
  ⊥-elim (rigid-spine h-ivl (λ ()) st cT)
nf-ivl-end nf-unf (⇐-unfA _ c _ refl _ _ _) with ≈-shape h-ivl h-nu c
... | ()
nf-ivl-end nf-unf (⇐-unfRA _ cT st _ _ _ _) =
  ⊥-elim (rigid-spine h-ivl (λ ()) st cT)
nf-ivl-end nf-unf (⇐-unfS _ cT st _ _) =
  ⊥-elim (rigid-spine h-ivl (λ ()) st cT)
nf-ivl-end nf-unf (⇐-unfC _ cT st _ _ _) =
  ⊥-elim (rigid-spine h-ivl (λ ()) st cT)
nf-ivl-end nf-f32ty (⇐-conv () _)
nf-ivl-end nf-wbool (⇐-conv () _)
nf-ivl-end nf-f32 (⇐-conv (⇒-f32 sh) c) =
  ⊥-elim (F32-≠shape sh h-ivl (λ ()) (λ ()) c)
nf-ivl-end nf-ivl (⇐-conv () _)
nf-ivl-end nf-pathP (⇐-conv () _)
nf-ivl-end nf-plam (⇐-conv () _)
nf-ivl-end nf-plam (⇐-plam c _ _ _ _ _) with ≈-shape h-ivl h-pathP c
... | ()
nf-ivl-end nf-trunc (⇐-conv () _)
nf-ivl-end nf-tinc (⇐-conv () _)
nf-ivl-end nf-tinc (⇐-tinc c _ _) with ≈-shape h-ivl h-trunc c
... | ()
nf-ivl-end nf-quot (⇐-conv () _)
nf-ivl-end nf-qcls (⇐-conv () _)
nf-ivl-end nf-qcls (⇐-qcls c _ _) with ≈-shape h-ivl h-quot c
... | ()

coe-opp-prog : ∀ {σ r s A e} → OppEnd r s → Kan σ A → Prog {σ} (coe r s A e)
coe-opp-prog opp (kan-base cb) = inj₂ (_ , ι-coe-base opp cb)
coe-opp-prog opp (kan-prod _ _) = inj₂ (_ , ι-coe-prod opp)
coe-opp-prog opp (kan-pi _ _ _) = inj₂ (_ , ι-coe-pi opp)
coe-opp-prog opp (kan-pathP _) = inj₂ (_ , ι-coe-pathP opp)
coe-opp-prog opp (kan-trunc _) = inj₂ (_ , ι-coe-trunc opp)

-- The j-th branch term, including a skipped arm: both brs-∷ and
-- brs-skip keep the term in the list.
⊢brs-arm : ∀ {σ n} {Γ : Ctx n} {m di ps is P ci cs bs u j c}
  → σ , Γ ⊢[ m ] bs brs⟨ di , ps , is , P , ci ⟩ cs ⊣ u
  → lookupList cs j ≡ ok c
  → ∃ λ b → lookupList bs j ≡ ok b
⊢brs-arm {j = zero} (brs-∷ _ _ _ _) refl = _ , refl
⊢brs-arm {j = suc j} (brs-∷ _ _ _ rest) eq = ⊢brs-arm rest eq
⊢brs-arm {j = zero} (brs-skip _ _ _) refl = _ , refl
⊢brs-arm {j = suc j} (brs-skip _ _ rest) eq = ⊢brs-arm rest eq
⊢brs-arm brs-[] ()

-- A bare nullary ground constructor steps a match by ι-data. An applied
-- constructor spine is not inferred (its function would be a Π). Every
-- other normal form is not inferred at a dty spine.
mdata-ctor : ∀ {σ i j as e E di ps is d P ars bs u bu}
  → Spine (ctor i j) as e
  → σ , ε ⊢[ evid ] e ⇒ E ⊣ u
  → σ ⊢[ spec ] E ≈ appsFrom (dty di) (ps ++ is)
  → lookupData σ di ≡ ok d
  → σ , ε ⊢[ evid ] bs brs⟨ di , ps , is , P , 0 ⟩ DataDecl.ctors d ⊣ bu
  → Prog {σ} (mData e P ars bs)
mdata-ctor {di = di} {ps = ps} {is = is}
    sp-[] (⇒-ctor {i = i} lk0 _ _ kc _) c lk Bs
  with ≈-dty-inj (sp-[] {h = dty i}) (Spine-appsFrom (dty di) (ps ++ is)) c
... | refl , _
  with ok-inj (trans (sym lk0) lk)
... | refl
  with ⊢brs-arm Bs kc
... | _ , lb = inj₂ (_ , ι-data sp-[] lb)
mdata-ctor (sp-snoc sp) (⇒-app-aff D cF _ _) _ _ _ =
  ⊥-elim (ctor-≠shape sp D h-pi cF)
mdata-ctor (sp-snoc sp) (⇒-app-era D cF _) _ _ _ =
  ⊥-elim (ctor-≠shape sp D h-pi cF)
mdata-ctor (sp-snoc sp) (⇒-app-reuse D cF _ _ _) _ _ _ =
  ⊥-elim (ctor-≠shape sp D h-pi cF)
mdata-ctor (sp-snoc sp) (⇒-app-copy D cF _ _ _) _ _ _ =
  ⊥-elim (ctor-≠shape sp D h-pi cF)

mdata-canon : ∀ {σ e E di ps is d P ars bs u bu}
  → Nf σ evid e
  → σ , ε ⊢[ evid ] e ⇒ E ⊣ u
  → σ ⊢[ spec ] E ≈ appsFrom (dty di) (ps ++ is)
  → lookupData σ di ≡ ok d
  → σ , ε ⊢[ evid ] bs brs⟨ di , ps , is , P , 0 ⟩ DataDecl.ctors d ⊣ bu
  → Prog {σ} (mData e P ars bs)
mdata-canon (nf-ne ne) D _ _ _ = ⊥-elim (ne-untyped-⇒ ne D)
mdata-canon (nf-ctor sp) D c lk Bs = mdata-ctor sp D c lk Bs
mdata-canon (nf-dty sp) D _ _ _ = ⊥-elim (dty-no-⇒ sp D)
mdata-canon {di = di} {ps = ps} {is = is} nf-ze ⇒-ze c _ _ =
  ⊥-elim (≈-Spine-shape dh-dty (Spine-appsFrom (dty di) (ps ++ is)) h-nat (≈-sym c))
mdata-canon {di = di} {ps = ps} {is = is} nf-su (⇒-su _) c _ _ =
  ⊥-elim (≈-Spine-shape dh-dty (Spine-appsFrom (dty di) (ps ++ is)) h-nat (≈-sym c))
mdata-canon {di = di} {ps = ps} {is = is} nf-one ⇒-one c _ _ =
  ⊥-elim (≈-Spine-shape dh-dty (Spine-appsFrom (dty di) (ps ++ is)) h-unit (≈-sym c))
mdata-canon {di = di} {ps = ps} {is = is} nf-lam (⇒-lam _ _ _ _ _) c _ _ =
  ⊥-elim (≈-Spine-shape dh-dty (Spine-appsFrom (dty di) (ps ++ is)) h-pi (≈-sym c))
mdata-canon {di = di} {ps = ps} {is = is} nf-pair (⇒-pair _ _ _ _ _) c _ _ =
  ⊥-elim (≈-Spine-shape dh-dty (Spine-appsFrom (dty di) (ps ++ is)) h-prod (≈-sym c))
mdata-canon {di = di} {ps = ps} {is = is} nf-unf (⇒-unf _ _ _ _ _) c _ _ =
  ⊥-elim (≈-Spine-shape dh-dty (Spine-appsFrom (dty di) (ps ++ is)) h-nu (≈-sym c))
mdata-canon nf-typ () _ _ _
mdata-canon nf-pi () _ _ _
mdata-canon nf-nat () _ _ _
mdata-canon nf-unit () _ _ _
mdata-canon nf-empty () _ _ _
mdata-canon nf-idt () _ _ _
mdata-canon nf-rfl () _ _ _
mdata-canon nf-prod () _ _ _
mdata-canon nf-nu () _ _ _
mdata-canon nf-f32ty () _ _ _
mdata-canon nf-wbool () _ _ _
mdata-canon {di = di} {ps = ps} {is = is} nf-f32 (⇒-f32 sh) c _ _ with F32-has sh
mdata-canon {di = di} {ps = ps} {is = is} nf-f32 (⇒-f32 sh) c _ _ | s-f32ty , h-f32ty =
  ⊥-elim (≈-Spine-shape dh-dty (Spine-appsFrom (dty di) (ps ++ is)) h-f32ty (≈-sym c))
mdata-canon {di = di} {ps = ps} {is = is} nf-f32 (⇒-f32 sh) c _ _ | s-wbool , h-wbool =
  ⊥-elim (≈-Spine-shape dh-dty (Spine-appsFrom (dty di) (ps ++ is)) h-wbool (≈-sym c))
mdata-canon nf-ivl () _ _ _
mdata-canon {di = di} {ps = ps} {is = is} nf-i0 (⇒-i0 _) c _ _ =
  ⊥-elim (≈-Spine-shape dh-dty (Spine-appsFrom (dty di) (ps ++ is)) h-ivl (≈-sym c))
mdata-canon {di = di} {ps = ps} {is = is} nf-i1 (⇒-i1 _) c _ _ =
  ⊥-elim (≈-Spine-shape dh-dty (Spine-appsFrom (dty di) (ps ++ is)) h-ivl (≈-sym c))
mdata-canon nf-pathP () _ _ _
mdata-canon nf-plam () _ _ _
mdata-canon nf-trunc () _ _ _
mdata-canon nf-tinc () _ _ _
mdata-canon nf-quot () _ _ _
mdata-canon nf-qcls () _ _ _

trec-canon : ∀ {σ A B h f e u} →
  Nf σ evid e → σ , ε ⊢[ evid ] e ⇐ trunc A ⊣ u →
  Prog {σ} (trec A B h f e)
trec-canon _ D@(⇐-ctor sp _ _ _ _ _ _ _ _) = ⊥-elim (ctor-no-⇐ sp h-trunc D)
trec-canon (nf-ne ne) D = ⊥-elim (ne-untyped-⇐ ne D)
trec-canon (nf-ctor sp) D = ⊥-elim (ctor-no-⇐ sp h-trunc D)
trec-canon (nf-dty sp) D = ⊥-elim (dty-no-⇐ sp D)
trec-canon nf-tinc _ = inj₂ (_ , ι-trec)
trec-canon nf-ze (⇐-conv ⇒-ze c) with ≈-shape h-nat h-trunc c
... | ()
trec-canon nf-su (⇐-conv (⇒-su _) c) with ≈-shape h-nat h-trunc c
... | ()
trec-canon nf-one (⇐-conv ⇒-one c) with ≈-shape h-unit h-trunc c
... | ()
trec-canon nf-lam (⇐-conv (⇒-lam _ _ _ _ _) c) with ≈-shape h-pi h-trunc c
... | ()
trec-canon nf-lam (⇐-lam _ c _ _ _ _ _) with ≈-shape h-trunc h-pi c
... | ()
trec-canon nf-rfl (⇐-refl c _ _) with ≈-shape h-trunc h-idt c
... | ()
trec-canon nf-rfl (⇐-conv () _)
trec-canon nf-typ (⇐-conv () _)
trec-canon nf-pi (⇐-conv () _)
trec-canon nf-nat (⇐-conv () _)
trec-canon nf-unit (⇐-conv () _)
trec-canon nf-empty (⇐-conv () _)
trec-canon nf-idt (⇐-conv () _)
trec-canon nf-prod (⇐-conv () _)
trec-canon nf-pair (⇐-conv (⇒-pair _ _ _ _ _) c) with ≈-shape h-prod h-trunc c
... | ()
trec-canon nf-pair (⇐-pair c _ _ _ _ _) with ≈-shape h-trunc h-prod c
... | ()
trec-canon nf-nu (⇐-conv () _)
trec-canon nf-unf (⇐-conv (⇒-unf _ _ _ _ _) c) with ≈-shape h-nu h-trunc c
... | ()
trec-canon nf-unf (⇐-unf _ _ c _ refl _ _ _) with ≈-shape h-trunc h-nu c
... | ()
trec-canon nf-unf (⇐-unfR _ _ cT st _ _ _ _) =
  ⊥-elim (rigid-spine h-trunc (λ ()) st cT)
trec-canon nf-unf (⇐-unfA _ c _ refl _ _ _) with ≈-shape h-trunc h-nu c
... | ()
trec-canon nf-unf (⇐-unfRA _ cT st _ _ _ _) =
  ⊥-elim (rigid-spine h-trunc (λ ()) st cT)
trec-canon nf-unf (⇐-unfS _ cT st _ _) =
  ⊥-elim (rigid-spine h-trunc (λ ()) st cT)
trec-canon nf-unf (⇐-unfC _ cT st _ _ _) =
  ⊥-elim (rigid-spine h-trunc (λ ()) st cT)
trec-canon nf-f32ty (⇐-conv () _)
trec-canon nf-wbool (⇐-conv () _)
trec-canon nf-f32 (⇐-conv (⇒-f32 sh) c) =
  ⊥-elim (F32-≠shape sh h-trunc (λ ()) (λ ()) c)
trec-canon nf-ivl (⇐-conv () _)
trec-canon nf-i0 (⇐-conv (⇒-i0 _) c) with ≈-shape h-ivl h-trunc c
... | ()
trec-canon nf-i1 (⇐-conv (⇒-i1 _) c) with ≈-shape h-ivl h-trunc c
... | ()
trec-canon nf-pathP (⇐-conv () _)
trec-canon nf-plam (⇐-conv () _)
trec-canon nf-plam (⇐-plam c _ _ _ _ _) with ≈-shape h-trunc h-pathP c
... | ()
trec-canon nf-trunc (⇐-conv () _)
trec-canon nf-quot (⇐-conv () _)
trec-canon nf-qcls (⇐-conv () _)
trec-canon nf-qcls (⇐-qcls c _ _) with ≈-shape h-trunc h-quot c
... | ()

qind-canon : ∀ {σ A R B h f resp e u} →
  Nf σ evid e → σ , ε ⊢[ evid ] e ⇐ quot A R ⊣ u →
  Prog {σ} (qind A R B h f resp e)
qind-canon _ D@(⇐-ctor sp _ _ _ _ _ _ _ _) = ⊥-elim (ctor-no-⇐ sp h-quot D)
qind-canon (nf-ne ne) D = ⊥-elim (ne-untyped-⇐ ne D)
qind-canon (nf-ctor sp) D = ⊥-elim (ctor-no-⇐ sp h-quot D)
qind-canon (nf-dty sp) D = ⊥-elim (dty-no-⇐ sp D)
qind-canon nf-qcls _ = inj₂ (_ , ι-qind)
qind-canon nf-ze (⇐-conv ⇒-ze c) with ≈-shape h-nat h-quot c
... | ()
qind-canon nf-su (⇐-conv (⇒-su _) c) with ≈-shape h-nat h-quot c
... | ()
qind-canon nf-one (⇐-conv ⇒-one c) with ≈-shape h-unit h-quot c
... | ()
qind-canon nf-lam (⇐-conv (⇒-lam _ _ _ _ _) c) with ≈-shape h-pi h-quot c
... | ()
qind-canon nf-lam (⇐-lam _ c _ _ _ _ _) with ≈-shape h-quot h-pi c
... | ()
qind-canon nf-rfl (⇐-refl c _ _) with ≈-shape h-quot h-idt c
... | ()
qind-canon nf-rfl (⇐-conv () _)
qind-canon nf-typ (⇐-conv () _)
qind-canon nf-pi (⇐-conv () _)
qind-canon nf-nat (⇐-conv () _)
qind-canon nf-unit (⇐-conv () _)
qind-canon nf-empty (⇐-conv () _)
qind-canon nf-idt (⇐-conv () _)
qind-canon nf-prod (⇐-conv () _)
qind-canon nf-pair (⇐-conv (⇒-pair _ _ _ _ _) c) with ≈-shape h-prod h-quot c
... | ()
qind-canon nf-pair (⇐-pair c _ _ _ _ _) with ≈-shape h-quot h-prod c
... | ()
qind-canon nf-nu (⇐-conv () _)
qind-canon nf-unf (⇐-conv (⇒-unf _ _ _ _ _) c) with ≈-shape h-nu h-quot c
... | ()
qind-canon nf-unf (⇐-unf _ _ c _ refl _ _ _) with ≈-shape h-quot h-nu c
... | ()
qind-canon nf-unf (⇐-unfR _ _ cT st _ _ _ _) =
  ⊥-elim (rigid-spine h-quot (λ ()) st cT)
qind-canon nf-unf (⇐-unfA _ c _ refl _ _ _) with ≈-shape h-quot h-nu c
... | ()
qind-canon nf-unf (⇐-unfRA _ cT st _ _ _ _) =
  ⊥-elim (rigid-spine h-quot (λ ()) st cT)
qind-canon nf-unf (⇐-unfS _ cT st _ _) =
  ⊥-elim (rigid-spine h-quot (λ ()) st cT)
qind-canon nf-unf (⇐-unfC _ cT st _ _ _) =
  ⊥-elim (rigid-spine h-quot (λ ()) st cT)
qind-canon nf-f32ty (⇐-conv () _)
qind-canon nf-wbool (⇐-conv () _)
qind-canon nf-f32 (⇐-conv (⇒-f32 sh) c) =
  ⊥-elim (F32-≠shape sh h-quot (λ ()) (λ ()) c)
qind-canon nf-ivl (⇐-conv () _)
qind-canon nf-i0 (⇐-conv (⇒-i0 _) c) with ≈-shape h-ivl h-quot c
... | ()
qind-canon nf-i1 (⇐-conv (⇒-i1 _) c) with ≈-shape h-ivl h-quot c
... | ()
qind-canon nf-pathP (⇐-conv () _)
qind-canon nf-plam (⇐-conv () _)
qind-canon nf-plam (⇐-plam c _ _ _ _ _) with ≈-shape h-quot h-pathP c
... | ()
qind-canon nf-trunc (⇐-conv () _)
qind-canon nf-tinc (⇐-conv () _)
qind-canon nf-tinc (⇐-tinc c _ _) with ≈-shape h-quot h-trunc c
... | ()
qind-canon nf-quot (⇐-conv () _)

-- A closed path lambda connecting 0 to suc b in Nat.
-- In an inconsistent or non-terminating signature (such as def 0 := def 0
-- at {0 ≡ 1 : (_ : I) → Nat}), such a path lambda exists, leaving closed
-- evidence of pdiscr b (plam t) stuck outside Nf. Conversely, any closed
-- evidence of Empty yields a NatClash⊨ via mEmp and boundary projection.
NatClash : Sig → Set
NatClash σ = ∃ λ b → ∃ λ t → ∃ λ u →
  σ , ε ⊢[ evid ] plam t ⇐ pathP nat ze (su b) ⊣ u

ClashFree : Sig → Set
ClashFree σ = NatClash σ → ⊥

NatClash⊨ : Sig → Set
NatClash⊨ σ = ∃ λ b → ∃ λ t →
  σ , ε ⊨[ evid ] plam t ∶ pathP nat ze (su b)

ClashFree⊨ : Sig → Set
ClashFree⊨ σ = NatClash⊨ σ → ⊥

NatClash→NatClash⊨ : ∀ {σ} → NatClash σ → NatClash⊨ σ
NatClash→NatClash⊨ (b , t , _ , D) = b , t , forget-⇐ D

Empty⊨→NatClash⊨ : ∀ {σ e} → σ , ε ⊨[ evid ] e ∶ empty → NatClash⊨ σ
Empty⊨→NatClash⊨ {σ = σ} {e = e} De =
  let P    = pathP nat ze (su ze)
      WP   = wf-el (conv (t-pathP (conv t-nat ≈-refl)
                           (conv t-ze ≈-refl)
                           (conv (t-su (conv t-ze ≈-refl)) ≈-refl)) ≈-refl)
      p₀   = mEmp e P
      Dp₀  = conv (t-mEmp De WP) ≈-refl
      Dp₀s = ⊨-mode ≤ᵐ-evsp Dp₀
      Dp₀w = ⊨-ren (Ren-wk ε reuse ivl) Dp₀
      Dv₀  = conv (t-var (v-evid (λ ()))) ≈-refl
      Dt   = conv (t-papp Dp₀w Dv₀) ≈-refl
      b0   = subst (λ fn → σ , ε ⊢ papp fn i0 ≈ᵇ⊨ ze)
               (sym (inst-wk p₀ i0)) (≈ᵇ⊨-p0 Dp₀s)
      b1   = subst (λ fn → σ , ε ⊢ papp fn i1 ≈ᵇ⊨ su ze)
               (sym (inst-wk p₀ i1)) (≈ᵇ⊨-p1 Dp₀s)
  in ze , papp (wk p₀) (var Fin.zero) , conv (t-plam Dt b0 b1) ≈-refl

Empty-evid-from-ClashFree⊨ : ∀ {σ} → ClashFree⊨ σ →
  ∀ {e u} → σ , ε ⊢[ evid ] e ⇐ empty ⊣ u → ⊥
Empty-evid-from-ClashFree⊨ cf D = cf (Empty⊨→NatClash⊨ (forget-⇐ D))

pdiscr-canon : ∀ {σ b p u} →
  Nf σ evid p → σ , ε ⊢[ evid ] p ⇐ pathP nat ze (su b) ⊣ u →
  Prog {σ} (pdiscr b p) ⊎ NatClash σ
pdiscr-canon _ D@(⇐-ctor sp _ _ _ _ _ _ _ _) = ⊥-elim (ctor-no-⇐ sp h-pathP D)
pdiscr-canon (nf-ne ne) D = ⊥-elim (ne-untyped-⇐ ne D)
pdiscr-canon (nf-ctor sp) D = ⊥-elim (ctor-no-⇐ sp h-pathP D)
pdiscr-canon (nf-dty sp) D = ⊥-elim (dty-no-⇐ sp D)
pdiscr-canon nf-plam D = inj₂ (_ , _ , _ , D)
pdiscr-canon nf-ze (⇐-conv ⇒-ze c) with ≈-shape h-nat h-pathP c
... | ()
pdiscr-canon nf-su (⇐-conv (⇒-su _) c) with ≈-shape h-nat h-pathP c
... | ()
pdiscr-canon nf-one (⇐-conv ⇒-one c) with ≈-shape h-unit h-pathP c
... | ()
pdiscr-canon nf-lam (⇐-conv (⇒-lam _ _ _ _ _) c) with ≈-shape h-pi h-pathP c
... | ()
pdiscr-canon nf-lam (⇐-lam _ c _ _ _ _ _) with ≈-shape h-pathP h-pi c
... | ()
pdiscr-canon nf-rfl (⇐-refl c _ _) with ≈-shape h-pathP h-idt c
... | ()
pdiscr-canon nf-rfl (⇐-conv () _)
pdiscr-canon nf-typ (⇐-conv () _)
pdiscr-canon nf-pi (⇐-conv () _)
pdiscr-canon nf-nat (⇐-conv () _)
pdiscr-canon nf-unit (⇐-conv () _)
pdiscr-canon nf-empty (⇐-conv () _)
pdiscr-canon nf-idt (⇐-conv () _)
pdiscr-canon nf-prod (⇐-conv () _)
pdiscr-canon nf-pair (⇐-conv (⇒-pair _ _ _ _ _) c) with ≈-shape h-prod h-pathP c
... | ()
pdiscr-canon nf-pair (⇐-pair c _ _ _ _ _) with ≈-shape h-pathP h-prod c
... | ()
pdiscr-canon nf-nu (⇐-conv () _)
pdiscr-canon nf-unf (⇐-conv (⇒-unf _ _ _ _ _) c) with ≈-shape h-nu h-pathP c
... | ()
pdiscr-canon nf-unf (⇐-unf _ _ c _ refl _ _ _) with ≈-shape h-pathP h-nu c
... | ()
pdiscr-canon nf-unf (⇐-unfR _ _ cT st _ _ _ _) =
  ⊥-elim (rigid-spine h-pathP (λ ()) st cT)
pdiscr-canon nf-unf (⇐-unfA _ c _ refl _ _ _) with ≈-shape h-pathP h-nu c
... | ()
pdiscr-canon nf-unf (⇐-unfRA _ cT st _ _ _ _) =
  ⊥-elim (rigid-spine h-pathP (λ ()) st cT)
pdiscr-canon nf-unf (⇐-unfS _ cT st _ _) =
  ⊥-elim (rigid-spine h-pathP (λ ()) st cT)
pdiscr-canon nf-unf (⇐-unfC _ cT st _ _ _) =
  ⊥-elim (rigid-spine h-pathP (λ ()) st cT)
pdiscr-canon nf-f32ty (⇐-conv () _)
pdiscr-canon nf-wbool (⇐-conv () _)
pdiscr-canon nf-f32 (⇐-conv (⇒-f32 sh) c) =
  ⊥-elim (F32-≠shape sh h-pathP (λ ()) (λ ()) c)
pdiscr-canon nf-ivl (⇐-conv () _)
pdiscr-canon nf-i0 (⇐-conv (⇒-i0 _) c) with ≈-shape h-ivl h-pathP c
... | ()
pdiscr-canon nf-i1 (⇐-conv (⇒-i1 _) c) with ≈-shape h-ivl h-pathP c
... | ()
pdiscr-canon nf-pathP (⇐-conv () _)
pdiscr-canon nf-trunc (⇐-conv () _)
pdiscr-canon nf-tinc (⇐-conv () _)
pdiscr-canon nf-tinc (⇐-tinc c _ _) with ≈-shape h-pathP h-trunc c
... | ()
pdiscr-canon nf-quot (⇐-conv () _)
pdiscr-canon nf-qcls (⇐-conv () _)
pdiscr-canon nf-qcls (⇐-qcls c _ _) with ≈-shape h-pathP h-quot c
... | ()

progress-raw⇒ : ∀ {σ e B u} → σ , ε ⊢[ evid ] e ⇒ B ⊣ u → Prog {σ} e ⊎ NatClash σ
progress-raw⇐ : ∀ {σ e A u} → σ , ε ⊢[ evid ] e ⇐ A ⊣ u → Prog {σ} e ⊎ NatClash σ

progress-raw⇐ (⇐-conv D _) = progress-raw⇒ D
progress-raw⇐ (⇐-ctor sp _ _ _ _ _ _ _ _) = inj₁ (inj₁ (nf-ctor sp))
progress-raw⇐ (⇐-lam _ _ _ _ _ _ _) = inj₁ (inj₁ nf-lam)
progress-raw⇐ (⇐-refl _ _ _) = inj₁ (inj₁ nf-rfl)
progress-raw⇐ (⇐-plam _ _ _ _ _ _) = inj₁ (inj₁ nf-plam)
progress-raw⇐ (⇐-tinc _ _ _) = inj₁ (inj₁ nf-tinc)
progress-raw⇐ (⇐-tsquash _ _ _ _ Dr _) with progress-raw⇐ Dr
... | inj₂ cl = inj₂ cl
... | inj₁ (inj₂ (_ , sr)) = inj₁ (inj₂ (_ , tsquash-r sr))
... | inj₁ (inj₁ nfr) with nf-ivl-end nfr Dr
...   | inj₁ refl = inj₁ (inj₂ (_ , ι-tsquash0))
...   | inj₂ refl = inj₁ (inj₂ (_ , ι-tsquash1))
progress-raw⇐ (⇐-qcls _ _ _) = inj₁ (inj₁ nf-qcls)
progress-raw⇐ (⇐-qeq _ _ _ _ _ Dr _) with progress-raw⇐ Dr
... | inj₂ cl = inj₂ cl
... | inj₁ (inj₂ (_ , sr)) = inj₁ (inj₂ (_ , qeq-r sr))
... | inj₁ (inj₁ nfr) with nf-ivl-end nfr Dr
...   | inj₁ refl = inj₁ (inj₂ (_ , ι-qeq0))
...   | inj₂ refl = inj₁ (inj₂ (_ , ι-qeq1))
progress-raw⇐ (⇐-qsquash _ _ _ _ Dr _) with progress-raw⇐ Dr
... | inj₂ cl = inj₂ cl
... | inj₁ (inj₂ (_ , sr)) = inj₁ (inj₂ (_ , qsquash-r sr))
... | inj₁ (inj₁ nfr) with nf-ivl-end nfr Dr
...   | inj₁ refl = inj₁ (inj₂ (_ , ι-qsquash0))
...   | inj₂ refl = inj₁ (inj₂ (_ , ι-qsquash1))
progress-raw⇐ (⇐-pair _ _ _ _ _ _) = inj₁ (inj₁ nf-pair)
progress-raw⇐ (⇐-letp De c _ _ _ _) with progress-raw⇒ De
... | inj₂ cl = inj₂ cl
... | inj₁ (inj₂ (_ , s)) = inj₁ (inj₂ (_ , letp-e s))
... | inj₁ (inj₁ nf) = inj₁ (nf-prod-prog nf De c)
progress-raw⇐ (⇐-unf _ _ _ _ _ _ _ _) = inj₁ (inj₁ nf-unf)
progress-raw⇐ (⇐-unfR _ _ _ _ _ _ _ _) = inj₁ (inj₁ nf-unf)
progress-raw⇐ (⇐-unfA _ _ _ _ _ _ _) = inj₁ (inj₁ nf-unf)
progress-raw⇐ (⇐-unfRA _ _ _ _ _ _ _) = inj₁ (inj₁ nf-unf)
progress-raw⇐ (⇐-unfS _ _ _ _ _) = inj₁ (inj₁ nf-unf)
progress-raw⇐ (⇐-unfC _ _ _ _ _ _) = inj₁ (inj₁ nf-unf)

progress-raw⇒ (⇒-var-evid {x = ()} _)
progress-raw⇒ ⇒-ze = inj₁ (inj₁ nf-ze)
progress-raw⇒ (⇒-su D) = inj₁ (inj₁ nf-su)
progress-raw⇒ ⇒-one = inj₁ (inj₁ nf-one)
progress-raw⇒ (⇒-lam _ _ _ _ _) = inj₁ (inj₁ nf-lam)
progress-raw⇒ (⇒-app-aff Df c _ _) with progress-raw⇒ Df
... | inj₂ cl = inj₂ cl
... | inj₁ (inj₂ (_ , s)) = inj₁ (inj₂ (_ , app-f s))
... | inj₁ (inj₁ nf) with nf-fun nf Df c
...   | is-lam = inj₁ (inj₂ (_ , β))
progress-raw⇒ (⇒-app-era Df c _) with progress-raw⇒ Df
... | inj₂ cl = inj₂ cl
... | inj₁ (inj₂ (_ , s)) = inj₁ (inj₂ (_ , app-f s))
... | inj₁ (inj₁ nf) with nf-fun nf Df c
...   | is-lam = inj₁ (inj₂ (_ , β))
progress-raw⇒ (⇒-app-reuse Df c _ _ _) with progress-raw⇒ Df
... | inj₂ cl = inj₂ cl
... | inj₁ (inj₂ (_ , s)) = inj₁ (inj₂ (_ , app-f s))
... | inj₁ (inj₁ nf) with nf-fun nf Df c
...   | is-lam = inj₁ (inj₂ (_ , β))
progress-raw⇒ (⇒-app-copy Df c _ _ _) with progress-raw⇒ Df
... | inj₂ cl = inj₂ cl
... | inj₁ (inj₂ (_ , s)) = inj₁ (inj₂ (_ , app-f s))
... | inj₁ (inj₁ nf) with nf-fun nf Df c
...   | is-lam = inj₁ (inj₂ (_ , β))
progress-raw⇒ (⇒-rwt Deq c _ _) with progress-raw⇒ Deq
... | inj₂ cl = inj₂ cl
... | inj₁ (inj₂ (_ , s)) = inj₁ (inj₂ (_ , rwt-e s))
... | inj₁ (inj₁ nf) = inj₁ (nf-eq-prog nf Deq c)
progress-raw⇒ (⇒-mNat De _ _ _ _ _) with progress-raw⇐ De
... | inj₂ cl = inj₂ cl
... | inj₁ (inj₁ nf) = inj₁ (nf-nat-prog nf De)
... | inj₁ (inj₂ (_ , s)) = inj₁ (inj₂ (_ , mNat-e s))
progress-raw⇒ (⇒-mEmp De _) with progress-raw⇐ De
... | inj₂ cl = inj₂ cl
... | inj₁ (inj₁ nf) = ⊥-elim (Empty-nf nf De)
... | inj₁ (inj₂ (_ , s)) = inj₁ (inj₂ (_ , mEmp-e s))
progress-raw⇒ (⇒-mUnit De _ _ _) with progress-raw⇐ De
... | inj₂ cl = inj₂ cl
... | inj₁ (inj₁ nf) = inj₁ (nf-unit-prog nf De)
... | inj₁ (inj₂ (_ , s)) = inj₁ (inj₂ (_ , mUnit-e s))
progress-raw⇒ (⇒-ctor _ _ _ _ _) = inj₁ (inj₁ (nf-ctor sp-[]))
progress-raw⇒ (⇒-mData De c lk _ _ _ _ Bs _) with progress-raw⇒ De
... | inj₂ cl = inj₂ cl
... | inj₁ (inj₁ nf) = inj₁ (mdata-canon nf De c lk Bs)
... | inj₁ (inj₂ (_ , s)) = inj₁ (inj₂ (_ , mData-e s))
progress-raw⇒ (⇒-def lk al) = inj₁ (inj₂ (_ , δ lk al))
progress-raw⇒ (⇒-ann _ _) = inj₁ (inj₂ (_ , ann-e))
progress-raw⇒ (⇒-pair _ _ _ _ _) = inj₁ (inj₁ nf-pair)
progress-raw⇒ (⇒-letp De c _ _ _ _ _) with progress-raw⇒ De
... | inj₂ cl = inj₂ cl
... | inj₁ (inj₂ (_ , s)) = inj₁ (inj₂ (_ , letp-e s))
... | inj₁ (inj₁ nf) = inj₁ (nf-prod-prog nf De c)
progress-raw⇒ (⇒-unf _ _ _ _ _) = inj₁ (inj₁ nf-unf)
progress-raw⇒ (⇒-ucons D c st) with progress-raw⇒ D
... | inj₂ cl = inj₂ cl
... | inj₁ (inj₂ (_ , s)) = inj₁ (inj₂ (_ , ucons-e s))
... | inj₁ (inj₁ nf) = inj₁ (ucons-canon nf D c st)
progress-raw⇒ (⇒-f32 _) = inj₁ (inj₁ nf-f32)
progress-raw⇒ (⇒-i0 _) = inj₁ (inj₁ nf-i0)
progress-raw⇒ (⇒-i1 _) = inj₁ (inj₁ nf-i1)
progress-raw⇒ (⇒-papp _ Dp c _ _) with progress-raw⇒ Dp
... | inj₂ cl = inj₂ cl
... | inj₁ (inj₂ (_ , s)) = inj₁ (inj₂ (_ , papp-p s))
... | inj₁ (inj₁ nf) = inj₁ (nf-path-prog nf Dp c)
progress-raw⇒ (⇒-coe _ kanA _ Dr Ds _ _ _ _ _) with progress-raw⇐ Dr
... | inj₂ cl = inj₂ cl
... | inj₁ (inj₂ (_ , sr)) = inj₁ (inj₂ (_ , coe-r sr))
... | inj₁ (inj₁ nfr) with nf-ivl-end nfr Dr
...   | inj₁ refl with progress-raw⇐ Ds
...     | inj₂ cl = inj₂ cl
...     | inj₁ (inj₂ (_ , ss)) = inj₁ (inj₂ (_ , coe-s0 ss))
...     | inj₁ (inj₁ nfs) with nf-ivl-end nfs Ds
...       | inj₁ refl = inj₁ (inj₂ (_ , ι-coe00))
...       | inj₂ refl = inj₁ (coe-opp-prog opp-01 (kan⊢→Kan kanA))
progress-raw⇒ (⇒-coe _ kanA _ Dr Ds _ _ _ _ _) | inj₁ (inj₁ nfr) | inj₂ refl with progress-raw⇐ Ds
...     | inj₂ cl = inj₂ cl
...     | inj₁ (inj₂ (_ , ss)) = inj₁ (inj₂ (_ , coe-s1 ss))
...     | inj₁ (inj₁ nfs) with nf-ivl-end nfs Ds
...       | inj₂ refl = inj₁ (inj₂ (_ , ι-coe11))
...       | inj₁ refl = inj₁ (coe-opp-prog opp-10 (kan⊢→Kan kanA))
progress-raw⇒ (⇒-hcom _ Dr Ds _ Dx _ _ _ _ _ _ _ _ _ _ _) with progress-raw⇐ Dr
... | inj₂ cl = inj₂ cl
... | inj₁ (inj₂ (_ , sr)) = inj₁ (inj₂ (_ , hcom-r sr))
... | inj₁ (inj₁ nfr) with nf-ivl-end nfr Dr
...   | inj₁ refl with progress-raw⇐ Ds
...     | inj₂ cl = inj₂ cl
...     | inj₁ (inj₂ (_ , ss)) = inj₁ (inj₂ (_ , hcom-s0 ss))
...     | inj₁ (inj₁ nfs) with nf-ivl-end nfs Ds
...       | inj₁ refl = inj₁ (inj₂ (_ , ι-hcom00))
...       | inj₂ refl with progress-raw⇐ Dx
...         | inj₂ cl = inj₂ cl
...         | inj₁ (inj₂ (_ , sx)) = inj₁ (inj₂ (_ , hcom-x opp-01 sx))
...         | inj₁ (inj₁ nfx) with nf-ivl-end nfx Dx
...           | inj₁ refl = inj₁ (inj₂ (_ , ι-hcom01-0))
...           | inj₂ refl = inj₁ (inj₂ (_ , ι-hcom01-1))
progress-raw⇒ (⇒-hcom _ Dr Ds _ Dx _ _ _ _ _ _ _ _ _ _ _) | inj₁ (inj₁ nfr) | inj₂ refl with progress-raw⇐ Ds
...     | inj₂ cl = inj₂ cl
...     | inj₁ (inj₂ (_ , ss)) = inj₁ (inj₂ (_ , hcom-s1 ss))
...     | inj₁ (inj₁ nfs) with nf-ivl-end nfs Ds
...       | inj₂ refl = inj₁ (inj₂ (_ , ι-hcom11))
...       | inj₁ refl with progress-raw⇐ Dx
...         | inj₂ cl = inj₂ cl
...         | inj₁ (inj₂ (_ , sx)) = inj₁ (inj₂ (_ , hcom-x opp-10 sx))
...         | inj₁ (inj₁ nfx) with nf-ivl-end nfx Dx
...           | inj₁ refl = inj₁ (inj₂ (_ , ι-hcom10-0))
...           | inj₂ refl = inj₁ (inj₂ (_ , ι-hcom10-1))
progress-raw⇒ (⇒-trec _ _ _ _ _ De _ _) with progress-raw⇐ De
... | inj₂ cl = inj₂ cl
... | inj₁ (inj₂ (_ , se)) = inj₁ (inj₂ (_ , trec-e se))
... | inj₁ (inj₁ nf) = inj₁ (trec-canon nf De)
progress-raw⇒ (⇒-qind _ _ _ _ _ _ _ De _ _) with progress-raw⇐ De
... | inj₂ cl = inj₂ cl
... | inj₁ (inj₂ (_ , se)) = inj₁ (inj₂ (_ , qind-e se))
... | inj₁ (inj₁ nf) = inj₁ (qind-canon nf De)
progress-raw⇒ (⇒-pdiscr _ _ Dp) with progress-raw⇐ Dp
... | inj₂ cl = inj₂ cl
... | inj₁ (inj₂ (_ , sp)) = inj₁ (inj₂ (_ , pdiscr-p sp))
... | inj₁ (inj₁ nf) = pdiscr-canon nf Dp

progress-⇒ : ∀ {σ e B u} → ClashFree σ → σ , ε ⊢[ evid ] e ⇒ B ⊣ u → Prog {σ} e
progress-⇒ cf D with progress-raw⇒ D
... | inj₁ pr = pr
... | inj₂ cl = ⊥-elim (cf cl)

progress-⇐ : ∀ {σ e A u} → ClashFree σ → σ , ε ⊢[ evid ] e ⇐ A ⊣ u → Prog {σ} e
progress-⇐ cf D with progress-raw⇐ D
... | inj₁ pr = pr
... | inj₂ cl = ⊥-elim (cf cl)

------------------------------------------------------------------------
-- The same canonical-forms argument for the declarative judgment ⊨,
-- which is what preservation is proved for.
------------------------------------------------------------------------

ne-untyped⊨ : ∀ {σ e A} → Ne σ evid e → σ , ε ⊨[ evid ] e ∶ A → ⊥
ne-untyped⁰ : ∀ {σ e A} → Ne σ evid e → σ , ε ⊨⁰[ evid ] e ∶ A → ⊥

ne-untyped⊨ ne (conv D _) = ne-untyped⁰ ne D

ne-untyped⁰ ne (t-ctor sp _) = ne-Spine ne sp
ne-untyped⁰ ne-var (t-var {x = ()} _)
ne-untyped⁰ (ne-def stuck) (t-def lk al) = stuck lk al
ne-untyped⁰ (ne-app ne) (t-app-aff Df _) = ne-untyped⊨ ne Df
ne-untyped⁰ (ne-app ne) (t-app-era Df _) = ne-untyped⊨ ne Df
ne-untyped⁰ (ne-app ne) (t-app-reuse Df _ _) = ne-untyped⊨ ne Df
ne-untyped⁰ (ne-mNat ne) (t-mNat De _ _ _) = ne-untyped⊨ ne De
ne-untyped⁰ (ne-mUnit ne) (t-mUnit De _ _) = ne-untyped⊨ ne De
ne-untyped⁰ (ne-mEmp ne) (t-mEmp De _) = ne-untyped⊨ ne De
ne-untyped⁰ (ne-rwt ne) (t-rwt Deq _ _) = ne-untyped⊨ ne Deq
ne-untyped⁰ (ne-mData ne) (t-mData De _ _ _ _ _ _) = ne-untyped⊨ ne De
ne-untyped⁰ (ne-letp ne) (t-letp De _) = ne-untyped⊨ ne De
ne-untyped⁰ (ne-ucons ne) (t-ucons Ds _ _) = ne-untyped⊨ ne Ds
ne-untyped⁰ (ne-papp ne) (t-papp Dp _) = ne-untyped⊨ ne Dp
ne-untyped⁰ (ne-coe-r ne) (t-coe _ Dr _ _ _) = ne-untyped⊨ ne Dr
ne-untyped⁰ (ne-coe-s0 ne) (t-coe _ _ Ds _ _) = ne-untyped⊨ ne Ds
ne-untyped⁰ (ne-coe-s1 ne) (t-coe _ _ Ds _ _) = ne-untyped⊨ ne Ds
ne-untyped⁰ (ne-hcom-r ne) (t-hcom Dr _ _ _ _ _ _ _ _) = ne-untyped⊨ ne Dr
ne-untyped⁰ (ne-hcom-s0 ne) (t-hcom _ Ds _ _ _ _ _ _ _) = ne-untyped⊨ ne Ds
ne-untyped⁰ (ne-hcom-s1 ne) (t-hcom _ Ds _ _ _ _ _ _ _) = ne-untyped⊨ ne Ds
ne-untyped⁰ (ne-hcom-x _ ne) (t-hcom _ _ _ Dx _ _ _ _ _) = ne-untyped⊨ ne Dx
ne-untyped⁰ (ne-tsquash ne) (t-tsquash _ _ Dr) = ne-untyped⊨ ne Dr
ne-untyped⁰ (ne-trec ne) (t-trec _ _ _ _ De) = ne-untyped⊨ ne De
ne-untyped⁰ (ne-qeq ne) (t-qeq _ _ _ Dr) = ne-untyped⊨ ne Dr
ne-untyped⁰ (ne-qsquash ne) (t-qsquash _ _ Dr) = ne-untyped⊨ ne Dr
ne-untyped⁰ (ne-qind ne) (t-qind _ _ _ _ _ _ De) = ne-untyped⊨ ne De
ne-untyped⁰ (ne-pdiscr ne) (t-pdiscr _ Dp) = ne-untyped⊨ ne Dp
ne-untyped⁰ (ne-foreign ()) (t-unf _ _)
ne-untyped⁰ (ne-foreign ()) (t-unfG _ _ _ _ _)
ne-untyped⁰ (ne-foreign ()) (t-unfR _ _ _ _ _)
ne-untyped⁰ (ne-foreign ()) t-ze
ne-untyped⁰ (ne-foreign ()) (t-su _)
ne-untyped⁰ (ne-foreign ()) t-one
ne-untyped⁰ (ne-foreign ()) (t-lam _ _ _ _ _)
ne-untyped⁰ (ne-foreign ()) (t-rfl _)
ne-untyped⁰ (ne-foreign ()) (t-ann _ _)
ne-untyped⁰ (ne-foreign ()) (t-pair _ _ _ _)
ne-untyped⁰ (ne-foreign ()) (t-f32 _)
ne-untyped⁰ (ne-foreign ()) t-i0
ne-untyped⁰ (ne-foreign ()) t-i1
ne-untyped⁰ (ne-foreign ()) (t-plam _ _ _)
ne-untyped⁰ (ne-foreign ()) (t-tinc _)
ne-untyped⁰ (ne-foreign ()) (t-qcls _)

-- t-ctor is the one rule whose subject is a variable: the term must
-- then be a constructor spine.
F32⊨-has : ∀ {σ n} {Γ : Ctx n} {m op ts R}
  → F32Shape⊨ σ Γ m op ts R → ∃ λ s → HasShape R s
F32⊨-has (fs-lit _) = s-f32ty , h-f32ty
F32⊨-has (fs-un _ _) = s-f32ty , h-f32ty
F32⊨-has (fs-bin _ _ _) = s-f32ty , h-f32ty
F32⊨-has (fs-cmp _ _ _) = s-wbool , h-wbool

F32⊨-≠shape : ∀ {σ n} {Γ : Ctx n} {m op ts R} {B : Tm n} {s}
  → F32Shape⊨ σ Γ m op ts R
  → HasShape B s
  → (s ≡ s-f32ty → ⊥)
  → (s ≡ s-wbool → ⊥)
  → σ ⊢[ spec ] R ≈ B
  → ⊥
F32⊨-≠shape sh hB df dw c with F32⊨-has sh
F32⊨-≠shape sh hB df dw c | s-f32ty , h-f32ty with ≈-shape h-f32ty hB c
... | refl = df refl
F32⊨-≠shape sh hB df dw c | s-wbool , h-wbool with ≈-shape h-wbool hB c
... | refl = dw refl

Empty-nf⊨ : ∀ {σ e} → Nf σ evid e → σ , ε ⊨[ evid ] e ∶ empty → ⊥
Empty-nf⊨ (nf-ne ne) D = ne-untyped⊨ ne D
Empty-nf⊨ (nf-ctor sp) (conv D c) with ctor-inv sp D
... | ca {i = i} {ps = ps} {idxs = idxs} _ _ _ _ _ _ =
  ≈-Spine-shape dh-dty (Spine-appsFrom (dty i) (ps ++ idxs)) h-empty c
Empty-nf⊨ (nf-dty sp) (conv D _) = dty-no⊨ sp D
Empty-nf⊨ nf-typ (conv (t-ctor () _) _)
Empty-nf⊨ nf-pi (conv (t-ctor () _) _)
Empty-nf⊨ nf-lam (conv (t-lam _ _ _ _ _) c) with ≈-shape h-pi h-empty c
... | ()
Empty-nf⊨ nf-lam (conv (t-ctor () _) _)
Empty-nf⊨ nf-nat (conv (t-ctor () _) _)
Empty-nf⊨ nf-ze (conv t-ze c) with ≈-shape h-nat h-empty c
... | ()
Empty-nf⊨ nf-ze (conv (t-ctor () _) _)
Empty-nf⊨ nf-su (conv (t-su _) c) with ≈-shape h-nat h-empty c
... | ()
Empty-nf⊨ nf-su (conv (t-ctor () _) _)
Empty-nf⊨ nf-unit (conv (t-ctor () _) _)
Empty-nf⊨ nf-one (conv t-one c) with ≈-shape h-unit h-empty c
... | ()
Empty-nf⊨ nf-one (conv (t-ctor () _) _)
Empty-nf⊨ nf-empty (conv (t-ctor () _) _)
Empty-nf⊨ nf-idt (conv (t-ctor () _) _)
Empty-nf⊨ nf-rfl (conv (t-rfl _) c) with ≈-shape h-idt h-empty c
... | ()
Empty-nf⊨ nf-rfl (conv (t-ctor () _) _)
Empty-nf⊨ nf-prod (conv (t-ctor () _) _)
Empty-nf⊨ nf-pair (conv (t-pair _ _ _ _) c) with ≈-shape h-prod h-empty c
... | ()
Empty-nf⊨ nf-pair (conv (t-ctor () _) _)
Empty-nf⊨ nf-nu (conv (t-ctor () _) _)
Empty-nf⊨ nf-unf (conv (t-unf _ _) c) with ≈-shape h-nu h-empty c
... | ()
Empty-nf⊨ nf-unf (conv (t-unfG _ _ _ refl _) c) with ≈-shape h-nu h-empty c
... | ()
Empty-nf⊨ nf-unf (conv (t-unfR _ _ st _ _) c) =
  ⊥-elim (rigid-spine h-empty (λ ()) st (≈-sym c))
Empty-nf⊨ nf-unf (conv (t-ctor () _) _)
Empty-nf⊨ nf-f32ty (conv (t-ctor () _) _)
Empty-nf⊨ nf-wbool (conv (t-ctor () _) _)
Empty-nf⊨ nf-f32 (conv (t-f32 sh) c) =
  ⊥-elim (F32⊨-≠shape sh h-empty (λ ()) (λ ()) c)
Empty-nf⊨ nf-f32 (conv (t-ctor () _) _)
Empty-nf⊨ nf-ivl (conv (t-ctor () _) _)
Empty-nf⊨ nf-i0 (conv t-i0 c) with ≈-shape h-ivl h-empty c
... | ()
Empty-nf⊨ nf-i0 (conv (t-ctor () _) _)
Empty-nf⊨ nf-i1 (conv t-i1 c) with ≈-shape h-ivl h-empty c
... | ()
Empty-nf⊨ nf-i1 (conv (t-ctor () _) _)
Empty-nf⊨ nf-pathP (conv (t-ctor () _) _)
Empty-nf⊨ nf-plam (conv (t-plam _ _ _) c) with ≈-shape h-pathP h-empty c
... | ()
Empty-nf⊨ nf-plam (conv (t-ctor () _) _)
Empty-nf⊨ nf-trunc (conv (t-ctor () _) _)
Empty-nf⊨ nf-tinc (conv (t-tinc _) c) with ≈-shape h-trunc h-empty c
... | ()
Empty-nf⊨ nf-tinc (conv (t-ctor () _) _)
Empty-nf⊨ nf-quot (conv (t-ctor () _) _)
Empty-nf⊨ nf-qcls (conv (t-qcls _) c) with ≈-shape h-quot h-empty c
... | ()
Empty-nf⊨ nf-qcls (conv (t-ctor () _) _)

------------------------------------------------------------------------
-- Preservation. A corollary of Muro.Typing.pres. The step keeps the
-- type for any signature whose definitions are typed (WfSig).
-- preservation is the empty signature, where WfSig holds vacuously.
------------------------------------------------------------------------

preservation-σ : ∀ {σ e e′} → WfSig σ →
  σ , ε ⊨[ evid ] e ∶ empty →
  σ ⊢[ evid ] e ⟶ e′ →
  σ , ε ⊨[ evid ] e′ ∶ empty
preservation-σ wf D s = pres wf D s

preservation : ∀ {e e′} →
  σ-empty , ε ⊨[ evid ] e ∶ empty →
  σ-empty ⊢[ evid ] e ⟶ e′ →
  σ-empty , ε ⊨[ evid ] e′ ∶ empty
preservation = preservation-σ WfSig-empty

------------------------------------------------------------------------
-- The remaining obligation, as a hypothesis. It is not an axiom.
-- Normalisingσ is normalisation of closed evidence at Empty over an
-- arbitrary signature. Normalising is that hypothesis for σ-empty.
------------------------------------------------------------------------

Normalisingσ : Sig → Set
Normalisingσ σ = ∀ {e u} →
  σ , ε ⊢[ evid ] e ⇐ empty ⊣ u →
  ∃ λ v → (σ ⊢[ evid ] e ⟶* v) × Nf σ evid v

Normalising : Set
Normalising = Normalisingσ σ-empty

Empty-evid-fromσ : ∀ {σ} → WfSig σ → Normalisingσ σ →
  ∀ {e u} → σ , ε ⊢[ evid ] e ⇐ empty ⊣ u → ⊥
Empty-evid-fromσ wf norm D with norm D
... | v , r , nf = Empty-nf⊨ nf (pres* wf (forget-⇐ D) r)

Empty-evid-from : Normalising →
  ∀ {e u} → σ-empty , ε ⊢[ evid ] e ⇐ empty ⊣ u → ⊥
Empty-evid-from = Empty-evid-fromσ WfSig-empty
