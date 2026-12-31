------------------------------------------------------------------------
-- The wall on the declarative judgment ⊨.
--
-- spec ↛ evid, evid ↛ run, spec ↛ run.
--
-- Three facts, each for every rule of ⊨⁰. A new rule is a new clause.
--
-- 1. no-spec-head-⊨. A derivation whose mode is not spec has no
--    spec-headed subject. specHead is the classification in Muro.Wall:
--    Type, Π, Nat, Unit, Empty, identity, data, product, ν, f32ty,
--    and nullary WBool, through application and annotation. This is
--    the same class as no-spec-head-⇒ / no-spec-head-⇐, stated for ⊨.
--
-- 2. def-allowed-⊨. A derivation of def i, at a successful lookup,
--    has allowedDef of that definition's mode. The three negative
--    cells are no-spec-def-in-evid-⊨, no-spec-def-in-run-⊨, and
--    no-evid-def-in-run-⊨.
--
-- 3. no-erased-var-⊨. An erased variable has no derivation whose mode
--    is not spec.
--
-- at-mode-⊨ is the same-mode reading. AtMode marks a spec head
-- reached through the immediate subterm positions that its
-- constructors list. Each listed position is typed at the mode of
-- the conclusion by every rule that types the enclosing term:
--   the body of a λ, the predecessor of suc, the function of an
--   application, the body of an annotation, either component of a
--   pair, the scrutinee and the body of letp, the body of a rewrite,
--   the scrutinee, the zero, and the step of mNat, the scrutinee of
--   mEmp, the scrutinee and the branch of mUnit, the scrutinee of
--   mData, the seed of an unfold, the scrutinee of uncons, and an
--   operand of an F32 operator.
-- A spec head at such a position has no derivation whose mode is not
-- spec. A constructor spine is never such a position (spine-not-at).
--
-- AtMode does not list every premise of ⊨⁰ that is typed at the mode
-- of the conclusion. Premises it has no constructor for include the
-- argument of an application under t-app-aff and t-app-reuse (at m;
-- t-app-era reads it in spec), the equation of a rewrite when m is
-- evid (rwtMode evid is evid), the function of an unfold under
-- t-unf (at m), the arm of a data match under b-∷ (at m; b-skip does
-- not type the arm), and an affine or reuse constructor field
-- (fieldMode q m is m; an erased field is spec). A spec head in one
-- of these premises is not an AtMode position.
--
-- Not claimed here. ⊨ types rfl in every mode, including run
-- (t-rfl). The refusal of refl in run is no-run-rfl on ⊢, and the
-- checker's noRunRefl clause. Mode weakening (⊨-mode) goes from run
-- up to evid and spec. It is the yes cells of allowedDef, not a
-- promotion. I64 and Tensor are outside ⊨⁰.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.Wall.Mode where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.List.Base using (List; _∷_)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans)

open import Muro.Base
open import Muro.Syntax
open import Muro.Env
open import Muro.Spine using (Spine; sp-snoc)
open import Muro.Typing
open import Muro.Wall using (specHead; spine-ctor; ok-inj)

true≢false : true ≡ false → ⊥
true≢false ()

------------------------------------------------------------------------
-- Spec heads.
------------------------------------------------------------------------

no-spec-head-⊨⁰ : ∀ {σ n} {Γ : Ctx n} {m e A} →
  (m ≡ spec → ⊥) → specHead e ≡ true →
  σ , Γ ⊨⁰[ m ] e ∶ A → ⊥
no-spec-head-⊨ : ∀ {σ n} {Γ : Ctx n} {m e A} →
  (m ≡ spec → ⊥) → specHead e ≡ true →
  σ , Γ ⊨[ m ] e ∶ A → ⊥

no-spec-head-⊨ ns h (conv D _) = no-spec-head-⊨⁰ ns h D

no-spec-head-⊨⁰ ns _ t-nat = ns refl
no-spec-head-⊨⁰ ns _ t-unit = ns refl
no-spec-head-⊨⁰ ns _ t-empty = ns refl
no-spec-head-⊨⁰ ns _ (t-pi _ _) = ns refl
no-spec-head-⊨⁰ ns _ (t-idt _ _ _) = ns refl
no-spec-head-⊨⁰ ns _ (t-dty _) = ns refl
no-spec-head-⊨⁰ ns _ (t-prod _ _) = ns refl
no-spec-head-⊨⁰ ns _ (t-nu _) = ns refl
no-spec-head-⊨⁰ ns _ t-f32ty = ns refl
no-spec-head-⊨⁰ ns _ t-wbool = ns refl
no-spec-head-⊨⁰ ns _ (t-pathP _ _ _) = ns refl
no-spec-head-⊨⁰ ns h (t-app-aff Df _) = no-spec-head-⊨ ns h Df
no-spec-head-⊨⁰ ns h (t-app-era Df _) = no-spec-head-⊨ ns h Df
no-spec-head-⊨⁰ ns h (t-app-reuse Df _ _) = no-spec-head-⊨ ns h Df
no-spec-head-⊨⁰ ns h (t-ann _ D) = no-spec-head-⊨ ns h D
no-spec-head-⊨⁰ _ h (t-ctor sp _) with () ← trans (sym h) (spine-ctor sp)
no-spec-head-⊨⁰ _ () (t-var _)
no-spec-head-⊨⁰ _ () t-ze
no-spec-head-⊨⁰ _ () (t-su _)
no-spec-head-⊨⁰ _ () t-one
no-spec-head-⊨⁰ _ () (t-lam _ _ _ _ _)
no-spec-head-⊨⁰ _ () (t-rfl _)
no-spec-head-⊨⁰ _ () (t-rwt _ _ _)
no-spec-head-⊨⁰ _ () (t-mNat _ _ _ _)
no-spec-head-⊨⁰ _ () (t-mEmp _ _)
no-spec-head-⊨⁰ _ () (t-mUnit _ _ _)
no-spec-head-⊨⁰ _ () (t-mData _ _ _ _ _ _ _)
no-spec-head-⊨⁰ _ () (t-def _ _)
no-spec-head-⊨⁰ _ () (t-pair _ _ _ _)
no-spec-head-⊨⁰ _ () (t-letp _ _)
no-spec-head-⊨⁰ _ () (t-unf _ _)
no-spec-head-⊨⁰ _ () (t-unfG _ _ _ _ _)
no-spec-head-⊨⁰ _ () (t-unfR _ _ _ _ _)
no-spec-head-⊨⁰ _ () (t-ucons _ _ _)
no-spec-head-⊨⁰ _ () (t-f32 _)
no-spec-head-⊨⁰ _ () t-i0
no-spec-head-⊨⁰ _ () t-i1
no-spec-head-⊨⁰ _ () (t-plam _ _ _)
no-spec-head-⊨⁰ _ () (t-papp _ _)
no-spec-head-⊨⁰ _ () (t-coe _ _ _ _ _)
no-spec-head-⊨⁰ _ () (t-hcom _ _ _ _ _ _ _ _ _)
no-spec-head-⊨⁰ ns _ (t-trunc _) = ns refl
no-spec-head-⊨⁰ _ () (t-tinc _)
no-spec-head-⊨⁰ _ () (t-tsquash _ _ _)
no-spec-head-⊨⁰ _ () (t-trec _ _ _ _ _)
no-spec-head-⊨⁰ ns _ (t-quot _ _) = ns refl
no-spec-head-⊨⁰ _ () (t-qcls _)
no-spec-head-⊨⁰ _ () (t-qeq _ _ _ _)
no-spec-head-⊨⁰ _ () (t-qsquash _ _ _)
no-spec-head-⊨⁰ _ () (t-qind _ _ _ _ _ _ _)
no-spec-head-⊨⁰ _ () (t-pdiscr _ _)

no-run-spec-⊨ : ∀ {σ n} {Γ : Ctx n} {e A} →
  specHead e ≡ true → σ , Γ ⊨[ run ] e ∶ A → ⊥
no-run-spec-⊨ = no-spec-head-⊨ (λ ())

no-evid-spec-⊨ : ∀ {σ n} {Γ : Ctx n} {e A} →
  specHead e ≡ true → σ , Γ ⊨[ evid ] e ∶ A → ⊥
no-evid-spec-⊨ = no-spec-head-⊨ (λ ())

------------------------------------------------------------------------
-- Definitions. The allowedDef table, read off a derivation.
------------------------------------------------------------------------

def-allowed-⊨⁰ : ∀ {σ n} {Γ : Ctx n} {m i A d} →
  lookupDef σ i ≡ ok d →
  σ , Γ ⊨⁰[ m ] def i ∶ A →
  allowedDef (Def.dmode d) m ≡ true
def-allowed-⊨⁰ lk (t-def lk′ al) with ok-inj (trans (sym lk) lk′)
... | refl = al

def-allowed-⊨ : ∀ {σ n} {Γ : Ctx n} {m i A d} →
  lookupDef σ i ≡ ok d →
  σ , Γ ⊨[ m ] def i ∶ A →
  allowedDef (Def.dmode d) m ≡ true
def-allowed-⊨ lk (conv D _) = def-allowed-⊨⁰ lk D

allowed-evid-run : allowedDef evid run ≡ true → ⊥
allowed-evid-run ()

no-spec-def-in-evid-⊨ : ∀ {σ n} {Γ : Ctx n} {i A d} →
  lookupDef σ i ≡ ok d →
  Def.dmode d ≡ spec →
  σ , Γ ⊨[ evid ] def i ∶ A → ⊥
no-spec-def-in-evid-⊨ lk refl D with def-allowed-⊨ lk D
... | ()

no-spec-def-in-run-⊨ : ∀ {σ n} {Γ : Ctx n} {i A d} →
  lookupDef σ i ≡ ok d →
  Def.dmode d ≡ spec →
  σ , Γ ⊨[ run ] def i ∶ A → ⊥
no-spec-def-in-run-⊨ lk refl D with def-allowed-⊨ lk D
... | ()

no-evid-def-in-run-⊨ : ∀ {σ n} {Γ : Ctx n} {i A d} →
  lookupDef σ i ≡ ok d →
  Def.dmode d ≡ evid →
  σ , Γ ⊨[ run ] def i ∶ A → ⊥
no-evid-def-in-run-⊨ lk refl D = allowed-evid-run (def-allowed-⊨ lk D)

------------------------------------------------------------------------
-- Erased variables.
------------------------------------------------------------------------

no-erased-var : ∀ {m q} → q ≡ erased → (m ≡ spec → ⊥) → VarOk m q → ⊥
no-erased-var refl ns v-spec = ns refl
no-erased-var refl _ (v-run h) = h refl
no-erased-var refl _ (v-evid h) = h refl

no-erased-var-⊨⁰ : ∀ {σ n} {Γ : Ctx n} {m x A} →
  qtyOf Γ x ≡ erased → (m ≡ spec → ⊥) →
  σ , Γ ⊨⁰[ m ] var x ∶ A → ⊥
no-erased-var-⊨⁰ q ns (t-var v) = no-erased-var q ns v

no-erased-var-⊨ : ∀ {σ n} {Γ : Ctx n} {m x A} →
  qtyOf Γ x ≡ erased → (m ≡ spec → ⊥) →
  σ , Γ ⊨[ m ] var x ∶ A → ⊥
no-erased-var-⊨ q ns (conv D _) = no-erased-var-⊨⁰ q ns D

------------------------------------------------------------------------
-- A spec head in a same-mode position.
------------------------------------------------------------------------

data AtMode {n} : Tm n → Set
data AtList {n} : List (Tm n) → Set

data AtMode where
  at-here  : ∀ {e} → specHead e ≡ true → AtMode e
  at-lam   : ∀ {q A t} → AtMode t → AtMode (lam q A t)
  at-su    : ∀ {t} → AtMode t → AtMode (su t)
  at-app   : ∀ {f a} → AtMode f → AtMode (app f a)
  at-ann   : ∀ {e A} → AtMode e → AtMode (ann e A)
  at-fst   : ∀ {a b} → AtMode a → AtMode (pair a b)
  at-snd   : ∀ {a b} → AtMode b → AtMode (pair a b)
  at-letp  : ∀ {e t} → AtMode e → AtMode (letp e t)
  at-letpB : ∀ {e t} → AtMode t → AtMode (letp e t)
  at-rwt   : ∀ {eq P t} → AtMode t → AtMode (rwt eq P t)
  at-mNat  : ∀ {e P z s} → AtMode e → AtMode (mNat e P z s)
  at-mNatZ : ∀ {e P z s} → AtMode z → AtMode (mNat e P z s)
  at-mNatS : ∀ {e P z s} → AtMode s → AtMode (mNat e P z s)
  at-mEmp  : ∀ {e P} → AtMode e → AtMode (mEmp e P)
  at-mUnit : ∀ {e P u} → AtMode e → AtMode (mUnit e P u)
  at-mUnitB : ∀ {e P u} → AtMode u → AtMode (mUnit e P u)
  at-mData : ∀ {e P ars bs} → AtMode e → AtMode (mData e P ars bs)
  at-unf   : ∀ {s f} → AtMode s → AtMode (unf s f)
  at-ucons : ∀ {s} → AtMode s → AtMode (ucons s)
  at-f32   : ∀ {op ts} → AtList ts → AtMode (f32 op ts)
  at-plam  : ∀ {t} → AtMode t → AtMode (plam t)
  at-papp  : ∀ {p r} → AtMode p → AtMode (papp p r)
  at-pappR : ∀ {p r} → AtMode r → AtMode (papp p r)
  at-coeR  : ∀ {r s A e} → AtMode r → AtMode (coe r s A e)
  at-coeS  : ∀ {r s A e} → AtMode s → AtMode (coe r s A e)
  at-coeE  : ∀ {r s A e} → AtMode e → AtMode (coe r s A e)
  at-hcomR : ∀ {r s A x u0 u1 c} → AtMode r → AtMode (hcom r s A x u0 u1 c)
  at-hcomS : ∀ {r s A x u0 u1 c} → AtMode s → AtMode (hcom r s A x u0 u1 c)
  at-hcomX : ∀ {r s A x u0 u1 c} → AtMode x → AtMode (hcom r s A x u0 u1 c)
  at-hcom0 : ∀ {r s A x u0 u1 c} → AtMode u0 → AtMode (hcom r s A x u0 u1 c)
  at-hcom1 : ∀ {r s A x u0 u1 c} → AtMode u1 → AtMode (hcom r s A x u0 u1 c)
  at-hcomC : ∀ {r s A x u0 u1 c} → AtMode c → AtMode (hcom r s A x u0 u1 c)
  at-tinc  : ∀ {a} → AtMode a → AtMode (tinc a)
  at-tsqX  : ∀ {x y r} → AtMode x → AtMode (tsquash x y r)
  at-tsqY  : ∀ {x y r} → AtMode y → AtMode (tsquash x y r)
  at-tsqR  : ∀ {x y r} → AtMode r → AtMode (tsquash x y r)
  at-trecH : ∀ {A B h f e} → AtMode h → AtMode (trec A B h f e)
  at-trecF : ∀ {A B h f e} → AtMode f → AtMode (trec A B h f e)
  at-trecE : ∀ {A B h f e} → AtMode e → AtMode (trec A B h f e)
  at-qcls  : ∀ {a} → AtMode a → AtMode (qcls a)
  at-qeqA  : ∀ {a b rel r} → AtMode a → AtMode (qeq a b rel r)
  at-qeqB  : ∀ {a b rel r} → AtMode b → AtMode (qeq a b rel r)
  at-qeqL  : ∀ {a b rel r} → AtMode rel → AtMode (qeq a b rel r)
  at-qeqR  : ∀ {a b rel r} → AtMode r → AtMode (qeq a b rel r)
  at-qsqP  : ∀ {p q r} → AtMode p → AtMode (qsquash p q r)
  at-qsqQ  : ∀ {p q r} → AtMode q → AtMode (qsquash p q r)
  at-qsqR  : ∀ {p q r} → AtMode r → AtMode (qsquash p q r)
  at-qindH : ∀ {A R B h f resp e} → AtMode h → AtMode (qind A R B h f resp e)
  at-qindF : ∀ {A R B h f resp e} → AtMode f → AtMode (qind A R B h f resp e)
  at-qindP : ∀ {A R B h f resp e} → AtMode resp → AtMode (qind A R B h f resp e)
  at-qindE : ∀ {A R B h f resp e} → AtMode e → AtMode (qind A R B h f resp e)
  at-pdiscrP : ∀ {b p} → AtMode p → AtMode (pdiscr b p)

data AtList where
  at-hit  : ∀ {t ts} → AtMode t → AtList (t ∷ ts)
  at-tail : ∀ {t ts} → AtList ts → AtList (t ∷ ts)

-- A constructor spine is built from ctor and app only. specHead of it
-- is false, and every other AtMode constructor has a different former.
spine-not-at : ∀ {n i j as e} → AtMode {n} e → Spine (ctor i j) as e → ⊥
spine-not-at (at-here h) sp = true≢false (trans (sym h) (spine-ctor sp))
spine-not-at (at-app a) (sp-snoc sp) = spine-not-at a sp
spine-not-at (at-lam _) ()
spine-not-at (at-su _) ()
spine-not-at (at-ann _) ()
spine-not-at (at-fst _) ()
spine-not-at (at-snd _) ()
spine-not-at (at-letp _) ()
spine-not-at (at-letpB _) ()
spine-not-at (at-rwt _) ()
spine-not-at (at-mNat _) ()
spine-not-at (at-mNatZ _) ()
spine-not-at (at-mNatS _) ()
spine-not-at (at-mEmp _) ()
spine-not-at (at-mUnit _) ()
spine-not-at (at-mUnitB _) ()
spine-not-at (at-mData _) ()
spine-not-at (at-unf _) ()
spine-not-at (at-ucons _) ()
spine-not-at (at-f32 _) ()
spine-not-at (at-plam _) ()
spine-not-at (at-papp _) ()
spine-not-at (at-pappR _) ()
spine-not-at (at-coeR _) ()
spine-not-at (at-coeS _) ()
spine-not-at (at-coeE _) ()
spine-not-at (at-hcomR _) ()
spine-not-at (at-hcomS _) ()
spine-not-at (at-hcomX _) ()
spine-not-at (at-hcom0 _) ()
spine-not-at (at-hcom1 _) ()
spine-not-at (at-hcomC _) ()
spine-not-at (at-tinc _) ()
spine-not-at (at-tsqX _) ()
spine-not-at (at-tsqY _) ()
spine-not-at (at-tsqR _) ()
spine-not-at (at-trecH _) ()
spine-not-at (at-trecF _) ()
spine-not-at (at-trecE _) ()
spine-not-at (at-qcls _) ()
spine-not-at (at-qeqA _) ()
spine-not-at (at-qeqB _) ()
spine-not-at (at-qeqL _) ()
spine-not-at (at-qeqR _) ()
spine-not-at (at-qsqP _) ()
spine-not-at (at-qsqQ _) ()
spine-not-at (at-qsqR _) ()
spine-not-at (at-qindH _) ()
spine-not-at (at-qindF _) ()
spine-not-at (at-qindP _) ()
spine-not-at (at-qindE _) ()
spine-not-at (at-pdiscrP _) ()

at-mode-⊨ : ∀ {σ n} {Γ : Ctx n} {m e A} →
  AtMode e → (m ≡ spec → ⊥) → σ , Γ ⊨[ m ] e ∶ A → ⊥
at-mode-⊨⁰ : ∀ {σ n} {Γ : Ctx n} {m e A} →
  AtMode e → (m ≡ spec → ⊥) → σ , Γ ⊨⁰[ m ] e ∶ A → ⊥
f32-at : ∀ {σ n} {Γ : Ctx n} {m op ts R} →
  AtList ts → (m ≡ spec → ⊥) → F32Shape⊨ σ Γ m op ts R → ⊥

at-mode-⊨ a ns (conv D _) = at-mode-⊨⁰ a ns D

at-mode-⊨⁰ (at-here h) ns D = no-spec-head-⊨⁰ ns h D
at-mode-⊨⁰ (at-lam a) ns (t-lam _ _ _ _ D) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-su a) ns (t-su D) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-app a) ns (t-app-aff Df _) = at-mode-⊨ a ns Df
at-mode-⊨⁰ (at-app a) ns (t-app-era Df _) = at-mode-⊨ a ns Df
at-mode-⊨⁰ (at-app a) ns (t-app-reuse Df _ _) = at-mode-⊨ a ns Df
at-mode-⊨⁰ (at-app a) ns (t-ctor sp _) = spine-not-at (at-app a) sp
at-mode-⊨⁰ (at-ann a) ns (t-ann _ D) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-fst a) ns (t-pair _ _ D _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-snd a) ns (t-pair _ _ _ D) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-letp a) ns (t-letp D _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-letpB a) ns (t-letp _ D) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-rwt a) ns (t-rwt _ _ D) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-mNat a) ns (t-mNat D _ _ _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-mNatZ a) ns (t-mNat _ _ D _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-mNatS a) ns (t-mNat _ _ _ D) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-mEmp a) ns (t-mEmp D _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-mUnit a) ns (t-mUnit D _ _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-mUnitB a) ns (t-mUnit _ _ D) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-mData a) ns (t-mData D _ _ _ _ _ _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-unf a) ns (t-unf D _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-unf a) ns (t-unfG D _ _ _ _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-unf a) ns (t-unfR D _ _ _ _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-ucons a) ns (t-ucons D _ _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-f32 as) ns (t-f32 sh) = f32-at as ns sh
at-mode-⊨⁰ (at-plam a) ns (t-plam D _ _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-papp a) ns (t-papp D _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-pappR a) ns (t-papp _ D) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-coeR a) ns (t-coe _ D _ _ _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-coeS a) ns (t-coe _ _ D _ _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-coeE a) ns (t-coe _ _ _ _ D) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-hcomR a) ns (t-hcom D _ _ _ _ _ _ _ _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-hcomS a) ns (t-hcom _ D _ _ _ _ _ _ _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-hcomX a) ns (t-hcom _ _ _ D _ _ _ _ _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-hcom0 a) ns (t-hcom _ _ _ _ D _ _ _ _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-hcom1 a) ns (t-hcom _ _ _ _ _ D _ _ _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-hcomC a) ns (t-hcom _ _ _ _ _ _ D _ _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-tinc a) ns (t-tinc D) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-tsqX a) ns (t-tsquash D _ _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-tsqY a) ns (t-tsquash _ D _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-tsqR a) ns (t-tsquash _ _ D) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-trecH a) ns (t-trec _ _ D _ _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-trecF a) ns (t-trec _ _ _ D _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-trecE a) ns (t-trec _ _ _ _ D) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-qcls a) ns (t-qcls D) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-qeqA a) ns (t-qeq D _ _ _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-qeqB a) ns (t-qeq _ D _ _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-qeqL a) ns (t-qeq _ _ D _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-qeqR a) ns (t-qeq _ _ _ D) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-qsqP a) ns (t-qsquash D _ _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-qsqQ a) ns (t-qsquash _ D _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-qsqR a) ns (t-qsquash _ _ D) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-qindH a) ns (t-qind _ _ _ D _ _ _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-qindF a) ns (t-qind _ _ _ _ D _ _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-qindP a) ns (t-qind _ _ _ _ _ D _) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-qindE a) ns (t-qind _ _ _ _ _ _ D) = at-mode-⊨ a ns D
at-mode-⊨⁰ (at-pdiscrP a) ns (t-pdiscr _ D) = at-mode-⊨ a ns D

f32-at () ns (fs-lit _)
f32-at (at-hit a) ns (fs-un _ D) = at-mode-⊨ a ns D
f32-at (at-tail ()) ns (fs-un _ _)
f32-at (at-hit a) ns (fs-bin _ D _) = at-mode-⊨ a ns D
f32-at (at-tail (at-hit a)) ns (fs-bin _ _ D) = at-mode-⊨ a ns D
f32-at (at-tail (at-tail ())) ns (fs-bin _ _ _)
f32-at (at-hit a) ns (fs-cmp _ D _) = at-mode-⊨ a ns D
f32-at (at-tail (at-hit a)) ns (fs-cmp _ _ D) = at-mode-⊨ a ns D
f32-at (at-tail (at-tail ())) ns (fs-cmp _ _ _)
