------------------------------------------------------------------------
-- Mode wall: spec ↛ evid ↛ run. Lemmas on inductive ⊢. No axioms.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.Wall where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.List.Base using (List; [])
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans)

open import Muro.Base
open import Muro.Syntax
open import Muro.Env
open import Muro.Judgement
open import Muro.Spine using (Spine; sp-[]; sp-snoc)

------------------------------------------------------------------------
-- combine at spec forgets uses. It does not produce run uses.
------------------------------------------------------------------------

combine-spec : ∀ {n} (u v : UseVec n) → combine spec u v ≡ ok u0s
combine-spec _ _ = refl

------------------------------------------------------------------------
-- allowedDef: spec and evid never enter run.
------------------------------------------------------------------------

allowedDef-spec-run : allowedDef spec run ≡ false
allowedDef-spec-run = refl

allowedDef-evid-run : allowedDef evid run ≡ false
allowedDef-evid-run = refl

allowedDef-spec-evid : allowedDef spec evid ≡ false
allowedDef-spec-evid = refl

------------------------------------------------------------------------
-- There is no rule
--   promote : ⊢[ spec ] e ⇒ A ⊣ u → ⊢[ evid ] e ⇒ A ⊣ u
--
-- The wall as one theorem. specHead classifies every term former, by a
-- total case analysis with no catch-all.
--
-- specHead is true, and a spec rule forces the mode, for the core type
-- formers (Type, Π, Nat, Unit, Empty, identity, data types, ×, ν),
-- for f32ty (⇒-f32ty), and for nullary WBool (word wbool [], ⇒-wboolty).
-- specHead is true and there is no ⊢ rule for i64 and for tensor.
-- Those two stay outside the fragment.
-- specHead is false for introductions, eliminators, variables,
-- definitions, F32 operators (f32), and every word other than nullary
-- WBool. Application and annotation are transparent, so an applied
-- type former such as `List Nat` is covered too.
--
-- no-spec-head-⇒ takes a proof that the mode is not spec and a proof
-- that specHead of the subject is true, and returns an empty type.
-- A clause `ns refl` is a rule in spec mode: a non-spec mode is
-- impossible. A clause `_ ()` is a rule whose subject is not a spec
-- head: the head proof is absurd.
--
-- Adding a constructor to Tm forces a specHead clause. Adding a rule
-- to ⇒ or ⇐ forces a clause in no-spec-head-⇒ / no-spec-head-⇐.
------------------------------------------------------------------------

specHead : ∀ {n} → Tm n → Bool
specHead (var _)        = false
specHead typ            = true
specHead (pi _ _ _)     = true
specHead (lam _ _ _)    = false
specHead (app f _)      = specHead f
specHead nat            = true
specHead ze             = false
specHead (su _)         = false
specHead unit           = true
specHead one            = false
specHead empty          = true
specHead (dty _)        = true
specHead (ctor _ _)     = false
specHead (mData _ _ _ _) = false
specHead (mNat _ _ _ _) = false
specHead (mEmp _ _)     = false
specHead (mUnit _ _ _)  = false
specHead (idt _ _ _)    = true
specHead rfl            = false
specHead (rwt _ _ _)    = false
specHead (def _)        = false
specHead (ann e _)      = specHead e
specHead (prod _ _)     = true
specHead (pair _ _)     = false
specHead (letp _ _)     = false
specHead (nu _)         = true
specHead (unf _ _)      = false
specHead (ucons _)      = false
specHead i64            = true
specHead f32ty          = true
specHead (tensor _ _)   = true
specHead (addi _ _)     = false
specHead (muli _ _)     = false
specHead (addt _ _)     = false
specHead (toi64 _)      = false
specHead (packi _ _)    = false
specHead (word wbool []) = true
specHead (word _ _)     = false
specHead (f32 _ _)     = false
specHead ivl            = true
specHead i0             = false
specHead i1             = false
specHead (pathP _ _ _)  = true
specHead (plam _)       = false
specHead (papp _ _)     = false
specHead (coe _ _ _ _)  = false
specHead (hcom _ _ _ _ _ _ _) = false
specHead (trunc _)      = true
specHead (tinc _)       = false
specHead (tsquash _ _ _) = false
specHead (trec _ _ _ _ _) = false
specHead (quot _ _)     = true
specHead (qcls _)       = false
specHead (qeq _ _ _ _)  = false
specHead (qsquash _ _ _) = false
specHead (qind _ _ _ _ _ _ _) = false
specHead (pdiscr _ _)   = false

-- A constructor spine is never spec-only.
spine-ctor : ∀ {n} {di ci : ℕ} {as : List (Tm n)} {e : Tm n} →
  Spine (ctor di ci) as e → specHead e ≡ false
spine-ctor sp-[]       = refl
spine-ctor (sp-snoc s) = spine-ctor s

no-spec-head-⇒ : ∀ {σ n} {Γ : Ctx n} {m e A u} →
  (m ≡ spec → ⊥) → specHead e ≡ true →
  σ , Γ ⊢[ m ] e ⇒ A ⊣ u → ⊥
no-spec-head-⇐ : ∀ {σ n} {Γ : Ctx n} {m e A u} →
  (m ≡ spec → ⊥) → specHead e ≡ true →
  σ , Γ ⊢[ m ] e ⇐ A ⊣ u → ⊥

-- Every rule whose subject is a spec-only former is indexed by spec.
no-spec-head-⇒ ns _ ⇒-var-spec = ns refl
no-spec-head-⇒ ns _ ⇒-nat = ns refl
no-spec-head-⇒ ns _ (⇒-trunc _) = ns refl
no-spec-head-⇒ ns _ (⇒-quot _ _) = ns refl
no-spec-head-⇒ ns _ ⇒-unit = ns refl
no-spec-head-⇒ ns _ ⇒-empty = ns refl
no-spec-head-⇒ ns _ (⇒-pi _ _) = ns refl
no-spec-head-⇒ ns _ (⇒-idt _ _ _) = ns refl
no-spec-head-⇒ ns _ (⇒-dty _) = ns refl
no-spec-head-⇒ _ () (⇒-ctor _ _ _ _ _)
no-spec-head-⇒ ns _ (⇒-prod _ _) = ns refl
no-spec-head-⇒ ns _ (⇒-nu _ _ _ _) = ns refl
no-spec-head-⇒ ns _ ⇒-f32ty = ns refl
no-spec-head-⇒ ns _ ⇒-wboolty = ns refl
no-spec-head-⇒ ns _ (⇒-pathP _ _ _) = ns refl
-- Application and annotation pass the head through.
no-spec-head-⇒ ns h (⇒-app-aff D _ _ _) = no-spec-head-⇒ ns h D
no-spec-head-⇒ ns h (⇒-app-era D _ _) = no-spec-head-⇒ ns h D
no-spec-head-⇒ ns h (⇒-app-reuse D _ _ _ _) = no-spec-head-⇒ ns h D
no-spec-head-⇒ ns h (⇒-app-copy D _ _ _ _) = no-spec-head-⇒ ns h D
no-spec-head-⇒ ns h (⇒-ann _ D) = no-spec-head-⇐ ns h D
-- Every other rule has a subject that is not spec-only.
no-spec-head-⇒ _ () (⇒-var-run _)
no-spec-head-⇒ _ () (⇒-var-evid _)
no-spec-head-⇒ _ () ⇒-ze
no-spec-head-⇒ _ () (⇒-su _)
no-spec-head-⇒ _ () ⇒-one
no-spec-head-⇒ _ () (⇒-lam _ _ _ _ _)
no-spec-head-⇒ _ () (⇒-rwt _ _ _ _)
no-spec-head-⇒ _ () (⇒-mNat _ _ _ _ _ _)
no-spec-head-⇒ _ () (⇒-mEmp _ _)
no-spec-head-⇒ _ () (⇒-mUnit _ _ _ _)
no-spec-head-⇒ _ () (⇒-mData _ _ _ _ _ _ _ _ _)
no-spec-head-⇒ _ () (⇒-def _ _)
no-spec-head-⇒ _ () (⇒-pair _ _ _ _ _)
no-spec-head-⇒ _ () (⇒-letp _ _ _ _ _ _ _)
no-spec-head-⇒ _ () (⇒-unf _ _ _ _ _)
no-spec-head-⇒ _ () (⇒-ucons _ _ _)
no-spec-head-⇒ _ () (⇒-f32 _)
no-spec-head-⇒ _ () (⇒-i0 _)
no-spec-head-⇒ _ () (⇒-i1 _)
no-spec-head-⇒ _ () (⇒-papp _ _ _ _ _)
no-spec-head-⇒ _ () (⇒-coe _ _ _ _ _ _ _ _ _ _)
no-spec-head-⇒ _ () (⇒-hcom _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
no-spec-head-⇒ _ () (⇒-trec _ _ _ _ _ _ _ _)
no-spec-head-⇒ _ () (⇒-qind _ _ _ _ _ _ _ _ _ _)
no-spec-head-⇒ _ () (⇒-pdiscr _ _ _)

no-spec-head-⇐ ns h (⇐-conv D _) = no-spec-head-⇒ ns h D
no-spec-head-⇐ _ h (⇐-ctor sp _ _ _ _ _ _ _ _) with () ← trans (sym h) (spine-ctor sp)
no-spec-head-⇐ _ () (⇐-lam _ _ _ _ _ _ _)
no-spec-head-⇐ _ () (⇐-refl _ _ _)
no-spec-head-⇐ _ () (⇐-plam _ _ _ _ _ _)
no-spec-head-⇐ _ () (⇐-tinc _ _ _)
no-spec-head-⇐ _ () (⇐-tsquash _ _ _ _ _ _)
no-spec-head-⇐ _ () (⇐-qcls _ _ _)
no-spec-head-⇐ _ () (⇐-qeq _ _ _ _ _ _ _)
no-spec-head-⇐ _ () (⇐-qsquash _ _ _ _ _ _)
no-spec-head-⇐ _ () (⇐-pair _ _ _ _ _ _)
no-spec-head-⇐ _ () (⇐-letp _ _ _ _ _ _)
no-spec-head-⇐ _ () (⇐-unf _ _ _ _ _ _ _ _)
no-spec-head-⇐ _ () (⇐-unfR _ _ _ _ _ _ _ _)
no-spec-head-⇐ _ () (⇐-unfA _ _ _ _ _ _ _)
no-spec-head-⇐ _ () (⇐-unfRA _ _ _ _ _ _ _)
no-spec-head-⇐ _ () (⇐-unfS _ _ _ _ _)
no-spec-head-⇐ _ () (⇐-unfC _ _ _ _ _ _)

-- The two modes the wall keeps out.
no-run-spec-⇒ : ∀ {σ n} {Γ : Ctx n} {e A u} →
  specHead e ≡ true → σ , Γ ⊢[ run ] e ⇒ A ⊣ u → ⊥
no-run-spec-⇒ = no-spec-head-⇒ (λ ())

no-run-spec-⇐ : ∀ {σ n} {Γ : Ctx n} {e A u} →
  specHead e ≡ true → σ , Γ ⊢[ run ] e ⇐ A ⊣ u → ⊥
no-run-spec-⇐ = no-spec-head-⇐ (λ ())

no-evid-spec-⇒ : ∀ {σ n} {Γ : Ctx n} {e A u} →
  specHead e ≡ true → σ , Γ ⊢[ evid ] e ⇒ A ⊣ u → ⊥
no-evid-spec-⇒ = no-spec-head-⇒ (λ ())

no-evid-spec-⇐ : ∀ {σ n} {Γ : Ctx n} {e A u} →
  specHead e ≡ true → σ , Γ ⊢[ evid ] e ⇐ A ⊣ u → ⊥
no-evid-spec-⇐ = no-spec-head-⇐ (λ ())

------------------------------------------------------------------------
-- Instances, one per former, for citation. Each is the class theorem.
------------------------------------------------------------------------

no-run-typ : ∀ {σ n} {Γ : Ctx n} {A u} →
  σ , Γ ⊢[ run ] typ ⇒ A ⊣ u → ⊥
no-run-typ = no-run-spec-⇒ refl

no-evid-typ : ∀ {σ n} {Γ : Ctx n} {A u} →
  σ , Γ ⊢[ evid ] typ ⇒ A ⊣ u → ⊥
no-evid-typ = no-evid-spec-⇒ refl

no-run-nat : ∀ {σ n} {Γ : Ctx n} {A u} →
  σ , Γ ⊢[ run ] nat ⇒ A ⊣ u → ⊥
no-run-nat = no-run-spec-⇒ refl

no-evid-nat : ∀ {σ n} {Γ : Ctx n} {A u} →
  σ , Γ ⊢[ evid ] nat ⇒ A ⊣ u → ⊥
no-evid-nat = no-evid-spec-⇒ refl

no-run-unit : ∀ {σ n} {Γ : Ctx n} {A u} →
  σ , Γ ⊢[ run ] unit ⇒ A ⊣ u → ⊥
no-run-unit = no-run-spec-⇒ refl

no-evid-unit : ∀ {σ n} {Γ : Ctx n} {A u} →
  σ , Γ ⊢[ evid ] unit ⇒ A ⊣ u → ⊥
no-evid-unit = no-evid-spec-⇒ refl

no-run-empty : ∀ {σ n} {Γ : Ctx n} {A u} →
  σ , Γ ⊢[ run ] empty ⇒ A ⊣ u → ⊥
no-run-empty = no-run-spec-⇒ refl

no-evid-empty : ∀ {σ n} {Γ : Ctx n} {A u} →
  σ , Γ ⊢[ evid ] empty ⇒ A ⊣ u → ⊥
no-evid-empty = no-evid-spec-⇒ refl

no-run-pi : ∀ {σ n} {Γ : Ctx n} {q A B T u} →
  σ , Γ ⊢[ run ] pi q A B ⇒ T ⊣ u → ⊥
no-run-pi = no-run-spec-⇒ refl

no-evid-pi : ∀ {σ n} {Γ : Ctx n} {q A B T u} →
  σ , Γ ⊢[ evid ] pi q A B ⇒ T ⊣ u → ⊥
no-evid-pi = no-evid-spec-⇒ refl

no-run-idt : ∀ {σ n} {Γ : Ctx n} {A a b T u} →
  σ , Γ ⊢[ run ] idt A a b ⇒ T ⊣ u → ⊥
no-run-idt = no-run-spec-⇒ refl

no-evid-idt : ∀ {σ n} {Γ : Ctx n} {A a b T u} →
  σ , Γ ⊢[ evid ] idt A a b ⇒ T ⊣ u → ⊥
no-evid-idt = no-evid-spec-⇒ refl

no-run-prod : ∀ {σ n} {Γ : Ctx n} {A B T u} →
  σ , Γ ⊢[ run ] prod A B ⇒ T ⊣ u → ⊥
no-run-prod = no-run-spec-⇒ refl

no-evid-prod : ∀ {σ n} {Γ : Ctx n} {A B T u} →
  σ , Γ ⊢[ evid ] prod A B ⇒ T ⊣ u → ⊥
no-evid-prod = no-evid-spec-⇒ refl

no-run-dty : ∀ {σ n} {Γ : Ctx n} {i T u} →
  σ , Γ ⊢[ run ] dty i ⇒ T ⊣ u → ⊥
no-run-dty = no-run-spec-⇒ refl

no-evid-dty : ∀ {σ n} {Γ : Ctx n} {i T u} →
  σ , Γ ⊢[ evid ] dty i ⇒ T ⊣ u → ⊥
no-evid-dty = no-evid-spec-⇒ refl

-- ν X. F (Stream A and declared stream families).
no-run-nu : ∀ {σ n} {Γ : Ctx n} {F T u} →
  σ , Γ ⊢[ run ] nu F ⇒ T ⊣ u → ⊥
no-run-nu = no-run-spec-⇒ refl

no-evid-nu : ∀ {σ n} {Γ : Ctx n} {F T u} →
  σ , Γ ⊢[ evid ] nu F ⇒ T ⊣ u → ⊥
no-evid-nu = no-evid-spec-⇒ refl

-- Identity has one introduction, and it is not in run: run code never
-- builds a proof, so none reaches emitted code.
no-run-rfl : ∀ {σ n} {Γ : Ctx n} {T u} →
  σ , Γ ⊢[ run ] rfl ⇐ T ⊣ u → ⊥
no-run-rfl (⇐-conv () _)
no-run-rfl (⇐-refl _ _ ())

-- Interval sort, dependent path type, and path/interval terms are walled
-- out of run; the interval sort and path type former are spec-only.
no-run-ivl : ∀ {σ n} {Γ : Ctx n} {T u} →
  σ , Γ ⊢[ run ] ivl ⇒ T ⊣ u → ⊥
no-run-ivl = no-run-spec-⇒ refl

no-evid-ivl : ∀ {σ n} {Γ : Ctx n} {T u} →
  σ , Γ ⊢[ evid ] ivl ⇒ T ⊣ u → ⊥
no-evid-ivl = no-evid-spec-⇒ refl

no-run-pathP : ∀ {σ n} {Γ : Ctx n} {A a0 a1 T u} →
  σ , Γ ⊢[ run ] pathP A a0 a1 ⇒ T ⊣ u → ⊥
no-run-pathP = no-run-spec-⇒ refl

no-evid-pathP : ∀ {σ n} {Γ : Ctx n} {A a0 a1 T u} →
  σ , Γ ⊢[ evid ] pathP A a0 a1 ⇒ T ⊣ u → ⊥
no-evid-pathP = no-evid-spec-⇒ refl

no-run-plam : ∀ {σ n} {Γ : Ctx n} {t T u} →
  σ , Γ ⊢[ run ] plam t ⇐ T ⊣ u → ⊥
no-run-plam (⇐-conv () _)
no-run-plam (⇐-plam _ () _ _ _ _)

no-run-papp : ∀ {σ n} {Γ : Ctx n} {p r T u} →
  σ , Γ ⊢[ run ] papp p r ⇒ T ⊣ u → ⊥
no-run-papp (⇒-papp () _ _ _ _)

no-run-coe : ∀ {σ n} {Γ : Ctx n} {r s A e T u} →
  σ , Γ ⊢[ run ] coe r s A e ⇒ T ⊣ u → ⊥
no-run-coe (⇒-coe () _ _ _ _ _ _ _ _ _)

no-run-hcom : ∀ {σ n} {Γ : Ctx n} {r s A x u0 u1 c T u} →
  σ , Γ ⊢[ run ] hcom r s A x u0 u1 c ⇒ T ⊣ u → ⊥
no-run-hcom (⇒-hcom () _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

no-run-tinc : ∀ {σ n} {Γ : Ctx n} {a T u} →
  σ , Γ ⊢[ run ] tinc a ⇐ T ⊣ u → ⊥
no-run-tinc (⇐-conv () _)
no-run-tinc (⇐-tinc _ () _)
no-run-tinc (⇐-ctor () _ _ _ _ _ _ _ _)

no-run-tsquash : ∀ {σ n} {Γ : Ctx n} {x y r T u} →
  σ , Γ ⊢[ run ] tsquash x y r ⇐ T ⊣ u → ⊥
no-run-tsquash (⇐-conv () _)
no-run-tsquash (⇐-tsquash _ () _ _ _ _)
no-run-tsquash (⇐-ctor () _ _ _ _ _ _ _ _)

no-run-trec : ∀ {σ n} {Γ : Ctx n} {A B h f e T u} →
  σ , Γ ⊢[ run ] trec A B h f e ⇒ T ⊣ u → ⊥
no-run-trec (⇒-trec () _ _ _ _ _ _ _)

no-run-quot : ∀ {σ n} {Γ : Ctx n} {A R T u} →
  σ , Γ ⊢[ run ] quot A R ⇒ T ⊣ u → ⊥
no-run-quot = no-run-spec-⇒ refl

no-evid-quot : ∀ {σ n} {Γ : Ctx n} {A R T u} →
  σ , Γ ⊢[ evid ] quot A R ⇒ T ⊣ u → ⊥
no-evid-quot = no-evid-spec-⇒ refl

no-run-qcls : ∀ {σ n} {Γ : Ctx n} {a T u} →
  σ , Γ ⊢[ run ] qcls a ⇐ T ⊣ u → ⊥
no-run-qcls (⇐-conv () _)
no-run-qcls (⇐-qcls _ () _)
no-run-qcls (⇐-ctor () _ _ _ _ _ _ _ _)

no-run-qeq : ∀ {σ n} {Γ : Ctx n} {a b rel r T u} →
  σ , Γ ⊢[ run ] qeq a b rel r ⇐ T ⊣ u → ⊥
no-run-qeq (⇐-conv () _)
no-run-qeq (⇐-qeq _ () _ _ _ _ _)
no-run-qeq (⇐-ctor () _ _ _ _ _ _ _ _)

no-run-qsquash : ∀ {σ n} {Γ : Ctx n} {p q r T u} →
  σ , Γ ⊢[ run ] qsquash p q r ⇐ T ⊣ u → ⊥
no-run-qsquash (⇐-conv () _)
no-run-qsquash (⇐-qsquash _ () _ _ _ _)
no-run-qsquash (⇐-ctor () _ _ _ _ _ _ _ _)

no-run-qind : ∀ {σ n} {Γ : Ctx n} {A R B h f resp e T u} →
  σ , Γ ⊢[ run ] qind A R B h f resp e ⇒ T ⊣ u → ⊥
no-run-qind (⇒-qind () _ _ _ _ _ _ _ _ _)

no-run-pdiscr : ∀ {σ n} {Γ : Ctx n} {b p T u} →
  σ , Γ ⊢[ run ] pdiscr b p ⇒ T ⊣ u → ⊥
no-run-pdiscr (⇒-pdiscr () _ _)

no-run-i0 : ∀ {σ n} {Γ : Ctx n} {T u} →
  σ , Γ ⊢[ run ] i0 ⇒ T ⊣ u → ⊥
no-run-i0 (⇒-i0 ())

no-run-i1 : ∀ {σ n} {Γ : Ctx n} {T u} →
  σ , Γ ⊢[ run ] i1 ⇒ T ⊣ u → ⊥
no-run-i1 (⇒-i1 ())

-- I cannot sit as a function codomain or pair component, and pathP
-- requires a small fiber (not Type).
no-lam-ivl : ∀ {σ n} {Γ : Ctx n} {m q q′ A A′ t u} →
  σ , Γ ⊢[ m ] lam q A t ⇒ pi q′ A′ ivl ⊣ u → ⊥
no-lam-ivl (⇒-lam _ _ _ ni _) = ni refl

no-pair-ivl-l : ∀ {σ n} {Γ : Ctx n} {m a b B u} →
  σ , Γ ⊢[ m ] pair a b ⇒ prod ivl B ⊣ u → ⊥
no-pair-ivl-l (⇒-pair _ ni _ _ _) = ni refl

no-pair-ivl-r : ∀ {σ n} {Γ : Ctx n} {m a b A u} →
  σ , Γ ⊢[ m ] pair a b ⇒ prod A ivl ⊣ u → ⊥
no-pair-ivl-r (⇒-pair _ _ _ ni _) = ni refl

no-pathP-typ : ∀ {σ n} {Γ : Ctx n} {a0 a1 T u} →
  σ , Γ ⊢[ spec ] pathP typ a0 a1 ⇒ T ⊣ u → ⊥
no-pathP-typ (⇒-pathP (⇐-conv () _) _ _)

------------------------------------------------------------------------
-- A spec definition is not a run (or evid) term.
------------------------------------------------------------------------

ok-inj : ∀ {A : Set} {x y : A} → ok x ≡ ok y → x ≡ y
ok-inj refl = refl

no-spec-def-in-run : ∀ {σ n} {Γ : Ctx n} {i A u d} →
  lookupDef σ i ≡ ok d →
  Def.dmode d ≡ spec →
  σ , Γ ⊢[ run ] def i ⇒ A ⊣ u → ⊥
no-spec-def-in-run lk refl (⇒-def lk′ allw) with ok-inj (trans (sym lk) lk′)
... | refl = lemma allw
  where
    lemma : allowedDef spec run ≡ true → ⊥
    lemma ()

no-spec-def-in-evid : ∀ {σ n} {Γ : Ctx n} {i A u d} →
  lookupDef σ i ≡ ok d →
  Def.dmode d ≡ spec →
  σ , Γ ⊢[ evid ] def i ⇒ A ⊣ u → ⊥
no-spec-def-in-evid lk refl (⇒-def lk′ allw) with ok-inj (trans (sym lk) lk′)
... | refl = lemma allw
  where
    lemma : allowedDef spec evid ≡ true → ⊥
    lemma ()

no-evid-def-in-run : ∀ {σ n} {Γ : Ctx n} {i A u d} →
  lookupDef σ i ≡ ok d →
  Def.dmode d ≡ evid →
  σ , Γ ⊢[ run ] def i ⇒ A ⊣ u → ⊥
no-evid-def-in-run lk refl (⇒-def lk′ allw) with ok-inj (trans (sym lk) lk′)
... | refl = lemma allw
  where
    lemma : allowedDef evid run ≡ true → ⊥
    lemma ()

------------------------------------------------------------------------
-- Spec derivations carry zero uses.
------------------------------------------------------------------------

spec-⇒-uses : ∀ {σ n} {Γ : Ctx n} {e A u} →
  σ , Γ ⊢[ spec ] e ⇒ A ⊣ u → u ≡ u0s
spec-⇐-uses : ∀ {σ n} {Γ : Ctx n} {e A u} →
  σ , Γ ⊢[ spec ] e ⇐ A ⊣ u → u ≡ u0s
spec-args-uses : ∀ {σ n} {Γ : Ctx n} {T as R u} →
  σ , Γ ⊢[ spec ] T ▹ as ⇝ R ⊣ u → u ≡ u0s
spec-brs-uses : ∀ {σ n} {Γ : Ctx n} {bs di ps is P ci cs u} →
  σ , Γ ⊢[ spec ] bs brs⟨ di , ps , is , P , ci ⟩ cs ⊣ u → u ≡ u0s

spec-⇒-uses ⇒-var-spec = refl
spec-⇒-uses ⇒-ze = refl
spec-⇒-uses (⇒-su D) = spec-⇐-uses D
spec-⇒-uses ⇒-one = refl
spec-⇒-uses ⇒-nat = refl
spec-⇒-uses ⇒-unit = refl
spec-⇒-uses ⇒-empty = refl
spec-⇒-uses (⇒-pi _ _) = refl
spec-⇒-uses (⇒-lam _ _ D _ _) with spec-⇒-uses D
... | refl = refl
spec-⇒-uses (⇒-app-aff _ _ _ eq) = sym (ok-inj eq)
spec-⇒-uses (⇒-app-era D _ _) = spec-⇒-uses D
spec-⇒-uses (⇒-app-reuse _ _ _ _ eq) = sym (ok-inj eq)
spec-⇒-uses (⇒-app-copy _ _ _ _ eq) = sym (ok-inj eq)
spec-⇒-uses (⇒-idt _ _ _) = refl
spec-⇒-uses (⇒-rwt _ _ _ D) = spec-⇐-uses D
spec-⇒-uses (⇒-mNat _ _ _ _ _ eq) = sym (ok-inj eq)
spec-⇒-uses (⇒-mEmp D _) = spec-⇐-uses D
spec-⇒-uses (⇒-mUnit _ _ _ eq) = sym (ok-inj eq)
spec-⇒-uses (⇒-dty _) = refl
spec-⇒-uses (⇒-ctor _ _ _ _ _) = refl
spec-⇒-uses (⇒-mData _ _ _ _ _ _ _ _ eq) = sym (ok-inj eq)
spec-⇒-uses (⇒-def _ _) = refl
spec-⇒-uses (⇒-ann _ D) = spec-⇐-uses D
spec-⇒-uses (⇒-prod _ _) = refl
spec-⇒-uses (⇒-pair _ _ _ _ eq) = sym (ok-inj eq)
spec-⇒-uses (⇒-letp _ _ _ _ _ _ eq) = sym (ok-inj eq)
spec-⇒-uses (⇒-nu _ _ _ _) = refl
spec-⇒-uses (⇒-unf _ _ _ _ eq) = sym (ok-inj eq)
spec-⇒-uses (⇒-ucons D _ _) = spec-⇒-uses D
spec-⇒-uses ⇒-f32ty = refl
spec-⇒-uses ⇒-wboolty = refl
spec-⇒-uses (⇒-f32 (f32-lit _)) = refl
spec-⇒-uses (⇒-f32 (f32-un _ D)) = spec-⇐-uses D
spec-⇒-uses (⇒-f32 (f32-bin _ _ _ eq)) = sym (ok-inj eq)
spec-⇒-uses (⇒-f32 (f32-cmp _ _ _ eq)) = sym (ok-inj eq)
spec-⇒-uses (⇒-i0 _) = refl
spec-⇒-uses (⇒-i1 _) = refl
spec-⇒-uses (⇒-pathP _ _ _) = refl
spec-⇒-uses (⇒-papp _ _ _ _ eq) = sym (ok-inj eq)
spec-⇒-uses (⇒-coe _ _ _ _ _ _ _ _ _ eq) = sym (ok-inj eq)
spec-⇒-uses (⇒-hcom _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq) = sym (ok-inj eq)
spec-⇒-uses (⇒-trunc _) = refl
spec-⇒-uses (⇒-trec _ _ _ _ _ _ _ eq) = sym (ok-inj eq)
spec-⇒-uses (⇒-quot _ _) = refl
spec-⇒-uses (⇒-qind _ _ _ _ _ _ _ _ _ eq) = sym (ok-inj eq)
spec-⇒-uses (⇒-pdiscr _ _ Dp) = spec-⇐-uses Dp

spec-⇐-uses (⇐-conv D _) = spec-⇒-uses D
spec-⇐-uses (⇐-lam _ _ _ _ _ D _) with spec-⇐-uses D
... | refl = refl
spec-⇐-uses (⇐-refl _ _ _) = refl
spec-⇐-uses (⇐-plam _ _ D _ _ _) with spec-⇐-uses D
... | refl = refl
spec-⇐-uses (⇐-tinc _ _ D) = spec-⇐-uses D
spec-⇐-uses (⇐-tsquash _ _ _ _ _ eq) = sym (ok-inj eq)
spec-⇐-uses (⇐-qcls _ _ D) = spec-⇐-uses D
spec-⇐-uses (⇐-qeq _ _ _ _ _ _ eq) = sym (ok-inj eq)
spec-⇐-uses (⇐-qsquash _ _ _ _ _ eq) = sym (ok-inj eq)
spec-⇐-uses (⇐-ctor _ _ _ _ _ _ _ Ar _) = spec-args-uses Ar
spec-⇐-uses (⇐-pair _ _ _ _ _ eq) = sym (ok-inj eq)
spec-⇐-uses (⇐-letp _ _ _ _ _ eq) = sym (ok-inj eq)
spec-⇐-uses (⇐-unf _ _ _ _ _ _ _ eq) = sym (ok-inj eq)
spec-⇐-uses (⇐-unfR _ _ _ _ _ _ _ eq) = sym (ok-inj eq)
spec-⇐-uses (⇐-unfA _ _ _ _ _ _ eq) = sym (ok-inj eq)
spec-⇐-uses (⇐-unfRA _ _ _ _ _ _ eq) = sym (ok-inj eq)
spec-⇐-uses (⇐-unfS _ _ _ _ eq) = sym (ok-inj eq)
spec-⇐-uses (⇐-unfC _ _ _ _ _ eq) = sym (ok-inj eq)

-- combineArg at spec: an erased argument gives u0s outright; the others
-- go through combine spec, which forgets.
spec-args-uses args-[] = refl
spec-args-uses (args-snoc {q = erased} _ _ _ _ eq) = sym (ok-inj eq)
spec-args-uses (args-snoc {q = affine} _ _ _ _ eq) = sym (ok-inj eq)
spec-args-uses (args-snoc {q = reuse}  _ _ _ _ eq) = sym (ok-inj eq)
spec-args-uses (args-snoc-copy _ _ _ _ eq) = sym (ok-inj eq)

spec-brs-uses brs-[] = refl
spec-brs-uses (brs-∷ _ _ _ _) = refl
spec-brs-uses (brs-skip _ _ Bs) = spec-brs-uses Bs
