------------------------------------------------------------------------
-- Acceptance and FragSig do not give WfSig.
--
-- familyBook (Muro.ExampleFamily) is a signature the checker accepts.
-- The evidence definition three-zeros has body
--
--   unf one (lam affine unit (pair rfl (def 2)))
--
-- and declared type Three zeros zeros zeros, the triple application
-- of def 1. family-checks is checkSig fuel familyBook ≡ ok tt.
-- family-frag is FragSig familyBook.
--
-- three-zeros-untyped says that body has no ⊨ derivation at that
-- type. The only ⊨⁰ rules for a λ unfold are t-unf and t-unfG, and
-- both give a bare stream ν X. Eh × X. t-unfR types the instantiated
-- pair, whose subject is not this λ. conv changes the type only up
-- to ≈. A bare stream does not convert to the triple application:
-- reducts of ν stay ν (nu-⇛*), and every reduct of the triple
-- application stays a triple application whose head is def 1 or a ν.
-- δ of Three is allowed in spec, because Three is a spec definition,
-- and it opens onto nu threeFam. An application of a ν is not a β
-- redex.
--
-- no-accepted-wf is the implication
-- checkSig k σ ≡ ok tt and FragSig σ imply WfSig σ, discharged.
-- Real stays the hypothesis of checkSig-wf in Muro.SigWf. This module
-- does not import Soundness. The clause for a λ unfold whose step is
-- a declared family returns chk′ of the instantiated pair when the
-- seed infers by ≈-refl and the pair checks as chk, and miss on the
-- other branches of that clause.
--
-- This module adds no ⊨ rule for the source λ at a family goal.
-- uncons of that λ is the wrap ⇛-ιβp. For this body the wrap is
-- pair rfl (unf (def 2) (lam affine unit (pair rfl (def 2)))).
-- The new seed is def 2 and the λ still expects Unit. The family
-- read is ⇛-ιβr, uncons of the instantiated pair.
-- Normalisingσ is untouched.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.FamilyGap where

open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (zero; suc)
open import Data.Product.Base using (_,_; ∃; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst; trans)

open import Muro.Base
open import Muro.Syntax
open import Muro.Subst using (stream; closed; fromZero)
open import Muro.SubstLemmas using (ren-ext; ren-id)
open import Muro.Env
open import Muro.Judgement using (ε)
open import Muro.ExampleFamily
open import Muro.Frag
open import Muro.Typing using (WfSig; _,_⊨[_]_∶_; conv; conv-≈; t-unf; t-unfG; t-def; t-lam)
open import Muro.Reduction
open import Muro.Convert using (_⊢[_]_≈_; ≈→join; ≈-sym; ≈-trans; ≈-pi-inj)
open import Muro.Check using (checkSig; fuel)

------------------------------------------------------------------------
-- The book is in the fragment. No data declarations.
------------------------------------------------------------------------

streamF : ∀ {n} {A : Tm n} → Frag A → Frag (stream A)
streamF FA = f-nu (f-prod (Frag-wk FA) f-var)

headF : ∀ {n} {s : Tm n} → Frag s → Frag (headTm s)
headF Fs = f-letp (f-ucons Fs) f-var

tailF : ∀ {n} {s : Tm n} → Frag s → Frag (tailTm s)
tailF Fs = f-letp (f-ucons Fs) f-var

threeFamF : Frag threeFam
threeFamF =
  f-lam (streamF f-nat)
  (f-lam (streamF f-nat)
  (f-lam (streamF f-nat)
    (f-prod
      (f-idt f-nat (headF f-var) (headF f-var))
      (f-app (f-app (f-app f-var (tailF f-var))
                    (tailF f-var))
             (tailF f-var)))))

threeKindF : Frag threeKind
threeKindF = f-pi (streamF f-nat) (f-pi (streamF f-nat) (f-pi (streamF f-nat) f-typ))

zerosF : Frag zerosTm
zerosF = f-unf f-ze (f-lam f-nat (f-pair f-ze f-ze)) fs-pair

threeTyF : Frag threeZerosTy
threeTyF = f-app (f-app (f-app f-def f-def) f-def) f-def

threeTmF : Frag threeZerosTm
threeTmF = f-unf f-one (f-lam f-unit (f-pair f-rfl f-def)) fs-pair

family-frag : FragSig familyBook
FragSig.defs family-frag zero _ refl =
  streamF f-nat , zerosF
FragSig.defs family-frag (suc zero) _ refl =
  threeKindF , f-nu threeFamF
FragSig.defs family-frag (suc (suc zero)) _ refl =
  threeTyF , threeTmF
FragSig.defs family-frag (suc (suc (suc zero))) _ refl =
  streamF f-nat , f-def
FragSig.defs family-frag (suc (suc (suc (suc _)))) _ ()
FragSig.datas family-frag _ _ ()

------------------------------------------------------------------------
-- Reducts of Three zeros zeros zeros stay a triple application.
-- The head is def 1, or a ν after δ.
------------------------------------------------------------------------

data Head : Tm 0 → Set where
  h-def : Head (def 1)
  h-nu  : ∀ {F} → Head (nu F)

data Sp3 : Tm 0 → Set where
  sp3 : ∀ {h a b c} → Head h → Sp3 (app (app (app h a) b) c)

head-step : ∀ {h u} → Head h → familyBook ⊢[ spec ] h ⇛ u → Head u
head-step h-def ⇛-def = h-def
head-step h-def (⇛-δ refl refl) = h-nu
head-step h-nu (⇛-nu _) = h-nu

sp3-step : ∀ {t u} → Sp3 t → familyBook ⊢[ spec ] t ⇛ u → Sp3 u
sp3-step (sp3 hd) (⇛-app (⇛-app (⇛-app dh _) _) _) = sp3 (head-step hd dh)

sp3-star : ∀ {t u} → Sp3 t → familyBook ⊢[ spec ] t ⇛* u → Sp3 u
sp3-star h ⇛*-refl = h
sp3-star h (⇛*-step s r) = sp3-star (sp3-step h s) r

three-sp : Sp3 threeZerosTy
three-sp = sp3 h-def

sp3-nu : ∀ {F} → Sp3 (nu F) → ⊥
sp3-nu ()

-- A bare stream does not convert to the triple application.
not-stream : ∀ {Eh} → familyBook ⊢[ spec ] stream Eh ≈ threeZerosTy → ⊥
not-stream c with ≈→join c
... | _ , lv , rv with nu-⇛* lv
... | _ , refl , _ = sp3-nu (sp3-star three-sp rv)

------------------------------------------------------------------------
-- A λ unfold is typed only at a bare stream.
------------------------------------------------------------------------

lam-unf-stream : ∀ {σ n} {Γ : Ctx n} {m q A s h t B}
  → σ , Γ ⊨[ m ] unf s (lam q A (pair h t)) ∶ B
  → ∃ λ (Eh : Tm n) → σ ⊢[ spec ] stream Eh ≈ B
lam-unf-stream (conv (t-unf {A = Eh} _ _) c) = Eh , c
lam-unf-stream {σ = σ} {B = B} (conv (t-unfG {Eh = Eh} _ _ _ eq _) c) =
  Eh , subst (λ T → σ ⊢[ spec ] T ≈ B) eq c

threeDef : Def
threeDef = mkDef "three-zeros" evid threeZerosTy threeZerosTm

three-zeros-untyped :
  familyBook , ε ⊨[ evid ] threeZerosTm ∶ threeZerosTy → ⊥
three-zeros-untyped D = not-stream (proj₂ (lam-unf-stream D))

not-wf : WfSig familyBook → ⊥
not-wf W = three-zeros-untyped (W 2 threeDef refl)

no-accepted-wf :
  (∀ k σ → checkSig k σ ≡ ok tt → FragSig σ → WfSig σ) → ⊥
no-accepted-wf hyp =
  not-wf (hyp fuel familyBook family-checks family-frag)

------------------------------------------------------------------------
-- The ι-ucons-p reduct of three-zeros is the wrap
--   pair rfl (unf (def 2) (lam affine unit (pair rfl (def 2))))
-- The new seed is def 2. The λ still expects Unit. def 2 is
-- three-zeros, whose declared type is Three zeros zeros zeros, and
-- that type does not convert to Unit. A rule with the premises of
-- t-unfR therefore does not type the wrap's tail: those premises ask
-- the seed to inhabit the annotation. The tail has no ⊨ derivation
-- under the rules that exist now, for the same reason.
------------------------------------------------------------------------

sp3-unit : Sp3 unit → ⊥
sp3-unit ()

not-three-unit : familyBook ⊢[ spec ] threeZerosTy ≈ unit → ⊥
not-three-unit c with ≈→join c
... | u , lv , rv with unit-⇛* rv
... | refl = sp3-unit (sp3-star three-sp lv)

fromZero-id : ∀ (x : Fin 0) → fromZero {0} x ≡ x
fromZero-id ()

closed₀ : (t : Tm 0) → closed {0} t ≡ t
closed₀ t = trans (ren-ext (λ x → fromZero-id x) t) (ren-id t)

def2-not-unit : ∀ {m} → familyBook , ε ⊨[ m ] def 2 ∶ unit → ⊥
def2-not-unit (conv (t-def {d = d} lk _) c) with lk
... | refl =
  not-three-unit
    (subst (λ t → familyBook ⊢[ spec ] t ≈ unit) (closed₀ (Def.dtype d)) c)

-- The λ's annotation is Unit, so the seed type of either unfold rule
-- converts to Unit.
lam-seed-unit : ∀ {m q S B}
  → familyBook , ε ⊨[ m ] lam affine unit (pair rfl (def 2)) ∶ pi q S B
  → familyBook ⊢[ spec ] unit ≈ S
lam-seed-unit (conv (t-lam {A′ = A′} _ cAnn _ _) cpi) with ≈-pi-inj cpi
... | refl , cDom , _ = ≈-trans cAnn cDom

wrapTail : Tm 0
wrapTail = unf (def 2) (lam affine unit (pair rfl (def 2)))

wrap-tail-untyped : ∀ {m B} → familyBook , ε ⊨[ m ] wrapTail ∶ B → ⊥
wrap-tail-untyped (conv (t-unf Ds Df) _) =
  def2-not-unit (conv-≈ Ds (≈-sym (lam-seed-unit Df)))
wrap-tail-untyped (conv (t-unfG Ds cA _ _ _) _) =
  def2-not-unit (conv-≈ Ds (≈-sym cA))
