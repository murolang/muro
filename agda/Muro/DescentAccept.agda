------------------------------------------------------------------------
-- From an accepting check to a Descends or At walk, for one
-- non-mutual definition.
--
-- The walker is structural on InWalk (and InWalkL for data-match
-- branches). InWalk covers every inductive former of Muro.Frag except
-- the F32 scalars (f-f32ty, f-f32) and path, Kan, and interval terms
-- (f-ivl, f-i0, f-i1, f-pathP, f-plam, f-papp, f-coe, f-hcom):
-- variables, Nat and its recursor, Unit and its recursor, Empty and its
-- recursor, nullary WBool, Type, Π, λ, application, annotation, def,
-- declared data types, constructors and constructor spines, match on
-- declared data (using RecSt.smaller on recursive constructor fields),
-- products, pairs, let (letp), identity, rfl, and rewrite. Coinductive
-- forms (ν, unfold, uncons) stay with Muro.Productive. Path, Kan, and
-- interval terms, other machine words, I64, F32 scalars, and Tensor
-- stay outside this walk.
--
-- check of a non-check-form reduces to checkAgainst on viewData and
-- ctorSpine: a constructor spine against its own data type is walked
-- by checkCtorApp / inferCtorSpine (producing d-ctor / d-app with
-- CallOk via hk-ndef, since ctor is not a def), and every other case
-- is inferConv. So fromAt calls fromCtorSpine or fromInf on the same
-- witness, and both call fromAt only on strict subterms. A λ whose
-- expected type is not a Π does the same. That same-size step is the
-- checker's, and the next call is on a subterm, so the size-change
-- principle accepts it. The domain a viewPi returns is a parameter of
-- the recursive call, never the thing the call recurses on: it is not
-- a subterm.
--
-- Helpers invert one checker clause with the equation the clause
-- produced. They do not call lookupDef a second time, and they do not
-- pass σ to checkRecGo. checkRecGo rs t is applied positionally inside
-- the certificate this module reuses.
--
-- accepted-single is the descent certificate for one definition whose
-- block is exactly [self] and whose signature is GoodSig (FragSig plus
-- constructor telescopes GoodSig.tel, which checkDatas-sound derives
-- from checkSig and FragSig). GoodSig.tel is needed only for match on
-- declared data (mData), so instParams agrees with instTel, clashes
-- yields Clash, and checkBr agrees with Arm; mData-needs-tel exhibits
-- a FragSig signature accepted by check at [self] whose mData body has no
-- At derivation. Outside mData (hasMData iw ≡ false, covering #417's
-- fragment together with constructor spines, dty, ctor, mEmp, mUnit,
-- nullary WBool, products, pairs, letp, identity, and rewrite),
-- accepted-single-frag derives the same certificate from FragSig alone. ⊢ is not changed.
-- Fuel is the checker's bound and is not part of Descends or At. A run
-- that stops for lack of fuel does not satisfy the equation. The
-- certificate is DefDescends and CallsA. CallsA uses Clear from the
-- [self] block: the callee argument is a smaller variable. callBelowA
-- and calls-wf hold for every walk. They do not use the lookup, the
-- block, or acceptance, and the certificate does not return them. This
-- is not accessibility of a number. Muro.DescentWF lifts this walk to
-- mutual components, earlier-index calls, and the well-founded
-- lexicographic (argument size, definition index) call relation. This
-- is not evaluation, not normalisation, and not Empty-evid.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.DescentAccept where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List.Base using (List; []; _∷_; _++_; drop)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃; Σ)
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_; _+_)
open import Data.Unit.Base using (⊤; tt)
import Data.Vec.Base as Vec
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; subst)

open import Muro.Base
open import Muro.Syntax
open import Muro.Subst
open import Muro.SubstLemmas using (strengthen₂-sound; renList-id)
open import Muro.Env using (mkDef; mkCtor; mkData; mkSig)
open import Muro.Spine
open import Muro.Frag
open import Muro.Check
open import Muro.Convert
  using (_⊢[_]_≈_; _⊢[_]_≈L_; ≈-step; ≈-sym; ≈-pi-inj; ≈-Spine-shape; ≈-dty-inj; h-pi)
open import Muro.Reduction using (⇛-δ; dh-dty)
open import Muro.Data using (Clash; cl-pi; cl-end; Clash-≈)
open import Muro.Descent
open import Muro.Soundness.Conv using (whnf-≈; whnf-Frag)
open import Muro.Soundness.Views
  using ( GoodSig; Tel; tel-pi; tel-end; Tel-ren; Tel-sub; Tel-whnf
        ; CtorsOk; co-[]; co-∷; ctorsOk
        ; viewPi-sound; viewId-sound; viewProd-sound; viewData-sound
        ; clashes-sound; nparamsOf-ok
        ; FragL-take; FragL-drop; FragCtx-ext; Frag-motiveTail; firstMotLam-form )

------------------------------------------------------------------------
-- Terms the walker covers: the inductive fragment.
------------------------------------------------------------------------

data InWalk {n} : Tm n → Set
data InWalkL {n} : List (Tm n) → Set

data InWalk {n} where
  iw-var   : ∀ {x} → InWalk (var x)
  iw-ze    : InWalk ze
  iw-su    : ∀ {t} → InWalk t → InWalk (su t)
  iw-nat   : InWalk nat
  iw-one   : InWalk one
  iw-unit  : InWalk unit
  iw-empty : InWalk empty
  iw-wbool : InWalk (word wbool [])
  iw-typ   : InWalk typ
  iw-pi    : ∀ {q A B} → InWalk A → InWalk B → InWalk (pi q A B)
  iw-lam   : ∀ {q A t} → InWalk A → InWalk t → InWalk (lam q A t)
  iw-app   : ∀ {f a} → InWalk f → InWalk a → InWalk (app f a)
  iw-ann   : ∀ {e A} → InWalk e → InWalk A → InWalk (ann e A)
  iw-def   : ∀ {i} → InWalk (def i)
  iw-mNat  : ∀ {e P z s} → InWalk e → InWalk P → InWalk z → InWalk s
           → InWalk (mNat e P z s)
  iw-mEmp  : ∀ {e P} → InWalk e → InWalk P → InWalk (mEmp e P)
  iw-mUnit : ∀ {e P u} → InWalk e → InWalk P → InWalk u → InWalk (mUnit e P u)
  iw-dty   : ∀ {i} → InWalk (dty i)
  iw-ctor  : ∀ {di ci} → InWalk (ctor di ci)
  iw-mData : ∀ {e P ars bs} → InWalk e → InWalk P → InWalkL bs
           → InWalk (mData e P ars bs)
  iw-idt   : ∀ {A a b} → InWalk A → InWalk a → InWalk b → InWalk (idt A a b)
  iw-rfl   : InWalk rfl
  iw-rwt   : ∀ {eq P t} → InWalk eq → InWalk P → InWalk t → InWalk (rwt eq P t)
  iw-prod  : ∀ {A B} → InWalk A → InWalk B → InWalk (prod A B)
  iw-pair  : ∀ {a b} → InWalk a → InWalk b → InWalk (pair a b)
  iw-letp  : ∀ {e t} → InWalk e → InWalk t → InWalk (letp e t)

data InWalkL {n} where
  iwl-[] : InWalkL []
  iwl-∷  : ∀ {t ts} → InWalk t → InWalkL ts → InWalkL (t ∷ ts)

inWalk-Frag : ∀ {n} {t : Tm n} → InWalk t → Frag t
inWalkL-Frag : ∀ {n} {ts : List (Tm n)} → InWalkL ts → FragL ts

inWalk-Frag iw-var = f-var
inWalk-Frag iw-ze = f-ze
inWalk-Frag (iw-su iw) = f-su (inWalk-Frag iw)
inWalk-Frag iw-nat = f-nat
inWalk-Frag iw-one = f-one
inWalk-Frag iw-unit = f-unit
inWalk-Frag iw-empty = f-empty
inWalk-Frag iw-wbool = f-wbool
inWalk-Frag iw-typ = f-typ
inWalk-Frag (iw-pi iwA iwB) = f-pi (inWalk-Frag iwA) (inWalk-Frag iwB)
inWalk-Frag (iw-lam iwA iwt) = f-lam (inWalk-Frag iwA) (inWalk-Frag iwt)
inWalk-Frag (iw-app iwf iwa) = f-app (inWalk-Frag iwf) (inWalk-Frag iwa)
inWalk-Frag (iw-ann iwe iwA) = f-ann (inWalk-Frag iwe) (inWalk-Frag iwA)
inWalk-Frag iw-def = f-def
inWalk-Frag (iw-mNat iwe iwP iwz iws) =
  f-mNat (inWalk-Frag iwe) (inWalk-Frag iwP) (inWalk-Frag iwz) (inWalk-Frag iws)
inWalk-Frag (iw-mEmp iwe iwP) = f-mEmp (inWalk-Frag iwe) (inWalk-Frag iwP)
inWalk-Frag (iw-mUnit iwe iwP iwu) =
  f-mUnit (inWalk-Frag iwe) (inWalk-Frag iwP) (inWalk-Frag iwu)
inWalk-Frag iw-dty = f-dty
inWalk-Frag iw-ctor = f-ctor
inWalk-Frag (iw-mData iwe iwP iwbs) =
  f-mData (inWalk-Frag iwe) (inWalk-Frag iwP) (inWalkL-Frag iwbs)
inWalk-Frag (iw-idt iwA iwa iwb) =
  f-idt (inWalk-Frag iwA) (inWalk-Frag iwa) (inWalk-Frag iwb)
inWalk-Frag iw-rfl = f-rfl
inWalk-Frag (iw-rwt iweq iwP iwt) =
  f-rwt (inWalk-Frag iweq) (inWalk-Frag iwP) (inWalk-Frag iwt)
inWalk-Frag (iw-prod iwA iwB) = f-prod (inWalk-Frag iwA) (inWalk-Frag iwB)
inWalk-Frag (iw-pair iwa iwb) = f-pair (inWalk-Frag iwa) (inWalk-Frag iwb)
inWalk-Frag (iw-letp iwe iwt) = f-letp (inWalk-Frag iwe) (inWalk-Frag iwt)

inWalkL-Frag iwl-[] = fl-[]
inWalkL-Frag (iwl-∷ iw iws) = fl-∷ (inWalk-Frag iw) (inWalkL-Frag iws)

-- Whether a walked term uses match on declared data (mData). Only
-- mData needs constructor telescopes GoodSig.tel; every other former in
-- InWalk (including constructor spines) walks under FragSig alone.
hasMData : ∀ {n} {t : Tm n} → InWalk t → Bool
hasMData iw-var = false
hasMData iw-ze = false
hasMData (iw-su iw) = hasMData iw
hasMData iw-nat = false
hasMData iw-one = false
hasMData iw-unit = false
hasMData iw-empty = false
hasMData iw-wbool = false
hasMData iw-typ = false
hasMData (iw-pi iwA iwB) = hasMData iwA ∨ hasMData iwB
hasMData (iw-lam iwA iwt) = hasMData iwA ∨ hasMData iwt
hasMData (iw-app iwf iwa) = hasMData iwf ∨ hasMData iwa
hasMData (iw-ann iwe iwA) = hasMData iwe ∨ hasMData iwA
hasMData iw-def = false
hasMData (iw-mNat iwe iwP iwz iws) =
  hasMData iwe ∨ hasMData iwP ∨ hasMData iwz ∨ hasMData iws
hasMData (iw-mEmp iwe iwP) = hasMData iwe ∨ hasMData iwP
hasMData (iw-mUnit iwe iwP iwu) = hasMData iwe ∨ hasMData iwP ∨ hasMData iwu
hasMData iw-dty = false
hasMData iw-ctor = false
hasMData (iw-mData _ _ _) = true
hasMData (iw-idt iwA iwa iwb) = hasMData iwA ∨ hasMData iwa ∨ hasMData iwb
hasMData iw-rfl = false
hasMData (iw-rwt iweq iwP iwt) = hasMData iweq ∨ hasMData iwP ∨ hasMData iwt
hasMData (iw-prod iwA iwB) = hasMData iwA ∨ hasMData iwB
hasMData (iw-pair iwa iwb) = hasMData iwa ∨ hasMData iwb
hasMData (iw-letp iwe iwt) = hasMData iwe ∨ hasMData iwt

CtorTels : Sig → Set
CtorTels σ =
  ∀ i d → lookupData σ i ≡ ok d → ∀ j c → lookupCtor d j ≡ ok c
  → Tel i (nparams d + nidxs d) (Ctor.ctype c)

∨-left : ∀ {a b} → a ≡ true → (a ∨ b) ≡ true
∨-left refl = refl

∨-right : ∀ {a b} → b ≡ true → (a ∨ b) ≡ true
∨-right {false} refl = refl
∨-right {true}  refl = refl

tl₁ : ∀ {a b} {X : Set} → ((a ∨ b) ≡ true → X) → a ≡ true → X
tl₁ h p = h (∨-left p)

tl₂ : ∀ {a b} {X : Set} → ((a ∨ b) ≡ true → X) → b ≡ true → X
tl₂ h p = h (∨-right p)

tl₃₂ : ∀ {a b c} {X : Set} → ((a ∨ b ∨ c) ≡ true → X) → b ≡ true → X
tl₃₂ {a} h p = h (∨-right {a = a} (∨-left p))

tl₃₃ : ∀ {a b c} {X : Set} → ((a ∨ b ∨ c) ≡ true → X) → c ≡ true → X
tl₃₃ {a} {b} h p = h (∨-right {a = a} (∨-right {a = b} p))

tl₄₂ : ∀ {a b c d} {X : Set} → ((a ∨ b ∨ c ∨ d) ≡ true → X) → b ≡ true → X
tl₄₂ {a} h p = h (∨-right {a = a} (∨-left p))

tl₄₃ : ∀ {a b c d} {X : Set} → ((a ∨ b ∨ c ∨ d) ≡ true → X) → c ≡ true → X
tl₄₃ {a} {b} h p = h (∨-right {a = a} (∨-right {a = b} (∨-left p)))

tl₄₄ : ∀ {a b c d} {X : Set} → ((a ∨ b ∨ c ∨ d) ≡ true → X) → d ≡ true → X
tl₄₄ {a} {b} {c} h p = h (∨-right {a = a} (∨-right {a = b} (∨-right {a = c} p)))

nilCtx : FragCtx Vec.[]
nilCtx ()

------------------------------------------------------------------------
-- Views, telescopes, and fragment helpers.
------------------------------------------------------------------------

viewPi-≈ : ∀ k σ {n} {T : Tm n} {q A B} → FragSig σ → Frag T
  → viewPi k σ T ≡ ok (q , A , B) → σ ⊢[ spec ] T ≈ pi q A B
viewPi-≈ k σ fs FT eq = whnf-≈ k σ fs FT (viewPi-sound k σ eq)

viewPi-Frag : ∀ k σ {n} {T : Tm n} {q A B} → FragSig σ → Frag T
  → viewPi k σ T ≡ ok (q , A , B) → Frag A × Frag B
viewPi-Frag k σ fs FT eq with whnf-Frag k σ fs FT (viewPi-sound k σ eq)
... | f-pi FA FB = FA , FB

viewId-Frag : ∀ k σ {n} {T : Tm n} {A a b} → FragSig σ → Frag T
  → viewId k σ T ≡ ok (A , a , b) → Frag A × Frag a × Frag b
viewId-Frag k σ fs FT eq with whnf-Frag k σ fs FT (viewId-sound k σ eq)
... | f-idt FA Fa Fb = FA , Fa , Fb

viewProd-≈ : ∀ k σ {n} {T : Tm n} {A B} → FragSig σ → Frag T
  → viewProd k σ T ≡ ok (A , B) → σ ⊢[ spec ] T ≈ prod A B
viewProd-≈ k σ fs FT eq = whnf-≈ k σ fs FT (viewProd-sound k σ eq)

viewProd-Frag : ∀ k σ {n} {T : Tm n} {A B} → FragSig σ → Frag T
  → viewProd k σ T ≡ ok (A , B) → Frag A × Frag B
viewProd-Frag k σ fs FT eq with whnf-Frag k σ fs FT (viewProd-sound k σ eq)
... | f-prod FA FB = FA , FB

-- Under FragSig alone, instParams preserves Frag without Tel: every
-- non-Π whnf result fails before recursing.
instParams-Frag : ∀ k σ {n} {T : Tm n} {ps R} → FragSig σ → Frag T → FragL ps
  → instParams k σ T ps ≡ ok R
  → Frag R
instParams-Frag k σ fs FT fl-[] refl = FT
instParams-Frag k σ {T = T} fs FT (fl-∷ Fp Fps) eq with whnf k σ T in weq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok T′ with whnf-Frag k σ fs FT weq
...   | f-pi _ FB = instParams-Frag k σ fs (Frag-inst FB Fp) Fps eq
...   | f-var = ⊥-elim (fail≢ok eq)
...   | f-typ = ⊥-elim (fail≢ok eq)
...   | f-lam _ _ = ⊥-elim (fail≢ok eq)
...   | f-app _ _ = ⊥-elim (fail≢ok eq)
...   | f-nat = ⊥-elim (fail≢ok eq)
...   | f-ze = ⊥-elim (fail≢ok eq)
...   | f-su _ = ⊥-elim (fail≢ok eq)
...   | f-unit = ⊥-elim (fail≢ok eq)
...   | f-one = ⊥-elim (fail≢ok eq)
...   | f-empty = ⊥-elim (fail≢ok eq)
...   | f-dty = ⊥-elim (fail≢ok eq)
...   | f-ctor = ⊥-elim (fail≢ok eq)
...   | f-mData _ _ _ = ⊥-elim (fail≢ok eq)
...   | f-mNat _ _ _ _ = ⊥-elim (fail≢ok eq)
...   | f-mEmp _ _ = ⊥-elim (fail≢ok eq)
...   | f-mUnit _ _ _ = ⊥-elim (fail≢ok eq)
...   | f-idt _ _ _ = ⊥-elim (fail≢ok eq)
...   | f-rfl = ⊥-elim (fail≢ok eq)
...   | f-rwt _ _ _ = ⊥-elim (fail≢ok eq)
...   | f-def = ⊥-elim (fail≢ok eq)
...   | f-ann _ _ = ⊥-elim (fail≢ok eq)
...   | f-prod _ _ = ⊥-elim (fail≢ok eq)
...   | f-pair _ _ = ⊥-elim (fail≢ok eq)
...   | f-letp _ _ = ⊥-elim (fail≢ok eq)
...   | f-nu _ = ⊥-elim (fail≢ok eq)
...   | f-unf _ _ _ = ⊥-elim (fail≢ok eq)
...   | f-ucons _ = ⊥-elim (fail≢ok eq)
...   | f-f32ty = ⊥-elim (fail≢ok eq)
...   | f-wbool = ⊥-elim (fail≢ok eq)
...   | f-f32 _ = ⊥-elim (fail≢ok eq)
...   | f-ivl = ⊥-elim (fail≢ok eq)
...   | f-i0 = ⊥-elim (fail≢ok eq)
...   | f-i1 = ⊥-elim (fail≢ok eq)
...   | f-pathP _ _ _ = ⊥-elim (fail≢ok eq)
...   | f-plam _ = ⊥-elim (fail≢ok eq)
...   | f-papp _ _ = ⊥-elim (fail≢ok eq)
...   | f-coe _ _ _ _ = ⊥-elim (fail≢ok eq)
...   | f-hcom _ _ _ _ _ _ _ = ⊥-elim (fail≢ok eq)
...   | f-trunc _ = ⊥-elim (fail≢ok eq)
...   | f-tinc _ = ⊥-elim (fail≢ok eq)
...   | f-tsquash _ _ _ = ⊥-elim (fail≢ok eq)
...   | f-trec _ _ _ _ _ = ⊥-elim (fail≢ok eq)
...   | f-quot _ _ = ⊥-elim (fail≢ok eq)
...   | f-qcls _ = ⊥-elim (fail≢ok eq)
...   | f-qeq _ _ _ _ = ⊥-elim (fail≢ok eq)
...   | f-qsquash _ _ _ = ⊥-elim (fail≢ok eq)
...   | f-qind _ _ _ _ _ _ _ = ⊥-elim (fail≢ok eq)
...   | f-pdiscr _ _ = ⊥-elim (fail≢ok eq)

-- Under a constructor telescope, whnf is the identity (Tel-whnf), so
-- instParams agrees with instTel and preserves Frag and Tel.
instParams-tel : ∀ k σ {n} {T : Tm n} {ps R i np} → FragSig σ → Frag T → FragL ps
  → Tel i np T → instParams k σ T ps ≡ ok R
  → (instTel T ps ≡ just R) × Frag R × Tel i np R
instParams-tel k σ fs FT fl-[] tl refl = refl , FT , tl
instParams-tel k σ {T = T} fs FT (fl-∷ Fp Fps) tl eq with whnf k σ T in weq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok T′ with Tel-whnf k σ tl weq
...   | refl with tl | FT
...     | tel-end sp-[] _ | _ = ⊥-elim (fail≢ok eq)
...     | tel-end (sp-snoc _) _ | _ = ⊥-elim (fail≢ok eq)
...     | tel-pi tl′ | f-pi _ FB =
        instParams-tel k σ fs (Frag-inst FB Fp) Fps (Tel-sub _ tl′) eq

firstMotLam-Frag : ∀ {n} di {ixs} (params : List (Tm n)) (P : Tm (suc n))
  → FragL params → FragIdxs ixs → Frag P
  → Frag (firstMotLam di ixs params P)
firstMotLam-Frag di params P Fps Fixs FP with firstMotLam-form di params P Fps Fixs
... | _ , D , eq , FD = subst Frag (sym eq) (f-lam FD FP)

Frag-armGoal : ∀ {n di np ci} {mot ty : Tm n} {as args}
  → Spine (dty di) as ty → Frag ty → Frag mot → FragL args
  → Frag (armGoal di np mot ty args ci)
Frag-armGoal {di = di} {np = np} {mot = mot} {ty = ty} {as = as} {args = args} sp Fty Fmot Fargs
  rewrite Spine→unspine head-dty sp =
  Frag-appsFrom Fmot
    (FragL-++ (FragL-drop np (proj₂ (Frag-Spine sp Fty)))
              (fl-∷ (Frag-appsFrom f-ctor Fargs) fl-[]))

-- A constructor spine is headed by ctor, not def, so CallOk holds via hk-ndef.
ctorCallOk : ∀ {n di ci as} m hd (rs : RecSt n) {e : Tm n}
  → Spine (ctor di ci) as e → CallOk m hd rs e
ctorCallOk m hd rs sp =
  co-go (subst (HeadOk rs) (sym (Spine→unspine head-ctor sp)) (hk-ndef refl))

------------------------------------------------------------------------
-- One clause of the checker, inverted. The mutual walker only reads
-- the equations.
------------------------------------------------------------------------

record AppGo {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n)
             (m : Mode) (hd : Bool) (f a T : Tm n) (u : UseVec n) : Set where
  field
    qty : Qty
    dom : Tm n
    cod : Tm (suc n)
    ft : Tm n
    fu : UseVec n
    au : UseVec n
    hdEq : infer′ k σ rs Γ f m true ≡ ok (ft , fu)
    piEq : viewPi k σ ft ≡ ok (qty , dom , cod)
    argEq : check k σ rs Γ (fieldMode qty m) a dom ≡ ok au
    recEq : checkRec m hd rs (app f a) ≡ ok tt
    tyEq : T ≡ inst cod a

app-open : ∀ {n} k σ (rs : RecSt n) (Γ : Ctx n) m hd f a {T u}
  → infer′ k σ rs Γ (app f a) m hd ≡ ok (T , u)
  → AppGo k σ rs Γ m hd f a T u
app-open k σ rs Γ m hd f a eq with infer′ k σ rs Γ f m true in heq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (ft , fu) with viewPi k σ ft in peq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (affine , A , B) with check k σ rs Γ m a A in aeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok au with appUses σ m f fu au
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok _ with checkRec m hd rs (app f a) in req
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with ok-inj eq
... | refl = record
  { qty = affine ; dom = A ; cod = B ; ft = ft ; fu = fu ; au = au
  ; hdEq = heq ; piEq = peq ; argEq = aeq ; recEq = req ; tyEq = refl }
app-open k σ rs Γ m hd f a eq | ok (ft , fu) | ok (reuse , A , B) with isData k σ A
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok true with check k σ rs Γ m a A in aeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok au with appUses σ m f fu au
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok _ with checkRec m hd rs (app f a) in req
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with ok-inj eq
... | refl = record
  { qty = reuse ; dom = A ; cod = B ; ft = ft ; fu = fu ; au = au
  ; hdEq = heq ; piEq = peq ; argEq = aeq ; recEq = req ; tyEq = refl }
app-open k σ rs Γ m hd f a eq | ok (ft , fu) | ok (reuse , A , B) | ok false with isCopy k σ A
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok false = ⊥-elim (fail≢ok eq)
... | ok true with check k σ rs Γ m a A in aeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok au with appUses σ m f fu (scaleω au)
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok _ with checkRec m hd rs (app f a) in req
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with ok-inj eq
... | refl = record
  { qty = reuse ; dom = A ; cod = B ; ft = ft ; fu = fu ; au = au
  ; hdEq = heq ; piEq = peq ; argEq = aeq ; recEq = req ; tyEq = refl }
app-open k σ rs Γ m hd f a eq | ok (ft , fu) | ok (erased , A , B) with check k σ rs Γ spec a A in aeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok au with eqMode m spec
... | true with checkRec m hd rs (app f a) in req
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with ok-inj eq
... | refl = record
  { qty = erased ; dom = A ; cod = B ; ft = ft ; fu = fu ; au = au
  ; hdEq = heq ; piEq = peq ; argEq = aeq ; recEq = req ; tyEq = refl }
app-open k σ rs Γ m hd f a eq | ok (ft , fu) | ok (erased , A , B) | ok au | false with checkRec m hd rs (app f a) in req
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with ok-inj eq
... | refl = record
  { qty = erased ; dom = A ; cod = B ; ft = ft ; fu = fu ; au = au
  ; hdEq = heq ; piEq = peq ; argEq = aeq ; recEq = req ; tyEq = refl }

record SuGo {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n) (m : Mode)
            (t T : Tm n) (u : UseVec n) : Set where
  field
    w : UseVec n
    cEq : check k σ rs Γ m t nat ≡ ok w
    tyEq : T ≡ nat

su-open : ∀ {n hd} k σ (rs : RecSt n) (Γ : Ctx n) m t {T u}
  → infer′ k σ rs Γ (su t) m hd ≡ ok (T , u)
  → SuGo k σ rs Γ m t T u
su-open k σ rs Γ m t eq with check k σ rs Γ m t nat in ceq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok w with ok-inj eq
... | refl = record { w = w ; cEq = ceq ; tyEq = refl }

record PiGo {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n)
            (q : Qty) (A : Tm n) (B : Tm (suc n)) (T : Tm n) (u : UseVec n) : Set where
  field
    tyA : checkTy k σ rs Γ A ≡ ok tt
    w : UseVec (suc n)
    bdB : check k σ (extRec rs false false) (ext Γ q A) spec B typ ≡ ok w
    tyEq : T ≡ typ

pi-open : ∀ {n} k σ (rs : RecSt n) (Γ : Ctx n) q A B {T u} hd
  → infer′ k σ rs Γ (pi q A B) spec hd ≡ ok (T , u)
  → PiGo k σ rs Γ q A B T u
pi-open k σ rs Γ q A B hd eq with checkTy k σ rs Γ A in teq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with check k σ (extRec rs false false) (ext Γ q A) spec B typ in beq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok w with ok-inj eq
... | refl = record { tyA = teq ; w = w ; bdB = beq ; tyEq = refl }

record TyGo {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n)
            (q : Qty) (A : Tm n) (B : Tm (suc n)) : Set where
  field
    dom : checkTy k σ rs Γ A ≡ ok tt
    cod : checkTy k σ (extRec rs false false) (ext Γ q A) B ≡ ok tt

ty-open : ∀ {n} k σ (rs : RecSt n) (Γ : Ctx n) q A B
  → checkTy k σ rs Γ (pi q A B) ≡ ok tt
  → TyGo k σ rs Γ q A B
ty-open k σ rs Γ q A B eq with checkTy k σ rs Γ A in deq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with checkTy k σ (extRec rs false false) (ext Γ q A) B in ceq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt = record { dom = deq ; cod = ceq }

record LamInf {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n) (m : Mode)
              (q : Qty) (A : Tm n) (t : Tm (suc n)) (T : Tm n) (u : UseVec n) : Set where
  field
    B : Tm (suc n)
    uses : UseVec (suc n)
    tyA : checkTy k σ rs Γ A ≡ ok tt
    infEq : infer k σ (extRec rs false false) (ext Γ q A) m t ≡ ok (B , uses)
    tyEq : T ≡ pi q A B

lam-open : ∀ {n} k σ (rs : RecSt n) (Γ : Ctx n) m q A t {T u} hd
  → infer′ k σ rs Γ (lam q A t) m hd ≡ ok (T , u)
  → LamInf k σ rs Γ m q A t T u
lam-open k σ rs Γ m q A t hd eq with checkTy k σ rs Γ A in teq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with (if eqQty q reuse then isCopy k σ A >>= guard notCopy else ok tt)
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with infer k σ (extRec rs false false) (ext Γ q A) m t in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (B , u₀ Vec.∷ us) with notIvl k σ B
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with checkBound m q u₀
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with ok-inj eq
... | refl = record
  { B = B ; uses = u₀ Vec.∷ us ; tyA = teq ; infEq = ieq ; tyEq = refl }

data LamPath {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n) (m : Mode)
             (q : Qty) (A : Tm n) (t : Tm (suc n)) (T : Tm n) (u : UseVec n) : Set where
  lp-inf : inferConv k σ rs Γ m (lam q A t) T ≡ ok u
         → LamPath k σ rs Γ m q A t T u
  lp-chk : ∀ {q′ A′ B w}
         → viewPi k σ T ≡ ok (q′ , A′ , B)
         → checkTy k σ rs Γ A ≡ ok tt
         → check′ k σ (lamRec rs) (ext Γ q A′) m t B ≡ ok w
         → LamPath k σ rs Γ m q A t T u

lam-path : ∀ {n u} k σ (rs : RecSt n) (Γ : Ctx n) m q A t T
  → check′ k σ rs Γ m (lam q A t) T ≡ ok u
  → LamPath k σ rs Γ m q A t T u
lam-path k σ rs Γ m q A t T eq with viewPi k σ T in veq
lam-path k σ rs Γ m q A t T eq | fail _ = lp-inf eq
lam-path k σ rs Γ m q A t T eq | ok (q′ , A′ , B) with eqQty q q′
... | false = ⊥-elim (fail≢ok eq)
... | true with checkTy k σ rs Γ A in teq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with conv k σ A A′
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with (if eqQty q reuse then isCopy k σ A′ >>= guard notCopy else ok tt)
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with notIvl k σ B
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with check′ k σ (lamRec rs) (ext Γ q A′) m t B in beq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (u₀ Vec.∷ us) with checkBound m q u₀
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with ok-inj eq
... | refl = lp-chk veq teq beq

record AnnGo {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n) (m : Mode)
             (e A T : Tm n) (u : UseVec n) : Set where
  field
    tyA : checkTy k σ rs Γ A ≡ ok tt
    w : UseVec n
    bdE : check k σ rs Γ m e A ≡ ok w
    tyEq : T ≡ A

ann-open : ∀ {n} k σ (rs : RecSt n) (Γ : Ctx n) m e A {T u} hd
  → infer′ k σ rs Γ (ann e A) m hd ≡ ok (T , u)
  → AnnGo k σ rs Γ m e A T u
ann-open k σ rs Γ m e A hd eq with checkTy k σ rs Γ A in teq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with check k σ rs Γ m e A in ceq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok w with ok-inj eq
... | refl = record { tyA = teq ; w = w ; bdE = ceq ; tyEq = refl }

record DefGo {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (m : Mode) (hd : Bool)
             (i : ℕ) (T : Tm n) (u : UseVec n) : Set where
  field
    d : Def
    selfEq : selfApplied m hd rs i ≡ ok tt
    lk : lookupDef σ i ≡ ok d
    tyEq : T ≡ closed {n} (Def.dtype d)

def-open : ∀ {n} k σ (rs : RecSt n) (Γ : Ctx n) m hd i {T u}
  → infer′ k σ rs Γ (def i) m hd ≡ ok (T , u)
  → DefGo k σ rs m hd i T u
def-open {n} k σ rs Γ m hd i eq with selfApplied m hd rs i in seq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with lookupDef σ i in leq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok d with allowedDef (Def.dmode d) m
... | false = ⊥-elim (fail≢ok eq)
... | true with eqMode m run
... | false with ok-inj eq
... | refl = record { d = d ; selfEq = seq ; lk = leq ; tyEq = refl }
def-open {n} k σ rs Γ m hd i eq | ok tt | ok d | true | true with isRunType k σ (closed {n} (Def.dtype d))
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok false = ⊥-elim (fail≢ok eq)
... | ok true with ok-inj eq
... | refl = record { d = d ; selfEq = seq ; lk = leq ; tyEq = refl }

record NatGo {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n) (m : Mode)
             (e : Tm n) (P : Tm (suc n)) (z : Tm n) (s : Tm (suc n))
             (T : Tm n) (u : UseVec n) : Set where
  field
    eu : UseVec n
    eEq : check k σ rs Γ m e nat ≡ ok eu
    pEq : checkTy k σ (extRec rs false false) (ext Γ affine nat) P ≡ ok tt
    zu : UseVec n
    zEq : check k σ rs Γ m z (inst P ze) ≡ ok zu
    suv : UseVec (suc n)
    sEq : check k σ (extRec rs (scrutOk rs e) (scrutOk rs e))
               (ext Γ (predQty Γ e) nat) m s (motSuc P) ≡ ok suv
    tyEq : T ≡ inst P e

nat-open : ∀ {n} k σ (rs : RecSt n) (Γ : Ctx n) m e P z s {T u} hd
  → infer′ k σ rs Γ (mNat e P z s) m hd ≡ ok (T , u)
  → NatGo k σ rs Γ m e P z s T u
nat-open k σ rs Γ m e P z s hd eq with check k σ rs Γ m e nat in eeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok eu with checkTy k σ (extRec rs false false) (ext Γ affine nat) P in peq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with check k σ rs Γ m z (inst P ze) in zeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok zu with check k σ (extRec rs (scrutOk rs e) (scrutOk rs e))
                 (ext Γ (predQty Γ e) nat) m s (motSuc P) in seq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (u₀ Vec.∷ sus) with checkBound m (predQty Γ e) u₀
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with combine m eu (combineAlt m zu sus)
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok _ with ok-inj eq
... | refl = record
  { eu = eu ; eEq = eeq ; pEq = peq ; zu = zu ; zEq = zeq
  ; suv = u₀ Vec.∷ sus ; sEq = seq ; tyEq = refl }

record EmpGo {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n) (m : Mode)
             (e : Tm n) (P : Tm (suc n)) (T : Tm n) (u : UseVec n) : Set where
  field
    eu : UseVec n
    eEq : check k σ rs Γ m e empty ≡ ok eu
    pEq : checkTy k σ (extRec rs false false) (ext Γ affine empty) P ≡ ok tt
    tyEq : T ≡ inst P e

mEmp-open : ∀ {n} k σ (rs : RecSt n) (Γ : Ctx n) m e P {T u} hd
  → infer′ k σ rs Γ (mEmp e P) m hd ≡ ok (T , u)
  → EmpGo k σ rs Γ m e P T u
mEmp-open k σ rs Γ m e P hd eq with check k σ rs Γ m e empty in eeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok eu with checkTy k σ (extRec rs false false) (ext Γ affine empty) P in peq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with ok-inj eq
... | refl = record { eu = eu ; eEq = eeq ; pEq = peq ; tyEq = refl }

record UnitGo {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n) (m : Mode)
              (e : Tm n) (P : Tm (suc n)) (v : Tm n) (T : Tm n) (u : UseVec n) : Set where
  field
    eu : UseVec n
    eEq : check k σ rs Γ m e unit ≡ ok eu
    pEq : checkTy k σ (extRec rs false false) (ext Γ affine unit) P ≡ ok tt
    vu : UseVec n
    vEq : check k σ rs Γ m v (inst P one) ≡ ok vu
    tyEq : T ≡ inst P e

mUnit-open : ∀ {n} k σ (rs : RecSt n) (Γ : Ctx n) m e P v {T u} hd
  → infer′ k σ rs Γ (mUnit e P v) m hd ≡ ok (T , u)
  → UnitGo k σ rs Γ m e P v T u
mUnit-open k σ rs Γ m e P v hd eq with check k σ rs Γ m e unit in eeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok eu with checkTy k σ (extRec rs false false) (ext Γ affine unit) P in peq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with check k σ rs Γ m v (inst P one) in veq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok vu with combine m eu vu
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok _ with ok-inj eq
... | refl = record { eu = eu ; eEq = eeq ; pEq = peq ; vu = vu ; vEq = veq ; tyEq = refl }

record IdtGo {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n)
             (A a b T : Tm n) (u : UseVec n) : Set where
  field
    tyA : checkTy k σ rs Γ A ≡ ok tt
    au : UseVec n
    aEq : check k σ rs Γ spec a A ≡ ok au
    bu : UseVec n
    bEq : check k σ rs Γ spec b A ≡ ok bu
    tyEq : T ≡ typ

idt-open : ∀ {n} k σ (rs : RecSt n) (Γ : Ctx n) A a b {T u} hd
  → infer′ k σ rs Γ (idt A a b) spec hd ≡ ok (T , u)
  → IdtGo k σ rs Γ A a b T u
idt-open k σ rs Γ A a b hd eq with checkTy k σ rs Γ A in teq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with floatIdOk k σ A
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with check k σ rs Γ spec a A in aeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok au with check k σ rs Γ spec b A in beq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok bu with ok-inj eq
... | refl = record { tyA = teq ; au = au ; aEq = aeq ; bu = bu ; bEq = beq ; tyEq = refl }

record RwtGo {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n) (m : Mode)
             (e : Tm n) (P : Tm (suc n)) (t T : Tm n) (u : UseVec n) : Set where
  field
    et : Tm n
    eu : UseVec n
    A  : Tm n
    l  : Tm n
    r  : Tm n
    tu : UseVec n
    eEq : infer k σ rs Γ (rwtMode m) e ≡ ok (et , eu)
    idEq : viewId k σ et ≡ ok (A , l , r)
    pEq : checkTy k σ (extRec rs false false) (ext Γ affine A) P ≡ ok tt
    tEq : check k σ rs Γ m t (inst P r) ≡ ok tu
    tyEq : T ≡ inst P l

rwt-open : ∀ {n} k σ (rs : RecSt n) (Γ : Ctx n) m e P t {T u} hd
  → infer′ k σ rs Γ (rwt e P t) m hd ≡ ok (T , u)
  → RwtGo k σ rs Γ m e P t T u
rwt-open k σ rs Γ m e P t hd eq with infer k σ rs Γ (rwtMode m) e in eeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (et , eu) with viewId k σ et in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (A , l , r) with checkTy k σ (extRec rs false false) (ext Γ affine A) P in peq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with check k σ rs Γ m t (inst P r) in teq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tu with ok-inj eq
... | refl = record
  { et = et ; eu = eu ; A = A ; l = l ; r = r ; tu = tu
  ; eEq = eeq ; idEq = ieq ; pEq = peq ; tEq = teq ; tyEq = refl }

record ProdGo {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n)
              (A B T : Tm n) (u : UseVec n) : Set where
  field
    au : UseVec n
    aEq : check k σ rs Γ spec A typ ≡ ok au
    bu : UseVec n
    bEq : check k σ rs Γ spec B typ ≡ ok bu
    tyEq : T ≡ typ

prod-open : ∀ {n} k σ (rs : RecSt n) (Γ : Ctx n) A B {T u} hd
  → infer′ k σ rs Γ (prod A B) spec hd ≡ ok (T , u)
  → ProdGo k σ rs Γ A B T u
prod-open k σ rs Γ A B hd eq with check k σ rs Γ spec A typ in aeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok au with check k σ rs Γ spec B typ in beq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok bu with ok-inj eq
... | refl = record { au = au ; aEq = aeq ; bu = bu ; bEq = beq ; tyEq = refl }

record PairInfGo {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n) (m : Mode)
                 (a b T : Tm n) (u : UseVec n) : Set where
  field
    A : Tm n
    B : Tm n
    au : UseVec n
    bu : UseVec n
    aEq : infer k σ rs Γ m a ≡ ok (A , au)
    bEq : infer k σ rs Γ m b ≡ ok (B , bu)
    tyEq : T ≡ prod A B

pair-inf-open : ∀ {n} k σ (rs : RecSt n) (Γ : Ctx n) m a b {T u} hd
  → infer′ k σ rs Γ (pair a b) m hd ≡ ok (T , u)
  → PairInfGo k σ rs Γ m a b T u
pair-inf-open k σ rs Γ m a b hd eq with infer k σ rs Γ m a in aeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (A , au) with notIvl k σ A
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with infer k σ rs Γ m b in beq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (B , bu) with notIvl k σ B
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with combine m au bu
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok _ with ok-inj eq
... | refl = record { A = A ; B = B ; au = au ; bu = bu ; aEq = aeq ; bEq = beq ; tyEq = refl }

record PairChkGo {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n) (m : Mode)
                 (a b T : Tm n) : Set where
  field
    A : Tm n
    B : Tm n
    au : UseVec n
    bu : UseVec n
    vpEq : viewProd k σ T ≡ ok (A , B)
    aEq : check k σ rs Γ m a A ≡ ok au
    bEq : check k σ rs Γ m b B ≡ ok bu

pair-chk-open : ∀ {n u} k σ (rs : RecSt n) (Γ : Ctx n) m a b T
  → check′ k σ rs Γ m (pair a b) T ≡ ok u
  → PairChkGo k σ rs Γ m a b T
pair-chk-open k σ rs Γ m a b T eq with viewProd k σ T in veq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (A , B) with notIvl k σ A
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with notIvl k σ B
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with check k σ rs Γ m a A in aeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok au with check k σ rs Γ m b B in beq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok bu = record { A = A ; B = B ; au = au ; bu = bu ; vpEq = veq ; aEq = aeq ; bEq = beq }

record LetpInfGo {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n) (m : Mode)
                 (e : Tm n) (t : Tm (suc (suc n))) (T : Tm n) (u : UseVec n) : Set where
  field
    E  : Tm n
    eu : UseVec n
    A  : Tm n
    B  : Tm n
    T′ : Tm (suc (suc n))
    tu : UseVec (suc (suc n))
    C  : Tm n
    eEq  : infer k σ rs Γ m e ≡ ok (E , eu)
    vpEq : viewProd k σ E ≡ ok (A , B)
    tEq  : infer k σ (extRec (extRec rs false false) false false)
                 (ext (ext Γ affine A) affine (wk B)) m t ≡ ok (T′ , tu)
    stEq : strengthen₂ T′ ≡ ok C
    tyEq : T ≡ C

letp-inf-open : ∀ {n} k σ (rs : RecSt n) (Γ : Ctx n) m e t {T u} hd
  → infer′ k σ rs Γ (letp e t) m hd ≡ ok (T , u)
  → LetpInfGo k σ rs Γ m e t T u
letp-inf-open k σ rs Γ m e t hd eq with infer k σ rs Γ m e in eeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (E , eu) with viewProd k σ E in veq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (A , B) with infer k σ (extRec (extRec rs false false) false false)
                            (ext (ext Γ affine A) affine (wk B)) m t in teq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T′ , ub Vec.∷ ua Vec.∷ tus) with strengthen₂ T′ in seq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok C with checkBound m affine ub
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with checkBound m affine ua
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with combine m eu tus
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok _ with ok-inj eq
... | refl = record
  { E = E ; eu = eu ; A = A ; B = B ; T′ = T′ ; tu = ub Vec.∷ ua Vec.∷ tus ; C = C
  ; eEq = eeq ; vpEq = veq ; tEq = teq ; stEq = seq ; tyEq = refl }

record LetpChkGo {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n) (m : Mode)
                 (e : Tm n) (t : Tm (suc (suc n))) (T : Tm n) : Set where
  field
    E  : Tm n
    eu : UseVec n
    A  : Tm n
    B  : Tm n
    tu : UseVec (suc (suc n))
    eEq  : infer k σ rs Γ m e ≡ ok (E , eu)
    vpEq : viewProd k σ E ≡ ok (A , B)
    tEq  : check k σ (extRec (extRec rs false false) false false)
                 (ext (ext Γ affine A) affine (wk B)) m t (wk (wk T)) ≡ ok tu

letp-chk-open : ∀ {n u} k σ (rs : RecSt n) (Γ : Ctx n) m e t T
  → check′ k σ rs Γ m (letp e t) T ≡ ok u
  → LetpChkGo k σ rs Γ m e t T
letp-chk-open k σ rs Γ m e t T eq with infer k σ rs Γ m e in eeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (E , eu) with viewProd k σ E in veq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (A , B) with check k σ (extRec (extRec rs false false) false false)
                            (ext (ext Γ affine A) affine (wk B)) m t (wk (wk T)) in teq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (ub Vec.∷ ua Vec.∷ tus) with checkBound m affine ub
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with checkBound m affine ua
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt = record
  { E = E ; eu = eu ; A = A ; B = B ; tu = ub Vec.∷ ua Vec.∷ tus
  ; eEq = eeq ; vpEq = veq ; tEq = teq }

record DataGo {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n) (m : Mode)
              (e : Tm n) (P : Tm (suc n)) (bs : List (Tm n)) (T : Tm n) (u : UseVec n) : Set where
  field
    et : Tm n
    eu : UseVec n
    di : ℕ
    params : List (Tm n)
    idxs : List (Tm n)
    d : DataDecl
    bu : UseVec n
    eEq : infer k σ rs Γ m e ≡ ok (et , eu)
    vdEq : viewData k σ et ≡ ok (di , params , idxs)
    lkEq : lookupData σ di ≡ ok d
    motEq : checkMotive k σ rs Γ di (DataDecl.idxs d) params P ≡ ok tt
    brsEq : checkBranches k σ rs Γ m di (scrutOk rs e) params idxs
              (firstMotLam di (DataDecl.idxs d) params P) zero (DataDecl.ctors d) bs ≡ ok bu
    tyEq : T ≡ appsFrom (firstMotLam di (DataDecl.idxs d) params P) (idxs ++ (e ∷ []))

mdata-open : ∀ {n} k σ (rs : RecSt n) (Γ : Ctx n) m e P ars bs {T u} hd
  → infer′ k σ rs Γ (mData e P ars bs) m hd ≡ ok (T , u)
  → DataGo k σ rs Γ m e P bs T u
mdata-open k σ rs Γ m e P ars bs hd eq with infer k σ rs Γ m e in eeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (et , eu) with viewData k σ et in vdeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (di , params , idxs) with lookupData σ di in lkeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok d with eqNatList ars (ctorFieldArities d)
... | false = ⊥-elim (fail≢ok eq)
... | true with checkMotive k σ rs Γ di (DataDecl.idxs d) params P in moteq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with checkBranches k σ rs Γ m di (scrutOk rs e) params idxs
                   (firstMotLam di (DataDecl.idxs d) params P) zero (DataDecl.ctors d) bs in brseq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok bu with combine m eu bu
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok _ with ok-inj eq
... | refl = record
  { et = et ; eu = eu ; di = di ; params = params ; idxs = idxs ; d = d ; bu = bu
  ; eEq = eeq ; vdEq = vdeq ; lkEq = lkeq ; motEq = moteq ; brsEq = brseq ; tyEq = refl }

record MotGo {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n)
             (di : ℕ) (q : Qty) (T : Tm 0) (rest : List (Qty × Tm 0))
             (params : List (Tm n)) (P : Tm (suc n)) : Set where
  field
    u   : UseVec (suc n)
    cEq : check k σ (extRec rs false false) (ext Γ q (closed T)) spec P
            (motiveTail di (renList fsuc params ++ (var fzero ∷ [])) rest) ≡ ok u

mot-open : ∀ {n} k σ (rs : RecSt n) (Γ : Ctx n) di q T rest params P
  → checkMotive k σ rs Γ di ((q , T) ∷ rest) params P ≡ ok tt
  → MotGo k σ rs Γ di q T rest params P
mot-open k σ rs Γ di q T rest params P eq
  with check k σ (extRec rs false false) (ext Γ q (closed T)) spec P
         (motiveTail di (renList fsuc params ++ (var fzero ∷ [])) rest) in ceq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok u   = record { u = u ; cEq = ceq }

data BrStep {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n) (m : Mode)
            (di : ℕ) (sm : Bool) (params idxs : List (Tm n)) (mot : Tm n)
            (ci : ℕ) (c : Ctor) (cs : List Ctor) (b : Tm n) (bs : List (Tm n)) : Set where
  bs-clash : ∀ {rest u}
           → instParams k σ (closed (Ctor.ctype c)) params ≡ ok rest
           → clashes k σ (nparamsOf σ di) idxs rest ≡ ok true
           → armLams (piCount rest) b ≡ true
           → checkBranches k σ rs Γ m di sm params idxs mot (suc ci) cs bs ≡ ok u
           → BrStep k σ rs Γ m di sm params idxs mot ci c cs b bs
  bs-live  : ∀ {rest u v}
           → instParams k σ (closed (Ctor.ctype c)) params ≡ ok rest
           → checkBr k σ rs Γ m di ci sm rest b mot [] ≡ ok u
           → checkBranches k σ rs Γ m di sm params idxs mot (suc ci) cs bs ≡ ok v
           → BrStep k σ rs Γ m di sm params idxs mot ci c cs b bs

brs-open : ∀ {n u} k σ (rs : RecSt n) (Γ : Ctx n) m di sm params idxs mot ci c cs b bs
  → checkBranches k σ rs Γ m di sm params idxs mot ci (c ∷ cs) (b ∷ bs) ≡ ok u
  → BrStep k σ rs Γ m di sm params idxs mot ci c cs b bs
brs-open k σ rs Γ m di sm params idxs mot ci c cs b bs eq
  with instParams k σ (closed (Ctor.ctype c)) params in ipeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok rest with clashes k σ (nparamsOf σ di) idxs rest in cleq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok true with armLams (piCount rest) b in aleq
...     | false = ⊥-elim (fail≢ok eq)
...     | true  = bs-clash ipeq cleq aleq eq
brs-open k σ rs Γ m di sm params idxs mot ci c cs b bs eq | ok rest | ok false
  with checkBr k σ rs Γ m di ci sm rest b mot [] in breq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok bu with checkBranches k σ rs Γ m di sm params idxs mot (suc ci) cs bs in teq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok bv  = bs-live ipeq breq teq

brs-nil-absurd : ∀ {n u} k σ (rs : RecSt n) (Γ : Ctx n) m di sm params idxs mot ci c cs
  → checkBranches k σ rs Γ m di sm params idxs mot ci (c ∷ cs) [] ≡ ok u → ⊥
brs-nil-absurd k σ rs Γ m di sm params idxs mot ci c cs eq
  with instParams k σ (closed (Ctor.ctype c)) params
... | fail _ = fail≢ok eq
... | ok rest with clashes k σ (nparamsOf σ di) idxs rest
...   | fail _ = fail≢ok eq
...   | ok true  = fail≢ok eq
...   | ok false = fail≢ok eq

data BrCase {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n) (m : Mode)
            (di ci np ar : ℕ) (sm : Bool) (ty br mot : Tm n) (args : List (Tm n)) (u : UseVec n) : Set where
  bc-end : ∀ {as}
         → Spine (dty di) as ty
         → isPi ty ≡ false
         → check k σ rs Γ m br (armGoal di np mot ty args ci) ≡ ok u
         → BrCase k σ rs Γ m di ci np ar sm ty br mot args u
  bc-pi  : ∀ {q A B}
         → ty ≡ pi q A B
         → Frag A → Frag B → Tel di ar B
         → checkBrPi k σ rs Γ m di ci sm q A B br mot args ≡ ok u
         → BrCase k σ rs Γ m di ci np ar sm ty br mot args u

br-case : ∀ {n u} k σ (rs : RecSt n) (Γ : Ctx n) m di ci sm {np ar ty br mot args}
  → Tel di ar ty → Frag ty → nparamsOf σ di ≡ np
  → checkBr k σ rs Γ m di ci sm ty br mot args ≡ ok u
  → BrCase k σ rs Γ m di ci np ar sm ty br mot args u
br-case k σ rs Γ m di ci sm {ty = ty} tl Fty npeq eq with whnf k σ ty in weq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok ty′ with Tel-whnf k σ tl weq
...   | refl with tl | Fty
...     | tel-end sp-[] _ | _ rewrite npeq = bc-end sp-[] refl eq
...     | tel-end (sp-snoc sp) _ | _ rewrite npeq = bc-end (sp-snoc sp) refl eq
...     | tel-pi tl′ | f-pi FA FB = bc-pi refl FA FB tl′ eq

record BrPiGo {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n) (m : Mode)
              (di ci : ℕ) (sm : Bool) (q : Qty) (A : Tm n) (B : Tm (suc n))
              (A′ : Tm n) (t : Tm (suc n)) (mot : Tm n) (args : List (Tm n)) : Set where
  field
    tyEq : checkTy k σ rs Γ A′ ≡ ok tt
    uses : UseVec (suc n)
    brEq : checkBr k σ (extRec rs (sm ∧ isDType di A) (sm ∧ isDType di A))
             (ext Γ q A) m di ci sm B t (wk mot)
             (renList fsuc args ++ (var fzero ∷ [])) ≡ ok uses

brPi-open : ∀ {n u} k σ (rs : RecSt n) (Γ : Ctx n) m di ci sm q A B q′ A′ t mot args
  → checkBrPi k σ rs Γ m di ci sm q A B (lam q′ A′ t) mot args ≡ ok u
  → BrPiGo k σ rs Γ m di ci sm q A B A′ t mot args
brPi-open k σ rs Γ m di ci sm q A B q′ A′ t mot args eq with eqQty q q′
... | false = ⊥-elim (fail≢ok eq)
... | true with checkTy k σ rs Γ A′ in teq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok tt with conv k σ A′ A
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok tt with (if eqQty q reuse then isCopy k σ A >>= guard notCopy else ok tt)
...       | fail _ = ⊥-elim (fail≢ok eq)
...       | ok tt with checkBr k σ (extRec rs (sm ∧ isDType di A) (sm ∧ isDType di A))
                         (ext Γ q A) m di ci sm B t (wk mot)
                         (renList fsuc args ++ (var fzero ∷ [])) in beq
...         | fail _ = ⊥-elim (fail≢ok eq)
...         | ok (u₀ Vec.∷ us) with checkBound m q u₀
...           | fail _ = ⊥-elim (fail≢ok eq)
...           | ok tt = record { tyEq = teq ; uses = u₀ Vec.∷ us ; brEq = beq }

record CtorHeadGo {n} (k : ℕ) (σ : Sig) (di di′ ci : ℕ) (d : DataDecl)
                  (params : List (Tm n)) (R : Tm n) : Set where
  field
    diEq : di ≡ di′
    c    : Ctor
    keq  : lookupCtor d ci ≡ ok c
    ipEq : instParams k σ (closed (Ctor.ctype c)) params ≡ ok R

ctorHead-open : ∀ {n R u} k σ (rs : RecSt n) (Γ : Ctx n) m di d params di′ ci
  → lookupData σ di ≡ ok d
  → inferCtorSpine k σ rs Γ m di params (ctor di′ ci) ≡ ok (R , u)
  → CtorHeadGo k σ di di′ ci d params R
ctorHead-open k σ rs Γ m di d params di′ ci lk eq with di ≡ᵇ di′ in deq
... | false = ⊥-elim (fail≢ok eq)
... | true rewrite lk with lookupCtor d ci in keq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok c with instParams k σ (closed (Ctor.ctype c)) params in ipeq
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok rest with ok-inj eq
...       | refl = record { diEq = ≡ᵇ-≡ di di′ deq ; c = c ; keq = keq ; ipEq = ipeq }

record CtorAppHead {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n) (m : Mode)
                   (di : ℕ) (params : List (Tm n)) (f : Tm n) : Set where
  field
    ty  : Tm n
    fu  : UseVec n
    fEq : inferCtorSpine k σ rs Γ m di params f ≡ ok (ty , fu)

ctorApp-head : ∀ {n R u} k σ (rs : RecSt n) (Γ : Ctx n) m di params f a
  → inferCtorSpine k σ rs Γ m di params (app f a) ≡ ok (R , u)
  → CtorAppHead k σ rs Γ m di params f
ctorApp-head k σ rs Γ m di params f a eq
  with inferCtorSpine k σ rs Γ m di params f in feq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (ty , fu) = record { ty = ty ; fu = fu ; fEq = feq }

record CtorPiGo {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n) (m : Mode)
                (a R : Tm n) : Set where
  field
    qty : Qty
    dom : Tm n
    cod : Tm (suc n)
    domF : Frag dom
    codF : Frag cod
    au : UseVec n
    argEq : check k σ rs Γ (fieldMode qty m) a dom ≡ ok au
    rEq : R ≡ inst cod a

ctorApp-pi : ∀ {n R u} k σ (rs : RecSt n) (Γ : Ctx n) m di params f a ty fu
  → FragSig σ
  → inferCtorSpine k σ rs Γ m di params f ≡ ok (ty , fu)
  → Frag ty
  → inferCtorSpine k σ rs Γ m di params (app f a) ≡ ok (R , u)
  → CtorPiGo k σ rs Γ m a R
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq rewrite feq with whnf k σ ty in weq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok ty′ with whnf-Frag k σ fs Fty weq
...   | f-pi {q = q} {A = A} {B = B} FA FB
        with check k σ rs Γ (fieldMode q m) a A in aeq
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok au with fieldUses k σ q m A au fu
...       | fail _ = ⊥-elim (fail≢ok eq)
...       | ok uses with ok-inj eq
...         | refl = record
              { qty = q ; dom = A ; cod = B ; domF = FA ; codF = FB
              ; au = au ; argEq = aeq ; rEq = refl }
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-var = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-typ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-lam _ _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-app _ _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-nat = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-ze = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-su _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-unit = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-one = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-empty = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-dty = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-ctor = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-mData _ _ _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-mNat _ _ _ _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-mEmp _ _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-mUnit _ _ _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-idt _ _ _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-rfl = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-rwt _ _ _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-def = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-ann _ _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-prod _ _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-pair _ _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-letp _ _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-nu _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-unf _ _ _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-ucons _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-f32ty = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-wbool = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-f32 _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-ivl = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-i0 = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-i1 = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-pathP _ _ _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-plam _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-papp _ _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-coe _ _ _ _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-hcom _ _ _ _ _ _ _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-trunc _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-tinc _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-tsquash _ _ _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-trec _ _ _ _ _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-quot _ _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-qcls _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-qeq _ _ _ _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-qsquash _ _ _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-qind _ _ _ _ _ _ _ = ⊥-elim (fail≢ok eq)
ctorApp-pi k σ rs Γ m di params f a ty fu fs feq Fty eq | ok _ | f-pdiscr _ _ = ⊥-elim (fail≢ok eq)

-- check′ on any non-check-form is checkAgainst on viewData and ctorSpine:
-- either a matching constructor spine checked by inferCtorSpine, or inferConv.
data AgainstPath {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n) (m : Mode)
                 (e T : Tm n) (u : UseVec n) : Set where
  ap-inf  : inferConv k σ rs Γ m e T ≡ ok u
          → AgainstPath k σ rs Γ m e T u
  ap-ctor : ∀ {di params idxs R u′}
          → viewData k σ T ≡ ok (di , params , idxs)
          → inferCtorSpine k σ rs Γ m di params e ≡ ok (R , u′)
          → AgainstPath k σ rs Γ m e T u

against-path : ∀ {n u} k σ (rs : RecSt n) (Γ : Ctx n) m (e T : Tm n)
  → checkAgainst k σ rs Γ m e T (viewData k σ T) (ctorSpine e) ≡ ok u
  → AgainstPath k σ rs Γ m e T u
against-path k σ rs Γ m e T eq with viewData k σ T in veq | ctorSpine e
... | fail _ | _ = ap-inf eq
... | ok _   | nothing = ap-inf eq
... | ok (di , params , idxs) | just (di′ , _ , _) with di ≡ᵇ di′
...   | false = ap-inf eq
...   | true with inferCtorSpine k σ rs Γ m di params e in seq
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok (R , u′) = ap-ctor veq seq

var-done : ∀ {n} k σ (rs : RecSt n) (Γ : Ctx n) m hd {x T u}
  → FragCtx Γ
  → infer′ k σ rs Γ (var x) m hd ≡ ok (T , u)
  → Descends σ m hd rs (var x) × Frag T
var-done k σ rs Γ spec hd {x} FΓ eq with ok-inj eq
... | refl = d-var , FΓ x
var-done k σ rs Γ run hd {x} FΓ eq with qtyOf Γ x
... | erased = ⊥-elim (fail≢ok eq)
... | affine with isRunType k σ (typOf Γ x)
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok false = ⊥-elim (fail≢ok eq)
... | ok true with ok-inj eq
... | refl = d-var , FΓ x
var-done k σ rs Γ run hd {x} FΓ eq | reuse with isRunType k σ (typOf Γ x)
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok false = ⊥-elim (fail≢ok eq)
... | ok true with ok-inj eq
... | refl = d-var , FΓ x
var-done k σ rs Γ evid hd {x} FΓ eq with qtyOf Γ x
... | erased = ⊥-elim (fail≢ok eq)
... | affine with ok-inj eq
... | refl = d-var , FΓ x
var-done k σ rs Γ evid hd {x} FΓ eq | reuse with ok-inj eq
... | refl = d-var , FΓ x

nat-done : ∀ {n k σ Γ hd T u} m (rs : RecSt n)
  → infer′ k σ rs Γ nat m hd ≡ ok (T , u)
  → Descends σ m hd rs nat × Frag T
nat-done run rs eq = ⊥-elim (fail≢ok eq)
nat-done evid rs eq = ⊥-elim (fail≢ok eq)
nat-done spec rs eq with ok-inj eq
... | refl = d-nat , f-typ

unit-done : ∀ {n k σ Γ hd T u} m (rs : RecSt n)
  → infer′ k σ rs Γ unit m hd ≡ ok (T , u)
  → Descends σ m hd rs unit × Frag T
unit-done run rs eq = ⊥-elim (fail≢ok eq)
unit-done evid rs eq = ⊥-elim (fail≢ok eq)
unit-done spec rs eq with ok-inj eq
... | refl = d-unit , f-typ

empty-done : ∀ {n k σ Γ hd T u} m (rs : RecSt n)
  → infer′ k σ rs Γ empty m hd ≡ ok (T , u)
  → Descends σ m hd rs empty × Frag T
empty-done run rs eq = ⊥-elim (fail≢ok eq)
empty-done evid rs eq = ⊥-elim (fail≢ok eq)
empty-done spec rs eq with ok-inj eq
... | refl = d-empty , f-typ

wbool-done : ∀ {n k σ Γ hd T u} m (rs : RecSt n)
  → infer′ k σ rs Γ (word wbool []) m hd ≡ ok (T , u)
  → Descends σ m hd rs (word wbool []) × Frag T
wbool-done run rs eq = ⊥-elim (fail≢ok eq)
wbool-done evid rs eq = ⊥-elim (fail≢ok eq)
wbool-done spec rs eq with ok-inj eq
... | refl = d-wbool , f-typ

typ-done : ∀ {n k σ Γ hd T u} m (rs : RecSt n)
  → infer′ k σ rs Γ typ m hd ≡ ok (T , u)
  → Descends σ m hd rs typ × Frag T
typ-done run rs eq = ⊥-elim (fail≢ok eq)
typ-done evid rs eq = ⊥-elim (fail≢ok eq)
typ-done spec rs eq = ⊥-elim (fail≢ok eq)

ze-done : ∀ {n k σ Γ m hd T u} (rs : RecSt n)
  → infer′ k σ rs Γ ze m hd ≡ ok (T , u)
  → Descends σ m hd rs ze × Frag T
ze-done rs eq with ok-inj eq
... | refl = d-ze , f-nat

one-done : ∀ {n k σ Γ m hd T u} (rs : RecSt n)
  → infer′ k σ rs Γ one m hd ≡ ok (T , u)
  → Descends σ m hd rs one × Frag T
one-done rs eq with ok-inj eq
... | refl = d-one , f-unit

dty-done : ∀ {n k σ Γ hd T u} m (rs : RecSt n) i
  → FragSig σ
  → infer′ k σ rs Γ (dty i) m hd ≡ ok (T , u)
  → Descends σ m hd rs (dty i) × Frag T
dty-done run rs i fs eq = ⊥-elim (fail≢ok eq)
dty-done evid rs i fs eq = ⊥-elim (fail≢ok eq)
dty-done {σ = σ} spec rs i fs eq with lookupData σ i in lkeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok d with ok-inj eq
... | refl = d-dty , Frag-dtyType (DataDecl.pqtys d) (proj₁ (FragSig.datas fs i d lkeq))

ctor-done : ∀ {n k σ Γ m hd T u} (rs : RecSt n) di ci
  → infer′ k σ rs Γ (ctor di ci) m hd ≡ ok (T , u)
  → Descends σ m hd rs (ctor di ci) × Frag T
ctor-done {n} {k} {σ} rs di ci eq with lookupData σ di
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok d with nparams d ≡ᵇ zero
... | false = ⊥-elim (fail≢ok eq)
... | true with nidxs d ≡ᵇ zero
... | false = ⊥-elim (fail≢ok eq)
... | true with lookupCtor d ci
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok c with conv k σ (closed {n} (Ctor.ctype c)) (dty di)
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with ok-inj eq
... | refl = d-ctor , f-dty

-- An infer′ equation, with the pair already split. >>=-ok does not
-- do this once infer′ has reduced to ok or to a bind.
record InfEq {n} (k : ℕ) (σ : Sig) (rs : RecSt n) (Γ : Ctx n)
             (m : Mode) (hd : Bool) (t : Tm n) : Set where
  constructor got
  field
    ty  : Tm n
    fu  : UseVec n
    ieq : infer′ k σ rs Γ t m hd ≡ ok (ty , fu)

-- inferConv is infer′ at hd false, then convert. The term stays
-- abstract here, so the bind does not reduce before the split.
inferEq : ∀ {n u} k σ (rs : RecSt n) (Γ : Ctx n) m e T
  → inferConv k σ rs Γ m e T ≡ ok u
  → InfEq k σ rs Γ m false e
inferEq k σ rs Γ m e T eq with infer′ k σ rs Γ e m false in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (B , fu) = got B fu ieq

-- checkTy of Type and of Π is not the "infer, then convert" clause.
isTyForm : ∀ {n} → Tm n → Bool
isTyForm typ        = true
isTyForm (pi _ _ _) = true
isTyForm _          = false

-- checkTy of anything but Type and Π is the infer-then-convert clause.
-- The equality is stated on a concrete constructor, where both sides
-- reduce. The inversion stays on an abstract term: a with on infer′ of
-- a concrete su, λ, or application sees a bind, not ok or fail.
checkTy-elab : ∀ {n} {t : Tm n} k σ (rs : RecSt n) (Γ : Ctx n)
  → isTyForm t ≡ false → InWalk t
  → checkTy k σ rs Γ t
    ≡ (infer′ k σ rs Γ t spec false >>= λ (T , _) → conv k σ T typ)
checkTy-elab k σ rs Γ _ iw-var = refl
checkTy-elab k σ rs Γ _ iw-ze = refl
checkTy-elab k σ rs Γ _ (iw-su _) = refl
checkTy-elab k σ rs Γ _ iw-nat = refl
checkTy-elab k σ rs Γ _ iw-one = refl
checkTy-elab k σ rs Γ _ iw-unit = refl
checkTy-elab k σ rs Γ _ iw-empty = refl
checkTy-elab k σ rs Γ _ iw-wbool = refl
checkTy-elab _ _ _ _ p iw-typ = ⊥-elim (true≢false p)
checkTy-elab _ _ _ _ p (iw-pi _ _) = ⊥-elim (true≢false p)
checkTy-elab k σ rs Γ _ (iw-lam _ _) = refl
checkTy-elab k σ rs Γ _ (iw-app _ _) = refl
checkTy-elab k σ rs Γ _ (iw-ann _ _) = refl
checkTy-elab k σ rs Γ _ iw-def = refl
checkTy-elab k σ rs Γ _ (iw-mNat _ _ _ _) = refl
checkTy-elab k σ rs Γ _ (iw-mEmp _ _) = refl
checkTy-elab k σ rs Γ _ (iw-mUnit _ _ _) = refl
checkTy-elab k σ rs Γ _ iw-dty = refl
checkTy-elab k σ rs Γ _ iw-ctor = refl
checkTy-elab k σ rs Γ _ (iw-mData _ _ _) = refl
checkTy-elab k σ rs Γ _ (iw-idt _ _ _) = refl
checkTy-elab k σ rs Γ _ iw-rfl = refl
checkTy-elab k σ rs Γ _ (iw-rwt _ _ _) = refl
checkTy-elab k σ rs Γ _ (iw-prod _ _) = refl
checkTy-elab k σ rs Γ _ (iw-pair _ _) = refl
checkTy-elab k σ rs Γ _ (iw-letp _ _) = refl

elabGo : ∀ {n} {t : Tm n} k σ (rs : RecSt n) (Γ : Ctx n)
  → (infer′ k σ rs Γ t spec false >>= λ (T , _) → conv k σ T typ) ≡ ok tt
  → InfEq k σ rs Γ spec false t
elabGo {t = t} k σ rs Γ e with infer′ k σ rs Γ t spec false in ieq
... | fail _ = ⊥-elim (fail≢ok e)
... | ok (T , fu) with conv k σ T typ
... | fail _ = ⊥-elim (fail≢ok e)
... | ok _ = got T fu ieq

chainTy : ∀ {n} {t : Tm n} k σ (rs : RecSt n) (Γ : Ctx n)
  → isTyForm t ≡ false → InWalk t
  → checkTy k σ rs Γ t ≡ ok tt
  → InfEq k σ rs Γ spec false t
chainTy {t = t} k σ rs Γ p iw eq =
  elabGo k σ rs Γ (subst (λ z → z ≡ ok tt) (checkTy-elab k σ rs Γ p iw) eq)

------------------------------------------------------------------------
-- The walker. Structural on InWalk and InWalkL. Frag of an inferred
-- type is returned so viewPi / viewId / viewProd / viewData have a
-- fragment witness. The expected type of a checked subterm is a
-- parameter.
------------------------------------------------------------------------

mutual
  fromInf : ∀ {n} {t : Tm n} {T u} k σ (rs : RecSt n) (Γ : Ctx n) m hd
    → FragSig σ → FragCtx Γ → (iw : InWalk t)
    → (hasMData iw ≡ true → CtorTels σ) → Frag t
    → infer′ k σ rs Γ t m hd ≡ ok (T , u)
    → Descends σ m hd rs t × Frag T

  fromAt : ∀ {n} {e : Tm n} {T u} k σ (rs : RecSt n) (Γ : Ctx n) m
    → FragSig σ → FragCtx Γ → (iw : InWalk e)
    → (hasMData iw ≡ true → CtorTels σ) → Frag e → Frag T
    → check′ k σ rs Γ m e T ≡ ok u
    → At σ m rs e T

  fromTy : ∀ {n} {t : Tm n} k σ (rs : RecSt n) (Γ : Ctx n)
    → FragSig σ → FragCtx Γ → (iw : InWalk t)
    → (hasMData iw ≡ true → CtorTels σ) → Frag t
    → checkTy k σ rs Γ t ≡ ok tt
    → Descends σ spec false rs t

  fromLam : ∀ {n} {q A t T u} k σ (rs : RecSt n) (Γ : Ctx n) m
    → FragSig σ → FragCtx Γ
    → (iw : InWalk (lam q A t))
    → (hasMData iw ≡ true → CtorTels σ) → Frag (lam q A t) → Frag T
    → LamPath k σ rs Γ m q A t T u
    → At σ m rs (lam q A t) T

  fromAgainst : ∀ {n} {e : Tm n} {T u} k σ (rs : RecSt n) (Γ : Ctx n) m
    → FragSig σ → FragCtx Γ → (iw : InWalk e)
    → (hasMData iw ≡ true → CtorTels σ) → Frag e → Frag T
    → isCheckForm e ≡ false
    → AgainstPath k σ rs Γ m e T u
    → At σ m rs e T

  fromCtorSpine : ∀ {n} {e : Tm n} {di params R u} k σ (rs : RecSt n) (Γ : Ctx n) m hd d
    → FragSig σ → FragCtx Γ → FragL params → lookupData σ di ≡ ok d
    → (iw : InWalk e) → (hasMData iw ≡ true → CtorTels σ) → Frag e
    → inferCtorSpine k σ rs Γ m di params e ≡ ok (R , u)
    → Descends σ m hd rs e × Frag R
      × (∃ λ ci → ∃ λ as → Spine (ctor di ci) as e)

  fromMot : ∀ {n} {di ixs params P} k σ (rs : RecSt n) (Γ : Ctx n)
    → GoodSig σ → FragCtx Γ → FragL params → FragIdxs ixs
    → (iwP : InWalk P) → Frag P
    → checkMotive k σ rs Γ di ixs params P ≡ ok tt
    → Mot σ rs di ixs params P

  fromBrs : ∀ {n} {di sm params idxs mot ci cs bs u} k σ (rs : RecSt n) (Γ : Ctx n) m d
    → GoodSig σ → FragCtx Γ → lookupData σ di ≡ ok d
    → FragL params → FragL idxs → Frag mot
    → CtorsOk di (nparams d + nidxs d) cs
    → (iwbs : InWalkL bs) → FragL bs
    → checkBranches k σ rs Γ m di sm params idxs mot ci cs bs ≡ ok u
    → Brs σ m rs di sm (nparams d) params idxs mot ci cs bs

  fromBrsStep : ∀ {n} {di sm params idxs mot ci c cs b bs} k σ (rs : RecSt n) (Γ : Ctx n) m d
    → GoodSig σ → FragCtx Γ → lookupData σ di ≡ ok d
    → FragL params → FragL idxs → Frag mot
    → Frag (Ctor.ctype c) → Tel di (nparams d + nidxs d) (Ctor.ctype c)
    → CtorsOk di (nparams d + nidxs d) cs
    → (iwb : InWalk b) → Frag b → (iwbs : InWalkL bs) → FragL bs
    → BrStep k σ rs Γ m di sm params idxs mot ci c cs b bs
    → Brs σ m rs di sm (nparams d) params idxs mot ci (c ∷ cs) (b ∷ bs)

  fromArm : ∀ {n} {di ci sm ty br mot args u} k σ (rs : RecSt n) (Γ : Ctx n) m d
    → GoodSig σ → FragCtx Γ → lookupData σ di ≡ ok d
    → Tel di (nparams d + nidxs d) ty → Frag ty → Frag mot → FragL args
    → (iwb : InWalk br) → Frag br
    → checkBr k σ rs Γ m di ci sm ty br mot args ≡ ok u
    → Arm σ m rs di sm (nparams d) ci mot ty br args

  fromArmCase : ∀ {n} {di ci sm ty br mot args u} k σ (rs : RecSt n) (Γ : Ctx n) m d
    → GoodSig σ → FragCtx Γ → lookupData σ di ≡ ok d
    → Frag ty → Frag mot → FragL args
    → (iwb : InWalk br) → Frag br
    → BrCase k σ rs Γ m di ci (nparams d) (nparams d + nidxs d) sm ty br mot args u
    → Arm σ m rs di sm (nparams d) ci mot ty br args

  fromArmPi : ∀ {n} {di ci sm q A B br mot args u} k σ (rs : RecSt n) (Γ : Ctx n) m d
    → GoodSig σ → FragCtx Γ → lookupData σ di ≡ ok d
    → Frag A → Frag B → Tel di (nparams d + nidxs d) B → Frag mot → FragL args
    → (iwb : InWalk br) → Frag br
    → checkBrPi k σ rs Γ m di ci sm q A B br mot args ≡ ok u
    → Arm σ m rs di sm (nparams d) ci mot (pi q A B) br args

  fromInf {t = var x} k σ rs Γ m hd fs FΓ (iw-var {x = x}) _ f-var eq =
    var-done k σ rs Γ m hd FΓ eq
  fromInf {t = ze} {T = T} {u = u} k σ rs Γ m hd fs FΓ iw-ze _ f-ze eq =
    ze-done {k = k} {σ = σ} {Γ = Γ} {m = m} {hd = hd} {T = T} {u = u} rs eq
  fromInf {t = su t} k σ rs Γ m hd fs FΓ (iw-su iw) tels (f-su Ft) eq =
    let o = su-open {hd = hd} k σ rs Γ m t eq
    in d-su (fromAt k σ (clearNext rs) Γ m fs FΓ iw tels Ft f-nat (SuGo.cEq o))
     , subst Frag (sym (SuGo.tyEq o)) f-nat
  fromInf {t = nat} {T = T} {u = u} k σ rs Γ m hd fs FΓ iw-nat _ f-nat eq =
    nat-done {k = k} {σ = σ} {Γ = Γ} {hd = hd} {T = T} {u = u} m rs eq
  fromInf {t = one} {T = T} {u = u} k σ rs Γ m hd fs FΓ iw-one _ f-one eq =
    one-done {k = k} {σ = σ} {Γ = Γ} {m = m} {hd = hd} {T = T} {u = u} rs eq
  fromInf k σ rs Γ m hd fs FΓ iw-unit _ f-unit eq = unit-done m rs eq
  fromInf k σ rs Γ m hd fs FΓ iw-empty _ f-empty eq = empty-done m rs eq
  fromInf k σ rs Γ m hd fs FΓ iw-wbool _ f-wbool eq = wbool-done m rs eq
  fromInf k σ rs Γ m hd fs FΓ iw-typ _ f-typ eq = typ-done m rs eq
  fromInf k σ rs Γ run hd fs FΓ (iw-pi _ _) _ _ eq = ⊥-elim (fail≢ok eq)
  fromInf k σ rs Γ evid hd fs FΓ (iw-pi _ _) _ _ eq = ⊥-elim (fail≢ok eq)
  fromInf {t = pi q A B} k σ rs Γ spec hd fs FΓ (iw-pi iwA iwB) tels (f-pi FA FB) eq =
    let o = pi-open k σ rs Γ q A B hd eq
    in d-pi (fromTy k σ rs Γ fs FΓ iwA (tl₁ tels) FA (PiGo.tyA o))
            (fromAt k σ (extRec rs false false) (ext Γ q A) spec fs (FragCtx-ext FΓ FA)
                    iwB (tl₂ tels) FB f-typ (PiGo.bdB o))
     , subst Frag (sym (PiGo.tyEq o)) f-typ
  fromInf {t = lam q A t} k σ rs Γ m hd fs FΓ (iw-lam iwA iwt) tels (f-lam FA Ft) eq =
    let o = lam-open k σ rs Γ m q A t hd eq
        body = fromInf k σ (extRec rs false false) (ext Γ q A) m false fs (FragCtx-ext FΓ FA)
                       iwt (tl₂ tels) Ft (LamInf.infEq o)
    in d-lam (fromTy k σ rs Γ fs FΓ iwA (tl₁ tels) FA (LamInf.tyA o)) (proj₁ body)
     , subst Frag (sym (LamInf.tyEq o)) (f-pi FA (proj₂ body))
  fromInf {t = app f a} k σ rs Γ m hd fs FΓ (iw-app iwf iwa) tels (f-app Ff Fa) eq =
    let o = app-open k σ rs Γ m hd f a eq
        head = fromInf k σ rs Γ m true fs FΓ iwf (tl₁ tels) Ff (AppGo.hdEq o)
        domF = proj₁ (viewPi-Frag k σ fs (proj₂ head) (AppGo.piEq o))
        codF = proj₂ (viewPi-Frag k σ fs (proj₂ head) (AppGo.piEq o))
    in d-app (checkRec-sound m hd rs (app f a) (AppGo.recEq o))
             (proj₁ head)
             (fromAt k σ (clearNext rs) Γ (fieldMode (AppGo.qty o) m) fs FΓ iwa (tl₂ tels) Fa domF (AppGo.argEq o))
     , subst Frag (sym (AppGo.tyEq o)) (Frag-inst codF Fa)
  fromInf {t = ann e A} k σ rs Γ m hd fs FΓ (iw-ann iwe iwA) tels (f-ann Fe FA) eq =
    let o = ann-open k σ rs Γ m e A hd eq
    in d-ann (fromTy k σ rs Γ fs FΓ iwA (tl₂ tels) FA (AnnGo.tyA o))
             (fromAt k σ (clearNext rs) Γ m fs FΓ iwe (tl₁ tels) Fe FA (AnnGo.bdE o))
     , subst Frag (sym (AnnGo.tyEq o)) FA
  fromInf {n} {t = def i} k σ rs Γ m hd fs FΓ iw-def _ f-def eq =
    let o = def-open k σ rs Γ m hd i eq
    in d-def (selfApplied-sound m hd rs i (DefGo.selfEq o))
     , subst Frag (sym (DefGo.tyEq o))
         (Frag-closed (proj₁ (FragSig.defs fs i (DefGo.d o) (DefGo.lk o))))
  fromInf {t = mNat e P z s} k σ rs Γ m hd fs FΓ (iw-mNat iwe iwP iwz iws) tels (f-mNat Fe FP Fz Fs) eq =
    let o = nat-open k σ rs Γ m e P z s hd eq
    in d-mNat (fromAt k σ (clearNext rs) Γ m fs FΓ iwe (tl₁ tels) Fe f-nat (NatGo.eEq o))
              (fromTy k σ (extRec rs false false) (ext Γ affine nat) fs (FragCtx-ext FΓ f-nat)
                      iwP (tl₄₂ {a = hasMData iwe} {c = hasMData iwz} {d = hasMData iws} tels) FP (NatGo.pEq o))
              (fromAt k σ (clearNext rs) Γ m fs FΓ iwz (tl₄₃ {a = hasMData iwe} {b = hasMData iwP} {d = hasMData iws} tels) Fz (Frag-inst FP f-ze) (NatGo.zEq o))
              (fromAt k σ (extRec rs (scrutOk rs e) (scrutOk rs e))
                      (ext Γ (predQty Γ e) nat) m fs (FragCtx-ext FΓ f-nat)
                      iws (tl₄₄ {a = hasMData iwe} {b = hasMData iwP} {c = hasMData iwz} tels) Fs (Frag-motSuc FP) (NatGo.sEq o))
     , subst Frag (sym (NatGo.tyEq o)) (Frag-inst FP Fe)
  fromInf {t = mEmp e P} k σ rs Γ m hd fs FΓ (iw-mEmp iwe iwP) tels (f-mEmp Fe FP) eq =
    let o = mEmp-open k σ rs Γ m e P hd eq
    in d-mEmp (fromAt k σ (clearNext rs) Γ m fs FΓ iwe (tl₁ tels) Fe f-empty (EmpGo.eEq o))
              (fromTy k σ (extRec rs false false) (ext Γ affine empty) fs (FragCtx-ext FΓ f-empty)
                      iwP (tl₂ {a = hasMData iwe} tels) FP (EmpGo.pEq o))
     , subst Frag (sym (EmpGo.tyEq o)) (Frag-inst FP Fe)
  fromInf {t = mUnit e P v} k σ rs Γ m hd fs FΓ (iw-mUnit iwe iwP iwv) tels (f-mUnit Fe FP Fv) eq =
    let o = mUnit-open k σ rs Γ m e P v hd eq
    in d-mUnit (fromAt k σ (clearNext rs) Γ m fs FΓ iwe (tl₁ tels) Fe f-unit (UnitGo.eEq o))
               (fromTy k σ (extRec rs false false) (ext Γ affine unit) fs (FragCtx-ext FΓ f-unit)
                       iwP (tl₃₂ {a = hasMData iwe} {c = hasMData iwv} tels) FP (UnitGo.pEq o))
               (fromAt k σ (clearNext rs) Γ m fs FΓ iwv (tl₃₃ {a = hasMData iwe} {b = hasMData iwP} tels) Fv (Frag-inst FP f-one) (UnitGo.vEq o))
     , subst Frag (sym (UnitGo.tyEq o)) (Frag-inst FP Fe)
  fromInf {t = dty i} k σ rs Γ m hd fs FΓ iw-dty _ f-dty eq =
    dty-done m rs i fs eq
  fromInf {t = ctor di ci} {T = T} {u = u} k σ rs Γ m hd fs FΓ iw-ctor _ f-ctor eq =
    ctor-done {k = k} {σ = σ} {Γ = Γ} {m = m} {hd = hd} {T = T} {u = u} rs di ci eq
  fromInf {t = mData e P ars bs} k σ rs Γ m hd fs FΓ (iw-mData iwe iwP iwbs) tels (f-mData Fe FP Fbs) eq =
    let o = mdata-open k σ rs Γ m e P ars bs hd eq
        ct = tels refl
        G = record { frag = fs ; tel = ct }
        er = fromInf k σ rs Γ m false fs FΓ iwe (λ _ → ct) Fe (DataGo.eEq o)
        T′ , d′ , args , wheq , _ , sp , _ , peq , ieq = viewData-sound k σ (DataGo.vdEq o)
        Fargs = proj₂ (Frag-Spine sp (whnf-Frag k σ fs (proj₂ er) wheq))
        Fps   = subst FragL (sym peq) (FragL-take (nparams d′) Fargs)
        Fis   = subst FragL (sym ieq) (FragL-drop (nparams d′) Fargs)
        Fixs  = proj₁ (FragSig.datas fs (DataGo.di o) (DataGo.d o) (DataGo.lkEq o))
        Fmot  = firstMotLam-Frag (DataGo.di o) (DataGo.params o) P Fps Fixs FP
    in d-mData (DataGo.lkEq o)
               (proj₁ er)
               (fromMot k σ rs Γ G FΓ Fps Fixs iwP FP (DataGo.motEq o))
               (fromBrs k σ rs Γ m (DataGo.d o) G FΓ (DataGo.lkEq o) Fps Fis Fmot
                        (ctorsOk G (DataGo.lkEq o)) iwbs Fbs (DataGo.brsEq o))
     , subst Frag (sym (DataGo.tyEq o)) (Frag-appsFrom Fmot (FragL-++ Fis (fl-∷ Fe fl-[])))
  fromInf k σ rs Γ run hd fs FΓ (iw-idt _ _ _) _ _ eq = ⊥-elim (fail≢ok eq)
  fromInf k σ rs Γ evid hd fs FΓ (iw-idt _ _ _) _ _ eq = ⊥-elim (fail≢ok eq)
  fromInf {t = idt A a b} k σ rs Γ spec hd fs FΓ (iw-idt iwA iwa iwb) tels (f-idt FA Fa Fb) eq =
    let o = idt-open k σ rs Γ A a b hd eq
    in d-idt (fromTy k σ rs Γ fs FΓ iwA (tl₁ tels) FA (IdtGo.tyA o))
             (fromAt k σ (clearNext rs) Γ spec fs FΓ iwa (tl₃₂ {a = hasMData iwA} {c = hasMData iwb} tels) Fa FA (IdtGo.aEq o))
             (fromAt k σ (clearNext rs) Γ spec fs FΓ iwb (tl₃₃ {a = hasMData iwA} {b = hasMData iwa} tels) Fb FA (IdtGo.bEq o))
     , subst Frag (sym (IdtGo.tyEq o)) f-typ
  fromInf k σ rs Γ m hd fs FΓ iw-rfl _ f-rfl eq = ⊥-elim (fail≢ok eq)
  fromInf {t = rwt e P t} k σ rs Γ m hd fs FΓ (iw-rwt iwe iwP iwt) tels (f-rwt Fe FP Ft) eq =
    let o = rwt-open k σ rs Γ m e P t hd eq
        er = fromInf k σ rs Γ (rwtMode m) false fs FΓ iwe (tl₁ tels) Fe (RwtGo.eEq o)
        FA , Fl , Fr = viewId-Frag k σ fs (proj₂ er) (RwtGo.idEq o)
    in d-rwt (proj₁ er)
             (fromTy k σ (extRec rs false false) (ext Γ affine (RwtGo.A o)) fs (FragCtx-ext FΓ FA)
                     iwP (tl₃₂ {a = hasMData iwe} {c = hasMData iwt} tels) FP (RwtGo.pEq o))
             (fromAt k σ (clearNext rs) Γ m fs FΓ iwt (tl₃₃ {a = hasMData iwe} {b = hasMData iwP} tels) Ft (Frag-inst FP Fr) (RwtGo.tEq o))
     , subst Frag (sym (RwtGo.tyEq o)) (Frag-inst FP Fl)
  fromInf k σ rs Γ run hd fs FΓ (iw-prod _ _) _ _ eq = ⊥-elim (fail≢ok eq)
  fromInf k σ rs Γ evid hd fs FΓ (iw-prod _ _) _ _ eq = ⊥-elim (fail≢ok eq)
  fromInf {t = prod A B} k σ rs Γ spec hd fs FΓ (iw-prod iwA iwB) tels (f-prod FA FB) eq =
    let o = prod-open k σ rs Γ A B hd eq
    in d-prod (fromAt k σ (clearNext rs) Γ spec fs FΓ iwA (tl₁ tels) FA f-typ (ProdGo.aEq o))
              (fromAt k σ (clearNext rs) Γ spec fs FΓ iwB (tl₂ tels) FB f-typ (ProdGo.bEq o))
     , subst Frag (sym (ProdGo.tyEq o)) f-typ
  fromInf {t = pair a b} k σ rs Γ m hd fs FΓ (iw-pair iwa iwb) tels (f-pair Fa Fb) eq =
    let o = pair-inf-open k σ rs Γ m a b hd eq
        ar = fromInf k σ rs Γ m false fs FΓ iwa (tl₁ tels) Fa (PairInfGo.aEq o)
        br = fromInf k σ rs Γ m false fs FΓ iwb (tl₂ tels) Fb (PairInfGo.bEq o)
    in d-pair (proj₁ ar) (proj₁ br)
     , subst Frag (sym (PairInfGo.tyEq o)) (f-prod (proj₂ ar) (proj₂ br))
  fromInf {t = letp e t} k σ rs Γ m hd fs FΓ (iw-letp iwe iwt) tels (f-letp Fe Ft) eq =
    let o = letp-inf-open k σ rs Γ m e t hd eq
        er = fromInf k σ rs Γ m false fs FΓ iwe (tl₁ tels) Fe (LetpInfGo.eEq o)
        FA , FB = viewProd-Frag k σ fs (proj₂ er) (LetpInfGo.vpEq o)
        FΓ′ = FragCtx-ext (FragCtx-ext FΓ FA) (Frag-wk FB)
        tr = fromInf k σ (extRec (extRec rs false false) false false)
                     (ext (ext Γ affine (LetpInfGo.A o)) affine (wk (LetpInfGo.B o)))
                     m false fs FΓ′ iwt (tl₂ tels) Ft (LetpInfGo.tEq o)
        FC = Frag-unren fsuc (LetpInfGo.C o)
               (Frag-unren fsuc (wk (LetpInfGo.C o))
                 (subst Frag (strengthen₂-sound (LetpInfGo.T′ o) (LetpInfGo.stEq o)) (proj₂ tr)))
    in d-letp (proj₁ er) (proj₁ tr)
     , subst Frag (sym (LetpInfGo.tyEq o)) FC

  fromAt {e = lam q A t} {T = T} k σ rs Γ m fs FΓ iw@(iw-lam _ _) tels Fe FT eq =
    fromLam k σ rs Γ m fs FΓ iw tels Fe FT (lam-path k σ rs Γ m q A t T eq)
  fromAt k σ rs Γ m fs FΓ iw-rfl _ _ _ _ = at-rfl
  fromAt {e = pair a b} {T = T} k σ rs Γ m fs FΓ (iw-pair iwa iwb) tels (f-pair Fa Fb) FT eq =
    let o = pair-chk-open k σ rs Γ m a b T eq
        FA , FB = viewProd-Frag k σ fs FT (PairChkGo.vpEq o)
    in at-pair (viewProd-≈ k σ fs FT (PairChkGo.vpEq o))
               (fromAt k σ (clearNext rs) Γ m fs FΓ iwa (tl₁ tels) Fa FA (PairChkGo.aEq o))
               (fromAt k σ (clearNext rs) Γ m fs FΓ iwb (tl₂ tels) Fb FB (PairChkGo.bEq o))
  fromAt {e = letp e t} {T = T} k σ rs Γ m fs FΓ (iw-letp iwe iwt) tels (f-letp Fe Ft) FT eq =
    let o = letp-chk-open k σ rs Γ m e t T eq
        er = fromInf k σ rs Γ m false fs FΓ iwe (tl₁ tels) Fe (LetpChkGo.eEq o)
        FA , FB = viewProd-Frag k σ fs (proj₂ er) (LetpChkGo.vpEq o)
        FΓ′ = FragCtx-ext (FragCtx-ext FΓ FA) (Frag-wk FB)
    in at-letp (proj₁ er)
               (fromAt k σ (extRec (extRec rs false false) false false)
                       (ext (ext Γ affine (LetpChkGo.A o)) affine (wk (LetpChkGo.B o)))
                       m fs FΓ′ iwt (tl₂ tels) Ft (Frag-wk (Frag-wk FT)) (LetpChkGo.tEq o))
  fromAt k σ rs Γ m fs FΓ iw@iw-var tels Fe FT eq =
    fromAgainst k σ rs Γ m fs FΓ iw tels Fe FT refl (against-path k σ rs Γ m _ _ eq)
  fromAt k σ rs Γ m fs FΓ iw@iw-ze tels Fe FT eq =
    fromAgainst k σ rs Γ m fs FΓ iw tels Fe FT refl (against-path k σ rs Γ m _ _ eq)
  fromAt k σ rs Γ m fs FΓ iw@(iw-su _) tels Fe FT eq =
    fromAgainst k σ rs Γ m fs FΓ iw tels Fe FT refl (against-path k σ rs Γ m _ _ eq)
  fromAt k σ rs Γ m fs FΓ iw@iw-nat tels Fe FT eq =
    fromAgainst k σ rs Γ m fs FΓ iw tels Fe FT refl (against-path k σ rs Γ m _ _ eq)
  fromAt k σ rs Γ m fs FΓ iw@iw-one tels Fe FT eq =
    fromAgainst k σ rs Γ m fs FΓ iw tels Fe FT refl (against-path k σ rs Γ m _ _ eq)
  fromAt k σ rs Γ m fs FΓ iw@iw-unit tels Fe FT eq =
    fromAgainst k σ rs Γ m fs FΓ iw tels Fe FT refl (against-path k σ rs Γ m _ _ eq)
  fromAt k σ rs Γ m fs FΓ iw@iw-empty tels Fe FT eq =
    fromAgainst k σ rs Γ m fs FΓ iw tels Fe FT refl (against-path k σ rs Γ m _ _ eq)
  fromAt k σ rs Γ m fs FΓ iw@iw-wbool tels Fe FT eq =
    fromAgainst k σ rs Γ m fs FΓ iw tels Fe FT refl (against-path k σ rs Γ m _ _ eq)
  fromAt k σ rs Γ m fs FΓ iw@iw-typ tels Fe FT eq =
    fromAgainst k σ rs Γ m fs FΓ iw tels Fe FT refl (against-path k σ rs Γ m _ _ eq)
  fromAt k σ rs Γ m fs FΓ iw@(iw-pi _ _) tels Fe FT eq =
    fromAgainst k σ rs Γ m fs FΓ iw tels Fe FT refl (against-path k σ rs Γ m _ _ eq)
  fromAt k σ rs Γ m fs FΓ iw@(iw-app _ _) tels Fe FT eq =
    fromAgainst k σ rs Γ m fs FΓ iw tels Fe FT refl (against-path k σ rs Γ m _ _ eq)
  fromAt k σ rs Γ m fs FΓ iw@(iw-ann _ _) tels Fe FT eq =
    fromAgainst k σ rs Γ m fs FΓ iw tels Fe FT refl (against-path k σ rs Γ m _ _ eq)
  fromAt k σ rs Γ m fs FΓ iw@iw-def tels Fe FT eq =
    fromAgainst k σ rs Γ m fs FΓ iw tels Fe FT refl (against-path k σ rs Γ m _ _ eq)
  fromAt k σ rs Γ m fs FΓ iw@(iw-mNat _ _ _ _) tels Fe FT eq =
    fromAgainst k σ rs Γ m fs FΓ iw tels Fe FT refl (against-path k σ rs Γ m _ _ eq)
  fromAt k σ rs Γ m fs FΓ iw@(iw-mEmp _ _) tels Fe FT eq =
    fromAgainst k σ rs Γ m fs FΓ iw tels Fe FT refl (against-path k σ rs Γ m _ _ eq)
  fromAt k σ rs Γ m fs FΓ iw@(iw-mUnit _ _ _) tels Fe FT eq =
    fromAgainst k σ rs Γ m fs FΓ iw tels Fe FT refl (against-path k σ rs Γ m _ _ eq)
  fromAt k σ rs Γ m fs FΓ iw@iw-dty tels Fe FT eq =
    fromAgainst k σ rs Γ m fs FΓ iw tels Fe FT refl (against-path k σ rs Γ m _ _ eq)
  fromAt k σ rs Γ m fs FΓ iw@iw-ctor tels Fe FT eq =
    fromAgainst k σ rs Γ m fs FΓ iw tels Fe FT refl (against-path k σ rs Γ m _ _ eq)
  fromAt k σ rs Γ m fs FΓ iw@(iw-mData _ _ _) tels Fe FT eq =
    fromAgainst k σ rs Γ m fs FΓ iw tels Fe FT refl (against-path k σ rs Γ m _ _ eq)
  fromAt k σ rs Γ m fs FΓ iw@(iw-idt _ _ _) tels Fe FT eq =
    fromAgainst k σ rs Γ m fs FΓ iw tels Fe FT refl (against-path k σ rs Γ m _ _ eq)
  fromAt k σ rs Γ m fs FΓ iw@(iw-rwt _ _ _) tels Fe FT eq =
    fromAgainst k σ rs Γ m fs FΓ iw tels Fe FT refl (against-path k σ rs Γ m _ _ eq)
  fromAt k σ rs Γ m fs FΓ iw@(iw-prod _ _) tels Fe FT eq =
    fromAgainst k σ rs Γ m fs FΓ iw tels Fe FT refl (against-path k σ rs Γ m _ _ eq)

  fromTy k σ rs Γ fs FΓ iw-typ _ _ _ = d-typ
  fromTy {t = pi q A B} k σ rs Γ fs FΓ (iw-pi iwA iwB) tels (f-pi FA FB) eq =
    let o = ty-open k σ rs Γ q A B eq
    in d-knd (fromTy k σ rs Γ fs FΓ iwA (tl₁ tels) FA (TyGo.dom o))
             (fromTy k σ (extRec rs false false) (ext Γ q A) fs (FragCtx-ext FΓ FA)
                     iwB (tl₂ tels) FB (TyGo.cod o))
  fromTy k σ rs Γ fs FΓ iw@iw-var tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@iw-ze tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@(iw-su _) tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@iw-nat tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@iw-one tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@iw-unit tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@iw-empty tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@iw-wbool tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@(iw-lam _ _) tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@(iw-app _ _) tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@(iw-ann _ _) tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@iw-def tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@(iw-mNat _ _ _ _) tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@(iw-mEmp _ _) tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@(iw-mUnit _ _ _) tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@iw-dty tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@iw-ctor tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@(iw-mData _ _ _) tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@(iw-idt _ _ _) tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@iw-rfl tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@(iw-rwt _ _ _) tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@(iw-prod _ _) tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@(iw-pair _ _) tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@(iw-letp _ _) tels ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw tels ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))

  fromLam {q = q} {A = A} {t = t} {T = T} k σ rs Γ m fs FΓ iw@(iw-lam _ _) tels Fe FT (lp-inf cv) =
    at-lam-conv (proj₁ (fromInf k σ rs Γ m false fs FΓ iw tels Fe
                          (InfEq.ieq (inferEq k σ rs Γ m (lam q A t) T cv))))
  fromLam {q = q} k σ rs Γ m fs FΓ (iw-lam iwA iwt) tels (f-lam FA Ft) FT (lp-chk {A′ = A′} {B = B} veq teq beq) =
    let FA′ = proj₁ (viewPi-Frag k σ fs FT veq)
        FB  = proj₂ (viewPi-Frag k σ fs FT veq)
    in at-lam (viewPi-≈ k σ fs FT veq)
              (fromTy k σ rs Γ fs FΓ iwA (tl₁ tels) FA teq)
              (fromAt k σ (lamRec rs) (ext Γ q A′) m fs (FragCtx-ext FΓ FA′) iwt (tl₂ tels) Ft FB beq)

  fromAgainst {e = e} {T = T} k σ rs Γ m fs FΓ iw tels Fe FT p (ap-inf cv) =
    at-else p (proj₁ (fromInf k σ rs Γ m false fs FΓ iw tels Fe
                        (InfEq.ieq (inferEq k σ rs Γ m e T cv))))
  fromAgainst k σ rs Γ m fs FΓ iw tels Fe FT p (ap-ctor veq seq) =
    let T′ , d , args , wheq , lk , sp , _ , peq , _ = viewData-sound k σ veq
        Fargs = proj₂ (Frag-Spine sp (whnf-Frag k σ fs FT wheq))
        Fps   = subst FragL (sym peq) (FragL-take (nparams d) Fargs)
    in at-else p (proj₁ (fromCtorSpine k σ rs Γ m false d fs FΓ Fps lk iw tels Fe seq))

  fromCtorSpine {di = di} {params = params} k σ rs Γ m hd d fs FΓ Fps lk (iw-ctor {di = di′} {ci = ci}) _ f-ctor eq
    with ctorHead-open k σ rs Γ m di d params di′ ci lk eq
  ... | record { diEq = refl ; c = c ; keq = keq ; ipEq = ipeq } =
    let Fc = Frag-closed (FragCtors-lookup (proj₂ (FragSig.datas fs di d lk)) keq)
        Frest = instParams-Frag k σ fs Fc Fps ipeq
    in d-ctor , Frest , ci , [] , sp-[]
  fromCtorSpine {di = di} {params = params} k σ rs Γ m hd d fs FΓ Fps lk (iw-app {f = f} {a = a} iwf iwa) tels (f-app Ff Fa) eq =
    let h = ctorApp-head k σ rs Γ m di params f a eq
        df , Fty , ci , as , sp =
          fromCtorSpine k σ rs Γ m true d fs FΓ Fps lk iwf (tl₁ tels) Ff (CtorAppHead.fEq h)
        p = ctorApp-pi k σ rs Γ m di params f a
                       (CtorAppHead.ty h) (CtorAppHead.fu h) fs (CtorAppHead.fEq h) Fty eq
        sp′ = sp-snoc sp
        da = fromAt k σ (clearNext rs) Γ (fieldMode (CtorPiGo.qty p) m) fs FΓ iwa (tl₂ tels) Fa (CtorPiGo.domF p) (CtorPiGo.argEq p)
    in d-app (ctorCallOk m hd rs sp′) df da
     , subst Frag (sym (CtorPiGo.rEq p)) (Frag-inst (CtorPiGo.codF p) Fa)
     , ci , as ++ (a ∷ []) , sp′
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk iw-var _ _ eq = ⊥-elim (fail≢ok eq)
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk iw-ze _ _ eq = ⊥-elim (fail≢ok eq)
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk (iw-su _) _ _ eq = ⊥-elim (fail≢ok eq)
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk iw-nat _ _ eq = ⊥-elim (fail≢ok eq)
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk iw-one _ _ eq = ⊥-elim (fail≢ok eq)
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk iw-unit _ _ eq = ⊥-elim (fail≢ok eq)
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk iw-empty _ _ eq = ⊥-elim (fail≢ok eq)
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk iw-wbool _ _ eq = ⊥-elim (fail≢ok eq)
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk iw-typ _ _ eq = ⊥-elim (fail≢ok eq)
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk (iw-pi _ _) _ _ eq = ⊥-elim (fail≢ok eq)
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk (iw-lam _ _) _ _ eq = ⊥-elim (fail≢ok eq)
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk (iw-ann _ _) _ _ eq = ⊥-elim (fail≢ok eq)
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk iw-def _ _ eq = ⊥-elim (fail≢ok eq)
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk (iw-mNat _ _ _ _) _ _ eq = ⊥-elim (fail≢ok eq)
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk (iw-mEmp _ _) _ _ eq = ⊥-elim (fail≢ok eq)
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk (iw-mUnit _ _ _) _ _ eq = ⊥-elim (fail≢ok eq)
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk iw-dty _ _ eq = ⊥-elim (fail≢ok eq)
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk (iw-mData _ _ _) _ _ eq = ⊥-elim (fail≢ok eq)
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk (iw-idt _ _ _) _ _ eq = ⊥-elim (fail≢ok eq)
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk iw-rfl _ _ eq = ⊥-elim (fail≢ok eq)
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk (iw-rwt _ _ _) _ _ eq = ⊥-elim (fail≢ok eq)
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk (iw-prod _ _) _ _ eq = ⊥-elim (fail≢ok eq)
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk (iw-pair _ _) _ _ eq = ⊥-elim (fail≢ok eq)
  fromCtorSpine k σ rs Γ m hd d fs FΓ Fps lk (iw-letp _ _) _ _ eq = ⊥-elim (fail≢ok eq)

  fromMot {di = di} {params = params} k σ rs Γ G FΓ Fps fi-[] iwP FP eq =
    mot-[] (fromTy k σ (extRec rs false false) (ext Γ affine (appsFrom (dty di) params))
                   (GoodSig.frag G) (FragCtx-ext FΓ (Frag-appsFrom f-dty Fps)) iwP (λ _ → GoodSig.tel G) FP eq)
  fromMot {di = di} {params = params} {P = P} k σ rs Γ G FΓ Fps (fi-∷ {q = q} {T = T} {ixs = rest} FT Frest) iwP FP eq =
    let o = mot-open k σ rs Γ di q T rest params P eq
    in mot-∷ (fromAt k σ (extRec rs false false) (ext Γ q (closed T)) spec
                     (GoodSig.frag G) (FragCtx-ext FΓ (Frag-closed FT)) iwP (λ _ → GoodSig.tel G) FP
                     (Frag-motiveTail di (FragL-++ (FragL-ren fsuc Fps) (fl-∷ f-var fl-[])) Frest)
                     (MotGo.cEq o))

  fromBrs k σ rs Γ m d G FΓ lk Fps Fis Fmot co-[] iwl-[] fl-[] eq = brs-[]
  fromBrs k σ rs Γ m d G FΓ lk Fps Fis Fmot co-[] (iwl-∷ _ _) _ eq = ⊥-elim (fail≢ok eq)
  fromBrs {di = di} {sm = sm} {params = params} {idxs = idxs} {mot = mot} {ci = ci}
          k σ rs Γ m d G FΓ lk Fps Fis Fmot (co-∷ {c = c} {cs = cs} _ _ _) iwl-[] fl-[] eq =
    ⊥-elim (brs-nil-absurd k σ rs Γ m di sm params idxs mot ci c cs eq)
  fromBrs {di = di} {sm = sm} {params = params} {idxs = idxs} {mot = mot} {ci = ci}
          k σ rs Γ m d G FΓ lk Fps Fis Fmot (co-∷ {c = c} {cs = cs} Fc tlc rest) (iwl-∷ {t = b} {ts = bs} iwb iwbs) (fl-∷ Fb Fbs) eq =
    fromBrsStep k σ rs Γ m d G FΓ lk Fps Fis Fmot Fc tlc rest iwb Fb iwbs Fbs
      (brs-open k σ rs Γ m di sm params idxs mot ci c cs b bs eq)

  fromBrsStep {di = di} {idxs = is} k σ rs Γ m d G FΓ lk Fps Fis Fmot Fc tlc rest iwb Fb iwbs Fbs (bs-clash {rest = rt} ipeq cleq aleq teq) =
    let fs = GoodSig.frag G
        itel , Frest , tlR = instParams-tel k σ fs (Frag-closed Fc) Fps (Tel-ren fromZero tlc) ipeq
        clEq′ = subst (λ np → clashes k σ np is rt ≡ ok true) (nparamsOf-ok {σ = σ} {i = di} lk) cleq
        cl = subst (λ xs → Clash σ (nparams d) xs rt) (renList-id is)
                   (clashes-sound k σ (λ x → x) fs Fis Frest tlR clEq′)
    in brs-clash itel cl aleq
         (fromBrs k σ rs Γ m d G FΓ lk Fps Fis Fmot rest iwbs Fbs teq)
  fromBrsStep k σ rs Γ m d G FΓ lk Fps Fis Fmot Fc tlc rest iwb Fb iwbs Fbs (bs-live ipeq breq teq) =
    let fs = GoodSig.frag G
        itel , Frest , tlR = instParams-tel k σ fs (Frag-closed Fc) Fps (Tel-ren fromZero tlc) ipeq
    in brs-live itel
         (fromArm k σ rs Γ m d G FΓ lk tlR Frest Fmot fl-[] iwb Fb breq)
         (fromBrs k σ rs Γ m d G FΓ lk Fps Fis Fmot rest iwbs Fbs teq)

  fromArm {di = di} {ci = ci} {sm = sm} k σ rs Γ m d G FΓ lk tl Fty Fmot Fargs iwb Fb eq =
    fromArmCase k σ rs Γ m d G FΓ lk Fty Fmot Fargs iwb Fb
      (br-case k σ rs Γ m di ci sm tl Fty (nparamsOf-ok {σ = σ} {i = di} lk) eq)

  fromArmCase {di = di} {ci = ci} k σ rs Γ m d G FΓ lk Fty Fmot Fargs iwb Fb (bc-end sp ip ceq) =
    aw-end ip (fromAt k σ (clearNext rs) Γ m (GoodSig.frag G) FΓ iwb (λ _ → GoodSig.tel G) Fb
                      (Frag-armGoal {di = di} {np = nparams d} {ci = ci} sp Fty Fmot Fargs) ceq)
  fromArmCase k σ rs Γ m d G FΓ lk Fty Fmot Fargs iwb Fb (bc-pi refl FA FB tl′ peq) =
    fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs iwb Fb peq

  fromArmPi {di = di} {ci = ci} {sm = sm} {q = q} {A = A} {B = B} {mot = mot} {args = args}
            k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs (iw-lam {q = q′} {A = A′} {t = t} iwA′ iwt) (f-lam FA′ Ft) eq =
    let o = brPi-open k σ rs Γ m di ci sm q A B q′ A′ t mot args eq
    in aw-pi (fromTy k σ rs Γ (GoodSig.frag G) FΓ iwA′ (λ _ → GoodSig.tel G) FA′ (BrPiGo.tyEq o))
             (fromArm k σ (extRec rs (sm ∧ isDType di A) (sm ∧ isDType di A)) (ext Γ q A)
                      m d G (FragCtx-ext FΓ FA) lk tl′ FB (Frag-wk Fmot)
                      (FragL-++ (FragL-ren fsuc Fargs) (fl-∷ f-var fl-[]))
                      iwt Ft (BrPiGo.brEq o))
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs iw-var _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs iw-ze _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs (iw-su _) _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs iw-nat _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs iw-one _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs iw-unit _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs iw-empty _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs iw-wbool _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs iw-typ _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs (iw-pi _ _) _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs (iw-app _ _) _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs (iw-ann _ _) _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs iw-def _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs (iw-mNat _ _ _ _) _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs (iw-mEmp _ _) _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs (iw-mUnit _ _ _) _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs iw-dty _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs iw-ctor _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs (iw-mData _ _ _) _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs (iw-idt _ _ _) _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs iw-rfl _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs (iw-rwt _ _ _) _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs (iw-prod _ _) _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs (iw-pair _ _) _ eq = ⊥-elim (fail≢ok eq)
  fromArmPi k σ rs Γ m d G FΓ lk FA FB tl′ Fmot Fargs (iw-letp _ _) _ eq = ⊥-elim (fail≢ok eq)

-- One accepted definition whose block is exactly [self] and whose
-- signature is GoodSig. lk is the lookupDef equation the checker
-- produced. The component equality is the caller's; it is not derived
-- from the strongly connected component. The certificate is
-- single-descends: DefDescends and CallsA. GoodSig is used to build
-- the At walk (GoodSig.tel for declared-data matches). callBelowA and
-- calls-wf are not part of it.
accepted-single : ∀ k σ i (d : Def) ps (u : UseVec 0)
  → (lk : lookupDef σ i ≡ ok d)
  → component σ i ≡ i ∷ []
  → (G : GoodSig σ)
  → (iw : InWalk (Def.dbody d))
  → check′ k σ (defRec σ i ps) Vec.[] (Def.dmode d) (Def.dbody d) (Def.dtype d) ≡ ok u
  → Σ (At σ (Def.dmode d) (defRec σ i ps) (Def.dbody d) (Def.dtype d)) λ δ →
      DefDescends σ i × CallsA δ
accepted-single k σ i d ps u lk blk G iw eq =
  δ , single-descends σ i d ps lk blk δ
  where
  FT = proj₁ (FragSig.defs (GoodSig.frag G) i d lk)
  δ  = fromAt k σ (defRec σ i ps) Vec.[] (Def.dmode d)
         (GoodSig.frag G) nilCtx iw (λ _ → GoodSig.tel G) (inWalk-Frag iw) FT eq

-- Outside mData (hasMData iw ≡ false, covering #417's fragment plus
-- constructor spines, dty, ctor, mEmp, mUnit, nullary WBool, products,
-- pairs, letp, identity, and rewrite), FragSig alone suffices:
-- GoodSig.tel is not consulted.
accepted-single-frag : ∀ k σ i (d : Def) ps (u : UseVec 0)
  → (lk : lookupDef σ i ≡ ok d)
  → component σ i ≡ i ∷ []
  → (fs : FragSig σ)
  → (iw : InWalk (Def.dbody d))
  → hasMData iw ≡ false
  → check′ k σ (defRec σ i ps) Vec.[] (Def.dmode d) (Def.dbody d) (Def.dtype d) ≡ ok u
  → Σ (At σ (Def.dmode d) (defRec σ i ps) (Def.dbody d) (Def.dtype d)) λ δ →
      DefDescends σ i × CallsA δ
accepted-single-frag k σ i d ps u lk blk fs iw noMD eq =
  δ , single-descends σ i d ps lk blk δ
  where
  FT = proj₁ (FragSig.defs fs i d lk)
  δ  = fromAt k σ (defRec σ i ps) Vec.[] (Def.dmode d)
         fs nilCtx iw (λ md → ⊥-elim (false≢true (trans (sym noMD) md))) (inWalk-Frag iw) FT eq

------------------------------------------------------------------------
-- GoodSig.tel is necessary once mData is in InWalk. In nonTelSig, Data 0
-- has one constructor whose type is def 1, and def 1 unfolds in whnf to
-- Π (_ : D0) → D0 (checkDatas rejects Data 0, so GoodSig fails, while
-- FragSig holds). check at defRec accepts def 0 with component [0],
-- unfolding def 1 in checkBr and marking the field variable in
-- RecSt.smaller, whereas Arm on def 1 can only take aw-end (whose At
-- enters lam via lamRec, leaving smaller false on the recursive call).
------------------------------------------------------------------------

private
  nonTelBody : Tm 0
  nonTelBody =
    lam affine (dty 0)
      (mData (var fzero) nat (0 ∷ [])
        (lam affine (dty 0) (app (def 0) (var fzero)) ∷ []))

  nonTelDef0 : Def
  nonTelDef0 = mkDef "step" run (pi affine (dty 0) nat) nonTelBody

  nonTelDef1 : Def
  nonTelDef1 = mkDef "WrapTy" spec typ (pi affine (dty 0) (dty 0))

  nonTelData : DataDecl
  nonTelData = mkData "Box" [] [] (mkCtor "wrap" (def 1) ∷ [])

  nonTelSig : Sig
  nonTelSig = mkSig (nonTelData ∷ []) (nonTelDef0 ∷ nonTelDef1 ∷ [])

  nonTel-frag : FragSig nonTelSig
  FragSig.defs nonTel-frag zero .nonTelDef0 refl =
    f-pi f-dty f-nat
    , f-lam f-dty (f-mData f-var f-nat (fl-∷ (f-lam f-dty (f-app f-def f-var)) fl-[]))
  FragSig.defs nonTel-frag (suc zero) .nonTelDef1 refl = f-typ , f-pi f-dty f-dty
  FragSig.defs nonTel-frag (suc (suc _)) _ ()
  FragSig.datas nonTel-frag zero .nonTelData refl = fi-[] , fc-∷ f-def fc-[]
  FragSig.datas nonTel-frag (suc _) _ ()

  nil-not-snoc : ∀ {σ m n} (as : List (Tm n)) {a} → σ ⊢[ m ] [] ≈L (as ++ (a ∷ [])) → ⊥
  nil-not-snoc [] ()
  nil-not-snoc (_ ∷ _) ()

  no-clash-dty : ∀ {n} {is : List (Tm n)} → Clash nonTelSig 0 is (dty 0) → ⊥
  no-clash-dty (cl-pi c _) = ≈-Spine-shape dh-dty sp-[] h-pi c
  no-clash-dty (cl-end sp-[] _ ())
  no-clash-dty (cl-end (sp-snoc {as = as} sp) c _) =
    nil-not-snoc as (proj₂ (≈-dty-inj sp-[] (sp-snoc sp) c))

  no-clash-def1 : ∀ {n} {is : List (Tm n)} → Clash nonTelSig 0 is (def 1) → ⊥
  no-clash-def1 cl with Clash-≈ (≈-step (⇛-δ {d = nonTelDef1} refl refl)) cl
  ... | cl-end sp c _ = ≈-Spine-shape dh-dty sp h-pi (≈-sym c)
  ... | cl-pi c cl′ = no-clash-dty (Clash-≈ (≈-sym (proj₂ (proj₂ (≈-pi-inj c)))) cl′)

  no-call-lam2 : ∀ (b : Bool) →
    let rs₁ = recst (just 0) (0 ∷ []) nothing (false Vec.∷ Vec.[]) (b Vec.∷ Vec.[]) false (0 ∷ [])
        rs₂ = lamRec rs₁
    in CallOk run false rs₂ (app (def 0) (var fzero)) → ⊥
  no-call-lam2 _ (co-hd ())
  no-call-lam2 _ (co-coind () _)
  no-call-lam2 _ (co-go (hk-out ()))
  no-call-lam2 _ (co-go (hk-ndef ()))
  no-call-lam2 _ (co-go (hk-in _ refl refl (ps-small ())))
  no-call-lam2 _ (co-go (hk-in _ refl refl (ps-early _ ())))

  no-desc-body : ∀ (b : Bool) →
    let rs₁ = recst (just 0) (0 ∷ []) nothing (false Vec.∷ Vec.[]) (b Vec.∷ Vec.[]) false (0 ∷ [])
        rs₂ = lamRec rs₁
    in Descends nonTelSig run false rs₂ (app (def 0) (var fzero)) → ⊥
  no-desc-body b (d-app cok _ _) = no-call-lam2 b cok

  no-at-arm : ∀ (b : Bool) →
    let rs₁ = recst (just 0) (0 ∷ []) nothing (false Vec.∷ Vec.[]) (b Vec.∷ Vec.[]) false (0 ∷ [])
    in ∀ {T} → At nonTelSig run rs₁ (lam affine (dty 0) (app (def 0) (var fzero))) T → ⊥
  no-at-arm _ (at-else () _)
  no-at-arm b (at-lam _ _ (at-else _ d)) = no-desc-body b d
  no-at-arm b (at-lam-conv (d-lam _ d)) = no-desc-body b d

  no-brs : ∀ (b : Bool) →
    let rs₁ = recst (just 0) (0 ∷ []) nothing (false Vec.∷ Vec.[]) (b Vec.∷ Vec.[]) false (0 ∷ [])
    in ∀ {params is mot}
       → Brs nonTelSig run rs₁ 0 b 0 params is mot 0
             (DataDecl.ctors nonTelData)
             (lam affine (dty 0) (app (def 0) (var fzero)) ∷ [])
       → ⊥
  no-brs _ {params = _ ∷ _} (brs-clash () _ _ _)
  no-brs _ {params = []} (brs-clash refl cl _ _) = no-clash-def1 cl
  no-brs _ {params = _ ∷ _} (brs-live () _ _)
  no-brs b {params = []} (brs-live refl (aw-end _ at) _) = no-at-arm b at

  no-desc-mdata : ∀ (b : Bool) →
    let rs₁ = recst (just 0) (0 ∷ []) nothing (false Vec.∷ Vec.[]) (b Vec.∷ Vec.[]) false (0 ∷ [])
    in Descends nonTelSig run false rs₁
         (mData (var fzero) nat (0 ∷ [])
           (lam affine (dty 0) (app (def 0) (var fzero)) ∷ []))
       → ⊥
  no-desc-mdata true  (d-mData {di = zero} refl _ _ brs) = no-brs true brs
  no-desc-mdata false (d-mData {di = zero} refl _ _ brs) = no-brs false brs
  no-desc-mdata _     (d-mData {di = suc _} () _ _ _)

mData-needs-tel :
  ∃ λ σ → ∃ λ (d : Def) →
    (lookupDef σ 0 ≡ ok d)
    × (component σ 0 ≡ 0 ∷ [])
    × FragSig σ
    × InWalk (Def.dbody d)
    × (check′ 20 σ (defRec σ 0 (0 ∷ [])) Vec.[] (Def.dmode d) (Def.dbody d) (Def.dtype d) ≡ ok Vec.[])
    × (At σ (Def.dmode d) (defRec σ 0 (0 ∷ [])) (Def.dbody d) (Def.dtype d) → ⊥)
mData-needs-tel =
  nonTelSig , nonTelDef0
  , refl
  , refl
  , nonTel-frag
  , iw-lam iw-dty (iw-mData iw-var iw-nat (iwl-∷ (iw-lam iw-dty (iw-app iw-def iw-var)) iwl-[]))
  , refl
  , no-top
  where
  no-top : At nonTelSig run (defRec nonTelSig 0 (0 ∷ [])) nonTelBody (pi affine (dty 0) nat) → ⊥
  no-top (at-else () _)
  no-top (at-lam _ _ (at-else _ d)) = no-desc-mdata true d
  no-top (at-lam-conv (d-lam _ d)) = no-desc-mdata false d

------------------------------------------------------------------------
-- Closed end-to-end descent certificates exercising iw-wbool in both
-- binder-type position (fromTy) and checked-term position (fromAt).
------------------------------------------------------------------------

wboolRecTy : Tm 0
wboolRecTy = pi affine nat (pi affine (word wbool []) nat)

wboolRecBody : Tm 0
wboolRecBody =
  lam affine nat
    (lam affine (word wbool [])
      (mNat (var (fsuc fzero)) nat ze
        (app (app (def 0) (var fzero)) (var (fsuc fzero)))))

wboolRecDef : Def
wboolRecDef = mkDef "wboolRec" run wboolRecTy wboolRecBody

wboolRecSig : Sig
wboolRecSig = mkSig [] (wboolRecDef ∷ [])

wboolRec-iw : InWalk wboolRecBody
wboolRec-iw =
  iw-lam iw-nat
    (iw-lam iw-wbool
      (iw-mNat iw-var iw-nat iw-ze
        (iw-app (iw-app iw-def iw-var) iw-var)))

wboolRec-frag : FragSig wboolRecSig
FragSig.defs wboolRec-frag zero .wboolRecDef refl =
  f-pi f-nat (f-pi f-wbool f-nat) , inWalk-Frag wboolRec-iw
FragSig.defs wboolRec-frag (suc _) _ ()
FragSig.datas wboolRec-frag _ _ ()

wboolRec-good : GoodSig wboolRecSig
GoodSig.frag wboolRec-good = wboolRec-frag
GoodSig.tel wboolRec-good _ _ ()

wbool-rec-accepted-frag :
  Σ (At wboolRecSig run (defRec wboolRecSig 0 (0 ∷ [])) wboolRecBody wboolRecTy) λ δ →
    DefDescends wboolRecSig 0 × CallsA δ
wbool-rec-accepted-frag =
  accepted-single-frag 20 wboolRecSig 0 wboolRecDef (0 ∷ []) Vec.[]
    refl refl wboolRec-frag wboolRec-iw refl refl

wbool-rec-accepted :
  Σ (At wboolRecSig run (defRec wboolRecSig 0 (0 ∷ [])) wboolRecBody wboolRecTy) λ δ →
    DefDescends wboolRecSig 0 × CallsA δ
wbool-rec-accepted =
  accepted-single 20 wboolRecSig 0 wboolRecDef (0 ∷ []) Vec.[]
    refl refl wboolRec-good wboolRec-iw refl

wboolFamTy : Tm 0
wboolFamTy = pi affine nat typ

wboolFamBody : Tm 0
wboolFamBody =
  lam affine nat
    (mNat (var fzero) typ (word wbool [])
      (prod (word wbool []) (app (def 0) (var fzero))))

wboolFamDef : Def
wboolFamDef = mkDef "WBoolChain" spec wboolFamTy wboolFamBody

wboolFamSig : Sig
wboolFamSig = mkSig [] (wboolFamDef ∷ [])

wboolFam-iw : InWalk wboolFamBody
wboolFam-iw =
  iw-lam iw-nat
    (iw-mNat iw-var iw-typ iw-wbool
      (iw-prod iw-wbool (iw-app iw-def iw-var)))

wboolFam-frag : FragSig wboolFamSig
FragSig.defs wboolFam-frag zero .wboolFamDef refl =
  f-pi f-nat f-typ , inWalk-Frag wboolFam-iw
FragSig.defs wboolFam-frag (suc _) _ ()
FragSig.datas wboolFam-frag _ _ ()

wbool-tyfam-accepted :
  Σ (At wboolFamSig spec (defRec wboolFamSig 0 (0 ∷ [])) wboolFamBody wboolFamTy) λ δ →
    DefDescends wboolFamSig 0 × CallsA δ
wbool-tyfam-accepted =
  accepted-single-frag 20 wboolFamSig 0 wboolFamDef (0 ∷ []) Vec.[]
    refl refl wboolFam-frag wboolFam-iw refl refl
