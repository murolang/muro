------------------------------------------------------------------------
-- The ⊢ fragment as a predicate on terms: the constructors ⊢ has rules
-- for. ν, unfold, and uncons are in it. I64 and Tensor are outside.
-- F32 scalars are in it as uninterpreted constants, and so is nullary
-- WBool, the type a comparison infers. Other words stay outside.
-- Closed under renaming and substitution, so under everything Check.whnf
-- does to a fragment term over a fragment signature.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.Frag where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Muro.Base
open import Muro.Syntax
open import Muro.Subst
open import Muro.Env
open import Muro.Spine

-- An unfold the step can read: the function is a λ whose body is a
-- pair, or it is the identity and the seed is already a pair.
data UShape {n} : Tm n → Tm n → Set where
  us-pair : ∀ {s q A h t} → UShape s (lam q A (pair h t))
  us-id   : ∀ {a b q A} → UShape (pair a b) (lam q A (var zero))
  -- The step is already the pair uncons reads.
  us-step : ∀ {s h t} → UShape s (pair h t)

-- Fragment unfolds: the λ of a pair, whose uncons wraps, and the pair,
-- whose uncons reads. The identity λ's tail is not one of these.
data FShape {n} : Tm n → Tm n → Set where
  fs-pair : ∀ {s q A h t} → FShape s (lam q A (pair h t))
  fs-step : ∀ {s h t} → FShape s (pair h t)

data Frag {n} : Tm n → Set
data FragL {n} : List (Tm n) → Set

data Frag where
  f-var   : ∀ {x} → Frag (var x)
  f-typ   : Frag typ
  f-pi    : ∀ {q A B} → Frag A → Frag B → Frag (pi q A B)
  f-lam   : ∀ {q A t} → Frag A → Frag t → Frag (lam q A t)
  f-app   : ∀ {f a} → Frag f → Frag a → Frag (app f a)
  f-nat   : Frag nat
  f-ze    : Frag ze
  f-su    : ∀ {t} → Frag t → Frag (su t)
  f-unit  : Frag unit
  f-one   : Frag one
  f-empty : Frag empty
  f-dty   : ∀ {i} → Frag (dty i)
  f-ctor  : ∀ {i j} → Frag (ctor i j)
  f-mData : ∀ {e P ars bs} → Frag e → Frag P → FragL bs → Frag (mData e P ars bs)
  f-mNat  : ∀ {e P z s} → Frag e → Frag P → Frag z → Frag s → Frag (mNat e P z s)
  f-mEmp  : ∀ {e P} → Frag e → Frag P → Frag (mEmp e P)
  f-mUnit : ∀ {e P u} → Frag e → Frag P → Frag u → Frag (mUnit e P u)
  f-idt   : ∀ {A a b} → Frag A → Frag a → Frag b → Frag (idt A a b)
  f-rfl   : Frag rfl
  f-rwt   : ∀ {e P t} → Frag e → Frag P → Frag t → Frag (rwt e P t)
  f-def   : ∀ {i} → Frag (def i)
  f-ann   : ∀ {e A} → Frag e → Frag A → Frag (ann e A)
  f-prod  : ∀ {A B} → Frag A → Frag B → Frag (prod A B)
  f-pair  : ∀ {a b} → Frag a → Frag b → Frag (pair a b)
  f-letp  : ∀ {e t} → Frag e → Frag t → Frag (letp e t)
  f-nu    : ∀ {F} → Frag F → Frag (nu F)
  f-unf   : ∀ {s f} → Frag s → Frag f → FShape s f → Frag (unf s f)
  f-ucons : ∀ {s} → Frag s → Frag (ucons s)
  -- F32 scalars, uninterpreted. Nullary WBool is the comparison type.
  f-f32ty : Frag f32ty
  f-wbool : Frag (word wbool [])
  f-f32   : ∀ {op ts} → FragL ts → Frag (f32 op ts)
  f-ivl   : Frag ivl
  f-i0    : Frag i0
  f-i1    : Frag i1
  f-pathP : ∀ {A a b} → Frag A → Frag a → Frag b → Frag (pathP A a b)
  f-plam  : ∀ {t} → Frag t → Frag (plam t)
  f-papp  : ∀ {p r} → Frag p → Frag r → Frag (papp p r)
  f-coe   : ∀ {r s A e} → Frag r → Frag s → Frag A → Frag e → Frag (coe r s A e)
  f-hcom  : ∀ {r s A x u0 u1 c}
    → Frag r → Frag s → Frag A → Frag x → Frag u0 → Frag u1 → Frag c
    → Frag (hcom r s A x u0 u1 c)
  f-trunc   : ∀ {A} → Frag A → Frag (trunc A)
  f-tinc    : ∀ {a} → Frag a → Frag (tinc a)
  f-tsquash : ∀ {x y r} → Frag x → Frag y → Frag r → Frag (tsquash x y r)
  f-trec    : ∀ {A B h f e} → Frag A → Frag B → Frag h → Frag f → Frag e → Frag (trec A B h f e)
  f-quot    : ∀ {A R} → Frag A → Frag R → Frag (quot A R)
  f-qcls    : ∀ {a} → Frag a → Frag (qcls a)
  f-qeq     : ∀ {a b rel r} → Frag a → Frag b → Frag rel → Frag r → Frag (qeq a b rel r)
  f-qsquash : ∀ {p q r} → Frag p → Frag q → Frag r → Frag (qsquash p q r)
  f-qind    : ∀ {A R B h f resp e}
    → Frag A → Frag R → Frag B → Frag h → Frag f → Frag resp → Frag e
    → Frag (qind A R B h f resp e)
  f-pdiscr  : ∀ {b p} → Frag b → Frag p → Frag (pdiscr b p)

data FragL where
  fl-[] : FragL []
  fl-∷  : ∀ {t ts} → Frag t → FragL ts → FragL (t ∷ ts)

UShape-ren : ∀ {n m} (ρ : Fin n → Fin m) {s f} → UShape s f → UShape (ren ρ s) (ren ρ f)
UShape-ren ρ us-pair = us-pair
UShape-ren ρ us-id = us-id
UShape-ren ρ us-step = us-step

UShape-unren : ∀ {n m} (ρ : Fin n → Fin m) (s f : Tm n)
  → UShape (ren ρ s) (ren ρ f) → UShape s f
UShape-unren ρ _ (lam _ _ (pair _ _)) us-pair = us-pair
UShape-unren ρ (pair _ _) (lam _ _ (var zero)) us-id = us-id
UShape-unren ρ _ (pair _ _) us-step = us-step

UShape-sub : ∀ {n k} {τ : Fin n → Tm k} {s f} → UShape s f → UShape (sub τ s) (sub τ f)
UShape-sub us-pair = us-pair
UShape-sub us-id = us-id
UShape-sub us-step = us-step

FShape-ren : ∀ {n m} (ρ : Fin n → Fin m) {s f} → FShape s f → FShape (ren ρ s) (ren ρ f)
FShape-ren ρ fs-pair = fs-pair
FShape-ren ρ fs-step = fs-step

FShape-unren : ∀ {n m} (ρ : Fin n → Fin m) (s f : Tm n)
  → FShape (ren ρ s) (ren ρ f) → FShape s f
FShape-unren ρ _ (lam _ _ (pair _ _)) fs-pair = fs-pair
FShape-unren ρ _ (pair _ _) fs-step = fs-step

FShape-sub : ∀ {n k} {τ : Fin n → Tm k} {s f} → FShape s f → FShape (sub τ s) (sub τ f)
FShape-sub fs-pair = fs-pair
FShape-sub fs-step = fs-step

------------------------------------------------------------------------
-- Closure.
------------------------------------------------------------------------

Frag-ren : ∀ {n k} (ρ : Fin n → Fin k) {t : Tm n} → Frag t → Frag (ren ρ t)
FragL-ren : ∀ {n k} (ρ : Fin n → Fin k) {ts : List (Tm n)} → FragL ts → FragL (renList ρ ts)

Frag-ren ρ f-var = f-var
Frag-ren ρ f-typ = f-typ
Frag-ren ρ (f-pi A B) = f-pi (Frag-ren ρ A) (Frag-ren (lift ρ) B)
Frag-ren ρ (f-lam A t) = f-lam (Frag-ren ρ A) (Frag-ren (lift ρ) t)
Frag-ren ρ (f-app f a) = f-app (Frag-ren ρ f) (Frag-ren ρ a)
Frag-ren ρ f-nat = f-nat
Frag-ren ρ f-ze = f-ze
Frag-ren ρ (f-su t) = f-su (Frag-ren ρ t)
Frag-ren ρ f-unit = f-unit
Frag-ren ρ f-one = f-one
Frag-ren ρ f-empty = f-empty
Frag-ren ρ f-dty = f-dty
Frag-ren ρ f-ctor = f-ctor
Frag-ren ρ (f-mData e P bs) = f-mData (Frag-ren ρ e) (Frag-ren (lift ρ) P) (FragL-ren ρ bs)
Frag-ren ρ (f-mNat e P z s) =
  f-mNat (Frag-ren ρ e) (Frag-ren (lift ρ) P) (Frag-ren ρ z) (Frag-ren (lift ρ) s)
Frag-ren ρ (f-mEmp e P) = f-mEmp (Frag-ren ρ e) (Frag-ren (lift ρ) P)
Frag-ren ρ (f-mUnit e P u) = f-mUnit (Frag-ren ρ e) (Frag-ren (lift ρ) P) (Frag-ren ρ u)
Frag-ren ρ (f-idt A a b) = f-idt (Frag-ren ρ A) (Frag-ren ρ a) (Frag-ren ρ b)
Frag-ren ρ f-rfl = f-rfl
Frag-ren ρ (f-rwt e P t) = f-rwt (Frag-ren ρ e) (Frag-ren (lift ρ) P) (Frag-ren ρ t)
Frag-ren ρ f-def = f-def
Frag-ren ρ (f-ann e A) = f-ann (Frag-ren ρ e) (Frag-ren ρ A)
Frag-ren ρ (f-prod A B) = f-prod (Frag-ren ρ A) (Frag-ren ρ B)
Frag-ren ρ (f-pair a b) = f-pair (Frag-ren ρ a) (Frag-ren ρ b)
Frag-ren ρ (f-letp e t) = f-letp (Frag-ren ρ e) (Frag-ren (lift (lift ρ)) t)
Frag-ren ρ (f-nu F) = f-nu (Frag-ren (lift ρ) F)
Frag-ren ρ (f-unf s f sh) = f-unf (Frag-ren ρ s) (Frag-ren ρ f) (FShape-ren ρ sh)
Frag-ren ρ (f-ucons s) = f-ucons (Frag-ren ρ s)
Frag-ren ρ f-f32ty = f-f32ty
Frag-ren ρ f-wbool = f-wbool
Frag-ren ρ (f-f32 ts) = f-f32 (FragL-ren ρ ts)
Frag-ren ρ f-ivl = f-ivl
Frag-ren ρ f-i0 = f-i0
Frag-ren ρ f-i1 = f-i1
Frag-ren ρ (f-pathP A a b) = f-pathP (Frag-ren (lift ρ) A) (Frag-ren ρ a) (Frag-ren ρ b)
Frag-ren ρ (f-plam t) = f-plam (Frag-ren (lift ρ) t)
Frag-ren ρ (f-papp p r) = f-papp (Frag-ren ρ p) (Frag-ren ρ r)
Frag-ren ρ (f-coe r s A e) = f-coe (Frag-ren ρ r) (Frag-ren ρ s) (Frag-ren (lift ρ) A) (Frag-ren ρ e)
Frag-ren ρ (f-hcom r s A x u0 u1 c) =
  f-hcom (Frag-ren ρ r) (Frag-ren ρ s) (Frag-ren (lift ρ) A) (Frag-ren ρ x)
         (Frag-ren (lift ρ) u0) (Frag-ren (lift ρ) u1) (Frag-ren (lift ρ) c)
Frag-ren ρ (f-trunc A) = f-trunc (Frag-ren ρ A)
Frag-ren ρ (f-tinc a) = f-tinc (Frag-ren ρ a)
Frag-ren ρ (f-tsquash x y r) = f-tsquash (Frag-ren ρ x) (Frag-ren ρ y) (Frag-ren ρ r)
Frag-ren ρ (f-trec A B h f e) =
  f-trec (Frag-ren ρ A) (Frag-ren ρ B) (Frag-ren ρ h) (Frag-ren ρ f) (Frag-ren ρ e)
Frag-ren ρ (f-quot A R) = f-quot (Frag-ren ρ A) (Frag-ren ρ R)
Frag-ren ρ (f-qcls a) = f-qcls (Frag-ren ρ a)
Frag-ren ρ (f-qeq a b rel r) =
  f-qeq (Frag-ren ρ a) (Frag-ren ρ b) (Frag-ren ρ rel) (Frag-ren ρ r)
Frag-ren ρ (f-qsquash p q r) =
  f-qsquash (Frag-ren ρ p) (Frag-ren ρ q) (Frag-ren ρ r)
Frag-ren ρ (f-qind A R B h f resp e) =
  f-qind (Frag-ren ρ A) (Frag-ren ρ R) (Frag-ren ρ B) (Frag-ren ρ h)
         (Frag-ren ρ f) (Frag-ren ρ resp) (Frag-ren ρ e)
Frag-ren ρ (f-pdiscr b p) = f-pdiscr (Frag-ren ρ b) (Frag-ren ρ p)

FragL-ren ρ fl-[] = fl-[]
FragL-ren ρ (fl-∷ t ts) = fl-∷ (Frag-ren ρ t) (FragL-ren ρ ts)

Frag-wk : ∀ {n} {t : Tm n} → Frag t → Frag (wk t)
Frag-wk = Frag-ren suc

-- The fragment does not look at variables, so it is also closed under
-- un-renaming: what Soundness needs of strengthen₂.
Frag-unren : ∀ {n k} (ρ : Fin n → Fin k) (t : Tm n) → Frag (ren ρ t) → Frag t
FragL-unren : ∀ {n k} (ρ : Fin n → Fin k) (ts : List (Tm n)) → FragL (renList ρ ts) → FragL ts
Frag-unren ρ (var _) f-var = f-var
Frag-unren ρ typ f-typ = f-typ
Frag-unren ρ (pi q A B) (f-pi FA FB) = f-pi (Frag-unren ρ A FA) (Frag-unren (lift ρ) B FB)
Frag-unren ρ (lam q A t) (f-lam FA Ft) = f-lam (Frag-unren ρ A FA) (Frag-unren (lift ρ) t Ft)
Frag-unren ρ (app f a) (f-app Ff Fa) = f-app (Frag-unren ρ f Ff) (Frag-unren ρ a Fa)
Frag-unren ρ nat f-nat = f-nat
Frag-unren ρ ze f-ze = f-ze
Frag-unren ρ (su t) (f-su Ft) = f-su (Frag-unren ρ t Ft)
Frag-unren ρ unit f-unit = f-unit
Frag-unren ρ one f-one = f-one
Frag-unren ρ empty f-empty = f-empty
Frag-unren ρ (dty _) f-dty = f-dty
Frag-unren ρ (ctor _ _) f-ctor = f-ctor
Frag-unren ρ (mData e P ars bs) (f-mData Fe FP Fbs) =
  f-mData (Frag-unren ρ e Fe) (Frag-unren (lift ρ) P FP) (FragL-unren ρ bs Fbs)
Frag-unren ρ (mNat e P z s) (f-mNat Fe FP Fz Fs) =
  f-mNat (Frag-unren ρ e Fe) (Frag-unren (lift ρ) P FP) (Frag-unren ρ z Fz) (Frag-unren (lift ρ) s Fs)
Frag-unren ρ (mEmp e P) (f-mEmp Fe FP) = f-mEmp (Frag-unren ρ e Fe) (Frag-unren (lift ρ) P FP)
Frag-unren ρ (mUnit e P u) (f-mUnit Fe FP Fu) =
  f-mUnit (Frag-unren ρ e Fe) (Frag-unren (lift ρ) P FP) (Frag-unren ρ u Fu)
Frag-unren ρ (idt A a b) (f-idt FA Fa Fb) = f-idt (Frag-unren ρ A FA) (Frag-unren ρ a Fa) (Frag-unren ρ b Fb)
Frag-unren ρ rfl f-rfl = f-rfl
Frag-unren ρ (rwt e P t) (f-rwt Fe FP Ft) =
  f-rwt (Frag-unren ρ e Fe) (Frag-unren (lift ρ) P FP) (Frag-unren ρ t Ft)
Frag-unren ρ (def _) f-def = f-def
Frag-unren ρ (ann e A) (f-ann Fe FA) = f-ann (Frag-unren ρ e Fe) (Frag-unren ρ A FA)
Frag-unren ρ (prod A B) (f-prod FA FB) = f-prod (Frag-unren ρ A FA) (Frag-unren ρ B FB)
Frag-unren ρ (pair a b) (f-pair Fa Fb) = f-pair (Frag-unren ρ a Fa) (Frag-unren ρ b Fb)
Frag-unren ρ (letp e t) (f-letp Fe Ft) = f-letp (Frag-unren ρ e Fe) (Frag-unren (lift (lift ρ)) t Ft)
Frag-unren ρ (nu F) (f-nu FF) = f-nu (Frag-unren (lift ρ) F FF)
Frag-unren ρ (unf s f) (f-unf Fs Ff sh) =
  f-unf (Frag-unren ρ s Fs) (Frag-unren ρ f Ff) (FShape-unren ρ s f sh)
Frag-unren ρ (ucons s) (f-ucons Fs) = f-ucons (Frag-unren ρ s Fs)
Frag-unren ρ f32ty f-f32ty = f-f32ty
Frag-unren ρ (word wbool []) f-wbool = f-wbool
Frag-unren ρ (f32 op ts) (f-f32 Fts) = f-f32 (FragL-unren ρ ts Fts)
Frag-unren ρ ivl f-ivl = f-ivl
Frag-unren ρ i0 f-i0 = f-i0
Frag-unren ρ i1 f-i1 = f-i1
Frag-unren ρ (pathP A a b) (f-pathP FA Fa Fb) =
  f-pathP (Frag-unren (lift ρ) A FA) (Frag-unren ρ a Fa) (Frag-unren ρ b Fb)
Frag-unren ρ (plam t) (f-plam Ft) = f-plam (Frag-unren (lift ρ) t Ft)
Frag-unren ρ (papp p r) (f-papp Fp Fr) = f-papp (Frag-unren ρ p Fp) (Frag-unren ρ r Fr)
Frag-unren ρ (coe r s A e) (f-coe Fr Fs FA Fe) =
  f-coe (Frag-unren ρ r Fr) (Frag-unren ρ s Fs) (Frag-unren (lift ρ) A FA) (Frag-unren ρ e Fe)
Frag-unren ρ (hcom r s A x u0 u1 c) (f-hcom Fr Fs FA Fx Fu0 Fu1 Fc) =
  f-hcom (Frag-unren ρ r Fr) (Frag-unren ρ s Fs) (Frag-unren (lift ρ) A FA) (Frag-unren ρ x Fx)
         (Frag-unren (lift ρ) u0 Fu0) (Frag-unren (lift ρ) u1 Fu1) (Frag-unren (lift ρ) c Fc)
Frag-unren ρ (trunc A) (f-trunc FA) = f-trunc (Frag-unren ρ A FA)
Frag-unren ρ (tinc a) (f-tinc Fa) = f-tinc (Frag-unren ρ a Fa)
Frag-unren ρ (tsquash x y r) (f-tsquash Fx Fy Fr) =
  f-tsquash (Frag-unren ρ x Fx) (Frag-unren ρ y Fy) (Frag-unren ρ r Fr)
Frag-unren ρ (trec A B h f e) (f-trec FA FB Fh Ff Fe) =
  f-trec (Frag-unren ρ A FA) (Frag-unren ρ B FB) (Frag-unren ρ h Fh) (Frag-unren ρ f Ff) (Frag-unren ρ e Fe)
Frag-unren ρ (quot A R) (f-quot FA FR) =
  f-quot (Frag-unren ρ A FA) (Frag-unren ρ R FR)
Frag-unren ρ (qcls a) (f-qcls Fa) = f-qcls (Frag-unren ρ a Fa)
Frag-unren ρ (qeq a b rel r) (f-qeq Fa Fb Frel Fr) =
  f-qeq (Frag-unren ρ a Fa) (Frag-unren ρ b Fb) (Frag-unren ρ rel Frel) (Frag-unren ρ r Fr)
Frag-unren ρ (qsquash p q r) (f-qsquash Fp Fq Fr) =
  f-qsquash (Frag-unren ρ p Fp) (Frag-unren ρ q Fq) (Frag-unren ρ r Fr)
Frag-unren ρ (qind A R B h f resp e) (f-qind FA FR FB Fh Ff Fresp Fe) =
  f-qind (Frag-unren ρ A FA) (Frag-unren ρ R FR) (Frag-unren ρ B FB) (Frag-unren ρ h Fh)
         (Frag-unren ρ f Ff) (Frag-unren ρ resp Fresp) (Frag-unren ρ e Fe)
Frag-unren ρ (pdiscr b p) (f-pdiscr Fb Fp) =
  f-pdiscr (Frag-unren ρ b Fb) (Frag-unren ρ p Fp)
FragL-unren ρ [] fl-[] = fl-[]
FragL-unren ρ (t ∷ ts) (fl-∷ Ft Fts) = fl-∷ (Frag-unren ρ t Ft) (FragL-unren ρ ts Fts)

Frag-closed : ∀ {n} {t : Tm 0} → Frag t → Frag (closed {n} t)
Frag-closed = Frag-ren fromZero

-- A substitution into the fragment.
FragS : ∀ {n k} → (Fin n → Tm k) → Set
FragS τ = ∀ x → Frag (τ x)

FragS-lifts : ∀ {n k} {τ : Fin n → Tm k} → FragS τ → FragS (lifts τ)
FragS-lifts s zero = f-var
FragS-lifts s (suc x) = Frag-wk (s x)

Frag-sub : ∀ {n k} {τ : Fin n → Tm k} → FragS τ → {t : Tm n} → Frag t → Frag (sub τ t)
FragL-sub : ∀ {n k} {τ : Fin n → Tm k} → FragS τ → {ts : List (Tm n)} → FragL ts → FragL (subList τ ts)

Frag-sub s (f-var {x}) = s x
Frag-sub s f-typ = f-typ
Frag-sub s (f-pi A B) = f-pi (Frag-sub s A) (Frag-sub (FragS-lifts s) B)
Frag-sub s (f-lam A t) = f-lam (Frag-sub s A) (Frag-sub (FragS-lifts s) t)
Frag-sub s (f-app f a) = f-app (Frag-sub s f) (Frag-sub s a)
Frag-sub s f-nat = f-nat
Frag-sub s f-ze = f-ze
Frag-sub s (f-su t) = f-su (Frag-sub s t)
Frag-sub s f-unit = f-unit
Frag-sub s f-one = f-one
Frag-sub s f-empty = f-empty
Frag-sub s f-dty = f-dty
Frag-sub s f-ctor = f-ctor
Frag-sub s (f-mData e P bs) = f-mData (Frag-sub s e) (Frag-sub (FragS-lifts s) P) (FragL-sub s bs)
Frag-sub s (f-mNat e P z s′) =
  f-mNat (Frag-sub s e) (Frag-sub (FragS-lifts s) P) (Frag-sub s z) (Frag-sub (FragS-lifts s) s′)
Frag-sub s (f-mEmp e P) = f-mEmp (Frag-sub s e) (Frag-sub (FragS-lifts s) P)
Frag-sub s (f-mUnit e P u) = f-mUnit (Frag-sub s e) (Frag-sub (FragS-lifts s) P) (Frag-sub s u)
Frag-sub s (f-idt A a b) = f-idt (Frag-sub s A) (Frag-sub s a) (Frag-sub s b)
Frag-sub s f-rfl = f-rfl
Frag-sub s (f-rwt e P t) = f-rwt (Frag-sub s e) (Frag-sub (FragS-lifts s) P) (Frag-sub s t)
Frag-sub s f-def = f-def
Frag-sub s (f-ann e A) = f-ann (Frag-sub s e) (Frag-sub s A)
Frag-sub s (f-prod A B) = f-prod (Frag-sub s A) (Frag-sub s B)
Frag-sub s (f-pair a b) = f-pair (Frag-sub s a) (Frag-sub s b)
Frag-sub s (f-letp e t) = f-letp (Frag-sub s e) (Frag-sub (FragS-lifts (FragS-lifts s)) t)
Frag-sub s (f-nu F) = f-nu (Frag-sub (FragS-lifts s) F)
Frag-sub s (f-unf u f sh) = f-unf (Frag-sub s u) (Frag-sub s f) (FShape-sub sh)
Frag-sub s (f-ucons u) = f-ucons (Frag-sub s u)
Frag-sub s f-f32ty = f-f32ty
Frag-sub s f-wbool = f-wbool
Frag-sub s (f-f32 ts) = f-f32 (FragL-sub s ts)
Frag-sub s f-ivl = f-ivl
Frag-sub s f-i0 = f-i0
Frag-sub s f-i1 = f-i1
Frag-sub s (f-pathP A a b) = f-pathP (Frag-sub (FragS-lifts s) A) (Frag-sub s a) (Frag-sub s b)
Frag-sub s (f-plam t) = f-plam (Frag-sub (FragS-lifts s) t)
Frag-sub s (f-papp p r) = f-papp (Frag-sub s p) (Frag-sub s r)
Frag-sub s (f-coe r s′ A e) = f-coe (Frag-sub s r) (Frag-sub s s′) (Frag-sub (FragS-lifts s) A) (Frag-sub s e)
Frag-sub s (f-hcom r s′ A x u0 u1 c) =
  f-hcom (Frag-sub s r) (Frag-sub s s′) (Frag-sub (FragS-lifts s) A) (Frag-sub s x)
         (Frag-sub (FragS-lifts s) u0) (Frag-sub (FragS-lifts s) u1) (Frag-sub (FragS-lifts s) c)
Frag-sub s (f-trunc A) = f-trunc (Frag-sub s A)
Frag-sub s (f-tinc a) = f-tinc (Frag-sub s a)
Frag-sub s (f-tsquash x y r) = f-tsquash (Frag-sub s x) (Frag-sub s y) (Frag-sub s r)
Frag-sub s (f-trec A B h f e) =
  f-trec (Frag-sub s A) (Frag-sub s B) (Frag-sub s h) (Frag-sub s f) (Frag-sub s e)
Frag-sub s (f-quot A R) = f-quot (Frag-sub s A) (Frag-sub s R)
Frag-sub s (f-qcls a) = f-qcls (Frag-sub s a)
Frag-sub s (f-qeq a b rel r) =
  f-qeq (Frag-sub s a) (Frag-sub s b) (Frag-sub s rel) (Frag-sub s r)
Frag-sub s (f-qsquash p q r) =
  f-qsquash (Frag-sub s p) (Frag-sub s q) (Frag-sub s r)
Frag-sub s (f-qind A R B h f resp e) =
  f-qind (Frag-sub s A) (Frag-sub s R) (Frag-sub s B) (Frag-sub s h)
         (Frag-sub s f) (Frag-sub s resp) (Frag-sub s e)
Frag-sub s (f-pdiscr b p) = f-pdiscr (Frag-sub s b) (Frag-sub s p)

FragL-sub s fl-[] = fl-[]
FragL-sub s (fl-∷ t ts) = fl-∷ (Frag-sub s t) (FragL-sub s ts)

FragS-consσ : ∀ {m n} {e : Tm n} {τ : Fin m → Tm n} → Frag e → FragS τ → FragS (consσ e τ)
FragS-consσ Fe _  zero    = Fe
FragS-consσ _  Fτ (suc x) = Fτ x

Frag-fstTm : ∀ {n} {e : Tm n} → Frag e → Frag (fstTm e)
Frag-fstTm Fe = f-letp Fe f-var

Frag-sndTm : ∀ {n} {e : Tm n} → Frag e → Frag (sndTm e)
Frag-sndTm Fe = f-letp Fe f-var

Frag-isPropTy : ∀ {n} {B : Tm n} → Frag B → Frag (isPropTy B)
Frag-isPropTy FB = f-pi FB (f-pi (Frag-wk FB) (f-pathP (Frag-wk (Frag-wk (Frag-wk FB))) f-var f-var))

FragS-instσ : ∀ {n} {a : Tm n} → Frag a → FragS (instσ a)
FragS-instσ Fa zero = Fa
FragS-instσ Fa (suc x) = f-var

Frag-inst : ∀ {n} {t : Tm (ℕ.suc n)} {a} → Frag t → Frag a → Frag (inst t a)
Frag-inst Ft Fa = Frag-sub (FragS-instσ Fa) Ft

FragS-motSucσ : ∀ {n} → FragS (motSucσ {n})
FragS-motSucσ zero = f-su f-var
FragS-motSucσ (suc x) = f-var

Frag-motSuc : ∀ {n} {P : Tm (ℕ.suc n)} → Frag P → Frag (motSuc P)
Frag-motSuc = Frag-sub FragS-motSucσ

Frag-appsFrom : ∀ {n} {h : Tm n} {as} → Frag h → FragL as → Frag (appsFrom h as)
Frag-appsFrom Fh fl-[] = Fh
Frag-appsFrom Fh (fl-∷ Fa Fas) = Frag-appsFrom (f-app Fh Fa) Fas

FragL-++ : ∀ {n} {as bs : List (Tm n)} → FragL as → FragL bs → FragL (as ++ bs)
FragL-++ fl-[] G = G
FragL-++ (fl-∷ F Fs) G = fl-∷ F (FragL-++ Fs G)

-- Reading a spine off a fragment term.
Frag-Spine : ∀ {n} {h : Tm n} {as e} → Spine h as e → Frag e → Frag h × FragL as
Frag-Spine sp-[] Fe = Fe , fl-[]
Frag-Spine (sp-snoc sp) (f-app Ff Fa) with Frag-Spine sp Ff
... | Fh , Fas = Fh , FragL-++ Fas (fl-∷ Fa fl-[])

FragL-lookup : ∀ {n} {bs : List (Tm n)} {k b} → FragL bs → lookupList bs k ≡ ok b → Frag b
FragL-lookup {k = ℕ.zero} (fl-∷ F _) refl = F
FragL-lookup {k = ℕ.suc k} (fl-∷ _ Fs) eq = FragL-lookup Fs eq

------------------------------------------------------------------------
-- A signature in the fragment: every def type and body, every
-- constructor type, every index type.
------------------------------------------------------------------------

data FragIdxs : List (Qty × Tm 0) → Set where
  fi-[] : FragIdxs []
  fi-∷  : ∀ {q T ixs} → Frag T → FragIdxs ixs → FragIdxs ((q , T) ∷ ixs)

data FragCtors : List Ctor → Set where
  fc-[] : FragCtors []
  fc-∷  : ∀ {c cs} → Frag (Ctor.ctype c) → FragCtors cs → FragCtors (c ∷ cs)

record FragSig (σ : Sig) : Set where
  field
    defs  : ∀ i d → lookupDef σ i ≡ ok d → Frag (Def.dtype d) × Frag (Def.dbody d)
    datas : ∀ i d → lookupData σ i ≡ ok d → FragIdxs (DataDecl.idxs d) × FragCtors (DataDecl.ctors d)

FragCtors-lookup : ∀ {cs j c} → FragCtors cs → lookupList cs j ≡ ok c → Frag (Ctor.ctype c)
FragCtors-lookup {j = ℕ.zero} (fc-∷ F _) refl = F
FragCtors-lookup {j = ℕ.suc j} (fc-∷ _ Fs) eq = FragCtors-lookup Fs eq

Frag-dtyType : ∀ {n} qs {ixs} → FragIdxs ixs → Frag (dtyType {n} qs ixs)
Frag-dtyType [] fi-[] = f-typ
Frag-dtyType (q ∷ qs) fi = f-pi f-typ (Frag-dtyType qs fi)
Frag-dtyType [] (fi-∷ F fi) = f-pi (Frag-closed F) (Frag-dtyType [] fi)

-- A context in the fragment.
FragCtx : ∀ {n} → Ctx n → Set
FragCtx Γ = ∀ x → Frag (typOf Γ x)

Frag-inst₂ : ∀ {n} {t : Tm (ℕ.suc (ℕ.suc n))} {a b} → Frag t → Frag a → Frag b → Frag (inst₂ t a b)
Frag-inst₂ Ft Fa Fb = Frag-inst (Frag-inst Ft (Frag-wk Fb)) Fa

Frag-wk₁ : ∀ {n} {B : Tm (ℕ.suc n)} → Frag B → Frag (wk₁ B)
Frag-wk₁ = Frag-ren (lift suc)

FragS-coeDomσ : ∀ {n} {xᵢ : Tm (ℕ.suc (ℕ.suc n))} → Frag xᵢ → FragS (coeDomσ xᵢ)
FragS-coeDomσ Fx zero          = Fx
FragS-coeDomσ Fx (suc zero)    = f-var
FragS-coeDomσ Fx (suc (suc _)) = f-var

Frag-coePi : ∀ {n} {r s : Tm n} {q} {B : Tm (ℕ.suc n)} {C : Tm (ℕ.suc (ℕ.suc n))} {f : Tm n}
  → Frag r → Frag s → Frag B → Frag C → Frag f → Frag (coePi r s q B C f)
Frag-coePi Fr Fs FB FC Ff =
  f-lam (Frag-inst FB Fs)
    (f-coe (Frag-wk Fr) (Frag-wk Fs)
      (Frag-sub (FragS-coeDomσ (f-coe (Frag-wk (Frag-wk Fs)) f-var (Frag-wk₁ (Frag-wk₁ FB)) f-var)) FC)
      (f-app (Frag-wk Ff) (f-coe (Frag-wk Fs) (Frag-wk Fr) (Frag-wk₁ FB) f-var)))

Frag-coePathP : ∀ {n} {r s : Tm n} {B : Tm (ℕ.suc (ℕ.suc n))} {a0 a1 : Tm (ℕ.suc n)} {p : Tm n}
  → Frag r → Frag s → Frag B → Frag a0 → Frag a1 → Frag p → Frag (coePathP r s B a0 a1 p)
Frag-coePathP Fr Fs FB Fa0 Fa1 Fp =
  f-plam
    (f-hcom (Frag-wk Fr) (Frag-wk Fs)
      (Frag-wk₁ (Frag-sub (FragS-lifts (FragS-instσ Fs)) FB))
      f-var
      (f-coe f-var (Frag-wk (Frag-wk Fs)) (Frag-wk₁ (Frag-wk₁ (Frag-inst FB f-i0))) (Frag-wk₁ Fa0))
      (f-coe f-var (Frag-wk (Frag-wk Fs)) (Frag-wk₁ (Frag-wk₁ (Frag-inst FB f-i1))) (Frag-wk₁ Fa1))
      (f-coe (Frag-wk (Frag-wk Fr)) (Frag-wk (Frag-wk Fs)) (Frag-ren coePathSwap FB)
        (f-papp (Frag-wk (Frag-wk Fp)) f-var)))

Frag-truncPropTm : ∀ {n} {T : Tm n} → Frag T → Frag (truncPropTm T)
Frag-truncPropTm FT =
  f-lam (f-trunc FT)
    (f-lam (Frag-wk (f-trunc FT))
      (f-plam (f-tsquash f-var f-var f-var)))

Frag-coeTrunc : ∀ {n} {r s : Tm n} {B : Tm (ℕ.suc n)} {e : Tm n}
  → Frag r → Frag s → Frag B → Frag e → Frag (coeTrunc r s B e)
Frag-coeTrunc Fr Fs FB Fe =
  f-trec (Frag-inst FB Fr) (f-trunc (Frag-inst FB Fs)) (Frag-truncPropTm (Frag-inst FB Fs))
    (f-lam (Frag-inst FB Fr)
      (f-tinc (f-coe (Frag-wk Fr) (Frag-wk Fs) (Frag-wk₁ FB) f-var)))
    Fe

Frag-quotRelKind : ∀ {n} {A : Tm n} → Frag A → Frag (quotRelKind A)
Frag-quotRelKind FA = f-pi FA (f-pi (Frag-wk FA) f-typ)

Frag-qindMotKind : ∀ {n} {A R : Tm n} → Frag A → Frag R → Frag (qindMotKind A R)
Frag-qindMotKind FA FR = f-pi (f-quot FA FR) f-typ

Frag-etaPathTm : ∀ {n} {p : Tm n} → Frag p → Frag (etaPathTm p)
Frag-etaPathTm Fp = f-plam (f-papp (Frag-wk Fp) f-var)

Frag-isSetTy : ∀ {n} {X : Tm n} → Frag X → Frag (isSetTy X)
Frag-isSetTy FX =
  f-pi FX
    (f-pi (Frag-wk FX)
      (f-pi (f-pathP (Frag-wk (Frag-wk (Frag-wk FX))) f-var f-var)
        (f-pi (f-pathP (Frag-wk (Frag-wk (Frag-wk (Frag-wk FX)))) f-var f-var)
          (f-pathP
            (f-pathP (Frag-wk (Frag-wk (Frag-wk (Frag-wk (Frag-wk (Frag-wk FX)))))) f-var f-var)
            (Frag-etaPathTm f-var)
            (Frag-etaPathTm f-var)))))

Frag-qindSetTy : ∀ {n} {A R B : Tm n} → Frag A → Frag R → Frag B → Frag (qindSetTy A R B)
Frag-qindSetTy FA FR FB =
  f-pi (f-quot FA FR) (Frag-isSetTy (f-app (Frag-wk FB) f-var))

Frag-qindClsTy : ∀ {n} {A B : Tm n} → Frag A → Frag B → Frag (qindClsTy A B)
Frag-qindClsTy FA FB = f-pi FA (f-app (Frag-wk FB) (f-qcls f-var))

Frag-qindRespTy : ∀ {n} {A R B f : Tm n}
  → Frag A → Frag R → Frag B → Frag f → Frag (qindRespTy A R B f)
Frag-qindRespTy FA FR FB Ff =
  f-pi FA
    (f-pi (Frag-wk FA)
      (f-pi (f-app (f-app (Frag-wk (Frag-wk FR)) f-var) f-var)
        (f-pathP
          (f-app (Frag-wk (Frag-wk (Frag-wk (Frag-wk FB)))) (f-qeq f-var f-var f-var f-var))
          (f-app (Frag-wk (Frag-wk (Frag-wk Ff))) f-var)
          (f-app (Frag-wk (Frag-wk (Frag-wk Ff))) f-var))))
