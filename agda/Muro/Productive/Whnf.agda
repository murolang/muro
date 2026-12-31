------------------------------------------------------------------------
-- whnf k σ t ≡ ok v is a spec-mode reduction t ⇛* v.
--
-- The checker's whnf unfolds a definition whenever the lookup succeeds,
-- at every mode. spec permits every definition, so the witness is at
-- spec. No fragment hypothesis: a stuck numeral, float, or tensor is a
-- reflexive step, the same way a stuck variable is. A reusable beta
-- that shares its argument is still a ⇛* reduct: a ⇛* a′ gives
-- inst t a ⇛* inst t a′ (⇛*-inst).
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.Productive.Whnf where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _<_)
open import Data.Nat.Properties using (n<1+n; n≤1+n)
open import Data.Nat.Induction using (<-wellFounded; Acc; acc)
import Data.Fin.Base as Fin
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; cong; subst)

open import Muro.Base using (Mode; run; evid; spec; ok; fail; Qty; affine; reuse; erased)
open import Muro.Syntax
open import Muro.Subst using (closed; inst; inst₂; appsFrom; fstTm; sndTm; coePi; coePathP; coeTrunc)
open import Muro.Env using (Sig; Def; lookupDef; lookupList; allowedDef)
open import Muro.Spine using (ctorSpine; ctorSpine-just)
open import Muro.Check
  using ( whnf; whnfList; uconsWhnf; dataWhnf; fail≢ok; reuseWhnf; ReuseWhnf; cbn; shared
        ; EndTmView; etv-i0; etv-i1; etv-no; endTmView
        ; CoeTyView; ctv-nat; ctv-unit; ctv-empty; ctv-f32ty; ctv-wbool; ctv-dty; ctv-prod; ctv-pi; ctv-pathP; ctv-trunc; ctv-no; coeTyView
        ; coeWhnfR; coeWhnfS0; coeWhnfS1; coeWhnfOpp
        ; hcomWhnfR; hcomWhnfS0; hcomWhnfS1; hcomWhnfX01; hcomWhnfX10
        ; TincTmView; ttv-tinc; ttv-no; tincTmView
        ; tsquashWhnf; trecWhnf
        ; QclsTmView; qtv-qcls; qtv-no; qclsTmView
        ; qeqWhnf; qsquashWhnf; qindWhnf )
open import Muro.Word using (wordStep)
open import Muro.Reduction

ok-inj : ∀ {A : Set} {x y : A} → ok x ≡ ok y → x ≡ y
ok-inj refl = refl

allowed-spec : ∀ m → allowedDef m spec ≡ true
allowed-spec run  = refl
allowed-spec evid = refl
allowed-spec spec = refl

app-star : ∀ {σ n} {f f′ a : Tm n}
  → σ ⊢[ spec ] f ⇛* f′ → σ ⊢[ spec ] app f a ⇛* app f′ a
app-star ⇛*-refl = ⇛*-refl
app-star {a = a} (⇛*-step d r) = ⇛*-step (⇛-app d (⇛-refl a)) (app-star r)

mNat-star : ∀ {σ n} {e e′ : Tm n} {P z s}
  → σ ⊢[ spec ] e ⇛* e′ → σ ⊢[ spec ] mNat e P z s ⇛* mNat e′ P z s
mNat-star ⇛*-refl = ⇛*-refl
mNat-star {P = P} {z = z} {s = s} (⇛*-step d r) =
  ⇛*-step (⇛-mNat d (⇛-refl P) (⇛-refl z) (⇛-refl s)) (mNat-star r)

mUnit-star : ∀ {σ n} {e e′ : Tm n} {P u}
  → σ ⊢[ spec ] e ⇛* e′ → σ ⊢[ spec ] mUnit e P u ⇛* mUnit e′ P u
mUnit-star ⇛*-refl = ⇛*-refl
mUnit-star {P = P} {u = u} (⇛*-step d r) =
  ⇛*-step (⇛-mUnit d (⇛-refl P) (⇛-refl u)) (mUnit-star r)

mEmp-star : ∀ {σ n} {e e′ : Tm n} {P}
  → σ ⊢[ spec ] e ⇛* e′ → σ ⊢[ spec ] mEmp e P ⇛* mEmp e′ P
mEmp-star ⇛*-refl = ⇛*-refl
mEmp-star {P = P} (⇛*-step d r) =
  ⇛*-step (⇛-mEmp d (⇛-refl P)) (mEmp-star r)

mData-star : ∀ {σ n} {e e′ : Tm n} {P ars bs}
  → σ ⊢[ spec ] e ⇛* e′ → σ ⊢[ spec ] mData e P ars bs ⇛* mData e′ P ars bs
mData-star ⇛*-refl = ⇛*-refl
mData-star {P = P} {ars = ars} {bs = bs} (⇛*-step d r) =
  ⇛*-step (⇛-mData d (⇛-refl P) (⇛L-refl bs)) (mData-star r)

letp-star : ∀ {σ n} {e e′ : Tm n} {t}
  → σ ⊢[ spec ] e ⇛* e′ → σ ⊢[ spec ] letp e t ⇛* letp e′ t
letp-star ⇛*-refl = ⇛*-refl
letp-star {t = t} (⇛*-step d r) =
  ⇛*-step (⇛-letp d (⇛-refl t)) (letp-star r)

ucons-star : ∀ {σ n} {e e′ : Tm n}
  → σ ⊢[ spec ] e ⇛* e′ → σ ⊢[ spec ] ucons e ⇛* ucons e′
ucons-star ⇛*-refl = ⇛*-refl
ucons-star (⇛*-step d r) = ⇛*-step (⇛-ucons d) (ucons-star r)

papp-star : ∀ {σ n} {p p′ r : Tm n}
  → σ ⊢[ spec ] p ⇛* p′ → σ ⊢[ spec ] papp p r ⇛* papp p′ r
papp-star ⇛*-refl = ⇛*-refl
papp-star {r = r} (⇛*-step d rest) = ⇛*-step (⇛-papp d (⇛-refl r)) (papp-star rest)

coe-r-star : ∀ {σ n} {r r′ s : Tm n} {A : Tm (suc n)} {e : Tm n}
  → σ ⊢[ spec ] r ⇛* r′ → σ ⊢[ spec ] coe r s A e ⇛* coe r′ s A e
coe-r-star ⇛*-refl = ⇛*-refl
coe-r-star {s = s} {A = A} {e = e} (⇛*-step d rest) =
  ⇛*-step (⇛-coe d (⇛-refl s) (⇛-refl A) (⇛-refl e)) (coe-r-star rest)

coe-s-star : ∀ {σ n} {r s s′ : Tm n} {A : Tm (suc n)} {e : Tm n}
  → σ ⊢[ spec ] s ⇛* s′ → σ ⊢[ spec ] coe r s A e ⇛* coe r s′ A e
coe-s-star ⇛*-refl = ⇛*-refl
coe-s-star {r = r} {A = A} {e = e} (⇛*-step d rest) =
  ⇛*-step (⇛-coe (⇛-refl r) d (⇛-refl A) (⇛-refl e)) (coe-s-star rest)

hcom-r-star : ∀ {σ n} {r r′ s : Tm n} {A : Tm (suc n)} {x : Tm n} {u0 u1 c : Tm (suc n)}
  → σ ⊢[ spec ] r ⇛* r′ → σ ⊢[ spec ] hcom r s A x u0 u1 c ⇛* hcom r′ s A x u0 u1 c
hcom-r-star ⇛*-refl = ⇛*-refl
hcom-r-star {s = s} {A = A} {x = x} {u0 = u0} {u1 = u1} {c = c} (⇛*-step d rest) =
  ⇛*-step (⇛-hcom d (⇛-refl s) (⇛-refl A) (⇛-refl x) (⇛-refl u0) (⇛-refl u1) (⇛-refl c))
          (hcom-r-star rest)

hcom-s-star : ∀ {σ n} {r s s′ : Tm n} {A : Tm (suc n)} {x : Tm n} {u0 u1 c : Tm (suc n)}
  → σ ⊢[ spec ] s ⇛* s′ → σ ⊢[ spec ] hcom r s A x u0 u1 c ⇛* hcom r s′ A x u0 u1 c
hcom-s-star ⇛*-refl = ⇛*-refl
hcom-s-star {r = r} {A = A} {x = x} {u0 = u0} {u1 = u1} {c = c} (⇛*-step d rest) =
  ⇛*-step (⇛-hcom (⇛-refl r) d (⇛-refl A) (⇛-refl x) (⇛-refl u0) (⇛-refl u1) (⇛-refl c))
          (hcom-s-star rest)

hcom-x-star : ∀ {σ n} {r s : Tm n} {A : Tm (suc n)} {x x′ : Tm n} {u0 u1 c : Tm (suc n)}
  → σ ⊢[ spec ] x ⇛* x′ → σ ⊢[ spec ] hcom r s A x u0 u1 c ⇛* hcom r s A x′ u0 u1 c
hcom-x-star ⇛*-refl = ⇛*-refl
hcom-x-star {r = r} {s = s} {A = A} {u0 = u0} {u1 = u1} {c = c} (⇛*-step d rest) =
  ⇛*-step (⇛-hcom (⇛-refl r) (⇛-refl s) (⇛-refl A) d (⇛-refl u0) (⇛-refl u1) (⇛-refl c))
          (hcom-x-star rest)

tsquash-r-star : ∀ {σ n} {r r′ x y : Tm n}
  → σ ⊢[ spec ] r ⇛* r′ → σ ⊢[ spec ] tsquash x y r ⇛* tsquash x y r′
tsquash-r-star ⇛*-refl = ⇛*-refl
tsquash-r-star {x = x} {y = y} (⇛*-step d rest) =
  ⇛*-step (⇛-tsquash (⇛-refl x) (⇛-refl y) d) (tsquash-r-star rest)

trec-e-star : ∀ {σ n} {e e′ : Tm n} {A B h f}
  → σ ⊢[ spec ] e ⇛* e′ → σ ⊢[ spec ] trec A B h f e ⇛* trec A B h f e′
trec-e-star ⇛*-refl = ⇛*-refl
trec-e-star {A = A} {B = B} {h = h} {f = f} (⇛*-step d rest) =
  ⇛*-step (⇛-trec (⇛-refl A) (⇛-refl B) (⇛-refl h) (⇛-refl f) d) (trec-e-star rest)

qeq-r-star : ∀ {σ n} {r r′ a b rel : Tm n}
  → σ ⊢[ spec ] r ⇛* r′ → σ ⊢[ spec ] qeq a b rel r ⇛* qeq a b rel r′
qeq-r-star ⇛*-refl = ⇛*-refl
qeq-r-star {a = a} {b = b} {rel = rel} (⇛*-step d rest) =
  ⇛*-step (⇛-qeq (⇛-refl a) (⇛-refl b) (⇛-refl rel) d) (qeq-r-star rest)

qsquash-r-star : ∀ {σ n} {r r′ p q : Tm n}
  → σ ⊢[ spec ] r ⇛* r′ → σ ⊢[ spec ] qsquash p q r ⇛* qsquash p q r′
qsquash-r-star ⇛*-refl = ⇛*-refl
qsquash-r-star {p = p} {q = q} (⇛*-step d rest) =
  ⇛*-step (⇛-qsquash (⇛-refl p) (⇛-refl q) d) (qsquash-r-star rest)

qind-e-star : ∀ {σ n} {e e′ : Tm n} {A R B h f resp}
  → σ ⊢[ spec ] e ⇛* e′ → σ ⊢[ spec ] qind A R B h f resp e ⇛* qind A R B h f resp e′
qind-e-star ⇛*-refl = ⇛*-refl
qind-e-star {A = A} {R = R} {B = B} {h = h} {f = f} {resp = resp} (⇛*-step d rest) =
  ⇛*-step (⇛-qind (⇛-refl A) (⇛-refl R) (⇛-refl B) (⇛-refl h) (⇛-refl f) (⇛-refl resp) d) (qind-e-star rest)

pdiscr-p-star : ∀ {σ n} {p p′ : Tm n} {b}
  → σ ⊢[ spec ] p ⇛* p′ → σ ⊢[ spec ] pdiscr b p ⇛* pdiscr b p′
pdiscr-p-star ⇛*-refl = ⇛*-refl
pdiscr-p-star {b = b} (⇛*-step d rest) =
  ⇛*-step (⇛-pdiscr (⇛-refl b) d) (pdiscr-p-star rest)


stay : ∀ {n} (σ : Sig) (e v : Tm n)
  → ok (ucons e) ≡ ok v
  → σ ⊢[ spec ] ucons e ⇛* v
stay σ e v eq = subst (λ z → σ ⊢[ spec ] ucons e ⇛* z) (ok-inj eq) ⇛*-refl

-- The three uncons redexes, and a reflexive step on everything else.
-- The clauses are the clauses of uconsWhnf, so the equality reduces.
ucons-go : ∀ {n} k (σ : Sig) (e v : Tm n)
  → uconsWhnf k σ e ≡ ok v
  → σ ⊢[ spec ] ucons e ⇛* v
ucons-go k σ (unf s (pair h t)) v eq =
  subst (λ z → σ ⊢[ spec ] ucons (unf s (pair h t)) ⇛* z) (ok-inj eq)
    (⇛*-one (⇛-ιβr (⇛-refl h) (⇛-refl t) (⇛-refl s)))
ucons-go k σ (unf s (lam q A (pair h t))) v eq =
  subst (λ z → σ ⊢[ spec ] ucons (unf s (lam q A (pair h t))) ⇛* z) (ok-inj eq)
    (⇛*-one (⇛-ιβp (⇛-refl h) (⇛-refl t) (⇛-refl s) (⇛-refl A)))
ucons-go k σ (unf (pair a b) (lam q A (var Fin.zero))) v eq =
  subst (λ z → σ ⊢[ spec ] ucons (unf (pair a b) (lam q A (var Fin.zero))) ⇛* z)
    (ok-inj eq)
    (⇛*-one (⇛-ιβ0 (⇛-refl a) (⇛-refl b) (⇛-refl A)))

ucons-go k σ (unf (var wx) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (var wx) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (typ) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (typ) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (pi wq wA wB) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (pi wq wA wB) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (lam wq wA wt) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (lam wq wA wt) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (app wg wb) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (app wg wb) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (nat) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (nat) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (ze) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (ze) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (su wu) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (su wu) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (unit) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (unit) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (one) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (one) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (empty) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (empty) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (dty wi) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (dty wi) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (ctor wi wj) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (ctor wi wj) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (mData we wP ars wbs) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (mData we wP ars wbs) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (mNat we wP wz ws) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (mNat we wP wz ws) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (mEmp we wP) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (mEmp we wP) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (mUnit we wP wu) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (mUnit we wP wu) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (idt wA wa wb) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (idt wA wa wb) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (rfl) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (rfl) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (rwt we wP wt) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (rwt we wP wt) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (def wi) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (def wi) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (ann we wA) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (ann we wA) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (prod wA wB) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (prod wA wB) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (letp we wt) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (letp we wt) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (nu wF) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (nu wF) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (unf ws wf) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (unf ws wf) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (ucons we) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (ucons we) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (i64) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (i64) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (f32ty) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (f32ty) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (tensor wd ws) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (tensor wd ws) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (addi wx wy) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (addi wx wy) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (muli wx wy) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (muli wx wy) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (addt wt wu) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (addt wt wu) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (toi64 wt) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (toi64 wt) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (packi wx wy) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (packi wx wy) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (word wop wts) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (word wop wts) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (f32 wop wts) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (f32 wop wts) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (ivl) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (ivl) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (i0) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (i0) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (i1) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (i1) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (pathP wA wa wb) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (pathP wA wa wb) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (plam wt) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (plam wt) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (papp wp wr) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (papp wp wr) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (coe wr ws wA we) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (coe wr ws wA we) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (hcom wr ws wA wx wu0 wu1 wc) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (hcom wr ws wA wx wu0 wu1 wc) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (trunc wA) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (trunc wA) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (tinc wa) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (tinc wa) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (tsquash wx wy wr) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (tsquash wx wy wr) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (trec wA wB wh wf we) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (trec wA wB wh wf we) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (quot wA wR) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (quot wA wR) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (qcls wa) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (qcls wa) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (qeq wa wb wrel wr) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (qeq wa wb wrel wr) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (qsquash wp wq wr) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (qsquash wp wq wr) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (qind wA wR wB wh wf wresp we) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (qind wA wR wB wh wf wresp we) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf (pdiscr wb wp) (lam q1 A1 (var Fin.zero))) v eq = stay σ (unf (pdiscr wb wp) (lam q1 A1 (var Fin.zero))) v eq
ucons-go k σ (unf s (lam q1 A1 (var (Fin.suc y)))) v eq =
  stay σ (unf s (lam q1 A1 (var (Fin.suc y)))) v eq
ucons-go k σ (unf s (lam q1 A1 (typ))) v eq = stay σ (unf s (lam q1 A1 (typ))) v eq
ucons-go k σ (unf s (lam q1 A1 (pi wq wA wB))) v eq = stay σ (unf s (lam q1 A1 (pi wq wA wB))) v eq
ucons-go k σ (unf s (lam q1 A1 (lam wq wA wt))) v eq = stay σ (unf s (lam q1 A1 (lam wq wA wt))) v eq
ucons-go k σ (unf s (lam q1 A1 (app wg wb))) v eq = stay σ (unf s (lam q1 A1 (app wg wb))) v eq
ucons-go k σ (unf s (lam q1 A1 (nat))) v eq = stay σ (unf s (lam q1 A1 (nat))) v eq
ucons-go k σ (unf s (lam q1 A1 (ze))) v eq = stay σ (unf s (lam q1 A1 (ze))) v eq
ucons-go k σ (unf s (lam q1 A1 (su wu))) v eq = stay σ (unf s (lam q1 A1 (su wu))) v eq
ucons-go k σ (unf s (lam q1 A1 (unit))) v eq = stay σ (unf s (lam q1 A1 (unit))) v eq
ucons-go k σ (unf s (lam q1 A1 (one))) v eq = stay σ (unf s (lam q1 A1 (one))) v eq
ucons-go k σ (unf s (lam q1 A1 (empty))) v eq = stay σ (unf s (lam q1 A1 (empty))) v eq
ucons-go k σ (unf s (lam q1 A1 (dty wi))) v eq = stay σ (unf s (lam q1 A1 (dty wi))) v eq
ucons-go k σ (unf s (lam q1 A1 (ctor wi wj))) v eq = stay σ (unf s (lam q1 A1 (ctor wi wj))) v eq
ucons-go k σ (unf s (lam q1 A1 (mData we wP ars wbs))) v eq = stay σ (unf s (lam q1 A1 (mData we wP ars wbs))) v eq
ucons-go k σ (unf s (lam q1 A1 (mNat we wP wz ws))) v eq = stay σ (unf s (lam q1 A1 (mNat we wP wz ws))) v eq
ucons-go k σ (unf s (lam q1 A1 (mEmp we wP))) v eq = stay σ (unf s (lam q1 A1 (mEmp we wP))) v eq
ucons-go k σ (unf s (lam q1 A1 (mUnit we wP wu))) v eq = stay σ (unf s (lam q1 A1 (mUnit we wP wu))) v eq
ucons-go k σ (unf s (lam q1 A1 (idt wA wa wb))) v eq = stay σ (unf s (lam q1 A1 (idt wA wa wb))) v eq
ucons-go k σ (unf s (lam q1 A1 (rfl))) v eq = stay σ (unf s (lam q1 A1 (rfl))) v eq
ucons-go k σ (unf s (lam q1 A1 (rwt we wP wt))) v eq = stay σ (unf s (lam q1 A1 (rwt we wP wt))) v eq
ucons-go k σ (unf s (lam q1 A1 (def wi))) v eq = stay σ (unf s (lam q1 A1 (def wi))) v eq
ucons-go k σ (unf s (lam q1 A1 (ann we wA))) v eq = stay σ (unf s (lam q1 A1 (ann we wA))) v eq
ucons-go k σ (unf s (lam q1 A1 (prod wA wB))) v eq = stay σ (unf s (lam q1 A1 (prod wA wB))) v eq
ucons-go k σ (unf s (lam q1 A1 (letp we wt))) v eq = stay σ (unf s (lam q1 A1 (letp we wt))) v eq
ucons-go k σ (unf s (lam q1 A1 (nu wF))) v eq = stay σ (unf s (lam q1 A1 (nu wF))) v eq
ucons-go k σ (unf s (lam q1 A1 (unf ws wf))) v eq = stay σ (unf s (lam q1 A1 (unf ws wf))) v eq
ucons-go k σ (unf s (lam q1 A1 (ucons we))) v eq = stay σ (unf s (lam q1 A1 (ucons we))) v eq
ucons-go k σ (unf s (lam q1 A1 (i64))) v eq = stay σ (unf s (lam q1 A1 (i64))) v eq
ucons-go k σ (unf s (lam q1 A1 (f32ty))) v eq = stay σ (unf s (lam q1 A1 (f32ty))) v eq
ucons-go k σ (unf s (lam q1 A1 (tensor wd ws))) v eq = stay σ (unf s (lam q1 A1 (tensor wd ws))) v eq
ucons-go k σ (unf s (lam q1 A1 (addi wx wy))) v eq = stay σ (unf s (lam q1 A1 (addi wx wy))) v eq
ucons-go k σ (unf s (lam q1 A1 (muli wx wy))) v eq = stay σ (unf s (lam q1 A1 (muli wx wy))) v eq
ucons-go k σ (unf s (lam q1 A1 (addt wt wu))) v eq = stay σ (unf s (lam q1 A1 (addt wt wu))) v eq
ucons-go k σ (unf s (lam q1 A1 (toi64 wt))) v eq = stay σ (unf s (lam q1 A1 (toi64 wt))) v eq
ucons-go k σ (unf s (lam q1 A1 (packi wx wy))) v eq = stay σ (unf s (lam q1 A1 (packi wx wy))) v eq
ucons-go k σ (unf s (lam q1 A1 (word wop wts))) v eq = stay σ (unf s (lam q1 A1 (word wop wts))) v eq
ucons-go k σ (unf s (lam q1 A1 (f32 wop wts))) v eq = stay σ (unf s (lam q1 A1 (f32 wop wts))) v eq
ucons-go k σ (unf s (lam q1 A1 (ivl))) v eq = stay σ (unf s (lam q1 A1 (ivl))) v eq
ucons-go k σ (unf s (lam q1 A1 (i0))) v eq = stay σ (unf s (lam q1 A1 (i0))) v eq
ucons-go k σ (unf s (lam q1 A1 (i1))) v eq = stay σ (unf s (lam q1 A1 (i1))) v eq
ucons-go k σ (unf s (lam q1 A1 (pathP wA wa wb))) v eq = stay σ (unf s (lam q1 A1 (pathP wA wa wb))) v eq
ucons-go k σ (unf s (lam q1 A1 (plam wt))) v eq = stay σ (unf s (lam q1 A1 (plam wt))) v eq
ucons-go k σ (unf s (lam q1 A1 (papp wp wr))) v eq = stay σ (unf s (lam q1 A1 (papp wp wr))) v eq
ucons-go k σ (unf s (lam q1 A1 (coe wr ws wA we))) v eq = stay σ (unf s (lam q1 A1 (coe wr ws wA we))) v eq
ucons-go k σ (unf s (lam q1 A1 (hcom wr ws wA wx wu0 wu1 wc))) v eq = stay σ (unf s (lam q1 A1 (hcom wr ws wA wx wu0 wu1 wc))) v eq
ucons-go k σ (unf s (lam q1 A1 (trunc wA))) v eq = stay σ (unf s (lam q1 A1 (trunc wA))) v eq
ucons-go k σ (unf s (lam q1 A1 (tinc wa))) v eq = stay σ (unf s (lam q1 A1 (tinc wa))) v eq
ucons-go k σ (unf s (lam q1 A1 (tsquash wx wy wr))) v eq = stay σ (unf s (lam q1 A1 (tsquash wx wy wr))) v eq
ucons-go k σ (unf s (lam q1 A1 (trec wA wB wh wf we))) v eq = stay σ (unf s (lam q1 A1 (trec wA wB wh wf we))) v eq
ucons-go k σ (unf s (lam q1 A1 (quot wA wR))) v eq = stay σ (unf s (lam q1 A1 (quot wA wR))) v eq
ucons-go k σ (unf s (lam q1 A1 (qcls wa))) v eq = stay σ (unf s (lam q1 A1 (qcls wa))) v eq
ucons-go k σ (unf s (lam q1 A1 (qeq wa wb wrel wr))) v eq = stay σ (unf s (lam q1 A1 (qeq wa wb wrel wr))) v eq
ucons-go k σ (unf s (lam q1 A1 (qsquash wp wq wr))) v eq = stay σ (unf s (lam q1 A1 (qsquash wp wq wr))) v eq
ucons-go k σ (unf s (lam q1 A1 (qind wA wR wB wh wf wresp we))) v eq = stay σ (unf s (lam q1 A1 (qind wA wR wB wh wf wresp we))) v eq
ucons-go k σ (unf s (lam q1 A1 (pdiscr wb wp))) v eq = stay σ (unf s (lam q1 A1 (pdiscr wb wp))) v eq
ucons-go k σ (unf s (var wx)) v eq = stay σ (unf s (var wx)) v eq
ucons-go k σ (unf s (typ)) v eq = stay σ (unf s (typ)) v eq
ucons-go k σ (unf s (pi wq wA wB)) v eq = stay σ (unf s (pi wq wA wB)) v eq
ucons-go k σ (unf s (app wg wb)) v eq = stay σ (unf s (app wg wb)) v eq
ucons-go k σ (unf s (nat)) v eq = stay σ (unf s (nat)) v eq
ucons-go k σ (unf s (ze)) v eq = stay σ (unf s (ze)) v eq
ucons-go k σ (unf s (su wu)) v eq = stay σ (unf s (su wu)) v eq
ucons-go k σ (unf s (unit)) v eq = stay σ (unf s (unit)) v eq
ucons-go k σ (unf s (one)) v eq = stay σ (unf s (one)) v eq
ucons-go k σ (unf s (empty)) v eq = stay σ (unf s (empty)) v eq
ucons-go k σ (unf s (dty wi)) v eq = stay σ (unf s (dty wi)) v eq
ucons-go k σ (unf s (ctor wi wj)) v eq = stay σ (unf s (ctor wi wj)) v eq
ucons-go k σ (unf s (mData we wP ars wbs)) v eq = stay σ (unf s (mData we wP ars wbs)) v eq
ucons-go k σ (unf s (mNat we wP wz ws)) v eq = stay σ (unf s (mNat we wP wz ws)) v eq
ucons-go k σ (unf s (mEmp we wP)) v eq = stay σ (unf s (mEmp we wP)) v eq
ucons-go k σ (unf s (mUnit we wP wu)) v eq = stay σ (unf s (mUnit we wP wu)) v eq
ucons-go k σ (unf s (idt wA wa wb)) v eq = stay σ (unf s (idt wA wa wb)) v eq
ucons-go k σ (unf s (rfl)) v eq = stay σ (unf s (rfl)) v eq
ucons-go k σ (unf s (rwt we wP wt)) v eq = stay σ (unf s (rwt we wP wt)) v eq
ucons-go k σ (unf s (def wi)) v eq = stay σ (unf s (def wi)) v eq
ucons-go k σ (unf s (ann we wA)) v eq = stay σ (unf s (ann we wA)) v eq
ucons-go k σ (unf s (prod wA wB)) v eq = stay σ (unf s (prod wA wB)) v eq
ucons-go k σ (unf s (letp we wt)) v eq = stay σ (unf s (letp we wt)) v eq
ucons-go k σ (unf s (nu wF)) v eq = stay σ (unf s (nu wF)) v eq
ucons-go k σ (unf s (unf ws wf)) v eq = stay σ (unf s (unf ws wf)) v eq
ucons-go k σ (unf s (ucons we)) v eq = stay σ (unf s (ucons we)) v eq
ucons-go k σ (unf s (i64)) v eq = stay σ (unf s (i64)) v eq
ucons-go k σ (unf s (f32ty)) v eq = stay σ (unf s (f32ty)) v eq
ucons-go k σ (unf s (tensor wd ws)) v eq = stay σ (unf s (tensor wd ws)) v eq
ucons-go k σ (unf s (addi wx wy)) v eq = stay σ (unf s (addi wx wy)) v eq
ucons-go k σ (unf s (muli wx wy)) v eq = stay σ (unf s (muli wx wy)) v eq
ucons-go k σ (unf s (addt wt wu)) v eq = stay σ (unf s (addt wt wu)) v eq
ucons-go k σ (unf s (toi64 wt)) v eq = stay σ (unf s (toi64 wt)) v eq
ucons-go k σ (unf s (packi wx wy)) v eq = stay σ (unf s (packi wx wy)) v eq
ucons-go k σ (unf s (word wop wts)) v eq = stay σ (unf s (word wop wts)) v eq
ucons-go k σ (unf s (f32 wop wts)) v eq = stay σ (unf s (f32 wop wts)) v eq
ucons-go k σ (unf s (ivl)) v eq = stay σ (unf s (ivl)) v eq
ucons-go k σ (unf s (i0)) v eq = stay σ (unf s (i0)) v eq
ucons-go k σ (unf s (i1)) v eq = stay σ (unf s (i1)) v eq
ucons-go k σ (unf s (pathP wA wa wb)) v eq = stay σ (unf s (pathP wA wa wb)) v eq
ucons-go k σ (unf s (plam wt)) v eq = stay σ (unf s (plam wt)) v eq
ucons-go k σ (unf s (papp wp wr)) v eq = stay σ (unf s (papp wp wr)) v eq
ucons-go k σ (unf s (coe wr ws wA we)) v eq = stay σ (unf s (coe wr ws wA we)) v eq
ucons-go k σ (unf s (hcom wr ws wA wx wu0 wu1 wc)) v eq = stay σ (unf s (hcom wr ws wA wx wu0 wu1 wc)) v eq
ucons-go k σ (unf s (trunc wA)) v eq = stay σ (unf s (trunc wA)) v eq
ucons-go k σ (unf s (tinc wa)) v eq = stay σ (unf s (tinc wa)) v eq
ucons-go k σ (unf s (tsquash wx wy wr)) v eq = stay σ (unf s (tsquash wx wy wr)) v eq
ucons-go k σ (unf s (trec wA wB wh wf we)) v eq = stay σ (unf s (trec wA wB wh wf we)) v eq
ucons-go k σ (unf s (quot wA wR)) v eq = stay σ (unf s (quot wA wR)) v eq
ucons-go k σ (unf s (qcls wa)) v eq = stay σ (unf s (qcls wa)) v eq
ucons-go k σ (unf s (qeq wa wb wrel wr)) v eq = stay σ (unf s (qeq wa wb wrel wr)) v eq
ucons-go k σ (unf s (qsquash wp wq wr)) v eq = stay σ (unf s (qsquash wp wq wr)) v eq
ucons-go k σ (unf s (qind wA wR wB wh wf wresp we)) v eq = stay σ (unf s (qind wA wR wB wh wf wresp we)) v eq
ucons-go k σ (unf s (pdiscr wb wp)) v eq = stay σ (unf s (pdiscr wb wp)) v eq
ucons-go k σ (var wx) v eq = stay σ (var wx) v eq
ucons-go k σ (typ) v eq = stay σ (typ) v eq
ucons-go k σ (pi wq wA wB) v eq = stay σ (pi wq wA wB) v eq
ucons-go k σ (lam wq wA wt) v eq = stay σ (lam wq wA wt) v eq
ucons-go k σ (app wg wb) v eq = stay σ (app wg wb) v eq
ucons-go k σ (nat) v eq = stay σ (nat) v eq
ucons-go k σ (ze) v eq = stay σ (ze) v eq
ucons-go k σ (su wu) v eq = stay σ (su wu) v eq
ucons-go k σ (unit) v eq = stay σ (unit) v eq
ucons-go k σ (one) v eq = stay σ (one) v eq
ucons-go k σ (empty) v eq = stay σ (empty) v eq
ucons-go k σ (dty wi) v eq = stay σ (dty wi) v eq
ucons-go k σ (ctor wi wj) v eq = stay σ (ctor wi wj) v eq
ucons-go k σ (mData we wP ars wbs) v eq = stay σ (mData we wP ars wbs) v eq
ucons-go k σ (mNat we wP wz ws) v eq = stay σ (mNat we wP wz ws) v eq
ucons-go k σ (mEmp we wP) v eq = stay σ (mEmp we wP) v eq
ucons-go k σ (mUnit we wP wu) v eq = stay σ (mUnit we wP wu) v eq
ucons-go k σ (idt wA wa wb) v eq = stay σ (idt wA wa wb) v eq
ucons-go k σ (rfl) v eq = stay σ (rfl) v eq
ucons-go k σ (rwt we wP wt) v eq = stay σ (rwt we wP wt) v eq
ucons-go k σ (def wi) v eq = stay σ (def wi) v eq
ucons-go k σ (ann we wA) v eq = stay σ (ann we wA) v eq
ucons-go k σ (prod wA wB) v eq = stay σ (prod wA wB) v eq
ucons-go k σ (pair wa wb) v eq = stay σ (pair wa wb) v eq
ucons-go k σ (letp we wt) v eq = stay σ (letp we wt) v eq
ucons-go k σ (nu wF) v eq = stay σ (nu wF) v eq
ucons-go k σ (ucons we) v eq = stay σ (ucons we) v eq
ucons-go k σ (i64) v eq = stay σ (i64) v eq
ucons-go k σ (f32ty) v eq = stay σ (f32ty) v eq
ucons-go k σ (tensor wd ws) v eq = stay σ (tensor wd ws) v eq
ucons-go k σ (addi wx wy) v eq = stay σ (addi wx wy) v eq
ucons-go k σ (muli wx wy) v eq = stay σ (muli wx wy) v eq
ucons-go k σ (addt wt wu) v eq = stay σ (addt wt wu) v eq
ucons-go k σ (toi64 wt) v eq = stay σ (toi64 wt) v eq
ucons-go k σ (packi wx wy) v eq = stay σ (packi wx wy) v eq
ucons-go k σ (word wop wts) v eq = stay σ (word wop wts) v eq
ucons-go k σ (f32 wop wts) v eq = stay σ (f32 wop wts) v eq
ucons-go k σ (ivl) v eq = stay σ (ivl) v eq
ucons-go k σ (i0) v eq = stay σ (i0) v eq
ucons-go k σ (i1) v eq = stay σ (i1) v eq
ucons-go k σ (pathP wA wa wb) v eq = stay σ (pathP wA wa wb) v eq
ucons-go k σ (plam wt) v eq = stay σ (plam wt) v eq
ucons-go k σ (papp wp wr) v eq = stay σ (papp wp wr) v eq
ucons-go k σ (coe wr ws wA we) v eq = stay σ (coe wr ws wA we) v eq
ucons-go k σ (hcom wr ws wA wx wu0 wu1 wc) v eq = stay σ (hcom wr ws wA wx wu0 wu1 wc) v eq
ucons-go k σ (trunc wA) v eq = stay σ (trunc wA) v eq
ucons-go k σ (tinc wa) v eq = stay σ (tinc wa) v eq
ucons-go k σ (tsquash wx wy wr) v eq = stay σ (tsquash wx wy wr) v eq
ucons-go k σ (trec wA wB wh wf we) v eq = stay σ (trec wA wB wh wf we) v eq
ucons-go k σ (quot wA wR) v eq = stay σ (quot wA wR) v eq
ucons-go k σ (qcls wa) v eq = stay σ (qcls wa) v eq
ucons-go k σ (qeq wa wb wrel wr) v eq = stay σ (qeq wa wb wrel wr) v eq
ucons-go k σ (qsquash wp wq wr) v eq = stay σ (qsquash wp wq wr) v eq
ucons-go k σ (qind wA wR wB wh wf wresp we) v eq = stay σ (qind wA wR wB wh wf wresp we) v eq
ucons-go k σ (pdiscr wb wp) v eq = stay σ (pdiscr wb wp) v eq

byRefl : ∀ {n} (σ : Sig) (t v : Tm n) → ok t ≡ ok v → σ ⊢[ spec ] t ⇛* v
byRefl σ t v eq = subst (λ z → σ ⊢[ spec ] t ⇛* z) (ok-inj eq) ⇛*-refl

-- A pointwise reduction of arguments is a chain of word congruences.
-- ⇛-word is one parallel step, so each argument's ⇛* is replayed alone.
data OnlyWord {σ n} (op : WOp) : Tm n → Tm n → Set where
  ow-refl : ∀ {t} → OnlyWord {σ} op t t
  ow-step : ∀ {ts ts′ u}
    → σ ⊢[ spec ] ts ⇛L ts′
    → OnlyWord {σ} op (word op ts′) u
    → OnlyWord {σ} op (word op ts) u

ow-trans : ∀ {σ n} {op : WOp} {t u v : Tm n}
  → OnlyWord {σ} op t u → OnlyWord {σ} op u v → OnlyWord {σ} op t v
ow-trans ow-refl q = q
ow-trans (ow-step st r) q = ow-step st (ow-trans r q)

only* : ∀ {σ n} {op : WOp} {t u : Tm n}
  → OnlyWord {σ} op t u → σ ⊢[ spec ] t ⇛* u
only* ow-refl = ⇛*-refl
only* (ow-step st r) = ⇛*-step (⇛-word st) (only* r)

word-cong* : ∀ {σ n} {op : WOp} {ts ts′ : List (Tm n)}
  → σ ⊢[ spec ] ts ⇛L* ts′
  → σ ⊢[ spec ] word op ts ⇛* word op ts′
word-cong* {σ} {op = op} red = only* (go red)
  where
  -- `word` repeats its operator. Match `OnlyWord` while the
  -- endpoints are variables, and carry the concrete `word`s as equations.
  word-inj : ∀ {n} (op₀ op₁ : WOp) (xs ys : List (Tm n)) →
    word op₀ xs ≡ word op₁ ys → (op₀ ≡ op₁) × (xs ≡ ys)
  word-inj _ _ _ _ refl = refl , refl

  pad : ∀ {u v} (t : Tm _) → OnlyWord {σ} op u v →
        ∀ ts ts′ → u ≡ word op ts → v ≡ word op ts′ →
        OnlyWord {σ} op (word op (t ∷ ts)) (word op (t ∷ ts′))
  pad t ow-refl ts ts′ eq eq′ =
    let _ , eqts = word-inj op op ts ts′ (trans (sym eq) eq′)
    in subst (λ zs → OnlyWord {σ} op (word op (t ∷ ts)) (word op (t ∷ zs)))
             eqts ow-refl
  pad t (ow-step {ts = ts0} {ts′ = ts1} {u = u0} st r) ts ts′ eq eq′ =
    let _ , eqts = word-inj op op ts0 ts eq
    in subst (λ zs → OnlyWord {σ} op (word op (t ∷ zs)) (word op (t ∷ ts′)))
             eqts
             (ow-step (⇛L-∷ (⇛-refl t) st) (pad t r ts1 ts′ refl eq′))

  headOW : ∀ {a a′} (as : List (Tm _))
    → σ ⊢[ spec ] a ⇛* a′
    → OnlyWord {σ} op (word op (a ∷ as)) (word op (a′ ∷ as))
  headOW _ ⇛*-refl = ow-refl
  headOW as (⇛*-step d r) = ow-step (⇛L-∷ d (⇛L-refl as)) (headOW as r)

  go : ∀ {ts ts′} → σ ⊢[ spec ] ts ⇛L* ts′
    → OnlyWord {σ} op (word op ts) (word op ts′)
  go ⇛L*-[] = ow-refl
  go (⇛L*-∷ {a′ = a′} {as = as} {as′ = as′} ra ras) =
    ow-trans (headOW as ra) (pad a′ (go ras) as as′ refl refl)

-- Opaque outside this block so Productive does not unfold the
-- well-founded `go` proof.
abstract
  whnf-red : ∀ {n} k (σ : Sig) (t v : Tm n)
    → whnf k σ t ≡ ok v
    → σ ⊢[ spec ] t ⇛* v
  whnf-red k σ t v eq = go k (<-wellFounded k) σ t v eq
    where
    go : ∀ {n} k → Acc _<_ k → (σ : Sig) (t v : Tm n)
      → whnf k σ t ≡ ok v
      → σ ⊢[ spec ] t ⇛* v
    go zero _ σ t v ()
    go (suc k) (acc rs) σ (app f a) v eq with whnf k σ f in weq
    ... | fail _ = ⊥-elim (fail≢ok eq)
    ... | ok (lam q A t) with q
    go (suc k) (acc rs) σ (app f a) v eq | ok (lam q A t) | reuse with reuseWhnf k σ t a v eq
    go (suc k) (acc rs) σ (app f a) v eq | ok (lam q A t) | reuse | cbn eq′ =
      ⇛*-trans (app-star (go k (rs (n<1+n k)) σ f (lam reuse A t) weq))
        (⇛*-trans (⇛*-one (⇛-β (⇛-refl t) (⇛-refl a)))
                  (go k (rs (n<1+n k)) σ (inst t a) v eq′))
    go (suc k) (acc rs) σ (app f a) v eq | ok (lam q A t) | reuse | shared k′ a′ refl aeq beq =
      ⇛*-trans (app-star (go k (rs (n<1+n k)) σ f (lam reuse A t) weq))
        (⇛*-trans (⇛*-one (⇛-β (⇛-refl t) (⇛-refl a)))
          (⇛*-trans (⇛*-inst t (go (suc k′) (rs (n≤1+n (suc (suc k′)))) σ a a′ aeq))
                    (go k (rs (n<1+n k)) σ (inst t a′) v beq)))
    go (suc k) (acc rs) σ (app f a) v eq | ok (lam q A t) | affine =
      ⇛*-trans (app-star (go k (rs (n<1+n k)) σ f (lam affine A t) weq))
        (⇛*-trans (⇛*-one (⇛-β (⇛-refl t) (⇛-refl a)))
                  (go k (rs (n<1+n k)) σ (inst t a) v eq))
    go (suc k) (acc rs) σ (app f a) v eq | ok (lam q A t) | erased =
      ⇛*-trans (app-star (go k (rs (n<1+n k)) σ f (lam erased A t) weq))
        (⇛*-trans (⇛*-one (⇛-β (⇛-refl t) (⇛-refl a)))
                  (go k (rs (n<1+n k)) σ (inst t a) v eq))

    go (suc k) (acc rs) σ (app f a) v eq | ok (var wx) with go k (rs (n<1+n k)) σ f (var wx) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (typ) with go k (rs (n<1+n k)) σ f (typ) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (pi wq wA wB) with go k (rs (n<1+n k)) σ f (pi wq wA wB) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (app wg wb) with go k (rs (n<1+n k)) σ f (app wg wb) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (nat) with go k (rs (n<1+n k)) σ f (nat) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (ze) with go k (rs (n<1+n k)) σ f (ze) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (su wu) with go k (rs (n<1+n k)) σ f (su wu) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (unit) with go k (rs (n<1+n k)) σ f (unit) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (one) with go k (rs (n<1+n k)) σ f (one) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (empty) with go k (rs (n<1+n k)) σ f (empty) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (dty wi) with go k (rs (n<1+n k)) σ f (dty wi) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (ctor wi wj) with go k (rs (n<1+n k)) σ f (ctor wi wj) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (mData we wP ars wbs) with go k (rs (n<1+n k)) σ f (mData we wP ars wbs) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (mNat we wP wz ws) with go k (rs (n<1+n k)) σ f (mNat we wP wz ws) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (mEmp we wP) with go k (rs (n<1+n k)) σ f (mEmp we wP) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (mUnit we wP wu) with go k (rs (n<1+n k)) σ f (mUnit we wP wu) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (idt wA wa wb) with go k (rs (n<1+n k)) σ f (idt wA wa wb) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (rfl) with go k (rs (n<1+n k)) σ f (rfl) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (rwt we wP wt) with go k (rs (n<1+n k)) σ f (rwt we wP wt) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (def wi) with go k (rs (n<1+n k)) σ f (def wi) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (ann we wA) with go k (rs (n<1+n k)) σ f (ann we wA) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (prod wA wB) with go k (rs (n<1+n k)) σ f (prod wA wB) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (pair wa wb) with go k (rs (n<1+n k)) σ f (pair wa wb) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (letp we wt) with go k (rs (n<1+n k)) σ f (letp we wt) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (nu wF) with go k (rs (n<1+n k)) σ f (nu wF) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (unf ws wf) with go k (rs (n<1+n k)) σ f (unf ws wf) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (ucons we) with go k (rs (n<1+n k)) σ f (ucons we) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (i64) with go k (rs (n<1+n k)) σ f (i64) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (f32ty) with go k (rs (n<1+n k)) σ f (f32ty) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (tensor wd ws) with go k (rs (n<1+n k)) σ f (tensor wd ws) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (addi wx wy) with go k (rs (n<1+n k)) σ f (addi wx wy) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (muli wx wy) with go k (rs (n<1+n k)) σ f (muli wx wy) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (addt wt wu) with go k (rs (n<1+n k)) σ f (addt wt wu) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (toi64 wt) with go k (rs (n<1+n k)) σ f (toi64 wt) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (packi wx wy) with go k (rs (n<1+n k)) σ f (packi wx wy) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (word wop wts) with go k (rs (n<1+n k)) σ f (word wop wts) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (f32 op ts) with go k (rs (n<1+n k)) σ f (f32 op ts) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (ivl) with go k (rs (n<1+n k)) σ f (ivl) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (i0) with go k (rs (n<1+n k)) σ f (i0) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (i1) with go k (rs (n<1+n k)) σ f (i1) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (pathP wA wa wb) with go k (rs (n<1+n k)) σ f (pathP wA wa wb) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (plam wt) with go k (rs (n<1+n k)) σ f (plam wt) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (papp wp wr) with go k (rs (n<1+n k)) σ f (papp wp wr) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (coe wr ws wA we) with go k (rs (n<1+n k)) σ f (coe wr ws wA we) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (hcom wr ws wA wx wu0 wu1 wc) with go k (rs (n<1+n k)) σ f (hcom wr ws wA wx wu0 wu1 wc) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (trunc wA) with go k (rs (n<1+n k)) σ f (trunc wA) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (tinc wa) with go k (rs (n<1+n k)) σ f (tinc wa) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (tsquash wx wy wr) with go k (rs (n<1+n k)) σ f (tsquash wx wy wr) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (trec wA wB wh wf we) with go k (rs (n<1+n k)) σ f (trec wA wB wh wf we) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (quot wA wR) with go k (rs (n<1+n k)) σ f (quot wA wR) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (qcls wa) with go k (rs (n<1+n k)) σ f (qcls wa) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (qeq wa wb wrel wr) with go k (rs (n<1+n k)) σ f (qeq wa wb wrel wr) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (qsquash wp wq wr) with go k (rs (n<1+n k)) σ f (qsquash wp wq wr) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (qind wA wR wB wh wf wresp we) with go k (rs (n<1+n k)) σ f (qind wA wR wB wh wf wresp we) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (app f a) v eq | ok (pdiscr wb wp) with go k (rs (n<1+n k)) σ f (pdiscr wb wp) weq | ok-inj eq
    ... | r | refl = app-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq with whnf k σ e in weq
    ... | fail _ = ⊥-elim (fail≢ok eq)
    ... | ok ze =
      ⇛*-trans (mNat-star (go k (rs (n<1+n k)) σ e ze weq))
        (⇛*-trans (⇛*-one (⇛-ιz (⇛-refl z)))
                  (go k (rs (n<1+n k)) σ z v eq))
    ... | ok (su u) =
      ⇛*-trans (mNat-star (go k (rs (n<1+n k)) σ e (su u) weq))
        (⇛*-trans (⇛*-one (⇛-ιs (⇛-refl u) (⇛-refl s)))
                  (go k (rs (n<1+n k)) σ (inst s u) v eq))

    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (var wx) with go k (rs (n<1+n k)) σ e (var wx) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (typ) with go k (rs (n<1+n k)) σ e (typ) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (pi wq wA wB) with go k (rs (n<1+n k)) σ e (pi wq wA wB) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (lam wq wA wt) with go k (rs (n<1+n k)) σ e (lam wq wA wt) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (app wg wb) with go k (rs (n<1+n k)) σ e (app wg wb) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (nat) with go k (rs (n<1+n k)) σ e (nat) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (unit) with go k (rs (n<1+n k)) σ e (unit) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (one) with go k (rs (n<1+n k)) σ e (one) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (empty) with go k (rs (n<1+n k)) σ e (empty) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (dty wi) with go k (rs (n<1+n k)) σ e (dty wi) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (ctor wi wj) with go k (rs (n<1+n k)) σ e (ctor wi wj) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (mData we wP ars wbs) with go k (rs (n<1+n k)) σ e (mData we wP ars wbs) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (mNat we wP wz ws) with go k (rs (n<1+n k)) σ e (mNat we wP wz ws) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (mEmp we wP) with go k (rs (n<1+n k)) σ e (mEmp we wP) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (mUnit we wP wu) with go k (rs (n<1+n k)) σ e (mUnit we wP wu) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (idt wA wa wb) with go k (rs (n<1+n k)) σ e (idt wA wa wb) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (rfl) with go k (rs (n<1+n k)) σ e (rfl) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (rwt we wP wt) with go k (rs (n<1+n k)) σ e (rwt we wP wt) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (def wi) with go k (rs (n<1+n k)) σ e (def wi) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (ann we wA) with go k (rs (n<1+n k)) σ e (ann we wA) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (prod wA wB) with go k (rs (n<1+n k)) σ e (prod wA wB) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (pair wa wb) with go k (rs (n<1+n k)) σ e (pair wa wb) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (letp we wt) with go k (rs (n<1+n k)) σ e (letp we wt) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (nu wF) with go k (rs (n<1+n k)) σ e (nu wF) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (unf ws wf) with go k (rs (n<1+n k)) σ e (unf ws wf) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (ucons we) with go k (rs (n<1+n k)) σ e (ucons we) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (i64) with go k (rs (n<1+n k)) σ e (i64) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (f32ty) with go k (rs (n<1+n k)) σ e (f32ty) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (tensor wd ws) with go k (rs (n<1+n k)) σ e (tensor wd ws) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (addi wx wy) with go k (rs (n<1+n k)) σ e (addi wx wy) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (muli wx wy) with go k (rs (n<1+n k)) σ e (muli wx wy) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (addt wt wu) with go k (rs (n<1+n k)) σ e (addt wt wu) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (toi64 wt) with go k (rs (n<1+n k)) σ e (toi64 wt) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (packi wx wy) with go k (rs (n<1+n k)) σ e (packi wx wy) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (word wop wts) with go k (rs (n<1+n k)) σ e (word wop wts) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (f32 op ts) with go k (rs (n<1+n k)) σ e (f32 op ts) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (ivl) with go k (rs (n<1+n k)) σ e (ivl) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (i0) with go k (rs (n<1+n k)) σ e (i0) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (i1) with go k (rs (n<1+n k)) σ e (i1) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (pathP wA wa wb) with go k (rs (n<1+n k)) σ e (pathP wA wa wb) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (plam wt) with go k (rs (n<1+n k)) σ e (plam wt) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (papp wp wr) with go k (rs (n<1+n k)) σ e (papp wp wr) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (coe wr ws wA we) with go k (rs (n<1+n k)) σ e (coe wr ws wA we) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (hcom wr ws wA wx wu0 wu1 wc) with go k (rs (n<1+n k)) σ e (hcom wr ws wA wx wu0 wu1 wc) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (trunc wA) with go k (rs (n<1+n k)) σ e (trunc wA) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (tinc wa) with go k (rs (n<1+n k)) σ e (tinc wa) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (tsquash wx wy wr) with go k (rs (n<1+n k)) σ e (tsquash wx wy wr) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (trec wA wB wh wf we) with go k (rs (n<1+n k)) σ e (trec wA wB wh wf we) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (quot wA wR) with go k (rs (n<1+n k)) σ e (quot wA wR) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (qcls wa) with go k (rs (n<1+n k)) σ e (qcls wa) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (qeq wa wb wrel wr) with go k (rs (n<1+n k)) σ e (qeq wa wb wrel wr) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (qsquash wp wq wr) with go k (rs (n<1+n k)) σ e (qsquash wp wq wr) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (qind wA wR wB wh wf wresp we) with go k (rs (n<1+n k)) σ e (qind wA wR wB wh wf wresp we) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mNat e P z s) v eq | ok (pdiscr wb wp) with go k (rs (n<1+n k)) σ e (pdiscr wb wp) weq | ok-inj eq
    ... | r | refl = mNat-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq with whnf k σ e in weq
    ... | fail _ = ⊥-elim (fail≢ok eq)
    ... | ok one =
      ⇛*-trans (mUnit-star (go k (rs (n<1+n k)) σ e one weq))
        (⇛*-trans (⇛*-one (⇛-ιtt (⇛-refl u)))
                  (go k (rs (n<1+n k)) σ u v eq))

    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (var wx) with go k (rs (n<1+n k)) σ e (var wx) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (typ) with go k (rs (n<1+n k)) σ e (typ) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (pi wq wA wB) with go k (rs (n<1+n k)) σ e (pi wq wA wB) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (lam wq wA wt) with go k (rs (n<1+n k)) σ e (lam wq wA wt) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (app wg wb) with go k (rs (n<1+n k)) σ e (app wg wb) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (nat) with go k (rs (n<1+n k)) σ e (nat) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (ze) with go k (rs (n<1+n k)) σ e (ze) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (su wu) with go k (rs (n<1+n k)) σ e (su wu) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (unit) with go k (rs (n<1+n k)) σ e (unit) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (empty) with go k (rs (n<1+n k)) σ e (empty) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (dty wi) with go k (rs (n<1+n k)) σ e (dty wi) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (ctor wi wj) with go k (rs (n<1+n k)) σ e (ctor wi wj) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (mData we wP ars wbs) with go k (rs (n<1+n k)) σ e (mData we wP ars wbs) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (mNat we wP wz ws) with go k (rs (n<1+n k)) σ e (mNat we wP wz ws) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (mEmp we wP) with go k (rs (n<1+n k)) σ e (mEmp we wP) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (mUnit we wP wu) with go k (rs (n<1+n k)) σ e (mUnit we wP wu) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (idt wA wa wb) with go k (rs (n<1+n k)) σ e (idt wA wa wb) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (rfl) with go k (rs (n<1+n k)) σ e (rfl) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (rwt we wP wt) with go k (rs (n<1+n k)) σ e (rwt we wP wt) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (def wi) with go k (rs (n<1+n k)) σ e (def wi) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (ann we wA) with go k (rs (n<1+n k)) σ e (ann we wA) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (prod wA wB) with go k (rs (n<1+n k)) σ e (prod wA wB) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (pair wa wb) with go k (rs (n<1+n k)) σ e (pair wa wb) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (letp we wt) with go k (rs (n<1+n k)) σ e (letp we wt) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (nu wF) with go k (rs (n<1+n k)) σ e (nu wF) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (unf ws wf) with go k (rs (n<1+n k)) σ e (unf ws wf) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (ucons we) with go k (rs (n<1+n k)) σ e (ucons we) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (i64) with go k (rs (n<1+n k)) σ e (i64) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (f32ty) with go k (rs (n<1+n k)) σ e (f32ty) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (tensor wd ws) with go k (rs (n<1+n k)) σ e (tensor wd ws) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (addi wx wy) with go k (rs (n<1+n k)) σ e (addi wx wy) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (muli wx wy) with go k (rs (n<1+n k)) σ e (muli wx wy) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (addt wt wu) with go k (rs (n<1+n k)) σ e (addt wt wu) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (toi64 wt) with go k (rs (n<1+n k)) σ e (toi64 wt) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (packi wx wy) with go k (rs (n<1+n k)) σ e (packi wx wy) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (word wop wts) with go k (rs (n<1+n k)) σ e (word wop wts) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (f32 op ts) with go k (rs (n<1+n k)) σ e (f32 op ts) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (ivl) with go k (rs (n<1+n k)) σ e (ivl) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (i0) with go k (rs (n<1+n k)) σ e (i0) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (i1) with go k (rs (n<1+n k)) σ e (i1) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (pathP wA wa wb) with go k (rs (n<1+n k)) σ e (pathP wA wa wb) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (plam wt) with go k (rs (n<1+n k)) σ e (plam wt) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (papp wp wr) with go k (rs (n<1+n k)) σ e (papp wp wr) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (coe wr ws wA we) with go k (rs (n<1+n k)) σ e (coe wr ws wA we) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (hcom wr ws wA wx wu0 wu1 wc) with go k (rs (n<1+n k)) σ e (hcom wr ws wA wx wu0 wu1 wc) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (trunc wA) with go k (rs (n<1+n k)) σ e (trunc wA) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (tinc wa) with go k (rs (n<1+n k)) σ e (tinc wa) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (tsquash wx wy wr) with go k (rs (n<1+n k)) σ e (tsquash wx wy wr) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (trec wA wB wh wf we) with go k (rs (n<1+n k)) σ e (trec wA wB wh wf we) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (quot wA wR) with go k (rs (n<1+n k)) σ e (quot wA wR) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (qcls wa) with go k (rs (n<1+n k)) σ e (qcls wa) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (qeq wa wb wrel wr) with go k (rs (n<1+n k)) σ e (qeq wa wb wrel wr) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (qsquash wp wq wr) with go k (rs (n<1+n k)) σ e (qsquash wp wq wr) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (qind wA wR wB wh wf wresp we) with go k (rs (n<1+n k)) σ e (qind wA wR wB wh wf wresp we) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mUnit e P u) v eq | ok (pdiscr wb wp) with go k (rs (n<1+n k)) σ e (pdiscr wb wp) weq | ok-inj eq
    ... | r | refl = mUnit-star r
    go (suc k) (acc rs) σ (mEmp e P) v eq with whnf k σ e in weq
    ... | fail _ = ⊥-elim (fail≢ok eq)
    ... | ok e′ with go k (rs (n<1+n k)) σ e e′ weq | ok-inj eq
    ... | r | refl = mEmp-star r
    go (suc k) (acc rs) σ (mData e P ars bs) v eq with whnf k σ e in weq
    ... | fail _ = ⊥-elim (fail≢ok eq)
    ... | ok e′ with go k (rs (n<1+n k)) σ e e′ weq
    ... | r with ctorSpine e′ in ceq
    ... | nothing with ok-inj eq
    ... | refl = mData-star r
    go (suc k) (acc rs) σ (mData e P ars bs) v eq | ok e′ | r | just (di , ci , args) with lookupList bs ci in leq
    ... | fail _ with ok-inj eq
    ... | refl = mData-star r
    go (suc k) (acc rs) σ (mData e P ars bs) v eq | ok e′ | r | just (di , ci , args) | ok b
      with ctorSpine-just ceq
    ... | sp =
      ⇛*-trans (mData-star r)
        (⇛*-step (⇛-ιdata sp leq (⇛L-refl args) (⇛-refl b))
                 (go k (rs (n<1+n k)) σ (appsFrom b args) v eq))
    go (suc k) (acc rs) σ (letp e t) v eq with whnf k σ e in weq
    ... | fail _ = ⊥-elim (fail≢ok eq)
    ... | ok (pair a b) =
      ⇛*-trans (letp-star (go k (rs (n<1+n k)) σ e (pair a b) weq))
        (⇛*-trans (⇛*-one (⇛-ιletp (⇛-refl a) (⇛-refl b) (⇛-refl t)))
                  (go k (rs (n<1+n k)) σ (inst₂ t a b) v eq))

    go (suc k) (acc rs) σ (letp e t) v eq | ok (var wx) with go k (rs (n<1+n k)) σ e (var wx) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (typ) with go k (rs (n<1+n k)) σ e (typ) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (pi wq wA wB) with go k (rs (n<1+n k)) σ e (pi wq wA wB) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (lam wq wA wt) with go k (rs (n<1+n k)) σ e (lam wq wA wt) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (app wg wb) with go k (rs (n<1+n k)) σ e (app wg wb) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (nat) with go k (rs (n<1+n k)) σ e (nat) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (ze) with go k (rs (n<1+n k)) σ e (ze) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (su wu) with go k (rs (n<1+n k)) σ e (su wu) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (unit) with go k (rs (n<1+n k)) σ e (unit) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (one) with go k (rs (n<1+n k)) σ e (one) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (empty) with go k (rs (n<1+n k)) σ e (empty) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (dty wi) with go k (rs (n<1+n k)) σ e (dty wi) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (ctor wi wj) with go k (rs (n<1+n k)) σ e (ctor wi wj) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (mData we wP ars wbs) with go k (rs (n<1+n k)) σ e (mData we wP ars wbs) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (mNat we wP wz ws) with go k (rs (n<1+n k)) σ e (mNat we wP wz ws) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (mEmp we wP) with go k (rs (n<1+n k)) σ e (mEmp we wP) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (mUnit we wP wu) with go k (rs (n<1+n k)) σ e (mUnit we wP wu) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (idt wA wa wb) with go k (rs (n<1+n k)) σ e (idt wA wa wb) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (rfl) with go k (rs (n<1+n k)) σ e (rfl) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (rwt we wP wt) with go k (rs (n<1+n k)) σ e (rwt we wP wt) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (def wi) with go k (rs (n<1+n k)) σ e (def wi) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (ann we wA) with go k (rs (n<1+n k)) σ e (ann we wA) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (prod wA wB) with go k (rs (n<1+n k)) σ e (prod wA wB) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (letp we wt) with go k (rs (n<1+n k)) σ e (letp we wt) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (nu wF) with go k (rs (n<1+n k)) σ e (nu wF) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (unf ws wf) with go k (rs (n<1+n k)) σ e (unf ws wf) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (ucons we) with go k (rs (n<1+n k)) σ e (ucons we) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (i64) with go k (rs (n<1+n k)) σ e (i64) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (f32ty) with go k (rs (n<1+n k)) σ e (f32ty) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (tensor wd ws) with go k (rs (n<1+n k)) σ e (tensor wd ws) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (addi wx wy) with go k (rs (n<1+n k)) σ e (addi wx wy) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (muli wx wy) with go k (rs (n<1+n k)) σ e (muli wx wy) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (addt wt wu) with go k (rs (n<1+n k)) σ e (addt wt wu) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (toi64 wt) with go k (rs (n<1+n k)) σ e (toi64 wt) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (packi wx wy) with go k (rs (n<1+n k)) σ e (packi wx wy) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (word wop wts) with go k (rs (n<1+n k)) σ e (word wop wts) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (f32 op ts) with go k (rs (n<1+n k)) σ e (f32 op ts) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (ivl) with go k (rs (n<1+n k)) σ e (ivl) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (i0) with go k (rs (n<1+n k)) σ e (i0) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (i1) with go k (rs (n<1+n k)) σ e (i1) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (pathP wA wa wb) with go k (rs (n<1+n k)) σ e (pathP wA wa wb) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (plam wt) with go k (rs (n<1+n k)) σ e (plam wt) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (papp wp wr) with go k (rs (n<1+n k)) σ e (papp wp wr) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (coe wr ws wA we) with go k (rs (n<1+n k)) σ e (coe wr ws wA we) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (hcom wr ws wA wx wu0 wu1 wc) with go k (rs (n<1+n k)) σ e (hcom wr ws wA wx wu0 wu1 wc) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (trunc wA) with go k (rs (n<1+n k)) σ e (trunc wA) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (tinc wa) with go k (rs (n<1+n k)) σ e (tinc wa) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (tsquash wx wy wr) with go k (rs (n<1+n k)) σ e (tsquash wx wy wr) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (trec wA wB wh wf we) with go k (rs (n<1+n k)) σ e (trec wA wB wh wf we) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (quot wA wR) with go k (rs (n<1+n k)) σ e (quot wA wR) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (qcls wa) with go k (rs (n<1+n k)) σ e (qcls wa) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (qeq wa wb wrel wr) with go k (rs (n<1+n k)) σ e (qeq wa wb wrel wr) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (qsquash wp wq wr) with go k (rs (n<1+n k)) σ e (qsquash wp wq wr) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (qind wA wR wB wh wf wresp we) with go k (rs (n<1+n k)) σ e (qind wA wR wB wh wf wresp we) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (letp e t) v eq | ok (pdiscr wb wp) with go k (rs (n<1+n k)) σ e (pdiscr wb wp) weq | ok-inj eq
    ... | r | refl = letp-star r
    go (suc k) (acc rs) σ (def i) v eq with lookupDef σ i in leq
    ... | fail _ = byRefl σ (def i) v eq
    ... | ok d =
      ⇛*-step (⇛-δ leq (allowed-spec (Def.dmode d)))
              (go k (rs (n<1+n k)) σ (closed (Def.dbody d)) v eq)
    go (suc k) (acc rs) σ (ann e A) v eq =
      ⇛*-step (⇛-ann (⇛-refl e)) (go k (rs (n<1+n k)) σ e v eq)
    go (suc k) (acc rs) σ (ucons e) v eq with whnf k σ e in weq
    ... | fail _ = ⊥-elim (fail≢ok eq)
    ... | ok e′ with go k (rs (n<1+n k)) σ e e′ weq
    ... | r = ⇛*-trans (ucons-star r) (ucons-go k σ e′ v eq)

    go (suc k) (acc rs) σ (var wx) v eq = byRefl σ (var wx) v eq
    go (suc k) (acc rs) σ (typ) v eq = byRefl σ (typ) v eq
    go (suc k) (acc rs) σ (pi wq wA wB) v eq = byRefl σ (pi wq wA wB) v eq
    go (suc k) (acc rs) σ (lam wq wA wt) v eq = byRefl σ (lam wq wA wt) v eq
    go (suc k) (acc rs) σ (nat) v eq = byRefl σ (nat) v eq
    go (suc k) (acc rs) σ (ze) v eq = byRefl σ (ze) v eq
    go (suc k) (acc rs) σ (su wu) v eq = byRefl σ (su wu) v eq
    go (suc k) (acc rs) σ (unit) v eq = byRefl σ (unit) v eq
    go (suc k) (acc rs) σ (one) v eq = byRefl σ (one) v eq
    go (suc k) (acc rs) σ (empty) v eq = byRefl σ (empty) v eq
    go (suc k) (acc rs) σ (dty wi) v eq = byRefl σ (dty wi) v eq
    go (suc k) (acc rs) σ (ctor wi wj) v eq = byRefl σ (ctor wi wj) v eq
    go (suc k) (acc rs) σ (idt wA wa wb) v eq = byRefl σ (idt wA wa wb) v eq
    go (suc k) (acc rs) σ (rfl) v eq = byRefl σ (rfl) v eq
    go (suc k) (acc rs) σ (rwt we wP wt) v eq = byRefl σ (rwt we wP wt) v eq
    go (suc k) (acc rs) σ (prod wA wB) v eq = byRefl σ (prod wA wB) v eq
    go (suc k) (acc rs) σ (pair wa wb) v eq = byRefl σ (pair wa wb) v eq
    go (suc k) (acc rs) σ (nu wF) v eq = byRefl σ (nu wF) v eq
    go (suc k) (acc rs) σ (unf ws wf) v eq = byRefl σ (unf ws wf) v eq
    go (suc k) (acc rs) σ (i64) v eq = byRefl σ (i64) v eq
    go (suc k) (acc rs) σ (f32ty) v eq = byRefl σ (f32ty) v eq
    go (suc k) (acc rs) σ (tensor wd ws) v eq = byRefl σ (tensor wd ws) v eq
    go (suc k) (acc rs) σ (addi wx wy) v eq = byRefl σ (addi wx wy) v eq
    go (suc k) (acc rs) σ (muli wx wy) v eq = byRefl σ (muli wx wy) v eq
    go (suc k) (acc rs) σ (addt wt wu) v eq = byRefl σ (addt wt wu) v eq
    go (suc k) (acc rs) σ (toi64 wt) v eq = byRefl σ (toi64 wt) v eq
    go (suc k) (acc rs) σ (packi wx wy) v eq = byRefl σ (packi wx wy) v eq
    go {n} (suc k) (acc rs) σ (word op ts) v eq = word-red eq
      where
      -- whnfList shares the outer fuel, so each recursive go is on that fuel.
      listRed : ∀ {m} {us us′ : List (Tm n)}
        → Acc _<_ m
        → whnfList m σ us ≡ ok us′
        → σ ⊢[ spec ] us ⇛L* us′
      listRed {zero} {[]} {[]} _ refl = ⇛L*-[]
      listRed {zero} {_ ∷ _} _ ()
      listRed {suc m} {[]} {[]} _ refl = ⇛L*-[]
      listRed {suc m} {u ∷ us} {us′} (acc rec) eq′ with whnf m σ u in teq
      ... | fail _ = ⊥-elim (fail≢ok eq′)
      ... | ok u′ with whnfList m σ us in leq
      ... | fail _ = ⊥-elim (fail≢ok eq′)
      ... | ok tail rewrite sym (ok-inj eq′) =
          ⇛L*-∷ (go m (rec (n<1+n m)) σ u u′ teq) (listRed {m} {us} {tail} (rec (n<1+n m)) leq)

      -- eq′ stays an argument of both withs. A with abstracts its
      -- scrutinee only from the goal and from the types of arguments, so a
      -- proof closed over from an outer where would keep the unreduced case.
      word-red : whnf (suc k) σ (word op ts) ≡ ok v → σ ⊢[ spec ] word op ts ⇛* v
      word-red eq′ with whnfList k σ ts in leq
      ... | fail _ = ⊥-elim (fail≢ok eq′)
      ... | ok ts′ with wordStep op ts′ in seq
      ... | nothing =
          subst (λ z → σ ⊢[ spec ] word op ts ⇛* z) (ok-inj eq′)
            (word-cong* (listRed {k} {ts} {ts′} (rs (n<1+n k)) leq))
      ... | just r =
          ⇛*-trans (word-cong* (listRed {k} {ts} {ts′} (rs (n<1+n k)) leq))
            (⇛*-trans (⇛*-one (⇛-wred (⇛L-refl ts′) seq))
                      (go k (rs (n<1+n k)) σ r v eq′))
    -- An F32 operator is returned as itself. whnf does not step it.
    go (suc k) (acc rs) σ (f32 op ts) v eq = byRefl σ (f32 op ts) v eq
    go (suc k) (acc rs) σ (ivl) v eq = byRefl σ (ivl) v eq
    go (suc k) (acc rs) σ (i0) v eq = byRefl σ (i0) v eq
    go (suc k) (acc rs) σ (i1) v eq = byRefl σ (i1) v eq
    go (suc k) (acc rs) σ (pathP wA wa wb) v eq = byRefl σ (pathP wA wa wb) v eq
    go (suc k) (acc rs) σ (plam wt) v eq = byRefl σ (plam wt) v eq
    go (suc k) (acc rs) σ (papp p r) v eq with whnf k σ p in weq
    ... | fail _ = ⊥-elim (fail≢ok eq)
    ... | ok (plam t) =
      ⇛*-trans (papp-star (go k (rs (n<1+n k)) σ p (plam t) weq))
        (⇛*-trans (⇛*-one (⇛-pβ (⇛-refl t) (⇛-refl r)))
                  (go k (rs (n<1+n k)) σ (inst t r) v eq))
    go (suc k) (acc rs) σ (papp p r) v eq | ok (var wx) with go k (rs (n<1+n k)) σ p (var wx) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (typ) with go k (rs (n<1+n k)) σ p (typ) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (pi wq wA wB) with go k (rs (n<1+n k)) σ p (pi wq wA wB) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (lam wq wA wt) with go k (rs (n<1+n k)) σ p (lam wq wA wt) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (app wg wb) with go k (rs (n<1+n k)) σ p (app wg wb) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (nat) with go k (rs (n<1+n k)) σ p (nat) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (ze) with go k (rs (n<1+n k)) σ p (ze) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (su wu) with go k (rs (n<1+n k)) σ p (su wu) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (unit) with go k (rs (n<1+n k)) σ p (unit) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (one) with go k (rs (n<1+n k)) σ p (one) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (empty) with go k (rs (n<1+n k)) σ p (empty) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (dty wi) with go k (rs (n<1+n k)) σ p (dty wi) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (ctor wi wj) with go k (rs (n<1+n k)) σ p (ctor wi wj) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (mData we wP ars wbs) with go k (rs (n<1+n k)) σ p (mData we wP ars wbs) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (mNat we wP wz ws) with go k (rs (n<1+n k)) σ p (mNat we wP wz ws) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (mEmp we wP) with go k (rs (n<1+n k)) σ p (mEmp we wP) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (mUnit we wP wu) with go k (rs (n<1+n k)) σ p (mUnit we wP wu) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (idt wA wa wb) with go k (rs (n<1+n k)) σ p (idt wA wa wb) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (rfl) with go k (rs (n<1+n k)) σ p (rfl) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (rwt we wP wt) with go k (rs (n<1+n k)) σ p (rwt we wP wt) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (def wi) with go k (rs (n<1+n k)) σ p (def wi) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (ann we wA) with go k (rs (n<1+n k)) σ p (ann we wA) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (prod wA wB) with go k (rs (n<1+n k)) σ p (prod wA wB) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (pair wa wb) with go k (rs (n<1+n k)) σ p (pair wa wb) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (letp we wt) with go k (rs (n<1+n k)) σ p (letp we wt) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (nu wF) with go k (rs (n<1+n k)) σ p (nu wF) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (unf ws wf) with go k (rs (n<1+n k)) σ p (unf ws wf) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (ucons we) with go k (rs (n<1+n k)) σ p (ucons we) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (i64) with go k (rs (n<1+n k)) σ p (i64) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (f32ty) with go k (rs (n<1+n k)) σ p (f32ty) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (tensor wd ws) with go k (rs (n<1+n k)) σ p (tensor wd ws) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (addi wx wy) with go k (rs (n<1+n k)) σ p (addi wx wy) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (muli wx wy) with go k (rs (n<1+n k)) σ p (muli wx wy) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (addt wt wu) with go k (rs (n<1+n k)) σ p (addt wt wu) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (toi64 wt) with go k (rs (n<1+n k)) σ p (toi64 wt) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (packi wx wy) with go k (rs (n<1+n k)) σ p (packi wx wy) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (word wop wts) with go k (rs (n<1+n k)) σ p (word wop wts) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (f32 op ts) with go k (rs (n<1+n k)) σ p (f32 op ts) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (ivl) with go k (rs (n<1+n k)) σ p (ivl) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (i0) with go k (rs (n<1+n k)) σ p (i0) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (i1) with go k (rs (n<1+n k)) σ p (i1) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (pathP wA wa wb) with go k (rs (n<1+n k)) σ p (pathP wA wa wb) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (papp wp wr) with go k (rs (n<1+n k)) σ p (papp wp wr) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (coe wr ws wA we) with go k (rs (n<1+n k)) σ p (coe wr ws wA we) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (hcom wr ws wA wx wu0 wu1 wc) with go k (rs (n<1+n k)) σ p (hcom wr ws wA wx wu0 wu1 wc) weq | ok-inj eq
    ... | r | refl = papp-star r
    go (suc k) (acc rs) σ (papp p r) v eq | ok (trunc wA) with go k (rs (n<1+n k)) σ p (trunc wA) weq | ok-inj eq
    ... | r | refl = papp-star r
    go (suc k) (acc rs) σ (papp p r) v eq | ok (tinc wa) with go k (rs (n<1+n k)) σ p (tinc wa) weq | ok-inj eq
    ... | r | refl = papp-star r
    go (suc k) (acc rs) σ (papp p r) v eq | ok (tsquash wx wy wr) with go k (rs (n<1+n k)) σ p (tsquash wx wy wr) weq | ok-inj eq
    ... | r | refl = papp-star r
    go (suc k) (acc rs) σ (papp p r) v eq | ok (trec wA wB wh wf we) with go k (rs (n<1+n k)) σ p (trec wA wB wh wf we) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (quot wA wR) with go k (rs (n<1+n k)) σ p (quot wA wR) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (qcls wa) with go k (rs (n<1+n k)) σ p (qcls wa) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (qeq wa wb wrel wr) with go k (rs (n<1+n k)) σ p (qeq wa wb wrel wr) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (qsquash wp wq wr) with go k (rs (n<1+n k)) σ p (qsquash wp wq wr) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (qind wA wR wB wh wf wresp we) with go k (rs (n<1+n k)) σ p (qind wA wR wB wh wf wresp we) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (papp p r) v eq | ok (pdiscr wb wp) with go k (rs (n<1+n k)) σ p (pdiscr wb wp) weq | ok-inj eq
    ... | rp | refl = papp-star rp
    go (suc k) (acc rs) σ (coe r s A e) v eq with whnf k σ r in req
    ... | fail _ = ⊥-elim (fail≢ok eq)
    ... | ok r′ =
      ⇛*-trans (coe-r-star (go k (rs (n<1+n k)) σ r r′ req))
               (coeR (endTmView r′) eq)
      where
      coeOpp : ∀ {r₀ s₀} → OppEnd r₀ s₀ → (cv : CoeTyView A)
        → coeWhnfOpp k σ r₀ s₀ A cv e ≡ ok v → σ ⊢[ spec ] coe r₀ s₀ A e ⇛* v
      coeOpp opp ctv-nat eq′ =
        ⇛*-step (⇛-coe-base opp cb-nat (⇛-refl e)) (go k (rs (n<1+n k)) σ e v eq′)
      coeOpp opp ctv-unit eq′ =
        ⇛*-step (⇛-coe-base opp cb-unit (⇛-refl e)) (go k (rs (n<1+n k)) σ e v eq′)
      coeOpp opp ctv-empty eq′ =
        ⇛*-step (⇛-coe-base opp cb-empty (⇛-refl e)) (go k (rs (n<1+n k)) σ e v eq′)
      coeOpp opp ctv-f32ty eq′ =
        ⇛*-step (⇛-coe-base opp cb-f32ty (⇛-refl e)) (go k (rs (n<1+n k)) σ e v eq′)
      coeOpp opp ctv-wbool eq′ =
        ⇛*-step (⇛-coe-base opp cb-wbool (⇛-refl e)) (go k (rs (n<1+n k)) σ e v eq′)
      coeOpp opp (ctv-dty _) eq′ =
        ⇛*-step (⇛-coe-base opp cb-dty (⇛-refl e)) (go k (rs (n<1+n k)) σ e v eq′)
      coeOpp opp (ctv-prod B C) eq′ =
        subst (λ z → σ ⊢[ spec ] coe _ _ (prod B C) e ⇛* z) (ok-inj eq′)
          (⇛*-one (⇛-coe-prod opp (⇛-refl B) (⇛-refl C) (⇛-refl e)))
      coeOpp opp (ctv-pi q B C) eq′ =
        subst (λ z → σ ⊢[ spec ] coe _ _ (pi q B C) e ⇛* z) (ok-inj eq′)
          (⇛*-one (⇛-coe-pi opp (⇛-refl B) (⇛-refl C) (⇛-refl e)))
      coeOpp opp (ctv-pathP B a0 a1) eq′ =
        subst (λ z → σ ⊢[ spec ] coe _ _ (pathP B a0 a1) e ⇛* z) (ok-inj eq′)
          (⇛*-one (⇛-coe-pathP opp (⇛-refl B) (⇛-refl a0) (⇛-refl a1) (⇛-refl e)))
      coeOpp {r₀} {s₀} opp (ctv-trunc B) eq′ =
        ⇛*-step (⇛-coe-trunc opp (⇛-refl B) (⇛-refl e))
                (go k (rs (n<1+n k)) σ (coeTrunc r₀ s₀ B e) v eq′)
      coeOpp _ (ctv-no _) eq′ = byRefl σ _ v eq′

      coeS0 : ∀ {s′} (sv : EndTmView s′) → coeWhnfS0 k σ s′ sv A e ≡ ok v → σ ⊢[ spec ] coe i0 s′ A e ⇛* v
      coeS0 etv-i0 eq′ = ⇛*-step (⇛-coe00 (⇛-refl e)) (go k (rs (n<1+n k)) σ e v eq′)
      coeS0 etv-i1 eq′ = coeOpp opp-01 (coeTyView A) eq′
      coeS0 (etv-no _) eq′ = byRefl σ _ v eq′

      coeS1 : ∀ {s′} (sv : EndTmView s′) → coeWhnfS1 k σ s′ sv A e ≡ ok v → σ ⊢[ spec ] coe i1 s′ A e ⇛* v
      coeS1 etv-i1 eq′ = ⇛*-step (⇛-coe11 (⇛-refl e)) (go k (rs (n<1+n k)) σ e v eq′)
      coeS1 etv-i0 eq′ = coeOpp opp-10 (coeTyView A) eq′
      coeS1 (etv-no _) eq′ = byRefl σ _ v eq′

      coeR : ∀ {r₂} (rv : EndTmView r₂) → coeWhnfR k σ r₂ rv s A e ≡ ok v → σ ⊢[ spec ] coe r₂ s A e ⇛* v
      coeR etv-i0 eq′ with whnf k σ s in seq
      ... | fail _ = ⊥-elim (fail≢ok eq′)
      ... | ok s′ =
        ⇛*-trans (coe-s-star (go k (rs (n<1+n k)) σ s s′ seq))
                 (coeS0 (endTmView s′) eq′)
      coeR etv-i1 eq′ with whnf k σ s in seq
      ... | fail _ = ⊥-elim (fail≢ok eq′)
      ... | ok s′ =
        ⇛*-trans (coe-s-star (go k (rs (n<1+n k)) σ s s′ seq))
                 (coeS1 (endTmView s′) eq′)
      coeR (etv-no _) eq′ = byRefl σ _ v eq′

    go (suc k) (acc rs) σ (hcom r s A x u0 u1 c) v eq with whnf k σ r in req
    ... | fail _ = ⊥-elim (fail≢ok eq)
    ... | ok r′ =
      ⇛*-trans (hcom-r-star (go k (rs (n<1+n k)) σ r r′ req))
               (hcomR (endTmView r′) eq)
      where
      hcomX01 : ∀ {x′} (xv : EndTmView x′)
        → hcomWhnfX01 k σ x′ xv A u0 u1 c ≡ ok v → σ ⊢[ spec ] hcom i0 i1 A x′ u0 u1 c ⇛* v
      hcomX01 etv-i0 eq′ = ⇛*-step (⇛-hcom01-0 (⇛-refl u0)) (go k (rs (n<1+n k)) σ (inst u0 i1) v eq′)
      hcomX01 etv-i1 eq′ = ⇛*-step (⇛-hcom01-1 (⇛-refl u1)) (go k (rs (n<1+n k)) σ (inst u1 i1) v eq′)
      hcomX01 (etv-no _) eq′ = byRefl σ _ v eq′

      hcomX10 : ∀ {x′} (xv : EndTmView x′)
        → hcomWhnfX10 k σ x′ xv A u0 u1 c ≡ ok v → σ ⊢[ spec ] hcom i1 i0 A x′ u0 u1 c ⇛* v
      hcomX10 etv-i0 eq′ = ⇛*-step (⇛-hcom10-0 (⇛-refl u0)) (go k (rs (n<1+n k)) σ (inst u0 i0) v eq′)
      hcomX10 etv-i1 eq′ = ⇛*-step (⇛-hcom10-1 (⇛-refl u1)) (go k (rs (n<1+n k)) σ (inst u1 i0) v eq′)
      hcomX10 (etv-no _) eq′ = byRefl σ _ v eq′

      hcomS0 : ∀ {s′} (sv : EndTmView s′)
        → hcomWhnfS0 k σ s′ sv A x u0 u1 c ≡ ok v → σ ⊢[ spec ] hcom i0 s′ A x u0 u1 c ⇛* v
      hcomS0 etv-i0 eq′ =
        ⇛*-step (⇛-hcom00 (⇛-refl x) (⇛-refl c)) (go k (rs (n<1+n k)) σ (inst c x) v eq′)
      hcomS0 etv-i1 eq′ with whnf k σ x in xeq
      ... | fail _ = ⊥-elim (fail≢ok eq′)
      ... | ok x′ =
        ⇛*-trans (hcom-x-star (go k (rs (n<1+n k)) σ x x′ xeq))
                 (hcomX01 (endTmView x′) eq′)
      hcomS0 (etv-no _) eq′ = byRefl σ _ v eq′

      hcomS1 : ∀ {s′} (sv : EndTmView s′)
        → hcomWhnfS1 k σ s′ sv A x u0 u1 c ≡ ok v → σ ⊢[ spec ] hcom i1 s′ A x u0 u1 c ⇛* v
      hcomS1 etv-i1 eq′ =
        ⇛*-step (⇛-hcom11 (⇛-refl x) (⇛-refl c)) (go k (rs (n<1+n k)) σ (inst c x) v eq′)
      hcomS1 etv-i0 eq′ with whnf k σ x in xeq
      ... | fail _ = ⊥-elim (fail≢ok eq′)
      ... | ok x′ =
        ⇛*-trans (hcom-x-star (go k (rs (n<1+n k)) σ x x′ xeq))
                 (hcomX10 (endTmView x′) eq′)
      hcomS1 (etv-no _) eq′ = byRefl σ _ v eq′

      hcomR : ∀ {r₂} (rv : EndTmView r₂)
        → hcomWhnfR k σ r₂ rv s A x u0 u1 c ≡ ok v → σ ⊢[ spec ] hcom r₂ s A x u0 u1 c ⇛* v
      hcomR etv-i0 eq′ with whnf k σ s in seq
      ... | fail _ = ⊥-elim (fail≢ok eq′)
      ... | ok s′ =
        ⇛*-trans (hcom-s-star (go k (rs (n<1+n k)) σ s s′ seq))
                 (hcomS0 (endTmView s′) eq′)
      hcomR etv-i1 eq′ with whnf k σ s in seq
      ... | fail _ = ⊥-elim (fail≢ok eq′)
      ... | ok s′ =
        ⇛*-trans (hcom-s-star (go k (rs (n<1+n k)) σ s s′ seq))
                 (hcomS1 (endTmView s′) eq′)
      hcomR (etv-no _) eq′ = byRefl σ _ v eq′

    go (suc k) (acc rs) σ (tsquash x y r) v eq with whnf k σ r in req
    ... | fail _ = ⊥-elim (fail≢ok eq)
    ... | ok r′ =
      ⇛*-trans (tsquash-r-star (go k (rs (n<1+n k)) σ r r′ req))
               (tsqR (endTmView r′) eq)
      where
      tsqR : ∀ {r2} (rv : EndTmView r2)
        → tsquashWhnf k σ r2 rv x y ≡ ok v → σ ⊢[ spec ] tsquash x y r2 ⇛* v
      tsqR etv-i0 eq′ = ⇛*-step (⇛-tsquash0 (⇛-refl x)) (go k (rs (n<1+n k)) σ x v eq′)
      tsqR etv-i1 eq′ = ⇛*-step (⇛-tsquash1 (⇛-refl y)) (go k (rs (n<1+n k)) σ y v eq′)
      tsqR (etv-no _) eq′ = byRefl σ _ v eq′

    go (suc k) (acc rs) σ (trec A B h f e) v eq with whnf k σ e in eeq
    ... | fail _ = ⊥-elim (fail≢ok eq)
    ... | ok e′ =
      ⇛*-trans (trec-e-star (go k (rs (n<1+n k)) σ e e′ eeq))
               (trecE (tincTmView e′) eq)
      where
      trecE : ∀ {e2} (tv : TincTmView e2)
        → trecWhnf k σ e2 tv A B h f ≡ ok v → σ ⊢[ spec ] trec A B h f e2 ⇛* v
      trecE (ttv-tinc a) eq′ =
        ⇛*-step (⇛-ιtrec (⇛-refl f) (⇛-refl a)) (go k (rs (n<1+n k)) σ (app f a) v eq′)
      trecE (ttv-no _) eq′ = byRefl σ _ v eq′

    go (suc k) (acc rs) σ (trunc A) v eq = byRefl σ (trunc A) v eq
    go (suc k) (acc rs) σ (tinc a) v eq = byRefl σ (tinc a) v eq

    go (suc k) (acc rs) σ (qeq a b rel r) v eq with whnf k σ r in req
    ... | fail _ = ⊥-elim (fail≢ok eq)
    ... | ok r′ =
      ⇛*-trans (qeq-r-star (go k (rs (n<1+n k)) σ r r′ req))
               (qeqR (endTmView r′) eq)
      where
      qeqR : ∀ {r2} (rv : EndTmView r2)
        → qeqWhnf r2 rv a b rel ≡ ok v → σ ⊢[ spec ] qeq a b rel r2 ⇛* v
      qeqR etv-i0 eq′ =
        subst (λ z → σ ⊢[ spec ] qeq a b rel i0 ⇛* z) (ok-inj eq′)
          (⇛*-one (⇛-qeq0 (⇛-refl a)))
      qeqR etv-i1 eq′ =
        subst (λ z → σ ⊢[ spec ] qeq a b rel i1 ⇛* z) (ok-inj eq′)
          (⇛*-one (⇛-qeq1 (⇛-refl b)))
      qeqR (etv-no _) eq′ = byRefl σ _ v eq′

    go (suc k) (acc rs) σ (qsquash p q r) v eq with whnf k σ r in req
    ... | fail _ = ⊥-elim (fail≢ok eq)
    ... | ok r′ =
      ⇛*-trans (qsquash-r-star (go k (rs (n<1+n k)) σ r r′ req))
               (qsqR (endTmView r′) eq)
      where
      qsqR : ∀ {r2} (rv : EndTmView r2)
        → qsquashWhnf k σ r2 rv p q ≡ ok v → σ ⊢[ spec ] qsquash p q r2 ⇛* v
      qsqR etv-i0 eq′ = ⇛*-step (⇛-qsquash0 (⇛-refl p)) (go k (rs (n<1+n k)) σ p v eq′)
      qsqR etv-i1 eq′ = ⇛*-step (⇛-qsquash1 (⇛-refl q)) (go k (rs (n<1+n k)) σ q v eq′)
      qsqR (etv-no _) eq′ = byRefl σ _ v eq′

    go (suc k) (acc rs) σ (qind A R B h f resp e) v eq with whnf k σ e in eeq
    ... | fail _ = ⊥-elim (fail≢ok eq)
    ... | ok e′ =
      ⇛*-trans (qind-e-star (go k (rs (n<1+n k)) σ e e′ eeq))
               (qindE (qclsTmView e′) eq)
      where
      qindE : ∀ {e2} (qv : QclsTmView e2)
        → qindWhnf k σ e2 qv A R B h f resp ≡ ok v → σ ⊢[ spec ] qind A R B h f resp e2 ⇛* v
      qindE (qtv-qcls a) eq′ =
        ⇛*-step (⇛-ιqind (⇛-refl f) (⇛-refl a)) (go k (rs (n<1+n k)) σ (app f a) v eq′)
      qindE (qtv-no _) eq′ = byRefl σ _ v eq′

    go (suc k) (acc rs) σ (quot A R) v eq = byRefl σ (quot A R) v eq
    go (suc k) (acc rs) σ (qcls a) v eq = byRefl σ (qcls a) v eq
    go (suc k) (acc rs) σ (pdiscr b p) v eq with whnf k σ p in weq
    ... | fail _ = ⊥-elim (fail≢ok eq)
    ... | ok p′ with go k (rs (n<1+n k)) σ p p′ weq | ok-inj eq
    ... | r | refl = pdiscr-p-star r

