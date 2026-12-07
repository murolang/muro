------------------------------------------------------------------------
-- From an accepting check to a Descends or At walk, for one
-- non-mutual definition.
--
-- The walker is structural on InWalk. InWalk is the fragment without
-- data elimination, a ν, an unfold, an uncons, or a constructor head.
-- A constructor application is checked by checkCtorApp, which does not
-- run checkRec, and it is outside this walk. Machine words are outside
-- Frag, so they are outside InWalk.
--
-- check of a non-check-form whose spine is not a constructor is
-- inferConv, so fromAt calls fromInf on the same witness and fromInf
-- calls fromAt only on a subterm. A λ whose expected type is not a Π
-- does the same. That same-size step is the checker's, and the next
-- call is on a subterm, so the size-change principle accepts it.
-- The domain a viewPi returns is a parameter of the recursive call,
-- never the thing the call recurses on: it is not a subterm.
--
-- Helpers invert one checker clause with the equation the clause
-- produced. They do not call lookupDef a second time, and they do not
-- pass σ to checkRecGo. checkRecGo rs t is applied positionally inside
-- the certificate this module reuses.
--
-- accepted-single is the descent certificate for one definition whose
-- block is exactly [self] and whose signature is FragSig. ⊢ is not
-- changed. Fuel is the checker's bound and is not part of Descends
-- or At. A run that stops for lack of fuel does not satisfy the
-- equation. The certificate is DefDescends, CallsA, and CallBelowA
-- (the height decrease of every application, by app-fun-< and
-- app-arg-<). calls-wf is a separate fact about every walk of the
-- signature. The certificate does not return it. It is not
-- accessibility of a computed number. The callee argument is a
-- variable. This is not evaluation, not normalisation, and not
-- Empty-evid.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.DescentAccept where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃; Σ)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Unit.Base using (⊤; tt)
import Data.Vec.Base as Vec
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; subst)

open import Muro.Base
open import Muro.Syntax
open import Muro.Subst
open import Muro.Spine
open import Muro.Frag
open import Muro.Check
open import Muro.Convert using (_⊢[_]_≈_)
open import Muro.Descent
open import Muro.Soundness.Conv using (whnf-≈; whnf-Frag)
open import Muro.Soundness.Views using (viewPi-sound; FragCtx-ext)

------------------------------------------------------------------------
-- Terms the walker covers.
------------------------------------------------------------------------

data InWalk {n} : Tm n → Set where
  iw-var   : ∀ {x} → InWalk (var x)
  iw-ze    : InWalk ze
  iw-su    : ∀ {t} → InWalk t → InWalk (su t)
  iw-nat   : InWalk nat
  iw-one   : InWalk one
  iw-unit  : InWalk unit
  iw-empty : InWalk empty
  iw-typ   : InWalk typ
  iw-pi    : ∀ {q A B} → InWalk A → InWalk B → InWalk (pi q A B)
  iw-lam   : ∀ {q A t} → InWalk A → InWalk t → InWalk (lam q A t)
  iw-app   : ∀ {f a} → InWalk f → InWalk a → InWalk (app f a)
  iw-ann   : ∀ {e A} → InWalk e → InWalk A → InWalk (ann e A)
  iw-def   : ∀ {i} → InWalk (def i)
  iw-mNat  : ∀ {e P z s} → InWalk e → InWalk P → InWalk z → InWalk s
           → InWalk (mNat e P z s)
  iw-rfl   : InWalk rfl

inWalk-Frag : ∀ {n} {t : Tm n} → InWalk t → Frag t
inWalk-Frag iw-var = f-var
inWalk-Frag iw-ze = f-ze
inWalk-Frag (iw-su iw) = f-su (inWalk-Frag iw)
inWalk-Frag iw-nat = f-nat
inWalk-Frag iw-one = f-one
inWalk-Frag iw-unit = f-unit
inWalk-Frag iw-empty = f-empty
inWalk-Frag iw-typ = f-typ
inWalk-Frag (iw-pi iwA iwB) = f-pi (inWalk-Frag iwA) (inWalk-Frag iwB)
inWalk-Frag (iw-lam iwA iwt) = f-lam (inWalk-Frag iwA) (inWalk-Frag iwt)
inWalk-Frag (iw-app iwf iwa) = f-app (inWalk-Frag iwf) (inWalk-Frag iwa)
inWalk-Frag (iw-ann iwe iwA) = f-ann (inWalk-Frag iwe) (inWalk-Frag iwA)
inWalk-Frag iw-def = f-def
inWalk-Frag (iw-mNat iwe iwP iwz iws) =
  f-mNat (inWalk-Frag iwe) (inWalk-Frag iwP) (inWalk-Frag iwz) (inWalk-Frag iws)
inWalk-Frag iw-rfl = f-rfl

nilCtx : FragCtx Vec.[]
nilCtx ()

-- No InWalk term is a constructor spine, so check of one reduces to
-- inferConv rather than checkCtorApp.
noCtorSpine : ∀ {n i j as} {t : Tm n}
  → InWalk t → Spine (ctor i j) as t → ⊥
noCtorSpine iw-var ()
noCtorSpine iw-ze ()
noCtorSpine (iw-su _) ()
noCtorSpine iw-nat ()
noCtorSpine iw-one ()
noCtorSpine iw-unit ()
noCtorSpine iw-empty ()
noCtorSpine iw-typ ()
noCtorSpine (iw-pi _ _) ()
noCtorSpine (iw-lam _ _) ()
noCtorSpine (iw-app iwf _) (sp-snoc sp) = noCtorSpine iwf sp
noCtorSpine (iw-ann _ _) ()
noCtorSpine iw-def ()
noCtorSpine (iw-mNat _ _ _ _) ()
noCtorSpine iw-rfl ()

ctorSpine-none : ∀ {n} {t : Tm n} → InWalk t → ctorSpine t ≡ nothing
ctorSpine-none {t = t} iw with ctorSpine t in ceq
... | nothing = refl
... | just (i , j , as) = ⊥-elim (noCtorSpine iw (ctorSpine-just ceq))

viewPi-≈ : ∀ k σ {n} {T : Tm n} {q A B} → FragSig σ → Frag T
  → viewPi k σ T ≡ ok (q , A , B) → σ ⊢[ spec ] T ≈ pi q A B
viewPi-≈ k σ fs FT eq = whnf-≈ k σ fs FT (viewPi-sound k σ eq)

viewPi-Frag : ∀ k σ {n} {T : Tm n} {q A B} → FragSig σ → Frag T
  → viewPi k σ T ≡ ok (q , A , B) → Frag A × Frag B
viewPi-Frag k σ fs FT eq with whnf-Frag k σ fs FT (viewPi-sound k σ eq)
... | f-pi FA FB = FA , FB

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
    infEq : infer k σ (lamRec rs) (ext Γ q A) m t ≡ ok (B , uses)
    tyEq : T ≡ pi q A B

lam-open : ∀ {n} k σ (rs : RecSt n) (Γ : Ctx n) m q A t {T u} hd
  → infer′ k σ rs Γ (lam q A t) m hd ≡ ok (T , u)
  → LamInf k σ rs Γ m q A t T u
lam-open k σ rs Γ m q A t hd eq with checkTy k σ rs Γ A in teq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with (if eqQty q reuse then isCopy k σ A >>= guard notCopy else ok tt)
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with infer k σ (lamRec rs) (ext Γ q A) m t in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (B , u₀ Vec.∷ us) with checkBound m q u₀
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
         → check k σ (lamRec rs) (ext Γ q A′) m t B ≡ ok w
         → LamPath k σ rs Γ m q A t T u

lam-path : ∀ {n u} k σ (rs : RecSt n) (Γ : Ctx n) m q A t T
  → check k σ rs Γ m (lam q A t) T ≡ ok u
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
... | ok tt with check k σ (lamRec rs) (ext Γ q A′) m t B in beq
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

-- check′ unfolds only for a concrete constructor. It is then
-- checkAgainst of viewData and ctorSpine. ctorSpine of an InWalk term
-- is nothing. viewData is stuck on an abstract goal, so it is split
-- before checkAgainst reduces to inferConv. lam and rfl are check
-- forms; their check is not this clause.
againstInv : ∀ {n u} k σ (rs : RecSt n) (Γ : Ctx n) m (e : Tm n) T
  → checkAgainst k σ rs Γ m e T (viewData k σ T) nothing ≡ ok u
  → inferConv k σ rs Γ m e T ≡ ok u
againstInv k σ rs Γ m e T eq with viewData k σ T
... | fail _ = eq
... | ok (_ , _ , _) = eq

toInfer : ∀ {n u} k σ (rs : RecSt n) (Γ : Ctx n) m {e : Tm n} {T}
  → (iw : InWalk e) → isCheckForm e ≡ false
  → check k σ rs Γ m e T ≡ ok u
  → inferConv k σ rs Γ m e T ≡ ok u
toInfer k σ rs Γ m {T = T} (iw-var {x = x}) p eq =
  againstInv k σ rs Γ m (var x) T eq
toInfer k σ rs Γ m {T = T} iw-ze p eq =
  againstInv k σ rs Γ m ze T eq
toInfer k σ rs Γ m {T = T} (iw-su {t = t} iw) p eq =
  againstInv k σ rs Γ m (su t) T eq
toInfer k σ rs Γ m {T = T} iw-nat p eq =
  againstInv k σ rs Γ m nat T eq
toInfer k σ rs Γ m {T = T} iw-one p eq =
  againstInv k σ rs Γ m one T eq
toInfer k σ rs Γ m {T = T} iw-unit p eq =
  againstInv k σ rs Γ m unit T eq
toInfer k σ rs Γ m {T = T} iw-empty p eq =
  againstInv k σ rs Γ m empty T eq
toInfer k σ rs Γ m {T = T} iw-typ p eq =
  againstInv k σ rs Γ m typ T eq
toInfer k σ rs Γ m {T = T} (iw-pi {q = q} {A = A} {B = B} iwA iwB) p eq =
  againstInv k σ rs Γ m (pi q A B) T eq
toInfer k σ rs Γ m (iw-lam _ _) p eq = ⊥-elim (true≢false p)
toInfer {u = u} k σ rs Γ m {T = T} (iw-app {f = f} {a = a} iwf iwa) p eq =
  againstInv k σ rs Γ m (app f a) T
    (subst (λ c → checkAgainst k σ rs Γ m (app f a) T (viewData k σ T) c ≡ ok u)
           (ctorSpine-none (iw-app iwf iwa)) eq)
toInfer k σ rs Γ m {T = T} (iw-ann {e = e} {A = A} iwe iwA) p eq =
  againstInv k σ rs Γ m (ann e A) T eq
toInfer k σ rs Γ m {T = T} (iw-def {i = i}) p eq =
  againstInv k σ rs Γ m (def i) T eq
toInfer k σ rs Γ m {T = T} (iw-mNat {e = e} {P = P} {z = z} {s = s} iwe iwP iwz iws) p eq =
  againstInv k σ rs Γ m (mNat e P z s) T eq
toInfer k σ rs Γ m iw-rfl p eq = ⊥-elim (true≢false p)

asInfer : ∀ {n u} k σ (rs : RecSt n) (Γ : Ctx n) m {e : Tm n} {T}
  → (iw : InWalk e) → isCheckForm e ≡ false
  → check k σ rs Γ m e T ≡ ok u
  → inferConv k σ rs Γ m e T ≡ ok u
asInfer k σ rs Γ m iw p eq = toInfer k σ rs Γ m iw p eq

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
checkTy-elab _ _ _ _ p iw-typ = ⊥-elim (true≢false p)
checkTy-elab _ _ _ _ p (iw-pi _ _) = ⊥-elim (true≢false p)
checkTy-elab k σ rs Γ _ (iw-lam _ _) = refl
checkTy-elab k σ rs Γ _ (iw-app _ _) = refl
checkTy-elab k σ rs Γ _ (iw-ann _ _) = refl
checkTy-elab k σ rs Γ _ iw-def = refl
checkTy-elab k σ rs Γ _ (iw-mNat _ _ _ _) = refl
checkTy-elab k σ rs Γ _ iw-rfl = refl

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
-- The walker. Structural on InWalk. Frag of an inferred type is
-- returned so the next viewPi has a fragment witness. The expected
-- type of a checked subterm is a parameter.
------------------------------------------------------------------------

mutual
  fromInf : ∀ {n} {t : Tm n} {T u} k σ (rs : RecSt n) (Γ : Ctx n) m hd
    → FragSig σ → FragCtx Γ → (iw : InWalk t) → Frag t
    → infer′ k σ rs Γ t m hd ≡ ok (T , u)
    → Descends σ m hd rs t × Frag T

  fromAt : ∀ {n} {e : Tm n} {T u} k σ (rs : RecSt n) (Γ : Ctx n) m
    → FragSig σ → FragCtx Γ → (iw : InWalk e) → Frag e → Frag T
    → check k σ rs Γ m e T ≡ ok u
    → At σ m rs e T

  fromTy : ∀ {n} {t : Tm n} k σ (rs : RecSt n) (Γ : Ctx n)
    → FragSig σ → FragCtx Γ → (iw : InWalk t) → Frag t
    → checkTy k σ rs Γ t ≡ ok tt
    → Descends σ spec false rs t

  fromLam : ∀ {n} {q A t T u} k σ (rs : RecSt n) (Γ : Ctx n) m
    → FragSig σ → FragCtx Γ
    → (iw : InWalk (lam q A t)) → Frag (lam q A t) → Frag T
    → LamPath k σ rs Γ m q A t T u
    → At σ m rs (lam q A t) T

  elseAt : ∀ {n} {e : Tm n} {T u} k σ (rs : RecSt n) (Γ : Ctx n) m
    → FragSig σ → FragCtx Γ → (iw : InWalk e) → Frag e → Frag T
    → isCheckForm e ≡ false
    → check k σ rs Γ m e T ≡ ok u
    → At σ m rs e T

  fromInf {t = var x} k σ rs Γ m hd fs FΓ (iw-var {x = x}) f-var eq =
    var-done k σ rs Γ m hd FΓ eq
  fromInf {t = ze} {T = T} {u = u} k σ rs Γ m hd fs FΓ iw-ze f-ze eq =
    ze-done {k = k} {σ = σ} {Γ = Γ} {m = m} {hd = hd} {T = T} {u = u} rs eq
  fromInf {t = su t} k σ rs Γ m hd fs FΓ (iw-su iw) (f-su Ft) eq =
    let o = su-open {hd = hd} k σ rs Γ m t eq
    in d-su (fromAt k σ rs Γ m fs FΓ iw Ft f-nat (SuGo.cEq o))
     , subst Frag (sym (SuGo.tyEq o)) f-nat
  fromInf {t = nat} {T = T} {u = u} k σ rs Γ m hd fs FΓ iw-nat f-nat eq =
    nat-done {k = k} {σ = σ} {Γ = Γ} {hd = hd} {T = T} {u = u} m rs eq
  fromInf {t = one} {T = T} {u = u} k σ rs Γ m hd fs FΓ iw-one f-one eq =
    one-done {k = k} {σ = σ} {Γ = Γ} {m = m} {hd = hd} {T = T} {u = u} rs eq
  fromInf k σ rs Γ m hd fs FΓ iw-unit f-unit eq = unit-done m rs eq
  fromInf k σ rs Γ m hd fs FΓ iw-empty f-empty eq = empty-done m rs eq
  fromInf k σ rs Γ m hd fs FΓ iw-typ f-typ eq = typ-done m rs eq
  fromInf k σ rs Γ run hd fs FΓ (iw-pi _ _) _ eq = ⊥-elim (fail≢ok eq)
  fromInf k σ rs Γ evid hd fs FΓ (iw-pi _ _) _ eq = ⊥-elim (fail≢ok eq)
  fromInf {t = pi q A B} k σ rs Γ spec hd fs FΓ (iw-pi iwA iwB) (f-pi FA FB) eq =
    let o = pi-open k σ rs Γ q A B hd eq
    in d-pi (fromTy k σ rs Γ fs FΓ iwA FA (PiGo.tyA o))
            (fromAt k σ (extRec rs false false) (ext Γ q A) spec fs (FragCtx-ext FΓ FA)
                    iwB FB f-typ (PiGo.bdB o))
     , subst Frag (sym (PiGo.tyEq o)) f-typ
  fromInf {t = lam q A t} k σ rs Γ m hd fs FΓ (iw-lam iwA iwt) (f-lam FA Ft) eq =
    let o = lam-open k σ rs Γ m q A t hd eq
        body = fromInf k σ (lamRec rs) (ext Γ q A) m false fs (FragCtx-ext FΓ FA)
                      iwt Ft (LamInf.infEq o)
    in d-lam (fromTy k σ rs Γ fs FΓ iwA FA (LamInf.tyA o)) (proj₁ body)
     , subst Frag (sym (LamInf.tyEq o)) (f-pi FA (proj₂ body))
  fromInf {t = app f a} k σ rs Γ m hd fs FΓ (iw-app iwf iwa) (f-app Ff Fa) eq =
    let o = app-open k σ rs Γ m hd f a eq
        head = fromInf k σ rs Γ m true fs FΓ iwf Ff (AppGo.hdEq o)
        domF = proj₁ (viewPi-Frag k σ fs (proj₂ head) (AppGo.piEq o))
        codF = proj₂ (viewPi-Frag k σ fs (proj₂ head) (AppGo.piEq o))
    in d-app (checkRec-sound m hd rs (app f a) (AppGo.recEq o))
             (proj₁ head)
             (fromAt k σ rs Γ (fieldMode (AppGo.qty o) m) fs FΓ iwa Fa domF (AppGo.argEq o))
     , subst Frag (sym (AppGo.tyEq o)) (Frag-inst codF Fa)
  fromInf {t = ann e A} k σ rs Γ m hd fs FΓ (iw-ann iwe iwA) (f-ann Fe FA) eq =
    let o = ann-open k σ rs Γ m e A hd eq
    in d-ann (fromTy k σ rs Γ fs FΓ iwA FA (AnnGo.tyA o))
             (fromAt k σ rs Γ m fs FΓ iwe Fe FA (AnnGo.bdE o))
     , subst Frag (sym (AnnGo.tyEq o)) FA
  fromInf {n} {t = def i} k σ rs Γ m hd fs FΓ iw-def f-def eq =
    let o = def-open k σ rs Γ m hd i eq
    in d-def (selfApplied-sound m hd rs i (DefGo.selfEq o))
     , subst Frag (sym (DefGo.tyEq o))
         (Frag-closed (proj₁ (FragSig.defs fs i (DefGo.d o) (DefGo.lk o))))
  fromInf {t = mNat e P z s} k σ rs Γ m hd fs FΓ (iw-mNat iwe iwP iwz iws) (f-mNat Fe FP Fz Fs) eq =
    let o = nat-open k σ rs Γ m e P z s hd eq
    in d-mNat (fromAt k σ rs Γ m fs FΓ iwe Fe f-nat (NatGo.eEq o))
              (fromTy k σ (extRec rs false false) (ext Γ affine nat) fs (FragCtx-ext FΓ f-nat)
                      iwP FP (NatGo.pEq o))
              (fromAt k σ rs Γ m fs FΓ iwz Fz (Frag-inst FP f-ze) (NatGo.zEq o))
              (fromAt k σ (extRec rs (scrutOk rs e) (scrutOk rs e))
                      (ext Γ (predQty Γ e) nat) m fs (FragCtx-ext FΓ f-nat)
                      iws Fs (Frag-motSuc FP) (NatGo.sEq o))
     , subst Frag (sym (NatGo.tyEq o)) (Frag-inst FP Fe)
  fromInf k σ rs Γ m hd fs FΓ iw-rfl f-rfl eq = ⊥-elim (fail≢ok eq)

  fromAt {e = lam q A t} {T = T} k σ rs Γ m fs FΓ iw@(iw-lam _ _) Fe FT eq =
    fromLam k σ rs Γ m fs FΓ iw Fe FT (lam-path k σ rs Γ m q A t T eq)
  fromAt k σ rs Γ m fs FΓ iw-rfl _ _ _ = at-rfl
  fromAt k σ rs Γ m fs FΓ iw@iw-var Fe FT eq = elseAt k σ rs Γ m fs FΓ iw Fe FT refl eq
  fromAt k σ rs Γ m fs FΓ iw@iw-ze Fe FT eq = elseAt k σ rs Γ m fs FΓ iw Fe FT refl eq
  fromAt k σ rs Γ m fs FΓ iw@(iw-su _) Fe FT eq = elseAt k σ rs Γ m fs FΓ iw Fe FT refl eq
  fromAt k σ rs Γ m fs FΓ iw@iw-nat Fe FT eq = elseAt k σ rs Γ m fs FΓ iw Fe FT refl eq
  fromAt k σ rs Γ m fs FΓ iw@iw-one Fe FT eq = elseAt k σ rs Γ m fs FΓ iw Fe FT refl eq
  fromAt k σ rs Γ m fs FΓ iw@iw-unit Fe FT eq = elseAt k σ rs Γ m fs FΓ iw Fe FT refl eq
  fromAt k σ rs Γ m fs FΓ iw@iw-empty Fe FT eq = elseAt k σ rs Γ m fs FΓ iw Fe FT refl eq
  fromAt k σ rs Γ m fs FΓ iw@iw-typ Fe FT eq = elseAt k σ rs Γ m fs FΓ iw Fe FT refl eq
  fromAt k σ rs Γ m fs FΓ iw@(iw-pi _ _) Fe FT eq = elseAt k σ rs Γ m fs FΓ iw Fe FT refl eq
  fromAt k σ rs Γ m fs FΓ iw@(iw-app _ _) Fe FT eq = elseAt k σ rs Γ m fs FΓ iw Fe FT refl eq
  fromAt k σ rs Γ m fs FΓ iw@(iw-ann _ _) Fe FT eq = elseAt k σ rs Γ m fs FΓ iw Fe FT refl eq
  fromAt k σ rs Γ m fs FΓ iw@iw-def Fe FT eq = elseAt k σ rs Γ m fs FΓ iw Fe FT refl eq
  fromAt k σ rs Γ m fs FΓ iw@(iw-mNat _ _ _ _) Fe FT eq =
    elseAt k σ rs Γ m fs FΓ iw Fe FT refl eq

  fromTy k σ rs Γ fs FΓ iw-typ _ _ = d-typ
  fromTy {t = pi q A B} k σ rs Γ fs FΓ (iw-pi iwA iwB) (f-pi FA FB) eq =
    let o = ty-open k σ rs Γ q A B eq
    in d-knd (fromTy k σ rs Γ fs FΓ iwA FA (TyGo.dom o))
             (fromTy k σ (extRec rs false false) (ext Γ q A) fs (FragCtx-ext FΓ FA)
                     iwB FB (TyGo.cod o))
  fromTy k σ rs Γ fs FΓ iw@iw-var ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@iw-ze ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@(iw-su _) ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@iw-nat ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@iw-one ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@iw-unit ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@iw-empty ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@(iw-lam _ _) ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@(iw-app _ _) ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@(iw-ann _ _) ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@iw-def ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@(iw-mNat _ _ _ _) ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))
  fromTy k σ rs Γ fs FΓ iw@iw-rfl ft eq =
    proj₁ (fromInf k σ rs Γ spec false fs FΓ iw ft
             (InfEq.ieq (chainTy k σ rs Γ refl iw eq)))

  fromLam {q = q} {A = A} {t = t} {T = T} k σ rs Γ m fs FΓ iw@(iw-lam _ _) Fe FT (lp-inf cv) =
    at-lam-conv (proj₁ (fromInf k σ rs Γ m false fs FΓ iw Fe
                          (InfEq.ieq (inferEq k σ rs Γ m (lam q A t) T cv))))
  fromLam {q = q} k σ rs Γ m fs FΓ (iw-lam iwA iwt) (f-lam FA Ft) FT (lp-chk {A′ = A′} {B = B} veq teq beq) =
    let FA′ = proj₁ (viewPi-Frag k σ fs FT veq)
        FB  = proj₂ (viewPi-Frag k σ fs FT veq)
    in at-lam (viewPi-≈ k σ fs FT veq)
              (fromTy k σ rs Γ fs FΓ iwA FA teq)
              (fromAt k σ (lamRec rs) (ext Γ q A′) m fs (FragCtx-ext FΓ FA′) iwt Ft FB beq)

  elseAt {e = e} {T = T} k σ rs Γ m fs FΓ iw Fe FT p eq =
    at-else p (proj₁ (fromInf k σ rs Γ m false fs FΓ iw Fe
                        (InfEq.ieq (inferEq k σ rs Γ m e T (asInfer k σ rs Γ m iw p eq)))))

-- One accepted definition whose block is exactly [self] and whose
-- signature is FragSig. lk is the lookupDef equation the checker
-- produced. The component equality is the caller's; it is not derived
-- from the strongly connected component. The certificate is
-- single-descends: DefDescends, CallsA, and the strict height
-- decrease of every application in the walk (CallBelowA). calls-wf
-- is not part of it.
accepted-single : ∀ k σ i (d : Def) ps (u : UseVec 0)
  → (lk : lookupDef σ i ≡ ok d)
  → component σ i ≡ i ∷ []
  → (fs : FragSig σ)
  → (iw : InWalk (Def.dbody d))
  → check k σ (defRec σ i ps) Vec.[] (Def.dmode d) (Def.dbody d) (Def.dtype d) ≡ ok u
  → Σ (At σ (Def.dmode d) (defRec σ i ps) (Def.dbody d) (Def.dtype d)) λ δ →
      DefDescends σ i × CallsA δ × CallBelowA δ
accepted-single k σ i d ps u lk blk fs iw eq =
  δ , single-descends σ i d ps lk blk δ
  where
  FT = proj₁ (FragSig.defs fs i d lk)
  δ  = fromAt k σ (defRec σ i ps) Vec.[] (Def.dmode d) fs nilCtx iw (inWalk-Frag iw) FT eq
