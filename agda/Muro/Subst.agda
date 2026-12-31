------------------------------------------------------------------------
-- Substitution on de Bruijn terms.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.Subst where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Nat.Base using (ℕ; zero; suc)

open import Muro.Base
open import Muro.Syntax

------------------------------------------------------------------------
-- Renaming and substitution (de Bruijn).
------------------------------------------------------------------------

lift : ∀ {n m} → (Fin n → Fin m) → Fin (suc n) → Fin (suc m)
lift ρ zero    = zero
lift ρ (suc i) = suc (ρ i)

mutual
  ren : ∀ {n m} → (Fin n → Fin m) → Tm n → Tm m
  ren ρ (var i)       = var (ρ i)
  ren ρ typ           = typ
  ren ρ (pi q A B)    = pi q (ren ρ A) (ren (lift ρ) B)
  ren ρ (lam q A t)   = lam q (ren ρ A) (ren (lift ρ) t)
  ren ρ (app f a)     = app (ren ρ f) (ren ρ a)
  ren ρ nat           = nat
  ren ρ ze            = ze
  ren ρ (su t)        = su (ren ρ t)
  ren ρ unit          = unit
  ren ρ one           = one
  ren ρ empty         = empty
  ren ρ (dty i)       = dty i
  ren ρ (ctor i j)    = ctor i j
  ren ρ (mData e P ars bs)= mData (ren ρ e) (ren (lift ρ) P) ars (renList ρ bs)
  ren ρ (mNat e P z s)= mNat (ren ρ e) (ren (lift ρ) P) (ren ρ z) (ren (lift ρ) s)
  ren ρ (mEmp e P)    = mEmp (ren ρ e) (ren (lift ρ) P)
  ren ρ (mUnit e P u) = mUnit (ren ρ e) (ren (lift ρ) P) (ren ρ u)
  ren ρ (idt A a b)   = idt (ren ρ A) (ren ρ a) (ren ρ b)
  ren ρ rfl           = rfl
  ren ρ (rwt e P t)   = rwt (ren ρ e) (ren (lift ρ) P) (ren ρ t)
  ren ρ (def i)       = def i
  ren ρ (ann e A)     = ann (ren ρ e) (ren ρ A)
  ren ρ (prod A B)    = prod (ren ρ A) (ren ρ B)
  ren ρ (pair a b)    = pair (ren ρ a) (ren ρ b)
  ren ρ (letp e t)    = letp (ren ρ e) (ren (lift (lift ρ)) t)
  ren ρ (nu F)        = nu (ren (lift ρ) F)
  ren ρ (unf s f)     = unf (ren ρ s) (ren ρ f)
  ren ρ (ucons s)     = ucons (ren ρ s)
  ren ρ i64           = i64
  ren ρ f32ty         = f32ty
  ren ρ (tensor d s)  = tensor (ren ρ d) (ren ρ s)
  ren ρ (addi x y)    = addi (ren ρ x) (ren ρ y)
  ren ρ (muli x y)    = muli (ren ρ x) (ren ρ y)
  ren ρ (addt t u)    = addt (ren ρ t) (ren ρ u)
  ren ρ (toi64 t)     = toi64 (ren ρ t)
  ren ρ (packi x y)   = packi (ren ρ x) (ren ρ y)
  ren ρ (word op ts)  = word op (renList ρ ts)
  ren ρ (f32 op ts)   = f32 op (renList ρ ts)
  ren ρ ivl           = ivl
  ren ρ i0            = i0
  ren ρ i1            = i1
  ren ρ (pathP A a b) = pathP (ren (lift ρ) A) (ren ρ a) (ren ρ b)
  ren ρ (plam t)      = plam (ren (lift ρ) t)
  ren ρ (papp p r)    = papp (ren ρ p) (ren ρ r)
  ren ρ (coe r s A e) = coe (ren ρ r) (ren ρ s) (ren (lift ρ) A) (ren ρ e)
  ren ρ (hcom r s A x u0 u1 c) =
    hcom (ren ρ r) (ren ρ s) (ren (lift ρ) A) (ren ρ x)
         (ren (lift ρ) u0) (ren (lift ρ) u1) (ren (lift ρ) c)
  ren ρ (trunc A) = trunc (ren ρ A)
  ren ρ (tinc a) = tinc (ren ρ a)
  ren ρ (tsquash x y r) = tsquash (ren ρ x) (ren ρ y) (ren ρ r)
  ren ρ (trec A B h f e) = trec (ren ρ A) (ren ρ B) (ren ρ h) (ren ρ f) (ren ρ e)
  ren ρ (quot A R) = quot (ren ρ A) (ren ρ R)
  ren ρ (qcls a) = qcls (ren ρ a)
  ren ρ (qeq a b rel r) = qeq (ren ρ a) (ren ρ b) (ren ρ rel) (ren ρ r)
  ren ρ (qsquash p q r) = qsquash (ren ρ p) (ren ρ q) (ren ρ r)
  ren ρ (qind A R B h f resp e) =
    qind (ren ρ A) (ren ρ R) (ren ρ B) (ren ρ h) (ren ρ f) (ren ρ resp) (ren ρ e)
  ren ρ (pdiscr b p) = pdiscr (ren ρ b) (ren ρ p)

  renList : ∀ {n m} → (Fin n → Fin m) → List (Tm n) → List (Tm m)
  renList ρ []       = []
  renList ρ (t ∷ ts) = ren ρ t ∷ renList ρ ts

wk : ∀ {n} → Tm n → Tm (suc n)
wk = ren suc

-- Stream A = ν X. A × X
stream : ∀ {n} → Tm n → Tm n
stream A = nu (prod (wk A) (var zero))

------------------------------------------------------------------------
-- Partial renaming: the map may refuse a variable, and then so does the
-- term. strengthen₂ undoes a double weakening where possible: it is how
-- Check decides whether the type inferred for a let body mentions the
-- two components (SubstLemmas.strengthen₂-sound).
------------------------------------------------------------------------

liftM : ∀ {n m} → (Fin n → Result (Fin m)) → Fin (suc n) → Result (Fin (suc m))
liftM ρ zero    = ok zero
liftM ρ (suc i) = suc <$> ρ i

mutual
  renM : ∀ {n m} → (Fin n → Result (Fin m)) → Tm n → Result (Tm m)
  renM ρ (var i) = var <$> ρ i
  renM ρ typ = ok typ
  renM ρ (pi q A B) = (pi q) <$> renM ρ A ⊛ renM (liftM ρ) B
  renM ρ (lam q A t) = (lam q) <$> renM ρ A ⊛ renM (liftM ρ) t
  renM ρ (app f a) = app <$> renM ρ f ⊛ renM ρ a
  renM ρ nat = ok nat
  renM ρ ze = ok ze
  renM ρ (su t) = su <$> renM ρ t
  renM ρ unit = ok unit
  renM ρ one = ok one
  renM ρ empty = ok empty
  renM ρ (dty i) = ok (dty i)
  renM ρ (ctor i j) = ok (ctor i j)
  renM ρ (mData e P ars bs) = (λ e′ P′ bs′ → mData e′ P′ ars bs′) <$> renM ρ e ⊛ renM (liftM ρ) P ⊛ renMList ρ bs
  renM ρ (mNat e P z s) = mNat <$> renM ρ e ⊛ renM (liftM ρ) P ⊛ renM ρ z ⊛ renM (liftM ρ) s
  renM ρ (mEmp e P) = mEmp <$> renM ρ e ⊛ renM (liftM ρ) P
  renM ρ (mUnit e P u) = mUnit <$> renM ρ e ⊛ renM (liftM ρ) P ⊛ renM ρ u
  renM ρ (idt A a b) = idt <$> renM ρ A ⊛ renM ρ a ⊛ renM ρ b
  renM ρ rfl = ok rfl
  renM ρ (rwt e P t) = rwt <$> renM ρ e ⊛ renM (liftM ρ) P ⊛ renM ρ t
  renM ρ (def i) = ok (def i)
  renM ρ (ann e A) = ann <$> renM ρ e ⊛ renM ρ A
  renM ρ (prod A B) = prod <$> renM ρ A ⊛ renM ρ B
  renM ρ (pair a b) = pair <$> renM ρ a ⊛ renM ρ b
  renM ρ (letp e t) = letp <$> renM ρ e ⊛ renM (liftM (liftM ρ)) t
  renM ρ (nu F) = nu <$> renM (liftM ρ) F
  renM ρ (unf s f) = unf <$> renM ρ s ⊛ renM ρ f
  renM ρ (ucons s) = ucons <$> renM ρ s
  renM ρ i64 = ok i64
  renM ρ f32ty = ok f32ty
  renM ρ (tensor d s) = tensor <$> renM ρ d ⊛ renM ρ s
  renM ρ (addi x y) = addi <$> renM ρ x ⊛ renM ρ y
  renM ρ (muli x y) = muli <$> renM ρ x ⊛ renM ρ y
  renM ρ (addt t u) = addt <$> renM ρ t ⊛ renM ρ u
  renM ρ (toi64 t) = toi64 <$> renM ρ t
  renM ρ (packi x y) = packi <$> renM ρ x ⊛ renM ρ y
  renM ρ (word op ts) = word op <$> renMList ρ ts
  renM ρ (f32 op ts)  = f32 op <$> renMList ρ ts
  renM ρ ivl          = ok ivl
  renM ρ i0           = ok i0
  renM ρ i1           = ok i1
  renM ρ (pathP A a b) = pathP <$> renM (liftM ρ) A ⊛ renM ρ a ⊛ renM ρ b
  renM ρ (plam t)     = plam <$> renM (liftM ρ) t
  renM ρ (papp p r)   = papp <$> renM ρ p ⊛ renM ρ r
  renM ρ (coe r s A e) = coe <$> renM ρ r ⊛ renM ρ s ⊛ renM (liftM ρ) A ⊛ renM ρ e
  renM ρ (hcom r s A x u0 u1 c) =
    hcom <$> renM ρ r ⊛ renM ρ s ⊛ renM (liftM ρ) A ⊛ renM ρ x
         ⊛ renM (liftM ρ) u0 ⊛ renM (liftM ρ) u1 ⊛ renM (liftM ρ) c
  renM ρ (trunc A) = trunc <$> renM ρ A
  renM ρ (tinc a) = tinc <$> renM ρ a
  renM ρ (tsquash x y r) = tsquash <$> renM ρ x ⊛ renM ρ y ⊛ renM ρ r
  renM ρ (trec A B h f e) = trec <$> renM ρ A ⊛ renM ρ B ⊛ renM ρ h ⊛ renM ρ f ⊛ renM ρ e
  renM ρ (quot A R) = quot <$> renM ρ A ⊛ renM ρ R
  renM ρ (qcls a) = qcls <$> renM ρ a
  renM ρ (qeq a b rel r) = qeq <$> renM ρ a ⊛ renM ρ b ⊛ renM ρ rel ⊛ renM ρ r
  renM ρ (qsquash p q r) = qsquash <$> renM ρ p ⊛ renM ρ q ⊛ renM ρ r
  renM ρ (qind A R B h f resp e) =
    qind <$> renM ρ A ⊛ renM ρ R ⊛ renM ρ B ⊛ renM ρ h ⊛ renM ρ f ⊛ renM ρ resp ⊛ renM ρ e
  renM ρ (pdiscr b p) = pdiscr <$> renM ρ b ⊛ renM ρ p

  renMList : ∀ {n m} → (Fin n → Result (Fin m)) → List (Tm n) → Result (List (Tm m))
  renMList ρ []       = ok []
  renMList ρ (t ∷ ts) = _∷_ <$> renM ρ t ⊛ renMList ρ ts

unwk : ∀ {n} → Fin (suc n) → Result (Fin n)
unwk zero    = fail "not a weakening"
unwk (suc i) = ok i

-- Drop one unused binder. Stream's element type is a weakening.
strengthen : ∀ {n} → Tm (suc n) → Result (Tm n)
strengthen = renM unwk

unwk₂ : ∀ {n} → Fin (suc (suc n)) → Result (Fin n)
unwk₂ zero          = fail "let: the body's type mentions a component of the pair"
unwk₂ (suc zero)    = fail "let: the body's type mentions a component of the pair"
unwk₂ (suc (suc i)) = ok i

strengthen₂ : ∀ {n} → Tm (suc (suc n)) → Result (Tm n)
strengthen₂ = renM unwk₂

-- The projections are sugar for let: fst t = let (a, _) = t in a.
fstTm : ∀ {n} → Tm n → Tm n
fstTm t = letp t (var (suc zero))

sndTm : ∀ {n} → Tm n → Tm n
sndTm t = letp t (var zero)

-- Always P = ν (Y : Stream A → Type). λ s. P (head s) × Y (tail s)
-- Always P s unfolds to P (head s) × Always P (tail s).
alwaysFam : ∀ {n} → Tm n → Tm n → Tm (suc n)
alwaysFam A P =
  lam affine (wk (stream A))
    (prod
      (app (wk (wk P)) (fstTm (ucons (var zero))))
      (app (var (suc zero)) (sndTm (ucons (var zero)))))

always : ∀ {n} → Tm n → Tm n → Tm n → Tm n
always A P s = app (nu (alwaysFam A P)) s

-- σ ~ τ = ν (R : Stream A → Stream A → Type).
--           λ σ τ. {head σ ≡ head τ : A} × R (tail σ) (tail τ)
bisimFam : ∀ {n} → Tm n → Tm (suc n)
bisimFam A =
  lam affine (wk (stream A))
    (lam affine (wk (wk (stream A)))
      (prod
        (idt (wk (wk (wk A)))
             (fstTm (ucons (var (suc zero))))
             (fstTm (ucons (var zero))))
        (app
          (app (var (suc (suc zero))) (sndTm (ucons (var (suc zero)))))
          (sndTm (ucons (var zero))))))

bisim : ∀ {n} → Tm n → Tm n → Tm n → Tm n
bisim A σ τ = app (app (nu (bisimFam A)) σ) τ

fromZero : ∀ {n} → Fin 0 → Fin n
fromZero ()

closed : ∀ {n} → Tm 0 → Tm n
closed = ren fromZero

lifts : ∀ {n m} → (Fin n → Tm m) → Fin (suc n) → Tm (suc m)
lifts σ zero    = var zero
lifts σ (suc i) = wk (σ i)

mutual
  sub : ∀ {n m} → (Fin n → Tm m) → Tm n → Tm m
  sub σ (var i)        = σ i
  sub σ typ            = typ
  sub σ (pi q A B)     = pi q (sub σ A) (sub (lifts σ) B)
  sub σ (lam q A t)    = lam q (sub σ A) (sub (lifts σ) t)
  sub σ (app f a)      = app (sub σ f) (sub σ a)
  sub σ nat            = nat
  sub σ ze             = ze
  sub σ (su t)         = su (sub σ t)
  sub σ unit           = unit
  sub σ one            = one
  sub σ empty          = empty
  sub σ (dty i)        = dty i
  sub σ (ctor i j)     = ctor i j
  sub σ (mData e P ars bs) = mData (sub σ e) (sub (lifts σ) P) ars (subList σ bs)
  sub σ (mNat e P z s) = mNat (sub σ e) (sub (lifts σ) P) (sub σ z) (sub (lifts σ) s)
  sub σ (mEmp e P)     = mEmp (sub σ e) (sub (lifts σ) P)
  sub σ (mUnit e P u)  = mUnit (sub σ e) (sub (lifts σ) P) (sub σ u)
  sub σ (idt A a b)    = idt (sub σ A) (sub σ a) (sub σ b)
  sub σ rfl            = rfl
  sub σ (rwt e P t)    = rwt (sub σ e) (sub (lifts σ) P) (sub σ t)
  sub σ (def i)        = def i
  sub σ (ann e A)      = ann (sub σ e) (sub σ A)
  sub σ (prod A B)     = prod (sub σ A) (sub σ B)
  sub σ (pair a b)     = pair (sub σ a) (sub σ b)
  sub σ (letp e t)     = letp (sub σ e) (sub (lifts (lifts σ)) t)
  sub σ (nu F)         = nu (sub (lifts σ) F)
  sub σ (unf s f)      = unf (sub σ s) (sub σ f)
  sub σ (ucons s)      = ucons (sub σ s)
  sub σ i64            = i64
  sub σ f32ty          = f32ty
  sub σ (tensor d s)   = tensor (sub σ d) (sub σ s)
  sub σ (addi x y)     = addi (sub σ x) (sub σ y)
  sub σ (muli x y)     = muli (sub σ x) (sub σ y)
  sub σ (addt t u)     = addt (sub σ t) (sub σ u)
  sub σ (toi64 t)      = toi64 (sub σ t)
  sub σ (packi x y)    = packi (sub σ x) (sub σ y)
  sub σ (word op ts)   = word op (subList σ ts)
  sub σ (f32 op ts)    = f32 op (subList σ ts)
  sub σ ivl            = ivl
  sub σ i0             = i0
  sub σ i1             = i1
  sub σ (pathP A a b)  = pathP (sub (lifts σ) A) (sub σ a) (sub σ b)
  sub σ (plam t)       = plam (sub (lifts σ) t)
  sub σ (papp p r)     = papp (sub σ p) (sub σ r)
  sub σ (coe r s A e)  = coe (sub σ r) (sub σ s) (sub (lifts σ) A) (sub σ e)
  sub σ (hcom r s A x u0 u1 c) =
    hcom (sub σ r) (sub σ s) (sub (lifts σ) A) (sub σ x)
         (sub (lifts σ) u0) (sub (lifts σ) u1) (sub (lifts σ) c)
  sub σ (trunc A) = trunc (sub σ A)
  sub σ (tinc a) = tinc (sub σ a)
  sub σ (tsquash x y r) = tsquash (sub σ x) (sub σ y) (sub σ r)
  sub σ (trec A B h f e) = trec (sub σ A) (sub σ B) (sub σ h) (sub σ f) (sub σ e)
  sub σ (quot A R) = quot (sub σ A) (sub σ R)
  sub σ (qcls a) = qcls (sub σ a)
  sub σ (qeq a b rel r) = qeq (sub σ a) (sub σ b) (sub σ rel) (sub σ r)
  sub σ (qsquash p q r) = qsquash (sub σ p) (sub σ q) (sub σ r)
  sub σ (qind A R B h f resp e) =
    qind (sub σ A) (sub σ R) (sub σ B) (sub σ h) (sub σ f) (sub σ resp) (sub σ e)
  sub σ (pdiscr b p) = pdiscr (sub σ b) (sub σ p)

  subList : ∀ {n m} → (Fin n → Tm m) → List (Tm n) → List (Tm m)
  subList σ []       = []
  subList σ (t ∷ ts) = sub σ t ∷ subList σ ts

-- Open a binder: (x. t)[u].
-- Named helper: pattern-lambdas do not compute when passed to `sub`.
instσ : ∀ {n} → Tm n → Fin (suc n) → Tm n
instσ u zero    = u
instσ u (suc i) = var i

inst : ∀ {n} → Tm (suc n) → Tm n → Tm n
inst t u = sub (instσ u) t

consσ : ∀ {m n} → Tm n → (Fin m → Tm n) → Fin (suc m) → Tm n
consσ e _ zero    = e
consσ _ τ (suc x) = τ x

-- Open two binders: (x. y. t)[a, b], y the inner one (var 0).
inst₂ : ∀ {n} → Tm (suc (suc n)) → Tm n → Tm n → Tm n
inst₂ t a b = inst (inst t (wk b)) a

motSucσ : ∀ {n} → Fin (suc n) → Tm (suc n)
motSucσ zero    = su (var zero)
motSucσ (suc i) = var (suc i)

motSuc : ∀ {n} → Tm (suc n) → Tm (suc n)
motSuc P = sub motSucσ P

appsFrom : ∀ {n} → Tm n → List (Tm n) → Tm n
appsFrom f []       = f
appsFrom f (a ∷ as) = appsFrom (app f a) as

-- The motive of a match at the indices is and the scrutinee e. P is the
-- motive under its first binder: the scrutinee when the data type has
-- no indices, the first index otherwise (Check writes the motive as a
-- λ; appsFrom (lam _ _ P) (is ++ [e]) β-reduces to this).
motApp : ∀ {n} → Tm (suc n) → List (Tm n) → Tm n → Tm n
motApp P []       e = inst P e
motApp P (i ∷ is) e = appsFrom (inst P i) (is ++ (e ∷ []))

-- The kind of a motive after its first index binder: one Π per further
-- index (index types are closed), then Π over the data type at the
-- parameters and indices so far, then Type.
motiveTail : ∀ {n} → ℕ → List (Tm n) → List (Qty × Tm 0) → Tm n
motiveTail di args []             = pi affine (appsFrom (dty di) args) typ
motiveTail di args ((q , T) ∷ is) =
  pi q (closed T) (motiveTail di (renList suc args ++ (var zero ∷ [])) is)

-- Weaken under one binder: keeps var 0 and shifts outer variables by 1.
wk₁ : ∀ {n} → Tm (suc n) → Tm (suc (suc n))
wk₁ = ren (lift suc)

-- Coercion across Π (q y : B(i)) → C(i, y) from r to s on f.
coeDomσ : ∀ {n} → Tm (suc (suc n)) → Fin (suc (suc n)) → Tm (suc (suc n))
coeDomσ xᵢ zero          = xᵢ
coeDomσ xᵢ (suc zero)    = var zero
coeDomσ xᵢ (suc (suc v)) = var (suc (suc v))

coeFillDom : ∀ {n} → Tm n → Tm (suc n) → Tm (suc (suc n))
coeFillDom s B = coe (wk (wk s)) (var zero) (wk₁ (wk₁ B)) (var (suc zero))

coeCod : ∀ {n} → Tm n → Tm (suc n) → Tm (suc (suc n)) → Tm (suc (suc n))
coeCod s B C = sub (coeDomσ (coeFillDom s B)) C

coePi : ∀ {n} → Tm n → Tm n → Qty → Tm (suc n) → Tm (suc (suc n)) → Tm n → Tm n
coePi r s q B C f =
  lam q (inst B s)
    (coe (wk r) (wk s) (coeCod s B C)
      (app (wk f) (coe (wk s) (wk r) (wk₁ B) (var zero))))

-- Swap the path binder (var 0) and coercion binder (var 1) while
-- weakening under one outer interval binder (var 2).
coePathSwap : ∀ {n} → Fin (suc (suc n)) → Fin (suc (suc (suc n)))
coePathSwap zero          = suc zero
coePathSwap (suc zero)    = zero
coePathSwap (suc (suc v)) = suc (suc (suc v))

-- Coercion across {a₀(i) ≡ a₁(i) : (j : I) → B(i, j)} from r to s on p.
coePathP : ∀ {n} → Tm n → Tm n → Tm (suc (suc n)) → Tm (suc n) → Tm (suc n) → Tm n → Tm n
coePathP r s B a0 a1 p =
  plam
    (hcom (wk r) (wk s)
      (wk₁ (sub (lifts (instσ s)) B))
      (var zero)
      (coe (var zero) (wk (wk s)) (wk₁ (wk₁ (inst B i0))) (wk₁ a0))
      (coe (var zero) (wk (wk s)) (wk₁ (wk₁ (inst B i1))) (wk₁ a1))
      (coe (wk (wk r)) (wk (wk s)) (ren coePathSwap B) (papp (wk (wk p)) (var zero))))

-- Proof that Trunc T is a proposition: λ u v i → tsquash u v i.
truncPropTm : ∀ {n} → Tm n → Tm n
truncPropTm T =
  lam affine (trunc T)
    (lam affine (wk (trunc T))
      (plam (tsquash (var (suc (suc zero))) (var (suc zero)) (var zero))))

-- Coercion across Trunc (B(i)) from r to s on e.
coeTrunc : ∀ {n} → Tm n → Tm n → Tm (suc n) → Tm n → Tm n
coeTrunc r s B e =
  trec (inst B r) (trunc (inst B s)) (truncPropTm (inst B s))
    (lam affine (inst B r) (tinc (coe (wk r) (wk s) (wk₁ B) (var zero))))
    e

-- Propositional truncation witness type: Π (u : B) → Π (v : B) → {u ≡ v : (_ : I) → B}.
isPropTy : ∀ {n} → Tm n → Tm n
isPropTy B = pi affine B (pi affine (wk B) (pathP (wk (wk (wk B))) (var (suc zero)) (var zero)))

-- Binary relation kind on A: Π (_ : A) → Π (_ : A) → Type.
quotRelKind : ∀ {n} → Tm n → Tm n
quotRelKind A = pi affine A (pi affine (wk A) typ)

-- Motive kind for set-quotient elimination: Π (_ : Quot A R) → Type.
qindMotKind : ∀ {n} → Tm n → Tm n → Tm n
qindMotKind A R = pi affine (quot A R) typ

-- Path η-expansion λ (i : I) → p @ i, matching isSet in std:path.muro.
etaPathTm : ∀ {n} → Tm n → Tm n
etaPathTm p = plam (papp (wk p) (var zero))

-- Set-level witness type matching isSet in std:path.muro:
-- Π (x : X) → Π (y : X) → Π (p q : {x ≡ y : (_ : I) → X}) →
-- {(λ (i : I) → p @ i) ≡ (λ (i : I) → q @ i) : (_ : I) → {x ≡ y : (_ : I) → X}}.
isSetTy : ∀ {n} → Tm n → Tm n
isSetTy X =
  pi affine X
    (pi affine (wk X)
      (pi affine (pathP (wk (wk (wk X))) (var (suc zero)) (var zero))
        (pi affine (pathP (wk (wk (wk (wk X)))) (var (suc (suc zero))) (var (suc zero)))
          (pathP
            (pathP (wk (wk (wk (wk (wk (wk X))))))
              (var (suc (suc (suc (suc zero)))))
              (var (suc (suc (suc zero)))))
            (etaPathTm (var (suc zero)))
            (etaPathTm (var zero))))))

-- Motive fiber setness obligation: Π (z : Quot A R) → isSet (B z).
qindSetTy : ∀ {n} → Tm n → Tm n → Tm n → Tm n
qindSetTy A R B = pi affine (quot A R) (isSetTy (app (wk B) (var zero)))

-- Class arm type: Π (a : A) → B (qcls a).
qindClsTy : ∀ {n} → Tm n → Tm n → Tm n
qindClsTy A B = pi affine A (app (wk B) (qcls (var zero)))

-- Relation-respecting path arm type:
-- Π (a : A) → Π (b : A) → Π (rel : R a b) → {f a ≡ f b : (i : I) → B (qeq a b rel i)}.
qindRespTy : ∀ {n} → Tm n → Tm n → Tm n → Tm n → Tm n
qindRespTy A R B f =
  pi affine A
    (pi affine (wk A)
      (pi affine (app (app (wk (wk R)) (var (suc zero))) (var zero))
        (pathP
          (app (wk (wk (wk (wk B))))
            (qeq (var (suc (suc (suc zero)))) (var (suc (suc zero))) (var (suc zero)) (var zero)))
          (app (wk (wk (wk f))) (var (suc (suc zero))))
          (app (wk (wk (wk f))) (var (suc zero))))))
