{-# OPTIONS --safe #-}
------------------------------------------------------------------------
-- Soundness of one uninterpreted F32 operator.
--
-- infer-sound in Muro.Soundness has the checks of the arguments in
-- hand. This module turns those results into ⇒-f32. It does not import
-- Muro.Soundness, and it does not assume a float equation: finite32 is
-- only the literal's Bool guard, and an operator does not reduce.
--
-- The proofs are abstract, so Soundness does not unfold them. A `with`
-- on `check` inside infer-sound rewrites every copy of that equation
-- and exhausted the heap. Here the split is on an abstract view, whose
-- constructor carries the equation, so the induction hypothesis is
-- left as `check … ≡ ok`. `check` reduces to `check′`; the view is on
-- `check′`, which is the stuck call.
------------------------------------------------------------------------

module Muro.Soundness.F32 where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; subst)

open import Muro.Base
open import Muro.Syntax
open import Muro.Env
open import Muro.Frag
open import Muro.Judgement
open import Muro.Convert using (_⊢[_]_≈_; ≈-refl)
open import Muro.F32Bits using (finite32)
open import Muro.Check using (infer′; check; check′; RecSt)

ok-inj : ∀ {A : Set} {x y : A} → ok x ≡ ok y → x ≡ y
ok-inj refl = refl

fail≢ok : ∀ {A : Set} {e} {x : A} → fail e ≡ ok x → ⊥
fail≢ok ()

-- What the argument check gave: a ⇐ derivation, or not the type the
-- rule requires. Muro.Soundness maps Chk into this.
data ArgChk {σ n} (Γ : Ctx n) (m : Mode) (e A : Tm n) (u : UseVec n) : Set where
  arg-ok  : σ , Γ ⊢[ m ] e ⇐ A ⊣ u → ArgChk {σ} Γ m e A u
  arg-bad : ArgChk {σ} Γ m e A u

-- inf, or miss when an argument check was not at F32.
data F32Ans {σ n} (Γ : Ctx n) (m : Mode) (e A : Tm n) (u : UseVec n) : Set where
  f32-yes : ∀ {A′} → Frag A → σ , Γ ⊢[ m ] e ⇒ A′ ⊣ u → σ ⊢[ spec ] A′ ≈ A → F32Ans {σ} Γ m e A u
  f32-no  : F32Ans {σ} Γ m e A u

------------------------------------------------------------------------
-- The view. `res` and `bview` are abstract so a `with` on them splits
-- on the constructor and does not turn into a `with` on `check′`.
------------------------------------------------------------------------

private
  data Res {A : Set} (r : Result A) : Set where
    res-ok   : (x : A) → r ≡ ok x → Res r
    res-fail : (e : String) → r ≡ fail e → Res r

  data BView (b : Bool) : Set where
    bv-t : b ≡ true  → BView b
    bv-f : b ≡ false → BView b

  abstract
    res : ∀ {A : Set} (r : Result A) → Res r
    res (ok x)   = res-ok x refl
    res (fail e) = res-fail e refl

    bview : (b : Bool) → BView b
    bview true  = bv-t refl
    bview false = bv-f refl

  bind-ok : ∀ {A B : Set} {y : Result A} {x : A} {f : A → Result B}
    → y ≡ ok x → (y >>= f) ≡ f x
  bind-ok refl = refl

  bind-fail : ∀ {A B : Set} {y : Result A} {e : String} {f : A → Result B}
    → y ≡ fail e → (y >>= f) ≡ fail e
  bind-fail refl = refl

  -- `rewrite` by `finite32 b ≡ true` does not reach a later `f32-lit`.
  -- These two lemmas turn that equation into the checker's `if`.
  step : ∀ (b : Bool) {A : Set} {x y : A} → b ≡ true → (if b then x else y) ≡ x
  step _ refl = refl

  step-f : ∀ (b : Bool) {A : Set} {x y : A} → b ≡ false → (if b then x else y) ≡ y
  step-f _ refl = refl

  lit-yes : ∀ k (σ : Sig) {n} (rs : RecSt n) (Γ : Ctx n) (m : Mode) (hd : Bool) (b : ℕ) {A u}
    → finite32 b ≡ true
    → infer′ k σ rs Γ (f32 (flit b) []) m hd ≡ ok (A , u)
    → (f32ty , u0s) ≡ (A , u)
  lit-yes k σ rs Γ m hd b q eq =
    ok-inj (trans (sym (step (finite32 b) q)) eq)

  lit-no : ∀ k (σ : Sig) {n} (rs : RecSt n) (Γ : Ctx n) (m : Mode) (hd : Bool) (b : ℕ) {A u}
    → finite32 b ≡ false
    → infer′ k σ rs Γ (f32 (flit b) []) m hd ≡ ok (A , u)
    → ⊥
  lit-no k σ rs Γ m hd b q eq =
    fail≢ok (trans (sym (step-f (finite32 b) q)) eq)

  castAns : ∀ {σ n} {Γ : Ctx n} {m e A u A′ u′}
    → (A′ , u′) ≡ (A , u)
    → F32Ans {σ} Γ m e A′ u′
    → F32Ans {σ} Γ m e A u
  castAns {σ = σ} {Γ = Γ} {m = m} {e = e} eq a =
    subst (λ p → F32Ans {σ} Γ m e (proj₁ p) (proj₂ p)) eq a

  una-ans : ∀ {σ n} {Γ : Ctx n} {m} (ku : F32UnOp) (t : Tm n) (u′ : UseVec n)
    → ArgChk {σ} Γ m t f32ty u′
    → F32Ans {σ} Γ m (f32 (f32Un ku) (t ∷ [])) f32ty u′
  una-ans ku t u′ (arg-ok D) = f32-yes f-f32ty (⇒-f32 (f32-un ku D)) ≈-refl
  una-ans ku t u′ arg-bad    = f32-no

  from-both : ∀ {σ n} {Γ : Ctx n} {m} (op : FOp) (x y R : Tm n) {A u ux uy uses}
    → Frag R
    → (R , uses) ≡ (A , u)
    → (∀ {ux′ uy′ uses′}
         → σ , Γ ⊢[ m ] x ⇐ f32ty ⊣ ux′
         → σ , Γ ⊢[ m ] y ⇐ f32ty ⊣ uy′
         → combine m ux′ uy′ ≡ ok uses′
         → F32Shape σ Γ m op (x ∷ y ∷ []) R uses′)
    → combine m ux uy ≡ ok uses
    → ArgChk {σ} Γ m x f32ty ux
    → ArgChk {σ} Γ m y f32ty uy
    → F32Ans {σ} Γ m (f32 op (x ∷ y ∷ [])) A u
  from-both op x y R FR eq shp pc (arg-ok Dx) (arg-ok Dy) =
    castAns eq (f32-yes FR (⇒-f32 (shp Dx Dy pc)) ≈-refl)
  from-both op x y R FR eq shp pc (arg-ok _) arg-bad = f32-no
  from-both op x y R FR eq shp pc arg-bad _          = f32-no

  ------------------------------------------------------------------------
  -- The checker's bind, seen from outside. Each entry point cases on
  -- the operator only far enough to expose that bind.
  ------------------------------------------------------------------------

  abstract
    una-from-check : ∀ k (σ : Sig) {n} (rs : RecSt n) {Γ : Ctx n} (m : Mode)
        (ku : F32UnOp) (t : Tm n) {A u}
      → (check k σ rs Γ m t f32ty >>= λ u′ → ok (f32ty , u′)) ≡ ok (A , u)
      → (∀ {u′} → check k σ rs Γ m t f32ty ≡ ok u′ → ArgChk {σ} Γ m t f32ty u′)
      → F32Ans {σ} Γ m (f32 (f32Un ku) (t ∷ [])) A u
    una-from-check k σ rs {Γ} m ku t eq ih with res (check′ k σ rs Γ m t f32ty)
    ... | res-fail _ q = ⊥-elim (fail≢ok (trans (sym (bind-fail q)) eq))
    ... | res-ok u′ p =
      castAns (ok-inj (trans (sym (bind-ok p)) eq)) (una-ans ku t u′ (ih p))

    two-from-checks : ∀ k (σ : Sig) {n} (rs : RecSt n) {Γ : Ctx n} (m : Mode)
        (op : FOp) (x y R : Tm n) (FR : Frag R) {A u}
      → (∀ {ux uy uses}
           → σ , Γ ⊢[ m ] x ⇐ f32ty ⊣ ux
           → σ , Γ ⊢[ m ] y ⇐ f32ty ⊣ uy
           → combine m ux uy ≡ ok uses
           → F32Shape σ Γ m op (x ∷ y ∷ []) R uses)
      → (check k σ rs Γ m x f32ty >>= λ ux →
         check k σ rs Γ m y f32ty >>= λ uy →
         combine m ux uy >>= λ uses →
         ok (R , uses))
        ≡ ok (A , u)
      → (∀ {ux} → check k σ rs Γ m x f32ty ≡ ok ux → ArgChk {σ} Γ m x f32ty ux)
      → (∀ {uy} → check k σ rs Γ m y f32ty ≡ ok uy → ArgChk {σ} Γ m y f32ty uy)
      → F32Ans {σ} Γ m (f32 op (x ∷ y ∷ [])) A u
    two-from-checks k σ rs {Γ} m op x y R FR {A} {u} shp eq ihx ihy
        with res (check′ k σ rs Γ m x f32ty)
    ... | res-fail _ q = ⊥-elim (fail≢ok (trans (sym (bind-fail q)) eq))
    ... | res-ok ux px with res (check′ k σ rs Γ m y f32ty)
    ... | res-fail _ q =
      ⊥-elim (fail≢ok (trans (sym (trans (bind-ok px) (bind-fail q))) eq))
    ... | res-ok uy py with res (combine m ux uy)
    ... | res-fail _ q =
      ⊥-elim (fail≢ok (trans (sym (trans (bind-ok px) (trans (bind-ok py) (bind-fail q)))) eq))
    ... | res-ok uses pc =
      from-both op x y R FR
        (ok-inj (trans (sym (trans (bind-ok px) (trans (bind-ok py) (bind-ok pc)))) eq))
        shp pc (ihx px) (ihy py)

abstract
  -- No arguments. A literal whose bits pass finite32 infers F32.
  -- Every other operator at this arity is a check failure.
  -- The equation passed to f32-lit is the checker's guard, not a float law.
  f32-nil : ∀ k (σ : Sig) {n} (rs : RecSt n) {Γ : Ctx n} (m : Mode) (hd : Bool)
      (op : FOp) {A u}
    → infer′ k σ rs Γ (f32 op []) m hd ≡ ok (A , u)
    → F32Ans {σ} Γ m (f32 op []) A u
  f32-nil k σ rs {Γ} m hd (flit b) eq with bview (finite32 b)
  ... | bv-f q = ⊥-elim (lit-no k σ rs Γ m hd b q eq)
  ... | bv-t q =
    castAns (lit-yes k σ rs Γ m hd b q eq)
            (f32-yes f-f32ty (⇒-f32 (f32-lit {b = b} q)) ≈-refl)
  f32-nil k σ rs m hd fneg eq = ⊥-elim (fail≢ok eq)
  f32-nil k σ rs m hd frsqrt eq = ⊥-elim (fail≢ok eq)
  f32-nil k σ rs m hd fadd eq = ⊥-elim (fail≢ok eq)
  f32-nil k σ rs m hd fsub eq = ⊥-elim (fail≢ok eq)
  f32-nil k σ rs m hd fmul eq = ⊥-elim (fail≢ok eq)
  f32-nil k σ rs m hd fdiv eq = ⊥-elim (fail≢ok eq)
  f32-nil k σ rs m hd fmin eq = ⊥-elim (fail≢ok eq)
  f32-nil k σ rs m hd fmax eq = ⊥-elim (fail≢ok eq)
  f32-nil k σ rs m hd flt eq = ⊥-elim (fail≢ok eq)
  f32-nil k σ rs m hd fle eq = ⊥-elim (fail≢ok eq)

  -- One argument. fneg and frsqrt keep that argument's uses.
  f32-one : ∀ k (σ : Sig) {n} (rs : RecSt n) {Γ : Ctx n} (m : Mode) (hd : Bool)
      (op : FOp) (t : Tm n) {A u}
    → infer′ k σ rs Γ (f32 op (t ∷ [])) m hd ≡ ok (A , u)
    → (∀ {u′} → check k σ rs Γ m t f32ty ≡ ok u′ → ArgChk {σ} Γ m t f32ty u′)
    → F32Ans {σ} Γ m (f32 op (t ∷ [])) A u
  f32-one k σ rs m hd fneg t eq ih = una-from-check k σ rs m fu-neg t eq ih
  f32-one k σ rs m hd frsqrt t eq ih = una-from-check k σ rs m fu-rsqrt t eq ih
  f32-one k σ rs m hd (flit _) t eq ih = ⊥-elim (fail≢ok eq)
  f32-one k σ rs m hd fadd t eq ih = ⊥-elim (fail≢ok eq)
  f32-one k σ rs m hd fsub t eq ih = ⊥-elim (fail≢ok eq)
  f32-one k σ rs m hd fmul t eq ih = ⊥-elim (fail≢ok eq)
  f32-one k σ rs m hd fdiv t eq ih = ⊥-elim (fail≢ok eq)
  f32-one k σ rs m hd fmin t eq ih = ⊥-elim (fail≢ok eq)
  f32-one k σ rs m hd fmax t eq ih = ⊥-elim (fail≢ok eq)
  f32-one k σ rs m hd flt t eq ih = ⊥-elim (fail≢ok eq)
  f32-one k σ rs m hd fle t eq ih = ⊥-elim (fail≢ok eq)

  -- Two arguments. Arithmetic infers F32. A comparison infers nullary
  -- WBool. The uses are combine of the two checks.
  f32-two : ∀ k (σ : Sig) {n} (rs : RecSt n) {Γ : Ctx n} (m : Mode) (hd : Bool)
      (op : FOp) (x y : Tm n) {A u}
    → infer′ k σ rs Γ (f32 op (x ∷ y ∷ [])) m hd ≡ ok (A , u)
    → (∀ {ux} → check k σ rs Γ m x f32ty ≡ ok ux → ArgChk {σ} Γ m x f32ty ux)
    → (∀ {uy} → check k σ rs Γ m y f32ty ≡ ok uy → ArgChk {σ} Γ m y f32ty uy)
    → F32Ans {σ} Γ m (f32 op (x ∷ y ∷ [])) A u
  f32-two k σ rs m hd fadd x y eq ihx ihy =
    two-from-checks k σ rs m fadd x y f32ty f-f32ty (λ Dx Dy c → f32-bin fb-add Dx Dy c) eq ihx ihy
  f32-two k σ rs m hd fsub x y eq ihx ihy =
    two-from-checks k σ rs m fsub x y f32ty f-f32ty (λ Dx Dy c → f32-bin fb-sub Dx Dy c) eq ihx ihy
  f32-two k σ rs m hd fmul x y eq ihx ihy =
    two-from-checks k σ rs m fmul x y f32ty f-f32ty (λ Dx Dy c → f32-bin fb-mul Dx Dy c) eq ihx ihy
  f32-two k σ rs m hd fdiv x y eq ihx ihy =
    two-from-checks k σ rs m fdiv x y f32ty f-f32ty (λ Dx Dy c → f32-bin fb-div Dx Dy c) eq ihx ihy
  f32-two k σ rs m hd fmin x y eq ihx ihy =
    two-from-checks k σ rs m fmin x y f32ty f-f32ty (λ Dx Dy c → f32-bin fb-min Dx Dy c) eq ihx ihy
  f32-two k σ rs m hd fmax x y eq ihx ihy =
    two-from-checks k σ rs m fmax x y f32ty f-f32ty (λ Dx Dy c → f32-bin fb-max Dx Dy c) eq ihx ihy
  f32-two k σ rs m hd flt x y eq ihx ihy =
    two-from-checks k σ rs m flt x y (word wbool []) f-wbool (λ Dx Dy c → f32-cmp fc-lt Dx Dy c) eq ihx ihy
  f32-two k σ rs m hd fle x y eq ihx ihy =
    two-from-checks k σ rs m fle x y (word wbool []) f-wbool (λ Dx Dy c → f32-cmp fc-le Dx Dy c) eq ihx ihy
  f32-two k σ rs m hd (flit _) x y eq ihx ihy = ⊥-elim (fail≢ok eq)
  f32-two k σ rs m hd fneg x y eq ihx ihy = ⊥-elim (fail≢ok eq)
  f32-two k σ rs m hd frsqrt x y eq ihx ihy = ⊥-elim (fail≢ok eq)

  -- Three or more arguments. Every operator fails the arity check.
  f32-long : ∀ k (σ : Sig) {n} (rs : RecSt n) {Γ : Ctx n} (m : Mode) (hd : Bool)
      (op : FOp) (x y z : Tm n) (zs : List (Tm n)) {A u}
    → infer′ k σ rs Γ (f32 op (x ∷ y ∷ z ∷ zs)) m hd ≡ ok (A , u)
    → ⊥
  f32-long k σ rs m hd (flit _) x y z zs eq = fail≢ok eq
  f32-long k σ rs m hd fneg x y z zs eq = fail≢ok eq
  f32-long k σ rs m hd frsqrt x y z zs eq = fail≢ok eq
  f32-long k σ rs m hd fadd x y z zs eq = fail≢ok eq
  f32-long k σ rs m hd fsub x y z zs eq = fail≢ok eq
  f32-long k σ rs m hd fmul x y z zs eq = fail≢ok eq
  f32-long k σ rs m hd fdiv x y z zs eq = fail≢ok eq
  f32-long k σ rs m hd fmin x y z zs eq = fail≢ok eq
  f32-long k σ rs m hd fmax x y z zs eq = fail≢ok eq
  f32-long k σ rs m hd flt x y z zs eq = fail≢ok eq
  f32-long k σ rs m hd fle x y z zs eq = fail≢ok eq
