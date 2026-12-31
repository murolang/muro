{-# OPTIONS --safe #-}
------------------------------------------------------------------------
-- Soundness of Cartesian Kan operations (coe, hcom, checkKan, and
-- symmetric boundary projection/conversion).
--
-- Kept abstract like Muro.Soundness.F32 so infer-sound / bdry-sound in
-- Muro.Soundness do not split on nested check / conv / whnf binds inside
-- the mutual induction block.
------------------------------------------------------------------------

module Muro.Soundness.Cubical where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.String.Base using (String)
open import Data.Unit.Base using (⊤; tt)
import Data.Vec.Base as Vec
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; subst)

open import Muro.Base
open import Muro.Syntax
open import Muro.Subst
open import Muro.SubstLemmas using (inst-lifts)
open import Muro.Env
open import Muro.Frag
open import Muro.Reduction
open import Muro.Convert
  using (_⊢[_]_≈_; ≈-refl; ⟶→≈; ι-tsquash0; ι-tsquash1; ι-qeq0; ι-qeq1; ι-qsquash0; ι-qsquash1)
open import Muro.Data using (Kan; kan-base; kan-prod; kan-pi; kan-pathP; kan-trunc)
open import Muro.Check
  using (whnf; synEq; conv; checkKan; notCopy; infer′; check; check′; RecSt; extRec; neutralRec; headTailU;
         IEndView; iev-i0; iev-i1; iev-no; iEndView; bdry; bdryTsquash; bdryQeq; bdryQsquash; bdryHcomSub; bdryHcom; _orFuel_; isOOF)
open import Muro.Judgement
open import Muro.Soundness.Conv
  using (fail≢ok; >>-ok; >>-ok₂; ok-tt; synEq-sound; whnf-≈; conv-sound)
open import Muro.Soundness.Views using (copyOk-sound; FragCtx-ext)
open import Muro.Soundness.F32 using (ArgChk; arg-ok; arg-bad; ok-inj)

data CubAns {σ n} (Γ : Ctx n) (m : Mode) (e A : Tm n) (u : UseVec n) : Set where
  cub-yes : Frag A → σ , Γ ⊢[ m ] e ⇒ A ⊣ u → CubAns {σ} Γ m e A u
  cub-no  : CubAns {σ} Γ m e A u

AllKanEnds : ∀ {σ} (k : ℕ) (m : Mode) {n} (rs : RecSt n) (Δ : Ctx n) {A : Tm n} → Frag A → Set
AllKanEnds {σ} k m rs Δ (f-prod FB FC) =
  AllKanEnds {σ} k m rs Δ FB × AllKanEnds {σ} k m rs Δ FC
AllKanEnds {σ} k m rs Δ (f-pi {q = q} {A = B} FB FC) =
  AllKanEnds {σ} k m rs Δ FB × AllKanEnds {σ} k m (extRec rs false false) (ext Δ q B) FC
AllKanEnds {σ} k m rs Δ (f-pathP {A = B} {a = a0} {b = a1} FB _ _) =
  AllKanEnds {σ} k m (extRec rs false false) (ext Δ reuse ivl) FB
  × (∀ {u0} → check k σ rs Δ m a0 (inst B i0) ≡ ok u0 → ArgChk {σ} Δ m a0 (inst B i0) u0)
  × (∀ {u1} → check k σ rs Δ m a1 (inst B i1) ≡ ok u1 → ArgChk {σ} Δ m a1 (inst B i1) u1)
AllKanEnds {σ} k m rs Δ (f-trunc FB) =
  AllKanEnds {σ} k m rs Δ FB
AllKanEnds _ _ _ _ _ = ⊤

private
  notErasedQty : ∀ {q} → eqQty q erased ≡ false → q ≡ erased → ⊥
  notErasedQty {erased} () _
  notErasedQty {affine} _  ()
  notErasedQty {reuse}  _  ()

  data OrOk {A : Set} {x : A} (r₁ r₂ : Result A) : Set where
    or-l : r₁ ≡ ok x → OrOk {x = x} r₁ r₂
    or-r : r₂ ≡ ok x → OrOk {x = x} r₁ r₂

  orFuel-ok : ∀ (r₁ r₂ : Result ⊤) → (r₁ orFuel r₂) ≡ ok tt → OrOk {x = tt} r₁ r₂
  orFuel-ok (ok tt)  _  _  = or-l refl
  orFuel-ok (fail e) r₂ eq with isOOF e
  ... | true  = ⊥-elim (fail≢ok eq)
  ... | false = or-r eq

  data BView (b : Bool) : Set where
    bv-t : b ≡ true  → BView b
    bv-f : b ≡ false → BView b

  abstract
    bview : (b : Bool) → BView b
    bview true  = bv-t refl
    bview false = bv-f refl

    peel : ∀ {A B : Set} {r : Result A} {f : A → Result B} {y : B}
      → (r >>= f) ≡ ok y → ∃ λ x → (r ≡ ok x) × (f x ≡ ok y)
    peel {r = ok x}   eq = x , refl , eq
    peel {r = fail _} ()

    peelU : ∀ {ℓ} {B : Set} {r : Result (UseVec (suc ℓ))} {f : UseVec (suc ℓ) → Result B} {y : B}
      → (r >>= f) ≡ ok y → ∃ λ b → ∃ λ us → (r ≡ ok (b Vec.∷ us)) × (f (b Vec.∷ us) ≡ ok y)
    peelU {r = ok (b Vec.∷ us)} eq = b , us , refl , eq
    peelU {r = fail _} ()

  step-t : ∀ (b : Bool) {A : Set} {x y : A} → b ≡ true → (if b then x else y) ≡ x
  step-t _ refl = refl

  step-f : ∀ (b : Bool) {A : Set} {x y : A} → b ≡ false → (if b then x else y) ≡ y
  step-f _ refl = refl

  castAns : ∀ {σ n} {Γ : Ctx n} {m e A u A′ u′}
    → (A′ , u′) ≡ (A , u)
    → CubAns {σ} Γ m e A′ u′
    → CubAns {σ} Γ m e A u
  castAns {σ = σ} {Γ = Γ} {m = m} {e = e} eq a =
    subst (λ p → CubAns {σ} Γ m e (proj₁ p) (proj₂ p)) eq a

abstract
  bdryConv : ∀ {σ n} {Γ : Ctx n} k (fs : FragSig σ) {l bl r br : Tm n}
    → Frag l → Frag r
    → Maybe ((σ , Γ ⊢ l ≈ᵇ bl) × Frag bl)
    → Maybe ((σ , Γ ⊢ r ≈ᵇ br) × Frag br)
    → (conv k σ l r orFuel conv k σ bl br) ≡ ok tt
    → Maybe (σ , Γ ⊢ l ≈ᵇ r)
  bdryConv {σ = σ} k fs {l} {bl} {r} {br} Fl Fr ml mr eq
      with orFuel-ok (conv k σ l r) (conv k σ bl br) eq
  ... | or-l e = just (≈ᵇ-conv (conv-sound k σ fs Fl Fr e))
  ... | or-r e with ml | mr
  ...   | just (dl , Fbl) | just (dr , Fbr) =
          just (≈ᵇ-trans dl (≈ᵇ-trans (≈ᵇ-conv (conv-sound k σ fs Fbl Fbr e)) (≈ᵇ-sym dr)))
  ...   | just _          | nothing = nothing
  ...   | nothing         | _       = nothing

  bdryCoe-sound : ∀ {σ n} {Δ : Ctx n}
    {r₁ r′ s₁ s′ : Tm n} {A₁ A′ : Tm (suc n)} {e₁ e′ : Tm n}
    → Maybe ((σ , Δ ⊢ r₁ ≈ᵇ r′) × Frag r′)
    → Maybe ((σ , Δ ⊢ s₁ ≈ᵇ s′) × Frag s′)
    → Maybe ((σ , ext Δ reuse ivl ⊢ A₁ ≈ᵇ A′) × Frag A′)
    → Maybe ((σ , Δ ⊢ e₁ ≈ᵇ e′) × Frag e′)
    → Maybe ((σ , Δ ⊢ coe r₁ s₁ A₁ e₁ ≈ᵇ (if synEq r′ s′ then e′ else coe r′ s′ A′ e′))
           × Frag (if synEq r′ s′ then e′ else coe r′ s′ A′ e′))
  bdryCoe-sound {r′ = r′} {s′ = s′}
      (just (Dr , Fr′)) (just (Ds , Fs′)) (just (DA , FA′)) (just (De , Fe′))
      with synEq r′ s′ in seq
  ... | false = just (≈ᵇ-coe Dr Ds DA De , f-coe Fr′ Fs′ FA′ Fe′)
  ... | true with synEq-sound r′ s′ seq
  ...   | refl = just (≈ᵇ-trans (≈ᵇ-coe Dr Ds DA De) ≈ᵇ-coe-refl , Fe′)
  bdryCoe-sound (just _) (just _) (just _) nothing  = nothing
  bdryCoe-sound (just _) (just _) nothing  _        = nothing
  bdryCoe-sound (just _) nothing  _        _        = nothing
  bdryCoe-sound nothing  _        _        _        = nothing

  bdryHcom-sound : ∀ k σ {m n} (Γ′ : Ctx m) (Δ : Ctx n) (τ : Fin m → Tm n)
    (r₀ s₀ : Tm m) (A₀ : Tm (suc m)) (x₀ : Tm m) (u0₀ u1₀ c₀ : Tm (suc m))
    {r′ s′ : Tm n} {A′ : Tm (suc n)} {x′ : Tm n} {u0′ u1′ c′ : Tm (suc n)}
    → FragSig σ
    → Maybe ((σ , Δ ⊢ sub τ r₀ ≈ᵇ r′) × Frag r′)
    → Maybe ((σ , Δ ⊢ sub τ s₀ ≈ᵇ s′) × Frag s′)
    → Maybe ((σ , ext Δ reuse ivl ⊢ sub (lifts τ) A₀ ≈ᵇ A′) × Frag A′)
    → Maybe ((σ , Δ ⊢ sub τ x₀ ≈ᵇ x′) × Frag x′)
    → Maybe ((σ , ext Δ reuse ivl ⊢ sub (lifts τ) u0₀ ≈ᵇ u0′) × Frag u0′)
    → Maybe ((σ , ext Δ reuse ivl ⊢ sub (lifts τ) u1₀ ≈ᵇ u1′) × Frag u1′)
    → Maybe ((σ , ext Δ reuse ivl ⊢ sub (lifts τ) c₀ ≈ᵇ c′) × Frag c′)
    → (∀ {ux} → check k σ neutralRec Γ′ spec x₀ ivl ≡ ok ux → ArgChk {σ} Γ′ spec x₀ ivl ux)
    → (∀ {ux} → σ , Γ′ ⊢[ spec ] x₀ ⇐ ivl ⊣ ux
         → Maybe ((σ , Δ ⊢ sub (consσ (sub τ x₀) τ) c₀ ≈ᵇ bdry k σ (ext Γ′ reuse ivl) (consσ (sub τ x₀) τ) c₀)
                × Frag (bdry k σ (ext Γ′ reuse ivl) (consσ (sub τ x₀) τ) c₀)))
    → (∀ {us} → check k σ neutralRec Γ′ spec s₀ ivl ≡ ok us → ArgChk {σ} Γ′ spec s₀ ivl us)
    → (∀ {us} → σ , Γ′ ⊢[ spec ] s₀ ⇐ ivl ⊣ us
         → Maybe ((σ , Δ ⊢ sub (consσ (sub τ s₀) τ) u0₀ ≈ᵇ bdry k σ (ext Γ′ reuse ivl) (consσ (sub τ s₀) τ) u0₀)
                × Frag (bdry k σ (ext Γ′ reuse ivl) (consσ (sub τ s₀) τ) u0₀)))
    → (∀ {us} → σ , Γ′ ⊢[ spec ] s₀ ⇐ ivl ⊣ us
         → Maybe ((σ , Δ ⊢ sub (consσ (sub τ s₀) τ) u1₀ ≈ᵇ bdry k σ (ext Γ′ reuse ivl) (consσ (sub τ s₀) τ) u1₀)
                × Frag (bdry k σ (ext Γ′ reuse ivl) (consσ (sub τ s₀) τ) u1₀)))
    → Maybe ((σ , Δ ⊢ sub τ (hcom r₀ s₀ A₀ x₀ u0₀ u1₀ c₀) ≈ᵇ
                bdryHcom k σ Γ′ τ s₀ x₀ u0₀ u1₀ c₀ r′ s′ A′ x′ u0′ u1′ c′
                  (synEq r′ s′) (whnf k σ x′) (iEndView (whnf k σ x′)))
           × Frag (bdryHcom k σ Γ′ τ s₀ x₀ u0₀ u1₀ c₀ r′ s′ A′ x′ u0′ u1′ c′
                     (synEq r′ s′) (whnf k σ x′) (iEndView (whnf k σ x′))))
  bdryHcom-sound k σ Γ′ Δ τ r₀ s₀ A₀ x₀ u0₀ u1₀ c₀
      {r′ = r′} {s′ = s′} {A′ = A′} {x′ = x′} {u0′ = u0′} {u1′ = u1′} {c′ = c′} fs
      (just (Dr , Fr′)) (just (Ds , Fs′)) (just (DA , FA′)) (just (Dx , Fx′))
      (just (Du0 , Fu0′)) (just (Du1 , Fu1′)) (just (Dc , Fc′))
      ihx ihcx ihs ihu0s ihu1s
      with synEq r′ s′ in seq
  ... | true with synEq-sound r′ s′ seq
  ...   | refl = goRefl (check k σ neutralRec Γ′ spec x₀ ivl) refl
    where
      goRefl : ∀ rx → check k σ neutralRec Γ′ spec x₀ ivl ≡ rx
        → Maybe ((σ , Δ ⊢ sub τ (hcom r₀ s₀ A₀ x₀ u0₀ u1₀ c₀) ≈ᵇ bdryHcomSub k σ Γ′ τ x₀ c₀ rx (inst c′ x′))
               × Frag (bdryHcomSub k σ Γ′ τ x₀ c₀ rx (inst c′ x′)))
      goRefl (fail _) _ =
        just (≈ᵇ-trans (≈ᵇ-hcom Dr Ds DA Dx Du0 Du1 Dc) ≈ᵇ-hcom-refl , Frag-inst Fc′ Fx′)
      goRefl (ok ux) xeq with ihx xeq
      ... | arg-bad = nothing
      ... | arg-ok Dx₀ with ihcx Dx₀
      ...   | nothing = nothing
      ...   | just (Dcx , Fcx) =
              let base = ≈ᵇ-trans
                           (≈ᵇ-hcom Dr Ds (≈ᵇ-conv ≈-refl) (≈ᵇ-conv ≈-refl)
                                    (≈ᵇ-conv ≈-refl) (≈ᵇ-conv ≈-refl) (≈ᵇ-conv ≈-refl))
                           ≈ᵇ-hcom-refl
                  base′ = subst (λ z → σ , Δ ⊢ sub τ (hcom r₀ s₀ A₀ x₀ u0₀ u1₀ c₀) ≈ᵇ z)
                            (inst-lifts τ x₀ c₀) base
              in just (≈ᵇ-trans base′ Dcx , Fcx)
  bdryHcom-sound k σ Γ′ Δ τ r₀ s₀ A₀ x₀ u0₀ u1₀ c₀
      {r′ = r′} {s′ = s′} {A′ = A′} {x′ = x′} {u0′ = u0′} {u1′ = u1′} {c′ = c′} fs
      (just (Dr , Fr′)) (just (Ds , Fs′)) (just (DA , FA′)) (just (Dx , Fx′))
      (just (Du0 , Fu0′)) (just (Du1 , Fu1′)) (just (Dc , Fc′))
      ihx ihcx ihs ihu0s ihu1s
      | false = goX (whnf k σ x′) (iEndView (whnf k σ x′)) refl
    where
      goSub0 : ∀ rs → check k σ neutralRec Γ′ spec s₀ ivl ≡ rs → σ ⊢[ spec ] x′ ≈ i0
        → Maybe ((σ , Δ ⊢ sub τ (hcom r₀ s₀ A₀ x₀ u0₀ u1₀ c₀) ≈ᵇ bdryHcomSub k σ Γ′ τ s₀ u0₀ rs (inst u0′ s′))
               × Frag (bdryHcomSub k σ Γ′ τ s₀ u0₀ rs (inst u0′ s′)))
      goSub0 (fail _) _ cx0 =
        just (≈ᵇ-trans (≈ᵇ-hcom Dr Ds DA (≈ᵇ-trans Dx (≈ᵇ-conv cx0)) Du0 Du1 Dc) ≈ᵇ-hcom0
             , Frag-inst Fu0′ Fs′)
      goSub0 (ok us) s0eq cx0 with ihs s0eq
      ... | arg-bad = nothing
      ... | arg-ok Ds₀ with ihu0s Ds₀
      ...   | nothing = nothing
      ...   | just (Du0s , Fu0s) =
              let base = ≈ᵇ-trans
                           (≈ᵇ-hcom Dr (≈ᵇ-conv ≈-refl) DA (≈ᵇ-trans Dx (≈ᵇ-conv cx0))
                                    (≈ᵇ-conv ≈-refl) (≈ᵇ-conv ≈-refl) (≈ᵇ-conv ≈-refl))
                           ≈ᵇ-hcom0
                  base′ = subst (λ z → σ , Δ ⊢ sub τ (hcom r₀ s₀ A₀ x₀ u0₀ u1₀ c₀) ≈ᵇ z)
                            (inst-lifts τ s₀ u0₀) base
              in just (≈ᵇ-trans base′ Du0s , Fu0s)

      goSub1 : ∀ rs → check k σ neutralRec Γ′ spec s₀ ivl ≡ rs → σ ⊢[ spec ] x′ ≈ i1
        → Maybe ((σ , Δ ⊢ sub τ (hcom r₀ s₀ A₀ x₀ u0₀ u1₀ c₀) ≈ᵇ bdryHcomSub k σ Γ′ τ s₀ u1₀ rs (inst u1′ s′))
               × Frag (bdryHcomSub k σ Γ′ τ s₀ u1₀ rs (inst u1′ s′)))
      goSub1 (fail _) _ cx1 =
        just (≈ᵇ-trans (≈ᵇ-hcom Dr Ds DA (≈ᵇ-trans Dx (≈ᵇ-conv cx1)) Du0 Du1 Dc) ≈ᵇ-hcom1
             , Frag-inst Fu1′ Fs′)
      goSub1 (ok us) s0eq cx1 with ihs s0eq
      ... | arg-bad = nothing
      ... | arg-ok Ds₀ with ihu1s Ds₀
      ...   | nothing = nothing
      ...   | just (Du1s , Fu1s) =
              let base = ≈ᵇ-trans
                           (≈ᵇ-hcom Dr (≈ᵇ-conv ≈-refl) DA (≈ᵇ-trans Dx (≈ᵇ-conv cx1))
                                    (≈ᵇ-conv ≈-refl) (≈ᵇ-conv ≈-refl) (≈ᵇ-conv ≈-refl))
                           ≈ᵇ-hcom1
                  base′ = subst (λ z → σ , Δ ⊢ sub τ (hcom r₀ s₀ A₀ x₀ u0₀ u1₀ c₀) ≈ᵇ z)
                            (inst-lifts τ s₀ u1₀) base
              in just (≈ᵇ-trans base′ Du1s , Fu1s)

      goX : ∀ w (v : IEndView w) → whnf k σ x′ ≡ w
        → Maybe ((σ , Δ ⊢ sub τ (hcom r₀ s₀ A₀ x₀ u0₀ u1₀ c₀) ≈ᵇ bdryHcom k σ Γ′ τ s₀ x₀ u0₀ u1₀ c₀ r′ s′ A′ x′ u0′ u1′ c′ false w v)
               × Frag (bdryHcom k σ Γ′ τ s₀ x₀ u0₀ u1₀ c₀ r′ s′ A′ x′ u0′ u1′ c′ false w v))
      goX .(ok i0) iev-i0 wheq =
        goSub0 (check k σ neutralRec Γ′ spec s₀ ivl) refl (whnf-≈ k σ fs Fx′ wheq)
      goX .(ok i1) iev-i1 wheq =
        goSub1 (check k σ neutralRec Γ′ spec s₀ ivl) refl (whnf-≈ k σ fs Fx′ wheq)
      goX w (iev-no .w) _ =
        just (≈ᵇ-hcom Dr Ds DA Dx Du0 Du1 Dc , f-hcom Fr′ Fs′ FA′ Fx′ Fu0′ Fu1′ Fc′)
  bdryHcom-sound _ _ _ _ _ _ _ _ _ _ _ _ _ (just _) (just _) (just _) (just _) (just _) (just _) nothing  _ _ _ _ _ = nothing
  bdryHcom-sound _ _ _ _ _ _ _ _ _ _ _ _ _ (just _) (just _) (just _) (just _) (just _) nothing  _        _ _ _ _ _ = nothing
  bdryHcom-sound _ _ _ _ _ _ _ _ _ _ _ _ _ (just _) (just _) (just _) (just _) nothing  _        _        _ _ _ _ _ = nothing
  bdryHcom-sound _ _ _ _ _ _ _ _ _ _ _ _ _ (just _) (just _) (just _) nothing  _        _        _        _ _ _ _ _ = nothing
  bdryHcom-sound _ _ _ _ _ _ _ _ _ _ _ _ _ (just _) (just _) nothing  _        _        _        _        _ _ _ _ _ = nothing
  bdryHcom-sound _ _ _ _ _ _ _ _ _ _ _ _ _ (just _) nothing  _        _        _        _        _        _ _ _ _ _ = nothing
  bdryHcom-sound _ _ _ _ _ _ _ _ _ _ _ _ _ nothing  _        _        _        _        _        _        _ _ _ _ _ = nothing

  kan-base-sound : ∀ {σ n} {Δ : Ctx n} {m : Mode} {A : Tm n} {u}
    → CoeBase A → ok u0s ≡ ok u → Maybe (σ , Δ ⊢[ m ] A kan⊣ u)
  kan-base-sound {σ} {Δ = Δ} {m} {A} cb eq =
    just (subst (λ z → σ , Δ ⊢[ m ] A kan⊣ z) (ok-inj eq) (kan⊢-base cb))

  kan-prod-sound : ∀ k (σ : Sig) {n} (rs : RecSt n) {Δ : Ctx n} (m : Mode)
      (B C : Tm n) {u}
    → checkKan k σ rs Δ m (prod B C) ≡ ok u
    → (∀ {uB} → checkKan k σ rs Δ m B ≡ ok uB → Maybe (σ , Δ ⊢[ m ] B kan⊣ uB))
    → (∀ {uC} → checkKan k σ rs Δ m C ≡ ok uC → Maybe (σ , Δ ⊢[ m ] C kan⊣ uC))
    → Maybe (σ , Δ ⊢[ m ] prod B C kan⊣ u)
  kan-prod-sound k σ rs m B C eq ihB ihC with peel eq
  ... | uB , eB , eq₁ with peel eq₁
  ...   | uC , eC , cBC with ihB eB | ihC eC
  ...     | just kB | just kC = just (kan⊢-prod kB kC cBC)
  ...     | just _  | nothing = nothing
  ...     | nothing | _       = nothing

  kan-pi-sound : ∀ k (σ : Sig) {n} (rs : RecSt n) {Δ : Ctx n} (m : Mode)
      (q : Qty) (B : Tm n) (C : Tm (suc n)) {u}
    → FragSig σ → Frag B
    → checkKan k σ rs Δ m (pi q B C) ≡ ok u
    → (∀ {uB} → checkKan k σ rs Δ m B ≡ ok uB → Maybe (σ , Δ ⊢[ m ] B kan⊣ uB))
    → (∀ {uCs} → checkKan k σ (extRec rs false false) (ext Δ q B) m C ≡ ok uCs
         → Maybe (σ , ext Δ q B ⊢[ m ] C kan⊣ uCs))
    → Maybe (σ , Δ ⊢[ m ] pi q B C kan⊣ u)
  kan-pi-sound k σ rs {Δ} m q B C fs FB eq ihB ihC with bview (eqQty q erased)
  ... | bv-t qe = ⊥-elim (fail≢ok (trans (sym (step-t (eqQty q erased) qe)) eq))
  ... | bv-f qne with peel (trans (sym (step-f (eqQty q erased) qne)) eq)
  ...   | _ , ec , eq₁ with peel eq₁
  ...     | uB , eB , eq₂ with peelU eq₂
  ...       | bC , uC , eC , eq₃ with peel eq₃
  ...         | bC′ , eUse , eq₄ with peel eq₄
  ...           | _ , bnd , cBC with ihB eB | ihC eC
  ...             | just kB | just kC =
                    just (kan⊢-pi (notErasedQty qne) (copyOk-sound k σ {s = notCopy} q fs FB ec)
                                  kB kC eUse (ok-tt bnd) cBC)
  ...             | just _  | nothing = nothing
  ...             | nothing | _       = nothing

  kan-pathP-sound : ∀ k (σ : Sig) {n} (rs : RecSt n) {Δ : Ctx n} (m : Mode)
      (B : Tm (suc n)) (a0 a1 : Tm n) {u}
    → checkKan k σ rs Δ m (pathP B a0 a1) ≡ ok u
    → (∀ {uBs} → checkKan k σ (extRec rs false false) (ext Δ reuse ivl) m B ≡ ok uBs
         → Maybe (σ , ext Δ reuse ivl ⊢[ m ] B kan⊣ uBs))
    → (∀ {u0} → check k σ rs Δ m a0 (inst B i0) ≡ ok u0 → ArgChk {σ} Δ m a0 (inst B i0) u0)
    → (∀ {u1} → check k σ rs Δ m a1 (inst B i1) ≡ ok u1 → ArgChk {σ} Δ m a1 (inst B i1) u1)
    → Maybe (σ , Δ ⊢[ m ] pathP B a0 a1 kan⊣ u)
  kan-pathP-sound k σ rs m B a0 a1 eq ihB iha0 iha1 with peelU eq
  ... | bB , uB , eB , eq₁ with peel eq₁
  ...   | _ , bnd , eq₂ with peel eq₂
  ...     | u0 , ea0 , eq₃ with peel eq₃
  ...       | u1 , ea1 , cBu with ihB eB | iha0 ea0 | iha1 ea1
  ...         | just kB | arg-ok Da0 | arg-ok Da1 =
                just (kan⊢-pathP kB (ok-tt bnd) Da0 Da1 cBu)
  ...         | just _  | arg-ok _   | arg-bad    = nothing
  ...         | just _  | arg-bad    | _          = nothing
  ...         | nothing | _          | _          = nothing

  kan-sound : ∀ k (σ : Sig) (m : Mode)
    → FragSig σ
    → ∀ {n} (rs : RecSt n) {Δ : Ctx n} {A u}
    → (FA : Frag A) → AllKanEnds {σ} k m rs Δ FA
    → checkKan k σ rs Δ m A ≡ ok u
    → Maybe (σ , Δ ⊢[ m ] A kan⊣ u)
  kan-sound _ _ _ _  _  f-nat   _ eq = kan-base-sound cb-nat eq
  kan-sound _ _ _ _  _  f-unit  _ eq = kan-base-sound cb-unit eq
  kan-sound _ _ _ _  _  f-empty _ eq = kan-base-sound cb-empty eq
  kan-sound _ _ _ _  _  f-f32ty _ eq = kan-base-sound cb-f32ty eq
  kan-sound _ _ _ _  _  f-wbool _ eq = kan-base-sound cb-wbool eq
  kan-sound _ _ _ _  _  f-dty   _ eq = kan-base-sound cb-dty eq
  kan-sound k σ m fs rs (f-prod {A = B} {B = C} FB FC) (eB , eC) eq =
    kan-prod-sound k σ rs m B C eq
      (kan-sound k σ m fs rs FB eB)
      (kan-sound k σ m fs rs FC eC)
  kan-sound k σ m fs rs (f-pi {q = q} {A = B} {B = C} FB FC) (eB , eC) eq =
    kan-pi-sound k σ rs m q B C fs FB eq
      (kan-sound k σ m fs rs FB eB)
      (kan-sound k σ m fs (extRec rs false false) FC eC)
  kan-sound k σ m fs rs (f-pathP {A = B} {a = a0} {b = a1} FB _ _) (eB , iha0 , iha1) eq =
    kan-pathP-sound k σ rs m B a0 a1 eq
      (kan-sound k σ m fs (extRec rs false false) FB eB)
      iha0
      iha1
  kan-sound k σ m fs rs (f-trunc FB) eB eq with kan-sound k σ m fs rs FB eB eq
  ... | nothing = nothing
  ... | just kB = just (kan⊢-trunc kB)
  kan-sound _ _ _ _ _ f-var                 _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ f-typ                 _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-lam _ _)           _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-app _ _)           _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ f-ze                  _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-su _)              _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ f-one                 _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ f-ctor                _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-mData _ _ _)       _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-mNat _ _ _ _)      _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-mEmp _ _)          _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-mUnit _ _ _)       _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-idt _ _ _)         _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ f-rfl                 _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-rwt _ _ _)         _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ f-def                 _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-ann _ _)           _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-pair _ _)          _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-letp _ _)          _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-nu _)              _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-unf _ _ _)         _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-ucons _)           _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-f32 _)             _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ f-ivl                 _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ f-i0                  _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ f-i1                  _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-plam _)            _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-papp _ _)          _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-coe _ _ _ _)       _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-hcom _ _ _ _ _ _ _) _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-tinc _)            _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-tsquash _ _ _)     _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-trec _ _ _ _ _)    _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-quot _ _)          _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-qcls _)            _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-qeq _ _ _ _)       _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-qsquash _ _ _)     _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-qind _ _ _ _ _ _ _) _ eq = ⊥-elim (fail≢ok eq)
  kan-sound _ _ _ _ _ (f-pdiscr _ _)        _ eq = ⊥-elim (fail≢ok eq)

  coe-infer : ∀ k (σ : Sig) {n} (rs : RecSt n) {Γ : Ctx n} (m : Mode) (hd : Bool)
      (r s : Tm n) (A : Tm (suc n)) (e : Tm n) {T u}
    → FragSig σ → Frag s → Frag A
    → infer′ k σ rs Γ (coe r s A e) m hd ≡ ok (T , u)
    → (∀ {ru} → check k σ rs Γ m r ivl ≡ ok ru → ArgChk {σ} Γ m r ivl ru)
    → (∀ {su-u} → check k σ rs Γ m s ivl ≡ ok su-u → ArgChk {σ} Γ m s ivl su-u)
    → (∀ {uA} → check k σ (extRec rs false false) (ext Γ reuse ivl) spec A typ ≡ ok uA
         → ArgChk {σ} (ext Γ reuse ivl) spec A typ uA)
    → (∀ {kus} → checkKan k σ (extRec rs false false) (ext Γ reuse ivl) m A ≡ ok kus
         → Maybe (σ , ext Γ reuse ivl ⊢[ m ] A kan⊣ kus))
    → (∀ {eu} → check k σ rs Γ m e (inst A r) ≡ ok eu → ArgChk {σ} Γ m e (inst A r) eu)
    → CubAns {σ} Γ m (coe r s A e) T u
  coe-infer k σ rs {Γ} m hd r s A e fs Fs FA eq ihr ihs ihA ihKan ihe with bview (eqMode m run)
  ... | bv-t q = ⊥-elim (fail≢ok (trans (sym (step-t (eqMode m run) q)) eq))
  ... | bv-f nr with peel (trans (sym (step-f (eqMode m run) nr)) eq)
  ...   | ru , req , eq₁ with peel eq₁
  ...     | su-u , seq , eq₂ with peel eq₂
  ...       | uA , Aeq , eq₃ with peelU eq₃
  ...         | bk , ku , keq , eq₄ with peel eq₄
  ...           | _ , bnd , eq₅ with peel eq₅
  ...             | eu , eeq , eq₆ with peel eq₆
  ...               | rsu , crsu , eq₇ with peel eq₇
  ...                 | ksu , cksu , eq₈ with peel eq₈
  ...                   | uses , cuses , eq₉ with ihr req | ihs seq | ihA Aeq | ihKan keq | ihe eeq
  ...                     | arg-ok Dr | arg-ok Ds | arg-ok DA | just kA | arg-ok De =
                            castAns (ok-inj eq₉)
                              (cub-yes (Frag-inst FA Fs)
                                (⇒-coe nr kA (ok-tt bnd) Dr Ds DA De crsu cksu cuses))
  ...                     | arg-ok _ | arg-ok _ | arg-ok _ | just _  | arg-bad = cub-no
  ...                     | arg-ok _ | arg-ok _ | arg-ok _ | nothing | _       = cub-no
  ...                     | arg-ok _ | arg-ok _ | arg-bad  | _       | _       = cub-no
  ...                     | arg-ok _ | arg-bad  | _        | _       | _       = cub-no
  ...                     | arg-bad  | _        | _        | _       | _       = cub-no

  hcom-infer : ∀ k (σ : Sig) {n} (rs : RecSt n) {Γ : Ctx n} (m : Mode) (hd : Bool)
      (r s : Tm n) (A : Tm (suc n)) (x : Tm n) (u0 u1 c : Tm (suc n)) {T u}
    → FragSig σ → Frag r → Frag A → Frag x → Frag u0 → Frag u1 → Frag c
    → infer′ k σ rs Γ (hcom r s A x u0 u1 c) m hd ≡ ok (T , u)
    → (∀ {ru} → check k σ rs Γ m r ivl ≡ ok ru → ArgChk {σ} Γ m r ivl ru)
    → (∀ {su-u} → check k σ rs Γ m s ivl ≡ ok su-u → ArgChk {σ} Γ m s ivl su-u)
    → (∀ {uA} → check k σ (extRec rs false false) (ext Γ reuse ivl) spec A typ ≡ ok uA
         → ArgChk {σ} (ext Γ reuse ivl) spec A typ uA)
    → (∀ {xu} → check k σ rs Γ m x ivl ≡ ok xu → ArgChk {σ} Γ m x ivl xu)
    → (∀ {u0s′} → check k σ (extRec rs false false) (ext Γ reuse ivl) m u0 (wk (inst A i0)) ≡ ok u0s′
         → ArgChk {σ} (ext Γ reuse ivl) m u0 (wk (inst A i0)) u0s′)
    → (∀ {u1s′} → check k σ (extRec rs false false) (ext Γ reuse ivl) m u1 (wk (inst A i1)) ≡ ok u1s′
         → ArgChk {σ} (ext Γ reuse ivl) m u1 (wk (inst A i1)) u1s′)
    → (∀ {cs′} → check k σ (extRec rs false false) (ext Γ reuse ivl) m c A ≡ ok cs′
         → ArgChk {σ} (ext Γ reuse ivl) m c A cs′)
    → (∀ {ru′} → σ , Γ ⊢[ m ] r ⇐ ivl ⊣ ru′
         → Maybe ((σ , Γ ⊢ inst u0 r ≈ᵇ bdry k σ (ext Γ reuse ivl) (instσ r) u0)
                × Frag (bdry k σ (ext Γ reuse ivl) (instσ r) u0)))
    → Maybe ((σ , Γ ⊢ inst c i0 ≈ᵇ bdry k σ (ext Γ reuse ivl) (instσ i0) c)
           × Frag (bdry k σ (ext Γ reuse ivl) (instσ i0) c))
    → (∀ {ru′} → σ , Γ ⊢[ m ] r ⇐ ivl ⊣ ru′
         → Maybe ((σ , Γ ⊢ inst u1 r ≈ᵇ bdry k σ (ext Γ reuse ivl) (instσ r) u1)
                × Frag (bdry k σ (ext Γ reuse ivl) (instσ r) u1)))
    → Maybe ((σ , Γ ⊢ inst c i1 ≈ᵇ bdry k σ (ext Γ reuse ivl) (instσ i1) c)
           × Frag (bdry k σ (ext Γ reuse ivl) (instσ i1) c))
    → CubAns {σ} Γ m (hcom r s A x u0 u1 c) T u
  hcom-infer k σ rs {Γ} m hd r s A x u0 u1 c {T = T} {u = u} fs Fr FA Fx Fu0 Fu1 Fc eq
      ihr ihs ihA ihx ihu0 ihu1 ihc ihbu0 mbc0 ihbu1 mbc1
      with bview (eqMode m run)
  ... | bv-t q = ⊥-elim (fail≢ok (trans (sym (step-t (eqMode m run) q)) eq))
  ... | bv-f nr with peel (trans (sym (step-f (eqMode m run) nr)) eq)
  ...   | ru , req , eq₁ with peel eq₁
  ...     | su-u , seq , eq₂ with peel eq₂
  ...       | xu , eq-Ax , eq₃ with peel eq-Ax
  ...         | uA , Aeq , xeq with peelU eq₃
  ...           | b0 , u0u , u0eq , eq₄ with peelU eq₄
  ...             | b1 , u1u , eq-u01 , eq₅ with peel eq-u01
  ...               | _ , cb0eq , u1eq with peelU eq₅
  ...                 | bc , cu , eq-u1c , eq₆ with peel eq-u1c
  ...                   | _ , cb1eq , ceq with peel eq₆
  ...                     | rsu , eq-bcr , eq₇ with peel eq-bcr
  ...                       | _ , eq-bc1 , crsu with peel eq-bc1
  ...                         | _ , eq-bc0 , b1eq with peel eq-bc0
  ...                           | _ , cbceq , b0eq with peel eq₇
  ...                             | rsxu , crsxu , eq₈ with peel eq₈
  ...                               | uses , cuses , eq₉ =
    goArgs (ihr req) (ihs seq) (ihA Aeq) (ihx xeq) (ihu0 u0eq) (ihu1 u1eq) (ihc ceq)
    where
      goArgs : ArgChk {σ} Γ m r ivl ru
        → ArgChk {σ} Γ m s ivl su-u
        → ArgChk {σ} (ext Γ reuse ivl) spec A typ uA
        → ArgChk {σ} Γ m x ivl xu
        → ArgChk {σ} (ext Γ reuse ivl) m u0 (wk (inst A i0)) (b0 Vec.∷ u0u)
        → ArgChk {σ} (ext Γ reuse ivl) m u1 (wk (inst A i1)) (b1 Vec.∷ u1u)
        → ArgChk {σ} (ext Γ reuse ivl) m c A (bc Vec.∷ cu)
        → CubAns {σ} Γ m (hcom r s A x u0 u1 c) T u
      goArgs (arg-ok Dr) (arg-ok Ds) (arg-ok DA) (arg-ok Dx) (arg-ok Du0) (arg-ok Du1) (arg-ok Dc)
        with bdryConv k fs (Frag-inst Fu0 Fr) (Frag-inst Fc f-i0) (ihbu0 Dr) mbc0 (ok-tt b0eq)
           | bdryConv k fs (Frag-inst Fu1 Fr) (Frag-inst Fc f-i1) (ihbu1 Dr) mbc1 (ok-tt b1eq)
      ... | just bd0 | just bd1 =
              castAns (ok-inj eq₉)
                (cub-yes (Frag-inst FA Fx)
                  (⇒-hcom nr Dr Ds DA Dx
                    Du0 (ok-tt cb0eq) Du1 (ok-tt cb1eq) Dc (ok-tt cbceq)
                    bd0 bd1 crsu crsxu cuses))
      ... | just _   | nothing  = cub-no
      ... | nothing  | _        = cub-no
      goArgs (arg-ok _) (arg-ok _) (arg-ok _) (arg-ok _) (arg-ok _) (arg-ok _) arg-bad = cub-no
      goArgs (arg-ok _) (arg-ok _) (arg-ok _) (arg-ok _) (arg-ok _) arg-bad    _       = cub-no
      goArgs (arg-ok _) (arg-ok _) (arg-ok _) (arg-ok _) arg-bad    _          _       = cub-no
      goArgs (arg-ok _) (arg-ok _) (arg-ok _) arg-bad    _          _          _       = cub-no
      goArgs (arg-ok _) (arg-ok _) arg-bad    _          _          _          _       = cub-no
      goArgs (arg-ok _) arg-bad    _          _          _          _          _       = cub-no
      goArgs arg-bad    _          _          _          _          _          _       = cub-no

  bdryTsquash-sound : ∀ k σ {n} {Δ : Ctx n}
    {x₁ x′ y₁ y′ r₁ r′ : Tm n}
    → FragSig σ
    → Maybe ((σ , Δ ⊢ x₁ ≈ᵇ x′) × Frag x′)
    → Maybe ((σ , Δ ⊢ y₁ ≈ᵇ y′) × Frag y′)
    → Maybe ((σ , Δ ⊢ r₁ ≈ᵇ r′) × Frag r′)
    → Maybe ((σ , Δ ⊢ tsquash x₁ y₁ r₁ ≈ᵇ bdryTsquash x′ y′ r′ (whnf k σ r′) (iEndView (whnf k σ r′)))
           × Frag (bdryTsquash x′ y′ r′ (whnf k σ r′) (iEndView (whnf k σ r′))))
  bdryTsquash-sound k σ {Δ = Δ} {x₁ = x₁} {x′ = x′} {y₁ = y₁} {y′ = y′} {r₁ = r₁} {r′ = r′} fs
      (just (Dx , Fx′)) (just (Dy , Fy′)) (just (Dr , Fr′)) =
    goR (whnf k σ r′) (iEndView (whnf k σ r′)) refl
    where
      goR : ∀ w (v : IEndView w) → whnf k σ r′ ≡ w
        → Maybe ((σ , Δ ⊢ tsquash x₁ y₁ r₁ ≈ᵇ bdryTsquash x′ y′ r′ w v)
               × Frag (bdryTsquash x′ y′ r′ w v))
      goR .(ok i0) iev-i0 wheq =
        just (≈ᵇ-trans (≈ᵇ-tsquash Dx Dy (≈ᵇ-trans Dr (≈ᵇ-conv (whnf-≈ k σ fs Fr′ wheq))))
                       (≈ᵇ-conv (⟶→≈ ι-tsquash0))
             , Fx′)
      goR .(ok i1) iev-i1 wheq =
        just (≈ᵇ-trans (≈ᵇ-tsquash Dx Dy (≈ᵇ-trans Dr (≈ᵇ-conv (whnf-≈ k σ fs Fr′ wheq))))
                       (≈ᵇ-conv (⟶→≈ ι-tsquash1))
             , Fy′)
      goR w (iev-no .w) _ =
        just (≈ᵇ-tsquash Dx Dy Dr , f-tsquash Fx′ Fy′ Fr′)
  bdryTsquash-sound _ _ _ (just _) (just _) nothing  = nothing
  bdryTsquash-sound _ _ _ (just _) nothing  _        = nothing
  bdryTsquash-sound _ _ _ nothing  _        _        = nothing

  trec-infer : ∀ k (σ : Sig) {n} (rs : RecSt n) {Γ : Ctx n} (m : Mode) (hd : Bool)
      (A B h f e : Tm n) {T u}
    → Frag B
    → infer′ k σ rs Γ (trec A B h f e) m hd ≡ ok (T , u)
    → (∀ {uA} → check k σ rs Γ spec A typ ≡ ok uA → ArgChk {σ} Γ spec A typ uA)
    → (∀ {uB} → check k σ rs Γ spec B typ ≡ ok uB → ArgChk {σ} Γ spec B typ uB)
    → (∀ {hu} → check k σ rs Γ m h (isPropTy B) ≡ ok hu → ArgChk {σ} Γ m h (isPropTy B) hu)
    → (∀ {fu} → check k σ rs Γ m f (pi affine A (wk B)) ≡ ok fu → ArgChk {σ} Γ m f (pi affine A (wk B)) fu)
    → (∀ {eu} → check k σ rs Γ m e (trunc A) ≡ ok eu → ArgChk {σ} Γ m e (trunc A) eu)
    → CubAns {σ} Γ m (trec A B h f e) T u
  trec-infer k σ rs {Γ} m hd A B h f e FB eq ihA ihB ihh ihf ihe with bview (eqMode m run)
  ... | bv-t q = ⊥-elim (fail≢ok (trans (sym (step-t (eqMode m run) q)) eq))
  ... | bv-f nr with peel (trans (sym (step-f (eqMode m run) nr)) eq)
  ...   | hu , eq-ABh , eq₁ with peel eq-ABh
  ...     | uB , eq-AB , heq with peel eq-AB
  ...       | uA , Aeq , Beq with peel eq₁
  ...         | fu , feq , eq₂ with peel eq₂
  ...           | eu , eeq , eq₃ with peel eq₃
  ...             | hfu , chfu , eq₄ with peel eq₄
  ...               | uses , cuses , eq₅ with ihA Aeq | ihB Beq | ihh heq | ihf feq | ihe eeq
  ...                 | arg-ok DA | arg-ok DB | arg-ok Dh | arg-ok Df | arg-ok De =
                        castAns (ok-inj eq₅)
                          (cub-yes FB (⇒-trec nr DA DB Dh Df De chfu cuses))
  ...                 | arg-ok _ | arg-ok _ | arg-ok _ | arg-ok _ | arg-bad = cub-no
  ...                 | arg-ok _ | arg-ok _ | arg-ok _ | arg-bad  | _       = cub-no
  ...                 | arg-ok _ | arg-ok _ | arg-bad  | _        | _       = cub-no
  ...                 | arg-ok _ | arg-bad  | _        | _        | _       = cub-no
  ...                 | arg-bad  | _        | _        | _        | _       = cub-no

  bdryQeq-sound : ∀ k σ {n} {Δ : Ctx n}
    {a₁ a′ b₁ b′ rel₁ rel′ r₁ r′ : Tm n}
    → FragSig σ
    → Maybe ((σ , Δ ⊢ a₁ ≈ᵇ a′) × Frag a′)
    → Maybe ((σ , Δ ⊢ b₁ ≈ᵇ b′) × Frag b′)
    → Maybe ((σ , Δ ⊢ rel₁ ≈ᵇ rel′) × Frag rel′)
    → Maybe ((σ , Δ ⊢ r₁ ≈ᵇ r′) × Frag r′)
    → Maybe ((σ , Δ ⊢ qeq a₁ b₁ rel₁ r₁ ≈ᵇ bdryQeq a′ b′ rel′ r′ (whnf k σ r′) (iEndView (whnf k σ r′)))
           × Frag (bdryQeq a′ b′ rel′ r′ (whnf k σ r′) (iEndView (whnf k σ r′))))
  bdryQeq-sound k σ {Δ = Δ} {a₁ = a₁} {a′ = a′} {b₁ = b₁} {b′ = b′} {rel₁ = rel₁} {rel′ = rel′} {r₁ = r₁} {r′ = r′} fs
      (just (Da , Fa′)) (just (Db , Fb′)) (just (Drel , Frel′)) (just (Dr , Fr′)) =
    goR (whnf k σ r′) (iEndView (whnf k σ r′)) refl
    where
      goR : ∀ w (v : IEndView w) → whnf k σ r′ ≡ w
        → Maybe ((σ , Δ ⊢ qeq a₁ b₁ rel₁ r₁ ≈ᵇ bdryQeq a′ b′ rel′ r′ w v)
               × Frag (bdryQeq a′ b′ rel′ r′ w v))
      goR .(ok i0) iev-i0 wheq =
        just (≈ᵇ-trans (≈ᵇ-qeq Da Db Drel (≈ᵇ-trans Dr (≈ᵇ-conv (whnf-≈ k σ fs Fr′ wheq))))
                       (≈ᵇ-conv (⟶→≈ ι-qeq0))
             , f-qcls Fa′)
      goR .(ok i1) iev-i1 wheq =
        just (≈ᵇ-trans (≈ᵇ-qeq Da Db Drel (≈ᵇ-trans Dr (≈ᵇ-conv (whnf-≈ k σ fs Fr′ wheq))))
                       (≈ᵇ-conv (⟶→≈ ι-qeq1))
             , f-qcls Fb′)
      goR w (iev-no .w) _ =
        just (≈ᵇ-qeq Da Db Drel Dr , f-qeq Fa′ Fb′ Frel′ Fr′)
  bdryQeq-sound _ _ _ (just _) (just _) (just _) nothing  = nothing
  bdryQeq-sound _ _ _ (just _) (just _) nothing  _        = nothing
  bdryQeq-sound _ _ _ (just _) nothing  _        _        = nothing
  bdryQeq-sound _ _ _ nothing  _        _        _        = nothing

  bdryQsquash-sound : ∀ k σ {n} {Δ : Ctx n}
    {p₁ p′ q₁ q′ r₁ r′ : Tm n}
    → FragSig σ
    → Maybe ((σ , Δ ⊢ p₁ ≈ᵇ p′) × Frag p′)
    → Maybe ((σ , Δ ⊢ q₁ ≈ᵇ q′) × Frag q′)
    → Maybe ((σ , Δ ⊢ r₁ ≈ᵇ r′) × Frag r′)
    → Maybe ((σ , Δ ⊢ qsquash p₁ q₁ r₁ ≈ᵇ bdryQsquash p′ q′ r′ (whnf k σ r′) (iEndView (whnf k σ r′)))
           × Frag (bdryQsquash p′ q′ r′ (whnf k σ r′) (iEndView (whnf k σ r′))))
  bdryQsquash-sound k σ {Δ = Δ} {p₁ = p₁} {p′ = p′} {q₁ = q₁} {q′ = q′} {r₁ = r₁} {r′ = r′} fs
      (just (Dp , Fp′)) (just (Dq , Fq′)) (just (Dr , Fr′)) =
    goR (whnf k σ r′) (iEndView (whnf k σ r′)) refl
    where
      goR : ∀ w (v : IEndView w) → whnf k σ r′ ≡ w
        → Maybe ((σ , Δ ⊢ qsquash p₁ q₁ r₁ ≈ᵇ bdryQsquash p′ q′ r′ w v)
               × Frag (bdryQsquash p′ q′ r′ w v))
      goR .(ok i0) iev-i0 wheq =
        just (≈ᵇ-trans (≈ᵇ-qsquash Dp Dq (≈ᵇ-trans Dr (≈ᵇ-conv (whnf-≈ k σ fs Fr′ wheq))))
                       (≈ᵇ-conv (⟶→≈ ι-qsquash0))
             , Fp′)
      goR .(ok i1) iev-i1 wheq =
        just (≈ᵇ-trans (≈ᵇ-qsquash Dp Dq (≈ᵇ-trans Dr (≈ᵇ-conv (whnf-≈ k σ fs Fr′ wheq))))
                       (≈ᵇ-conv (⟶→≈ ι-qsquash1))
             , Fq′)
      goR w (iev-no .w) _ =
        just (≈ᵇ-qsquash Dp Dq Dr , f-qsquash Fp′ Fq′ Fr′)
  bdryQsquash-sound _ _ _ (just _) (just _) nothing  = nothing
  bdryQsquash-sound _ _ _ (just _) nothing  _        = nothing
  bdryQsquash-sound _ _ _ nothing  _        _        = nothing

  qind-infer : ∀ k (σ : Sig) {n} (rs : RecSt n) {Γ : Ctx n} (m : Mode) (hd : Bool)
      (A R B h f resp e : Tm n) {T u}
    → Frag B → Frag e
    → infer′ k σ rs Γ (qind A R B h f resp e) m hd ≡ ok (T , u)
    → (∀ {uA} → check k σ rs Γ spec A typ ≡ ok uA → ArgChk {σ} Γ spec A typ uA)
    → (∀ {uR} → check k σ rs Γ spec R (quotRelKind A) ≡ ok uR → ArgChk {σ} Γ spec R (quotRelKind A) uR)
    → (∀ {uB} → check k σ rs Γ spec B (qindMotKind A R) ≡ ok uB → ArgChk {σ} Γ spec B (qindMotKind A R) uB)
    → (∀ {hu} → check k σ rs Γ m h (qindSetTy A R B) ≡ ok hu → ArgChk {σ} Γ m h (qindSetTy A R B) hu)
    → (∀ {fu} → check k σ rs Γ m f (qindClsTy A B) ≡ ok fu → ArgChk {σ} Γ m f (qindClsTy A B) fu)
    → (∀ {respu} → check k σ rs Γ m resp (qindRespTy A R B f) ≡ ok respu → ArgChk {σ} Γ m resp (qindRespTy A R B f) respu)
    → (∀ {eu} → check k σ rs Γ m e (quot A R) ≡ ok eu → ArgChk {σ} Γ m e (quot A R) eu)
    → CubAns {σ} Γ m (qind A R B h f resp e) T u
  qind-infer k σ rs {Γ} m hd A R B h f resp e FB Fe eq ihA ihR ihB ihh ihf ihresp ihe with bview (eqMode m run)
  ... | bv-t q = ⊥-elim (fail≢ok (trans (sym (step-t (eqMode m run) q)) eq))
  ... | bv-f nr with peel (trans (sym (step-f (eqMode m run) nr)) eq)
  ...   | hu , eq-ARBh , eq₁ with peel eq-ARBh
  ...     | uB , eq-ARB , heq with peel eq-ARB
  ...       | uR , eq-AR , Beq with peel eq-AR
  ...         | uA , Aeq , Req with peel eq₁
  ...           | fu , feq , eq₂ with peel eq₂
  ...             | respu , respeq , eq₃ with peel eq₃
  ...               | eu , eeq , eq₄ with peel eq₄
  ...                 | hfru , chfru , eq₅ with peel eq₅
  ...                   | uses , cuses , eq₆ with ihA Aeq | ihR Req | ihB Beq | ihh heq | ihf feq | ihresp respeq | ihe eeq
  ...                     | arg-ok DA | arg-ok DR | arg-ok DB | arg-ok Dh | arg-ok Df | arg-ok Dresp | arg-ok De =
                            castAns (ok-inj eq₆)
                              (cub-yes (f-app FB Fe) (⇒-qind nr DA DR DB Dh Df Dresp De chfru cuses))
  ...                     | arg-ok _ | arg-ok _ | arg-ok _ | arg-ok _ | arg-ok _ | arg-ok _ | arg-bad = cub-no
  ...                     | arg-ok _ | arg-ok _ | arg-ok _ | arg-ok _ | arg-ok _ | arg-bad  | _       = cub-no
  ...                     | arg-ok _ | arg-ok _ | arg-ok _ | arg-ok _ | arg-bad  | _        | _       = cub-no
  ...                     | arg-ok _ | arg-ok _ | arg-ok _ | arg-bad  | _        | _        | _       = cub-no
  ...                     | arg-ok _ | arg-ok _ | arg-bad  | _        | _        | _        | _       = cub-no
  ...                     | arg-ok _ | arg-bad  | _        | _        | _        | _        | _       = cub-no
  ...                     | arg-bad  | _        | _        | _        | _        | _        | _       = cub-no

  pdiscr-infer : ∀ k (σ : Sig) {n} (rs : RecSt n) {Γ : Ctx n} (m : Mode) (hd : Bool)
      (b p : Tm n) {T u}
    → infer′ k σ rs Γ (pdiscr b p) m hd ≡ ok (T , u)
    → (∀ {ub} → check k σ rs Γ spec b nat ≡ ok ub → ArgChk {σ} Γ spec b nat ub)
    → (∀ {pu} → check k σ rs Γ m p (pathP nat ze (su b)) ≡ ok pu → ArgChk {σ} Γ m p (pathP nat ze (su b)) pu)
    → CubAns {σ} Γ m (pdiscr b p) T u
  pdiscr-infer k σ rs {Γ} m hd b p eq ihb ihp with bview (eqMode m run)
  ... | bv-t q = ⊥-elim (fail≢ok (trans (sym (step-t (eqMode m run) q)) eq))
  ... | bv-f nr with peel (trans (sym (step-f (eqMode m run) nr)) eq)
  ...   | pu , eq-bp , eq₁ with peel eq-bp
  ...     | ub , beq , peq with ihb beq | ihp peq
  ...       | arg-ok Db | arg-ok Dp =
              castAns (ok-inj eq₁) (cub-yes f-empty (⇒-pdiscr nr Db Dp))
  ...       | arg-ok _  | arg-bad   = cub-no
  ...       | arg-bad   | _         = cub-no
