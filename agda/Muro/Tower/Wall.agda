------------------------------------------------------------------------
-- Pillar 2: Turning "The wall" (spec, evidence, and permission erasure)
-- into formal theorems and composable implementation spans.
--
-- 1. Closes the `decide ∘ erase` gap for `Muro.Beam` (`.mbi` images):
--    For every `⊢[ run ]` derivation in the live `Muro.Beam` fragment
--    (`Beam⇒` / `Beam⇐`: `var`, `ze`, `su`, inferred and checked `lam`,
--    live `app` across affine, reuse-data, and reuse-closure rules,
--    `mNat` with arbitrary dependent `spec` motives, `ann`, and
--    `⇐-conv`), `Muro.Beam.erase` succeeds AND `Muro.Grade.decide run`
--    accepts the erased `GTm` (`beam-decide-erase-⇒`,
--    `beam-decide-erase-⇐`, `beam-decide-erase-closed`).
--
-- 2. Proves Wall Non-Interference on `Muro.Beam.erase`
--    (`beam-wall-noninterference` and `beam-wall-showPure`): replacing
--    or stripping any `spec`-mode domain, `mNat` motive, or type
--    annotation produces the exact same erased `GTm` and `.mbi` image.
--
-- 3. Proves physical ghost-step deletion on `Muro.Own` (`exec0-erase`
--    and `erase-noGhost`: removing `spl`, `jn`, and `drp` yields a
--    `NoGhost` action list with identical `exec0` behavior) and
--    composes a 2-layer `Muro.Tower` erasure tower:
--      `CheckedOwnSys` ←(authEraseSpan)─ `UncheckedOwnSys`
--                      ←(ghostStripSpan)─ `GhostErasedSys`
--    via `_∘ₛ_`, proving `ForwardSim` and `Complete` end-to-end.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Muro.Tower.Wall where

open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Nat.Properties using (+-identityʳ; _≟_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Vec.Base as Vec using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using (yes; no)

open import Muro.Base
  using ( Mode; run; spec; Qty; affine; reuse; erased; eqQty
        ; Use; U0; U1; Uω; Result; ok; fail )
open import Muro.Syntax
  using ( Tm; var; typ; pi; lam; app; nat; ze; su; unit; one; empty
        ; dty; ctor; mData; mNat; mEmp; mUnit; idt; rfl; rwt; def; ann
        ; prod; pair; letp; nu; unf; ucons; i64; f32ty; tensor
        ; addi; muli; addt; toi64; packi; word; f32 )
open import Muro.Subst using (inst; motSuc)
open import Muro.Env
  using ( Sig; Bind; bind; Ctx; wkBind; ext; qtyOf; predQty
        ; UseVec; u0s; scaleUse; scaleω; oneHot
        ; addUse; addUses; maxUse; maxUses
        ; combine; combineAlt; checkBound; appUses )
open import Muro.Convert using (_⊢[_]_≈_)
open import Muro.Data using (IsData; IsCopy; CopyOk)
open import Muro.Judgement
  using ( _,_⊢[_]_⇒_⊣_; _,_⊢[_]_⇐_⊣_; _,_⊢_wf
        ; ⇒-var-run; ⇒-ze; ⇒-su; ⇒-lam; ⇒-app-aff; ⇒-app-reuse; ⇒-app-copy
        ; ⇒-mNat; ⇒-ann; ⇐-conv; ⇐-lam )
open import Muro.Grade
  using ( Grade; g0; gω; aff
        ; Count; finᶜ; many; sat
        ; Pair; gp; pcomp; ptype; Spent; sp; Uses; GCtx
        ; GTm; gvar; gtyp; glam; gpi; gapp; gze; gsu; gmatch
        ; zeros; oneS; charge; addᶜ; addU; maxᶜ; maxU
        ; hold; predPair; decide )
open import Muro.Beam using (type0; compGrade; erase; showPure)
import Muro.Own.Perm as OPerm
import Muro.Own.Heap as OHeap
import Muro.Own.Run as ORun
open import Muro.Tower
  using ( Sys; mkSys; oneStep
        ; Mor; mkMor; Span; mkSpan
        ; ForwardSim; Complete; _∘ₛ_; forwardSim-comp; complete-comp )

------------------------------------------------------------------------
-- Context erasure and monotonic grade widening (`PairSub`, `GCtxSub`).
------------------------------------------------------------------------

eraseBind : ∀ {m} → Bind m → Pair
eraseBind (bind q _) = gp (compGrade q) type0

eraseVec : ∀ {m n} → Vec (Bind m) n → GCtx n
eraseVec []       = []
eraseVec (b ∷ bs) = eraseBind b ∷ eraseVec bs

eraseCtx : ∀ {n} → Ctx n → GCtx n
eraseCtx = eraseVec

eraseVec-map-wk : ∀ {m n} (bs : Vec (Bind m) n) → eraseVec (Vec.map wkBind bs) ≡ eraseVec bs
eraseVec-map-wk []              = refl
eraseVec-map-wk (bind q _ ∷ bs) = cong (gp (compGrade q) type0 ∷_) (eraseVec-map-wk bs)

eraseCtx-ext : ∀ {n} (Γ : Ctx n) (q : Qty) (A : Tm n) →
               eraseCtx (ext Γ q A) ≡ (gp (compGrade q) type0 ∷ eraseCtx Γ)
eraseCtx-ext Γ q _ = cong (gp (compGrade q) type0 ∷_) (eraseVec-map-wk Γ)

lookup-eraseVec : ∀ {m n} (bs : Vec (Bind m) n) (x : Fin n) →
                  Vec.lookup (eraseVec bs) x ≡ gp (compGrade (Bind.bqty (Vec.lookup bs x))) type0
lookup-eraseVec (bind _ _ ∷ _)  fzero    = refl
lookup-eraseVec (_        ∷ bs) (fsuc x) = lookup-eraseVec bs x

lookup-eraseCtx : ∀ {n} (Γ : Ctx n) (x : Fin n) →
                  Vec.lookup (eraseCtx Γ) x ≡ gp (compGrade (qtyOf Γ x)) type0
lookup-eraseCtx = lookup-eraseVec

data PairSub : Pair → Pair → Set where
  psRefl    : ∀ {p} → PairSub p p
  psAffToω  : PairSub (gp aff type0) (gp gω type0)
  psAffTyω  : PairSub (gp aff type0) (gp aff gω)
  psAffBoth : PairSub (gp aff type0) (gp gω gω)
  psωTyω    : PairSub (gp gω type0) (gp gω gω)

pairSub-trans : ∀ {p₁ p₂ p₃} → PairSub p₁ p₂ → PairSub p₂ p₃ → PairSub p₁ p₃
pairSub-trans psRefl   q       = q
pairSub-trans p        psRefl  = p
pairSub-trans psAffToω psωTyω  = psAffBoth

data GCtxSub : ∀ {n} → GCtx n → GCtx n → Set where
  gcs[] : GCtxSub [] []
  gcs∷  : ∀ {n} {p₁ p₂ : Pair} {Γ₁ Γ₂ : GCtx n} →
          PairSub p₁ p₂ → GCtxSub Γ₁ Γ₂ → GCtxSub (p₁ ∷ Γ₁) (p₂ ∷ Γ₂)

gctxSub-refl : ∀ {n} (Γ : GCtx n) → GCtxSub Γ Γ
gctxSub-refl []      = gcs[]
gctxSub-refl (_ ∷ Γ) = gcs∷ psRefl (gctxSub-refl Γ)

lookup-gctxSub : ∀ {n} {Γ₁ Γ₂ : GCtx n} (x : Fin n) →
                 GCtxSub Γ₁ Γ₂ → PairSub (Vec.lookup Γ₁ x) (Vec.lookup Γ₂ x)
lookup-gctxSub fzero    (gcs∷ ps _)  = ps
lookup-gctxSub (fsuc x) (gcs∷ _ gcs) = lookup-gctxSub x gcs

------------------------------------------------------------------------
-- Relational correspondence between kernel `UseVec` and grade `Uses`.
------------------------------------------------------------------------

data CountRel : Use → Count → Set where
  cr0  : CountRel U0 (finᶜ zero)
  cr10 : CountRel U1 (finᶜ zero)
  cr11 : CountRel U1 (finᶜ (suc zero))
  crω  : ∀ {c} → CountRel Uω c

data SpentRel : Use → Spent → Set where
  sr : ∀ {u c} → CountRel u c → SpentRel u (sp c (finᶜ zero))

data UsesRel : ∀ {n} → UseVec n → Uses n → Set where
  ur[] : UsesRel [] []
  ur∷  : ∀ {n} {u : Use} {s : Spent} {us : UseVec n} {ss : Uses n} →
         SpentRel u s → UsesRel us ss → UsesRel (u ∷ us) (s ∷ ss)

usesRel-zeros : ∀ {n} → UsesRel (u0s {n}) (zeros {n})
usesRel-zeros {zero}  = ur[]
usesRel-zeros {suc _} = ur∷ (sr cr0) usesRel-zeros

usesRel-oneHot : ∀ {n} (x : Fin n) (q : Qty) →
                 (q ≡ erased → ⊥) →
                 UsesRel (oneHot x (if eqQty q reuse then Uω else U1))
                         (oneS x (charge run))
usesRel-oneHot fzero    erased neq = ⊥-elim (neq refl)
usesRel-oneHot fzero    affine _   = ur∷ (sr cr11) usesRel-zeros
usesRel-oneHot fzero    reuse  _   = ur∷ (sr crω)  usesRel-zeros
usesRel-oneHot (fsuc x) q      neq = ur∷ (sr cr0)  (usesRel-oneHot x q neq)

countRel-scale : ∀ {u c} → CountRel u c → CountRel (scaleUse u) c
countRel-scale cr0  = cr0
countRel-scale cr10 = crω
countRel-scale cr11 = crω
countRel-scale crω  = crω

usesRel-scaleω : ∀ {n} {us : UseVec n} {ss : Uses n} →
                 UsesRel us ss → UsesRel (scaleω us) ss
usesRel-scaleω ur[]            = ur[]
usesRel-scaleω (ur∷ (sr r) rs) = ur∷ (sr (countRel-scale r)) (usesRel-scaleω rs)

private
  ok-inj : ∀ {A : Set} {x y : A} → ok x ≡ ok y → x ≡ y
  ok-inj refl = refl

  gvar-inj : ∀ {n} {x y : Fin n} → gvar x ≡ gvar y → x ≡ y
  gvar-inj refl = refl

  fail≢ok : ∀ {A : Set} {msg} {v : A} → fail msg ≡ ok v → ⊥
  fail≢ok ()

  addᶜ-zeroʳ : ∀ (c : Count) → addᶜ c (finᶜ zero) ≡ c
  addᶜ-zeroʳ (finᶜ m) = cong finᶜ (+-identityʳ m)
  addᶜ-zeroʳ many     = refl

  addᶜ-zeroˡ : ∀ (c : Count) → addᶜ (finᶜ zero) c ≡ c
  addᶜ-zeroˡ (finᶜ _) = refl
  addᶜ-zeroˡ many     = refl

countRel-add : ∀ {u₁ u₂ u c₁ c₂} →
               addUse u₁ u₂ ≡ ok u →
               CountRel u₁ c₁ → CountRel u₂ c₂ →
               CountRel u (addᶜ c₁ c₂)
countRel-add {c₂ = c₂} eq cr0 r₂ rewrite sym (ok-inj eq) | addᶜ-zeroˡ c₂ = r₂
countRel-add eq cr10 cr0  rewrite sym (ok-inj eq) = cr10
countRel-add eq cr11 cr0  rewrite sym (ok-inj eq) = cr11
countRel-add () cr10 cr10
countRel-add () cr10 cr11
countRel-add () cr11 cr10
countRel-add () cr11 cr11
countRel-add eq cr10 crω  rewrite sym (ok-inj eq) = crω
countRel-add eq cr11 crω  rewrite sym (ok-inj eq) = crω
countRel-add eq crω  cr0  rewrite sym (ok-inj eq) = crω
countRel-add eq crω  cr10 rewrite sym (ok-inj eq) = crω
countRel-add eq crω  cr11 rewrite sym (ok-inj eq) = crω
countRel-add eq crω  crω  rewrite sym (ok-inj eq) = crω

usesRel-add : ∀ {n} {u₁ u₂ u : UseVec n} {s₁ s₂ : Uses n} →
              addUses u₁ u₂ ≡ ok u →
              UsesRel u₁ s₁ → UsesRel u₂ s₂ →
              UsesRel u (addU s₁ s₂)
usesRel-add refl ur[] ur[] = ur[]
usesRel-add {u₁ = x ∷ xs} {u₂ = y ∷ ys} eq (ur∷ (sr r₁) rs₁) (ur∷ (sr r₂) rs₂)
  with addUse x y in eqXY | addUses xs ys in eqRest
... | fail _ | _      = ⊥-elim (fail≢ok eq)
... | ok _   | fail _ = ⊥-elim (fail≢ok eq)
... | ok _   | ok _   rewrite sym (ok-inj eq) =
  ur∷ (sr (countRel-add eqXY r₁ r₂)) (usesRel-add eqRest rs₁ rs₂)

countRel-max : ∀ {u₁ u₂ c₁ c₂} →
               CountRel u₁ c₁ → CountRel u₂ c₂ →
               CountRel (maxUse u₁ u₂) (maxᶜ c₁ c₂)
countRel-max cr0  cr0  = cr0
countRel-max cr0  cr10 = cr10
countRel-max cr0  cr11 = cr11
countRel-max cr0  crω  = crω
countRel-max cr10 cr0  = cr10
countRel-max cr10 cr10 = cr10
countRel-max cr10 cr11 = cr11
countRel-max cr10 crω  = crω
countRel-max cr11 cr0  = cr11
countRel-max cr11 cr10 = cr11
countRel-max cr11 cr11 = cr11
countRel-max cr11 crω  = crω
countRel-max crω  cr0  = crω
countRel-max crω  cr10 = crω
countRel-max crω  cr11 = crω
countRel-max crω  crω  = crω

usesRel-max : ∀ {n} {u₁ u₂ : UseVec n} {s₁ s₂ : Uses n} →
              UsesRel u₁ s₁ → UsesRel u₂ s₂ →
              UsesRel (maxUses u₁ u₂) (maxU s₁ s₂)
usesRel-max ur[]              ur[]              = ur[]
usesRel-max (ur∷ (sr r₁) rs₁) (ur∷ (sr r₂) rs₂) =
  ur∷ (sr (countRel-max r₁ r₂)) (usesRel-max rs₁ rs₂)

hold-from-bound : ∀ (q : Qty) {u0 : Use} {s0 : Spent} →
                  checkBound run q u0 ≡ ok tt →
                  SpentRel u0 s0 →
                  hold run (compGrade q) type0 s0 ≡ ok tt
hold-from-bound erased _  (sr cr0)            = refl
hold-from-bound erased () (sr cr10)
hold-from-bound erased () (sr cr11)
hold-from-bound erased () (sr crω)
hold-from-bound affine _  (sr cr0)            = refl
hold-from-bound affine _  (sr cr10)           = refl
hold-from-bound affine _  (sr cr11)           = refl
hold-from-bound affine () (sr crω)
hold-from-bound reuse  _  (sr cr0)            = refl
hold-from-bound reuse  _  (sr cr10)           = refl
hold-from-bound reuse  _  (sr cr11)           = refl
hold-from-bound reuse  _  (sr (crω {finᶜ _})) = refl
hold-from-bound reuse  _  (sr (crω {many}))   = refl

hold-pairSub : ∀ {p₁ p₂ : Pair} {u0 : Use} {s0 : Spent} →
               PairSub p₁ p₂ →
               SpentRel u0 s0 →
               hold run (pcomp p₁) (ptype p₁) s0 ≡ ok tt →
               hold run (pcomp p₂) (ptype p₂) s0 ≡ ok tt
hold-pairSub psRefl    _                  eq = eq
hold-pairSub psAffToω  (sr cr0)           _  = refl
hold-pairSub psAffToω  (sr cr10)          _  = refl
hold-pairSub psAffToω  (sr cr11)          _  = refl
hold-pairSub psAffToω  (sr (crω {finᶜ _})) _ = refl
hold-pairSub psAffToω  (sr (crω {many}))   _ = refl
hold-pairSub psAffTyω  (sr {c = c} _) eq with sat aff c
... | true  = refl
... | false = ⊥-elim (fail≢ok eq)
hold-pairSub psAffBoth (sr cr0)           _  = refl
hold-pairSub psAffBoth (sr cr10)          _  = refl
hold-pairSub psAffBoth (sr cr11)          _  = refl
hold-pairSub psAffBoth (sr (crω {finᶜ _})) _ = refl
hold-pairSub psAffBoth (sr (crω {many}))   _ = refl
hold-pairSub psωTyω    (sr cr0)           _  = refl
hold-pairSub psωTyω    (sr cr10)          _  = refl
hold-pairSub psωTyω    (sr cr11)          _  = refl
hold-pairSub psωTyω    (sr (crω {finᶜ _})) _ = refl
hold-pairSub psωTyω    (sr (crω {many}))   _ = refl

------------------------------------------------------------------------
-- Live `run` derivations of the `Muro.Beam` fragment (`Beam⇒`, `Beam⇐`).
------------------------------------------------------------------------

mutual
  data Beam⇒ {σ : Sig} : ∀ {n} {Γ : Ctx n} {t A : Tm n} {u : UseVec n} →
             σ , Γ ⊢[ run ] t ⇒ A ⊣ u → Set where
    b-var       : ∀ {n} {Γ : Ctx n} {x} {neq : qtyOf Γ x ≡ erased → ⊥} →
                  Beam⇒ (⇒-var-run {σ = σ} {Γ = Γ} {x = x} neq)
    b-ze        : ∀ {n} {Γ : Ctx n} →
                  Beam⇒ (⇒-ze {σ = σ} {Γ = Γ} {m = run})
    b-su        : ∀ {n} {Γ : Ctx n} {t u} {d : σ , Γ ⊢[ run ] t ⇐ nat ⊣ u} →
                  Beam⇐ d → Beam⇒ (⇒-su d)
    b-lam       : ∀ {n} {Γ : Ctx n} {q A t B u0 us}
                  {wfA : σ , Γ ⊢ A wf} {cp : CopyOk σ q A}
                  {d : σ , ext Γ q A ⊢[ run ] t ⇒ B ⊣ (u0 ∷ us)}
                  {cb : checkBound run q u0 ≡ ok tt} →
                  Beam⇒ d → Beam⇒ (⇒-lam wfA cp d cb)
    b-app-aff   : ∀ {n} {Γ : Ctx n} {F A B f a fu au uses}
                  {df : σ , Γ ⊢[ run ] f ⇒ F ⊣ fu}
                  {eqF : σ ⊢[ spec ] F ≈ pi affine A B}
                  {da : σ , Γ ⊢[ run ] a ⇐ A ⊣ au}
                  {comb : appUses σ run f fu au ≡ ok uses} →
                  Beam⇒ df → Beam⇐ da → Beam⇒ (⇒-app-aff df eqF da comb)
    b-app-reuse : ∀ {n} {Γ : Ctx n} {F A B f a fu au uses}
                  {df : σ , Γ ⊢[ run ] f ⇒ F ⊣ fu}
                  {eqF : σ ⊢[ spec ] F ≈ pi reuse A B}
                  {isd : IsData σ A}
                  {da : σ , Γ ⊢[ run ] a ⇐ A ⊣ au}
                  {comb : appUses σ run f fu au ≡ ok uses} →
                  Beam⇒ df → Beam⇐ da → Beam⇒ (⇒-app-reuse df eqF isd da comb)
    b-app-copy  : ∀ {n} {Γ : Ctx n} {F A B f a fu au uses}
                  {df : σ , Γ ⊢[ run ] f ⇒ F ⊣ fu}
                  {eqF : σ ⊢[ spec ] F ≈ pi reuse A B}
                  {isc : IsCopy σ A}
                  {da : σ , Γ ⊢[ run ] a ⇐ A ⊣ au}
                  {comb : appUses σ run f fu (scaleω au) ≡ ok uses} →
                  Beam⇒ df → Beam⇐ da → Beam⇒ (⇒-app-copy df eqF isc da comb)
    b-mNat      : ∀ {n} {Γ : Ctx n} {e P z s eu zu u0 sus uses}
                  {de : σ , Γ ⊢[ run ] e ⇐ nat ⊣ eu}
                  {wfP : σ , ext Γ affine nat ⊢ P wf}
                  {dz : σ , Γ ⊢[ run ] z ⇐ inst P ze ⊣ zu}
                  {ds : σ , ext Γ (predQty Γ e) nat ⊢[ run ] s ⇐ motSuc P ⊣ (u0 ∷ sus)}
                  {cb : checkBound run (predQty Γ e) u0 ≡ ok tt}
                  {comb : combine run eu (combineAlt run zu sus) ≡ ok uses} →
                  Beam⇐ de → Beam⇐ dz → Beam⇐ ds →
                  Beam⇒ (⇒-mNat de wfP dz ds cb comb)
    b-ann       : ∀ {n} {Γ : Ctx n} {e A u} {wfA : σ , Γ ⊢ A wf}
                  {de : σ , Γ ⊢[ run ] e ⇐ A ⊣ u} →
                  Beam⇐ de → Beam⇒ (⇒-ann wfA de)

  data Beam⇐ {σ : Sig} : ∀ {n} {Γ : Ctx n} {t A : Tm n} {u : UseVec n} →
             σ , Γ ⊢[ run ] t ⇐ A ⊣ u → Set where
    b-conv : ∀ {n} {Γ : Ctx n} {e A B u}
             {d : σ , Γ ⊢[ run ] e ⇒ B ⊣ u} {eq : σ ⊢[ spec ] B ≈ A} →
             Beam⇒ d → Beam⇐ (⇐-conv d eq)
    b-clam : ∀ {n} {Γ : Ctx n} {q A A′ t B T u0 us}
             {wfA : σ , Γ ⊢ A wf} {eqT : σ ⊢[ spec ] T ≈ pi q A′ B}
             {eqA : σ ⊢[ spec ] A ≈ A′} {cp : CopyOk σ q A′}
             {d : σ , ext Γ q A′ ⊢[ run ] t ⇐ B ⊣ (u0 ∷ us)}
             {cb : checkBound run q u0 ≡ ok tt} →
             Beam⇐ d → Beam⇐ (⇐-lam wfA eqT eqA cp d cb)

private
  gsu≢gvar : ∀ {n} {gt : GTm n} {x} → ok (gsu gt) ≡ ok (gvar x) → ⊥
  gsu≢gvar ()

  glam≢gvar : ∀ {n c ty} {gt : GTm (suc n)} {x} → ok (glam c ty gt) ≡ ok (gvar x) → ⊥
  glam≢gvar ()

  gapp≢gvar : ∀ {n} {gf ga : GTm n} {x} → ok (gapp gf ga) ≡ ok (gvar x) → ⊥
  gapp≢gvar ()

  gmatch≢gvar : ∀ {n} {ge gz : GTm n} {gs : GTm (suc n)} {x} → ok (gmatch ge gz gs) ≡ ok (gvar x) → ⊥
  gmatch≢gvar ()

mutual
  erase-gvar-live-⇒ : ∀ {σ n} {Γ : Ctx n} {e A : Tm n} {u : UseVec n} {x : Fin n}
                      {d : σ , Γ ⊢[ run ] e ⇒ A ⊣ u} →
                      Beam⇒ d → erase e ≡ ok (gvar x) → qtyOf Γ x ≡ erased → ⊥
  erase-gvar-live-⇒ (b-var {neq = neq}) refl = neq
  erase-gvar-live-⇒ b-ze ()
  erase-gvar-live-⇒ (b-su {t = t} _) eq with erase t
  ... | ok _   = ⊥-elim (gsu≢gvar eq)
  ... | fail _ = ⊥-elim (fail≢ok eq)
  erase-gvar-live-⇒ (b-lam {t = t} _) eq with erase t
  ... | ok _   = ⊥-elim (glam≢gvar eq)
  ... | fail _ = ⊥-elim (fail≢ok eq)
  erase-gvar-live-⇒ (b-app-aff {f = f} {a = a} _ _) eq with erase f | erase a
  ... | ok _   | ok _   = ⊥-elim (gapp≢gvar eq)
  ... | ok _   | fail _ = ⊥-elim (fail≢ok eq)
  ... | fail _ | _      = ⊥-elim (fail≢ok eq)
  erase-gvar-live-⇒ (b-app-reuse {f = f} {a = a} _ _) eq with erase f | erase a
  ... | ok _   | ok _   = ⊥-elim (gapp≢gvar eq)
  ... | ok _   | fail _ = ⊥-elim (fail≢ok eq)
  ... | fail _ | _      = ⊥-elim (fail≢ok eq)
  erase-gvar-live-⇒ (b-app-copy {f = f} {a = a} _ _) eq with erase f | erase a
  ... | ok _   | ok _   = ⊥-elim (gapp≢gvar eq)
  ... | ok _   | fail _ = ⊥-elim (fail≢ok eq)
  ... | fail _ | _      = ⊥-elim (fail≢ok eq)
  erase-gvar-live-⇒ (b-mNat {e = e} {z = z} {s = s} _ _ _) eq with erase e | erase z | erase s
  ... | ok _   | ok _   | ok _   = ⊥-elim (gmatch≢gvar eq)
  ... | ok _   | ok _   | fail _ = ⊥-elim (fail≢ok eq)
  ... | ok _   | fail _ | _      = ⊥-elim (fail≢ok eq)
  ... | fail _ | _      | _      = ⊥-elim (fail≢ok eq)
  erase-gvar-live-⇒ (b-ann bd) eq = erase-gvar-live-⇐ bd eq

  erase-gvar-live-⇐ : ∀ {σ n} {Γ : Ctx n} {e A : Tm n} {u : UseVec n} {x : Fin n}
                      {d : σ , Γ ⊢[ run ] e ⇐ A ⊣ u} →
                      Beam⇐ d → erase e ≡ ok (gvar x) → qtyOf Γ x ≡ erased → ⊥
  erase-gvar-live-⇐ (b-conv bd) eq = erase-gvar-live-⇒ bd eq
  erase-gvar-live-⇐ (b-clam {t = t} _) eq with erase t
  ... | ok _   = ⊥-elim (glam≢gvar eq)
  ... | fail _ = ⊥-elim (fail≢ok eq)

private
  predQty-nonVar : ∀ {n} (Γ : Ctx n) (e : Tm n) →
                   (∀ y → e ≡ var y → ⊥) →
                   predQty Γ e ≡ affine
  predQty-nonVar _ (var y)         ¬v = ⊥-elim (¬v y refl)
  predQty-nonVar _ typ             _  = refl
  predQty-nonVar _ (pi _ _ _)      _  = refl
  predQty-nonVar _ (lam _ _ _)     _  = refl
  predQty-nonVar _ (app _ _)       _  = refl
  predQty-nonVar _ nat             _  = refl
  predQty-nonVar _ ze              _  = refl
  predQty-nonVar _ (su _)          _  = refl
  predQty-nonVar _ unit            _  = refl
  predQty-nonVar _ one             _  = refl
  predQty-nonVar _ empty           _  = refl
  predQty-nonVar _ (dty _)         _  = refl
  predQty-nonVar _ (ctor _ _)      _  = refl
  predQty-nonVar _ (mData _ _ _ _) _  = refl
  predQty-nonVar _ (mNat _ _ _ _)  _  = refl
  predQty-nonVar _ (mEmp _ _)      _  = refl
  predQty-nonVar _ (mUnit _ _ _)   _  = refl
  predQty-nonVar _ (idt _ _ _)     _  = refl
  predQty-nonVar _ rfl             _  = refl
  predQty-nonVar _ (rwt _ _ _)     _  = refl
  predQty-nonVar _ (def _)         _  = refl
  predQty-nonVar _ (ann _ _)       _  = refl
  predQty-nonVar _ (prod _ _)      _  = refl
  predQty-nonVar _ (pair _ _)      _  = refl
  predQty-nonVar _ (letp _ _)      _  = refl
  predQty-nonVar _ (nu _)          _  = refl
  predQty-nonVar _ (unf _ _)       _  = refl
  predQty-nonVar _ (ucons _)       _  = refl
  predQty-nonVar _ i64             _  = refl
  predQty-nonVar _ f32ty           _  = refl
  predQty-nonVar _ (tensor _ _)    _  = refl
  predQty-nonVar _ (addi _ _)      _  = refl
  predQty-nonVar _ (muli _ _)      _  = refl
  predQty-nonVar _ (addt _ _)      _  = refl
  predQty-nonVar _ (toi64 _)       _  = refl
  predQty-nonVar _ (packi _ _)     _  = refl
  predQty-nonVar _ (word _ _)      _  = refl
  predQty-nonVar _ (f32 _ _)       _  = refl

  var-or-nonVar : ∀ {n} (e : Tm n) → (Σ (Fin n) (λ y → e ≡ var y)) ⊎ (∀ y → e ≡ var y → ⊥)
  var-or-nonVar (var y)         = inj₁ (y , refl)
  var-or-nonVar typ             = inj₂ (λ _ ())
  var-or-nonVar (pi _ _ _)      = inj₂ (λ _ ())
  var-or-nonVar (lam _ _ _)     = inj₂ (λ _ ())
  var-or-nonVar (app _ _)       = inj₂ (λ _ ())
  var-or-nonVar nat             = inj₂ (λ _ ())
  var-or-nonVar ze              = inj₂ (λ _ ())
  var-or-nonVar (su _)          = inj₂ (λ _ ())
  var-or-nonVar unit            = inj₂ (λ _ ())
  var-or-nonVar one             = inj₂ (λ _ ())
  var-or-nonVar empty           = inj₂ (λ _ ())
  var-or-nonVar (dty _)         = inj₂ (λ _ ())
  var-or-nonVar (ctor _ _)      = inj₂ (λ _ ())
  var-or-nonVar (mData _ _ _ _) = inj₂ (λ _ ())
  var-or-nonVar (mNat _ _ _ _)  = inj₂ (λ _ ())
  var-or-nonVar (mEmp _ _)      = inj₂ (λ _ ())
  var-or-nonVar (mUnit _ _ _)   = inj₂ (λ _ ())
  var-or-nonVar (idt _ _ _)     = inj₂ (λ _ ())
  var-or-nonVar rfl             = inj₂ (λ _ ())
  var-or-nonVar (rwt _ _ _)     = inj₂ (λ _ ())
  var-or-nonVar (def _)         = inj₂ (λ _ ())
  var-or-nonVar (ann _ _)       = inj₂ (λ _ ())
  var-or-nonVar (prod _ _)      = inj₂ (λ _ ())
  var-or-nonVar (pair _ _)      = inj₂ (λ _ ())
  var-or-nonVar (letp _ _)      = inj₂ (λ _ ())
  var-or-nonVar (nu _)          = inj₂ (λ _ ())
  var-or-nonVar (unf _ _)       = inj₂ (λ _ ())
  var-or-nonVar (ucons _)       = inj₂ (λ _ ())
  var-or-nonVar i64             = inj₂ (λ _ ())
  var-or-nonVar f32ty           = inj₂ (λ _ ())
  var-or-nonVar (tensor _ _)    = inj₂ (λ _ ())
  var-or-nonVar (addi _ _)      = inj₂ (λ _ ())
  var-or-nonVar (muli _ _)      = inj₂ (λ _ ())
  var-or-nonVar (addt _ _)      = inj₂ (λ _ ())
  var-or-nonVar (toi64 _)       = inj₂ (λ _ ())
  var-or-nonVar (packi _ _)     = inj₂ (λ _ ())
  var-or-nonVar (word _ _)      = inj₂ (λ _ ())
  var-or-nonVar (f32 _ _)       = inj₂ (λ _ ())

  predPair-bridge : ∀ {σ n} {Γ : Ctx n} {Δ : GCtx n} {e : Tm n} {eu}
                    {de : σ , Γ ⊢[ run ] e ⇐ nat ⊣ eu} (ge : GTm n) →
                    Beam⇐ de →
                    GCtxSub (eraseCtx Γ) Δ →
                    erase e ≡ ok ge →
                    PairSub (gp (compGrade (predQty Γ e)) type0) (predPair Δ ge)
  predPair-bridge {Γ = Γ} {Δ = Δ} {e = e} (gvar x) bde gcs eqGe =
    let neq = erase-gvar-live-⇐ bde eqGe
        psΔ = subst (λ p → PairSub p (Vec.lookup Δ x))
                    (lookup-eraseCtx Γ x)
                    (lookup-gctxSub x gcs)
    in pairSub-trans (step e eqGe neq) psΔ
    where
    aff≤live : ∀ (q : Qty) → (q ≡ erased → ⊥) → PairSub (gp aff type0) (gp (compGrade q) type0)
    aff≤live erased neq = ⊥-elim (neq refl)
    aff≤live affine _   = psRefl
    aff≤live reuse  _   = psAffToω

    sameLive : ∀ (q : Qty) → (q ≡ erased → ⊥) →
               PairSub (gp (compGrade (if eqQty q reuse then reuse else affine)) type0)
                       (gp (compGrade q) type0)
    sameLive erased neq = ⊥-elim (neq refl)
    sameLive affine _   = psRefl
    sameLive reuse  _   = psRefl

    step : ∀ (tm : Tm _) → erase tm ≡ ok (gvar x) → (qtyOf Γ x ≡ erased → ⊥) →
           PairSub (gp (compGrade (predQty Γ tm)) type0) (gp (compGrade (qtyOf Γ x)) type0)
    step tm eq neq with var-or-nonVar tm
    ... | inj₁ (y , eqY) rewrite eqY with gvar-inj (ok-inj eq)
    ...   | refl = sameLive (qtyOf Γ x) neq
    step tm _ neq | inj₂ ¬v rewrite predQty-nonVar Γ tm ¬v = aff≤live (qtyOf Γ x) neq
  predPair-bridge {Γ = Γ} {e = e} (gtyp _)       _ _ eq =
    subst (λ q → PairSub (gp (compGrade q) type0) (gp aff gω))
          (sym (predQty-nonVar Γ e (λ _ eqY → noGtyp (trans (sym (cong erase eqY)) eq))))
          psAffTyω
    where
    noGtyp : ∀ {m} {x y : Fin m} → ok (gvar x) ≡ ok (gtyp y) → ⊥
    noGtyp ()
  predPair-bridge {Γ = Γ} {e = e} (glam _ _ _)   _ _ eq =
    subst (λ q → PairSub (gp (compGrade q) type0) (gp aff gω))
          (sym (predQty-nonVar Γ e (λ _ eqY → glam≢gvar (trans (sym eq) (cong erase eqY)))))
          psAffTyω
  predPair-bridge {Γ = Γ} {e = e} (gpi _ _ _)    _ _ eq =
    subst (λ q → PairSub (gp (compGrade q) type0) (gp aff gω))
          (sym (predQty-nonVar Γ e (λ _ eqY → noGpi (trans (sym (cong erase eqY)) eq))))
          psAffTyω
    where
    noGpi : ∀ {m c t} {b : GTm (suc m)} {x : Fin m} → ok (gvar x) ≡ ok (gpi c t b) → ⊥
    noGpi ()
  predPair-bridge {Γ = Γ} {e = e} (gapp _ _)     _ _ eq =
    subst (λ q → PairSub (gp (compGrade q) type0) (gp aff gω))
          (sym (predQty-nonVar Γ e (λ _ eqY → gapp≢gvar (trans (sym eq) (cong erase eqY)))))
          psAffTyω
  predPair-bridge {Γ = Γ} {e = e} gze            _ _ eq =
    subst (λ q → PairSub (gp (compGrade q) type0) (gp aff gω))
          (sym (predQty-nonVar Γ e (λ _ eqY → noGze (trans (sym (cong erase eqY)) eq))))
          psAffTyω
    where
    noGze : ∀ {m} {x : Fin m} → ok (gvar x) ≡ ok gze → ⊥
    noGze ()
  predPair-bridge {Γ = Γ} {e = e} (gsu _)        _ _ eq =
    subst (λ q → PairSub (gp (compGrade q) type0) (gp aff gω))
          (sym (predQty-nonVar Γ e (λ _ eqY → gsu≢gvar (trans (sym eq) (cong erase eqY)))))
          psAffTyω
  predPair-bridge {Γ = Γ} {e = e} (gmatch _ _ _) _ _ eq =
    subst (λ q → PairSub (gp (compGrade q) type0) (gp aff gω))
          (sym (predQty-nonVar Γ e (λ _ eqY → gmatch≢gvar (trans (sym eq) (cong erase eqY)))))
          psAffTyω

------------------------------------------------------------------------
-- The `decide ∘ erase` theorem for `Muro.Beam` + `Muro.Grade`.
------------------------------------------------------------------------

private
  splitUsesRel : ∀ {n u} {us : UseVec n} {gu : Uses (suc n)} →
                 UsesRel (u ∷ us) gu →
                 Σ Spent (λ s0 → Σ (Uses n) (λ gus →
                   gu ≡ (s0 ∷ gus) × SpentRel u s0 × UsesRel us gus))
  splitUsesRel (ur∷ sr0 urs) = _ , _ , refl , sr0 , urs

  nilUses : ∀ (gu : Uses 0) → gu ≡ []
  nilUses [] = refl

mutual
  beam-erase-widen-⇒ : ∀ {σ n} {Γ : Ctx n} {Δ : GCtx n} {t A : Tm n} {u : UseVec n}
                       {d : σ , Γ ⊢[ run ] t ⇒ A ⊣ u} →
                       Beam⇒ d →
                       GCtxSub (eraseCtx Γ) Δ →
                       Σ (GTm n) (λ gt →
                         erase t ≡ ok gt ×
                         Σ (Uses n) (λ gu →
                           decide run Δ gt ≡ ok gu ×
                           UsesRel u gu))
  beam-erase-widen-⇒ (b-var {Γ = Γ} {x = x} {neq = neq}) _ =
    gvar x , refl , oneS x (charge run) , refl , usesRel-oneHot x (qtyOf Γ x) neq

  beam-erase-widen-⇒ b-ze _ =
    gze , refl , zeros , refl , usesRel-zeros

  beam-erase-widen-⇒ (b-su {t = t} bd) gcs =
    let gt , eqE , gu , eqD , ur = beam-erase-widen-⇐ bd gcs
    in gsu gt , cong (λ r → gsu <$> r) eqE , gu , eqD , ur
    where
    open Muro.Base using (_<$>_)

  beam-erase-widen-⇒ {Δ = Δ} (b-lam {Γ = Γ} {q = q} {A = A} {t = t} {cb = cb} bd) gcs =
    let gcs′ = subst (λ G → GCtxSub G (gp (compGrade q) type0 ∷ Δ))
                     (sym (eraseCtx-ext Γ q A))
                     (gcs∷ psRefl gcs)
        gt , eqE , gu , eqD , ur = beam-erase-widen-⇒ bd gcs′
        s0 , gus , eqGu , sr0 , urs = splitUsesRel ur
        eqH = hold-from-bound q cb sr0
    in glam (compGrade q) type0 gt
     , cong (λ r → glam (compGrade q) type0 Muro.Base.<$> r) eqE
     , gus
     , stepLam gt s0 gus (trans eqD (cong ok eqGu)) eqH
     , urs
    where
    stepLam : ∀ gt s0 gus →
              decide run (gp (compGrade q) type0 ∷ Δ) gt ≡ ok (s0 ∷ gus) →
              hold run (compGrade q) type0 s0 ≡ ok tt →
              decide run Δ (glam (compGrade q) type0 gt) ≡ ok gus
    stepLam _ _ _ eqD eqH rewrite eqD | eqH = refl

  beam-erase-widen-⇒ {Δ = Δ} (b-app-aff {f = f} {a = a} {comb = comb} bdf bda) gcs =
    let gf , eqEf , gfu , eqDf , urf = beam-erase-widen-⇒ bdf gcs
        ga , eqEa , gau , eqDa , ura = beam-erase-widen-⇐ bda gcs
    in gapp gf ga
     , stepErase f a gf ga eqEf eqEa
     , addU gfu gau
     , stepDec gf ga gfu gau eqDf eqDa
     , usesRel-add comb urf ura
    where
    stepErase : ∀ (f′ a′ : Tm _) gf ga → erase f′ ≡ ok gf → erase a′ ≡ ok ga → erase (app f′ a′) ≡ ok (gapp gf ga)
    stepErase _ _ _ _ eq₁ eq₂ rewrite eq₁ | eq₂ = refl

    stepDec : ∀ gf ga gfu gau → decide run Δ gf ≡ ok gfu → decide run Δ ga ≡ ok gau → decide run Δ (gapp gf ga) ≡ ok (addU gfu gau)
    stepDec _ _ _ _ eq₁ eq₂ rewrite eq₁ | eq₂ = refl

  beam-erase-widen-⇒ {Δ = Δ} (b-app-reuse {f = f} {a = a} {comb = comb} bdf bda) gcs =
    let gf , eqEf , gfu , eqDf , urf = beam-erase-widen-⇒ bdf gcs
        ga , eqEa , gau , eqDa , ura = beam-erase-widen-⇐ bda gcs
    in gapp gf ga
     , stepErase f a gf ga eqEf eqEa
     , addU gfu gau
     , stepDec gf ga gfu gau eqDf eqDa
     , usesRel-add comb urf ura
    where
    stepErase : ∀ (f′ a′ : Tm _) gf ga → erase f′ ≡ ok gf → erase a′ ≡ ok ga → erase (app f′ a′) ≡ ok (gapp gf ga)
    stepErase _ _ _ _ eq₁ eq₂ rewrite eq₁ | eq₂ = refl

    stepDec : ∀ gf ga gfu gau → decide run Δ gf ≡ ok gfu → decide run Δ ga ≡ ok gau → decide run Δ (gapp gf ga) ≡ ok (addU gfu gau)
    stepDec _ _ _ _ eq₁ eq₂ rewrite eq₁ | eq₂ = refl

  beam-erase-widen-⇒ {Δ = Δ} (b-app-copy {f = f} {a = a} {comb = comb} bdf bda) gcs =
    let gf , eqEf , gfu , eqDf , urf = beam-erase-widen-⇒ bdf gcs
        ga , eqEa , gau , eqDa , ura = beam-erase-widen-⇐ bda gcs
    in gapp gf ga
     , stepErase f a gf ga eqEf eqEa
     , addU gfu gau
     , stepDec gf ga gfu gau eqDf eqDa
     , usesRel-add comb urf (usesRel-scaleω ura)
    where
    stepErase : ∀ (f′ a′ : Tm _) gf ga → erase f′ ≡ ok gf → erase a′ ≡ ok ga → erase (app f′ a′) ≡ ok (gapp gf ga)
    stepErase _ _ _ _ eq₁ eq₂ rewrite eq₁ | eq₂ = refl

    stepDec : ∀ gf ga gfu gau → decide run Δ gf ≡ ok gfu → decide run Δ ga ≡ ok gau → decide run Δ (gapp gf ga) ≡ ok (addU gfu gau)
    stepDec _ _ _ _ eq₁ eq₂ rewrite eq₁ | eq₂ = refl

  beam-erase-widen-⇒ {Δ = Δ} (b-mNat {Γ = Γ} {e = e} {P = P} {z = z} {s = s} {cb = cb} {comb = comb} bde bdz bds) gcs =
    let ge , eqEe , geu , eqDe , ure = beam-erase-widen-⇐ bde gcs
        gz , eqEz , gzu , eqDz , urz = beam-erase-widen-⇐ bdz gcs
        psPred = predPair-bridge ge bde gcs eqEe
        gcsS = subst (λ G → GCtxSub G (predPair Δ ge ∷ Δ))
                     (sym (eraseCtx-ext Γ (predQty Γ e) nat))
                     (gcs∷ psPred gcs)
        gs , eqEs , gsuAll , eqDs , urAll = beam-erase-widen-⇐ bds gcsS
        s0 , gsus , eqGu , sr0 , urs = splitUsesRel urAll
        eqH₀ = hold-from-bound (predQty Γ e) cb sr0
        eqH  = hold-pairSub psPred sr0 eqH₀
    in gmatch ge gz gs
     , stepErase e P z s ge gz gs eqEe eqEz eqEs
     , addU geu (maxU gzu gsus)
     , stepDec ge gz gs geu gzu s0 gsus eqDe eqDz (trans eqDs (cong ok eqGu)) eqH
     , usesRel-add comb ure (usesRel-max urz urs)
    where
    stepErase : ∀ (e′ : Tm _) (P′ : Tm _) (z′ : Tm _) (s′ : Tm _) ge gz gs →
                erase e′ ≡ ok ge → erase z′ ≡ ok gz → erase s′ ≡ ok gs →
                erase (mNat e′ P′ z′ s′) ≡ ok (gmatch ge gz gs)
    stepErase _ _ _ _ _ _ _ eq₁ eq₂ eq₃ rewrite eq₁ | eq₂ | eq₃ = refl

    stepDec : ∀ ge gz gs geu gzu s0 gsus →
              decide run Δ ge ≡ ok geu →
              decide run Δ gz ≡ ok gzu →
              decide run (predPair Δ ge ∷ Δ) gs ≡ ok (s0 ∷ gsus) →
              hold run (pcomp (predPair Δ ge)) (ptype (predPair Δ ge)) s0 ≡ ok tt →
              decide run Δ (gmatch ge gz gs) ≡ ok (addU geu (maxU gzu gsus))
    stepDec _ _ _ _ _ _ _ eq₁ eq₂ eq₃ eqH rewrite eq₁ | eq₂ | eq₃ | eqH = refl

  beam-erase-widen-⇒ (b-ann bd) gcs = beam-erase-widen-⇐ bd gcs

  beam-erase-widen-⇐ : ∀ {σ n} {Γ : Ctx n} {Δ : GCtx n} {t A : Tm n} {u : UseVec n}
                       {d : σ , Γ ⊢[ run ] t ⇐ A ⊣ u} →
                       Beam⇐ d →
                       GCtxSub (eraseCtx Γ) Δ →
                       Σ (GTm n) (λ gt →
                         erase t ≡ ok gt ×
                         Σ (Uses n) (λ gu →
                           decide run Δ gt ≡ ok gu ×
                           UsesRel u gu))
  beam-erase-widen-⇐ (b-conv bd) gcs = beam-erase-widen-⇒ bd gcs
  beam-erase-widen-⇐ {Δ = Δ} (b-clam {Γ = Γ} {q = q} {A′ = A′} {cb = cb} bd) gcs =
    let gcs′ = subst (λ G → GCtxSub G (gp (compGrade q) type0 ∷ Δ))
                     (sym (eraseCtx-ext Γ q A′))
                     (gcs∷ psRefl gcs)
        gt , eqE , gu , eqD , ur = beam-erase-widen-⇐ bd gcs′
        s0 , gus , eqGu , sr0 , urs = splitUsesRel ur
        eqH = hold-from-bound q cb sr0
    in glam (compGrade q) type0 gt
     , cong (λ r → glam (compGrade q) type0 Muro.Base.<$> r) eqE
     , gus
     , stepLam gt s0 gus (trans eqD (cong ok eqGu)) eqH
     , urs
    where
    stepLam : ∀ gt s0 gus →
              decide run (gp (compGrade q) type0 ∷ Δ) gt ≡ ok (s0 ∷ gus) →
              hold run (compGrade q) type0 s0 ≡ ok tt →
              decide run Δ (glam (compGrade q) type0 gt) ≡ ok gus
    stepLam _ _ _ eqD eqH rewrite eqD | eqH = refl

beam-decide-erase-⇒ : ∀ {σ n} {Γ : Ctx n} {t A : Tm n} {u : UseVec n}
                      {d : σ , Γ ⊢[ run ] t ⇒ A ⊣ u} →
                      Beam⇒ d →
                      Σ (GTm n) (λ gt →
                        erase t ≡ ok gt ×
                        Σ (Uses n) (λ gu →
                          decide run (eraseCtx Γ) gt ≡ ok gu ×
                          UsesRel u gu))
beam-decide-erase-⇒ {Γ = Γ} bd = beam-erase-widen-⇒ bd (gctxSub-refl (eraseCtx Γ))

beam-decide-erase-⇐ : ∀ {σ n} {Γ : Ctx n} {t A : Tm n} {u : UseVec n}
                      {d : σ , Γ ⊢[ run ] t ⇐ A ⊣ u} →
                      Beam⇐ d →
                      Σ (GTm n) (λ gt →
                        erase t ≡ ok gt ×
                        Σ (Uses n) (λ gu →
                          decide run (eraseCtx Γ) gt ≡ ok gu ×
                          UsesRel u gu))
beam-decide-erase-⇐ {Γ = Γ} bd = beam-erase-widen-⇐ bd (gctxSub-refl (eraseCtx Γ))

beam-decide-erase-closed : ∀ {σ} {t A : Tm 0} {u : UseVec 0}
                           {d : σ , [] ⊢[ run ] t ⇒ A ⊣ u} →
                           Beam⇒ d →
                           Σ (GTm 0) (λ gt → erase t ≡ ok gt × decide run [] gt ≡ ok [])
beam-decide-erase-closed bd =
  let gt , eqE , gu , eqD , _ = beam-decide-erase-⇒ bd
  in gt , eqE , trans eqD (cong ok (nilUses gu))

------------------------------------------------------------------------
-- Wall Non-Interference on `Muro.Beam.erase` and `.mbi` images:
-- any two terms with the same computational `run` skeleton (differing
-- arbitrarily in `spec` domains, `mNat` motives, and `ann` wrappers)
-- erase to the identical `Result (GTm n)` and `.mbi` text.
------------------------------------------------------------------------

data SameRunSkeleton : ∀ {n} → Tm n → Tm n → Set where
  srs-var  : ∀ {n} {x : Fin n} → SameRunSkeleton (var x) (var x)
  srs-ze   : ∀ {n} → SameRunSkeleton (ze {n}) (ze {n})
  srs-su   : ∀ {n} {t₁ t₂ : Tm n} →
             SameRunSkeleton t₁ t₂ → SameRunSkeleton (su t₁) (su t₂)
  srs-lam  : ∀ {n q} {A₁ A₂ : Tm n} {t₁ t₂ : Tm (suc n)} →
             SameRunSkeleton t₁ t₂ →
             SameRunSkeleton (lam q A₁ t₁) (lam q A₂ t₂)
  srs-app  : ∀ {n} {f₁ f₂ a₁ a₂ : Tm n} →
             SameRunSkeleton f₁ f₂ → SameRunSkeleton a₁ a₂ →
             SameRunSkeleton (app f₁ a₁) (app f₂ a₂)
  srs-mNat : ∀ {n} {e₁ e₂ : Tm n} {P₁ P₂ : Tm (suc n)} {z₁ z₂ : Tm n} {s₁ s₂ : Tm (suc n)} →
             SameRunSkeleton e₁ e₂ → SameRunSkeleton z₁ z₂ → SameRunSkeleton s₁ s₂ →
             SameRunSkeleton (mNat e₁ P₁ z₁ s₁) (mNat e₂ P₂ z₂ s₂)
  srs-annL : ∀ {n} {e₁ A₁ e₂ : Tm n} →
             SameRunSkeleton e₁ e₂ → SameRunSkeleton (ann e₁ A₁) e₂
  srs-annR : ∀ {n} {e₁ e₂ A₂ : Tm n} →
             SameRunSkeleton e₁ e₂ → SameRunSkeleton e₁ (ann e₂ A₂)

beam-wall-noninterference : ∀ {n} {t₁ t₂ : Tm n} →
                            SameRunSkeleton t₁ t₂ →
                            erase t₁ ≡ erase t₂
beam-wall-noninterference srs-var             = refl
beam-wall-noninterference srs-ze              = refl
beam-wall-noninterference (srs-su s)          = cong (λ r → gsu Muro.Base.<$> r) (beam-wall-noninterference s)
beam-wall-noninterference (srs-lam {q = q} s) = cong (λ r → glam (compGrade q) type0 Muro.Base.<$> r) (beam-wall-noninterference s)
beam-wall-noninterference (srs-app sf sa)     = cong₂ (λ rf ra → (gapp Muro.Base.<$> rf) Muro.Base.⊛ ra) (beam-wall-noninterference sf) (beam-wall-noninterference sa)
beam-wall-noninterference (srs-mNat se sz ss)
  rewrite beam-wall-noninterference se
        | beam-wall-noninterference sz
        | beam-wall-noninterference ss = refl
beam-wall-noninterference (srs-annL s)        = beam-wall-noninterference s
beam-wall-noninterference (srs-annR s)        = beam-wall-noninterference s

beam-wall-showPure : ∀ {t₁ t₂ : Tm 0} {gt₁ gt₂ : GTm 0} →
                     SameRunSkeleton t₁ t₂ →
                     erase t₁ ≡ ok gt₁ →
                     erase t₂ ≡ ok gt₂ →
                     showPure gt₁ ≡ showPure gt₂
beam-wall-showPure srs eq₁ eq₂ =
  cong showPure (ok-inj (trans (sym eq₁) (trans (beam-wall-noninterference srs) eq₂)))

------------------------------------------------------------------------
-- 2-Layer Permission & Ghost-Step Erasure Tower on `Muro.Own`:
--   `CheckedOwnSys` ←(authEraseSpan)─ `UncheckedOwnSys`
--                   ←(ghostStripSpan)─ `GhostErasedSys`
------------------------------------------------------------------------

erase-noGhost : ∀ (acts : List ORun.Act) → ORun.NoGhost (ORun.erase acts)
erase-noGhost []                      = ORun.ng-[]
erase-noGhost (ORun.rd _ _ ∷ xs)      = ORun.ng-rd (erase-noGhost xs)
erase-noGhost (ORun.wr _ _ _ ∷ xs)    = ORun.ng-wr (erase-noGhost xs)
erase-noGhost (ORun.alc _ _ ∷ xs)     = ORun.ng-alc (erase-noGhost xs)
erase-noGhost (ORun.fre _ ∷ xs)       = ORun.ng-fre (erase-noGhost xs)
erase-noGhost (ORun.spl _ _ _ ∷ xs)   = erase-noGhost xs
erase-noGhost (ORun.jn _ _ _ ∷ xs)    = erase-noGhost xs
erase-noGhost (ORun.drp _ ∷ xs)       = erase-noGhost xs

exec0-erase : ∀ (acts : List ORun.Act) (h : OHeap.Heap) →
              ORun.exec0 (ORun.erase acts) h ≡ ORun.exec0 acts h
exec0-erase [] _ = refl
exec0-erase (ORun.rd a i ∷ xs) h with OHeap.readCell a i h
... | nothing = refl
... | just v  = cong (ORun.cons0 (ORun.saw v)) (exec0-erase xs h)
exec0-erase (ORun.wr a i v ∷ xs) h with OHeap.writeCell a i v h
... | nothing = refl
... | just h₁ = cong (ORun.cons0 (ORun.wrote a i v)) (exec0-erase xs h₁)
exec0-erase (ORun.alc a buf ∷ xs) h with a ≟ length h
... | no  _ = refl
... | yes _ =
  cong (ORun.cons0 (ORun.allocated a)) (exec0-erase xs (proj₁ (OHeap.allocBuf buf h)))
exec0-erase (ORun.fre a ∷ xs) h with OHeap.freeCell a h
... | nothing = refl
... | just h₁ = cong (ORun.cons0 (ORun.freed a)) (exec0-erase xs h₁)
exec0-erase (ORun.spl _ _ _ ∷ xs) h = exec0-erase xs h
exec0-erase (ORun.jn _ _ _ ∷ xs)  h = exec0-erase xs h
exec0-erase (ORun.drp _ ∷ xs)     h = exec0-erase xs h

auth-ghost-erasure : ∀ {w held p acts held′ p′} →
                     ORun.Auth w held p acts held′ p′ →
                     ∀ h → ORun.Agree0 (ORun.exec w acts held p h) (ORun.exec0 (ORun.erase acts) h)
auth-ghost-erasure {w} {held} {p} {acts} auth h =
  subst (ORun.Agree0 (ORun.exec w acts held p h))
        (sym (exec0-erase acts h))
        (ORun.erase-agrees auth h)

-- Projecting `Out` onto `Out0` (dropping permission maps; valid on `Auth` runs).
projOut0 : ORun.Out → Maybe ORun.Out0
projOut0 (ORun.stop ORun.refused _) = nothing
projOut0 (ORun.stop ORun.missing h) = just (ORun.stop0 h)
projOut0 (ORun.done _ _ h os)       = just (ORun.done0 h os)

agree0⇒proj : ∀ {out out0} → ORun.Agree0 out out0 → projOut0 out ≡ just out0
agree0⇒proj ORun.agree-miss = refl
agree0⇒proj ORun.agree-done = refl

-- Systems for the three layers of the `Own` erasure tower.
CheckedState : Set
CheckedState = (ℕ × List ORun.Act × OPerm.Perm × OPerm.Perm × OHeap.Heap) ⊎ ORun.Out0

data CheckedStep : CheckedState → CheckedState → Set where
  chkRun : ∀ {w acts held p h out0} →
           projOut0 (ORun.exec w acts held p h) ≡ just out0 →
           CheckedStep (inj₁ (w , acts , held , p , h)) (inj₂ out0)

CheckedOwnSys : Sys
CheckedOwnSys = mkSys CheckedState CheckedStep

UncheckedState : Set
UncheckedState = (List ORun.Act × OHeap.Heap) ⊎ ORun.Out0

data UncheckedStep : UncheckedState → UncheckedState → Set where
  unchkRun : ∀ {acts h} →
             UncheckedStep (inj₁ (acts , h)) (inj₂ (ORun.exec0 acts h))

UncheckedOwnSys : Sys
UncheckedOwnSys = mkSys UncheckedState UncheckedStep

GhostFreeProg : Set
GhostFreeProg = Σ (List ORun.Act) ORun.NoGhost

GhostErasedState : Set
GhostErasedState = (GhostFreeProg × OHeap.Heap) ⊎ ORun.Out0

data GhostErasedStep : GhostErasedState → GhostErasedState → Set where
  ghostFreeRun : ∀ {acts ng h} →
                 GhostErasedStep (inj₁ ((acts , ng) , h)) (inj₂ (ORun.exec0 acts h))

GhostErasedSys : Sys
GhostErasedSys = mkSys GhostErasedState GhostErasedStep

-- Layer 1: Share erasure (`UncheckedOwnSys ⇀ CheckedOwnSys`) over `Auth` programs.
data AuthObs : Set where
  aoStart : ∀ {w held p acts held′ p′} →
            ORun.Auth w held p acts held′ p′ →
            OHeap.Heap →
            AuthObs
  aoDone  : ORun.Out0 → AuthObs

data AuthObsStep : AuthObs → AuthObs → Set where
  aoExec : ∀ {w held p acts held′ p′}
           (auth : ORun.Auth w held p acts held′ p′) (h : OHeap.Heap) →
           AuthObsStep (aoStart auth h) (aoDone (ORun.exec0 acts h))

authEraseSpan : Span UncheckedOwnSys CheckedOwnSys
authEraseSpan = mkSpan
  (mkSys AuthObs AuthObsStep)
  (mkMor (λ { (aoStart {acts = acts} _ h) → inj₁ (acts , h) ; (aoDone out0) → inj₂ out0 })
         (λ { (aoExec _ _) → oneStep unchkRun }))
  (mkMor (λ { (aoStart {w} {held} {p} {acts} _ h) → inj₁ (w , acts , held , p , h)
            ; (aoDone out0) → inj₂ out0 })
         (λ { (aoExec auth h) → oneStep (chkRun (agree0⇒proj (ORun.erase-agrees auth h))) }))

authErase-forwardSim : ForwardSim authEraseSpan
authErase-forwardSim {o₁ = aoStart auth h} unchkRun =
  aoDone _ , oneStep (aoExec auth h) , refl

authErase-complete : Complete authEraseSpan
authErase-complete {o₁ = aoStart {w} {held} {p} {acts} auth h} (chkRun {out0 = out0} eqP) =
  let eqA = agree0⇒proj (ORun.erase-agrees auth h)
      eq0 = justInj (trans (sym eqA) eqP)
  in aoDone (ORun.exec0 acts h) , oneStep (aoExec auth h) , cong inj₂ eq0
  where
  justInj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  justInj refl = refl

-- Layer 2: Physical ghost-step deletion (`GhostErasedSys ⇀ UncheckedOwnSys`).
data GhostObs : Set where
  goStart : List ORun.Act → OHeap.Heap → GhostObs
  goDone  : ORun.Out0 → GhostObs

data GhostObsStep : GhostObs → GhostObs → Set where
  goExec : ∀ acts h → GhostObsStep (goStart acts h) (goDone (ORun.exec0 acts h))

ghostStripSpan : Span GhostErasedSys UncheckedOwnSys
ghostStripSpan = mkSpan
  (mkSys GhostObs GhostObsStep)
  (mkMor (λ { (goStart acts h) → inj₁ ((ORun.erase acts , erase-noGhost acts) , h)
            ; (goDone out0) → inj₂ out0 })
         (λ { (goExec acts h) →
                subst (λ r → Muro.Tower.Path GhostErasedSys
                               (inj₁ ((ORun.erase acts , erase-noGhost acts) , h))
                               (inj₂ r))
                      (exec0-erase acts h)
                      (oneStep ghostFreeRun) }))
  (mkMor (λ { (goStart acts h) → inj₁ (acts , h) ; (goDone out0) → inj₂ out0 })
         (λ { (goExec _ _) → oneStep unchkRun }))

ghostStrip-forwardSim : ForwardSim ghostStripSpan
ghostStrip-forwardSim {o₁ = goStart acts h} ghostFreeRun =
  goDone (ORun.exec0 acts h)
  , oneStep (goExec acts h)
  , cong inj₂ (sym (exec0-erase acts h))

ghostStrip-complete : Complete ghostStripSpan
ghostStrip-complete {o₁ = goStart acts h} unchkRun =
  goDone (ORun.exec0 acts h) , oneStep (goExec acts h) , refl

-- Composed 2-layer `Own` erasure tower (`CheckedOwnSys ← UncheckedOwnSys ← GhostErasedSys`):
ownWallTower : Span GhostErasedSys CheckedOwnSys
ownWallTower = ghostStripSpan ∘ₛ authEraseSpan

ownWall-forwardSim : ForwardSim ownWallTower
ownWall-forwardSim = forwardSim-comp ghostStrip-forwardSim authErase-forwardSim

ownWall-complete : Complete ownWallTower
ownWall-complete = complete-comp ghostStrip-complete authErase-complete
