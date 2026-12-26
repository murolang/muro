------------------------------------------------------------------------
-- `decide ∘ erase` and `decide ∘ eraseIn` on the `Muro.Beam` `run`
-- fragment (including `⇒-app-era`), spec-field irrelevance of `erase`,
-- and single-step `Muro.Own` permission/ghost-command erasure packaged
-- as a `Muro.Tower` span.
--
-- 1. `decide ∘ erase` and `decide ∘ eraseIn` for `Muro.Beam`
--    (`beam-decide-erase-*`, `beam-decide-eraseIn-*`):
--    For every `⊢[ run ]` derivation in the live `Muro.Beam` fragment
--    (`Beam⇒` / `Beam⇐`: `var`, `ze`, `su`, inferred and checked `lam`,
--    live `app` across `⇒-app-aff`, `⇒-app-reuse`, and `⇒-app-copy`,
--    `mNat` with arbitrary `spec`-wf motives, `ann`, and `⇐-conv`),
--    context-free `Muro.Beam.erase` succeeds and `Muro.Grade.decide run`
--    accepts the erased `GTm` under `eraseCtx Γ`. Positive closed
--    derivations (`ex-affine-id`, `ex-drop`, `ex-app`, `ex-match`,
--    `ex-reuse-match-ann`, `ex-app-reuse`, `ex-app-copy-clam`) cover
--    all 11 constructors of `Beam⇒` / `Beam⇐` on kernel terms.
--    For erased applications (`⇒-app-era`), context-free `erase` does
--    not preserve `decide` in general (`ex-erased-app-refused`,
--    `ex-erased-type-app-erase-fails`, `ex-erased-app-not-universal`),
--    whereas context- and signature-aware `Muro.Beam.eraseIn`
--    (`eraseTyped`, `eraseClosed`, replacing unread `⇒-app-era`
--    arguments with `gze` after `whnfTy`) produces the exact
--    derivation-pinned `GTm` (`eraseOf⇒` / `eraseOf⇐`, placing `gze`
--    at `be-app-era` and keeping `gapp gf ga` at live applications),
--    satisfies `decide ∘ eraseIn` across all 12 constructors of
--    `BeamEra⇒` / `BeamEra⇐` (`beam-decide-eraseIn-⇒`,
--    `beam-decide-eraseIn-⇐`, `beam-decide-eraseIn-closed`,
--    `ex-erased-app-in`, `ex-erased-type-app-in`, `ex-poly-erased-in`,
--    `ex-alias-erased-in`, `eraseIn-erased-arg-irrelevant`), and agrees
--    with context-free `erase` and `showPure` on the live fragment
--    (`eraseIn-agrees-erase-⇒`, `eraseIn-agrees-erase-⇐`,
--    `eraseIn-agrees-erase-closed`). Top-level `run` / `run internal`
--    calls (`gref` in Format 2 `.mbi`), numerals, `%1`, and `(c, t)`
--    grade pairs are Elixir extensions in `lib/muro/emit/mbi.ex` and
--    sit outside this Agda proof.
--
-- 2. Spec-field irrelevance of `Muro.Beam.erase` and `showPure`
--    (`erase-spec-irrelevant`, `showPure-spec-irrelevant`):
--    Invariance of `erase` under edits to `lam` domains, `mNat`
--    motives, and `ann` wrappers. Holds by construction because `erase`
--    drops those fields; says nothing about runtime evaluation or
--    typing.
--
-- 3. Physical ghost-command deletion on `Muro.Own` (`erase-noGhost`,
--    `exec0-erase`, `auth-ghost-erasure`) packaged as a 2-layer
--    single-step `Muro.Tower` span (`ownWallTower = ghostStripSpan ∘ₛ
--    authEraseSpan`, `ownWall-forwardSim`, `ownWall-complete`). All
--    three `Own` systems take one big-step transition (`start → Out0`),
--    `exec0-erase` holds directly because `step0` treats `spl`/`jn`/`drp`
--    as heap no-ops, and `ownWallTower` restates `ORun.erase-agrees`
--    and `auth-ghost-erasure` in Tower vocabulary without adding
--    stepwise simulation content.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Muro.Tower.Wall where

open import Data.Bool.Base using (true; false; if_then_else_) renaming (T to BoolT)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Nat.Properties using (_≟_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Vec.Base as Vec using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using (yes; no)

open import Muro.Base
  using ( run; evid; spec; Qty; affine; reuse; erased; eqQty
        ; Use; U0; U1; Uω; ok; fail; _<$>_; _⊛_ )
open import Muro.Syntax
  using ( Tm; var; typ; pi; lam; app; nat; ze; su; mNat; def; ann; ivl )
open import Muro.Subst using (inst; motSuc)
open import Muro.Env
  using ( Sig; mkSig; Def; mkDef; Bind; bind; Ctx; wkBind; ext; qtyOf; typOf; predQty
        ; lookupDef; allowedDef
        ; UseVec; u0s; scaleUse; scaleω; oneHot
        ; addUse; addUses; maxUse; maxUses
        ; combine; combineAlt; checkBound; appUses )
open import Muro.Convert
  using ( _⊢[_]_⟶_; δ; β; app-f; ιz; ιs; mNat-e; ann-e; ⟶→≈
        ; _⊢[_]_≈_; ≈-refl; ≈-sym; ≈-trans; ≈-ren; ≈-pi; ≈-pi-inj; ≈-inst₂ )
open import Muro.Data using (IsData; d-nat; IsCopy; c-data; c-pi; CopyOk)
open import Muro.Judgement
  using ( _,_⊢[_]_⇒_⊣_; _,_⊢[_]_⇐_⊣_; _,_⊢_wf
        ; type-Type; type-el
        ; ⇒-var-run; ⇒-var-spec; ⇒-nat; ⇒-pi; ⇒-ze; ⇒-su; ⇒-lam
        ; ⇒-app-aff; ⇒-app-era; ⇒-app-reuse; ⇒-app-copy
        ; ⇒-mNat; ⇒-def; ⇒-ann; ⇐-conv; ⇐-lam )
open import Muro.Grade
  using ( gω; aff
        ; Count; finᶜ; many; sat
        ; Pair; gp; pcomp; ptype; Spent; sp; Uses; GCtx
        ; GTm; gvar; glam; gapp; gze; gsu; gmatch
        ; zeros; oneS; charge; addᶜ; addU; maxᶜ; maxU
        ; hold; predPair; decide )
open import Muro.Beam
  using ( type0; compGrade; erase; showPure
        ; lv-lam; lv-other; lamView
        ; nc-ze; nc-su; nc-other; natCtor
        ; stv-def; stv-ann; stv-app; stv-mNat; stv-other; stepTyView
        ; PiView; pv-pi; pv-other; piView; viewPiOf
        ; stepTy; whnfTy; viewPiTy; eraseTyped; eraseIn; eraseClosed; appPiOk )
import Muro.Own.Perm as OPerm
import Muro.Own.Heap as OHeap
import Muro.Own.Run as ORun
open import Muro.Tower
  using ( Sys; mkSys; Path; oneStep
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
  psRefl   : ∀ {p} → PairSub p p
  psAffToω : PairSub (gp aff type0) (gp gω type0)
  psAffTyω : PairSub (gp aff type0) (gp aff gω)

pairSub-trans : ∀ {p₁ p₂ p₃} → PairSub p₁ p₂ → PairSub p₂ p₃ → PairSub p₁ p₃
pairSub-trans psRefl q      = q
pairSub-trans p      psRefl = p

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
-- Tight relational correspondence between kernel `UseVec` and grade
-- `Uses`: `U0 ↔ 0`, `U1 ↔ 1`, `Uω ↔ any count`.
------------------------------------------------------------------------

data CountRel : Use → Count → Set where
  cr0  : CountRel U0 (finᶜ 0)
  cr11 : CountRel U1 (finᶜ 1)
  crω  : ∀ {c} → CountRel Uω c

data SpentRel : Use → Spent → Set where
  sr : ∀ {u c} → CountRel u c → SpentRel u (sp c (finᶜ 0))

data UsesRel : ∀ {n} → UseVec n → Uses n → Set where
  ur[] : UsesRel [] []
  ur∷  : ∀ {n} {u : Use} {s : Spent} {us : UseVec n} {ss : Uses n} →
         SpentRel u s → UsesRel us ss → UsesRel (u ∷ us) (s ∷ ss)

usesRel-zeros : ∀ {n} → UsesRel (u0s {n}) (zeros {n})
usesRel-zeros {0} = ur[]
usesRel-zeros {ℕ.suc _} = ur∷ (sr cr0) usesRel-zeros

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
countRel-scale cr11 = crω
countRel-scale crω  = crω

usesRel-scaleω : ∀ {n} {us : UseVec n} {ss : Uses n} →
                 UsesRel us ss → UsesRel (scaleω us) ss
usesRel-scaleω ur[]            = ur[]
usesRel-scaleω (ur∷ (sr r) rs) = ur∷ (sr (countRel-scale r)) (usesRel-scaleω rs)

private
  ok-inj : ∀ {A : Set} {x y : A} → ok x ≡ ok y → x ≡ y
  ok-inj refl = refl

  fail≢ok : ∀ {A : Set} {msg} {v : A} → fail msg ≡ ok v → ⊥
  fail≢ok ()

  addᶜ-zeroˡ : ∀ (c : Count) → addᶜ (finᶜ 0) c ≡ c
  addᶜ-zeroˡ (finᶜ _) = refl
  addᶜ-zeroˡ many     = refl

countRel-add : ∀ {u₁ u₂ u c₁ c₂} →
               addUse u₁ u₂ ≡ ok u →
               CountRel u₁ c₁ → CountRel u₂ c₂ →
               CountRel u (addᶜ c₁ c₂)
countRel-add {c₂ = c₂} eq cr0 r₂ rewrite sym (ok-inj eq) | addᶜ-zeroˡ c₂ = r₂
countRel-add eq cr11 cr0  rewrite sym (ok-inj eq) = cr11
countRel-add () cr11 cr11
countRel-add eq cr11 crω  rewrite sym (ok-inj eq) = crω
countRel-add eq crω  cr0  rewrite sym (ok-inj eq) = crω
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
countRel-max cr0  cr11 = cr11
countRel-max cr0  crω  = crω
countRel-max cr11 cr0  = cr11
countRel-max cr11 cr11 = cr11
countRel-max cr11 crω  = crω
countRel-max crω  cr0  = crω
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
hold-from-bound erased () (sr cr11)
hold-from-bound erased () (sr crω)
hold-from-bound affine _  (sr cr0)            = refl
hold-from-bound affine _  (sr cr11)           = refl
hold-from-bound affine () (sr crω)
hold-from-bound reuse  _  (sr cr0)            = refl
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
hold-pairSub psAffToω  (sr cr11)          _  = refl
hold-pairSub psAffToω  (sr (crω {finᶜ _})) _ = refl
hold-pairSub psAffToω  (sr (crω {many}))   _ = refl
hold-pairSub psAffTyω  (sr {c = c} _) eq with sat aff c
... | true  = refl
... | false = ⊥-elim (fail≢ok eq)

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
                  {ni : B ≡ ivl → ⊥}
                  {cb : checkBound run q u0 ≡ ok tt} →
                  Beam⇒ d → Beam⇒ (⇒-lam wfA cp d ni cb)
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
             {ni : B ≡ ivl → ⊥}
             {d : σ , ext Γ q A′ ⊢[ run ] t ⇐ B ⊣ (u0 ∷ us)}
             {cb : checkBound run q u0 ≡ ok tt} →
             Beam⇐ d → Beam⇐ (⇐-lam wfA eqT eqA cp ni d cb)

------------------------------------------------------------------------
-- Predecessor-grade bridge (`predQty` vs. `predPair`), proved directly
-- by induction on the `Beam⇒`/`Beam⇐` derivation (10 cases, no split
-- over non-Beam `Tm` or unreachable `gtyp`/`gpi` constructors).
------------------------------------------------------------------------

private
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

  mutual
    predPair-aff-⇒ : ∀ {σ n} {Γ : Ctx n} {Δ : GCtx n} {e A : Tm n} {eu}
                     {de : σ , Γ ⊢[ run ] e ⇒ A ⊣ eu} (ge : GTm n) →
                     Beam⇒ de →
                     GCtxSub (eraseCtx Γ) Δ →
                     erase e ≡ ok ge →
                     PairSub (gp aff type0) (predPair Δ ge)
    predPair-aff-⇒ {Γ = Γ} {Δ = Δ} (gvar x) (b-var {neq = neq}) gcs refl =
      let psΔ = subst (λ p → PairSub p (Vec.lookup Δ x))
                      (lookup-eraseCtx Γ x)
                      (lookup-gctxSub x gcs)
      in pairSub-trans (aff≤live (qtyOf Γ x) neq) psΔ
    predPair-aff-⇒ _ b-ze _ refl = psAffTyω
    predPair-aff-⇒ _ (b-su {t = t} _) _ eq with erase t
    ... | ok _   rewrite sym (ok-inj eq) = psAffTyω
    ... | fail _ = ⊥-elim (fail≢ok eq)
    predPair-aff-⇒ _ (b-lam {t = t} _) _ eq with erase t
    ... | ok _   rewrite sym (ok-inj eq) = psAffTyω
    ... | fail _ = ⊥-elim (fail≢ok eq)
    predPair-aff-⇒ _ (b-app-aff {f = f} {a = a} _ _) _ eq with erase f | erase a
    ... | ok _   | ok _   rewrite sym (ok-inj eq) = psAffTyω
    ... | ok _   | fail _ = ⊥-elim (fail≢ok eq)
    ... | fail _ | _      = ⊥-elim (fail≢ok eq)
    predPair-aff-⇒ _ (b-app-reuse {f = f} {a = a} _ _) _ eq with erase f | erase a
    ... | ok _   | ok _   rewrite sym (ok-inj eq) = psAffTyω
    ... | ok _   | fail _ = ⊥-elim (fail≢ok eq)
    ... | fail _ | _      = ⊥-elim (fail≢ok eq)
    predPair-aff-⇒ _ (b-app-copy {f = f} {a = a} _ _) _ eq with erase f | erase a
    ... | ok _   | ok _   rewrite sym (ok-inj eq) = psAffTyω
    ... | ok _   | fail _ = ⊥-elim (fail≢ok eq)
    ... | fail _ | _      = ⊥-elim (fail≢ok eq)
    predPair-aff-⇒ _ (b-mNat {e = e} {z = z} {s = s} _ _ _) _ eq with erase e | erase z | erase s
    ... | ok _   | ok _   | ok _   rewrite sym (ok-inj eq) = psAffTyω
    ... | ok _   | ok _   | fail _ = ⊥-elim (fail≢ok eq)
    ... | ok _   | fail _ | _      = ⊥-elim (fail≢ok eq)
    ... | fail _ | _      | _      = ⊥-elim (fail≢ok eq)
    predPair-aff-⇒ ge (b-ann bd) gcs eq = predPair-aff-⇐ ge bd gcs eq

    predPair-aff-⇐ : ∀ {σ n} {Γ : Ctx n} {Δ : GCtx n} {e A : Tm n} {eu}
                     {de : σ , Γ ⊢[ run ] e ⇐ A ⊣ eu} (ge : GTm n) →
                     Beam⇐ de →
                     GCtxSub (eraseCtx Γ) Δ →
                     erase e ≡ ok ge →
                     PairSub (gp aff type0) (predPair Δ ge)
    predPair-aff-⇐ ge (b-conv bd) gcs eq = predPair-aff-⇒ ge bd gcs eq
    predPair-aff-⇐ _ (b-clam {t = t} _) _ eq with erase t
    ... | ok _   rewrite sym (ok-inj eq) = psAffTyω
    ... | fail _ = ⊥-elim (fail≢ok eq)

  predPair-bridge-⇒ : ∀ {σ n} {Γ : Ctx n} {Δ : GCtx n} {e A : Tm n} {eu}
                      {de : σ , Γ ⊢[ run ] e ⇒ A ⊣ eu} (ge : GTm n) →
                      Beam⇒ de →
                      GCtxSub (eraseCtx Γ) Δ →
                      erase e ≡ ok ge →
                      PairSub (gp (compGrade (predQty Γ e)) type0) (predPair Δ ge)
  predPair-bridge-⇒ {Γ = Γ} {Δ = Δ} (gvar x) (b-var {neq = neq}) gcs refl =
    let psΔ = subst (λ p → PairSub p (Vec.lookup Δ x))
                    (lookup-eraseCtx Γ x)
                    (lookup-gctxSub x gcs)
    in pairSub-trans (sameLive (qtyOf Γ x) neq) psΔ
  predPair-bridge-⇒ ge bd@b-ze              gcs eq = predPair-aff-⇒ ge bd gcs eq
  predPair-bridge-⇒ ge bd@(b-su _)          gcs eq = predPair-aff-⇒ ge bd gcs eq
  predPair-bridge-⇒ ge bd@(b-lam _)         gcs eq = predPair-aff-⇒ ge bd gcs eq
  predPair-bridge-⇒ ge bd@(b-app-aff _ _)   gcs eq = predPair-aff-⇒ ge bd gcs eq
  predPair-bridge-⇒ ge bd@(b-app-reuse _ _) gcs eq = predPair-aff-⇒ ge bd gcs eq
  predPair-bridge-⇒ ge bd@(b-app-copy _ _)  gcs eq = predPair-aff-⇒ ge bd gcs eq
  predPair-bridge-⇒ ge bd@(b-mNat _ _ _)    gcs eq = predPair-aff-⇒ ge bd gcs eq
  predPair-bridge-⇒ ge (b-ann bd)           gcs eq = predPair-aff-⇐ ge bd gcs eq

  predPair-bridge : ∀ {σ n} {Γ : Ctx n} {Δ : GCtx n} {e : Tm n} {eu}
                    {de : σ , Γ ⊢[ run ] e ⇐ nat ⊣ eu} (ge : GTm n) →
                    Beam⇐ de →
                    GCtxSub (eraseCtx Γ) Δ →
                    erase e ≡ ok ge →
                    PairSub (gp (compGrade (predQty Γ e)) type0) (predPair Δ ge)
  predPair-bridge ge (b-conv bd)   gcs eq = predPair-bridge-⇒ ge bd gcs eq
  predPair-bridge ge bd@(b-clam _) gcs eq = predPair-aff-⇐ ge bd gcs eq

------------------------------------------------------------------------
-- The `decide ∘ erase` theorem for `Muro.Beam` + `Muro.Grade`.
------------------------------------------------------------------------

private
  splitUsesRel : ∀ {n u} {us : UseVec n} {gu : Uses (ℕ.suc n)} →
                 UsesRel (u ∷ us) gu →
                 Σ Spent (λ s0 → Σ (Uses n) (λ gus →
                   gu ≡ (s0 ∷ gus) × SpentRel u s0 × UsesRel us gus))
  splitUsesRel (ur∷ sr0 urs) = _ , _ , refl , sr0 , urs

  nilUses : ∀ (gu : Uses 0) → gu ≡ []
  nilUses [] = refl

  stepLam : ∀ {n} (Δ : GCtx n) (q : Qty) gt s0 gus →
            decide run (gp (compGrade q) type0 ∷ Δ) gt ≡ ok (s0 ∷ gus) →
            hold run (compGrade q) type0 s0 ≡ ok tt →
            decide run Δ (glam (compGrade q) type0 gt) ≡ ok gus
  stepLam _ _ _ _ _ eqD eqH rewrite eqD | eqH = refl

  stepAppErase : ∀ {n} (f a : Tm n) gf ga →
                 erase f ≡ ok gf → erase a ≡ ok ga →
                 erase (app f a) ≡ ok (gapp gf ga)
  stepAppErase _ _ _ _ eq₁ eq₂ rewrite eq₁ | eq₂ = refl

  stepAppDec : ∀ {n} (Δ : GCtx n) gf ga gfu gau →
               decide run Δ gf ≡ ok gfu → decide run Δ ga ≡ ok gau →
               decide run Δ (gapp gf ga) ≡ ok (addU gfu gau)
  stepAppDec _ _ _ _ _ eq₁ eq₂ rewrite eq₁ | eq₂ = refl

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

  beam-erase-widen-⇒ (b-su bd) gcs =
    let gt , eqE , gu , eqD , ur = beam-erase-widen-⇐ bd gcs
    in gsu gt , cong (λ r → gsu <$> r) eqE , gu , eqD , ur

  beam-erase-widen-⇒ {Δ = Δ} (b-lam {Γ = Γ} {q = q} {A = A} {cb = cb} bd) gcs =
    let gcs′ = subst (λ G → GCtxSub G (gp (compGrade q) type0 ∷ Δ))
                     (sym (eraseCtx-ext Γ q A))
                     (gcs∷ psRefl gcs)
        gt , eqE , gu , eqD , ur = beam-erase-widen-⇒ bd gcs′
        s0 , gus , eqGu , sr0 , urs = splitUsesRel ur
        eqH = hold-from-bound q cb sr0
    in glam (compGrade q) type0 gt
     , cong (λ r → glam (compGrade q) type0 <$> r) eqE
     , gus
     , stepLam Δ q gt s0 gus (trans eqD (cong ok eqGu)) eqH
     , urs

  beam-erase-widen-⇒ {Δ = Δ} (b-app-aff {f = f} {a = a} {comb = comb} bdf bda) gcs =
    let gf , eqEf , gfu , eqDf , urf = beam-erase-widen-⇒ bdf gcs
        ga , eqEa , gau , eqDa , ura = beam-erase-widen-⇐ bda gcs
    in gapp gf ga
     , stepAppErase f a gf ga eqEf eqEa
     , addU gfu gau
     , stepAppDec Δ gf ga gfu gau eqDf eqDa
     , usesRel-add comb urf ura

  beam-erase-widen-⇒ {Δ = Δ} (b-app-reuse {f = f} {a = a} {comb = comb} bdf bda) gcs =
    let gf , eqEf , gfu , eqDf , urf = beam-erase-widen-⇒ bdf gcs
        ga , eqEa , gau , eqDa , ura = beam-erase-widen-⇐ bda gcs
    in gapp gf ga
     , stepAppErase f a gf ga eqEf eqEa
     , addU gfu gau
     , stepAppDec Δ gf ga gfu gau eqDf eqDa
     , usesRel-add comb urf ura

  beam-erase-widen-⇒ {Δ = Δ} (b-app-copy {f = f} {a = a} {comb = comb} bdf bda) gcs =
    let gf , eqEf , gfu , eqDf , urf = beam-erase-widen-⇒ bdf gcs
        ga , eqEa , gau , eqDa , ura = beam-erase-widen-⇐ bda gcs
    in gapp gf ga
     , stepAppErase f a gf ga eqEf eqEa
     , addU gfu gau
     , stepAppDec Δ gf ga gfu gau eqDf eqDa
     , usesRel-add comb urf (usesRel-scaleω ura)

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
     , cong (λ r → glam (compGrade q) type0 <$> r) eqE
     , gus
     , stepLam Δ q gt s0 gus (trans eqD (cong ok eqGu)) eqH
     , urs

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
-- Type-directed `decide ∘ eraseIn` across the full `Muro.Beam` `run`
-- fragment (`BeamEra⇒` / `BeamEra⇐`, including `⇒-app-era`).
------------------------------------------------------------------------

private
  allowedDef-spec : ∀ m → allowedDef m spec ≡ true
  allowedDef-spec run  = refl
  allowedDef-spec evid = refl
  allowedDef-spec spec = refl

  stepTy-⟶ : ∀ σ {n} (t : Tm n) {t′} → stepTy σ t ≡ just t′ → σ ⊢[ spec ] t ⟶ t′
  stepTy-⟶ σ t eq with stepTyView t
  ... | stv-def i with lookupDef σ i in eqD
  ...   | ok d rewrite sym (just-injective eq) = δ eqD (allowedDef-spec (Def.dmode d))
  stepTy-⟶ _ _ refl | stv-ann _ _ = ann-e
  stepTy-⟶ σ _ eq   | stv-app f _ with lamView f
  ...   | lv-lam _ _ _ rewrite sym (just-injective eq) = β
  ...   | lv-other f₀ with stepTy σ f₀ in eqF
  ...     | just _ rewrite sym (just-injective eq) = app-f (stepTy-⟶ σ f₀ eqF)
  stepTy-⟶ σ _ eq   | stv-mNat e _ _ _ with natCtor e
  ...   | nc-ze   rewrite sym (just-injective eq) = ιz
  ...   | nc-su _ rewrite sym (just-injective eq) = ιs
  ...   | nc-other e₀ with stepTy σ e₀ in eqE
  ...     | just _ rewrite sym (just-injective eq) = mNat-e (stepTy-⟶ σ e₀ eqE)
  stepTy-⟶ _ _ ()   | stv-other _

  viewPiOf-eq : ∀ {n} (u : Tm n) (v : PiView u) {q A B} →
                viewPiOf u v ≡ just (q , A , B) →
                u ≡ pi q A B
  viewPiOf-eq _ (pv-pi _ _ _) refl = refl
  viewPiOf-eq _ (pv-other _)  ()

  addUse-zeroʳ : ∀ u → addUse u U0 ≡ ok u
  addUse-zeroʳ U0 = refl
  addUse-zeroʳ U1 = refl
  addUse-zeroʳ Uω = refl

  addUses-zeroʳ : ∀ {n} (us : UseVec n) → addUses us u0s ≡ ok us
  addUses-zeroʳ []       = refl
  addUses-zeroʳ (u ∷ us) rewrite addUse-zeroʳ u | addUses-zeroʳ us = refl

whnfTy-≈ : ∀ (k : ℕ) σ {n} (t : Tm n) → σ ⊢[ spec ] t ≈ whnfTy k σ t
whnfTy-≈ zero    _ _ = ≈-refl
whnfTy-≈ (suc k) σ t with stepTy σ t in eqS
... | nothing = ≈-refl
... | just t′ = ≈-trans (⟶→≈ (stepTy-⟶ σ t eqS)) (whnfTy-≈ k σ t′)

-- Pointwise quantity equality and binder-type conversion between the
-- derivation context `Γ` and `eraseTyped`'s context `Γₑ` (needed at
-- `⇐-lam`, where `lam q A t` pushes `A` while `d` is typed under `A′`
-- with `σ ⊢[ spec ] A ≈ A′`).
data BindConv (σ : Sig) {m} : Bind m → Bind m → Set where
  bc : ∀ {q} {A₁ A₂ : Tm m} → σ ⊢[ spec ] A₂ ≈ A₁ → BindConv σ (bind q A₁) (bind q A₂)

data VecConv (σ : Sig) {m} : ∀ {n} → Vec (Bind m) n → Vec (Bind m) n → Set where
  vc[] : VecConv σ [] []
  vc∷  : ∀ {n} {b₁ b₂ : Bind m} {bs₁ bs₂ : Vec (Bind m) n} →
         BindConv σ b₁ b₂ → VecConv σ bs₁ bs₂ → VecConv σ (b₁ ∷ bs₁) (b₂ ∷ bs₂)

CtxConv : Sig → ∀ {n} → Ctx n → Ctx n → Set
CtxConv σ = VecConv σ

private
  vecConv-refl : ∀ {σ m n} (bs : Vec (Bind m) n) → VecConv σ bs bs
  vecConv-refl []              = vc[]
  vecConv-refl (bind _ _ ∷ bs) = vc∷ (bc ≈-refl) (vecConv-refl bs)

  ctxConv-refl : ∀ {σ n} (Γ : Ctx n) → CtxConv σ Γ Γ
  ctxConv-refl = vecConv-refl

  vecConv-wk : ∀ {σ m n} {bs₁ bs₂ : Vec (Bind m) n} →
               VecConv σ bs₁ bs₂ →
               VecConv σ (Vec.map wkBind bs₁) (Vec.map wkBind bs₂)
  vecConv-wk vc[]            = vc[]
  vecConv-wk (vc∷ (bc eq) v) = vc∷ (bc (≈-ren fsuc eq)) (vecConv-wk v)

  ctxConv-ext : ∀ {σ n} {Γ₁ Γ₂ : Ctx n} (q : Qty) {A₁ A₂ : Tm n} →
                σ ⊢[ spec ] A₂ ≈ A₁ →
                CtxConv σ Γ₁ Γ₂ →
                CtxConv σ (ext Γ₁ q A₁) (ext Γ₂ q A₂)
  ctxConv-ext _ eqA cc = vc∷ (bc (≈-ren fsuc eqA)) (vecConv-wk cc)

  vecConv-lookup : ∀ {σ m n} {bs₁ bs₂ : Vec (Bind m) n} (x : Fin n) →
                   VecConv σ bs₁ bs₂ →
                   (Bind.bqty (Vec.lookup bs₂ x) ≡ Bind.bqty (Vec.lookup bs₁ x)) ×
                   (σ ⊢[ spec ] Bind.btyp (Vec.lookup bs₂ x) ≈ Bind.btyp (Vec.lookup bs₁ x))
  vecConv-lookup fzero    (vc∷ (bc eq) _) = refl , eq
  vecConv-lookup (fsuc x) (vc∷ _ vcs)     = vecConv-lookup x vcs

  ctxConv-lookup : ∀ {σ n} {Γ₁ Γ₂ : Ctx n} (x : Fin n) →
                   CtxConv σ Γ₁ Γ₂ →
                   (qtyOf Γ₂ x ≡ qtyOf Γ₁ x) × (σ ⊢[ spec ] typOf Γ₂ x ≈ typOf Γ₁ x)
  ctxConv-lookup = vecConv-lookup

mutual
  data BeamEra⇒ (k : ℕ) {σ : Sig} :
                ∀ {n} {Γ : Ctx n} (Γₑ : Ctx n) {t A : Tm n} {u : UseVec n} →
                σ , Γ ⊢[ run ] t ⇒ A ⊣ u → Set where
    be-var       : ∀ {n} {Γ Γₑ : Ctx n} {x} {neq : qtyOf Γ x ≡ erased → ⊥} →
                   BeamEra⇒ k Γₑ (⇒-var-run {σ = σ} {Γ = Γ} {x = x} neq)
    be-ze        : ∀ {n} {Γ Γₑ : Ctx n} →
                   BeamEra⇒ k Γₑ (⇒-ze {σ = σ} {Γ = Γ} {m = run})
    be-su        : ∀ {n} {Γ Γₑ : Ctx n} {t u} {d : σ , Γ ⊢[ run ] t ⇐ nat ⊣ u} →
                   BeamEra⇐ k Γₑ d → BeamEra⇒ k Γₑ (⇒-su d)
    be-lam       : ∀ {n} {Γ Γₑ : Ctx n} {q A t B u0 us}
                   {wfA : σ , Γ ⊢ A wf} {cp : CopyOk σ q A}
                   {d : σ , ext Γ q A ⊢[ run ] t ⇒ B ⊣ (u0 ∷ us)}
                   {ni : B ≡ ivl → ⊥}
                   {cb : checkBound run q u0 ≡ ok tt} →
                   BeamEra⇒ k (ext Γₑ q A) d → BeamEra⇒ k Γₑ (⇒-lam wfA cp d ni cb)
    be-app-aff   : ∀ {n} {Γ Γₑ : Ctx n} {F A B f a fu au uses}
                   {df : σ , Γ ⊢[ run ] f ⇒ F ⊣ fu}
                   {eqF : σ ⊢[ spec ] F ≈ pi affine A B}
                   {da : σ , Γ ⊢[ run ] a ⇐ A ⊣ au}
                   {comb : appUses σ run f fu au ≡ ok uses}
                   {piOk : BoolT (appPiOk k σ Γₑ f)} →
                   BeamEra⇒ k Γₑ df → BeamEra⇐ k Γₑ da →
                   BeamEra⇒ k Γₑ (⇒-app-aff df eqF da comb)
    be-app-reuse : ∀ {n} {Γ Γₑ : Ctx n} {F A B f a fu au uses}
                   {df : σ , Γ ⊢[ run ] f ⇒ F ⊣ fu}
                   {eqF : σ ⊢[ spec ] F ≈ pi reuse A B}
                   {isd : IsData σ A}
                   {da : σ , Γ ⊢[ run ] a ⇐ A ⊣ au}
                   {comb : appUses σ run f fu au ≡ ok uses}
                   {piOk : BoolT (appPiOk k σ Γₑ f)} →
                   BeamEra⇒ k Γₑ df → BeamEra⇐ k Γₑ da →
                   BeamEra⇒ k Γₑ (⇒-app-reuse df eqF isd da comb)
    be-app-copy  : ∀ {n} {Γ Γₑ : Ctx n} {F A B f a fu au uses}
                   {df : σ , Γ ⊢[ run ] f ⇒ F ⊣ fu}
                   {eqF : σ ⊢[ spec ] F ≈ pi reuse A B}
                   {isc : IsCopy σ A}
                   {da : σ , Γ ⊢[ run ] a ⇐ A ⊣ au}
                   {comb : appUses σ run f fu (scaleω au) ≡ ok uses}
                   {piOk : BoolT (appPiOk k σ Γₑ f)} →
                   BeamEra⇒ k Γₑ df → BeamEra⇐ k Γₑ da →
                   BeamEra⇒ k Γₑ (⇒-app-copy df eqF isc da comb)
    be-app-era   : ∀ {n} {Γ Γₑ : Ctx n} {F A B f a fu au}
                   {df : σ , Γ ⊢[ run ] f ⇒ F ⊣ fu}
                   {eqF : σ ⊢[ spec ] F ≈ pi erased A B}
                   {da : σ , Γ ⊢[ spec ] a ⇐ A ⊣ au}
                   {piOk : BoolT (appPiOk k σ Γₑ f)} →
                   BeamEra⇒ k Γₑ df →
                   BeamEra⇒ k Γₑ (⇒-app-era df eqF da)
    be-mNat      : ∀ {n} {Γ Γₑ : Ctx n} {e P z s eu zu u0 sus uses}
                   {de : σ , Γ ⊢[ run ] e ⇐ nat ⊣ eu}
                   {wfP : σ , ext Γ affine nat ⊢ P wf}
                   {dz : σ , Γ ⊢[ run ] z ⇐ inst P ze ⊣ zu}
                   {ds : σ , ext Γ (predQty Γ e) nat ⊢[ run ] s ⇐ motSuc P ⊣ (u0 ∷ sus)}
                   {cb : checkBound run (predQty Γ e) u0 ≡ ok tt}
                   {comb : combine run eu (combineAlt run zu sus) ≡ ok uses} →
                   BeamEra⇐ k Γₑ de → BeamEra⇐ k Γₑ dz →
                   BeamEra⇐ k (ext Γₑ (predQty Γₑ e) nat) ds →
                   BeamEra⇒ k Γₑ (⇒-mNat de wfP dz ds cb comb)
    be-ann       : ∀ {n} {Γ Γₑ : Ctx n} {e A u} {wfA : σ , Γ ⊢ A wf}
                   {de : σ , Γ ⊢[ run ] e ⇐ A ⊣ u} →
                   BeamEra⇐ k Γₑ de → BeamEra⇒ k Γₑ (⇒-ann wfA de)

  data BeamEra⇐ (k : ℕ) {σ : Sig} :
                ∀ {n} {Γ : Ctx n} (Γₑ : Ctx n) {t A : Tm n} {u : UseVec n} →
                σ , Γ ⊢[ run ] t ⇐ A ⊣ u → Set where
    be-conv : ∀ {n} {Γ Γₑ : Ctx n} {e A B u}
              {d : σ , Γ ⊢[ run ] e ⇒ B ⊣ u} {eq : σ ⊢[ spec ] B ≈ A} →
              BeamEra⇒ k Γₑ d → BeamEra⇐ k Γₑ (⇐-conv d eq)
    be-clam : ∀ {n} {Γ Γₑ : Ctx n} {q A A′ t B T u0 us}
              {wfA : σ , Γ ⊢ A wf} {eqT : σ ⊢[ spec ] T ≈ pi q A′ B}
              {eqA : σ ⊢[ spec ] A ≈ A′} {cp : CopyOk σ q A′}
              {ni : B ≡ ivl → ⊥}
              {d : σ , ext Γ q A′ ⊢[ run ] t ⇐ B ⊣ (u0 ∷ us)}
              {cb : checkBound run q u0 ≡ ok tt} →
              BeamEra⇐ k (ext Γₑ q A) d → BeamEra⇐ k Γₑ (⇐-lam wfA eqT eqA cp ni d cb)

-- Structural target `GTm` of a `BeamEra⇒` / `BeamEra⇐` derivation:
-- live applications keep `gapp (eraseOf⇒ bdf) (eraseOf⇐ bda)` while
-- erased applications (`be-app-era`) emit `gapp (eraseOf⇒ bdf) gze`.
mutual
  eraseOf⇒ : ∀ {k σ n} {Γ Γₑ : Ctx n} {t A : Tm n} {u}
             {d : σ , Γ ⊢[ run ] t ⇒ A ⊣ u} →
             BeamEra⇒ k Γₑ d → GTm n
  eraseOf⇒ (be-var {x = x})       = gvar x
  eraseOf⇒ be-ze                  = gze
  eraseOf⇒ (be-su bd)             = gsu (eraseOf⇐ bd)
  eraseOf⇒ (be-lam {q = q} bd)    = glam (compGrade q) type0 (eraseOf⇒ bd)
  eraseOf⇒ (be-app-aff bdf bda)   = gapp (eraseOf⇒ bdf) (eraseOf⇐ bda)
  eraseOf⇒ (be-app-reuse bdf bda) = gapp (eraseOf⇒ bdf) (eraseOf⇐ bda)
  eraseOf⇒ (be-app-copy bdf bda)  = gapp (eraseOf⇒ bdf) (eraseOf⇐ bda)
  eraseOf⇒ (be-app-era bdf)       = gapp (eraseOf⇒ bdf) gze
  eraseOf⇒ (be-mNat bde bdz bds)  = gmatch (eraseOf⇐ bde) (eraseOf⇐ bdz) (eraseOf⇐ bds)
  eraseOf⇒ (be-ann bd)            = eraseOf⇐ bd

  eraseOf⇐ : ∀ {k σ n} {Γ Γₑ : Ctx n} {t A : Tm n} {u}
             {d : σ , Γ ⊢[ run ] t ⇐ A ⊣ u} →
             BeamEra⇐ k Γₑ d → GTm n
  eraseOf⇐ (be-conv bd)           = eraseOf⇒ bd
  eraseOf⇐ (be-clam {q = q} bd)   = glam (compGrade q) type0 (eraseOf⇐ bd)

-- Live sub-fragment predicate (`be-app-era` excluded), on which
-- `eraseIn` agrees identically with context-free `erase`.
mutual
  IsLive⇒ : ∀ {k σ n} {Γ Γₑ : Ctx n} {t A : Tm n} {u}
            {d : σ , Γ ⊢[ run ] t ⇒ A ⊣ u} →
            BeamEra⇒ k Γₑ d → Set
  IsLive⇒ be-var                  = ⊤
  IsLive⇒ be-ze                   = ⊤
  IsLive⇒ (be-su bd)              = IsLive⇐ bd
  IsLive⇒ (be-lam bd)             = IsLive⇒ bd
  IsLive⇒ (be-app-aff bdf bda)    = IsLive⇒ bdf × IsLive⇐ bda
  IsLive⇒ (be-app-reuse bdf bda)  = IsLive⇒ bdf × IsLive⇐ bda
  IsLive⇒ (be-app-copy bdf bda)   = IsLive⇒ bdf × IsLive⇐ bda
  IsLive⇒ (be-app-era _)          = ⊥
  IsLive⇒ (be-mNat bde bdz bds)   = IsLive⇐ bde × IsLive⇐ bdz × IsLive⇐ bds
  IsLive⇒ (be-ann bd)             = IsLive⇐ bd

  IsLive⇐ : ∀ {k σ n} {Γ Γₑ : Ctx n} {t A : Tm n} {u}
            {d : σ , Γ ⊢[ run ] t ⇐ A ⊣ u} →
            BeamEra⇐ k Γₑ d → Set
  IsLive⇐ (be-conv bd) = IsLive⇒ bd
  IsLive⇐ (be-clam bd) = IsLive⇐ bd

private
  ctxConv-predQty-⇒ :
    ∀ {k σ n} {Γ Γₑ : Ctx n} {e A : Tm n} {u} {d : σ , Γ ⊢[ run ] e ⇒ A ⊣ u} →
    BeamEra⇒ k Γₑ d → CtxConv σ Γ Γₑ → predQty Γₑ e ≡ predQty Γ e
  ctxConv-predQty-⇒ (be-var {x = x}) cc =
    cong (λ q → if eqQty q reuse then reuse else affine) (proj₁ (ctxConv-lookup x cc))
  ctxConv-predQty-⇒ be-ze              _ = refl
  ctxConv-predQty-⇒ (be-su _)          _ = refl
  ctxConv-predQty-⇒ (be-lam _)         _ = refl
  ctxConv-predQty-⇒ (be-app-aff _ _)   _ = refl
  ctxConv-predQty-⇒ (be-app-reuse _ _) _ = refl
  ctxConv-predQty-⇒ (be-app-copy _ _)  _ = refl
  ctxConv-predQty-⇒ (be-app-era _)     _ = refl
  ctxConv-predQty-⇒ (be-mNat _ _ _)    _ = refl
  ctxConv-predQty-⇒ (be-ann _)         _ = refl

  ctxConv-predQty-⇐ :
    ∀ {k σ n} {Γ Γₑ : Ctx n} {e A : Tm n} {u} {d : σ , Γ ⊢[ run ] e ⇐ A ⊣ u} →
    BeamEra⇐ k Γₑ d → CtxConv σ Γ Γₑ → predQty Γₑ e ≡ predQty Γ e
  ctxConv-predQty-⇐ (be-conv bd) cc = ctxConv-predQty-⇒ bd cc
  ctxConv-predQty-⇐ (be-clam _)  _  = refl

  predPair-appTyped :
    ∀ k σ {n} (Γₑ : Ctx n) (Δ : GCtx n) (f a : Tm n) {ge te} →
    eraseTyped k σ Γₑ (app f a) ≡ ok (ge , te) →
    PairSub (gp aff type0) (predPair Δ ge)
  predPair-appTyped k σ Γₑ _ f a eq with eraseTyped k σ Γₑ f
  ... | fail _      = ⊥-elim (fail≢ok eq)
  ... | ok (_ , ft) with viewPiTy k σ ft
  ...   | just (erased , _ , _) rewrite sym (cong proj₁ (ok-inj eq)) = psAffTyω
  ...   | just (affine , _ , _) with eraseTyped k σ Γₑ a
  ...     | ok _   rewrite sym (cong proj₁ (ok-inj eq)) = psAffTyω
  ...     | fail _ = ⊥-elim (fail≢ok eq)
  predPair-appTyped k σ Γₑ _ f a eq | ok (_ , ft) | just (reuse , _ , _) with eraseTyped k σ Γₑ a
  ...     | ok _   rewrite sym (cong proj₁ (ok-inj eq)) = psAffTyω
  ...     | fail _ = ⊥-elim (fail≢ok eq)
  predPair-appTyped _ _ _ _ _ _ eq | ok (_ , _) | nothing = ⊥-elim (fail≢ok eq)

  mutual
    predPair-era-aff-⇒ :
      ∀ {k σ n} {Γ Γₑ : Ctx n} {Δ : GCtx n} {e A : Tm n} {eu}
      {de : σ , Γ ⊢[ run ] e ⇒ A ⊣ eu} (ge : GTm n) (te : Tm n) →
      BeamEra⇒ k Γₑ de →
      GCtxSub (eraseCtx Γ) Δ →
      eraseTyped k σ Γₑ e ≡ ok (ge , te) →
      PairSub (gp aff type0) (predPair Δ ge)
    predPair-era-aff-⇒ {Γ = Γ} {Δ = Δ} .(gvar _) _ (be-var {neq = neq}) gcs refl =
      let psΔ = subst (λ p → PairSub p (Vec.lookup Δ _))
                      (lookup-eraseCtx Γ _)
                      (lookup-gctxSub _ gcs)
      in pairSub-trans (aff≤live (qtyOf Γ _) neq) psΔ
    predPair-era-aff-⇒ _ _ be-ze _ refl = psAffTyω
    predPair-era-aff-⇒ {k} {σ} {Γₑ = Γₑ} _ _ (be-su {t = t} _) _ eq with eraseTyped k σ Γₑ t
    ... | ok _   rewrite sym (cong proj₁ (ok-inj eq)) = psAffTyω
    ... | fail _ = ⊥-elim (fail≢ok eq)
    predPair-era-aff-⇒ {k} {σ} {Γₑ = Γₑ} _ _ (be-lam {q = q} {A = A} {t = t} _) _ eq
      with eraseTyped k σ (ext Γₑ q A) t
    ... | ok _   rewrite sym (cong proj₁ (ok-inj eq)) = psAffTyω
    ... | fail _ = ⊥-elim (fail≢ok eq)
    predPair-era-aff-⇒ {k} {σ} {Γₑ = Γₑ} {Δ = Δ} _ _ (be-app-aff {f = f} {a = a} _ _) _ eq =
      predPair-appTyped k σ Γₑ Δ f a eq
    predPair-era-aff-⇒ {k} {σ} {Γₑ = Γₑ} {Δ = Δ} _ _ (be-app-reuse {f = f} {a = a} _ _) _ eq =
      predPair-appTyped k σ Γₑ Δ f a eq
    predPair-era-aff-⇒ {k} {σ} {Γₑ = Γₑ} {Δ = Δ} _ _ (be-app-copy {f = f} {a = a} _ _) _ eq =
      predPair-appTyped k σ Γₑ Δ f a eq
    predPair-era-aff-⇒ {k} {σ} {Γₑ = Γₑ} {Δ = Δ} _ _ (be-app-era {f = f} {a = a} _) _ eq =
      predPair-appTyped k σ Γₑ Δ f a eq
    predPair-era-aff-⇒ {k} {σ} {Γₑ = Γₑ} _ _ (be-mNat {e = e} {z = z} {s = s} _ _ _) _ eq
      with eraseTyped k σ Γₑ e | eraseTyped k σ Γₑ z | eraseTyped k σ (ext Γₑ (predQty Γₑ e) nat) s
    ... | ok _   | ok _   | ok _   rewrite sym (cong proj₁ (ok-inj eq)) = psAffTyω
    ... | ok _   | ok _   | fail _ = ⊥-elim (fail≢ok eq)
    ... | ok _   | fail _ | _      = ⊥-elim (fail≢ok eq)
    ... | fail _ | _      | _      = ⊥-elim (fail≢ok eq)
    predPair-era-aff-⇒ {k} {σ} {Γₑ = Γₑ} ge _ (be-ann {e = e} bd) gcs eq
      with eraseTyped k σ Γₑ e in eqE
    ... | ok (_ , te′) rewrite sym (cong proj₁ (ok-inj eq)) = predPair-era-aff-⇐ _ te′ bd gcs eqE
    ... | fail _ = ⊥-elim (fail≢ok eq)

    predPair-era-aff-⇐ :
      ∀ {k σ n} {Γ Γₑ : Ctx n} {Δ : GCtx n} {e A : Tm n} {eu}
      {de : σ , Γ ⊢[ run ] e ⇐ A ⊣ eu} (ge : GTm n) (te : Tm n) →
      BeamEra⇐ k Γₑ de →
      GCtxSub (eraseCtx Γ) Δ →
      eraseTyped k σ Γₑ e ≡ ok (ge , te) →
      PairSub (gp aff type0) (predPair Δ ge)
    predPair-era-aff-⇐ ge te (be-conv bd) gcs eq = predPair-era-aff-⇒ ge te bd gcs eq
    predPair-era-aff-⇐ {k} {σ} {Γₑ = Γₑ} _ _ (be-clam {q = q} {A = A} {t = t} _) _ eq
      with eraseTyped k σ (ext Γₑ q A) t
    ... | ok _   rewrite sym (cong proj₁ (ok-inj eq)) = psAffTyω
    ... | fail _ = ⊥-elim (fail≢ok eq)

  predPair-era-bridge-⇒ :
    ∀ {k σ n} {Γ Γₑ : Ctx n} {Δ : GCtx n} {e A : Tm n} {eu}
    {de : σ , Γ ⊢[ run ] e ⇒ A ⊣ eu} (ge : GTm n) (te : Tm n) →
    BeamEra⇒ k Γₑ de →
    GCtxSub (eraseCtx Γ) Δ →
    eraseTyped k σ Γₑ e ≡ ok (ge , te) →
    PairSub (gp (compGrade (predQty Γ e)) type0) (predPair Δ ge)
  predPair-era-bridge-⇒ {Γ = Γ} {Δ = Δ} .(gvar _) _ (be-var {neq = neq}) gcs refl =
    let psΔ = subst (λ p → PairSub p (Vec.lookup Δ _))
                    (lookup-eraseCtx Γ _)
                    (lookup-gctxSub _ gcs)
    in pairSub-trans (sameLive (qtyOf Γ _) neq) psΔ
  predPair-era-bridge-⇒ ge te bd@be-ze                gcs eq = predPair-era-aff-⇒ ge te bd gcs eq
  predPair-era-bridge-⇒ ge te bd@(be-su _)            gcs eq = predPair-era-aff-⇒ ge te bd gcs eq
  predPair-era-bridge-⇒ ge te bd@(be-lam _)           gcs eq = predPair-era-aff-⇒ ge te bd gcs eq
  predPair-era-bridge-⇒ ge te bd@(be-app-aff _ _)     gcs eq = predPair-era-aff-⇒ ge te bd gcs eq
  predPair-era-bridge-⇒ ge te bd@(be-app-reuse _ _)   gcs eq = predPair-era-aff-⇒ ge te bd gcs eq
  predPair-era-bridge-⇒ ge te bd@(be-app-copy _ _)    gcs eq = predPair-era-aff-⇒ ge te bd gcs eq
  predPair-era-bridge-⇒ ge te bd@(be-app-era _)       gcs eq = predPair-era-aff-⇒ ge te bd gcs eq
  predPair-era-bridge-⇒ ge te bd@(be-mNat _ _ _)      gcs eq = predPair-era-aff-⇒ ge te bd gcs eq
  predPair-era-bridge-⇒ ge te bd@(be-ann _)           gcs eq = predPair-era-aff-⇒ ge te bd gcs eq

  predPair-era-bridge :
    ∀ {k σ n} {Γ Γₑ : Ctx n} {Δ : GCtx n} {e : Tm n} {eu}
    {de : σ , Γ ⊢[ run ] e ⇐ nat ⊣ eu} (ge : GTm n) (te : Tm n) →
    BeamEra⇐ k Γₑ de →
    GCtxSub (eraseCtx Γ) Δ →
    eraseTyped k σ Γₑ e ≡ ok (ge , te) →
    PairSub (gp (compGrade (predQty Γ e)) type0) (predPair Δ ge)
  predPair-era-bridge ge te (be-conv bd)   gcs eq = predPair-era-bridge-⇒ ge te bd gcs eq
  predPair-era-bridge ge te bd@(be-clam _) gcs eq = predPair-era-aff-⇐ ge te bd gcs eq

  viewPi-from-ok : ∀ k σ {n} (Γₑ : Ctx n) (f : Tm n) {gf ft} →
                   eraseTyped k σ Γₑ f ≡ ok (gf , ft) →
                   BoolT (appPiOk k σ Γₑ f) →
                   Σ Qty (λ q′ → Σ (Tm n) (λ A′ → Σ (Tm (suc n)) (λ B′ →
                     viewPiTy k σ ft ≡ just (q′ , A′ , B′))))
  viewPi-from-ok k σ Γₑ f eqEf piOk with eraseTyped k σ Γₑ f
  ... | fail _       = ⊥-elim (fail≢ok eqEf)
  ... | ok (_ , ft′) with ok-inj eqEf
  ...   | refl with viewPiTy k σ ft′
  ...     | just (q′ , A′ , B′) = q′ , A′ , B′ , refl
  ...     | nothing             = ⊥-elim piOk

  resolveAppPi : ∀ k {σ n} (Γₑ : Ctx n) (f : Tm n) {F : Tm n} {q : Qty} {A : Tm n} {B : Tm (suc n)}
                 {gf : GTm n} {ft : Tm n} →
                 eraseTyped k σ Γₑ f ≡ ok (gf , ft) →
                 σ ⊢[ spec ] ft ≈ F →
                 σ ⊢[ spec ] F ≈ pi q A B →
                 BoolT (appPiOk k σ Γₑ f) →
                 Σ (Tm n) (λ A′ → Σ (Tm (suc n)) (λ B′ →
                   viewPiTy k σ ft ≡ just (q , A′ , B′) ×
                   (∀ a → σ ⊢[ spec ] inst B′ a ≈ inst B a)))
  resolveAppPi k {σ} Γₑ f {q = q} {B = B} {ft = ft} eqEf eqFt eqF piOk =
    let q′ , A′ , B′ , eqVP = viewPi-from-ok k σ Γₑ f eqEf piOk
        eqW = viewPiOf-eq (whnfTy k σ ft) (piView (whnfTy k σ ft)) eqVP
        ft≈pi′ = subst (λ X → σ ⊢[ spec ] ft ≈ X) eqW (whnfTy-≈ k σ ft)
        pi′≈pi = ≈-trans (≈-sym ft≈pi′) (≈-trans eqFt eqF)
        q′≡q , _ , B′≈B = ≈-pi-inj pi′≈pi
    in A′ , B′
     , subst (λ z → viewPiTy k σ ft ≡ just (z , A′ , B′)) q′≡q eqVP
     , (λ a → ≈-inst₂ {a = a} {a′ = a} B′≈B ≈-refl)

  stepLamTyped : ∀ k σ {n} (Γₑ : Ctx n) (q : Qty) (A : Tm n) (t : Tm (suc n)) gt B′ →
                 eraseTyped k σ (ext Γₑ q A) t ≡ ok (gt , B′) →
                 eraseTyped k σ Γₑ (lam q A t) ≡ ok (glam (compGrade q) type0 gt , pi q A B′)
  stepLamTyped _ _ _ _ _ _ _ _ eq rewrite eq = refl

  stepSuTyped : ∀ k σ {n} (Γₑ : Ctx n) (t : Tm n) gt tt′ →
                eraseTyped k σ Γₑ t ≡ ok (gt , tt′) →
                eraseTyped k σ Γₑ (su t) ≡ ok (gsu gt , nat)
  stepSuTyped _ _ _ _ _ _ eq rewrite eq = refl

  stepAnnTyped : ∀ k σ {n} (Γₑ : Ctx n) (e A : Tm n) ge te →
                 eraseTyped k σ Γₑ e ≡ ok (ge , te) →
                 eraseTyped k σ Γₑ (ann e A) ≡ ok (ge , A)
  stepAnnTyped _ _ _ _ _ _ _ eq rewrite eq = refl

  stepAppLiveTyped :
    ∀ k σ {n} (Γₑ : Ctx n) (f a : Tm n) gf ft ga ta q A′ B′ →
    (q ≡ erased → ⊥) →
    eraseTyped k σ Γₑ f ≡ ok (gf , ft) →
    viewPiTy k σ ft ≡ just (q , A′ , B′) →
    eraseTyped k σ Γₑ a ≡ ok (ga , ta) →
    eraseTyped k σ Γₑ (app f a) ≡ ok (gapp gf ga , inst B′ a)
  stepAppLiveTyped _ _ _ _ _ _ _ _ _ erased _ _ neq _ _ _ = ⊥-elim (neq refl)
  stepAppLiveTyped _ _ _ _ _ _ _ _ _ affine _ _ _ eqEf eqVP eqEa rewrite eqEf | eqVP | eqEa = refl
  stepAppLiveTyped _ _ _ _ _ _ _ _ _ reuse  _ _ _ eqEf eqVP eqEa rewrite eqEf | eqVP | eqEa = refl

  stepAppEraTyped :
    ∀ k σ {n} (Γₑ : Ctx n) (f a : Tm n) gf ft A′ B′ →
    eraseTyped k σ Γₑ f ≡ ok (gf , ft) →
    viewPiTy k σ ft ≡ just (erased , A′ , B′) →
    eraseTyped k σ Γₑ (app f a) ≡ ok (gapp gf gze , inst B′ a)
  stepAppEraTyped _ _ _ _ _ _ _ _ _ eqEf eqVP rewrite eqEf | eqVP = refl

mutual
  beam-eraseIn-widen-⇒ :
    ∀ {k σ n} {Γ Γₑ : Ctx n} {Δ : GCtx n} {t A : Tm n} {u : UseVec n}
    {d : σ , Γ ⊢[ run ] t ⇒ A ⊣ u}
    (bd : BeamEra⇒ k Γₑ d) →
    CtxConv σ Γ Γₑ →
    GCtxSub (eraseCtx Γ) Δ →
    Σ (Tm n) (λ A′ →
      eraseTyped k σ Γₑ t ≡ ok (eraseOf⇒ bd , A′) ×
      σ ⊢[ spec ] A′ ≈ A ×
      Σ (Uses n) (λ gu →
        decide run Δ (eraseOf⇒ bd) ≡ ok gu ×
        UsesRel u gu))
  beam-eraseIn-widen-⇒ (be-var {Γ = Γ} {x = x} {neq = neq}) cc _ =
    _ , refl , P.proj₂ (ctxConv-lookup x cc)
    , oneS x (charge run) , refl , usesRel-oneHot x (qtyOf Γ x) neq
    where open import Data.Product.Base as P using (proj₂)

  beam-eraseIn-widen-⇒ be-ze _ _ =
    nat , refl , ≈-refl , zeros , refl , usesRel-zeros

  beam-eraseIn-widen-⇒ {k} {σ} {Γₑ = Γₑ} (be-su {t = t} bd) cc gcs =
    let tt′ , eqE , _ , gu , eqD , ur = beam-eraseIn-widen-⇐ bd cc gcs
    in nat , stepSuTyped k σ Γₑ t (eraseOf⇐ bd) tt′ eqE , ≈-refl , gu , eqD , ur

  beam-eraseIn-widen-⇒ {k} {σ} {Γₑ = Γₑ} {Δ = Δ}
    (be-lam {Γ = Γ} {q = q} {A = A} {t = t} {cb = cb} bd) cc gcs =
    let gcs′ = subst (λ G → GCtxSub G (gp (compGrade q) type0 ∷ Δ))
                     (sym (eraseCtx-ext Γ q A))
                     (gcs∷ psRefl gcs)
        B′ , eqE , eqB , gu , eqD , ur =
          beam-eraseIn-widen-⇒ bd (ctxConv-ext q ≈-refl cc) gcs′
        s0 , gus , eqGu , sr0 , urs = splitUsesRel ur
        eqH = hold-from-bound q cb sr0
    in pi q A B′
     , stepLamTyped k σ Γₑ q A t (eraseOf⇒ bd) B′ eqE
     , ≈-pi ≈-refl eqB
     , gus
     , stepLam Δ q (eraseOf⇒ bd) s0 gus (trans eqD (cong ok eqGu)) eqH
     , urs

  beam-eraseIn-widen-⇒ {k} {σ} {Γₑ = Γₑ} {Δ = Δ}
    (be-app-aff {f = f} {a = a} {eqF = eqF} {comb = comb} {piOk = piOk} bdf bda) cc gcs =
    let ft , eqEf , eqFt , gfu , eqDf , urf = beam-eraseIn-widen-⇒ bdf cc gcs
        A′ , B′ , eqVP , eqInst = resolveAppPi k Γₑ f eqEf eqFt eqF piOk
        ta , eqEa , _ , gau , eqDa , ura = beam-eraseIn-widen-⇐ bda cc gcs
    in inst B′ a
     , stepAppLiveTyped k σ Γₑ f a (eraseOf⇒ bdf) ft (eraseOf⇐ bda) ta affine A′ B′ (λ ()) eqEf eqVP eqEa
     , eqInst a
     , addU gfu gau
     , stepAppDec Δ (eraseOf⇒ bdf) (eraseOf⇐ bda) gfu gau eqDf eqDa
     , usesRel-add comb urf ura

  beam-eraseIn-widen-⇒ {k} {σ} {Γₑ = Γₑ} {Δ = Δ}
    (be-app-reuse {f = f} {a = a} {eqF = eqF} {comb = comb} {piOk = piOk} bdf bda) cc gcs =
    let ft , eqEf , eqFt , gfu , eqDf , urf = beam-eraseIn-widen-⇒ bdf cc gcs
        A′ , B′ , eqVP , eqInst = resolveAppPi k Γₑ f eqEf eqFt eqF piOk
        ta , eqEa , _ , gau , eqDa , ura = beam-eraseIn-widen-⇐ bda cc gcs
    in inst B′ a
     , stepAppLiveTyped k σ Γₑ f a (eraseOf⇒ bdf) ft (eraseOf⇐ bda) ta reuse A′ B′ (λ ()) eqEf eqVP eqEa
     , eqInst a
     , addU gfu gau
     , stepAppDec Δ (eraseOf⇒ bdf) (eraseOf⇐ bda) gfu gau eqDf eqDa
     , usesRel-add comb urf ura

  beam-eraseIn-widen-⇒ {k} {σ} {Γₑ = Γₑ} {Δ = Δ}
    (be-app-copy {f = f} {a = a} {eqF = eqF} {comb = comb} {piOk = piOk} bdf bda) cc gcs =
    let ft , eqEf , eqFt , gfu , eqDf , urf = beam-eraseIn-widen-⇒ bdf cc gcs
        A′ , B′ , eqVP , eqInst = resolveAppPi k Γₑ f eqEf eqFt eqF piOk
        ta , eqEa , _ , gau , eqDa , ura = beam-eraseIn-widen-⇐ bda cc gcs
    in inst B′ a
     , stepAppLiveTyped k σ Γₑ f a (eraseOf⇒ bdf) ft (eraseOf⇐ bda) ta reuse A′ B′ (λ ()) eqEf eqVP eqEa
     , eqInst a
     , addU gfu gau
     , stepAppDec Δ (eraseOf⇒ bdf) (eraseOf⇐ bda) gfu gau eqDf eqDa
     , usesRel-add comb urf (usesRel-scaleω ura)

  beam-eraseIn-widen-⇒ {k} {σ} {Γₑ = Γₑ} {Δ = Δ}
    (be-app-era {f = f} {a = a} {fu = fu} {eqF = eqF} {piOk = piOk} bdf) cc gcs =
    let ft , eqEf , eqFt , gfu , eqDf , urf = beam-eraseIn-widen-⇒ bdf cc gcs
        A′ , B′ , eqVP , eqInst = resolveAppPi k Γₑ f eqEf eqFt eqF piOk
    in inst B′ a
     , stepAppEraTyped k σ Γₑ f a (eraseOf⇒ bdf) ft A′ B′ eqEf eqVP
     , eqInst a
     , addU gfu zeros
     , stepAppDec Δ (eraseOf⇒ bdf) gze gfu zeros eqDf refl
     , usesRel-add (addUses-zeroʳ fu) urf usesRel-zeros

  beam-eraseIn-widen-⇒ {k} {σ} {Γₑ = Γₑ} {Δ = Δ}
    (be-mNat {Γ = Γ} {e = e} {P = P} {z = z} {s = s} {cb = cb} {comb = comb} bde bdz bds) cc gcs =
    let te , eqEe , _ , geu , eqDe , ure = beam-eraseIn-widen-⇐ bde cc gcs
        tz , eqEz , _ , gzu , eqDz , urz = beam-eraseIn-widen-⇐ bdz cc gcs
        psPred = predPair-era-bridge (eraseOf⇐ bde) te bde gcs eqEe
        gcsS = subst (λ G → GCtxSub G (predPair Δ (eraseOf⇐ bde) ∷ Δ))
                     (sym (eraseCtx-ext Γ (predQty Γ e) nat))
                     (gcs∷ psPred gcs)
        ccS = subst (λ q → CtxConv σ (ext Γ (predQty Γ e) nat) (ext Γₑ q nat))
                    (sym (ctxConv-predQty-⇐ bde cc))
                    (ctxConv-ext (predQty Γ e) ≈-refl cc)
        ts , eqEs , _ , gsuAll , eqDs , urAll = beam-eraseIn-widen-⇐ bds ccS gcsS
        s0 , gsus , eqGu , sr0 , urs = splitUsesRel urAll
        eqH₀ = hold-from-bound (predQty Γ e) cb sr0
        eqH  = hold-pairSub psPred sr0 eqH₀
    in inst P e
     , stepMatchTyped e P z s (eraseOf⇐ bde) te (eraseOf⇐ bdz) tz (eraseOf⇐ bds) ts eqEe eqEz eqEs
     , ≈-refl
     , addU geu (maxU gzu gsus)
     , stepMatchDec (eraseOf⇐ bde) (eraseOf⇐ bdz) (eraseOf⇐ bds) geu gzu s0 gsus
                    eqDe eqDz (trans eqDs (cong ok eqGu)) eqH
     , usesRel-add comb ure (usesRel-max urz urs)
    where
    stepMatchTyped :
      ∀ (e′ : Tm _) (P′ : Tm _) (z′ : Tm _) (s′ : Tm _) ge te gz tz gs ts →
      eraseTyped k σ Γₑ e′ ≡ ok (ge , te) →
      eraseTyped k σ Γₑ z′ ≡ ok (gz , tz) →
      eraseTyped k σ (ext Γₑ (predQty Γₑ e′) nat) s′ ≡ ok (gs , ts) →
      eraseTyped k σ Γₑ (mNat e′ P′ z′ s′) ≡ ok (gmatch ge gz gs , inst P′ e′)
    stepMatchTyped _ _ _ _ _ _ _ _ _ _ eq₁ eq₂ eq₃ rewrite eq₁ | eq₂ | eq₃ = refl

    stepMatchDec :
      ∀ ge gz gs geu gzu s0 gsus →
      decide run Δ ge ≡ ok geu →
      decide run Δ gz ≡ ok gzu →
      decide run (predPair Δ ge ∷ Δ) gs ≡ ok (s0 ∷ gsus) →
      hold run (pcomp (predPair Δ ge)) (ptype (predPair Δ ge)) s0 ≡ ok tt →
      decide run Δ (gmatch ge gz gs) ≡ ok (addU geu (maxU gzu gsus))
    stepMatchDec _ _ _ _ _ _ _ eq₁ eq₂ eq₃ eqH rewrite eq₁ | eq₂ | eq₃ | eqH = refl

  beam-eraseIn-widen-⇒ {k} {σ} {Γₑ = Γₑ} (be-ann {e = e} {A = A} bd) cc gcs =
    let te , eqE , _ , gu , eqD , ur = beam-eraseIn-widen-⇐ bd cc gcs
    in A , stepAnnTyped k σ Γₑ e A (eraseOf⇐ bd) te eqE , ≈-refl , gu , eqD , ur

  beam-eraseIn-widen-⇐ :
    ∀ {k σ n} {Γ Γₑ : Ctx n} {Δ : GCtx n} {t A : Tm n} {u : UseVec n}
    {d : σ , Γ ⊢[ run ] t ⇐ A ⊣ u}
    (bd : BeamEra⇐ k Γₑ d) →
    CtxConv σ Γ Γₑ →
    GCtxSub (eraseCtx Γ) Δ →
    Σ (Tm n) (λ A′ →
      eraseTyped k σ Γₑ t ≡ ok (eraseOf⇐ bd , A′) ×
      σ ⊢[ spec ] A′ ≈ A ×
      Σ (Uses n) (λ gu →
        decide run Δ (eraseOf⇐ bd) ≡ ok gu ×
        UsesRel u gu))
  beam-eraseIn-widen-⇐ (be-conv {eq = eq} bd) cc gcs =
    let B′ , eqE , eqB , gu , eqD , ur = beam-eraseIn-widen-⇒ bd cc gcs
    in B′ , eqE , ≈-trans eqB eq , gu , eqD , ur
  beam-eraseIn-widen-⇐ {k} {σ} {Γₑ = Γₑ} {Δ = Δ}
    (be-clam {Γ = Γ} {q = q} {A = A} {A′ = A′} {t = t} {eqT = eqT} {eqA = eqA} {cb = cb} bd) cc gcs =
    let gcs′ = subst (λ G → GCtxSub G (gp (compGrade q) type0 ∷ Δ))
                     (sym (eraseCtx-ext Γ q A′))
                     (gcs∷ psRefl gcs)
        B′ , eqE , eqB , gu , eqD , ur =
          beam-eraseIn-widen-⇐ bd (ctxConv-ext q eqA cc) gcs′
        s0 , gus , eqGu , sr0 , urs = splitUsesRel ur
        eqH = hold-from-bound q cb sr0
    in pi q A B′
     , stepLamTyped k σ Γₑ q A t (eraseOf⇐ bd) B′ eqE
     , ≈-trans (≈-pi eqA eqB) (≈-sym eqT)
     , gus
     , stepLam Δ q (eraseOf⇐ bd) s0 gus (trans eqD (cong ok eqGu)) eqH
     , urs

beam-decide-eraseIn-⇒ :
  ∀ {k σ n} {Γ : Ctx n} {t A : Tm n} {u : UseVec n}
  {d : σ , Γ ⊢[ run ] t ⇒ A ⊣ u}
  (bd : BeamEra⇒ k Γ d) →
  eraseIn k σ Γ t ≡ ok (eraseOf⇒ bd) ×
  Σ (Uses n) (λ gu →
    decide run (eraseCtx Γ) (eraseOf⇒ bd) ≡ ok gu ×
    UsesRel u gu)
beam-decide-eraseIn-⇒ {Γ = Γ} bd =
  let _ , eqE , _ , gu , eqD , ur =
        beam-eraseIn-widen-⇒ bd (ctxConv-refl Γ) (gctxSub-refl (eraseCtx Γ))
  in cong (proj₁ <$>_) eqE , gu , eqD , ur

beam-decide-eraseIn-⇐ :
  ∀ {k σ n} {Γ : Ctx n} {t A : Tm n} {u : UseVec n}
  {d : σ , Γ ⊢[ run ] t ⇐ A ⊣ u}
  (bd : BeamEra⇐ k Γ d) →
  eraseIn k σ Γ t ≡ ok (eraseOf⇐ bd) ×
  Σ (Uses n) (λ gu →
    decide run (eraseCtx Γ) (eraseOf⇐ bd) ≡ ok gu ×
    UsesRel u gu)
beam-decide-eraseIn-⇐ {Γ = Γ} bd =
  let _ , eqE , _ , gu , eqD , ur =
        beam-eraseIn-widen-⇐ bd (ctxConv-refl Γ) (gctxSub-refl (eraseCtx Γ))
  in cong (proj₁ <$>_) eqE , gu , eqD , ur

beam-decide-eraseIn-closed :
  ∀ {k σ} {t A : Tm 0} {u : UseVec 0}
  {d : σ , [] ⊢[ run ] t ⇒ A ⊣ u}
  (bd : BeamEra⇒ k [] d) →
  eraseClosed k σ t ≡ ok (eraseOf⇒ bd) × decide run [] (eraseOf⇒ bd) ≡ ok []
beam-decide-eraseIn-closed bd =
  let eqE , gu , eqD , _ = beam-decide-eraseIn-⇒ bd
  in eqE , trans eqD (cong ok (nilUses gu))

private
  stepMatchErase : ∀ {n} (e : Tm n) (P : Tm (suc n)) (z : Tm n) (s : Tm (suc n)) ge gz gs →
                   erase e ≡ ok ge → erase z ≡ ok gz → erase s ≡ ok gs →
                   erase (mNat e P z s) ≡ ok (gmatch ge gz gs)
  stepMatchErase _ _ _ _ _ _ _ eq₁ eq₂ eq₃ rewrite eq₁ | eq₂ | eq₃ = refl

  mutual
    erase-eraseOf-⇒ :
      ∀ {k σ n} {Γ Γₑ : Ctx n} {t A : Tm n} {u}
      {d : σ , Γ ⊢[ run ] t ⇒ A ⊣ u}
      (bd : BeamEra⇒ k Γₑ d) →
      IsLive⇒ bd →
      erase t ≡ ok (eraseOf⇒ bd)
    erase-eraseOf-⇒ be-var _ = refl
    erase-eraseOf-⇒ be-ze  _ = refl
    erase-eraseOf-⇒ (be-su bd) live =
      cong (λ r → gsu <$> r) (erase-eraseOf-⇐ bd live)
    erase-eraseOf-⇒ (be-lam {q = q} bd) live =
      cong (λ r → glam (compGrade q) type0 <$> r) (erase-eraseOf-⇒ bd live)
    erase-eraseOf-⇒ (be-app-aff {f = f} {a = a} bdf bda) (lf , la) =
      stepAppErase f a (eraseOf⇒ bdf) (eraseOf⇐ bda)
                   (erase-eraseOf-⇒ bdf lf) (erase-eraseOf-⇐ bda la)
    erase-eraseOf-⇒ (be-app-reuse {f = f} {a = a} bdf bda) (lf , la) =
      stepAppErase f a (eraseOf⇒ bdf) (eraseOf⇐ bda)
                   (erase-eraseOf-⇒ bdf lf) (erase-eraseOf-⇐ bda la)
    erase-eraseOf-⇒ (be-app-copy {f = f} {a = a} bdf bda) (lf , la) =
      stepAppErase f a (eraseOf⇒ bdf) (eraseOf⇐ bda)
                   (erase-eraseOf-⇒ bdf lf) (erase-eraseOf-⇐ bda la)
    erase-eraseOf-⇒ (be-app-era _) ()
    erase-eraseOf-⇒ (be-mNat {e = e} {P = P} {z = z} {s = s} bde bdz bds) (le , lz , ls) =
      stepMatchErase e P z s (eraseOf⇐ bde) (eraseOf⇐ bdz) (eraseOf⇐ bds)
                     (erase-eraseOf-⇐ bde le) (erase-eraseOf-⇐ bdz lz) (erase-eraseOf-⇐ bds ls)
    erase-eraseOf-⇒ (be-ann bd) live = erase-eraseOf-⇐ bd live

    erase-eraseOf-⇐ :
      ∀ {k σ n} {Γ Γₑ : Ctx n} {t A : Tm n} {u}
      {d : σ , Γ ⊢[ run ] t ⇐ A ⊣ u}
      (bd : BeamEra⇐ k Γₑ d) →
      IsLive⇐ bd →
      erase t ≡ ok (eraseOf⇐ bd)
    erase-eraseOf-⇐ (be-conv bd) live = erase-eraseOf-⇒ bd live
    erase-eraseOf-⇐ (be-clam {q = q} bd) live =
      cong (λ r → glam (compGrade q) type0 <$> r) (erase-eraseOf-⇐ bd live)

-- On the live fragment (`be-app-era` excluded), `eraseIn` agrees
-- identically with context-free `erase`, so existing live terms keep
-- byte-identical `.mbi` images (`showPure`).
eraseIn-agrees-erase-⇒ :
  ∀ {k σ n} {Γ : Ctx n} {t A : Tm n} {u : UseVec n}
  {d : σ , Γ ⊢[ run ] t ⇒ A ⊣ u}
  (bd : BeamEra⇒ k Γ d) →
  IsLive⇒ bd →
  eraseIn k σ Γ t ≡ erase t
eraseIn-agrees-erase-⇒ bd live =
  trans (proj₁ (beam-decide-eraseIn-⇒ bd)) (sym (erase-eraseOf-⇒ bd live))

eraseIn-agrees-erase-⇐ :
  ∀ {k σ n} {Γ : Ctx n} {t A : Tm n} {u : UseVec n}
  {d : σ , Γ ⊢[ run ] t ⇐ A ⊣ u}
  (bd : BeamEra⇐ k Γ d) →
  IsLive⇐ bd →
  eraseIn k σ Γ t ≡ erase t
eraseIn-agrees-erase-⇐ bd live =
  trans (proj₁ (beam-decide-eraseIn-⇐ bd)) (sym (erase-eraseOf-⇐ bd live))

eraseIn-agrees-erase-closed :
  ∀ {k σ} {t A : Tm 0} {u : UseVec 0}
  {d : σ , [] ⊢[ run ] t ⇒ A ⊣ u}
  (bd : BeamEra⇒ k [] d) →
  IsLive⇒ bd →
  eraseClosed k σ t ≡ erase t ×
  (showPure <$> eraseClosed k σ t) ≡ (showPure <$> erase t)
eraseIn-agrees-erase-closed bd live =
  let eq = eraseIn-agrees-erase-⇒ bd live
  in eq , cong (showPure <$>_) eq

private
  viewPiTy-pi : ∀ k σ {n} q (A : Tm n) B → viewPiTy k σ (pi q A B) ≡ just (q , A , B)
  viewPiTy-pi zero    _ _ _ _ = refl
  viewPiTy-pi (suc _) _ _ _ _ = refl

  fail-inj : ∀ {A : Set} {s₁ s₂} → fail {A} s₁ ≡ fail s₂ → s₁ ≡ s₂
  fail-inj refl = refl

-- Direct erased-argument irrelevance for `eraseIn` on `(app (lam erased A b) a)`:
-- neither the erased domain `A` nor the erased argument `a` is read.
eraseIn-erased-arg-irrelevant :
  ∀ k σ {n} (Γ : Ctx n) (A₁ A₂ : Tm n) (b : Tm (suc n)) (a₁ a₂ : Tm n) →
  eraseIn k σ (ext Γ erased A₁) b ≡ eraseIn k σ (ext Γ erased A₂) b →
  eraseIn k σ Γ (app (lam erased A₁ b) a₁) ≡ eraseIn k σ Γ (app (lam erased A₂ b) a₂)
eraseIn-erased-arg-irrelevant k σ Γ A₁ A₂ b a₁ a₂ eq
  with eraseTyped k σ (ext Γ erased A₁) b | eraseTyped k σ (ext Γ erased A₂) b
... | ok (gb₁ , B₁) | ok (gb₂ , B₂)
  rewrite viewPiTy-pi k σ erased A₁ B₁
        | viewPiTy-pi k σ erased A₂ B₂
        | ok-inj eq = refl
... | fail _        | fail _        = cong fail (fail-inj eq)
... | ok _          | fail _        = ⊥-elim (fail≢ok (sym eq))
... | fail _        | ok _          = ⊥-elim (fail≢ok eq)

------------------------------------------------------------------------
-- Positive closed instances of `beam-decide-erase-closed` /
-- `beam-decide-eraseIn-closed`, plus counterexamples for context-free
-- `Muro.Beam.erase` on `⇒-app-era` and their resolution via `eraseIn`.
------------------------------------------------------------------------

module BeamExamples (σ : Sig) where

  private
    wfNat : ∀ {n} {Γ : Ctx n} → σ , Γ ⊢ nat wf
    wfNat = type-el ⇒-nat ≈-refl

    aff≢erased : affine ≡ erased → ⊥
    aff≢erased ()

    reuse≢erased : reuse ≡ erased → ⊥
    reuse≢erased ()

  -- 1. `λ (x : Nat) → x` (affine identity)
  d-affine-id : σ , [] ⊢[ run ] lam affine nat (var fzero) ⇒ pi affine nat nat ⊣ []
  d-affine-id = ⇒-lam wfNat tt (⇒-var-run aff≢erased) (λ ()) refl

  ex-affine-id : Σ (GTm 0) (λ gt → erase (lam affine nat (var fzero)) ≡ ok gt × decide run [] gt ≡ ok [])
  ex-affine-id = beam-decide-erase-closed {d = d-affine-id} (b-lam b-var)

  -- 2. `λ (- _ : Nat) → 0` (erased binder)
  d-drop : σ , [] ⊢[ run ] lam erased nat ze ⇒ pi erased nat nat ⊣ []
  d-drop = ⇒-lam wfNat tt ⇒-ze (λ ()) refl

  ex-drop : Σ (GTm 0) (λ gt → erase (lam erased nat ze) ≡ ok gt × decide run [] gt ≡ ok [])
  ex-drop = beam-decide-erase-closed {d = d-drop} (b-lam b-ze)

  -- 3. `(λ (x : Nat) → x) 0` (affine application)
  d-app : σ , [] ⊢[ run ] app (lam affine nat (var fzero)) ze ⇒ nat ⊣ []
  d-app = ⇒-app-aff d-affine-id ≈-refl (⇐-conv ⇒-ze ≈-refl) refl

  ex-app : Σ (GTm 0) (λ gt → erase (app (lam affine nat (var fzero)) ze) ≡ ok gt × decide run [] gt ≡ ok [])
  ex-app = beam-decide-erase-closed {d = d-app} (b-app-aff (b-lam b-var) (b-conv b-ze))

  -- 4. `match 0 motive (λ _ → Nat) | 0 => 0 | suc k => k`
  d-match : σ , [] ⊢[ run ] mNat ze nat ze (var fzero) ⇒ nat ⊣ []
  d-match = ⇒-mNat (⇐-conv ⇒-ze ≈-refl) wfNat (⇐-conv ⇒-ze ≈-refl)
                   (⇐-conv (⇒-var-run aff≢erased) ≈-refl) refl refl

  ex-match : Σ (GTm 0) (λ gt → erase (mNat ze nat ze (var fzero)) ≡ ok gt × decide run [] gt ≡ ok [])
  ex-match = beam-decide-erase-closed {d = d-match} (b-mNat (b-conv b-ze) (b-conv b-ze) (b-conv b-var))

  -- 5. `λ (+ x : Nat) → match (x : Nat) motive (λ _ → Nat) | 0 => 0 | suc k => suc k`
  -- Exercises `reuse`, `ann (var x) nat`, `predPair-bridge` widening, and `b-su`.
  d-reuse-match-ann :
    σ , [] ⊢[ run ] lam reuse nat (mNat (ann (var fzero) nat) nat ze (su (var fzero)))
           ⇒ pi reuse nat nat ⊣ []
  d-reuse-match-ann =
    ⇒-lam wfNat (c-data d-nat)
      (⇒-mNat (⇐-conv (⇒-ann wfNat (⇐-conv (⇒-var-run reuse≢erased) ≈-refl)) ≈-refl)
              wfNat
              (⇐-conv ⇒-ze ≈-refl)
              (⇐-conv (⇒-su (⇐-conv (⇒-var-run aff≢erased) ≈-refl)) ≈-refl)
              refl refl)
      (λ ()) refl

  ex-reuse-match-ann :
    Σ (GTm 0) (λ gt →
      erase (lam reuse nat (mNat (ann (var fzero) nat) nat ze (su (var fzero)))) ≡ ok gt ×
      decide run [] gt ≡ ok [])
  ex-reuse-match-ann =
    beam-decide-erase-closed {d = d-reuse-match-ann}
      (b-lam (b-mNat (b-conv (b-ann (b-conv b-var))) (b-conv b-ze) (b-conv (b-su (b-conv b-var)))))

  -- 6. `(λ (+ x : Nat) → x) 0` (exercises `b-app-reuse` with `d-nat`)
  d-app-reuse :
    σ , [] ⊢[ run ] app (lam reuse nat (var fzero)) ze ⇒ nat ⊣ []
  d-app-reuse =
    ⇒-app-reuse
      (⇒-lam wfNat (c-data d-nat) (⇒-var-run reuse≢erased) (λ ()) refl)
      ≈-refl d-nat (⇐-conv ⇒-ze ≈-refl) refl

  ex-app-reuse :
    Σ (GTm 0) (λ gt →
      erase (app (lam reuse nat (var fzero)) ze) ≡ ok gt ×
      decide run [] gt ≡ ok [])
  ex-app-reuse =
    beam-decide-erase-closed {d = d-app-reuse} (b-app-reuse (b-lam b-var) (b-conv b-ze))

  -- 7. `(λ (+ f : Π (y : Nat) → Nat) → f (f 0)) (λ (y : Nat) → y)`
  -- Exercises `b-app-copy` (with `c-pi` and `usesRel-scaleω`) and `b-clam` (`⇐-lam`).
  private
    wfNatArr : ∀ {n} {Γ : Ctx n} → σ , Γ ⊢ pi affine nat nat wf
    wfNatArr = type-el (⇒-pi wfNat (⇐-conv ⇒-nat ≈-refl)) ≈-refl

  d-app-copy-clam :
    σ , [] ⊢[ run ]
      app (lam reuse (pi affine nat nat) (app (var fzero) (app (var fzero) ze)))
          (lam affine nat (var fzero))
      ⇒ nat ⊣ []
  d-app-copy-clam =
    ⇒-app-copy
      (⇒-lam wfNatArr c-pi
        (⇒-app-aff (⇒-var-run reuse≢erased) ≈-refl
          (⇐-conv (⇒-app-aff (⇒-var-run reuse≢erased) ≈-refl (⇐-conv ⇒-ze ≈-refl) refl) ≈-refl)
          refl)
        (λ ()) refl)
      ≈-refl c-pi
      (⇐-lam wfNat ≈-refl ≈-refl tt (λ ()) (⇐-conv (⇒-var-run aff≢erased) ≈-refl) refl)
      refl

  ex-app-copy-clam :
    Σ (GTm 0) (λ gt →
      erase (app (lam reuse (pi affine nat nat) (app (var fzero) (app (var fzero) ze)))
                 (lam affine nat (var fzero))) ≡ ok gt ×
      decide run [] gt ≡ ok [])
  ex-app-copy-clam =
    beam-decide-erase-closed {d = d-app-copy-clam}
      (b-app-copy
        (b-lam (b-app-aff b-var (b-conv (b-app-aff b-var (b-conv b-ze)))))
        (b-clam (b-conv b-var)))

  -- Counterexample 1: `λ (- x : Nat) → (λ (- _ : Nat) → 0) x` checks in `run`
  -- mode via `⇒-app-era`, but `erase` keeps the erased argument as a
  -- computational `gapp`, so `decide run` refuses it.
  d-erased-app :
    σ , [] ⊢[ run ] lam erased nat (app (lam erased nat ze) (var fzero))
           ⇒ pi erased nat nat ⊣ []
  d-erased-app =
    ⇒-lam wfNat tt
      (⇒-app-era (⇒-lam wfNat tt ⇒-ze (λ ()) refl) ≈-refl (⇐-conv ⇒-var-spec ≈-refl))
      (λ ()) refl

  ex-erased-app-refused :
    erase {0} (lam erased nat (app (lam erased nat ze) (var fzero)))
      ≡ ok (glam (compGrade erased) type0 (gapp (glam (compGrade erased) type0 gze) (gvar fzero))) ×
    decide run [] (glam (compGrade erased) type0 (gapp (glam (compGrade erased) type0 gze) (gvar fzero)))
      ≡ fail "erased variable used computationally"
  ex-erased-app-refused = refl , refl

  -- Counterexample 2: `(λ (- _ : Type) → 0) Nat` checks in `run` mode via
  -- `⇒-app-era`, but `erase` itself fails on the type argument with `"nat"`.
  d-erased-type-app :
    σ , [] ⊢[ run ] app (lam erased typ ze) nat ⇒ nat ⊣ []
  d-erased-type-app =
    ⇒-app-era (⇒-lam type-Type tt ⇒-ze (λ ()) refl) ≈-refl (⇐-conv ⇒-nat ≈-refl)

  ex-erased-type-app-erase-fails :
    erase {0} (app (lam erased typ ze) nat) ≡ fail "nat"
  ex-erased-type-app-erase-fails = refl

  -- Bundled refutation of universal `decide ∘ erase` over closed `⊢[ run ]`
  -- terms when `⇒-app-era` is permitted.
  ex-erased-app-not-universal :
    Σ (Tm 0) (λ t →
      Σ (Tm 0) (λ A →
        Σ (UseVec 0) (λ u →
          (σ , [] ⊢[ run ] t ⇒ A ⊣ u) ×
          (Σ (GTm 0) (λ gt → erase t ≡ ok gt × decide run [] gt ≡ ok []) → ⊥))))
  ex-erased-app-not-universal =
    _ , _ , _ , d-erased-app ,
    (λ { (_ , eqE , eqD) →
           fail≢ok (trans (sym (subst (λ g → decide run [] g ≡ fail "erased variable used computationally")
                                      (ok-inj eqE) refl))
                          eqD) })

  -- Resolution via `eraseIn` / `eraseClosed`: both `d-erased-app` and
  -- `d-erased-type-app` (plus polymorphic instantiation at an erased-Π
  -- type) satisfy `beam-decide-eraseIn-closed` at fuel 0 with exact
  -- pinned `GTm` targets, while live derivations agree byte-for-byte
  -- with context-free `erase` (`ex-live-agrees`).
  ex-live-agrees :
    let t = app (lam reuse (pi affine nat nat) (app (var fzero) (app (var fzero) ze)))
                (lam affine nat (var fzero))
    in eraseClosed 0 σ t ≡ erase t ×
       (showPure <$> eraseClosed 0 σ t) ≡ (showPure <$> erase t)
  ex-live-agrees =
    eraseIn-agrees-erase-closed {k = 0} {d = d-app-copy-clam}
      (be-app-copy
        (be-lam (be-app-aff be-var (be-conv (be-app-aff be-var (be-conv be-ze)))))
        (be-clam (be-conv be-var)))
      ((tt , (tt , tt)) , tt)

  ex-erased-app-in :
    eraseClosed 0 σ (lam erased nat (app (lam erased nat ze) (var fzero)))
      ≡ ok (glam (compGrade erased) type0 (gapp (glam (compGrade erased) type0 gze) gze)) ×
    decide run [] (glam (compGrade erased) type0 (gapp (glam (compGrade erased) type0 gze) gze))
      ≡ ok []
  ex-erased-app-in =
    beam-decide-eraseIn-closed {k = 0} {d = d-erased-app}
      (be-lam (be-app-era (be-lam be-ze)))

  ex-erased-type-app-in :
    eraseClosed 0 σ (app (lam erased typ ze) nat)
      ≡ ok (gapp (glam (compGrade erased) type0 gze) gze) ×
    decide run [] (gapp (glam (compGrade erased) type0 gze) gze)
      ≡ ok []
  ex-erased-type-app-in =
    beam-decide-eraseIn-closed {k = 0} {d = d-erased-type-app}
      (be-app-era (be-lam be-ze))

  -- Polymorphic identity instantiated at an erased-Π type:
  -- `(λ (id : Π (- A : Type) → Π (x : A) → A) → λ (- y : Nat) → id (Π (- _ : Nat) → Nat) (λ (- _ : Nat) → 0) y)`
  -- `(λ (- A : Type) → λ (x : A) → x)`.
  private
    IdTy : ∀ {n} → Tm n
    IdTy = pi erased typ (pi affine (var fzero) (var (fsuc fzero)))

    EraNatFn : ∀ {n} → Tm n
    EraNatFn = pi erased nat nat

    wfIdTy : ∀ {n} {Γ : Ctx n} → σ , Γ ⊢ IdTy wf
    wfIdTy =
      type-el
        (⇒-pi type-Type
          (⇐-conv (⇒-pi (type-el ⇒-var-spec ≈-refl) (⇐-conv ⇒-var-spec ≈-refl)) ≈-refl))
        ≈-refl

  d-poly-erased :
    σ , [] ⊢[ run ]
      app (lam affine IdTy
             (lam erased nat
               (app (app (app (var (fsuc fzero)) EraNatFn) (lam erased nat ze)) (var fzero))))
          (lam erased typ (lam affine (var fzero) (var fzero)))
      ⇒ EraNatFn ⊣ []
  d-poly-erased =
    ⇒-app-aff
      (⇒-lam wfIdTy tt
        (⇒-lam wfNat tt
          (⇒-app-era
            (⇒-app-aff
              (⇒-app-era (⇒-var-run aff≢erased) ≈-refl
                (⇐-conv (⇒-pi wfNat (⇐-conv ⇒-nat ≈-refl)) ≈-refl))
              ≈-refl
              (⇐-lam wfNat ≈-refl ≈-refl tt (λ ()) (⇐-conv ⇒-ze ≈-refl) refl)
              refl)
            ≈-refl
            (⇐-conv ⇒-var-spec ≈-refl))
          (λ ()) refl)
        (λ ()) refl)
      ≈-refl
      (⇐-lam type-Type ≈-refl ≈-refl tt (λ ())
        (⇐-lam (type-el ⇒-var-spec ≈-refl) ≈-refl ≈-refl tt (λ ())
          (⇐-conv (⇒-var-run aff≢erased) ≈-refl) refl)
        refl)
      refl

  ex-poly-erased-in :
    let gt = gapp (glam (compGrade affine) type0
                    (glam (compGrade erased) type0
                      (gapp (gapp (gapp (gvar (fsuc fzero)) gze)
                                  (glam (compGrade erased) type0 gze))
                            gze)))
                  (glam (compGrade erased) type0
                    (glam (compGrade affine) type0 (gvar fzero)))
    in eraseClosed 0 σ
         (app (lam affine IdTy
                 (lam erased nat
                   (app (app (app (var (fsuc fzero)) EraNatFn) (lam erased nat ze)) (var fzero))))
              (lam erased typ (lam affine (var fzero) (var fzero))))
         ≡ ok gt ×
       decide run [] gt ≡ ok []
  ex-poly-erased-in =
    beam-decide-eraseIn-closed {k = 0} {d = d-poly-erased}
      (be-app-aff
        (be-lam (be-lam (be-app-era (be-app-aff (be-app-era be-var) (be-clam (be-conv be-ze))))))
        (be-clam (be-clam (be-conv be-var))))

-- Spec type-alias example (`def ErasedFn : spec Type := Π (- _ : Nat) → Nat`):
-- requires fuel `k = 1` so `whnfTy 1 σAlias` unfolds `def 0` to `pi erased nat nat`.
module BeamAliasExample where

  σAlias : Sig
  σAlias = mkSig [] (mkDef "ErasedFn" spec typ (pi erased nat nat) ∷ [])

  private
    wfNatA : ∀ {n} {Γ : Ctx n} → σAlias , Γ ⊢ nat wf
    wfNatA = type-el ⇒-nat ≈-refl

    wfAlias : ∀ {n} {Γ : Ctx n} → σAlias , Γ ⊢ def 0 wf
    wfAlias = type-el (⇒-def refl refl) ≈-refl

    aff≢erasedA : affine ≡ erased → ⊥
    aff≢erasedA ()

  d-alias-erased :
    σAlias , [] ⊢[ run ]
      lam affine (def 0) (lam erased nat (app (var (fsuc fzero)) (var fzero)))
      ⇒ pi affine (def 0) (pi erased nat nat) ⊣ []
  d-alias-erased =
    ⇒-lam wfAlias tt
      (⇒-lam wfNatA tt
        (⇒-app-era (⇒-var-run aff≢erasedA) (⟶→≈ (δ refl refl)) (⇐-conv ⇒-var-spec ≈-refl))
        (λ ()) refl)
      (λ ()) refl

  ex-alias-erased-in :
    let gt = glam (compGrade affine) type0
               (glam (compGrade erased) type0 (gapp (gvar (fsuc fzero)) gze))
    in eraseClosed 1 σAlias (lam affine (def 0) (lam erased nat (app (var (fsuc fzero)) (var fzero))))
         ≡ ok gt ×
       decide run [] gt ≡ ok []
  ex-alias-erased-in =
    beam-decide-eraseIn-closed {k = 1} {d = d-alias-erased}
      (be-lam (be-lam (be-app-era be-var)))

------------------------------------------------------------------------
-- Spec-field irrelevance of `Muro.Beam.erase` and `showPure`:
-- invariance under edits to `lam` domains, `mNat` motives, and `ann`
-- wrappers. Holds by construction because `erase` drops those fields.
------------------------------------------------------------------------

data SameRunSkeleton : ∀ {n} → Tm n → Tm n → Set where
  srs-var  : ∀ {n} {x : Fin n} → SameRunSkeleton (var x) (var x)
  srs-ze   : ∀ {n} → SameRunSkeleton (ze {n}) (ze {n})
  srs-su   : ∀ {n} {t₁ t₂ : Tm n} →
             SameRunSkeleton t₁ t₂ → SameRunSkeleton (su t₁) (su t₂)
  srs-lam  : ∀ {n q} {A₁ A₂ : Tm n} {t₁ t₂ : Tm (ℕ.suc n)} →
             SameRunSkeleton t₁ t₂ →
             SameRunSkeleton (lam q A₁ t₁) (lam q A₂ t₂)
  srs-app  : ∀ {n} {f₁ f₂ a₁ a₂ : Tm n} →
             SameRunSkeleton f₁ f₂ → SameRunSkeleton a₁ a₂ →
             SameRunSkeleton (app f₁ a₁) (app f₂ a₂)
  srs-mNat : ∀ {n} {e₁ e₂ : Tm n} {P₁ P₂ : Tm (ℕ.suc n)} {z₁ z₂ : Tm n} {s₁ s₂ : Tm (ℕ.suc n)} →
             SameRunSkeleton e₁ e₂ → SameRunSkeleton z₁ z₂ → SameRunSkeleton s₁ s₂ →
             SameRunSkeleton (mNat e₁ P₁ z₁ s₁) (mNat e₂ P₂ z₂ s₂)
  srs-annL : ∀ {n} {e₁ A₁ e₂ : Tm n} →
             SameRunSkeleton e₁ e₂ → SameRunSkeleton (ann e₁ A₁) e₂
  srs-annR : ∀ {n} {e₁ e₂ A₂ : Tm n} →
             SameRunSkeleton e₁ e₂ → SameRunSkeleton e₁ (ann e₂ A₂)

erase-spec-irrelevant : ∀ {n} {t₁ t₂ : Tm n} →
                        SameRunSkeleton t₁ t₂ →
                        erase t₁ ≡ erase t₂
erase-spec-irrelevant srs-var             = refl
erase-spec-irrelevant srs-ze              = refl
erase-spec-irrelevant (srs-su s)          = cong (λ r → gsu <$> r) (erase-spec-irrelevant s)
erase-spec-irrelevant (srs-lam {q = q} s) = cong (λ r → glam (compGrade q) type0 <$> r) (erase-spec-irrelevant s)
erase-spec-irrelevant (srs-app sf sa)     = cong₂ (λ rf ra → (gapp <$> rf) ⊛ ra) (erase-spec-irrelevant sf) (erase-spec-irrelevant sa)
erase-spec-irrelevant (srs-mNat se sz ss)
  rewrite erase-spec-irrelevant se
        | erase-spec-irrelevant sz
        | erase-spec-irrelevant ss = refl
erase-spec-irrelevant (srs-annL s)        = erase-spec-irrelevant s
erase-spec-irrelevant (srs-annR s)        = erase-spec-irrelevant s

showPure-spec-irrelevant : ∀ {n} {t₁ t₂ : Tm n} {gt₁ gt₂ : GTm n} →
                           SameRunSkeleton t₁ t₂ →
                           erase t₁ ≡ ok gt₁ →
                           erase t₂ ≡ ok gt₂ →
                           showPure gt₁ ≡ showPure gt₂
showPure-spec-irrelevant srs eq₁ eq₂ =
  cong showPure (ok-inj (trans (sym eq₁) (trans (erase-spec-irrelevant srs) eq₂)))

------------------------------------------------------------------------
-- Single-step permission and ghost-command erasure on `Muro.Own`:
--   `CheckedOwnSys` ←(authEraseSpan)─ `UncheckedOwnSys`
--                   ←(ghostStripSpan)─ `GhostErasedSys`
--
-- All three systems take a single big-step transition (`start → Out0`).
-- `exec0-erase` holds directly because `step0` treats `spl`/`jn`/`drp`
-- as heap no-ops, and `ownWallTower` restates `ORun.erase-agrees` and
-- `auth-ghost-erasure` in `Muro.Tower` vocabulary without adding
-- stepwise simulation content.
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

-- Total projection from `Out` to `Maybe Out0`: drops permission maps
-- and maps `refused` to `nothing` (so refused outcomes have no outgoing
-- `CheckedStep`).
projOut0 : ORun.Out → Maybe ORun.Out0
projOut0 (ORun.stop ORun.refused _) = nothing
projOut0 (ORun.stop ORun.missing h) = just (ORun.stop0 h)
projOut0 (ORun.done _ _ h os)       = just (ORun.done0 h os)

agree0⇒proj : ∀ {out out0} → ORun.Agree0 out out0 → projOut0 out ≡ just out0
agree0⇒proj ORun.agree-miss = refl
agree0⇒proj ORun.agree-done = refl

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
authErase-complete {o₁ = aoStart {acts = acts} auth h} (chkRun {out0 = out0} eqP) =
  let eqA = agree0⇒proj (ORun.erase-agrees auth h)
      eq0 = just-injective (trans (sym eqA) eqP)
  in aoDone (ORun.exec0 acts h) , oneStep (aoExec auth h) , cong inj₂ eq0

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
                subst (λ r → Path GhostErasedSys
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

-- Composed 2-layer `Own` erasure tower (`CheckedOwnSys ← UncheckedOwnSys ← GhostErasedSys`).
ownWallTower : Span GhostErasedSys CheckedOwnSys
ownWallTower = ghostStripSpan ∘ₛ authEraseSpan

ownWall-forwardSim : ForwardSim ownWallTower
ownWall-forwardSim = forwardSim-comp ghostStrip-forwardSim authErase-forwardSim

ownWall-complete : Complete ownWallTower
ownWall-complete = complete-comp ghostStrip-complete authErase-complete
