------------------------------------------------------------------------
-- Constructor spines, call spines, and erasure.
--
-- `FTm` is the fragment `Muro.IR.Soundness.Preserve` evaluates:
--   a `Core` term (the closed pure fragment of `Muro.IR.Soundness`),
--   a `ctor` applied to live fields and erased fields,
--   `mData` whose motive is `var zero`, on declared data, with one
--   tower arm per constructor (`embTower`),
--   `def` of a `run`, applied to live arguments and erased arguments.
-- The embedding is `emb`. This file does not prove that evaluation
-- agrees with elaboration. That theorem is `toIR-runs`.
--
-- Erasure. `ctor-erased-irr` : at one fuel, two constructor spines
-- that differ only in erased arguments elaborate to the same term
-- (`SameArgs`, so the size proofs may differ and the spine bounds may
-- differ). `ctor-core-irr` lifts that to `elaborate` when every live
-- field is `Core` (`coreFuel`). `call-erased-irr` is the same fact for
-- a `run`. `finishDef-not-run` and `elab-def-not-run` : a `spec` or
-- `evidence` definition does not elaborate to `Call`.
--
-- `ValRel`. Both evaluators store only the live fields of a
-- constructor. `ctor-payload` is the `vrDrop` preimage that still
-- lists `erasedV` in the erased slots.
--
-- `ev-agree` transports evaluation across environments that agree on
-- lookup. The closed equations `opt-con`, `opt-erased`, `opt-match`,
-- `w-con`, `w-match`, `p-con`, `runs-elab`, `use-call`, `use-erased`,
-- `id-call`, `ghost-refused`, and `use-ev` are the elaborator and the
-- evaluator computing. `p-con` drops an erased parameter. `use-ev`
-- returns `natV 0` at fuel 2. `use-ev-one` returns nothing at fuel 1.
--
-- Out of this fragment, by constructor. The source exclusions of
-- `Muro.IR.Soundness` still apply, except `mData` whose motive is
-- `var zero` and `def` of a `run`. Also out: a motive other than
-- `var zero`, a `lam` that is not a let or a tower arm, streams,
-- `Uncons`, `Abort`, loops, `bfold`, Share, Loop, ANF, Rep, closures
-- (`Lam`, `Appv`), session and protocol IR, backends, linear endpoint
-- consumption, body or sha256 stability, the checker proof, meetings,
-- and temporal proofs. This file does not claim verified compilation.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.IR.Soundness.Run where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Base as F
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Properties using (++-assoc)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; _≡ᵇ_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-pred; ≤-refl; ≤-trans; <-trans; m≤m+n; m≤n+m)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂; ∃)
open import Data.String.Base using (String)
open import Data.String.Properties using (_≟_; _==_)
open import Data.Vec.Base using (Vec)
import Data.Vec.Base as V
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using (yes; no; Dec)

open import Muro.Base
open import Muro.Syntax
open import Muro.Env
open import Muro.IR
open import Muro.IR.Soundness

------------------------------------------------------------------------
-- A non-run definition is not a call target.
------------------------------------------------------------------------

finishDef-not-run : ∀ {n} (rec : Child) (σ : Sig) (i : ℕ) (args : List (SArg n)) (k : ℕ)
    (d : Def) →
  lookupDef σ i ≡ ok d →
  eqMode (Def.dmode d) run ≡ false →
  finishDef rec σ i args k ≡ fail "c:unsupported"
finishDef-not-run rec σ i args k d eqD eqM rewrite eqD | eqM = refl

elab-def-not-run : ∀ {n} f (σ : Sig) k (ctx : ICtx) (i : ℕ) (d : Def) →
  lookupDef σ i ≡ ok d →
  eqMode (Def.dmode d) run ≡ false →
  elab (suc f) σ k ctx (def {n} i) ≡ fail "c:unsupported"
elab-def-not-run f σ k ctx i d eqD eqM =
  finishDef-not-run (λ u c k' → elab f σ k' c u) σ i ([] {A = SArg 1}) k d eqD eqM

------------------------------------------------------------------------
-- Constructor and definition spines. The collected arguments are the
-- ones `applyTo` builds: first applied argument at the head, size
-- proof transported through the outer apps, context unchanged.
------------------------------------------------------------------------

data CSpine (n : ℕ) : Set where
  csHead : (di ci : ℕ) → CSpine n
  csArg  : CSpine n → Tm n → CSpine n

embC : ∀ {n} → CSpine n → Tm n
embC (csHead di ci) = ctor di ci
embC (csArg s a) = app (embC s) a

diOf : ∀ {n} → CSpine n → ℕ
diOf (csHead di _) = di
diOf (csArg s _) = diOf s

ciOf : ∀ {n} → CSpine n → ℕ
ciOf (csHead _ ci) = ci
ciOf (csArg s _) = ciOf s

collect : ∀ {b} (ctx : ICtx) (s : CSpine 0) →
  size (embC s) < b → List (SArg b) → List (SArg b)
collect ctx (csHead _ _) sp acc = acc
collect ctx (csArg s a) sp acc =
  collect ctx s (<-trans (a<+ (size (embC s)) (size a)) sp)
    (sarg a (<-trans (b<+ (size (embC s)) (size a)) sp) ctx ∷ acc)

apply-spine : ∀ {b} (rec : Child) (σ : Sig) (k : ℕ) (ctx : ICtx) (s : CSpine 0)
    (sp : size (embC s) < b) (x : SArg b) (acc : List (SArg b)) →
  applyTo rec σ (embC s) sp (x ∷ acc) ctx k
  ≡ finishCtor rec σ (diOf s) (ciOf s) (collect ctx s sp (x ∷ acc)) k
apply-spine rec σ k ctx (csHead _ _) sp x acc = refl
apply-spine rec σ k ctx (csArg s a) sp x acc =
  apply-spine rec σ k ctx s
    (<-trans (a<+ (size (embC s)) (size a)) sp)
    (sarg a (<-trans (b<+ (size (embC s)) (size a)) sp) ctx)
    (x ∷ acc)

elab-ctor-nil : ∀ {n} f (σ : Sig) k (ctx : ICtx) di ci →
  elab (suc f) σ k ctx (ctor {n} di ci)
  ≡ finishCtor (λ u c k' → elab f σ k' c u) σ di ci ([] {A = SArg 1}) k
elab-ctor-nil _ _ _ _ _ _ = refl

elab-spine : ∀ f (σ : Sig) k (ctx : ICtx) (s : CSpine 0) (a : Tm 0) →
  elab (suc f) σ k ctx (app (embC s) a)
  ≡ finishCtor (λ u c k' → elab f σ k' c u) σ (diOf s) (ciOf s)
      (collect ctx s (a<+ (size (embC s)) (size a))
        (sarg a (b<+ (size (embC s)) (size a)) ctx ∷ []))
      k
elab-spine f σ k ctx s a =
  apply-spine (λ u c k' → elab f σ k' c u) σ k ctx s
    (a<+ (size (embC s)) (size a))
    (sarg a (b<+ (size (embC s)) (size a)) ctx)
    []

data DSpine (n : ℕ) : Set where
  dsHead : (i : ℕ) → DSpine n
  dsArg  : DSpine n → Tm n → DSpine n

embD : ∀ {n} → DSpine n → Tm n
embD (dsHead i) = def i
embD (dsArg s a) = app (embD s) a

iOf : ∀ {n} → DSpine n → ℕ
iOf (dsHead i) = i
iOf (dsArg s _) = iOf s

collectD : ∀ {b} (ctx : ICtx) (s : DSpine 0) →
  size (embD s) < b → List (SArg b) → List (SArg b)
collectD ctx (dsHead _) sp acc = acc
collectD ctx (dsArg s a) sp acc =
  collectD ctx s (<-trans (a<+ (size (embD s)) (size a)) sp)
    (sarg a (<-trans (b<+ (size (embD s)) (size a)) sp) ctx ∷ acc)

apply-def : ∀ {b} (rec : Child) (σ : Sig) (k : ℕ) (ctx : ICtx) (s : DSpine 0)
    (sp : size (embD s) < b) (x : SArg b) (acc : List (SArg b)) →
  applyTo rec σ (embD s) sp (x ∷ acc) ctx k
  ≡ finishDef rec σ (iOf s) (collectD ctx s sp (x ∷ acc)) k
apply-def rec σ k ctx (dsHead _) sp x acc = refl
apply-def rec σ k ctx (dsArg s a) sp x acc =
  apply-def rec σ k ctx s
    (<-trans (a<+ (size (embD s)) (size a)) sp)
    (sarg a (<-trans (b<+ (size (embD s)) (size a)) sp) ctx)
    (x ∷ acc)

elab-def-spine : ∀ f (σ : Sig) k (ctx : ICtx) (s : DSpine 0) (a : Tm 0) →
  elab (suc f) σ k ctx (app (embD s) a)
  ≡ finishDef (λ u c k' → elab f σ k' c u) σ (iOf s)
      (collectD ctx s (a<+ (size (embD s)) (size a))
        (sarg a (b<+ (size (embD s)) (size a)) ctx ∷ []))
      k
elab-def-spine f σ k ctx s a =
  apply-def (λ u c k' → elab f σ k' c u) σ k ctx s
    (a<+ (size (embD s)) (size a))
    (sarg a (b<+ (size (embD s)) (size a)) ctx)
    []

-- A whole spine whose head is not a run elaborates to the refusal,
-- not to `Call`. The zero-argument case is `elab-def-not-run`.
elab-def-spine-not-run : ∀ f (σ : Sig) k (ctx : ICtx) (s : DSpine 0) (a : Tm 0)
    (d : Def) →
  lookupDef σ (iOf s) ≡ ok d →
  eqMode (Def.dmode d) run ≡ false →
  elab (suc f) σ k ctx (app (embD s) a) ≡ fail "c:unsupported"
elab-def-spine-not-run f σ k ctx s a d eqD eqM =
  trans (elab-def-spine f σ k ctx s a)
    (finishDef-not-run (λ u c k' → elab f σ k' c u) σ (iOf s)
      (collectD ctx s (a<+ (size (embD s)) (size a))
        (sarg a (b<+ (size (embD s)) (size a)) ctx ∷ []))
      k d eqD eqM)

------------------------------------------------------------------------
-- Same arguments, possibly at two different spine bounds. An argument's
-- level need not be the level of the Π domain: a closed spine stays at
-- level 0 while each field raises the telescope.
------------------------------------------------------------------------

data SameArgs {b₁ b₂ : ℕ} : ∀ {ℓ} → Tm ℓ → List (SArg b₁) → List (SArg b₂) → Set where
  sa[] : ∀ {ℓ} {ty : Tm ℓ} → SameArgs ty [] []
  saDrop : ∀ {ℓ ℓ₁ ℓ₂} {A : Tm ℓ} {B : Tm (suc ℓ)} {t₁ : Tm ℓ₁} {t₂ : Tm ℓ₂}
             {sp₁ sp₂} {c₁ c₂}
             {as : List (SArg b₁)} {bs : List (SArg b₂)} →
           SameArgs B as bs →
           SameArgs (pi erased A B) (sarg t₁ sp₁ c₁ ∷ as) (sarg t₂ sp₂ c₂ ∷ bs)
  saAff : ∀ {ℓ ℓt} {A : Tm ℓ} {B : Tm (suc ℓ)} {t : Tm ℓt} {sp₁ sp₂} {c}
            {as : List (SArg b₁)} {bs : List (SArg b₂)} →
          SameArgs B as bs →
          SameArgs (pi affine A B) (sarg t sp₁ c ∷ as) (sarg t sp₂ c ∷ bs)
  saReuse : ∀ {ℓ ℓt} {A : Tm ℓ} {B : Tm (suc ℓ)} {t : Tm ℓt} {sp₁ sp₂} {c}
              {as : List (SArg b₁)} {bs : List (SArg b₂)} →
            SameArgs B as bs →
            SameArgs (pi reuse A B) (sarg t sp₁ c ∷ as) (sarg t sp₂ c ∷ bs)

-- An empty spine never reads the child or the bound. The two sides may
-- sit at different bounds, which is what an erased argument changes.
zipLive-empty : ∀ {b₁ b₂ ℓ} (rec₁ rec₂ : Child) (σ : Sig) (ty : Tm ℓ) k →
  zipLive {n = b₁} rec₁ σ ty [] k ≡ zipLive {n = b₂} rec₂ σ ty [] k
zipLive-empty rec₁ rec₂ σ (var _) k = refl
zipLive-empty rec₁ rec₂ σ typ k = refl
zipLive-empty rec₁ rec₂ σ (pi _ _ _) k = refl
zipLive-empty rec₁ rec₂ σ (lam _ _ _) k = refl
zipLive-empty rec₁ rec₂ σ (app f a) k with layoutOf σ (app f a)
... | fail _ = refl
... | ok _ = refl
zipLive-empty rec₁ rec₂ σ nat k = refl
zipLive-empty rec₁ rec₂ σ ze k = refl
zipLive-empty rec₁ rec₂ σ (su _) k = refl
zipLive-empty rec₁ rec₂ σ unit k = refl
zipLive-empty rec₁ rec₂ σ one k = refl
zipLive-empty rec₁ rec₂ σ empty k = refl
zipLive-empty rec₁ rec₂ σ (dty i) k with hard (lookupData σ i)
... | fail _ = refl
... | ok _ = refl
zipLive-empty rec₁ rec₂ σ (ctor _ _) k = refl
zipLive-empty rec₁ rec₂ σ (mData _ _ _ _) k = refl
zipLive-empty rec₁ rec₂ σ (mNat _ _ _ _) k = refl
zipLive-empty rec₁ rec₂ σ (mEmp _ _) k = refl
zipLive-empty rec₁ rec₂ σ (mUnit _ _ _) k = refl
zipLive-empty rec₁ rec₂ σ (idt _ _ _) k = refl
zipLive-empty rec₁ rec₂ σ rfl k = refl
zipLive-empty rec₁ rec₂ σ (rwt e P t) k with layoutOf σ (rwt e P t)
... | fail _ = refl
... | ok _ = refl
zipLive-empty rec₁ rec₂ σ (def _) k = refl
zipLive-empty rec₁ rec₂ σ (ann e A) k with layoutOf σ (ann e A)
... | fail _ = refl
... | ok _ = refl
zipLive-empty rec₁ rec₂ σ (prod A B) k with layoutOf σ (prod A B)
... | fail _ = refl
... | ok _ = refl
zipLive-empty rec₁ rec₂ σ (pair _ _) k = refl
zipLive-empty rec₁ rec₂ σ (letp _ _) k = refl
zipLive-empty rec₁ rec₂ σ (nu t) k with layoutOf σ (nu t)
... | fail _ = refl
... | ok _ = refl
zipLive-empty rec₁ rec₂ σ (unf _ _) k = refl
zipLive-empty rec₁ rec₂ σ (ucons _) k = refl
zipLive-empty rec₁ rec₂ σ i64 k = refl
zipLive-empty rec₁ rec₂ σ f32ty k = refl
zipLive-empty rec₁ rec₂ σ (tensor _ _) k = refl
zipLive-empty rec₁ rec₂ σ (addi _ _) k = refl
zipLive-empty rec₁ rec₂ σ (muli _ _) k = refl
zipLive-empty rec₁ rec₂ σ (addt _ _) k = refl
zipLive-empty rec₁ rec₂ σ (toi64 _) k = refl
zipLive-empty rec₁ rec₂ σ (packi _ _) k = refl
zipLive-empty rec₁ rec₂ σ (word op ts) k with layoutOf σ (word op ts)
... | fail _ = refl
... | ok _ = refl
zipLive-empty rec₁ rec₂ σ (f32 _ _) k = refl
zipLive-empty rec₁ rec₂ σ ivl k = refl
zipLive-empty rec₁ rec₂ σ i0 k = refl
zipLive-empty rec₁ rec₂ σ i1 k = refl
zipLive-empty rec₁ rec₂ σ (pathP _ _ _) k = refl
zipLive-empty rec₁ rec₂ σ (plam _) k = refl
zipLive-empty rec₁ rec₂ σ (papp _ _) k = refl
zipLive-empty rec₁ rec₂ σ (coe _ _ _ _) k = refl
zipLive-empty rec₁ rec₂ σ (hcom _ _ _ _ _ _ _) k = refl
zipLive-empty rec₁ rec₂ σ (trunc _) k = refl
zipLive-empty rec₁ rec₂ σ (tinc _) k = refl
zipLive-empty rec₁ rec₂ σ (tsquash _ _ _) k = refl
zipLive-empty rec₁ rec₂ σ (trec _ _ _ _ _) k = refl
zipLive-empty rec₁ rec₂ σ (quot _ _) k = refl
zipLive-empty rec₁ rec₂ σ (qcls _) k = refl
zipLive-empty rec₁ rec₂ σ (qeq _ _ _ _) k = refl
zipLive-empty rec₁ rec₂ σ (qsquash _ _ _) k = refl
zipLive-empty rec₁ rec₂ σ (qind _ _ _ _ _ _ _) k = refl
zipLive-empty rec₁ rec₂ σ (pdiscr _ _) k = refl

zipLive-args : ∀ {b₁ b₂ ℓ} {ty : Tm ℓ} {as : List (SArg b₁)} {bs : List (SArg b₂)}
    (rec : Child) (σ : Sig) k →
  SameArgs ty as bs →
  zipLive rec σ ty as k ≡ zipLive rec σ ty bs k
zipLive-args {ty = ty} rec σ k sa[] = zipLive-empty rec rec σ ty k
zipLive-args rec σ k (saDrop p) = zipLive-args rec σ k p
zipLive-args rec σ k (saAff {t = t} {c = c} p) with rec t c k
... | fail _ = refl
... | ok (mkE _ _ _ , k₁) rewrite zipLive-args rec σ k₁ p = refl
zipLive-args rec σ k (saReuse {t = t} {c = c} p) with rec t c k
... | fail _ = refl
... | ok (mkE _ _ _ , k₁) rewrite zipLive-args rec σ k₁ p = refl

finishCtor-args : ∀ {b₁ b₂ ℓ} (rec : Child) (σ : Sig) di ci k
    (d : DataDecl) (c : Ctor) (rest : Tm ℓ)
    (as : List (SArg b₁)) (bs : List (SArg b₂)) →
  lookupData σ di ≡ ok d →
  lookupCtor d ci ≡ ok c →
  dropTo (nparams d) (Ctor.ctype c) ≡ ok (ℓ , rest) →
  SameArgs rest as bs →
  finishCtor rec σ di ci as k ≡ finishCtor rec σ di ci bs k
finishCtor-args rec σ di ci k d c rest as bs eqD eqC eqR sa
  rewrite eqD | eqC | eqR | zipLive-args rec σ k sa = refl

finishDef-args : ∀ {b₁ b₂} (rec : Child) (σ : Sig) i k (d : Def)
    (as : List (SArg b₁)) (bs : List (SArg b₂)) →
  lookupDef σ i ≡ ok d →
  Def.dmode d ≡ run →
  SameArgs (Def.dtype d) as bs →
  finishDef rec σ i as k ≡ finishDef rec σ i bs k
finishDef-args rec σ i k d as bs eqD eqM sa rewrite eqD | eqM | zipLive-args rec σ k sa = refl

-- The index equality is not a subexpression of `elab` until the spine
-- lemma is applied. `subst` moves the right-hand index and does not
-- unfold `finishCtor`.
shift-di : ∀ {b₁ b₂} (rec₁ rec₂ : Child) (σ : Sig) di di′ ci k
    (as : List (SArg b₁)) (bs : List (SArg b₂)) →
  di ≡ di′ →
  finishCtor rec₁ σ di ci as k ≡ finishCtor rec₂ σ di ci bs k →
  finishCtor rec₁ σ di ci as k ≡ finishCtor rec₂ σ di′ ci bs k
shift-di rec₁ rec₂ σ di di′ ci k as bs eq p =
  subst (λ z → finishCtor rec₁ σ di ci as k ≡ finishCtor rec₂ σ z ci bs k) eq p

shift-ci : ∀ {b₁ b₂} (rec₁ rec₂ : Child) (σ : Sig) diL diR ci ci′ k
    (as : List (SArg b₁)) (bs : List (SArg b₂)) →
  ci ≡ ci′ →
  finishCtor rec₁ σ diL ci as k ≡ finishCtor rec₂ σ diR ci bs k →
  finishCtor rec₁ σ diL ci as k ≡ finishCtor rec₂ σ diR ci′ bs k
shift-ci rec₁ rec₂ σ diL diR ci ci′ k as bs eq p =
  subst (λ z → finishCtor rec₁ σ diL ci as k ≡ finishCtor rec₂ σ diR z bs k) eq p

shift-i : ∀ {b₁ b₂} (rec : Child) (σ : Sig) i i′ k
    (as : List (SArg b₁)) (bs : List (SArg b₂)) →
  i ≡ i′ →
  finishDef rec σ i as k ≡ finishDef rec σ i bs k →
  finishDef rec σ i as k ≡ finishDef rec σ i′ bs k
shift-i rec σ i i′ k as bs eq p =
  subst (λ z → finishDef rec σ i as k ≡ finishDef rec σ z bs k) eq p

-- At one fuel the child is the same function, so erased arguments,
-- whatever their size, do not change the elaborated term.
ctor-erased-irr : ∀ f (σ : Sig) k (ctx : ICtx) (s₁ s₂ : CSpine 0) (a₁ a₂ : Tm 0)
    (d : DataDecl) (c : Ctor) {ℓ} {rest : Tm ℓ} →
  diOf s₁ ≡ diOf s₂ →
  ciOf s₁ ≡ ciOf s₂ →
  lookupData σ (diOf s₁) ≡ ok d →
  lookupCtor d (ciOf s₁) ≡ ok c →
  dropTo (nparams d) (Ctor.ctype c) ≡ ok (ℓ , rest) →
  SameArgs rest
    (collect ctx s₁ (a<+ (size (embC s₁)) (size a₁))
      (sarg a₁ (b<+ (size (embC s₁)) (size a₁)) ctx ∷ []))
    (collect ctx s₂ (a<+ (size (embC s₂)) (size a₂))
      (sarg a₂ (b<+ (size (embC s₂)) (size a₂)) ctx ∷ [])) →
  elab (suc f) σ k ctx (app (embC s₁) a₁)
  ≡ elab (suc f) σ k ctx (app (embC s₂) a₂)
ctor-erased-irr f σ k ctx s₁ s₂ a₁ a₂ d c eqDi eqCi eqD eqC eqR sa =
  trans (elab-spine f σ k ctx s₁ a₁)
    (trans (shift-ci rec rec σ (diOf s₁) (diOf s₂) (ciOf s₁) (ciOf s₂) k _ _
             eqCi
             (shift-di rec rec σ (diOf s₁) (diOf s₂) (ciOf s₁) k _ _
               eqDi
               (finishCtor-args rec σ (diOf s₁) (ciOf s₁) k d c _ _ _ eqD eqC eqR sa)))
           (sym (elab-spine f σ k ctx s₂ a₂)))
  where
  rec : Child
  rec u c' k' = elab f σ k' c' u

call-erased-irr : ∀ f (σ : Sig) k (ctx : ICtx) (s₁ s₂ : DSpine 0) (a₁ a₂ : Tm 0)
    (d : Def) →
  iOf s₁ ≡ iOf s₂ →
  lookupDef σ (iOf s₁) ≡ ok d →
  Def.dmode d ≡ run →
  SameArgs (Def.dtype d)
    (collectD ctx s₁ (a<+ (size (embD s₁)) (size a₁))
      (sarg a₁ (b<+ (size (embD s₁)) (size a₁)) ctx ∷ []))
    (collectD ctx s₂ (a<+ (size (embD s₂)) (size a₂))
      (sarg a₂ (b<+ (size (embD s₂)) (size a₂)) ctx ∷ [])) →
  elab (suc f) σ k ctx (app (embD s₁) a₁)
  ≡ elab (suc f) σ k ctx (app (embD s₂) a₂)
call-erased-irr f σ k ctx s₁ s₂ a₁ a₂ d eqI eqD eqM sa =
  trans (elab-def-spine f σ k ctx s₁ a₁)
    (trans (shift-i rec σ (iOf s₁) (iOf s₂) k _ _ eqI
             (finishDef-args rec σ (iOf s₁) k d _ _ eqD eqM sa))
           (sym (elab-def-spine f σ k ctx s₂ a₂)))
  where
  rec : Child
  rec u c k' = elab f σ k' c u

------------------------------------------------------------------------
-- `elaborate` reads the erased argument into the fuel. A live field
-- that is `Core` does not.
------------------------------------------------------------------------

data CoreArgs {b₁ b₂ : ℕ} (f₁ f₂ : ℕ) (σ : Sig) :
    ∀ {ℓ} → Tm ℓ → List (SArg b₁) → List (SArg b₂) → Set where
  ca[] : ∀ {ℓ} {ty : Tm ℓ} → CoreArgs f₁ f₂ σ ty [] []
  caDrop : ∀ {ℓ ℓ₁ ℓ₂} {A : Tm ℓ} {B : Tm (suc ℓ)} {t₁ : Tm ℓ₁} {t₂ : Tm ℓ₂}
             {sp₁ sp₂} {c₁ c₂}
             {as : List (SArg b₁)} {bs : List (SArg b₂)} →
           CoreArgs f₁ f₂ σ B as bs →
           CoreArgs f₁ f₂ σ (pi erased A B)
             (sarg t₁ sp₁ c₁ ∷ as) (sarg t₂ sp₂ c₂ ∷ bs)
  caAff : ∀ {n ℓ} {A : Tm ℓ} {B : Tm (suc ℓ)} {t : Core n} {sp₁ sp₂} {c}
            {as : List (SArg b₁)} {bs : List (SArg b₂)} →
          size ⌈ t ⌉ ≤ f₁ → size ⌈ t ⌉ ≤ f₂ →
          CoreArgs f₁ f₂ σ B as bs →
          CoreArgs f₁ f₂ σ (pi affine A B)
            (sarg ⌈ t ⌉ sp₁ c ∷ as) (sarg ⌈ t ⌉ sp₂ c ∷ bs)
  caReuse : ∀ {n ℓ} {A : Tm ℓ} {B : Tm (suc ℓ)} {t : Core n} {sp₁ sp₂} {c}
              {as : List (SArg b₁)} {bs : List (SArg b₂)} →
            size ⌈ t ⌉ ≤ f₁ → size ⌈ t ⌉ ≤ f₂ →
            CoreArgs f₁ f₂ σ B as bs →
            CoreArgs f₁ f₂ σ (pi reuse A B)
              (sarg ⌈ t ⌉ sp₁ c ∷ as) (sarg ⌈ t ⌉ sp₂ c ∷ bs)

zipLive-core : ∀ {b₁ b₂ ℓ} {ty : Tm ℓ} {as : List (SArg b₁)} {bs : List (SArg b₂)}
    (f₁ f₂ : ℕ) (σ : Sig) k →
  CoreArgs f₁ f₂ σ ty as bs →
  zipLive (λ u c k' → elab f₁ σ k' c u) σ ty as k
  ≡ zipLive (λ u c k' → elab f₂ σ k' c u) σ ty bs k
zipLive-core {ty = ty} f₁ f₂ σ k ca[] =
  zipLive-empty (λ u c k' → elab f₁ σ k' c u) (λ u c k' → elab f₂ σ k' c u) σ ty k
zipLive-core f₁ f₂ σ k (caDrop p) = zipLive-core f₁ f₂ σ k p
zipLive-core f₁ f₂ σ k (caAff {t = t} {c = c} le₁ le₂ p)
  rewrite coreFuel t f₁ f₂ σ k c le₁ le₂ with elab f₂ σ k c ⌈ t ⌉
... | fail _ = refl
... | ok (mkE _ _ _ , k₁) rewrite zipLive-core f₁ f₂ σ k₁ p = refl
zipLive-core f₁ f₂ σ k (caReuse {t = t} {c = c} le₁ le₂ p)
  rewrite coreFuel t f₁ f₂ σ k c le₁ le₂ with elab f₂ σ k c ⌈ t ⌉
... | fail _ = refl
... | ok (mkE _ _ _ , k₁) rewrite zipLive-core f₁ f₂ σ k₁ p = refl

finishCtor-core : ∀ {b₁ b₂ ℓ} (f₁ f₂ : ℕ) (σ : Sig) di ci k
    (d : DataDecl) (c : Ctor) (rest : Tm ℓ)
    (as : List (SArg b₁)) (bs : List (SArg b₂)) →
  lookupData σ di ≡ ok d →
  lookupCtor d ci ≡ ok c →
  dropTo (nparams d) (Ctor.ctype c) ≡ ok (ℓ , rest) →
  CoreArgs f₁ f₂ σ rest as bs →
  finishCtor (λ u c' k' → elab f₁ σ k' c' u) σ di ci as k
  ≡ finishCtor (λ u c' k' → elab f₂ σ k' c' u) σ di ci bs k
finishCtor-core f₁ f₂ σ di ci k d c rest as bs eqD eqC eqR ca
  rewrite eqD | eqC | eqR | zipLive-core f₁ f₂ σ k ca = refl

-- The fuel `elaborate` passes to a field is one less than the size of
-- the application, and a field is strictly smaller than that application.
smaller-fuel : ∀ {a b f} → a < b → b ≤ suc f → a ≤ f
smaller-fuel a<b b≤sf = ≤-pred (≤-trans a<b b≤sf)

ctor-core-irr : ∀ (σ : Sig) k (ctx : ICtx) (s₁ s₂ : CSpine 0) (a₁ a₂ : Tm 0)
    (d : DataDecl) (c : Ctor) {ℓ} {rest : Tm ℓ} →
  diOf s₁ ≡ diOf s₂ →
  ciOf s₁ ≡ ciOf s₂ →
  lookupData σ (diOf s₁) ≡ ok d →
  lookupCtor d (ciOf s₁) ≡ ok c →
  dropTo (nparams d) (Ctor.ctype c) ≡ ok (ℓ , rest) →
  CoreArgs (size (embC s₁) + size a₁) (size (embC s₂) + size a₂) σ rest
    (collect ctx s₁ (a<+ (size (embC s₁)) (size a₁))
      (sarg a₁ (b<+ (size (embC s₁)) (size a₁)) ctx ∷ []))
    (collect ctx s₂ (a<+ (size (embC s₂)) (size a₂))
      (sarg a₂ (b<+ (size (embC s₂)) (size a₂)) ctx ∷ [])) →
  elaborate σ k ctx (app (embC s₁) a₁)
  ≡ elaborate σ k ctx (app (embC s₂) a₂)
ctor-core-irr σ k ctx s₁ s₂ a₁ a₂ d c eqDi eqCi eqD eqC eqR ca =
  trans (elab-spine f₁ σ k ctx s₁ a₁)
    (trans (shift-ci rec₁ rec₂ σ (diOf s₁) (diOf s₂) (ciOf s₁) (ciOf s₂) k _ _ eqCi
             (shift-di rec₁ rec₂ σ (diOf s₁) (diOf s₂) (ciOf s₁) k _ _ eqDi
               (finishCtor-core f₁ f₂ σ (diOf s₁) (ciOf s₁) k d c _ _ _ eqD eqC eqR ca)))
           (sym (elab-spine f₂ σ k ctx s₂ a₂)))
  where
  f₁ = size (embC s₁) + size a₁
  f₂ = size (embC s₂) + size a₂
  rec₁ : Child
  rec₁ u c' k' = elab f₁ σ k' c' u
  rec₂ : Child
  rec₂ u c' k' = elab f₂ σ k' c' u

------------------------------------------------------------------------
-- A payload that still lists erased fields is the live value, forgotten.
------------------------------------------------------------------------

ctor-payload : ∀ d c ps ls → Drops ps ls → ValRel (conV d c ps) (conV d c ls)
ctor-payload d c ps ls = vrDrop d c ps ls

drops-refl : ∀ vs → Drops vs vs
drops-refl [] = dr[]
drops-refl (v ∷ vs) = drLive v vs vs (drops-refl vs)

------------------------------------------------------------------------
-- Evaluation does not read the environment, except through lookup.
------------------------------------------------------------------------

Agree : Env → Env → Set
Agree e₁ e₂ = ∀ x → elook e₁ x ≡ elook e₂ x

agree-refl : ∀ e → Agree e e
agree-refl e x = refl

agree-sym : ∀ {e₁ e₂} → Agree e₁ e₂ → Agree e₂ e₁
agree-sym a x = sym (a x)

agree-cons : ∀ x v {e₁ e₂} → Agree e₁ e₂ → Agree ((x , v) ∷ e₁) ((x , v) ∷ e₂)
agree-cons x v a y with y ≟ x
... | yes _ = refl
... | no _ = a y

trans-agree : ∀ {e₁ e₂ e₃} → Agree e₁ e₂ → Agree e₂ e₃ → Agree e₁ e₃
trans-agree a b x = trans (a x) (b x)

data BindA : Maybe Env → Maybe Env → Set where
  baNo  : BindA nothing nothing
  baYes : ∀ {e₁ e₂} → Agree e₁ e₂ → BindA (just e₁) (just e₂)

bind-agree : ∀ {e₁ e₂} xs vs → Agree e₁ e₂ → BindA (bindNames e₁ xs vs) (bindNames e₂ xs vs)
bind-agree [] [] a = baYes a
bind-agree [] (_ ∷ _) a = baNo
bind-agree (_ ∷ _) [] a = baNo
bind-agree (x ∷ xs) (v ∷ vs) a = bind-agree xs vs (agree-cons x v a)

letGo : Maybe Val → (Val → Maybe Val) → Maybe Val
letGo nothing k = nothing
letGo (just v) k = k v

letGo-cong : ∀ {m₁ m₂} {k₁ k₂ : Val → Maybe Val} →
  m₁ ≡ m₂ → (∀ v → k₁ v ≡ k₂ v) → letGo m₁ k₁ ≡ letGo m₂ k₂
letGo-cong {m₁ = m} refl k with m
... | nothing = refl
... | just v = k v

-- `erasedL` binds `erasedV` and does not read the bound term.
-- Every other layout reads it.
openGo : Layout → Maybe Val → (Val → Maybe Val) → Maybe Val
openGo erasedL _ k = k erasedV
openGo _ m k = letGo m k

openCong : ∀ lay {m₁ m₂} {k₁ k₂ : Val → Maybe Val} →
  m₁ ≡ m₂ → (∀ val → k₁ val ≡ k₂ val) → openGo lay m₁ k₁ ≡ openGo lay m₂ k₂
openCong erasedL eq k = k erasedV
openCong natL eq k = letGo-cong eq k
openCong unitL eq k = letGo-cong eq k
openCong opaqueL eq k = letGo-cong eq k
openCong (pairL _ _) eq k = letGo-cong eq k
openCong (streamL _) eq k = letGo-cong eq k
openCong (dataL _) eq k = letGo-cong eq k
openCong u8L eq k = letGo-cong eq k
openCong u32L eq k = letGo-cong eq k
openCong u64L eq k = letGo-cong eq k
openCong i64L eq k = letGo-cong eq k
openCong wboolL eq k = letGo-cong eq k
openCong (optL _) eq k = letGo-cong eq k

-- The second clause of `ev` for `Let` is every layout except `erasedL`.
openLet : ∀ fuel prog env x lay g v body →
  ev fuel prog env (Let x lay g v body) ≡
  openGo lay (ev fuel prog env v) (λ val → ev fuel prog ((x , val) ∷ env) body)
openLet fuel prog env x erasedL g v body = refl
openLet fuel prog env x natL g v body with ev fuel prog env v
... | nothing = refl
... | just _ = refl
openLet fuel prog env x unitL g v body with ev fuel prog env v
... | nothing = refl
... | just _ = refl
openLet fuel prog env x opaqueL g v body with ev fuel prog env v
... | nothing = refl
... | just _ = refl
openLet fuel prog env x (pairL p q) g v body with ev fuel prog env v
... | nothing = refl
... | just _ = refl
openLet fuel prog env x (streamL p) g v body with ev fuel prog env v
... | nothing = refl
... | just _ = refl
openLet fuel prog env x (dataL s) g v body with ev fuel prog env v
... | nothing = refl
... | just _ = refl
openLet fuel prog env x u8L g v body with ev fuel prog env v
... | nothing = refl
... | just _ = refl
openLet fuel prog env x u32L g v body with ev fuel prog env v
... | nothing = refl
... | just _ = refl
openLet fuel prog env x u64L g v body with ev fuel prog env v
... | nothing = refl
... | just _ = refl
openLet fuel prog env x i64L g v body with ev fuel prog env v
... | nothing = refl
... | just _ = refl
openLet fuel prog env x wboolL g v body with ev fuel prog env v
... | nothing = refl
... | just _ = refl
openLet fuel prog env x (optL p) g v body with ev fuel prog env v
... | nothing = refl
... | just _ = refl

suGo : Maybe Val → Maybe Val
suGo (just (natV n)) = just (natV (suc n))
suGo (just ttV) = nothing
suGo (just (wordV _ _)) = nothing
suGo (just (boolV _)) = nothing
suGo (just (someV _)) = nothing
suGo (just noneV) = nothing
suGo (just (pairV _ _)) = nothing
suGo (just (conV _ _ _)) = nothing
suGo (just erasedV) = nothing
suGo nothing = nothing

ev-su-eq : ∀ fuel prog env t → ev fuel prog env (Su t) ≡ suGo (ev fuel prog env t)
ev-su-eq fuel prog env t with ev fuel prog env t
... | nothing = refl
... | just (natV _) = refl
... | just ttV = refl
... | just (wordV _ _) = refl
... | just (boolV _) = refl
... | just (someV _) = refl
... | just noneV = refl
... | just (pairV _ _) = refl
... | just (conV _ _ _) = refl
... | just erasedV = refl

pairGo : Maybe Val → Maybe Val → Maybe Val
pairGo (just va) (just vb) = just (pairV va vb)
pairGo (just _) nothing = nothing
pairGo nothing _ = nothing

ev-pair-eq : ∀ fuel prog env a b →
  ev fuel prog env (Pair a b) ≡ pairGo (ev fuel prog env a) (ev fuel prog env b)
ev-pair-eq fuel prog env a b with ev fuel prog env a
... | nothing = refl
... | just va with ev fuel prog env b
... | nothing = refl
... | just vb = refl

letpGo : Maybe Val → (Val → Val → Maybe Val) → Maybe Val
letpGo (just (pairV va vb)) k = k va vb
letpGo (just (natV _)) _ = nothing
letpGo (just ttV) _ = nothing
letpGo (just (wordV _ _)) _ = nothing
letpGo (just (boolV _)) _ = nothing
letpGo (just (someV _)) _ = nothing
letpGo (just noneV) _ = nothing
letpGo (just (conV _ _ _)) _ = nothing
letpGo (just erasedV) _ = nothing
letpGo nothing _ = nothing

ev-letp-eq : ∀ fuel prog env xa xb e body →
  ev fuel prog env (Letp xa xb e body) ≡
  letpGo (ev fuel prog env e) (λ va vb → ev fuel prog ((xb , vb) ∷ (xa , va) ∷ env) body)
ev-letp-eq fuel prog env xa xb e body with ev fuel prog env e
... | nothing = refl
... | just (pairV _ _) = refl
... | just (natV _) = refl
... | just ttV = refl
... | just (wordV _ _) = refl
... | just (boolV _) = refl
... | just (someV _) = refl
... | just noneV = refl
... | just (conV _ _ _) = refl
... | just erasedV = refl

letpGo-cong : ∀ {m₁ m₂} {k₁ k₂ : Val → Val → Maybe Val} →
  m₁ ≡ m₂ → (∀ va vb → k₁ va vb ≡ k₂ va vb) → letpGo m₁ k₁ ≡ letpGo m₂ k₂
letpGo-cong {m₁ = m} refl k with m
... | nothing = refl
... | just (pairV va vb) = k va vb
... | just (natV _) = refl
... | just ttV = refl
... | just (wordV _ _) = refl
... | just (boolV _) = refl
... | just (someV _) = refl
... | just noneV = refl
... | just (conV _ _ _) = refl
... | just erasedV = refl

conGo : String → String → Maybe (List Val) → Maybe Val
conGo d c nothing = nothing
conGo d c (just vs) = just (conV d c vs)

ev-con-eq : ∀ fuel prog env d c ts →
  ev fuel prog env (Con d c ts) ≡ conGo d c (evList fuel prog env ts)
ev-con-eq fuel prog env d c ts with evList fuel prog env ts
... | nothing = refl
... | just _ = refl

wrdGo : Layout → WOp → Maybe (List Val) → Maybe Val
wrdGo lay op nothing = nothing
wrdGo lay op (just vs) = stepW op vs

ev-wrd-eq : ∀ fuel prog env lay op ts →
  ev fuel prog env (Wrd lay op ts) ≡ wrdGo lay op (evList fuel prog env ts)
ev-wrd-eq fuel prog env lay op ts with evList fuel prog env ts
... | nothing = refl
... | just _ = refl

ev-call0 : ∀ prog env name ts → ev zero prog env (Call name ts) ≡ nothing
ev-call0 prog env name ts with evList zero prog env ts
... | _ = refl

callGo : ℕ → List Fun → String → Maybe (List Val) → Maybe Val
callGo fuel prog name nothing = nothing
callGo fuel prog name (just vs) = invoke fuel prog name vs

ev-call-eq : ∀ fuel prog env name ts →
  ev (suc fuel) prog env (Call name ts) ≡ callGo fuel prog name (evList (suc fuel) prog env ts)
ev-call-eq fuel prog env name ts with evList (suc fuel) prog env ts
... | nothing = refl
... | just _ = refl

-- `evArms` picks an arm by string equality. Once the names are equal,
-- the arm is `armGo` of `bindNames`, and that does not depend on which
-- copy of the decidable proof we hold.
armGo : ℕ → List Fun → Term → Maybe Env → Maybe Val
armGo fuel prog body nothing = nothing
armGo fuel prog body (just e) = ev fuel prog e body

arm-hit : ∀ fuel prog env c names body as tag fs →
  c ≡ tag →
  evArms fuel prog env (arm c names body ∷ as) tag fs
  ≡ armGo fuel prog body (bindNames env names fs)
arm-hit fuel prog env c names body as tag fs eq with c ≟ tag
arm-hit fuel prog env c names body as tag fs eq | yes _ with bindNames env names fs
... | nothing = refl
... | just _ = refl
arm-hit fuel prog env c names body as tag fs eq | no ¬p = ⊥-elim (¬p eq)

-- A miss does not read the arm. The equality stays on `evArms` itself:
-- a `with` in the caller would replace the goal by the projected call,
-- and this lemma would no longer match it.
arm-miss : ∀ fuel prog env c names body as tag fs →
  c ≢ tag →
  evArms fuel prog env (arm c names body ∷ as) tag fs
  ≡ evArms fuel prog env as tag fs
arm-miss fuel prog env c names body as tag fs ¬eq with c ≟ tag
arm-miss fuel prog env c names body as tag fs ¬eq | yes eq = ⊥-elim (¬eq eq)
arm-miss fuel prog env c names body as tag fs ¬eq | no _ = refl

mutual
  ev-agree : ∀ fuel prog e₁ e₂ t → Agree e₁ e₂ →
    ev fuel prog e₁ t ≡ ev fuel prog e₂ t
  ev-agree fuel prog e₁ e₂ (Var x) a = a x
  ev-agree fuel prog e₁ e₂ Ze a = refl
  ev-agree fuel prog e₁ e₂ Tt a = refl
  ev-agree fuel prog e₁ e₂ (Su t) a =
    trans (ev-su-eq fuel prog e₁ t)
      (trans (cong suGo (ev-agree fuel prog e₁ e₂ t a))
             (sym (ev-su-eq fuel prog e₂ t)))
  ev-agree fuel prog e₁ e₂ (Let x erasedL g v body) a =
    ev-agree fuel prog ((x , erasedV) ∷ e₁) ((x , erasedV) ∷ e₂) body (agree-cons x erasedV a)
  ev-agree fuel prog e₁ e₂ (Let x lay g v body) a =
    trans (openLet fuel prog e₁ x lay g v body)
      (trans (openCong lay (ev-agree fuel prog e₁ e₂ v a)
               (λ val → ev-agree fuel prog ((x , val) ∷ e₁) ((x , val) ∷ e₂) body
                         (agree-cons x val a)))
             (sym (openLet fuel prog e₂ x lay g v body)))
  ev-agree fuel prog e₁ e₂ (Pair a b) ag =
    trans (ev-pair-eq fuel prog e₁ a b)
      (trans (cong₂ pairGo (ev-agree fuel prog e₁ e₂ a ag) (ev-agree fuel prog e₁ e₂ b ag))
             (sym (ev-pair-eq fuel prog e₂ a b)))
  ev-agree fuel prog e₁ e₂ (Letp xa xb e body) ag =
    trans (ev-letp-eq fuel prog e₁ xa xb e body)
      (trans (letpGo-cong (ev-agree fuel prog e₁ e₂ e ag)
               (λ va vb → ev-agree fuel prog
                 ((xb , vb) ∷ (xa , va) ∷ e₁) ((xb , vb) ∷ (xa , va) ∷ e₂) body
                 (agree-cons xb vb (agree-cons xa va ag))))
             (sym (ev-letp-eq fuel prog e₂ xa xb e body)))
  ev-agree fuel prog e₁ e₂ (Con d c ts) ag =
    trans (ev-con-eq fuel prog e₁ d c ts)
      (trans (cong (conGo d c) (evList-agree fuel prog e₁ e₂ ts ag))
             (sym (ev-con-eq fuel prog e₂ d c ts)))
  ev-agree fuel prog e₁ e₂ (Match s arms) ag
    with ev fuel prog e₁ s | ev fuel prog e₂ s | ev-agree fuel prog e₁ e₂ s ag
  ... | r | .r | refl with r
  ... | nothing = refl
  ... | just v with shape v
  ... | nothing = refl
  ... | just (tag , fs) = evArms-agree fuel prog e₁ e₂ arms ag tag fs
  ev-agree fuel prog e₁ e₂ (Wrd lay op ts) ag =
    trans (ev-wrd-eq fuel prog e₁ lay op ts)
      (trans (cong (wrdGo lay op) (evList-agree fuel prog e₁ e₂ ts ag))
             (sym (ev-wrd-eq fuel prog e₂ lay op ts)))
  ev-agree zero prog e₁ e₂ (Call name ts) ag =
    trans (ev-call0 prog e₁ name ts) (sym (ev-call0 prog e₂ name ts))
  ev-agree (suc fuel) prog e₁ e₂ (Call name ts) ag =
    trans (ev-call-eq fuel prog e₁ name ts)
      (trans (cong (callGo fuel prog name) (evList-agree (suc fuel) prog e₁ e₂ ts ag))
             (sym (ev-call-eq fuel prog e₂ name ts)))
  ev-agree fuel prog e₁ e₂ (Uncons _) ag = refl
  ev-agree fuel prog e₁ e₂ Abort ag = refl
  ev-agree fuel prog e₁ e₂ (Stream _ _ _) ag = refl

  evList-agree : ∀ fuel prog e₁ e₂ ts → Agree e₁ e₂ →
    evList fuel prog e₁ ts ≡ evList fuel prog e₂ ts
  evList-agree fuel prog e₁ e₂ [] a = refl
  evList-agree fuel prog e₁ e₂ (t ∷ ts) a
    with ev fuel prog e₁ t | ev fuel prog e₂ t | ev-agree fuel prog e₁ e₂ t a
  ... | r | .r | refl with r
  ... | nothing = refl
  ... | just v with evList fuel prog e₁ ts | evList fuel prog e₂ ts
                    | evList-agree fuel prog e₁ e₂ ts a
  ... | rs | .rs | refl with rs
  ... | nothing = refl
  ... | just _ = refl

  evArms-agree : ∀ fuel prog e₁ e₂ arms → Agree e₁ e₂ → ∀ tag fs →
    evArms fuel prog e₁ arms tag fs ≡ evArms fuel prog e₂ arms tag fs
  evArms-agree fuel prog e₁ e₂ [] a tag fs = refl
  evArms-agree fuel prog e₁ e₂ (arm c names body ∷ as) a tag fs =
    armsCons (c ≟ tag)
    where
    go : ∀ {m₁ m₂} → BindA m₁ m₂ →
         armGo fuel prog body m₁ ≡ armGo fuel prog body m₂
    go baNo = refl
    go (baYes {e₁ = env₁} {e₂ = env₂} a₂) = ev-agree fuel prog env₁ env₂ body a₂
    armsCons : Dec (c ≡ tag) →
      evArms fuel prog e₁ (arm c names body ∷ as) tag fs
      ≡ evArms fuel prog e₂ (arm c names body ∷ as) tag fs
    armsCons (yes eq) =
      trans (arm-hit fuel prog e₁ c names body as tag fs eq)
        (trans (go (bind-agree names fs a))
               (sym (arm-hit fuel prog e₂ c names body as tag fs eq)))
    armsCons (no ¬eq) =
      trans (arm-miss fuel prog e₁ c names body as tag fs ¬eq)
        (trans (evArms-agree fuel prog e₁ e₂ as a tag fs)
               (sym (arm-miss fuel prog e₂ c names body as tag fs ¬eq)))

------------------------------------------------------------------------
-- The fragment.
------------------------------------------------------------------------

mutual
  data Slot (n : ℕ) : Set where
    sLive : FTm n → Slot n
    sGone : Tm n → Slot n

  data Tower (n : ℕ) : ℕ → Set where
    top   : FTm n → Tower n zero
    below : ∀ {k} → Tower (suc n) k → Tower n (suc k)

  data ArmF (n : ℕ) : Set where
    mkArm : String → ∀ {k} → Tower n k → ArmF n

  data FTm : ℕ → Set where
    fCore  : ∀ {n} → Core n → FTm n
    fCon   : ∀ {n} → ℕ → ℕ → List (Slot n) → FTm n
    fMatch : ∀ {n} → FTm n → List (ArmF n) → FTm n
    fCall  : ∀ {n} → ℕ → List (Slot n) → FTm n

-- Bodies of the runs the fragment may call, in definition order.
Bods : Set
Bods = List (Σ ℕ (λ m → FTm m))

mutual
  emb : ∀ {n} → FTm n → Tm n
  emb (fCore t) = ⌈ t ⌉
  emb (fCon di ci slots) = embAcc (ctor di ci) slots
  emb {n} (fMatch scr arms) =
    mData (emb scr) (var (F.zero {n})) (armDepths arms) (armBodies arms)
  emb (fCall i slots) = embAcc (def i) slots

  embSlot : ∀ {n} → Slot n → Tm n
  embSlot (sLive t) = emb t
  embSlot (sGone t) = t

  -- First slot innermost, same order as `foldl`, written out so the
  -- call on the tail is structural.
  embAcc : ∀ {n} → Tm n → List (Slot n) → Tm n
  embAcc acc [] = acc
  embAcc acc (s ∷ ss) = embAcc (app acc (embSlot s)) ss

  embTower : ∀ {n k} → Tower n k → Tm n
  embTower (top t) = emb t
  embTower (below tw) = lam affine nat (embTower tw)

  armBodies : ∀ {n} → List (ArmF n) → List (Tm n)
  armBodies [] = []
  armBodies (mkArm _ tw ∷ as) = embTower tw ∷ armBodies as

  armDepths : ∀ {n} → List (ArmF n) → List ℕ
  armDepths [] = []
  armDepths (mkArm _ {k} _ ∷ as) = k ∷ armDepths as

towerF : ∀ {n k} → Tower n k → Σ ℕ (λ m → FTm m)
towerF {n} (top t) = n , t
towerF (below tw) = towerF tw

------------------------------------------------------------------------
-- Closed books. Each equation is the elaborator or the evaluator
-- computing. The erased field, the erased index, the erased parameter,
-- and the erased argument are absent from the image.
------------------------------------------------------------------------

optDecl : DataDecl
optDecl = mkData "Opt" [] []
  ( mkCtor "none" (dty 0)
  ∷ mkCtor "some" (pi affine nat (pi erased nat (dty 0)))
  ∷ [])

optSig : Sig
optSig = mkSig (optDecl ∷ []) []

someZe : Tm 0
someZe = app (app (ctor 0 1) ze) (su ze)

someOther : Tm 0
someOther = app (app (ctor 0 1) ze) (su (su ze))

opt-con : termOf (elaborate optSig 0 [] someZe)
        ≡ ok (Con "Opt" "some" (Ze ∷ []))
opt-con = refl

opt-erased : termOf (elaborate optSig 0 [] someZe)
           ≡ termOf (elaborate optSig 0 [] someOther)
opt-erased = refl

opt-none : termOf (elaborate optSig 0 [] (ctor {0} 0 0))
         ≡ ok (Con "Opt" "none" [])
opt-none = refl

optMatch : Tm 0
optMatch =
  mData someZe (var (F.zero {0})) (zero ∷ suc (suc zero) ∷ [])
    ( ze
    ∷ lam affine nat (lam erased nat (var (F.suc {1} (F.zero {0}))))
    ∷ [])

opt-match : termOf (elaborate optSig 0 [] optMatch)
          ≡ ok (Match (Con "Opt" "some" (Ze ∷ []))
                 ( arm "none" [] Ze
                 ∷ arm "some" ("b0" ∷ [])
                      (Let "b1" erasedL affineG Ze (Var "b0"))
                 ∷ []))
opt-match = refl

opt-ev : ev 0 [] []
    (Match (Con "Opt" "some" (Ze ∷ []))
      ( arm "none" [] Ze
      ∷ arm "some" ("b0" ∷ [])
           (Let "b1" erasedL affineG Ze (Var "b0"))
      ∷ []))
  ≡ just (natV 0)
opt-ev = refl

wDecl : DataDecl
wDecl = mkData "W" [] []
  ( mkCtor "wk"
      (pi erased nat (pi affine nat (app (dty 0) (var (F.suc {1} (F.zero {0}))))))
    ∷ [])

wSig : Sig
wSig = mkSig (wDecl ∷ []) []

wTerm : Tm 0
wTerm = app (app (ctor 0 0) ze) (su ze)

w-con : termOf (elaborate wSig 0 [] wTerm)
      ≡ ok (Con "W" "wk" (Su Ze ∷ []))
w-con = refl

wMatch : Tm 0
wMatch =
  mData wTerm (var (F.zero {0})) (suc (suc zero) ∷ [])
    (lam erased nat (lam affine nat (var (F.zero {1}))) ∷ [])

w-match : termOf (elaborate wSig 0 [] wMatch)
        ≡ ok (Match (Con "W" "wk" (Su Ze ∷ []))
               (arm "wk" ("b1" ∷ [])
                 (Let "b0" erasedL affineG Ze (Var "b1")) ∷ []))
w-match = refl

pDecl : DataDecl
pDecl = mkData "PBox" (erased ∷ []) []
  ( mkCtor "mk"
      (pi erased typ
        (pi affine (var (F.zero {0}))
          (pi erased nat
            (app (dty 0) (var (F.suc {2} (F.suc {1} (F.zero {0}))))))))
    ∷ [])

pSig : Sig
pSig = mkSig (pDecl ∷ []) []

pTerm : Tm 0
pTerm = app (app (ctor 0 0) ze) (su ze)

p-con : termOf (elaborate pSig 0 [] pTerm)
      ≡ ok (Con "PBox" "mk" (Ze ∷ []))
p-con = refl

idTy : Tm 0
idTy = pi affine nat nat

idBody : Tm 0
idBody = lam affine nat (var (F.zero {0}))

useTy : Tm 0
useTy = pi erased nat (pi affine nat nat)

useBody : Tm 0
useBody = lam erased nat (lam affine nat (app (def 0) (var (F.zero {1}))))

runSig : Sig
runSig = fromDefs
  ( mkDef "id" run idTy idBody
  ∷ mkDef "use" run useTy useBody
  ∷ mkDef "ghost" spec ze ze
  ∷ [])

idFun : Fun
idFun = fn "id" true (("b0" , natL , affineG) ∷ []) natL (Var "b0")

useFun : Fun
useFun = fn "use" true (("b1" , natL , affineG) ∷ []) natL
  (Call "id" (Var "b1" ∷ []))

runs-elab : elabRuns runSig ≡ ok (idFun ∷ useFun ∷ [])
runs-elab = refl

useTerm : Tm 0
useTerm = app (app (def 1) (su ze)) ze

use-call : termOf (elaborate runSig 0 [] useTerm)
         ≡ ok (Call "use" (Ze ∷ []))
use-call = refl

use-erased : termOf (elaborate runSig 0 [] {0} useTerm)
           ≡ termOf (elaborate runSig 0 [] {0} (app (app (def {0} 1) (su (su ze))) ze))
use-erased = refl

ghost-refused : elaborate runSig 0 [] {0} (def {0} 2) ≡ fail "c:unsupported"
ghost-refused = refl

id-call : termOf (elaborate runSig 0 [] {0} (app (def {0} 0) ze))
        ≡ ok (Call "id" (Ze ∷ []))
id-call = refl

use-ev : ev 2 (idFun ∷ useFun ∷ []) [] (Call "use" (Ze ∷ [])) ≡ just (natV 0)
use-ev = refl

use-ev-one : ev 1 (idFun ∷ useFun ∷ []) [] (Call "use" (Ze ∷ [])) ≡ nothing
use-ev-one = refl
