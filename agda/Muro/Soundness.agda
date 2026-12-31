{-# OPTIONS --safe #-}
------------------------------------------------------------------------
-- Soundness of the executable checker with respect to ⊢, on the ⊢
-- fragment (Muro.Frag): when Muro.Check says yes, ⊢ has a derivation.
--
-- Muro.Soundness.Conv   whnf-sound: when whnf k σ t returns ok u, t ≈ u
--                       (spec) and u is in the fragment; synEq-sound;
--                       conv-sound: conv k σ u v ≡ ok tt → σ ⊢[ spec ] u ≈ v.
-- Muro.Soundness.Views  the views (viewPi, viewId, viewData), isData,
--                       and what the proof assumes of the signature
--                       (GoodSig), instParams and the index-clash test
--                       on a constructor telescope.
-- Muro.Soundness.F32    inference of one F32 operator from the checks
--                       of its arguments. The clause here is the call.
-- This module          infer-sound / check-sound / checkTy-sound, by
--                       structural recursion on the fragment witness,
--                       and checkDef-sound / checkSig-sound: every
--                       definition Check accepts is derivable in ⊢.
--                       fam-def-uncons: if a def body is a family λ and
--                       the weakened pair checks, δ opens it and uncons
--                       of the instantiated pair reads it. The checker
--                       refuses that λ.
--
-- One direction only: nothing here says ⊢ derivations are found by
-- Check. Fuel is universally quantified: a run that stops for lack of
-- fuel proves nothing and claims nothing.
------------------------------------------------------------------------

module Muro.Soundness where

open import Data.Bool.Base using (Bool; true; false; _∧_; not; if_then_else_; T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base as Fin using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_; length; take; drop)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_; _+_; _⊓_; _∸_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃; Σ)
open import Data.Unit.Base using (⊤; tt)
import Data.Vec.Base as Vec
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Muro.Base
open import Muro.Syntax
open import Muro.Subst
open import Muro.Env
open import Muro.Spine
open import Muro.Frag
open import Muro.SubstLemmas using (strengthen₂-sound; renList-id; strengthen-sound; inst-wk; renM-sound; Inv)
open import Muro.Reduction
open import Muro.Convert
open import Muro.Data hiding (subst₂)
open import Muro.Check
  using (whnf; conv; convGo; apps; viewPi; viewId; viewProd; viewData; isData; isCopy; notCopy; fieldUses; instParams; isRunType;
         infer; check; check′; checkTy; checkKan; checkAgainst; checkCtorApp; inferCtorSpine; inferConv;
         checkLam; checkBr; checkBrPi; checkBranches; checkMotive; firstMotLam; nparamsOf; eqNatList;
         clashes; RecSt; extRec; clearNext; lamRec; scrutOk; checkRec; selfApplied;
         infer′; floatIdOk; notIvl;
         viewPath; viewTrunc; viewQuot; noRunPath; IEndView; iev-i0; iev-i1; iev-no; iEndView;
         bdry; bdryList; bdryPapp; bdryTsquash; bdryQeq; bdryQsquash; bdryHcom; bdryEnd; neutralRec; _orFuel_; isOOF;
         isDType; checkDef; checkBody; checkBodyAt; retryBody; checkAt; argPositions; pickPos; checkDefs; checkDatas; checkSig; emptyRec; defRec; zeroPos;
         recMode; mutual?; component; sharedArgs;
         nuKind; nuKindAt; nuBodyProd; strictPos; unfStep; unfStepOf; lamForm; setGuard; checkUnfold; headTailU; skipAt; famLam;
         applyFam; unfFam; unfSpine; famGoal; famGoalOf; famGoalSpine; famGoalOf-step; famCheck)
open import Muro.Judgement
open import Muro.Wall using (spec-⇒-uses)
open import Muro.Typing
  using (typ-ext-suc; ≈-≡; forget-⇒; forget-⇐; pres-ιr; closed-⊨; _,_⊨[_]_∶_; ren-notIvl)
open import Muro.Soundness.Conv
open import Muro.Soundness.Views
open import Muro.Soundness.F32
  using (F32Ans; f32-yes; f32-no; ArgChk; arg-ok; arg-bad
        ; f32-nil; f32-one; f32-two; f32-long)
open import Muro.Soundness.Cubical
  using (CubAns; cub-yes; cub-no; bdryConv; AllKanEnds;
         bdryCoe-sound; bdryHcom-sound; bdryTsquash-sound; bdryQeq-sound; bdryQsquash-sound;
         kan-sound; coe-infer; hcom-infer; trec-infer; qind-infer; pdiscr-infer)
open import Data.List.Properties using (take++drop≡id; length-take; length-drop)
open import Data.Nat.Properties using (m≤n⇒m⊓n≡m; m≤m+n; m+n∸m≡n; +-identityʳ; +-suc)

------------------------------------------------------------------------
-- Small helpers.
------------------------------------------------------------------------

var-run : ∀ {σ n} {Γ : Ctx n} {x q} → qtyOf Γ x ≡ q → (q ≡ erased → ⊥)
  → σ , Γ ⊢[ run ] var x ⇒ typOf Γ x ⊣ oneHot x (if eqQty q reuse then Uω else U1)
var-run refl ne = ⇒-var-run ne

var-evid : ∀ {σ n} {Γ : Ctx n} {x q} → qtyOf Γ x ≡ q → (q ≡ erased → ⊥)
  → σ , Γ ⊢[ evid ] var x ⇒ typOf Γ x ⊣ oneHot x (if eqQty q reuse then Uω else U1)
var-evid refl ne = ⇒-var-evid ne

eqMode-sound : ∀ m m′ → eqMode m m′ ≡ true → m ≡ m′
eqMode-sound run run _ = refl
eqMode-sound evid evid _ = refl
eqMode-sound spec spec _ = refl

-- the recursion state Check uses under a match binder (under a λ it is
-- Check.lamRec)
brRec : ∀ {n} → RecSt n → Bool → ℕ → Tm n → RecSt (suc n)
brRec rs sm di A = extRec rs (sm ∧ isDType di A) (sm ∧ isDType di A)

viewPi-≈ : ∀ k σ {n} {T : Tm n} {q A B} → FragSig σ → Frag T
  → viewPi k σ T ≡ ok (q , A , B) → σ ⊢[ spec ] T ≈ pi q A B
viewPi-≈ k σ fs FT eq = whnf-≈ k σ fs FT (viewPi-sound k σ eq)

viewPi-Frag : ∀ k σ {n} {T : Tm n} {q A B} → FragSig σ → Frag T
  → viewPi k σ T ≡ ok (q , A , B) → Frag A × Frag B
viewPi-Frag k σ fs FT eq with whnf-Frag k σ fs FT (viewPi-sound k σ eq)
... | f-pi FA FB = FA , FB

viewId-≈ : ∀ k σ {n} {T : Tm n} {A a b} → FragSig σ → Frag T
  → viewId k σ T ≡ ok (A , a , b) → σ ⊢[ spec ] T ≈ idt A a b
viewId-≈ k σ fs FT eq = whnf-≈ k σ fs FT (viewId-sound k σ eq)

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

viewPath-≈ : ∀ k σ {n} {T : Tm n} {A a b} → FragSig σ → Frag T
  → viewPath k σ T ≡ ok (A , a , b) → σ ⊢[ spec ] T ≈ pathP A a b
viewPath-≈ k σ fs FT eq = whnf-≈ k σ fs FT (viewPath-sound k σ eq)

viewPath-Frag : ∀ k σ {n} {T : Tm n} {A a b} → FragSig σ → Frag T
  → viewPath k σ T ≡ ok (A , a , b) → Frag A × Frag a × Frag b
viewPath-Frag k σ fs FT eq with whnf-Frag k σ fs FT (viewPath-sound k σ eq)
... | f-pathP FA Fa Fb = FA , Fa , Fb

viewTrunc-≈ : ∀ k σ {n} {T : Tm n} {A} → FragSig σ → Frag T
  → viewTrunc k σ T ≡ ok A → σ ⊢[ spec ] T ≈ trunc A
viewTrunc-≈ k σ fs FT eq = whnf-≈ k σ fs FT (viewTrunc-sound k σ eq)

viewTrunc-Frag : ∀ k σ {n} {T : Tm n} {A} → FragSig σ → Frag T
  → viewTrunc k σ T ≡ ok A → Frag A
viewTrunc-Frag k σ fs FT eq with whnf-Frag k σ fs FT (viewTrunc-sound k σ eq)
... | f-trunc FA = FA

viewQuot-≈ : ∀ k σ {n} {T : Tm n} {A R} → FragSig σ → Frag T
  → viewQuot k σ T ≡ ok (A , R) → σ ⊢[ spec ] T ≈ quot A R
viewQuot-≈ k σ fs FT eq = whnf-≈ k σ fs FT (viewQuot-sound k σ eq)

viewQuot-Frag : ∀ k σ {n} {T : Tm n} {A R} → FragSig σ → Frag T
  → viewQuot k σ T ≡ ok (A , R) → Frag A × Frag R
viewQuot-Frag k σ fs FT eq with whnf-Frag k σ fs FT (viewQuot-sound k σ eq)
... | f-quot FA FR = FA , FR

data OrOk {A : Set} {x : A} (r₁ r₂ : Result A) : Set where
  or-l : r₁ ≡ ok x → OrOk {x = x} r₁ r₂
  or-r : r₂ ≡ ok x → OrOk {x = x} r₁ r₂

orFuel-ok : ∀ (r₁ r₂ : Result ⊤) → (r₁ orFuel r₂) ≡ ok tt → OrOk {x = tt} r₁ r₂
orFuel-ok (ok tt)  _  _  = or-l refl
orFuel-ok (fail e) r₂ eq with isOOF e
... | true  = ⊥-elim (fail≢ok eq)
... | false = or-r eq

------------------------------------------------------------------------
-- The checker is sound for ⊢. If infer / check / checkTy say yes on
-- fragment input over a covered signature, ⊢ has a derivation with the
-- same uses; the inferred type agrees up to ≈ (Check returns the motive
-- of a match as a β-redex). The recursion is structural on the fragment
-- witness of the term: a constructor spine is walked from its head
-- (inferCtorSpine-sound on Frag (app f a) recurses on f), a branch is
-- entered one λ at a time (checkBrPi-sound on Frag (lam q A t) recurses
-- on t); the calls that pass the witness on unchanged (check → against
-- → inferConv → infer) reach a subterm before they return.
--
-- ν is in the fragment. A stream unfold is the λ (⇐-unf). A declared
-- family takes the source pair: ⇐-unfS when the seed infers, ⇐-unfC
-- when the seed is checked at the head of the family product. The
-- checker refuses a λ at that goal. chk′ is only constructed as
-- chk′ (⇐-conv D ≈-refl) in inferConv-sound, the image of an inf′.
-- infer-sound does build inf′, and only for a pair whose component
-- is inf′. miss remains where a premise is not at the type its rule
-- requires.
------------------------------------------------------------------------

-- A derivation at the checker's type A, or at the type of a family
-- unfold read as a pair.
data Chk {σ n} (Γ : Ctx n) (m : Mode) (e A : Tm n) (u : UseVec n) : Set where
  chk  : σ , Γ ⊢[ m ] e ⇐ A ⊣ u → Chk Γ m e A u
  -- A derivation of a different term. The only constructor is
  -- chk′ (⇐-conv D ≈-refl) in inferConv-sound, the image of an inf′.
  -- infer-sound does build inf′, and only for a pair whose component
  -- is inf′.
  chk′ : ∀ {e′ A′} → σ , Γ ⊢[ m ] e′ ⇐ A′ ⊣ u → Chk Γ m e A u
  -- A premise was not at the type its rule requires.
  miss : Chk Γ m e A u

data IvlLink {n} : Tm n → Tm n → Set where
  ivl-same : ∀ {A} → IvlLink A A
  ivl-no   : ∀ {A′ A} → (A′ ≡ ivl → ⊥) → IvlLink A′ A
  ivl-beta : ∀ {D : Tm n} {P : Tm (suc n)} {e : Tm n}
           → IvlLink (inst P e) (app (lam affine D P) e)

abstract
  notIvl-≡ : ∀ k σ {n} {T : Tm n} → notIvl k σ T ≡ ok tt → T ≡ ivl → ⊥
  notIvl-≡ zero    _ () refl
  notIvl-≡ (suc _) _ () refl

  ivlLink-notIvl : ∀ k σ {n} {A′ A : Tm n}
    → IvlLink A′ A → notIvl k σ A ≡ ok tt → A′ ≡ ivl → ⊥
  ivlLink-notIvl k σ ivl-same     eq = notIvl-≡ k σ eq
  ivlLink-notIvl _ _ (ivl-no h)   _  = h
  ivlLink-notIvl zero          _ ivl-beta () _
  ivlLink-notIvl (suc zero)    _ ivl-beta () _
  ivlLink-notIvl (suc (suc _)) _ ivl-beta eq iv rewrite iv = fail≢ok eq

  lamPeel : ∀ {n} k σ (B : Tm (suc n)) m q u₀ (us : UseVec n) {A R : Tm n} {u : UseVec n}
    → (notIvl k σ B >> (checkBound m q u₀ >> ok (pi q A B , us))) ≡ ok (R , u)
    → (notIvl k σ B ≡ ok tt) × (checkBound m q u₀ ≡ ok tt) × ((pi q A B , us) ≡ (R , u))
  lamPeel k σ B m q u₀ us eq with notIvl k σ B
  ... | fail _ = ⊥-elim (fail≢ok eq)
  ... | ok tt with checkBound m q u₀
  ...   | fail _ = ⊥-elim (fail≢ok eq)
  ...   | ok tt = refl , refl , ok-inj eq

  pairPeel : ∀ {n} k σ m (ra rb : Result (Tm n × UseVec n)) {R : Tm n} {u : UseVec n}
    → (ra >>= λ (A , au) → notIvl k σ A >> rb >>= λ (B , bu) → notIvl k σ B >> combine m au bu >>= λ uses → ok (prod A B , uses)) ≡ ok (R , u)
    → ∃ λ A → ∃ λ au → ∃ λ B → ∃ λ bu → ∃ λ uses
      → (ra ≡ ok (A , au)) × (notIvl k σ A ≡ ok tt)
      × (rb ≡ ok (B , bu)) × (notIvl k σ B ≡ ok tt)
      × (combine m au bu ≡ ok uses) × ((prod A B , uses) ≡ (R , u))
  pairPeel k σ m (fail _) _ eq = ⊥-elim (fail≢ok eq)
  pairPeel k σ m (ok (A , au)) rb eq with notIvl k σ A in naeq
  ... | fail _ = ⊥-elim (fail≢ok eq)
  ... | ok tt with rb
  ...   | fail _ = ⊥-elim (fail≢ok eq)
  ...   | ok (B , bu) with notIvl k σ B in nbeq
  ...     | fail _ = ⊥-elim (fail≢ok eq)
  ...     | ok tt with combine m au bu in ceq
  ...       | fail _ = ⊥-elim (fail≢ok eq)
  ...       | ok uses = A , au , B , bu , uses , refl , naeq , refl , nbeq , ceq , ok-inj eq

  pairChkPeel : ∀ {n} k σ m (A B : Tm n) (ra rb : Result (UseVec n)) {u : UseVec n}
    → (notIvl k σ A >> notIvl k σ B >> ra >>= λ au → rb >>= λ bu → combine m au bu) ≡ ok u
    → ∃ λ au → ∃ λ bu
      → (notIvl k σ A ≡ ok tt) × (notIvl k σ B ≡ ok tt)
      × (ra ≡ ok au) × (rb ≡ ok bu) × (combine m au bu ≡ ok u)
  pairChkPeel k σ m A B ra rb eq with notIvl k σ A
  ... | fail _ = ⊥-elim (fail≢ok eq)
  ... | ok tt with notIvl k σ B
  ...   | fail _ = ⊥-elim (fail≢ok eq)
  ...   | ok tt with ra
  ...     | fail _ = ⊥-elim (fail≢ok eq)
  ...     | ok au with rb
  ...       | fail _ = ⊥-elim (fail≢ok eq)
  ...       | ok bu = au , bu , refl , refl , refl , refl , eq

  lamChkPeel : ∀ {n} k σ m q (B : Tm (suc n)) (rt : Result (UseVec (suc n))) {u : UseVec n}
    → (notIvl k σ B >> rt >>= λ uses → let (u₀ , us) = headTailU uses in checkBound m q u₀ >> ok us) ≡ ok u
    → ∃ λ u₀ → ∃ λ us
      → (notIvl k σ B ≡ ok tt) × (rt ≡ ok (u₀ Vec.∷ us))
      × (checkBound m q u₀ ≡ ok tt) × (us ≡ u)
  lamChkPeel k σ m q B rt eq with notIvl k σ B
  ... | fail _ = ⊥-elim (fail≢ok eq)
  ... | ok tt with rt
  ...   | fail _ = ⊥-elim (fail≢ok eq)
  ...   | ok (u₀ Vec.∷ us) with checkBound m q u₀ in bq
  ...     | fail _ = ⊥-elim (fail≢ok eq)
  ...     | ok tt = u₀ , us , refl , refl , bq , ok-inj eq

  tsquashChkPeel : ∀ {n} m (rx ry rr : Result (UseVec n)) {u : UseVec n}
    → (rx >>= λ xu → ry >>= λ yu → rr >>= λ ru → combine m (combineAlt m xu yu) ru) ≡ ok u
    → ∃ λ xu → ∃ λ yu → ∃ λ ru
      → (rx ≡ ok xu) × (ry ≡ ok yu) × (rr ≡ ok ru) × (combine m (combineAlt m xu yu) ru ≡ ok u)
  tsquashChkPeel m (fail _) _ _ eq = ⊥-elim (fail≢ok eq)
  tsquashChkPeel m (ok xu) (fail _) _ eq = ⊥-elim (fail≢ok eq)
  tsquashChkPeel m (ok xu) (ok yu) (fail _) eq = ⊥-elim (fail≢ok eq)
  tsquashChkPeel m (ok xu) (ok yu) (ok ru) eq = xu , yu , ru , refl , refl , refl , eq

  qeqChkPeel : ∀ {n} m (ra rb rrel rr : Result (UseVec n)) {u : UseVec n}
    → (ra >>= λ au → rb >>= λ bu → rrel >>= λ relu → rr >>= λ ru →
       combine m (combineAlt m (combineAlt m au bu) relu) ru) ≡ ok u
    → ∃ λ au → ∃ λ bu → ∃ λ relu → ∃ λ ru
      → (ra ≡ ok au) × (rb ≡ ok bu) × (rrel ≡ ok relu) × (rr ≡ ok ru)
      × (combine m (combineAlt m (combineAlt m au bu) relu) ru ≡ ok u)
  qeqChkPeel m (fail _) _ _ _ eq = ⊥-elim (fail≢ok eq)
  qeqChkPeel m (ok au) (fail _) _ _ eq = ⊥-elim (fail≢ok eq)
  qeqChkPeel m (ok au) (ok bu) (fail _) _ eq = ⊥-elim (fail≢ok eq)
  qeqChkPeel m (ok au) (ok bu) (ok relu) (fail _) eq = ⊥-elim (fail≢ok eq)
  qeqChkPeel m (ok au) (ok bu) (ok relu) (ok ru) eq =
    au , bu , relu , ru , refl , refl , refl , refl , eq

m1 : ∀ {A B : Set} → (A → B) → Maybe A → Maybe B
m1 f (just a) = just (f a)
m1 _ nothing  = nothing

m2 : ∀ {A B C : Set} → (A → B → C) → Maybe A → Maybe B → Maybe C
m2 f (just a) (just b) = just (f a b)
m2 _ _        _        = nothing

m2Bind : ∀ {A B C : Set} → (A → B → Maybe C) → Maybe A → Maybe B → Maybe C
m2Bind f (just a) (just b) = f a b
m2Bind _ _        _        = nothing

m3 : ∀ {A B C D : Set} → (A → B → C → D) → Maybe A → Maybe B → Maybe C → Maybe D
m3 f (just a) (just b) (just c) = just (f a b c)
m3 _ _        _        _        = nothing

m4 : ∀ {A B C D E : Set} → (A → B → C → D → E) → Maybe A → Maybe B → Maybe C → Maybe D → Maybe E
m4 f (just a) (just b) (just c) (just d) = just (f a b c d)
m4 _ _        _        _        _        = nothing

m5 : ∀ {A B C D E F : Set} → (A → B → C → D → E → F) → Maybe A → Maybe B → Maybe C → Maybe D → Maybe E → Maybe F
m5 f (just a) (just b) (just c) (just d) (just e) = just (f a b c d e)
m5 _ _        _        _        _        _        = nothing

m7 : ∀ {A B C D E F G H : Set} → (A → B → C → D → E → F → G → H)
  → Maybe A → Maybe B → Maybe C → Maybe D → Maybe E → Maybe F → Maybe G → Maybe H
m7 f (just a) (just b) (just c) (just d) (just e) (just g) (just h) = just (f a b c d e g h)
m7 _ _        _        _        _        _        _        _        = nothing

plamEnd : ∀ {σ n} {Γ : Ctx n} k (fs : FragSig σ) {t′ b′ a′ : Tm n}
  → Frag t′ → Frag a′
  → Maybe ((σ , Γ ⊢ t′ ≈ᵇ b′) × Frag b′)
  → OrOk {x = tt} (conv k σ t′ a′) (conv k σ b′ a′)
  → Maybe (σ , Γ ⊢ t′ ≈ᵇ a′)
plamEnd {σ = σ} k fs Ft′ Fa′ _ (or-l e) = just (≈ᵇ-conv (conv-sound k σ fs Ft′ Fa′ e))
plamEnd {σ = σ} k fs _   Fa′ (just (d , Fb)) (or-r e) = just (≈ᵇ-trans d (≈ᵇ-conv (conv-sound k σ fs Fb Fa′ e)))
plamEnd _ _  _   _   nothing         (or-r _) = nothing

appsFrom-snoc≢ivl : ∀ {n} (t : Tm n) (xs : List (Tm n)) (e : Tm n)
  → appsFrom t (xs ++ (e ∷ [])) ≡ ivl → ⊥
appsFrom-snoc≢ivl t []       e ()
appsFrom-snoc≢ivl t (x ∷ xs) e eq = appsFrom-snoc≢ivl (app t x) xs e eq

appsFrom-notIvl : ∀ {n} {t : Tm n} (xs : List (Tm n)) → (t ≡ ivl → ⊥) → appsFrom t xs ≡ ivl → ⊥
appsFrom-notIvl []       h eq = h eq
appsFrom-notIvl (x ∷ xs) _ eq = appsFrom-notIvl xs (λ ()) eq

inst-notIvl-a : ∀ {n} (P : Tm (suc n)) {a : Tm n}
  → (P ≡ ivl → ⊥) → (a ≡ ivl → ⊥) → inst P a ≡ ivl → ⊥
inst-notIvl-a (var zero)    _  ha eq = ha eq
inst-notIvl-a (var (suc _)) _  _  ()
inst-notIvl-a ivl           hP _  refl = hP refl
inst-notIvl-a typ _ _ ()
inst-notIvl-a (pi _ _ _) _ _ ()
inst-notIvl-a (lam _ _ _) _ _ ()
inst-notIvl-a (app _ _) _ _ ()
inst-notIvl-a nat _ _ ()
inst-notIvl-a ze _ _ ()
inst-notIvl-a (su _) _ _ ()
inst-notIvl-a unit _ _ ()
inst-notIvl-a one _ _ ()
inst-notIvl-a empty _ _ ()
inst-notIvl-a (dty _) _ _ ()
inst-notIvl-a (ctor _ _) _ _ ()
inst-notIvl-a (mData _ _ _ _) _ _ ()
inst-notIvl-a (mNat _ _ _ _) _ _ ()
inst-notIvl-a (mEmp _ _) _ _ ()
inst-notIvl-a (mUnit _ _ _) _ _ ()
inst-notIvl-a (idt _ _ _) _ _ ()
inst-notIvl-a rfl _ _ ()
inst-notIvl-a (rwt _ _ _) _ _ ()
inst-notIvl-a (def _) _ _ ()
inst-notIvl-a (ann _ _) _ _ ()
inst-notIvl-a (prod _ _) _ _ ()
inst-notIvl-a (pair _ _) _ _ ()
inst-notIvl-a (letp _ _) _ _ ()
inst-notIvl-a (nu _) _ _ ()
inst-notIvl-a (unf _ _) _ _ ()
inst-notIvl-a (ucons _) _ _ ()
inst-notIvl-a i64 _ _ ()
inst-notIvl-a f32ty _ _ ()
inst-notIvl-a (tensor _ _) _ _ ()
inst-notIvl-a (addi _ _) _ _ ()
inst-notIvl-a (muli _ _) _ _ ()
inst-notIvl-a (addt _ _) _ _ ()
inst-notIvl-a (toi64 _) _ _ ()
inst-notIvl-a (packi _ _) _ _ ()
inst-notIvl-a (word _ _) _ _ ()
inst-notIvl-a (f32 _ _) _ _ ()
inst-notIvl-a i0 _ _ ()
inst-notIvl-a i1 _ _ ()
inst-notIvl-a (pathP _ _ _) _ _ ()
inst-notIvl-a (plam _) _ _ ()
inst-notIvl-a (papp _ _) _ _ ()
inst-notIvl-a (coe _ _ _ _) _ _ ()
inst-notIvl-a (hcom _ _ _ _ _ _ _) _ _ ()
inst-notIvl-a (trunc _) _ _ ()
inst-notIvl-a (tinc _) _ _ ()
inst-notIvl-a (tsquash _ _ _) _ _ ()
inst-notIvl-a (trec _ _ _ _ _) _ _ ()
inst-notIvl-a (quot _ _) _ _ ()
inst-notIvl-a (qcls _) _ _ ()
inst-notIvl-a (qeq _ _ _ _) _ _ ()
inst-notIvl-a (qsquash _ _ _) _ _ ()
inst-notIvl-a (qind _ _ _ _ _ _ _) _ _ ()
inst-notIvl-a (pdiscr _ _) _ _ ()

motApp-notIvl : ∀ {n} (P : Tm (suc n)) (is : List (Tm n)) {a : Tm n}
  → (P ≡ ivl → ⊥) → (a ≡ ivl → ⊥) → motApp P is a ≡ ivl → ⊥
motApp-notIvl P []       hP ha eq = inst-notIvl-a P hP ha eq
motApp-notIvl P (i ∷ is) _  _  eq = appsFrom-snoc≢ivl (inst P i) is _ eq

BrTy-notIvl : ∀ {σ n di ci np} {T : Tm n} {P : Tm (suc n)} {args : List (Tm n)} {X : Tm n}
  → (P ≡ ivl → ⊥) → BrTy σ di ci np T P args X → X ≡ ivl → ⊥
BrTy-notIvl _ (bt-pi _ _ _) ()
BrTy-notIvl {di = di} {ci = ci} {np = np} {P = P} {args = args} hP (bt-end {qs = qs} _ _) eq =
  motApp-notIvl P (drop np qs) hP (appsFrom-notIvl {t = ctor di ci} args (λ ())) eq

abstract
  checkMotive-notIvl : ∀ {n} k σ (rs : RecSt n) (Γ : Ctx n) di ixs params {P : Tm (suc n)}
    → checkMotive k σ rs Γ di ixs params P ≡ ok tt → P ≡ ivl → ⊥
  checkMotive-notIvl k σ rs Γ di []            params () refl
  checkMotive-notIvl k σ rs Γ di ((_ , _) ∷ rest) params eq refl with viewData k σ (motiveTail di (renList suc params ++ (var zero ∷ [])) rest)
  ... | fail _ = fail≢ok eq
  ... | ok _   = fail≢ok eq

lam-qty-inj : ∀ {n} {q₁ q₂} {A₁ A₂ : Tm n} {t₁ t₂ : Tm (suc n)}
  → lam q₁ A₁ t₁ ≡ lam q₂ A₂ t₂ → q₁ ≡ q₂
lam-qty-inj refl = refl

abstract
  motApp-link : ∀ {n di} {d : DataDecl} {params idxs : List (Tm n)} {q} {D : Tm n} {P : Tm (suc n)} {e : Tm n}
    → length idxs ≡ nidxs d
    → firstMotLam di (DataDecl.idxs d) params P ≡ lam q D P
    → IvlLink (motApp P idxs e) (appsFrom (lam q D P) (idxs ++ (e ∷ [])))
  motApp-link {d = mkData _ _ [] _} {idxs = []} _ mform rewrite sym (lam-qty-inj mform) = ivl-beta
  motApp-link {d = mkData _ _ (_ ∷ _) _} {idxs = []} () _
  motApp-link {idxs = i ∷ is} {P = P} {e = e} _ _ = ivl-no (appsFrom-snoc≢ivl (inst P i) is e)

data Inf {σ n} (Γ : Ctx n) (m : Mode) (e A : Tm n) (u : UseVec n) : Set where
  inf  : ∀ {A′} → Frag A → σ , Γ ⊢[ m ] e ⇒ A′ ⊣ u → σ ⊢[ spec ] A′ ≈ A
       → IvlLink A′ A
       → Inf {σ} Γ m e A u
  inf′ : ∀ {e′ A′} → σ , Γ ⊢[ m ] e′ ⇒ A′ ⊣ u → Inf {σ} Γ m e A u
  miss : Inf {σ} Γ m e A u

-- inst B a′ and inst B a agree when B does not mention the last binder.
data Cod {σ : Sig} {n} : Tm n → Tm n → Set where
  cod-≈ : ∀ {A′ A} → σ ⊢[ spec ] A′ ≈ A → Cod {σ} A′ A
  cod-dep : ∀ {A′ A} → Cod {σ} A′ A

codAt : ∀ {σ n} (B : Tm (suc n)) (a a′ : Tm n) → Cod {σ} (inst B a′) (inst B a)
codAt B a a′ with strengthen B in se
... | ok C rewrite strengthen-sound B se | inst-wk C a′ | inst-wk C a = cod-≈ ≈-refl
... | fail _ = cod-dep

-- A stream codomain does not use its binder, so the instantiated product
-- is the weakening of that product.
streamBody : ∀ {σ n} {Body : Tm (suc n)} {C seed Ah S2 S}
  → strengthen Body ≡ ok C
  → σ ⊢[ spec ] inst Body seed ≈ prod Ah S2
  → σ ⊢[ spec ] S2 ≈ S
  → σ ⊢[ spec ] Body ≈ prod (wk Ah) (wk S)
streamBody {Body = Body} {C} {seed} eq cV cS rewrite strengthen-sound Body eq | inst-wk C seed =
  ≈-trans (≈-ren suc cV) (≈-prod ≈-refl (≈-ren suc cS))

-- skipAt drops the ν binder. insert puts it back, and is a left inverse
-- wherever skipAt succeeds, so a renamed kind is still in the fragment.
insert : ∀ {n} → ℕ → Fin n → Fin (suc n)
insert zero j = suc j
insert {suc _} (suc _) zero = zero
insert {suc n} (suc k) (suc j) = suc (insert {n} k j)
insert {zero} (suc _) ()

skipInv : ∀ {n} (y : ℕ) → Inv (skipAt {n} y) (insert {n} y)
skipInv zero zero _ eq = ⊥-elim (fail≢ok eq)
skipInv zero (suc i) .i refl = refl
skipInv {zero} (suc _) _ _ eq = ⊥-elim (fail≢ok eq)
skipInv {suc _} (suc _) zero .zero refl = refl
skipInv {suc n} (suc y) (suc i) j eq with skipAt {n} y i in e
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok j′ with eq
... | refl = cong suc (skipInv {n} y i j′ e)

fragSkip : ∀ {n} (y : ℕ) {A : Tm (suc n)} {A′ : Tm n} → Frag A
  → renM (skipAt y) A ≡ ok A′ → Frag A′
fragSkip y {A} {A′} FA eq =
  Frag-unren (insert y) A′
    (subst Frag (sym (renM-sound (skipAt y) (insert y) (skipInv y) A eq)) FA)

nuKindAt-Frag : ∀ {n} (y : ℕ) (F : Tm (suc n)) → Frag F → ∀ {K} → nuKindAt y F ≡ ok K → Frag K
nuKindAt-Frag y (lam q A t) (f-lam FA Ft) eq with renM (skipAt y) A in aeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok A′ with nuKindAt (suc y) t in beq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok B rewrite sym (ok-inj eq) =
  f-pi (fragSkip y FA aeq) (nuKindAt-Frag (suc y) t Ft beq)
nuKindAt-Frag _ (var _) f-var refl = f-typ
nuKindAt-Frag _ typ f-typ refl = f-typ
nuKindAt-Frag _ (pi _ _ _) (f-pi _ _) refl = f-typ
nuKindAt-Frag _ (app _ _) (f-app _ _) refl = f-typ
nuKindAt-Frag _ nat f-nat refl = f-typ
nuKindAt-Frag _ ze f-ze refl = f-typ
nuKindAt-Frag _ (su _) (f-su _) refl = f-typ
nuKindAt-Frag _ unit f-unit refl = f-typ
nuKindAt-Frag _ one f-one refl = f-typ
nuKindAt-Frag _ empty f-empty refl = f-typ
nuKindAt-Frag _ (dty _) f-dty refl = f-typ
nuKindAt-Frag _ (ctor _ _) f-ctor refl = f-typ
nuKindAt-Frag _ (mData _ _ ars _) (f-mData _ _ _) refl = f-typ
nuKindAt-Frag _ (mNat _ _ _ _) (f-mNat _ _ _ _) refl = f-typ
nuKindAt-Frag _ (mEmp _ _) (f-mEmp _ _) refl = f-typ
nuKindAt-Frag _ (mUnit _ _ _) (f-mUnit _ _ _) refl = f-typ
nuKindAt-Frag _ (idt _ _ _) (f-idt _ _ _) refl = f-typ
nuKindAt-Frag _ rfl f-rfl refl = f-typ
nuKindAt-Frag _ (rwt _ _ _) (f-rwt _ _ _) refl = f-typ
nuKindAt-Frag _ (def _) f-def refl = f-typ
nuKindAt-Frag _ (ann _ _) (f-ann _ _) refl = f-typ
nuKindAt-Frag _ (prod _ _) (f-prod _ _) refl = f-typ
nuKindAt-Frag _ (pair _ _) (f-pair _ _) refl = f-typ
nuKindAt-Frag _ (letp _ _) (f-letp _ _) refl = f-typ
nuKindAt-Frag _ (nu _) (f-nu _) refl = f-typ
nuKindAt-Frag _ (unf _ _) (f-unf _ _ _) refl = f-typ
nuKindAt-Frag _ (ucons _) (f-ucons _) refl = f-typ
nuKindAt-Frag _ f32ty f-f32ty refl = f-typ
nuKindAt-Frag _ (word wbool []) f-wbool refl = f-typ
nuKindAt-Frag _ (f32 _ _) (f-f32 _) refl = f-typ
nuKindAt-Frag _ ivl f-ivl refl = f-typ
nuKindAt-Frag _ i0 f-i0 refl = f-typ
nuKindAt-Frag _ i1 f-i1 refl = f-typ
nuKindAt-Frag _ (pathP _ _ _) (f-pathP _ _ _) refl = f-typ
nuKindAt-Frag _ (plam _) (f-plam _) refl = f-typ
nuKindAt-Frag _ (papp _ _) (f-papp _ _) refl = f-typ
nuKindAt-Frag _ (coe _ _ _ _) (f-coe _ _ _ _) refl = f-typ
nuKindAt-Frag _ (hcom _ _ _ _ _ _ _) (f-hcom _ _ _ _ _ _ _) refl = f-typ
nuKindAt-Frag _ (trunc _) (f-trunc _) refl = f-typ
nuKindAt-Frag _ (tinc _) (f-tinc _) refl = f-typ
nuKindAt-Frag _ (tsquash _ _ _) (f-tsquash _ _ _) refl = f-typ
nuKindAt-Frag _ (trec _ _ _ _ _) (f-trec _ _ _ _ _) refl = f-typ
nuKindAt-Frag _ (quot _ _) (f-quot _ _) refl = f-typ
nuKindAt-Frag _ (qcls _) (f-qcls _) refl = f-typ
nuKindAt-Frag _ (qeq _ _ _ _) (f-qeq _ _ _ _) refl = f-typ
nuKindAt-Frag _ (qsquash _ _ _) (f-qsquash _ _ _) refl = f-typ
nuKindAt-Frag _ (qind _ _ _ _ _ _ _) (f-qind _ _ _ _ _ _ _) refl = f-typ
nuKindAt-Frag _ (pdiscr _ _) (f-pdiscr _ _) refl = f-typ

-- lamForm is true only for ν X. Eh × X with Eh free of X.
false≢true : false ≡ true → ⊥
false≢true ()

lamForm-inv : ∀ {n} {T : Tm n} → Frag T → lamForm T ≡ true
  → ∃ λ Eh → T ≡ nu (prod (wk Eh) (var Fin.zero))
lamForm-inv (f-nu (f-prod {A = B} _ (f-var {x = zero}))) eq with strengthen B in se
... | ok Eh rewrite strengthen-sound B se = Eh , refl
... | fail _ = ⊥-elim (false≢true eq)
lamForm-inv (f-nu (f-prod _ (f-var {x = suc _}))) ()
lamForm-inv (f-var) ()
lamForm-inv f-typ ()
lamForm-inv (f-pi _ _) ()
lamForm-inv (f-lam _ _) ()
lamForm-inv (f-app _ _) ()
lamForm-inv f-nat ()
lamForm-inv f-ze ()
lamForm-inv (f-su _) ()
lamForm-inv f-unit ()
lamForm-inv f-one ()
lamForm-inv f-empty ()
lamForm-inv f-dty ()
lamForm-inv f-ctor ()
lamForm-inv (f-mData _ _ _) ()
lamForm-inv (f-mNat _ _ _ _) ()
lamForm-inv (f-mEmp _ _) ()
lamForm-inv (f-mUnit _ _ _) ()
lamForm-inv (f-idt _ _ _) ()
lamForm-inv f-rfl ()
lamForm-inv (f-rwt _ _ _) ()
lamForm-inv f-def ()
lamForm-inv (f-ann _ _) ()
lamForm-inv (f-prod _ _) ()
lamForm-inv (f-pair _ _) ()
lamForm-inv (f-letp _ _) ()
lamForm-inv (f-nu f-var) ()
lamForm-inv (f-nu f-typ) ()
lamForm-inv (f-nu (f-pi _ _)) ()
lamForm-inv (f-nu (f-lam _ _)) ()
lamForm-inv (f-nu (f-app _ _)) ()
lamForm-inv (f-nu f-nat) ()
lamForm-inv (f-nu f-ze) ()
lamForm-inv (f-nu (f-su _)) ()
lamForm-inv (f-nu f-unit) ()
lamForm-inv (f-nu f-one) ()
lamForm-inv (f-nu f-empty) ()
lamForm-inv (f-nu f-dty) ()
lamForm-inv (f-nu f-ctor) ()
lamForm-inv (f-nu (f-mData _ _ _)) ()
lamForm-inv (f-nu (f-mNat _ _ _ _)) ()
lamForm-inv (f-nu (f-mEmp _ _)) ()
lamForm-inv (f-nu (f-mUnit _ _ _)) ()
lamForm-inv (f-nu (f-idt _ _ _)) ()
lamForm-inv (f-nu f-rfl) ()
lamForm-inv (f-nu (f-rwt _ _ _)) ()
lamForm-inv (f-nu f-def) ()
lamForm-inv (f-nu (f-ann _ _)) ()
lamForm-inv (f-nu (f-pair _ _)) ()
lamForm-inv (f-nu (f-letp _ _)) ()
lamForm-inv (f-nu (f-nu _)) ()
lamForm-inv (f-nu (f-unf _ _ _)) ()
lamForm-inv (f-nu (f-ucons _)) ()
lamForm-inv (f-nu f-f32ty) ()
lamForm-inv (f-nu f-wbool) ()
lamForm-inv (f-nu (f-f32 _)) ()
lamForm-inv (f-nu f-ivl) ()
lamForm-inv (f-nu f-i0) ()
lamForm-inv (f-nu f-i1) ()
lamForm-inv (f-nu (f-pathP _ _ _)) ()
lamForm-inv (f-nu (f-plam _)) ()
lamForm-inv (f-nu (f-papp _ _)) ()
lamForm-inv (f-nu (f-coe _ _ _ _)) ()
lamForm-inv (f-nu (f-hcom _ _ _ _ _ _ _)) ()
lamForm-inv (f-nu (f-trunc _)) ()
lamForm-inv (f-nu (f-tinc _)) ()
lamForm-inv (f-nu (f-tsquash _ _ _)) ()
lamForm-inv (f-nu (f-trec _ _ _ _ _)) ()
lamForm-inv (f-nu (f-quot _ _)) ()
lamForm-inv (f-nu (f-qcls _)) ()
lamForm-inv (f-nu (f-qeq _ _ _ _)) ()
lamForm-inv (f-nu (f-qsquash _ _ _)) ()
lamForm-inv (f-nu (f-qind _ _ _ _ _ _ _)) ()
lamForm-inv (f-nu (f-pdiscr _ _)) ()
lamForm-inv (f-nu (f-prod _ f-typ)) ()
lamForm-inv (f-nu (f-prod _ (f-pi _ _))) ()
lamForm-inv (f-nu (f-prod _ (f-lam _ _))) ()
lamForm-inv (f-nu (f-prod _ (f-app _ _))) ()
lamForm-inv (f-nu (f-prod _ f-nat)) ()
lamForm-inv (f-nu (f-prod _ f-ze)) ()
lamForm-inv (f-nu (f-prod _ (f-su _))) ()
lamForm-inv (f-nu (f-prod _ f-unit)) ()
lamForm-inv (f-nu (f-prod _ f-one)) ()
lamForm-inv (f-nu (f-prod _ f-empty)) ()
lamForm-inv (f-nu (f-prod _ f-dty)) ()
lamForm-inv (f-nu (f-prod _ f-ctor)) ()
lamForm-inv (f-nu (f-prod _ (f-mData _ _ _))) ()
lamForm-inv (f-nu (f-prod _ (f-mNat _ _ _ _))) ()
lamForm-inv (f-nu (f-prod _ (f-mEmp _ _))) ()
lamForm-inv (f-nu (f-prod _ (f-mUnit _ _ _))) ()
lamForm-inv (f-nu (f-prod _ (f-idt _ _ _))) ()
lamForm-inv (f-nu (f-prod _ f-rfl)) ()
lamForm-inv (f-nu (f-prod _ (f-rwt _ _ _))) ()
lamForm-inv (f-nu (f-prod _ f-def)) ()
lamForm-inv (f-nu (f-prod _ (f-ann _ _))) ()
lamForm-inv (f-nu (f-prod _ (f-prod _ _))) ()
lamForm-inv (f-nu (f-prod _ (f-pair _ _))) ()
lamForm-inv (f-nu (f-prod _ (f-letp _ _))) ()
lamForm-inv (f-nu (f-prod _ (f-nu _))) ()
lamForm-inv (f-nu (f-prod _ (f-unf _ _ _))) ()
lamForm-inv (f-nu (f-prod _ (f-ucons _))) ()
lamForm-inv (f-nu (f-prod _ f-f32ty)) ()
lamForm-inv (f-nu (f-prod _ f-wbool)) ()
lamForm-inv (f-nu (f-prod _ (f-f32 _))) ()
lamForm-inv (f-nu (f-prod _ f-ivl)) ()
lamForm-inv (f-nu (f-prod _ f-i0)) ()
lamForm-inv (f-nu (f-prod _ f-i1)) ()
lamForm-inv (f-nu (f-prod _ (f-pathP _ _ _))) ()
lamForm-inv (f-nu (f-prod _ (f-plam _))) ()
lamForm-inv (f-nu (f-prod _ (f-papp _ _))) ()
lamForm-inv (f-nu (f-prod _ (f-coe _ _ _ _))) ()
lamForm-inv (f-nu (f-prod _ (f-hcom _ _ _ _ _ _ _))) ()
lamForm-inv (f-nu (f-prod _ (f-trunc _))) ()
lamForm-inv (f-nu (f-prod _ (f-tinc _))) ()
lamForm-inv (f-nu (f-prod _ (f-tsquash _ _ _))) ()
lamForm-inv (f-nu (f-prod _ (f-trec _ _ _ _ _))) ()
lamForm-inv (f-nu (f-prod _ (f-quot _ _))) ()
lamForm-inv (f-nu (f-prod _ (f-qcls _))) ()
lamForm-inv (f-nu (f-prod _ (f-qeq _ _ _ _))) ()
lamForm-inv (f-nu (f-prod _ (f-qsquash _ _ _))) ()
lamForm-inv (f-nu (f-prod _ (f-qind _ _ _ _ _ _ _))) ()
lamForm-inv (f-nu (f-prod _ (f-pdiscr _ _))) ()
lamForm-inv (f-unf _ _ _) ()
lamForm-inv (f-ucons _) ()
lamForm-inv f-f32ty ()
lamForm-inv f-wbool ()
lamForm-inv (f-f32 _) ()
lamForm-inv f-ivl ()
lamForm-inv f-i0 ()
lamForm-inv f-i1 ()
lamForm-inv (f-pathP _ _ _) ()
lamForm-inv (f-plam _) ()
lamForm-inv (f-papp _ _) ()
lamForm-inv (f-coe _ _ _ _) ()
lamForm-inv (f-hcom _ _ _ _ _ _ _) ()
lamForm-inv (f-trunc _) ()
lamForm-inv (f-tinc _) ()
lamForm-inv (f-tsquash _ _ _) ()
lamForm-inv (f-trec _ _ _ _ _) ()
lamForm-inv (f-quot _ _) ()
lamForm-inv (f-qcls _) ()
lamForm-inv (f-qeq _ _ _ _) ()
lamForm-inv (f-qsquash _ _ _) ()
lamForm-inv (f-qind _ _ _ _ _ _ _) ()
lamForm-inv (f-pdiscr _ _) ()

applyFam-Frag : ∀ {n} (t : Tm n) (is : List (Tm n)) → Frag t → FragL is → Frag (applyFam t is)
applyFam-Frag t [] Ft fl-[] = Ft
applyFam-Frag (lam q A b) (i ∷ is) (f-lam FA Fb) (fl-∷ Fi Fis) =
  applyFam-Frag (inst b i) is (Frag-inst Fb Fi) Fis
applyFam-Frag (var x) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (var x) i) is (f-app Ft Fi) Fis
applyFam-Frag typ (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app typ i) is (f-app Ft Fi) Fis
applyFam-Frag (pi q A B) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (pi q A B) i) is (f-app Ft Fi) Fis
applyFam-Frag (app f a) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (app f a) i) is (f-app Ft Fi) Fis
applyFam-Frag nat (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app nat i) is (f-app Ft Fi) Fis
applyFam-Frag ze (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app ze i) is (f-app Ft Fi) Fis
applyFam-Frag (su t) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (su t) i) is (f-app Ft Fi) Fis
applyFam-Frag unit (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app unit i) is (f-app Ft Fi) Fis
applyFam-Frag one (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app one i) is (f-app Ft Fi) Fis
applyFam-Frag empty (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app empty i) is (f-app Ft Fi) Fis
applyFam-Frag (dty d) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (dty d) i) is (f-app Ft Fi) Fis
applyFam-Frag (ctor d c) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (ctor d c) i) is (f-app Ft Fi) Fis
applyFam-Frag (mData e P ars bs) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (mData e P ars bs) i) is (f-app Ft Fi) Fis
applyFam-Frag (mNat e P z s) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (mNat e P z s) i) is (f-app Ft Fi) Fis
applyFam-Frag (mEmp e P) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (mEmp e P) i) is (f-app Ft Fi) Fis
applyFam-Frag (mUnit e P u) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (mUnit e P u) i) is (f-app Ft Fi) Fis
applyFam-Frag (idt A a b) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (idt A a b) i) is (f-app Ft Fi) Fis
applyFam-Frag rfl (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app rfl i) is (f-app Ft Fi) Fis
applyFam-Frag (rwt e P t) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (rwt e P t) i) is (f-app Ft Fi) Fis
applyFam-Frag (def d) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (def d) i) is (f-app Ft Fi) Fis
applyFam-Frag (ann e A) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (ann e A) i) is (f-app Ft Fi) Fis
applyFam-Frag (prod A B) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (prod A B) i) is (f-app Ft Fi) Fis
applyFam-Frag (pair a b) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (pair a b) i) is (f-app Ft Fi) Fis
applyFam-Frag (letp e t) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (letp e t) i) is (f-app Ft Fi) Fis
applyFam-Frag (nu F) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (nu F) i) is (f-app Ft Fi) Fis
applyFam-Frag (unf s f) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (unf s f) i) is (f-app Ft Fi) Fis
applyFam-Frag (ucons s) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (ucons s) i) is (f-app Ft Fi) Fis
applyFam-Frag i64 (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app i64 i) is (f-app Ft Fi) Fis
applyFam-Frag f32ty (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app f32ty i) is (f-app Ft Fi) Fis
applyFam-Frag (tensor d s) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (tensor d s) i) is (f-app Ft Fi) Fis
applyFam-Frag (addi x y) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (addi x y) i) is (f-app Ft Fi) Fis
applyFam-Frag (muli x y) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (muli x y) i) is (f-app Ft Fi) Fis
applyFam-Frag (addt x y) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (addt x y) i) is (f-app Ft Fi) Fis
applyFam-Frag (toi64 t) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (toi64 t) i) is (f-app Ft Fi) Fis
applyFam-Frag (packi x y) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (packi x y) i) is (f-app Ft Fi) Fis
applyFam-Frag (word op ts) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (word op ts) i) is (f-app Ft Fi) Fis
applyFam-Frag (f32 op ts) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (f32 op ts) i) is (f-app Ft Fi) Fis
applyFam-Frag ivl (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app ivl i) is (f-app Ft Fi) Fis
applyFam-Frag i0 (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app i0 i) is (f-app Ft Fi) Fis
applyFam-Frag i1 (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app i1 i) is (f-app Ft Fi) Fis
applyFam-Frag (pathP A a b) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (pathP A a b) i) is (f-app Ft Fi) Fis
applyFam-Frag (plam t) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (plam t) i) is (f-app Ft Fi) Fis
applyFam-Frag (papp p r) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (papp p r) i) is (f-app Ft Fi) Fis
applyFam-Frag (coe r s A e) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (coe r s A e) i) is (f-app Ft Fi) Fis
applyFam-Frag (hcom r s A x u0 u1 c) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (hcom r s A x u0 u1 c) i) is (f-app Ft Fi) Fis
applyFam-Frag (trunc A) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (trunc A) i) is (f-app Ft Fi) Fis
applyFam-Frag (tinc a) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (tinc a) i) is (f-app Ft Fi) Fis
applyFam-Frag (tsquash x y r) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (tsquash x y r) i) is (f-app Ft Fi) Fis
applyFam-Frag (trec A B h f e) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (trec A B h f e) i) is (f-app Ft Fi) Fis
applyFam-Frag (quot A R) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (quot A R) i) is (f-app Ft Fi) Fis
applyFam-Frag (qcls a) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (qcls a) i) is (f-app Ft Fi) Fis
applyFam-Frag (qeq a b rel r) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (qeq a b rel r) i) is (f-app Ft Fi) Fis
applyFam-Frag (qsquash p q r) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (qsquash p q r) i) is (f-app Ft Fi) Fis
applyFam-Frag (qind A R B h f resp e) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (qind A R B h f resp e) i) is (f-app Ft Fi) Fis
applyFam-Frag (pdiscr b p) (i ∷ is) Ft (fl-∷ Fi Fis) = applyFam-Frag (app (pdiscr b p) i) is (f-app Ft Fi) Fis

unfFam-Frag : ∀ {n} {S : Tm n} {F : Tm (suc n)} {as G fam} → Frag S → Frag F → FragL as
  → unfFam S F as ≡ ok (G , fam) → Frag G
unfFam-Frag FS FF fl-[] refl = Frag-inst FF FS
unfFam-Frag FS (f-lam {q = q} {A = A} {t = b} FA Fb) (fl-∷ Fi Fis) refl =
  applyFam-Frag (inst (lam q A b) (nu (lam q A b))) _
    (Frag-inst (f-lam FA Fb) (f-nu (f-lam FA Fb))) (fl-∷ Fi Fis)
unfFam-Frag _ f-var (fl-∷ _ _) ()
unfFam-Frag _ f-typ (fl-∷ _ _) ()
unfFam-Frag _ (f-pi _ _) (fl-∷ _ _) ()
unfFam-Frag _ (f-app _ _) (fl-∷ _ _) ()
unfFam-Frag _ f-nat (fl-∷ _ _) ()
unfFam-Frag _ f-ze (fl-∷ _ _) ()
unfFam-Frag _ (f-su _) (fl-∷ _ _) ()
unfFam-Frag _ f-unit (fl-∷ _ _) ()
unfFam-Frag _ f-one (fl-∷ _ _) ()
unfFam-Frag _ f-empty (fl-∷ _ _) ()
unfFam-Frag _ f-dty (fl-∷ _ _) ()
unfFam-Frag _ f-ctor (fl-∷ _ _) ()
unfFam-Frag _ (f-mData _ _ _) (fl-∷ _ _) ()
unfFam-Frag _ (f-mNat _ _ _ _) (fl-∷ _ _) ()
unfFam-Frag _ (f-mEmp _ _) (fl-∷ _ _) ()
unfFam-Frag _ (f-mUnit _ _ _) (fl-∷ _ _) ()
unfFam-Frag _ (f-idt _ _ _) (fl-∷ _ _) ()
unfFam-Frag _ f-rfl (fl-∷ _ _) ()
unfFam-Frag _ (f-rwt _ _ _) (fl-∷ _ _) ()
unfFam-Frag _ f-def (fl-∷ _ _) ()
unfFam-Frag _ (f-ann _ _) (fl-∷ _ _) ()
unfFam-Frag _ (f-prod _ _) (fl-∷ _ _) ()
unfFam-Frag _ (f-pair _ _) (fl-∷ _ _) ()
unfFam-Frag _ (f-letp _ _) (fl-∷ _ _) ()
unfFam-Frag _ (f-nu _) (fl-∷ _ _) ()
unfFam-Frag _ (f-unf _ _ _) (fl-∷ _ _) ()
unfFam-Frag _ (f-ucons _) (fl-∷ _ _) ()
unfFam-Frag _ f-f32ty (fl-∷ _ _) ()
unfFam-Frag _ f-wbool (fl-∷ _ _) ()
unfFam-Frag _ (f-f32 _) (fl-∷ _ _) ()
unfFam-Frag _ f-ivl (fl-∷ _ _) ()
unfFam-Frag _ f-i0 (fl-∷ _ _) ()
unfFam-Frag _ f-i1 (fl-∷ _ _) ()
unfFam-Frag _ (f-pathP _ _ _) (fl-∷ _ _) ()
unfFam-Frag _ (f-plam _) (fl-∷ _ _) ()
unfFam-Frag _ (f-papp _ _) (fl-∷ _ _) ()
unfFam-Frag _ (f-coe _ _ _ _) (fl-∷ _ _) ()
unfFam-Frag _ (f-hcom _ _ _ _ _ _ _) (fl-∷ _ _) ()
unfFam-Frag _ (f-trunc _) (fl-∷ _ _) ()
unfFam-Frag _ (f-tinc _) (fl-∷ _ _) ()
unfFam-Frag _ (f-tsquash _ _ _) (fl-∷ _ _) ()
unfFam-Frag _ (f-trec _ _ _ _ _) (fl-∷ _ _) ()
unfFam-Frag _ (f-quot _ _) (fl-∷ _ _) ()
unfFam-Frag _ (f-qcls _) (fl-∷ _ _) ()
unfFam-Frag _ (f-qeq _ _ _ _) (fl-∷ _ _) ()
unfFam-Frag _ (f-qsquash _ _ _) (fl-∷ _ _) ()
unfFam-Frag _ (f-qind _ _ _ _ _ _ _) (fl-∷ _ _) ()
unfFam-Frag _ (f-pdiscr _ _) (fl-∷ _ _) ()

unspine-go-Frag : ∀ {n} (t : Tm n) (acc : List (Tm n)) → Frag t → FragL acc
  → ∃ λ h → ∃ λ as → unspine-go t acc ≡ (h , as) × Frag h × FragL as
unspine-go-Frag (app f a) acc (f-app Ff Fa) Facc with unspine-go-Frag f (a ∷ acc) Ff (fl-∷ Fa Facc)
... | h , as , eq , Fh , Fas = h , as , eq , Fh , Fas
unspine-go-Frag (var x) acc Ft Facc = var x , acc , refl , Ft , Facc
unspine-go-Frag typ acc Ft Facc = typ , acc , refl , Ft , Facc
unspine-go-Frag (pi q A B) acc Ft Facc = pi q A B , acc , refl , Ft , Facc
unspine-go-Frag (lam q A t) acc Ft Facc = lam q A t , acc , refl , Ft , Facc
unspine-go-Frag nat acc Ft Facc = nat , acc , refl , Ft , Facc
unspine-go-Frag ze acc Ft Facc = ze , acc , refl , Ft , Facc
unspine-go-Frag (su t) acc Ft Facc = su t , acc , refl , Ft , Facc
unspine-go-Frag unit acc Ft Facc = unit , acc , refl , Ft , Facc
unspine-go-Frag one acc Ft Facc = one , acc , refl , Ft , Facc
unspine-go-Frag empty acc Ft Facc = empty , acc , refl , Ft , Facc
unspine-go-Frag (dty d) acc Ft Facc = dty d , acc , refl , Ft , Facc
unspine-go-Frag (ctor d c) acc Ft Facc = ctor d c , acc , refl , Ft , Facc
unspine-go-Frag (mData e P ars bs) acc Ft Facc = mData e P ars bs , acc , refl , Ft , Facc
unspine-go-Frag (mNat e P z s) acc Ft Facc = mNat e P z s , acc , refl , Ft , Facc
unspine-go-Frag (mEmp e P) acc Ft Facc = mEmp e P , acc , refl , Ft , Facc
unspine-go-Frag (mUnit e P u) acc Ft Facc = mUnit e P u , acc , refl , Ft , Facc
unspine-go-Frag (idt A a b) acc Ft Facc = idt A a b , acc , refl , Ft , Facc
unspine-go-Frag rfl acc Ft Facc = rfl , acc , refl , Ft , Facc
unspine-go-Frag (rwt e P t) acc Ft Facc = rwt e P t , acc , refl , Ft , Facc
unspine-go-Frag (def d) acc Ft Facc = def d , acc , refl , Ft , Facc
unspine-go-Frag (ann e A) acc Ft Facc = ann e A , acc , refl , Ft , Facc
unspine-go-Frag (prod A B) acc Ft Facc = prod A B , acc , refl , Ft , Facc
unspine-go-Frag (pair a b) acc Ft Facc = pair a b , acc , refl , Ft , Facc
unspine-go-Frag (letp e t) acc Ft Facc = letp e t , acc , refl , Ft , Facc
unspine-go-Frag (nu F) acc Ft Facc = nu F , acc , refl , Ft , Facc
unspine-go-Frag (unf s f) acc Ft Facc = unf s f , acc , refl , Ft , Facc
unspine-go-Frag (ucons s) acc Ft Facc = ucons s , acc , refl , Ft , Facc
unspine-go-Frag i64 acc Ft Facc = i64 , acc , refl , Ft , Facc
unspine-go-Frag f32ty acc Ft Facc = f32ty , acc , refl , Ft , Facc
unspine-go-Frag (tensor d s) acc Ft Facc = tensor d s , acc , refl , Ft , Facc
unspine-go-Frag (addi x y) acc Ft Facc = addi x y , acc , refl , Ft , Facc
unspine-go-Frag (muli x y) acc Ft Facc = muli x y , acc , refl , Ft , Facc
unspine-go-Frag (addt x y) acc Ft Facc = addt x y , acc , refl , Ft , Facc
unspine-go-Frag (toi64 t) acc Ft Facc = toi64 t , acc , refl , Ft , Facc
unspine-go-Frag (packi x y) acc Ft Facc = packi x y , acc , refl , Ft , Facc
unspine-go-Frag (word op ts) acc Ft Facc = word op ts , acc , refl , Ft , Facc
unspine-go-Frag (f32 op ts) acc Ft Facc = f32 op ts , acc , refl , Ft , Facc
unspine-go-Frag ivl acc Ft Facc = ivl , acc , refl , Ft , Facc
unspine-go-Frag i0 acc Ft Facc = i0 , acc , refl , Ft , Facc
unspine-go-Frag i1 acc Ft Facc = i1 , acc , refl , Ft , Facc
unspine-go-Frag (pathP A a b) acc Ft Facc = pathP A a b , acc , refl , Ft , Facc
unspine-go-Frag (plam t) acc Ft Facc = plam t , acc , refl , Ft , Facc
unspine-go-Frag (papp p r) acc Ft Facc = papp p r , acc , refl , Ft , Facc
unspine-go-Frag (coe r s A e) acc Ft Facc = coe r s A e , acc , refl , Ft , Facc
unspine-go-Frag (hcom r s A x u0 u1 c) acc Ft Facc = hcom r s A x u0 u1 c , acc , refl , Ft , Facc
unspine-go-Frag (trunc A) acc Ft Facc = trunc A , acc , refl , Ft , Facc
unspine-go-Frag (tinc a) acc Ft Facc = tinc a , acc , refl , Ft , Facc
unspine-go-Frag (tsquash x y r) acc Ft Facc = tsquash x y r , acc , refl , Ft , Facc
unspine-go-Frag (trec A B h f e) acc Ft Facc = trec A B h f e , acc , refl , Ft , Facc
unspine-go-Frag (quot A R) acc Ft Facc = quot A R , acc , refl , Ft , Facc
unspine-go-Frag (qcls a) acc Ft Facc = qcls a , acc , refl , Ft , Facc
unspine-go-Frag (qeq a b rel r) acc Ft Facc = qeq a b rel r , acc , refl , Ft , Facc
unspine-go-Frag (qsquash p q r) acc Ft Facc = qsquash p q r , acc , refl , Ft , Facc
unspine-go-Frag (qind A R B h f resp e) acc Ft Facc = qind A R B h f resp e , acc , refl , Ft , Facc
unspine-go-Frag (pdiscr b p) acc Ft Facc = pdiscr b p , acc , refl , Ft , Facc

unspine-Frag : ∀ {n} (t : Tm n) → Frag t
  → ∃ λ h → ∃ λ as → unspine t ≡ (h , as) × Frag h × FragL as
unspine-Frag t Ft with unspine-go-Frag t [] Ft fl-[]
... | h , as , eq , Fh , Fas = h , as , eq , Fh , Fas

unfSpine-Frag : ∀ {n} {S h : Tm n} {as G fam} → Frag S → Frag h → FragL as
  → unfSpine S (h , as) ≡ ok (G , fam) → Frag G
unfSpine-Frag FS (f-nu FF) Fas eq = unfFam-Frag FS FF Fas eq
unfSpine-Frag _ f-var _ ()
unfSpine-Frag _ f-typ _ ()
unfSpine-Frag _ (f-pi _ _) _ ()
unfSpine-Frag _ (f-lam _ _) _ ()
unfSpine-Frag _ (f-app _ _) _ ()
unfSpine-Frag _ f-nat _ ()
unfSpine-Frag _ f-ze _ ()
unfSpine-Frag _ (f-su _) _ ()
unfSpine-Frag _ f-unit _ ()
unfSpine-Frag _ f-one _ ()
unfSpine-Frag _ f-empty _ ()
unfSpine-Frag _ f-dty _ ()
unfSpine-Frag _ f-ctor _ ()
unfSpine-Frag _ (f-mData _ _ _) _ ()
unfSpine-Frag _ (f-mNat _ _ _ _) _ ()
unfSpine-Frag _ (f-mEmp _ _) _ ()
unfSpine-Frag _ (f-mUnit _ _ _) _ ()
unfSpine-Frag _ (f-idt _ _ _) _ ()
unfSpine-Frag _ f-rfl _ ()
unfSpine-Frag _ (f-rwt _ _ _) _ ()
unfSpine-Frag _ f-def _ ()
unfSpine-Frag _ (f-ann _ _) _ ()
unfSpine-Frag _ (f-prod _ _) _ ()
unfSpine-Frag _ (f-pair _ _) _ ()
unfSpine-Frag _ (f-letp _ _) _ ()
unfSpine-Frag _ (f-unf _ _ _) _ ()
unfSpine-Frag _ (f-ucons _) _ ()
unfSpine-Frag _ f-f32ty _ ()
unfSpine-Frag _ f-wbool _ ()
unfSpine-Frag _ (f-f32 _) _ ()
unfSpine-Frag _ f-ivl _ ()
unfSpine-Frag _ f-i0 _ ()
unfSpine-Frag _ f-i1 _ ()
unfSpine-Frag _ (f-pathP _ _ _) _ ()
unfSpine-Frag _ (f-plam _) _ ()
unfSpine-Frag _ (f-papp _ _) _ ()
unfSpine-Frag _ (f-coe _ _ _ _) _ ()
unfSpine-Frag _ (f-hcom _ _ _ _ _ _ _) _ ()
unfSpine-Frag _ (f-trunc _) _ ()
unfSpine-Frag _ (f-tinc _) _ ()
unfSpine-Frag _ (f-tsquash _ _ _) _ ()
unfSpine-Frag _ (f-trec _ _ _ _ _) _ ()
unfSpine-Frag _ (f-quot _ _) _ ()
unfSpine-Frag _ (f-qcls _) _ ()
unfSpine-Frag _ (f-qeq _ _ _ _) _ ()
unfSpine-Frag _ (f-qsquash _ _ _) _ ()
unfSpine-Frag _ (f-qind _ _ _ _ _ _ _) _ ()
unfSpine-Frag _ (f-pdiscr _ _) _ ()

unfStepOf-Frag : ∀ {n} (S T : Tm n) {G fam} → Frag S → Frag T
  → unfStepOf S T ≡ ok (G , fam) → Frag G
unfStepOf-Frag S (nu F) FS (f-nu FF) refl = Frag-inst FF FS
unfStepOf-Frag S (var x) FS Ft eq with unspine-Frag (var x) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S typ FS Ft eq with unspine-Frag typ Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (pi q A B) FS Ft eq with unspine-Frag (pi q A B) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (lam q A t) FS Ft eq with unspine-Frag (lam q A t) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (app f a) FS Ft eq with unspine-Frag (app f a) Ft
... | h , as , eq′ , Fh , Fas rewrite eq′ = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S nat FS Ft eq with unspine-Frag nat Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S ze FS Ft eq with unspine-Frag ze Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (su t) FS Ft eq with unspine-Frag (su t) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S unit FS Ft eq with unspine-Frag unit Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S one FS Ft eq with unspine-Frag one Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S empty FS Ft eq with unspine-Frag empty Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (dty d) FS Ft eq with unspine-Frag (dty d) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (ctor d c) FS Ft eq with unspine-Frag (ctor d c) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (mData e P ars bs) FS Ft eq with unspine-Frag (mData e P ars bs) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (mNat e P z s) FS Ft eq with unspine-Frag (mNat e P z s) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (mEmp e P) FS Ft eq with unspine-Frag (mEmp e P) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (mUnit e P u) FS Ft eq with unspine-Frag (mUnit e P u) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (idt A a b) FS Ft eq with unspine-Frag (idt A a b) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S rfl FS Ft eq with unspine-Frag rfl Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (rwt e P t) FS Ft eq with unspine-Frag (rwt e P t) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (def d) FS Ft eq with unspine-Frag (def d) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (ann e A) FS Ft eq with unspine-Frag (ann e A) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (prod A B) FS Ft eq with unspine-Frag (prod A B) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (pair a b) FS Ft eq with unspine-Frag (pair a b) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (letp e t) FS Ft eq with unspine-Frag (letp e t) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (unf s f) FS Ft eq with unspine-Frag (unf s f) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (ucons s) FS Ft eq with unspine-Frag (ucons s) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S i64 FS Ft eq with unspine-Frag i64 Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S f32ty FS Ft eq with unspine-Frag f32ty Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (tensor d s) FS Ft eq with unspine-Frag (tensor d s) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (addi x y) FS Ft eq with unspine-Frag (addi x y) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (muli x y) FS Ft eq with unspine-Frag (muli x y) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (addt x y) FS Ft eq with unspine-Frag (addt x y) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (toi64 t) FS Ft eq with unspine-Frag (toi64 t) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (packi x y) FS Ft eq with unspine-Frag (packi x y) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (word op ts) FS Ft eq with unspine-Frag (word op ts) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (f32 op ts) FS Ft eq with unspine-Frag (f32 op ts) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S ivl FS Ft eq with unspine-Frag ivl Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S i0 FS Ft eq with unspine-Frag i0 Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S i1 FS Ft eq with unspine-Frag i1 Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (pathP A a b) FS Ft eq with unspine-Frag (pathP A a b) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (plam t) FS Ft eq with unspine-Frag (plam t) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (papp p r) FS Ft eq with unspine-Frag (papp p r) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (coe r s A e) FS Ft eq with unspine-Frag (coe r s A e) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (hcom r s A x u0 u1 c) FS Ft eq with unspine-Frag (hcom r s A x u0 u1 c) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (trunc A) FS Ft eq with unspine-Frag (trunc A) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (tinc a) FS Ft eq with unspine-Frag (tinc a) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (tsquash x y r) FS Ft eq with unspine-Frag (tsquash x y r) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (trec A B h f e) FS Ft eq with unspine-Frag (trec A B h f e) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (quot A R) FS Ft eq with unspine-Frag (quot A R) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (qcls a) FS Ft eq with unspine-Frag (qcls a) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (qeq a b rel r) FS Ft eq with unspine-Frag (qeq a b rel r) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (qsquash p q r) FS Ft eq with unspine-Frag (qsquash p q r) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (qind A R B h f resp e) FS Ft eq with unspine-Frag (qind A R B h f resp e) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq
unfStepOf-Frag S (pdiscr b p) FS Ft eq with unspine-Frag (pdiscr b p) Ft
... | h , as , refl , Fh , Fas = unfSpine-Frag FS Fh Fas eq

-- famGoalSpine succeeds only for ν (λ …) applied to at least one index.
-- That goal is the instantiated family body, which stays in the fragment.
famGoalSpine-Frag : ∀ {n} {h : Tm n} {as G}
  → Frag h → FragL as
  → famGoalSpine (h , as) ≡ ok G
  → Frag G
famGoalSpine-Frag _ fl-[] eq = ⊥-elim (fail≢ok eq)
famGoalSpine-Frag (f-nu (f-lam {q = q} {A = A} {t = b} FA Fb)) (fl-∷ Fi Fis) refl =
  applyFam-Frag (inst (lam q A b) (nu (lam q A b))) _
    (Frag-inst (f-lam FA Fb) (f-nu (f-lam FA Fb))) (fl-∷ Fi Fis)
famGoalSpine-Frag (f-nu f-var) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu f-typ) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-pi _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-app _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu f-nat) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu f-ze) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-su _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu f-unit) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu f-one) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu f-empty) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu f-dty) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu f-ctor) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-mData _ _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-mNat _ _ _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-mEmp _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-mUnit _ _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-idt _ _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu f-rfl) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-rwt _ _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu f-def) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-ann _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-prod _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-pair _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-letp _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-nu _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-unf _ _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-ucons _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu f-f32ty) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu f-wbool) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-f32 _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu f-ivl) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu f-i0) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu f-i1) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-pathP _ _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-plam _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-papp _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-coe _ _ _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-hcom _ _ _ _ _ _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-trunc _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-tinc _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-tsquash _ _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-trec _ _ _ _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-quot _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-qcls _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-qeq _ _ _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-qsquash _ _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-qind _ _ _ _ _ _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag (f-nu (f-pdiscr _ _)) (fl-∷ _ _) ()
famGoalSpine-Frag f-var (fl-∷ _ _) ()
famGoalSpine-Frag f-typ (fl-∷ _ _) ()
famGoalSpine-Frag (f-pi _ _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-lam _ _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-app _ _) (fl-∷ _ _) ()
famGoalSpine-Frag f-nat (fl-∷ _ _) ()
famGoalSpine-Frag f-ze (fl-∷ _ _) ()
famGoalSpine-Frag (f-su _) (fl-∷ _ _) ()
famGoalSpine-Frag f-unit (fl-∷ _ _) ()
famGoalSpine-Frag f-one (fl-∷ _ _) ()
famGoalSpine-Frag f-empty (fl-∷ _ _) ()
famGoalSpine-Frag f-dty (fl-∷ _ _) ()
famGoalSpine-Frag f-ctor (fl-∷ _ _) ()
famGoalSpine-Frag (f-mData _ _ _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-mNat _ _ _ _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-mEmp _ _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-mUnit _ _ _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-idt _ _ _) (fl-∷ _ _) ()
famGoalSpine-Frag f-rfl (fl-∷ _ _) ()
famGoalSpine-Frag (f-rwt _ _ _) (fl-∷ _ _) ()
famGoalSpine-Frag f-def (fl-∷ _ _) ()
famGoalSpine-Frag (f-ann _ _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-prod _ _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-pair _ _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-letp _ _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-unf _ _ _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-ucons _) (fl-∷ _ _) ()
famGoalSpine-Frag f-f32ty (fl-∷ _ _) ()
famGoalSpine-Frag f-wbool (fl-∷ _ _) ()
famGoalSpine-Frag (f-f32 _) (fl-∷ _ _) ()
famGoalSpine-Frag f-ivl (fl-∷ _ _) ()
famGoalSpine-Frag f-i0 (fl-∷ _ _) ()
famGoalSpine-Frag f-i1 (fl-∷ _ _) ()
famGoalSpine-Frag (f-pathP _ _ _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-plam _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-papp _ _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-coe _ _ _ _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-hcom _ _ _ _ _ _ _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-trunc _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-tinc _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-tsquash _ _ _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-trec _ _ _ _ _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-quot _ _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-qcls _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-qeq _ _ _ _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-qsquash _ _ _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-qind _ _ _ _ _ _ _) (fl-∷ _ _) ()
famGoalSpine-Frag (f-pdiscr _ _) (fl-∷ _ _) ()

famGoalOf-Frag : ∀ {n} {T G : Tm n} → Frag T → famGoalOf T ≡ ok G → Frag G
famGoalOf-Frag {T = app f a} Ft eq with unspine-Frag (app f a) Ft
... | h , as , ue , Fh , Fas rewrite ue = famGoalSpine-Frag Fh Fas eq
famGoalOf-Frag {T = var _} _ ()
famGoalOf-Frag {T = typ} _ ()
famGoalOf-Frag {T = pi _ _ _} _ ()
famGoalOf-Frag {T = lam _ _ _} _ ()
famGoalOf-Frag {T = nat} _ ()
famGoalOf-Frag {T = ze} _ ()
famGoalOf-Frag {T = su _} _ ()
famGoalOf-Frag {T = unit} _ ()
famGoalOf-Frag {T = one} _ ()
famGoalOf-Frag {T = empty} _ ()
famGoalOf-Frag {T = dty _} _ ()
famGoalOf-Frag {T = ctor _ _} _ ()
famGoalOf-Frag {T = mData _ _ _ _} _ ()
famGoalOf-Frag {T = mNat _ _ _ _} _ ()
famGoalOf-Frag {T = mEmp _ _} _ ()
famGoalOf-Frag {T = mUnit _ _ _} _ ()
famGoalOf-Frag {T = idt _ _ _} _ ()
famGoalOf-Frag {T = rfl} _ ()
famGoalOf-Frag {T = rwt _ _ _} _ ()
famGoalOf-Frag {T = def _} _ ()
famGoalOf-Frag {T = ann _ _} _ ()
famGoalOf-Frag {T = prod _ _} _ ()
famGoalOf-Frag {T = pair _ _} _ ()
famGoalOf-Frag {T = letp _ _} _ ()
famGoalOf-Frag {T = nu _} _ ()
famGoalOf-Frag {T = unf _ _} _ ()
famGoalOf-Frag {T = ucons _} _ ()
famGoalOf-Frag {T = i64} _ ()
famGoalOf-Frag {T = f32ty} _ ()
famGoalOf-Frag {T = tensor _ _} _ ()
famGoalOf-Frag {T = addi _ _} _ ()
famGoalOf-Frag {T = muli _ _} _ ()
famGoalOf-Frag {T = addt _ _} _ ()
famGoalOf-Frag {T = toi64 _} _ ()
famGoalOf-Frag {T = packi _ _} _ ()
famGoalOf-Frag {T = word _ _} _ ()
famGoalOf-Frag {T = f32 _ _} _ ()
famGoalOf-Frag {T = ivl} _ ()
famGoalOf-Frag {T = i0} _ ()
famGoalOf-Frag {T = i1} _ ()
famGoalOf-Frag {T = pathP _ _ _} _ ()
famGoalOf-Frag {T = plam _} _ ()
famGoalOf-Frag {T = papp _ _} _ ()
famGoalOf-Frag {T = coe _ _ _ _} _ ()
famGoalOf-Frag {T = hcom _ _ _ _ _ _ _} _ ()
famGoalOf-Frag {T = trunc _} _ ()
famGoalOf-Frag {T = tinc _} _ ()
famGoalOf-Frag {T = tsquash _ _ _} _ ()
famGoalOf-Frag {T = trec _ _ _ _ _} _ ()
famGoalOf-Frag {T = quot _ _} _ ()
famGoalOf-Frag {T = qcls _} _ ()
famGoalOf-Frag {T = qeq _ _ _ _} _ ()
famGoalOf-Frag {T = qsquash _ _ _} _ ()
famGoalOf-Frag {T = qind _ _ _ _ _ _ _} _ ()
famGoalOf-Frag {T = pdiscr _ _} _ ()

-- hd: the term is inferred as the head of an application spine (Check
-- then skips the descent tests, which have no bearing on ⊢); infer is
-- infer′ … false.
-- The uses of a constructor argument (Check.fieldUses): a + field that
-- is Data is args-snoc, a copyable one is args-snoc-copy.
fieldUses-sound : ∀ k σ {n} {Γ : Ctx n} {m q A B a as T R au fu uses} → FragSig σ → Frag A
  → σ , Γ ⊢[ m ] T ▹ as ⇝ R ⊣ fu
  → σ ⊢[ spec ] R ≈ pi q A B
  → σ , Γ ⊢[ fieldMode q m ] a ⇐ A ⊣ au
  → fieldUses k σ q m A au fu ≡ ok uses
  → σ , Γ ⊢[ m ] T ▹ (as ++ (a ∷ [])) ⇝ inst B a ⊣ uses
fieldUses-sound k σ {q = affine} fs FA Ar c Da eq = args-snoc Ar c tt Da eq
fieldUses-sound k σ {q = erased} fs FA Ar c Da eq = args-snoc Ar c tt Da eq
fieldUses-sound k σ {q = reuse} {A = A} fs FA Ar c Da eq with isData k σ A in deq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok true = args-snoc Ar c (isData-sound k σ fs FA deq) Da eq
... | ok false with isCopy k σ A in ceq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok false = ⊥-elim (fail≢ok eq)
...   | ok true = args-snoc-copy Ar c (isCopy-sound k σ fs FA ceq) Da eq

-- Map Chk and Inf to the copies Muro.Soundness.F32 uses, so that
-- module never imports this one.
argChk : ∀ {σ n} {Γ : Ctx n} {m e A u}
  → Chk {σ} Γ m e A u → ArgChk {σ} Γ m e A u
argChk (chk D)  = arg-ok D
argChk (chk′ _) = arg-bad
argChk miss     = arg-bad

f32Ans : ∀ {σ n} {Γ : Ctx n} {m e A u}
  → F32Ans {σ} Γ m e A u → Inf {σ} Γ m e A u
f32Ans (f32-yes FA D) = inf FA D ≈-refl ivl-same
f32Ans f32-no           = miss

cubAns : ∀ {σ n} {Γ : Ctx n} {m e A u}
  → CubAns {σ} Γ m e A u → Inf {σ} Γ m e A u
cubAns (cub-yes FA D) = inf FA D ≈-refl ivl-same
cubAns cub-no         = miss

-- Split a successful bind without unfolding the checker. The scrutinee
-- stays a parameter, so a neutral convGo is not reduced.
peelOk : ∀ {A B : Set} {x : B} (r : Result A) (p : Result B)
  → (r >> p) ≡ ok x
  → (∃ λ y → r ≡ ok y) × (p ≡ ok x)
peelOk (ok y) _ eq = (y , refl) , eq
peelOk (fail _) _ ()

bindOk : ∀ {A B : Set} {x : B} (r : Result A) (f : A → Result B)
  → (r >>= f) ≡ ok x
  → ∃ λ a → (r ≡ ok a) × (f a ≡ ok x)
bindOk (ok a) _ eq = a , refl , eq
bindOk (fail _) _ ()

-- A bare nullary constructor, once lookup has succeeded. The equation is
-- only the conversion and the ok pair, so the split stays off infer′.
ctorInf : ∀ {σ n} {Γ : Ctx n} {m i j A u} k (G : GoodSig σ) d c
  → lookupData σ i ≡ ok d
  → nparams d ≡ 0
  → nidxs d ≡ 0
  → lookupCtor d j ≡ ok c
  → (convGo k σ [] (closed {n} (Ctor.ctype c)) (dty i) >> ok (dty i , u0s)) ≡ ok (A , u)
  → Inf {σ} Γ m (ctor i j) A u
ctorInf {σ} {n} {Γ} {m} {i} {j} {A} {u} k G d c lk np ni kc eq =
  finish (peelOk (convGo k σ [] (closed {n} (Ctor.ctype c)) (dty i)) (ok (dty i , u0s)) eq)
  where
    body : convGo k σ [] (closed {n} (Ctor.ctype c)) (dty i) ≡ ok tt
      → (dty i , u0s) ≡ (A , u)
      → Inf {σ} Γ m (ctor i j) A u
    finish : (∃ λ y → convGo k σ [] (closed {n} (Ctor.ctype c)) (dty i) ≡ ok y)
           × (ok (dty i , u0s) ≡ ok (A , u))
           → Inf {σ} Γ m (ctor i j) A u
    body cv refl =
      inf f-dty
        (⇒-ctor lk np ni kc
          (convGo-sound k σ [] (GoodSig.frag G)
            (Frag-closed (FragCtors-lookup (proj₂ (FragSig.datas (GoodSig.frag G) i d lk)) kc))
            f-dty cv))
        ≈-refl ivl-same
    finish ((tt , cv) , e2) = body cv (ok-inj e2)

-- checkTy of that constructor is conversion of the data type with Type.
-- Those two heads do not convert, so an ok answer is empty.
ctorNotType : ∀ {σ n i} k (fs : FragSig σ) (c : Ctor)
  → ((convGo k σ [] (closed {n} (Ctor.ctype c)) (dty i) >> ok (dty i , u0s))
      >>= (λ (T , _) → convGo k σ [] T typ)) ≡ ok tt
  → ⊥
ctorNotType {σ} {n} {i} k fs c eq =
  step (bindOk (convGo k σ [] (closed {n} (Ctor.ctype c)) (dty i) >> ok (dty i , u0s))
               (λ (T , _) → convGo k σ [] T typ) eq)
  where
    inner = convGo k σ [] (closed {n} (Ctor.ctype c)) (dty i)
    step3 : ∀ {p : Tm n × UseVec n}
      → (λ (T , _) → convGo k σ [] T typ) p ≡ ok tt
      → ok (dty i , u0s) ≡ ok p
      → ⊥
    step2 : ∀ {p : Tm n × UseVec n}
      → (λ (T , _) → convGo k σ [] T typ) p ≡ ok tt
      → (∃ λ y → inner ≡ ok y) × (ok (dty i , u0s) ≡ ok p)
      → ⊥
    step : (∃ λ p → (inner >> ok (dty i , u0s)) ≡ ok p
                × ((λ (T , _) → convGo k σ [] T typ) p ≡ ok tt))
         → ⊥
    step3 feq refl =
      ≈-Spine-shape dh-dty sp-[] h-typ
        (convGo-sound k σ [] fs f-dty f-typ feq)
    step2 feq ((tt , _) , e2) = step3 feq e2
    step (p , rp , feq) = step2 {p} feq (peelOk inner (ok (dty i , u0s)) rp)

infer-sound : ∀ k σ {n} (rs : RecSt n) {Γ : Ctx n} m hd {e A u} → GoodSig σ → FragCtx Γ → Frag e
  → infer′ k σ rs Γ e m hd ≡ ok (A , u)
  → Inf {σ} Γ m e A u
check′-sound : ∀ k σ {n} (rs : RecSt n) {Γ : Ctx n} m {e A u} → GoodSig σ → FragCtx Γ → Frag e → Frag A
  → check′ k σ rs Γ m e A ≡ ok u → Chk {σ} Γ m e A u
check-sound : ∀ k σ {n} (rs : RecSt n) {Γ : Ctx n} m {e A u} → GoodSig σ → FragCtx Γ → Frag e → Frag A
  → check k σ rs Γ m e A ≡ ok u → Chk {σ} Γ m e A u
data TyR (σ : Sig) {n} (Γ : Ctx n) (A : Tm n) : Set where
  ty : σ , Γ ⊢ A wf → TyR σ Γ A
  ty-miss : TyR σ Γ A

checkTy-sound : ∀ k σ {n} (rs : RecSt n) {Γ : Ctx n} {A} → GoodSig σ → FragCtx Γ → Frag A
  → checkTy k σ rs Γ A ≡ ok tt → TyR σ Γ A
checkTy-el : ∀ k σ {n} (rs : RecSt n) {Γ : Ctx n} {A T u} → GoodSig σ → FragCtx Γ → Frag A
  → infer k σ rs Γ spec A ≡ ok (T , u) → conv k σ T typ ≡ ok tt → TyR σ Γ A
checkLam-sound : ∀ k σ {n} (rs : RecSt n) {Γ : Ctx n} m {e T u} → GoodSig σ → FragCtx Γ → Frag e → Frag T
  → (r : Result (Qty × Tm n × Tm (suc n))) → viewPi k σ T ≡ r
  → checkLam k σ rs Γ m e T r ≡ ok u → Chk {σ} Γ m e T u
checkAgainst-sound : ∀ k σ {n} (rs : RecSt n) {Γ : Ctx n} m {e A u} → GoodSig σ → FragCtx Γ → Frag e → Frag A
  → checkAgainst k σ rs Γ m e A (viewData k σ A) (ctorSpine e) ≡ ok u
  → Chk {σ} Γ m e A u
inferConv-sound : ∀ k σ {n} (rs : RecSt n) {Γ : Ctx n} m {e A u} → GoodSig σ → FragCtx Γ → Frag e → Frag A
  → inferConv k σ rs Γ m e A ≡ ok u
  → Chk {σ} Γ m e A u
-- a constructor spine from its head: the head is a constructor of di,
-- and the arguments so far follow the constructor's telescope
inferCtorSpine-sound : ∀ k σ {n} (rs : RecSt n) {Γ : Ctx n} m {di ps e R u d} → GoodSig σ → FragCtx Γ
  → Frag e → FragL ps → lookupData σ di ≡ ok d
  → inferCtorSpine k σ rs Γ m di ps e ≡ ok (R , u)
  → Maybe (∃ λ as → ∃ λ ci → ∃ λ c → ∃ λ T
    → Spine (ctor di ci) as e × (lookupCtor d ci ≡ ok c)
    × InstParams σ (closed (Ctor.ctype c)) ps T
    × (σ , Γ ⊢[ m ] T ▹ as ⇝ R ⊣ u) × Frag R × Tel di (nparams d + nidxs d) R)
checkCtorApp-sound : ∀ k σ {n} (rs : RecSt n) {Γ : Ctx n} m {di ps e X u d} → GoodSig σ → FragCtx Γ
  → Frag e → FragL ps → Frag X → lookupData σ di ≡ ok d
  → checkCtorApp k σ rs Γ m di ps e X ≡ ok u
  → Maybe (∃ λ as → ∃ λ ci → ∃ λ c → ∃ λ T → ∃ λ R
    → Spine (ctor di ci) as e × (lookupCtor d ci ≡ ok c)
    × InstParams σ (closed (Ctor.ctype c)) ps T
    × (σ , Γ ⊢[ m ] T ▹ as ⇝ R ⊣ u) × (σ ⊢[ spec ] R ≈ X))
checkBr-sound : ∀ k σ {n} (rs : RecSt n) {Γ : Ctx n} m di ci sm {np ar ty br q D P args u} → GoodSig σ → FragCtx Γ
  → Frag ty → Frag br → Frag D → Frag P → (P ≡ ivl → ⊥) → FragL args → Tel di ar ty → nparamsOf σ di ≡ np
  → checkBr k σ rs Γ m di ci sm ty br (lam q D P) args ≡ ok u
  → Maybe (∃ λ X → BrTy σ di ci np ty P args X × (σ , Γ ⊢[ m ] br ⇐ X ⊣ u))
checkBrPi-sound : ∀ k σ {n} (rs : RecSt n) {Γ : Ctx n} m di ci sm {np ar q A B br q′ D P args u} → GoodSig σ → FragCtx Γ
  → Frag A → Frag B → Frag br → Frag D → Frag P → (P ≡ ivl → ⊥) → FragL args → Tel di ar B → nparamsOf σ di ≡ np
  → checkBrPi k σ rs Γ m di ci sm q A B br (lam q′ D P) args ≡ ok u
  → Maybe (∃ λ X → BrTy σ di ci np (pi q A B) P args X × (σ , Γ ⊢[ m ] br ⇐ X ⊣ u))
checkBranches-sound : ∀ k σ {n} (rs : RecSt n) {Γ : Ctx n} m di sm {np ar params is q D P ci cs bs u} → GoodSig σ → FragCtx Γ
  → FragL params → FragL is → Frag D → Frag P → (P ≡ ivl → ⊥) → FragL bs → CtorsOk di ar cs → nparamsOf σ di ≡ np → length params ≡ np
  → checkBranches k σ rs Γ m di sm params is (lam q D P) ci cs bs ≡ ok u
  → Maybe (σ , Γ ⊢[ m ] bs brs⟨ di , params , is , P , ci ⟩ cs ⊣ u)
-- the motive: over the scrutinee when the data type has no indices,
-- otherwise over the indices and the scrutinee (Judgement.MotiveOk)
checkMotive-sound : ∀ k σ {n} (rs : RecSt n) {Γ : Ctx n} {di ixs params P} → GoodSig σ → FragCtx Γ
  → FragL params → Frag P → FragIdxs ixs
  → checkMotive k σ rs Γ di ixs params P ≡ ok tt
  → Maybe (MotiveOk σ Γ di params ixs P)
bdryPapp-sound : ∀ k σ {m n} {Γ′ : Ctx m} {Δ : Ctx n} {τ : Fin m → Tm n}
  {p₀ r₀ : Tm m} {p′ r′ : Tm n}
  → GoodSig σ → FragCtx Γ′ → FragS τ → SubOk σ Γ′ Δ τ
  → Frag p₀ → Frag p′ → Frag r′
  → σ , Δ ⊢ sub τ p₀ ≈ᵇ p′
  → σ , Δ ⊢ sub τ r₀ ≈ᵇ r′
  → (w : Result (Tm n)) → (v : IEndView w) → whnf k σ r′ ≡ w
  → Maybe ((σ , Δ ⊢ papp (sub τ p₀) (sub τ r₀) ≈ᵇ bdryPapp k σ Γ′ τ p₀ p′ r′ w v)
         × Frag (bdryPapp k σ Γ′ τ p₀ p′ r′ w v))
bdry-sound : ∀ k σ {m n} {Γ′ : Ctx m} {Δ : Ctx n} {τ : Fin m → Tm n} {u : Tm m}
  → GoodSig σ → FragCtx Γ′ → FragS τ → SubOk σ Γ′ Δ τ → Frag u
  → Maybe ((σ , Δ ⊢ sub τ u ≈ᵇ bdry k σ Γ′ τ u) × Frag (bdry k σ Γ′ τ u))
bdryList-sound : ∀ k σ {m n} {Γ′ : Ctx m} {Δ : Ctx n} {τ : Fin m → Tm n} {us : List (Tm m)}
  → GoodSig σ → FragCtx Γ′ → FragS τ → SubOk σ Γ′ Δ τ → FragL us
  → Maybe ((σ , Δ ⊢ subList τ us ≈ᵇL bdryList k σ Γ′ τ us) × FragL (bdryList k σ Γ′ τ us))
allKanEnds : ∀ k σ {n} (rs : RecSt n) {Δ : Ctx n} m {A}
  → GoodSig σ → FragCtx Δ → (FA : Frag A)
  → AllKanEnds {σ} k m rs Δ FA

------------------------------------------------------------------------
-- inferConv: infer then convert (Check's default for ⇐).
------------------------------------------------------------------------

inferConv-sound k σ rs {Γ = Γ} m {e} {A} G FΓ Fe FA eq with infer k σ rs Γ m e in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (B , u′) with conv k σ B A in ceq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok tt with ok-inj eq
...     | refl with infer-sound k σ rs m false G FΓ Fe ieq
...       | inf FB D c _ = chk (⇐-conv D (≈-trans c (conv-sound k σ (GoodSig.frag G) FB FA ceq)))
...       | inf′ D = chk′ (⇐-conv D ≈-refl)
...       | miss = miss

------------------------------------------------------------------------
-- infer
------------------------------------------------------------------------

-- var
infer-sound k σ rs {Γ = Γ} run hd G FΓ (f-var {x = x}) eq with qtyOf Γ x in qyeq
... | erased = ⊥-elim (fail≢ok eq)
... | affine with isRunType k σ (typOf Γ x)
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok false = ⊥-elim (fail≢ok eq)
...   | ok true with ok-inj eq
...     | refl = inf (FΓ x) (var-run qyeq (λ ())) ≈-refl ivl-same
infer-sound k σ rs {Γ = Γ} run hd G FΓ (f-var {x = x}) eq | reuse with isRunType k σ (typOf Γ x)
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok false = ⊥-elim (fail≢ok eq)
...   | ok true with ok-inj eq
...     | refl = inf (FΓ x) (var-run qyeq (λ ())) ≈-refl ivl-same
infer-sound k σ rs {Γ = Γ} evid hd G FΓ (f-var {x = x}) eq with qtyOf Γ x in qyeq
... | erased = ⊥-elim (fail≢ok eq)
... | affine with ok-inj eq
...   | refl = inf (FΓ x) (var-evid qyeq (λ ())) ≈-refl ivl-same
infer-sound k σ rs {Γ = Γ} evid hd G FΓ (f-var {x = x}) eq | reuse with ok-inj eq
...   | refl = inf (FΓ x) (var-evid qyeq (λ ())) ≈-refl ivl-same
infer-sound k σ rs spec hd G FΓ (f-var {x = x}) refl = inf (FΓ x) ⇒-var-spec ≈-refl ivl-same

-- Type has no type
infer-sound k σ rs run hd G FΓ f-typ eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs evid hd G FΓ f-typ eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs spec hd G FΓ f-typ eq = ⊥-elim (fail≢ok eq)

-- Π
infer-sound k σ rs run hd G FΓ (f-pi _ _) eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs evid hd G FΓ (f-pi _ _) eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs {Γ = Γ} spec hd G FΓ (f-pi {q = q} {A = A} {B = B} FA FB) eq with checkTy k σ rs Γ A in teq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with check k σ (extRec rs false false) (ext Γ q A) spec B typ in beq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok u′ with ok-inj eq
...     | refl with checkTy-sound k σ rs G FΓ FA teq | check-sound k σ (extRec rs false false) spec G (FragCtx-ext FΓ FA) FB f-typ beq
...       | ty WA | chk DB = inf f-typ (⇒-pi WA DB) ≈-refl ivl-same
...       | ty WA | chk′ _ = miss
...       | ty WA | miss = miss
...       | ty-miss | _ = miss

-- λ
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-lam {q = q} {A = A} {t = t} FA Ft) eq with checkTy k σ rs Γ A in teq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with (if eqQty q reuse then isCopy k σ A >>= guard notCopy else ok tt) in req
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok tt with infer k σ (extRec rs false false) (ext Γ q A) m t in ieq
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok (B , u₀ Vec.∷ us) with lamPeel k σ B m q u₀ us eq
...       | neq , beq , refl = lamGo Ft ieq neq beq
  where
    lamGo : Frag t → infer k σ (extRec rs false false) (ext Γ q A) m t ≡ ok (B , u₀ Vec.∷ us)
      → notIvl k σ B ≡ ok tt → checkBound m q u₀ ≡ ok tt
      → Inf {σ} Γ m (lam q A t) (pi q A B) us
    lamGo Ft′ ieq′ neq beq with infer-sound k σ (extRec rs false false) m false G (FragCtx-ext FΓ FA) Ft′ ieq′
    ... | inf FB D c lnk = lamInf (checkTy-sound k σ rs G FΓ FA teq) FB D c (ivlLink-notIvl k σ lnk neq)
      where
        lamInf : ∀ {B′} → TyR σ Γ A → Frag B → σ , ext Γ q A ⊢[ m ] t ⇒ B′ ⊣ (u₀ Vec.∷ us)
          → σ ⊢[ spec ] B′ ≈ B → (B′ ≡ ivl → ⊥)
          → Inf {σ} Γ m (lam q A t) (pi q A B) us
        lamInf (ty WA) FB D c ni′ = inf (f-pi FA FB)
                    (⇒-lam WA (copyOk-sound k σ q (GoodSig.frag G) FA req) D ni′ beq)
                    (≈-pi ≈-refl c) (ivl-no (λ ()))
        lamInf ty-miss _ _ _ _ = miss
    ... | inf′ _ = miss
    ... | miss = miss

-- application: the head as a head; the descent test on the maximal
-- spine is the outermost app's and has no bearing on ⊢
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-app {f = f} {a = a} Ff Fa) eq with infer′ k σ rs Γ f m true in feq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (ft , fu) with viewPi k σ ft in peq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok (affine , A , B) with check k σ rs Γ m a A in aeq
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok au with appUses σ m f fu au in ueq
...       | fail _ = ⊥-elim (fail≢ok eq)
...       | ok uses with checkRec m hd rs (app f a)
...         | fail _ = ⊥-elim (fail≢ok eq)
...         | ok _ with ok-inj eq
...           | refl with infer-sound k σ rs m true G FΓ Ff feq
...             | inf Fft Df c _ with viewPi-Frag k σ (GoodSig.frag G) Fft peq
...               | FA , FB with check-sound k σ rs m G FΓ Fa FA aeq
...                 | chk Da = inf (Frag-inst FB Fa)
                      (⇒-app-aff Df (≈-trans c (viewPi-≈ k σ (GoodSig.frag G) Fft peq)) Da ueq) ≈-refl ivl-same
...                 | chk′ _ = miss
...                 | miss = miss
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-app {f = f} {a = a} Ff Fa) eq
    | ok (ft , fu) | ok (affine , A , B) | ok au | ok uses | ok _ | refl | inf′ _ = miss
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-app {f = f} {a = a} Ff Fa) eq
    | ok (ft , fu) | ok (affine , A , B) | ok au | ok uses | ok _ | refl | miss = miss
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-app {f = f} {a = a} Ff Fa) eq | ok (ft , fu) | ok (reuse , A , B) with isData k σ A in deq
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok false with isCopy k σ A in ceq
...       | fail _ = ⊥-elim (fail≢ok eq)
...       | ok false = ⊥-elim (fail≢ok eq)
...       | ok true with check k σ rs Γ m a A in aeq
...         | fail _ = ⊥-elim (fail≢ok eq)
...         | ok au with appUses σ m f fu (scaleω au) in ueq
...           | fail _ = ⊥-elim (fail≢ok eq)
...           | ok uses with checkRec m hd rs (app f a)
...             | fail _ = ⊥-elim (fail≢ok eq)
...             | ok _ with ok-inj eq
...               | refl with infer-sound k σ rs m true G FΓ Ff feq
...                 | inf Fft Df c _ with viewPi-Frag k σ (GoodSig.frag G) Fft peq
...                   | FA , FB with check-sound k σ rs m G FΓ Fa FA aeq
...                     | chk Da = inf (Frag-inst FB Fa)
                          (⇒-app-copy Df (≈-trans c (viewPi-≈ k σ (GoodSig.frag G) Fft peq))
                            (isCopy-sound k σ (GoodSig.frag G) FA ceq) Da ueq) ≈-refl ivl-same
...                     | chk′ _ = miss
...                     | miss = miss
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-app {f = f} {a = a} Ff Fa) eq
    | ok (ft , fu) | ok (reuse , A , B) | ok false | ok true | ok au | ok uses | ok _ | refl | inf′ _ = miss
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-app {f = f} {a = a} Ff Fa) eq
    | ok (ft , fu) | ok (reuse , A , B) | ok false | ok true | ok au | ok uses | ok _ | refl | miss = miss
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-app {f = f} {a = a} Ff Fa) eq | ok (ft , fu) | ok (reuse , A , B) | ok true with check k σ rs Γ m a A in aeq
...       | fail _ = ⊥-elim (fail≢ok eq)
...       | ok au with appUses σ m f fu au in ueq
...         | fail _ = ⊥-elim (fail≢ok eq)
...         | ok uses with checkRec m hd rs (app f a)
...           | fail _ = ⊥-elim (fail≢ok eq)
...           | ok _ with ok-inj eq
...             | refl with infer-sound k σ rs m true G FΓ Ff feq
...               | inf Fft Df c _ with viewPi-Frag k σ (GoodSig.frag G) Fft peq
...                 | FA , FB with check-sound k σ rs m G FΓ Fa FA aeq
...                   | chk Da = inf (Frag-inst FB Fa)
                        (⇒-app-reuse Df (≈-trans c (viewPi-≈ k σ (GoodSig.frag G) Fft peq))
                          (isData-sound k σ (GoodSig.frag G) FA deq) Da ueq) ≈-refl ivl-same
...                   | chk′ _ = miss
...                   | miss = miss
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-app {f = f} {a = a} Ff Fa) eq
    | ok (ft , fu) | ok (reuse , A , B) | ok true | ok au | ok uses | ok _ | refl | inf′ _ = miss
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-app {f = f} {a = a} Ff Fa) eq
    | ok (ft , fu) | ok (reuse , A , B) | ok true | ok au | ok uses | ok _ | refl | miss = miss
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-app {f = f} {a = a} Ff Fa) eq | ok (ft , fu) | ok (erased , A , B) with check k σ rs Γ spec a A in aeq
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok au with eqMode m spec in meq
...       | true with eqMode-sound m spec meq
...         | refl with checkRec spec hd rs (app f a)
...           | fail _ = ⊥-elim (fail≢ok eq)
...           | ok _ with ok-inj eq
...             | refl with infer-sound k σ rs spec true G FΓ Ff feq
...               | inf Fft Df c _ with spec-⇒-uses Df
...                 | refl with viewPi-Frag k σ (GoodSig.frag G) Fft peq
...                   | FA , FB with check-sound k σ rs spec G FΓ Fa FA aeq
...                     | chk Da = inf (Frag-inst FB Fa)
                          (⇒-app-era Df (≈-trans c (viewPi-≈ k σ (GoodSig.frag G) Fft peq)) Da) ≈-refl ivl-same
...                     | chk′ _ = miss
...                     | miss = miss
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-app {f = f} {a = a} Ff Fa) eq
    | ok (ft , fu) | ok (erased , A , B) | ok au | true | refl | ok _ | refl | inf′ _ = miss
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-app {f = f} {a = a} Ff Fa) eq
    | ok (ft , fu) | ok (erased , A , B) | ok au | true | refl | ok _ | refl | miss = miss
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-app {f = f} {a = a} Ff Fa) eq | ok (ft , fu) | ok (erased , A , B) | ok au | false
  with checkRec m hd rs (app f a)
...         | fail _ = ⊥-elim (fail≢ok eq)
...         | ok _ with ok-inj eq
...           | refl with infer-sound k σ rs m true G FΓ Ff feq
...             | inf Fft Df c _ with viewPi-Frag k σ (GoodSig.frag G) Fft peq
...               | FA , FB with check-sound k σ rs spec G FΓ Fa FA aeq
...                 | chk Da = inf (Frag-inst FB Fa)
                      (⇒-app-era Df (≈-trans c (viewPi-≈ k σ (GoodSig.frag G) Fft peq)) Da) ≈-refl ivl-same
...                 | chk′ _ = miss
...                 | miss = miss
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-app {f = f} {a = a} Ff Fa) eq
    | ok (ft , fu) | ok (erased , A , B) | ok au | false | ok _ | refl | inf′ _ = miss
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-app {f = f} {a = a} Ff Fa) eq
    | ok (ft , fu) | ok (erased , A , B) | ok au | false | ok _ | refl | miss = miss

-- Nat
infer-sound k σ rs run hd G FΓ f-nat eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs evid hd G FΓ f-nat eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs spec hd G FΓ f-nat refl = inf f-typ ⇒-nat ≈-refl ivl-same
infer-sound k σ rs m hd G FΓ f-ze refl = inf f-nat ⇒-ze ≈-refl ivl-same
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-su {t = t} Ft) eq with check k σ rs Γ m t nat in ceq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok u′ with ok-inj eq
...   | refl with check-sound k σ rs m G FΓ Ft f-nat ceq
...     | chk Dt = inf f-nat (⇒-su Dt) ≈-refl ivl-same
...     | chk′ _ = miss
...     | miss = miss

-- Unit, Empty
infer-sound k σ rs run hd G FΓ f-unit eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs evid hd G FΓ f-unit eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs spec hd G FΓ f-unit refl = inf f-typ ⇒-unit ≈-refl ivl-same
infer-sound k σ rs m hd G FΓ f-one refl = inf f-unit ⇒-one ≈-refl ivl-same
infer-sound k σ rs run hd G FΓ f-empty eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs evid hd G FΓ f-empty eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs spec hd G FΓ f-empty refl = inf f-typ ⇒-empty ≈-refl ivl-same

-- data former, constructor
infer-sound k σ rs run hd G FΓ f-dty eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs evid hd G FΓ f-dty eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs spec hd G FΓ (f-dty {i = i}) eq with lookupData σ i in leq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok d with ok-inj eq
...   | refl = inf (Frag-dtyType (DataDecl.pqtys d) (proj₁ (FragSig.datas (GoodSig.frag G) i d leq)))
              (⇒-dty leq) ≈-refl ivl-same
infer-sound k σ {n} rs {Γ = Γ} m hd G FΓ (f-ctor {i = i} {j = j}) eq
  with lookupData σ i in leq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok d with guard "constructor requires an expected data type" (nparams d ≡ᵇ 0) in geq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with guard "constructor requires an expected data type" (nidxs d ≡ᵇ 0) in nq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with lookupCtor d j in keq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok c = ctorInf k G d c leq (≡ᵇ-sound (guard-ok geq)) (≡ᵇ-sound (guard-ok nq)) keq eq

-- match on data
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-mData {e = e} {P = P} {ars = ars} {bs = bs} Fe FP Fbs) eq with infer k σ rs Γ m e in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (et , eu) with viewData k σ et in veq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok (di , params , idxs) with viewData-sound k σ veq
...     | et′ , d , args , wheq , leq , sp , lenA , peq , ieq′ rewrite leq
      with guard "mData constructor arity mismatch" (eqNatList ars (ctorFieldArities d)) in geq
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok tt with checkMotive k σ rs Γ di (DataDecl.idxs d) params P in meq
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok tt with infer-sound k σ rs m false G FΓ Fe ieq
...       | miss = miss
...       | inf′ _ = miss
...       | inf Fet De c _
      with firstMotLam-form di params P
             (subst FragL (sym peq) (FragL-take (nparams d) (proj₂ (Frag-Spine sp (whnf-Frag k σ (GoodSig.frag G) Fet wheq)))))
             (proj₁ (FragSig.datas (GoodSig.frag G) di d leq))
...       | q , D , mform , FD rewrite mform
      with checkBranches k σ rs Γ m di (scrutOk rs e) params idxs (lam q D P) 0 (DataDecl.ctors d) bs in beq
...       | fail _ = ⊥-elim (fail≢ok eq)
...       | ok bu with combine m eu bu in ceq
...         | fail _ = ⊥-elim (fail≢ok eq)
...         | ok uses with ok-inj eq
...           | refl =
  let fs = GoodSig.frag G
      Fargs = proj₂ (Frag-Spine sp (whnf-Frag k σ fs Fet wheq))
      Fparams = subst FragL (sym peq) (FragL-take (nparams d) Fargs)
      Fidxs = subst FragL (sym ieq′) (FragL-drop (nparams d) Fargs)
      pieq : params ++ idxs ≡ args
      pieq = trans (cong₂ _++_ peq ieq′) (take++drop≡id (nparams d) args)
      lps : length params ≡ nparams d
      lps = trans (cong length peq)
              (trans (length-take (nparams d) args)
                (trans (cong (nparams d ⊓_) lenA) (m≤n⇒m⊓n≡m (m≤m+n (nparams d) (nidxs d)))))
      lidx : length idxs ≡ nidxs d
      lidx = trans (cong length ieq′)
               (trans (length-drop (nparams d) args)
                 (trans (cong (_∸ nparams d) lenA) (m+n∸m≡n (nparams d) (nidxs d))))
  in matchGo Fidxs fs pieq lps lidx
       (checkMotive-sound k σ rs G FΓ Fparams FP (proj₁ (FragSig.datas fs di d leq)) meq)
       (checkBranches-sound k σ rs m di (scrutOk rs e) {np = nparams d} G FΓ Fparams Fidxs FD FP
         (checkMotive-notIvl k σ rs Γ di (DataDecl.idxs d) params meq) Fbs
         (ctorsOk {i = di} {d = d} G leq) (nparamsOf-ok {σ} {di} {d} leq) lps beq)
  where
    matchGo : FragL idxs → FragSig σ → params ++ idxs ≡ args
      → length params ≡ nparams d → length idxs ≡ nidxs d
      → Maybe (MotiveOk σ Γ di params (DataDecl.idxs d) P)
      → Maybe (σ , Γ ⊢[ m ] bs brs⟨ di , params , idxs , P , 0 ⟩ DataDecl.ctors d ⊣ bu)
      → Inf {σ} Γ m (mData e P ars bs) (appsFrom (lam q D P) (idxs ++ (e ∷ []))) uses
    matchGo Fidxs fs pieq lps lidx (just mot) (just brs) =
      inf (Frag-appsFrom (f-lam FD FP) (FragL-++ Fidxs (fl-∷ Fe fl-[])))
        (⇒-mData De
          (≈-trans c (≈-trans (whnf-≈ k σ fs Fet wheq)
            (≈-≡ (trans (Spine-≡ sp) (cong (appsFrom (dty di)) (sym pieq))))))
          leq (eqNatList-sound (guard-ok geq)) lps lidx mot brs ceq)
        (≈-sym (motApp-β idxs))
        (motApp-link {di = di} {d = d} {params = params} {idxs = idxs} {q = q} {D = D} {P = P} {e = e} lidx mform)
    matchGo _ _ _ _ _ (just _) nothing = miss
    matchGo _ _ _ _ _ nothing _ = miss

-- match on Nat
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-mNat {e = e} {P = P} {z = z} {s = s} Fe FP Fz Fs) eq with check k σ rs Γ m e nat in eeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok eu with checkTy k σ (extRec rs false false) (ext Γ affine nat) P in peq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok tt with check k σ rs Γ m z (inst P ze) in zeq
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok zu with check k σ (extRec rs (scrutOk rs e) (scrutOk rs e)) (ext Γ (predQty Γ e) nat) m s (motSuc P) in seq
...       | fail _ = ⊥-elim (fail≢ok eq)
...       | ok (u₀ Vec.∷ sus) with checkBound m (predQty Γ e) u₀ in beq
...         | fail _ = ⊥-elim (fail≢ok eq)
...         | ok tt with combine m eu (combineAlt m zu sus) in ceq
...           | fail _ = ⊥-elim (fail≢ok eq)
...           | ok uses with ok-inj eq
...             | refl = natGo
                  (checkTy-sound k σ (extRec rs false false) G (FragCtx-ext FΓ f-nat) FP peq)
                  (check-sound k σ rs m G FΓ Fe f-nat eeq)
                  (check-sound k σ rs m G FΓ Fz (Frag-inst FP f-ze) zeq)
                  (check-sound k σ (extRec rs (scrutOk rs e) (scrutOk rs e)) m G (FragCtx-ext FΓ f-nat) Fs (Frag-motSuc FP) seq)
  where
    natGo : TyR σ (ext Γ affine nat) P
      → Chk {σ} Γ m e nat eu → Chk {σ} Γ m z (inst P ze) zu
      → Chk {σ} (ext Γ (predQty Γ e) nat) m s (motSuc P) (u₀ Vec.∷ sus)
      → Inf {σ} Γ m (mNat e P z s) (inst P e) uses
    natGo (ty WP) (chk De) (chk Dz) (chk Ds) = inf (Frag-inst FP Fe) (⇒-mNat De WP Dz Ds beq ceq) ≈-refl ivl-same
    natGo (ty _) (chk _) (chk _) (chk′ _) = miss
    natGo (ty _) (chk _) (chk _) miss = miss
    natGo (ty _) (chk _) (chk′ _) _ = miss
    natGo (ty _) (chk _) miss _ = miss
    natGo (ty _) (chk′ _) _ _ = miss
    natGo (ty _) miss _ _ = miss
    natGo ty-miss _ _ _ = miss

-- match on Empty
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-mEmp {e = e} {P = P} Fe FP) eq with check k σ rs Γ m e empty in eeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok eu with checkTy k σ (extRec rs false false) (ext Γ affine empty) P in peq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok tt with ok-inj eq
...     | refl with checkTy-sound k σ (extRec rs false false) G (FragCtx-ext FΓ f-empty) FP peq | check-sound k σ rs m G FΓ Fe f-empty eeq
...       | ty WP | chk De = inf (Frag-inst FP Fe) (⇒-mEmp De WP) ≈-refl ivl-same
...       | ty WP | chk′ _ = miss
...       | ty WP | miss = miss
...       | ty-miss | _ = miss

-- match on Unit
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-mUnit {e = e} {P = P} {u = t} Fe FP Ft) eq with check k σ rs Γ m e unit in eeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok eu with checkTy k σ (extRec rs false false) (ext Γ affine unit) P in peq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok tt with check k σ rs Γ m t (inst P one) in teq
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok uu with combine m eu uu in ceq
...       | fail _ = ⊥-elim (fail≢ok eq)
...       | ok uses with ok-inj eq
...         | refl = unitGo
                  (checkTy-sound k σ (extRec rs false false) G (FragCtx-ext FΓ f-unit) FP peq)
                  (check-sound k σ rs m G FΓ Fe f-unit eeq)
                  (check-sound k σ rs m G FΓ Ft (Frag-inst FP f-one) teq)
  where
    unitGo : TyR σ (ext Γ affine unit) P
      → Chk {σ} Γ m e unit eu → Chk {σ} Γ m t (inst P one) uu
      → Inf {σ} Γ m (mUnit e P t) (inst P e) uses
    unitGo (ty WP) (chk De) (chk Du) = inf (Frag-inst FP Fe) (⇒-mUnit De WP Du ceq) ≈-refl ivl-same
    unitGo (ty _) (chk _) (chk′ _) = miss
    unitGo (ty _) (chk _) miss = miss
    unitGo (ty _) (chk′ _) _ = miss
    unitGo (ty _) miss _ = miss
    unitGo ty-miss _ _ = miss

-- identity type, refl, rewrite
infer-sound k σ rs run hd G FΓ (f-idt _ _ _) eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs evid hd G FΓ (f-idt _ _ _) eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs {Γ = Γ} spec hd G FΓ (f-idt {A = A} {a = a} {b = b} FA Fa Fb) eq with checkTy k σ rs Γ A in teq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with floatIdOk k σ A
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok tt with check k σ rs Γ spec a A in aeq
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok ua with check k σ rs Γ spec b A in beq
...       | fail _ = ⊥-elim (fail≢ok eq)
...       | ok ub with ok-inj eq
...         | refl = idGo (checkTy-sound k σ rs G FΓ FA teq)
                     (check-sound k σ rs spec G FΓ Fa FA aeq)
                     (check-sound k σ rs spec G FΓ Fb FA beq)
  where
    idGo : ∀ {ua ub} → TyR σ Γ A → Chk {σ} Γ spec a A ua → Chk {σ} Γ spec b A ub
      → Inf {σ} Γ spec (idt A a b) typ u0s
    idGo (ty WA) (chk Da) (chk Db) = inf f-typ (⇒-idt WA Da Db) ≈-refl ivl-same
    idGo (ty _) (chk _) (chk′ _) = miss
    idGo (ty _) (chk _) miss = miss
    idGo (ty _) (chk′ _) _ = miss
    idGo (ty _) miss _ = miss
    idGo ty-miss _ _ = miss
infer-sound k σ rs m hd G FΓ f-rfl eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-rwt {e = e} {P = P} {t = t} Fe FP Ft) eq with infer k σ rs Γ (rwtMode m) e in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (et , eu) with viewId k σ et in veq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok (A , l , r) with checkTy k σ (extRec rs false false) (ext Γ affine A) P in peq
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok tt with check k σ rs Γ m t (inst P r) in teq
...       | fail _ = ⊥-elim (fail≢ok eq)
...       | ok tu with ok-inj eq
...         | refl = rwtGo Fe ieq
  where
    rwtGo : Frag e → infer k σ rs Γ (rwtMode m) e ≡ ok (et , eu)
      → Inf {σ} Γ m (rwt e P t) (inst P l) tu
    rwtGo Fe′ ieq′ with infer-sound k σ rs (rwtMode m) false G FΓ Fe′ ieq′
    ... | inf′ _ = miss
    ... | miss = miss
    ... | inf Fet De c _ with viewId-Frag k σ (GoodSig.frag G) Fet veq
    ... | FA , Fl , Fr
        with checkTy-sound k σ (extRec rs false false) G (FragCtx-ext FΓ FA) FP peq
           | check-sound k σ rs m G FΓ Ft (Frag-inst FP Fr) teq
    ... | ty WP | chk Dt = inf (Frag-inst FP Fl)
            (⇒-rwt De (≈-trans c (viewId-≈ k σ (GoodSig.frag G) Fet veq)) WP Dt) ≈-refl ivl-same
    ... | ty _ | chk′ _ = miss
    ... | ty _ | miss = miss
    ... | ty-miss | _ = miss

-- definitions: the self-application test has no bearing on ⊢
infer-sound k σ {n} rs m hd G FΓ (f-def {i = i}) eq with selfApplied m hd rs i
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with lookupDef σ i in leq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok d with allowedDef (Def.dmode d) m in aeq
...     | false = ⊥-elim (fail≢ok eq)
...     | true with eqMode m run
...       | false with ok-inj eq
...         | refl = inf (Frag-closed (proj₁ (FragSig.defs (GoodSig.frag G) i d leq))) (⇒-def leq aeq) ≈-refl ivl-same
infer-sound k σ {n} rs m hd G FΓ (f-def {i = i}) eq | ok tt | ok d | true | true with isRunType k σ (closed {n} (Def.dtype d))
...         | fail _ = ⊥-elim (fail≢ok eq)
...         | ok false = ⊥-elim (fail≢ok eq)
...         | ok true with ok-inj eq
...           | refl = inf (Frag-closed (proj₁ (FragSig.defs (GoodSig.frag G) i d leq))) (⇒-def leq aeq) ≈-refl ivl-same

-- annotation
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-ann {e = e} {A = A} Fe FA) eq with checkTy k σ rs Γ A in teq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with check k σ rs Γ m e A in ceq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok u′ with ok-inj eq
...     | refl with checkTy-sound k σ rs G FΓ FA teq | check-sound k σ rs m G FΓ Fe FA ceq
...       | ty WA | chk De = inf FA (⇒-ann WA De) ≈-refl ivl-same
...       | ty _ | chk′ _ = miss
...       | ty _ | miss = miss
...       | ty-miss | _ = miss

-- products: A × B is spec-only; a pair infers a product of the
-- components' types
infer-sound k σ rs run hd G FΓ (f-prod _ _) eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs evid hd G FΓ (f-prod _ _) eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs {Γ = Γ} spec hd G FΓ (f-prod {A = A} {B = B} FA FB) eq with check k σ rs Γ spec A typ in aeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok _ with check k σ rs Γ spec B typ in beq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok _ with ok-inj eq
...     | refl with check-sound k σ rs spec G FΓ FA f-typ aeq
...       | chk DA with check-sound k σ rs spec G FΓ FB f-typ beq
...         | chk DB = inf f-typ (⇒-prod DA DB) ≈-refl ivl-same
...         | chk′ _ = miss
...         | miss = miss
infer-sound k σ rs {Γ = Γ} spec hd G FΓ (f-prod {A = A} {B = B} FA FB) eq
    | ok _ | ok _ | refl | chk′ _ = miss
infer-sound k σ rs {Γ = Γ} spec hd G FΓ (f-prod {A = A} {B = B} FA FB) eq
    | ok _ | ok _ | refl | miss = miss
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-pair {a = a} {b = b} Fa Fb) eq
  with pairPeel k σ m (infer k σ rs Γ m a) (infer k σ rs Γ m b) eq
... | A , au , B , bu , uses , aeq , naeq , beq , nbeq , ceq , refl
    with infer-sound k σ rs m false G FΓ Fa aeq | infer-sound k σ rs m false G FΓ Fb beq
...   | inf FA Da cA lnkA | inf FB Db cB lnkB =
        inf (f-prod FA FB)
          (⇒-pair Da (ivlLink-notIvl k σ lnkA naeq) Db (ivlLink-notIvl k σ lnkB nbeq) ceq)
          (≈-prod cA cB) (ivl-no (λ ()))
...   | inf _ _ _ _ | inf′ _ = miss
...   | inf′ _ | inf _ _ _ _ = miss
...   | inf′ _ | inf′ _ = miss
...   | miss | _ = miss
...   | _ | miss = miss

-- let in inference mode: the body's type is strengthened past the two
-- components; strengthen₂-sound turns success into a double weakening.
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-letp {e = e} {t = t} Fe Ft) eq with infer k σ rs Γ m e in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (E , eu) with viewProd k σ E in veq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok (A , B) with infer k σ (extRec (extRec rs false false) false false)
                             (ext (ext Γ affine A) affine (wk B)) m t in teq
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok (T , ub Vec.∷ ua Vec.∷ tus) with strengthen₂ T in seq
...       | fail _ = ⊥-elim (fail≢ok eq)
...       | ok C with checkBound m affine ub in bb
...         | fail _ = ⊥-elim (fail≢ok eq)
...         | ok tt with checkBound m affine ua in ba
...           | fail _ = ⊥-elim (fail≢ok eq)
...           | ok tt with combine m eu tus in ceq
...             | fail _ = ⊥-elim (fail≢ok eq)
...             | ok us with ok-inj eq
...               | refl with infer-sound k σ rs m false G FΓ Fe ieq
...                 | inf FE De c _ with viewProd-Frag k σ (GoodSig.frag G) FE veq
...                   | FA , FB with infer-sound k σ (extRec (extRec rs false false) false false) m false G
                                      (FragCtx-ext (FragCtx-ext FΓ FA) (Frag-wk FB)) Ft teq
...                     | inf FT Dt cT _ with strengthen₂-sound T seq
...                       | refl = inf (Frag-unren suc C (Frag-unren suc (wk C) FT))
                          (⇒-letp De (≈-trans c (viewProd-≈ k σ (GoodSig.frag G) FE veq)) Dt cT bb ba ceq)
                          ≈-refl ivl-same
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-letp {e = e} {t = t} Fe Ft) eq
    | ok (E , eu) | ok (A , B) | ok (T , ub Vec.∷ ua Vec.∷ tus) | ok C | ok tt | ok tt | ok us | refl
    | inf FE De c _ | FA , FB | inf′ _ = miss
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-letp {e = e} {t = t} Fe Ft) eq
    | ok (E , eu) | ok (A , B) | ok (T , ub Vec.∷ ua Vec.∷ tus) | ok C | ok tt | ok tt | ok us | refl
    | inf FE De c _ | FA , FB | miss = miss
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-letp {e = e} {t = t} Fe Ft) eq
    | ok (E , eu) | ok (A , B) | ok (T , ub Vec.∷ ua Vec.∷ tus) | ok C | ok tt | ok tt | ok us | refl
    | inf′ _ = miss
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-letp {e = e} {t = t} Fe Ft) eq
    | ok (E , eu) | ok (A , B) | ok (T , ub Vec.∷ ua Vec.∷ tus) | ok C | ok tt | ok tt | ok us | refl
    | miss = miss

-- ν infers its kind. Run and evidence do not promote an erased term.
infer-sound k σ rs run hd G FΓ (f-nu _) eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs evid hd G FΓ (f-nu _) eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs {Γ = Γ} spec hd G FΓ (f-nu {F = F} FF) eq with nuKind F in keq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok K with nuBodyProd F in beq
... | false = ⊥-elim (fail≢ok eq)
... | true with check k σ (extRec rs false false) (ext Γ affine K) spec F (wk K) in ceq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok _ with strictPos F in speq
... | false = ⊥-elim (fail≢ok eq)
... | true with ok-inj eq
... | refl with check-sound k σ (extRec rs false false) spec G (FragCtx-ext FΓ (nuKindAt-Frag 0 F FF keq)) FF (Frag-wk (nuKindAt-Frag 0 F FF keq)) ceq
... | chk DB = inf (nuKindAt-Frag 0 F FF keq) (⇒-nu keq beq speq DB) ≈-refl ivl-same
... | chk′ _ = miss
... | miss = miss

-- unfold infers a stream when the step's type is Stream's Π. A declared
-- family does not: its codomain is not the seed's type, so the views fail.
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-unf {s = seed} {f = pair h t} Fs (f-pair _ _) fs-step) eq
  with infer k σ rs Γ m seed
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (S , _) with infer k σ rs Γ m (pair h t)
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (ft , _) with viewPi k σ ft
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok _ = miss
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-unf {s = seed} {f = lam q A (pair h t)} Fs Ff fs-pair) eq
  with infer k σ rs Γ m seed in seq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (S , seedU) with infer k σ rs Γ m (lam q A (pair h t)) in feq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (ft , fu) with viewPi k σ ft in peq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (q′ , S′ , Body) with conv k σ S′ S in ceq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with viewProd k σ (inst Body seed) in veq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (Ah , S2) with conv k σ S2 S in s2eq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with checkUnfold k σ m rs (lam q A (pair h t))
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with combine m seedU fu in ueq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok uses with ok-inj eq
... | refl = unfGo Fs Ff seq feq
  where
    unfGo : Frag seed → Frag (lam q A (pair h t))
      → infer k σ rs Γ m seed ≡ ok (S , seedU)
      → infer k σ rs Γ m (lam q A (pair h t)) ≡ ok (ft , fu)
      → Inf {σ} Γ m (unf seed (lam q A (pair h t))) (nu (prod (wk Ah) (var Fin.zero))) uses
    unfGo Fs′ f′ seq′ feq′ with infer-sound k σ rs m false G FΓ Fs′ seq′
    ... | inf _ _ (≈-sym _) _ = miss
    ... | inf _ _ (≈-trans _ _) _ = miss
    ... | inf _ _ (≈-step _) _ = miss
    ... | inf′ _ = miss
    ... | miss = miss
    ... | inf FSs Ds ≈-refl _ with infer-sound k σ rs m false G FΓ f′ feq′
    ... | inf _ _ (≈-sym _) _ = miss
    ... | inf _ _ (≈-trans _ _) _ = miss
    ... | inf _ _ (≈-step _) _ = miss
    ... | inf′ _ = miss
    ... | miss = miss
    ... | inf Ftf Df ≈-refl _ = unfBoth Ds Df FSs Ftf
      where
        unfBoth : σ , Γ ⊢[ m ] seed ⇒ S ⊣ seedU → σ , Γ ⊢[ m ] lam q A (pair h t) ⇒ ft ⊣ fu
          → Frag S → Frag ft
          → Inf {σ} Γ m (unf seed (lam q A (pair h t))) (nu (prod (wk Ah) (var Fin.zero))) uses
        unfBoth Ds Df FSs Ftf with strengthen Body in sbeq
        ... | fail _ = miss
        ... | ok C with viewPi-Frag k σ (GoodSig.frag G) Ftf peq | viewProd-Frag k σ (GoodSig.frag G) (Frag-inst (proj₂ (viewPi-Frag k σ (GoodSig.frag G) Ftf peq)) Fs) veq
        ... | FS′ , FB | FAh , FS2 =
          inf (f-nu (f-prod (Frag-wk FAh) f-var))
            (⇒-unf Ds Df
              (≈-trans (viewPi-≈ k σ (GoodSig.frag G) Ftf peq)
                (≈-pi (conv-sound k σ (GoodSig.frag G) FS′ FSs ceq)
                  (streamBody sbeq (viewProd-≈ k σ (GoodSig.frag G) (Frag-inst FB Fs) veq)
                    (conv-sound k σ (GoodSig.frag G) FS2 FSs s2eq))))
              us-pair ueq)
            ≈-refl ivl-same

-- uncons infers the pair the step returns.
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-ucons {s = s} Fs) eq with infer k σ rs Γ m s in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , u) with whnf k σ T in wheq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok T′ with unfStepOf T T′ in seq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (G′ , _) with ok-inj eq
... | refl with infer-sound k σ rs m false G FΓ Fs ieq
... | inf FT Ds ≈-refl _ =
  inf (unfStepOf-Frag T T′ FT (whnf-Frag k σ (GoodSig.frag G) FT wheq) seq)
      (⇒-ucons Ds (whnf-≈ k σ (GoodSig.frag G) FT wheq) seq) ≈-refl ivl-same
... | inf _ _ _ _ = miss
... | inf′ _ = miss
... | miss = miss

-- F32 and nullary WBool. The type formers are spec only. An operator
-- does not reduce: Muro.Soundness.F32 takes the argument checks.
infer-sound k σ rs run hd G FΓ f-f32ty eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs evid hd G FΓ f-f32ty eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs spec hd G FΓ f-f32ty refl = inf f-typ ⇒-f32ty ≈-refl ivl-same
infer-sound k σ rs run hd G FΓ f-wbool eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs evid hd G FΓ f-wbool eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs spec hd G FΓ f-wbool refl = inf f-typ ⇒-wboolty ≈-refl ivl-same
infer-sound k σ rs m hd G FΓ (f-f32 {op = op} {ts = []} fl-[]) eq =
  f32Ans (f32-nil k σ rs m hd op eq)
infer-sound k σ rs m hd G FΓ (f-f32 {op = op} {ts = t ∷ []} (fl-∷ Ft fl-[])) eq =
  f32Ans (f32-one k σ rs m hd op t eq (λ ceq → argChk (check-sound k σ rs m G FΓ Ft f-f32ty ceq)))
infer-sound k σ rs m hd G FΓ (f-f32 {op = op} {ts = x ∷ y ∷ []} (fl-∷ Fx (fl-∷ Fy fl-[]))) eq =
  f32Ans (f32-two k σ rs m hd op x y eq
    (λ ceq → argChk (check-sound k σ rs m G FΓ Fx f-f32ty ceq))
    (λ ceq → argChk (check-sound k σ rs m G FΓ Fy f-f32ty ceq)))
infer-sound k σ rs m hd G FΓ (f-f32 {op = op} {ts = x ∷ y ∷ z ∷ zs} _) eq =
  ⊥-elim (f32-long k σ rs m hd op x y z zs eq)

-- Interval sort, endpoints, reversal, dependent path type, and path application.
infer-sound k σ rs run hd G FΓ f-ivl eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs evid hd G FΓ f-ivl eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs spec hd G FΓ f-ivl eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs m hd G FΓ f-i0 eq with eqMode m run in req
... | true = ⊥-elim (fail≢ok eq)
... | false with ok-inj eq
...   | refl = inf f-ivl (⇒-i0 req) ≈-refl ivl-same
infer-sound k σ rs m hd G FΓ f-i1 eq with eqMode m run in req
... | true = ⊥-elim (fail≢ok eq)
... | false with ok-inj eq
...   | refl = inf f-ivl (⇒-i1 req) ≈-refl ivl-same
infer-sound k σ rs run hd G FΓ (f-pathP _ _ _) eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs evid hd G FΓ (f-pathP _ _ _) eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs {Γ = Γ} spec hd G FΓ (f-pathP {A = A} {a = a0} {b = a1} FA Fa0 Fa1) eq
  with check k σ (extRec rs false false) (ext Γ reuse ivl) spec A typ in teq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok _ with floatIdOk k σ A
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok tt with check k σ rs Γ spec a0 (inst A i0) in a0eq
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok ua0 with check k σ rs Γ spec a1 (inst A i1) in a1eq
...       | fail _ = ⊥-elim (fail≢ok eq)
...       | ok ua1 with ok-inj eq
...         | refl = pathGo (check-sound k σ (extRec rs false false) spec G (FragCtx-ext FΓ f-ivl) FA f-typ teq)
                       (check-sound k σ rs spec G FΓ Fa0 (Frag-inst FA f-i0) a0eq)
                       (check-sound k σ rs spec G FΓ Fa1 (Frag-inst FA f-i1) a1eq)
  where
    pathGo : ∀ {uA ua0 ua1} → Chk {σ} (ext Γ reuse ivl) spec A typ uA
      → Chk {σ} Γ spec a0 (inst A i0) ua0 → Chk {σ} Γ spec a1 (inst A i1) ua1
      → Inf {σ} Γ spec (pathP A a0 a1) typ u0s
    pathGo (chk DA) (chk Da0) (chk Da1) = inf f-typ (⇒-pathP DA Da0 Da1) ≈-refl ivl-same
    pathGo (chk _) (chk _) (chk′ _) = miss
    pathGo (chk _) (chk _) miss = miss
    pathGo (chk _) (chk′ _) _ = miss
    pathGo (chk _) miss _ = miss
    pathGo (chk′ _) _ _ = miss
    pathGo miss _ _ = miss
infer-sound k σ rs m hd G FΓ (f-plam _) eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-papp {p = p} {r = r} Fp Fr) eq with eqMode m run in req
... | true = ⊥-elim (fail≢ok eq)
... | false with infer k σ rs Γ m p in peq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok (pt , pu) with viewPath k σ pt in veq
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok (A , a0 , a1) with check k σ rs Γ m r ivl in ceq
...       | fail _ = ⊥-elim (fail≢ok eq)
...       | ok ru with combine m pu ru in ueq
...         | fail _ = ⊥-elim (fail≢ok eq)
...         | ok uses with ok-inj eq
...           | refl = pappGo Fp peq
  where
    pappGo : Frag p → infer k σ rs Γ m p ≡ ok (pt , pu)
      → Inf {σ} Γ m (papp p r) (inst A r) uses
    pappGo Fp′ peq′ with infer-sound k σ rs m false G FΓ Fp′ peq′
    ... | inf′ _ = miss
    ... | miss = miss
    ... | inf Fpt Dp c _ with viewPath-Frag k σ (GoodSig.frag G) Fpt veq
    ...   | FA , _ , _ with check-sound k σ rs m G FΓ Fr f-ivl ceq
    ...     | chk Dr = inf (Frag-inst FA Fr)
                (⇒-papp req Dp (≈-trans c (viewPath-≈ k σ (GoodSig.frag G) Fpt veq)) Dr ueq) ≈-refl ivl-same
    ...     | chk′ _ = miss
    ...     | miss = miss
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-coe {r = r} {s = s} {A = A} {e = e} Fr Fs FA Fe) eq =
  let FΓ′ = FragCtx-ext FΓ f-ivl
  in cubAns (coe-infer k σ rs m hd r s A e (GoodSig.frag G) Fs FA eq
       (λ ceq → argChk (check-sound k σ rs m G FΓ Fr f-ivl ceq))
       (λ ceq → argChk (check-sound k σ rs m G FΓ Fs f-ivl ceq))
       (λ ceq → argChk (check-sound k σ (extRec rs false false) spec G FΓ′ FA f-typ ceq))
       (kan-sound k σ m (GoodSig.frag G) (extRec rs false false) FA
         (allKanEnds k σ (extRec rs false false) m G FΓ′ FA))
       (λ ceq → argChk (check-sound k σ rs m G FΓ Fe (Frag-inst FA Fr) ceq)))
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-hcom {r = r} {s = s} {A = A} {x = x} {u0 = u0} {u1 = u1} {c = c} Fr Fs FA Fx Fu0 Fu1 Fc) eq =
  let FΓ′ = FragCtx-ext FΓ f-ivl
  in cubAns (hcom-infer k σ rs m hd r s A x u0 u1 c (GoodSig.frag G) Fr FA Fx Fu0 Fu1 Fc eq
       (λ ceq → argChk (check-sound k σ rs m G FΓ Fr f-ivl ceq))
       (λ ceq → argChk (check-sound k σ rs m G FΓ Fs f-ivl ceq))
       (λ ceq → argChk (check-sound k σ (extRec rs false false) spec G FΓ′ FA f-typ ceq))
       (λ ceq → argChk (check-sound k σ rs m G FΓ Fx f-ivl ceq))
       (λ ceq → argChk (check-sound k σ (extRec rs false false) m G FΓ′ Fu0 (Frag-wk (Frag-inst FA f-i0)) ceq))
       (λ ceq → argChk (check-sound k σ (extRec rs false false) m G FΓ′ Fu1 (Frag-wk (Frag-inst FA f-i1)) ceq))
       (λ ceq → argChk (check-sound k σ (extRec rs false false) m G FΓ′ Fc FA ceq))
       (λ Dr → bdry-sound k σ G FΓ′ (FragS-instσ Fr) (sub-instI Dr) Fu0)
       (bdry-sound k σ G FΓ′ (FragS-instσ f-i0) (sub-instI {m = spec} (⇐-conv (⇒-i0 refl) ≈-refl)) Fc)
       (λ Dr → bdry-sound k σ G FΓ′ (FragS-instσ Fr) (sub-instI Dr) Fu1)
       (bdry-sound k σ G FΓ′ (FragS-instσ f-i1) (sub-instI {m = spec} (⇐-conv (⇒-i1 refl) ≈-refl)) Fc))
infer-sound k σ rs run  hd G FΓ (f-trunc _) eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs evid hd G FΓ (f-trunc _) eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs {Γ = Γ} spec hd G FΓ (f-trunc {A = A} FA) eq with check k σ rs Γ spec A typ in aeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok uA with ok-inj eq
...   | refl with check-sound k σ rs spec G FΓ FA f-typ aeq
...     | chk DA = inf f-typ (⇒-trunc DA) ≈-refl ivl-same
...     | chk′ _ = miss
...     | miss   = miss
infer-sound k σ rs m hd G FΓ (f-tinc _) eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs m hd G FΓ (f-tsquash _ _ _) eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-trec {A = A} {B = B} {h = h} {f = f} {e = e} FA FB Fh Ff Fe) eq =
  cubAns (trec-infer k σ rs m hd A B h f e FB eq
    (λ ceq → argChk (check-sound k σ rs spec G FΓ FA f-typ ceq))
    (λ ceq → argChk (check-sound k σ rs spec G FΓ FB f-typ ceq))
    (λ ceq → argChk (check-sound k σ rs m G FΓ Fh (Frag-isPropTy FB) ceq))
    (λ ceq → argChk (check-sound k σ rs m G FΓ Ff (f-pi FA (Frag-wk FB)) ceq))
    (λ ceq → argChk (check-sound k σ rs m G FΓ Fe (f-trunc FA) ceq)))
infer-sound k σ rs run  hd G FΓ (f-quot _ _) eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs evid hd G FΓ (f-quot _ _) eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs {Γ = Γ} spec hd G FΓ (f-quot {A = A} {R = R} FA FR) eq
  with check k σ rs Γ spec A typ in aeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok _ with check k σ rs Γ spec R (quotRelKind A) in req
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok _ with ok-inj eq
...     | refl with check-sound k σ rs spec G FΓ FA f-typ aeq
...       | chk DA with check-sound k σ rs spec G FΓ FR (Frag-quotRelKind FA) req
...         | chk DR = inf f-typ (⇒-quot DA DR) ≈-refl ivl-same
...         | chk′ _ = miss
...         | miss   = miss
infer-sound k σ rs {Γ = Γ} spec hd G FΓ (f-quot FA FR) eq
    | ok _ | ok _ | refl | chk′ _ = miss
infer-sound k σ rs {Γ = Γ} spec hd G FΓ (f-quot FA FR) eq
    | ok _ | ok _ | refl | miss = miss
infer-sound k σ rs m hd G FΓ (f-qcls _) eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs m hd G FΓ (f-qeq _ _ _ _) eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs m hd G FΓ (f-qsquash _ _ _) eq = ⊥-elim (fail≢ok eq)
infer-sound k σ rs {Γ = Γ} m hd G FΓ
    (f-qind {A = A} {R = R} {B = B} {h = h} {f = f} {resp = resp} {e = e} FA FR FB Fh Ff Fresp Fe) eq =
  cubAns (qind-infer k σ rs m hd A R B h f resp e FB Fe eq
    (λ ceq → argChk (check-sound k σ rs spec G FΓ FA f-typ ceq))
    (λ ceq → argChk (check-sound k σ rs spec G FΓ FR (Frag-quotRelKind FA) ceq))
    (λ ceq → argChk (check-sound k σ rs spec G FΓ FB (Frag-qindMotKind FA FR) ceq))
    (λ ceq → argChk (check-sound k σ rs m G FΓ Fh (Frag-qindSetTy FA FR FB) ceq))
    (λ ceq → argChk (check-sound k σ rs m G FΓ Ff (Frag-qindClsTy FA FB) ceq))
    (λ ceq → argChk (check-sound k σ rs m G FΓ Fresp (Frag-qindRespTy FA FR FB Ff) ceq))
    (λ ceq → argChk (check-sound k σ rs m G FΓ Fe (f-quot FA FR) ceq)))
infer-sound k σ rs {Γ = Γ} m hd G FΓ (f-pdiscr {b = b} {p = p} Fb Fp) eq =
  cubAns (pdiscr-infer k σ rs m hd b p eq
    (λ ceq → argChk (check-sound k σ rs spec G FΓ Fb f-nat ceq))
    (λ ceq → argChk (check-sound k σ rs m G FΓ Fp (f-pathP f-nat f-ze (f-su Fb)) ceq)))

------------------------------------------------------------------------
-- check / check′
------------------------------------------------------------------------

check-sound k σ rs {Γ = Γ} m G FΓ Fe FA eq =
  check′-sound k σ (clearNext rs) {Γ = Γ} m G FΓ Fe FA eq

-- λ against a type: viewPi, or infer and convert (checkLam-sound is
-- split on the view so that the fragment witness is matched in a clause
-- head)
check′-sound k σ rs m {e = lam q A t} {A = T} G FΓ Fe FT eq = checkLam-sound k σ rs m G FΓ Fe FT (viewPi k σ T) refl eq

-- refl against a type
check′-sound k σ rs {Γ = Γ} m {A = T} G FΓ f-rfl FT eq with eqMode m run in req
... | true = ⊥-elim (fail≢ok eq)
... | false with viewId k σ T in veq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok (A , a , b) with floatIdOk k σ A
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok tt with conv k σ a b in ceq
...       | fail _ = ⊥-elim (fail≢ok eq)
...       | ok tt with ok-inj eq
...         | refl with viewId-Frag k σ (GoodSig.frag G) FT veq
...           | FA , Fa , Fb = chk (⇐-refl (viewId-≈ k σ (GoodSig.frag G) FT veq) (conv-sound k σ (GoodSig.frag G) Fa Fb ceq) req)

-- plam against a path type
check′-sound k σ rs {Γ = Γ} m {A = T} G FΓ (f-plam {t = t} Ft) FT eq with eqMode m run in req
... | true = ⊥-elim (fail≢ok eq)
... | false with viewPath k σ T in veq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok (A , a0 , a1) with floatIdOk k σ A
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok tt with check k σ (extRec rs false false) (ext Γ reuse ivl) m t A in teq
...       | fail _ = ⊥-elim (fail≢ok eq)
...       | ok (u₀ Vec.∷ us) with checkBound m reuse u₀ in bq
...         | fail _ = ⊥-elim (fail≢ok eq)
...         | ok tt
          with (conv k σ (inst t i0) a0 orFuel
                conv k σ (bdry k σ (ext Γ reuse ivl) (instσ i0) t) a0) in c0eq
...         | fail _ = ⊥-elim (fail≢ok eq)
...         | ok tt
          with (conv k σ (inst t i1) a1 orFuel
                conv k σ (bdry k σ (ext Γ reuse ivl) (instσ i1) t) a1) in c1eq
...           | fail _ = ⊥-elim (fail≢ok eq)
...           | ok tt with ok-inj eq
...             | refl =
  let fs = GoodSig.frag G
      FA , Fa0 , Fa1 = viewPath-Frag k σ fs FT veq
  in plamGo (check-sound k σ (extRec rs false false) m G (FragCtx-ext FΓ f-ivl) Ft FA teq)
       (plamEnd k fs (Frag-inst Ft f-i0) Fa0
         (bdry-sound k σ G (FragCtx-ext FΓ f-ivl) (FragS-instσ f-i0)
           (sub-instI {m = spec} (⇐-conv (⇒-i0 refl) ≈-refl)) Ft)
         (orFuel-ok (conv k σ (inst t i0) a0)
           (conv k σ (bdry k σ (ext Γ reuse ivl) (instσ i0) t) a0) c0eq))
       (plamEnd k fs (Frag-inst Ft f-i1) Fa1
         (bdry-sound k σ G (FragCtx-ext FΓ f-ivl) (FragS-instσ f-i1)
           (sub-instI {m = spec} (⇐-conv (⇒-i1 refl) ≈-refl)) Ft)
         (orFuel-ok (conv k σ (inst t i1) a1)
           (conv k σ (bdry k σ (ext Γ reuse ivl) (instσ i1) t) a1) c1eq))
  where
    plamGo : Chk {σ} (ext Γ reuse ivl) m t A (u₀ Vec.∷ us)
      → Maybe (σ , Γ ⊢ inst t i0 ≈ᵇ a0)
      → Maybe (σ , Γ ⊢ inst t i1 ≈ᵇ a1)
      → Chk {σ} Γ m (plam t) T us
    plamGo (chk Dt) (just b0) (just b1) =
      chk (⇐-plam (viewPath-≈ k σ (GoodSig.frag G) FT veq) req Dt bq b0 b1)
    plamGo (chk _) (just _) nothing = miss
    plamGo (chk _) nothing _ = miss
    plamGo (chk′ _) _ _ = miss
    plamGo miss _ _ = miss

-- tinc against a Trunc type
check′-sound k σ rs {Γ = Γ} m {A = T} G FΓ (f-tinc Fa) FT eq with eqMode m run in req
... | true = ⊥-elim (fail≢ok eq)
... | false with viewTrunc k σ T in veq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok A with check-sound k σ rs m G FΓ Fa (viewTrunc-Frag k σ (GoodSig.frag G) FT veq) eq
...     | chk Da = chk (⇐-tinc (viewTrunc-≈ k σ (GoodSig.frag G) FT veq) req Da)
...     | chk′ _ = miss
...     | miss   = miss

-- tsquash against a Trunc type
check′-sound k σ rs {Γ = Γ} m {A = T} G FΓ (f-tsquash {x = x} {y = y} {r = r} Fx Fy Fr) FT eq with eqMode m run in req
... | true = ⊥-elim (fail≢ok eq)
... | false with viewTrunc k σ T in veq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok A
    with tsquashChkPeel m (check k σ rs Γ m x (trunc A)) (check k σ rs Γ m y (trunc A)) (check k σ rs Γ m r ivl) eq
...     | xu , yu , ru , xeq , yeq , rreq , ceq
      with check-sound k σ rs m G FΓ Fx (f-trunc (viewTrunc-Frag k σ (GoodSig.frag G) FT veq)) xeq
         | check-sound k σ rs m G FΓ Fy (f-trunc (viewTrunc-Frag k σ (GoodSig.frag G) FT veq)) yeq
         | check-sound k σ rs m G FΓ Fr f-ivl rreq
...       | chk Dx | chk Dy | chk Dr =
            chk (⇐-tsquash (viewTrunc-≈ k σ (GoodSig.frag G) FT veq) req Dx Dy Dr ceq)
...       | _ | _ | _ = miss

-- qcls against a Quot type
check′-sound k σ rs {Γ = Γ} m {A = T} G FΓ (f-qcls Fa) FT eq with eqMode m run in req
... | true = ⊥-elim (fail≢ok eq)
... | false with viewQuot k σ T in veq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok (A , R) with check-sound k σ rs m G FΓ Fa (proj₁ (viewQuot-Frag k σ (GoodSig.frag G) FT veq)) eq
...     | chk Da = chk (⇐-qcls (viewQuot-≈ k σ (GoodSig.frag G) FT veq) req Da)
...     | chk′ _ = miss
...     | miss   = miss

-- qeq against a Quot type
check′-sound k σ rs {Γ = Γ} m {A = T} G FΓ (f-qeq {a = a} {b = b} {rel = rel} {r = r} Fa Fb Frel Fr) FT eq with eqMode m run in req
... | true = ⊥-elim (fail≢ok eq)
... | false with viewQuot k σ T in veq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok (A , R)
    with qeqChkPeel m
           (check k σ rs Γ m a A)
           (check k σ rs Γ m b A)
           (check k σ rs Γ m rel (app (app R a) b))
           (check k σ rs Γ m r ivl) eq
...     | au , bu , relu , ru , aeq , beq , releq , rreq , ceq
      with viewQuot-Frag k σ (GoodSig.frag G) FT veq
...       | FA , FR
          with check-sound k σ rs m G FΓ Fa FA aeq
             | check-sound k σ rs m G FΓ Fb FA beq
             | check-sound k σ rs m G FΓ Frel (f-app (f-app FR Fa) Fb) releq
             | check-sound k σ rs m G FΓ Fr f-ivl rreq
...         | chk Da | chk Db | chk Drel | chk Dr =
              chk (⇐-qeq (viewQuot-≈ k σ (GoodSig.frag G) FT veq) req Da Db Drel Dr ceq)
...         | _ | _ | _ | _ = miss

-- qsquash against a path type in Quot
check′-sound k σ rs {Γ = Γ} m {A = T} {u = u} G FΓ (f-qsquash {p = p} {q = q} {r = r} Fp Fq Fr) FT eq with eqMode m run in req
... | true = ⊥-elim (fail≢ok eq)
... | false with viewPath k σ T in vpeq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok (Q , x , y) with viewQuot k σ Q in vqeq
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok (A₁ , R₁) with strengthen A₁ in saeq
...       | fail _ = ⊥-elim (fail≢ok eq)
...       | ok A with strengthen R₁ in sreq
...         | fail _ = ⊥-elim (fail≢ok eq)
...         | ok R
        with tsquashChkPeel m
               (check k σ rs Γ m p (pathP (wk (quot A R)) x y))
               (check k σ rs Γ m q (pathP (wk (quot A R)) x y))
               (check k σ rs Γ m r ivl) eq
...           | pu , qu , ru , peq , qeq′ , rreq , ceq =
  let fs = GoodSig.frag G
      FQ , Fx , Fy = viewPath-Frag k σ fs FT vpeq
      FA₁ , FR₁ = viewQuot-Frag k σ fs FQ vqeq
      eqA = strengthen-sound A₁ saeq
      eqR = strengthen-sound R₁ sreq
      FA = Frag-unren suc A (subst Frag eqA FA₁)
      FR = Frag-unren suc R (subst Frag eqR FR₁)
      FP = f-pathP (Frag-wk (f-quot FA FR)) Fx Fy
      cQ = subst (λ X → σ ⊢[ spec ] Q ≈ quot X (wk R)) eqA
             (subst (λ Y → σ ⊢[ spec ] Q ≈ quot A₁ Y) eqR
               (viewQuot-≈ k σ fs FQ vqeq))
      cT = ≈-trans (viewPath-≈ k σ fs FT vpeq) (≈-pathPc cQ ≈-refl ≈-refl)
  in qsqGo cT
       (check-sound k σ rs m G FΓ Fp FP peq)
       (check-sound k σ rs m G FΓ Fq FP qeq′)
       (check-sound k σ rs m G FΓ Fr f-ivl rreq)
  where
    qsqGo : σ ⊢[ spec ] T ≈ pathP (wk (quot A R)) x y
      → Chk {σ} Γ m p (pathP (wk (quot A R)) x y) pu
      → Chk {σ} Γ m q (pathP (wk (quot A R)) x y) qu
      → Chk {σ} Γ m r ivl ru
      → Chk {σ} Γ m (qsquash p q r) T u
    qsqGo cT (chk Dp) (chk Dq) (chk Dr) = chk (⇐-qsquash cT req Dp Dq Dr ceq)
    qsqGo _ (chk _) (chk _) (chk′ _) = miss
    qsqGo _ (chk _) (chk _) miss = miss
    qsqGo _ (chk _) (chk′ _) _ = miss
    qsqGo _ (chk _) miss _ = miss
    qsqGo _ (chk′ _) _ _ = miss
    qsqGo _ miss _ _ = miss

-- pair against a type: viewProd, then the components
check′-sound k σ rs {Γ = Γ} m {A = T} G FΓ (f-pair {a = a} {b = b} Fa Fb) FT eq with viewProd k σ T in veq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (A , B)
    with pairChkPeel k σ m A B (check k σ rs Γ m a A) (check k σ rs Γ m b B) eq
...   | au , bu , naeq , nbeq , aeq , beq , ceq with viewProd-Frag k σ (GoodSig.frag G) FT veq
...     | FA , FB with check-sound k σ rs m G FΓ Fa FA aeq | check-sound k σ rs m G FΓ Fb FB beq
...       | chk Da | chk Db =
            chk (⇐-pair (viewProd-≈ k σ (GoodSig.frag G) FT veq)
                  (notIvl-≡ k σ naeq) (notIvl-≡ k σ nbeq) Da Db ceq)
...       | _ | _ = miss

-- let (a, b) = e in t against a type: the scrutinee is inferred and
-- viewed as a product, the body checked under the two binders
check′-sound k σ rs {Γ = Γ} m {A = T} G FΓ (f-letp {e = e} {t = t} Fe Ft) FT eq with infer k σ rs Γ m e in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (E , eu) with viewProd k σ E in veq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok (A , B) with check k σ (extRec (extRec rs false false) false false)
                             (ext (ext Γ affine A) affine (wk B)) m t (wk (wk T)) in teq
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok (ub Vec.∷ ua Vec.∷ tus) with checkBound m affine ub in bb
...       | fail _ = ⊥-elim (fail≢ok eq)
...       | ok tt with checkBound m affine ua in ba
...         | fail _ = ⊥-elim (fail≢ok eq)
...         | ok tt with infer-sound k σ rs m false G FΓ Fe ieq
...           | inf FE De c _ with viewProd-Frag k σ (GoodSig.frag G) FE veq
...             | FA , FB with check-sound k σ (extRec (extRec rs false false) false false) m G
                                (FragCtx-ext (FragCtx-ext FΓ FA) (Frag-wk FB)) Ft (Frag-wk (Frag-wk FT)) teq
...               | chk Dt = chk (⇐-letp De (≈-trans c (viewProd-≈ k σ (GoodSig.frag G) FE veq)) Dt bb ba eq)
...               | chk′ _ = miss
...               | miss = miss
check′-sound k σ rs {Γ = Γ} m {A = T} G FΓ (f-letp {e = e} {t = t} Fe Ft) FT eq
    | ok (E , eu) | ok (A , B) | ok (ub Vec.∷ ua Vec.∷ tus) | ok tt | ok tt | inf′ _ = miss
check′-sound k σ rs {Γ = Γ} m {A = T} G FΓ (f-letp {e = e} {t = t} Fe Ft) FT eq
    | ok (E , eu) | ok (A , B) | ok (ub Vec.∷ ua Vec.∷ tus) | ok tt | ok tt | miss = miss

-- everything else: checkAgainst (the clauses match the term so that
-- the witness stays a variable and is passed on whole)
check′-sound k σ rs m {e = var _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = typ} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = pi _ _ _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = app _ _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = nat} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = ze} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = su _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = unit} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = one} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = empty} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = dty _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = ctor _ _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = mData _ _ ars _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = mNat _ _ _ _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = mEmp _ _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = mUnit _ _ _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = idt _ _ _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = rwt _ _ _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = def _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = ann _ _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = prod _ _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = nu _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = ucons _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = f32ty} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = word wbool []} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = f32 _ _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = ivl} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = i0} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = i1} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = pathP _ _ _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = papp _ _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = coe _ _ _ _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = hcom _ _ _ _ _ _ _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = trunc _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = trec _ _ _ _ _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = quot _ _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = qind _ _ _ _ _ _ _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq
check′-sound k σ rs m {e = pdiscr _ _} G FΓ Fe FA eq = checkAgainst-sound k σ rs m G FΓ Fe FA eq

-- A pair step at a declared family is the source pair: ⇐-unfS when
-- the seed infers, ⇐-unfC when it is checked at the head. A pair step
-- at a bare stream is checked at a Π, which fails.
check′-sound k σ rs {Γ = Γ} m {A = T} {u = uses} G FΓ (f-unf {s = seed} {f = pair h t} Fs (f-pair Fh Ft) fs-step) FT eq
  with infer k σ rs Γ m seed in ieq
... | fail e = seedAtHead eq
  where
    -- with on famGoal rewrites eq′ to the ok branch, which is chain.
    -- The binds then peel by clause. The recursive calls are with
    -- scrutinees of onSeed, on Fs and on f-pair.
    seedAtHead :
      famCheck k σ rs Γ m seed (pair h t) T e ≡ ok uses
      → Chk {σ} Γ m (unf seed (pair h t)) T uses
    seedAtHead eq′ with famGoal k σ T in geq
    ... | fail _ = ⊥-elim (fail≢ok eq′)
    ... | ok goal = step (pack eq′ (>>=-ok geq))
      where
        chain : Result (UseVec _)
        chain =
          viewProd k σ goal >>= λ (A , _) →
          check k σ rs Γ m seed A >>= λ su →
          check k σ (setGuard rs) Γ m (pair h t) goal >>= λ fu →
          checkUnfold k σ m rs (pair h t) >>
          combine m su fu

        Packed : Set
        Packed =
          Σ (Tm _) (λ A →
          Σ (Tm _) (λ B →
          Σ (UseVec _) (λ su →
          Σ (UseVec _) (λ pu →
          Σ (Tm _) (λ T′ →
            viewProd k σ goal ≡ ok (A , B)
            × check k σ rs Γ m seed A ≡ ok su
            × check k σ (setGuard rs) Γ m (pair h t) goal ≡ ok pu
            × combine m su pu ≡ ok uses
            × whnf k σ T ≡ ok T′
            × famGoalOf T′ ≡ ok goal)))))

        pack : chain ≡ ok uses
             → (∃ λ T′ → whnf k σ T ≡ ok T′ × famGoalOf T′ ≡ ok goal)
             → Packed
        pack eqv (T′ , wheq , fgeq) = packV (>>=-ok eqv)
          where
            packV :
              (∃ λ p → viewProd k σ goal ≡ ok p ×
                ((λ (A , _) →
                    check k σ rs Γ m seed A >>= λ su →
                    check k σ (setGuard rs) Γ m (pair h t) goal >>= λ fu →
                    checkUnfold k σ m rs (pair h t) >>
                    combine m su fu)
                 p ≡ ok uses))
              → Packed
            packV ((A , B) , veq , eq1) = packS (>>=-ok eq1)
              where
                packS :
                  (∃ λ su → check k σ rs Γ m seed A ≡ ok su ×
                    (check k σ (setGuard rs) Γ m (pair h t) goal >>= λ fu →
                     checkUnfold k σ m rs (pair h t) >>
                     combine m su fu)
                    ≡ ok uses)
                  → Packed
                packS (seedU , seq , eq2) = packP (>>=-ok eq2)
                  where
                    packP :
                      (∃ λ pu →
                        check k σ (setGuard rs) Γ m (pair h t) goal ≡ ok pu ×
                        (checkUnfold k σ m rs (pair h t) >>
                         combine m seedU pu)
                        ≡ ok uses)
                      → Packed
                    packP (pu , peq , eq3) = packU (>>=-ok eq3)
                      where
                        packU :
                          (∃ λ y →
                            checkUnfold k σ m rs (pair h t) ≡ ok y ×
                            combine m seedU pu ≡ ok uses)
                          → Packed
                        packU (_ , _ , eq4) =
                          A , B , seedU , pu , T′ , veq , seq , peq , eq4 , wheq , fgeq

        step : Packed → Chk {σ} Γ m (unf seed (pair h t)) T uses
        step (A , B , seedU , pu , T′ , veq , seq , peq , eq4 , wheq , fgeq) = onSeed
          where
            Fgoal = famGoalOf-Frag (whnf-Frag k σ (GoodSig.frag G) FT wheq) fgeq
            FA = proj₁ (viewProd-Frag k σ (GoodSig.frag G) Fgoal veq)
            onSeed : Chk {σ} Γ m (unf seed (pair h t)) T uses
            onSeed with check-sound k σ rs m G FΓ Fs FA seq
            ... | chk Ds = onPair
              where
                onPair : Chk {σ} Γ m (unf seed (pair h t)) T uses
                onPair with check-sound k σ (setGuard rs) m G FΓ (f-pair Fh Ft) Fgoal peq
                ... | chk Dp =
                  chk (⇐-unfC Ds
                        (whnf-≈ k σ (GoodSig.frag G) FT wheq)
                        (famGoalOf-step {T = T′} {G = goal} {A = A} fgeq)
                        (viewProd-≈ k σ (GoodSig.frag G) Fgoal veq)
                        Dp eq4)
                ... | chk′ _ = miss
                ... | miss = miss
            ... | chk′ _ = miss
            ... | miss = miss
... | ok (S , seedU) with unfStep k σ T S in seq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (goal , true) = atFam eq
  where
    atFam :
      (check k σ (setGuard rs) Γ m (pair h t) goal >>= λ fu →
       checkUnfold k σ m rs (pair h t) >>
       combine m seedU fu)
      ≡ ok uses
      → Chk {σ} Γ m (unf seed (pair h t)) T uses
    atFam eq′ with check k σ (setGuard rs) Γ m (pair h t) goal in peq
    ... | fail _ = ⊥-elim (fail≢ok eq′)
    ... | ok _ with checkUnfold k σ m rs (pair h t)
    ... | fail _ = ⊥-elim (fail≢ok eq′)
    ... | ok tt = fromSeed (infer-sound k σ rs m false G FΓ Fs ieq)
      where
        fromSeed : Inf {σ} Γ m seed S seedU → Chk {σ} Γ m (unf seed (pair h t)) T uses
        fromSeed (inf FS Ds ≈-refl _) with >>=-ok seq
        ... | T′ , wheq , steq with check-sound k σ (setGuard rs) m G FΓ (f-pair Fh Ft)
                                    (unfStepOf-Frag S T′ FS (whnf-Frag k σ (GoodSig.frag G) FT wheq) steq) peq
        ... | chk Dp = chk (⇐-unfS Ds (whnf-≈ k σ (GoodSig.frag G) FT wheq) steq Dp eq′)
        ... | chk′ _ = miss
        ... | miss = miss
        fromSeed (inf _ _ (≈-sym _) _) = miss
        fromSeed (inf _ _ (≈-trans _ _) _) = miss
        fromSeed (inf _ _ (≈-step _) _) = miss
        fromSeed (inf′ _) = miss
        fromSeed miss = miss
... | ok (goal , false) = atStr eq
  where
    atStr :
      ((whnf k σ T >>= λ T′ →
         guard "bare ν is not a stream" (lamForm T′)) >>
       check k σ rs Γ m (pair h t)
             (pi affine S (wk goal)) >>= λ fu →
       checkUnfold k σ m rs (pair h t) >>
       combine m seedU fu)
      ≡ ok uses
      → Chk {σ} Γ m (unf seed (pair h t)) T uses
    atStr eq′ with whnf k σ T
    ... | fail _ = ⊥-elim (fail≢ok eq′)
    ... | ok T′ with lamForm T′
    ... | false = ⊥-elim (fail≢ok eq′)
    ... | true with check k σ rs Γ m (pair h t) (pi affine S (wk goal))
    ... | fail _ = ⊥-elim (fail≢ok eq′)
    ... | ok _ = miss

-- unfold seed (λ _ → (h, t)). A stream is the λ (⇐-unf, ⇐-unfA).
-- A declared family refuses the λ. The accepted step there is the
-- source pair (⇐-unfS, ⇐-unfC).
check′-sound k σ {n = n} rs {Γ = Γ} m {A = T} {u = uses} G FΓ
    (f-unf {s = seed} Fs (f-lam {q = q} {A = A} {t = pair h t} FA (f-pair Fh Ft)) fs-pair) FT eq
  with infer k σ rs Γ m seed in ieq
... | fail _ = seedChk eq
  where
    seedChk :
      (check k σ rs Γ m seed A >>= λ seedU →
       unfStep k σ T A >>= λ (goal , fam) →
       (if fam then fail famLam else ok tt) >>
       (if fam then ok tt else whnf k σ T >>= λ T′ → guard "bare ν is not a stream" (lamForm T′)) >>
       (if eqQty q reuse then isCopy k σ A >>= guard notCopy else ok tt) >>
       check k σ (extRec (if fam then setGuard rs else rs) false false) (ext Γ q A) m (pair h t) (wk goal) >>= λ bodyU →
       let (u₀ , us) = headTailU bodyU
       in checkBound m q u₀ >>
          checkUnfold k σ m rs (lam q A (pair h t)) >>
          combine m seedU us)
      ≡ ok uses
      → Chk {σ} Γ m (unf seed (lam q A (pair h t))) T uses
    seedChk eq′ with check k σ rs Γ m seed A in seq
    ... | fail _ = ⊥-elim (fail≢ok eq′)
    ... | ok seedU with unfStep k σ T A in ustep
    ... | fail _ = ⊥-elim (fail≢ok eq′)
    ... | ok (goal , true) = ⊥-elim (fail≢ok eq′)
    ... | ok (goal , false) = streamA eq′
      where
        streamA :
          ((if false then ok tt else whnf k σ T >>= λ T′ → guard "bare ν is not a stream" (lamForm T′)) >>
           (if eqQty q reuse then isCopy k σ A >>= guard notCopy else ok tt) >>
           check k σ (extRec rs false false) (ext Γ q A) m (pair h t) (wk goal) >>= λ bodyU →
           let (u₀ , us) = headTailU bodyU
           in checkBound m q u₀ >>
              checkUnfold k σ m rs (lam q A (pair h t)) >>
              combine m seedU us)
          ≡ ok uses
          → Chk {σ} Γ m (unf seed (lam q A (pair h t))) T uses
        streamA eq1 = onWhnf eq1
          where
            onUnf : (T′ : Tm n) → whnf k σ T ≡ ok T′ → lamForm T′ ≡ true
              → unfStepOf A T′ ≡ ok (goal , false)
              → (u₀ : Use) (bus : UseVec n)
              → check k σ (extRec rs false false) (ext Γ q A) m (pair h t) (wk goal) ≡ ok (u₀ Vec.∷ bus)
              → checkBound m q u₀ ≡ ok tt
              → (checkUnfold k σ m rs (lam q A (pair h t)) >> combine m seedU bus) ≡ ok uses
              → Chk {σ} Γ m (unf seed (lam q A (pair h t))) T uses
            onUnf T′ wheq leq sEq u₀ bus beq bb eq2 with checkUnfold k σ m rs (lam q A (pair h t))
            ... | fail _ = ⊥-elim (fail≢ok eq2)
            ... | ok tt = fromSeed (check-sound k σ rs m G FΓ Fs FA seq)
              where
                Eh : Tm n
                Eh = proj₁ (lamForm-inv (whnf-Frag k σ (GoodSig.frag G) FT wheq) leq)
                shp : T′ ≡ nu (prod (wk Eh) (var Fin.zero))
                shp = proj₂ (lamForm-inv (whnf-Frag k σ (GoodSig.frag G) FT wheq) leq)
                fromSeed : Chk {σ} Γ m seed A seedU → Chk {σ} Γ m (unf seed (lam q A (pair h t))) T uses
                fromSeed (chk Ds) with check-sound k σ (extRec rs false false) m G
                                       (FragCtx-ext FΓ FA) (f-pair Fh Ft)
                                       (Frag-wk (unfStepOf-Frag A T′ FA (whnf-Frag k σ (GoodSig.frag G) FT wheq) sEq)) beq
                ... | chk Dp = chk (⇐-unfA Ds (whnf-≈ k σ (GoodSig.frag G) FT wheq) sEq shp Dp bb eq2)
                ... | chk′ _ = miss
                ... | miss = miss
                fromSeed (chk′ _) = miss
                fromSeed miss = miss
            onBnd : (T′ : Tm n) → whnf k σ T ≡ ok T′ → lamForm T′ ≡ true
              → unfStepOf A T′ ≡ ok (goal , false)
              → (u₀ : Use) (bus : UseVec n)
              → check k σ (extRec rs false false) (ext Γ q A) m (pair h t) (wk goal) ≡ ok (u₀ Vec.∷ bus)
              → (checkBound m q u₀ >> checkUnfold k σ m rs (lam q A (pair h t)) >> combine m seedU bus) ≡ ok uses
              → Chk {σ} Γ m (unf seed (lam q A (pair h t))) T uses
            onBnd T′ wheq leq sEq u₀ bus beq eq2 with checkBound m q u₀ in bb
            ... | fail _ = ⊥-elim (fail≢ok eq2)
            ... | ok tt = onUnf T′ wheq leq sEq u₀ bus beq bb eq2
            onChk : (T′ : Tm n) → whnf k σ T ≡ ok T′ → lamForm T′ ≡ true
              → unfStepOf A T′ ≡ ok (goal , false)
              → (check k σ (extRec rs false false) (ext Γ q A) m (pair h t) (wk goal) >>= λ bodyU →
                 let (u₀ , us) = headTailU bodyU in
                 checkBound m q u₀ >> checkUnfold k σ m rs (lam q A (pair h t)) >> combine m seedU us)
                ≡ ok uses → Chk {σ} Γ m (unf seed (lam q A (pair h t))) T uses
            onChk T′ wheq leq sEq eq2 with check k σ (extRec rs false false) (ext Γ q A) m (pair h t) (wk goal) in beq
            ... | fail _ = ⊥-elim (fail≢ok eq2)
            ... | ok (u₀ Vec.∷ bus) = onBnd T′ wheq leq sEq u₀ bus beq eq2
            onLam : (T′ : Tm n) → whnf k σ T ≡ ok T′
              → (guard "bare ν is not a stream" (lamForm T′) >>
                 (if eqQty q reuse then isCopy k σ A >>= guard notCopy else ok tt) >>
                 check k σ (extRec rs false false) (ext Γ q A) m (pair h t) (wk goal) >>= λ bodyU →
                 let (u₀ , us) = headTailU bodyU in
                 checkBound m q u₀ >> checkUnfold k σ m rs (lam q A (pair h t)) >> combine m seedU us)
                ≡ ok uses → Chk {σ} Γ m (unf seed (lam q A (pair h t))) T uses
            onLam T′ wheq eq2 with lamForm T′ in leq
            ... | false = ⊥-elim (fail≢ok eq2)
            ... | true with (if eqQty q reuse then isCopy k σ A >>= guard notCopy else ok tt)
            ... | fail _ = ⊥-elim (fail≢ok eq2)
            ... | ok tt =
              let T″ , weq2 , sEq0 = >>=-ok ustep
                  sEq = subst (λ z → unfStepOf A z ≡ ok (goal , false))
                              (sym (ok-inj (trans (sym wheq) weq2))) sEq0
              in onChk T′ wheq leq sEq eq2
            onWhnf :
              ((if false then ok tt else whnf k σ T >>= λ T′ → guard "bare ν is not a stream" (lamForm T′)) >>
               (if eqQty q reuse then isCopy k σ A >>= guard notCopy else ok tt) >>
               check k σ (extRec (if false then setGuard rs else rs) false false) (ext Γ q A) m (pair h t) (wk goal) >>= λ bodyU →
               let (u₀ , us) = headTailU bodyU in
               checkBound m q u₀ >> checkUnfold k σ m rs (lam q A (pair h t)) >> combine m seedU us)
              ≡ ok uses → Chk {σ} Γ m (unf seed (lam q A (pair h t))) T uses
            onWhnf eq2 with whnf k σ T in wheq
            ... | fail _ = ⊥-elim (fail≢ok eq2)
            ... | ok T′ = onLam T′ wheq eq2
... | ok (S , seedU) with conv k σ A S in aeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with unfStep k σ T S in seq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (goal , true) = ⊥-elim (fail≢ok eq)
... | ok (goal , false) = unfFalse eq
  where
    unfFalse :
      ((if false then ok tt else whnf k σ T >>= λ T′ → guard "bare ν is not a stream" (lamForm T′)) >>
       (if eqQty q reuse then isCopy k σ S >>= guard notCopy else ok tt) >>
       check k σ (extRec (if false then setGuard rs else rs) false false) (ext Γ q S) m (pair h t) (wk goal) >>= λ bodyU →
       let (u₀ , us) = headTailU bodyU
       in checkBound m q u₀ >>
          checkUnfold k σ m rs (lam q A (pair h t)) >>
          combine m seedU us)
      ≡ ok uses
      → Chk {σ} Γ m (unf seed (lam q A (pair h t))) T uses
    unfFalse eq′ = onWhnf eq′
      where
        onUnf : (T′ : Tm n) → whnf k σ T ≡ ok T′ → lamForm T′ ≡ true
          → unfStepOf S T′ ≡ ok (goal , false)
          → (u₀ : Use) (bus : UseVec n) → check k σ (extRec rs false false) (ext Γ q S) m (pair h t) (wk goal) ≡ ok (u₀ Vec.∷ bus)
          → checkBound m q u₀ ≡ ok tt
          → (checkUnfold k σ m rs (lam q A (pair h t)) >> combine m seedU bus) ≡ ok uses
          → Chk {σ} Γ m (unf seed (lam q A (pair h t))) T uses
        onUnf T′ wheq leq steq u₀ bus beq bb eq′ with checkUnfold k σ m rs (lam q A (pair h t))
        ... | fail _ = ⊥-elim (fail≢ok eq′)
        ... | ok tt = streamYes (infer-sound k σ rs m false G FΓ Fs ieq)
          where
            Eh : Tm n
            Eh = proj₁ (lamForm-inv (whnf-Frag k σ (GoodSig.frag G) FT wheq) leq)
            shp : T′ ≡ nu (prod (wk Eh) (var Fin.zero))
            shp = proj₂ (lamForm-inv (whnf-Frag k σ (GoodSig.frag G) FT wheq) leq)
            streamYes : Inf {σ} Γ m seed S seedU → Chk {σ} Γ m (unf seed (lam q A (pair h t))) T uses
            streamYes (inf FS Ds ≈-refl _) with check-sound k σ (extRec rs false false) m G (FragCtx-ext FΓ FS)
                                            (f-pair Fh Ft) (Frag-wk (unfStepOf-Frag S T′ FS (whnf-Frag k σ (GoodSig.frag G) FT wheq) steq)) beq
            ... | chk Dp = chk (⇐-unf Ds (conv-sound k σ (GoodSig.frag G) FA FS aeq)
                                   (whnf-≈ k σ (GoodSig.frag G) FT wheq) steq shp Dp bb eq′)
            ... | chk′ _ = miss
            ... | miss = miss
            streamYes (inf _ _ (≈-sym _) _) = miss
            streamYes (inf _ _ (≈-trans _ _) _) = miss
            streamYes (inf _ _ (≈-step _) _) = miss
            streamYes (inf′ _) = miss
            streamYes miss = miss
        onBnd : (T′ : Tm n) → whnf k σ T ≡ ok T′ → lamForm T′ ≡ true
          → unfStepOf S T′ ≡ ok (goal , false)
          → (u₀ : Use) (bus : UseVec n) → check k σ (extRec rs false false) (ext Γ q S) m (pair h t) (wk goal) ≡ ok (u₀ Vec.∷ bus)
          → (checkBound m q u₀ >> checkUnfold k σ m rs (lam q A (pair h t)) >> combine m seedU bus) ≡ ok uses
          → Chk {σ} Γ m (unf seed (lam q A (pair h t))) T uses
        onBnd T′ wheq leq steq u₀ bus beq eq′ with checkBound m q u₀ in bb
        ... | fail _ = ⊥-elim (fail≢ok eq′)
        ... | ok tt = onUnf T′ wheq leq steq u₀ bus beq bb eq′
        onChk : (T′ : Tm n) → whnf k σ T ≡ ok T′ → lamForm T′ ≡ true
          → unfStepOf S T′ ≡ ok (goal , false)
          → (check k σ (extRec rs false false) (ext Γ q S) m (pair h t) (wk goal) >>= λ bodyU →
             let (u₀ , us) = headTailU bodyU in
             checkBound m q u₀ >> checkUnfold k σ m rs (lam q A (pair h t)) >> combine m seedU us)
            ≡ ok uses → Chk {σ} Γ m (unf seed (lam q A (pair h t))) T uses
        onChk T′ wheq leq steq eq′ with check k σ (extRec rs false false) (ext Γ q S) m (pair h t) (wk goal) in beq
        ... | fail _ = ⊥-elim (fail≢ok eq′)
        ... | ok (u₀ Vec.∷ bus) = onBnd T′ wheq leq steq u₀ bus beq eq′
        onLam : (T′ : Tm n) → whnf k σ T ≡ ok T′
          → (guard "bare ν is not a stream" (lamForm T′) >>
             (if eqQty q reuse then isCopy k σ S >>= guard notCopy else ok tt) >>
             check k σ (extRec rs false false) (ext Γ q S) m (pair h t) (wk goal) >>= λ bodyU →
             let (u₀ , us) = headTailU bodyU in
             checkBound m q u₀ >> checkUnfold k σ m rs (lam q A (pair h t)) >> combine m seedU us)
            ≡ ok uses → Chk {σ} Γ m (unf seed (lam q A (pair h t))) T uses
        onLam T′ wheq eq′ with lamForm T′ in leq
        ... | false = ⊥-elim (fail≢ok eq′)
        ... | true with (if eqQty q reuse then isCopy k σ S >>= guard notCopy else ok tt)
        ... | fail _ = ⊥-elim (fail≢ok eq′)
        ... | ok tt =
          let T″ , weq2 , steq0 = >>=-ok seq
              steq = subst (λ z → unfStepOf S z ≡ ok (goal , false))
                           (sym (ok-inj (trans (sym wheq) weq2))) steq0
          in onChk T′ wheq leq steq eq′
        onWhnf : ((if false then ok tt else whnf k σ T >>= λ T′ → guard "bare ν is not a stream" (lamForm T′)) >>
                  (if eqQty q reuse then isCopy k σ S >>= guard notCopy else ok tt) >>
                  check k σ (extRec (if false then setGuard rs else rs) false false) (ext Γ q S) m (pair h t) (wk goal) >>= λ bodyU →
                  let (u₀ , us) = headTailU bodyU in
                  checkBound m q u₀ >> checkUnfold k σ m rs (lam q A (pair h t)) >> combine m seedU us)
                 ≡ ok uses → Chk {σ} Γ m (unf seed (lam q A (pair h t))) T uses
        onWhnf eq′ with whnf k σ T in wheq
        ... | fail _ = ⊥-elim (fail≢ok eq′)
        ... | ok T′ = onLam T′ wheq eq′

------------------------------------------------------------------------
-- checkLam: the λ's fragment witness is matched here, once the view of
-- the expected type is known.
------------------------------------------------------------------------

checkLam-sound k σ rs m G FΓ Fe FT (fail _) peq eq = inferConv-sound k σ rs m G FΓ Fe FT eq
checkLam-sound k σ rs {Γ = Γ} m {T = T} G FΓ (f-lam {q = q} {A = A} {t = t} FA Ft) FT (ok (q′ , A′ , B)) peq eq with eqQty q q′ in qqeq
... | false = ⊥-elim (fail≢ok eq)
... | true with eqQty-sound q q′ qqeq
...   | refl with checkTy k σ rs Γ A in teq
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok tt with conv k σ A A′ in ceq
...       | fail _ = ⊥-elim (fail≢ok eq)
...       | ok tt with (if eqQty q reuse then isCopy k σ A′ >>= guard notCopy else ok tt) in req
...         | fail _ = ⊥-elim (fail≢ok eq)
...         | ok tt
            with lamChkPeel k σ m q B (check′ k σ (lamRec rs) (ext Γ q A′) m t B) eq
...           | u₀ , us , neq , beq , bq , refl
              with viewPi-Frag k σ (GoodSig.frag G) FT peq | checkTy-sound k σ rs G FΓ FA teq
                 | check′-sound k σ (lamRec rs) m G (FragCtx-ext FΓ (proj₁ (viewPi-Frag k σ (GoodSig.frag G) FT peq))) Ft (proj₂ (viewPi-Frag k σ (GoodSig.frag G) FT peq)) beq
...             | FA′ , FB | ty WA | chk Dt = chk (⇐-lam WA (viewPi-≈ k σ (GoodSig.frag G) FT peq)
                  (conv-sound k σ (GoodSig.frag G) FA FA′ ceq) (copyOk-sound k σ q (GoodSig.frag G) FA′ req)
                  (notIvl-≡ k σ neq) Dt bq)
...             | _ | ty _ | chk′ _ = miss
...             | _ | ty _ | miss = miss
...             | _ | ty-miss | _ = miss
checkLam-sound k σ rs m G FΓ f-var FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ f-typ FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-pi _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-app _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ f-nat FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ f-ze FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-su _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ f-unit FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ f-one FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ f-empty FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ f-dty FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ f-ctor FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-mData _ _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-mNat _ _ _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-mEmp _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-mUnit _ _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-idt _ _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ f-rfl FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-rwt _ _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ f-def FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-ann _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-prod _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-pair _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-letp _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-nu _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-unf _ _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-ucons _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ f-f32ty FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ f-wbool FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-f32 _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ f-ivl FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ f-i0 FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ f-i1 FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-pathP _ _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-plam _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-papp _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-coe _ _ _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-hcom _ _ _ _ _ _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-trunc _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-tinc _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-tsquash _ _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-trec _ _ _ _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-quot _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-qcls _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-qeq _ _ _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-qsquash _ _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-qind _ _ _ _ _ _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)
checkLam-sound k σ rs m G FΓ (f-pdiscr _ _) FT (ok _) peq eq = ⊥-elim (fail≢ok eq)

------------------------------------------------------------------------
-- checkAgainst: a constructor spine against a data type, else infer.
------------------------------------------------------------------------

checkAgainst-sound k σ rs {Γ = Γ} m {e} {A} G FΓ Fe FA eq with viewData k σ A in veq | ctorSpine e
... | fail _ | _ = inferConv-sound k σ rs m G FΓ Fe FA eq
... | ok _ | nothing = inferConv-sound k σ rs m G FΓ Fe FA eq
... | ok (di , params , idxs) | just (di′ , ci , args) with di ≡ᵇ di′
...   | false = inferConv-sound k σ rs m G FΓ Fe FA eq
...   | true with viewData-sound k σ veq
...     | A′ , d , args′ , wheq , leq , sp′ , lenA , peq , ieq′
      with checkCtorApp-sound k σ rs m G FΓ Fe
             (subst FragL (sym peq) (FragL-take (nparams d) (proj₂ (Frag-Spine sp′ (whnf-Frag k σ (GoodSig.frag G) FA wheq)))))
             (Frag-appsFrom f-dty (FragL-++
               (subst FragL (sym peq) (FragL-take (nparams d) (proj₂ (Frag-Spine sp′ (whnf-Frag k σ (GoodSig.frag G) FA wheq)))))
               (subst FragL (sym ieq′) (FragL-drop (nparams d) (proj₂ (Frag-Spine sp′ (whnf-Frag k σ (GoodSig.frag G) FA wheq)))))))
             leq eq
...       | nothing = miss
...       | just (as , ci′ , c , T , R , sp , keq , ip , Ar , cR) =
  let pieq : params ++ idxs ≡ args′
      pieq = trans (cong₂ _++_ peq ieq′) (take++drop≡id (nparams d) args′)
      lps : length params ≡ nparams d
      lps = trans (cong length peq)
              (trans (length-take (nparams d) args′)
                (trans (cong (nparams d ⊓_) lenA) (m≤n⇒m⊓n≡m (m≤m+n (nparams d) (nidxs d)))))
      lidx : length idxs ≡ nidxs d
      lidx = trans (cong length ieq′)
               (trans (length-drop (nparams d) args′)
                 (trans (cong (_∸ nparams d) lenA) (m+n∸m≡n (nparams d) (nidxs d))))
  in chk (⇐-ctor sp
       (≈-trans (whnf-≈ k σ (GoodSig.frag G) FA wheq)
         (≈-≡ (trans (Spine-≡ sp′) (cong (appsFrom (dty di)) (sym pieq)))))
       leq lps lidx keq ip Ar cR)

------------------------------------------------------------------------
-- inferCtorSpine / checkCtorApp: along the constructor telescope, from
-- the head of the spine.
------------------------------------------------------------------------

inferCtorSpine-sound k σ rs m {di} {ps} {d = d} G FΓ (f-ctor {i = di′} {j = ci}) Fps leq eq with di ≡ᵇ di′ in deq
... | false = ⊥-elim (fail≢ok eq)
... | true with ≡ᵇ-sound {di} {di′} deq
...   | refl rewrite leq with lookupCtor d ci in keq
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok c with instParams k σ (closed (Ctor.ctype c)) ps in ipeq
...       | fail _ = ⊥-elim (fail≢ok eq)
...       | ok rest with ok-inj eq
...         | refl with instParams-sound k σ (GoodSig.frag G)
                          (Frag-closed (FragCtors-lookup (proj₂ (FragSig.datas (GoodSig.frag G) di d leq)) keq))
                          Fps (Tel-ren fromZero (GoodSig.tel G di d leq ci c keq)) ipeq
...           | ip , Frest , tlR = just ([] , ci , c , rest , sp-[] , keq , ip , args-[] , Frest , tlR)
inferCtorSpine-sound k σ rs {Γ = Γ} m {di} {ps} {d = d} G FΓ (f-app {f = f} {a = a} Ff Fa) Fps leq eq
  with inferCtorSpine k σ rs Γ m di ps f in feq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (tele , fu) with whnf k σ tele in wheq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok ty′ with inferCtorSpine-sound k σ rs m G FΓ Ff Fps leq feq
...     | nothing = nothing
...     | just (as , ci , c , T , sp , keq , ip , Ar , Fty , tl) with Tel-whnf k σ tl wheq
...       | refl with tl | Fty
...         | tel-end sp-[] _ | _ = ⊥-elim (fail≢ok eq)
...         | tel-end (sp-snoc _) _ | _ = ⊥-elim (fail≢ok eq)
...         | tel-pi {q = q} {A = A} {B = B} tl′ | f-pi FA FB with check k σ rs Γ (fieldMode q m) a A in aeq
...           | fail _ = ⊥-elim (fail≢ok eq)
...           | ok au with fieldUses k σ q m A au fu in ceq
...             | fail _ = ⊥-elim (fail≢ok eq)
...             | ok uses with ok-inj eq
...               | refl = fromArg (check-sound k σ rs (fieldMode q m) G FΓ Fa FA aeq)
  where
    fromArg : Chk {σ} Γ (fieldMode q m) a A au
      → Maybe (∃ λ as′ → ∃ λ ci′ → ∃ λ c′ → ∃ λ T′
        → Spine (ctor di ci′) as′ (app f a) × (lookupCtor d ci′ ≡ ok c′)
        × InstParams σ (closed (Ctor.ctype c′)) ps T′
        × (σ , Γ ⊢[ m ] T′ ▹ as′ ⇝ inst B a ⊣ uses) × Frag (inst B a) × Tel di (nparams d + nidxs d) (inst B a))
    fromArg (chk Da) = just (as ++ (a ∷ []) , ci , c , T , sp-snoc sp , keq , ip
                        , fieldUses-sound k σ (GoodSig.frag G) FA Ar ≈-refl Da ceq
                        , Frag-inst FB Fa , Tel-sub _ tl′)
    fromArg (chk′ _) = nothing
    fromArg miss = nothing
inferCtorSpine-sound k σ rs m G FΓ f-var Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ f-typ Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-pi _ _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-lam _ _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ f-nat Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ f-ze Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-su _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ f-unit Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ f-one Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ f-empty Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ f-dty Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-mData _ _ _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-mNat _ _ _ _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-mEmp _ _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-mUnit _ _ _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-idt _ _ _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ f-rfl Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-rwt _ _ _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ f-def Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-ann _ _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-prod _ _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-pair _ _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-letp _ _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-nu _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-unf _ _ _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-ucons _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ f-f32ty Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ f-wbool Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-f32 _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ f-ivl Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ f-i0 Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ f-i1 Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-pathP _ _ _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-plam _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-papp _ _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-coe _ _ _ _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-hcom _ _ _ _ _ _ _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-trunc _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-tinc _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-tsquash _ _ _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-trec _ _ _ _ _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-quot _ _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-qcls _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-qeq _ _ _ _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-qsquash _ _ _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-qind _ _ _ _ _ _ _) Fps leq eq = ⊥-elim (fail≢ok eq)
inferCtorSpine-sound k σ rs m G FΓ (f-pdiscr _ _) Fps leq eq = ⊥-elim (fail≢ok eq)

checkCtorApp-sound k σ rs {Γ = Γ} m {di} {ps} {e} {X} G FΓ Fe Fps FX leq eq
  with inferCtorSpine k σ rs Γ m di ps e in seq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (R , u′) with whnf k σ R in wheq
...   | fail _ = ⊥-elim (fail≢ok eq)
...   | ok R′ with inferCtorSpine-sound k σ rs m G FΓ Fe Fps leq seq
...     | nothing = nothing
...     | just (as , ci , c , T , sp , keq , ip , Ar , FR , tl) with Tel-whnf k σ tl wheq
...       | refl with tl
...         | tel-pi _ = ⊥-elim (fail≢ok eq)
...         | tel-end sp-[] _ with conv k σ (dty di) X in ceq
...           | fail _ = ⊥-elim (fail≢ok eq)
...           | ok tt with ok-inj eq
...             | refl = just (as , ci , c , T , R , sp , keq , ip , Ar , conv-sound k σ (GoodSig.frag G) FR FX ceq)
checkCtorApp-sound k σ rs {Γ = Γ} m {di} {ps} {e} {X} G FΓ Fe Fps FX leq eq | ok (R , u′) | ok R′ | just (as , ci , c , T , sp , keq , ip , Ar , FR , tl) | refl | tel-end (sp-snoc {f = f} {a = a} _) _ with conv k σ (app f a) X in ceq
...           | fail _ = ⊥-elim (fail≢ok eq)
...           | ok tt with ok-inj eq
...             | refl = just (as , ci , c , T , R , sp , keq , ip , Ar , conv-sound k σ (GoodSig.frag G) FR FX ceq)

------------------------------------------------------------------------
-- checkBr: one branch along its constructor's telescope.
------------------------------------------------------------------------

checkBr-sound k σ rs {Γ = Γ} m di ci sm {np} {ty = brTy} {br} {q = q} {D = D} {P} {args} {u = u} G FΓ Fty Fbr FD FP hP Fargs tl npeq eq
  with whnf k σ brTy in wheq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok ty′ with Tel-whnf k σ tl wheq
...   | refl with tl | Fty
...     | tel-end {as = as} sp-[] len | _ rewrite npeq =
      brEnd (check-sound k σ rs m G FΓ Fbr
             (Frag-appsFrom (f-lam FD FP) (FragL-++ (FragL-drop np fl-[]) (fl-∷ (Frag-appsFrom f-ctor Fargs) fl-[]))) eq)
  where
    brEnd : Chk {σ} Γ m br (appsFrom (lam q D P) (drop np [] ++ (appsFrom (ctor di ci) args ∷ []))) u
      → Maybe (∃ λ X′ → BrTy σ di ci np brTy P args X′ × (σ , Γ ⊢[ m ] br ⇐ X′ ⊣ u))
    brEnd (chk Db) = just (_ , bt-end sp-[] ≈-refl , ⇐-≈ Db (motApp-β (drop np [])))
    brEnd (chk′ _) = nothing
    brEnd miss = nothing
...     | tel-end {as = as} (sp-snoc {a = a} sp) len | _
        rewrite Spine→unspine head-dty (sp-snoc {a = a} sp) | npeq =
      brEnd (check-sound k σ rs m G FΓ Fbr
             (Frag-appsFrom (f-lam FD FP)
               (FragL-++ (FragL-drop np (proj₂ (Frag-Spine (sp-snoc {a = a} sp) Fty))) (fl-∷ (Frag-appsFrom f-ctor Fargs) fl-[]))) eq)
  where
    brEnd : Chk {σ} Γ m br (appsFrom (lam q D P) (drop np as ++ (appsFrom (ctor di ci) args ∷ []))) u
      → Maybe (∃ λ X′ → BrTy σ di ci np brTy P args X′ × (σ , Γ ⊢[ m ] br ⇐ X′ ⊣ u))
    brEnd (chk Db) = just (_ , bt-end (sp-snoc sp) ≈-refl , ⇐-≈ Db (motApp-β (drop np as)))
    brEnd (chk′ _) = nothing
    brEnd miss = nothing
...     | tel-pi {q = q} {A = A} {B = B} tl′ | f-pi FA FB
        with checkBrPi-sound k σ rs m di ci sm G FΓ FA FB Fbr FD FP hP Fargs tl′ npeq eq
...       | just (X , bt , Dbr) = just (X , bt , Dbr)
...       | nothing = nothing

-- the branch must be a λ for the next constructor argument
checkBrPi-sound k σ rs {Γ = Γ} m di ci sm {np = np} {q = q} {A = A} {B = B} {q′ = mq} {D = D} {P = P} {args = args} G FΓ FA FB (f-lam {q = q′} {A = A′} {t = t} FA′ Ft) FD FP hP Fargs tl npeq eq
  with eqQty q q′ in qqeq
... | false = ⊥-elim (fail≢ok eq)
... | true with eqQty-sound q q′ qqeq
...   | refl with checkTy k σ rs Γ A′ in teq
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok tt with conv k σ A′ A in ceq
...       | fail _ = ⊥-elim (fail≢ok eq)
...       | ok tt with (if eqQty q reuse then isCopy k σ A >>= guard notCopy else ok tt) in req
...         | fail _ = ⊥-elim (fail≢ok eq)
...         | ok tt
          with checkBr k σ (brRec rs sm di A) (ext Γ q A) m di ci sm B t (lam mq (wk D) (ren (lift suc) P))
                 (renList suc args ++ (var zero ∷ [])) in beq
...         | fail _ = ⊥-elim (fail≢ok eq)
...         | ok (u₀ Vec.∷ us) with checkBound m q u₀ in bq
...           | fail _ = ⊥-elim (fail≢ok eq)
...           | ok tt with ok-inj eq
...             | refl = brLam (checkTy-sound k σ rs G FΓ FA′ teq)
                              (checkBr-sound k σ (brRec rs sm di A) m di ci sm G (FragCtx-ext FΓ FA) FB Ft (Frag-wk FD)
                                 (Frag-ren (lift suc) FP) (ren-notIvl (lift suc) hP) (FragL-++ (FragL-ren suc Fargs) (fl-∷ f-var fl-[])) tl npeq beq)
  where
    brLam : TyR σ Γ A′
      → Maybe (∃ λ X → BrTy σ di ci np B (ren (lift suc) P) (renList suc args ++ (var zero ∷ [])) X
               × (σ , ext Γ q A ⊢[ m ] t ⇐ X ⊣ (u₀ Vec.∷ us)))
      → Maybe (∃ λ X → BrTy σ di ci np (pi q A B) P args X × (σ , Γ ⊢[ m ] lam q′ A′ t ⇐ X ⊣ us))
    brLam (ty WA) (just (X , bt , Dt)) =
      just (pi q A X
      , bt-pi ≈-refl (copyOk-sound k σ q (GoodSig.frag G) FA req) bt
      , ⇐-lam WA ≈-refl
          (conv-sound k σ (GoodSig.frag G) FA′ FA ceq)
          (copyOk-sound k σ q (GoodSig.frag G) FA req)
          (BrTy-notIvl (ren-notIvl (lift suc) hP) bt) Dt bq)
    brLam (ty _) nothing = nothing
    brLam ty-miss _ = nothing
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB f-var FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB f-typ FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-pi _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-app _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB f-nat FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB f-ze FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-su _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB f-unit FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB f-one FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB f-empty FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB f-dty FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB f-ctor FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-mData _ _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-mNat _ _ _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-mEmp _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-mUnit _ _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-idt _ _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB f-rfl FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-rwt _ _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB f-def FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-ann _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-prod _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-pair _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-letp _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-nu _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-unf _ _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-ucons _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB f-f32ty FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB f-wbool FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-f32 _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB f-ivl FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB f-i0 FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB f-i1 FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-pathP _ _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-plam _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-papp _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-coe _ _ _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-hcom _ _ _ _ _ _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-trunc _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-tinc _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-tsquash _ _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-trec _ _ _ _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-quot _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-qcls _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-qeq _ _ _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-qsquash _ _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-qind _ _ _ _ _ _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)
checkBrPi-sound k σ rs m di ci sm G FΓ FA FB (f-pdiscr _ _) FD FP _ Fargs tl npeq eq = ⊥-elim (fail≢ok eq)

------------------------------------------------------------------------
-- checkBranches: one branch per constructor, in order.
------------------------------------------------------------------------

checkBranches-sound k σ rs m di sm G FΓ Fps Fis FD FP _ fl-[] co-[] npeq lps eq with ok-inj eq
... | refl = just brs-[]
checkBranches-sound k σ rs m di sm G FΓ Fps Fis FD FP _ (fl-∷ _ _) co-[] npeq lps eq = ⊥-elim (fail≢ok eq)
checkBranches-sound k σ {n} rs {Γ = Γ} m di sm {np} {params = params} {is} {D = D} {P} {ci} G FΓ Fps Fis FD FP _ fl-[] (co-∷ {c} {cs} Fc tlc rest) npeq lps eq
  with instParams k σ (closed (Ctor.ctype c)) params in ipeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tele with instParams-sound k σ (GoodSig.frag G) (Frag-closed Fc) Fps (Tel-ren fromZero tlc) ipeq
...   | ip , Fty , tl rewrite npeq with clashes k σ np is tele in cleq
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok true = ⊥-elim (fail≢ok eq)
...     | ok false = ⊥-elim (fail≢ok eq)
checkBranches-sound k σ {n} rs {Γ = Γ} m di sm {np} {params = params} {is} {q = q} {D = D} {P} {ci} G FΓ Fps Fis FD FP hP (fl-∷ {t = b} {ts = bs} Fb Fbs′) (co-∷ {c} {cs} Fc tlc rest) npeq lps eq
  with instParams k σ (closed (Ctor.ctype c)) params in ipeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tele with instParams-sound k σ (GoodSig.frag G) (Frag-closed Fc) Fps (Tel-ren fromZero tlc) ipeq
...   | ip , Fty , tl rewrite npeq with clashes k σ np is tele in cleq
...     | fail _ = ⊥-elim (fail≢ok eq)
...     | ok true = skipRest (checkBranches-sound k σ rs m di sm G FΓ Fps Fis FD FP hP Fbs′ rest npeq lps
                               (proj₂ (>>-ok {r = guard _ (armLams (piCount tele) b)} eq)))
  where
    skipRest : ∀ {v} → Maybe (σ , Γ ⊢[ m ] bs brs⟨ di , params , is , P , suc ci ⟩ cs ⊣ v)
      → Maybe (σ , Γ ⊢[ m ] (b ∷ bs) brs⟨ di , params , is , P , ci ⟩ (c ∷ cs) ⊣ v)
    skipRest (just rest) = just (brs-skip ip
      (subst (λ k′ → Clash σ k′ is tele) (sym lps)
        (subst (λ xs → Clash σ np xs tele) (renList-id is)
          (clashes-sound k σ (λ x → x) (GoodSig.frag G) Fis Fty tl cleq)))
      rest)
    skipRest nothing = nothing
...     | ok false with checkBr k σ rs Γ m di ci sm tele b (lam q D P) [] in beq
...       | fail _ = ⊥-elim (fail≢ok eq)
...       | ok u with checkBranches k σ rs Γ m di sm params is (lam q D P) (suc ci) cs bs in ceq
...         | fail _ = ⊥-elim (fail≢ok eq)
...         | ok v with ok-inj eq
...           | refl = consRest (checkBr-sound k σ rs m di ci sm G FΓ Fty Fb FD FP hP fl-[] tl npeq beq)
                               (checkBranches-sound k σ rs m di sm G FΓ Fps Fis FD FP hP Fbs′ rest npeq lps ceq)
  where
    consRest : ∀ {u v} → Maybe (∃ λ X → BrTy σ di ci np tele P [] X × (σ , Γ ⊢[ m ] b ⇐ X ⊣ u))
      → Maybe (σ , Γ ⊢[ m ] bs brs⟨ di , params , is , P , suc ci ⟩ cs ⊣ v)
      → Maybe (σ , Γ ⊢[ m ] (b ∷ bs) brs⟨ di , params , is , P , ci ⟩ (c ∷ cs) ⊣ combineAlt m u v)
    consRest (just (X , bt , Db)) (just rest) =
      just (brs-∷ ip (subst (λ k′ → BrTy σ di ci k′ tele P [] X) (sym lps) bt) Db rest)
    consRest (just _) nothing = nothing
    consRest nothing _ = nothing

------------------------------------------------------------------------
-- checkMotive
------------------------------------------------------------------------

checkMotive-sound k σ rs {Γ = Γ} {di} {params = params} {P} G FΓ Fps FP fi-[] eq =
  mot0 (checkTy-sound k σ (extRec rs false false) G (FragCtx-ext FΓ (Frag-appsFrom f-dty Fps)) FP eq)
  where
    mot0 : TyR σ (ext Γ affine (appsFrom (dty di) params)) P → Maybe (MotiveOk σ Γ di params [] P)
    mot0 (ty WA) = just WA
    mot0 ty-miss = nothing
checkMotive-sound k σ rs {Γ = Γ} {di} {params = params} {P} G FΓ Fps FP (fi-∷ {q = q} {T = T} {ixs = rest} FT Frest) eq
  with check k σ (extRec rs false false) (ext Γ q (closed T)) spec P
         (motiveTail di (renList suc params ++ (var zero ∷ [])) rest) in ceq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok u = motIx (check-sound k σ (extRec rs false false) spec G (FragCtx-ext FΓ (Frag-closed FT)) FP
                  (Frag-motiveTail di (FragL-++ (FragL-ren suc Fps) (fl-∷ f-var fl-[])) Frest) ceq)
  where
    motIx : Chk {σ} (ext Γ q (closed T)) spec P
              (motiveTail di (renList suc params ++ (var zero ∷ [])) rest) u
      → Maybe (MotiveOk σ Γ di params ((q , T) ∷ rest) P)
    motIx (chk Dp) = just (u , Dp)
    motIx (chk′ _) = nothing
    motIx miss = nothing

------------------------------------------------------------------------
-- checkTy: Type, a kind, or a small type (infer then conv with Type).
------------------------------------------------------------------------

checkTy-el k σ rs {A = A} G FΓ FA ieq ceq with infer-sound k σ rs spec false G FΓ FA ieq
... | inf FT D c _ = ty (type-el D (≈-trans c (conv-sound k σ (GoodSig.frag G) FT f-typ ceq)))
... | inf′ _ = ty-miss
... | miss = ty-miss

checkTy-sound k σ rs G FΓ f-typ eq = ty type-Type
checkTy-sound k σ rs {Γ = Γ} G FΓ (f-pi {q = q} {A = A} {B = B} FA FB) eq with checkTy k σ rs Γ A in aeq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt = piDom (checkTy-sound k σ rs G FΓ FA aeq)
  where
    piDom : TyR σ Γ A → TyR σ Γ (pi q A B)
    piDom (ty WA) with checkTy-sound k σ (extRec rs false false) G (FragCtx-ext FΓ FA) FB eq
    ... | ty WB = ty (type-pi WA WB)
    ... | ty-miss = ty-miss
    piDom ty-miss = ty-miss
-- infer reduces at once
checkTy-sound k σ rs {Γ = Γ} G FΓ (f-var {x = x}) eq = ty (type-el ⇒-var-spec (conv-sound k σ (GoodSig.frag G) (FΓ x) f-typ eq))
checkTy-sound k σ rs G FΓ f-nat eq = ty (type-el ⇒-nat (conv-sound k σ (GoodSig.frag G) f-typ f-typ eq))
checkTy-sound k σ rs G FΓ f-unit eq = ty (type-el ⇒-unit (conv-sound k σ (GoodSig.frag G) f-typ f-typ eq))
checkTy-sound k σ rs G FΓ f-empty eq = ty (type-el ⇒-empty (conv-sound k σ (GoodSig.frag G) f-typ f-typ eq))
checkTy-sound k σ rs G FΓ f-f32ty eq = ty (type-el ⇒-f32ty (conv-sound k σ (GoodSig.frag G) f-typ f-typ eq))
checkTy-sound k σ rs G FΓ f-wbool eq = ty (type-el ⇒-wboolty (conv-sound k σ (GoodSig.frag G) f-typ f-typ eq))
checkTy-sound k σ rs G FΓ f-ze eq = ty (type-el ⇒-ze (conv-sound k σ (GoodSig.frag G) f-nat f-typ eq))
checkTy-sound k σ rs G FΓ f-one eq = ty (type-el ⇒-one (conv-sound k σ (GoodSig.frag G) f-unit f-typ eq))
checkTy-sound k σ rs G FΓ f-i0 eq = ty (type-el (⇒-i0 refl) (conv-sound k σ (GoodSig.frag G) f-ivl f-typ eq))
checkTy-sound k σ rs G FΓ f-i1 eq = ty (type-el (⇒-i1 refl) (conv-sound k σ (GoodSig.frag G) f-ivl f-typ eq))
checkTy-sound k σ {n} rs G FΓ (f-ctor {i = i} {j = j}) eq
  with lookupData σ i in leq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok d with guard "constructor requires an expected data type" (nparams d ≡ᵇ 0) in geq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with guard "constructor requires an expected data type" (nidxs d ≡ᵇ 0) in nq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok tt with lookupCtor d j in keq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok c = ⊥-elim (ctorNotType k (GoodSig.frag G) c eq)
checkTy-sound k σ rs G FΓ f-rfl eq = ⊥-elim (fail≢ok eq)
checkTy-sound k σ rs G FΓ f-ivl eq = ⊥-elim (fail≢ok eq)
checkTy-sound k σ rs G FΓ (f-plam _) eq = ⊥-elim (fail≢ok eq)
checkTy-sound k σ rs G FΓ (f-tinc _) eq = ⊥-elim (fail≢ok eq)
checkTy-sound k σ rs G FΓ (f-tsquash _ _ _) eq = ⊥-elim (fail≢ok eq)
checkTy-sound k σ rs G FΓ (f-qcls _) eq = ⊥-elim (fail≢ok eq)
checkTy-sound k σ rs G FΓ (f-qeq _ _ _ _) eq = ⊥-elim (fail≢ok eq)
checkTy-sound k σ rs G FΓ (f-qsquash _ _ _) eq = ⊥-elim (fail≢ok eq)
-- infer is stuck on a subterm. The clauses match the term, not the
-- fragment witness, which is passed on whole.
checkTy-sound k σ rs {Γ = Γ} {A = A@(lam _ _ _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(app _ _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(su _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(dty _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(mData _ _ ars _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(mNat _ _ _ _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(mEmp _ _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(mUnit _ _ _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(idt _ _ _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(rwt _ _ _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(def _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(ann _ _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(prod _ _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(pair _ _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(letp _ _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(nu _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(unf _ _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(ucons _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(f32 _ _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(pathP _ _ _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(papp _ _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(coe _ _ _ _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(hcom _ _ _ _ _ _ _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(trunc _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(trec _ _ _ _ _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(quot _ _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(qind _ _ _ _ _ _ _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq
checkTy-sound k σ rs {Γ = Γ} {A = A@(pdiscr _ _)} G FΓ Fe eq with infer k σ rs Γ spec A in ieq
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (T , _) = checkTy-el k σ rs G FΓ Fe ieq eq

------------------------------------------------------------------------
-- Boundary projection (Check.bdry) is sound for ≈ᵇ and preserves Frag.
------------------------------------------------------------------------

bdryPapp-sound k σ {Γ′ = Γ′} {τ = τ} {p₀ = p₀} {r₀ = r₀} {p′ = p′} {r′ = r′} G FΓ′ Fτ sok Fp₀ Fp′ Fr′ Dp Dr .(ok i0) iev-i0 wheq
  with infer k σ neutralRec Γ′ spec p₀ in ieq
... | fail _ = just (≈ᵇ-papp Dp Dr , f-papp Fp′ Fr′)
... | ok (E , u) = finish0 (viewPath k σ E) refl (infer-sound k σ neutralRec spec false G FΓ′ Fp₀ ieq)
  where
    finish0 : (vp : Result (Tm _ × Tm _ × Tm _)) → viewPath k σ E ≡ vp
      → Inf {σ} Γ′ spec p₀ E u
      → Maybe ((σ , _ ⊢ papp (sub τ p₀) (sub τ r₀) ≈ᵇ bdryEnd true k σ τ (ok (E , u)) p′ r′)
               × Frag (bdryEnd true k σ τ (ok (E , u)) p′ r′))
    finish0 (fail _) veq _ rewrite veq = just (≈ᵇ-papp Dp Dr , f-papp Fp′ Fr′)
    finish0 (ok (A , u0 , u1)) veq (inf FE Dp₀ cE _) rewrite veq =
      let fs = GoodSig.frag G
          _ , Fu0 , _ = viewPath-Frag k σ fs FE veq
      in just (≈ᵇ-trans
                 (≈ᵇ-papp (≈ᵇ-conv ≈-refl) (≈ᵇ-trans Dr (≈ᵇ-conv (whnf-≈ k σ fs Fr′ wheq))))
                 (≈ᵇ-p0 sok Dp₀ (≈-trans cE (viewPath-≈ k σ fs FE veq)))
              , Frag-sub Fτ Fu0)
    finish0 (ok _) veq (inf′ _) rewrite veq = nothing
    finish0 (ok _) veq miss     rewrite veq = nothing
bdryPapp-sound k σ {Γ′ = Γ′} {τ = τ} {p₀ = p₀} {r₀ = r₀} {p′ = p′} {r′ = r′} G FΓ′ Fτ sok Fp₀ Fp′ Fr′ Dp Dr .(ok i1) iev-i1 wheq
  with infer k σ neutralRec Γ′ spec p₀ in ieq
... | fail _ = just (≈ᵇ-papp Dp Dr , f-papp Fp′ Fr′)
... | ok (E , u) = finish1 (viewPath k σ E) refl (infer-sound k σ neutralRec spec false G FΓ′ Fp₀ ieq)
  where
    finish1 : (vp : Result (Tm _ × Tm _ × Tm _)) → viewPath k σ E ≡ vp
      → Inf {σ} Γ′ spec p₀ E u
      → Maybe ((σ , _ ⊢ papp (sub τ p₀) (sub τ r₀) ≈ᵇ bdryEnd false k σ τ (ok (E , u)) p′ r′)
               × Frag (bdryEnd false k σ τ (ok (E , u)) p′ r′))
    finish1 (fail _) veq _ rewrite veq = just (≈ᵇ-papp Dp Dr , f-papp Fp′ Fr′)
    finish1 (ok (A , u0 , u1)) veq (inf FE Dp₀ cE _) rewrite veq =
      let fs = GoodSig.frag G
          _ , _ , Fu1 = viewPath-Frag k σ fs FE veq
      in just (≈ᵇ-trans
                 (≈ᵇ-papp (≈ᵇ-conv ≈-refl) (≈ᵇ-trans Dr (≈ᵇ-conv (whnf-≈ k σ fs Fr′ wheq))))
                 (≈ᵇ-p1 sok Dp₀ (≈-trans cE (viewPath-≈ k σ fs FE veq)))
              , Frag-sub Fτ Fu1)
    finish1 (ok _) veq (inf′ _) rewrite veq = nothing
    finish1 (ok _) veq miss     rewrite veq = nothing
bdryPapp-sound _ _ _ _ _ _ _ Fp′ Fr′ Dp Dr w (iev-no .w) _ =
  just (≈ᵇ-papp Dp Dr , f-papp Fp′ Fr′)

bdry-sound _ _ _ _ Fτ _ (f-var {x}) = just (≈ᵇ-conv ≈-refl , Fτ x)
bdry-sound _ _ _ _ _  _ f-typ       = just (≈ᵇ-conv ≈-refl , f-typ)
bdry-sound k σ G FΓ′ Fτ sok (f-pi {q = q} {A = A} FA FB) =
  m2 (λ (DA , FA′) (DB , FB′) → ≈ᵇ-pi DA DB , f-pi FA′ FB′)
    (bdry-sound k σ G FΓ′ Fτ sok FA)
    (bdry-sound k σ G (FragCtx-ext FΓ′ FA) (FragS-lifts Fτ) (sub-lift q A sok) FB)
bdry-sound k σ G FΓ′ Fτ sok (f-lam {q = q} {A = A} FA Fu) =
  m2 (λ (DA , FA′) (Du , Fu′) → ≈ᵇ-lam DA Du , f-lam FA′ Fu′)
    (bdry-sound k σ G FΓ′ Fτ sok FA)
    (bdry-sound k σ G (FragCtx-ext FΓ′ FA) (FragS-lifts Fτ) (sub-lift q A sok) Fu)
bdry-sound k σ G FΓ′ Fτ sok (f-app Ff Fa) =
  m2 (λ (Df , Ff′) (Da , Fa′) → ≈ᵇ-app Df Da , f-app Ff′ Fa′)
    (bdry-sound k σ G FΓ′ Fτ sok Ff)
    (bdry-sound k σ G FΓ′ Fτ sok Fa)
bdry-sound _ _ _ _ _  _ f-nat       = just (≈ᵇ-conv ≈-refl , f-nat)
bdry-sound _ _ _ _ _  _ f-ze        = just (≈ᵇ-conv ≈-refl , f-ze)
bdry-sound k σ G FΓ′ Fτ sok (f-su Fu) =
  m1 (λ (Du , Fu′) → ≈ᵇ-su Du , f-su Fu′) (bdry-sound k σ G FΓ′ Fτ sok Fu)
bdry-sound _ _ _ _ _  _ f-unit      = just (≈ᵇ-conv ≈-refl , f-unit)
bdry-sound _ _ _ _ _  _ f-one       = just (≈ᵇ-conv ≈-refl , f-one)
bdry-sound _ _ _ _ _  _ f-empty     = just (≈ᵇ-conv ≈-refl , f-empty)
bdry-sound _ _ _ _ _  _ f-dty       = just (≈ᵇ-conv ≈-refl , f-dty)
bdry-sound _ _ _ _ _  _ f-ctor      = just (≈ᵇ-conv ≈-refl , f-ctor)
bdry-sound k σ G FΓ′ Fτ sok (f-mData Fe FP Fbs) =
  m2 (λ (De , Fe′) (Dbs , Fbs′) → ≈ᵇ-mData De Dbs , f-mData Fe′ (Frag-sub (FragS-lifts Fτ) FP) Fbs′)
    (bdry-sound k σ G FΓ′ Fτ sok Fe)
    (bdryList-sound k σ G FΓ′ Fτ sok Fbs)
bdry-sound k σ G FΓ′ Fτ sok (f-mNat Fe FP Fz Fs) =
  m4 (λ (De , Fe′) (DP , FP′) (Dz , Fz′) (Ds , Fs′) → ≈ᵇ-mNat De DP Dz Ds , f-mNat Fe′ FP′ Fz′ Fs′)
    (bdry-sound k σ G FΓ′ Fτ sok Fe)
    (bdry-sound k σ G (FragCtx-ext FΓ′ f-nat) (FragS-lifts Fτ) (sub-lift affine nat sok) FP)
    (bdry-sound k σ G FΓ′ Fτ sok Fz)
    (bdry-sound k σ G (FragCtx-ext FΓ′ f-nat) (FragS-lifts Fτ) (sub-lift affine nat sok) Fs)
bdry-sound k σ G FΓ′ Fτ sok (f-mEmp Fe FP) =
  m2 (λ (De , Fe′) (DP , FP′) → ≈ᵇ-mEmp De DP , f-mEmp Fe′ FP′)
    (bdry-sound k σ G FΓ′ Fτ sok Fe)
    (bdry-sound k σ G (FragCtx-ext FΓ′ f-empty) (FragS-lifts Fτ) (sub-lift affine empty sok) FP)
bdry-sound k σ G FΓ′ Fτ sok (f-mUnit Fe FP Fu) =
  m3 (λ (De , Fe′) (DP , FP′) (Du , Fu′) → ≈ᵇ-mUnit De DP Du , f-mUnit Fe′ FP′ Fu′)
    (bdry-sound k σ G FΓ′ Fτ sok Fe)
    (bdry-sound k σ G (FragCtx-ext FΓ′ f-unit) (FragS-lifts Fτ) (sub-lift affine unit sok) FP)
    (bdry-sound k σ G FΓ′ Fτ sok Fu)
bdry-sound k σ G FΓ′ Fτ sok (f-idt FA Fa Fb) =
  m3 (λ (DA , FA′) (Da , Fa′) (Db , Fb′) → ≈ᵇ-idt DA Da Db , f-idt FA′ Fa′ Fb′)
    (bdry-sound k σ G FΓ′ Fτ sok FA)
    (bdry-sound k σ G FΓ′ Fτ sok Fa)
    (bdry-sound k σ G FΓ′ Fτ sok Fb)
bdry-sound _ _ _ _ _  _ f-rfl       = just (≈ᵇ-conv ≈-refl , f-rfl)
bdry-sound k σ G FΓ′ Fτ sok (f-rwt Fe FP Fu) =
  m2 (λ (De , Fe′) (Du , Fu′) → ≈ᵇ-rwt De Du , f-rwt Fe′ (Frag-sub (FragS-lifts Fτ) FP) Fu′)
    (bdry-sound k σ G FΓ′ Fτ sok Fe)
    (bdry-sound k σ G FΓ′ Fτ sok Fu)
bdry-sound _ _ _ _ _  _ f-def       = just (≈ᵇ-conv ≈-refl , f-def)
bdry-sound k σ G FΓ′ Fτ sok (f-ann Fe FA) =
  m2 (λ (De , Fe′) (DA , FA′) → ≈ᵇ-ann De DA , f-ann Fe′ FA′)
    (bdry-sound k σ G FΓ′ Fτ sok Fe)
    (bdry-sound k σ G FΓ′ Fτ sok FA)
bdry-sound k σ G FΓ′ Fτ sok (f-prod FA FB) =
  m2 (λ (DA , FA′) (DB , FB′) → ≈ᵇ-prod DA DB , f-prod FA′ FB′)
    (bdry-sound k σ G FΓ′ Fτ sok FA)
    (bdry-sound k σ G FΓ′ Fτ sok FB)
bdry-sound k σ G FΓ′ Fτ sok (f-pair Fa Fb) =
  m2 (λ (Da , Fa′) (Db , Fb′) → ≈ᵇ-pair Da Db , f-pair Fa′ Fb′)
    (bdry-sound k σ G FΓ′ Fτ sok Fa)
    (bdry-sound k σ G FΓ′ Fτ sok Fb)
bdry-sound _ _ _ _ Fτ _ (f-letp Fe Fu) = just (≈ᵇ-conv ≈-refl , Frag-sub Fτ (f-letp Fe Fu))
bdry-sound _ _ _ _ Fτ _ (f-nu FF)      = just (≈ᵇ-conv ≈-refl , Frag-sub Fτ (f-nu FF))
bdry-sound _ _ _ _ Fτ _ (f-unf Fs Ff sh) = just (≈ᵇ-conv ≈-refl , Frag-sub Fτ (f-unf Fs Ff sh))
bdry-sound k σ G FΓ′ Fτ sok (f-ucons Fs) =
  m1 (λ (Ds , Fs′) → ≈ᵇ-ucons Ds , f-ucons Fs′) (bdry-sound k σ G FΓ′ Fτ sok Fs)
bdry-sound _ _ _ _ _  _ f-f32ty     = just (≈ᵇ-conv ≈-refl , f-f32ty)
bdry-sound _ _ _ _ Fτ _ f-wbool     = just (≈ᵇ-conv ≈-refl , Frag-sub Fτ f-wbool)
bdry-sound _ _ _ _ Fτ _ (f-f32 Fts) = just (≈ᵇ-conv ≈-refl , Frag-sub Fτ (f-f32 Fts))
bdry-sound _ _ _ _ _  _ f-ivl       = just (≈ᵇ-conv ≈-refl , f-ivl)
bdry-sound _ _ _ _ _  _ f-i0        = just (≈ᵇ-conv ≈-refl , f-i0)
bdry-sound _ _ _ _ _  _ f-i1        = just (≈ᵇ-conv ≈-refl , f-i1)
bdry-sound k σ G FΓ′ Fτ sok (f-pathP FA Fa0 Fa1) =
  m3 (λ (DA , FA′) (Da0 , Fa0′) (Da1 , Fa1′) → ≈ᵇ-pathP DA Da0 Da1 , f-pathP FA′ Fa0′ Fa1′)
    (bdry-sound k σ G (FragCtx-ext FΓ′ f-ivl) (FragS-lifts Fτ) (sub-lift reuse ivl sok) FA)
    (bdry-sound k σ G FΓ′ Fτ sok Fa0)
    (bdry-sound k σ G FΓ′ Fτ sok Fa1)
bdry-sound k σ G FΓ′ Fτ sok (f-plam Fu) =
  m1 (λ (Du , Fu′) → ≈ᵇ-plam Du , f-plam Fu′)
    (bdry-sound k σ G (FragCtx-ext FΓ′ f-ivl) (FragS-lifts Fτ) (sub-lift reuse ivl sok) Fu)
bdry-sound k σ {Γ′ = Γ′} {τ = τ} G FΓ′ Fτ sok (f-papp {p = p₀} {r = r₀} Fp₀ Fr₀) =
  let r′ = bdry k σ Γ′ τ r₀
  in m2Bind
       (λ (Dp , Fp′) (Dr , Fr′) →
         bdryPapp-sound k σ {p₀ = p₀} {r₀ = r₀} G FΓ′ Fτ sok Fp₀ Fp′ Fr′ Dp Dr (whnf k σ r′) (iEndView (whnf k σ r′)) refl)
       (bdry-sound k σ G FΓ′ Fτ sok Fp₀)
       (bdry-sound k σ G FΓ′ Fτ sok Fr₀)
bdry-sound k σ G FΓ′ Fτ sok (f-coe Fr₀ Fs₀ FA₀ Fe₀) =
  bdryCoe-sound
    (bdry-sound k σ G FΓ′ Fτ sok Fr₀)
    (bdry-sound k σ G FΓ′ Fτ sok Fs₀)
    (bdry-sound k σ G (FragCtx-ext FΓ′ f-ivl) (FragS-lifts Fτ) (sub-lift reuse ivl sok) FA₀)
    (bdry-sound k σ G FΓ′ Fτ sok Fe₀)
bdry-sound k σ {Γ′ = Γ′} {Δ = Δ} {τ = τ} G FΓ′ Fτ sok (f-hcom {r = r₀} {s = s₀} {A = A₀} {x = x₀} {u0 = u0₀} {u1 = u1₀} {c = c₀} Fr₀ Fs₀ FA₀ Fx₀ Fu0₀ Fu1₀ Fc₀) =
  let FΓ″ = FragCtx-ext FΓ′ f-ivl
      Fτ′  = FragS-lifts Fτ
      sok′ = sub-lift reuse ivl sok
  in bdryHcom-sound k σ Γ′ Δ τ r₀ s₀ A₀ x₀ u0₀ u1₀ c₀ (GoodSig.frag G)
       (bdry-sound k σ G FΓ′ Fτ sok Fr₀)
       (bdry-sound k σ G FΓ′ Fτ sok Fs₀)
       (bdry-sound k σ G FΓ″ Fτ′ sok′ FA₀)
       (bdry-sound k σ G FΓ′ Fτ sok Fx₀)
       (bdry-sound k σ G FΓ″ Fτ′ sok′ Fu0₀)
       (bdry-sound k σ G FΓ″ Fτ′ sok′ Fu1₀)
       (bdry-sound k σ G FΓ″ Fτ′ sok′ Fc₀)
       (λ ceq → argChk (check-sound k σ neutralRec spec G FΓ′ Fx₀ f-ivl ceq))
       (λ Dx₀ → bdry-sound k σ G FΓ″ (FragS-consσ (Frag-sub Fτ Fx₀) Fτ) (sub-consI sok Dx₀) Fc₀)
       (λ ceq → argChk (check-sound k σ neutralRec spec G FΓ′ Fs₀ f-ivl ceq))
       (λ Ds₀ → bdry-sound k σ G FΓ″ (FragS-consσ (Frag-sub Fτ Fs₀) Fτ) (sub-consI sok Ds₀) Fu0₀)
       (λ Ds₀ → bdry-sound k σ G FΓ″ (FragS-consσ (Frag-sub Fτ Fs₀) Fτ) (sub-consI sok Ds₀) Fu1₀)
bdry-sound k σ G FΓ′ Fτ sok (f-trunc FA) =
  m1 (λ (DA , FA′) → ≈ᵇ-trunc DA , f-trunc FA′) (bdry-sound k σ G FΓ′ Fτ sok FA)
bdry-sound k σ G FΓ′ Fτ sok (f-tinc Fa) =
  m1 (λ (Da , Fa′) → ≈ᵇ-tinc Da , f-tinc Fa′) (bdry-sound k σ G FΓ′ Fτ sok Fa)
bdry-sound k σ G FΓ′ Fτ sok (f-tsquash Fx₀ Fy₀ Fr₀) =
  bdryTsquash-sound k σ (GoodSig.frag G)
    (bdry-sound k σ G FΓ′ Fτ sok Fx₀)
    (bdry-sound k σ G FΓ′ Fτ sok Fy₀)
    (bdry-sound k σ G FΓ′ Fτ sok Fr₀)
bdry-sound k σ G FΓ′ Fτ sok (f-trec FA FB Fh Ff Fe) =
  m5 (λ (DA , FA′) (DB , FB′) (Dh , Fh′) (Df , Ff′) (De , Fe′) →
        ≈ᵇ-trec DA DB Dh Df De , f-trec FA′ FB′ Fh′ Ff′ Fe′)
    (bdry-sound k σ G FΓ′ Fτ sok FA)
    (bdry-sound k σ G FΓ′ Fτ sok FB)
    (bdry-sound k σ G FΓ′ Fτ sok Fh)
    (bdry-sound k σ G FΓ′ Fτ sok Ff)
    (bdry-sound k σ G FΓ′ Fτ sok Fe)
bdry-sound k σ G FΓ′ Fτ sok (f-quot FA FR) =
  m2 (λ (DA , FA′) (DR , FR′) → ≈ᵇ-quot DA DR , f-quot FA′ FR′)
    (bdry-sound k σ G FΓ′ Fτ sok FA)
    (bdry-sound k σ G FΓ′ Fτ sok FR)
bdry-sound k σ G FΓ′ Fτ sok (f-qcls Fa) =
  m1 (λ (Da , Fa′) → ≈ᵇ-qcls Da , f-qcls Fa′) (bdry-sound k σ G FΓ′ Fτ sok Fa)
bdry-sound k σ G FΓ′ Fτ sok (f-qeq Fa₀ Fb₀ Frel₀ Fr₀) =
  bdryQeq-sound k σ (GoodSig.frag G)
    (bdry-sound k σ G FΓ′ Fτ sok Fa₀)
    (bdry-sound k σ G FΓ′ Fτ sok Fb₀)
    (bdry-sound k σ G FΓ′ Fτ sok Frel₀)
    (bdry-sound k σ G FΓ′ Fτ sok Fr₀)
bdry-sound k σ G FΓ′ Fτ sok (f-qsquash Fp₀ Fq₀ Fr₀) =
  bdryQsquash-sound k σ (GoodSig.frag G)
    (bdry-sound k σ G FΓ′ Fτ sok Fp₀)
    (bdry-sound k σ G FΓ′ Fτ sok Fq₀)
    (bdry-sound k σ G FΓ′ Fτ sok Fr₀)
bdry-sound k σ G FΓ′ Fτ sok (f-qind FA FR FB Fh Ff Fresp Fe) =
  m7 (λ (DA , FA′) (DR , FR′) (DB , FB′) (Dh , Fh′) (Df , Ff′) (Dresp , Fresp′) (De , Fe′) →
        ≈ᵇ-qind DA DR DB Dh Df Dresp De , f-qind FA′ FR′ FB′ Fh′ Ff′ Fresp′ Fe′)
    (bdry-sound k σ G FΓ′ Fτ sok FA)
    (bdry-sound k σ G FΓ′ Fτ sok FR)
    (bdry-sound k σ G FΓ′ Fτ sok FB)
    (bdry-sound k σ G FΓ′ Fτ sok Fh)
    (bdry-sound k σ G FΓ′ Fτ sok Ff)
    (bdry-sound k σ G FΓ′ Fτ sok Fresp)
    (bdry-sound k σ G FΓ′ Fτ sok Fe)
bdry-sound k σ G FΓ′ Fτ sok (f-pdiscr Fb Fp) =
  m2 (λ (Db , Fb′) (Dp , Fp′) → ≈ᵇ-pdiscr Db Dp , f-pdiscr Fb′ Fp′)
    (bdry-sound k σ G FΓ′ Fτ sok Fb)
    (bdry-sound k σ G FΓ′ Fτ sok Fp)

bdryList-sound _ _ _ _ _ _ fl-[] = just (≈ᵇL-[] , fl-[])
bdryList-sound k σ G FΓ′ Fτ sok (fl-∷ Fu Fus) =
  m2 (λ (Du , Fu′) (Dus , Fus′) → ≈ᵇL-∷ Du Dus , fl-∷ Fu′ Fus′)
    (bdry-sound k σ G FΓ′ Fτ sok Fu)
    (bdryList-sound k σ G FΓ′ Fτ sok Fus)

allKanEnds k σ rs m G FΔ (f-prod FB FC) =
  allKanEnds k σ rs m G FΔ FB , allKanEnds k σ rs m G FΔ FC
allKanEnds k σ rs m G FΔ (f-pi FB FC) =
  allKanEnds k σ rs m G FΔ FB ,
  allKanEnds k σ (extRec rs false false) m G (FragCtx-ext FΔ FB) FC
allKanEnds k σ rs m G FΔ (f-pathP FB Fa0 Fa1) =
  allKanEnds k σ (extRec rs false false) m G (FragCtx-ext FΔ f-ivl) FB ,
  (λ ceq → argChk (check-sound k σ rs m G FΔ Fa0 (Frag-inst FB f-i0) ceq)) ,
  (λ ceq → argChk (check-sound k σ rs m G FΔ Fa1 (Frag-inst FB f-i1) ceq))
allKanEnds k σ rs m G FΔ (f-trunc FB) =
  allKanEnds k σ rs m G FΔ FB
allKanEnds _ _ _ _ _ _ f-var                 = tt
allKanEnds _ _ _ _ _ _ f-typ                 = tt
allKanEnds _ _ _ _ _ _ (f-lam _ _)           = tt
allKanEnds _ _ _ _ _ _ (f-app _ _)           = tt
allKanEnds _ _ _ _ _ _ f-nat                 = tt
allKanEnds _ _ _ _ _ _ f-ze                  = tt
allKanEnds _ _ _ _ _ _ (f-su _)              = tt
allKanEnds _ _ _ _ _ _ f-unit                = tt
allKanEnds _ _ _ _ _ _ f-one                 = tt
allKanEnds _ _ _ _ _ _ f-empty               = tt
allKanEnds _ _ _ _ _ _ f-dty                 = tt
allKanEnds _ _ _ _ _ _ f-ctor                = tt
allKanEnds _ _ _ _ _ _ (f-mData _ _ _)       = tt
allKanEnds _ _ _ _ _ _ (f-mNat _ _ _ _)      = tt
allKanEnds _ _ _ _ _ _ (f-mEmp _ _)          = tt
allKanEnds _ _ _ _ _ _ (f-mUnit _ _ _)       = tt
allKanEnds _ _ _ _ _ _ (f-idt _ _ _)         = tt
allKanEnds _ _ _ _ _ _ f-rfl                 = tt
allKanEnds _ _ _ _ _ _ (f-rwt _ _ _)         = tt
allKanEnds _ _ _ _ _ _ f-def                 = tt
allKanEnds _ _ _ _ _ _ (f-ann _ _)           = tt
allKanEnds _ _ _ _ _ _ (f-pair _ _)          = tt
allKanEnds _ _ _ _ _ _ (f-letp _ _)          = tt
allKanEnds _ _ _ _ _ _ (f-nu _)              = tt
allKanEnds _ _ _ _ _ _ (f-unf _ _ _)         = tt
allKanEnds _ _ _ _ _ _ (f-ucons _)           = tt
allKanEnds _ _ _ _ _ _ f-f32ty               = tt
allKanEnds _ _ _ _ _ _ f-wbool               = tt
allKanEnds _ _ _ _ _ _ (f-f32 _)             = tt
allKanEnds _ _ _ _ _ _ f-ivl                 = tt
allKanEnds _ _ _ _ _ _ f-i0                  = tt
allKanEnds _ _ _ _ _ _ f-i1                  = tt
allKanEnds _ _ _ _ _ _ (f-plam _)            = tt
allKanEnds _ _ _ _ _ _ (f-papp _ _)          = tt
allKanEnds _ _ _ _ _ _ (f-coe _ _ _ _)       = tt
allKanEnds _ _ _ _ _ _ (f-hcom _ _ _ _ _ _ _) = tt
allKanEnds _ _ _ _ _ _ (f-tinc _)            = tt
allKanEnds _ _ _ _ _ _ (f-tsquash _ _ _)     = tt
allKanEnds _ _ _ _ _ _ (f-trec _ _ _ _ _)    = tt
allKanEnds _ _ _ _ _ _ (f-quot _ _)          = tt
allKanEnds _ _ _ _ _ _ (f-qcls _)            = tt
allKanEnds _ _ _ _ _ _ (f-qeq _ _ _ _)       = tt
allKanEnds _ _ _ _ _ _ (f-qsquash _ _ _)     = tt
allKanEnds _ _ _ _ _ _ (f-qind _ _ _ _ _ _ _) = tt
allKanEnds _ _ _ _ _ _ (f-pdiscr _ _)        = tt

------------------------------------------------------------------------
-- The corollaries for a definition and for a signature.
------------------------------------------------------------------------

-- The empty context is in the fragment.
FragCtx-[] : FragCtx Vec.[]
FragCtx-[] ()

tag-ok : ∀ {A : Set} {s} {r : Result A} {x} → tag s r ≡ ok x → r ≡ ok x
tag-ok {r = ok _}   eq = eq
tag-ok {r = fail _} ()

-- What ⊢ says of a definition Check accepts: its type is well-formed
-- and its body checks against it in the declared mode, with some uses.
DefOk : Sig → Def → Set
DefOk σ d = TyR σ Vec.[] (Def.dtype d)
          × ∃ λ u → Chk {σ} Vec.[] (Def.dmode d) (Def.dbody d) (Def.dtype d) u

checkDef-sound : ∀ k σ i {d} → GoodSig σ → lookupDef σ i ≡ ok d
  → checkDef k σ i ≡ ok tt → DefOk σ d
-- checkBody tries the argument positions; whichever succeeds, the body
-- was checked with some recursion state
retryBody-sound : ∀ k σ i d msg ps {u} → retryBody k σ i d msg ps ≡ ok u
  → ∃ λ rs → check′ k σ rs Vec.[] (Def.dmode d) (Def.dbody d) (Def.dtype d) ≡ ok u
retryBody-sound k σ i d msg [] eq = ⊥-elim (fail≢ok eq)
retryBody-sound k σ i d msg (p ∷ ps) eq with checkAt k σ i d p in peq
... | ok u with ok-inj eq
...   | refl = defRec σ i p , peq
retryBody-sound k σ i d msg (p ∷ ps) eq | fail _ = retryBody-sound k σ i d msg ps eq

checkBodyAt-sound : ∀ k σ i d ps {u} → checkBodyAt k σ i d ps ≡ ok u
  → ∃ λ rs → check′ k σ rs Vec.[] (Def.dmode d) (Def.dbody d) (Def.dtype d) ≡ ok u
-- An empty assignment list checks with every member at index 0, except
-- a mutual block that has candidates and no assignment that works: that
-- path is fail, so it never arrives here with ok.
checkBodyAt-sound k σ i d [] eq with sharedArgs σ (component σ i)
... | [] = defRec σ i (zeroPos σ i) , eq
... | p ∷ _ with recMode (Def.dmode d) ∧ mutual? (component σ i)
... | false = defRec σ i (zeroPos σ i) , eq
... | true with checkAt k σ i d p
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok _   = ⊥-elim (fail≢ok eq)
checkBodyAt-sound k σ i d (p ∷ ps) eq with checkAt k σ i d p in peq
... | ok u with ok-inj eq
...   | refl = defRec σ i p , peq
checkBodyAt-sound k σ i d (p ∷ ps) eq | fail msg = retryBody-sound k σ i d msg ps eq

checkBody-sound : ∀ k σ i d {u} → checkBody k σ i d ≡ ok u
  → ∃ λ rs → check′ k σ rs Vec.[] (Def.dmode d) (Def.dbody d) (Def.dtype d) ≡ ok u
checkBody-sound k σ i d eq = checkBodyAt-sound k σ i d (pickPos k σ i d) eq

checkDef-sound k σ i {d} G leq eq with lookupDef σ i in leq′
... | fail _ = ⊥-elim (fail≢ok leq)
... | ok d′ with ok-inj leq
...   | refl with >>-ok₃ eq
...     | (_ , teq) , (_ , beq) , _ , _ with FragSig.defs (GoodSig.frag G) i d′ leq′
...       | FT , FB with checkBody-sound k σ i d′ (tag-ok beq)
...         | rs , ceq =
  checkTy-sound k σ emptyRec G FragCtx-[] FT
    (ok-tt (proj₂ (proj₁ (>>-ok {r = checkTy k σ emptyRec Vec.[] (Def.dtype d′)} (tag-ok teq)))))
  , _ , check′-sound k σ rs (Def.dmode d′) G FragCtx-[] FB FT ceq

checkDefs-sound : ∀ k σ j ds → checkDefs k σ j ds ≡ ok tt
  → ∀ i d → lookupList ds i ≡ ok d → checkDef k σ (j + i) ≡ ok tt
checkDefs-sound k σ j [] eq i d ()
checkDefs-sound k σ j (_ ∷ ds) eq zero d leq rewrite +-identityʳ j =
  ok-tt (proj₂ (proj₁ (>>-ok {r = checkDef k σ j} eq)))
checkDefs-sound k σ j (_ ∷ ds) eq (suc i) d leq rewrite +-suc j i =
  checkDefs-sound k σ (suc j) ds (proj₂ (>>-ok {r = checkDef k σ j} eq)) i d leq

-- The theorem for a whole signature: if Check accepts σ, every
-- definition of σ is derivable in ⊢.
checkSig-sound : ∀ k σ → GoodSig σ → checkSig k σ ≡ ok tt
  → ∀ i d → lookupDef σ i ≡ ok d → DefOk σ d
checkSig-sound k σ G eq i d leq =
  checkDef-sound k σ i G leq
    (checkDefs-sound k σ 0 (Sig.defs σ) (proj₂ (>>-ok {r = checkDatas k σ} eq)) i d leq)

------------------------------------------------------------------------
-- A family step's goal is the ν instantiated at its indices. The seed
-- argument does not occur in that goal, so the same step at the
-- scrutinee's type is the goal uncons reads.
------------------------------------------------------------------------

unfStepOf-fam : ∀ {n} {S S′ T : Tm n} {G : Tm n}
  → unfStepOf S T ≡ ok (G , true)
  → unfStepOf S′ T ≡ ok (G , true)
unfStepOf-fam {n = n} {S = S} {S′ = S′} {T = T} {G = G} eq = on T eq
  where
  not-fam : ∀ {F : Tm (suc n)} → unfFam S F [] ≡ ok (G , true) → ⊥
  not-fam e = false≢true (cong proj₂ (ok-inj e))

  spine : (h : Tm n) (is : List (Tm n))
    → unfSpine S (unspine-go h is) ≡ ok (G , true)
    → unfSpine S′ (unspine-go h is) ≡ ok (G , true)
  spine (app f a) is e = spine f (a ∷ is) e
  spine (nu F) [] e = ⊥-elim (not-fam {F = F} e)
  -- The family goal does not mention the seed, so the same equation
  -- holds at S′.
  spine (nu (lam _ _ _)) (_ ∷ _) e = e
  spine (nu (var _)) (_ ∷ _) ()
  spine (nu typ) (_ ∷ _) ()
  spine (nu (pi _ _ _)) (_ ∷ _) ()
  spine (nu (app _ _)) (_ ∷ _) ()
  spine (nu nat) (_ ∷ _) ()
  spine (nu ze) (_ ∷ _) ()
  spine (nu (su _)) (_ ∷ _) ()
  spine (nu unit) (_ ∷ _) ()
  spine (nu one) (_ ∷ _) ()
  spine (nu empty) (_ ∷ _) ()
  spine (nu (dty _)) (_ ∷ _) ()
  spine (nu (ctor _ _)) (_ ∷ _) ()
  spine (nu (mData _ _ ars _)) (_ ∷ _) ()
  spine (nu (mNat _ _ _ _)) (_ ∷ _) ()
  spine (nu (mEmp _ _)) (_ ∷ _) ()
  spine (nu (mUnit _ _ _)) (_ ∷ _) ()
  spine (nu (idt _ _ _)) (_ ∷ _) ()
  spine (nu rfl) (_ ∷ _) ()
  spine (nu (rwt _ _ _)) (_ ∷ _) ()
  spine (nu (def _)) (_ ∷ _) ()
  spine (nu (ann _ _)) (_ ∷ _) ()
  spine (nu (prod _ _)) (_ ∷ _) ()
  spine (nu (pair _ _)) (_ ∷ _) ()
  spine (nu (letp _ _)) (_ ∷ _) ()
  spine (nu (nu _)) (_ ∷ _) ()
  spine (nu (unf _ _)) (_ ∷ _) ()
  spine (nu (ucons _)) (_ ∷ _) ()
  spine (nu i64) (_ ∷ _) ()
  spine (nu f32ty) (_ ∷ _) ()
  spine (nu (tensor _ _)) (_ ∷ _) ()
  spine (nu (addi _ _)) (_ ∷ _) ()
  spine (nu (muli _ _)) (_ ∷ _) ()
  spine (nu (addt _ _)) (_ ∷ _) ()
  spine (nu (toi64 _)) (_ ∷ _) ()
  spine (nu (packi _ _)) (_ ∷ _) ()
  spine (nu (word _ _)) (_ ∷ _) ()
  spine (nu (f32 _ _)) (_ ∷ _) ()
  spine (nu ivl) (_ ∷ _) ()
  spine (nu i0) (_ ∷ _) ()
  spine (nu i1) (_ ∷ _) ()
  spine (nu (pathP _ _ _)) (_ ∷ _) ()
  spine (nu (plam _)) (_ ∷ _) ()
  spine (nu (papp _ _)) (_ ∷ _) ()
  spine (nu (coe _ _ _ _)) (_ ∷ _) ()
  spine (nu (hcom _ _ _ _ _ _ _)) (_ ∷ _) ()
  spine (nu (trunc _)) (_ ∷ _) ()
  spine (nu (tinc _)) (_ ∷ _) ()
  spine (nu (tsquash _ _ _)) (_ ∷ _) ()
  spine (nu (trec _ _ _ _ _)) (_ ∷ _) ()
  spine (nu (quot _ _)) (_ ∷ _) ()
  spine (nu (qcls _)) (_ ∷ _) ()
  spine (nu (qeq _ _ _ _)) (_ ∷ _) ()
  spine (nu (qsquash _ _ _)) (_ ∷ _) ()
  spine (nu (qind _ _ _ _ _ _ _)) (_ ∷ _) ()
  spine (nu (pdiscr _ _)) (_ ∷ _) ()
  spine (var _) _ ()
  spine typ _ ()
  spine (pi _ _ _) _ ()
  spine (lam _ _ _) _ ()
  spine nat _ ()
  spine ze _ ()
  spine (su _) _ ()
  spine unit _ ()
  spine one _ ()
  spine empty _ ()
  spine (dty _) _ ()
  spine (ctor _ _) _ ()
  spine (mData _ _ ars _) _ ()
  spine (mNat _ _ _ _) _ ()
  spine (mEmp _ _) _ ()
  spine (mUnit _ _ _) _ ()
  spine (idt _ _ _) _ ()
  spine rfl _ ()
  spine (rwt _ _ _) _ ()
  spine (def _) _ ()
  spine (ann _ _) _ ()
  spine (prod _ _) _ ()
  spine (pair _ _) _ ()
  spine (letp _ _) _ ()
  spine (unf _ _) _ ()
  spine (ucons _) _ ()
  spine i64 _ ()
  spine f32ty _ ()
  spine (tensor _ _) _ ()
  spine (addi _ _) _ ()
  spine (muli _ _) _ ()
  spine (addt _ _) _ ()
  spine (toi64 _) _ ()
  spine (packi _ _) _ ()
  spine (word _ _) _ ()
  spine (f32 _ _) _ ()
  spine ivl _ ()
  spine i0 _ ()
  spine i1 _ ()
  spine (pathP _ _ _) _ ()
  spine (plam _) _ ()
  spine (papp _ _) _ ()
  spine (coe _ _ _ _) _ ()
  spine (hcom _ _ _ _ _ _ _) _ ()
  spine (trunc _) _ ()
  spine (tinc _) _ ()
  spine (tsquash _ _ _) _ ()
  spine (trec _ _ _ _ _) _ ()
  spine (quot _ _) _ ()
  spine (qcls _) _ ()
  spine (qeq _ _ _ _) _ ()
  spine (qsquash _ _ _) _ ()
  spine (qind _ _ _ _ _ _ _) _ ()
  spine (pdiscr _ _) _ ()

  on : (t : Tm n) → unfStepOf S t ≡ ok (G , true) → unfStepOf S′ t ≡ ok (G , true)
  on (nu _) e = ⊥-elim (false≢true (cong proj₂ (ok-inj e)))
  on (app f a) e = spine f (a ∷ []) e
  on (var _) ()
  on typ ()
  on (pi _ _ _) ()
  on (lam _ _ _) ()
  on nat ()
  on ze ()
  on (su _) ()
  on unit ()
  on one ()
  on empty ()
  on (dty _) ()
  on (ctor _ _) ()
  on (mData _ _ ars _) ()
  on (mNat _ _ _ _) ()
  on (mEmp _ _) ()
  on (mUnit _ _ _) ()
  on (idt _ _ _) ()
  on rfl ()
  on (rwt _ _ _) ()
  on (def _) ()
  on (ann _ _) ()
  on (prod _ _) ()
  on (pair _ _) ()
  on (letp _ _) ()
  on (unf _ _) ()
  on (ucons _) ()
  on i64 ()
  on f32ty ()
  on (tensor _ _) ()
  on (addi _ _) ()
  on (muli _ _) ()
  on (addt _ _) ()
  on (toi64 _) ()
  on (packi _ _) ()
  on (word _ _) ()
  on (f32 _ _) ()
  on ivl ()
  on i0 ()
  on i1 ()
  on (pathP _ _ _) ()
  on (plam _) ()
  on (papp _ _) ()
  on (coe _ _ _ _) ()
  on (hcom _ _ _ _ _ _ _) ()
  on (trunc _) ()
  on (tinc _) ()
  on (tsquash _ _ _) ()
  on (trec _ _ _ _ _) ()
  on (quot _ _) ()
  on (qcls _) ()
  on (qeq _ _ _ _) ()
  on (qsquash _ _ _) ()
  on (qind _ _ _ _ _ _ _) ()
  on (pdiscr _ _) ()

------------------------------------------------------------------------
-- If a definition body is a family λ and the weakened pair checks,
-- δ opens the definition onto that λ and uncons of the instantiated
-- pair reads it. The checker refuses the λ. The lemma does not say
-- the checker accepts the body.
------------------------------------------------------------------------

fam-def-uncons :
  ∀ {σ n} {Γ : Ctx n} {i} {d : Def} {q}
    {seed S A : Tm 0} {h t : Tm 1} {Tw G : Tm 0} {su u}
  → lookupDef σ i ≡ ok d
  → Def.dbody d ≡ unf seed (lam q A (pair h t))
  → σ , ε ⊢[ Def.dmode d ] seed ⇒ S ⊣ su
  → σ ⊢[ spec ] A ≈ S
  → σ ⊢[ spec ] Def.dtype d ≈ Tw
  → unfStepOf S Tw ≡ ok (G , true)
  → σ , ext ε q S ⊢[ Def.dmode d ] pair h t ⇐ wk G ⊣ u
  → (σ ⊢[ spec ] def i ⟶ closed {n} (unf seed (lam q A (pair h t))))
  × (σ ⊢[ spec ]
       ucons (closed {n} (unf seed (pair (inst h seed) (inst t seed))))
       ⟶ closed {n} (pair (inst h seed) (inst t seed)))
  × (σ , Γ ⊨[ Def.dmode d ]
       closed {n} (pair (inst h seed) (inst t seed)) ∶ closed {n} G)
fam-def-uncons {σ = σ} {n = n} {Γ = Γ} {i = i} {d = d} {q = q}
    {seed = seed} {S = S} {A = A} {h = h} {t = t} {Tw = Tw} {G = G}
    lk body Ds cA cT st Dp =
  subst (λ b → σ ⊢[ spec ] def i ⟶ closed {n} b) body
        (δ {n = n} lk (allowedDef-spec (Def.dmode d)))
  , ι-ucons-r {n = n}
  , closed-⊨ {n = n} {Γ = Γ}
      (pres-ιr {σ = σ} {n = 0} {Γ = ε} {m = Def.dmode d} {q = q} {s = seed}
               {S = S} {A = A} {h = h} {t = t} {T0 = Tw} {G0 = G}
               {T = Def.dtype d} {T′ = Tw} {G = G} {fam = true}
               (forget-⇒ Ds) cA st (forget-⇐ Dp)
               (≈-sym cT) cT
               (unfStepOf-fam {n = 0} {S = S} {S′ = Def.dtype d} {T = Tw} {G = G} st))
