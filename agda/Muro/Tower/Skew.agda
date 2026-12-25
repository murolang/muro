------------------------------------------------------------------------
-- Skew implementation towers, common-future cospan composition,
-- exact path interpretability, skew liveness, stored continuations,
-- and 3D reflective de-fusion / hot-upgrade / re-fusion.
--
-- Adapts Rideau's "Towers of Implementations" (fare/towers v2) and
-- "Creators, Turtles and Puppeteers" (arXiv:2612.24412) to Muro's
-- `--safe --without-K` kernel, closing two structural limits of
-- straight `Muro.Tower` spans:
--
--   1. Common-future cospan composition (`cospanBridge`, `stackSkew`):
--      Straight `S₂ ∘ₛ S₁` (`Muro.Tower`) requires synchronized safe
--      points (`aState S₂ lo ≡ cState S₁ hi`) and omits middle path
--      equality in `SyncStep`. `cospanBridge` instead records a common
--      future `fut` in `M` with forward computational slack
--      (`aOb lo ──▶ fut ◀── cOb hi`) and commuting squares in `M`, so
--      unsynchronized layers compose with exact middle transition
--      factorization `(hiToLo ⋆ aHom fLo) ⋆ loToHi ≡ cHom fHi`.
--   2. Journey / Returnability duality (`Trip`, `Returnability`,
--      `Observability`, `Realizability`, `observabilityCompose`,
--      `realizabilityCompose`):
--      Observability and realizability are instances of one symmetric
--      `Returnability` definition on `bridge` and `converseBridge`.
--      Note the scope difference from `Muro.Tower.Observable` (every
--      concrete state): `Observability` quantifies over runs departing a
--      `RealizePt`. Unlike `Muro.Tower.observable-comp`,
--      `observabilityCompose` requires no lower completeness
--      (`Realizability S₂`), witnessed non-vacuously by
--      `IncompleteLowerWitness` (`incompleteLower-not-complete`,
--      `incompleteLower-straight-unobservable`,
--      `incompleteLower-skew-observable`, `incompleteLower-observes-cMid`);
--      for `Muro.Tower.ObsCounterexample`, `obsCounterexample-skew`
--      exhibits an inhabited `ObservePt` where `Sync` and `RealizePt`
--      are both empty.
--   3. Exact path interpretability (`SplitWeakInterpretability`,
--      `Agreement`, `SplitInterpretability`, `interpretRun`):
--      Composes lift selection and lift-independent abstract meaning
--      across skew stacks (`stackSplitInterpretability`).
--   4. Skew liveness (`Progress`, `BoundedLiveness`, `UniformLiveness`,
--      `stackBoundedLiveness`, `stackUniformLiveness`) and disjoint
--      crossing points (`ParityExample`: `parity-straight-stuck` vs
--      `parity-skew-witness-past-zero`, `parity-skew-boundedLive`,
--      `parity-skew-observable`, and `parity-skew-realizable`).
--   5. Stored continuations (`Store`, `storeObservation`,
--      `storeRealization`) and 3-layer associativity (`Regroup`,
--      `observationsAgree`, `realizationsAgree`).
--   6. 3D reflective control-plane seam (`arXiv:2612.24412` §7.4,
--      `ReflectiveControl`):
--      Connects `Muro.Tower.Control` (`FusedSys`, `CoupledSys`,
--      `fusionSpan`, `UpgradeSys`, `drainQueue`, `BackAuthority`,
--      `OneShotCap`) to `SkewSpan`: proves `fused-splitInterpretability`,
--      `fusionSkew-realizability` and `fusionSkew-not-observable` (via
--      `NonFusableCounterexample`), `upgradeSkew-observability` and
--      `upgradeSkew-realizability`, and models the fused-`B₁` / re-fused-`B₂`
--      crossing points in `quiescentUpgradeSkew` (`reflective-drain-trip`
--      paying bounded `length qMid` mailbox-drain slack). Splices fused
--      `B₁` execution, de-fusion to asynchronous `UpgradeSys`, mid-flight
--      `B₁ → B₂` hot-swap with queued messages, bounded mailbox draining,
--      and re-fused `B₂` execution in `reflective-defuse-upgrade-refuse`
--      (returning an `endSt`-indexed `ReflectiveOutcome` with exact
--      `apexRun`, `apexSplit`, `preConcreteAccount`,
--      `postSwapConcreteAccount`, and `concreteAccount`), preserving
--      capability token non-forgery (`reflective-no-forgery`) and
--      one-shot capability non-resurrection
--      (`reflective-outcome-cap-stays-spent`, `reflective-cap-stays-spent`).
--
-- Argument order follows `Muro.Tower`: concrete `C` first, abstract `A`
-- second (`Bridge C A`, `SkewSpan C A`, `stackSkew S₂ S₁ : SkewSpan C A`
-- for lower `S₂ : SkewSpan C M` and upper `S₁ : SkewSpan M A`).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Muro.Tower.Skew where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties
  using (+-identityʳ; +-suc; +-mono-≤; +-cancelˡ-≡; ≤-refl; ≤-trans; ≡-irrelevant)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary.Negation.Core using (¬_)

open import Muro.Tower
  using ( Sys; mkSys; Path; here; _∷ₚ_; oneStep; pathLen; _++ₚ_
        ; ++ₚ-idʳ; ++ₚ-assoc
        ; Mor; mkMor; mapPath; mapPath-++; idMor
        ; Span; mkSpan; aState; cPath; aPath
        ; Complete; Observable; weakPath
        ; Sync; sync; _∘ₛ_
        ; module ObsCounterexample )
open import Muro.Tower.Migrate
  using ( OneShotCap; PathUsesCap; irreversible-path; no-second-cap-use )
open import Muro.Tower.Control
  using ( Front; Back; Mail; mCast; mCall; CoupledState; mkCoupled; CoupledStep
        ; csLocal; csEnqCast; csEnqCall; csDispCast; csDispCall; CoupledSys
        ; FrontUnforgeable; BackAuthority; NoForgedTokens
        ; separated-authority-no-forgery
        ; FusedState; FusedSys; fusedToCoupledMor; fusedToCoupledSpan
        ; fusionSpan; TotalBack; WellQueued; drainQueue
        ; module NonFusableCounterexample
        ; BackSim; BackComplete; CodeChangeCoh
        ; UpgradeState; ugV1; ugV2; usV1; usCodeChange; usV2
        ; UpgradeSys; UpgradeApex; uaV1; uaV2
        ; uasStep
        ; upgradeConcrete; upgradeAbstract; upgradeSpan
        ; upgrade-weakSim; upgrade-cap-stays-spent )

------------------------------------------------------------------------
-- Part 1: Computations (`Comp`), simplicity tests (`Test`), and bridges.
------------------------------------------------------------------------

record Comp : Set₁ where
  constructor mkComp
  field
    Ob     : Set
    Hom    : Ob → Ob → Set
    id     : ∀ {x} → Hom x x
    _⋆_    : ∀ {x y z} → Hom x y → Hom y z → Hom x z
    ⋆IdL   : ∀ {x y} (f : Hom x y) → (id ⋆ f) ≡ f
    ⋆IdR   : ∀ {x y} (f : Hom x y) → (f ⋆ id) ≡ f
    ⋆Assoc : ∀ {w x y z} (f : Hom w x) (g : Hom x y) (h : Hom y z) →
             ((f ⋆ g) ⋆ h) ≡ (f ⋆ (g ⋆ h))

-- Every `Muro.Tower.Sys` generates a `Comp` via its free path category.
pathComp : Sys → Comp
pathComp S = mkComp
  (Sys.State S)
  (Path S)
  here
  _++ₚ_
  (λ _ → refl)
  ++ₚ-idʳ
  ++ₚ-assoc

pathLen-++ : ∀ {S : Sys} {a b c} (p : Path S a b) (q : Path S b c) →
             pathLen (p ++ₚ q) ≡ pathLen p + pathLen q
pathLen-++ here      _ = refl
pathLen-++ (_ ∷ₚ p) q = cong suc (pathLen-++ p q)

mapPath-id : ∀ {S : Sys} {a b} (p : Path S a b) → mapPath (idMor S) p ≡ p
mapPath-id here      = refl
mapPath-id (st ∷ₚ p) = cong (st ∷ₚ_) (mapPath-id p)

-- Simplicity / slack policies over transitions of `C`.
Test : Comp → Set₁
Test C = ∀ {x y} → Comp.Hom C x y → Set

anyTest : (C : Comp) → Test C
anyTest _ _ = ⊤

data NoSlack (C : Comp) : ∀ {x y} → Comp.Hom C x y → Set where
  nsId : ∀ {x} → NoSlack C (Comp.id C {x})

noSlack : (C : Comp) → Test C
noSlack = NoSlack

undoable : (C : Comp) → Test C
undoable C {x} {y} f =
  Σ (Comp.Hom C y x) (λ g → Comp._⋆_ C f g ≡ Comp.id C)

noSlack⇒undoable : ∀ {C} {x y} (f : Comp.Hom C x y) →
                   noSlack C f → undoable C f
noSlack⇒undoable {C} _ nsId =
  Comp.id C , Comp.⋆IdL C (Comp.id C)

undoRestoresRun : ∀ {C} {x y z}
                  (p : Comp.Hom C x y) (f : Comp.Hom C y z)
                  (u : undoable C f) →
                  Comp._⋆_ C (Comp._⋆_ C p f) (proj₁ u) ≡ p
undoRestoresRun {C} p f (g , eq) =
  trans (Comp.⋆Assoc C p f g)
        (trans (cong (Comp._⋆_ C p) eq) (Comp.⋆IdR C p))

ComposableTests : (C : Comp) → Test C → Test C → Test C → Set
ComposableTests C P Q R =
  ∀ {x y z} (s : Comp.Hom C x y) (t : Comp.Hom C y z) →
  P s → Q t → R (Comp._⋆_ C s t)

undoableCompose : ∀ (C : Comp) → ComposableTests C (undoable C) (undoable C) (undoable C)
undoableCompose C f g (r , eqF) uG =
  Comp._⋆_ C (proj₁ uG) r ,
  trans (sym (Comp.⋆Assoc C (Comp._⋆_ C f g) (proj₁ uG) r))
        (trans (cong (λ k → Comp._⋆_ C k r) (undoRestoresRun {C = C} f g uG)) eqF)

within : (C : Comp) → (∀ {x y} → Comp.Hom C x y → ℕ) → ℕ → Test C
within _ cost n f = cost f ≤ n

withinCompose :
  ∀ (C : Comp) (cost : ∀ {x y} → Comp.Hom C x y → ℕ) →
  (∀ {x y z} (s : Comp.Hom C x y) (t : Comp.Hom C y z) →
   cost (Comp._⋆_ C s t) ≤ cost s + cost t) →
  ∀ m n → ComposableTests C (within C cost m) (within C cost n) (within C cost (m + n))
withinCompose _ cost sub m n s t ps qt =
  ≤-trans (sub s t) (+-mono-≤ ps qt)

withinPathLenCompose :
  ∀ (S : Sys) m n →
  ComposableTests (pathComp S)
    (within (pathComp S) pathLen m)
    (within (pathComp S) pathLen n)
    (within (pathComp S) pathLen (m + n))
withinPathLenCompose S m n =
  withinCompose (pathComp S) pathLen
    (λ s t → subst (_≤ pathLen s + pathLen t) (sym (pathLen-++ s t)) ≤-refl)
    m n

-- Bridge apices need only identity and composition operations; their
-- legs map homomorphically into `Comp` layers. Keeping `ApexGraph` free
-- of internal associativity/unit equations allows cospan comma apices
-- to stack to arbitrary depth without requiring `IsSetHom` on middle
-- computations.
record ApexGraph : Set₁ where
  constructor mkApex
  field
    Ob  : Set
    Hom : Ob → Ob → Set
    id  : ∀ {x} → Hom x x
    _⋆_ : ∀ {x y z} → Hom x y → Hom y z → Hom x z

compApex : Comp → ApexGraph
compApex C = mkApex (Comp.Ob C) (Comp.Hom C) (Comp.id C) (Comp._⋆_ C)

record Leg (B : ApexGraph) (X : Comp) : Set where
  constructor mkLeg
  field
    onOb  : ApexGraph.Ob B → Comp.Ob X
    onHom : ∀ {x y} → ApexGraph.Hom B x y → Comp.Hom X (onOb x) (onOb y)
    onId  : ∀ {x} → onHom (ApexGraph.id B {x}) ≡ Comp.id X
    onSeq : ∀ {x y z} (f : ApexGraph.Hom B x y) (g : ApexGraph.Hom B y z) →
            onHom (ApexGraph._⋆_ B f g) ≡ Comp._⋆_ X (onHom f) (onHom g)

idLeg : (C : Comp) → Leg (compApex C) C
idLeg _ = mkLeg (λ x → x) (λ f → f) refl (λ _ _ → refl)

morLeg : ∀ {X Y : Sys} (F : Mor X Y) → Leg (compApex (pathComp X)) (pathComp Y)
morLeg F = mkLeg (Mor.onState F) (mapPath F) refl (mapPath-++ F)

-- A bridge `C ← Apex → A` (or `Journey` with `Away = C`, `Home = A`).
record Bridge (C A : Comp) : Set₁ where
  constructor mkBridge
  field
    Apex : ApexGraph
    legC : Leg Apex C
    legA : Leg Apex A

bOb : ∀ {C A} → Bridge C A → Set
bOb J = ApexGraph.Ob (Bridge.Apex J)

bHom : ∀ {C A} (J : Bridge C A) → bOb J → bOb J → Set
bHom J = ApexGraph.Hom (Bridge.Apex J)

cOb : ∀ {C A} (J : Bridge C A) → bOb J → Comp.Ob C
cOb J = Leg.onOb (Bridge.legC J)

aOb : ∀ {C A} (J : Bridge C A) → bOb J → Comp.Ob A
aOb J = Leg.onOb (Bridge.legA J)

cHom : ∀ {C A} (J : Bridge C A) {x y} → bHom J x y → Comp.Hom C (cOb J x) (cOb J y)
cHom J = Leg.onHom (Bridge.legC J)

aHom : ∀ {C A} (J : Bridge C A) {x y} → bHom J x y → Comp.Hom A (aOb J x) (aOb J y)
aHom J = Leg.onHom (Bridge.legA J)

idBridge : (C : Comp) → Bridge C C
idBridge C = mkBridge (compApex C) (idLeg C) (idLeg C)

-- Journey symmetry: exchanging `C` and `A` turns observation into
-- realization without duplicating definitions or proofs.
converseBridge : ∀ {C A} → Bridge C A → Bridge A C
converseBridge (mkBridge B lC lA) = mkBridge B lA lC

spanBridge : ∀ {C A : Sys} → Span C A → Bridge (pathComp C) (pathComp A)
spanBridge S = mkBridge
  (compApex (pathComp (Span.Apex S)))
  (morLeg (Span.legC S))
  (morLeg (Span.legA S))

------------------------------------------------------------------------
-- Part 2: Symmetric `Returnability` and `SkewSpan`.
------------------------------------------------------------------------

-- A roundtrip departing from `x : bOb J`, taking transition `f` on the
-- `Away` (`C`) side, advancing by admissible forward slack `slack` to
-- reach crossing point `arrive endPt`, and supplying a bridge run `runB`
-- that accounts exactly for `f ⋆ slack` (reporting `aHom J runB` at
-- `Home` = `A`).
record Trip {Away Home : Comp} (J : Bridge Away Home)
            {R : Set} (arrive : R → bOb J)
            (S : Test Away) (x : bOb J) {z : Comp.Ob Away}
            (f : Comp.Hom Away (cOb J x) z) : Set where
  constructor mkTrip
  field
    endPt   : R
    runB    : bHom J x (arrive endPt)
    slack   : Comp.Hom Away z (cOb J (arrive endPt))
    slackOk : S slack
    account : cHom J runB ≡ Comp._⋆_ Away f slack

Returnability : ∀ {Away Home : Comp} (J : Bridge Away Home)
                {D R : Set} (depart : D → bOb J) (arrive : R → bOb J) →
                Test Away → Set
Returnability {Away = Away} J depart arrive S =
  ∀ (x : _) {z : Comp.Ob Away} (f : Comp.Hom Away (cOb J (depart x)) z) →
  Trip J arrive S (depart x) f

BudgetedReturnability :
  ∀ {Away Home : Comp} (J : Bridge Away Home)
  {D R : Set} (depart : D → bOb J) (arrive : R → bOb J) →
  Test Away → Test Away → Set
BudgetedReturnability J depart arrive S budget =
  Returnability J depart arrive (λ k → S k × budget k)

BoundedReturnability :
  ∀ {Away Home : Comp} (J : Bridge Away Home)
  {D R : Set} (depart : D → bOb J) (arrive : R → bOb J) →
  Test Away → (∀ {x y} → Comp.Hom Away x y → ℕ) → Set
BoundedReturnability {Away = Away} J depart arrive S cost =
  Σ ℕ (λ n → BudgetedReturnability J depart arrive S (within Away cost n))

forgetReturnBudget :
  ∀ {Away Home : Comp} {J : Bridge Away Home}
  {D R : Set} {depart : D → bOb J} {arrive : R → bOb J}
  {S : Test Away} (budget : Test Away) →
  BudgetedReturnability J depart arrive S budget →
  Returnability J depart arrive S
forgetReturnBudget _ ret x f with ret x f
... | mkTrip y g k (sk , _) eq = mkTrip y g k sk eq

returnableId : ∀ (C : Comp) →
               Returnability (idBridge C) (λ x → x) (λ x → x) (noSlack C)
returnableId C x f =
  mkTrip _ f (Comp.id C) nsId (sym (Comp.⋆IdR C f))

-- Skew implementation: separate realization points (`R`, where concrete
-- runs start) and observation points (`O`, where concrete runs report
-- back to `A`), kept coherent by living in one shared `bridge`.
record SkewSpan (C A : Comp) : Set₁ where
  constructor mkSkew
  field
    bridge    : Bridge C A
    RealizePt : Set
    ObservePt : Set
    realizeAt : RealizePt → bOb bridge
    observeAt : ObservePt → bOb bridge

rObC : ∀ {C A} (I : SkewSpan C A) → SkewSpan.RealizePt I → Comp.Ob C
rObC I r = cOb (SkewSpan.bridge I) (SkewSpan.realizeAt I r)

rObA : ∀ {C A} (I : SkewSpan C A) → SkewSpan.RealizePt I → Comp.Ob A
rObA I r = aOb (SkewSpan.bridge I) (SkewSpan.realizeAt I r)

oObC : ∀ {C A} (I : SkewSpan C A) → SkewSpan.ObservePt I → Comp.Ob C
oObC I o = cOb (SkewSpan.bridge I) (SkewSpan.observeAt I o)

oObA : ∀ {C A} (I : SkewSpan C A) → SkewSpan.ObservePt I → Comp.Ob A
oObA I o = aOb (SkewSpan.bridge I) (SkewSpan.observeAt I o)

-- Observability: after any concrete run `f` from a realization point,
-- forward concrete slack within `SC` reaches an observation point with
-- a bridge run accounting for `f ⋆ slack`.
Observability : ∀ {C A} → SkewSpan C A → Test C → Set
Observability I SC =
  Returnability (SkewSpan.bridge I)
                (SkewSpan.realizeAt I)
                (SkewSpan.observeAt I)
                SC

-- Realizability: dual `Returnability` on `converseBridge` — after any
-- abstract request `f` from an observation point, forward abstract slack
-- within `SA` reaches a realization point with a bridge run accounting
-- for `f ⋆ slack`.
Realizability : ∀ {C A} → SkewSpan C A → Test A → Set
Realizability I SA =
  Returnability (converseBridge (SkewSpan.bridge I))
                (SkewSpan.observeAt I)
                (SkewSpan.realizeAt I)
                SA

-- Straight bridges embed into `SkewSpan` by using every bridge state for
-- both realization and observation.
fromStraight : ∀ {C A} → Bridge C A → SkewSpan C A
fromStraight J = mkSkew J (bOb J) (bOb J) (λ x → x) (λ x → x)

fromTowerSpan : ∀ {C A : Sys} → Span C A → SkewSpan (pathComp C) (pathComp A)
fromTowerSpan S = fromStraight (spanBridge S)

------------------------------------------------------------------------
-- Part 3: Common-future cospan composition (`cospanBridge`, `stackSkew`).
------------------------------------------------------------------------

record CospanOb {C M A : Comp} (J₂ : Bridge C M) (J₁ : Bridge M A) : Set where
  constructor mkCospanOb
  field
    lo    : bOb J₂
    hi    : bOb J₁
    fut   : Comp.Ob M
    loFut : Comp.Hom M (aOb J₂ lo) fut
    hiFut : Comp.Hom M (cOb J₁ hi) fut

record CospanHom {C M A : Comp} (J₂ : Bridge C M) (J₁ : Bridge M A)
                 (s s′ : CospanOb J₂ J₁) : Set where
  constructor mkCospanHom
  open CospanOb
  field
    homLo : bHom J₂ (lo s) (lo s′)
    homHi : bHom J₁ (hi s) (hi s′)
    adv   : Comp.Hom M (fut s) (fut s′)
    sqLo  : Comp._⋆_ M (loFut s) adv ≡ Comp._⋆_ M (aHom J₂ homLo) (loFut s′)
    sqHi  : Comp._⋆_ M (hiFut s) adv ≡ Comp._⋆_ M (cHom J₁ homHi) (hiFut s′)

private
  idSquare :
    ∀ {B : ApexGraph} {M : Comp} (L : Leg B M)
      {x : ApexGraph.Ob B} {z : Comp.Ob M}
      (toZ : Comp.Hom M (Leg.onOb L x) z) →
    Comp._⋆_ M toZ (Comp.id M) ≡
    Comp._⋆_ M (Leg.onHom L (ApexGraph.id B)) toZ
  idSquare {M = M} L toZ =
    trans (Comp.⋆IdR M toZ)
          (trans (sym (Comp.⋆IdL M toZ))
                 (cong (λ k → Comp._⋆_ M k toZ) (sym (Leg.onId L))))

  pasteSquare :
    ∀ {B : ApexGraph} {M : Comp} (L : Leg B M)
      {x₁ x₂ x₃ : ApexGraph.Ob B} {z₁ z₂ z₃ : Comp.Ob M}
      (f₁ : ApexGraph.Hom B x₁ x₂) (f₂ : ApexGraph.Hom B x₂ x₃)
      (u₁ : Comp.Hom M (Leg.onOb L x₁) z₁)
      (u₂ : Comp.Hom M (Leg.onOb L x₂) z₂)
      (u₃ : Comp.Hom M (Leg.onOb L x₃) z₃)
      (m₁ : Comp.Hom M z₁ z₂) (m₂ : Comp.Hom M z₂ z₃) →
    Comp._⋆_ M u₁ m₁ ≡ Comp._⋆_ M (Leg.onHom L f₁) u₂ →
    Comp._⋆_ M u₂ m₂ ≡ Comp._⋆_ M (Leg.onHom L f₂) u₃ →
    Comp._⋆_ M u₁ (Comp._⋆_ M m₁ m₂) ≡
    Comp._⋆_ M (Leg.onHom L (ApexGraph._⋆_ B f₁ f₂)) u₃
  pasteSquare {M = M} L f₁ f₂ u₁ u₂ u₃ m₁ m₂ sq₁ sq₂ =
    let _*_ = Comp._⋆_ M in
    trans (sym (Comp.⋆Assoc M u₁ m₁ m₂))
      (trans (cong (_* m₂) sq₁)
        (trans (Comp.⋆Assoc M (Leg.onHom L f₁) u₂ m₂)
          (trans (cong (Leg.onHom L f₁ *_) sq₂)
            (trans (sym (Comp.⋆Assoc M (Leg.onHom L f₁) (Leg.onHom L f₂) u₃))
                   (cong (_* u₃) (sym (Leg.onSeq L f₁ f₂)))))))

cospanBridge : ∀ {C M A : Comp} → Bridge C M → Bridge M A → Bridge C A
cospanBridge {C} {M} {A} J₂ J₁ = mkBridge apex legC′ legA′
  where
  B₂ = Bridge.Apex J₂
  B₁ = Bridge.Apex J₁

  apex : ApexGraph
  apex = mkApex
    (CospanOb J₂ J₁)
    (CospanHom J₂ J₁)
    (λ { {mkCospanOb _ _ _ loF hiF} →
         mkCospanHom (ApexGraph.id B₂) (ApexGraph.id B₁) (Comp.id M)
                     (idSquare (Bridge.legA J₂) loF)
                     (idSquare (Bridge.legC J₁) hiF) })
    (λ { {mkCospanOb _ _ _ lo₁ hi₁} {mkCospanOb _ _ _ lo₂ hi₂} {mkCospanOb _ _ _ lo₃ hi₃}
         (mkCospanHom fLo₁ fHi₁ m₁ sqLo₁ sqHi₁)
         (mkCospanHom fLo₂ fHi₂ m₂ sqLo₂ sqHi₂) →
         mkCospanHom (ApexGraph._⋆_ B₂ fLo₁ fLo₂)
                     (ApexGraph._⋆_ B₁ fHi₁ fHi₂)
                     (Comp._⋆_ M m₁ m₂)
                     (pasteSquare (Bridge.legA J₂) fLo₁ fLo₂ lo₁ lo₂ lo₃ m₁ m₂ sqLo₁ sqLo₂)
                     (pasteSquare (Bridge.legC J₁) fHi₁ fHi₂ hi₁ hi₂ hi₃ m₁ m₂ sqHi₁ sqHi₂) })

  legC′ : Leg apex C
  legC′ = mkLeg
    (λ s → cOb J₂ (CospanOb.lo s))
    (λ g → cHom J₂ (CospanHom.homLo g))
    (Leg.onId (Bridge.legC J₂))
    (λ g₁ g₂ → Leg.onSeq (Bridge.legC J₂) (CospanHom.homLo g₁) (CospanHom.homLo g₂))

  legA′ : Leg apex A
  legA′ = mkLeg
    (λ s → aOb J₁ (CospanOb.hi s))
    (λ g → aHom J₁ (CospanHom.homHi g))
    (Leg.onId (Bridge.legA J₁))
    (λ g₁ g₂ → Leg.onSeq (Bridge.legA J₁) (CospanHom.homHi g₁) (CospanHom.homHi g₂))

record StackRealizePt {C M A : Comp}
                      (S₂ : SkewSpan C M) (S₁ : SkewSpan M A)
                      (toReal : Test M) : Set where
  constructor mkStackReal
  field
    rLo    : SkewSpan.RealizePt S₂
    rHi    : SkewSpan.RealizePt S₁
    hiToLo : Comp.Hom M (rObC S₁ rHi) (rObA S₂ rLo)
    okReal : toReal hiToLo

record StackObservePt {C M A : Comp}
                      (S₂ : SkewSpan C M) (S₁ : SkewSpan M A)
                      (toObs : Test M) : Set where
  constructor mkStackObs
  field
    oLo    : SkewSpan.ObservePt S₂
    oHi    : SkewSpan.ObservePt S₁
    loToHi : Comp.Hom M (oObA S₂ oLo) (oObC S₁ oHi)
    okObs  : toObs loToHi

-- Stack lower `S₂ : SkewSpan C M` below upper `S₁ : SkewSpan M A`.
-- At realization, `S₂` is already at the common future (`id`) while `S₁`
-- carries forward slack `hiToLo` (`companion`). At observation, `S₁` is
-- at the common future (`id`) while `S₂` carries `loToHi` (`conjoint`).
stackSkew : ∀ {C M A : Comp} →
            SkewSpan C M → SkewSpan M A →
            Test M → Test M → SkewSpan C A
stackSkew {M = M} S₂ S₁ toObs toReal = mkSkew
  (cospanBridge (SkewSpan.bridge S₂) (SkewSpan.bridge S₁))
  (StackRealizePt S₂ S₁ toReal)
  (StackObservePt S₂ S₁ toObs)
  (λ { (mkStackReal rLo rHi hiToLo _) →
       mkCospanOb (SkewSpan.realizeAt S₂ rLo)
                  (SkewSpan.realizeAt S₁ rHi)
                  (rObA S₂ rLo)
                  (Comp.id M)
                  hiToLo })
  (λ { (mkStackObs oLo oHi loToHi _) →
       mkCospanOb (SkewSpan.observeAt S₂ oLo)
                  (SkewSpan.observeAt S₁ oHi)
                  (oObC S₁ oHi)
                  loToHi
                  (Comp.id M) })

composeSkew : ∀ {C M A : Comp} → SkewSpan C M → SkewSpan M A → SkewSpan C A
composeSkew {M = M} S₂ S₁ = stackSkew S₂ S₁ (anyTest M) (anyTest M)

buildObsRoundtrip :
  ∀ {C M A : Comp} {J₂ : Bridge C M} {J₁ : Bridge M A}
    {lo lo′ : bOb J₂} {hi hi′ : bOb J₁}
    (hiToLo : Comp.Hom M (cOb J₁ hi) (aOb J₂ lo))
    (lo′ToHi′ : Comp.Hom M (aOb J₂ lo′) (cOb J₁ hi′))
    (fLo : bHom J₂ lo lo′) (fHi : bHom J₁ hi hi′) →
  cHom J₁ fHi ≡ Comp._⋆_ M (Comp._⋆_ M hiToLo (aHom J₂ fLo)) lo′ToHi′ →
  CospanHom J₂ J₁
    (mkCospanOb lo hi (aOb J₂ lo) (Comp.id M) hiToLo)
    (mkCospanOb lo′ hi′ (cOb J₁ hi′) lo′ToHi′ (Comp.id M))
buildObsRoundtrip {M = M} {J₂ = J₂} {J₁ = J₁} hiToLo lo′ToHi′ fLo fHi eq =
  let adv = Comp._⋆_ M (aHom J₂ fLo) lo′ToHi′ in
  mkCospanHom fLo fHi adv
    (Comp.⋆IdL M adv)
    (trans (sym (Comp.⋆Assoc M hiToLo (aHom J₂ fLo) lo′ToHi′))
           (trans (sym eq) (sym (Comp.⋆IdR M (cHom J₁ fHi)))))

extractObsRoundtrip :
  ∀ {C M A : Comp} {J₂ : Bridge C M} {J₁ : Bridge M A}
    {lo lo′ : bOb J₂} {hi hi′ : bOb J₁}
    (hiToLo : Comp.Hom M (cOb J₁ hi) (aOb J₂ lo))
    (lo′ToHi′ : Comp.Hom M (aOb J₂ lo′) (cOb J₁ hi′))
    (g : CospanHom J₂ J₁
           (mkCospanOb lo hi (aOb J₂ lo) (Comp.id M) hiToLo)
           (mkCospanOb lo′ hi′ (cOb J₁ hi′) lo′ToHi′ (Comp.id M))) →
  Comp._⋆_ M (Comp._⋆_ M hiToLo (aHom J₂ (CospanHom.homLo g))) lo′ToHi′ ≡
  cHom J₁ (CospanHom.homHi g)
extractObsRoundtrip {M = M} {J₂ = J₂} {J₁ = J₁}
                    hiToLo lo′ToHi′ (mkCospanHom fLo fHi adv sqLo sqHi) =
  let advEq : adv ≡ Comp._⋆_ M (aHom J₂ fLo) lo′ToHi′
      advEq = trans (sym (Comp.⋆IdL M adv)) sqLo
  in trans (Comp.⋆Assoc M hiToLo (aHom J₂ fLo) lo′ToHi′)
       (trans (cong (Comp._⋆_ M hiToLo) (sym advEq))
              (trans sqHi (Comp.⋆IdR M (cHom J₁ fHi))))

buildRealRoundtrip :
  ∀ {C M A : Comp} {J₂ : Bridge C M} {J₁ : Bridge M A}
    {lo lo′ : bOb J₂} {hi hi′ : bOb J₁}
    (loToHi : Comp.Hom M (aOb J₂ lo) (cOb J₁ hi))
    (hi′ToLo′ : Comp.Hom M (cOb J₁ hi′) (aOb J₂ lo′))
    (fLo : bHom J₂ lo lo′) (fHi : bHom J₁ hi hi′) →
  aHom J₂ fLo ≡ Comp._⋆_ M (Comp._⋆_ M loToHi (cHom J₁ fHi)) hi′ToLo′ →
  CospanHom J₂ J₁
    (mkCospanOb lo hi (cOb J₁ hi) loToHi (Comp.id M))
    (mkCospanOb lo′ hi′ (aOb J₂ lo′) (Comp.id M) hi′ToLo′)
buildRealRoundtrip {M = M} {J₂ = J₂} {J₁ = J₁} loToHi hi′ToLo′ fLo fHi eq =
  let adv = Comp._⋆_ M (cHom J₁ fHi) hi′ToLo′ in
  mkCospanHom fLo fHi adv
    (trans (sym (Comp.⋆Assoc M loToHi (cHom J₁ fHi) hi′ToLo′))
           (trans (sym eq) (sym (Comp.⋆IdR M (aHom J₂ fLo)))))
    (Comp.⋆IdL M adv)

-- Observability composes across skew stacks without requiring lower
-- completeness (`Realizability S₂`): the upper advance `lo′ToHi′` in `M`
-- is stored in the composite `StackObservePt`.
observabilityCompose :
  ∀ {C M A : Comp}
    {S₂ : SkewSpan C M} {S₁ : SkewSpan M A}
    {toObs toReal : Test M} {SC : Test C} →
  Observability S₁ toObs →
  Observability S₂ SC →
  Observability (stackSkew S₂ S₁ toObs toReal) SC
observabilityCompose {M = M} {S₂ = S₂} obs₁ obs₂ (mkStackReal rLo rHi hiToLo _) f
  with obs₂ rLo f
... | mkTrip oLo gLo kC skC eqC
  with obs₁ rHi (Comp._⋆_ M hiToLo (aHom (SkewSpan.bridge S₂) gLo))
... | mkTrip oHi gHi lo′ToHi′ okObs eqM =
  mkTrip (mkStackObs oLo oHi lo′ToHi′ okObs)
         (buildObsRoundtrip hiToLo lo′ToHi′ gLo gHi eqM)
         kC skC eqC

-- Realizability composes dually without requiring `Observability`.
realizabilityCompose :
  ∀ {C M A : Comp}
    {S₂ : SkewSpan C M} {S₁ : SkewSpan M A}
    {toObs toReal : Test M} {SA : Test A} →
  Realizability S₁ SA →
  Realizability S₂ toReal →
  Realizability (stackSkew S₂ S₁ toObs toReal) SA
realizabilityCompose {M = M} {S₁ = S₁} real₁ real₂ (mkStackObs oLo oHi loToHi _) f
  with real₁ oHi f
... | mkTrip rHi gHi kA skA eqA
  with real₂ oLo (Comp._⋆_ M loToHi (cHom (SkewSpan.bridge S₁) gHi))
... | mkTrip rLo gLo hi′ToLo′ okReal eqM =
  mkTrip (mkStackReal rLo rHi hi′ToLo′ okReal)
         (buildRealRoundtrip loToHi hi′ToLo′ gLo gHi eqM)
         kA skA eqA

-- Comparison with `Muro.Tower.ObsCounterexample`: straight `Sync S₂ S₁`
-- is empty, and `RealizePt K` of the skew stack is also empty (because
-- `mSafe` has no path back to `mUnobs`, so `Observability K` would be
-- vacuous there), yet `ObservePt K` is inhabited over `cOnly` by storing
-- `oneStep mAdvance` as middle slack.
obsCounterexample-skew :
  let open ObsCounterexample
      I₂ = fromTowerSpan S₂
      I₁ = fromTowerSpan S₁
      K  = composeSkew I₂ I₁
  in (Sync S₂ S₁ → ⊥)
   × (SkewSpan.RealizePt K → ⊥)
   × Σ (SkewSpan.ObservePt K) (λ o → oObC K o ≡ cOnly)
obsCounterexample-skew =
  noSync
  , noReal
  , (mkStackObs ObsCounterexample.cOnly tt (oneStep ObsCounterexample.mAdvance) tt , refl)
  where
  open ObsCounterexample

  noSync : Sync S₂ S₁ → ⊥
  noSync (sync _ _ coh) = mUnobs≢mSafe coh

  noReal : SkewSpan.RealizePt (composeSkew (fromTowerSpan S₂) (fromTowerSpan S₁)) → ⊥
  noReal (mkStackReal _ _ (st ∷ₚ _) _) = noMStepFromSafe st

-- Non-vacuous witness that `observabilityCompose` works without lower
-- completeness (`¬ Complete S₂` and `¬ Realizability (fromTowerSpan S₂)`):
-- `cInit` is synced with `mInit`/`aInit` (so `RealizePt K` is inhabited),
-- `cInit → cMid` maps to `mInit → mMid`, and `mMid → mDone` has no
-- concrete lift in `C`. Straight `S₂ ∘ₛ S₁` cannot observe `cMid`, while
-- `observabilityCompose` observes `oneStep cStep` from `rInit` with zero
-- concrete slack, landing at `(cMid, aDone)` with 1-step middle slack
-- `oneStep mFinish` and abstract transition `oneStep aRun`.
module IncompleteLowerWitness where

  data CState : Set where
    cInit cMid : CState

  data CStep : CState → CState → Set where
    cStep : CStep cInit cMid

  CSys : Sys
  CSys = mkSys CState CStep

  data MState : Set where
    mInit mMid mDone : MState

  data MStep : MState → MState → Set where
    mRun    : MStep mInit mMid
    mFinish : MStep mMid mDone

  MSys : Sys
  MSys = mkSys MState MStep

  data AState : Set where
    aInit aDone : AState

  data AStep : AState → AState → Set where
    aRun : AStep aInit aDone

  ASys : Sys
  ASys = mkSys AState AStep

  cToM : CState → MState
  cToM cInit = mInit
  cToM cMid  = mMid

  S₂ : Span CSys MSys
  S₂ = mkSpan CSys (idMor CSys) (mkMor cToM (λ { cStep → oneStep mRun }))

  aToM : AState → MState
  aToM aInit = mInit
  aToM aDone = mDone

  S₁ : Span MSys ASys
  S₁ = mkSpan ASys (mkMor aToM (λ { aRun → mRun ∷ₚ oneStep mFinish })) (idMor ASys)

  private
    cToM≢mDone : ∀ c → cToM c ≡ mDone → ⊥
    cToM≢mDone cInit ()
    cToM≢mDone cMid  ()

    noMStepFromDone : ∀ {m} → MStep mDone m → ⊥
    noMStepFromDone ()

    noCStepFromMid : ∀ {c} → CStep cMid c → ⊥
    noCStepFromMid ()

  incompleteLower-not-complete : ¬ Complete S₂
  incompleteLower-not-complete comp =
    let lo , _ , eq = comp {o₁ = cMid} mFinish
    in cToM≢mDone lo eq

  incompleteLower-not-realizable :
    ¬ Realizability (fromTowerSpan S₂) (anyTest (pathComp MSys))
  incompleteLower-not-realizable real with real cMid (oneStep mFinish)
  ... | mkTrip cInit _ (st ∷ₚ _) _ _ = noMStepFromDone st
  ... | mkTrip cMid  _ (st ∷ₚ _) _ _ = noMStepFromDone st

  incompleteLower-straight-unobservable : ¬ Observable (S₂ ∘ₛ S₁)
  incompleteLower-straight-unobservable obs with obs cMid
  ... | sync cInit aInit refl , (st ∷ₚ _) = noCStepFromMid st
  ... | sync cInit aDone ()   , _
  ... | sync cMid  aInit ()   , _
  ... | sync cMid  aDone ()   , _

  K : SkewSpan (pathComp CSys) (pathComp ASys)
  K = stackSkew (fromTowerSpan S₂) (fromTowerSpan S₁)
                (within (pathComp MSys) pathLen 1)
                (noSlack (pathComp MSys))

  rInit : SkewSpan.RealizePt K
  rInit = mkStackReal cInit aInit here nsId

  obs₂ : Observability (fromTowerSpan S₂) (noSlack (pathComp CSys))
  obs₂ _ f = mkTrip _ f here nsId (trans (mapPath-id f) (sym (++ₚ-idʳ f)))

  obs₁ : Observability (fromTowerSpan S₁) (within (pathComp MSys) pathLen 1)
  obs₁ aInit here                              = mkTrip aInit here here z≤n refl
  obs₁ aInit (mRun ∷ₚ here)                    =
    mkTrip aDone (oneStep aRun) (oneStep mFinish) (s≤s z≤n) refl
  obs₁ aInit (mRun ∷ₚ (mFinish ∷ₚ here))       =
    mkTrip aDone (oneStep aRun) here z≤n refl
  obs₁ aInit (mRun ∷ₚ (mFinish ∷ₚ (st ∷ₚ _)))   = ⊥-elim (noMStepFromDone st)
  obs₁ aDone here                              = mkTrip aDone here here z≤n refl
  obs₁ aDone (st ∷ₚ _)                         = ⊥-elim (noMStepFromDone st)

  incompleteLower-skew-observable : Observability K (noSlack (pathComp CSys))
  incompleteLower-skew-observable = observabilityCompose obs₁ obs₂

  incompleteLower-observes-cMid :
    let t = incompleteLower-skew-observable rInit (oneStep cStep)
    in oObC K (Trip.endPt t) ≡ cMid
     × oObA K (Trip.endPt t) ≡ aDone
     × aHom (SkewSpan.bridge K) (Trip.runB t) ≡ oneStep aRun
  incompleteLower-observes-cMid = refl , refl , refl

------------------------------------------------------------------------
-- Part 4: Exact path-level `Interpretability` and `Agreement`.
------------------------------------------------------------------------

SplitWeakInterpretability : ∀ {C A} → SkewSpan C A → Set
SplitWeakInterpretability {C = C} I =
  ∀ (r : SkewSpan.RealizePt I) (o : SkewSpan.ObservePt I)
    (f : Comp.Hom C (rObC I r) (oObC I o)) →
  Σ (bHom (SkewSpan.bridge I) (SkewSpan.realizeAt I r) (SkewSpan.observeAt I o))
    (λ g → cHom (SkewSpan.bridge I) g ≡ f)

Agreement : ∀ {C A} → SkewSpan C A → Set
Agreement I =
  ∀ {r : SkewSpan.RealizePt I} {o : SkewSpan.ObservePt I}
    (g₁ g₂ : bHom (SkewSpan.bridge I) (SkewSpan.realizeAt I r) (SkewSpan.observeAt I o)) →
  cHom (SkewSpan.bridge I) g₁ ≡ cHom (SkewSpan.bridge I) g₂ →
  aHom (SkewSpan.bridge I) g₁ ≡ aHom (SkewSpan.bridge I) g₂

SplitInterpretability : ∀ {C A} → SkewSpan C A → Set
SplitInterpretability I = SplitWeakInterpretability I × Agreement I

interpretRun :
  ∀ {C A} {I : SkewSpan C A} → SplitInterpretability I →
  ∀ (r : SkewSpan.RealizePt I) (o : SkewSpan.ObservePt I) →
  Comp.Hom C (rObC I r) (oObC I o) →
  Comp.Hom A (rObA I r) (oObA I o)
interpretRun {I = I} (choose , _) r o f =
  aHom (SkewSpan.bridge I) (proj₁ (choose r o f))

interpretRun-unique :
  ∀ {C A} {I : SkewSpan C A} (si : SplitInterpretability I)
    {r : SkewSpan.RealizePt I} {o : SkewSpan.ObservePt I}
    {f : Comp.Hom C (rObC I r) (oObC I o)}
    (g : bHom (SkewSpan.bridge I) (SkewSpan.realizeAt I r) (SkewSpan.observeAt I o)) →
  cHom (SkewSpan.bridge I) g ≡ f →
  aHom (SkewSpan.bridge I) g ≡ interpretRun {I = I} si r o f
interpretRun-unique (choose , agree) {r} {o} {f} g eq =
  let g₀ , eq₀ = choose r o f
  in agree {r = r} {o = o} g g₀ (trans eq (sym eq₀))

stackSplitWeakInterpretability :
  ∀ {C M A} {S₂ : SkewSpan C M} {S₁ : SkewSpan M A} {toObs toReal : Test M} →
  SplitWeakInterpretability S₁ →
  SplitWeakInterpretability S₂ →
  SplitWeakInterpretability (stackSkew S₂ S₁ toObs toReal)
stackSplitWeakInterpretability {M = M} {S₂ = S₂} hi lo
  (mkStackReal rLo rHi hiToLo _) (mkStackObs oLo oHi loToHi _) f
  with lo rLo oLo f
... | gLo , eqLo
  with hi rHi oHi (Comp._⋆_ M (Comp._⋆_ M hiToLo (aHom (SkewSpan.bridge S₂) gLo)) loToHi)
... | gHi , eqHi =
  buildObsRoundtrip hiToLo loToHi gLo gHi eqHi , eqLo

stackAgreement :
  ∀ {C M A} {S₂ : SkewSpan C M} {S₁ : SkewSpan M A} {toObs toReal : Test M} →
  Agreement S₁ →
  Agreement S₂ →
  Agreement (stackSkew S₂ S₁ toObs toReal)
stackAgreement {M = M} agree₁ agree₂
  {r = mkStackReal rLo rHi hiToLo _} {o = mkStackObs oLo oHi loToHi _}
  g₁ g₂ eqC =
  let eqM₁ = extractObsRoundtrip hiToLo loToHi g₁
      eqM₂ = extractObsRoundtrip hiToLo loToHi g₂
      eqLo = agree₂ {r = rLo} {o = oLo} (CospanHom.homLo g₁) (CospanHom.homLo g₂) eqC
      mid  = cong (λ m → Comp._⋆_ M (Comp._⋆_ M hiToLo m) loToHi) eqLo
  in agree₁ {r = rHi} {o = oHi} (CospanHom.homHi g₁) (CospanHom.homHi g₂)
       (trans (sym eqM₁) (trans mid eqM₂))

stackSplitInterpretability :
  ∀ {C M A} {S₂ : SkewSpan C M} {S₁ : SkewSpan M A} {toObs toReal : Test M} →
  SplitInterpretability S₁ →
  SplitInterpretability S₂ →
  SplitInterpretability (stackSkew S₂ S₁ toObs toReal)
stackSplitInterpretability {S₂ = S₂} {S₁ = S₁} {toObs = toObs} {toReal = toReal} (hi , a₁) (lo , a₂) =
  stackSplitWeakInterpretability {S₂ = S₂} {S₁ = S₁} {toObs = toObs} {toReal = toReal} hi lo ,
  (λ {r} {o} → stackAgreement {S₂ = S₂} {S₁ = S₁} {toObs = toObs} {toReal = toReal} a₁ a₂ {r = r} {o = o})

------------------------------------------------------------------------
-- Part 5: Skew liveness (`Progress`, `BoundedLiveness`, `UniformLiveness`).
------------------------------------------------------------------------

record Progress (C : Comp) : Set₁ where
  constructor mkProgress
  field
    isProg     : ∀ {x y} → Comp.Hom C x y → Set
    idNotProg  : ∀ {x} → ¬ isProg (Comp.id C {x})
    progTransL : ∀ {x y z} (f : Comp.Hom C x y) (g : Comp.Hom C y z) →
                 isProg g → isProg (Comp._⋆_ C f g)
    progTransR : ∀ {x y z} (f : Comp.Hom C x y) (g : Comp.Hom C y z) →
                 isProg f → isProg (Comp._⋆_ C f g)

record BoundedHit {C A : Comp} (I : SkewSpan C A)
                  (PA : Progress A) (r : SkewSpan.RealizePt I)
                  {z : Comp.Ob C} (f : Comp.Hom C (rObC I r) z) : Set where
  constructor mkBoundedHit
  private J = SkewSpan.bridge I
  field
    target : bOb J
    runB   : bHom J (SkewSpan.realizeAt I r) target
    remC   : Comp.Hom C (cOb J target) z
    split  : f ≡ Comp._⋆_ C (cHom J runB) remC
    progA  : Progress.isProg PA (aHom J runB)

BoundedLiveness : ∀ {C A} → SkewSpan C A → Progress A → Progress C → Set
BoundedLiveness {C = C} I PA PC =
  ∀ (r : SkewSpan.RealizePt I) {z : Comp.Ob C}
    (f : Comp.Hom C (rObC I r) z) →
  Progress.isProg PC f →
  BoundedHit I PA r f

UniformLiveness : ∀ {C A} → SkewSpan C A →
                  (ℕ → Progress A) → (ℕ → Progress C) → Set
UniformLiveness I FA FC =
  ∀ (n : ℕ) → Σ ℕ (λ k → BoundedLiveness I (FA n) (FC k))

stackBoundedLiveness :
  ∀ {C M A} {S₂ : SkewSpan C M} {S₁ : SkewSpan M A}
    {toObs toReal : Test M}
    (PA : Progress A) (PM : Progress M) (PC : Progress C) →
  BoundedLiveness S₁ PA PM →
  BoundedLiveness S₂ PM PC →
  BoundedLiveness (stackSkew S₂ S₁ toObs toReal) PA PC
stackBoundedLiveness {M = M} {S₂ = S₂} {S₁ = S₁} PA PM _ hi lo
  (mkStackReal rLo rHi hiToLo _) f pf
  with lo rLo f pf
... | mkBoundedHit v gLo remC eqC progM
  with hi rHi
          (Comp._⋆_ M hiToLo (aHom (SkewSpan.bridge S₂) gLo))
          (Progress.progTransL PM hiToLo (aHom (SkewSpan.bridge S₂) gLo) progM)
... | mkBoundedHit w gHi remM eqM progA =
  let J₂ = SkewSpan.bridge S₂
      m  = aHom J₂ gLo
  in mkBoundedHit
       (mkCospanOb v w (aOb J₂ v) (Comp.id M) remM)
       (mkCospanHom gLo gHi m
          (trans (Comp.⋆IdL M m) (sym (Comp.⋆IdR M m)))
          eqM)
       remC eqC progA

stackUniformLiveness :
  ∀ {C M A} {S₂ : SkewSpan C M} {S₁ : SkewSpan M A}
    {toObs toReal : Test M}
    (FA : ℕ → Progress A) (FM : ℕ → Progress M) (FC : ℕ → Progress C) →
  UniformLiveness S₁ FA FM →
  UniformLiveness S₂ FM FC →
  UniformLiveness (stackSkew S₂ S₁ toObs toReal) FA FC
stackUniformLiveness FA FM FC hi lo n with hi n
... | m , u with lo m
... | k , l = k , stackBoundedLiveness (FA n) (FM m) (FC k) u l

------------------------------------------------------------------------
-- Part 6: Stored continuations (`Store`) and 3-layer `Regroup`.
------------------------------------------------------------------------

-- Wraps `I : SkewSpan C A` with identity slack layers at `C` and `A` so
-- the outer interface observes and realizes with `noSlack` (zero advance
-- at the interruption point), retaining the recovery continuation inside
-- the composite crossing points.
module Store {C A : Comp} (I : SkewSpan C A) (SA : Test A) (SC : Test C) where

  top : SkewSpan C A
  top = stackSkew I (fromStraight (idBridge A)) (noSlack A) SA

  stored : SkewSpan C A
  stored = stackSkew (fromStraight (idBridge C)) top SC (noSlack C)

  storeObservation : Observability I SC → Observability stored (noSlack C)
  storeObservation obs =
    observabilityCompose
      (observabilityCompose (returnableId A) obs)
      (returnableId C)

  storeRealization : Realizability I SA → Realizability stored (noSlack A)
  storeRealization real =
    realizabilityCompose
      (realizabilityCompose (returnableId A) real)
      (returnableId C)

-- Associativity of 3-layer skew composition (`(S₃ ∘ S₂) ∘ S₁` vs
-- `S₃ ∘ (S₂ ∘ S₁)`): regrouping crossing points and cospan runs preserves
-- concrete slack and abstract reported transitions identically (`refl`).
module Regroup {C N M A : Comp}
               (S₃ : SkewSpan C N) (S₂ : SkewSpan N M) (S₁ : SkewSpan M A)
               (upN downN : Test N) (upM downM : Test M) where

  private
    S₃₂   = stackSkew S₃ S₂ upN downN
    S₂₁   = stackSkew S₂ S₁ upM downM

  Left : SkewSpan C A
  Left = stackSkew S₃₂ S₁ upM downM

  Right : SkewSpan C A
  Right = stackSkew S₃ S₂₁ upN downN

  regroupReal : SkewSpan.RealizePt Left → SkewSpan.RealizePt Right
  regroupReal (mkStackReal (mkStackReal r₃ r₂ m₂₃ ok₂₃) r₁ m₁₂ ok₁₂) =
    mkStackReal r₃ (mkStackReal r₂ r₁ m₁₂ ok₁₂) m₂₃ ok₂₃

  regroupObs : SkewSpan.ObservePt Left → SkewSpan.ObservePt Right
  regroupObs (mkStackObs (mkStackObs o₃ o₂ n₃₂ ok₃₂) o₁ n₂₁ ok₂₁) =
    mkStackObs o₃ (mkStackObs o₂ o₁ n₂₁ ok₂₁) n₃₂ ok₃₂

  regroupHom : ∀ {s s′} →
               bHom (SkewSpan.bridge Left) s s′ →
               bHom (SkewSpan.bridge Right)
                    (mkCospanOb (CospanOb.lo (CospanOb.lo s))
                                (mkCospanOb (CospanOb.hi (CospanOb.lo s)) (CospanOb.hi s)
                                            (CospanOb.fut s)
                                            (CospanOb.loFut s) (CospanOb.hiFut s))
                                (CospanOb.fut (CospanOb.lo s))
                                (CospanOb.loFut (CospanOb.lo s))
                                (CospanOb.hiFut (CospanOb.lo s)))
                    (mkCospanOb (CospanOb.lo (CospanOb.lo s′))
                                (mkCospanOb (CospanOb.hi (CospanOb.lo s′)) (CospanOb.hi s′)
                                            (CospanOb.fut s′)
                                            (CospanOb.loFut s′) (CospanOb.hiFut s′))
                                (CospanOb.fut (CospanOb.lo s′))
                                (CospanOb.loFut (CospanOb.lo s′))
                                (CospanOb.hiFut (CospanOb.lo s′)))
  regroupHom (mkCospanHom (mkCospanHom f₃ f₂ advN sqLo₃ sqHi₂) f₁ advM sqLo₂ sqHi₁) =
    mkCospanHom f₃ (mkCospanHom f₂ f₁ advM sqLo₂ sqHi₁) advN sqLo₃ sqHi₂

  regroupObsTrip :
    ∀ {SC : Test C} (r : SkewSpan.RealizePt Left) {z}
      (f : Comp.Hom C (rObC Left r) z) →
    Trip (SkewSpan.bridge Left) (SkewSpan.observeAt Left) SC
         (SkewSpan.realizeAt Left r) f →
    Trip (SkewSpan.bridge Right) (SkewSpan.observeAt Right) SC
         (SkewSpan.realizeAt Right (regroupReal r)) f
  regroupObsTrip (mkStackReal (mkStackReal _ _ _ _) _ _ _) _
                 (mkTrip o g k sk eq) =
    mkTrip (regroupObs o) (regroupHom g) k sk eq

  observationsAgree :
    ∀ {SC : Test C}
      (obs₁ : Observability S₁ upM)
      (obs₂ : Observability S₂ upN)
      (obs₃ : Observability S₃ SC)
      (r : SkewSpan.RealizePt Left) {z}
      (f : Comp.Hom C (rObC Left r) z) →
    regroupObsTrip r f
      (observabilityCompose {toReal = downM} obs₁
         (observabilityCompose {toReal = downN} obs₂ obs₃) r f) ≡
    observabilityCompose {toReal = downN}
      (observabilityCompose {toReal = downM} obs₁ obs₂) obs₃ (regroupReal r) f
  observationsAgree obs₁ obs₂ obs₃
    (mkStackReal (mkStackReal r₃ r₂ m₂₃ _) r₁ m₁₂ _) f
    with obs₃ r₃ f
  ... | mkTrip o₃ g₃ _ _ _
    with obs₂ r₂ (Comp._⋆_ N m₂₃ (aHom (SkewSpan.bridge S₃) g₃))
  ... | mkTrip o₂ g₂ _ _ _
    with obs₁ r₁ (Comp._⋆_ M m₁₂ (aHom (SkewSpan.bridge S₂) g₂))
  ... | mkTrip _ _ _ _ _ = refl

  regroupRealTrip :
    ∀ {SA : Test A} (o : SkewSpan.ObservePt Left) {z}
      (f : Comp.Hom A (oObA Left o) z) →
    Trip (converseBridge (SkewSpan.bridge Left)) (SkewSpan.realizeAt Left) SA
         (SkewSpan.observeAt Left o) f →
    Trip (converseBridge (SkewSpan.bridge Right)) (SkewSpan.realizeAt Right) SA
         (SkewSpan.observeAt Right (regroupObs o)) f
  regroupRealTrip (mkStackObs (mkStackObs _ _ _ _) _ _ _) _
                  (mkTrip r g k sk eq) =
    mkTrip (regroupReal r) (regroupHom g) k sk eq

  realizationsAgree :
    ∀ {SA : Test A}
      (real₁ : Realizability S₁ SA)
      (real₂ : Realizability S₂ downM)
      (real₃ : Realizability S₃ downN)
      (o : SkewSpan.ObservePt Left) {z}
      (f : Comp.Hom A (oObA Left o) z) →
    regroupRealTrip o f
      (realizabilityCompose {toObs = upM} real₁
         (realizabilityCompose {toObs = upN} real₂ real₃) o f) ≡
    realizabilityCompose {toObs = upN}
      (realizabilityCompose {toObs = upM} real₁ real₂) real₃ (regroupObs o) f
  realizationsAgree real₁ real₂ real₃
    (mkStackObs (mkStackObs o₃ o₂ n₃₂ _) o₁ n₂₁ _) f
    with real₁ o₁ f
  ... | mkTrip r₁ g₁ _ _ _
    with real₂ o₂ (Comp._⋆_ M n₂₁ (cHom (SkewSpan.bridge S₁) g₁))
  ... | mkTrip r₂ g₂ _ _ _
    with real₃ o₃ (Comp._⋆_ N n₃₂ (cHom (SkewSpan.bridge S₂) g₂))
  ... | mkTrip _ _ _ _ _ = refl

------------------------------------------------------------------------
-- Part 7: Disjoint safe points (`ParityExample`).
--
-- Lower `evenSpan` visits ticks `0, 2, 4, …`; upper `oddSpan` visits
-- ticks `0, 1, 3, 5, …`. Their only shared safe point is `0`, so the
-- straight `Muro.Tower` composite `evenSpan ∘ₛ oddSpan` is trapped at
-- `0` (`parity-straight-stuck`), whereas the skew stack `paritySkew`
-- preserves 2-tick `BoundedLiveness`, `Observability`, and
-- `Realizability`.
------------------------------------------------------------------------

module ParityExample where

  data MStep : ℕ → ℕ → Set where
    tick : ∀ n → MStep n (suc n)

  MSys : Sys
  MSys = mkSys ℕ MStep

  data EvenStep : ℕ → ℕ → Set where
    stepEven : ∀ k → EvenStep k (suc k)

  EvenSys : Sys
  EvenSys = mkSys ℕ EvenStep

  evenToM : ℕ → ℕ
  evenToM zero    = zero
  evenToM (suc k) = suc (suc (evenToM k))

  evenMor : Mor EvenSys MSys
  evenMor = mkMor
    evenToM
    (λ { (stepEven k) → tick (evenToM k) ∷ₚ oneStep (tick (suc (evenToM k))) })

  evenSpan : Span EvenSys MSys
  evenSpan = mkSpan EvenSys (idMor EvenSys) evenMor

  data OddState : Set where
    oddZero : OddState
    oddPos  : ℕ → OddState

  data OddStep : OddState → OddState → Set where
    stepFromZero : OddStep oddZero (oddPos zero)
    stepOdd      : ∀ k → OddStep (oddPos k) (oddPos (suc k))

  OddSys : Sys
  OddSys = mkSys OddState OddStep

  oddToM : OddState → ℕ
  oddToM oddZero    = zero
  oddToM (oddPos k) = suc (evenToM k)

  oddMor : Mor OddSys MSys
  oddMor = mkMor
    oddToM
    (λ { stepFromZero → oneStep (tick zero)
       ; (stepOdd k)  →
           tick (suc (evenToM k)) ∷ₚ oneStep (tick (suc (suc (evenToM k)))) })

  oddSpan : Span MSys OddSys
  oddSpan = mkSpan OddSys oddMor (idMor OddSys)

  even≢odd : ∀ j k → evenToM j ≡ suc (evenToM k) → ⊥
  even≢odd zero    _       ()
  even≢odd (suc _) zero    ()
  even≢odd (suc j) (suc k) eq = even≢odd j k (suc-inj (suc-inj eq))
    where
    suc-inj : ∀ {m n} → suc m ≡ suc n → m ≡ n
    suc-inj refl = refl

  -- Straight `evenSpan ∘ₛ oddSpan` has no safe point outside tick `0`.
  parity-only-zero-synced :
    ∀ (s : Sync evenSpan oddSpan) →
    Sync.lo s ≡ zero × Sync.hi s ≡ oddZero
  parity-only-zero-synced (sync zero    oddZero    _)   = refl , refl
  parity-only-zero-synced (sync (suc _) oddZero    ())
  parity-only-zero-synced (sync j       (oddPos k) coh) =
    ⊥-elim (even≢odd j k coh)

  parity-straight-stuck :
    ∀ {s₁ s₂ : Sync evenSpan oddSpan}
      (p : Path (Span.Apex (evenSpan ∘ₛ oddSpan)) s₁ s₂) →
    aState (evenSpan ∘ₛ oddSpan) s₂ ≡ oddZero
  parity-straight-stuck {s₂ = s₂} _ = proj₂ (parity-only-zero-synced s₂)

  -- Progress measures: ≥1 step on `EvenSys` / `OddSys`, ≥2 ticks on `MSys`.
  lenProgress : ∀ (S : Sys) (k : ℕ) → Progress (pathComp S)
  lenProgress S k = mkProgress
    (λ p → suc k ≤ pathLen p)
    (λ ())
    (λ f g pg →
       subst (suc k ≤_) (sym (pathLen-++ f g))
             (≤-trans pg (m≤n+m (pathLen g) (pathLen f))))
    (λ f g pf →
       subst (suc k ≤_) (sym (pathLen-++ f g))
             (≤-trans pf (m≤m+n (pathLen f) (pathLen g))))
    where
    m≤m+n : ∀ m n → m ≤ m + n
    m≤m+n zero    _ = z≤n
    m≤m+n (suc m) n = s≤s (m≤m+n m n)

    s≤sn : ∀ x → x ≤ suc x
    s≤sn zero    = z≤n
    s≤sn (suc x) = s≤s (s≤sn x)

    m≤n+m : ∀ m n → m ≤ n + m
    m≤n+m m zero    = ≤-refl
    m≤n+m m (suc n) = ≤-trans (m≤n+m m n) (s≤sn (n + m))

  evenProg : Progress (pathComp EvenSys)
  evenProg = lenProgress EvenSys zero

  mProg2 : Progress (pathComp MSys)
  mProg2 = lenProgress MSys (suc zero)

  oddProg : Progress (pathComp OddSys)
  oddProg = lenProgress OddSys zero

  evenBoundedLive : BoundedLiveness (fromTowerSpan evenSpan) mProg2 evenProg
  evenBoundedLive _ here                 ()
  evenBoundedLive _ (stepEven k ∷ₚ rest) _ =
    let f = stepEven k ∷ₚ rest in
    mkBoundedHit _ f here
      (trans (sym (++ₚ-idʳ f)) (cong (_++ₚ here) (sym (mapPath-id f))))
      (s≤s (s≤s z≤n))

  oddBoundedLive : BoundedLiveness (fromTowerSpan oddSpan) oddProg mProg2
  oddBoundedLive _          here                                       ()
  oddBoundedLive _          (tick _ ∷ₚ here)                           (s≤s ())
  oddBoundedLive oddZero    (tick .zero ∷ₚ (tick .(suc zero) ∷ₚ rest)) _ =
    mkBoundedHit (oddPos zero) (oneStep stepFromZero) (tick (suc zero) ∷ₚ rest)
      refl (s≤s z≤n)
  oddBoundedLive (oddPos k) (tick ._ ∷ₚ (tick ._ ∷ₚ rest))             _ =
    mkBoundedHit (oddPos (suc k)) (oneStep (stepOdd k)) rest
      refl (s≤s z≤n)

  paritySkew : SkewSpan (pathComp EvenSys) (pathComp OddSys)
  paritySkew = stackSkew (fromTowerSpan evenSpan) (fromTowerSpan oddSpan)
                         (within (pathComp MSys) pathLen 1)
                         (within (pathComp MSys) pathLen 1)

  -- One concrete `EvenSys` step (2 ticks) suffices for abstract `OddSys`
  -- progress across `paritySkew`, even though the layers never share a
  -- safe point past `0`.
  parity-skew-boundedLive : BoundedLiveness paritySkew oddProg evenProg
  parity-skew-boundedLive =
    stackBoundedLiveness oddProg mProg2 evenProg oddBoundedLive evenBoundedLive

  -- Uniqueness of deterministic `MSys` tick paths (gives exact middle
  -- path accounting with at most 1 tick of slack).
  mPath-endpoint : ∀ {a b} (p : Path MSys a b) → a + pathLen p ≡ b
  mPath-endpoint {a} here           = +-identityʳ a
  mPath-endpoint {a} (tick .a ∷ₚ p) =
    trans (+-suc a (pathLen p)) (mPath-endpoint p)

  private
    mTicks : ∀ a len {b} → a + len ≡ b → Path MSys a b
    mTicks a zero    eq =
      subst (Path MSys a) (trans (sym (+-identityʳ a)) eq) here
    mTicks a (suc l) eq =
      tick a ∷ₚ mTicks (suc a) l (trans (sym (+-suc a l)) eq)

    mTicks-irrel : ∀ a len {b} (e₁ e₂ : a + len ≡ b) →
                   mTicks a len e₁ ≡ mTicks a len e₂
    mTicks-irrel a len e₁ e₂ = cong (mTicks a len) (≡-irrelevant e₁ e₂)

    mPath-canon : ∀ {a b} (p : Path MSys a b) (eq : a + pathLen p ≡ b) →
                  mTicks a (pathLen p) eq ≡ p
    mPath-canon {a} here eq =
      cong (λ e → subst (Path MSys a) e here)
           (≡-irrelevant (trans (sym (+-identityʳ a)) eq) refl)
    mPath-canon {a} (tick .a ∷ₚ p) eq =
      cong (tick a ∷ₚ_) (mPath-canon p (trans (sym (+-suc a (pathLen p))) eq))

  mPath-unique : ∀ {a b} (p q : Path MSys a b) → p ≡ q
  mPath-unique {a} {b} p q =
    let ep  = mPath-endpoint p
        eq  = mPath-endpoint q
        lEq = +-cancelˡ-≡ a (pathLen p) (pathLen q) (trans ep (sym eq))
    in trans (sym (mPath-canon p ep))
         (trans (mTicks-cong lEq ep eq)
                (mPath-canon q eq))
    where
    mTicks-cong : ∀ {l₁ l₂} → l₁ ≡ l₂ →
                  (e₁ : a + l₁ ≡ b) (e₂ : a + l₂ ≡ b) →
                  mTicks a l₁ e₁ ≡ mTicks a l₂ e₂
    mTicks-cong refl e₁ e₂ = mTicks-irrel a _ e₁ e₂

  private
    data ParityView : ℕ → Set where
      pvZero : ParityView zero
      pvOdd  : ∀ k → ParityView (suc (evenToM k))
      pvEven : ∀ k → ParityView (evenToM (suc k))

    parityView : (n : ℕ) → ParityView n
    parityView zero = pvZero
    parityView (suc n) with parityView n
    ... | pvZero   = pvOdd zero
    ... | pvOdd k  = pvEven k
    ... | pvEven k = pvOdd (suc k)

    oddFromZero : ∀ k → Path OddSys oddZero (oddPos k)
    oddFromZero zero    = oneStep stepFromZero
    oddFromZero (suc k) = oddFromZero k ++ₚ oneStep (stepOdd k)

    oddStepsUp : ∀ j d → Path OddSys (oddPos j) (oddPos (d + j))
    oddStepsUp _ zero    = here
    oddStepsUp j (suc d) = oddStepsUp j d ++ₚ oneStep (stepOdd (d + j))

    evenDiff : ∀ j k → evenToM j ≤ evenToM k → Σ ℕ (λ d → d + j ≡ k)
    evenDiff zero    k       _              = k , +-identityʳ k
    evenDiff (suc _) zero    ()
    evenDiff (suc j) (suc k) (s≤s (s≤s le)) =
      let d , eq = evenDiff j k le
      in d , trans (+-suc d j) (cong suc eq)

    oddReachPos : ∀ (r : OddState) k → oddToM r ≤ oddToM (oddPos k) →
                  Path OddSys r (oddPos k)
    oddReachPos oddZero    k _          = oddFromZero k
    oddReachPos (oddPos j) k (s≤s leEv) =
      let d , eq = evenDiff j k leEv
      in subst (Path OddSys (oddPos j)) (cong oddPos eq) (oddStepsUp j d)

    mPath⇒≤ : ∀ {a b} → Path MSys a b → a ≤ b
    mPath⇒≤ {a} p = subst (a ≤_) (mPath-endpoint p) (m≤m+n a (pathLen p))
      where
      m≤m+n : ∀ m n → m ≤ m + n
      m≤m+n zero    _ = z≤n
      m≤m+n (suc m) n = s≤s (m≤m+n m n)

  oddObservability : Observability (fromTowerSpan oddSpan) (within (pathComp MSys) pathLen 1)
  oddObservability r {z} f with parityView z | mPath⇒≤ f
  oddObservability oddZero    f | pvZero   | _  =
    mkTrip oddZero here here z≤n (mPath-unique here (f ++ₚ here))
  oddObservability (oddPos _) _ | pvZero   | ()
  oddObservability r          f | pvOdd k  | le =
    let g = oddReachPos r k le in
    mkTrip (oddPos k) g here z≤n (mPath-unique (mapPath oddMor g) (f ++ₚ here))
  oddObservability r          f | pvEven k | le =
    let k1 = oneStep (tick (evenToM (suc k)))
        g  = oddReachPos r (suc k) (≤-trans le (s≤sn (evenToM (suc k))))
    in mkTrip (oddPos (suc k)) g k1 (s≤s z≤n)
              (mPath-unique (mapPath oddMor g) (f ++ₚ k1))
    where
    s≤sn : ∀ x → x ≤ suc x
    s≤sn zero    = z≤n
    s≤sn (suc x) = s≤s (s≤sn x)

  evenObservability :
    Observability (fromTowerSpan evenSpan) (noSlack (pathComp EvenSys))
  evenObservability _ f =
    mkTrip _ f here nsId (trans (mapPath-id f) (sym (++ₚ-idʳ f)))

  parity-skew-observable :
    Observability paritySkew (noSlack (pathComp EvenSys))
  parity-skew-observable =
    observabilityCompose {toReal = within (pathComp MSys) pathLen 1}
      oddObservability evenObservability

  private
    evenStepsUp : ∀ j d → Path EvenSys j (d + j)
    evenStepsUp _ zero    = here
    evenStepsUp j (suc d) = evenStepsUp j d ++ₚ oneStep (stepEven (d + j))

    evenReach : ∀ j k → evenToM j ≤ evenToM k → Path EvenSys j k
    evenReach j k le =
      let d , eq = evenDiff j k le
      in subst (Path EvenSys j) eq (evenStepsUp j d)

  evenRealizability : Realizability (fromTowerSpan evenSpan) (within (pathComp MSys) pathLen 1)
  evenRealizability o {z} f with parityView z | mPath⇒≤ f
  evenRealizability zero    f | pvZero   | _  =
    mkTrip zero here here z≤n (mPath-unique here (f ++ₚ here))
  evenRealizability (suc _) _ | pvZero   | ()
  evenRealizability o       f | pvEven k | le =
    let g = evenReach o (suc k) le in
    mkTrip (suc k) g here z≤n (mPath-unique (mapPath evenMor g) (f ++ₚ here))
  evenRealizability o       f | pvOdd k  | le =
    let k1 = oneStep (tick (suc (evenToM k)))
        g  = evenReach o (suc k) (≤-trans le (s≤sn (suc (evenToM k))))
    in mkTrip (suc k) g k1 (s≤s z≤n)
              (mPath-unique (mapPath evenMor g) (f ++ₚ k1))
    where
    s≤sn : ∀ x → x ≤ suc x
    s≤sn zero    = z≤n
    s≤sn (suc x) = s≤s (s≤sn x)

  oddRealizability :
    Realizability (fromTowerSpan oddSpan) (noSlack (pathComp OddSys))
  oddRealizability _ f =
    mkTrip _ f here nsId (trans (mapPath-id f) (sym (++ₚ-idʳ f)))

  parity-skew-realizable :
    Realizability paritySkew (noSlack (pathComp OddSys))
  parity-skew-realizable =
    realizabilityCompose {toObs = within (pathComp MSys) pathLen 1}
      oddRealizability evenRealizability

  -- Explicit non-vacuity witness past tick `0`: for every `k`,
  -- `paritySkew` has an inhabited `RealizePt` at `(suc k, oddPos k)`
  -- (concrete tick `2(k+1)` ≠ `0`), and one concrete `EvenSys` step
  -- produces an abstract `OddSys` step past `oddZero`.
  parityRealAt : ℕ → SkewSpan.RealizePt paritySkew
  parityRealAt k =
    mkStackReal (suc k) (oddPos k)
                (oneStep (tick (suc (evenToM k)))) (s≤s z≤n)

  parity-skew-witness-past-zero :
    ∀ (k : ℕ) →
    rObC paritySkew (parityRealAt k) ≡ suc k
    × rObA paritySkew (parityRealAt k) ≡ oddPos k
    × Σ (BoundedHit paritySkew oddProg (parityRealAt k) (oneStep (stepEven (suc k))))
        (λ h → aOb (SkewSpan.bridge paritySkew) (BoundedHit.target h)
               ≡ oddPos (suc k))
  parity-skew-witness-past-zero k =
    refl , refl ,
    (parity-skew-boundedLive (parityRealAt k) (oneStep (stepEven (suc k))) (s≤s z≤n) , refl)

------------------------------------------------------------------------
-- Part 8: 3D Reflective Control-Plane Seam (`arXiv:2612.24412` §7.4).
--
-- Connects `Muro.Tower.Control` (`FusedSys`, `CoupledSys`, `fusionSpan`,
-- `UpgradeSys`, `drainQueue`, `BackAuthority`, `OneShotCap`) to
-- `SkewSpan`:
--   1. `fusedSkewSpan` satisfies `SplitInterpretability`
--      (`fused-splitInterpretability`); converse `fusionSkewSpan`
--      satisfies `Realizability` (`fusionSkew-realizability`) and fails
--      `Observability` even with arbitrary slack
--      (`fusionSkew-not-observable`, via `NonFusableCounterexample`).
--   2. `upgradeSkewSpan` satisfies `Observability`
--      (`upgradeSkew-observability`, exact `cHom` lift) and, under
--      `BackComplete`, dual `Realizability` (`upgradeSkew-realizability`).
--   3. `quiescentUpgradeSkew` separates empty-mailbox `B₁` realization
--      points (`QuiescentV1`) from re-fused `B₂` observation points
--      (`QuiescentV2`); `reflective-drain-trip` turns any pre-upgrade
--      fused `B₁` run plus mid-flight `UpgradeSys` hot-swap with a
--      `WellQueued` mailbox `qMid` into a skew `Trip` whose forward
--      slack is bounded by `within pathLen (length qMid)`.
--   4. `reflective-defuse-upgrade-refuse` composes that `Trip` with
--      post-re-fusion `FusedSys F B₂` execution into an `endSt`-indexed
--      `ReflectiveOutcome` carrying `apexRun`, `apexSplit`, `drainRun`,
--      `drainEq`, `preConcreteAccount`, `postSwapConcreteAccount`, and
--      exact `concreteAccount`, preserving token
--      non-forgery (`reflective-no-forgery`) and one-shot capability
--      non-resurrection (`reflective-outcome-cap-stays-spent`,
--      `reflective-cap-stays-spent`).
------------------------------------------------------------------------

module ReflectiveControl where

  fusedSkewSpan :
    ∀ {Cid CallReq CallRep CastMsg}
      (F : Front Cid CallReq CallRep CastMsg)
      (B : Back CallReq CallRep CastMsg) →
    SkewSpan (pathComp (FusedSys F B)) (pathComp (CoupledSys F B))
  fusedSkewSpan F B = fromTowerSpan (fusedToCoupledSpan F B)

  fused-splitInterpretability :
    ∀ {Cid CallReq CallRep CastMsg}
      {F : Front Cid CallReq CallRep CastMsg}
      {B : Back CallReq CallRep CastMsg} →
    SplitInterpretability (fusedSkewSpan F B)
  fused-splitInterpretability {F = F} {B = B} =
    (λ _ _ f → f , mapPath-id f) ,
    (λ g₁ g₂ eq →
       cong (mapPath (fusedToCoupledMor F B))
            (trans (sym (mapPath-id g₁)) (trans eq (mapPath-id g₂))))

  fusionSkewSpan :
    ∀ {Cid CallReq CallRep CastMsg}
      (F : Front Cid CallReq CallRep CastMsg)
      (B : Back CallReq CallRep CastMsg) →
    SkewSpan (pathComp (CoupledSys F B)) (pathComp (FusedSys F B))
  fusionSkewSpan F B = fromTowerSpan (fusionSpan F B)

  fusionSkew-realizability :
    ∀ {Cid CallReq CallRep CastMsg}
      {F : Front Cid CallReq CallRep CastMsg}
      {B : Back CallReq CallRep CastMsg} →
    Realizability (fusionSkewSpan F B) (noSlack (pathComp (FusedSys F B)))
  fusionSkew-realizability _ f =
    mkTrip _ f here nsId (trans (mapPath-id f) (sym (++ₚ-idʳ f)))

  fusionSkew-not-observable :
    let open NonFusableCounterexample
    in ¬ Observability (fusionSkewSpan ExF ExB)
                       (anyTest (pathComp (CoupledSys ExF ExB)))
  fusionSkew-not-observable obs
    with obs (NonFusableCounterexample.fInit , tt)
             NonFusableCounterexample.coupledReachesSeen
  ... | mkTrip _ g here _ _ =
    NonFusableCounterexample.noFusedPathToSeen g
  ... | mkTrip _ _ (csLocal () ∷ₚ _) _ _
  ... | mkTrip _ _ (csEnqCast () ∷ₚ _) _ _
  ... | mkTrip _ _ (csEnqCall () ∷ₚ _) _ _

  mapUsV1 :
    ∀ {Cid CallReq CallRep CastMsg}
      {F : Front Cid CallReq CallRep CastMsg}
      {B₁ B₂ : Back CallReq CallRep CastMsg}
      {CC : Back.BState B₁ → Back.BState B₂ → Set}
      {c c′ : CoupledState F B₁} →
    Path (CoupledSys F B₁) c c′ →
    Path (UpgradeSys F B₁ B₂ CC) (ugV1 c) (ugV1 c′)
  mapUsV1 here      = here
  mapUsV1 (st ∷ₚ p) = usV1 st ∷ₚ mapUsV1 p

  mapUsV2 :
    ∀ {Cid CallReq CallRep CastMsg}
      {F : Front Cid CallReq CallRep CastMsg}
      {B₁ B₂ : Back CallReq CallRep CastMsg}
      {CC : Back.BState B₁ → Back.BState B₂ → Set}
      {c c′ : CoupledState F B₂} →
    Path (CoupledSys F B₂) c c′ →
    Path (UpgradeSys F B₁ B₂ CC) (ugV2 c) (ugV2 c′)
  mapUsV2 here      = here
  mapUsV2 (st ∷ₚ p) = usV2 st ∷ₚ mapUsV2 p

  pathLen-mapUsV2 :
    ∀ {Cid CallReq CallRep CastMsg}
      {F : Front Cid CallReq CallRep CastMsg}
      {B₁ B₂ : Back CallReq CallRep CastMsg}
      {CC : Back.BState B₁ → Back.BState B₂ → Set}
      {c c′ : CoupledState F B₂}
      (p : Path (CoupledSys F B₂) c c′) →
    pathLen (mapUsV2 {B₁ = B₁} {CC = CC} p) ≡ pathLen p
  pathLen-mapUsV2 here      = refl
  pathLen-mapUsV2 {B₁ = B₁} {CC = CC} (_ ∷ₚ p) =
    cong suc (pathLen-mapUsV2 {B₁ = B₁} {CC = CC} p)

  upgradeSkewSpan :
    ∀ {Cid CallReq CallRep CastMsg}
      (F : Front Cid CallReq CallRep CastMsg)
      {B₁ B₂ A : Back CallReq CallRep CastMsg}
      (sim₁ : BackSim B₁ A) (sim₂ : BackSim B₂ A)
      {CC : Back.BState B₁ → Back.BState B₂ → Set}
      (coh : CodeChangeCoh sim₁ sim₂ CC) →
    SkewSpan (pathComp (UpgradeSys F B₁ B₂ CC)) (pathComp (CoupledSys F A))
  upgradeSkewSpan F sim₁ sim₂ coh =
    fromTowerSpan (upgradeSpan F sim₁ sim₂ coh)

  private
    UpgradeInv :
      ∀ {Cid CallReq CallRep CastMsg}
        {F : Front Cid CallReq CallRep CastMsg}
        {B₁ B₂ A : Back CallReq CallRep CastMsg} →
      BackSim B₁ A → BackSim B₂ A → UpgradeState F B₁ B₂ → Set
    UpgradeInv sim₁ _    (ugV1 c) = BackSim.Inv sim₁ (CoupledState.backSt c)
    UpgradeInv _    sim₂ (ugV2 c) = BackSim.Inv sim₂ (CoupledState.backSt c)

    mkUpgradeApex :
      ∀ {Cid CallReq CallRep CastMsg}
        {F : Front Cid CallReq CallRep CastMsg}
        {B₁ B₂ A : Back CallReq CallRep CastMsg}
        {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
        (u : UpgradeState F B₁ B₂) →
      UpgradeInv sim₁ sim₂ u →
      UpgradeApex F sim₁ sim₂
    mkUpgradeApex (ugV1 c) inv = uaV1 c inv
    mkUpgradeApex (ugV2 c) inv = uaV2 c inv

    upgradeConcrete-mk :
      ∀ {Cid CallReq CallRep CastMsg}
        {F : Front Cid CallReq CallRep CastMsg}
        {B₁ B₂ A : Back CallReq CallRep CastMsg}
        {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
        (u : UpgradeState F B₁ B₂) (inv : UpgradeInv sim₁ sim₂ u) →
      upgradeConcrete (mkUpgradeApex {sim₁ = sim₁} {sim₂ = sim₂} u inv) ≡ u
    upgradeConcrete-mk (ugV1 _) _ = refl
    upgradeConcrete-mk (ugV2 _) _ = refl

    stepCoupledSim :
      ∀ {Cid CallReq CallRep CastMsg}
        {F : Front Cid CallReq CallRep CastMsg}
        {B A : Back CallReq CallRep CastMsg}
        (sim : BackSim B A) {c c′ : CoupledState F B} →
      (inv : BackSim.Inv sim (CoupledState.backSt c)) →
      CoupledStep F B c c′ →
      BackSim.Inv sim (CoupledState.backSt c′)
      × CoupledStep F A
          (mkCoupled (CoupledState.frontSt c) (CoupledState.mailbox c)
                     (BackSim.abs sim (CoupledState.backSt c)))
          (mkCoupled (CoupledState.frontSt c′) (CoupledState.mailbox c′)
                     (BackSim.abs sim (CoupledState.backSt c′)))
    stepCoupledSim _   inv (csLocal l)       = inv , csLocal l
    stepCoupledSim _   inv (csEnqCast sc)    = inv , csEnqCast sc
    stepCoupledSim _   inv (csEnqCall sc)    = inv , csEnqCall sc
    stepCoupledSim sim inv (csDispCast hc)   =
      let inv′ , hcA = BackSim.simCast sim inv hc
      in inv′ , csDispCast hcA
    stepCoupledSim sim inv (csDispCall hc rr) =
      let inv′ , hcA = BackSim.simCall sim inv hc
      in inv′ , csDispCall hcA rr

    stepConsEq :
      ∀ {S : Sys} {a b c d : Sys.State S}
        (st : Sys.Step S a b) (eq : c ≡ d)
        {p : Path S b c} {q : Path S b d} →
      subst (Path S b) eq p ≡ q →
      subst (Path S a) eq (st ∷ₚ p) ≡ (st ∷ₚ q)
    stepConsEq st refl eqP = cong (st ∷ₚ_) eqP

    upgradeLiftPath :
      ∀ {Cid CallReq CallRep CastMsg}
        {F : Front Cid CallReq CallRep CastMsg}
        {B₁ B₂ A : Back CallReq CallRep CastMsg}
        {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
        {CC : Back.BState B₁ → Back.BState B₂ → Set}
        (coh : CodeChangeCoh sim₁ sim₂ CC)
        {u₁ u₂ : UpgradeState F B₁ B₂}
        (inv₁ : UpgradeInv sim₁ sim₂ u₁)
        (p : Path (UpgradeSys F B₁ B₂ CC) u₁ u₂) →
      Σ (UpgradeInv sim₁ sim₂ u₂)
        (λ inv₂ →
           Σ (Path (Span.Apex (upgradeSpan F sim₁ sim₂ coh))
                   (mkUpgradeApex {sim₁ = sim₁} {sim₂ = sim₂} u₁ inv₁)
                   (mkUpgradeApex {sim₁ = sim₁} {sim₂ = sim₂} u₂ inv₂))
             (λ pAp →
                subst (Path (UpgradeSys F B₁ B₂ CC) _)
                      (upgradeConcrete-mk {sim₁ = sim₁} {sim₂ = sim₂} u₂ inv₂)
                      (subst (λ u → Path (UpgradeSys F B₁ B₂ CC) u _)
                             (upgradeConcrete-mk {sim₁ = sim₁} {sim₂ = sim₂} u₁ inv₁)
                             (cPath (upgradeSpan F sim₁ sim₂ coh) pAp))
                ≡ p))
    upgradeLiftPath _   {ugV1 _} inv₁ here = inv₁ , here , refl
    upgradeLiftPath _   {ugV2 _} inv₂ here = inv₂ , here , refl
    upgradeLiftPath {sim₁ = sim₁} coh {ugV1 _} inv₁ (usV1 st₁ ∷ₚ rest) =
      let inv₁′ , stA = stepCoupledSim sim₁ inv₁ st₁
          inv₂ , pRest , eqC = upgradeLiftPath coh inv₁′ rest
      in inv₂ , (uasStep (usV1 st₁) (oneStep stA) ∷ₚ pRest) ,
         stepConsEq (usV1 st₁) (upgradeConcrete-mk _ inv₂) eqC
    upgradeLiftPath {F = F} {A = A} {sim₁ = sim₁} {sim₂ = sim₂} coh
                    {ugV1 (mkCoupled f q b₁)} inv₁ (usCodeChange cc ∷ₚ rest) =
      let inv₂′ = CodeChangeCoh.presInv coh inv₁ cc
          eqA   = CodeChangeCoh.presAbs coh inv₁ cc
          pA    = subst (λ a → Path (CoupledSys F A)
                                    (mkCoupled f q (BackSim.abs sim₁ b₁))
                                    (mkCoupled f q a))
                        (sym eqA) here
          inv₂ , pRest , eqC = upgradeLiftPath coh inv₂′ rest
      in inv₂ , (uasStep (usCodeChange cc) pA ∷ₚ pRest) ,
         stepConsEq (usCodeChange cc) (upgradeConcrete-mk _ inv₂) eqC
    upgradeLiftPath {sim₂ = sim₂} coh {ugV2 _} inv₂ (usV2 st₂ ∷ₚ rest) =
      let inv₂′ , stA = stepCoupledSim sim₂ inv₂ st₂
          invEnd , pRest , eqC = upgradeLiftPath coh inv₂′ rest
      in invEnd , (uasStep (usV2 st₂) (oneStep stA) ∷ₚ pRest) ,
         stepConsEq (usV2 st₂) (upgradeConcrete-mk _ invEnd) eqC

    liftCoupledComplete :
      ∀ {Cid CallReq CallRep CastMsg}
        {F : Front Cid CallReq CallRep CastMsg}
        {B A : Back CallReq CallRep CastMsg}
        {sim : BackSim B A} → BackComplete sim →
      ∀ (c : CoupledState F B) (inv : BackSim.Inv sim (CoupledState.backSt c))
        {ca₂ : CoupledState F A} →
      CoupledStep F A
        (mkCoupled (CoupledState.frontSt c) (CoupledState.mailbox c)
                   (BackSim.abs sim (CoupledState.backSt c)))
        ca₂ →
      Σ (CoupledState F B)
        (λ c′ → CoupledStep F B c c′
              × BackSim.Inv sim (CoupledState.backSt c′)
              × mkCoupled (CoupledState.frontSt c′) (CoupledState.mailbox c′)
                          (BackSim.abs sim (CoupledState.backSt c′))
                ≡ ca₂)
    liftCoupledComplete _  (mkCoupled _ _ _) inv (csLocal l)    =
      _ , csLocal l , inv , refl
    liftCoupledComplete _  (mkCoupled _ _ _) inv (csEnqCast sc) =
      _ , csEnqCast sc , inv , refl
    liftCoupledComplete _  (mkCoupled _ _ _) inv (csEnqCall sc) =
      _ , csEnqCall sc , inv , refl
    liftCoupledComplete bc (mkCoupled f (mCast _ ∷ q) b) inv (csDispCast hcA) =
      let b′ , hcB , inv′ , eqA = BackComplete.compCast bc inv hcA
      in mkCoupled f q b′ , csDispCast hcB , inv′ , cong (mkCoupled f q) eqA
    liftCoupledComplete bc (mkCoupled _ (mCall _ _ ∷ q) b) inv (csDispCall hcA rr) =
      let b′ , hcB , inv′ , eqA = BackComplete.compCall bc inv hcA
      in mkCoupled _ q b′ , csDispCall hcB rr , inv′ , cong (mkCoupled _ q) eqA

    combineStep :
      ∀ {S : Sys} {a₀ aₘ caₘ a₂ ca₂ : Sys.State S}
        (st : Sys.Step S a₀ caₘ) (eqM : aₘ ≡ caₘ) (eq₂ : a₂ ≡ ca₂)
        (pRest : Path S aₘ a₂) (rest : Path S caₘ ca₂) →
      subst (Path S caₘ) eq₂ (subst (λ x → Path S x a₂) eqM pRest) ≡ rest →
      subst (Path S a₀) eq₂
            (subst (Path S a₀) (sym eqM) (oneStep st) ++ₚ pRest)
      ≡ (st ∷ₚ rest)
    combineStep st refl refl _ _ eqP = cong (st ∷ₚ_) eqP

    upgradeRealizeAux :
      ∀ {Cid CallReq CallRep CastMsg}
        {F : Front Cid CallReq CallRep CastMsg}
        {B₁ B₂ A : Back CallReq CallRep CastMsg}
        {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
        {CC : Back.BState B₁ → Back.BState B₂ → Set}
        (coh : CodeChangeCoh sim₁ sim₂ CC) →
      BackComplete sim₁ → BackComplete sim₂ →
      ∀ (o₁ : UpgradeApex F sim₁ sim₂) {ca₁ ca₂ : CoupledState F A} →
      (eq₁ : upgradeAbstract sim₁ sim₂ o₁ ≡ ca₁) →
      (pA : Path (CoupledSys F A) ca₁ ca₂) →
      Σ (UpgradeApex F sim₁ sim₂)
        (λ o₂ →
           Σ (Path (Span.Apex (upgradeSpan F sim₁ sim₂ coh)) o₁ o₂)
             (λ pAp →
                Σ (upgradeAbstract sim₁ sim₂ o₂ ≡ ca₂)
                  (λ eq₂ →
                     subst (Path (CoupledSys F A) ca₁) eq₂
                           (subst (λ x → Path (CoupledSys F A) x _)
                                  eq₁ (aPath (upgradeSpan F sim₁ sim₂ coh) pAp))
                     ≡ pA)))
    upgradeRealizeAux _ _ _ o₁ refl here = o₁ , here , refl , refl
    upgradeRealizeAux {F = F} {A = A} {sim₁ = sim₁} {sim₂ = sim₂} coh bc₁ bc₂
                      (uaV1 c₁ inv₁) refl (stA ∷ₚ rest) =
      let c₁′ , st₁ , inv₁′ , eqM = liftCoupledComplete bc₁ c₁ inv₁ stA
          pStep = subst (Path (CoupledSys F A) _) (sym eqM) (oneStep stA)
          o₂ , pRest , eq₂ , eqP =
            upgradeRealizeAux coh bc₁ bc₂ (uaV1 c₁′ inv₁′) eqM rest
      in o₂ , (uasStep (usV1 st₁) pStep ∷ₚ pRest) , eq₂ ,
         combineStep stA eqM eq₂ (aPath (upgradeSpan F sim₁ sim₂ coh) pRest) rest eqP
    upgradeRealizeAux {F = F} {A = A} {sim₁ = sim₁} {sim₂ = sim₂} coh bc₁ bc₂
                      (uaV2 c₂ inv₂) refl (stA ∷ₚ rest) =
      let c₂′ , st₂ , inv₂′ , eqM = liftCoupledComplete bc₂ c₂ inv₂ stA
          pStep = subst (Path (CoupledSys F A) _) (sym eqM) (oneStep stA)
          o₂ , pRest , eq₂ , eqP =
            upgradeRealizeAux coh bc₁ bc₂ (uaV2 c₂′ inv₂′) eqM rest
      in o₂ , (uasStep (usV2 st₂) pStep ∷ₚ pRest) , eq₂ ,
         combineStep stA eqM eq₂ (aPath (upgradeSpan F sim₁ sim₂ coh) pRest) rest eqP

  upgradeSkew-observability :
    ∀ {Cid CallReq CallRep CastMsg}
      {F : Front Cid CallReq CallRep CastMsg}
      {B₁ B₂ A : Back CallReq CallRep CastMsg}
      {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
      {CC : Back.BState B₁ → Back.BState B₂ → Set}
      (coh : CodeChangeCoh sim₁ sim₂ CC) →
    Observability (upgradeSkewSpan F sim₁ sim₂ coh)
                  (noSlack (pathComp (UpgradeSys F B₁ B₂ CC)))
  upgradeSkew-observability coh (uaV1 c₁ inv₁) {ugV1 _} f =
    let inv₂ , pAp , eqC = upgradeLiftPath coh {u₁ = ugV1 c₁} inv₁ f
    in mkTrip (uaV1 _ inv₂) pAp here nsId (trans eqC (sym (++ₚ-idʳ f)))
  upgradeSkew-observability coh (uaV1 c₁ inv₁) {ugV2 _} f =
    let inv₂ , pAp , eqC = upgradeLiftPath coh {u₁ = ugV1 c₁} inv₁ f
    in mkTrip (uaV2 _ inv₂) pAp here nsId (trans eqC (sym (++ₚ-idʳ f)))
  upgradeSkew-observability coh (uaV2 c₂ inv₂) {ugV1 _} f =
    let invEnd , pAp , eqC = upgradeLiftPath coh {u₁ = ugV2 c₂} inv₂ f
    in mkTrip (uaV1 _ invEnd) pAp here nsId (trans eqC (sym (++ₚ-idʳ f)))
  upgradeSkew-observability coh (uaV2 c₂ inv₂) {ugV2 _} f =
    let invEnd , pAp , eqC = upgradeLiftPath coh {u₁ = ugV2 c₂} inv₂ f
    in mkTrip (uaV2 _ invEnd) pAp here nsId (trans eqC (sym (++ₚ-idʳ f)))

  upgradeSkew-realizability :
    ∀ {Cid CallReq CallRep CastMsg}
      {F : Front Cid CallReq CallRep CastMsg}
      {B₁ B₂ A : Back CallReq CallRep CastMsg}
      {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
      {CC : Back.BState B₁ → Back.BState B₂ → Set}
      (coh : CodeChangeCoh sim₁ sim₂ CC) →
    BackComplete sim₁ → BackComplete sim₂ →
    Realizability (upgradeSkewSpan F sim₁ sim₂ coh)
                  (noSlack (pathComp (CoupledSys F A)))
  upgradeSkew-realizability {F = F} {A = A} {sim₁ = sim₁} {sim₂ = sim₂} coh bc₁ bc₂ o₁ {ca₂} pA =
    let o₂ , pAp , eq₂ , eqP = upgradeRealizeAux coh bc₁ bc₂ o₁ refl pA
    in mkTripNoSlack o₂ pAp eq₂ pA eqP
    where
    mkTripNoSlack :
      ∀ (o₂ : UpgradeApex F sim₁ sim₂)
        (pAp : Path (Span.Apex (upgradeSpan F sim₁ sim₂ coh)) o₁ o₂)
        {ca₂ : CoupledState F A}
        (eq₂ : upgradeAbstract sim₁ sim₂ o₂ ≡ ca₂)
        (f : Path (CoupledSys F A) (upgradeAbstract sim₁ sim₂ o₁) ca₂) →
      subst (Path (CoupledSys F A) (upgradeAbstract sim₁ sim₂ o₁)) eq₂
            (aPath (upgradeSpan F sim₁ sim₂ coh) pAp)
      ≡ f →
      Trip (converseBridge (SkewSpan.bridge (upgradeSkewSpan F sim₁ sim₂ coh)))
           (λ x → x) (noSlack (pathComp (CoupledSys F A))) o₁ f
    mkTripNoSlack o₂ pAp refl f eqP =
      mkTrip o₂ pAp here nsId (trans eqP (sym (++ₚ-idʳ f)))

  -- Skew span over `upgradeSpan` separating fused `B₁` realization points
  -- (empty mailbox under `B₁`) from re-fused `B₂` observation points
  -- (empty mailbox under `B₂`).
  record QuiescentV1 {Cid CallReq CallRep CastMsg : Set}
                     (F : Front Cid CallReq CallRep CastMsg)
                     {B₁ A : Back CallReq CallRep CastMsg}
                     (sim₁ : BackSim B₁ A) : Set where
    constructor mkQuiescentV1
    field
      fused : FusedState F B₁
      inv   : BackSim.Inv sim₁ (proj₂ fused)

  record QuiescentV2 {Cid CallReq CallRep CastMsg : Set}
                     (F : Front Cid CallReq CallRep CastMsg)
                     {B₂ A : Back CallReq CallRep CastMsg}
                     (sim₂ : BackSim B₂ A) : Set where
    constructor mkQuiescentV2
    field
      fused : FusedState F B₂
      inv   : BackSim.Inv sim₂ (proj₂ fused)

  quiescentUpgradeSkew :
    ∀ {Cid CallReq CallRep CastMsg}
      (F : Front Cid CallReq CallRep CastMsg)
      {B₁ B₂ A : Back CallReq CallRep CastMsg}
      (sim₁ : BackSim B₁ A) (sim₂ : BackSim B₂ A)
      {CC : Back.BState B₁ → Back.BState B₂ → Set}
      (coh : CodeChangeCoh sim₁ sim₂ CC) →
    SkewSpan (pathComp (UpgradeSys F B₁ B₂ CC)) (pathComp (CoupledSys F A))
  quiescentUpgradeSkew F sim₁ sim₂ coh = mkSkew
    (spanBridge (upgradeSpan F sim₁ sim₂ coh))
    (QuiescentV1 F sim₁)
    (QuiescentV2 F sim₂)
    (λ q → uaV1 (mkCoupled (proj₁ (QuiescentV1.fused q)) [] (proj₂ (QuiescentV1.fused q)))
                (QuiescentV1.inv q))
    (λ q → uaV2 (mkCoupled (proj₁ (QuiescentV2.fused q)) [] (proj₂ (QuiescentV2.fused q)))
                (QuiescentV2.inv q))

  private
    record SplitDrainLift
             {Cid CallReq CallRep CastMsg : Set}
             {F : Front Cid CallReq CallRep CastMsg}
             {B₁ B₂ A : Back CallReq CallRep CastMsg}
             {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
             {CC : Back.BState B₁ → Back.BState B₂ → Set}
             (coh : CodeChangeCoh sim₁ sim₂ CC)
             (f₀ : Front.FState F) (b₁₀ : Back.BState B₁)
             (inv₁₀ : BackSim.Inv sim₁ b₁₀)
             (f₂ : Front.FState F) (qMid : List (Mail Cid CallReq CastMsg))
             (b₂Mid : Back.BState B₂)
             (preRun : Path (UpgradeSys F B₁ B₂ CC)
                            (ugV1 (mkCoupled f₀ [] b₁₀))
                            (ugV2 (mkCoupled f₂ qMid b₂Mid)))
             (fb₃ : FusedState F B₂)
             (pDrain : Path (CoupledSys F B₂)
                            (mkCoupled f₂ qMid b₂Mid)
                            (mkCoupled (proj₁ fb₃) [] (proj₂ fb₃))) : Set where
      constructor mkSplitDrainLift
      field
        invMid   : BackSim.Inv sim₂ b₂Mid
        inv₂₃    : BackSim.Inv sim₂ (proj₂ fb₃)
        pApPre   : Path (Span.Apex (upgradeSpan F sim₁ sim₂ coh))
                        (uaV1 (mkCoupled f₀ [] b₁₀) inv₁₀)
                        (uaV2 (mkCoupled f₂ qMid b₂Mid) invMid)
        pApDrain : Path (Span.Apex (upgradeSpan F sim₁ sim₂ coh))
                        (uaV2 (mkCoupled f₂ qMid b₂Mid) invMid)
                        (uaV2 (mkCoupled (proj₁ fb₃) [] (proj₂ fb₃)) inv₂₃)
        eqCPre   : cPath (upgradeSpan F sim₁ sim₂ coh) pApPre ≡ preRun
        eqCDrain : cPath (upgradeSpan F sim₁ sim₂ coh) pApDrain ≡ mapUsV2 {CC = CC} pDrain

    splitDrainLift :
      ∀ {Cid CallReq CallRep CastMsg}
        {F : Front Cid CallReq CallRep CastMsg}
        {B₁ B₂ A : Back CallReq CallRep CastMsg}
        {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
        {CC : Back.BState B₁ → Back.BState B₂ → Set}
        (coh : CodeChangeCoh sim₁ sim₂ CC)
        {f₀ : Front.FState F} {b₁₀ : Back.BState B₁}
        (inv₁₀ : BackSim.Inv sim₁ b₁₀)
        {f₂ : Front.FState F} {qMid : List (Mail Cid CallReq CastMsg)}
        {b₂Mid : Back.BState B₂}
        (preRun : Path (UpgradeSys F B₁ B₂ CC)
                       (ugV1 (mkCoupled f₀ [] b₁₀))
                       (ugV2 (mkCoupled f₂ qMid b₂Mid)))
        {fb₃ : FusedState F B₂}
        (pDrain : Path (CoupledSys F B₂)
                       (mkCoupled f₂ qMid b₂Mid)
                       (mkCoupled (proj₁ fb₃) [] (proj₂ fb₃))) →
      SplitDrainLift coh f₀ b₁₀ inv₁₀ f₂ qMid b₂Mid preRun fb₃ pDrain
    splitDrainLift {B₁ = B₁} {CC = CC} coh {f₀} {b₁₀} inv₁₀ {f₂} {qMid} {b₂Mid} preRun pDrain =
      let pDrainU = mapUsV2 {B₁ = B₁} {CC = CC} pDrain
          invMid , pApPre , eqCPre =
            upgradeLiftPath coh {u₁ = ugV1 (mkCoupled f₀ [] b₁₀)} inv₁₀ preRun
          inv₂₃ , pApDrain , eqCDrain =
            upgradeLiftPath coh {u₁ = ugV2 (mkCoupled f₂ qMid b₂Mid)} invMid pDrainU
      in mkSplitDrainLift invMid inv₂₃ pApPre pApDrain eqCPre eqCDrain

  -- Any run from a fused `B₁` realization point through de-fusion and
  -- hot-upgrade to a `WellQueued` `B₂` state with mailbox `qMid` completes
  -- a skew `Trip` in `quiescentUpgradeSkew`, paying forward drain slack
  -- bounded by `length qMid`.
  reflective-drain-trip :
    ∀ {Cid CallReq CallRep CastMsg}
      {F : Front Cid CallReq CallRep CastMsg}
      {B₁ B₂ A : Back CallReq CallRep CastMsg}
      {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
      {CC : Back.BState B₁ → Back.BState B₂ → Set}
      (coh : CodeChangeCoh sim₁ sim₂ CC)
      (tb₂ : TotalBack B₂)
      (r : QuiescentV1 F sim₁)
      {f₂ : Front.FState F}
      {qMid : List (Mail Cid CallReq CastMsg)}
      {b₂Mid : Back.BState B₂} →
    (preRun : Path (UpgradeSys F B₁ B₂ CC)
                   (rObC (quiescentUpgradeSkew F sim₁ sim₂ coh) r)
                   (ugV2 (mkCoupled f₂ qMid b₂Mid))) →
    (wqMid : WellQueued F f₂ qMid) →
    Trip (SkewSpan.bridge (quiescentUpgradeSkew F sim₁ sim₂ coh))
         (SkewSpan.observeAt (quiescentUpgradeSkew F sim₁ sim₂ coh))
         (within (pathComp (UpgradeSys F B₁ B₂ CC)) pathLen (length qMid))
         (SkewSpan.realizeAt (quiescentUpgradeSkew F sim₁ sim₂ coh) r)
         preRun
  reflective-drain-trip {F = F} {B₁ = B₁} {B₂ = B₂} {sim₁ = sim₁} {sim₂ = sim₂} {CC = CC} coh tb₂
                        (mkQuiescentV1 (f₀ , b₁₀) inv₁₀) {f₂ = f₂} {qMid = qMid} {b₂Mid = b₂Mid}
                        preRun wqMid =
    let fb₃ , pDrain , eqLen = drainQueue tb₂ wqMid b₂Mid
        pDrainU  = mapUsV2 {B₁ = B₁} {CC = CC} pDrain
        sd       = splitDrainLift coh inv₁₀ preRun pDrain
        inv₂₃    = SplitDrainLift.inv₂₃ sd
        pApPre   = SplitDrainLift.pApPre sd
        pApDrain = SplitDrainLift.pApDrain sd
        eqCPre   = SplitDrainLift.eqCPre sd
        eqCDrain = SplitDrainLift.eqCDrain sd
        S = upgradeSpan F sim₁ sim₂ coh
        eqC =
          trans (mapPath-++ (Span.legC S) pApPre pApDrain)
            (trans (cong (_++ₚ cPath S pApDrain) eqCPre)
                   (cong (preRun ++ₚ_) eqCDrain))
        lenBound =
          subst (_≤ length qMid)
                (sym (trans (pathLen-mapUsV2 {B₁ = B₁} {CC = CC} pDrain) eqLen))
                ≤-refl
    in mkTrip (mkQuiescentV2 fb₃ inv₂₃) (pApPre ++ₚ pApDrain) pDrainU lenBound eqC

  record ReflectiveOutcome
           {Cid CallReq CallRep CastMsg : Set}
           {F : Front Cid CallReq CallRep CastMsg}
           {B₁ B₂ A : Back CallReq CallRep CastMsg}
           (sim₁ : BackSim B₁ A)
           (sim₂ : BackSim B₂ A)
           (CC : Back.BState B₁ → Back.BState B₂ → Set)
           (coh : CodeChangeCoh sim₁ sim₂ CC)
           (f₀ : Front.FState F) (b₁₀ : Back.BState B₁)
           (inv₁₀ : BackSim.Inv sim₁ b₁₀)
           (f₂ : Front.FState F)
           (qMid : List (Mail Cid CallReq CastMsg))
           (b₂Mid : Back.BState B₂)
           (endSt : FusedState F B₂) : Set where
    constructor mkReflectiveOutcome
    field
      invMid     : BackSim.Inv sim₂ b₂Mid
      refusedSt  : FusedState F B₂
      invRefused : BackSim.Inv sim₂ (proj₂ refusedSt)
      invEnd     : BackSim.Inv sim₂ (proj₂ endSt)
      preRun :
        Path (UpgradeSys F B₁ B₂ CC)
             (ugV1 (mkCoupled f₀ [] b₁₀))
             (ugV2 (mkCoupled f₂ qMid b₂Mid))
      drainRun :
        Path (CoupledSys F B₂)
             (mkCoupled f₂ qMid b₂Mid)
             (mkCoupled (proj₁ refusedSt) [] (proj₂ refusedSt))
      drainEq : pathLen drainRun ≡ length qMid
      postRun : Path (FusedSys F B₂) refusedSt endSt
      preApexRun :
        Path (Span.Apex (upgradeSpan F sim₁ sim₂ coh))
             (uaV1 (mkCoupled f₀ [] b₁₀) inv₁₀)
             (uaV2 (mkCoupled f₂ qMid b₂Mid) invMid)
      postSwapApexRun :
        Path (Span.Apex (upgradeSpan F sim₁ sim₂ coh))
             (uaV2 (mkCoupled f₂ qMid b₂Mid) invMid)
             (uaV2 (mkCoupled (proj₁ endSt) [] (proj₂ endSt)) invEnd)
      apexRun :
        Path (Span.Apex (upgradeSpan F sim₁ sim₂ coh))
             (uaV1 (mkCoupled f₀ [] b₁₀) inv₁₀)
             (uaV2 (mkCoupled (proj₁ endSt) [] (proj₂ endSt)) invEnd)
      apexSplit : apexRun ≡ preApexRun ++ₚ postSwapApexRun
      preConcreteAccount :
        cPath (upgradeSpan F sim₁ sim₂ coh) preApexRun ≡ preRun
      postSwapConcreteAccount :
        cPath (upgradeSpan F sim₁ sim₂ coh) postSwapApexRun ≡
        mapUsV2 {CC = CC} drainRun
        ++ₚ mapUsV2 {CC = CC} (mapPath (fusedToCoupledMor F B₂) postRun)
      concreteAccount :
        cPath (upgradeSpan F sim₁ sim₂ coh) apexRun ≡
        preRun ++ₚ (mapUsV2 {CC = CC} drainRun
                    ++ₚ mapUsV2 {CC = CC} (mapPath (fusedToCoupledMor F B₂) postRun))

  reflectiveConcreteRun :
    ∀ {Cid CallReq CallRep CastMsg}
      {F : Front Cid CallReq CallRep CastMsg}
      {B₁ B₂ A : Back CallReq CallRep CastMsg}
      {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
      {CC : Back.BState B₁ → Back.BState B₂ → Set}
      {coh : CodeChangeCoh sim₁ sim₂ CC}
      {f₀ : Front.FState F} {b₁₀ : Back.BState B₁}
      {inv₁₀ : BackSim.Inv sim₁ b₁₀}
      {f₂ : Front.FState F} {qMid : List (Mail Cid CallReq CastMsg)}
      {b₂Mid : Back.BState B₂} {endSt : FusedState F B₂} →
    ReflectiveOutcome sim₁ sim₂ CC coh f₀ b₁₀ inv₁₀ f₂ qMid b₂Mid endSt →
    Path (UpgradeSys F B₁ B₂ CC)
         (ugV1 (mkCoupled f₀ [] b₁₀))
         (ugV2 (mkCoupled (proj₁ endSt) [] (proj₂ endSt)))
  reflectiveConcreteRun {F = F} {sim₁ = sim₁} {sim₂ = sim₂} {coh = coh} out =
    cPath (upgradeSpan F sim₁ sim₂ coh) (ReflectiveOutcome.apexRun out)

  reflectiveAbstractRun :
    ∀ {Cid CallReq CallRep CastMsg}
      {F : Front Cid CallReq CallRep CastMsg}
      {B₁ B₂ A : Back CallReq CallRep CastMsg}
      {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
      {CC : Back.BState B₁ → Back.BState B₂ → Set}
      {coh : CodeChangeCoh sim₁ sim₂ CC}
      {f₀ : Front.FState F} {b₁₀ : Back.BState B₁}
      {inv₁₀ : BackSim.Inv sim₁ b₁₀}
      {f₂ : Front.FState F} {qMid : List (Mail Cid CallReq CastMsg)}
      {b₂Mid : Back.BState B₂} {endSt : FusedState F B₂} →
    ReflectiveOutcome sim₁ sim₂ CC coh f₀ b₁₀ inv₁₀ f₂ qMid b₂Mid endSt →
    Path (CoupledSys F A)
         (mkCoupled f₀ [] (BackSim.abs sim₁ b₁₀))
         (mkCoupled (proj₁ endSt) [] (BackSim.abs sim₂ (proj₂ endSt)))
  reflectiveAbstractRun {F = F} {sim₁ = sim₁} {sim₂ = sim₂} {coh = coh} out =
    aPath (upgradeSpan F sim₁ sim₂ coh) (ReflectiveOutcome.apexRun out)

  reflectivePreSwapAbstractRun :
    ∀ {Cid CallReq CallRep CastMsg}
      {F : Front Cid CallReq CallRep CastMsg}
      {B₁ B₂ A : Back CallReq CallRep CastMsg}
      {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
      {CC : Back.BState B₁ → Back.BState B₂ → Set}
      {coh : CodeChangeCoh sim₁ sim₂ CC}
      {f₀ : Front.FState F} {b₁₀ : Back.BState B₁}
      {inv₁₀ : BackSim.Inv sim₁ b₁₀}
      {f₂ : Front.FState F} {qMid : List (Mail Cid CallReq CastMsg)}
      {b₂Mid : Back.BState B₂} {endSt : FusedState F B₂} →
    ReflectiveOutcome sim₁ sim₂ CC coh f₀ b₁₀ inv₁₀ f₂ qMid b₂Mid endSt →
    Path (CoupledSys F A)
         (mkCoupled f₀ [] (BackSim.abs sim₁ b₁₀))
         (mkCoupled f₂ qMid (BackSim.abs sim₂ b₂Mid))
  reflectivePreSwapAbstractRun {F = F} {sim₁ = sim₁} {sim₂ = sim₂} {coh = coh} out =
    aPath (upgradeSpan F sim₁ sim₂ coh) (ReflectiveOutcome.preApexRun out)

  reflectivePostSwapAbstractRun :
    ∀ {Cid CallReq CallRep CastMsg}
      {F : Front Cid CallReq CallRep CastMsg}
      {B₁ B₂ A : Back CallReq CallRep CastMsg}
      {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
      {CC : Back.BState B₁ → Back.BState B₂ → Set}
      {coh : CodeChangeCoh sim₁ sim₂ CC}
      {f₀ : Front.FState F} {b₁₀ : Back.BState B₁}
      {inv₁₀ : BackSim.Inv sim₁ b₁₀}
      {f₂ : Front.FState F} {qMid : List (Mail Cid CallReq CastMsg)}
      {b₂Mid : Back.BState B₂} {endSt : FusedState F B₂} →
    ReflectiveOutcome sim₁ sim₂ CC coh f₀ b₁₀ inv₁₀ f₂ qMid b₂Mid endSt →
    Path (CoupledSys F A)
         (mkCoupled f₂ qMid (BackSim.abs sim₂ b₂Mid))
         (mkCoupled (proj₁ endSt) [] (BackSim.abs sim₂ (proj₂ endSt)))
  reflectivePostSwapAbstractRun {F = F} {sim₁ = sim₁} {sim₂ = sim₂} {coh = coh} out =
    aPath (upgradeSpan F sim₁ sim₂ coh) (ReflectiveOutcome.postSwapApexRun out)

  reflectiveAbstractRun-split :
    ∀ {Cid CallReq CallRep CastMsg}
      {F : Front Cid CallReq CallRep CastMsg}
      {B₁ B₂ A : Back CallReq CallRep CastMsg}
      {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
      {CC : Back.BState B₁ → Back.BState B₂ → Set}
      {coh : CodeChangeCoh sim₁ sim₂ CC}
      {f₀ : Front.FState F} {b₁₀ : Back.BState B₁}
      {inv₁₀ : BackSim.Inv sim₁ b₁₀}
      {f₂ : Front.FState F} {qMid : List (Mail Cid CallReq CastMsg)}
      {b₂Mid : Back.BState B₂} {endSt : FusedState F B₂}
      (out : ReflectiveOutcome sim₁ sim₂ CC coh f₀ b₁₀ inv₁₀ f₂ qMid b₂Mid endSt) →
    reflectiveAbstractRun out ≡
    reflectivePreSwapAbstractRun out ++ₚ reflectivePostSwapAbstractRun out
  reflectiveAbstractRun-split {F = F} {sim₁ = sim₁} {sim₂ = sim₂} {coh = coh} out =
    let S = upgradeSpan F sim₁ sim₂ coh in
    trans (cong (aPath S) (ReflectiveOutcome.apexSplit out))
          (mapPath-++ (Span.legA S)
                      (ReflectiveOutcome.preApexRun out)
                      (ReflectiveOutcome.postSwapApexRun out))

  reflective-defuse-upgrade-refuse :
    ∀ {Cid CallReq CallRep CastMsg}
      {F : Front Cid CallReq CallRep CastMsg}
      {B₁ B₂ A : Back CallReq CallRep CastMsg}
      {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
      {CC : Back.BState B₁ → Back.BState B₂ → Set}
      (coh : CodeChangeCoh sim₁ sim₂ CC)
      (tb₂ : TotalBack B₂)
      {f₀ f₁ f₂ : Front.FState F}
      {b₁₀ b₁₁ : Back.BState B₁}
      {qMid : List (Mail Cid CallReq CastMsg)}
      {b₂Mid : Back.BState B₂}
      (inv₁₀ : BackSim.Inv sim₁ b₁₀) →
    Path (FusedSys F B₁) (f₀ , b₁₀) (f₁ , b₁₁) →
    Path (UpgradeSys F B₁ B₂ CC)
         (ugV1 (mkCoupled f₁ [] b₁₁))
         (ugV2 (mkCoupled f₂ qMid b₂Mid)) →
    (wqMid : WellQueued F f₂ qMid) →
    ∀ {endSt : FusedState F B₂} →
    Path (FusedSys F B₂) (proj₁ (drainQueue tb₂ wqMid b₂Mid)) endSt →
    ReflectiveOutcome sim₁ sim₂ CC coh f₀ b₁₀ inv₁₀ f₂ qMid b₂Mid endSt
  reflective-defuse-upgrade-refuse
    {F = F} {B₁ = B₁} {B₂ = B₂} {sim₁ = sim₁} {sim₂ = sim₂} {CC = CC}
    coh tb₂ {f₀} {f₂ = f₂} {b₁₀ = b₁₀} {qMid = qMid} {b₂Mid = b₂Mid}
    inv₁₀ pFused₁ pAsync wqMid {endSt = endSt} pFused₂ =
    let preRun   = mapUsV1 (mapPath (fusedToCoupledMor F B₁) pFused₁) ++ₚ pAsync
        fb₃ , pDrain , eqLen = drainQueue tb₂ wqMid b₂Mid
        pDrainU  = mapUsV2 {B₁ = B₁} {CC = CC} pDrain
        sd       = splitDrainLift coh inv₁₀ preRun pDrain
        invMid   = SplitDrainLift.invMid sd
        inv₂₃    = SplitDrainLift.inv₂₃ sd
        pApPre   = SplitDrainLift.pApPre sd
        pApDrain = SplitDrainLift.pApDrain sd
        eqCPre   = SplitDrainLift.eqCPre sd
        eqCDrain = SplitDrainLift.eqCDrain sd
        pPostU   = mapUsV2 {CC = CC} (mapPath (fusedToCoupledMor F B₂) pFused₂)
        invEnd , pAp₂ , eqC₂ =
          upgradeLiftPath coh {u₁ = ugV2 (mkCoupled (proj₁ fb₃) [] (proj₂ fb₃))} inv₂₃ pPostU
        S        = upgradeSpan F sim₁ sim₂ coh
        postAp   = pApDrain ++ₚ pAp₂
        apex     = (pApPre ++ₚ pApDrain) ++ₚ pAp₂
        eqSplit  = ++ₚ-assoc pApPre pApDrain pAp₂
        eqPost   =
          trans (mapPath-++ (Span.legC S) pApDrain pAp₂)
            (trans (cong (_++ₚ cPath S pAp₂) eqCDrain)
                   (cong (pDrainU ++ₚ_) eqC₂))
        eqFull   =
          trans (cong (cPath S) eqSplit)
            (trans (mapPath-++ (Span.legC S) pApPre postAp)
              (trans (cong (_++ₚ cPath S postAp) eqCPre)
                     (cong (preRun ++ₚ_) eqPost)))
    in mkReflectiveOutcome
         invMid fb₃ inv₂₃ invEnd preRun pDrain eqLen pFused₂
         pApPre postAp apex eqSplit eqCPre eqPost eqFull

  -- Authority separation across fused execution, de-fusion, mid-flight
  -- back-program replacement, and re-fusion: `Front` never holds a
  -- capability token not issued by `Back`.
  reflective-no-forgery :
    ∀ {Cid CallReq CallRep CastMsg Tok}
      {F : Front Cid CallReq CallRep CastMsg}
      {B₁ B₂ A : Back CallReq CallRep CastMsg}
      {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
      {CC : Back.BState B₁ → Back.BState B₂ → Set}
      {coh : CodeChangeCoh sim₁ sim₂ CC}
      {Held : Front.FState F → Tok → Set}
      {IssuedA : Back.BState A → Tok → Set}
      {InRep : CallRep → Tok → Set}
      {f₀ : Front.FState F} {b₁₀ : Back.BState B₁}
      {inv₁₀ : BackSim.Inv sim₁ b₁₀}
      {f₂ : Front.FState F} {qMid : List (Mail Cid CallReq CastMsg)}
      {b₂Mid : Back.BState B₂} {endSt : FusedState F B₂} →
    FrontUnforgeable F Tok Held InRep →
    BackAuthority A Tok IssuedA InRep →
    NoForgedTokens {F = F} {B = A} Held IssuedA (mkCoupled f₀ [] (BackSim.abs sim₁ b₁₀)) →
    ReflectiveOutcome sim₁ sim₂ CC coh f₀ b₁₀ inv₁₀ f₂ qMid b₂Mid endSt →
    ∀ (t : Tok) →
    Held (proj₁ endSt) t →
    IssuedA (BackSim.abs sim₂ (proj₂ endSt)) t
  reflective-no-forgery {F = F} {A = A} {Held = Held} {IssuedA = IssuedA} fu ba ok₀ out =
    separated-authority-no-forgery {F = F} {B = A} {Held = Held} {Issued = IssuedA}
      fu ba ok₀ (reflectiveAbstractRun out)

  -- One-shot capability non-resurrection on `ReflectiveOutcome`: if a
  -- capability is already spent at the mid-flight hot-swap state, it
  -- remains spent at `endSt` and cannot be used during bounded mailbox
  -- draining or re-fused `FusedSys F B₂` execution.
  reflective-outcome-cap-stays-spent :
    ∀ {Cid CallReq CallRep CastMsg}
      {F : Front Cid CallReq CallRep CastMsg}
      {B₁ B₂ A : Back CallReq CallRep CastMsg}
      {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
      {CC : Back.BState B₁ → Back.BState B₂ → Set}
      {coh : CodeChangeCoh sim₁ sim₂ CC}
      (cap : OneShotCap (CoupledSys F A))
      {f₀ : Front.FState F} {b₁₀ : Back.BState B₁}
      {inv₁₀ : BackSim.Inv sim₁ b₁₀}
      {f₂ : Front.FState F} {qMid : List (Mail Cid CallReq CastMsg)}
      {b₂Mid : Back.BState B₂} {endSt : FusedState F B₂}
      (out : ReflectiveOutcome sim₁ sim₂ CC coh f₀ b₁₀ inv₁₀ f₂ qMid b₂Mid endSt) →
    OneShotCap.Spent cap (mkCoupled f₂ qMid (BackSim.abs sim₂ b₂Mid)) →
    OneShotCap.Spent cap (mkCoupled (proj₁ endSt) [] (BackSim.abs sim₂ (proj₂ endSt)))
    × ¬ PathUsesCap cap (reflectivePostSwapAbstractRun out)
  reflective-outcome-cap-stays-spent cap out spMid =
    let pAfter = reflectivePostSwapAbstractRun out
    in irreversible-path (OneShotCap.spentMono cap) spMid pAfter
     , no-second-cap-use cap spMid pAfter

  -- General `uMid`-polymorphic one-shot capability non-resurrection
  -- (including capabilities spent at pre-`usCodeChange` `ugV1` checkpoints)
  -- across de-fusion, hot-upgrade, mailbox draining, and re-fused `B₂`.
  reflective-cap-stays-spent :
    ∀ {Cid CallReq CallRep CastMsg}
      {F : Front Cid CallReq CallRep CastMsg}
      {B₁ B₂ A : Back CallReq CallRep CastMsg}
      {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
      {CC : Back.BState B₁ → Back.BState B₂ → Set}
      (coh : CodeChangeCoh sim₁ sim₂ CC)
      (cap : OneShotCap (CoupledSys F A))
      {f₀ : Front.FState F} {b₁₀ : Back.BState B₁}
      (inv₁₀ : BackSim.Inv sim₁ b₁₀)
      {uMid : UpgradeState F B₁ B₂}
      {fb₃ fb₄ : FusedState F B₂}
      (preRun : Path (UpgradeSys F B₁ B₂ CC)
                     (ugV1 (mkCoupled f₀ [] b₁₀)) uMid)
      (drainToRefuse : Path (UpgradeSys F B₁ B₂ CC)
                            uMid (ugV2 (mkCoupled (proj₁ fb₃) [] (proj₂ fb₃))))
      (pFused₂ : Path (FusedSys F B₂) fb₃ fb₄) →
    let S             = upgradeSpan F sim₁ sim₂ coh
        ws            = upgrade-weakSim coh
        o₀            = uaV1 (mkCoupled f₀ [] b₁₀) inv₁₀
        o₁ , _ , eq₁  = weakPath S ws {o₁ = o₀} preRun
        postU         = drainToRefuse ++ₚ mapUsV2 (mapPath (fusedToCoupledMor F B₂) pFused₂)
        postU′        = subst (λ u → Path (UpgradeSys F B₁ B₂ CC) u _) (sym eq₁) postU
        o₂ , pAp₂ , _ = weakPath S ws {o₁ = o₁} postU′
    in OneShotCap.Spent cap (upgradeAbstract sim₁ sim₂ o₁) →
       OneShotCap.Spent cap (upgradeAbstract sim₁ sim₂ o₂)
       × ¬ PathUsesCap cap (aPath S pAp₂)
  reflective-cap-stays-spent {F = F} {B₂ = B₂} coh cap {f₀} {b₁₀} inv₁₀
                             preRun drainToRefuse pFused₂ sp₁ =
    upgrade-cap-stays-spent coh cap
      {o₀ = uaV1 (mkCoupled f₀ [] b₁₀) inv₁₀}
      preRun sp₁
      (drainToRefuse ++ₚ mapUsV2 (mapPath (fusedToCoupledMor F B₂) pFused₂))
