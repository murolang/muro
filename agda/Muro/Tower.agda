------------------------------------------------------------------------
-- Towers of implementations as spans of transition categories.
--
-- Adapted from Rideau's "Towers of Implementations" framework to
-- Muro's `--safe --without-K` transition-path kernel:
--
--   1. A computation layer (`Sys`) is a state space and step relation,
--      generating the free path category (`Path`).
--   2. A morphism (`Mor X Y`) maps states and sends steps in `X` to
--      execution paths in `Y`, preserving identity and path composition
--      functorially (`mapPath-++`).
--   3. An implementation (`Span C A`) of an abstract system `A` by a
--      concrete system `C` is a span `C ← Apex → A` over observable
--      safe points (`Apex`).
--   4. Vertical composition (`S₂ ∘ₛ S₁ : Span C A` from `S₂ : Span C M`
--      and `S₁ : Span M A`) is the fibered product of safe-point states
--      over coherent middle states (`Sync.coh`). Observable I/O traces
--      or values are carried in `State` so state coherence equates them
--      without needing UIP/K on step proofs.
--
-- Composable properties proved here:
--   - `FullLegC`   (safe-point path soundness): `full-comp`
--   - `ForwardSim` (stepwise relational simulation, allowing stutter):
--                  `forwardSim-comp`
--   - `Complete`   (concrete realization of abstract transitions):
--                  `complete-comp`
--   - `Observable` ("climbing up the tower" from concrete execution to
--                  a safe point): `observable-comp`, requiring
--                  `Complete` of the lower layer
--   - `obs-alone-not-composable`: concrete 3-layer counterexample where
--      two `FullLegC` and `Observable` spans fail to compose into an
--      `Observable` span because the lower span is not `Complete`
--   - `climbUp` and `transfer-always`: generic trace lifting and safety
--      invariant transfer across any tower
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Muro.Tower where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary.Negation.Core using (¬_)

------------------------------------------------------------------------
-- Transition systems and their free path categories.
------------------------------------------------------------------------

record Sys : Set₁ where
  constructor mkSys
  field
    State : Set
    Step  : State → State → Set

infixr 5 _∷ₚ_ _++ₚ_

data Path (S : Sys) : Sys.State S → Sys.State S → Set where
  here : ∀ {s} → Path S s s
  _∷ₚ_ : ∀ {a b c} → Sys.Step S a b → Path S b c → Path S a c

oneStep : ∀ {S : Sys} {a b} → Sys.Step S a b → Path S a b
oneStep st = st ∷ₚ here

_++ₚ_ : ∀ {S : Sys} {a b c} → Path S a b → Path S b c → Path S a c
here       ++ₚ q = q
(st ∷ₚ p) ++ₚ q = st ∷ₚ (p ++ₚ q)

++ₚ-idʳ : ∀ {S : Sys} {a b} (p : Path S a b) → (p ++ₚ here) ≡ p
++ₚ-idʳ here       = refl
++ₚ-idʳ (st ∷ₚ p) = cong (st ∷ₚ_) (++ₚ-idʳ p)

++ₚ-assoc : ∀ {S : Sys} {a b c d}
            (p : Path S a b) (q : Path S b c) (r : Path S c d) →
            ((p ++ₚ q) ++ₚ r) ≡ (p ++ₚ (q ++ₚ r))
++ₚ-assoc here       _ _ = refl
++ₚ-assoc (st ∷ₚ p) q r = cong (st ∷ₚ_) (++ₚ-assoc p q r)

------------------------------------------------------------------------
-- Path-category functors (generated freely by step interpretation).
------------------------------------------------------------------------

record Mor (X Y : Sys) : Set where
  constructor mkMor
  field
    onState : Sys.State X → Sys.State Y
    onStep  : ∀ {a b} → Sys.Step X a b → Path Y (onState a) (onState b)

mapPath : ∀ {X Y : Sys} (F : Mor X Y) {a b} →
          Path X a b → Path Y (Mor.onState F a) (Mor.onState F b)
mapPath _ here       = here
mapPath F (st ∷ₚ p) = Mor.onStep F st ++ₚ mapPath F p

mapPath-++ : ∀ {X Y : Sys} (F : Mor X Y) {a b c}
             (p : Path X a b) (q : Path X b c) →
             mapPath F (p ++ₚ q) ≡ (mapPath F p ++ₚ mapPath F q)
mapPath-++ _ here       _ = refl
mapPath-++ F (st ∷ₚ p) q =
  trans (cong (Mor.onStep F st ++ₚ_) (mapPath-++ F p q))
        (sym (++ₚ-assoc (Mor.onStep F st) (mapPath F p) (mapPath F q)))

idMor : ∀ (S : Sys) → Mor S S
idMor _ = mkMor (λ s → s) oneStep

compMor : ∀ {X Y Z : Sys} → Mor Y Z → Mor X Y → Mor X Z
compMor G F = mkMor
  (λ x → Mor.onState G (Mor.onState F x))
  (λ st → mapPath G (Mor.onStep F st))

------------------------------------------------------------------------
-- Implementation spans `C ← Apex → A`.
------------------------------------------------------------------------

record Span (C A : Sys) : Set₁ where
  constructor mkSpan
  field
    Apex : Sys
    legC : Mor Apex C
    legA : Mor Apex A

cState : ∀ {C A} (S : Span C A) → Sys.State (Span.Apex S) → Sys.State C
cState S = Mor.onState (Span.legC S)

aState : ∀ {C A} (S : Span C A) → Sys.State (Span.Apex S) → Sys.State A
aState S = Mor.onState (Span.legA S)

cPath : ∀ {C A} (S : Span C A) {o₁ o₂} →
        Path (Span.Apex S) o₁ o₂ → Path C (cState S o₁) (cState S o₂)
cPath S = mapPath (Span.legC S)

aPath : ∀ {C A} (S : Span C A) {o₁ o₂} →
        Path (Span.Apex S) o₁ o₂ → Path A (aState S o₁) (aState S o₂)
aPath S = mapPath (Span.legA S)

idSpan : ∀ (S : Sys) → Span S S
idSpan S = mkSpan S (idMor S) (idMor S)

------------------------------------------------------------------------
-- Implementation properties.
------------------------------------------------------------------------

-- Soundness on safe points: every concrete path between observable safe
-- points lifts to the apex (and hence maps functorially to `A` via `aPath`).
FullLegC : ∀ {C A} → Span C A → Set
FullLegC {C} S = ∀ {o₁ o₂} → Path C (cState S o₁) (cState S o₂) → Path (Span.Apex S) o₁ o₂

soundPath : ∀ {C A} (S : Span C A) → FullLegC S →
            ∀ {o₁ o₂} → Path C (cState S o₁) (cState S o₂) →
            Path A (aState S o₁) (aState S o₂)
soundPath S full pc = aPath S (full pc)

-- Relational forward simulation (covers non-injective simulations with
-- 0-or-more abstract steps, such as cone-of-influence and temporal spans).
ForwardSim : ∀ {C A} → Span C A → Set
ForwardSim {C} S =
  ∀ {o₁ c₂} → Sys.Step C (cState S o₁) c₂ →
  Σ (Sys.State (Span.Apex S)) (λ o₂ → Path (Span.Apex S) o₁ o₂ × cState S o₂ ≡ c₂)

forwardPathAux : ∀ {C A} (S : Span C A) → ForwardSim S →
                 ∀ {o₁ c₁ c₂} → cState S o₁ ≡ c₁ → Path C c₁ c₂ →
                 Σ (Sys.State (Span.Apex S)) (λ o₂ → Path (Span.Apex S) o₁ o₂ × cState S o₂ ≡ c₂)
forwardPathAux _ _    {o₁} eq here       = o₁ , here , eq
forwardPathAux {C} S fsim {o₁} eq (_∷ₚ_ {b = cm} st rest) =
  let st′ = subst (λ z → Sys.Step C z cm) (sym eq) st
      oₘ , p₁ , eqₘ = fsim st′
      o₂ , p₂ , eq₂ = forwardPathAux S fsim eqₘ rest
  in o₂ , (p₁ ++ₚ p₂) , eq₂

forwardPath : ∀ {C A} (S : Span C A) → ForwardSim S →
              ∀ {o₁ c₂} → Path C (cState S o₁) c₂ →
              Σ (Sys.State (Span.Apex S)) (λ o₂ → Path (Span.Apex S) o₁ o₂ × cState S o₂ ≡ c₂)
forwardPath S fsim = forwardPathAux S fsim refl

-- Completeness: every abstract step from an interpreted safe point can
-- be realized in the apex (and thus in `C` via `cPath`).
Complete : ∀ {C A} → Span C A → Set
Complete {A = A} S =
  ∀ {o₁ a₂} → Sys.Step A (aState S o₁) a₂ →
  Σ (Sys.State (Span.Apex S)) (λ o₂ → Path (Span.Apex S) o₁ o₂ × aState S o₂ ≡ a₂)

liftPathAux : ∀ {C A} (S : Span C A) → Complete S →
              ∀ {o₁ a₁ a₂} → aState S o₁ ≡ a₁ → Path A a₁ a₂ →
              Σ (Sys.State (Span.Apex S)) (λ o₂ → Path (Span.Apex S) o₁ o₂ × aState S o₂ ≡ a₂)
liftPathAux _ _    {o₁} eq here       = o₁ , here , eq
liftPathAux {A = A} S comp {o₁} eq (_∷ₚ_ {b = am} st rest) =
  let st′ = subst (λ z → Sys.Step A z am) (sym eq) st
      oₘ , p₁ , eqₘ = comp st′
      o₂ , p₂ , eq₂ = liftPathAux S comp eqₘ rest
  in o₂ , (p₁ ++ₚ p₂) , eq₂

liftPath : ∀ {C A} (S : Span C A) → Complete S →
           ∀ {o₁ a₂} → Path A (aState S o₁) a₂ →
           Σ (Sys.State (Span.Apex S)) (λ o₂ → Path (Span.Apex S) o₁ o₂ × aState S o₂ ≡ a₂)
liftPath S comp = liftPathAux S comp refl

-- Observability ("climbing up the semantic tower"): every concrete
-- state can reach an observable safe point.
Observable : ∀ {C A} → Span C A → Set
Observable {C} S = ∀ (c : StateC) → Σ (Sys.State (Span.Apex S)) (λ o → Path C c (cState S o))
  where
  StateC = Sys.State C

id-full : ∀ {S} → FullLegC (idSpan S)
id-full p = p

id-forwardSim : ∀ {S} → ForwardSim (idSpan S)
id-forwardSim {b} st = _ , oneStep st , refl

id-complete : ∀ {S} → Complete (idSpan S)
id-complete st = _ , oneStep st , refl

id-observable : ∀ {S} → Observable (idSpan S)
id-observable c = c , here

------------------------------------------------------------------------
-- Vertical composition of spans (`S₂ ∘ₛ S₁ : Span C A`).
-- Fibered on safe-point states (`Sync.coh`); step-level trace fidelity
-- is enforced by carrying observable traces/outcomes inside `State`.
------------------------------------------------------------------------

record Sync {C M A : Sys} (S₂ : Span C M) (S₁ : Span M A) : Set where
  constructor sync
  field
    lo  : Sys.State (Span.Apex S₂)
    hi  : Sys.State (Span.Apex S₁)
    coh : aState S₂ lo ≡ cState S₁ hi

record SyncStep {C M A : Sys} (S₂ : Span C M) (S₁ : Span M A)
                (s s′ : Sync S₂ S₁) : Set where
  constructor syncStep
  field
    pathLo : Path (Span.Apex S₂) (Sync.lo s) (Sync.lo s′)
    pathHi : Path (Span.Apex S₁) (Sync.hi s) (Sync.hi s′)

infixr 6 _∘ₛ_

_∘ₛ_ : ∀ {C M A : Sys} → Span C M → Span M A → Span C A
_∘ₛ_ {C} {M} {A} S₂ S₁ = mkSpan apex legC′ legA′
  where
  apex : Sys
  apex = mkSys (Sync S₂ S₁) (SyncStep S₂ S₁)

  legC′ : Mor apex C
  legC′ = mkMor (λ s → cState S₂ (Sync.lo s))
                (λ st → cPath S₂ (SyncStep.pathLo st))

  legA′ : Mor apex A
  legA′ = mkMor (λ s → aState S₁ (Sync.hi s))
                (λ st → aPath S₁ (SyncStep.pathHi st))

transportPath : ∀ {S : Sys} {a₁ a₂ b₁ b₂} →
                a₁ ≡ b₁ → a₂ ≡ b₂ → Path S a₁ a₂ → Path S b₁ b₂
transportPath refl refl p = p

full-comp : ∀ {C M A} {S₂ : Span C M} {S₁ : Span M A} →
            FullLegC S₂ → FullLegC S₁ → FullLegC (S₂ ∘ₛ S₁)
full-comp {S₂ = S₂} {S₁ = S₁} full₂ full₁ {o₁ = sync lo₁ hi₁ coh₁} {o₂ = sync lo₂ hi₂ coh₂} pc =
  let p₂  = full₂ pc
      pm  = aPath S₂ p₂
      pm′ = transportPath coh₁ coh₂ pm
      p₁  = full₁ pm′
  in oneStep (syncStep p₂ p₁)

forwardSim-comp : ∀ {C M A} {S₂ : Span C M} {S₁ : Span M A} →
                  ForwardSim S₂ → ForwardSim S₁ → ForwardSim (S₂ ∘ₛ S₁)
forwardSim-comp {M = M} {S₂ = S₂} {S₁ = S₁} sim₂ sim₁ {o₁ = sync lo₁ hi₁ coh₁} stC =
  let lo₂ , p₂ , eqC = sim₂ stC
      pm  = subst (λ z → Path M z (aState S₂ lo₂)) coh₁ (aPath S₂ p₂)
      hi₂ , p₁ , eqM = forwardPath S₁ sim₁ pm
  in sync lo₂ hi₂ (sym eqM) , oneStep (syncStep p₂ p₁) , eqC

complete-comp : ∀ {C M A} {S₂ : Span C M} {S₁ : Span M A} →
                Complete S₂ → Complete S₁ → Complete (S₂ ∘ₛ S₁)
complete-comp {M = M} {S₂ = S₂} {S₁ = S₁} comp₂ comp₁ {o₁ = sync lo₁ hi₁ coh₁} stA =
  let hi₂ , p₁ , eqA = comp₁ stA
      pm  = subst (λ z → Path M z (cState S₁ hi₂)) (sym coh₁) (cPath S₁ p₁)
      lo₂ , p₂ , eqM = liftPath S₂ comp₂ pm
  in sync lo₂ hi₂ eqM , oneStep (syncStep p₂ p₁) , eqA

-- Rideau's key composition theorem: observability composes vertically
-- across stacked implementations when the lower implementation is
-- complete (so the middle recovery path `pm` can be realized in `C`).
observable-comp : ∀ {C M A} {S₂ : Span C M} {S₁ : Span M A} →
                  Observable S₂ → Complete S₂ → Observable S₁ →
                  Observable (S₂ ∘ₛ S₁)
observable-comp {S₂ = S₂} {S₁ = S₁} obs₂ comp₂ obs₁ c =
  let lo₁ , pc₁ = obs₂ c
      hi  , pm  = obs₁ (aState S₂ lo₁)
      lo₂ , p₂ , eqM = liftPath S₂ comp₂ pm
      pc₂ = cPath S₂ p₂
  in sync lo₂ hi eqM , (pc₁ ++ₚ pc₂)

------------------------------------------------------------------------
-- Generic trace climbing and safety invariant transfer.
------------------------------------------------------------------------

-- Any reachable concrete state from a safe initial state climbs up to
-- an abstractly reachable state.
climbUp : ∀ {C A} (S : Span C A) →
          FullLegC S → Observable S →
          ∀ {o₀ c} → Path C (cState S o₀) c →
          Σ (Sys.State (Span.Apex S)) (λ o → Path C c (cState S o) × Path A (aState S o₀) (aState S o))
climbUp S full obs p₀ =
  let o , prec = obs _
  in o , prec , soundPath S full (p₀ ++ₚ prec)

Always : ∀ (S : Sys) → Sys.State S → (Sys.State S → Set) → Set
Always S s₀ P = ∀ {s} → Path S s₀ s → P s

transfer-always : ∀ {C A} (S : Span C A) →
                  ForwardSim S →
                  ∀ {o₀} {PC : Sys.State C → Set} {PA : Sys.State A → Set} →
                  (∀ o → PA (aState S o) → PC (cState S o)) →
                  Always A (aState S o₀) PA →
                  Always C (cState S o₀) PC
transfer-always S fsim {o₀} {PC} reflect invA pc =
  let o , pApex , eqC = forwardPath S fsim pc
      pa = invA (aPath S pApex)
  in subst PC eqC (reflect o pa)

------------------------------------------------------------------------
-- Counterexample: `Observable` + `FullLegC` do NOT compose without
-- `Complete` of the lower layer.
--
-- Middle system `M` has two states (`mUnobs` → `mSafe`).
-- Upper span `S₁ : Span M A` observes ONLY `mSafe` (`mUnobs` must take
-- the `M`-step `mUnobs → mSafe` to reach a safe point).
-- Lower span `S₂ : Span C M` has one concrete state `cOnly` with NO
-- steps, mapped to `mUnobs`. Both `S₂` and `S₁` are `FullLegC` and
-- `Observable`, yet `S₂ ∘ₛ S₁` has no synced safe point at all!
------------------------------------------------------------------------

module ObsCounterexample where

  data CState : Set where
    cOnly : CState

  data CStep : CState → CState → Set where

  CSys : Sys
  CSys = mkSys CState CStep

  data MState : Set where
    mUnobs mSafe : MState

  data MStep : MState → MState → Set where
    mAdvance : MStep mUnobs mSafe

  MSys : Sys
  MSys = mkSys MState MStep

  ASys : Sys
  ASys = mkSys ⊤ (λ _ _ → ⊥)

  -- Lower span: `cOnly` is immediately observable in `S₂`, denoting `mUnobs`.
  S₂ : Span CSys MSys
  S₂ = mkSpan CSys (idMor CSys) (mkMor (λ _ → mUnobs) (λ ()))

  S₂-full : FullLegC S₂
  S₂-full p = p

  S₂-obs : Observable S₂
  S₂-obs cOnly = cOnly , here

  -- Upper span: only `mSafe` is in the apex `O₁`. `mUnobs` reaches it
  -- via `mAdvance`, so `S₁` is also `FullLegC` and `Observable`.
  O₁ : Sys
  O₁ = mkSys ⊤ (λ _ _ → ⊥)

  S₁ : Span MSys ASys
  S₁ = mkSpan O₁ (mkMor (λ _ → mSafe) (λ ())) (idMor O₁)

  noMStepFromSafe : ∀ {m} → MStep mSafe m → ⊥
  noMStepFromSafe ()

  S₁-full : FullLegC S₁
  S₁-full here       = here
  S₁-full (st ∷ₚ _)  = ⊥-elim (noMStepFromSafe st)

  S₁-obs : Observable S₁
  S₁-obs mUnobs = tt , oneStep mAdvance
  S₁-obs mSafe  = tt , here

  mUnobs≢mSafe : mUnobs ≡ mSafe → ⊥
  mUnobs≢mSafe ()

  -- Lower layer `S₂` is NOT `Complete`: `mAdvance : MStep mUnobs mSafe`
  -- has no concrete realization in `CSys`.
  S₂-not-complete : ¬ Complete S₂
  S₂-not-complete comp =
    let _ , _ , eq = comp {o₁ = cOnly} mAdvance
    in mUnobs≢mSafe eq

  -- And the composed span `S₂ ∘ₛ S₁` is NOT `Observable`!
  obs-alone-not-composable :
    FullLegC S₂ × Observable S₂ × FullLegC S₁ × Observable S₁ × ¬ Observable (S₂ ∘ₛ S₁)
  obs-alone-not-composable =
    S₂-full , S₂-obs , S₁-full , S₁-obs , λ obsComp →
      let sync _ _ coh , _ = obsComp cOnly
      in mUnobs≢mSafe coh
