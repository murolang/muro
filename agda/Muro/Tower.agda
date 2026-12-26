------------------------------------------------------------------------
-- Implementation spans over transition systems (`Sys` / `Path`).
--
-- Adapted from Rideau's "Towers of Implementations" to a `--safe
-- --without-K` reachability kernel:
--
--   1. A computation layer (`Sys`) is a state space and step relation,
--      generating the free path category (`Path`).
--   2. A morphism (`Mor X Y`) maps states and sends steps in `X` to
--      paths in `Y`, preserving path concatenation (`mapPath-++`).
--   3. An implementation (`Span C A`) of an abstract system `A` by a
--      concrete system `C` is a span `C ← Apex → A` over safe points
--      (`Apex`).
--   4. Vertical composition (`S₂ ∘ₛ S₁ : Span C A` from `S₂ : Span C M`
--      and `S₁ : Span M A`) takes the fibered product of safe-point
--      states over coherent middle states (`Sync.coh`). `SyncStep`
--      imposes no equality between `aPath S₂ pathLo` and
--      `cPath S₁ pathHi`, so `_∘ₛ_` composes reachability rather than
--      path-level simulations; trace or value fidelity relies on
--      carrying observable history or outcomes inside `State`
--      (domain convention, not enforced by `Tower` itself).
--
-- Properties and laws proved here:
--   - `ReflectsReach`  (concrete paths between safe points yield apex
--                       paths, with no section law `cPath ∘ rr ≡ id`):
--                       `reflectsReach-comp`
--   - `ForwardSim`     (one-step relational simulation requiring every
--                       1-step concrete successor of a safe point to be
--                       a safe point; rules out non-safe intermediate
--                       states): `forwardSim-comp`
--   - `WeakSim`        (stutter- and recovery-ranked concrete-state
--                       simulation over `Rel c o` with `rank : Rel c o → ℕ`
--                       bounding both silent stuttering at `o` in
--                       `Apex S` and concrete recovery length
--                       `pathLen (relRec r) ≤ rank r`, admitting
--                       non-safe intermediate states without requiring
--                       `ReflectsReach`, `Observable`, or `Complete`):
--                       `forwardSim⁺⇒weakSim`, `id-weakSim`,
--                       `weakSim-forwardSim-comp`, `weakPath`,
--                       `RankBound`, `rankBound-comp`, `recLenBound`
--   - `Complete`       (abstract steps realize as apex paths):
--                       `complete-comp`
--   - `Observable`     (every concrete state reaches a safe point):
--                       `observable-comp` (requires lower `Complete`),
--                       with counterexample
--                       `ObsCounterexample.obs-alone-not-composable`
--   - `SpanEquiv`      (mutual apex-reachability morphisms + safe-point
--                       state bijection over `C` and `A`, with no
--                       path-equality laws): `comp-idˡ`, `comp-idʳ`,
--                       `comp-assoc`
--   - `climbUp`, `transfer-always`, `transfer-always-weak`, and
--     `transfer-always-weak-rec`
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Muro.Tower where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; z≤n)
open import Data.Nat.Properties using (≤-trans)
open import Data.Product.Base using (Σ; _×_; _,_)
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

infixr 5 _∷ₚ_ _∷⁺_ _++ₚ_

data Path (S : Sys) : Sys.State S → Sys.State S → Set where
  here : ∀ {s} → Path S s s
  _∷ₚ_ : ∀ {a b c} → Sys.Step S a b → Path S b c → Path S a c

-- Non-empty path (at least one `Step S`).
data Path⁺ (S : Sys) (a c : Sys.State S) : Set where
  _∷⁺_ : ∀ {b} → Sys.Step S a b → Path S b c → Path⁺ S a c

path⁺⇒path : ∀ {S : Sys} {a b} → Path⁺ S a b → Path S a b
path⁺⇒path (st ∷⁺ p) = st ∷ₚ p

oneStep : ∀ {S : Sys} {a b} → Sys.Step S a b → Path S a b
oneStep st = st ∷ₚ here

oneStep⁺ : ∀ {S : Sys} {a b} → Sys.Step S a b → Path⁺ S a b
oneStep⁺ st = st ∷⁺ here

pathLen : ∀ {S : Sys} {a b} → Path S a b → ℕ
pathLen here       = zero
pathLen (_ ∷ₚ p)   = suc (pathLen p)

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

-- Reachability reflection on safe points: if a concrete path exists
-- between two safe points, an apex path exists between them (and hence
-- an abstract path exists via `aPath`). There is no section law
-- `cPath S (rr pc) ≡ pc`, so this is reachability-level soundness, not
-- path-level fullness.
ReflectsReach : ∀ {C A} → Span C A → Set
ReflectsReach {C} S =
  ∀ {o₁ o₂} → Path C (cState S o₁) (cState S o₂) → Path (Span.Apex S) o₁ o₂

soundPath : ∀ {C A} (S : Span C A) → ReflectsReach S →
            ∀ {o₁ o₂} → Path C (cState S o₁) (cState S o₂) →
            Path A (aState S o₁) (aState S o₂)
soundPath S rr pc = aPath S (rr pc)

-- One-step relational forward simulation (allowing abstract stutter).
-- Requires every 1-step concrete successor of a safe point to itself be
-- a safe point (`cState S o₂ ≡ c₂`), so systems with non-safe
-- intermediate states (such as two-phase latches) cannot satisfy it.
ForwardSim : ∀ {C A} → Span C A → Set
ForwardSim {C} S =
  ∀ {o₁ c₂} → Sys.Step C (cState S o₁) c₂ →
  Σ (Sys.State (Span.Apex S)) (λ o₂ → Path (Span.Apex S) o₁ o₂ × cState S o₂ ≡ c₂)

-- Progressive safe-point simulation: every concrete step from a safe
-- point lands on a safe point and takes at least one `Apex S` step
-- (`Path⁺`; abstract `A`-stuttering is still permitted via `legA`).
ForwardSim⁺ : ∀ {C A} → Span C A → Set
ForwardSim⁺ {C} S =
  ∀ {o₁ c₂} → Sys.Step C (cState S o₁) c₂ →
  Σ (Sys.State (Span.Apex S)) (λ o₂ → Path⁺ (Span.Apex S) o₁ o₂ × cState S o₂ ≡ c₂)

forwardSim⁺⇒forwardSim : ∀ {C A} {S : Span C A} → ForwardSim⁺ S → ForwardSim S
forwardSim⁺⇒forwardSim fsim⁺ st =
  let o₂ , p⁺ , eq = fsim⁺ st
  in o₂ , path⁺⇒path p⁺ , eq

-- Step outcome of a stutter-ranked concrete-state simulation: either
-- non-empty progress in `Span.Apex S` (`wsProg`) or a silent stutter
-- at `o₁` that strictly decreases `rank` in `(ℕ, <)` (`wsStut`).
data WeakStep {C A} (S : Span C A)
              (Rel : Sys.State C → Sys.State (Span.Apex S) → Set)
              (rank : ∀ {c o} → Rel c o → ℕ)
              {c₁ : Sys.State C} (o₁ : Sys.State (Span.Apex S))
              (r₁ : Rel c₁ o₁) (c₂ : Sys.State C) : Set where
  wsProg : ∀ {o₂} → Path⁺ (Span.Apex S) o₁ o₂ → Rel c₂ o₂ →
           WeakStep S Rel rank o₁ r₁ c₂
  wsStut : (r₂ : Rel c₂ o₁) → rank r₂ < rank r₁ →
           WeakStep S Rel rank o₁ r₁ c₂

-- Stutter- and recovery-ranked concrete-state simulation: relates
-- reachable concrete states (including non-safe intermediate states
-- such as two-phase latches) to apex safe points, bounding both
-- silent stuttering at a fixed apex state (`wsStut`) and concrete
-- recovery length to `cState S o` (`recBound : pathLen (relRec r) ≤ rank r`).
-- Note that `wsProg` measures progress in `Span.Apex S` rather than `A`:
-- abstract `A`-level progress depends on `legA` (and on composed spans
-- `S₂ ∘ₛ S₁`, `SyncStep` admits empty `(here , here)` apex steps,
-- though `weakSim-forwardSim-comp` never emits them on `wsStut`).
record WeakSim {C A} (S : Span C A) : Set₁ where
  constructor mkWeakSim
  field
    Rel      : Sys.State C → Sys.State (Span.Apex S) → Set
    rank     : ∀ {c o} → Rel c o → ℕ
    relSafe  : ∀ o → Rel (cState S o) o
    rankSafe : ∀ o → rank (relSafe o) ≡ zero
    relRec   : ∀ {c o} → Rel c o → Path C c (cState S o)
    recBound : ∀ {c o} (r : Rel c o) → pathLen (relRec r) ≤ rank r
    relStep  : ∀ {c₁ c₂ o₁} (r₁ : Rel c₁ o₁) → Sys.Step C c₁ c₂ →
               WeakStep S Rel rank o₁ r₁ c₂

record RankBound {C A} {S : Span C A} (ws : WeakSim S) (k : ℕ) : Set where
  constructor mkRankBound
  field
    boundRank : ∀ {c o} (r : WeakSim.Rel ws c o) → WeakSim.rank ws {c} {o} r ≤ k

recLenBound : ∀ {C A} {S : Span C A} {ws : WeakSim S} {k} →
              RankBound ws k →
              ∀ {c o} (r : WeakSim.Rel ws c o) →
              pathLen (WeakSim.relRec ws {c} {o} r) ≤ k
recLenBound {ws = ws} rb {c} {o} r =
  ≤-trans (WeakSim.recBound ws {c} {o} r) (RankBound.boundRank rb {c} {o} r)

forwardSim⁺⇒weakSim : ∀ {C A} {S : Span C A} → ForwardSim⁺ S → WeakSim S
forwardSim⁺⇒weakSim {S = S} fsim⁺ = mkWeakSim
  (λ c o → cState S o ≡ c)
  (λ _ → zero)
  (λ _ → refl)
  (λ _ → refl)
  (λ { refl → here })
  (λ { refl → z≤n })
  (λ { refl st →
         let _ , p⁺ , eq = fsim⁺ st
         in wsProg p⁺ eq })

weakPathAux : ∀ {C A} (S : Span C A) (ws : WeakSim S) →
              ∀ {o₁ c₁ c₂} → WeakSim.Rel ws c₁ o₁ → Path C c₁ c₂ →
              Σ (Sys.State (Span.Apex S))
                (λ o₂ → Path (Span.Apex S) o₁ o₂ × WeakSim.Rel ws c₂ o₂)
weakPathAux _ _  {o₁} r here       = o₁ , here , r
weakPathAux S ws {o₁} r (st ∷ₚ ps) with WeakSim.relStep ws r st
... | wsProg p₁⁺ rₘ =
  let o₂ , p₂ , r₂ = weakPathAux S ws rₘ ps
  in o₂ , (path⁺⇒path p₁⁺ ++ₚ p₂) , r₂
... | wsStut rₘ _ = weakPathAux S ws rₘ ps

weakPath : ∀ {C A} (S : Span C A) (ws : WeakSim S) →
           ∀ {o₁ c₂} → Path C (cState S o₁) c₂ →
           Σ (Sys.State (Span.Apex S))
             (λ o₂ → Path (Span.Apex S) o₁ o₂ × WeakSim.Rel ws c₂ o₂)
weakPath S ws {o₁} = weakPathAux S ws (WeakSim.relSafe ws o₁)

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

-- Observability: every concrete state can reach a safe point.
Observable : ∀ {C A} → Span C A → Set
Observable {C} S = ∀ (c : StateC) → Σ (Sys.State (Span.Apex S)) (λ o → Path C c (cState S o))
  where
  StateC = Sys.State C

id-reflectsReach : ∀ {S} → ReflectsReach (idSpan S)
id-reflectsReach p = p

id-forwardSim : ∀ {S} → ForwardSim (idSpan S)
id-forwardSim st = _ , oneStep st , refl

id-weakSim : ∀ {S} → WeakSim (idSpan S)
id-weakSim = forwardSim⁺⇒weakSim (λ st → _ , oneStep⁺ st , refl)

id-complete : ∀ {S} → Complete (idSpan S)
id-complete st = _ , oneStep st , refl

id-observable : ∀ {S} → Observable (idSpan S)
id-observable c = c , here

------------------------------------------------------------------------
-- Vertical composition of spans (`S₂ ∘ₛ S₁ : Span C A`).
--
-- Fibered on safe-point states (`Sync.coh`). `SyncStep` does not equate
-- `aPath S₂ pathLo` with `cPath S₁ pathHi`, so `_∘ₛ_` composes
-- reachability over coherent safe-point states.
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

reflectsReach-comp : ∀ {C M A} {S₂ : Span C M} {S₁ : Span M A} →
                     ReflectsReach S₂ → ReflectsReach S₁ → ReflectsReach (S₂ ∘ₛ S₁)
reflectsReach-comp {S₂ = S₂} {S₁ = S₁} rr₂ rr₁ {o₁ = sync lo₁ hi₁ coh₁} {o₂ = sync lo₂ hi₂ coh₂} pc =
  let p₂  = rr₂ pc
      pm  = aPath S₂ p₂
      pm′ = transportPath coh₁ coh₂ pm
      p₁  = rr₁ pm′
  in oneStep (syncStep p₂ p₁)

forwardSim-comp : ∀ {C M A} {S₂ : Span C M} {S₁ : Span M A} →
                  ForwardSim S₂ → ForwardSim S₁ → ForwardSim (S₂ ∘ₛ S₁)
forwardSim-comp {M = M} {S₂ = S₂} {S₁ = S₁} sim₂ sim₁ {o₁ = sync lo₁ hi₁ coh₁} stC =
  let lo₂ , p₂ , eqC = sim₂ stC
      pm  = subst (λ z → Path M z (aState S₂ lo₂)) coh₁ (aPath S₂ p₂)
      hi₂ , p₁ , eqM = forwardPath S₁ sim₁ pm
  in sync lo₂ hi₂ (sym eqM) , oneStep (syncStep p₂ p₁) , eqC

-- Composes a lower `WeakSim` (which may have non-safe intermediate
-- states) with an upper `ForwardSim` (which may be many-to-one and lack
-- `ReflectsReach` or `Observable`), without requiring `Complete S₂`,
-- preserving `rank` and any `RankBound`.
weakSim-forwardSim-comp : ∀ {C M A} {S₂ : Span C M} {S₁ : Span M A} →
                          WeakSim S₂ → ForwardSim S₁ → WeakSim (S₂ ∘ₛ S₁)
weakSim-forwardSim-comp {C} {M} {S₂ = S₂} {S₁ = S₁} ws₂ sim₁ = mkWeakSim
  Rel′
  (λ {c} {s} r → WeakSim.rank ws₂ {c} {Sync.lo s} r)
  (λ s → WeakSim.relSafe ws₂ (Sync.lo s))
  (λ s → WeakSim.rankSafe ws₂ (Sync.lo s))
  (λ {c} {s} r → WeakSim.relRec ws₂ {c} {Sync.lo s} r)
  (λ {c} {s} r → WeakSim.recBound ws₂ {c} {Sync.lo s} r)
  step
  where
  Rel′ : Sys.State C → Sync S₂ S₁ → Set
  Rel′ c s = WeakSim.Rel ws₂ c (Sync.lo s)

  step : ∀ {c₁ c₂} {s₁ : Sync S₂ S₁}
         (r₁ : Rel′ c₁ s₁) →
         Sys.Step C c₁ c₂ →
         WeakStep (S₂ ∘ₛ S₁) Rel′ (λ {c} {s} r → WeakSim.rank ws₂ {c} {Sync.lo s} r) s₁ r₁ c₂
  step {c₁} {c₂} {s₁ = sync lo₁ hi₁ coh₁} r₁ stC with WeakSim.relStep ws₂ {c₁} {c₂} {lo₁} r₁ stC
  ... | wsProg {o₂ = lo₂} p₂⁺ r₂ =
    let p₂ = path⁺⇒path p₂⁺
        pm = subst (λ z → Path M z (aState S₂ lo₂)) coh₁ (aPath S₂ p₂)
        hi₂ , p₁ , eqM = forwardPath S₁ sim₁ pm
    in wsProg {o₂ = sync lo₂ hi₂ (sym eqM)} (oneStep⁺ (syncStep p₂ p₁)) r₂
  ... | wsStut r₂ lt = wsStut r₂ lt

rankBound-comp : ∀ {C M A} {S₂ : Span C M} {S₁ : Span M A}
                 {ws₂ : WeakSim S₂} (sim₁ : ForwardSim S₁) {k} →
                 RankBound ws₂ k →
                 RankBound (weakSim-forwardSim-comp ws₂ sim₁) k
rankBound-comp {S₂ = S₂} {S₁ = S₁} _ rb =
  mkRankBound (λ {c} {s} r → RankBound.boundRank rb {c} {Sync.lo {S₂ = S₂} {S₁ = S₁} s} r)

complete-comp : ∀ {C M A} {S₂ : Span C M} {S₁ : Span M A} →
                Complete S₂ → Complete S₁ → Complete (S₂ ∘ₛ S₁)
complete-comp {M = M} {S₂ = S₂} {S₁ = S₁} comp₂ comp₁ {o₁ = sync lo₁ hi₁ coh₁} stA =
  let hi₂ , p₁ , eqA = comp₁ stA
      pm  = subst (λ z → Path M z (cState S₁ hi₂)) (sym coh₁) (cPath S₁ p₁)
      lo₂ , p₂ , eqM = liftPath S₂ comp₂ pm
  in sync lo₂ hi₂ eqM , oneStep (syncStep p₂ p₁) , eqA

-- Observability composes vertically across stacked spans when the lower
-- span is `Complete` (so the upper recovery path `pm` lifts to `C`).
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
-- Identity and associativity laws for `_∘ₛ_` (mutual apex-reachability
-- morphisms `to`/`from` + safe-point state bijection commuting with
-- `cState` and `aState`; imposes no path-equality laws).
------------------------------------------------------------------------

record SpanEquiv {C A : Sys} (S₁ S₂ : Span C A) : Set where
  constructor mkSpanEquiv
  field
    to      : Mor (Span.Apex S₁) (Span.Apex S₂)
    from    : Mor (Span.Apex S₂) (Span.Apex S₁)
    to-c    : ∀ o → cState S₂ (Mor.onState to o) ≡ cState S₁ o
    to-a    : ∀ o → aState S₂ (Mor.onState to o) ≡ aState S₁ o
    from-c  : ∀ o → cState S₁ (Mor.onState from o) ≡ cState S₂ o
    from-a  : ∀ o → aState S₁ (Mor.onState from o) ≡ aState S₂ o
    from-to : ∀ o → Mor.onState from (Mor.onState to o) ≡ o
    to-from : ∀ o → Mor.onState to (Mor.onState from o) ≡ o

private
  collapseLo : ∀ {C M A} {S₂ : Span C M} {S₁ : Span M A} {s s′ : Sync S₂ S₁} →
               Path (Span.Apex (S₂ ∘ₛ S₁)) s s′ →
               Path (Span.Apex S₂) (Sync.lo s) (Sync.lo s′)
  collapseLo here                    = here
  collapseLo (syncStep pLo _ ∷ₚ rest) = pLo ++ₚ collapseLo rest

  collapseHi : ∀ {C M A} {S₂ : Span C M} {S₁ : Span M A} {s s′ : Sync S₂ S₁} →
               Path (Span.Apex (S₂ ∘ₛ S₁)) s s′ →
               Path (Span.Apex S₁) (Sync.hi s) (Sync.hi s′)
  collapseHi here                    = here
  collapseHi (syncStep _ pHi ∷ₚ rest) = pHi ++ₚ collapseHi rest

comp-idˡ : ∀ {C A} (S : Span C A) → SpanEquiv (idSpan C ∘ₛ S) S
comp-idˡ S = mkSpanEquiv
  (mkMor Sync.hi SyncStep.pathHi)
  (mkMor (λ o → sync (cState S o) o refl) (λ st → oneStep (syncStep (cPath S (oneStep st)) (oneStep st))))
  (λ { (sync _ _ refl) → refl })
  (λ _ → refl)
  (λ _ → refl)
  (λ _ → refl)
  (λ { (sync _ _ refl) → refl })
  (λ _ → refl)

comp-idʳ : ∀ {C A} (S : Span C A) → SpanEquiv (S ∘ₛ idSpan A) S
comp-idʳ S = mkSpanEquiv
  (mkMor Sync.lo SyncStep.pathLo)
  (mkMor (λ o → sync o (aState S o) refl) (λ st → oneStep (syncStep (oneStep st) (aPath S (oneStep st)))))
  (λ _ → refl)
  (λ { (sync _ _ refl) → refl })
  (λ _ → refl)
  (λ _ → refl)
  (λ { (sync _ _ refl) → refl })
  (λ _ → refl)

comp-assoc : ∀ {C M₁ M₂ A} (S₃ : Span C M₁) (S₂ : Span M₁ M₂) (S₁ : Span M₂ A) →
             SpanEquiv ((S₃ ∘ₛ S₂) ∘ₛ S₁) (S₃ ∘ₛ (S₂ ∘ₛ S₁))
comp-assoc S₃ S₂ S₁ = mkSpanEquiv
  (mkMor (λ { (sync (sync lo₃ hi₂ coh₃₂) hi₁ coh₂₁) → sync lo₃ (sync hi₂ hi₁ coh₂₁) coh₃₂ })
         (λ { (syncStep pLo pHi) →
                oneStep (syncStep (collapseLo pLo) (oneStep (syncStep (collapseHi pLo) pHi))) }))
  (mkMor (λ { (sync lo₃ (sync hi₂ hi₁ coh₂₁) coh₃₂) → sync (sync lo₃ hi₂ coh₃₂) hi₁ coh₂₁ })
         (λ { (syncStep pLo pHi) →
                oneStep (syncStep (oneStep (syncStep pLo (collapseLo pHi))) (collapseHi pHi)) }))
  (λ { (sync (sync _ _ _) _ _) → refl })
  (λ { (sync (sync _ _ _) _ _) → refl })
  (λ { (sync _ (sync _ _ _) _) → refl })
  (λ { (sync _ (sync _ _ _) _) → refl })
  (λ { (sync (sync _ _ _) _ _) → refl })
  (λ { (sync _ (sync _ _ _) _) → refl })

------------------------------------------------------------------------
-- Generic trace climbing and safety invariant transfer.
------------------------------------------------------------------------

-- Any concrete state reachable from a safe initial state climbs up via
-- `obs c` to an abstractly reachable safe point. Carries `(o , prec) ≡ obs c`
-- explicitly so callers need not unfold `climbUp`'s definition.
climbUp : ∀ {C A} (S : Span C A) →
          ReflectsReach S → (obs : Observable S) →
          ∀ {o₀ c} → Path C (cState S o₀) c →
          Σ (Sys.State (Span.Apex S))
            (λ o → Σ (Path C c (cState S o))
              (λ prec → (o , prec) ≡ obs c × Path A (aState S o₀) (aState S o)))
climbUp S rr obs {c = c} p₀ =
  let o , prec = obs c
  in o , prec , refl , soundPath S rr (p₀ ++ₚ prec)

Always : ∀ (S : Sys) → Sys.State S → (Sys.State S → Set) → Set
Always S s₀ P = ∀ {s} → Path S s₀ s → P s

-- Invariant transfer for spans with `ForwardSim` (all reachable states
-- are safe points).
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

-- Invariant transfer via `WeakSim`: establishes `PC c` at *every*
-- reachable concrete state `c` (including non-safe intermediate states
-- such as latches, where `ForwardSim` does not hold) via a `Rel`-mediated
-- bridge `Rel c o → PA (aState S o) → PC c`, without requiring
-- `ReflectsReach`, `Observable`, or `Complete`.
transfer-always-weak : ∀ {C A} (S : Span C A) (ws : WeakSim S) →
                       ∀ {o₀} {PC : Sys.State C → Set} {PA : Sys.State A → Set} →
                       (∀ {c o} → WeakSim.Rel ws c o → PA (aState S o) → PC c) →
                       Always A (aState S o₀) PA →
                       Always C (cState S o₀) PC
transfer-always-weak S ws reflect invA pc =
  let o , pApex , r = weakPath S ws pc
  in reflect r (invA (aPath S pApex))

-- Recovered-safe-point corollary of `transfer-always-weak` for
-- safe-point-only predicates.
transfer-always-weak-rec : ∀ {C A} (S : Span C A) (ws : WeakSim S) →
                           ∀ {o₀} {PC : Sys.State C → Set} {PA : Sys.State A → Set} →
                           (∀ o → PA (aState S o) → PC (cState S o)) →
                           Always A (aState S o₀) PA →
                           ∀ {c} → Path C (cState S o₀) c →
                           Σ (Sys.State (Span.Apex S))
                             (λ o → Path C c (cState S o) × PC (cState S o))
transfer-always-weak-rec {C} S ws {PC = PC} reflect invA =
  transfer-always-weak S ws
    {PC = λ c → Σ (Sys.State (Span.Apex S)) (λ o → Path C c (cState S o) × PC (cState S o))}
    (λ {c} {o} r pa → o , WeakSim.relRec ws {c} {o} r , reflect o pa)
    invA

------------------------------------------------------------------------
-- Counterexample: `Observable` + `ReflectsReach` do not compose without
-- `Complete` of the lower layer.
--
-- Middle system `M` has two states (`mUnobs` → `mSafe`).
-- Upper span `S₁ : Span M A` observes only `mSafe` (`mUnobs` must take
-- `mAdvance` to reach a safe point).
-- Lower span `S₂ : Span C M` has one concrete state `cOnly` with no
-- steps, mapped to `mUnobs`. Both `S₂` and `S₁` satisfy `ReflectsReach`
-- and `Observable`, yet `S₂ ∘ₛ S₁` has no synced safe point.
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

  S₂-rr : ReflectsReach S₂
  S₂-rr p = p

  S₂-obs : Observable S₂
  S₂-obs cOnly = cOnly , here

  -- Upper span: only `mSafe` is in the apex `O₁`. `mUnobs` reaches it
  -- via `mAdvance`, so `S₁` also satisfies `ReflectsReach` and `Observable`.
  O₁ : Sys
  O₁ = mkSys ⊤ (λ _ _ → ⊥)

  S₁ : Span MSys ASys
  S₁ = mkSpan O₁ (mkMor (λ _ → mSafe) (λ ())) (idMor O₁)

  noMStepFromSafe : ∀ {m} → MStep mSafe m → ⊥
  noMStepFromSafe ()

  S₁-rr : ReflectsReach S₁
  S₁-rr here       = here
  S₁-rr (st ∷ₚ _)  = ⊥-elim (noMStepFromSafe st)

  S₁-obs : Observable S₁
  S₁-obs mUnobs = tt , oneStep mAdvance
  S₁-obs mSafe  = tt , here

  mUnobs≢mSafe : mUnobs ≡ mSafe → ⊥
  mUnobs≢mSafe ()

  -- Lower layer `S₂` is not `Complete`: `mAdvance : MStep mUnobs mSafe`
  -- has no concrete realization in `CSys`.
  S₂-not-complete : ¬ Complete S₂
  S₂-not-complete comp =
    let _ , _ , eq = comp {o₁ = cOnly} mAdvance
    in mUnobs≢mSafe eq

  -- The composed span `S₂ ∘ₛ S₁` is not `Observable`.
  obs-alone-not-composable :
    ReflectsReach S₂ × Observable S₂ × ReflectsReach S₁ × Observable S₁ × ¬ Observable (S₂ ∘ₛ S₁)
  obs-alone-not-composable =
    S₂-rr , S₂-obs , S₁-rr , S₁-obs , λ obsComp →
      let sync _ _ coh , _ = obsComp cOnly
      in mUnobs≢mSafe coh
