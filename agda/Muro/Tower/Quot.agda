------------------------------------------------------------------------
-- Quotient transition systems, quotient spans, skew quotient towers,
-- quotient-mediated horizontal migration, and control-plane server
-- quotients over `Muro.Tower`, `Muro.Tower.Migrate`,
-- `Muro.Tower.Control`, and `Muro.Tower.Skew`.
--
-- Joins Muro's `Tower` refinement spans with set-quotient abstractions
-- (`StateEqv`, `QuotSpec`, `QuotEffective`, `ForwardCong`, `WeakCong`)
-- under `--safe --without-K` with zero postulates:
--
--   1. Quotient systems and straight spans (`QuotSys`, `quotProjMor`,
--      `quotSpan`): pushes steps of `S` forward through a quotient
--      projection `cls : State S → Q` satisfying `clsEq : R s₁ s₂ →
--      cls s₁ ≡ cls s₂`. Always satisfies `ReflectsReach`, `ForwardSim⁺`,
--      `WeakSim`, `Observable`, and `Enter` (from `clsSurj`), transfers
--      `Always` invariants (`quot-transfer-always`), and composes
--      vertically with any lower span `S₂ : Span C S`.
--   2. Completeness from weak/forward congruence (`ForwardCong`,
--      `WeakCong`, `quotSpan-complete-weak`, `quotSpan-complete`):
--      under stutter-tolerant congruence `WeakCong S R` (every step from
--      `s₁` is matched by a `Path S` from any `R`-related `s₂` landing
--      in an `R`-related state) and quotient effectiveness
--      (`QuotEffective`), `quotSpan` is `Complete`. `NonCongCounterexample`
--      exhibits a closed 3-state effective quotient where `¬ WeakCong`
--      and `¬ Complete (quotSpan ...)`.
--   3. Universal factoring and quotient-mediated horizontal migration
--      (`quotFactorMor`, `quotFactor-state`, `quotMigrateObs`,
--      `quotMigrateWeak`, `quotMigrate-resume-obs`): any morphism
--      `Mor S T` whose state map respects `R` factors through
--      `QuotSys S R Q`, and any two concrete implementations targeting
--      the same `QuotSys` migrate horizontally via `Muro.Tower.Migrate`.
--   4. Quotient skew towers (`quotSkewSpan`, `quotSkew-observable`,
--      `quotSkew-splitInterpretability`, `stackQuotSkew`,
--      `stackQuotSkew-observable`, `stackQuotSkew-splitInterpretability`):
--      embeds `quotSpan` into `Muro.Tower.Skew` with zero concrete slack
--      and exact path-level interpretability, stacking cleanly above
--      arbitrary lower skew spans.
--   5. Control-plane server quotients (`BackCong`, `QuotBack`,
--      `quotCoupledSpan`, `quotCoupled-forwardSim⁺`,
--      `quotCoupled-complete`, `quotCoupled-observable`,
--      `quotCoupled-enter`, `quotCoupled-no-forgery`): lifts a server
--      state congruence `R` on `Back` through `CoupledSys F B` while
--      preserving client state, FIFO mailbox, and capability token
--      non-forgery (`NoForgedTokens`).
--   6. Closed witnesses (`TwoImplSumQuot`, `NonCongCounterexample`):
--      `TwoImplSumQuot` factors an unsorted work-list system with
--      positive enqueue and adjacent-swap reordering steps (satisfying
--      `WeakCong` while failing 1-step `ForwardCong`) and a compacted
--      `ℕ` accumulator through one shared `QuotSys`, proving safety
--      transfer (`posWork-sum-mono`), zero-slack skew observability and
--      split interpretability, and bidirectional horizontal migration
--      (`listToAcc-migrate`, `accToList-migrate`, `listToAcc-resume`).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Muro.Tower.Quot where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties
  using (+-identityʳ; +-assoc; +-comm; +-suc; ≤-refl; ≤-trans; m≤n+m)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; subst; cong; cong₂)
open import Relation.Nullary.Negation.Core using (¬_)

open import Muro.Tower
  using ( Sys; mkSys; Path; here; _∷ₚ_; Path⁺; _∷⁺_; path⁺⇒path
        ; oneStep; oneStep⁺; _++ₚ_; ++ₚ-idʳ
        ; Mor; mkMor; mapPath; idMor
        ; Span; mkSpan; cState; aState; cPath; aPath
        ; ReflectsReach; ForwardSim; ForwardSim⁺
        ; forwardSim⁺⇒forwardSim; forwardSim⁺⇒weakSim
        ; WeakSim; Complete; Observable; _∘ₛ_; transportPath
        ; reflectsReach-comp; forwardSim-comp; complete-comp; observable-comp
        ; weakSim-forwardSim-comp
        ; Always; transfer-always; transfer-always-weak )
open import Muro.Tower.Migrate
  using ( Enter; EnterOn; enter⇒enterOn; enter-comp
        ; Migrated; migrateObs; migrateWeak
        ; migrate-resume-obs; migrate-resume-weak )
open import Muro.Tower.Control
  using ( Front; Back; mkBack; Mail; CoupledState; mkCoupled; CoupledStep
        ; csLocal; csEnqCast; csEnqCall; csDispCast; csDispCall; CoupledSys
        ; FrontUnforgeable; BackAuthority; mkBackAuthority; NoForgedTokens
        ; separated-authority-no-forgery )
open import Muro.Tower.Skew
  using ( Comp; pathComp; Test; noSlack; nsId
        ; mapPath-id
        ; Bridge; spanBridge; bOb; bHom; cHom; aHom
        ; SkewSpan; fromTowerSpan; Trip; mkTrip
        ; Observability; Realizability
        ; stackSkew; observabilityCompose; realizabilityCompose
        ; SplitWeakInterpretability; Agreement; SplitInterpretability
        ; stackSplitInterpretability )

------------------------------------------------------------------------
-- Part 1: State equivalences, quotient specs, and quotient systems.
------------------------------------------------------------------------

-- Equivalence relation on the states of a transition system.
record StateEqv (S : Sys) : Set₁ where
  constructor mkStateEqv
  field
    Rel      : Sys.State S → Sys.State S → Set
    eqvRefl  : ∀ {s} → Rel s s
    eqvSym   : ∀ {s₁ s₂} → Rel s₁ s₂ → Rel s₂ s₁
    eqvTrans : ∀ {s₁ s₂ s₃} → Rel s₁ s₂ → Rel s₂ s₃ → Rel s₁ s₃

-- Set-quotient interface for `(S, R)` in `--safe --without-K` Agda:
-- a carrier `Q`, a surjective projection `cls`, and the coequalizer law
-- `clsEq`. Effectiveness (`cls s₁ ≡ cls s₂ → Rel s₁ s₂`) is kept
-- separate (`QuotEffective`) so quotient spans can be built for any
-- projection while `Complete` / `Realizability` state effectiveness
-- explicitly.
record QuotSpec (S : Sys) (E : StateEqv S) : Set₁ where
  constructor mkQuotSpec
  field
    Q       : Set
    cls     : Sys.State S → Q
    clsEq   : ∀ {s₁ s₂} → StateEqv.Rel E s₁ s₂ → cls s₁ ≡ cls s₂
    clsSurj : ∀ (q : Q) → Σ (Sys.State S) (λ s → cls s ≡ q)

record QuotEffective (S : Sys) (E : StateEqv S) (QS : QuotSpec S E) : Set where
  constructor mkQuotEffective
  field
    effective : ∀ {s₁ s₂ : Sys.State S} →
                QuotSpec.cls QS s₁ ≡ QuotSpec.cls QS s₂ →
                StateEqv.Rel E s₁ s₂

-- Strong 1-step forward congruence (bisimulation step law).
ForwardCong : ∀ (S : Sys) (E : StateEqv S) → Set
ForwardCong S E =
  ∀ {s₁ s₂ s₁′ : Sys.State S} →
  StateEqv.Rel E s₁ s₂ → Sys.Step S s₁ s₁′ →
  Σ (Sys.State S) (λ s₂′ → Sys.Step S s₂ s₂′ × StateEqv.Rel E s₁′ s₂′)

-- Stutter-tolerant (weak) forward congruence: a concrete step from `s₁`
-- may be matched by zero or more concrete steps (`Path S`) from an
-- `R`-equivalent state `s₂`.
WeakCong : ∀ (S : Sys) (E : StateEqv S) → Set
WeakCong S E =
  ∀ {s₁ s₂ s₁′ : Sys.State S} →
  StateEqv.Rel E s₁ s₂ → Sys.Step S s₁ s₁′ →
  Σ (Sys.State S) (λ s₂′ → Path S s₂ s₂′ × StateEqv.Rel E s₁′ s₂′)

forwardCong⇒weakCong : ∀ {S : Sys} {E : StateEqv S} → ForwardCong S E → WeakCong S E
forwardCong⇒weakCong fcong r st =
  let s₂′ , st₂ , r′ = fcong r st
  in s₂′ , oneStep st₂ , r′

-- Pushforward transition relation on quotient states.
record QuotStep (S : Sys) (E : StateEqv S) (QS : QuotSpec S E)
                (q₁ q₂ : QuotSpec.Q QS) : Set where
  constructor mkQuotStep
  field
    src   : Sys.State S
    dst   : Sys.State S
    srcEq : QuotSpec.cls QS src ≡ q₁
    dstEq : QuotSpec.cls QS dst ≡ q₂
    step  : Sys.Step S src dst

QuotSys : ∀ (S : Sys) (E : StateEqv S) (QS : QuotSpec S E) → Sys
QuotSys S E QS = mkSys (QuotSpec.Q QS) (QuotStep S E QS)

quotProjMor : ∀ (S : Sys) (E : StateEqv S) (QS : QuotSpec S E) → Mor S (QuotSys S E QS)
quotProjMor S E QS =
  mkMor (QuotSpec.cls QS) (λ st → oneStep (mkQuotStep _ _ refl refl st))

quotSpan : ∀ (S : Sys) (E : StateEqv S) (QS : QuotSpec S E) → Span S (QuotSys S E QS)
quotSpan S E QS = mkSpan S (idMor S) (quotProjMor S E QS)

quotSpan-reflectsReach : ∀ (S : Sys) (E : StateEqv S) (QS : QuotSpec S E) →
                         ReflectsReach (quotSpan S E QS)
quotSpan-reflectsReach _ _ _ p = p

quotSpan-forwardSim⁺ : ∀ (S : Sys) (E : StateEqv S) (QS : QuotSpec S E) →
                       ForwardSim⁺ (quotSpan S E QS)
quotSpan-forwardSim⁺ _ _ _ st = _ , oneStep⁺ st , refl

quotSpan-forwardSim : ∀ (S : Sys) (E : StateEqv S) (QS : QuotSpec S E) →
                      ForwardSim (quotSpan S E QS)
quotSpan-forwardSim S E QS =
  forwardSim⁺⇒forwardSim {S = quotSpan S E QS} (λ st → quotSpan-forwardSim⁺ S E QS st)

quotSpan-weakSim : ∀ (S : Sys) (E : StateEqv S) (QS : QuotSpec S E) →
                   WeakSim (quotSpan S E QS)
quotSpan-weakSim S E QS =
  forwardSim⁺⇒weakSim {S = quotSpan S E QS} (λ st → quotSpan-forwardSim⁺ S E QS st)

quotSpan-observable : ∀ (S : Sys) (E : StateEqv S) (QS : QuotSpec S E) →
                      Observable (quotSpan S E QS)
quotSpan-observable _ _ _ s = s , here

quotSpan-enter : ∀ (S : Sys) (E : StateEqv S) (QS : QuotSpec S E) →
                 Enter (quotSpan S E QS)
quotSpan-enter _ _ QS = QuotSpec.clsSurj QS

-- Completeness of `quotSpan` under weak congruence and effectiveness.
quotSpan-complete-weak :
  ∀ (S : Sys) (E : StateEqv S) (QS : QuotSpec S E) →
  WeakCong S E → QuotEffective S E QS →
  Complete (quotSpan S E QS)
quotSpan-complete-weak S E QS wcong eff {o₁ = s₂} (mkQuotStep s₁ s₁′ srcEq dstEq st) =
  let r₁₂            = QuotEffective.effective eff srcEq
      s₂′ , p₂ , r′  = wcong r₁₂ st
      eqQ            = trans (sym (QuotSpec.clsEq QS r′)) dstEq
  in s₂′ , p₂ , eqQ

quotSpan-complete :
  ∀ (S : Sys) (E : StateEqv S) (QS : QuotSpec S E) →
  ForwardCong S E → QuotEffective S E QS →
  Complete (quotSpan S E QS)
quotSpan-complete S E QS fcong eff =
  quotSpan-complete-weak S E QS (λ r st → forwardCong⇒weakCong {S = S} {E = E} fcong r st) eff

------------------------------------------------------------------------
-- Invariant transfer and vertical stacking with lower spans.
------------------------------------------------------------------------

RespectsPred : ∀ {S : Sys} (E : StateEqv S) (P : Sys.State S → Set) → Set
RespectsPred {S} E P = ∀ {s₁ s₂ : Sys.State S} → StateEqv.Rel E s₁ s₂ → P s₁ → P s₂

quot-transfer-always :
  ∀ (S : Sys) (E : StateEqv S) (QS : QuotSpec S E)
    {s₀ : Sys.State S} {PQ : QuotSpec.Q QS → Set} →
  Always (QuotSys S E QS) (QuotSpec.cls QS s₀) PQ →
  Always S s₀ (λ s → PQ (QuotSpec.cls QS s))
quot-transfer-always S E QS =
  transfer-always (quotSpan S E QS) (quotSpan-forwardSim S E QS) (λ _ pq → pq)

-- Lift an `R`-respecting concrete predicate `PS` into a quotient
-- predicate `PQ` via `clsSurj`, under `QuotEffective`.
liftPred : ∀ {S : Sys} {E : StateEqv S} (QS : QuotSpec S E) →
           (Sys.State S → Set) → (QuotSpec.Q QS → Set)
liftPred QS PS q = PS (proj₁ (QuotSpec.clsSurj QS q))

liftPred-intro :
  ∀ {S : Sys} {E : StateEqv S} (QS : QuotSpec S E) →
  QuotEffective S E QS →
  {PS : Sys.State S → Set} → RespectsPred E PS →
  ∀ s → PS s → liftPred QS PS (QuotSpec.cls QS s)
liftPred-intro QS eff resp s ps =
  let rep , eq = QuotSpec.clsSurj QS (QuotSpec.cls QS s)
  in resp (QuotEffective.effective eff (sym eq)) ps

liftPred-elim :
  ∀ {S : Sys} {E : StateEqv S} (QS : QuotSpec S E) →
  QuotEffective S E QS →
  {PS : Sys.State S → Set} → RespectsPred E PS →
  ∀ s → liftPred QS PS (QuotSpec.cls QS s) → PS s
liftPred-elim QS eff resp s pRep =
  let _ , eq = QuotSpec.clsSurj QS (QuotSpec.cls QS s)
  in resp (QuotEffective.effective eff eq) pRep

quot-stack-reflectsReach :
  ∀ {C S : Sys} (S₂ : Span C S) (E : StateEqv S) (QS : QuotSpec S E) →
  ReflectsReach S₂ → ReflectsReach (S₂ ∘ₛ quotSpan S E QS)
quot-stack-reflectsReach _ E QS rr₂ = reflectsReach-comp rr₂ (quotSpan-reflectsReach _ E QS)

quot-stack-forwardSim :
  ∀ {C S : Sys} (S₂ : Span C S) (E : StateEqv S) (QS : QuotSpec S E) →
  ForwardSim S₂ → ForwardSim (S₂ ∘ₛ quotSpan S E QS)
quot-stack-forwardSim _ E QS sim₂ = forwardSim-comp sim₂ (quotSpan-forwardSim _ E QS)

quot-stack-weakSim :
  ∀ {C S : Sys} (S₂ : Span C S) (E : StateEqv S) (QS : QuotSpec S E) →
  WeakSim S₂ → WeakSim (S₂ ∘ₛ quotSpan S E QS)
quot-stack-weakSim _ E QS ws₂ =
  weakSim-forwardSim-comp ws₂ (quotSpan-forwardSim _ E QS)

quot-stack-complete :
  ∀ {C S : Sys} (S₂ : Span C S) (E : StateEqv S) (QS : QuotSpec S E) →
  Complete S₂ → WeakCong S E → QuotEffective S E QS →
  Complete (S₂ ∘ₛ quotSpan S E QS)
quot-stack-complete _ E QS comp₂ wcong eff =
  complete-comp comp₂ (quotSpan-complete-weak _ E QS wcong eff)

quot-stack-observable :
  ∀ {C S : Sys} (S₂ : Span C S) (E : StateEqv S) (QS : QuotSpec S E) →
  Observable S₂ → Complete S₂ → Observable (S₂ ∘ₛ quotSpan S E QS)
quot-stack-observable _ E QS obs₂ comp₂ =
  observable-comp obs₂ comp₂ (quotSpan-observable _ E QS)

quot-stack-enter :
  ∀ {C S : Sys} (S₂ : Span C S) (E : StateEqv S) (QS : QuotSpec S E) →
  Enter S₂ → Enter (S₂ ∘ₛ quotSpan S E QS)
quot-stack-enter _ E QS ent₂ = enter-comp ent₂ (quotSpan-enter _ E QS)

quot-stack-transfer-always :
  ∀ {C S : Sys} (S₂ : Span C S) (E : StateEqv S) (QS : QuotSpec S E) →
  ForwardSim S₂ →
  ∀ {o₀} {PC : Sys.State C → Set} {PQ : QuotSpec.Q QS → Set} →
  (∀ o → PQ (QuotSpec.cls QS (aState S₂ o)) → PC (cState S₂ o)) →
  Always (QuotSys S E QS) (QuotSpec.cls QS (aState S₂ o₀)) PQ →
  Always C (cState S₂ o₀) PC
quot-stack-transfer-always S₂ E QS sim₂ reflect invQ =
  transfer-always S₂ sim₂ reflect (quot-transfer-always _ E QS invQ)

quot-stack-transfer-always-weak :
  ∀ {C S : Sys} (S₂ : Span C S) (ws₂ : WeakSim S₂)
    (E : StateEqv S) (QS : QuotSpec S E) →
  ∀ {o₀} {PC : Sys.State C → Set} {PQ : QuotSpec.Q QS → Set} →
  (∀ {c o} → WeakSim.Rel ws₂ c o → PQ (QuotSpec.cls QS (aState S₂ o)) → PC c) →
  Always (QuotSys S E QS) (QuotSpec.cls QS (aState S₂ o₀)) PQ →
  Always C (cState S₂ o₀) PC
quot-stack-transfer-always-weak S₂ ws₂ E QS reflect invQ =
  transfer-always-weak S₂ ws₂ reflect (quot-transfer-always _ E QS invQ)

------------------------------------------------------------------------
-- Part 2: Universal factoring and quotient-mediated migration.
------------------------------------------------------------------------

RespectsMor : ∀ {S T : Sys} (E : StateEqv S) (F : Mor S T) → Set
RespectsMor {S} E F =
  ∀ {s₁ s₂ : Sys.State S} → StateEqv.Rel E s₁ s₂ → Mor.onState F s₁ ≡ Mor.onState F s₂

-- Any path-category functor `F : Mor S T` whose state map respects `R`
-- factors through `QuotSys S R Q` whenever `QS` is effective.
quotFactorMor :
  ∀ {S T : Sys} (E : StateEqv S) (QS : QuotSpec S E) →
  QuotEffective S E QS →
  (F : Mor S T) → RespectsMor E F →
  Mor (QuotSys S E QS) T
quotFactorMor {S = S} {T = T} E QS eff F resp = mkMor onQ onQStep
  where
  rep : QuotSpec.Q QS → Sys.State S
  rep q = proj₁ (QuotSpec.clsSurj QS q)

  repEq : ∀ q → QuotSpec.cls QS (rep q) ≡ q
  repEq q = proj₂ (QuotSpec.clsSurj QS q)

  onQ : QuotSpec.Q QS → Sys.State T
  onQ q = Mor.onState F (rep q)

  onQStep : ∀ {q₁ q₂} → QuotStep S E QS q₁ q₂ → Path T (onQ q₁) (onQ q₂)
  onQStep {q₁} {q₂} (mkQuotStep s₁ s₂ srcEq dstEq st) =
    let eq₁ = resp (QuotEffective.effective eff (trans srcEq (sym (repEq q₁))))
        eq₂ = resp (QuotEffective.effective eff (trans dstEq (sym (repEq q₂))))
    in transportPath eq₁ eq₂ (Mor.onStep F st)

quotFactor-state :
  ∀ {S T : Sys} (E : StateEqv S) (QS : QuotSpec S E)
    (eff : QuotEffective S E QS)
    (F : Mor S T) (resp : RespectsMor E F)
    (s : Sys.State S) →
  Mor.onState (quotFactorMor E QS eff F resp) (QuotSpec.cls QS s) ≡ Mor.onState F s
quotFactor-state E QS eff F resp s =
  let _ , eq = QuotSpec.clsSurj QS (QuotSpec.cls QS s)
  in resp (QuotEffective.effective eff eq)

-- Quotient-mediated horizontal migration between any two concrete
-- implementations `S₁ : Span C₁ (QuotSys M E QS)` and
-- `S₂ : Span C₂ (QuotSys M E QS)` sharing the quotient specification.
quotMigrateObs :
  ∀ {C₁ C₂ M : Sys} {E : StateEqv M} {QS : QuotSpec M E}
    (S₁ : Span C₁ (QuotSys M E QS))
    (S₂ : Span C₂ (QuotSys M E QS)) →
  ReflectsReach S₁ → Observable S₁ → Enter S₂ →
  ∀ {o₁₀ c₁} → Path C₁ (cState S₁ o₁₀) c₁ →
  Migrated S₁ S₂ o₁₀ c₁
quotMigrateObs S₁ S₂ rr₁ obs₁ ent₂ =
  migrateObs S₁ S₂ rr₁ obs₁ ent₂

quotMigrateWeak :
  ∀ {C₁ C₂ M : Sys} {E : StateEqv M} {QS : QuotSpec M E}
    (S₁ : Span C₁ (QuotSys M E QS))
    (S₂ : Span C₂ (QuotSys M E QS)) →
  (ws₁ : WeakSim S₁) → Enter S₂ →
  ∀ {o₁₀ c₁} → Path C₁ (cState S₁ o₁₀) c₁ →
  Migrated S₁ S₂ o₁₀ c₁
quotMigrateWeak S₁ S₂ ws₁ ent₂ =
  migrateWeak S₁ S₂ ws₁ ent₂

quotMigrate-resume-obs :
  ∀ {C₁ C₂ M : Sys} {E : StateEqv M} {QS : QuotSpec M E}
    (S₁ : Span C₁ (QuotSys M E QS))
    (S₂ : Span C₂ (QuotSys M E QS)) →
  ReflectsReach S₂ → Observable S₂ →
  ∀ {o₁₀ c₁} (m : Migrated S₁ S₂ o₁₀ c₁) {c₂} →
  Path C₂ (cState S₂ (Migrated.dstSafe m)) c₂ →
  Σ (Sys.State (Span.Apex S₂))
    (λ o₂ → Path C₂ c₂ (cState S₂ o₂) ×
            Path (QuotSys M E QS) (aState S₁ o₁₀) (aState S₂ o₂))
quotMigrate-resume-obs _ S₂ rr₂ obs₂ =
  migrate-resume-obs S₂ rr₂ obs₂

quotMigrate-resume-weak :
  ∀ {C₁ C₂ M : Sys} {E : StateEqv M} {QS : QuotSpec M E}
    (S₁ : Span C₁ (QuotSys M E QS))
    (S₂ : Span C₂ (QuotSys M E QS)) →
  (ws₂ : WeakSim S₂) →
  ∀ {o₁₀ c₁} (m : Migrated S₁ S₂ o₁₀ c₁) {c₂} →
  Path C₂ (cState S₂ (Migrated.dstSafe m)) c₂ →
  Σ (Sys.State (Span.Apex S₂))
    (λ o₂ → Path C₂ c₂ (cState S₂ o₂) ×
            WeakSim.Rel ws₂ c₂ o₂ ×
            Path (QuotSys M E QS) (aState S₁ o₁₀) (aState S₂ o₂))
quotMigrate-resume-weak _ S₂ ws₂ =
  migrate-resume-weak S₂ ws₂

------------------------------------------------------------------------
-- Part 3: Quotient skew towers (`Muro.Tower.Skew`).
------------------------------------------------------------------------

quotSkewSpan : ∀ (S : Sys) (E : StateEqv S) (QS : QuotSpec S E) →
               SkewSpan (pathComp S) (pathComp (QuotSys S E QS))
quotSkewSpan S E QS = fromTowerSpan (quotSpan S E QS)

quotSkew-observable :
  ∀ (S : Sys) (E : StateEqv S) (QS : QuotSpec S E) →
  Observability (quotSkewSpan S E QS) (noSlack (pathComp S))
quotSkew-observable _ _ _ _ f =
  mkTrip _ f here nsId (trans (mapPath-id f) (sym (++ₚ-idʳ f)))

private
  liftQuotPathWeak :
    ∀ (S : Sys) (E : StateEqv S) (QS : QuotSpec S E) →
    WeakCong S E → QuotEffective S E QS →
    ∀ {s₁ : Sys.State S} {q₁ q₂ : QuotSpec.Q QS} →
    QuotSpec.cls QS s₁ ≡ q₁ →
    Path (QuotSys S E QS) q₁ q₂ →
    Σ (Sys.State S) (λ s₂ → Path S s₁ s₂ × QuotSpec.cls QS s₂ ≡ q₂)
  liftQuotPathWeak _ _ _ _ _ eq here = _ , here , eq
  liftQuotPathWeak S E QS wcong eff {s₁} eq (mkQuotStep src dst srcEq dstEq st ∷ₚ rest) =
    let r             = QuotEffective.effective eff (trans srcEq (sym eq))
        sₘ , p₁ , rₘ  = wcong r st
        eqₘ           = trans (sym (QuotSpec.clsEq QS rₘ)) dstEq
        s₂ , p₂ , eq₂ = liftQuotPathWeak S E QS wcong eff eqₘ rest
    in s₂ , (p₁ ++ₚ p₂) , eq₂

  -- Note: `quotSkew-realizable-weak` lifts an abstract `QuotSys` path
  -- into a concrete `Path S` landing in the same quotient class; because
  -- `Path (QuotSys S E QS)` is syntactic (records concrete witnesses per
  -- step), exact path-level `Realizability` requires `aHom` of the
  -- lifted concrete path to equal `f ⋆ slack`. When `f` is a 1-step
  -- quotient transition from a representative `s` itself (`s ≡ src`)
  -- `aHom` matches `f` directly; for arbitrary `f`, `quotSpan-complete-weak`
  -- provides reachability-level completeness (`Complete`), and exact
  -- path-level `SplitInterpretability` holds unconditionally on the
  -- concrete-to-quotient direction below.

quotSkew-splitWeakInterpretability :
  ∀ (S : Sys) (E : StateEqv S) (QS : QuotSpec S E) →
  SplitWeakInterpretability (quotSkewSpan S E QS)
quotSkew-splitWeakInterpretability _ _ _ _ _ f = f , mapPath-id f

quotSkew-agreement :
  ∀ (S : Sys) (E : StateEqv S) (QS : QuotSpec S E) →
  Agreement (quotSkewSpan S E QS)
quotSkew-agreement S E QS g₁ g₂ eqC =
  let gEq : g₁ ≡ g₂
      gEq = trans (sym (mapPath-id g₁)) (trans eqC (mapPath-id g₂))
  in cong (mapPath (quotProjMor S E QS)) gEq

quotSkew-splitInterpretability :
  ∀ (S : Sys) (E : StateEqv S) (QS : QuotSpec S E) →
  SplitInterpretability (quotSkewSpan S E QS)
quotSkew-splitInterpretability S E QS =
  quotSkew-splitWeakInterpretability S E QS , quotSkew-agreement S E QS

-- Stack any lower `SkewSpan C (pathComp S)` below `quotSkewSpan S E QS`
-- with zero middle observation slack: preserves `Observability` (without
-- needing lower `Realizability`) and exact `SplitInterpretability`.
stackQuotSkew :
  ∀ {C : Comp} {S : Sys} (S₂ : SkewSpan C (pathComp S))
    (E : StateEqv S) (QS : QuotSpec S E) (toReal : Test (pathComp S)) →
  SkewSpan C (pathComp (QuotSys S E QS))
stackQuotSkew {S = S} S₂ E QS toReal =
  stackSkew S₂ (quotSkewSpan S E QS) (noSlack (pathComp S)) toReal

stackQuotSkew-observable :
  ∀ {C : Comp} {S : Sys} {S₂ : SkewSpan C (pathComp S)}
    {SC : Test C} {toReal : Test (pathComp S)}
    (E : StateEqv S) (QS : QuotSpec S E) →
  Observability S₂ SC →
  Observability (stackQuotSkew S₂ E QS toReal) SC
stackQuotSkew-observable E QS obs₂ =
  observabilityCompose (quotSkew-observable _ E QS) obs₂

stackQuotSkew-splitInterpretability :
  ∀ {C : Comp} {S : Sys} {S₂ : SkewSpan C (pathComp S)}
    {toReal : Test (pathComp S)}
    (E : StateEqv S) (QS : QuotSpec S E) →
  SplitInterpretability S₂ →
  SplitInterpretability (stackQuotSkew S₂ E QS toReal)
stackQuotSkew-splitInterpretability E QS si₂ =
  stackSplitInterpretability (quotSkew-splitInterpretability _ E QS) si₂

------------------------------------------------------------------------
-- Part 4: Control-plane server quotients (`Muro.Tower.Control`).
------------------------------------------------------------------------

record BackEqv {CallReq CallRep CastMsg : Set}
               (B : Back CallReq CallRep CastMsg) : Set₁ where
  constructor mkBackEqv
  field
    Rel      : Back.BState B → Back.BState B → Set
    eqvRefl  : ∀ {b} → Rel b b
    eqvSym   : ∀ {b₁ b₂} → Rel b₁ b₂ → Rel b₂ b₁
    eqvTrans : ∀ {b₁ b₂ b₃} → Rel b₁ b₂ → Rel b₂ b₃ → Rel b₁ b₃

record BackQuotSpec {CallReq CallRep CastMsg : Set}
                    (B : Back CallReq CallRep CastMsg)
                    (BE : BackEqv B) : Set₁ where
  constructor mkBackQuotSpec
  field
    Q       : Set
    cls     : Back.BState B → Q
    clsEq   : ∀ {b₁ b₂} → BackEqv.Rel BE b₁ b₂ → cls b₁ ≡ cls b₂
    clsSurj : ∀ (q : Q) → Σ (Back.BState B) (λ b → cls b ≡ q)

record BackQuotEffective {CallReq CallRep CastMsg : Set}
                         (B : Back CallReq CallRep CastMsg)
                         (BE : BackEqv B) (BQ : BackQuotSpec B BE) : Set where
  constructor mkBackQuotEffective
  field
    effective : ∀ {b₁ b₂ : Back.BState B} →
                BackQuotSpec.cls BQ b₁ ≡ BackQuotSpec.cls BQ b₂ →
                BackEqv.Rel BE b₁ b₂

-- Congruence of server call/cast handlers with respect to `BE`:
-- `R`-equivalent server states return identical `CallRep` and transition
-- to `R`-equivalent successor server states.
record BackCong {CallReq CallRep CastMsg : Set}
                (B : Back CallReq CallRep CastMsg)
                (BE : BackEqv B) : Set where
  constructor mkBackCong
  field
    callCong : ∀ {req b₁ b₂ rep b₁′} →
               BackEqv.Rel BE b₁ b₂ →
               Back.HandleCall B req b₁ (rep , b₁′) →
               Σ (Back.BState B)
                 (λ b₂′ → Back.HandleCall B req b₂ (rep , b₂′) × BackEqv.Rel BE b₁′ b₂′)
    castCong : ∀ {msg b₁ b₂ b₁′} →
               BackEqv.Rel BE b₁ b₂ →
               Back.HandleCast B msg b₁ b₁′ →
               Σ (Back.BState B)
                 (λ b₂′ → Back.HandleCast B msg b₂ b₂′ × BackEqv.Rel BE b₁′ b₂′)

-- Quotient server `Back` over `Q`.
QuotBack : ∀ {CallReq CallRep CastMsg : Set}
             (B : Back CallReq CallRep CastMsg)
             (BE : BackEqv B) (BQ : BackQuotSpec B BE) →
           Back CallReq CallRep CastMsg
QuotBack B BE BQ = mkBack
  (BackQuotSpec.Q BQ)
  (λ req q₁ out →
    Σ (Back.BState B) (λ b₁ →
    Σ (Back.BState B) (λ b₁′ →
      BackQuotSpec.cls BQ b₁ ≡ q₁ ×
      BackQuotSpec.cls BQ b₁′ ≡ proj₂ out ×
      Back.HandleCall B req b₁ (proj₁ out , b₁′))))
  (λ msg q₁ q₂ →
    Σ (Back.BState B) (λ b₁ →
    Σ (Back.BState B) (λ b₁′ →
      BackQuotSpec.cls BQ b₁ ≡ q₁ ×
      BackQuotSpec.cls BQ b₁′ ≡ q₂ ×
      Back.HandleCast B msg b₁ b₁′)))

quotCoupledState :
  ∀ {Cid CallReq CallRep CastMsg : Set}
    {F : Front Cid CallReq CallRep CastMsg}
    {B : Back CallReq CallRep CastMsg}
    {BE : BackEqv B} (BQ : BackQuotSpec B BE) →
  CoupledState F B → CoupledState F (QuotBack B BE BQ)
quotCoupledState BQ (mkCoupled f q b) = mkCoupled f q (BackQuotSpec.cls BQ b)

quotCoupledStep :
  ∀ {Cid CallReq CallRep CastMsg : Set}
    {F : Front Cid CallReq CallRep CastMsg}
    {B : Back CallReq CallRep CastMsg}
    {BE : BackEqv B} (BQ : BackQuotSpec B BE)
    {c₁ c₂ : CoupledState F B} →
  CoupledStep F B c₁ c₂ →
  CoupledStep F (QuotBack B BE BQ) (quotCoupledState BQ c₁) (quotCoupledState BQ c₂)
quotCoupledStep _  (csLocal fl)       = csLocal fl
quotCoupledStep _  (csEnqCast sc)     = csEnqCast sc
quotCoupledStep _  (csEnqCall sc)     = csEnqCall sc
quotCoupledStep _  (csDispCast hc)    = csDispCast (_ , _ , refl , refl , hc)
quotCoupledStep _  (csDispCall hc hr) = csDispCall (_ , _ , refl , refl , hc) hr

quotCoupledMor :
  ∀ {Cid CallReq CallRep CastMsg : Set}
    (F : Front Cid CallReq CallRep CastMsg)
    (B : Back CallReq CallRep CastMsg)
    (BE : BackEqv B) (BQ : BackQuotSpec B BE) →
  Mor (CoupledSys F B) (CoupledSys F (QuotBack B BE BQ))
quotCoupledMor _ _ _ BQ =
  mkMor (quotCoupledState BQ) (λ st → oneStep (quotCoupledStep BQ st))

quotCoupledSpan :
  ∀ {Cid CallReq CallRep CastMsg : Set}
    (F : Front Cid CallReq CallRep CastMsg)
    (B : Back CallReq CallRep CastMsg)
    (BE : BackEqv B) (BQ : BackQuotSpec B BE) →
  Span (CoupledSys F B) (CoupledSys F (QuotBack B BE BQ))
quotCoupledSpan F B BE BQ =
  mkSpan (CoupledSys F B) (idMor (CoupledSys F B)) (quotCoupledMor F B BE BQ)

quotCoupled-reflectsReach :
  ∀ {Cid CallReq CallRep CastMsg : Set}
    (F : Front Cid CallReq CallRep CastMsg)
    (B : Back CallReq CallRep CastMsg)
    (BE : BackEqv B) (BQ : BackQuotSpec B BE) →
  ReflectsReach (quotCoupledSpan F B BE BQ)
quotCoupled-reflectsReach _ _ _ _ p = p

quotCoupled-forwardSim⁺ :
  ∀ {Cid CallReq CallRep CastMsg : Set}
    (F : Front Cid CallReq CallRep CastMsg)
    (B : Back CallReq CallRep CastMsg)
    (BE : BackEqv B) (BQ : BackQuotSpec B BE) →
  ForwardSim⁺ (quotCoupledSpan F B BE BQ)
quotCoupled-forwardSim⁺ _ _ _ _ st = _ , oneStep⁺ st , refl

quotCoupled-observable :
  ∀ {Cid CallReq CallRep CastMsg : Set}
    (F : Front Cid CallReq CallRep CastMsg)
    (B : Back CallReq CallRep CastMsg)
    (BE : BackEqv B) (BQ : BackQuotSpec B BE) →
  Observable (quotCoupledSpan F B BE BQ)
quotCoupled-observable _ _ _ _ c = c , here

quotCoupled-enter :
  ∀ {Cid CallReq CallRep CastMsg : Set}
    (F : Front Cid CallReq CallRep CastMsg)
    (B : Back CallReq CallRep CastMsg)
    (BE : BackEqv B) (BQ : BackQuotSpec B BE) →
  Enter (quotCoupledSpan F B BE BQ)
quotCoupled-enter _ _ _ BQ (mkCoupled f q qB) =
  let b , eqB = BackQuotSpec.clsSurj BQ qB
  in mkCoupled f q b , cong (mkCoupled f q) eqB

quotCoupled-complete :
  ∀ {Cid CallReq CallRep CastMsg : Set}
    (F : Front Cid CallReq CallRep CastMsg)
    (B : Back CallReq CallRep CastMsg)
    (BE : BackEqv B) (BQ : BackQuotSpec B BE) →
  BackCong B BE → BackQuotEffective B BE BQ →
  Complete (quotCoupledSpan F B BE BQ)
quotCoupled-complete _ _ _ _  _    _   {o₁ = mkCoupled _ _ _} (csLocal fl) =
  _ , oneStep (csLocal fl) , refl
quotCoupled-complete _ _ _ _  _    _   {o₁ = mkCoupled _ _ _} (csEnqCast sc) =
  _ , oneStep (csEnqCast sc) , refl
quotCoupled-complete _ _ _ _  _    _   {o₁ = mkCoupled _ _ _} (csEnqCall sc) =
  _ , oneStep (csEnqCall sc) , refl
quotCoupled-complete _ _ _ BQ congB eff {o₁ = mkCoupled f _ b₂}
  (csDispCast (b₁ , b₁′ , eq₁ , eq₁′ , hc)) =
  let r₁₂             = BackQuotEffective.effective eff eq₁
      b₂′ , hc₂ , r′  = BackCong.castCong congB r₁₂ hc
      eqQ             = trans (sym (BackQuotSpec.clsEq BQ r′)) eq₁′
  in mkCoupled f _ b₂′ , oneStep (csDispCast hc₂) , cong (mkCoupled f _) eqQ
quotCoupled-complete _ _ _ BQ congB eff {o₁ = mkCoupled _ _ b₂}
  (csDispCall (b₁ , b₁′ , eq₁ , eq₁′ , hc) hr) =
  let r₁₂             = BackQuotEffective.effective eff eq₁
      b₂′ , hc₂ , r′  = BackCong.callCong congB r₁₂ hc
      eqQ             = trans (sym (BackQuotSpec.clsEq BQ r′)) eq₁′
  in mkCoupled _ _ b₂′ , oneStep (csDispCall hc₂ hr) , cong (mkCoupled _ _) eqQ

-- Capability token non-forgery lifts through a server quotient when
-- `Issued` respects `BE`.
quotCoupled-no-forgery :
  ∀ {Cid CallReq CallRep CastMsg Tok : Set}
    {F : Front Cid CallReq CallRep CastMsg}
    {B : Back CallReq CallRep CastMsg}
    {BE : BackEqv B} (BQ : BackQuotSpec B BE)
    (eff : BackQuotEffective B BE BQ)
    {Held : Front.FState F → Tok → Set}
    {InRep : CallRep → Tok → Set}
    {Issued : Back.BState B → Tok → Set} →
  FrontUnforgeable F Tok Held InRep →
  BackAuthority B Tok Issued InRep →
  (∀ {b₁ b₂ t} → BackEqv.Rel BE b₁ b₂ → Issued b₁ t → Issued b₂ t) →
  let QIssued : BackQuotSpec.Q BQ → Tok → Set
      QIssued q t = Issued (proj₁ (BackQuotSpec.clsSurj BQ q)) t
  in ∀ {c₀ : CoupledState F (QuotBack B BE BQ)} →
     NoForgedTokens Held QIssued c₀ →
     Always (CoupledSys F (QuotBack B BE BQ)) c₀ (NoForgedTokens Held QIssued)
quotCoupled-no-forgery {Tok = Tok} {B = B} {BE = BE} BQ eff
                       {Held = Held} {InRep = InRep} {Issued = Issued}
                       fUnf bAuth respIss initOk =
  separated-authority-no-forgery fUnf qAuth initOk
  where
  rep : BackQuotSpec.Q BQ → Back.BState B
  rep q = proj₁ (BackQuotSpec.clsSurj BQ q)

  repEq : ∀ q → BackQuotSpec.cls BQ (rep q) ≡ q
  repEq q = proj₂ (BackQuotSpec.clsSurj BQ q)

  QIssued : BackQuotSpec.Q BQ → Tok → Set
  QIssued q t = Issued (rep q) t

  qAuth : BackAuthority (QuotBack B BE BQ) Tok QIssued InRep
  qAuth = mkBackAuthority
    (λ { {req} {q₁} {repV} {q₂} {t} (b₁ , b₁′ , eq₁ , eq₂ , hc) iss₁ →
         let issB₁  = respIss (BackQuotEffective.effective eff (trans (repEq q₁) (sym eq₁))) iss₁
             issB₁′ = BackAuthority.callMono bAuth hc issB₁
         in respIss (BackQuotEffective.effective eff (trans eq₂ (sym (repEq q₂)))) issB₁′ })
    (λ { {msg} {q₁} {q₂} {t} (b₁ , b₁′ , eq₁ , eq₂ , hc) iss₁ →
         let issB₁  = respIss (BackQuotEffective.effective eff (trans (repEq q₁) (sym eq₁))) iss₁
             issB₁′ = BackAuthority.castMono bAuth hc issB₁
         in respIss (BackQuotEffective.effective eff (trans eq₂ (sym (repEq q₂)))) issB₁′ })
    (λ { {req} {q₁} {repV} {q₂} {t} (b₁ , b₁′ , eq₁ , eq₂ , hc) inR →
         let issB₁′ = BackAuthority.replyValid bAuth hc inR
         in respIss (BackQuotEffective.effective eff (trans eq₂ (sym (repEq q₂)))) issB₁′ })

------------------------------------------------------------------------
-- Part 5: Closed witnesses (positive `TwoImplSumQuot` + negative
--         `NonCongCounterexample`).
------------------------------------------------------------------------

-- Two concrete implementations of a multiset load-accumulator quotient:
--
--   1. `PosWorkSys` stores an unsorted `List ℕ` of pending work items,
--      supporting positive additions `pwAdd k` (`xs ↦ suc k ∷ xs`) and
--      representation-level adjacent reordering `pwSwap`
--      (`a ∷ b ∷ xs ↦ b ∷ a ∷ xs`).
--   2. `PosSameSum` identifies lists with the same total load
--      (`sumList`). Because `pwSwap` fires on `1 ∷ 2 ∷ []` (keeping sum
--      3) while the equivalent singleton `3 ∷ []` only has `pwAdd k`
--      steps (strictly increasing the sum to `suc k + 3 ≠ 3`),
--      `PosWorkSys` violates 1-step `ForwardCong`
--      (`posWork-not-forwardCong`) yet satisfies stutter-tolerant
--      `WeakCong` (`posWork-weakCong`), so `quotSpan-complete-weak` still
--      yields full `Complete`.
--   3. `AccSys` stores only the compacted `ℕ` total (`n ↦ suc k + n`)
--      and implements the exact same `QuotSys`, giving `Always` safety
--      transfer (`posWork-sum-mono`), zero-slack skew observability and
--      split interpretability, and bidirectional horizontal migration
--      (`listToAcc-migrate`, `accToList-migrate`, `listToAcc-resume`).
module TwoImplSumQuot where

  sumList : List ℕ → ℕ
  sumList []       = zero
  sumList (x ∷ xs) = x + sumList xs

  swap-sum : ∀ (a b : ℕ) (xs : List ℕ) →
             sumList (b ∷ a ∷ xs) ≡ sumList (a ∷ b ∷ xs)
  swap-sum a b xs =
    trans (sym (+-assoc b a (sumList xs)))
          (trans (cong (_+ sumList xs) (+-comm b a))
                 (+-assoc a b (sumList xs)))

  data PosWorkStep : List ℕ → List ℕ → Set where
    pwAdd  : ∀ (k : ℕ) (xs : List ℕ) → PosWorkStep xs (suc k ∷ xs)
    pwSwap : ∀ (a b : ℕ) (xs : List ℕ) → PosWorkStep (a ∷ b ∷ xs) (b ∷ a ∷ xs)

  PosWorkSys : Sys
  PosWorkSys = mkSys (List ℕ) PosWorkStep

  PosSameSum : StateEqv PosWorkSys
  PosSameSum = mkStateEqv (λ xs ys → sumList xs ≡ sumList ys) refl sym trans

  posQuot : QuotSpec PosWorkSys PosSameSum
  posQuot = mkQuotSpec ℕ sumList (λ eq → eq) (λ n → (n ∷ []) , +-identityʳ n)

  posQuot-eff : QuotEffective PosWorkSys PosSameSum posQuot
  posQuot-eff = mkQuotEffective (λ eq → eq)

  posWork-weakCong : WeakCong PosWorkSys PosSameSum
  posWork-weakCong eq (pwAdd k _) =
    _ , oneStep (pwAdd k _) , cong (suc k +_) eq
  posWork-weakCong {s₂ = ys} eq (pwSwap a b xs) =
    ys , here , trans (swap-sum a b xs) eq

  private
    suc-add-neq : ∀ k n → suc (k + n) ≡ n → ⊥
    suc-add-neq k zero    ()
    suc-add-neq k (suc n) eq =
      suc-add-neq k n (trans (sym (+-suc k n)) (suc-inj eq))
      where
      suc-inj : ∀ {x y} → suc x ≡ suc y → x ≡ y
      suc-inj refl = refl

  -- `1 ∷ 2 ∷ []` and `3 ∷ []` have the same sum (3); `1 ∷ 2 ∷ []` takes
  -- `pwSwap` (keeping sum 3), whereas `3 ∷ []` only has `pwAdd k` steps
  -- (strictly increasing the sum to `suc k + 3 ≠ 3`), so `ForwardCong` fails!
  posWork-not-forwardCong : ¬ ForwardCong PosWorkSys PosSameSum
  posWork-not-forwardCong fcong with fcong {s₁ = 1 ∷ 2 ∷ []} {s₂ = 3 ∷ []} refl (pwSwap 1 2 [])
  ... | _ , pwAdd k _ , eq = suc-add-neq k 3 (sym eq)

  -- Yet `quotSpan` IS `Complete` thanks to `WeakCong`!
  posWorkSpan : Span PosWorkSys (QuotSys PosWorkSys PosSameSum posQuot)
  posWorkSpan = quotSpan PosWorkSys PosSameSum posQuot

  posWork-complete : Complete posWorkSpan
  posWork-complete = quotSpan-complete-weak PosWorkSys PosSameSum posQuot posWork-weakCong posQuot-eff

  -- Quotient-level monotonicity invariant transferred back to `PosWorkSys`
  -- via `quot-transfer-always`.
  quotStep-le : ∀ {q₁ q₂} → QuotStep PosWorkSys PosSameSum posQuot q₁ q₂ → q₁ ≤ q₂
  quotStep-le (mkQuotStep _ _ refl refl (pwAdd k xs)) = m≤n+m (sumList xs) (suc k)
  quotStep-le (mkQuotStep _ _ refl refl (pwSwap a b xs)) =
    subst (sumList (a ∷ b ∷ xs) ≤_) (sym (swap-sum a b xs)) ≤-refl

  quotSum-mono : ∀ {q₀} → Always (QuotSys PosWorkSys PosSameSum posQuot) q₀ (q₀ ≤_)
  quotSum-mono here          = ≤-refl
  quotSum-mono (st ∷ₚ rest)  = ≤-trans (quotStep-le st) (quotSum-mono rest)

  posWork-sum-mono : ∀ {xs₀} → Always PosWorkSys xs₀ (λ xs → sumList xs₀ ≤ sumList xs)
  posWork-sum-mono = quot-transfer-always PosWorkSys PosSameSum posQuot quotSum-mono

  posWork-skew : SkewSpan (pathComp PosWorkSys) (pathComp (QuotSys PosWorkSys PosSameSum posQuot))
  posWork-skew = quotSkewSpan PosWorkSys PosSameSum posQuot

  posWork-skew-obs : Observability posWork-skew (noSlack (pathComp PosWorkSys))
  posWork-skew-obs = quotSkew-observable PosWorkSys PosSameSum posQuot

  posWork-skew-interp : SplitInterpretability posWork-skew
  posWork-skew-interp = quotSkew-splitInterpretability PosWorkSys PosSameSum posQuot

  -- Second concrete implementation: compacted `ℕ` accumulator stepping
  -- only on positive additions `n ↦ suc k + n`, sharing the exact same
  -- quotient specification `QuotSys PosWorkSys PosSameSum posQuot`.
  data AccStep : ℕ → ℕ → Set where
    accAdd : ∀ (k n : ℕ) → AccStep n (suc k + n)

  AccSys : Sys
  AccSys = mkSys ℕ AccStep

  accToQuotMor : Mor AccSys (QuotSys PosWorkSys PosSameSum posQuot)
  accToQuotMor = mkMor (λ n → n) onAcc
    where
    onAcc : ∀ {a b} → AccStep a b → Path (QuotSys PosWorkSys PosSameSum posQuot) a b
    onAcc (accAdd k n) =
      oneStep (mkQuotStep (n ∷ []) (suc k ∷ n ∷ [])
                (+-identityʳ n)
                (cong (suc k +_) (+-identityʳ n))
                (pwAdd k (n ∷ [])))

  accSpan : Span AccSys (QuotSys PosWorkSys PosSameSum posQuot)
  accSpan = mkSpan AccSys (idMor AccSys) accToQuotMor

  accSpan-rr : ReflectsReach accSpan
  accSpan-rr p = p

  accSpan-obs : Observable accSpan
  accSpan-obs n = n , here

  accSpan-enter : Enter accSpan
  accSpan-enter n = n , refl

  -- Horizontal migration from unsorted `PosWorkSys` to compacted `AccSys`
  -- through the shared quotient, and back!
  listToAcc-migrate :
    ∀ {xs₀ xs} → Path PosWorkSys xs₀ xs →
    Migrated posWorkSpan accSpan xs₀ xs
  listToAcc-migrate =
    quotMigrateObs posWorkSpan accSpan
      (quotSpan-reflectsReach PosWorkSys PosSameSum posQuot)
      (quotSpan-observable PosWorkSys PosSameSum posQuot)
      accSpan-enter

  accToList-migrate :
    ∀ {n₀ n} → Path AccSys n₀ n →
    Migrated accSpan posWorkSpan n₀ n
  accToList-migrate =
    quotMigrateObs accSpan posWorkSpan
      accSpan-rr
      accSpan-obs
      (quotSpan-enter PosWorkSys PosSameSum posQuot)

  listToAcc-resume :
    ∀ {xs₀ xs} (m : Migrated posWorkSpan accSpan xs₀ xs) {n₂} →
    Path AccSys (cState accSpan (Migrated.dstSafe m)) n₂ →
    Σ ℕ (λ o₂ → Path AccSys n₂ o₂ ×
                Path (QuotSys PosWorkSys PosSameSum posQuot) (sumList xs₀) o₂)
  listToAcc-resume =
    quotMigrate-resume-obs posWorkSpan accSpan accSpan-rr accSpan-obs

-- Negative counterexample: without `WeakCong`, `quotSpan` is NOT `Complete`
-- even when `QuotSpec` is effective (`QuotEffective`) and `quotSpan` has
-- `ForwardSim⁺`, `Observable`, `ReflectsReach`, and `Enter`.
module NonCongCounterexample where

  data St : Set where
    sA sB sDone : St

  data StStep : St → St → Set where
    goDone : StStep sA sDone

  StSys : Sys
  StSys = mkSys St StStep

  clsSt : St → Bool
  clsSt sA    = false
  clsSt sB    = false
  clsSt sDone = true

  StEqv : StateEqv StSys
  StEqv = mkStateEqv (λ x y → clsSt x ≡ clsSt y) refl sym trans

  surjSt : ∀ b → Σ St (λ s → clsSt s ≡ b)
  surjSt false = sA , refl
  surjSt true  = sDone , refl

  stQuot : QuotSpec StSys StEqv
  stQuot = mkQuotSpec Bool clsSt (λ eq → eq) surjSt

  stQuot-eff : QuotEffective StSys StEqv stQuot
  stQuot-eff = mkQuotEffective (λ eq → eq)

  noStepFromB : ∀ {s} → StStep sB s → ⊥
  noStepFromB ()

  pathFromB : ∀ {s} → Path StSys sB s → s ≡ sB
  pathFromB here      = refl
  pathFromB (st ∷ₚ _) = ⊥-elim (noStepFromB st)

  false≢true : false ≡ true → ⊥
  false≢true ()

  nonCong-not-weakCong : ¬ WeakCong StSys StEqv
  nonCong-not-weakCong wcong with wcong {s₁ = sA} {s₂ = sB} refl goDone
  ... | s₂′ , p₂ , r′ rewrite pathFromB p₂ = false≢true (sym r′)

  nonCong-not-complete : ¬ Complete (quotSpan StSys StEqv stQuot)
  nonCong-not-complete comp
    with comp {o₁ = sB} (mkQuotStep sA sDone refl refl goDone)
  ... | s₂′ , p₂ , eqQ rewrite pathFromB p₂ = false≢true eqQ
