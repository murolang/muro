------------------------------------------------------------------------
-- Generalized cross-implementation migration over `Muro.Tower` spans.
--
-- Extends the vertical `hypo`/`hyper` span kernel (`Muro.Tower`) with
-- horizontal migration across two heterogeneous implementations
-- `C₁ ──(S₁)──▶ A ◀──(S₂)── C₂` sharing an abstract `hyper`-system `A`
-- (Rideau, "Creators, Turtles and Puppeteers", arXiv:2612.24412):
--
--   1. `EnterOn` / `Enter`: `ante`-stage state construction seeding a
--      safe point in `Apex S₂` for an abstract state `a : State A`,
--      composing vertically down multi-layer towers (`enter-comp`,
--      `enterOn-comp`), with `enterViaComplete` deriving reachability-
--      scoped entry from an initial safe point and `Complete`.
--   2. `Migrated` (`migrateObs`, `migrateWeak`): interrupts a running
--      source computation `C₁` at any concrete state `c₁` (including
--      non-safe intermediate states), rolls `c₁` to a safe point via
--      `Observable S₁` or ranked `WeakSim S₁` (`migrateWeak-recBound`),
--      and seeds a coherent safe point in `C₂`.
--   3. Soundness and completeness across migration:
--      - `migrate-resume-obs` / `migrate-resume-weak`: any post-
--        migration concrete execution on `C₂` splices with the pre-
--        migration execution on `C₁` into one connected `Path A`;
--      - `migrate-complete`: every valid abstract continuation from the
--        interrupted state can be completed concretely on `C₂`;
--      - `MigChain` (`migChain-path`, `migChain-always`): multi-hop
--        migration across arbitrarily many distinct implementations;
--      - `MigratePlan` / `FullImpl` (`migratePlan-tower`, `fullImpl-comp`):
--        2D composition of vertical multi-layer towers with horizontal
--        bidirectional migration.
--   4. One-shot capability non-resurrection (`Irreversible`,
--      `OneShotCap`, `migrate-cap-stays-spent`, `migrate-no-cap-reuse`,
--      and sharpness counterexample `UnfaithfulSeedCounterexample`):
--      a one-shot capability spent before interruption remains spent
--      after migration and cannot be re-exercised on the target.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Muro.Tower.Migrate where

open import Data.Empty using (⊥)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary.Negation.Core using (¬_)

open import Muro.Tower
  using ( Sys; mkSys; Path; here; _∷ₚ_; oneStep; pathLen; _++ₚ_
        ; Span; idSpan; cState; aState; cPath; aPath
        ; ReflectsReach; WeakSim; RankBound
        ; recLenBound; weakPath; Complete; liftPath; Observable
        ; Sync; sync; _∘ₛ_; reflectsReach-comp; complete-comp; observable-comp
        ; climbUp; Always )

------------------------------------------------------------------------
-- `ante`-stage state seeding (`EnterOn` and `Enter`).
------------------------------------------------------------------------

-- Conditional state seeding on abstract states satisfying `PA`:
-- constructs an apex safe point `o` whose abstract projection is `a`.
EnterOn : ∀ {C A} (PA : Sys.State A → Set) → Span C A → Set
EnterOn {A = A} PA S =
  ∀ {a : Sys.State A} → PA a →
  Σ (Sys.State (Span.Apex S)) (λ o → aState S o ≡ a)

-- Unconditional state seeding for every abstract state `a : State A`.
Enter : ∀ {C A} → Span C A → Set
Enter {A = A} S =
  ∀ (a : Sys.State A) →
  Σ (Sys.State (Span.Apex S)) (λ o → aState S o ≡ a)

enter⇒enterOn : ∀ {C A} {S : Span C A} {PA : Sys.State A → Set} →
                Enter S → EnterOn PA S
enter⇒enterOn ent {a} _ = ent a

id-enter : ∀ {S : Sys} → Enter (idSpan S)
id-enter a = a , refl

-- Unconditional state seeding composes vertically down stacked spans.
enter-comp : ∀ {C M A} {S₂ : Span C M} {S₁ : Span M A} →
             Enter S₂ → Enter S₁ → Enter (S₂ ∘ₛ S₁)
enter-comp {S₂ = S₂} {S₁ = S₁} ent₂ ent₁ a =
  let hi , eqA = ent₁ a
      lo , eqM = ent₂ (cState S₁ hi)
  in sync lo hi eqM , eqA

-- Invariant-scoped state seeding composes vertically whenever the upper
-- span's seeded safe points satisfy the lower span's domain invariant.
enterOn-comp : ∀ {C M A}
               {PM : Sys.State M → Set} {PA : Sys.State A → Set}
               {S₂ : Span C M} {S₁ : Span M A} →
               EnterOn PM S₂ → EnterOn PA S₁ →
               (∀ o → PA (aState S₁ o) → PM (cState S₁ o)) →
               EnterOn PA (S₂ ∘ₛ S₁)
enterOn-comp {PA = PA} {S₂ = S₂} {S₁ = S₁} ent₂ ent₁ invBridge {a} pa =
  let hi , eqA = ent₁ pa
      pm       = invBridge hi (subst PA (sym eqA) pa)
      lo , eqM = ent₂ pm
  in sync lo hi eqM , eqA

-- Reachability-derived state seeding: any span with `Complete S` and an
-- initial safe point `o₀` covering `a₀` automatically seeds every
-- abstract state `a` reachable from `a₀` (`Path A a₀ a`).
enterViaComplete : ∀ {C A} (S : Span C A) → Complete S →
                   ∀ (o₀ : Sys.State (Span.Apex S)) {a₀} →
                   aState S o₀ ≡ a₀ →
                   EnterOn (Path A a₀) S
enterViaComplete {A = A} S comp o₀ eq₀ pA =
  let pA′          = subst (λ z → Path A z _) (sym eq₀) pA
      o , _ , eqA  = liftPath S comp {o₁ = o₀} pA′
  in o , eqA

------------------------------------------------------------------------
-- Interrupt recovery and cross-implementation migration (`Migrated`).
------------------------------------------------------------------------

record Migrated {C₁ C₂ A : Sys}
                (S₁ : Span C₁ A) (S₂ : Span C₂ A)
                (o₁₀ : Sys.State (Span.Apex S₁))
                (c₁  : Sys.State C₁) : Set where
  constructor mkMigrated
  field
    srcSafe   : Sys.State (Span.Apex S₁)
    recPath   : Path C₁ c₁ (cState S₁ srcSafe)
    hyperPath : Path A (aState S₁ o₁₀) (aState S₁ srcSafe)
    dstSafe   : Sys.State (Span.Apex S₂)
    cohState  : aState S₂ dstSafe ≡ aState S₁ srcSafe

-- Concrete entry point in `C₂` from which execution resumes.
resumeState : ∀ {C₁ C₂ A} {S₁ : Span C₁ A} {S₂ : Span C₂ A} {o₁₀ c₁} →
              Migrated S₁ S₂ o₁₀ c₁ → Sys.State C₂
resumeState {S₂ = S₂} m = cState S₂ (Migrated.dstSafe m)

-- Migration using `ReflectsReach S₁` + `Observable S₁` on the source
-- and reachability-scoped `EnterOn` on the destination.
migrateObsOn : ∀ {C₁ C₂ A} (S₁ : Span C₁ A) (S₂ : Span C₂ A) →
               ReflectsReach S₁ → Observable S₁ →
               ∀ {o₁₀} → EnterOn (Path A (aState S₁ o₁₀)) S₂ →
               ∀ {c₁} → Path C₁ (cState S₁ o₁₀) c₁ →
               Migrated S₁ S₂ o₁₀ c₁
migrateObsOn S₁ S₂ rr₁ obs₁ {o₁₀} ent₂ run₁ =
  let o₁ , pRec , _ , pA = climbUp S₁ rr₁ obs₁ {o₀ = o₁₀} run₁
      o₂ , eqCoh         = ent₂ pA
  in mkMigrated o₁ pRec pA o₂ eqCoh

-- Convenience specialization of `migrateObsOn` for unconditional `Enter S₂`.
migrateObs : ∀ {C₁ C₂ A} (S₁ : Span C₁ A) (S₂ : Span C₂ A) →
             ReflectsReach S₁ → Observable S₁ → Enter S₂ →
             ∀ {o₁₀ c₁} → Path C₁ (cState S₁ o₁₀) c₁ →
             Migrated S₁ S₂ o₁₀ c₁
migrateObs {A = A} S₁ S₂ rr₁ obs₁ ent₂ {o₁₀} =
  migrateObsOn S₁ S₂ rr₁ obs₁ (enter⇒enterOn {S = S₂} {PA = Path A (aState S₁ o₁₀)} ent₂)

-- Migration using ranked `WeakSim S₁` on the source (requiring neither
-- `ReflectsReach S₁` nor a separate `Observable S₁` proof).
migrateWeakOn : ∀ {C₁ C₂ A} (S₁ : Span C₁ A) (S₂ : Span C₂ A)
                (ws₁ : WeakSim S₁) →
                ∀ {o₁₀} → EnterOn (Path A (aState S₁ o₁₀)) S₂ →
                ∀ {c₁} → Path C₁ (cState S₁ o₁₀) c₁ →
                Migrated S₁ S₂ o₁₀ c₁
migrateWeakOn S₁ S₂ ws₁ {o₁₀} ent₂ {c₁} run₁ =
  let o₁ , pApex , r₁ = weakPath S₁ ws₁ {o₁ = o₁₀} run₁
      pRec            = WeakSim.relRec ws₁ {c₁} {o₁} r₁
      pA              = aPath S₁ pApex
      o₂ , eqCoh      = ent₂ pA
  in mkMigrated o₁ pRec pA o₂ eqCoh

migrateWeak : ∀ {C₁ C₂ A} (S₁ : Span C₁ A) (S₂ : Span C₂ A) →
              WeakSim S₁ → Enter S₂ →
              ∀ {o₁₀ c₁} → Path C₁ (cState S₁ o₁₀) c₁ →
              Migrated S₁ S₂ o₁₀ c₁
migrateWeak {A = A} S₁ S₂ ws₁ ent₂ {o₁₀} =
  migrateWeakOn S₁ S₂ ws₁ (enter⇒enterOn {S = S₂} {PA = Path A (aState S₁ o₁₀)} ent₂)

-- Concrete interrupt recovery length is bounded by `k` whenever `ws₁`
-- carries `RankBound ws₁ k`.
migrateWeakOn-recBound :
  ∀ {C₁ C₂ A} {S₁ : Span C₁ A} {S₂ : Span C₂ A}
  {ws₁ : WeakSim S₁} {k : ℕ} → RankBound ws₁ k →
  ∀ {o₁₀} (ent₂ : EnterOn (Path A (aState S₁ o₁₀)) S₂) {c₁}
  (run₁ : Path C₁ (cState S₁ o₁₀) c₁) →
  pathLen (Migrated.recPath (migrateWeakOn S₁ S₂ ws₁ ent₂ run₁)) ≤ k
migrateWeakOn-recBound {S₁ = S₁} {ws₁ = ws₁} rb _ {c₁} run₁ =
  let o₁ , _ , r₁ = weakPath S₁ ws₁ run₁
  in recLenBound rb {c₁} {o₁} r₁

migrateWeak-recBound :
  ∀ {C₁ C₂ A} {S₁ : Span C₁ A} {S₂ : Span C₂ A}
  {ws₁ : WeakSim S₁} {k : ℕ} → RankBound ws₁ k →
  ∀ (ent₂ : Enter S₂) {o₁₀ c₁} (run₁ : Path C₁ (cState S₁ o₁₀) c₁) →
  pathLen (Migrated.recPath (migrateWeak S₁ S₂ ws₁ ent₂ run₁)) ≤ k
migrateWeak-recBound {A = A} {S₁ = S₁} {S₂ = S₂} {ws₁ = ws₁} rb ent₂ {o₁₀} =
  migrateWeakOn-recBound {S₁ = S₁} {S₂ = S₂} {ws₁ = ws₁} rb
    (enter⇒enterOn {S = S₂} {PA = Path A (aState S₁ o₁₀)} ent₂)

------------------------------------------------------------------------
-- Post-migration execution soundness and continuation completeness.
------------------------------------------------------------------------

-- Splices the pre-migration `A`-path with an `A`-path from `dstSafe`.
spliceHyper : ∀ {C₁ C₂ A} {S₁ : Span C₁ A} {S₂ : Span C₂ A} {o₁₀ c₁ aEnd}
              (m : Migrated S₁ S₂ o₁₀ c₁) →
              Path A (aState S₂ (Migrated.dstSafe m)) aEnd →
              Path A (aState S₁ o₁₀) aEnd
spliceHyper {A = A} m pA₂ =
  Migrated.hyperPath m ++ₚ
  subst (λ z → Path A z _) (Migrated.cohState m) pA₂

-- Post-migration soundness via `ReflectsReach S₂` + `Observable S₂`:
-- resuming `C₂` for any concrete stretch `run₂` and observing safe point
-- `o₂′` yields a single connected `A`-execution from `aState S₁ o₁₀`.
migrate-resume-obs :
  ∀ {C₁ C₂ A} {S₁ : Span C₁ A} (S₂ : Span C₂ A) →
  ReflectsReach S₂ → Observable S₂ →
  ∀ {o₁₀ c₁} (m : Migrated S₁ S₂ o₁₀ c₁)
  {c₂} (run₂ : Path C₂ (resumeState m) c₂) →
  Σ (Sys.State (Span.Apex S₂))
    (λ o₂′ → Path C₂ c₂ (cState S₂ o₂′)
           × Path A (aState S₁ o₁₀) (aState S₂ o₂′))
migrate-resume-obs S₂ rr₂ obs₂ m run₂ =
  let o₂′ , pRec₂ , _ , pA₂ = climbUp S₂ rr₂ obs₂ {o₀ = Migrated.dstSafe m} run₂
  in o₂′ , pRec₂ , spliceHyper m pA₂

-- Post-migration soundness via `WeakSim S₂`: holds at *every* post-
-- migration concrete state `c₂` (including mid-step latches) via `Rel`.
migrate-resume-weak :
  ∀ {C₁ C₂ A} {S₁ : Span C₁ A} (S₂ : Span C₂ A) (ws₂ : WeakSim S₂) →
  ∀ {o₁₀ c₁} (m : Migrated S₁ S₂ o₁₀ c₁)
  {c₂} (run₂ : Path C₂ (resumeState m) c₂) →
  Σ (Sys.State (Span.Apex S₂))
    (λ o₂′ → Path C₂ c₂ (cState S₂ o₂′)
           × WeakSim.Rel ws₂ c₂ o₂′
           × Path A (aState S₁ o₁₀) (aState S₂ o₂′))
migrate-resume-weak S₂ ws₂ m {c₂} run₂ =
  let o₂′ , pApex₂ , r₂ = weakPath S₂ ws₂ {o₁ = Migrated.dstSafe m} run₂
      pRec₂             = WeakSim.relRec ws₂ {c₂} {o₂′} r₂
  in o₂′ , pRec₂ , r₂ , spliceHyper m (aPath S₂ pApex₂)

-- Post-migration continuation completeness: every abstract continuation
-- `pRem` from the interrupted hyper-state can be realized on `C₂`.
migrate-complete :
  ∀ {C₁ C₂ A} {S₁ : Span C₁ A} (S₂ : Span C₂ A) →
  Complete S₂ →
  ∀ {o₁₀ c₁} (m : Migrated S₁ S₂ o₁₀ c₁)
  {aFinal} (pRem : Path A (aState S₁ (Migrated.srcSafe m)) aFinal) →
  Σ (Sys.State (Span.Apex S₂))
    (λ o₂Final → Path C₂ (resumeState m) (cState S₂ o₂Final)
               × aState S₂ o₂Final ≡ aFinal
               × Path A (aState S₁ o₁₀) aFinal)
migrate-complete {A = A} S₂ comp₂ m pRem =
  let pRem′                 = subst (λ z → Path A z _) (sym (Migrated.cohState m)) pRem
      o₂Final , pApex , eqA = liftPath S₂ comp₂ {o₁ = Migrated.dstSafe m} pRem′
  in o₂Final , cPath S₂ pApex , eqA , (Migrated.hyperPath m ++ₚ pRem)

------------------------------------------------------------------------
-- Multi-hop heterogeneous migration chains (`MigChain`).
--
-- Models a single abstract computation executed across an arbitrary
-- sequence of heterogeneous concrete systems `C₁ → C₂ → … → Cₙ`,
-- interrupted mid-run and migrated at each boundary.
------------------------------------------------------------------------

data MigChain (A : Sys) : Sys.State A → Sys.State A → Set₂ where
  mcDone : ∀ {a} → MigChain A a a
  mcHop  : ∀ {a₀ aMid aFinal}
           (C : Sys) (S : Span C A) (ws : WeakSim S)
           (o₀ : Sys.State (Span.Apex S))
           (coh₀ : aState S o₀ ≡ a₀)
           {c : Sys.State C}
           (runC : Path C (cState S o₀) c) →
           let o₁ = proj₁ (weakPath S ws {o₁ = o₀} runC)
           in aState S o₁ ≡ aMid →
              MigChain A aMid aFinal →
              MigChain A a₀ aFinal

migChain-path : ∀ {A : Sys} {a₀ aFinal} →
                MigChain A a₀ aFinal → Path A a₀ aFinal
migChain-path mcDone = here
migChain-path {A = A} (mcHop _ S ws o₀ coh₀ runC coh₁ rest) =
  let _ , pApex , _ = weakPath S ws {o₁ = o₀} runC
      pSeg          = subst (λ z → Path A z _) coh₀
                        (subst (Path A (aState S o₀)) coh₁ (aPath S pApex))
  in pSeg ++ₚ migChain-path rest

migChain-always : ∀ {A : Sys} {a₀ aFinal} {PA : Sys.State A → Set} →
                  Always A a₀ PA →
                  MigChain A a₀ aFinal →
                  PA aFinal
migChain-always invA chain = invA (migChain-path chain)

------------------------------------------------------------------------
-- 2D composition: vertical multi-layer towers + horizontal migration.
------------------------------------------------------------------------

record MigratePlan {C₁ C₂ A : Sys} (S₁ : Span C₁ A) (S₂ : Span C₂ A) : Set where
  constructor mkMigratePlan
  field
    srcRR   : ReflectsReach S₁
    srcObs  : Observable S₁
    dstEnt  : Enter S₂
    dstComp : Complete S₂
    dstRR   : ReflectsReach S₂
    dstObs  : Observable S₂

runMigratePlan :
  ∀ {C₁ C₂ A} {S₁ : Span C₁ A} {S₂ : Span C₂ A} →
  MigratePlan S₁ S₂ →
  ∀ {o₁₀ c₁} → Path C₁ (cState S₁ o₁₀) c₁ →
  Migrated S₁ S₂ o₁₀ c₁
runMigratePlan {S₁ = S₁} {S₂ = S₂} mp =
  migrateObs S₁ S₂ (MigratePlan.srcRR mp) (MigratePlan.srcObs mp) (MigratePlan.dstEnt mp)

-- Full migration-ready implementation bundle for one vertical span:
-- supports descending (`Enter`, `Complete`), ascending (`Observable`,
-- `ReflectsReach`), and migrating both into and out of `C`.
record FullImpl {C A : Sys} (S : Span C A) : Set where
  constructor mkFullImpl
  field
    fiRR   : ReflectsReach S
    fiObs  : Observable S
    fiEnt  : Enter S
    fiComp : Complete S

id-fullImpl : ∀ {S : Sys} → FullImpl (idSpan S)
id-fullImpl {S} = mkFullImpl
  (λ p → p)
  (λ c → c , here)
  (id-enter {S})
  (λ st → _ , oneStep st , refl)

-- Vertical composition preserves `FullImpl` (using lower `fiComp`
-- inside `observable-comp`).
fullImpl-comp : ∀ {C M A} {S₂ : Span C M} {S₁ : Span M A} →
                FullImpl S₂ → FullImpl S₁ → FullImpl (S₂ ∘ₛ S₁)
fullImpl-comp fi₂ fi₁ = mkFullImpl
  (reflectsReach-comp (FullImpl.fiRR fi₂) (FullImpl.fiRR fi₁))
  (observable-comp (FullImpl.fiObs fi₂) (FullImpl.fiComp fi₂) (FullImpl.fiObs fi₁))
  (enter-comp (FullImpl.fiEnt fi₂) (FullImpl.fiEnt fi₁))
  (complete-comp (FullImpl.fiComp fi₂) (FullImpl.fiComp fi₁))

-- Any two `FullImpl` spans sharing hyper-system `A` induce symmetric
-- migration plans `C₁ → C₂` and `C₂ → C₁`.
fullImpl-migratePlan : ∀ {C₁ C₂ A} {S₁ : Span C₁ A} {S₂ : Span C₂ A} →
                       FullImpl S₁ → FullImpl S₂ → MigratePlan S₁ S₂
fullImpl-migratePlan fi₁ fi₂ = mkMigratePlan
  (FullImpl.fiRR fi₁)
  (FullImpl.fiObs fi₁)
  (FullImpl.fiEnt fi₂)
  (FullImpl.fiComp fi₂)
  (FullImpl.fiRR fi₂)
  (FullImpl.fiObs fi₂)

-- 2D Tower Theorem: two multi-layer vertical towers `(Lo₁ ∘ₛ Hi₁)` and
-- `(Lo₂ ∘ₛ Hi₂)` with distinct intermediate representations `M₁`, `M₂`
-- automatically yield a verified cross-tower `MigratePlan`.
migratePlan-tower :
  ∀ {C₁ M₁ C₂ M₂ A}
  {Lo₁ : Span C₁ M₁} {Hi₁ : Span M₁ A}
  {Lo₂ : Span C₂ M₂} {Hi₂ : Span M₂ A} →
  FullImpl Lo₁ → FullImpl Hi₁ →
  FullImpl Lo₂ → FullImpl Hi₂ →
  MigratePlan (Lo₁ ∘ₛ Hi₁) (Lo₂ ∘ₛ Hi₂)
migratePlan-tower lo₁ hi₁ lo₂ hi₂ =
  fullImpl-migratePlan (fullImpl-comp lo₁ hi₁) (fullImpl-comp lo₂ hi₂)

------------------------------------------------------------------------
-- One-shot / linear capability non-resurrection across migration
-- (Rideau, arXiv:2612.24412 §6.2 & footnote 6).
------------------------------------------------------------------------

-- Monotonic irreversible state predicate (e.g. a spent handle).
Irreversible : (A : Sys) → (Sys.State A → Set) → Set
Irreversible A Spent = ∀ {a₁ a₂} → Spent a₁ → Sys.Step A a₁ a₂ → Spent a₂

irreversible-path : ∀ {A : Sys} {Spent : Sys.State A → Set} →
                    Irreversible A Spent →
                    ∀ {a₁ a₂} → Spent a₁ → Path A a₁ a₂ → Spent a₂
irreversible-path _    sp here       = sp
irreversible-path mono sp (st ∷ₚ ps) = irreversible-path mono (mono sp st) ps

record OneShotCap (A : Sys) : Set₁ where
  constructor mkOneShotCap
  field
    Spent     : Sys.State A → Set
    UsesCap   : ∀ {a₁ a₂} → Sys.Step A a₁ a₂ → Set
    spendStep : ∀ {a₁ a₂} (st : Sys.Step A a₁ a₂) → UsesCap st → Spent a₂
    spentMono : Irreversible A Spent
    noReuse   : ∀ {a₁ a₂} (st : Sys.Step A a₁ a₂) → Spent a₁ → UsesCap st → ⊥

-- Predicate witnessing that at least one transition in an `A`-path
-- exercises the one-shot capability.
data PathUsesCap {A : Sys} (cap : OneShotCap A) :
                 ∀ {a₁ a₂} → Path A a₁ a₂ → Set where
  pucHere  : ∀ {a₁ a₂ a₃} {st : Sys.Step A a₁ a₂} {rest : Path A a₂ a₃} →
             OneShotCap.UsesCap cap st →
             PathUsesCap cap (st ∷ₚ rest)
  pucThere : ∀ {a₁ a₂ a₃} {st : Sys.Step A a₁ a₂} {rest : Path A a₂ a₃} →
             PathUsesCap cap rest →
             PathUsesCap cap (st ∷ₚ rest)

-- Once a capability is exercised along a path, `Spent` holds at the end.
pathUsesCap⇒spent : ∀ {A : Sys} (cap : OneShotCap A) {a₁ a₂}
                    (p : Path A a₁ a₂) →
                    PathUsesCap cap p →
                    OneShotCap.Spent cap a₂
pathUsesCap⇒spent cap (st ∷ₚ rest) (pucHere u) =
  irreversible-path (OneShotCap.spentMono cap) (OneShotCap.spendStep cap st u) rest
pathUsesCap⇒spent cap (_ ∷ₚ rest) (pucThere pr) =
  pathUsesCap⇒spent cap rest pr

-- Once `Spent` holds, no future `A`-path can ever exercise `UsesCap` again.
no-second-cap-use : ∀ {A : Sys} (cap : OneShotCap A) {a₁ a₂} →
                    OneShotCap.Spent cap a₁ →
                    (p : Path A a₁ a₂) →
                    ¬ PathUsesCap cap p
no-second-cap-use cap sp (st ∷ₚ _)    (pucHere u)   = OneShotCap.noReuse cap st sp u
no-second-cap-use cap sp (st ∷ₚ rest) (pucThere pr) =
  no-second-cap-use cap (OneShotCap.spentMono cap sp st) rest pr

-- Capability non-resurrection across migration: if `Spent` holds at the
-- recovered source state (in particular whenever `C₁` exercised the
-- capability before interruption), then:
--   (1) `Spent` holds at `dstSafe` and at every post-migration state
--       observed in `C₂`, and
--   (2) no post-migration execution on `C₂` can denote a path that
--       exercises the one-shot capability again.
migrate-cap-stays-spent :
  ∀ {C₁ C₂ A} {S₁ : Span C₁ A} (S₂ : Span C₂ A) (ws₂ : WeakSim S₂)
  (cap : OneShotCap A)
  {o₁₀ c₁} (m : Migrated S₁ S₂ o₁₀ c₁) →
  OneShotCap.Spent cap (aState S₁ (Migrated.srcSafe m)) →
  ∀ {c₂} (run₂ : Path C₂ (resumeState m) c₂) →
  let o₂′ , pApex₂ , _ = weakPath S₂ ws₂ {o₁ = Migrated.dstSafe m} run₂
      pA₂              = aPath S₂ pApex₂
  in OneShotCap.Spent cap (aState S₂ o₂′)
   × ¬ PathUsesCap cap pA₂
migrate-cap-stays-spent S₂ ws₂ cap m sp₁ run₂ =
  let spDst        = subst (OneShotCap.Spent cap) (sym (Migrated.cohState m)) sp₁
      o₂′ , pAp , _ = weakPath S₂ ws₂ {o₁ = Migrated.dstSafe m} run₂
      pA₂          = aPath S₂ pAp
  in irreversible-path (OneShotCap.spentMono cap) spDst pA₂
   , no-second-cap-use cap spDst pA₂

-- Corollary directly from a pre-migration capability use (`PathUsesCap`).
migrate-no-cap-reuse :
  ∀ {C₁ C₂ A} {S₁ : Span C₁ A} (S₂ : Span C₂ A) (ws₂ : WeakSim S₂)
  (cap : OneShotCap A)
  {o₁₀ c₁} (m : Migrated S₁ S₂ o₁₀ c₁) →
  PathUsesCap cap (Migrated.hyperPath m) →
  ∀ {c₂} (run₂ : Path C₂ (resumeState m) c₂) →
  let o₂′ , pApex₂ , _ = weakPath S₂ ws₂ {o₁ = Migrated.dstSafe m} run₂
  in OneShotCap.Spent cap (aState S₂ o₂′)
   × ¬ PathUsesCap cap (aPath S₂ pApex₂)
migrate-no-cap-reuse S₂ ws₂ cap m used₁ =
  migrate-cap-stays-spent S₂ ws₂ cap m (pathUsesCap⇒spent cap (Migrated.hyperPath m) used₁)

------------------------------------------------------------------------
-- Sharpness counterexample: dropping `cohState` (`aState S₂ dstSafe ≡
-- aState S₁ srcSafe`) lets an unfaithful migration resurrect a spent
-- one-shot capability and fire `useCap` twice.
------------------------------------------------------------------------

module UnfaithfulSeedCounterexample where

  data CapBit : Set where
    avail spent : CapBit

  data CapStep : CapBit → CapBit → Set where
    fireOnce : CapStep avail spent

  CapSys : Sys
  CapSys = mkSys CapBit CapStep

  IsSpent : CapBit → Set
  IsSpent avail = ⊥
  IsSpent spent = ⊤

  capSpec : OneShotCap CapSys
  capSpec = mkOneShotCap
    IsSpent
    (λ { fireOnce → ⊤ })
    (λ { fireOnce _ → tt })
    (λ { {avail} () _ })
    (λ { {avail} _ () _ })

  -- Under faithful identity migration (`cohState : dst ≡ src`), once
  -- `fireOnce` runs on `C₁`, no `C₂` step can fire `fireOnce` again.
  faithful-blocks-second-fire :
    let m = migrateObs (idSpan CapSys) (idSpan CapSys)
              (λ p → p) (λ c → c , here) (id-enter {CapSys})
              {o₁₀ = avail} (oneStep {S = CapSys} fireOnce)
    in ∀ {c₂} (st₂ : CapStep (resumeState m) c₂) → ⊥
  faithful-blocks-second-fire ()

  -- An unfaithful seed that resets every interrupted state to `avail`
  -- violates `cohState` at `spent` and lets `fireOnce` fire a second
  -- time after `fireOnce` already executed prior to interruption.
  badSeed : CapBit → CapBit
  badSeed _ = avail

  badSeed-violates-coherence : badSeed spent ≡ spent → ⊥
  badSeed-violates-coherence ()

  unfaithful-allows-double-fire :
    PathUsesCap capSpec (oneStep fireOnce)
    × PathUsesCap capSpec (oneStep {S = CapSys} {a = badSeed spent} {b = spent} fireOnce)
  unfaithful-allows-double-fire = pucHere tt , pucHere tt
