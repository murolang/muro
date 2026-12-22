------------------------------------------------------------------------
-- Muro.Tower.Migrate.VM — cross-VM mid-application migration between
-- two distinct implementations of a call-by-value λ-calculus with
-- naturals and a one-shot capability handle, instantiating `Muro.Tower`
-- and `Muro.Tower.Migrate`.
--
--   1. `CBVSys`: small-step left-to-right call-by-value semantics over
--      closed terms `BTm 0` paired with a one-shot capability state
--      `CapState = Maybe ℕ` (`nothing` when available, `just r` when
--      spent with recorded report `r`), proved deterministic
--      (`cbvStep-det`) and equipped with `cbvOneShotCap : OneShotCap
--      CBVSys`.
--   2. `CEKSys` (`cekSpan`): lexical-environment + closure + frame-stack
--      CEK machine (`CVal`, `CEnv n`, `Frame`, delayed variable lookup,
--      no term substitution at β). Proves `FullImpl cekSpan`
--      (`cek-reflectsReach`, `cek-observable`, `cek-enter`,
--      `cek-complete`) and `cek-weakSim` (measuring administrative
--      focusing steps to `CEKFocus` safe points).
--   3. `SubstZipSys` (`substZipSpan`): environment-free closed-term
--      evaluation zipper with eager de Bruijn substitution (`binst`)
--      and two-phase redex decode/commit latches (`szBetaLatch`,
--      `szWriteLatch`). Proves `FullImpl substZipSpan` and
--      `substZip-weakSim`.
--   4. Cross-VM migration plans (`cekToSubstPlan`, `substToCekPlan`)
--      and closed witnesses:
--      - `ex-vm-mid-app`: interrupts `CEKSys` halfway through a nested
--        function application (with an un-looked-up variable bound in
--        `CEnv 1` inside an `fAppL` frame after exercising `bwrite`),
--        migrates to `SubstZipSys`, and finishes evaluation to
--        `(natTm 3 , just 1)` with a connected `Path CBVSys`;
--      - `ex-vm-roundtrip`: round-trip 3-hop `MigChain`
--        `CEKSys → SubstZipSys → CEKSys` interrupting `CEKSys`
--        mid-application, interrupting `SubstZipSys` mid-latch while an
--        outer application remains pending, and finishing evaluation on
--        `CEKSys` to `(natTm 4 , just 1)`;
--      - `ex-vm-cap-stays-spent` and `ex-vm-second-write-stuck`:
--        a one-shot capability spent on `CEKSys` before migration stays
--        spent after migrating to `SubstZipSys`, and a second `bwrite`
--        after migration cannot step.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Muro.Tower.Migrate.VM where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; nothing; just)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; +-assoc; +-suc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)

open import Muro.Tower
  using ( Sys; mkSys; Path; here; _∷ₚ_; Path⁺; _∷⁺_; path⁺⇒path
        ; oneStep; oneStep⁺; pathLen
        ; mkMor; Span; mkSpan; aState; aPath
        ; ReflectsReach; WeakStep; wsProg; wsStut; WeakSim; mkWeakSim
        ; weakPath; Complete; Observable )
open import Muro.Tower.Migrate
  using ( Enter; Migrated; resumeState; migrateWeak; migrate-resume-weak
        ; MigChain; mcDone; mcHop; migChain-path
        ; MigratePlan; FullImpl; mkFullImpl; fullImpl-migratePlan
        ; OneShotCap; mkOneShotCap; PathUsesCap; pucHere
        ; migrate-no-cap-reuse )

------------------------------------------------------------------------
-- Scoped de Bruijn syntax (`BTm n`) and parallel substitution.
------------------------------------------------------------------------

data BTm (n : ℕ) : Set where
  bvar   : Fin n → BTm n
  blam   : BTm (suc n) → BTm n
  bapp   : BTm n → BTm n → BTm n
  bze    : BTm n
  bsu    : BTm n → BTm n
  bwrite : BTm n → BTm n

liftRen : ∀ {m n} → (Fin m → Fin n) → Fin (suc m) → Fin (suc n)
liftRen _ zero    = zero
liftRen ρ (suc x) = suc (ρ x)

bren : ∀ {m n} → (Fin m → Fin n) → BTm m → BTm n
bren ρ (bvar x)   = bvar (ρ x)
bren ρ (blam b)   = blam (bren (liftRen ρ) b)
bren ρ (bapp f a) = bapp (bren ρ f) (bren ρ a)
bren _ bze        = bze
bren ρ (bsu t)    = bsu (bren ρ t)
bren ρ (bwrite t) = bwrite (bren ρ t)

bwk : ∀ {n} → BTm n → BTm (suc n)
bwk = bren suc

liftSub : ∀ {m n} → (Fin m → BTm n) → Fin (suc m) → BTm (suc n)
liftSub _ zero    = bvar zero
liftSub σ (suc x) = bwk (σ x)

bsub : ∀ {m n} → (Fin m → BTm n) → BTm m → BTm n
bsub σ (bvar x)   = σ x
bsub σ (blam b)   = blam (bsub (liftSub σ) b)
bsub σ (bapp f a) = bapp (bsub σ f) (bsub σ a)
bsub _ bze        = bze
bsub σ (bsu t)    = bsu (bsub σ t)
bsub σ (bwrite t) = bwrite (bsub σ t)

consSub : ∀ {m n} → BTm n → (Fin m → BTm n) → Fin (suc m) → BTm n
consSub u _ zero    = u
consSub _ σ (suc x) = σ x

binst : ∀ {n} → BTm (suc n) → BTm n → BTm n
binst body u = bsub (consSub u bvar) body

private
  liftRen-ext : ∀ {m n} {ρ₁ ρ₂ : Fin m → Fin n} →
                (∀ x → ρ₁ x ≡ ρ₂ x) → ∀ x → liftRen ρ₁ x ≡ liftRen ρ₂ x
  liftRen-ext _ zero    = refl
  liftRen-ext h (suc x) = cong suc (h x)

  bren-ext : ∀ {m n} {ρ₁ ρ₂ : Fin m → Fin n} →
             (∀ x → ρ₁ x ≡ ρ₂ x) → (t : BTm m) → bren ρ₁ t ≡ bren ρ₂ t
  bren-ext h (bvar x)   = cong bvar (h x)
  bren-ext h (blam b)   = cong blam (bren-ext (liftRen-ext h) b)
  bren-ext h (bapp f a) = trans (cong (λ z → bapp z (bren _ a)) (bren-ext h f))
                                (cong (bapp _) (bren-ext h a))
  bren-ext _ bze        = refl
  bren-ext h (bsu t)    = cong bsu (bren-ext h t)
  bren-ext h (bwrite t) = cong bwrite (bren-ext h t)

  liftSub-ext : ∀ {m n} {σ₁ σ₂ : Fin m → BTm n} →
                (∀ x → σ₁ x ≡ σ₂ x) → ∀ x → liftSub σ₁ x ≡ liftSub σ₂ x
  liftSub-ext _ zero    = refl
  liftSub-ext h (suc x) = cong bwk (h x)

  bsub-ext : ∀ {m n} {σ₁ σ₂ : Fin m → BTm n} →
             (∀ x → σ₁ x ≡ σ₂ x) → (t : BTm m) → bsub σ₁ t ≡ bsub σ₂ t
  bsub-ext h (bvar x)   = h x
  bsub-ext h (blam b)   = cong blam (bsub-ext (liftSub-ext h) b)
  bsub-ext h (bapp f a) = trans (cong (λ z → bapp z (bsub _ a)) (bsub-ext h f))
                                (cong (bapp _) (bsub-ext h a))
  bsub-ext _ bze        = refl
  bsub-ext h (bsu t)    = cong bsu (bsub-ext h t)
  bsub-ext h (bwrite t) = cong bwrite (bsub-ext h t)

  liftSub-id : ∀ {n} (x : Fin (suc n)) → liftSub bvar x ≡ bvar x
  liftSub-id zero    = refl
  liftSub-id (suc _) = refl

  bsub-id : ∀ {n} (t : BTm n) → bsub bvar t ≡ t
  bsub-id (bvar _)   = refl
  bsub-id (blam b)   = trans (cong blam (bsub-ext liftSub-id b)) (cong blam (bsub-id b))
  bsub-id (bapp f a) = trans (cong (λ z → bapp z (bsub bvar a)) (bsub-id f))
                             (cong (bapp f) (bsub-id a))
  bsub-id bze        = refl
  bsub-id (bsu t)    = cong bsu (bsub-id t)
  bsub-id (bwrite t) = cong bwrite (bsub-id t)

  liftRen-comp : ∀ {l m n} (ρ₂ : Fin m → Fin n) (ρ₁ : Fin l → Fin m) (x : Fin (suc l)) →
                 liftRen ρ₂ (liftRen ρ₁ x) ≡ liftRen (λ y → ρ₂ (ρ₁ y)) x
  liftRen-comp _ _ zero    = refl
  liftRen-comp _ _ (suc _) = refl

  bren-comp : ∀ {l m n} (ρ₂ : Fin m → Fin n) (ρ₁ : Fin l → Fin m) (t : BTm l) →
              bren ρ₂ (bren ρ₁ t) ≡ bren (λ x → ρ₂ (ρ₁ x)) t
  bren-comp _  _  (bvar _)   = refl
  bren-comp ρ₂ ρ₁ (blam b)   =
    trans (cong blam (bren-comp (liftRen ρ₂) (liftRen ρ₁) b))
          (cong blam (bren-ext (liftRen-comp ρ₂ ρ₁) b))
  bren-comp ρ₂ ρ₁ (bapp f a) =
    trans (cong (λ z → bapp z (bren ρ₂ (bren ρ₁ a))) (bren-comp ρ₂ ρ₁ f))
          (cong (bapp _) (bren-comp ρ₂ ρ₁ a))
  bren-comp _  _  bze        = refl
  bren-comp ρ₂ ρ₁ (bsu t)    = cong bsu (bren-comp ρ₂ ρ₁ t)
  bren-comp ρ₂ ρ₁ (bwrite t) = cong bwrite (bren-comp ρ₂ ρ₁ t)

  liftRen-liftSub : ∀ {l m n} (ρ : Fin m → Fin n) (σ : Fin l → BTm m) (x : Fin (suc l)) →
                    bren (liftRen ρ) (liftSub σ x) ≡ liftSub (λ y → bren ρ (σ y)) x
  liftRen-liftSub _ _ zero    = refl
  liftRen-liftSub ρ σ (suc x) =
    trans (bren-comp (liftRen ρ) suc (σ x))
          (sym (bren-comp suc ρ (σ x)))

  bren-bsub : ∀ {l m n} (ρ : Fin m → Fin n) (σ : Fin l → BTm m) (t : BTm l) →
              bren ρ (bsub σ t) ≡ bsub (λ x → bren ρ (σ x)) t
  bren-bsub _ _ (bvar _)   = refl
  bren-bsub ρ σ (blam b)   =
    trans (cong blam (bren-bsub (liftRen ρ) (liftSub σ) b))
          (cong blam (bsub-ext (liftRen-liftSub ρ σ) b))
  bren-bsub ρ σ (bapp f a) =
    trans (cong (λ z → bapp z (bren ρ (bsub σ a))) (bren-bsub ρ σ f))
          (cong (bapp _) (bren-bsub ρ σ a))
  bren-bsub _ _ bze        = refl
  bren-bsub ρ σ (bsu t)    = cong bsu (bren-bsub ρ σ t)
  bren-bsub ρ σ (bwrite t) = cong bwrite (bren-bsub ρ σ t)

  liftSub-liftRen : ∀ {l m n} (σ : Fin m → BTm n) (ρ : Fin l → Fin m) (x : Fin (suc l)) →
                    liftSub σ (liftRen ρ x) ≡ liftSub (λ y → σ (ρ y)) x
  liftSub-liftRen _ _ zero    = refl
  liftSub-liftRen _ _ (suc _) = refl

  bsub-bren : ∀ {l m n} (σ : Fin m → BTm n) (ρ : Fin l → Fin m) (t : BTm l) →
              bsub σ (bren ρ t) ≡ bsub (λ x → σ (ρ x)) t
  bsub-bren _ _ (bvar _)   = refl
  bsub-bren σ ρ (blam b)   =
    trans (cong blam (bsub-bren (liftSub σ) (liftRen ρ) b))
          (cong blam (bsub-ext (liftSub-liftRen σ ρ) b))
  bsub-bren σ ρ (bapp f a) =
    trans (cong (λ z → bapp z (bsub σ (bren ρ a))) (bsub-bren σ ρ f))
          (cong (bapp _) (bsub-bren σ ρ a))
  bsub-bren _ _ bze        = refl
  bsub-bren σ ρ (bsu t)    = cong bsu (bsub-bren σ ρ t)
  bsub-bren σ ρ (bwrite t) = cong bwrite (bsub-bren σ ρ t)

  liftSub-comp : ∀ {l m n} (τ : Fin m → BTm n) (σ : Fin l → BTm m) (x : Fin (suc l)) →
                 bsub (liftSub τ) (liftSub σ x) ≡ liftSub (λ y → bsub τ (σ y)) x
  liftSub-comp _ _ zero    = refl
  liftSub-comp τ σ (suc x) =
    trans (bsub-bren (liftSub τ) suc (σ x))
          (sym (bren-bsub suc τ (σ x)))

  bsub-comp : ∀ {l m n} (τ : Fin m → BTm n) (σ : Fin l → BTm m) (t : BTm l) →
              bsub τ (bsub σ t) ≡ bsub (λ x → bsub τ (σ x)) t
  bsub-comp _ _ (bvar _)   = refl
  bsub-comp τ σ (blam b)   =
    trans (cong blam (bsub-comp (liftSub τ) (liftSub σ) b))
          (cong blam (bsub-ext (liftSub-comp τ σ) b))
  bsub-comp τ σ (bapp f a) =
    trans (cong (λ z → bapp z (bsub τ (bsub σ a))) (bsub-comp τ σ f))
          (cong (bapp _) (bsub-comp τ σ a))
  bsub-comp _ _ bze        = refl
  bsub-comp τ σ (bsu t)    = cong bsu (bsub-comp τ σ t)
  bsub-comp τ σ (bwrite t) = cong bwrite (bsub-comp τ σ t)

  binst-liftSub : ∀ {m} (σ : Fin m → BTm 0) (body : BTm (suc m)) (u : BTm 0) →
                  binst (bsub (liftSub σ) body) u ≡ bsub (consSub u σ) body
  binst-liftSub σ body u =
    trans (bsub-comp (consSub u bvar) (liftSub σ) body)
          (bsub-ext step body)
    where
    step : ∀ x → bsub (consSub u bvar) (liftSub σ x) ≡ consSub u σ x
    step zero    = refl
    step (suc x) = trans (bsub-bren (consSub u bvar) suc (σ x)) (bsub-id (σ x))

------------------------------------------------------------------------
-- Small-step call-by-value specification (`CBVSys`) and capability.
------------------------------------------------------------------------

-- `nothing`: one-shot capability handle is available.
-- `just r`:  one-shot capability handle is spent (report `r` recorded).
CapState : Set
CapState = Maybe ℕ

natTm : ℕ → BTm 0
natTm zero    = bze
natTm (suc k) = bsu (natTm k)

data IsNatVal : BTm 0 → Set where
  invZe : IsNatVal bze
  invSu : ∀ {v} → IsNatVal v → IsNatVal (bsu v)

data IsVal : BTm 0 → Set where
  ivLam : ∀ {body} → IsVal (blam body)
  ivNat : ∀ {v} → IsNatVal v → IsVal v

natTm-isNatVal : ∀ k → IsNatVal (natTm k)
natTm-isNatVal zero    = invZe
natTm-isNatVal (suc k) = invSu (natTm-isNatVal k)

natValToℕ : ∀ {v} → IsNatVal v → ℕ
natValToℕ invZe      = zero
natValToℕ (invSu nv) = suc (natValToℕ nv)

natValToℕ-natTm : ∀ k → natValToℕ (natTm-isNatVal k) ≡ k
natValToℕ-natTm zero    = refl
natValToℕ-natTm (suc k) = cong suc (natValToℕ-natTm k)

isNatVal-unique : ∀ {v} (n₁ n₂ : IsNatVal v) → natValToℕ n₁ ≡ natValToℕ n₂
isNatVal-unique invZe       invZe       = refl
isNatVal-unique (invSu n₁)  (invSu n₂)  = cong suc (isNatVal-unique n₁ n₂)

CBVState : Set
CBVState = BTm 0 × CapState

data CBVStep : CBVState → CBVState → Set where
  hsBeta   : ∀ {body v cap} → IsVal v →
             CBVStep (bapp (blam body) v , cap) (binst body v , cap)
  hsWrite  : ∀ {v} (nv : IsNatVal v) →
             CBVStep (bwrite v , nothing) (bsu v , just (natValToℕ nv))
  hsAppL   : ∀ {f f′ a cap cap′} →
             CBVStep (f , cap) (f′ , cap′) →
             CBVStep (bapp f a , cap) (bapp f′ a , cap′)
  hsAppR   : ∀ {f a a′ cap cap′} → IsVal f →
             CBVStep (a , cap) (a′ , cap′) →
             CBVStep (bapp f a , cap) (bapp f a′ , cap′)
  hsSu     : ∀ {t t′ cap cap′} →
             CBVStep (t , cap) (t′ , cap′) →
             CBVStep (bsu t , cap) (bsu t′ , cap′)
  hsWriteE : ∀ {t t′ cap cap′} →
             CBVStep (t , cap) (t′ , cap′) →
             CBVStep (bwrite t , cap) (bwrite t′ , cap′)

CBVSys : Sys
CBVSys = mkSys CBVState CBVStep

val-no-step : ∀ {v cap s′} → IsVal v → CBVStep (v , cap) s′ → ⊥
val-no-step ivLam              ()
val-no-step (ivNat invZe)      ()
val-no-step (ivNat (invSu nv)) (hsSu st) = val-no-step (ivNat nv) st

cbvStep-det : ∀ {s s₁ s₂} → CBVStep s s₁ → CBVStep s s₂ → s₁ ≡ s₂
cbvStep-det (hsBeta _)      (hsBeta _)      = refl
cbvStep-det (hsBeta _)      (hsAppL st₂)    = ⊥-elim (val-no-step ivLam st₂)
cbvStep-det (hsBeta v₁)     (hsAppR _ st₂)  = ⊥-elim (val-no-step v₁ st₂)
cbvStep-det (hsAppL st₁)    (hsBeta _)      = ⊥-elim (val-no-step ivLam st₁)
cbvStep-det (hsAppR _ st₁)  (hsBeta v₂)     = ⊥-elim (val-no-step v₂ st₁)
cbvStep-det (hsAppL st₁)    (hsAppL st₂)    =
  let eq = cbvStep-det st₁ st₂
  in trans (cong (λ z → bapp (proj₁ z) _ , proj₂ z) eq) refl
cbvStep-det (hsAppL st₁)    (hsAppR vf₂ _)  = ⊥-elim (val-no-step vf₂ st₁)
cbvStep-det (hsAppR vf₁ _)  (hsAppL st₂)    = ⊥-elim (val-no-step vf₁ st₂)
cbvStep-det (hsAppR _ st₁)  (hsAppR _ st₂)  =
  let eq = cbvStep-det st₁ st₂
  in cong (λ z → bapp _ (proj₁ z) , proj₂ z) eq
cbvStep-det (hsSu st₁)      (hsSu st₂)      =
  let eq = cbvStep-det st₁ st₂
  in cong (λ z → bsu (proj₁ z) , proj₂ z) eq
cbvStep-det (hsWrite nv₁)   (hsWrite nv₂)   =
  cong (λ r → bsu _ , just r) (isNatVal-unique nv₁ nv₂)
cbvStep-det (hsWrite nv₁)   (hsWriteE st₂)  = ⊥-elim (val-no-step (ivNat nv₁) st₂)
cbvStep-det (hsWriteE st₁)  (hsWrite nv₂)   = ⊥-elim (val-no-step (ivNat nv₂) st₁)
cbvStep-det (hsWriteE st₁)  (hsWriteE st₂)  =
  let eq = cbvStep-det st₁ st₂
  in cong (λ z → bwrite (proj₁ z) , proj₂ z) eq

-- One-shot capability specification on `CBVSys`.
CapIsSpent : CapState → Set
CapIsSpent nothing  = ⊥
CapIsSpent (just _) = ⊤

CapSpent : CBVState → Set
CapSpent s = CapIsSpent (proj₂ s)

StepUsesCap : ∀ {s₁ s₂} → CBVStep s₁ s₂ → Set
StepUsesCap (hsBeta _)   = ⊥
StepUsesCap (hsWrite _)  = ⊤
StepUsesCap (hsAppL st)  = StepUsesCap st
StepUsesCap (hsAppR _ s) = StepUsesCap s
StepUsesCap (hsSu st)    = StepUsesCap st
StepUsesCap (hsWriteE s) = StepUsesCap s

cbvOneShotCap : OneShotCap CBVSys
cbvOneShotCap = mkOneShotCap CapSpent StepUsesCap spend mono noreuse
  where
  spend : ∀ {s₁ s₂} (st : CBVStep s₁ s₂) → StepUsesCap st → CapSpent s₂
  spend (hsWrite _)  _ = tt
  spend (hsAppL st)  u = spend st u
  spend (hsAppR _ s) u = spend s u
  spend (hsSu st)    u = spend st u
  spend (hsWriteE s) u = spend s u

  mono : ∀ {s₁ s₂} → CapSpent s₁ → CBVStep s₁ s₂ → CapSpent s₂
  mono sp (hsBeta _)   = sp
  mono () (hsWrite _)
  mono sp (hsAppL st)  = mono sp st
  mono sp (hsAppR _ s) = mono sp s
  mono sp (hsSu st)    = mono sp st
  mono sp (hsWriteE s) = mono sp s

  noreuse : ∀ {s₁ s₂} (st : CBVStep s₁ s₂) → CapSpent s₁ → StepUsesCap st → ⊥
  noreuse (hsBeta _)   _  ()
  noreuse (hsWrite _)  () _
  noreuse (hsAppL st)  sp u = noreuse st sp u
  noreuse (hsAppR _ s) sp u = noreuse s sp u
  noreuse (hsSu st)    sp u = noreuse st sp u
  noreuse (hsWriteE s) sp u = noreuse s sp u

------------------------------------------------------------------------
-- Shared stuckness propagation helper for evaluation frames.
------------------------------------------------------------------------

private
  StuckAt : CapState → BTm 0 → Set
  StuckAt cap t = ¬ IsVal t × (∀ {s′} → CBVStep (t , cap) s′ → ⊥)

  natTm≢blam : ∀ k {b} → natTm k ≡ blam b → ⊥
  natTm≢blam zero    ()
  natTm≢blam (suc _) ()

  stuck-suLam : ∀ {body} cap → StuckAt cap (bsu (blam body))
  stuck-suLam _ =
    (λ { (ivNat (invSu ())) })
    , (λ { (hsSu ()) })

  stuck-appNat : ∀ k {v} → IsVal v → ∀ cap → StuckAt cap (bapp (natTm k) v)
  stuck-appNat zero vv _ =
    (λ { (ivNat ()) })
    , (λ { (hsAppL ())
         ; (hsAppR _ st) → val-no-step vv st })
  stuck-appNat (suc k) vv _ =
    (λ { (ivNat ()) })
    , (λ { (hsAppL st)   → val-no-step (ivNat (invSu (natTm-isNatVal k))) st
         ; (hsAppR _ st) → val-no-step vv st })

  stuck-spentWrite : ∀ k r → StuckAt (just r) (bwrite (natTm k))
  stuck-spentWrite k _ =
    (λ { (ivNat ()) })
    , (λ { (hsWriteE st) → val-no-step (ivNat (natTm-isNatVal k)) st })

  stuck-writeLam : ∀ {body} cap → StuckAt cap (bwrite (blam body))
  stuck-writeLam _ =
    (λ { (ivNat ()) })
    , (λ { (hsWrite ())
         ; (hsWriteE ()) })

  stuck-wrapAppL : ∀ {t cap} (a : BTm 0) → StuckAt cap t → StuckAt cap (bapp t a)
  stuck-wrapAppL _ (nv , ns) =
    (λ { (ivNat ()) })
    , (λ { (hsBeta _)    → nv ivLam
         ; (hsAppL st)   → ns st
         ; (hsAppR vf _) → nv vf })

  stuck-wrapAppR : ∀ {f t cap} → IsVal f → StuckAt cap t → StuckAt cap (bapp f t)
  stuck-wrapAppR vf (nv , ns) =
    (λ { (ivNat ()) })
    , (λ { (hsBeta vt)   → nv vt
         ; (hsAppL st)   → val-no-step vf st
         ; (hsAppR _ st) → ns st })

  stuck-wrapSu : ∀ {t cap} → StuckAt cap t → StuckAt cap (bsu t)
  stuck-wrapSu (nv , ns) =
    (λ { (ivNat (invSu nvt)) → nv (ivNat nvt) })
    , (λ { (hsSu st) → ns st })

  stuck-wrapWrite : ∀ {t cap} → StuckAt cap t → StuckAt cap (bwrite t)
  stuck-wrapWrite (nv , ns) =
    (λ { (ivNat ()) })
    , (λ { (hsWrite nvt) → nv (ivNat nvt)
         ; (hsWriteE st) → ns st })

------------------------------------------------------------------------
-- `CEKSys`: closures, lexical environments, and continuation frames.
------------------------------------------------------------------------

data CVal : Set
data CEnv : ℕ → Set

data CVal where
  cvNat  : ℕ → CVal
  cvClos : ∀ {m} → BTm (suc m) → CEnv m → CVal

data CEnv where
  cnil  : CEnv zero
  ccons : ∀ {m} → CVal → CEnv m → CEnv (suc m)

lookupCEnv : ∀ {m} → CEnv m → Fin m → CVal
lookupCEnv (ccons v _)   zero    = v
lookupCEnv (ccons _ env) (suc x) = lookupCEnv env x

reifyVal : CVal → BTm 0
reifyEnv : ∀ {m} → CEnv m → Fin m → BTm 0

reifyVal (cvNat k)         = natTm k
reifyVal (cvClos body env) = blam (bsub (liftSub (reifyEnv env)) body)

reifyEnv (ccons v _)   zero    = reifyVal v
reifyEnv (ccons _ env) (suc x) = reifyEnv env x

reifyTerm : ∀ {m} → BTm m → CEnv m → BTm 0
reifyTerm t env = bsub (reifyEnv env) t

reifyVal-isVal : ∀ (v : CVal) → IsVal (reifyVal v)
reifyVal-isVal (cvNat k)    = ivNat (natTm-isNatVal k)
reifyVal-isVal (cvClos _ _) = ivLam

private
  reifyVal-lookup : ∀ {m} (env : CEnv m) (x : Fin m) →
                    reifyVal (lookupCEnv env x) ≡ reifyEnv env x
  reifyVal-lookup (ccons _ _)   zero    = refl
  reifyVal-lookup (ccons _ env) (suc x) = reifyVal-lookup env x

  reifyTerm-cnil : ∀ (t : BTm 0) → reifyTerm t cnil ≡ t
  reifyTerm-cnil t = trans (bsub-ext (λ ()) t) (bsub-id t)

  binst-reifyEnv : ∀ {m} (cenv : CEnv m) (body : BTm (suc m)) (vArg : CVal) →
                   binst (bsub (liftSub (reifyEnv cenv)) body) (reifyVal vArg)
                   ≡ reifyTerm body (ccons vArg cenv)
  binst-reifyEnv cenv body vArg =
    trans (binst-liftSub (reifyEnv cenv) body (reifyVal vArg))
          (bsub-ext (λ { zero → refl ; (suc _) → refl }) body)

data Frame : Set where
  fAppL  : ∀ {n} → BTm n → CEnv n → Frame
  fAppR  : CVal → Frame
  fSu    : Frame
  fWrite : Frame

plugFrame : Frame → BTm 0 → BTm 0
plugFrame (fAppL a env) t = bapp t (reifyTerm a env)
plugFrame (fAppR vf)    t = bapp (reifyVal vf) t
plugFrame fSu           t = bsu t
plugFrame fWrite        t = bwrite t

plugKont : List Frame → BTm 0 → BTm 0
plugKont []      t = t
plugKont (F ∷ K) t = plugKont K (plugFrame F t)

private
  plugKont-step : ∀ (K : List Frame) {t t′ cap cap′} →
                  CBVStep (t , cap) (t′ , cap′) →
                  CBVStep (plugKont K t , cap) (plugKont K t′ , cap′)
  plugKont-step []               st = st
  plugKont-step (fAppL _ _ ∷ K)  st = plugKont-step K (hsAppL st)
  plugKont-step (fAppR vf  ∷ K)  st = plugKont-step K (hsAppR (reifyVal-isVal vf) st)
  plugKont-step (fSu       ∷ K)  st = plugKont-step K (hsSu st)
  plugKont-step (fWrite    ∷ K)  st = plugKont-step K (hsWriteE st)

  plugKont-stuck : ∀ (K : List Frame) {t cap} →
                   StuckAt cap t → StuckAt cap (plugKont K t)
  plugKont-stuck []              st = st
  plugKont-stuck (fAppL a e ∷ K) st = plugKont-stuck K (stuck-wrapAppL (reifyTerm a e) st)
  plugKont-stuck (fAppR vf  ∷ K) st = plugKont-stuck K (stuck-wrapAppR (reifyVal-isVal vf) st)
  plugKont-stuck (fSu       ∷ K) st = plugKont-stuck K (stuck-wrapSu st)
  plugKont-stuck (fWrite    ∷ K) st = plugKont-stuck K (stuck-wrapWrite st)

data CEKState : Set where
  cekEval : ∀ {n} → BTm n → CEnv n → List Frame → CapState → CEKState
  cekRet  : CVal → List Frame → CapState → CEKState

reifyCEK : CEKState → CBVState
reifyCEK (cekEval t env K cap) = plugKont K (reifyTerm t env) , cap
reifyCEK (cekRet v K cap)      = plugKont K (reifyVal v) , cap

data CEKStep : CEKState → CEKState → Set where
  csVar       : ∀ {n} {x : Fin n} {env : CEnv n} {K cap} →
                CEKStep (cekEval (bvar x) env K cap) (cekRet (lookupCEnv env x) K cap)
  csZe        : ∀ {n} {env : CEnv n} {K cap} →
                CEKStep (cekEval bze env K cap) (cekRet (cvNat zero) K cap)
  csLam       : ∀ {n} {body : BTm (suc n)} {env : CEnv n} {K cap} →
                CEKStep (cekEval (blam body) env K cap) (cekRet (cvClos body env) K cap)
  csSuPush    : ∀ {n} {t : BTm n} {env : CEnv n} {K cap} →
                CEKStep (cekEval (bsu t) env K cap) (cekEval t env (fSu ∷ K) cap)
  csWritePush : ∀ {n} {t : BTm n} {env : CEnv n} {K cap} →
                CEKStep (cekEval (bwrite t) env K cap) (cekEval t env (fWrite ∷ K) cap)
  csAppPushL  : ∀ {n} {f a : BTm n} {env : CEnv n} {K cap} →
                CEKStep (cekEval (bapp f a) env K cap) (cekEval f env (fAppL a env ∷ K) cap)
  csSuPop     : ∀ {k K cap} →
                CEKStep (cekRet (cvNat k) (fSu ∷ K) cap) (cekRet (cvNat (suc k)) K cap)
  csAppSwitch : ∀ {n} {vf} {a : BTm n} {env : CEnv n} {K cap} →
                CEKStep (cekRet vf (fAppL a env ∷ K) cap) (cekEval a env (fAppR vf ∷ K) cap)
  csBeta      : ∀ {m} {vArg} {body : BTm (suc m)} {cenv : CEnv m} {K cap} →
                CEKStep (cekRet vArg (fAppR (cvClos body cenv) ∷ K) cap)
                        (cekEval body (ccons vArg cenv) K cap)
  csWrite     : ∀ {k K} →
                CEKStep (cekRet (cvNat k) (fWrite ∷ K) nothing)
                        (cekRet (cvNat (suc k)) K (just k))

CEKSys : Sys
CEKSys = mkSys CEKState CEKStep

-- Focused safe points of `CEKSys`: administrative search is finished;
-- either ready to fire the unique CBV redex or halted/stuck.
data CEKFocus : Set where
  cfDone       : CVal → CapState → CEKFocus
  cfBeta       : ∀ {m} → CVal → BTm (suc m) → CEnv m → List Frame → CapState → CEKFocus
  cfWrite      : ℕ → List Frame → CEKFocus
  cfSpentWrite : ℕ → List Frame → ℕ → CEKFocus
  cfStuckSu    : ∀ {m} → BTm (suc m) → CEnv m → List Frame → CapState → CEKFocus
  cfStuckApp   : CVal → ℕ → List Frame → CapState → CEKFocus
  cfStuckWrite : ∀ {m} → BTm (suc m) → CEnv m → List Frame → CapState → CEKFocus

embedCEKFocus : CEKFocus → CEKState
embedCEKFocus (cfDone v cap)                = cekRet v [] cap
embedCEKFocus (cfBeta vArg body env K cap)  = cekRet vArg (fAppR (cvClos body env) ∷ K) cap
embedCEKFocus (cfWrite k K)                 = cekRet (cvNat k) (fWrite ∷ K) nothing
embedCEKFocus (cfSpentWrite k K r)          = cekRet (cvNat k) (fWrite ∷ K) (just r)
embedCEKFocus (cfStuckSu body env K cap)    = cekRet (cvClos body env) (fSu ∷ K) cap
embedCEKFocus (cfStuckApp vArg k K cap)     = cekRet vArg (fAppR (cvNat k) ∷ K) cap
embedCEKFocus (cfStuckWrite body env K cap) = cekRet (cvClos body env) (fWrite ∷ K) cap

-- Measure bounding administrative CEK focusing steps.
tmWeight : ∀ {n} → BTm n → ℕ
tmWeight (bvar _)   = 1
tmWeight bze        = 1
tmWeight (blam _)   = 1
tmWeight (bsu t)    = suc (suc (tmWeight t))
tmWeight (bwrite t) = suc (tmWeight t)
tmWeight (bapp f a) = suc (suc (tmWeight f + tmWeight a))

frameWeight : Frame → ℕ
frameWeight fSu          = 1
frameWeight fWrite       = 0
frameWeight (fAppR _)    = 0
frameWeight (fAppL a _)  = suc (tmWeight a)

kontWeight : List Frame → ℕ
kontWeight []      = 0
kontWeight (F ∷ K) = frameWeight F + kontWeight K

cekAdminMeasure : CEKState → ℕ
cekAdminMeasure (cekEval t _ K _) = tmWeight t + kontWeight K
cekAdminMeasure (cekRet _ K _)    = kontWeight K

private
  suPush-lt : ∀ tw kw → tw + suc kw < suc (suc tw) + kw
  suPush-lt tw kw rewrite +-suc tw kw = s≤s ≤-refl

  appPush-lt : ∀ tf ta kw → tf + suc (ta + kw) < suc (suc (tf + ta)) + kw
  appPush-lt tf ta kw rewrite +-suc tf (ta + kw) | +-assoc tf ta kw = s≤s ≤-refl

  cekStepView :
    (s : CEKState) →
    Σ CEKFocus (λ cf → embedCEKFocus cf ≡ s)
    ⊎ Σ CEKState (λ s′ → CEKStep s s′ × reifyCEK s′ ≡ reifyCEK s × cekAdminMeasure s′ < cekAdminMeasure s)
  cekStepView (cekEval (bvar x) env K cap) =
    inj₂ (cekRet (lookupCEnv env x) K cap
         , csVar
         , cong (λ z → plugKont K z , cap) (reifyVal-lookup env x)
         , s≤s ≤-refl)
  cekStepView (cekEval bze env K cap) =
    inj₂ (cekRet (cvNat zero) K cap , csZe , refl , s≤s ≤-refl)
  cekStepView (cekEval (blam body) env K cap) =
    inj₂ (cekRet (cvClos body env) K cap , csLam , refl , s≤s ≤-refl)
  cekStepView (cekEval (bsu t) env K cap) =
    inj₂ (cekEval t env (fSu ∷ K) cap , csSuPush , refl , suPush-lt (tmWeight t) (kontWeight K))
  cekStepView (cekEval (bwrite t) env K cap) =
    inj₂ (cekEval t env (fWrite ∷ K) cap , csWritePush , refl , s≤s ≤-refl)
  cekStepView (cekEval (bapp f a) env K cap) =
    inj₂ (cekEval f env (fAppL a env ∷ K) cap
         , csAppPushL , refl
         , appPush-lt (tmWeight f) (tmWeight a) (kontWeight K))
  cekStepView (cekRet v [] cap) =
    inj₁ (cfDone v cap , refl)
  cekStepView (cekRet vf (fAppL a env ∷ K) cap) =
    inj₂ (cekEval a env (fAppR vf ∷ K) cap , csAppSwitch , refl , s≤s ≤-refl)
  cekStepView (cekRet vArg (fAppR (cvClos body env) ∷ K) cap) =
    inj₁ (cfBeta vArg body env K cap , refl)
  cekStepView (cekRet vArg (fAppR (cvNat k) ∷ K) cap) =
    inj₁ (cfStuckApp vArg k K cap , refl)
  cekStepView (cekRet (cvNat k) (fSu ∷ K) cap) =
    inj₂ (cekRet (cvNat (suc k)) K cap , csSuPop , refl , s≤s ≤-refl)
  cekStepView (cekRet (cvClos body env) (fSu ∷ K) cap) =
    inj₁ (cfStuckSu body env K cap , refl)
  cekStepView (cekRet (cvNat k) (fWrite ∷ K) nothing) =
    inj₁ (cfWrite k K , refl)
  cekStepView (cekRet (cvNat k) (fWrite ∷ K) (just r)) =
    inj₁ (cfSpentWrite k K r , refl)
  cekStepView (cekRet (cvClos body env) (fWrite ∷ K) cap) =
    inj₁ (cfStuckWrite body env K cap , refl)

  cekStepView-focus : ∀ (cf : CEKFocus) → cekStepView (embedCEKFocus cf) ≡ inj₁ (cf , refl)
  cekStepView-focus (cfDone _ _)            = refl
  cekStepView-focus (cfBeta _ _ _ _ _)      = refl
  cekStepView-focus (cfWrite _ _)           = refl
  cekStepView-focus (cfSpentWrite _ _ _)    = refl
  cekStepView-focus (cfStuckSu _ _ _ _)     = refl
  cekStepView-focus (cfStuckApp _ _ _ _)    = refl
  cekStepView-focus (cfStuckWrite _ _ _ _)  = refl

  noLtZero : ∀ {a b} → a < b → b ≤ zero → ⊥
  noLtZero () z≤n

  step≤ : ∀ {a b f} → a < b → b ≤ suc f → a ≤ f
  step≤ (s≤s le₁) (s≤s le₂) = ≤-trans le₁ le₂

  cekFocusFuel :
    (fuel : ℕ) (s : CEKState) → cekAdminMeasure s ≤ fuel →
    Σ CEKFocus (λ cf → Path CEKSys s (embedCEKFocus cf)
                     × reifyCEK (embedCEKFocus cf) ≡ reifyCEK s)
  cekFocusFuel zero s le with cekStepView s
  ... | inj₁ (cf , eq)             = cf , subst (Path CEKSys s) (sym eq) here , cong reifyCEK eq
  ... | inj₂ (_ , _ , _ , lt)      = ⊥-elim (noLtZero lt le)
  cekFocusFuel (suc f) s le with cekStepView s
  ... | inj₁ (cf , eq)             = cf , subst (Path CEKSys s) (sym eq) here , cong reifyCEK eq
  ... | inj₂ (s′ , st , eqR , lt)  =
    let cf , pRest , eqRest = cekFocusFuel f s′ (step≤ lt le)
    in cf , (st ∷ₚ pRest) , trans eqRest eqR

  cekFocusFuel-irrel :
    ∀ f₁ f₂ s (le₁ : cekAdminMeasure s ≤ f₁) (le₂ : cekAdminMeasure s ≤ f₂) →
    proj₁ (cekFocusFuel f₁ s le₁) ≡ proj₁ (cekFocusFuel f₂ s le₂)
    × pathLen (proj₁ (proj₂ (cekFocusFuel f₁ s le₁))) ≡ pathLen (proj₁ (proj₂ (cekFocusFuel f₂ s le₂)))
  cekFocusFuel-irrel zero zero s le₁ le₂ with cekStepView s
  ... | inj₁ (cf , eq)            = refl , cong (λ p → pathLen (subst (Path CEKSys s) (sym eq) p)) refl
  ... | inj₂ (_ , _ , _ , lt)     = ⊥-elim (noLtZero lt le₁)
  cekFocusFuel-irrel zero (suc _) s le₁ _ with cekStepView s
  ... | inj₁ (_ , _)              = refl , refl
  ... | inj₂ (_ , _ , _ , lt)     = ⊥-elim (noLtZero lt le₁)
  cekFocusFuel-irrel (suc _) zero s _ le₂ with cekStepView s
  ... | inj₁ (_ , _)              = refl , refl
  ... | inj₂ (_ , _ , _ , lt)     = ⊥-elim (noLtZero lt le₂)
  cekFocusFuel-irrel (suc f₁) (suc f₂) s le₁ le₂ with cekStepView s
  ... | inj₁ (_ , _)              = refl , refl
  ... | inj₂ (s′ , _ , _ , lt)    =
    let eqCf , eqLen = cekFocusFuel-irrel f₁ f₂ s′ (step≤ lt le₁) (step≤ lt le₂)
    in eqCf , cong suc eqLen

cekFocus : (s : CEKState) →
           Σ CEKFocus (λ cf → Path CEKSys s (embedCEKFocus cf)
                            × reifyCEK (embedCEKFocus cf) ≡ reifyCEK s)
cekFocus s = cekFocusFuel (cekAdminMeasure s) s ≤-refl

cekFocusTarget : CEKState → CEKFocus
cekFocusTarget s = proj₁ (cekFocus s)

cekFocusPath : (s : CEKState) → Path CEKSys s (embedCEKFocus (cekFocusTarget s))
cekFocusPath s = proj₁ (proj₂ (cekFocus s))

cekFocusSteps : CEKState → ℕ
cekFocusSteps s = pathLen (cekFocusPath s)

private
  cekFocusFuel-embed :
    ∀ f (cf : CEKFocus) (le : cekAdminMeasure (embedCEKFocus cf) ≤ f) →
    proj₁ (cekFocusFuel f (embedCEKFocus cf) le) ≡ cf
    × pathLen (proj₁ (proj₂ (cekFocusFuel f (embedCEKFocus cf) le))) ≡ zero
  cekFocusFuel-embed zero cf _ with cekStepView (embedCEKFocus cf) | cekStepView-focus cf
  ... | ._ | refl = refl , refl
  cekFocusFuel-embed (suc _) cf _ with cekStepView (embedCEKFocus cf) | cekStepView-focus cf
  ... | ._ | refl = refl , refl

  cekFocus-embed : ∀ (cf : CEKFocus) →
                   cekFocusTarget (embedCEKFocus cf) ≡ cf
                   × cekFocusSteps (embedCEKFocus cf) ≡ zero
  cekFocus-embed cf = cekFocusFuel-embed (cekAdminMeasure (embedCEKFocus cf)) cf ≤-refl

record CEKApexStep (cf₁ cf₂ : CEKFocus) : Set where
  constructor mkCEKApexStep
  field
    cSteps : Path⁺ CEKSys (embedCEKFocus cf₁) (embedCEKFocus cf₂)
    hStep  : CBVStep (reifyCEK (embedCEKFocus cf₁)) (reifyCEK (embedCEKFocus cf₂))

cekSpan : Span CEKSys CBVSys
cekSpan = mkSpan
  (mkSys CEKFocus CEKApexStep)
  (mkMor embedCEKFocus (λ st → path⁺⇒path (CEKApexStep.cSteps st)))
  (mkMor (λ cf → reifyCEK (embedCEKFocus cf)) (λ st → oneStep (CEKApexStep.hStep st)))

cek-observable : Observable cekSpan
cek-observable s = cekFocusTarget s , cekFocusPath s

cek-enter : Enter cekSpan
cek-enter (t , cap) =
  let s₀             = cekEval t cnil [] cap
      cf , _ , eqR   = cekFocus s₀
  in cf , trans eqR (cong (λ z → z , cap) (reifyTerm-cnil t))

cek-complete : Complete cekSpan
cek-complete {o₁ = cfDone v _} hst =
  ⊥-elim (val-no-step (reifyVal-isVal v) hst)
cek-complete {o₁ = cfStuckSu _ _ K _} hst =
  ⊥-elim (proj₂ (plugKont-stuck K (stuck-suLam _)) hst)
cek-complete {o₁ = cfStuckApp vArg k K _} hst =
  ⊥-elim (proj₂ (plugKont-stuck K (stuck-appNat k (reifyVal-isVal vArg) _)) hst)
cek-complete {o₁ = cfSpentWrite k K r} hst =
  ⊥-elim (proj₂ (plugKont-stuck K (stuck-spentWrite k r)) hst)
cek-complete {o₁ = cfStuckWrite _ _ K _} hst =
  ⊥-elim (proj₂ (plugKont-stuck K (stuck-writeLam _)) hst)
cek-complete {o₁ = cfBeta vArg body cenv K cap} hst =
  let s′             = cekEval body (ccons vArg cenv) K cap
      cf₂ , pF , eqR = cekFocus s′
      hst₀           = plugKont-step K (hsBeta (reifyVal-isVal vArg))
      eqBeta         = cong (λ z → plugKont K z , cap)
                            (binst-reifyEnv cenv body vArg)
      hst′           = subst (CBVStep (reifyCEK (embedCEKFocus (cfBeta vArg body cenv K cap))))
                             (trans eqBeta (sym eqR)) hst₀
  in cf₂ , oneStep (mkCEKApexStep (csBeta ∷⁺ pF) hst′) , cbvStep-det hst′ hst
cek-complete {o₁ = cfWrite k K} hst =
  let s′             = cekRet (cvNat (suc k)) K (just k)
      cf₂ , pF , eqR = cekFocus s′
      hst₀           = plugKont-step K (hsWrite (natTm-isNatVal k))
      eqWr           = cong (λ r → plugKont K (bsu (natTm k)) , just r)
                            (natValToℕ-natTm k)
      hst′           = subst (CBVStep (reifyCEK (embedCEKFocus (cfWrite k K))))
                             (trans eqWr (sym eqR)) hst₀
  in cf₂ , oneStep (mkCEKApexStep (csWrite ∷⁺ pF) hst′) , cbvStep-det hst′ hst

-- Ranked `WeakSim` on `CEKSys`: administrative steps decrease
-- `cekFocusSteps` via `wsStut`; `csBeta` and `csWrite` advance the apex
-- via `wsProg`.
private
  cekAdminStep-focus :
    ∀ {s s′} (st : CEKStep s s′) →
    (Σ CEKFocus (λ cf₂ → CEKApexStep (cekFocusTarget s) cf₂ × cekFocusTarget s′ ≡ cf₂))
    ⊎ (cekFocusTarget s′ ≡ cekFocusTarget s × cekFocusSteps s′ < cekFocusSteps s)
  cekAdminStep-focus {s} {s′} csVar =
    let eqCf , eqLen = cekFocusFuel-irrel _ _ s′ (step≤ (s≤s ≤-refl) ≤-refl) ≤-refl
    in inj₂ (sym eqCf , subst (cekFocusSteps s′ <_) (cong suc (sym eqLen)) (s≤s ≤-refl))
  cekAdminStep-focus {s} {s′} csZe =
    let eqCf , eqLen = cekFocusFuel-irrel _ _ s′ (step≤ (s≤s ≤-refl) ≤-refl) ≤-refl
    in inj₂ (sym eqCf , subst (cekFocusSteps s′ <_) (cong suc (sym eqLen)) (s≤s ≤-refl))
  cekAdminStep-focus {s} {s′} csLam =
    let eqCf , eqLen = cekFocusFuel-irrel _ _ s′ (step≤ (s≤s ≤-refl) ≤-refl) ≤-refl
    in inj₂ (sym eqCf , subst (cekFocusSteps s′ <_) (cong suc (sym eqLen)) (s≤s ≤-refl))
  cekAdminStep-focus {s = cekEval (bsu t) _ K _} {s′} csSuPush =
    let eqCf , eqLen = cekFocusFuel-irrel _ _ s′ (step≤ (suPush-lt (tmWeight t) (kontWeight K)) ≤-refl) ≤-refl
    in inj₂ (sym eqCf , subst (cekFocusSteps s′ <_) (cong suc (sym eqLen)) (s≤s ≤-refl))
  cekAdminStep-focus {s} {s′} csWritePush =
    let eqCf , eqLen = cekFocusFuel-irrel _ _ s′ (step≤ (s≤s ≤-refl) ≤-refl) ≤-refl
    in inj₂ (sym eqCf , subst (cekFocusSteps s′ <_) (cong suc (sym eqLen)) (s≤s ≤-refl))
  cekAdminStep-focus {s = cekEval (bapp fn a) _ K _} {s′} csAppPushL =
    let eqCf , eqLen = cekFocusFuel-irrel _ _ s′ (step≤ (appPush-lt (tmWeight fn) (tmWeight a) (kontWeight K)) ≤-refl) ≤-refl
    in inj₂ (sym eqCf , subst (cekFocusSteps s′ <_) (cong suc (sym eqLen)) (s≤s ≤-refl))
  cekAdminStep-focus {s} {s′} csSuPop =
    let eqCf , eqLen = cekFocusFuel-irrel _ _ s′ (step≤ (s≤s ≤-refl) ≤-refl) ≤-refl
    in inj₂ (sym eqCf , subst (cekFocusSteps s′ <_) (cong suc (sym eqLen)) (s≤s ≤-refl))
  cekAdminStep-focus {s} {s′} csAppSwitch =
    let eqCf , eqLen = cekFocusFuel-irrel _ _ s′ (step≤ (s≤s ≤-refl) ≤-refl) ≤-refl
    in inj₂ (sym eqCf , subst (cekFocusSteps s′ <_) (cong suc (sym eqLen)) (s≤s ≤-refl))
  cekAdminStep-focus {s = cekRet vArg (fAppR (cvClos body cenv) ∷ K) cap} {s′} csBeta =
    let cf₁          = cfBeta vArg body cenv K cap
        eqT₁         = proj₁ (cekFocus-embed cf₁)
        cf₂ , pF , eqR = cekFocus s′
        hst₀         = plugKont-step K (hsBeta (reifyVal-isVal vArg))
        eqBeta       = cong (λ z → plugKont K z , cap)
                            (binst-reifyEnv cenv body vArg)
        hst′         = subst (CBVStep (reifyCEK (embedCEKFocus cf₁)))
                             (trans eqBeta (sym eqR)) hst₀
        apStep       = subst (λ z → CEKApexStep z cf₂) (sym eqT₁)
                             (mkCEKApexStep (csBeta ∷⁺ pF) hst′)
    in inj₁ (cf₂ , apStep , refl)
  cekAdminStep-focus {s = cekRet (cvNat k) (fWrite ∷ K) nothing} {s′} csWrite =
    let cf₁          = cfWrite k K
        eqT₁         = proj₁ (cekFocus-embed cf₁)
        cf₂ , pF , eqR = cekFocus s′
        hst₀         = plugKont-step K (hsWrite (natTm-isNatVal k))
        eqWr         = cong (λ r → plugKont K (bsu (natTm k)) , just r)
                            (natValToℕ-natTm k)
        hst′         = subst (CBVStep (reifyCEK (embedCEKFocus cf₁)))
                             (trans eqWr (sym eqR)) hst₀
        apStep       = subst (λ z → CEKApexStep z cf₂) (sym eqT₁)
                             (mkCEKApexStep (csWrite ∷⁺ pF) hst′)
    in inj₁ (cf₂ , apStep , refl)

cek-weakSim : WeakSim cekSpan
cek-weakSim = mkWeakSim
  (λ s cf → cekFocusTarget s ≡ cf)
  (λ {s} _ → cekFocusSteps s)
  (λ cf → proj₁ (cekFocus-embed cf))
  (λ cf → proj₂ (cekFocus-embed cf))
  (λ { {s} refl → cekFocusPath s })
  (λ { refl → ≤-refl })
  step
  where
  step : ∀ {s₁ s₂ cf₁} (r₁ : cekFocusTarget s₁ ≡ cf₁) → CEKStep s₁ s₂ →
         WeakStep cekSpan (λ s cf → cekFocusTarget s ≡ cf) (λ {s} _ → cekFocusSteps s) cf₁ r₁ s₂
  step refl st with cekAdminStep-focus st
  ... | inj₁ (cf₂ , ap , eq₂) = wsProg {o₂ = cf₂} (oneStep⁺ ap) eq₂
  ... | inj₂ (eq₂ , lt)       = wsStut eq₂ lt

cek-reflectsReach : ReflectsReach cekSpan
cek-reflectsReach {o₁} {o₂} pc =
  let cf′ , pAp , eqT = weakPath cekSpan cek-weakSim {o₁ = o₁} pc
      eqCf            = trans (sym (proj₁ (cekFocus-embed o₂))) eqT
  in subst (Path (Span.Apex cekSpan) o₁) (sym eqCf) pAp

cek-fullImpl : FullImpl cekSpan
cek-fullImpl = mkFullImpl cek-reflectsReach cek-observable cek-enter cek-complete

------------------------------------------------------------------------
-- `SubstZipSys`: closed-term zipper, eager `binst`, and two-phase latches.
------------------------------------------------------------------------

data ZVal : Set where
  zvNat : ℕ → ZVal
  zvLam : BTm 1 → ZVal

zvToTm : ZVal → BTm 0
zvToTm (zvNat k)    = natTm k
zvToTm (zvLam body) = blam body

zvToTm-isVal : ∀ (v : ZVal) → IsVal (zvToTm v)
zvToTm-isVal (zvNat k) = ivNat (natTm-isNatVal k)
zvToTm-isVal (zvLam _) = ivLam

data ZFrame : Set where
  zfAppL  : BTm 0 → ZFrame
  zfAppR  : ZVal → ZFrame
  zfSu    : ZFrame
  zfWrite : ZFrame

plugZFrame : ZFrame → BTm 0 → BTm 0
plugZFrame (zfAppL a)  t = bapp t a
plugZFrame (zfAppR vf) t = bapp (zvToTm vf) t
plugZFrame zfSu        t = bsu t
plugZFrame zfWrite     t = bwrite t

plugZip : List ZFrame → BTm 0 → BTm 0
plugZip []      t = t
plugZip (F ∷ Z) t = plugZip Z (plugZFrame F t)

private
  plugZip-step : ∀ (Z : List ZFrame) {t t′ cap cap′} →
                 CBVStep (t , cap) (t′ , cap′) →
                 CBVStep (plugZip Z t , cap) (plugZip Z t′ , cap′)
  plugZip-step []              st = st
  plugZip-step (zfAppL _  ∷ Z) st = plugZip-step Z (hsAppL st)
  plugZip-step (zfAppR vf ∷ Z) st = plugZip-step Z (hsAppR (zvToTm-isVal vf) st)
  plugZip-step (zfSu      ∷ Z) st = plugZip-step Z (hsSu st)
  plugZip-step (zfWrite   ∷ Z) st = plugZip-step Z (hsWriteE st)

  plugZip-stuck : ∀ (Z : List ZFrame) {t cap} →
                  StuckAt cap t → StuckAt cap (plugZip Z t)
  plugZip-stuck []              st = st
  plugZip-stuck (zfAppL a  ∷ Z) st = plugZip-stuck Z (stuck-wrapAppL a st)
  plugZip-stuck (zfAppR vf ∷ Z) st = plugZip-stuck Z (stuck-wrapAppR (zvToTm-isVal vf) st)
  plugZip-stuck (zfSu      ∷ Z) st = plugZip-stuck Z (stuck-wrapSu st)
  plugZip-stuck (zfWrite   ∷ Z) st = plugZip-stuck Z (stuck-wrapWrite st)

data SZState : Set where
  szEval       : BTm 0 → List ZFrame → CapState → SZState
  szRet        : ZVal → List ZFrame → CapState → SZState
  szBetaLatch  : BTm 1 → ZVal → List ZFrame → CapState → SZState
  szWriteLatch : ℕ → List ZFrame → SZState

reifySZ : SZState → CBVState
reifySZ (szEval t Z cap)             = plugZip Z t , cap
reifySZ (szRet v Z cap)              = plugZip Z (zvToTm v) , cap
reifySZ (szBetaLatch body vArg Z cp) = plugZip Z (binst body (zvToTm vArg)) , cp
reifySZ (szWriteLatch k Z)           = plugZip Z (natTm (suc k)) , just k

data SZStep : SZState → SZState → Set where
  szZe          : ∀ {Z cap} →
                  SZStep (szEval bze Z cap) (szRet (zvNat zero) Z cap)
  szLam         : ∀ {body Z cap} →
                  SZStep (szEval (blam body) Z cap) (szRet (zvLam body) Z cap)
  szSuPush      : ∀ {t Z cap} →
                  SZStep (szEval (bsu t) Z cap) (szEval t (zfSu ∷ Z) cap)
  szWritePush   : ∀ {t Z cap} →
                  SZStep (szEval (bwrite t) Z cap) (szEval t (zfWrite ∷ Z) cap)
  szAppPushL    : ∀ {f a Z cap} →
                  SZStep (szEval (bapp f a) Z cap) (szEval f (zfAppL a ∷ Z) cap)
  szSuPop       : ∀ {k Z cap} →
                  SZStep (szRet (zvNat k) (zfSu ∷ Z) cap) (szRet (zvNat (suc k)) Z cap)
  szAppSwitch   : ∀ {vf a Z cap} →
                  SZStep (szRet vf (zfAppL a ∷ Z) cap) (szEval a (zfAppR vf ∷ Z) cap)
  szBetaCommit  : ∀ {body vArg Z cap} →
                  SZStep (szBetaLatch body vArg Z cap) (szEval (binst body (zvToTm vArg)) Z cap)
  szWriteCommit : ∀ {k Z} →
                  SZStep (szWriteLatch k Z) (szRet (zvNat (suc k)) Z (just k))
  szBetaFetch   : ∀ {vArg body Z cap} →
                  SZStep (szRet vArg (zfAppR (zvLam body) ∷ Z) cap)
                         (szBetaLatch body vArg Z cap)
  szWriteFetch  : ∀ {k Z} →
                  SZStep (szRet (zvNat k) (zfWrite ∷ Z) nothing)
                         (szWriteLatch k Z)

SubstZipSys : Sys
SubstZipSys = mkSys SZState SZStep

data SZFocus : Set where
  sfDone       : ZVal → CapState → SZFocus
  sfBeta       : ZVal → BTm 1 → List ZFrame → CapState → SZFocus
  sfWrite      : ℕ → List ZFrame → SZFocus
  sfSpentWrite : ℕ → List ZFrame → ℕ → SZFocus
  sfStuckSu    : BTm 1 → List ZFrame → CapState → SZFocus
  sfStuckApp   : ZVal → ℕ → List ZFrame → CapState → SZFocus
  sfStuckWrite : BTm 1 → List ZFrame → CapState → SZFocus

embedSZFocus : SZFocus → SZState
embedSZFocus (sfDone v cap)            = szRet v [] cap
embedSZFocus (sfBeta vArg body Z cap)  = szRet vArg (zfAppR (zvLam body) ∷ Z) cap
embedSZFocus (sfWrite k Z)             = szRet (zvNat k) (zfWrite ∷ Z) nothing
embedSZFocus (sfSpentWrite k Z r)      = szRet (zvNat k) (zfWrite ∷ Z) (just r)
embedSZFocus (sfStuckSu body Z cap)    = szRet (zvLam body) (zfSu ∷ Z) cap
embedSZFocus (sfStuckApp vArg k Z cap) = szRet vArg (zfAppR (zvNat k) ∷ Z) cap
embedSZFocus (sfStuckWrite body Z cap) = szRet (zvLam body) (zfWrite ∷ Z) cap

zframeWeight : ZFrame → ℕ
zframeWeight zfSu         = 1
zframeWeight zfWrite      = 0
zframeWeight (zfAppR _)   = 0
zframeWeight (zfAppL a)   = suc (tmWeight a)

zipWeight : List ZFrame → ℕ
zipWeight []      = 0
zipWeight (F ∷ Z) = zframeWeight F + zipWeight Z

szAdminMeasure : SZState → ℕ
szAdminMeasure (szEval t Z _)             = tmWeight t + zipWeight Z
szAdminMeasure (szRet _ Z _)              = zipWeight Z
szAdminMeasure (szBetaLatch body vA Z _)  = suc (tmWeight (binst body (zvToTm vA)) + zipWeight Z)
szAdminMeasure (szWriteLatch _ Z)         = suc (zipWeight Z)

private
  szStepView :
    (s : SZState) →
    Σ SZFocus (λ sf → embedSZFocus sf ≡ s)
    ⊎ Σ SZState (λ s′ → SZStep s s′ × reifySZ s′ ≡ reifySZ s × szAdminMeasure s′ < szAdminMeasure s)
  szStepView (szEval bze Z cap) =
    inj₂ (szRet (zvNat zero) Z cap , szZe , refl , s≤s ≤-refl)
  szStepView (szEval (blam body) Z cap) =
    inj₂ (szRet (zvLam body) Z cap , szLam , refl , s≤s ≤-refl)
  szStepView (szEval (bsu t) Z cap) =
    inj₂ (szEval t (zfSu ∷ Z) cap , szSuPush , refl , suPush-lt (tmWeight t) (zipWeight Z))
  szStepView (szEval (bwrite t) Z cap) =
    inj₂ (szEval t (zfWrite ∷ Z) cap , szWritePush , refl , s≤s ≤-refl)
  szStepView (szEval (bapp f a) Z cap) =
    inj₂ (szEval f (zfAppL a ∷ Z) cap
         , szAppPushL , refl
         , appPush-lt (tmWeight f) (tmWeight a) (zipWeight Z))
  szStepView (szRet v [] cap) =
    inj₁ (sfDone v cap , refl)
  szStepView (szRet vf (zfAppL a ∷ Z) cap) =
    inj₂ (szEval a (zfAppR vf ∷ Z) cap , szAppSwitch , refl , s≤s ≤-refl)
  szStepView (szRet vArg (zfAppR (zvLam body) ∷ Z) cap) =
    inj₁ (sfBeta vArg body Z cap , refl)
  szStepView (szRet vArg (zfAppR (zvNat k) ∷ Z) cap) =
    inj₁ (sfStuckApp vArg k Z cap , refl)
  szStepView (szRet (zvNat k) (zfSu ∷ Z) cap) =
    inj₂ (szRet (zvNat (suc k)) Z cap , szSuPop , refl , s≤s ≤-refl)
  szStepView (szRet (zvLam body) (zfSu ∷ Z) cap) =
    inj₁ (sfStuckSu body Z cap , refl)
  szStepView (szRet (zvNat k) (zfWrite ∷ Z) nothing) =
    inj₁ (sfWrite k Z , refl)
  szStepView (szRet (zvNat k) (zfWrite ∷ Z) (just r)) =
    inj₁ (sfSpentWrite k Z r , refl)
  szStepView (szRet (zvLam body) (zfWrite ∷ Z) cap) =
    inj₁ (sfStuckWrite body Z cap , refl)
  szStepView (szBetaLatch body vArg Z cap) =
    inj₂ (szEval (binst body (zvToTm vArg)) Z cap , szBetaCommit , refl , s≤s ≤-refl)
  szStepView (szWriteLatch k Z) =
    inj₂ (szRet (zvNat (suc k)) Z (just k) , szWriteCommit , refl , s≤s ≤-refl)

  szStepView-focus : ∀ (sf : SZFocus) → szStepView (embedSZFocus sf) ≡ inj₁ (sf , refl)
  szStepView-focus (sfDone _ _)          = refl
  szStepView-focus (sfBeta _ _ _ _)      = refl
  szStepView-focus (sfWrite _ _)         = refl
  szStepView-focus (sfSpentWrite _ _ _)  = refl
  szStepView-focus (sfStuckSu _ _ _)     = refl
  szStepView-focus (sfStuckApp _ _ _ _)  = refl
  szStepView-focus (sfStuckWrite _ _ _)  = refl

  szFocusFuel :
    (fuel : ℕ) (s : SZState) → szAdminMeasure s ≤ fuel →
    Σ SZFocus (λ sf → Path SubstZipSys s (embedSZFocus sf)
                    × reifySZ (embedSZFocus sf) ≡ reifySZ s)
  szFocusFuel zero s le with szStepView s
  ... | inj₁ (sf , eq)            = sf , subst (Path SubstZipSys s) (sym eq) here , cong reifySZ eq
  ... | inj₂ (_ , _ , _ , lt)     = ⊥-elim (noLtZero lt le)
  szFocusFuel (suc f) s le with szStepView s
  ... | inj₁ (sf , eq)            = sf , subst (Path SubstZipSys s) (sym eq) here , cong reifySZ eq
  ... | inj₂ (s′ , st , eqR , lt) =
    let sf , pRest , eqRest = szFocusFuel f s′ (step≤ lt le)
    in sf , (st ∷ₚ pRest) , trans eqRest eqR

  szFocusFuel-irrel :
    ∀ f₁ f₂ s (le₁ : szAdminMeasure s ≤ f₁) (le₂ : szAdminMeasure s ≤ f₂) →
    proj₁ (szFocusFuel f₁ s le₁) ≡ proj₁ (szFocusFuel f₂ s le₂)
    × pathLen (proj₁ (proj₂ (szFocusFuel f₁ s le₁))) ≡ pathLen (proj₁ (proj₂ (szFocusFuel f₂ s le₂)))
  szFocusFuel-irrel zero zero s le₁ _ with szStepView s
  ... | inj₁ (_ , _)              = refl , refl
  ... | inj₂ (_ , _ , _ , lt)     = ⊥-elim (noLtZero lt le₁)
  szFocusFuel-irrel zero (suc _) s le₁ _ with szStepView s
  ... | inj₁ (_ , _)              = refl , refl
  ... | inj₂ (_ , _ , _ , lt)     = ⊥-elim (noLtZero lt le₁)
  szFocusFuel-irrel (suc _) zero s _ le₂ with szStepView s
  ... | inj₁ (_ , _)              = refl , refl
  ... | inj₂ (_ , _ , _ , lt)     = ⊥-elim (noLtZero lt le₂)
  szFocusFuel-irrel (suc f₁) (suc f₂) s le₁ le₂ with szStepView s
  ... | inj₁ (_ , _)              = refl , refl
  ... | inj₂ (s′ , _ , _ , lt)    =
    let eqSf , eqLen = szFocusFuel-irrel f₁ f₂ s′ (step≤ lt le₁) (step≤ lt le₂)
    in eqSf , cong suc eqLen

szFocus : (s : SZState) →
          Σ SZFocus (λ sf → Path SubstZipSys s (embedSZFocus sf)
                          × reifySZ (embedSZFocus sf) ≡ reifySZ s)
szFocus s = szFocusFuel (szAdminMeasure s) s ≤-refl

szFocusTarget : SZState → SZFocus
szFocusTarget s = proj₁ (szFocus s)

szFocusPath : (s : SZState) → Path SubstZipSys s (embedSZFocus (szFocusTarget s))
szFocusPath s = proj₁ (proj₂ (szFocus s))

szFocusSteps : SZState → ℕ
szFocusSteps s = pathLen (szFocusPath s)

private
  szFocusFuel-embed :
    ∀ f (sf : SZFocus) (le : szAdminMeasure (embedSZFocus sf) ≤ f) →
    proj₁ (szFocusFuel f (embedSZFocus sf) le) ≡ sf
    × pathLen (proj₁ (proj₂ (szFocusFuel f (embedSZFocus sf) le))) ≡ zero
  szFocusFuel-embed zero sf _ with szStepView (embedSZFocus sf) | szStepView-focus sf
  ... | ._ | refl = refl , refl
  szFocusFuel-embed (suc _) sf _ with szStepView (embedSZFocus sf) | szStepView-focus sf
  ... | ._ | refl = refl , refl

  szFocus-embed : ∀ (sf : SZFocus) →
                  szFocusTarget (embedSZFocus sf) ≡ sf
                  × szFocusSteps (embedSZFocus sf) ≡ zero
  szFocus-embed sf = szFocusFuel-embed (szAdminMeasure (embedSZFocus sf)) sf ≤-refl

record SZApexStep (sf₁ sf₂ : SZFocus) : Set where
  constructor mkSZApexStep
  field
    cSteps : Path⁺ SubstZipSys (embedSZFocus sf₁) (embedSZFocus sf₂)
    hStep  : CBVStep (reifySZ (embedSZFocus sf₁)) (reifySZ (embedSZFocus sf₂))

substZipSpan : Span SubstZipSys CBVSys
substZipSpan = mkSpan
  (mkSys SZFocus SZApexStep)
  (mkMor embedSZFocus (λ st → path⁺⇒path (SZApexStep.cSteps st)))
  (mkMor (λ sf → reifySZ (embedSZFocus sf)) (λ st → oneStep (SZApexStep.hStep st)))

substZip-observable : Observable substZipSpan
substZip-observable s = szFocusTarget s , szFocusPath s

substZip-enter : Enter substZipSpan
substZip-enter (t , cap) =
  let sf , _ , eqR = szFocus (szEval t [] cap)
  in sf , eqR

substZip-complete : Complete substZipSpan
substZip-complete {o₁ = sfDone v _} hst =
  ⊥-elim (val-no-step (zvToTm-isVal v) hst)
substZip-complete {o₁ = sfStuckSu _ Z _} hst =
  ⊥-elim (proj₂ (plugZip-stuck Z (stuck-suLam _)) hst)
substZip-complete {o₁ = sfStuckApp vArg k Z _} hst =
  ⊥-elim (proj₂ (plugZip-stuck Z (stuck-appNat k (zvToTm-isVal vArg) _)) hst)
substZip-complete {o₁ = sfSpentWrite k Z r} hst =
  ⊥-elim (proj₂ (plugZip-stuck Z (stuck-spentWrite k r)) hst)
substZip-complete {o₁ = sfStuckWrite _ Z _} hst =
  ⊥-elim (proj₂ (plugZip-stuck Z (stuck-writeLam _)) hst)
substZip-complete {o₁ = sfBeta vArg body Z cap} hst =
  let s′             = szBetaLatch body vArg Z cap
      sf₂ , pF , eqR = szFocus s′
      hst₀           = plugZip-step Z (hsBeta (zvToTm-isVal vArg))
      hst′           = subst (CBVStep (reifySZ (embedSZFocus (sfBeta vArg body Z cap))))
                             (sym eqR) hst₀
  in sf₂ , oneStep (mkSZApexStep (szBetaFetch ∷⁺ pF) hst′) , cbvStep-det hst′ hst
substZip-complete {o₁ = sfWrite k Z} hst =
  let s′             = szWriteLatch k Z
      sf₂ , pF , eqR = szFocus s′
      hst₀           = plugZip-step Z (hsWrite (natTm-isNatVal k))
      eqWr           = cong (λ r → plugZip Z (bsu (natTm k)) , just r)
                            (natValToℕ-natTm k)
      hst′           = subst (CBVStep (reifySZ (embedSZFocus (sfWrite k Z))))
                             (trans eqWr (sym eqR)) hst₀
  in sf₂ , oneStep (mkSZApexStep (szWriteFetch ∷⁺ pF) hst′) , cbvStep-det hst′ hst

private
  szAdminStep-focus :
    ∀ {s s′} (st : SZStep s s′) →
    (Σ SZFocus (λ sf₂ → SZApexStep (szFocusTarget s) sf₂ × szFocusTarget s′ ≡ sf₂))
    ⊎ (szFocusTarget s′ ≡ szFocusTarget s × szFocusSteps s′ < szFocusSteps s)
  szAdminStep-focus {s} {s′} szZe =
    let eqSf , eqLen = szFocusFuel-irrel _ _ s′ (step≤ (s≤s ≤-refl) ≤-refl) ≤-refl
    in inj₂ (sym eqSf , subst (szFocusSteps s′ <_) (cong suc (sym eqLen)) (s≤s ≤-refl))
  szAdminStep-focus {s} {s′} szLam =
    let eqSf , eqLen = szFocusFuel-irrel _ _ s′ (step≤ (s≤s ≤-refl) ≤-refl) ≤-refl
    in inj₂ (sym eqSf , subst (szFocusSteps s′ <_) (cong suc (sym eqLen)) (s≤s ≤-refl))
  szAdminStep-focus {s = szEval (bsu t) Z _} {s′} szSuPush =
    let eqSf , eqLen = szFocusFuel-irrel _ _ s′ (step≤ (suPush-lt (tmWeight t) (zipWeight Z)) ≤-refl) ≤-refl
    in inj₂ (sym eqSf , subst (szFocusSteps s′ <_) (cong suc (sym eqLen)) (s≤s ≤-refl))
  szAdminStep-focus {s} {s′} szWritePush =
    let eqSf , eqLen = szFocusFuel-irrel _ _ s′ (step≤ (s≤s ≤-refl) ≤-refl) ≤-refl
    in inj₂ (sym eqSf , subst (szFocusSteps s′ <_) (cong suc (sym eqLen)) (s≤s ≤-refl))
  szAdminStep-focus {s = szEval (bapp fn a) Z _} {s′} szAppPushL =
    let eqSf , eqLen = szFocusFuel-irrel _ _ s′ (step≤ (appPush-lt (tmWeight fn) (tmWeight a) (zipWeight Z)) ≤-refl) ≤-refl
    in inj₂ (sym eqSf , subst (szFocusSteps s′ <_) (cong suc (sym eqLen)) (s≤s ≤-refl))
  szAdminStep-focus {s} {s′} szSuPop =
    let eqSf , eqLen = szFocusFuel-irrel _ _ s′ (step≤ (s≤s ≤-refl) ≤-refl) ≤-refl
    in inj₂ (sym eqSf , subst (szFocusSteps s′ <_) (cong suc (sym eqLen)) (s≤s ≤-refl))
  szAdminStep-focus {s} {s′} szAppSwitch =
    let eqSf , eqLen = szFocusFuel-irrel _ _ s′ (step≤ (s≤s ≤-refl) ≤-refl) ≤-refl
    in inj₂ (sym eqSf , subst (szFocusSteps s′ <_) (cong suc (sym eqLen)) (s≤s ≤-refl))
  szAdminStep-focus {s} {s′} szBetaCommit =
    let eqSf , eqLen = szFocusFuel-irrel _ _ s′ (step≤ (s≤s ≤-refl) ≤-refl) ≤-refl
    in inj₂ (sym eqSf , subst (szFocusSteps s′ <_) (cong suc (sym eqLen)) (s≤s ≤-refl))
  szAdminStep-focus {s} {s′} szWriteCommit =
    let eqSf , eqLen = szFocusFuel-irrel _ _ s′ (step≤ (s≤s ≤-refl) ≤-refl) ≤-refl
    in inj₂ (sym eqSf , subst (szFocusSteps s′ <_) (cong suc (sym eqLen)) (s≤s ≤-refl))
  szAdminStep-focus {s = szRet vArg (zfAppR (zvLam body) ∷ Z) cap} {s′} szBetaFetch =
    let sf₁            = sfBeta vArg body Z cap
        eqT₁           = proj₁ (szFocus-embed sf₁)
        sf₂ , pF , eqR = szFocus s′
        hst₀           = plugZip-step Z (hsBeta (zvToTm-isVal vArg))
        hst′           = subst (CBVStep (reifySZ (embedSZFocus sf₁))) (sym eqR) hst₀
        apStep         = subst (λ z → SZApexStep z sf₂) (sym eqT₁)
                               (mkSZApexStep (szBetaFetch ∷⁺ pF) hst′)
    in inj₁ (sf₂ , apStep , refl)
  szAdminStep-focus {s = szRet (zvNat k) (zfWrite ∷ Z) nothing} {s′} szWriteFetch =
    let sf₁            = sfWrite k Z
        eqT₁           = proj₁ (szFocus-embed sf₁)
        sf₂ , pF , eqR = szFocus s′
        hst₀           = plugZip-step Z (hsWrite (natTm-isNatVal k))
        eqWr           = cong (λ r → plugZip Z (bsu (natTm k)) , just r)
                              (natValToℕ-natTm k)
        hst′           = subst (CBVStep (reifySZ (embedSZFocus sf₁)))
                               (trans eqWr (sym eqR)) hst₀
        apStep         = subst (λ z → SZApexStep z sf₂) (sym eqT₁)
                               (mkSZApexStep (szWriteFetch ∷⁺ pF) hst′)
    in inj₁ (sf₂ , apStep , refl)

substZip-weakSim : WeakSim substZipSpan
substZip-weakSim = mkWeakSim
  (λ s sf → szFocusTarget s ≡ sf)
  (λ {s} _ → szFocusSteps s)
  (λ sf → proj₁ (szFocus-embed sf))
  (λ sf → proj₂ (szFocus-embed sf))
  (λ { {s} refl → szFocusPath s })
  (λ { refl → ≤-refl })
  step
  where
  step : ∀ {s₁ s₂ sf₁} (r₁ : szFocusTarget s₁ ≡ sf₁) → SZStep s₁ s₂ →
         WeakStep substZipSpan (λ s sf → szFocusTarget s ≡ sf) (λ {s} _ → szFocusSteps s) sf₁ r₁ s₂
  step refl st with szAdminStep-focus st
  ... | inj₁ (sf₂ , ap , eq₂) = wsProg {o₂ = sf₂} (oneStep⁺ ap) eq₂
  ... | inj₂ (eq₂ , lt)       = wsStut eq₂ lt

substZip-reflectsReach : ReflectsReach substZipSpan
substZip-reflectsReach {o₁} {o₂} pc =
  let sf′ , pAp , eqT = weakPath substZipSpan substZip-weakSim {o₁ = o₁} pc
      eqSf            = trans (sym (proj₁ (szFocus-embed o₂))) eqT
  in subst (Path (Span.Apex substZipSpan) o₁) (sym eqSf) pAp

substZip-fullImpl : FullImpl substZipSpan
substZip-fullImpl = mkFullImpl
  substZip-reflectsReach
  substZip-observable
  substZip-enter
  substZip-complete

------------------------------------------------------------------------
-- Bidirectional migration plans (`CEKSys ↔ SubstZipSys`).
------------------------------------------------------------------------

cekToSubstPlan : MigratePlan cekSpan substZipSpan
cekToSubstPlan = fullImpl-migratePlan cek-fullImpl substZip-fullImpl

substToCekPlan : MigratePlan substZipSpan cekSpan
substToCekPlan = fullImpl-migratePlan substZip-fullImpl cek-fullImpl

------------------------------------------------------------------------
-- Closed cross-VM migration witnesses.
------------------------------------------------------------------------

-- `(λ x → (λ y → su y) x) (write 1)`:
--   1. Enters `CEKSys` at `(exProg₁ , nothing)` (`cfWrite 1 [...]`).
--   2. Steps `CEKSys` through `csWrite` (`nothing → just 1`, returning
--      `cvNat 2`), `csBeta` (binding `x ↦ cvNat 2` in `CEnv 1`), and
--      `csAppPushL`, stopping at a non-safe administrative state
--      halfway through the inner application with `x` bound in
--      `fAppL (bvar zero) (ccons (cvNat 2) cnil)`.
--   3. Migrates to `SubstZipSys` (`exMig₁`), eliminating `CEnv 1` and
--      resuming at `sfBeta (zvNat 2) (bsu (bvar zero)) [] (just 1)`.
--   4. Finishes on `SubstZipSys` (`exRunSZ₁`) to `sfDone (zvNat 3)
--      (just 1)` with a connected `Path CBVSys (exProg₁ , nothing)
--      (natTm 3 , just 1)`.
exInnerLam : BTm 1
exInnerLam = blam (bsu (bvar zero))

exOuterBody : BTm 1
exOuterBody = bapp exInnerLam (bvar zero)

exProg₁ : BTm 0
exProg₁ = bapp (blam exOuterBody) (bwrite (bsu bze))

exCEKStart₁ : CEKFocus
exCEKStart₁ = proj₁ (cek-enter (exProg₁ , nothing))

exCEKStart₁-eq :
  exCEKStart₁ ≡ cfWrite 1 (fAppR (cvClos exOuterBody cnil) ∷ [])
exCEKStart₁-eq = refl

exInterruptedCEK₁ : CEKState
exInterruptedCEK₁ =
  cekEval exInnerLam (ccons (cvNat 2) cnil)
          (fAppL (bvar zero) (ccons (cvNat 2) cnil) ∷ [])
          (just 1)

exRunCEK₁ : Path CEKSys (embedCEKFocus exCEKStart₁) exInterruptedCEK₁
exRunCEK₁ =
  csWrite ∷ₚ csBeta ∷ₚ csAppPushL ∷ₚ here

exMig₁ : Migrated cekSpan substZipSpan exCEKStart₁ exInterruptedCEK₁
exMig₁ = migrateWeak cekSpan substZipSpan cek-weakSim substZip-enter exRunCEK₁

-- Administrative recovery takes 3 CEK focus steps (`csLam`,
-- `csAppSwitch`, `csVar`) and seeds `SubstZipSys` at the inner β-redex.
exMig₁-recLen : pathLen (Migrated.recPath exMig₁) ≡ 3
exMig₁-recLen = refl

exMig₁-resume :
  resumeState exMig₁ ≡
  szRet (zvNat 2) (zfAppR (zvLam (bsu (bvar zero))) ∷ []) (just 1)
exMig₁-resume = refl

exFinalSZ₁ : SZState
exFinalSZ₁ = szRet (zvNat 3) [] (just 1)

exRunSZ₁ : Path SubstZipSys (resumeState exMig₁) exFinalSZ₁
exRunSZ₁ =
  szBetaFetch ∷ₚ szBetaCommit ∷ₚ szSuPush ∷ₚ szSuPush ∷ₚ szSuPush ∷ₚ
  szZe ∷ₚ szSuPop ∷ₚ szSuPop ∷ₚ szSuPop ∷ₚ here

ex-vm-mid-app :
  Σ SZFocus (λ sfFinal →
    aState substZipSpan sfFinal ≡ (natTm 3 , just 1)
    × Path CBVSys (exProg₁ , nothing) (aState substZipSpan sfFinal))
ex-vm-mid-app =
  let sfFinal , _ , _ , pTotal =
        migrate-resume-weak substZipSpan substZip-weakSim exMig₁ exRunSZ₁
  in sfFinal , refl , pTotal

-- 3-hop round-trip `MigChain` (`CEKSys → SubstZipSys → CEKSys`) on
-- `(λ z → su z) exProg₁`:
--   1. Enters `CEKSys`, spends `write 1`, and interrupts mid-application.
--   2. Enters `SubstZipSys` via `substZip-enter`, fires `szBetaFetch`,
--      and interrupts mid-latch at `szBetaLatch` while the outer
--      application frame remains pending on the zipper.
--   3. Re-enters `CEKSys` via `cek-enter` at the outer β-redex and runs
--      `csBeta`, `csSuPush`, `csVar`, and `csSuPop` to `(natTm 4 , just 1)`.
exRoundProg : BTm 0
exRoundProg = bapp (blam (bsu (bvar zero))) exProg₁

exRoundCEKStart : CEKFocus
exRoundCEKStart = proj₁ (cek-enter (exRoundProg , nothing))

exRoundMidCEK : CEKState
exRoundMidCEK =
  cekEval exInnerLam (ccons (cvNat 2) cnil)
          (fAppL (bvar zero) (ccons (cvNat 2) cnil)
           ∷ fAppR (cvClos (bsu (bvar zero)) cnil) ∷ [])
          (just 1)

exRoundRunCEK₁ : Path CEKSys (embedCEKFocus exRoundCEKStart) exRoundMidCEK
exRoundRunCEK₁ =
  csWrite ∷ₚ csBeta ∷ₚ csAppPushL ∷ₚ here

exRoundSZStart : SZFocus
exRoundSZStart =
  proj₁ (substZip-enter (aState cekSpan (cekFocusTarget exRoundMidCEK)))

exRoundMidLatchSZ : SZState
exRoundMidLatchSZ =
  szBetaLatch (bsu (bvar zero)) (zvNat 2)
              (zfAppR (zvLam (bsu (bvar zero))) ∷ [])
              (just 1)

exRoundRunSZ : Path SubstZipSys (embedSZFocus exRoundSZStart) exRoundMidLatchSZ
exRoundRunSZ = oneStep szBetaFetch

exRoundCEKResume : CEKFocus
exRoundCEKResume =
  proj₁ (cek-enter (aState substZipSpan (szFocusTarget exRoundMidLatchSZ)))

exRoundFinalCEK : CEKState
exRoundFinalCEK = cekRet (cvNat 4) [] (just 1)

exRoundRunCEK₂ : Path CEKSys (embedCEKFocus exRoundCEKResume) exRoundFinalCEK
exRoundRunCEK₂ =
  csBeta ∷ₚ csSuPush ∷ₚ csVar ∷ₚ csSuPop ∷ₚ here

ex-vm-roundtrip :
  MigChain CBVSys (exRoundProg , nothing) (natTm 4 , just 1)
ex-vm-roundtrip =
  mcHop CEKSys cekSpan cek-weakSim exRoundCEKStart refl exRoundRunCEK₁ refl
    (mcHop SubstZipSys substZipSpan substZip-weakSim
           exRoundSZStart refl exRoundRunSZ refl
           (mcHop CEKSys cekSpan cek-weakSim
                  exRoundCEKResume refl exRoundRunCEK₂ refl
                  mcDone))

ex-vm-roundtrip-path :
  Path CBVSys (exRoundProg , nothing) (natTm 4 , just 1)
ex-vm-roundtrip-path = migChain-path ex-vm-roundtrip

-- One-shot capability non-resurrection across migration:
-- `(λ x → write x) (write 1)` exercises `write 1` on `CEKSys`, then
-- migrates mid-application to `SubstZipSys` before `write x`:
--   (a) every reachable state on `SubstZipSys` preserves `CapSpent`,
--   (b) no post-migration run on `SubstZipSys` exercises `StepUsesCap`,
--   (c) `SubstZipSys` cannot step from the second `bwrite`.
exDoubleWriteProg : BTm 0
exDoubleWriteProg = bapp (blam (bwrite (bvar zero))) (bwrite (bsu bze))

exCEKStart₂ : CEKFocus
exCEKStart₂ = proj₁ (cek-enter (exDoubleWriteProg , nothing))

exInterruptedCEK₂ : CEKState
exInterruptedCEK₂ =
  cekEval (bvar zero) (ccons (cvNat 2) cnil) (fWrite ∷ []) (just 1)

exRunCEK₂ : Path CEKSys (embedCEKFocus exCEKStart₂) exInterruptedCEK₂
exRunCEK₂ =
  csWrite ∷ₚ csBeta ∷ₚ csWritePush ∷ₚ here

exMig₂ : Migrated cekSpan substZipSpan exCEKStart₂ exInterruptedCEK₂
exMig₂ = migrateWeak cekSpan substZipSpan cek-weakSim substZip-enter exRunCEK₂

exMig₂-usedCap : PathUsesCap cbvOneShotCap (Migrated.absPath exMig₂)
exMig₂-usedCap = pucHere tt

ex-vm-cap-stays-spent :
  ∀ {z₂} (run₂ : Path SubstZipSys (resumeState exMig₂) z₂) →
  let sf₂ , pAp₂ , _ = weakPath substZipSpan substZip-weakSim {o₁ = Migrated.dstSafe exMig₂} run₂
  in CapSpent (aState substZipSpan sf₂)
   × ¬ PathUsesCap cbvOneShotCap (aPath substZipSpan pAp₂)
ex-vm-cap-stays-spent =
  migrate-no-cap-reuse substZipSpan substZip-weakSim cbvOneShotCap exMig₂ exMig₂-usedCap

ex-vm-second-write-stuck :
  ∀ {z′} → SZStep (resumeState exMig₂) z′ → ⊥
ex-vm-second-write-stuck ()
