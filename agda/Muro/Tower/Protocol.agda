------------------------------------------------------------------------
-- `Muro.Tower` instantiations for keyed-family cone reductions,
-- trace-carrying session state machines, and an abstract two-phase
-- payload-filtered refinement of `MachineImgSys`.
--
-- 1. Keyed-family cone-of-influence span (`coneSpan`):
--    Wraps `Muro.Family.Cone` (`FullStep` → 0 or 1 `ConeStep`) as a
--    `ForwardSim` span and re-derives the identical statement of
--    `Muro.Family.Cone.cone-always-sound` (`cone-always-via-tower`)
--    via `Muro.Tower.transfer-always` from the same ingredients
--    (`sim-init`, `sim-step`, `sim-sat←`).
--
-- 2. Trace-carrying session protocol (`NodeSys`) and
--    `Muro.IR.Session.Machine` spans (`machImgSpan`, `machRawToImgSpan`):
--    `nodePath⇒Leg` and `leg⇒nodePath` restate `Machine.run-sound` and
--    `Machine.run-complete` at the `Node` path level. `ReflectsReach`
--    and `Observable` are proved for `machImgSpan` (trivially, as
--    `MachImgState` embeds `Node` and `Img` with identity `legC`); for
--    `machRawToImgSpan`, `ForwardSim` and `Complete` hold while
--    `Observable` does not hold in general (an out-of-bounds
--    `(at idx , h)` with `M ! idx ≡ nothing` is stuck).
--
-- 3. Abstract two-phase payload-filtered refinement of `MachineImgSys`
--    (`lowerZHTy`, `lowerZHTable`, `ZeroHeapMicroSys`, `zhMicroSpan`):
--    Filters session payloads to `Nat` (unbounded `ℕ`), `Bit`, `Unit`,
--    and parameter-free all-nullary declared `data` (refusing `pair`,
--    `rec`, `vec`, and parameterized or field-carrying `data`) and
--    splits each transition into a two-phase `zhFetch` / `zhCommit`
--    step over `zhReady` safe points and `zhLatch` intermediate states.
--    No part of `lib/muro/emit/asm_session.ex` (single-word state
--    encoding, registers, dir/kind/range checks, refusal status codes,
--    non-empty-enum restriction, or pre-store interrupt behavior) is
--    modelled here.
--
-- 4. Vertical composition (`zhProtoTower = zhMicroSpan ∘ₛ machImgSpan`):
--    Proves `ReflectsReach` (`zhProto-reflectsReach`), `Complete`
--    (`zhProto-complete`, using `zhToVal-valToZH` load-bearingly inside
--    `zhMicro-complete`), `Observable` (`zhProto-observable`, via
--    `observable-comp`), and unconditional ranked `WeakSim`
--    (`zhProto-weakSim`, `zhProto-rankBound`, via
--    `weakSim-forwardSim-comp` and `rankBound-comp`). Because `zhLatch`
--    states are non-safe intermediate states, `zhProtoTower` does not
--    satisfy `ForwardSim` and `transfer-always` does not apply to it;
--    instead `zhProto-transfer-always` instantiates
--    `transfer-always-weak` across all reachable `zhReady` and
--    `zhLatch` states, `zhProto-climbUp-Leg` recovers any reachable
--    micro-state in at most 1 step (`pathLen pRec ≤ 1`, with no
--    `lowerZHTable` premise) via `weakPath` + `recLenBound`,
--    `zhProto-obs-climbUp` instantiates `climbUp`, and
--    `zhProto-complete-Leg` realizes any `Muro.Prefix.Leg`
--    move-for-move.
--
-- 5. Bidirectional cross-machine protocol migration (`Muro.Tower.Migrate`):
--    `zhToMach-migrate` (recovering mid-latch `zhLatch` states in `≤ 1`
--    step via `zhToMach-recBound` and splicing post-migration runs on
--    `MachineImgSys` into a legal `Leg` prefix via `zhToMach-resume-Leg`)
--    and `machToZh-migrate` (migrating `MachineImgSys` into two-phase
--    `ZeroHeapMicroSys` under `lowerZHTable` and splicing arbitrary
--    two-phase runs via `machToZh-resume-Leg`).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Muro.Tower.Protocol where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _ʳ++_)
open import Data.List.Properties using (reverse-injective)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Data.String.Properties using (_≟_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable.Core using () renaming (yes to yes′; no to no′)

import Muro.Family.Unified as Unified
import Muro.Family.Cone as Cone
open import Muro.Session
  using ( nth; Ctor; ctor; mkDecl
        ; Ty; nat; bit; unit; pair; rec; vec; dat
        ; Spine; snil; scons
        ; Val; b0; b1; con; fits; fitsCtors )
  renaming (zero to vzero; suc to vsuc; tt to vtt)
open import Muro.Prefix
  using ( Dir; out; inn; Mv; say; sel; Leg; halt
        ; go-send; go-recv; go-c0; go-c1; go-b0; go-b1 )
open import Muro.IR.Session.Machine
  using ( Meta; Node; nend; npay; nsplit; eraseN
        ; Dest; at; State; pay; split; _!_
        ; start; table; lowerM
        ; Img; ipay; isplit; img-machine
        ; leg-pay; leg-sel0; leg-sel1 )
open import Muro.Tower
  using ( Sys; mkSys; Path; _∷ₚ_; oneStep; oneStep⁺; pathLen; _++ₚ_
        ; Mor; mkMor; Span; mkSpan; cState; aState; cPath; aPath
        ; ReflectsReach; ForwardSim; WeakStep; wsProg; wsStut
        ; WeakSim; mkWeakSim; RankBound; mkRankBound; recLenBound; weakPath
        ; Complete; Observable; Always; liftPath
        ; Sync; sync
        ; _∘ₛ_; reflectsReach-comp; weakSim-forwardSim-comp; rankBound-comp
        ; complete-comp; observable-comp
        ; climbUp; transfer-always; transfer-always-weak )
  renaming (here to pHere)
open import Muro.Tower.Migrate
  using ( Migrated; resumeState; enterViaComplete
        ; migrateObsOn; migrateWeakOn; migrateWeakOn-recBound
        ; migrate-resume-obs; migrate-resume-weak )

------------------------------------------------------------------------
-- Part 1: Keyed-family cone-of-influence reduction as a `Muro.Tower` span.
------------------------------------------------------------------------

FullStep1 : ∀ (fam : Unified.Fam) (cut : Cone.Cut fam) (gk : ℕ → Bool) →
            Unified.UState → Unified.UState → Set
FullStep1 fam cut gk s s′ = Σ Unified.Act (λ a → Cone.FullStep fam cut gk s a s′)

FullFamSys : ∀ (fam : Unified.Fam) (cut : Cone.Cut fam) (gk : ℕ → Bool) → Sys
FullFamSys fam cut gk = mkSys Unified.UState (FullStep1 fam cut gk)

ConeFamSys : ∀ (fam : Unified.Fam) (cut : Cone.Cut fam) (gk : ℕ → Bool) → Sys
ConeFamSys fam cut gk = mkSys Unified.UState (Cone.ConeStep fam cut gk)

record ConeObs (fam : Unified.Fam) (cut : Cone.Cut fam) (gk : ℕ → Bool) : Set where
  constructor mkConeObs
  field
    fullSt : Unified.UState
    coneSt : Unified.UState
    simWit : Cone.Sim fam cut gk fullSt coneSt

record ConeObsStep {fam : Unified.Fam} {cut : Cone.Cut fam} {gk : ℕ → Bool}
                   (o₁ o₂ : ConeObs fam cut gk) : Set where
  constructor mkConeObsStep
  field
    stepF : FullStep1 fam cut gk (ConeObs.fullSt o₁) (ConeObs.fullSt o₂)
    stepC : (ConeObs.coneSt o₂ ≡ ConeObs.coneSt o₁)
          ⊎ Cone.ConeStep fam cut gk (ConeObs.coneSt o₁) (ConeObs.coneSt o₂)

coneSpan : ∀ (fam : Unified.Fam) (cut : Cone.Cut fam) (gk : ℕ → Bool) →
           Span (FullFamSys fam cut gk) (ConeFamSys fam cut gk)
coneSpan fam cut gk = mkSpan
  (mkSys (ConeObs fam cut gk) ConeObsStep)
  (mkMor ConeObs.fullSt (λ st → oneStep (ConeObsStep.stepF st)))
  (mkMor ConeObs.coneSt
         (λ { {o₁} {o₂} (mkConeObsStep _ (inj₁ eq)) →
                subst (Path (ConeFamSys fam cut gk) (ConeObs.coneSt o₁))
                      (sym eq) pHere
            ; (mkConeObsStep _ (inj₂ stC)) → oneStep stC }))

coneSpan-forwardSim : ∀ {fam cut gk} → ForwardSim (coneSpan fam cut gk)
coneSpan-forwardSim {o₁ = mkConeObs s c sim} (act , fstp) =
  let c′ , stepOrEq , sim′ = Cone.sim-step sim fstp
  in mkConeObs _ c′ sim′ , oneStep (mkConeObsStep (act , fstp) stepOrEq) , refl

private
  fullReach⇒path : ∀ {fam cut gk s} →
                   Cone.FullReach fam cut gk s →
                   Path (FullFamSys fam cut gk) (Unified.initState fam) s
  fullReach⇒path Cone.fr-init = pHere
  fullReach⇒path (Cone.fr-step r st) =
    fullReach⇒path r ++ₚ oneStep (_ , st)

  path⇒coneReachAux : ∀ {fam cut gk c₀ c} →
                      Cone.ConeReach fam cut gk c₀ →
                      Path (ConeFamSys fam cut gk) c₀ c →
                      Cone.ConeReach fam cut gk c
  path⇒coneReachAux cr pHere       = cr
  path⇒coneReachAux cr (st ∷ₚ rest) = path⇒coneReachAux (Cone.cr-step cr st) rest

-- Re-derivation of the identical statement `Muro.Family.Cone.cone-always-sound`
-- from `Cone.sim-init`, `Cone.sim-step`, and `Cone.sim-sat←` via
-- `Muro.Tower.transfer-always`.
cone-always-via-tower : ∀ {fam cut gk} (p : Cone.ConeProp fam cut) →
                        (∀ {c} → Cone.ConeReach fam cut gk c → Cone.Sat c p) →
                        (∀ {s} → Cone.FullReach fam cut gk s → Cone.Sat s p)
cone-always-via-tower {fam} {cut} {gk} p coneHolds fullReach =
  let o₀ : ConeObs fam cut gk
      o₀ = mkConeObs (Unified.initState fam)
                     (Unified.initState (Cone.coneFam fam cut))
                     (Cone.sim-init fam cut gk)
      invCone : Always (ConeFamSys fam cut gk) (aState (coneSpan fam cut gk) o₀)
                       (λ c → Cone.Sat c p)
      invCone pc = coneHolds (path⇒coneReachAux Cone.cr-init pc)
  in transfer-always (coneSpan fam cut gk) coneSpan-forwardSim
       {o₀ = o₀}
       {PC = λ s → Cone.Sat s p}
       {PA = λ c → Cone.Sat c p}
       (λ o satC → Cone.sim-sat← (ConeObs.simWit o) p satC)
       invCone
       (fullReach⇒path fullReach)

------------------------------------------------------------------------
-- Part 2: Trace-carrying session protocol (`NodeSys`) ↔ `Muro.Prefix.Leg`
-- and `Muro.IR.Session.Machine` lowering spans.
--
-- `nodePath⇒Leg` and `leg⇒nodePath` restate `Machine.run-sound` and
-- `Machine.run-complete` at the `Node` path level. Carrying the reverse
-- move log `hist : List Mv` in `State` makes state coherence (`Sync.coh`),
-- `ForwardSim`, and `Complete` equate move histories across layers.
------------------------------------------------------------------------

private
  nothing≢just : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
  nothing≢just ()

NodeState : Set
NodeState = Node × List Mv

data NodeStep : NodeState → NodeState → Set where
  nsPay  : ∀ {d m A k hist} (v : Val A) → fits v ≡ true →
           NodeStep (npay d m A k , hist) (k , say d A v ∷ hist)
  nsSel0 : ∀ {d m l r hist} →
           NodeStep (nsplit d m l r , hist) (l , sel d b0 ∷ hist)
  nsSel1 : ∀ {d m l r hist} →
           NodeStep (nsplit d m l r , hist) (r , sel d b1 ∷ hist)

NodeSys : Sys
NodeSys = mkSys NodeState NodeStep

nodePathMoves : ∀ {s₁ s₂} → Path NodeSys s₁ s₂ → List Mv
nodePathMoves pHere                       = []
nodePathMoves (nsPay {d = d} v _ ∷ₚ rest) = say d _ v ∷ nodePathMoves rest
nodePathMoves (nsSel0 {d = d} ∷ₚ rest)    = sel d b0 ∷ nodePathMoves rest
nodePathMoves (nsSel1 {d = d} ∷ₚ rest)    = sel d b1 ∷ nodePathMoves rest

nodePath-hist : ∀ {n₁ h₁ n₂ h₂} (p : Path NodeSys (n₁ , h₁) (n₂ , h₂)) →
                h₂ ≡ nodePathMoves p ʳ++ h₁
nodePath-hist pHere               = refl
nodePath-hist (nsPay _ _ ∷ₚ rest) = nodePath-hist rest
nodePath-hist (nsSel0 ∷ₚ rest)    = nodePath-hist rest
nodePath-hist (nsSel1 ∷ₚ rest)    = nodePath-hist rest

nodePath⇒Leg : ∀ {n₁ h₁ n₂ h₂} (p : Path NodeSys (n₁ , h₁) (n₂ , h₂)) →
               Leg (nodePathMoves p) (eraseN n₁)
nodePath⇒Leg pHere = halt
nodePath⇒Leg (nsPay {d = d} _ fv ∷ₚ rest) = leg-pay d fv (nodePath⇒Leg rest)
nodePath⇒Leg (nsSel0 {d = d} ∷ₚ rest)     = leg-sel0 d (nodePath⇒Leg rest)
nodePath⇒Leg (nsSel1 {d = d} ∷ₚ rest)     = leg-sel1 d (nodePath⇒Leg rest)

leg⇒nodePath : ∀ (n : Node) (h : List Mv) {ms} →
               Leg ms (eraseN n) →
               Σ Node (λ n′ →
                 Σ (Path NodeSys (n , h) (n′ , ms ʳ++ h))
                   (λ p → nodePathMoves p ≡ ms))
leg⇒nodePath nend               h halt = nend , pHere , refl
leg⇒nodePath (npay out m A k)   h halt = npay out m A k , pHere , refl
leg⇒nodePath (npay out _ _ k)   h (go-send {v = v} fv l) =
  let n′ , p , eq = leg⇒nodePath k (say out _ v ∷ h) l
  in n′ , (nsPay v fv ∷ₚ p) , cong (say out _ v ∷_) eq
leg⇒nodePath (npay inn m A k)   h halt = npay inn m A k , pHere , refl
leg⇒nodePath (npay inn _ _ k)   h (go-recv {v = v} fv l) =
  let n′ , p , eq = leg⇒nodePath k (say inn _ v ∷ h) l
  in n′ , (nsPay v fv ∷ₚ p) , cong (say inn _ v ∷_) eq
leg⇒nodePath (nsplit out m l r) h halt = nsplit out m l r , pHere , refl
leg⇒nodePath (nsplit out _ l _) h (go-c0 lg) =
  let n′ , p , eq = leg⇒nodePath l (sel out b0 ∷ h) lg
  in n′ , (nsSel0 ∷ₚ p) , cong (sel out b0 ∷_) eq
leg⇒nodePath (nsplit out _ _ r) h (go-c1 lg) =
  let n′ , p , eq = leg⇒nodePath r (sel out b1 ∷ h) lg
  in n′ , (nsSel1 ∷ₚ p) , cong (sel out b1 ∷_) eq
leg⇒nodePath (nsplit inn m l r) h halt = nsplit inn m l r , pHere , refl
leg⇒nodePath (nsplit inn _ l _) h (go-b0 lg) =
  let n′ , p , eq = leg⇒nodePath l (sel inn b0 ∷ h) lg
  in n′ , (nsSel0 ∷ₚ p) , cong (sel inn b0 ∷_) eq
leg⇒nodePath (nsplit inn _ _ r) h (go-b1 lg) =
  let n′ , p , eq = leg⇒nodePath r (sel inn b1 ∷ h) lg
  in n′ , (nsSel1 ∷ₚ p) , cong (sel inn b1 ∷_) eq

-- Well-imaged machine configurations (`MachImgState M`) and raw machine
-- configurations (`Dest × List Mv`).
MachState : Set
MachState = Dest × List Mv

data MachStep (M : List State) : MachState → MachState → Set where
  msPay  : ∀ {idx d m A k hist} (v : Val A) →
           M ! idx ≡ just (pay d m A k) → fits v ≡ true →
           MachStep M (at idx , hist) (k , say d A v ∷ hist)
  msSel0 : ∀ {idx d m kl kr hist} →
           M ! idx ≡ just (split d m kl kr) →
           MachStep M (at idx , hist) (kl , sel d b0 ∷ hist)
  msSel1 : ∀ {idx d m kl kr hist} →
           M ! idx ≡ just (split d m kl kr) →
           MachStep M (at idx , hist) (kr , sel d b1 ∷ hist)

MachineSys : List State → Sys
MachineSys M = mkSys MachState (MachStep M)

record MachImgState (M : List State) : Set where
  constructor mkMImg
  field
    dest  : Dest
    node  : Node
    isImg : Img M node dest
    hist  : List Mv

data MachImgStep (M : List State) : MachImgState M → MachImgState M → Set where
  misPay  : ∀ {idx d m A c k hist} {iC : Img M c k} (p : M ! idx ≡ just (pay d m A k))
            (v : Val A) (fv : fits v ≡ true) →
            MachImgStep M (mkMImg (at idx) (npay d m A c) (ipay p iC) hist)
                          (mkMImg k c iC (say d A v ∷ hist))
  misSel0 : ∀ {idx d m l r kl kr hist} {iL : Img M l kl} {iR : Img M r kr}
            (p : M ! idx ≡ just (split d m kl kr)) →
            MachImgStep M (mkMImg (at idx) (nsplit d m l r) (isplit p iL iR) hist)
                          (mkMImg kl l iL (sel d b0 ∷ hist))
  misSel1 : ∀ {idx d m l r kl kr hist} {iL : Img M l kl} {iR : Img M r kr}
            (p : M ! idx ≡ just (split d m kl kr)) →
            MachImgStep M (mkMImg (at idx) (nsplit d m l r) (isplit p iL iR) hist)
                          (mkMImg kr r iR (sel d b1 ∷ hist))

MachineImgSys : List State → Sys
MachineImgSys M = mkSys (MachImgState M) (MachImgStep M)

machImgToNodeMor : ∀ (M : List State) → Mor (MachineImgSys M) NodeSys
machImgToNodeMor _ = mkMor (λ s → MachImgState.node s , MachImgState.hist s)
  (λ { (misPay _ v fv) → oneStep (nsPay v fv)
     ; (misSel0 _)     → oneStep nsSel0
     ; (misSel1 _)     → oneStep nsSel1 })

-- `ReflectsReach` and `Observable` hold trivially for `machImgSpan`
-- because `MachImgState` already embeds `Node` and `Img` with identity `legC`.
machImgSpan : ∀ (M : List State) → Span (MachineImgSys M) NodeSys
machImgSpan M = mkSpan
  (MachineImgSys M)
  (mkMor (λ s → s) oneStep)
  (machImgToNodeMor M)

machImg-reflectsReach : ∀ {M} → ReflectsReach (machImgSpan M)
machImg-reflectsReach p = p

machImg-forwardSim : ∀ {M} → ForwardSim (machImgSpan M)
machImg-forwardSim st = _ , oneStep st , refl

machImg-complete : ∀ {M} → Complete (machImgSpan M)
machImg-complete {o₁ = mkMImg _ _ (ipay p _) _}     (nsPay v fv) = _ , oneStep (misPay p v fv) , refl
machImg-complete {o₁ = mkMImg _ _ (isplit p _ _) _} nsSel0       = _ , oneStep (misSel0 p) , refl
machImg-complete {o₁ = mkMImg _ _ (isplit p _ _) _} nsSel1       = _ , oneStep (misSel1 p) , refl

machImg-observable : ∀ {M} → Observable (machImgSpan M)
machImg-observable s = s , pHere

-- Raw `MachineSys M` to `MachineImgSys M` (`ForwardSim` + `Complete`).
-- `Observable` does not hold in general: an out-of-bounds `(at idx , h)`
-- with `M ! idx ≡ nothing` is stuck.
machRawToImgSpan : ∀ (M : List State) → Span (MachineSys M) (MachineImgSys M)
machRawToImgSpan M = mkSpan
  (MachineImgSys M)
  (mkMor (λ s → MachImgState.dest s , MachImgState.hist s)
         (λ { (misPay p v fv) → oneStep (msPay v p fv)
            ; (misSel0 p)     → oneStep (msSel0 p)
            ; (misSel1 p)     → oneStep (msSel1 p) }))
  (mkMor (λ s → s) oneStep)

machRaw-forwardSim : ∀ {M} → ForwardSim (machRawToImgSpan M)
machRaw-forwardSim {o₁ = mkMImg _ _ (ipay p iC) hist} (msPay v q fv) with trans (sym p) q
... | refl = mkMImg _ _ iC (say _ _ v ∷ hist) , oneStep (misPay p v fv) , refl
machRaw-forwardSim {o₁ = mkMImg _ _ (ipay p _) _} (msSel0 q) with trans (sym p) q
... | ()
machRaw-forwardSim {o₁ = mkMImg _ _ (ipay p _) _} (msSel1 q) with trans (sym p) q
... | ()
machRaw-forwardSim {o₁ = mkMImg _ _ (isplit p _ _) _} (msPay _ q _) with trans (sym p) q
... | ()
machRaw-forwardSim {o₁ = mkMImg _ _ (isplit p iL _) hist} (msSel0 q) with trans (sym p) q
... | refl = mkMImg _ _ iL (sel _ b0 ∷ hist) , oneStep (misSel0 p) , refl
machRaw-forwardSim {o₁ = mkMImg _ _ (isplit p _ iR) hist} (msSel1 q) with trans (sym p) q
... | refl = mkMImg _ _ iR (sel _ b1 ∷ hist) , oneStep (misSel1 p) , refl

machRaw-complete : ∀ {M} → Complete (machRawToImgSpan M)
machRaw-complete st = _ , oneStep st , refl

------------------------------------------------------------------------
-- Part 3: Abstract two-phase refinement of `MachineImgSys`, filtered
-- by payload type (`Nat`, `Bit`, `Unit`, and parameter-free all-nullary
-- `data`).
--
-- No part of `lib/muro/emit/asm_session.ex` (single-word state
-- encoding, registers, dir/kind/range checks, ok/unexpected/bad status
-- codes, non-empty-enum refusal, or pre-store interrupt behavior) is
-- modelled here: `ZHMicro` embeds `MachImgState` (`Node`, `Img`, and
-- ghost `hist`), `zhLatch` holds the target state and step proof,
-- `zhNat` uses unbounded `ℕ`, and `allNullary [] ≡ true` admits empty
-- constructor lists.
------------------------------------------------------------------------

cnameOf : Ctor → String
cnameOf (ctor n _) = n

allNullary : List Ctor → Bool
allNullary []                 = true
allNullary (ctor _ []    ∷ cs) = allNullary cs
allNullary (ctor _ (_ ∷ _) ∷ _) = false

data ZHPay : Set where
  zhNat  : ZHPay
  zhBit  : ZHPay
  zhUnit : ZHPay
  zhEnum : (dname : String) (cs : List Ctor) → allNullary cs ≡ true → ZHPay

lowerEnum : (dname : String) (cs : List Ctor) (b : Bool) → allNullary cs ≡ b → Maybe ZHPay
lowerEnum dname cs true  eqN = just (zhEnum dname cs eqN)
lowerEnum _     _  false _   = nothing

-- Partial payload filter: accepts `nat` (as unbounded `ℕ`), `bit`,
-- `unit`, and parameter-free all-nullary `dat`, refusing `pair`, `rec`,
-- `vec`, and parameterized or field-carrying `dat`.
lowerZHTy : Ty → Maybe ZHPay
lowerZHTy nat  = just zhNat
lowerZHTy bit  = just zhBit
lowerZHTy unit = just zhUnit
lowerZHTy (pair _ _) = nothing
lowerZHTy (rec _)    = nothing
lowerZHTy (vec _ _)  = nothing
lowerZHTy (dat (mkDecl dname zero cs) []) = lowerEnum dname cs (allNullary cs) refl
lowerZHTy (dat (mkDecl _ (suc _) _) _) = nothing
lowerZHTy (dat (mkDecl _ zero _) (_ ∷ _)) = nothing

zhPayTy : ZHPay → Ty
zhPayTy zhNat            = nat
zhPayTy zhBit            = bit
zhPayTy zhUnit           = unit
zhPayTy (zhEnum dn cs _) = dat (mkDecl dn zero cs) []

lowerEnum-sound : ∀ {dn cs b zp} (eqN : allNullary cs ≡ b) →
                  lowerEnum dn cs b eqN ≡ just zp →
                  zhPayTy zp ≡ dat (mkDecl dn zero cs) []
lowerEnum-sound {b = true} _ refl = refl

lowerZHTy-sound : ∀ {A zp} → lowerZHTy A ≡ just zp → zhPayTy zp ≡ A
lowerZHTy-sound {nat}  refl = refl
lowerZHTy-sound {bit}  refl = refl
lowerZHTy-sound {unit} refl = refl
lowerZHTy-sound {dat (mkDecl _ zero _) []} eq = lowerEnum-sound refl eq

-- Payload representation with a right-inverse section `zhToVal-valToZH`
-- into `{ v : Val (zhPayTy zp) | fits v ≡ true }` (not an isomorphism:
-- repeated constructor names yield multiple `Any` proofs for one `Val`).
ZHWord : ZHPay → Set
ZHWord zhNat            = ℕ
ZHWord zhBit            = Bool
ZHWord zhUnit           = ⊤
ZHWord (zhEnum _ cs _)  = Σ String (λ cn → Any (λ c → cnameOf c ≡ cn) cs)

natToVal : ℕ → Val nat
natToVal zero    = vzero
natToVal (suc n) = vsuc (natToVal n)

natToVal-fits : ∀ n → fits (natToVal n) ≡ true
natToVal-fits zero    = refl
natToVal-fits (suc n) = natToVal-fits n

valToNat : Val nat → ℕ
valToNat vzero    = zero
valToNat (vsuc v) = suc (valToNat v)

private
  false≢true : false ≡ true → ⊥
  false≢true ()

  enum-fits : ∀ dn (csAll cs : List Ctor) (cn : String) →
              allNullary cs ≡ true →
              Any (λ c → cnameOf c ≡ cn) cs →
              fitsCtors cs (mkDecl dn zero csAll) [] cn snil ≡ true
  enum-fits _ _ [] _ _ ()
  enum-fits _ _ (ctor _ (_ ∷ _) ∷ _) _ eqN _ = ⊥-elim (false≢true eqN)
  enum-fits dn csAll (ctor n [] ∷ cs) cn eqN mem with cn ≟ n
  ... | yes′ _   = refl
  ... | no′  ¬eq with mem
  ...   | here n≡cn = ⊥-elim (¬eq (sym n≡cn))
  ...   | there m′  = enum-fits dn csAll cs cn eqN m′

  fits⇒enum : ∀ dn (csAll cs : List Ctor) (cn : String) (sp : Spine) →
              allNullary cs ≡ true →
              fitsCtors cs (mkDecl dn zero csAll) [] cn sp ≡ true →
              Any (λ c → cnameOf c ≡ cn) cs × sp ≡ snil
  fits⇒enum _ _ [] _ _ _ eq = ⊥-elim (false≢true eq)
  fits⇒enum _ _ (ctor _ (_ ∷ _) ∷ _) _ _ eqN _ = ⊥-elim (false≢true eqN)
  fits⇒enum dn csAll (ctor n [] ∷ cs) cn sp eqN eqF with cn ≟ n
  ... | yes′ cn≡n with sp
  ...   | snil        = here (sym cn≡n) , refl
  ...   | scons _ _ _ = ⊥-elim (false≢true eqF)
  fits⇒enum dn csAll (ctor n [] ∷ cs) cn sp eqN eqF | no′ _ =
    let m′ , eqSp = fits⇒enum dn csAll cs cn sp eqN eqF
    in there m′ , eqSp

zhToVal : ∀ (zp : ZHPay) → ZHWord zp → Val (zhPayTy zp)
zhToVal zhNat           n          = natToVal n
zhToVal zhBit           false      = b0
zhToVal zhBit           true       = b1
zhToVal zhUnit          tt         = vtt
zhToVal (zhEnum _ _ _)  (cn , _)   = con cn snil

zhToVal-fits : ∀ (zp : ZHPay) (w : ZHWord zp) → fits (zhToVal zp w) ≡ true
zhToVal-fits zhNat             n         = natToVal-fits n
zhToVal-fits zhBit             false     = refl
zhToVal-fits zhBit             true      = refl
zhToVal-fits zhUnit            tt        = refl
zhToVal-fits (zhEnum dn cs eqN) (cn , m) = enum-fits dn cs cs cn eqN m

valToZH : ∀ (zp : ZHPay) (v : Val (zhPayTy zp)) → fits v ≡ true → ZHWord zp
valToZH zhNat             v          _   = valToNat v
valToZH zhBit             b0         _   = false
valToZH zhBit             b1         _   = true
valToZH zhUnit            vtt        _   = tt
valToZH (zhEnum dn cs eqN) (con cn sp) eqF =
  cn , proj₁ (fits⇒enum dn cs cs cn sp eqN eqF)

natToVal-valToNat : ∀ (v : Val nat) → natToVal (valToNat v) ≡ v
natToVal-valToNat vzero    = refl
natToVal-valToNat (vsuc v) = cong vsuc (natToVal-valToNat v)

zhToVal-valToZH : ∀ (zp : ZHPay) (v : Val (zhPayTy zp)) (fv : fits v ≡ true) →
                  zhToVal zp (valToZH zp v fv) ≡ v
zhToVal-valToZH zhNat              v           _   = natToVal-valToNat v
zhToVal-valToZH zhBit              b0          _   = refl
zhToVal-valToZH zhBit              b1          _   = refl
zhToVal-valToZH zhUnit             vtt         _   = refl
zhToVal-valToZH (zhEnum dn cs eqN) (con cn sp) eqF =
  cong (con cn) (sym (proj₂ (fits⇒enum dn cs cs cn sp eqN eqF)))

-- Filtered state table lowering.
data ZHState : Set where
  zhPay   : Dir → Meta → ZHPay → Dest → ZHState
  zhSplit : Dir → Meta → Dest → Dest → ZHState

lowerZHState : State → Maybe ZHState
lowerZHState (pay d m A k) with lowerZHTy A
... | nothing = nothing
... | just zp = just (zhPay d m zp k)
lowerZHState (split d m kl kr) = just (zhSplit d m kl kr)

lowerZHTable : List State → Maybe (List ZHState)
lowerZHTable []       = just []
lowerZHTable (s ∷ ss) with lowerZHState s | lowerZHTable ss
... | just zs | just zss = just (zs ∷ zss)
... | just _  | nothing  = nothing
... | nothing | _        = nothing

lookup-lowerZH : ∀ (M : List State) (ZH : List ZHState) (idx : ℕ) →
                 lowerZHTable M ≡ just ZH →
                 (M ! idx ≡ nothing × nth ZH idx ≡ nothing)
               ⊎ Σ State (λ s → Σ ZHState (λ zs →
                   M ! idx ≡ just s × nth ZH idx ≡ just zs × lowerZHState s ≡ just zs))
lookup-lowerZH [] .[] _ refl = inj₁ (refl , refl)
lookup-lowerZH (s ∷ ss) ZH zero eq with lowerZHState s in eqS | lowerZHTable ss
... | just zs | just zss rewrite sym (just-injective eq) =
  inj₂ (s , zs , refl , refl , eqS)
lookup-lowerZH (s ∷ ss) ZH (suc idx) eq with lowerZHState s | lowerZHTable ss in eqSS
... | just _  | just zss rewrite sym (just-injective eq) =
  lookup-lowerZH ss zss idx eqSS

-- Abstract two-phase execution over `(M , ZH)`: `zhReady` states are
-- safe points; `zhLatch` states are non-safe intermediate states that
-- hold the target `MachImgState` and commit in one `zhCommit` step.
data ZHMicro (M : List State) : Set where
  zhReady : MachImgState M → ZHMicro M
  zhLatch : (src tgt : MachImgState M) → MachImgStep M src tgt → ZHMicro M

zhTarget : ∀ {M} → ZHMicro M → MachImgState M
zhTarget (zhReady s)     = s
zhTarget (zhLatch _ t _) = t

private
  subst-fits : ∀ {T₁ T₂} (eq : T₁ ≡ T₂) (u : Val T₁) →
               fits u ≡ fits (subst Val eq u)
  subst-fits refl _ = refl

data ZHMicroStep (M : List State) (ZH : List ZHState) : ZHMicro M → ZHMicro M → Set where
  zhFetchPay  : ∀ {idx d m A c k hist zp} {iC : Img M c k}
                (p : M ! idx ≡ just (pay d m A k))
                (pz : nth ZH idx ≡ just (zhPay d m zp k))
                (eqTy : zhPayTy zp ≡ A)
                (w : ZHWord zp) →
                let v  = subst Val eqTy (zhToVal zp w)
                    fv = trans (sym (subst-fits eqTy (zhToVal zp w)))
                               (zhToVal-fits zp w)
                in ZHMicroStep M ZH
                     (zhReady (mkMImg (at idx) (npay d m A c) (ipay p iC) hist))
                     (zhLatch (mkMImg (at idx) (npay d m A c) (ipay p iC) hist)
                              (mkMImg k c iC (say d A v ∷ hist))
                              (misPay p v fv))
  zhFetchSel0 : ∀ {idx d m l r kl kr hist} {iL : Img M l kl} {iR : Img M r kr}
                (p : M ! idx ≡ just (split d m kl kr))
                (pz : nth ZH idx ≡ just (zhSplit d m kl kr)) →
                ZHMicroStep M ZH
                  (zhReady (mkMImg (at idx) (nsplit d m l r) (isplit p iL iR) hist))
                  (zhLatch (mkMImg (at idx) (nsplit d m l r) (isplit p iL iR) hist)
                           (mkMImg kl l iL (sel d b0 ∷ hist))
                           (misSel0 p))
  zhFetchSel1 : ∀ {idx d m l r kl kr hist} {iL : Img M l kl} {iR : Img M r kr}
                (p : M ! idx ≡ just (split d m kl kr))
                (pz : nth ZH idx ≡ just (zhSplit d m kl kr)) →
                ZHMicroStep M ZH
                  (zhReady (mkMImg (at idx) (nsplit d m l r) (isplit p iL iR) hist))
                  (zhLatch (mkMImg (at idx) (nsplit d m l r) (isplit p iL iR) hist)
                           (mkMImg kr r iR (sel d b1 ∷ hist))
                           (misSel1 p))
  zhCommit    : ∀ {src tgt} (st : MachImgStep M src tgt) →
                ZHMicroStep M ZH (zhLatch src tgt st) (zhReady tgt)

ZeroHeapMicroSys : List State → List ZHState → Sys
ZeroHeapMicroSys M ZH = mkSys (ZHMicro M) (ZHMicroStep M ZH)

zhPathMoves : ∀ {M ZH s₁ s₂} →
              Path (ZeroHeapMicroSys M ZH) (zhReady s₁) (zhReady s₂) → List Mv
zhPathMoves pHere = []
zhPathMoves (zhFetchPay {d = d} {A = A} {zp = zp} _ _ eqTy w ∷ₚ (zhCommit _ ∷ₚ rest)) =
  say d A (subst Val eqTy (zhToVal zp w)) ∷ zhPathMoves rest
zhPathMoves (zhFetchSel0 {d = d} _ _ ∷ₚ (zhCommit _ ∷ₚ rest)) =
  sel d b0 ∷ zhPathMoves rest
zhPathMoves (zhFetchSel1 {d = d} _ _ ∷ₚ (zhCommit _ ∷ₚ rest)) =
  sel d b1 ∷ zhPathMoves rest

zhPath-hist : ∀ {M ZH s₁ s₂}
              (pc : Path (ZeroHeapMicroSys M ZH) (zhReady s₁) (zhReady s₂)) →
              MachImgState.hist s₂ ≡ zhPathMoves pc ʳ++ MachImgState.hist s₁
zhPath-hist pHere = refl
zhPath-hist (zhFetchPay _ _ _ _ ∷ₚ (zhCommit _ ∷ₚ rest)) = zhPath-hist rest
zhPath-hist (zhFetchSel0 _ _    ∷ₚ (zhCommit _ ∷ₚ rest)) = zhPath-hist rest
zhPath-hist (zhFetchSel1 _ _    ∷ₚ (zhCommit _ ∷ₚ rest)) = zhPath-hist rest

-- Safe points of `zhMicroSpan` are the `zhReady` states. Each apex step
-- represents a two-step `zhFetch ; zhCommit` path.
data ZHReadyStep (M : List State) (ZH : List ZHState) : MachImgState M → MachImgState M → Set where
  zrsStep : ∀ {s₁ s₂} (stM : MachImgStep M s₁ s₂) →
            Path (ZeroHeapMicroSys M ZH) (zhReady s₁) (zhReady s₂) →
            ZHReadyStep M ZH s₁ s₂

zhMicroSpan : ∀ (M : List State) (ZH : List ZHState) →
              Span (ZeroHeapMicroSys M ZH) (MachineImgSys M)
zhMicroSpan M ZH = mkSpan
  (mkSys (MachImgState M) (ZHReadyStep M ZH))
  (mkMor zhReady (λ { (zrsStep _ pc) → pc }))
  (mkMor (λ s → s) (λ { (zrsStep stM _) → oneStep stM }))

zhMicro-reflectsReach : ∀ {M ZH} → ReflectsReach (zhMicroSpan M ZH)
zhMicro-reflectsReach pHere = pHere
zhMicro-reflectsReach (zhFetchPay p pz eqTy w ∷ₚ (zhCommit st ∷ₚ rest)) =
  zrsStep st (zhFetchPay p pz eqTy w ∷ₚ oneStep (zhCommit st)) ∷ₚ zhMicro-reflectsReach rest
zhMicro-reflectsReach (zhFetchSel0 p pz ∷ₚ (zhCommit st ∷ₚ rest)) =
  zrsStep st (zhFetchSel0 p pz ∷ₚ oneStep (zhCommit st)) ∷ₚ zhMicro-reflectsReach rest
zhMicro-reflectsReach (zhFetchSel1 p pz ∷ₚ (zhCommit st ∷ₚ rest)) =
  zrsStep st (zhFetchSel1 p pz ∷ₚ oneStep (zhCommit st)) ∷ₚ zhMicro-reflectsReach rest

-- Ranked concrete-state simulation (`WeakSim` with `RankBound 1`):
-- relates `zhReady s` (`rank = 0`) to `s` and `zhLatch src tgt st`
-- (`rank = 1`) to `tgt`, advancing the apex via `wsProg` on `zhFetch`
-- and decreasing `rank` from `1` to `0` via `wsStut` on `zhCommit`.
-- Holds unconditionally (no `lowerZHTable` premise needed), whereas
-- `ForwardSim` does not hold because `zhLatch` is not a safe point.
data ZHWeakRel {M : List State} : ZHMicro M → MachImgState M → Set where
  zwrReady : ∀ (s : MachImgState M) → ZHWeakRel (zhReady s) s
  zwrLatch : ∀ {src tgt} (st : MachImgStep M src tgt) → ZHWeakRel (zhLatch src tgt st) tgt

private
  zhTargetEq : ∀ {M} {μ : ZHMicro M} {o} → ZHWeakRel μ o → o ≡ zhTarget μ
  zhTargetEq (zwrReady _) = refl
  zhTargetEq (zwrLatch _) = refl

  zhRank : ∀ {M} {μ : ZHMicro M} {o} → ZHWeakRel μ o → ℕ
  zhRank (zwrReady _) = 0
  zhRank (zwrLatch _) = 1

zhMicro-weakSim : ∀ {M ZH} → WeakSim (zhMicroSpan M ZH)
zhMicro-weakSim {M} {ZH} =
  mkWeakSim ZHWeakRel zhRank zwrReady (λ _ → refl) recPath recBnd step
  where
  recPath : ∀ {μ o} → ZHWeakRel μ o → Path (ZeroHeapMicroSys M ZH) μ (zhReady o)
  recPath (zwrReady _)  = pHere
  recPath (zwrLatch st) = oneStep (zhCommit st)

  recBnd : ∀ {μ o} (r : ZHWeakRel μ o) → pathLen (recPath r) ≤ zhRank r
  recBnd (zwrReady _) = z≤n
  recBnd (zwrLatch _) = s≤s z≤n

  step : ∀ {μ₁ μ₂ o₁} (r₁ : ZHWeakRel μ₁ o₁) → ZHMicroStep M ZH μ₁ μ₂ →
         WeakStep (zhMicroSpan M ZH) ZHWeakRel zhRank o₁ r₁ μ₂
  step (zwrReady _) (zhFetchPay p pz eqTy w) =
    let st = misPay p _ _
    in wsProg (oneStep⁺ (zrsStep st (zhFetchPay p pz eqTy w ∷ₚ oneStep (zhCommit st))))
              (zwrLatch st)
  step (zwrReady _) (zhFetchSel0 p pz) =
    let st = misSel0 p
    in wsProg (oneStep⁺ (zrsStep st (zhFetchSel0 p pz ∷ₚ oneStep (zhCommit st))))
              (zwrLatch st)
  step (zwrReady _) (zhFetchSel1 p pz) =
    let st = misSel1 p
    in wsProg (oneStep⁺ (zrsStep st (zhFetchSel1 p pz ∷ₚ oneStep (zhCommit st))))
              (zwrLatch st)
  step (zwrLatch _) (zhCommit _) =
    wsStut (zwrReady _) (s≤s z≤n)

zhMicro-rankBound : ∀ {M ZH} → RankBound (zhMicro-weakSim {M} {ZH}) 1
zhMicro-rankBound = mkRankBound bnd
  where
  bnd : ∀ {M} {μ : ZHMicro M} {o} (r : ZHWeakRel μ o) → zhRank r ≤ 1
  bnd (zwrReady _) = z≤n
  bnd (zwrLatch _) = s≤s z≤n

-- Observability: 0 steps at `zhReady`, 1 `zhCommit` step at `zhLatch`.
zhMicro-observable : ∀ {M ZH} → Observable (zhMicroSpan M ZH)
zhMicro-observable (zhReady s)      = s , pHere
zhMicro-observable (zhLatch _ t st) = t , oneStep (zhCommit st)

-- Completeness on every payload-filtered protocol (`lowerZHTable M ≡ just ZH`).
-- Because `MachImgState` carries `hist : List Mv`, completeness uses
-- `zhToVal-valToZH` load-bearingly so lowered payload values decode back
-- to the exact abstract payload value `v′`.
zhMicro-complete : ∀ {M ZH} → lowerZHTable M ≡ just ZH → Complete (zhMicroSpan M ZH)
zhMicro-complete {M} {ZH} eqL {o₁ = mkMImg .(at idx) .(npay d m A c) (ipay {n = idx} {d = d} {m = m} {A = A} {c = c} {k = k} p iC) hist}
                 (misPay .p v fv)
  with lookup-lowerZH M ZH idx eqL
... | inj₁ (pNone , _) = ⊥-elim (nothing≢just (trans (sym pNone) p))
... | inj₂ (s , zs , pS , pz , eqLS) with just-injective (trans (sym p) pS)
...   | refl with lowerZHTy A in eqTyL
...     | nothing = ⊥-elim (nothing≢just eqLS)
...     | just zp with just-injective eqLS | lowerZHTy-sound {A = A} eqTyL
...       | refl | eqZp = step zp eqZp p pz v fv
  where
  step : ∀ {A′} zp (eqZp : zhPayTy zp ≡ A′)
         (p′  : M ! idx ≡ just (pay d m A′ k))
         (pz′ : nth ZH idx ≡ just (zhPay d m zp k))
         (v′ : Val A′) (fv′ : fits v′ ≡ true) →
         Σ (MachImgState M)
           (λ o₂ → Path (Span.Apex (zhMicroSpan M ZH))
                        (mkMImg (at idx) (npay d m A′ c) (ipay p′ iC) hist) o₂
                 × o₂ ≡ mkMImg k c iC (say d A′ v′ ∷ hist))
  step zp refl p′ pz′ v′ fv′ =
    let w   = valToZH zp v′ fv′
        stM = misPay p′ (zhToVal zp w) (zhToVal-fits zp w)
        pc  = zhFetchPay {M = M} {ZH = ZH} {iC = iC} p′ pz′ refl w ∷ₚ
              oneStep (zhCommit stM)
    in mkMImg k c iC (say d (zhPayTy zp) (zhToVal zp w) ∷ hist)
     , oneStep (zrsStep stM pc)
     , cong (λ u → mkMImg k c iC (say d (zhPayTy zp) u ∷ hist)) (zhToVal-valToZH zp v′ fv′)

zhMicro-complete {M} {ZH} eqL {o₁ = mkMImg .(at idx) .(nsplit d m l r) (isplit {n = idx} {d = d} {m = m} {l = l} {r = r} {kl = kl} {kr = kr} p iL iR) hist}
                 (misSel0 .p)
  with lookup-lowerZH M ZH idx eqL
... | inj₁ (pNone , _) = ⊥-elim (nothing≢just (trans (sym pNone) p))
... | inj₂ (s , zs , pS , pz , eqLS) with just-injective (trans (sym p) pS)
...   | refl with just-injective eqLS
...     | refl =
  let pc = zhFetchSel0 {M = M} {ZH = ZH} {iL = iL} {iR = iR} p pz ∷ₚ
           oneStep (zhCommit (misSel0 p))
  in mkMImg kl l iL (sel d b0 ∷ hist) , oneStep (zrsStep (misSel0 p) pc) , refl

zhMicro-complete {M} {ZH} eqL {o₁ = mkMImg .(at idx) .(nsplit d m l r) (isplit {n = idx} {d = d} {m = m} {l = l} {r = r} {kl = kl} {kr = kr} p iL iR) hist}
                 (misSel1 .p)
  with lookup-lowerZH M ZH idx eqL
... | inj₁ (pNone , _) = ⊥-elim (nothing≢just (trans (sym pNone) p))
... | inj₂ (s , zs , pS , pz , eqLS) with just-injective (trans (sym p) pS)
...   | refl with just-injective eqLS
...     | refl =
  let pc = zhFetchSel1 {M = M} {ZH = ZH} {iL = iL} {iR = iR} p pz ∷ₚ
           oneStep (zhCommit (misSel1 p))
  in mkMImg kr r iR (sel d b1 ∷ hist) , oneStep (zrsStep (misSel1 p) pc) , refl

------------------------------------------------------------------------
-- Composed 2-layer protocol refinement tower:
--   `NodeSys` ←(machImgSpan)─ `MachineImgSys M`
--             ←(zhMicroSpan)─ `ZeroHeapMicroSys M ZH`
--
-- Satisfies `ReflectsReach`, `Complete`, `Observable`, and
-- unconditional `WeakSim`. Does not satisfy `ForwardSim` because
-- `zhLatch` states are non-safe intermediate states, so
-- `Muro.Tower.transfer-always` does not apply (`climbUp` and
-- `transfer-always-weak` do).
------------------------------------------------------------------------

zhProtoTower : ∀ (M : List State) (ZH : List ZHState) →
               Span (ZeroHeapMicroSys M ZH) NodeSys
zhProtoTower M ZH = zhMicroSpan M ZH ∘ₛ machImgSpan M

zhProto-reflectsReach : ∀ {M ZH} → ReflectsReach (zhProtoTower M ZH)
zhProto-reflectsReach = reflectsReach-comp zhMicro-reflectsReach machImg-reflectsReach

zhProto-complete : ∀ {M ZH} → lowerZHTable M ≡ just ZH → Complete (zhProtoTower M ZH)
zhProto-complete eqL = complete-comp (zhMicro-complete eqL) machImg-complete

zhProto-observable : ∀ {M ZH} → lowerZHTable M ≡ just ZH → Observable (zhProtoTower M ZH)
zhProto-observable eqL =
  observable-comp zhMicro-observable (zhMicro-complete eqL) machImg-observable

zhProto-weakSim : ∀ {M ZH} → WeakSim (zhProtoTower M ZH)
zhProto-weakSim = weakSim-forwardSim-comp zhMicro-weakSim machImg-forwardSim

zhProto-rankBound : ∀ {M ZH} → RankBound (zhProto-weakSim {M} {ZH}) 1
zhProto-rankBound = rankBound-comp machImg-forwardSim zhMicro-rankBound

-- Instantiates `Muro.Tower.transfer-always-weak` on `zhProtoTower`:
-- any safety invariant `PN` of `NodeSys` holds at `(node , hist)` of
-- `zhTarget μ` for *every* reachable `ZHMicro M` state `μ` (`zhReady`
-- safe points and mid-transition `zhLatch` states alike), with no
-- `lowerZHTable` premise.
zhProto-transfer-always :
  ∀ {M ZH} {PN : NodeState → Set} (s₀ : MachImgState M) →
  Always NodeSys (MachImgState.node s₀ , MachImgState.hist s₀) PN →
  Always (ZeroHeapMicroSys M ZH) (zhReady s₀)
    (λ μ → PN (MachImgState.node (zhTarget μ) , MachImgState.hist (zhTarget μ)))
zhProto-transfer-always {M} {ZH} {PN} s₀ =
  let o₀ = sync {S₂ = zhMicroSpan M ZH} {S₁ = machImgSpan M} s₀ s₀ refl
  in transfer-always-weak (zhProtoTower M ZH) zhProto-weakSim {o₀ = o₀}
       (λ { {_} {sync _ _ coh} r pa →
              subst PN (cong (λ z → MachImgState.node z , MachImgState.hist z)
                             (trans (sym coh) (zhTargetEq r))) pa })

-- End-to-end bounded recovery and trace legality via `zhProto-weakSim`:
-- any reachable micro-state `μ` (including mid-latch) recovers in at
-- most 1 step (`pathLen pRec ≤ 1`, via `recLenBound zhProto-rankBound`)
-- to a synced safe point `o` whose exact concrete move sequence
-- `ms = zhPathMoves (runMicro ++ₚ pRec)` satisfies `Muro.Prefix.Leg`
-- and matches the abstract safe point's recorded history. Requires no
-- `lowerZHTable` premise and does not depend on how `climbUp` or
-- `observable-comp` is implemented.
zhProto-climbUp-Leg :
  ∀ (n₀ : Node) (ZH : List ZHState) →
  let M  = table (lowerM n₀)
      s₀ = mkMImg (start (lowerM n₀)) n₀ (img-machine n₀) []
  in ∀ {μ} (runMicro : Path (ZeroHeapMicroSys M ZH) (zhReady s₀) μ) →
     Σ (Sys.State (Span.Apex (zhProtoTower M ZH)))
       (λ o → Σ (Path (ZeroHeapMicroSys M ZH) μ (cState (zhProtoTower M ZH) o))
         (λ pRec →
           let ms = zhPathMoves (runMicro ++ₚ pRec)
           in pathLen pRec ≤ 1
            × Leg ms (eraseN n₀)
            × proj₂ (aState (zhProtoTower M ZH) o) ≡ ms ʳ++ []))
zhProto-climbUp-Leg n₀ ZH {μ} runMicro =
  let M  = table (lowerM n₀)
      s₀ = mkMImg (start (lowerM n₀)) n₀ (img-machine n₀) []
      o₀ = sync {S₂ = zhMicroSpan M ZH} {S₁ = machImgSpan M} s₀ s₀ refl
      ws = zhProto-weakSim {M = M} {ZH = ZH}
      o , pApex , r = weakPath (zhProtoTower M ZH) ws {o₁ = o₀} runMicro
      pRec  = WeakSim.relRec ws {μ} {o} r
      pNode = aPath (zhProtoTower M ZH) pApex
      eqH₁  = zhPath-hist (runMicro ++ₚ pRec)
      eqH₂  = nodePath-hist pNode
      eqMv  = reverse-injective (trans (sym eqH₂) (trans (sym (cong MachImgState.hist (Sync.coh o))) eqH₁))
      leg   = subst (λ ms → Leg ms (eraseN n₀)) eqMv (nodePath⇒Leg pNode)
      eqH   = trans eqH₂ (cong (_ʳ++ []) eqMv)
  in o , pRec , recLenBound (zhProto-rankBound {M} {ZH}) {μ} {o} r , leg , eqH

-- Companion trace-climbing corollary via `Muro.Tower.climbUp`
-- (`ReflectsReach` + `Observable`, under `lowerZHTable M ≡ just ZH`).
zhProto-obs-climbUp :
  ∀ (n₀ : Node) (ZH : List ZHState) →
  let M  = table (lowerM n₀)
      s₀ = mkMImg (start (lowerM n₀)) n₀ (img-machine n₀) []
  in (eqL : lowerZHTable M ≡ just ZH) →
     ∀ {μ} (runMicro : Path (ZeroHeapMicroSys M ZH) (zhReady s₀) μ) →
     Σ (Sys.State (Span.Apex (zhProtoTower M ZH)))
       (λ o → Σ (Path (ZeroHeapMicroSys M ZH) μ (cState (zhProtoTower M ZH) o))
         (λ pRec →
           (o , pRec) ≡ zhProto-observable eqL μ
           × Leg (zhPathMoves (runMicro ++ₚ pRec)) (eraseN n₀)))
zhProto-obs-climbUp n₀ ZH eqL {μ} runMicro =
  let M  = table (lowerM n₀)
      s₀ = mkMImg (start (lowerM n₀)) n₀ (img-machine n₀) []
      o₀ = sync {S₂ = zhMicroSpan M ZH} {S₁ = machImgSpan M} s₀ s₀ refl
      o , pRec , eqObs , pNode =
        climbUp (zhProtoTower M ZH) zhProto-reflectsReach (zhProto-observable eqL) {o₀ = o₀} runMicro
      eqH₁ = zhPath-hist (runMicro ++ₚ pRec)
      eqH₂ = nodePath-hist pNode
      eqMv = reverse-injective (trans (sym eqH₂) (trans (sym (cong MachImgState.hist (Sync.coh o))) eqH₁))
  in o , pRec , eqObs , subst (λ ms → Leg ms (eraseN n₀)) eqMv (nodePath⇒Leg pNode)

-- End-to-end completeness: every legal `Muro.Prefix.Leg` prefix of a
-- payload-filtered protocol is realized by a concrete two-phase run
-- whose exact move sequence equals `ms`.
zhProto-complete-Leg :
  ∀ (n₀ : Node) (ZH : List ZHState) {ms : List Mv} →
  let M  = table (lowerM n₀)
      s₀ = mkMImg (start (lowerM n₀)) n₀ (img-machine n₀) []
  in lowerZHTable M ≡ just ZH →
     Leg ms (eraseN n₀) →
     Σ (MachImgState M)
       (λ s′ → Σ (Path (ZeroHeapMicroSys M ZH) (zhReady s₀) (zhReady s′))
         (λ pc → zhPathMoves pc ≡ ms))
zhProto-complete-Leg n₀ ZH {ms} eqL leg =
  let M  = table (lowerM n₀)
      s₀ = mkMImg (start (lowerM n₀)) n₀ (img-machine n₀) []
      o₀ = sync {S₂ = zhMicroSpan M ZH} {S₁ = machImgSpan M} s₀ s₀ refl
      _ , pNode , _ = leg⇒nodePath n₀ [] leg
      o₂ , pApex , eqA = liftPath (zhProtoTower M ZH) (zhProto-complete eqL) {o₁ = o₀} pNode
      pc = cPath (zhProtoTower M ZH) pApex
      eqH₁ = zhPath-hist pc
      eqH₂ = trans (cong MachImgState.hist (Sync.coh o₂)) (cong proj₂ eqA)
      eqMv = reverse-injective (trans (sym eqH₁) eqH₂)
  in Sync.lo o₂ , pc , eqMv

------------------------------------------------------------------------
-- Part 5: Bidirectional cross-machine protocol migration
-- (`ZeroHeapMicroSys M ZH ↔ MachineImgSys M`) via `Muro.Tower.Migrate`.
------------------------------------------------------------------------

-- Interrupt two-phase `ZeroHeapMicroSys M ZH` at any reachable state
-- `μ` (including mid-latch `zhLatch`) and migrate to 1-step
-- `MachineImgSys M` (requires no `lowerZHTable` premise).
zhToMach-migrate :
  ∀ (n₀ : Node) (ZH : List ZHState) →
  let M  = table (lowerM n₀)
      s₀ = mkMImg (start (lowerM n₀)) n₀ (img-machine n₀) []
      o₀ = sync {S₂ = zhMicroSpan M ZH} {S₁ = machImgSpan M} s₀ s₀ refl
  in ∀ {μ} → Path (ZeroHeapMicroSys M ZH) (zhReady s₀) μ →
     Migrated (zhProtoTower M ZH) (machImgSpan M) o₀ μ
zhToMach-migrate n₀ ZH runMicro =
  let M  = table (lowerM n₀)
      s₀ = mkMImg (start (lowerM n₀)) n₀ (img-machine n₀) []
  in migrateWeakOn (zhProtoTower M ZH) (machImgSpan M) zhProto-weakSim
       (enterViaComplete (machImgSpan M) machImg-complete s₀ refl)
       runMicro

zhToMach-recBound :
  ∀ (n₀ : Node) (ZH : List ZHState) →
  let M  = table (lowerM n₀)
      s₀ = mkMImg (start (lowerM n₀)) n₀ (img-machine n₀) []
  in ∀ {μ} (runMicro : Path (ZeroHeapMicroSys M ZH) (zhReady s₀) μ) →
     pathLen (Migrated.recPath (zhToMach-migrate n₀ ZH runMicro)) ≤ 1
zhToMach-recBound n₀ ZH runMicro =
  let M  = table (lowerM n₀)
      s₀ = mkMImg (start (lowerM n₀)) n₀ (img-machine n₀) []
      o₀ = sync {S₂ = zhMicroSpan M ZH} {S₁ = machImgSpan M} s₀ s₀ refl
  in migrateWeakOn-recBound
       {S₁ = zhProtoTower M ZH} {S₂ = machImgSpan M}
       {ws₁ = zhProto-weakSim} (zhProto-rankBound {M = M} {ZH = ZH}) {o₁₀ = o₀}
       (enterViaComplete (machImgSpan M) machImg-complete s₀ refl)
       runMicro

zhToMach-resume-Leg :
  ∀ (n₀ : Node) (ZH : List ZHState) →
  let M  = table (lowerM n₀)
      s₀ = mkMImg (start (lowerM n₀)) n₀ (img-machine n₀) []
  in ∀ {μ} (runMicro : Path (ZeroHeapMicroSys M ZH) (zhReady s₀) μ) →
     let m = zhToMach-migrate n₀ ZH runMicro
     in ∀ {s₂} (runMach : Path (MachineImgSys M) (resumeState m) s₂) →
        Σ (Path NodeSys (n₀ , []) (MachImgState.node s₂ , MachImgState.hist s₂))
          (λ pTotal →
            Leg (nodePathMoves pTotal) (eraseN n₀)
            × MachImgState.hist s₂ ≡ nodePathMoves pTotal ʳ++ [])
zhToMach-resume-Leg n₀ ZH runMicro runMach =
  let M              = table (lowerM n₀)
      m              = zhToMach-migrate n₀ ZH runMicro
      _ , _ , pTotal = migrate-resume-obs (machImgSpan M) machImg-reflectsReach machImg-observable m runMach
  in pTotal , nodePath⇒Leg pTotal , nodePath-hist pTotal

-- Interrupt `MachineImgSys M` and migrate into two-phase
-- `ZeroHeapMicroSys M ZH` (under `lowerZHTable M ≡ just ZH`).
machToZh-migrate :
  ∀ (n₀ : Node) (ZH : List ZHState) →
  let M  = table (lowerM n₀)
      s₀ = mkMImg (start (lowerM n₀)) n₀ (img-machine n₀) []
  in lowerZHTable M ≡ just ZH →
     ∀ {s₁} → Path (MachineImgSys M) s₀ s₁ →
     Migrated (machImgSpan M) (zhProtoTower M ZH) s₀ s₁
machToZh-migrate n₀ ZH eqL runMach =
  let M  = table (lowerM n₀)
      s₀ = mkMImg (start (lowerM n₀)) n₀ (img-machine n₀) []
      o₀ = sync {S₂ = zhMicroSpan M ZH} {S₁ = machImgSpan M} s₀ s₀ refl
  in migrateObsOn (machImgSpan M) (zhProtoTower M ZH)
       machImg-reflectsReach machImg-observable
       (enterViaComplete (zhProtoTower M ZH) (zhProto-complete eqL) o₀ refl)
       runMach

machToZh-resume-Leg :
  ∀ (n₀ : Node) (ZH : List ZHState) →
  let M  = table (lowerM n₀)
      s₀ = mkMImg (start (lowerM n₀)) n₀ (img-machine n₀) []
  in (eqL : lowerZHTable M ≡ just ZH) →
     ∀ {s₁} (runMach : Path (MachineImgSys M) s₀ s₁) →
     let m = machToZh-migrate n₀ ZH eqL runMach
     in ∀ {μ₂} (runMicro : Path (ZeroHeapMicroSys M ZH) (resumeState m) μ₂) →
        Σ (Sys.State (Span.Apex (zhProtoTower M ZH)))
          (λ o₂′ → Path (ZeroHeapMicroSys M ZH) μ₂ (cState (zhProtoTower M ZH) o₂′)
                 × Σ (Path NodeSys (n₀ , []) (aState (zhProtoTower M ZH) o₂′))
                     (λ pTotal → Leg (nodePathMoves pTotal) (eraseN n₀)))
machToZh-resume-Leg n₀ ZH eqL runMach runMicro =
  let M                    = table (lowerM n₀)
      m                    = machToZh-migrate n₀ ZH eqL runMach
      o₂′ , pRec₂ , _ , pT = migrate-resume-weak (zhProtoTower M ZH) zhProto-weakSim m runMicro
  in o₂′ , pRec₂ , pT , nodePath⇒Leg pT
