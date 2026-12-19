------------------------------------------------------------------------
-- Pillar 3: Factoring keyed-family cone reductions, session state
-- machines, and partial zero-heap protocol backends into `Muro.Tower`.
--
-- 1. Keyed-family cone-of-influence span (`coneSpan`):
--    Wraps `Muro.Family.Cone` (`FullStep` → 0 or 1 `ConeStep`) as a
--    `ForwardSim` span in `Muro.Tower` and derives universal safety
--    transfer (`cone-always-via-tower`) directly from
--    `Muro.Tower.transfer-always`.
--
-- 2. Session protocol → `Muro.IR.Session.Machine` span (`machImgSpan`):
--    Connects source protocol transitions (`NodeSys`, proved equivalent
--    to `Muro.Prefix.Leg` via `nodePath⇒Leg` and `leg⇒nodePath`) to
--    lowered state tables (`Machine`), proving `FullLegC`, `ForwardSim`,
--    `Complete`, and `Observable`.
--
-- 3. Partial zero-heap stepper backend (`lowerZHTy`, `lowerZHTable`,
--    `ZeroHeapMicroSys`):
--    Formalizes the zero-heap session fragment (`Nat`, `Bit`, `Unit`,
--    and parameter-free all-nullary declared `data`; refusing heap
--    payloads `pair`, `rec`, `vec`, and field-carrying `data`) with an
--    interruptible 2-phase register machine (`zhReady` safe points and
--    `zhLatch` mid-transition micro-states).
--
-- 4. Vertical composition (`zhProtoTower = zhMicroSpan ∘ₛ machImgSpan`):
--    Applies `full-comp`, `forwardSim-comp`, `complete-comp`,
--    `observable-comp`, and `climbUp` so any accepted protocol executes
--    completely on the zero-heap stepper and any interrupted micro-state
--    climbs back up to a valid `Muro.Prefix.Leg` protocol prefix.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Muro.Tower.Protocol where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Data.String.Properties using (_≟_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using () renaming (yes to yes′; no to no′)

import Muro.Family.Unified as Unified
import Muro.Family.Cone as Cone
open import Muro.Session
  using ( Fld; Ctor; ctor; Decl; mkDecl; ctorsOf
        ; Ty; nat; bit; unit; pair; rec; vec; dat
        ; Spine; snil; scons
        ; Val; b0; b1; tup; rep; con; fits; fitsCtors )
  renaming (zero to vzero; suc to vsuc; tt to vtt)
open import Muro.Prefix
  using ( Dir; out; inn; Mv; say; sel; Leg; halt
        ; go-send; go-recv; go-c0; go-c1; go-b0; go-b1 )
open import Muro.IR.Session.Machine
  using ( Meta; Node; nend; npay; nsplit; eraseN; payP; splitP
        ; Dest; done; at; State; pay; split; _!_
        ; Machine; start; table; lowerM
        ; Img; iend; ipay; isplit; img-machine
        ; leg-pay; leg-sel0; leg-sel1 )
open import Muro.Tower
  using ( Sys; mkSys; Path; _∷ₚ_; oneStep; _++ₚ_
        ; Mor; mkMor; Span; mkSpan; cState; aState
        ; FullLegC; ForwardSim; Complete; Observable; Always
        ; Sync; sync
        ; _∘ₛ_; full-comp; forwardSim-comp; complete-comp; observable-comp
        ; climbUp; transfer-always )
  renaming (here to pHere)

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

-- Deriving `Cone.cone-always-sound` directly from `Muro.Tower.transfer-always`!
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
-- Part 2: Session protocol (`NodeSys`) ↔ `Muro.Prefix.Leg` and
-- `Muro.IR.Session.Machine` lowering span.
------------------------------------------------------------------------

data NodeStep : Node → Node → Set where
  nsPay  : ∀ {d m A k} (v : Val A) → fits v ≡ true → NodeStep (npay d m A k) k
  nsSel0 : ∀ {d m l r} → NodeStep (nsplit d m l r) l
  nsSel1 : ∀ {d m l r} → NodeStep (nsplit d m l r) r

NodeSys : Sys
NodeSys = mkSys Node NodeStep

nodePath⇒Leg : ∀ {n n′} → Path NodeSys n n′ → Σ (List Mv) (λ ms → Leg ms (eraseN n))
nodePath⇒Leg pHere = [] , halt
nodePath⇒Leg (nsPay {d = d} v fv ∷ₚ rest) =
  let ms , leg = nodePath⇒Leg rest
  in (say d _ v ∷ ms) , leg-pay d fv leg
nodePath⇒Leg (nsSel0 {d = d} ∷ₚ rest) =
  let ms , leg = nodePath⇒Leg rest
  in (sel d b0 ∷ ms) , leg-sel0 d leg
nodePath⇒Leg (nsSel1 {d = d} ∷ₚ rest) =
  let ms , leg = nodePath⇒Leg rest
  in (sel d b1 ∷ ms) , leg-sel1 d leg

leg⇒nodePath : ∀ (n : Node) {ms} → Leg ms (eraseN n) → Σ Node (λ n′ → Path NodeSys n n′)
leg⇒nodePath nend                    halt           = nend , pHere
leg⇒nodePath (npay out m A k)        halt                  = npay out m A k , pHere
leg⇒nodePath (npay out _ _ k)        (go-send {v = v} fv l) = let n′ , p = leg⇒nodePath k l in n′ , (nsPay v fv ∷ₚ p)
leg⇒nodePath (npay inn m A k)        halt                  = npay inn m A k , pHere
leg⇒nodePath (npay inn _ _ k)        (go-recv {v = v} fv l) = let n′ , p = leg⇒nodePath k l in n′ , (nsPay v fv ∷ₚ p)
leg⇒nodePath (nsplit out m l r)      halt           = nsplit out m l r , pHere
leg⇒nodePath (nsplit out _ l _)      (go-c0 lg)     = let n′ , p = leg⇒nodePath l lg in n′ , (nsSel0 ∷ₚ p)
leg⇒nodePath (nsplit out _ _ r)      (go-c1 lg)     = let n′ , p = leg⇒nodePath r lg in n′ , (nsSel1 ∷ₚ p)
leg⇒nodePath (nsplit inn m l r)      halt           = nsplit inn m l r , pHere
leg⇒nodePath (nsplit inn _ l _)      (go-b0 lg)     = let n′ , p = leg⇒nodePath l lg in n′ , (nsSel0 ∷ₚ p)
leg⇒nodePath (nsplit inn _ _ r)      (go-b1 lg)     = let n′ , p = leg⇒nodePath r lg in n′ , (nsSel1 ∷ₚ p)

-- Well-imaged machine configurations (`Σ Dest (λ d → Σ Node (λ n → Img M n d))`)
-- and raw machine configurations (`Dest`).
data MachStep (M : List State) : Dest → Dest → Set where
  msPay  : ∀ {idx d m A k} (v : Val A) →
           M ! idx ≡ just (pay d m A k) → fits v ≡ true →
           MachStep M (at idx) k
  msSel0 : ∀ {idx d m kl kr} →
           M ! idx ≡ just (split d m kl kr) →
           MachStep M (at idx) kl
  msSel1 : ∀ {idx d m kl kr} →
           M ! idx ≡ just (split d m kl kr) →
           MachStep M (at idx) kr

MachineSys : List State → Sys
MachineSys M = mkSys Dest (MachStep M)

record MachImgState (M : List State) : Set where
  constructor mkMImg
  field
    dest  : Dest
    node  : Node
    isImg : Img M node dest

private
  just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  just-inj refl = refl

  pay-inj : ∀ {d₁ d₂ m₁ m₂ A₁ A₂ k₁ k₂} →
            pay d₁ m₁ A₁ k₁ ≡ pay d₂ m₂ A₂ k₂ →
            d₁ ≡ d₂ × m₁ ≡ m₂ × A₁ ≡ A₂ × k₁ ≡ k₂
  pay-inj refl = refl , refl , refl , refl

  split-inj : ∀ {d₁ d₂ m₁ m₂ l₁ l₂ r₁ r₂} →
              split d₁ m₁ l₁ r₁ ≡ split d₂ m₂ l₂ r₂ →
              d₁ ≡ d₂ × m₁ ≡ m₂ × l₁ ≡ l₂ × r₁ ≡ r₂
  split-inj refl = refl , refl , refl , refl

  pay≢split : ∀ {d₁ m₁ A k d₂ m₂ kl kr} → pay d₁ m₁ A k ≡ split d₂ m₂ kl kr → ⊥
  pay≢split ()

data MachImgStep (M : List State) : MachImgState M → MachImgState M → Set where
  misPay  : ∀ {idx d m A c k} {iC : Img M c k} (p : M ! idx ≡ just (pay d m A k))
            (v : Val A) (fv : fits v ≡ true) →
            MachImgStep M (mkMImg (at idx) (npay d m A c) (ipay p iC))
                          (mkMImg k c iC)
  misSel0 : ∀ {idx d m l r kl kr} {iL : Img M l kl} {iR : Img M r kr}
            (p : M ! idx ≡ just (split d m kl kr)) →
            MachImgStep M (mkMImg (at idx) (nsplit d m l r) (isplit p iL iR))
                          (mkMImg kl l iL)
  misSel1 : ∀ {idx d m l r kl kr} {iL : Img M l kl} {iR : Img M r kr}
            (p : M ! idx ≡ just (split d m kl kr)) →
            MachImgStep M (mkMImg (at idx) (nsplit d m l r) (isplit p iL iR))
                          (mkMImg kr r iR)

MachineImgSys : List State → Sys
MachineImgSys M = mkSys (MachImgState M) (MachImgStep M)

machImgToNodeMor : ∀ (M : List State) → Mor (MachineImgSys M) NodeSys
machImgToNodeMor _ = mkMor MachImgState.node
  (λ { (misPay _ v fv) → oneStep (nsPay v fv)
     ; (misSel0 _)     → oneStep nsSel0
     ; (misSel1 _)     → oneStep nsSel1 })

machImgSpan : ∀ (M : List State) → Span (MachineImgSys M) NodeSys
machImgSpan M = mkSpan
  (MachineImgSys M)
  (mkMor (λ s → s) oneStep)
  (machImgToNodeMor M)

machImg-full : ∀ {M} → FullLegC (machImgSpan M)
machImg-full p = p

machImg-forwardSim : ∀ {M} → ForwardSim (machImgSpan M)
machImg-forwardSim st = _ , oneStep st , refl

machImg-complete : ∀ {M} → Complete (machImgSpan M)
machImg-complete {o₁ = mkMImg _ _ (ipay p _)}      (nsPay v fv) = _ , oneStep (misPay p v fv) , refl
machImg-complete {o₁ = mkMImg _ _ (isplit p _ _)}  nsSel0       = _ , oneStep (misSel0 p) , refl
machImg-complete {o₁ = mkMImg _ _ (isplit p _ _)}  nsSel1       = _ , oneStep (misSel1 p) , refl

machImg-observable : ∀ {M} → Observable (machImgSpan M)
machImg-observable s = s , pHere

-- Also connect raw `MachineSys M` directly to `MachineImgSys M` via `ForwardSim` + `Complete`!
machRawToImgSpan : ∀ (M : List State) → Span (MachineSys M) (MachineImgSys M)
machRawToImgSpan M = mkSpan
  (MachineImgSys M)
  (mkMor MachImgState.dest
         (λ { (misPay p v fv) → oneStep (msPay v p fv)
            ; (misSel0 p)     → oneStep (msSel0 p)
            ; (misSel1 p)     → oneStep (msSel1 p) }))
  (mkMor (λ s → s) oneStep)

machRaw-forwardSim : ∀ {M} → ForwardSim (machRawToImgSpan M)
machRaw-forwardSim {o₁ = mkMImg .(at _) .(npay _ _ _ _) (ipay p iC)} (msPay v q fv) =
  let eqD , eqM , eqA , eqK = pay-inj (just-inj (trans (sym p) q))
  in step eqD eqM eqA eqK p q iC v fv
  where
  step : ∀ {M idx d₁ d₂ m₁ m₂ A₁ A₂ c k₁ k₂} →
         d₁ ≡ d₂ → m₁ ≡ m₂ → A₁ ≡ A₂ → k₁ ≡ k₂ →
         (p₁ : M ! idx ≡ just (pay d₁ m₁ A₁ k₁)) →
         (q₁ : M ! idx ≡ just (pay d₂ m₂ A₂ k₂)) →
         (iC₁ : Img M c k₁) (v₁ : Val A₂) (fv₁ : fits v₁ ≡ true) →
         Σ (MachImgState M)
           (λ o₂ → Path (MachineImgSys M) (mkMImg (at idx) (npay d₁ m₁ A₁ c) (ipay p₁ iC₁)) o₂
                 × MachImgState.dest o₂ ≡ k₂)
  step refl refl refl refl p₁ _ iC₁ v₁ fv₁ =
    mkMImg _ _ iC₁ , oneStep (misPay p₁ v₁ fv₁) , refl
machRaw-forwardSim {o₁ = mkMImg _ _ (ipay p _)} (msSel0 q) =
  ⊥-elim (pay≢split (just-inj (trans (sym p) q)))
machRaw-forwardSim {o₁ = mkMImg _ _ (ipay p _)} (msSel1 q) =
  ⊥-elim (pay≢split (just-inj (trans (sym p) q)))
machRaw-forwardSim {o₁ = mkMImg _ _ (isplit p _ _)} (msPay _ q _) =
  ⊥-elim (pay≢split (just-inj (trans (sym q) p)))
machRaw-forwardSim {o₁ = mkMImg .(at _) .(nsplit _ _ _ _) (isplit p iL iR)} (msSel0 q) =
  let eqD , eqM , eqL , eqR = split-inj (just-inj (trans (sym p) q))
  in step eqD eqM eqL eqR p iL iR
  where
  step : ∀ {M idx d₁ d₂ m₁ m₂ l r kl₁ kl₂ kr₁ kr₂} →
         d₁ ≡ d₂ → m₁ ≡ m₂ → kl₁ ≡ kl₂ → kr₁ ≡ kr₂ →
         (p₁ : M ! idx ≡ just (split d₁ m₁ kl₁ kr₁)) →
         (iL₁ : Img M l kl₁) (iR₁ : Img M r kr₁) →
         Σ (MachImgState M)
           (λ o₂ → Path (MachineImgSys M) (mkMImg (at idx) (nsplit d₁ m₁ l r) (isplit p₁ iL₁ iR₁)) o₂
                 × MachImgState.dest o₂ ≡ kl₂)
  step refl refl refl refl p₁ iL₁ _ =
    mkMImg _ _ iL₁ , oneStep (misSel0 p₁) , refl
machRaw-forwardSim {o₁ = mkMImg .(at _) .(nsplit _ _ _ _) (isplit p iL iR)} (msSel1 q) =
  let eqD , eqM , eqL , eqR = split-inj (just-inj (trans (sym p) q))
  in step eqD eqM eqL eqR p iL iR
  where
  step : ∀ {M idx d₁ d₂ m₁ m₂ l r kl₁ kl₂ kr₁ kr₂} →
         d₁ ≡ d₂ → m₁ ≡ m₂ → kl₁ ≡ kl₂ → kr₁ ≡ kr₂ →
         (p₁ : M ! idx ≡ just (split d₁ m₁ kl₁ kr₁)) →
         (iL₁ : Img M l kl₁) (iR₁ : Img M r kr₁) →
         Σ (MachImgState M)
           (λ o₂ → Path (MachineImgSys M) (mkMImg (at idx) (nsplit d₁ m₁ l r) (isplit p₁ iL₁ iR₁)) o₂
                 × MachImgState.dest o₂ ≡ kr₂)
  step refl refl refl refl p₁ _ iR₁ =
    mkMImg _ _ iR₁ , oneStep (misSel1 p₁) , refl

machRaw-complete : ∀ {M} → Complete (machRawToImgSpan M)
machRaw-complete st = _ , oneStep st , refl

------------------------------------------------------------------------
-- Part 3: Partial zero-heap stepper backend (`ZeroHeapMicroSys`),
-- modeling Cortex-M0 `--backend asm` session steppers (`Nat`, `Bit`,
-- `Unit`, and parameter-free all-nullary `data`).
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

-- Partial payload lowering: succeeds iff the payload fits a zero-heap word.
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

-- Unboxed register value for each zero-heap payload, isomorphic to
-- `{ v : Val A | fits v ≡ true }`.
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
  true≢false : true ≡ false → ⊥
  true≢false ()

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

-- Zero-heap state table lowering.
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

infixl 9 _!ᶻ_
_!ᶻ_ : List ZHState → ℕ → Maybe ZHState
[]       !ᶻ _     = nothing
(x ∷ _)  !ᶻ zero  = just x
(_ ∷ xs) !ᶻ suc n = xs !ᶻ n

lookup-lowerZH : ∀ (M : List State) (ZH : List ZHState) (idx : ℕ) →
                 lowerZHTable M ≡ just ZH →
                 (M ! idx ≡ nothing × ZH !ᶻ idx ≡ nothing)
               ⊎ Σ State (λ s → Σ ZHState (λ zs →
                   M ! idx ≡ just s × ZH !ᶻ idx ≡ just zs × lowerZHState s ≡ just zs))
lookup-lowerZH [] .[] _ refl = inj₁ (refl , refl)
lookup-lowerZH (s ∷ ss) ZH zero eq with lowerZHState s in eqS | lowerZHTable ss
... | just zs | just zss rewrite sym (just-inj eq) =
  inj₂ (s , zs , refl , refl , eqS)
lookup-lowerZH (s ∷ ss) ZH (suc idx) eq with lowerZHState s | lowerZHTable ss in eqSS
... | just _  | just zss rewrite sym (just-inj eq) =
  lookup-lowerZH ss zss idx eqSS

-- Interruptible 2-phase zero-heap execution on `(M , ZH)`:
-- `zhReady` states are observable safe points; `zhLatch` states are
-- non-observable mid-instruction register-latch states that commit in
-- one step (`zhCommit`).
data ZHMicro (M : List State) : Set where
  zhReady : MachImgState M → ZHMicro M
  zhLatch : (src tgt : MachImgState M) → MachImgStep M src tgt → ZHMicro M

private
  subst-fits : ∀ {T₁ T₂} (eq : T₁ ≡ T₂) (u : Val T₁) →
               fits u ≡ fits (subst Val eq u)
  subst-fits refl _ = refl

data ZHMicroStep (M : List State) (ZH : List ZHState) : ZHMicro M → ZHMicro M → Set where
  zhFetchPay  : ∀ {idx d m A c k zp} {iC : Img M c k}
                (p : M ! idx ≡ just (pay d m A k))
                (pz : ZH !ᶻ idx ≡ just (zhPay d m zp k))
                (eqTy : zhPayTy zp ≡ A)
                (w : ZHWord zp) →
                let v  = subst Val eqTy (zhToVal zp w)
                    fv = trans (sym (subst-fits eqTy (zhToVal zp w)))
                               (zhToVal-fits zp w)
                in ZHMicroStep M ZH
                     (zhReady (mkMImg (at idx) (npay d m A c) (ipay p iC)))
                     (zhLatch (mkMImg (at idx) (npay d m A c) (ipay p iC))
                              (mkMImg k c iC)
                              (misPay p v fv))
  zhFetchSel0 : ∀ {idx d m l r kl kr} {iL : Img M l kl} {iR : Img M r kr}
                (p : M ! idx ≡ just (split d m kl kr))
                (pz : ZH !ᶻ idx ≡ just (zhSplit d m kl kr)) →
                ZHMicroStep M ZH
                  (zhReady (mkMImg (at idx) (nsplit d m l r) (isplit p iL iR)))
                  (zhLatch (mkMImg (at idx) (nsplit d m l r) (isplit p iL iR))
                           (mkMImg kl l iL)
                           (misSel0 p))
  zhFetchSel1 : ∀ {idx d m l r kl kr} {iL : Img M l kl} {iR : Img M r kr}
                (p : M ! idx ≡ just (split d m kl kr))
                (pz : ZH !ᶻ idx ≡ just (zhSplit d m kl kr)) →
                ZHMicroStep M ZH
                  (zhReady (mkMImg (at idx) (nsplit d m l r) (isplit p iL iR)))
                  (zhLatch (mkMImg (at idx) (nsplit d m l r) (isplit p iL iR))
                           (mkMImg kr r iR)
                           (misSel1 p))
  zhCommit    : ∀ {src tgt} (st : MachImgStep M src tgt) →
                ZHMicroStep M ZH (zhLatch src tgt st) (zhReady tgt)

ZeroHeapMicroSys : List State → List ZHState → Sys
ZeroHeapMicroSys M ZH = mkSys (ZHMicro M) (ZHMicroStep M ZH)

-- Safe points of `zhMicroSpan` are ONLY the `zhReady` states!
-- Each apex transition represents a 2-micro-step `zhFetch ; zhCommit` path.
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

zhMicro-full : ∀ {M ZH} → FullLegC (zhMicroSpan M ZH)
zhMicro-full pHere = pHere
zhMicro-full (zhFetchPay p pz eqTy w ∷ₚ (zhCommit st ∷ₚ rest)) =
  zrsStep st (zhFetchPay p pz eqTy w ∷ₚ oneStep (zhCommit st)) ∷ₚ zhMicro-full rest
zhMicro-full (zhFetchSel0 p pz ∷ₚ (zhCommit st ∷ₚ rest)) =
  zrsStep st (zhFetchSel0 p pz ∷ₚ oneStep (zhCommit st)) ∷ₚ zhMicro-full rest
zhMicro-full (zhFetchSel1 p pz ∷ₚ (zhCommit st ∷ₚ rest)) =
  zrsStep st (zhFetchSel1 p pz ∷ₚ oneStep (zhCommit st)) ∷ₚ zhMicro-full rest

-- Observability: interrupting at `zhReady` needs 0 steps; interrupting
-- mid-instruction at `zhLatch` advances 1 `zhCommit` step to recover a
-- safe point!
zhMicro-observable : ∀ {M ZH} → Observable (zhMicroSpan M ZH)
zhMicro-observable (zhReady s)      = s , pHere
zhMicro-observable (zhLatch _ t st) = t , oneStep (zhCommit st)

-- Completeness on every zero-heap protocol (`lowerZHTable M ≡ just ZH`).
zhMicro-complete : ∀ {M ZH} → lowerZHTable M ≡ just ZH → Complete (zhMicroSpan M ZH)
zhMicro-complete {M} {ZH} eqL {o₁ = mkMImg .(at idx) .(npay d m A c) (ipay {n = idx} {d = d} {m = m} {A = A} {c = c} {k = k} p iC)}
                 (misPay .p v fv)
  with lookup-lowerZH M ZH idx eqL
... | inj₁ (pNone , _) = ⊥-elim (nothing≢just (trans (sym pNone) p))
  where
  nothing≢just : ∀ {B : Set} {x : B} → nothing ≡ just x → ⊥
  nothing≢just ()
... | inj₂ (s , zs , pS , pz , eqLS) with just-inj (trans (sym p) pS)
...   | refl with lowerZHTy A in eqTyL
...     | nothing = ⊥-elim (nothing≢just eqLS)
  where
  nothing≢just : ∀ {B : Set} {x : B} → nothing ≡ just x → ⊥
  nothing≢just ()
...     | just zp with just-inj eqLS | lowerZHTy-sound {A = A} eqTyL
...       | refl | eqZp = step zp eqZp p pz v fv
  where
  step : ∀ {A′} zp (eqZp : zhPayTy zp ≡ A′)
         (p′  : M ! idx ≡ just (pay d m A′ k))
         (pz′ : ZH !ᶻ idx ≡ just (zhPay d m zp k))
         (v′ : Val A′) (fv′ : fits v′ ≡ true) →
         Σ (MachImgState M)
           (λ o₂ → Path (Span.Apex (zhMicroSpan M ZH))
                        (mkMImg (at idx) (npay d m A′ c) (ipay p′ iC)) o₂
                 × o₂ ≡ mkMImg k c iC)
  step zp refl p′ pz′ v′ fv′ =
    let w   = valToZH zp v′ fv′
        stM = misPay p′ (zhToVal zp w) (zhToVal-fits zp w)
        pc  = zhFetchPay {M = M} {ZH = ZH} {iC = iC} p′ pz′ refl w ∷ₚ
              oneStep (zhCommit stM)
    in mkMImg k c iC , oneStep (zrsStep stM pc) , refl

zhMicro-complete {M} {ZH} eqL {o₁ = mkMImg .(at idx) .(nsplit d m l r) (isplit {n = idx} {d = d} {m = m} {l = l} {r = r} {kl = kl} {kr = kr} p iL iR)}
                 (misSel0 .p)
  with lookup-lowerZH M ZH idx eqL
... | inj₁ (pNone , _) = ⊥-elim (nothing≢just (trans (sym pNone) p))
  where
  nothing≢just : ∀ {B : Set} {x : B} → nothing ≡ just x → ⊥
  nothing≢just ()
... | inj₂ (s , zs , pS , pz , eqLS) with just-inj (trans (sym p) pS)
...   | refl with just-inj eqLS
...     | refl =
  let pc = zhFetchSel0 {M = M} {ZH = ZH} {iL = iL} {iR = iR} p pz ∷ₚ
           oneStep (zhCommit (misSel0 p))
  in mkMImg kl l iL , oneStep (zrsStep (misSel0 p) pc) , refl

zhMicro-complete {M} {ZH} eqL {o₁ = mkMImg .(at idx) .(nsplit d m l r) (isplit {n = idx} {d = d} {m = m} {l = l} {r = r} {kl = kl} {kr = kr} p iL iR)}
                 (misSel1 .p)
  with lookup-lowerZH M ZH idx eqL
... | inj₁ (pNone , _) = ⊥-elim (nothing≢just (trans (sym pNone) p))
  where
  nothing≢just : ∀ {B : Set} {x : B} → nothing ≡ just x → ⊥
  nothing≢just ()
... | inj₂ (s , zs , pS , pz , eqLS) with just-inj (trans (sym p) pS)
...   | refl with just-inj eqLS
...     | refl =
  let pc = zhFetchSel1 {M = M} {ZH = ZH} {iL = iL} {iR = iR} p pz ∷ₚ
           oneStep (zhCommit (misSel1 p))
  in mkMImg kr r iR , oneStep (zrsStep (misSel1 p) pc) , refl

------------------------------------------------------------------------
-- Composed 2-layer protocol & partial-backend tower:
--   `NodeSys` ←(machImgSpan)─ `MachineImgSys M`
--             ←(zhMicroSpan)─ `ZeroHeapMicroSys M ZH`
------------------------------------------------------------------------

zhProtoTower : ∀ (M : List State) (ZH : List ZHState) →
               Span (ZeroHeapMicroSys M ZH) NodeSys
zhProtoTower M ZH = zhMicroSpan M ZH ∘ₛ machImgSpan M

zhProto-full : ∀ {M ZH} → FullLegC (zhProtoTower M ZH)
zhProto-full = full-comp zhMicro-full machImg-full

zhProto-complete : ∀ {M ZH} → lowerZHTable M ≡ just ZH → Complete (zhProtoTower M ZH)
zhProto-complete eqL = complete-comp (zhMicro-complete eqL) machImg-complete

-- Rideau's `observable-comp` theorem in action: observability of the
-- interruptible zero-heap micro-machine composes with observability of
-- the session machine via `zhMicro-complete`!
zhProto-observable : ∀ {M ZH} → lowerZHTable M ≡ just ZH → Observable (zhProtoTower M ZH)
zhProto-observable eqL =
  observable-comp zhMicro-observable (zhMicro-complete eqL) machImg-observable

-- End-to-end runtime trace climbing (`climbUp`): any reachable
-- micro-state `μ` of the zero-heap stepper (even interrupted mid-latch!)
-- from lowered protocol `n₀` advances to a synced safe point `o` whose
-- abstract protocol trace is a certified `Muro.Prefix.Leg` prefix!
zhProto-climbUp-Leg :
  ∀ (n₀ : Node) (ZH : List ZHState) →
  let M  = table (lowerM n₀)
      s₀ = mkMImg (start (lowerM n₀)) n₀ (img-machine n₀)
      o₀ = sync {S₂ = zhMicroSpan M ZH} {S₁ = machImgSpan M} s₀ s₀ refl
  in (eqL : lowerZHTable M ≡ just ZH) →
     ∀ {μ} → Path (ZeroHeapMicroSys M ZH) (zhReady s₀) μ →
     Σ (Sys.State (Span.Apex (zhProtoTower M ZH)))
       (λ o → Path (ZeroHeapMicroSys M ZH) μ (cState (zhProtoTower M ZH) o)
            × Σ (List Mv) (λ ms → Leg ms (eraseN n₀)))
zhProto-climbUp-Leg n₀ ZH eqL {μ} runMicro =
  let M  = table (lowerM n₀)
      s₀ = mkMImg (start (lowerM n₀)) n₀ (img-machine n₀)
      o₀ = sync {S₂ = zhMicroSpan M ZH} {S₁ = machImgSpan M} s₀ s₀ refl
      o , pRec , pNode = climbUp (zhProtoTower M ZH) zhProto-full (zhProto-observable eqL) {o₀ = o₀} runMicro
  in o , pRec , nodePath⇒Leg pNode
