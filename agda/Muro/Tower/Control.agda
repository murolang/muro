------------------------------------------------------------------------
-- Front/back control-plane spans, separated authority, zero-IPC handler
-- fusion, and live server hot-swap (`code_change`) over `Muro.Tower`.
--
-- Models a client environment (`Front`) interacting with a server
-- handler (`Back`) over an asynchronous FIFO mailbox (`CoupledSys`,
-- supporting local client steps, asynchronous `cast` messages, and
-- blocking synchronous `call` requests with `reply` delivery):
--
--   1. Separated authority (`IsFrontStep`, `frontPath-backSt`,
--      `frontPath-mailbox-append`, `FrontUnforgeable`, `BackAuthority`,
--      `separated-authority-no-forgery`): front-initiated steps cannot
--      mutate `backSt` or drop/reorder existing mailbox entries, and no
--      reachable state can hold a capability token that the server has
--      not issued.
--   2. Zero-IPC direct handler fusion (`FusedSys`, `fusedToCoupledSpan`,
--      `fusionSpan`, `drainQueue`, `NonFusableCounterexample`):
--      co-located synchronous execution refines `CoupledSys` via
--      `ForwardSim⁺` (`fused-transfer-always`), lifts every fused step
--      into `CoupledSys` (`fusion-complete`), drains any well-queued
--      in-flight mailbox to an empty-mailbox safe point (`drainQueue`),
--      and strictly shrinks empty-mailbox reachability when front steps
--      can observe mid-call waiting states (`NonFusableCounterexample`).
--   3. Live server hot-swap with in-flight mailboxes (`BackSim`,
--      `CodeChangeCoh`, `UpgradeSys`, `upgradeSpan`): upgrades `B₁` to
--      `B₂` via `CC` at any quiescent server point while preserving
--      the active client state (including blocked callers) and pending
--      FIFO mailbox, proving `ForwardSim⁺` (`upgrade-forwardSim⁺`),
--      `Complete` (`upgrade-complete`), `Always` safety transfer
--      (`upgrade-transfer-always`), one-shot capability non-resurrection
--      (`upgrade-cap-stays-spent`, `upgrade-no-cap-reuse`), vertical
--      composition with non-quiescent multi-step callback frames
--      (`nonQuiescentUpgradeTower`, `nonQuiescentUpgrade-weakSim`,
--      `nonQuiescentUpgrade-rankBound`,
--      `nonQuiescentUpgrade-transfer-always`), and a closed reservation
--      hot-upgrade witness + mid-flight counterexample
--      (`ReservationUpgrade`).
--
-- Scope note: `CoupledSys` and `UpgradeSys` model abstract OTP-style
-- client-mailbox-server transitions over `Sys`/`Span`. They do not
-- model Core Erlang decoding, `Muro.Beam.Lower` term compilation, or
-- the Elixir BFS explorer in `lib/muro/beam/`.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Muro.Tower.Control where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Properties using (++-identityʳ; ++-assoc)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≤_; z≤n; s≤s)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; subst; cong; cong₂)
open import Relation.Nullary.Negation.Core using (¬_)

open import Muro.Tower
  using ( Sys; mkSys; Path; here; _∷ₚ_; Path⁺; _∷⁺_
        ; oneStep; oneStep⁺; pathLen; _++ₚ_
        ; Mor; mkMor; Span; mkSpan; idMor
        ; cState; aState; cPath; aPath
        ; ReflectsReach; ForwardSim; ForwardSim⁺
        ; forwardSim⁺⇒forwardSim; forwardSim⁺⇒weakSim
        ; WeakSim; RankBound; weakPath
        ; Complete; Observable; _∘ₛ_
        ; weakSim-forwardSim-comp; rankBound-comp
        ; Always; transfer-always; transfer-always-weak )
open import Muro.Tower.Migrate
  using ( OneShotCap; PathUsesCap; pathUsesCap⇒spent
        ; no-second-cap-use; irreversible-path )

------------------------------------------------------------------------
-- Part 1: Front/Back coupled client-mailbox-server transition system.
------------------------------------------------------------------------

record Front (Cid CallReq CallRep CastMsg : Set) : Set₁ where
  constructor mkFront
  field
    FState    : Set
    FLocal    : FState → FState → Set
    FSendCast : FState → CastMsg → FState → Set
    FSendCall : FState → Cid → CallReq → FState → Set
    FRecvRep  : FState → Cid → CallRep → FState → Set

record Back (CallReq CallRep CastMsg : Set) : Set₁ where
  constructor mkBack
  field
    BState     : Set
    HandleCall : CallReq → BState → CallRep × BState → Set
    HandleCast : CastMsg → BState → BState → Set

detBack : ∀ {CallReq CallRep CastMsg : Set} (S : Set) →
          (CallReq → S → CallRep × S) →
          (CastMsg → S → S) →
          Back CallReq CallRep CastMsg
detBack S onCall onCast = mkBack
  S
  (λ req s out → onCall req s ≡ out)
  (λ msg s s′ → onCast msg s ≡ s′)

data Mail (Cid CallReq CastMsg : Set) : Set where
  mCast : CastMsg → Mail Cid CallReq CastMsg
  mCall : Cid → CallReq → Mail Cid CallReq CastMsg

record CoupledState {Cid CallReq CallRep CastMsg : Set}
                    (F : Front Cid CallReq CallRep CastMsg)
                    (B : Back CallReq CallRep CastMsg) : Set where
  constructor mkCoupled
  field
    frontSt : Front.FState F
    mailbox : List (Mail Cid CallReq CastMsg)
    backSt  : Back.BState B

data CoupledStep {Cid CallReq CallRep CastMsg : Set}
                 (F : Front Cid CallReq CallRep CastMsg)
                 (B : Back CallReq CallRep CastMsg) :
                 CoupledState F B → CoupledState F B → Set where
  csLocal    : ∀ {f f′ q b} →
               Front.FLocal F f f′ →
               CoupledStep F B (mkCoupled f q b) (mkCoupled f′ q b)
  csEnqCast  : ∀ {f f′ q b m} →
               Front.FSendCast F f m f′ →
               CoupledStep F B
                 (mkCoupled f q b)
                 (mkCoupled f′ (q ++ (mCast m ∷ [])) b)
  csEnqCall  : ∀ {f f′ q b cid req} →
               Front.FSendCall F f cid req f′ →
               CoupledStep F B
                 (mkCoupled f q b)
                 (mkCoupled f′ (q ++ (mCall cid req ∷ [])) b)
  csDispCast : ∀ {f q b b′ m} →
               Back.HandleCast B m b b′ →
               CoupledStep F B
                 (mkCoupled f (mCast m ∷ q) b)
                 (mkCoupled f q b′)
  csDispCall : ∀ {f f′ q b b′ cid req rep} →
               Back.HandleCall B req b (rep , b′) →
               Front.FRecvRep F f cid rep f′ →
               CoupledStep F B
                 (mkCoupled f (mCall cid req ∷ q) b)
                 (mkCoupled f′ q b′)

CoupledSys : ∀ {Cid CallReq CallRep CastMsg : Set} →
             Front Cid CallReq CallRep CastMsg →
             Back CallReq CallRep CastMsg → Sys
CoupledSys F B = mkSys (CoupledState F B) (CoupledStep F B)

------------------------------------------------------------------------
-- Part 2: Separated authority and capability non-forgery.
------------------------------------------------------------------------

IsFrontStep : ∀ {Cid CallReq CallRep CastMsg}
              {F : Front Cid CallReq CallRep CastMsg}
              {B : Back CallReq CallRep CastMsg}
              {c₁ c₂ : CoupledState F B} →
              CoupledStep F B c₁ c₂ → Set
IsFrontStep (csLocal _)      = ⊤
IsFrontStep (csEnqCast _)    = ⊤
IsFrontStep (csEnqCall _)    = ⊤
IsFrontStep (csDispCast _)   = ⊥
IsFrontStep (csDispCall _ _) = ⊥

frontStep-backSt : ∀ {Cid CallReq CallRep CastMsg}
                   {F : Front Cid CallReq CallRep CastMsg}
                   {B : Back CallReq CallRep CastMsg}
                   {c₁ c₂ : CoupledState F B}
                   (st : CoupledStep F B c₁ c₂) →
                   IsFrontStep st →
                   CoupledState.backSt c₂ ≡ CoupledState.backSt c₁
frontStep-backSt (csLocal _)    _ = refl
frontStep-backSt (csEnqCast _)  _ = refl
frontStep-backSt (csEnqCall _)  _ = refl

frontStep-mailbox-append :
  ∀ {Cid CallReq CallRep CastMsg}
  {F : Front Cid CallReq CallRep CastMsg}
  {B : Back CallReq CallRep CastMsg}
  {c₁ c₂ : CoupledState F B}
  (st : CoupledStep F B c₁ c₂) →
  IsFrontStep st →
  Σ (List (Mail Cid CallReq CastMsg))
    (λ Δ → CoupledState.mailbox c₂ ≡ CoupledState.mailbox c₁ ++ Δ)
frontStep-mailbox-append {c₁ = mkCoupled _ q _} (csLocal _)   _ =
  [] , sym (++-identityʳ q)
frontStep-mailbox-append (csEnqCast _) _ =
  _ ∷ [] , refl
frontStep-mailbox-append (csEnqCall _) _ =
  _ ∷ [] , refl

data AllFrontSteps {Cid CallReq CallRep CastMsg}
                   {F : Front Cid CallReq CallRep CastMsg}
                   {B : Back CallReq CallRep CastMsg} :
                   ∀ {c₁ c₂} → Path (CoupledSys F B) c₁ c₂ → Set where
  afsHere : ∀ {c} → AllFrontSteps {F = F} {B = B} (here {s = c})
  afsCons : ∀ {c₁ c₂ c₃} {st : CoupledStep F B c₁ c₂}
            {rest : Path (CoupledSys F B) c₂ c₃} →
            IsFrontStep st →
            AllFrontSteps rest →
            AllFrontSteps (st ∷ₚ rest)

frontPath-backSt :
  ∀ {Cid CallReq CallRep CastMsg}
  {F : Front Cid CallReq CallRep CastMsg}
  {B : Back CallReq CallRep CastMsg}
  {c₁ c₂ : CoupledState F B}
  {p : Path (CoupledSys F B) c₁ c₂} →
  AllFrontSteps p →
  CoupledState.backSt c₂ ≡ CoupledState.backSt c₁
frontPath-backSt afsHere = refl
frontPath-backSt {p = st ∷ₚ _} (afsCons fstp rest) =
  trans (frontPath-backSt rest) (frontStep-backSt st fstp)

frontPath-mailbox-append :
  ∀ {Cid CallReq CallRep CastMsg}
  {F : Front Cid CallReq CallRep CastMsg}
  {B : Back CallReq CallRep CastMsg}
  {c₁ c₂ : CoupledState F B}
  {p : Path (CoupledSys F B) c₁ c₂} →
  AllFrontSteps p →
  Σ (List (Mail Cid CallReq CastMsg))
    (λ Δ → CoupledState.mailbox c₂ ≡ CoupledState.mailbox c₁ ++ Δ)
frontPath-mailbox-append {c₁ = mkCoupled _ q _} afsHere =
  [] , sym (++-identityʳ q)
frontPath-mailbox-append {c₁ = c₁} {p = st ∷ₚ _} (afsCons fstp rest) =
  let Δ₁ , eq₁ = frontStep-mailbox-append st fstp
      Δ₂ , eq₂ = frontPath-mailbox-append rest
  in (Δ₁ ++ Δ₂) ,
     trans eq₂ (trans (cong (_++ Δ₂) eq₁) (++-assoc (CoupledState.mailbox c₁) Δ₁ Δ₂))

-- Front steps cannot mint capability tokens out of thin air: tokens held
-- after a front transition were either already held or just delivered in
-- a server `CallRep`.
record FrontUnforgeable {Cid CallReq CallRep CastMsg : Set}
                        (F : Front Cid CallReq CallRep CastMsg)
                        (Tok : Set)
                        (Held : Front.FState F → Tok → Set)
                        (InRep : CallRep → Tok → Set) : Set where
  constructor mkFrontUnforgeable
  field
    localHeld : ∀ {f f′ t} → Front.FLocal F f f′ → Held f′ t → Held f t
    castHeld  : ∀ {f m f′ t} → Front.FSendCast F f m f′ → Held f′ t → Held f t
    callHeld  : ∀ {f cid req f′ t} → Front.FSendCall F f cid req f′ → Held f′ t → Held f t
    replyHeld : ∀ {f cid rep f′ t} → Front.FRecvRep F f cid rep f′ →
                Held f′ t → Held f t ⊎ InRep rep t

-- Server issuance discipline: `Issued` is monotonic across callbacks,
-- and every token returned in a `CallRep` is recorded in `Issued`.
record BackAuthority {CallReq CallRep CastMsg : Set}
                     (B : Back CallReq CallRep CastMsg)
                     (Tok : Set)
                     (Issued : Back.BState B → Tok → Set)
                     (InRep : CallRep → Tok → Set) : Set where
  constructor mkBackAuthority
  field
    callMono   : ∀ {req b rep b′ t} → Back.HandleCall B req b (rep , b′) →
                 Issued b t → Issued b′ t
    castMono   : ∀ {m b b′ t} → Back.HandleCast B m b b′ →
                 Issued b t → Issued b′ t
    replyValid : ∀ {req b rep b′ t} → Back.HandleCall B req b (rep , b′) →
                 InRep rep t → Issued b′ t

NoForgedTokens : ∀ {Cid CallReq CallRep CastMsg Tok}
                 {F : Front Cid CallReq CallRep CastMsg}
                 {B : Back CallReq CallRep CastMsg} →
                 (Front.FState F → Tok → Set) →
                 (Back.BState B → Tok → Set) →
                 CoupledState F B → Set
NoForgedTokens {Tok = Tok} Held Issued c =
  ∀ (t : Tok) → Held (CoupledState.frontSt c) t → Issued (CoupledState.backSt c) t

separated-authority-step :
  ∀ {Cid CallReq CallRep CastMsg Tok}
  {F : Front Cid CallReq CallRep CastMsg}
  {B : Back CallReq CallRep CastMsg}
  {Held : Front.FState F → Tok → Set}
  {Issued : Back.BState B → Tok → Set}
  {InRep : CallRep → Tok → Set} →
  FrontUnforgeable F Tok Held InRep →
  BackAuthority B Tok Issued InRep →
  ∀ {c₁ c₂} → NoForgedTokens Held Issued c₁ →
  CoupledStep F B c₁ c₂ →
  NoForgedTokens Held Issued c₂
separated-authority-step fu _  ok (csLocal l)      t h =
  ok t (FrontUnforgeable.localHeld fu l h)
separated-authority-step fu _  ok (csEnqCast sc)   t h =
  ok t (FrontUnforgeable.castHeld fu sc h)
separated-authority-step fu _  ok (csEnqCall sc)   t h =
  ok t (FrontUnforgeable.callHeld fu sc h)
separated-authority-step _  ba ok (csDispCast hc)  t h =
  BackAuthority.castMono ba hc (ok t h)
separated-authority-step fu ba ok (csDispCall hc rr) t h
  with FrontUnforgeable.replyHeld fu rr h
... | inj₁ hPrev = BackAuthority.callMono ba hc (ok t hPrev)
... | inj₂ inRep = BackAuthority.replyValid ba hc inRep

separated-authority-no-forgery :
  ∀ {Cid CallReq CallRep CastMsg Tok}
  {F : Front Cid CallReq CallRep CastMsg}
  {B : Back CallReq CallRep CastMsg}
  {Held : Front.FState F → Tok → Set}
  {Issued : Back.BState B → Tok → Set}
  {InRep : CallRep → Tok → Set} →
  FrontUnforgeable F Tok Held InRep →
  BackAuthority B Tok Issued InRep →
  ∀ {c₀ : CoupledState F B} →
  NoForgedTokens Held Issued c₀ →
  Always (CoupledSys F B) c₀ (NoForgedTokens Held Issued)
separated-authority-no-forgery _  _  ok₀ here       = ok₀
separated-authority-no-forgery fu ba ok₀ (st ∷ₚ ps) =
  separated-authority-no-forgery fu ba (separated-authority-step fu ba ok₀ st) ps

------------------------------------------------------------------------
-- Part 3: Zero-IPC direct handler fusion (`FusedSys`).
------------------------------------------------------------------------

FusedState : ∀ {Cid CallReq CallRep CastMsg : Set} →
             Front Cid CallReq CallRep CastMsg →
             Back CallReq CallRep CastMsg → Set
FusedState F B = Front.FState F × Back.BState B

data FusedStep {Cid CallReq CallRep CastMsg : Set}
               (F : Front Cid CallReq CallRep CastMsg)
               (B : Back CallReq CallRep CastMsg) :
               FusedState F B → FusedState F B → Set where
  fsLocal : ∀ {f f′ b} →
            Front.FLocal F f f′ →
            FusedStep F B (f , b) (f′ , b)
  fsCast  : ∀ {f f′ b b′ m} →
            Front.FSendCast F f m f′ →
            Back.HandleCast B m b b′ →
            FusedStep F B (f , b) (f′ , b′)
  fsCall  : ∀ {f f₁ f₂ b b′ cid req rep} →
            Front.FSendCall F f cid req f₁ →
            Back.HandleCall B req b (rep , b′) →
            Front.FRecvRep F f₁ cid rep f₂ →
            FusedStep F B (f , b) (f₂ , b′)

FusedSys : ∀ {Cid CallReq CallRep CastMsg : Set} →
           Front Cid CallReq CallRep CastMsg →
           Back CallReq CallRep CastMsg → Sys
FusedSys F B = mkSys (FusedState F B) (FusedStep F B)

fusedToCoupledMor : ∀ {Cid CallReq CallRep CastMsg}
                    (F : Front Cid CallReq CallRep CastMsg)
                    (B : Back CallReq CallRep CastMsg) →
                    Mor (FusedSys F B) (CoupledSys F B)
fusedToCoupledMor F B = mkMor
  (λ { (f , b) → mkCoupled f [] b })
  (λ { (fsLocal l)       → oneStep (csLocal l)
     ; (fsCast sc hc)    → csEnqCast sc ∷ₚ oneStep (csDispCast hc)
     ; (fsCall sc hc rr) → csEnqCall sc ∷ₚ oneStep (csDispCall hc rr) })

-- `FusedSys F B` as a zero-queue implementation of `CoupledSys F B`.
fusedToCoupledSpan : ∀ {Cid CallReq CallRep CastMsg}
                     (F : Front Cid CallReq CallRep CastMsg)
                     (B : Back CallReq CallRep CastMsg) →
                     Span (FusedSys F B) (CoupledSys F B)
fusedToCoupledSpan F B = mkSpan
  (FusedSys F B)
  (idMor (FusedSys F B))
  (fusedToCoupledMor F B)

fusedToCoupled-reflectsReach : ∀ {Cid CallReq CallRep CastMsg}
                               {F : Front Cid CallReq CallRep CastMsg}
                               {B : Back CallReq CallRep CastMsg} →
                               ReflectsReach (fusedToCoupledSpan F B)
fusedToCoupled-reflectsReach p = p

fusedToCoupled-forwardSim⁺ : ∀ {Cid CallReq CallRep CastMsg}
                             {F : Front Cid CallReq CallRep CastMsg}
                             {B : Back CallReq CallRep CastMsg} →
                             ForwardSim⁺ (fusedToCoupledSpan F B)
fusedToCoupled-forwardSim⁺ st = _ , oneStep⁺ st , refl

fusedToCoupled-forwardSim : ∀ {Cid CallReq CallRep CastMsg}
                            {F : Front Cid CallReq CallRep CastMsg}
                            {B : Back CallReq CallRep CastMsg} →
                            ForwardSim (fusedToCoupledSpan F B)
fusedToCoupled-forwardSim {F = F} {B = B} =
  forwardSim⁺⇒forwardSim {S = fusedToCoupledSpan F B} fusedToCoupled-forwardSim⁺

fusedToCoupled-weakSim : ∀ {Cid CallReq CallRep CastMsg}
                         {F : Front Cid CallReq CallRep CastMsg}
                         {B : Back CallReq CallRep CastMsg} →
                         WeakSim (fusedToCoupledSpan F B)
fusedToCoupled-weakSim {F = F} {B = B} =
  forwardSim⁺⇒weakSim {S = fusedToCoupledSpan F B} fusedToCoupled-forwardSim⁺

fusedToCoupled-observable : ∀ {Cid CallReq CallRep CastMsg}
                            {F : Front Cid CallReq CallRep CastMsg}
                            {B : Back CallReq CallRep CastMsg} →
                            Observable (fusedToCoupledSpan F B)
fusedToCoupled-observable fb = fb , here

-- Every safety invariant of the asynchronous mailbox system holds on
-- the zero-IPC fused system.
fused-transfer-always :
  ∀ {Cid CallReq CallRep CastMsg}
  {F : Front Cid CallReq CallRep CastMsg}
  {B : Back CallReq CallRep CastMsg}
  {f₀ : Front.FState F} {b₀ : Back.BState B}
  {P : CoupledState F B → Set} →
  Always (CoupledSys F B) (mkCoupled f₀ [] b₀) P →
  Always (FusedSys F B) (f₀ , b₀) (λ { (f , b) → P (mkCoupled f [] b) })
fused-transfer-always {F = F} {B = B} {f₀} {b₀} {P} =
  transfer-always (fusedToCoupledSpan F B) fusedToCoupled-forwardSim
    {o₀ = f₀ , b₀}
    {PC = λ { (f , b) → P (mkCoupled f [] b) }}
    {PA = P}
    (λ _ pa → pa)

-- Converse span over empty-mailbox safe points (`CoupledSys ← FusedSys`).
fusionSpan : ∀ {Cid CallReq CallRep CastMsg}
             (F : Front Cid CallReq CallRep CastMsg)
             (B : Back CallReq CallRep CastMsg) →
             Span (CoupledSys F B) (FusedSys F B)
fusionSpan F B = mkSpan
  (FusedSys F B)
  (fusedToCoupledMor F B)
  (idMor (FusedSys F B))

fusion-complete : ∀ {Cid CallReq CallRep CastMsg}
                  {F : Front Cid CallReq CallRep CastMsg}
                  {B : Back CallReq CallRep CastMsg} →
                  Complete (fusionSpan F B)
fusion-complete st = _ , oneStep st , refl

-- Draining any well-queued in-flight mailbox in `CoupledSys F B` to an
-- empty-mailbox quiescent safe point in `length q` server dispatches.
record TotalBack {CallReq CallRep CastMsg : Set}
                 (B : Back CallReq CallRep CastMsg) : Set where
  constructor mkTotalBack
  field
    totalCall : ∀ req b → Σ (CallRep × Back.BState B) (Back.HandleCall B req b)
    totalCast : ∀ msg b → Σ (Back.BState B) (Back.HandleCast B msg b)

data WellQueued {Cid CallReq CallRep CastMsg : Set}
                (F : Front Cid CallReq CallRep CastMsg) :
                Front.FState F → List (Mail Cid CallReq CastMsg) → Set where
  wqEmpty : ∀ {f} → WellQueued F f []
  wqCast  : ∀ {f m q} → WellQueued F f q → WellQueued F f (mCast m ∷ q)
  wqCall  : ∀ {f cid req q} →
            (∀ rep → Σ (Front.FState F)
                       (λ f′ → Front.FRecvRep F f cid rep f′ × WellQueued F f′ q)) →
            WellQueued F f (mCall cid req ∷ q)

drainQueue :
  ∀ {Cid CallReq CallRep CastMsg}
  {F : Front Cid CallReq CallRep CastMsg}
  {B : Back CallReq CallRep CastMsg} →
  TotalBack B →
  ∀ {f q} → WellQueued F f q → ∀ b →
  Σ (FusedState F B)
    (λ fb → Σ (Path (CoupledSys F B) (mkCoupled f q b) (cState (fusionSpan F B) fb))
              (λ p → pathLen p ≡ length q))
drainQueue _  wqEmpty       b = (_ , b) , here , refl
drainQueue tb (wqCast wq)   b =
  let b₁ , hc        = TotalBack.totalCast tb _ b
      fb , p , eqLen = drainQueue tb wq b₁
  in fb , (csDispCast hc ∷ₚ p) , cong suc eqLen
drainQueue tb (wqCall k)    b =
  let (rep , b₁) , hc = TotalBack.totalCall tb _ b
      f₁ , rr , wq    = k rep
      fb , p , eqLen  = drainQueue tb wq b₁
  in fb , (csDispCall hc rr ∷ₚ p) , cong suc eqLen

-- Sharpness counterexample: `fusionSpan` does NOT satisfy `ReflectsReach`
-- in general. When a second front transition can fire while a caller is
-- blocked waiting for its reply in the mailbox, `CoupledSys` reaches an
-- empty-mailbox configuration that `FusedSys` can never reach.
module NonFusableCounterexample where

  data FSt : Set where
    fInit fWait fWaitSeen fDonePlain fDoneSeen : FSt

  data FLoc : FSt → FSt → Set where
    obsWaiting : FLoc fWait fWaitSeen

  data FCall : FSt → ⊤ → ⊤ → FSt → Set where
    issueCall : FCall fInit tt tt fWait

  data FRep : FSt → ⊤ → ⊤ → FSt → Set where
    repPlain : FRep fWait     tt tt fDonePlain
    repSeen  : FRep fWaitSeen tt tt fDoneSeen

  ExF : Front ⊤ ⊤ ⊤ ⊤
  ExF = mkFront FSt FLoc (λ _ _ _ → ⊥) FCall FRep

  ExB : Back ⊤ ⊤ ⊤
  ExB = detBack ⊤ (λ _ _ → tt , tt) (λ _ _ → tt)

  coupledReachesSeen :
    Path (CoupledSys ExF ExB)
         (mkCoupled fInit [] tt)
         (mkCoupled fDoneSeen [] tt)
  coupledReachesSeen =
    csEnqCall issueCall ∷ₚ
    csLocal obsWaiting ∷ₚ
    oneStep (csDispCall refl repSeen)

  noFusedStepToSeen : ∀ {s} → FusedStep ExF ExB s (fDoneSeen , tt) → ⊥
  noFusedStepToSeen (fsLocal ())
  noFusedStepToSeen (fsCast () _)
  noFusedStepToSeen (fsCall issueCall _ ())

  noFusedPathToSeen : Path (FusedSys ExF ExB) (fInit , tt) (fDoneSeen , tt) → ⊥
  noFusedPathToSeen (fsLocal () ∷ₚ _)
  noFusedPathToSeen (fsCast () _ ∷ₚ _)
  noFusedPathToSeen (fsCall issueCall _ repPlain ∷ₚ rest) with rest
  ... | fsLocal () ∷ₚ _
  ... | fsCast () _ ∷ₚ _
  ... | fsCall () _ _ ∷ₚ _

  fusion-not-reflectsReach : ¬ ReflectsReach (fusionSpan ExF ExB)
  fusion-not-reflectsReach rr =
    noFusedPathToSeen (rr {o₁ = fInit , tt} {o₂ = fDoneSeen , tt} coupledReachesSeen)

------------------------------------------------------------------------
-- Part 4: Live server hot-swap (`code_change`) with in-flight mailboxes.
------------------------------------------------------------------------

record BackSim {CallReq CallRep CastMsg : Set}
               (B A : Back CallReq CallRep CastMsg) : Set₁ where
  constructor mkBackSim
  field
    Inv     : Back.BState B → Set
    abs     : Back.BState B → Back.BState A
    simCall : ∀ {req b rep b′} → Inv b →
              Back.HandleCall B req b (rep , b′) →
              Inv b′ × Back.HandleCall A req (abs b) (rep , abs b′)
    simCast : ∀ {m b b′} → Inv b →
              Back.HandleCast B m b b′ →
              Inv b′ × Back.HandleCast A m (abs b) (abs b′)

record BackComplete {CallReq CallRep CastMsg : Set}
                    {B A : Back CallReq CallRep CastMsg}
                    (sim : BackSim B A) : Set where
  constructor mkBackComplete
  field
    compCall : ∀ {req b rep a′} → BackSim.Inv sim b →
               Back.HandleCall A req (BackSim.abs sim b) (rep , a′) →
               Σ (Back.BState B)
                 (λ b′ → Back.HandleCall B req b (rep , b′)
                       × BackSim.Inv sim b′
                       × BackSim.abs sim b′ ≡ a′)
    compCast : ∀ {m b a′} → BackSim.Inv sim b →
               Back.HandleCast A m (BackSim.abs sim b) a′ →
               Σ (Back.BState B)
                 (λ b′ → Back.HandleCast B m b b′
                       × BackSim.Inv sim b′
                       × BackSim.abs sim b′ ≡ a′)

data UpgradeState {Cid CallReq CallRep CastMsg : Set}
                  (F : Front Cid CallReq CallRep CastMsg)
                  (B₁ B₂ : Back CallReq CallRep CastMsg) : Set where
  ugV1 : CoupledState F B₁ → UpgradeState F B₁ B₂
  ugV2 : CoupledState F B₂ → UpgradeState F B₁ B₂

-- `usCodeChange` fires at any quiescent server point between callbacks,
-- preserving `frontSt` (including waiting synchronous callers) and the
-- in-flight FIFO `mailbox` so pending messages queued under `B₁` are
-- subsequently dispatched by `B₂`.
data UpgradeStep {Cid CallReq CallRep CastMsg : Set}
                 (F : Front Cid CallReq CallRep CastMsg)
                 (B₁ B₂ : Back CallReq CallRep CastMsg)
                 (CC : Back.BState B₁ → Back.BState B₂ → Set) :
                 UpgradeState F B₁ B₂ → UpgradeState F B₁ B₂ → Set where
  usV1         : ∀ {c c′} →
                 CoupledStep F B₁ c c′ →
                 UpgradeStep F B₁ B₂ CC (ugV1 c) (ugV1 c′)
  usCodeChange : ∀ {f q b₁ b₂} →
                 CC b₁ b₂ →
                 UpgradeStep F B₁ B₂ CC
                   (ugV1 (mkCoupled f q b₁))
                   (ugV2 (mkCoupled f q b₂))
  usV2         : ∀ {c c′} →
                 CoupledStep F B₂ c c′ →
                 UpgradeStep F B₁ B₂ CC (ugV2 c) (ugV2 c′)

UpgradeSys : ∀ {Cid CallReq CallRep CastMsg : Set}
             (F : Front Cid CallReq CallRep CastMsg)
             (B₁ B₂ : Back CallReq CallRep CastMsg)
             (CC : Back.BState B₁ → Back.BState B₂ → Set) → Sys
UpgradeSys F B₁ B₂ CC = mkSys (UpgradeState F B₁ B₂) (UpgradeStep F B₁ B₂ CC)

record CodeChangeCoh {CallReq CallRep CastMsg : Set}
                     {B₁ B₂ A : Back CallReq CallRep CastMsg}
                     (sim₁ : BackSim B₁ A)
                     (sim₂ : BackSim B₂ A)
                     (CC : Back.BState B₁ → Back.BState B₂ → Set) : Set where
  constructor mkCodeChangeCoh
  field
    presInv : ∀ {b₁ b₂} → BackSim.Inv sim₁ b₁ → CC b₁ b₂ → BackSim.Inv sim₂ b₂
    presAbs : ∀ {b₁ b₂} → BackSim.Inv sim₁ b₁ → CC b₁ b₂ →
              BackSim.abs sim₂ b₂ ≡ BackSim.abs sim₁ b₁

data UpgradeApex {Cid CallReq CallRep CastMsg : Set}
                 (F : Front Cid CallReq CallRep CastMsg)
                 {B₁ B₂ A : Back CallReq CallRep CastMsg}
                 (sim₁ : BackSim B₁ A)
                 (sim₂ : BackSim B₂ A) : Set where
  uaV1 : (c : CoupledState F B₁) → BackSim.Inv sim₁ (CoupledState.backSt c) →
         UpgradeApex F sim₁ sim₂
  uaV2 : (c : CoupledState F B₂) → BackSim.Inv sim₂ (CoupledState.backSt c) →
         UpgradeApex F sim₁ sim₂

upgradeConcrete : ∀ {Cid CallReq CallRep CastMsg}
                  {F : Front Cid CallReq CallRep CastMsg}
                  {B₁ B₂ A : Back CallReq CallRep CastMsg}
                  {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A} →
                  UpgradeApex F sim₁ sim₂ → UpgradeState F B₁ B₂
upgradeConcrete (uaV1 c _) = ugV1 c
upgradeConcrete (uaV2 c _) = ugV2 c

upgradeAbstract : ∀ {Cid CallReq CallRep CastMsg}
                  {F : Front Cid CallReq CallRep CastMsg}
                  {B₁ B₂ A : Back CallReq CallRep CastMsg}
                  (sim₁ : BackSim B₁ A) (sim₂ : BackSim B₂ A) →
                  UpgradeApex F sim₁ sim₂ → CoupledState F A
upgradeAbstract sim₁ _    (uaV1 (mkCoupled f q b₁) _) =
  mkCoupled f q (BackSim.abs sim₁ b₁)
upgradeAbstract _    sim₂ (uaV2 (mkCoupled f q b₂) _) =
  mkCoupled f q (BackSim.abs sim₂ b₂)

private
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

data UpgradeApexStep {Cid CallReq CallRep CastMsg : Set}
                     (F : Front Cid CallReq CallRep CastMsg)
                     {B₁ B₂ A : Back CallReq CallRep CastMsg}
                     (sim₁ : BackSim B₁ A)
                     (sim₂ : BackSim B₂ A)
                     {CC : Back.BState B₁ → Back.BState B₂ → Set}
                     (coh : CodeChangeCoh sim₁ sim₂ CC) :
                     UpgradeApex F sim₁ sim₂ → UpgradeApex F sim₁ sim₂ → Set where
  uasStep : ∀ {o₁ o₂} →
            UpgradeStep F B₁ B₂ CC (upgradeConcrete o₁) (upgradeConcrete o₂) →
            Path (CoupledSys F A)
                 (upgradeAbstract sim₁ sim₂ o₁)
                 (upgradeAbstract sim₁ sim₂ o₂) →
            UpgradeApexStep F sim₁ sim₂ coh o₁ o₂

upgradeSpan : ∀ {Cid CallReq CallRep CastMsg}
              (F : Front Cid CallReq CallRep CastMsg)
              {B₁ B₂ A : Back CallReq CallRep CastMsg}
              (sim₁ : BackSim B₁ A)
              (sim₂ : BackSim B₂ A)
              {CC : Back.BState B₁ → Back.BState B₂ → Set}
              (coh : CodeChangeCoh sim₁ sim₂ CC) →
              Span (UpgradeSys F B₁ B₂ CC) (CoupledSys F A)
upgradeSpan F sim₁ sim₂ coh = mkSpan
  (mkSys (UpgradeApex F sim₁ sim₂) (UpgradeApexStep F sim₁ sim₂ coh))
  (mkMor upgradeConcrete (λ { (uasStep stC _) → oneStep stC }))
  (mkMor (upgradeAbstract sim₁ sim₂) (λ { (uasStep _ pA) → pA }))

upgrade-forwardSim⁺ :
  ∀ {Cid CallReq CallRep CastMsg}
  {F : Front Cid CallReq CallRep CastMsg}
  {B₁ B₂ A : Back CallReq CallRep CastMsg}
  {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
  {CC : Back.BState B₁ → Back.BState B₂ → Set}
  (coh : CodeChangeCoh sim₁ sim₂ CC) →
  ForwardSim⁺ (upgradeSpan F sim₁ sim₂ coh)
upgrade-forwardSim⁺ {sim₁ = sim₁} _ {o₁ = uaV1 _ inv₁} (usV1 st₁) =
  let inv₁′ , stA = stepCoupledSim sim₁ inv₁ st₁
  in uaV1 _ inv₁′ , oneStep⁺ (uasStep (usV1 st₁) (oneStep stA)) , refl
upgrade-forwardSim⁺ {F = F} {A = A} {sim₁ = sim₁} {sim₂ = sim₂} coh
                    {o₁ = uaV1 (mkCoupled f q b₁) inv₁} (usCodeChange cc) =
  let inv₂ = CodeChangeCoh.presInv coh inv₁ cc
      eqA  = CodeChangeCoh.presAbs coh inv₁ cc
      pA   = subst (λ a → Path (CoupledSys F A)
                               (mkCoupled f q (BackSim.abs sim₁ b₁))
                               (mkCoupled f q a))
                   (sym eqA) here
  in uaV2 (mkCoupled f q _) inv₂
   , oneStep⁺ (uasStep (usCodeChange cc) pA)
   , refl
upgrade-forwardSim⁺ {sim₂ = sim₂} _ {o₁ = uaV2 _ inv₂} (usV2 st₂) =
  let inv₂′ , stA = stepCoupledSim sim₂ inv₂ st₂
  in uaV2 _ inv₂′ , oneStep⁺ (uasStep (usV2 st₂) (oneStep stA)) , refl

upgrade-forwardSim :
  ∀ {Cid CallReq CallRep CastMsg}
  {F : Front Cid CallReq CallRep CastMsg}
  {B₁ B₂ A : Back CallReq CallRep CastMsg}
  {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
  {CC : Back.BState B₁ → Back.BState B₂ → Set}
  (coh : CodeChangeCoh sim₁ sim₂ CC) →
  ForwardSim (upgradeSpan F sim₁ sim₂ coh)
upgrade-forwardSim {F = F} {sim₁ = sim₁} {sim₂ = sim₂} coh =
  forwardSim⁺⇒forwardSim {S = upgradeSpan F sim₁ sim₂ coh} (upgrade-forwardSim⁺ coh)

upgrade-weakSim :
  ∀ {Cid CallReq CallRep CastMsg}
  {F : Front Cid CallReq CallRep CastMsg}
  {B₁ B₂ A : Back CallReq CallRep CastMsg}
  {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
  {CC : Back.BState B₁ → Back.BState B₂ → Set}
  (coh : CodeChangeCoh sim₁ sim₂ CC) →
  WeakSim (upgradeSpan F sim₁ sim₂ coh)
upgrade-weakSim {F = F} {sim₁ = sim₁} {sim₂ = sim₂} coh =
  forwardSim⁺⇒weakSim {S = upgradeSpan F sim₁ sim₂ coh} (upgrade-forwardSim⁺ coh)

private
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

upgrade-complete :
  ∀ {Cid CallReq CallRep CastMsg}
  {F : Front Cid CallReq CallRep CastMsg}
  {B₁ B₂ A : Back CallReq CallRep CastMsg}
  {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
  {CC : Back.BState B₁ → Back.BState B₂ → Set}
  (coh : CodeChangeCoh sim₁ sim₂ CC) →
  BackComplete sim₁ → BackComplete sim₂ →
  Complete (upgradeSpan F sim₁ sim₂ coh)
upgrade-complete _ bc₁ _   {o₁ = uaV1 c₁ inv₁} stA =
  let c₁′ , st₁ , inv₁′ , eqA = liftCoupledComplete bc₁ c₁ inv₁ stA
      pA = subst (Path (CoupledSys _ _) _) (sym eqA) (oneStep stA)
  in uaV1 c₁′ inv₁′ , oneStep (uasStep (usV1 st₁) pA) , eqA
upgrade-complete _ _   bc₂ {o₁ = uaV2 c₂ inv₂} stA =
  let c₂′ , st₂ , inv₂′ , eqA = liftCoupledComplete bc₂ c₂ inv₂ stA
      pA = subst (Path (CoupledSys _ _) _) (sym eqA) (oneStep stA)
  in uaV2 c₂′ inv₂′ , oneStep (uasStep (usV2 st₂) pA) , eqA

-- Safety invariant transfer across live hot-upgrades (including
-- upgrades fired with non-empty FIFO mailboxes and waiting callers).
upgrade-transfer-always :
  ∀ {Cid CallReq CallRep CastMsg}
  {F : Front Cid CallReq CallRep CastMsg}
  {B₁ B₂ A : Back CallReq CallRep CastMsg}
  {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
  {CC : Back.BState B₁ → Back.BState B₂ → Set}
  (coh : CodeChangeCoh sim₁ sim₂ CC)
  {c₁₀ : CoupledState F B₁}
  (inv₁₀ : BackSim.Inv sim₁ (CoupledState.backSt c₁₀))
  {PA : CoupledState F A → Set}
  {PU : UpgradeState F B₁ B₂ → Set} →
  (∀ o → PA (upgradeAbstract sim₁ sim₂ o) → PU (upgradeConcrete o)) →
  Always (CoupledSys F A)
         (upgradeAbstract sim₁ sim₂ (uaV1 c₁₀ inv₁₀))
         PA →
  Always (UpgradeSys F B₁ B₂ CC) (ugV1 c₁₀) PU
upgrade-transfer-always {F = F} {sim₁ = sim₁} {sim₂ = sim₂}
                        coh {c₁₀} inv₁₀ {PA = PA} {PU = PU} reflect invA =
  transfer-always (upgradeSpan F sim₁ sim₂ coh)
                  (upgrade-forwardSim coh)
                  {o₀ = uaV1 c₁₀ inv₁₀}
                  {PC = PU}
                  {PA = PA}
                  reflect
                  invA

-- Monotonic one-shot capability non-resurrection across live hot-upgrade:
-- any capability exercised in `UpgradeSys` (before or after `usCodeChange`)
-- remains spent and cannot be exercised again on any continuation path.
upgrade-cap-stays-spent :
  ∀ {Cid CallReq CallRep CastMsg}
  {F : Front Cid CallReq CallRep CastMsg}
  {B₁ B₂ A : Back CallReq CallRep CastMsg}
  {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
  {CC : Back.BState B₁ → Back.BState B₂ → Set}
  (coh : CodeChangeCoh sim₁ sim₂ CC)
  (cap : OneShotCap (CoupledSys F A))
  {o₀ : UpgradeApex F sim₁ sim₂}
  {u₁ u₂ : UpgradeState F B₁ B₂}
  (run₁ : Path (UpgradeSys F B₁ B₂ CC) (upgradeConcrete o₀) u₁) →
  let S             = upgradeSpan F sim₁ sim₂ coh
      ws            = upgrade-weakSim coh
      o₁ , pAp₁ , eq₁ = weakPath S ws {o₁ = o₀} run₁
      run₂′         : Path (UpgradeSys F B₁ B₂ CC) u₁ u₂ →
                      Path (UpgradeSys F B₁ B₂ CC) (upgradeConcrete o₁) u₂
      run₂′ r₂      = subst (λ u → Path (UpgradeSys F B₁ B₂ CC) u u₂) (sym eq₁) r₂
  in OneShotCap.Spent cap (upgradeAbstract sim₁ sim₂ o₁) →
     (run₂ : Path (UpgradeSys F B₁ B₂ CC) u₁ u₂) →
     let o₂ , pAp₂ , _ = weakPath S ws {o₁ = o₁} (run₂′ run₂)
         pA₂           = aPath S pAp₂
     in OneShotCap.Spent cap (upgradeAbstract sim₁ sim₂ o₂)
      × ¬ PathUsesCap cap pA₂
upgrade-cap-stays-spent {F = F} {sim₁ = sim₁} {sim₂ = sim₂}
                        coh cap {o₀} run₁ sp₁ run₂ =
  let S               = upgradeSpan F sim₁ sim₂ coh
      ws              = upgrade-weakSim coh
      o₁ , _ , eq₁    = weakPath S ws {o₁ = o₀} run₁
      r₂′             = subst (λ u → Path (UpgradeSys F _ _ _) u _) (sym eq₁) run₂
      o₂ , pAp₂ , _   = weakPath S ws {o₁ = o₁} r₂′
      pA₂             = aPath S pAp₂
  in irreversible-path (OneShotCap.spentMono cap) sp₁ pA₂
   , no-second-cap-use cap sp₁ pA₂

upgrade-no-cap-reuse :
  ∀ {Cid CallReq CallRep CastMsg}
  {F : Front Cid CallReq CallRep CastMsg}
  {B₁ B₂ A : Back CallReq CallRep CastMsg}
  {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
  {CC : Back.BState B₁ → Back.BState B₂ → Set}
  (coh : CodeChangeCoh sim₁ sim₂ CC)
  (cap : OneShotCap (CoupledSys F A))
  {o₀ : UpgradeApex F sim₁ sim₂}
  {u₁ u₂ : UpgradeState F B₁ B₂}
  (run₁ : Path (UpgradeSys F B₁ B₂ CC) (upgradeConcrete o₀) u₁) →
  let S               = upgradeSpan F sim₁ sim₂ coh
      ws              = upgrade-weakSim coh
      o₁ , pAp₁ , eq₁ = weakPath S ws {o₁ = o₀} run₁
      run₂′           : Path (UpgradeSys F B₁ B₂ CC) u₁ u₂ →
                        Path (UpgradeSys F B₁ B₂ CC) (upgradeConcrete o₁) u₂
      run₂′ r₂        = subst (λ u → Path (UpgradeSys F B₁ B₂ CC) u u₂) (sym eq₁) r₂
  in PathUsesCap cap (aPath S pAp₁) →
     (run₂ : Path (UpgradeSys F B₁ B₂ CC) u₁ u₂) →
     let o₂ , pAp₂ , _ = weakPath S ws {o₁ = o₁} (run₂′ run₂)
     in OneShotCap.Spent cap (upgradeAbstract sim₁ sim₂ o₂)
      × ¬ PathUsesCap cap (aPath S pAp₂)
upgrade-no-cap-reuse {F = F} {sim₁ = sim₁} {sim₂ = sim₂}
                     coh cap {o₀} run₁ used₁ =
  let S          = upgradeSpan F sim₁ sim₂ coh
      ws         = upgrade-weakSim coh
      _ , pAp₁ , _ = weakPath S ws {o₁ = o₀} run₁
  in upgrade-cap-stays-spent coh cap run₁
       (pathUsesCap⇒spent cap (aPath S pAp₁) used₁)

-- Vertical composition with a lower non-quiescent callback machine `Lo`
-- (where mid-callback micro-steps recover to quiescent safe points in
-- `≤ k` steps and `usCodeChange` only fires at quiescent points).
nonQuiescentUpgradeTower :
  ∀ {Cid CallReq CallRep CastMsg}
  {RawSys : Sys}
  {F : Front Cid CallReq CallRep CastMsg}
  {B₁ B₂ A : Back CallReq CallRep CastMsg}
  {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
  {CC : Back.BState B₁ → Back.BState B₂ → Set} →
  Span RawSys (UpgradeSys F B₁ B₂ CC) →
  (coh : CodeChangeCoh sim₁ sim₂ CC) →
  Span RawSys (CoupledSys F A)
nonQuiescentUpgradeTower {F = F} {sim₁ = sim₁} {sim₂ = sim₂} lo coh =
  lo ∘ₛ upgradeSpan F sim₁ sim₂ coh

nonQuiescentUpgrade-weakSim :
  ∀ {Cid CallReq CallRep CastMsg}
  {RawSys : Sys}
  {F : Front Cid CallReq CallRep CastMsg}
  {B₁ B₂ A : Back CallReq CallRep CastMsg}
  {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
  {CC : Back.BState B₁ → Back.BState B₂ → Set}
  {lo : Span RawSys (UpgradeSys F B₁ B₂ CC)} →
  WeakSim lo →
  (coh : CodeChangeCoh sim₁ sim₂ CC) →
  WeakSim (nonQuiescentUpgradeTower lo coh)
nonQuiescentUpgrade-weakSim {F = F} {sim₁ = sim₁} {sim₂ = sim₂} {lo = lo} wsLo coh =
  weakSim-forwardSim-comp {S₂ = lo} {S₁ = upgradeSpan F sim₁ sim₂ coh}
                          wsLo (upgrade-forwardSim coh)

nonQuiescentUpgrade-rankBound :
  ∀ {Cid CallReq CallRep CastMsg}
  {RawSys : Sys}
  {F : Front Cid CallReq CallRep CastMsg}
  {B₁ B₂ A : Back CallReq CallRep CastMsg}
  {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
  {CC : Back.BState B₁ → Back.BState B₂ → Set}
  {lo : Span RawSys (UpgradeSys F B₁ B₂ CC)}
  {wsLo : WeakSim lo} {k : ℕ} →
  RankBound wsLo k →
  (coh : CodeChangeCoh sim₁ sim₂ CC) →
  RankBound (nonQuiescentUpgrade-weakSim wsLo coh) k
nonQuiescentUpgrade-rankBound {F = F} {sim₁ = sim₁} {sim₂ = sim₂} {lo = lo} rb coh =
  rankBound-comp {S₂ = lo} {S₁ = upgradeSpan F sim₁ sim₂ coh}
                 (upgrade-forwardSim coh) rb

nonQuiescentUpgrade-transfer-always :
  ∀ {Cid CallReq CallRep CastMsg}
  {RawSys : Sys}
  {F : Front Cid CallReq CallRep CastMsg}
  {B₁ B₂ A : Back CallReq CallRep CastMsg}
  {sim₁ : BackSim B₁ A} {sim₂ : BackSim B₂ A}
  {CC : Back.BState B₁ → Back.BState B₂ → Set}
  {lo : Span RawSys (UpgradeSys F B₁ B₂ CC)}
  (wsLo : WeakSim lo)
  (coh : CodeChangeCoh sim₁ sim₂ CC)
  {o₀ : Sys.State (Span.Apex (nonQuiescentUpgradeTower lo coh))}
  {PRaw : Sys.State RawSys → Set}
  {PA : CoupledState F A → Set} →
  (∀ {r o} →
   WeakSim.Rel (nonQuiescentUpgrade-weakSim wsLo coh) r o →
   PA (aState (nonQuiescentUpgradeTower lo coh) o) →
   PRaw r) →
  Always (CoupledSys F A) (aState (nonQuiescentUpgradeTower lo coh) o₀) PA →
  Always RawSys (cState (nonQuiescentUpgradeTower lo coh) o₀) PRaw
nonQuiescentUpgrade-transfer-always
  {RawSys = RawSys} {F = F} {sim₁ = sim₁} {sim₂ = sim₂}
  {lo = lo} wsLo coh {o₀ = o₀} {PRaw = PRaw} {PA = PA} reflect invA =
  transfer-always-weak (nonQuiescentUpgradeTower {RawSys = RawSys} {F = F} {sim₁ = sim₁} {sim₂ = sim₂} lo coh)
                       (nonQuiescentUpgrade-weakSim {RawSys = RawSys} {F = F} {sim₁ = sim₁} {sim₂ = sim₂} {lo = lo} wsLo coh)
                       {o₀ = o₀}
                       {PC = PRaw}
                       {PA = PA}
                       (λ {r} {o} → reflect {r} {o})
                       invA

------------------------------------------------------------------------
-- Part 5: Closed reservation hot-upgrade witness and mid-flight
-- counterexample (`ReservationUpgrade`).
--
-- `ResV1` stores `(free , reserved)`.
-- `ResV2` changes state representation to `(capacity , reserved)`, where
-- `free = capacity ∸ reserved` and `reserved ≤ capacity`.
--
--   * `goodCC (free , res) = (free + res , res)` satisfies
--     `CodeChangeCoh` and preserves capacity conservation across every
--     interleaving and mid-flight upgrade (`goodUpgrade-conserves`).
--   * `badCC (free , res) = (free , res)` agrees with `goodCC` whenever
--     `res ≡ 0` (`badCC-idle-agrees`), so every idle upgrade test
--     passes, yet upgrading mid-flight while a reservation is active
--     and a `:release` cast is queued in the mailbox loses capacity and
--     violates `reserved ≤ capacity` (`badUpgrade-inflight-violates`).
------------------------------------------------------------------------

module ReservationUpgrade where

  private
    n+0≡n : ∀ n → n + zero ≡ n
    n+0≡n zero    = refl
    n+0≡n (suc n) = cong suc (n+0≡n n)

    n∸0≡n : ∀ n → n ∸ zero ≡ n
    n∸0≡n zero    = refl
    n∸0≡n (suc _) = refl

    n+suc : ∀ m n → m + suc n ≡ suc (m + n)
    n+suc zero    _ = refl
    n+suc (suc m) n = cong suc (n+suc m n)

    add-sub-cancel : ∀ s r → (s + r) ∸ r ≡ s
    add-sub-cancel s zero    = trans (cong (_∸ zero) (n+0≡n s)) (n∸0≡n s)
    add-sub-cancel s (suc r) =
      trans (cong (_∸ suc r) (n+suc s r)) (add-sub-cancel s r)

    res≤add : ∀ s r → r ≤ s + r
    res≤add zero    zero    = z≤n
    res≤add zero    (suc r) = s≤s (res≤add zero r)
    res≤add (suc s) zero    = z≤n
    res≤add (suc s) (suc r) =
      subst (suc r ≤_) (sym (n+suc (suc s) r)) (s≤s (res≤add (suc s) r))

    sub-suc-le : ∀ {r c n} → r ≤ c → c ∸ r ≡ suc n →
                 (suc r ≤ c) × (c ∸ suc r ≡ n)
    sub-suc-le {zero}  {.(suc _)} z≤n       refl = s≤s z≤n , n∸0≡n _
    sub-suc-le {suc _} {suc _}    (s≤s r≤c) eq   =
      let le′ , eq′ = sub-suc-le r≤c eq
      in s≤s le′ , eq′

    weaken-le : ∀ {r c} → suc r ≤ c → r ≤ c
    weaken-le {zero}  {suc _} (s≤s _) = z≤n
    weaken-le {suc _} {suc _} (s≤s p) = s≤s (weaken-le p)

    sub-pred-le : ∀ {r c} → suc r ≤ c → c ∸ r ≡ suc (c ∸ suc r)
    sub-pred-le {zero}  {suc c} (s≤s _) = cong suc (sym (n∸0≡n c))
    sub-pred-le {suc _} {suc _} (s≤s p) = sub-pred-le p

  data Req : Set where
    reserve : Req

  data Msg : Set where
    release : Msg

  v1Call : Req → ℕ × ℕ → Bool × (ℕ × ℕ)
  v1Call reserve (zero  , r) = false , (zero , r)
  v1Call reserve (suc n , r) = true  , (n    , suc r)

  v1Cast : Msg → ℕ × ℕ → ℕ × ℕ
  v1Cast release (free , zero)  = free     , zero
  v1Cast release (free , suc r) = suc free , r

  ResSpec : Back Req Bool Msg
  ResSpec = detBack (ℕ × ℕ) v1Call v1Cast

  ResV1 : Back Req Bool Msg
  ResV1 = ResSpec

  v2Call : Req → ℕ × ℕ → Bool × (ℕ × ℕ)
  v2Call reserve (cap , r) with cap ∸ r
  ... | zero  = false , (cap , r)
  ... | suc _ = true  , (cap , suc r)

  v2Cast : Msg → ℕ × ℕ → ℕ × ℕ
  v2Cast release (cap , zero)  = cap , zero
  v2Cast release (cap , suc r) = cap , r

  ResV2 : Back Req Bool Msg
  ResV2 = detBack (ℕ × ℕ) v2Call v2Cast

  simV1 : BackSim ResV1 ResSpec
  simV1 = mkBackSim (λ _ → ⊤) (λ s → s)
    (λ _ eq → tt , eq)
    (λ _ eq → tt , eq)

  simV2 : BackSim ResV2 ResSpec
  simV2 = mkBackSim
    (λ { (cap , r) → r ≤ cap })
    (λ { (cap , r) → (cap ∸ r , r) })
    simCall₂
    simCast₂
    where
    simCall₂ : ∀ {req b rep b′} → proj₂ b ≤ proj₁ b →
               v2Call req b ≡ (rep , b′) →
               (proj₂ b′ ≤ proj₁ b′)
               × (v1Call req (proj₁ b ∸ proj₂ b , proj₂ b)
                  ≡ (rep , (proj₁ b′ ∸ proj₂ b′ , proj₂ b′)))
    simCall₂ {reserve} {cap , r} r≤c eq with cap ∸ r in eqDiff
    ... | zero  with eq
    ...   | refl = r≤c , cong (λ d → false , (d , r)) (sym eqDiff)
    simCall₂ {reserve} {cap , r} r≤c eq | suc n with eq
    ...   | refl =
      let sr≤c , eqNext = sub-suc-le r≤c eqDiff
      in sr≤c , cong (λ d → true , (d , suc r)) (sym eqNext)

    simCast₂ : ∀ {m b b′} → proj₂ b ≤ proj₁ b →
               v2Cast m b ≡ b′ →
               (proj₂ b′ ≤ proj₁ b′)
               × (v1Cast m (proj₁ b ∸ proj₂ b , proj₂ b)
                  ≡ (proj₁ b′ ∸ proj₂ b′ , proj₂ b′))
    simCast₂ {release} {cap , zero}  r≤c  refl = r≤c , refl
    simCast₂ {release} {cap , suc r} sr≤c refl =
      weaken-le sr≤c , cong (_, r) (sym (sub-pred-le sr≤c))

  goodCC : ℕ × ℕ → ℕ × ℕ → Set
  goodCC (free , r) b₂ = (free + r , r) ≡ b₂

  goodCoh : CodeChangeCoh simV1 simV2 goodCC
  goodCoh = mkCodeChangeCoh
    (λ { {free , r} _ refl → res≤add free r })
    (λ { {free , r} _ refl → cong (_, r) (add-sub-cancel free r) })

  -- Abstract conservation law on `CoupledSys F ResSpec`: `free + r ≡ cap₀`.
  ConservedSpec : ∀ {Cid} {F : Front Cid Req Bool Msg} →
                  ℕ → CoupledState F ResSpec → Set
  ConservedSpec cap₀ c =
    let free , r = CoupledState.backSt c
    in free + r ≡ cap₀

  private
    conserved-step :
      ∀ {Cid} {F : Front Cid Req Bool Msg} {cap₀}
      {c₁ c₂ : CoupledState F ResSpec} →
      ConservedSpec cap₀ c₁ →
      CoupledStep F ResSpec c₁ c₂ →
      ConservedSpec cap₀ c₂
    conserved-step eq (csLocal _)    = eq
    conserved-step eq (csEnqCast _)  = eq
    conserved-step eq (csEnqCall _)  = eq
    conserved-step {c₁ = mkCoupled _ (mCast release ∷ _) (_ , zero)}     eq (csDispCast refl) = eq
    conserved-step {c₁ = mkCoupled _ (mCast release ∷ _) (free , suc r)} eq (csDispCast refl) =
      trans (sym (n+suc free r)) eq
    conserved-step {c₁ = mkCoupled _ (mCall _ reserve ∷ _) (zero  , _)} eq (csDispCall refl _) = eq
    conserved-step {c₁ = mkCoupled _ (mCall _ reserve ∷ _) (suc n , r)} eq (csDispCall refl _) =
      trans (n+suc n r) eq

  private
    conserved-path :
      ∀ {Cid} {F : Front Cid Req Bool Msg} {cap₀}
      {c₁ c₂ : CoupledState F ResSpec} →
      ConservedSpec cap₀ c₁ →
      Path (CoupledSys F ResSpec) c₁ c₂ →
      ConservedSpec cap₀ c₂
    conserved-path inv here       = inv
    conserved-path inv (st ∷ₚ ps) = conserved-path (conserved-step inv st) ps

  conservedSpec-always :
    ∀ {Cid} (F : Front Cid Req Bool Msg) (f₀ : Front.FState F) (cap₀ : ℕ) →
    Always (CoupledSys F ResSpec) (mkCoupled f₀ [] (cap₀ , zero)) (ConservedSpec cap₀)
  conservedSpec-always _ _ cap₀ p = conserved-path (n+0≡n cap₀) p

  ConservedUpgrade : ∀ {Cid} {F : Front Cid Req Bool Msg} →
                     ℕ → UpgradeState F ResV1 ResV2 → Set
  ConservedUpgrade cap₀ (ugV1 c) =
    let free , r = CoupledState.backSt c
    in free + r ≡ cap₀
  ConservedUpgrade cap₀ (ugV2 c) =
    let cap , r = CoupledState.backSt c
    in (r ≤ cap) × ((cap ∸ r) + r ≡ cap₀)

  -- Coherent `goodCC` preserves capacity conservation and `r ≤ cap`
  -- across every client schedule and every mid-flight upgrade point.
  goodUpgrade-conserves :
    ∀ {Cid} (F : Front Cid Req Bool Msg) (f₀ : Front.FState F) (cap₀ : ℕ) →
    Always (UpgradeSys F ResV1 ResV2 goodCC)
           (ugV1 (mkCoupled f₀ [] (cap₀ , zero)))
           (ConservedUpgrade cap₀)
  goodUpgrade-conserves F f₀ cap₀ =
    upgrade-transfer-always {F = F} goodCoh
      {c₁₀ = mkCoupled f₀ [] (cap₀ , zero)} tt
      {PA = ConservedSpec cap₀}
      {PU = ConservedUpgrade cap₀}
      (λ { (uaV1 _ _)     eq → eq
         ; (uaV2 _ r≤cap) eq → r≤cap , eq })
      (conservedSpec-always F f₀ cap₀)

  -- Unaligned `badCC` forgets to fold active `reserved` units into `cap`.
  badCC : ℕ × ℕ → ℕ × ℕ → Set
  badCC (free , r) b₂ = (free , r) ≡ b₂

  badCCFn : ℕ × ℕ → ℕ × ℕ
  badCCFn (free , r) = (free , r)

  goodCCFn : ℕ × ℕ → ℕ × ℕ
  goodCCFn (free , r) = (free + r , r)

  -- On every idle server state (`reserved ≡ 0`), `badCCFn` agrees with
  -- `goodCCFn`, so idle-only upgrade tests never distinguish them.
  badCC-idle-agrees : ∀ free → badCCFn (free , zero) ≡ goodCCFn (free , zero)
  badCC-idle-agrees free = cong (_, zero) (sym (n+0≡n free))

  -- Single client script: reserve one unit, enqueue `release`, upgrade
  -- mid-flight while `release` sits in the FIFO mailbox, then dispatch
  -- `release` under `ResV2`.
  data CSt : Set where
    cStart cWait cGot cRelQueued : CSt

  data CCall : CSt → ⊤ → Req → CSt → Set where
    cSendRes : CCall cStart tt reserve cWait

  data CRep : CSt → ⊤ → Bool → CSt → Set where
    cRecvRes : CRep cWait tt true cGot

  data CCast : CSt → Msg → CSt → Set where
    cSendRel : CCast cGot release cRelQueued

  OneClient : Front ⊤ Req Bool Msg
  OneClient = mkFront CSt (λ _ _ → ⊥) CCast CCall CRep

  badUpgradeMidFlightStep :
    Path (UpgradeSys OneClient ResV1 ResV2 badCC)
         (ugV1 (mkCoupled cStart [] (1 , 0)))
         (ugV2 (mkCoupled cRelQueued (mCast release ∷ []) (0 , 1)))
  badUpgradeMidFlightStep =
    usV1 (csEnqCall cSendRes) ∷ₚ
    usV1 (csDispCall refl cRecvRes) ∷ₚ
    usV1 (csEnqCast cSendRel) ∷ₚ
    oneStep (usCodeChange refl)

  badUpgradeMidFlightPath :
    Path (UpgradeSys OneClient ResV1 ResV2 badCC)
         (ugV1 (mkCoupled cStart [] (1 , 0)))
         (ugV2 (mkCoupled cRelQueued [] (0 , 0)))
  badUpgradeMidFlightPath =
    badUpgradeMidFlightStep ++ₚ oneStep (usV2 (csDispCast refl))

  badUpgrade-breaks-inv-immediately :
    ¬ BackSim.Inv simV2 (0 , 1)
  badUpgrade-breaks-inv-immediately ()

  badUpgrade-inflight-violates :
    Σ (UpgradeState OneClient ResV1 ResV2)
      (λ u → Path (UpgradeSys OneClient ResV1 ResV2 badCC)
                  (ugV1 (mkCoupled cStart [] (1 , 0))) u
           × ¬ ConservedUpgrade 1 u)
  badUpgrade-inflight-violates =
    ugV2 (mkCoupled cRelQueued [] (0 , 0))
    , badUpgradeMidFlightPath
    , (λ { (_ , ()) })
