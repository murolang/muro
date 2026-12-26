------------------------------------------------------------------------
-- Progress for a coinductive meeting.
--
-- `Meets∞` in `Muro.Rec` is one observation, then the continuations.
-- `_⇄∞_` is that observation as a step on configurations, defined
-- here without a `Meets∞` premise. `sent`, `applyTy`, and `ext` are
-- the language. `Progress∞` is the guarded coinductive progress
-- record: a configuration is `Finished∞`, or it has a `_⇄∞_` step and
-- every `_⇄∞_` step lands in `Progress∞`. `progress∞` builds that
-- record from `Meets∞` without `TERMINATING`, and `progress∞-reach`
-- reads finite reachability off it. `rec-progress` keeps the direct
-- walk over `Reach∞`.
--
-- `Channel∞` pairs `Meets∞` with conformance of the two processes to
-- dual coinductive protocols, giving `channel-progress∞`. On the
-- index-free, non-abandoning, closed-call coinductive fragment
-- (`PlainProto∞` and `LiveProc∞`), `dual-conforms-meets∞` builds
-- `Meets∞` directly by guarded coinduction from `Conforms∞` at dual
-- protocols, giving `dual-conforms-channel∞` and
-- `dual-conforms-progress∞`.
--
-- The actions are the ones `MStep` names: `p-done`, `p-stop`, `put`
-- against `get` when `sent` holds, `pick` against `cover`, and a
-- literal bit against `iget`. A `case` on a received constructor is
-- not an action of `MStep`. An evidence bound is a conformance rule
-- and is not a separate meeting rule. A buffer, a crash, and a third
-- party are not this step.
--
-- The hypothesis of `progress∞` is `Meets∞`. `lib/muro/meet.ex` is a
-- mirror of the elaboration and the bisimulation, tested, not proved
-- equal to `Meets∞`. `accept-nostuckʳ` is the compiled graph, a
-- different statement. `done-finished`, `halt-not-finished∞`,
-- `forever-steps`, `forever-again`, `flag-steps`, `stream-steps`,
-- `wire-ends`, `forever-dual-progress∞`, `wire-dual-progress∞`, and
-- `stream-dual-progress∞` are the concrete meetings.
------------------------------------------------------------------------

{-# OPTIONS --safe --guardedness #-}

module Muro.RecStep where

open import Data.Bool.Base using (Bool; true; false; not; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ) renaming (zero to nzero; suc to nsuc)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)

¬_ : Set → Set
¬ A = A → ⊥

open import Muro.Session using
  ( Idx; none; bind
  ; Ty; Fields; noFields; named
  ; NExp; nlit; nvar
  ; nat; bit; unit; pair; rec; vec; dat
  ; Ctx
  ; ValExpr; lit; var; call
  ; ValExprOk; lit-ok; var-ok; call-ok; call-ty
  ; mentionsAll
  ; b0; b1; one
  ; applyTy; applyFields; applyTys; sent
  )
open import Muro.Rec using
  ( ∞Proto; SStep
  ; s-end; s-send; s-recv; s-dsend; s-drecv
  ; s-esend; s-erecv; s-isend; s-irecv; s-choose; s-branch; s-case
  ; Arms∞; ArmF; a-nil; a-cons
  ; dual∞; _~_; _~S_
  ; ~end; ~send; ~recv; ~dsend; ~drecv
  ; ~esend; ~erecv; ~isend; ~irecv; ~choose; ~branch; ~case
  ; _~A_; _~AS_; ~anil; ~acons
  ; Conforms∞; Conf
  ; done-end; abandon; put-ok; get-ok; dput-ok; dget-ok
  ; eput-ok; eget-ok; iput0-ok; iput1-ok; iget-ok
  ; pick0-ok; pick1-ok; cover-ok
  ; ∞Proc; PStep; p-done; p-stop; p-put; p-get
  ; p-pick0; p-pick1; p-cover; p-iget
  ; Meets∞; MStep
  ; m-done; m-stop; m-put-get; m-get-put
  ; m-pick0; m-pick1; m-cover0; m-cover1
  ; m-iget-b0; m-iget-b1; m-b0-iget; m-b1-iget
  ; ext; nat-eq
  ; PG; pg-done; pg-put; pg-get; pg-iget
  ; PC; pc-emb; pc-var
  ; unfoldP
  ; natS; natBack; nat-ok; cli-ok; nat-dual
  ; natP; cliP; forever
  ; routeS; routeBack; route-ok; once-ok; route-dual
  ; routePEnv; routeP; onceP; wire
  ; flagS; flagBack; flag-ok; flag-dual
  ; flagP; downP; flag-meet
  ; stream; stream-ok; stream-dual-ok
  ; puts; takes; stream-meet
  )

open ∞Proto
open Arms∞
open _~_
open _~A_
open Conforms∞
open ∞Proc
open Meets∞

------------------------------------------------------------------------
-- One configuration is two processes and the indices the meeting
-- has already bound. A step fires one matched pair of observations
-- and keeps the tails. `Finished∞` reads the same observations:
-- both done, or both stopped.
------------------------------------------------------------------------

data ∞Conf : Set where
  mc : Idx → Idx → ∞Proc → ∞Proc → ∞Conf

data Step (σ τ : Idx) :
    PStep ∞Proc → PStep ∞Proc →
    Idx → Idx → ∞Proc → ∞Proc → Set where
  s-put-get : ∀ {A B v x p q} →
    applyTy σ A ≡ applyTy τ B →
    sent v ≡ true →
    Step σ τ (p-put A v p) (p-get B x q) σ (ext {A} x v τ) p q
  s-get-put : ∀ {A B v x p q} →
    applyTy σ A ≡ applyTy τ B →
    sent v ≡ true →
    Step σ τ (p-get A x p) (p-put B v q) (ext {B} x v σ) τ p q
  s-pick0 : ∀ {p q r} →
    Step σ τ (p-pick0 p) (p-cover q r) σ τ p q
  s-pick1 : ∀ {p q r} →
    Step σ τ (p-pick1 p) (p-cover q r) σ τ p r
  s-cover0 : ∀ {p q r} →
    Step σ τ (p-cover p q) (p-pick0 r) σ τ p r
  s-cover1 : ∀ {p q r} →
    Step σ τ (p-cover p q) (p-pick1 r) σ τ q r
  s-iget-b0 : ∀ {x p q r} →
    Step σ τ (p-iget x p q) (p-put bit (lit b0) r)
      (ext {bit} x (lit b0) σ) τ p r
  s-iget-b1 : ∀ {x p q r} →
    Step σ τ (p-iget x p q) (p-put bit (lit b1) r)
      (ext {bit} x (lit b1) σ) τ q r
  s-b0-iget : ∀ {x p q r} →
    Step σ τ (p-put bit (lit b0) p) (p-iget x q r)
      σ (ext {bit} x (lit b0) τ) p q
  s-b1-iget : ∀ {x p q r} →
    Step σ τ (p-put bit (lit b1) p) (p-iget x q r)
      σ (ext {bit} x (lit b1) τ) p r

data _⇄∞_ : ∞Conf → ∞Conf → Set where
  fire : ∀ {σ τ p q σ′ τ′ p′ q′} →
    Step σ τ (act p) (act q) σ′ τ′ p′ q′ →
    mc σ τ p q ⇄∞ mc σ′ τ′ p′ q′

data Stop : PStep ∞Proc → PStep ∞Proc → Set where
  both-done : Stop p-done p-done
  both-stop : Stop p-stop p-stop

data Finished∞ : ∞Conf → Set where
  stopped : ∀ {σ τ p q} → Stop (act p) (act q) → Finished∞ (mc σ τ p q)

data Reach∞ : ∞Conf → ∞Conf → Set where
  ρhere  : ∀ {c} → Reach∞ c c
  ρthere : ∀ {c e d} → c ⇄∞ e → Reach∞ e d → Reach∞ c d

------------------------------------------------------------------------
-- `act` of an arbitrary process does not compute. The clauses match
-- the observation as an argument, and `move` carries a step or a
-- `Stop` back along `a ≡ act p`. That match is J.
------------------------------------------------------------------------

move : ∀ {σ τ a b a′ b′ σ′ τ′ p′ q′} →
       a ≡ a′ → b ≡ b′ →
       Step σ τ a b σ′ τ′ p′ q′ →
       Step σ τ a′ b′ σ′ τ′ p′ q′
move refl refl s = s

move-stop : ∀ {a b a′ b′} → a ≡ a′ → b ≡ b′ → Stop a b → Stop a′ b′
move-stop refl refl s = s

------------------------------------------------------------------------
-- The head of a meeting is finished or is a step. Any step out of
-- a meeting lands on the continuation meeting. `ext` is the same
-- function on both sides, so the indices agree by computation.
------------------------------------------------------------------------

head : ∀ {σ τ p q} → Meets∞ σ τ p q →
       Finished∞ (mc σ τ p q) ⊎ Σ ∞Conf (λ e → mc σ τ p q ⇄∞ e)
head {σ} {τ} {p} {q} m = finish (act p) (act q) (mstep m) refl refl
  where
  finish : ∀ a b → MStep σ τ a b → a ≡ act p → b ≡ act q →
           Finished∞ (mc σ τ p q) ⊎ Σ ∞Conf (λ e → mc σ τ p q ⇄∞ e)
  finish p-done p-done m-done eqa eqb =
    inj₁ (stopped (move-stop eqa eqb both-done))
  finish p-stop p-stop m-stop eqa eqb =
    inj₁ (stopped (move-stop eqa eqb both-stop))
  finish (p-put A v p′) (p-get _ x q′) (m-put-get eq ok _) eqa eqb =
    inj₂ (mc σ (ext {A} x v τ) p′ q′ , fire (move eqa eqb (s-put-get eq ok)))
  finish (p-get _ x p′) (p-put B v q′) (m-get-put eq ok _) eqa eqb =
    inj₂ (mc (ext {B} x v σ) τ p′ q′ , fire (move eqa eqb (s-get-put eq ok)))
  finish (p-pick0 p′) (p-cover q′ _) (m-pick0 _) eqa eqb =
    inj₂ (mc σ τ p′ q′ , fire (move eqa eqb s-pick0))
  finish (p-pick1 p′) (p-cover _ r′) (m-pick1 _) eqa eqb =
    inj₂ (mc σ τ p′ r′ , fire (move eqa eqb s-pick1))
  finish (p-cover p′ _) (p-pick0 r′) (m-cover0 _) eqa eqb =
    inj₂ (mc σ τ p′ r′ , fire (move eqa eqb s-cover0))
  finish (p-cover _ q′) (p-pick1 r′) (m-cover1 _) eqa eqb =
    inj₂ (mc σ τ q′ r′ , fire (move eqa eqb s-cover1))
  finish (p-iget x p′ _) (p-put _ _ r′) (m-iget-b0 _) eqa eqb =
    inj₂ (mc (ext {bit} x (lit b0) σ) τ p′ r′ , fire (move eqa eqb s-iget-b0))
  finish (p-iget x _ q′) (p-put _ _ r′) (m-iget-b1 _) eqa eqb =
    inj₂ (mc (ext {bit} x (lit b1) σ) τ q′ r′ , fire (move eqa eqb s-iget-b1))
  finish (p-put _ _ p′) (p-iget x q′ _) (m-b0-iget _) eqa eqb =
    inj₂ (mc σ (ext {bit} x (lit b0) τ) p′ q′ , fire (move eqa eqb s-b0-iget))
  finish (p-put _ _ p′) (p-iget x _ r′) (m-b1-iget _) eqa eqb =
    inj₂ (mc σ (ext {bit} x (lit b1) τ) p′ r′ , fire (move eqa eqb s-b1-iget))

keeps : ∀ {σ τ p q e} → Meets∞ σ τ p q → mc σ τ p q ⇄∞ e →
        Σ Idx (λ σ′ → Σ Idx (λ τ′ → Σ ∞Proc (λ p′ → Σ ∞Proc (λ q′ →
          e ≡ mc σ′ τ′ p′ q′ × Meets∞ σ′ τ′ p′ q′))))
keeps {σ} {τ} {p} {q} m (fire {σ′ = σ′} {τ′ = τ′} {p′ = rp} {q′ = rq} st) =
  piece (act p) (act q) (mstep m) refl refl st
  where
  piece : ∀ a b → MStep σ τ a b → a ≡ act p → b ≡ act q →
          Step σ τ (act p) (act q) σ′ τ′ rp rq →
          Σ Idx (λ σ″ → Σ Idx (λ τ″ → Σ ∞Proc (λ p″ → Σ ∞Proc (λ q″ →
            mc σ′ τ′ rp rq ≡ mc σ″ τ″ p″ q″ × Meets∞ σ″ τ″ p″ q″))))
  piece (p-put A v p1) (p-get _ x q1) (m-put-get _ _ m′) eqa eqb st′
    with move (sym eqa) (sym eqb) st′
  ... | s-put-get _ _ =
    σ , ext {A} x v τ , p1 , q1 , refl , m′
  piece (p-get _ x p1) (p-put B v q1) (m-get-put _ _ m′) eqa eqb st′
    with move (sym eqa) (sym eqb) st′
  ... | s-get-put _ _ =
    ext {B} x v σ , τ , p1 , q1 , refl , m′
  piece (p-pick0 p1) (p-cover q1 _) (m-pick0 m′) eqa eqb st′
    with move (sym eqa) (sym eqb) st′
  ... | s-pick0 =
    σ , τ , p1 , q1 , refl , m′
  piece (p-pick1 p1) (p-cover _ r1) (m-pick1 m′) eqa eqb st′
    with move (sym eqa) (sym eqb) st′
  ... | s-pick1 =
    σ , τ , p1 , r1 , refl , m′
  piece (p-cover p1 _) (p-pick0 r1) (m-cover0 m′) eqa eqb st′
    with move (sym eqa) (sym eqb) st′
  ... | s-cover0 =
    σ , τ , p1 , r1 , refl , m′
  piece (p-cover _ q1) (p-pick1 r1) (m-cover1 m′) eqa eqb st′
    with move (sym eqa) (sym eqb) st′
  ... | s-cover1 =
    σ , τ , q1 , r1 , refl , m′
  piece (p-iget x p1 _) (p-put _ _ r1) (m-iget-b0 m′) eqa eqb st′
    with move (sym eqa) (sym eqb) st′
  ... | s-iget-b0 =
    ext {bit} x (lit b0) σ , τ , p1 , r1 , refl , m′
  piece (p-iget x _ q1) (p-put _ _ r1) (m-iget-b1 m′) eqa eqb st′
    with move (sym eqa) (sym eqb) st′
  ... | s-iget-b1 =
    ext {bit} x (lit b1) σ , τ , q1 , r1 , refl , m′
  piece (p-put _ _ p1) (p-iget x q1 _) (m-b0-iget m′) eqa eqb st′
    with move (sym eqa) (sym eqb) st′
  ... | s-b0-iget =
    σ , ext {bit} x (lit b0) τ , p1 , q1 , refl , m′
  piece (p-put _ _ p1) (p-iget x _ r1) (m-b1-iget m′) eqa eqb st′
    with move (sym eqa) (sym eqb) st′
  ... | s-b1-iget =
    σ , ext {bit} x (lit b1) τ , p1 , r1 , refl , m′
  piece p-done p-done m-done eqa eqb st′
    with move (sym eqa) (sym eqb) st′
  ... | ()
  piece p-stop p-stop m-stop eqa eqb st′
    with move (sym eqa) (sym eqb) st′
  ... | ()

rec-progress : ∀ {σ τ p q} → Meets∞ σ τ p q →
               ∀ {d} → Reach∞ (mc σ τ p q) d →
               Finished∞ d ⊎ Σ ∞Conf (λ e → d ⇄∞ e)
rec-progress m ρhere = head m
rec-progress m (ρthere st more) = go (keeps m st) more
  where
  go : ∀ {e d} →
       Σ Idx (λ σ′ → Σ Idx (λ τ′ → Σ ∞Proc (λ p′ → Σ ∞Proc (λ q′ →
         e ≡ mc σ′ τ′ p′ q′ × Meets∞ σ′ τ′ p′ q′)))) →
       Reach∞ e d →
       Finished∞ d ⊎ Σ ∞Conf (λ e′ → d ⇄∞ e′)
  go (_ , _ , _ , _ , refl , m′) more′ = rec-progress m′ more′

------------------------------------------------------------------------
-- Both ends done. The progress answer is that finish, by computation.
------------------------------------------------------------------------

idleDone : ∞Proc
act idleDone = p-done

idleStop : ∞Proc
act idleStop = p-stop

done-meet : ∀ {σ τ} → Meets∞ σ τ idleDone idleDone
mstep done-meet = m-done

done-finished : ∀ {σ τ} →
  rec-progress (done-meet {σ} {τ}) ρhere ≡ inj₁ (stopped both-done)
done-finished = refl

stop-meet : ∀ {σ τ} → Meets∞ σ τ idleStop idleStop
mstep stop-meet = m-stop

stop-finished : ∀ {σ τ} →
  rec-progress (stop-meet {σ} {τ}) ρhere ≡ inj₁ (stopped both-stop)
stop-finished = refl

-- `p-done` against `p-stop` is the pair `halt-not-finished` refuses
-- at the finite rendezvous. The same pair is outside `Finished∞`.
halt-not-finished∞ : ∀ {σ τ} → ¬ Finished∞ (mc σ τ idleDone idleStop)
halt-not-finished∞ (stopped ())

------------------------------------------------------------------------
-- The echo loop. The start is a get against a put, so it is not
-- finished, and progress returns a step. That step lands on a put
-- against a get, which steps again.
------------------------------------------------------------------------

forever-open : ∀ {σ τ} → ¬ Finished∞ (mc σ τ natP cliP)
forever-open (stopped ())

forever-steps : ∀ {σ τ} → Σ ∞Conf (λ e → mc σ τ natP cliP ⇄∞ e)
forever-steps {σ} {τ} with rec-progress (forever {σ} {τ}) ρhere
... | inj₁ bad = ⊥-elim (forever-open bad)
... | inj₂ pr = pr

forever-cont-open : ∀ {σ τ e} → mc σ τ natP cliP ⇄∞ e → ¬ Finished∞ e
forever-cont-open (fire (s-get-put _ _)) (stopped ())

forever-again : ∀ {σ τ e} → mc σ τ natP cliP ⇄∞ e →
                Σ ∞Conf (λ e′ → e ⇄∞ e′)
forever-again {σ} {τ} st with keeps (forever {σ} {τ}) st
... | _ , _ , _ , _ , refl , m with head m
... | inj₁ bad = ⊥-elim (forever-cont-open st bad)
... | inj₂ pr = pr

------------------------------------------------------------------------
-- A declared data payload, sent on every turn. The start steps.
------------------------------------------------------------------------

flag-open : ∀ {σ τ} → ¬ Finished∞ (mc σ τ flagP downP)
flag-open (stopped ())

flag-steps : ∀ {σ τ} → Σ ∞Conf (λ e → mc σ τ flagP downP ⇄∞ e)
flag-steps {σ} {τ} with rec-progress (flag-meet {σ} {τ}) ρhere
... | inj₁ bad = ⊥-elim (flag-open bad)
... | inj₂ pr = pr

------------------------------------------------------------------------
-- `stream` is a copattern, not an elaborated `rec`. It steps.
------------------------------------------------------------------------

stream-open : ∀ {σ τ} → ¬ Finished∞ (mc σ τ puts takes)
stream-open (stopped ())

stream-steps : ∀ {σ τ} → Σ ∞Conf (λ e → mc σ τ puts takes ⇄∞ e)
stream-steps {σ} {τ} with rec-progress (stream-meet {σ} {τ}) ρhere
... | inj₁ bad = ⊥-elim (stream-open bad)
... | inj₂ pr = pr

------------------------------------------------------------------------
-- The bit that ends the loop. Four rendezvous steps reach both
-- done. Progress at that configuration is the finish.
------------------------------------------------------------------------

wL1 wL2 wL4 : ∞Proc
wL1 = unfoldP routePEnv
        (pg-get nat "n" (pc-emb (pg-put nat (var "n") (pc-var "X"))))
wL2 = unfoldP routePEnv (pg-put nat (var "n") (pc-var "X"))
wL4 = unfoldP routePEnv pg-done

wR1 wR2 wR3 wR4 : ∞Proc
wR1 = unfoldP []
        (pg-put nat (lit one)
          (pc-emb (pg-get nat "k"
            (pc-emb (pg-put bit (lit b1) (pc-emb pg-done))))))
wR2 = unfoldP []
        (pg-get nat "k" (pc-emb (pg-put bit (lit b1) (pc-emb pg-done))))
wR3 = unfoldP [] (pg-put bit (lit b1) (pc-emb pg-done))
wR4 = unfoldP [] pg-done

wσ1 wσ2 wσ4 : Idx → Idx
wσ1 σ = ext {bit} "b" (lit b0) σ
wσ2 σ = ext {nat} "n" (lit one) (wσ1 σ)
wσ4 σ = ext {bit} "b" (lit b1) (wσ2 σ)

wτ3 : Idx → Idx
wτ3 τ = ext {nat} "k" (var {nat} "n") τ

w0 w1 w2 w3 w4 : ∀ {σ τ} → ∞Conf
w0 {σ} {τ} = mc σ τ routeP onceP
w1 {σ} {τ} = mc (wσ1 σ) τ wL1 wR1
w2 {σ} {τ} = mc (wσ2 σ) τ wL2 wR2
w3 {σ} {τ} = mc (wσ2 σ) (wτ3 τ) routeP wR3
w4 {σ} {τ} = mc (wσ4 σ) (wτ3 τ) wL4 wR4

wire-s0 : ∀ {σ τ} → w0 {σ} {τ} ⇄∞ w1 {σ} {τ}
wire-s0 = fire s-iget-b0

wire-s1 : ∀ {σ τ} → w1 {σ} {τ} ⇄∞ w2 {σ} {τ}
wire-s1 {σ} {τ} = fire (s-get-put (nat-eq (wσ1 σ) τ) refl)

wire-s2 : ∀ {σ τ} → w2 {σ} {τ} ⇄∞ w3 {σ} {τ}
wire-s2 {σ} {τ} = fire (s-put-get (nat-eq (wσ2 σ) τ) refl)

wire-s3 : ∀ {σ τ} → w3 {σ} {τ} ⇄∞ w4 {σ} {τ}
wire-s3 = fire s-iget-b1

wire-reach : ∀ {σ τ} → Reach∞ (w0 {σ} {τ}) (w4 {σ} {τ})
wire-reach {σ} {τ} =
  ρthere (wire-s0 {σ} {τ})
    (ρthere (wire-s1 {σ} {τ})
      (ρthere (wire-s2 {σ} {τ})
        (ρthere (wire-s3 {σ} {τ}) ρhere)))

wire-ends : ∀ {σ τ} →
  rec-progress (wire {σ} {τ}) (wire-reach {σ} {τ}) ≡
  inj₁ (stopped both-done)
wire-ends = refl

------------------------------------------------------------------------
-- Coinductive progress. One unfolding says the configuration is
-- finished, or exhibits a step and continues coinductively across
-- every outgoing step. There is no `TERMINATING` pragma.
------------------------------------------------------------------------

stop-no-step : ∀ {σ τ a b σ′ τ′ p′ q′} →
  Stop a b → ¬ Step σ τ a b σ′ τ′ p′ q′
stop-no-step both-done ()
stop-no-step both-stop ()

finished-no-step : ∀ {c e} → Finished∞ c → ¬ (c ⇄∞ e)
finished-no-step (stopped s) (fire st) = stop-no-step s st

data StepOrFin (P : ∞Conf → Set) (c : ∞Conf) : Set where
  fin∞ : Finished∞ c → StepOrFin P c
  go∞  : Σ ∞Conf (λ e → c ⇄∞ e) → (∀ {e} → c ⇄∞ e → P e) → StepOrFin P c

record Progress∞ (c : ∞Conf) : Set where
  coinductive
  field out∞ : StepOrFin Progress∞ c

open Progress∞

data HasMeet : ∞Conf → Set where
  has-meet : ∀ {σ τ p q} → Meets∞ σ τ p q → HasMeet (mc σ τ p q)

head-meet : ∀ {c} → HasMeet c → Finished∞ c ⊎ Σ ∞Conf (λ e → c ⇄∞ e)
head-meet (has-meet m) = head m

keeps-meet : ∀ {c e} → HasMeet c → c ⇄∞ e → HasMeet e
keeps-meet (has-meet m) st with keeps m st
... | _ , _ , _ , _ , refl , m′ = has-meet m′

progress-from : ∀ {c} → HasMeet c → Progress∞ c
out∞ (progress-from hm) with head-meet hm
... | inj₁ fin = fin∞ fin
... | inj₂ pr  = go∞ pr (λ st → progress-from (keeps-meet hm st))

progress∞ : ∀ {σ τ p q} → Meets∞ σ τ p q → Progress∞ (mc σ τ p q)
progress∞ m = progress-from (has-meet m)

progress∞-now : ∀ {c} → Progress∞ c → Finished∞ c ⊎ Σ ∞Conf (λ e → c ⇄∞ e)
progress∞-now pr with out∞ pr
... | fin∞ fin = inj₁ fin
... | go∞ step _ = inj₂ step

progress∞-step : ∀ {c e} → Progress∞ c → c ⇄∞ e → Progress∞ e
progress∞-step pr st with out∞ pr
... | fin∞ fin = ⊥-elim (finished-no-step fin st)
... | go∞ _ next = next st

progress∞-reach : ∀ {c d} → Progress∞ c → Reach∞ c d →
                  Finished∞ d ⊎ Σ ∞Conf (λ e → d ⇄∞ e)
progress∞-reach pr ρhere = progress∞-now pr
progress∞-reach pr (ρthere st more) =
  progress∞-reach (progress∞-step pr st) more

------------------------------------------------------------------------
-- Well-typed recursive channels and duality-to-meeting on the
-- index-free, non-abandoning, closed-call fragment.
------------------------------------------------------------------------

~-refl : (s : ∞Proto) → s ~ s
~A-refl : (as : Arms∞) → as ~A as
obs (~-refl s) with observe s
... | s-end = ~end
... | s-send _ q = ~send (~-refl q)
... | s-recv _ q = ~recv (~-refl q)
... | s-dsend _ _ q = ~dsend (~-refl q)
... | s-drecv _ _ q = ~drecv (~-refl q)
... | s-esend _ _ q = ~esend (~-refl q)
... | s-erecv _ _ q = ~erecv (~-refl q)
... | s-isend _ q r = ~isend (~-refl q) (~-refl r)
... | s-irecv _ q r = ~irecv (~-refl q) (~-refl r)
... | s-choose q r = ~choose (~-refl q) (~-refl r)
... | s-branch q r = ~branch (~-refl q) (~-refl r)
... | s-case _ as = ~case (~A-refl as)

aobs (~A-refl as) with ahead as
... | a-nil = ~anil
... | a-cons _ p qs = ~acons (~-refl p) (~A-refl qs)

~-sym : ∀ {s t} → s ~ t → t ~ s
~A-sym : ∀ {as bs} → as ~A bs → bs ~A as
obs (~-sym {s} {t} eq) with observe s | observe t | obs eq
... | _ | _ | ~end = ~end
... | _ | _ | ~send d = ~send (~-sym d)
... | _ | _ | ~recv d = ~recv (~-sym d)
... | _ | _ | ~dsend d = ~dsend (~-sym d)
... | _ | _ | ~drecv d = ~drecv (~-sym d)
... | _ | _ | ~esend d = ~esend (~-sym d)
... | _ | _ | ~erecv d = ~erecv (~-sym d)
... | _ | _ | ~isend d e = ~isend (~-sym d) (~-sym e)
... | _ | _ | ~irecv d e = ~irecv (~-sym d) (~-sym e)
... | _ | _ | ~choose d e = ~choose (~-sym d) (~-sym e)
... | _ | _ | ~branch d e = ~branch (~-sym d) (~-sym e)
... | _ | _ | ~case d = ~case (~A-sym d)

aobs (~A-sym {as} {bs} eq) with ahead as | ahead bs | aobs eq
... | _ | _ | ~anil = ~anil
... | _ | _ | ~acons d e = ~acons (~-sym d) (~A-sym e)

record Channel∞ (p q : ∞Proc) (s s′ : ∞Proto) : Set where
  constructor channel∞
  field
    ch-meets : Meets∞ none none p q
    ch-left  : Conforms∞ [] none p s
    ch-right : Conforms∞ [] none q s′
    ch-dual  : dual∞ s ~ s′

channel-progress∞ : ∀ {p q s s′} → Channel∞ p q s s′ → Progress∞ (mc none none p q)
channel-progress∞ ch = progress∞ (Channel∞.ch-meets ch)

-- A payload type with no variable vector length is invariant under
-- `applyTy`, so dual protocol endpoints agree on the payload type at
-- every index pair.
plainTy : Ty → Bool
plainFields : Fields → Bool
plainTys : List Ty → Bool

plainTy nat = true
plainTy bit = true
plainTy unit = true
plainTy (pair A B) = plainTy A ∧ plainTy B
plainTy (rec fs) = plainFields fs
plainTy (vec A (nlit _)) = plainTy A
plainTy (vec _ (nvar _)) = false
plainTy (dat _ as) = plainTys as

plainFields noFields = true
plainFields (named _ A fs) = plainTy A ∧ plainFields fs

plainTys [] = true
plainTys (A ∷ as) = plainTy A ∧ plainTys as

and-left : ∀ (a b : Bool) → a ∧ b ≡ true → a ≡ true
and-left true _ _ = refl
and-left false _ ()

and-right : ∀ (a b : Bool) → a ∧ b ≡ true → b ≡ true
and-right true true _ = refl
and-right true false ()
and-right false _ ()

applyTy-plain : ∀ ρ B → plainTy B ≡ true → applyTy ρ B ≡ B
applyFields-plain : ∀ ρ fs → plainFields fs ≡ true → applyFields ρ fs ≡ fs
applyTys-plain : ∀ ρ as → plainTys as ≡ true → applyTys ρ as ≡ as

applyTy-plain none _ _ = refl
applyTy-plain (bind _ _ _) nat _ = refl
applyTy-plain (bind _ _ _) bit _ = refl
applyTy-plain (bind _ _ _) unit _ = refl
applyTy-plain ρ@(bind _ _ _) (pair A B) ok =
  cong₂ pair
    (applyTy-plain ρ A (and-left (plainTy A) (plainTy B) ok))
    (applyTy-plain ρ B (and-right (plainTy A) (plainTy B) ok))
applyTy-plain ρ@(bind _ _ _) (rec fs) ok =
  cong rec (applyFields-plain ρ fs ok)
applyTy-plain ρ@(bind _ _ _) (vec A (nlit n)) ok =
  cong (λ X → vec X (nlit n)) (applyTy-plain ρ A ok)
applyTy-plain (bind _ _ _) (vec _ (nvar _)) ()
applyTy-plain ρ@(bind _ _ _) (dat d as) ok =
  cong (dat d) (applyTys-plain ρ as ok)

applyFields-plain none _ _ = refl
applyFields-plain (bind _ _ _) noFields _ = refl
applyFields-plain ρ@(bind _ _ _) (named n A fs) ok =
  cong₂ (named n)
    (applyTy-plain ρ A (and-left (plainTy A) (plainFields fs) ok))
    (applyFields-plain ρ fs (and-right (plainTy A) (plainFields fs) ok))

applyTys-plain none _ _ = refl
applyTys-plain (bind _ _ _) [] _ = refl
applyTys-plain ρ@(bind _ _ _) (A ∷ as) ok =
  cong₂ _∷_
    (applyTy-plain ρ A (and-left (plainTy A) (plainTys as) ok))
    (applyTys-plain ρ as (and-right (plainTy A) (plainTys as) ok))

plain-ty-eq : ∀ {A A′ B} (σ τ ρ₁ ρ₂ : Idx) →
  plainTy B ≡ true →
  A ≡ applyTy ρ₁ B →
  A′ ≡ applyTy ρ₂ B →
  applyTy σ A ≡ applyTy τ A′
plain-ty-eq {B = B} σ τ ρ₁ ρ₂ pB refl refl
  rewrite applyTy-plain ρ₁ B pB | applyTy-plain ρ₂ B pB =
  trans (applyTy-plain σ B pB) (sym (applyTy-plain τ B pB))

-- Literals, bound names, and closed run calls have `closedVal` true;
-- `ValExprOk` then gives `sent v ≡ true`.
closedVal : ∀ {A} → ValExpr A → Bool
closedVal (lit _) = true
closedVal (var _) = true
closedVal (call _ as) = not (mentionsAll as)

val-ok-sent : ∀ {Γ A} {v : ValExpr A} →
  closedVal v ≡ true → ValExprOk Γ v → sent v ≡ true
val-ok-sent _ (lit-ok eq) = eq
val-ok-sent _ (var-ok _) = refl
val-ok-sent _ (call-ok evalEq fitsEq) rewrite evalEq = fitsEq
val-ok-sent cv (call-ty mn _ _ _) rewrite mn with cv
... | ()

data PlainStep (P : ∞Proto → Set) : SStep ∞Proto → Set where
  pl-end    : PlainStep P s-end
  pl-send   : ∀ {A s} → plainTy A ≡ true → P s → PlainStep P (s-send A s)
  pl-recv   : ∀ {A s} → plainTy A ≡ true → P s → PlainStep P (s-recv A s)
  pl-dsend  : ∀ {x A s} → plainTy A ≡ true → P s → PlainStep P (s-dsend x A s)
  pl-drecv  : ∀ {x A s} → plainTy A ≡ true → P s → PlainStep P (s-drecv x A s)
  pl-esend  : ∀ {x e s} → P s → PlainStep P (s-esend x e s)
  pl-erecv  : ∀ {x e s} → P s → PlainStep P (s-erecv x e s)
  pl-isend  : ∀ {x s t} → P s → P t → PlainStep P (s-isend x s t)
  pl-irecv  : ∀ {x s t} → P s → P t → PlainStep P (s-irecv x s t)
  pl-choose : ∀ {s t} → P s → P t → PlainStep P (s-choose s t)
  pl-branch : ∀ {s t} → P s → P t → PlainStep P (s-branch s t)

record PlainProto∞ (s : ∞Proto) : Set where
  coinductive
  field plainObs : PlainStep PlainProto∞ (observe s)

open PlainProto∞

data LiveStep (L : ∞Proc → Set) : PStep ∞Proc → Set where
  lv-done  : LiveStep L p-done
  lv-put   : ∀ {A v p} → closedVal v ≡ true → L p → LiveStep L (p-put A v p)
  lv-get   : ∀ {A x p} → L p → LiveStep L (p-get A x p)
  lv-pick0 : ∀ {p} → L p → LiveStep L (p-pick0 p)
  lv-pick1 : ∀ {p} → L p → LiveStep L (p-pick1 p)
  lv-cover : ∀ {p q} → L p → L q → LiveStep L (p-cover p q)
  lv-iget  : ∀ {x p q} → L p → L q → LiveStep L (p-iget x p q)

record LiveProc∞ (p : ∞Proc) : Set where
  coinductive
  field liveAct : LiveStep LiveProc∞ (act p)

open LiveProc∞

dual-conforms-meets∞ :
  ∀ {Γ Δ ρ₁ ρ₂ σ τ p q s s′} →
  PlainProto∞ s →
  dual∞ s ~ s′ →
  LiveProc∞ p →
  LiveProc∞ q →
  Conforms∞ Γ ρ₁ p s →
  Conforms∞ Δ ρ₂ q s′ →
  Meets∞ σ τ p q
mstep (dual-conforms-meets∞ {Γ} {Δ} {ρ₁} {ρ₂} {σ} {τ} {p} {q} {s} {s′} ps du lp lq cp cq)
  with act p | act q | observe s | observe s′
     | plainObs ps | obs du | ok cp | ok cq | liveAct lp | liveAct lq
... | _ | _ | _ | _ | _ | _ | abandon | _ | () | _
... | _ | _ | _ | _ | _ | _ | _ | abandon | _ | ()
... | _ | _ | _ | _ | pl-end | ~end | done-end | done-end | lv-done | lv-done =
  m-done
... | _ | _ | _ | _ | pl-send pB ps₁ | ~recv du₁ | put-ok eqA vok cp₁ | get-ok eqA′ cq₁ | lv-put cv lp₁ | lv-get lq₁ =
  m-put-get (plain-ty-eq σ τ ρ₁ ρ₂ pB eqA eqA′) (val-ok-sent cv vok)
    (dual-conforms-meets∞ ps₁ du₁ lp₁ lq₁ cp₁ cq₁)
... | _ | _ | _ | _ | pl-recv pB ps₁ | ~send du₁ | get-ok eqA cp₁ | put-ok eqA′ vok cq₁ | lv-get lp₁ | lv-put cv lq₁ =
  m-get-put (plain-ty-eq σ τ ρ₁ ρ₂ pB eqA eqA′) (val-ok-sent cv vok)
    (dual-conforms-meets∞ ps₁ du₁ lp₁ lq₁ cp₁ cq₁)
... | _ | _ | _ | _ | pl-dsend pB ps₁ | ~drecv du₁ | dput-ok eqA vok cp₁ | dget-ok eqA′ cq₁ | lv-put cv lp₁ | lv-get lq₁ =
  m-put-get (plain-ty-eq σ τ ρ₁ ρ₂ pB eqA eqA′) (val-ok-sent cv vok)
    (dual-conforms-meets∞ ps₁ du₁ lp₁ lq₁ cp₁ cq₁)
... | _ | _ | _ | _ | pl-drecv pB ps₁ | ~dsend du₁ | dget-ok eqA cp₁ | dput-ok eqA′ vok cq₁ | lv-get lp₁ | lv-put cv lq₁ =
  m-get-put (plain-ty-eq σ τ ρ₁ ρ₂ pB eqA eqA′) (val-ok-sent cv vok)
    (dual-conforms-meets∞ ps₁ du₁ lp₁ lq₁ cp₁ cq₁)
... | _ | _ | _ | _ | pl-esend ps₁ | ~erecv du₁ | eput-ok vok _ cp₁ | eget-ok cq₁ | lv-put cv lp₁ | lv-get lq₁ =
  m-put-get (nat-eq σ τ) (val-ok-sent cv vok)
    (dual-conforms-meets∞ ps₁ du₁ lp₁ lq₁ cp₁ cq₁)
... | _ | _ | _ | _ | pl-erecv ps₁ | ~esend du₁ | eget-ok cp₁ | eput-ok vok _ cq₁ | lv-get lp₁ | lv-put cv lq₁ =
  m-get-put (nat-eq σ τ) (val-ok-sent cv vok)
    (dual-conforms-meets∞ ps₁ du₁ lp₁ lq₁ cp₁ cq₁)
... | _ | _ | _ | _ | pl-isend ps₁ _ | ~irecv du₁ _ | iput0-ok cp₁ | iget-ok cq₁ _ | lv-put _ lp₁ | lv-iget lq₁ _ =
  m-b0-iget (dual-conforms-meets∞ ps₁ du₁ lp₁ lq₁ cp₁ cq₁)
... | _ | _ | _ | _ | pl-isend _ ps₂ | ~irecv _ du₂ | iput1-ok cp₁ | iget-ok _ cq₂ | lv-put _ lp₁ | lv-iget _ lq₂ =
  m-b1-iget (dual-conforms-meets∞ ps₂ du₂ lp₁ lq₂ cp₁ cq₂)
... | _ | _ | _ | _ | pl-irecv ps₁ _ | ~isend du₁ _ | iget-ok cp₁ _ | iput0-ok cq₁ | lv-iget lp₁ _ | lv-put _ lq₁ =
  m-iget-b0 (dual-conforms-meets∞ ps₁ du₁ lp₁ lq₁ cp₁ cq₁)
... | _ | _ | _ | _ | pl-irecv _ ps₂ | ~isend _ du₂ | iget-ok _ cp₂ | iput1-ok cq₁ | lv-iget _ lp₂ | lv-put _ lq₁ =
  m-iget-b1 (dual-conforms-meets∞ ps₂ du₂ lp₂ lq₁ cp₂ cq₁)
... | _ | _ | _ | _ | pl-choose ps₁ _ | ~branch du₁ _ | pick0-ok cp₁ | cover-ok cq₁ _ | lv-pick0 lp₁ | lv-cover lq₁ _ =
  m-pick0 (dual-conforms-meets∞ ps₁ du₁ lp₁ lq₁ cp₁ cq₁)
... | _ | _ | _ | _ | pl-choose _ ps₂ | ~branch _ du₂ | pick1-ok cp₁ | cover-ok _ cq₂ | lv-pick1 lp₁ | lv-cover _ lq₂ =
  m-pick1 (dual-conforms-meets∞ ps₂ du₂ lp₁ lq₂ cp₁ cq₂)
... | _ | _ | _ | _ | pl-branch ps₁ _ | ~choose du₁ _ | cover-ok cp₁ _ | pick0-ok cq₁ | lv-cover lp₁ _ | lv-pick0 lq₁ =
  m-cover0 (dual-conforms-meets∞ ps₁ du₁ lp₁ lq₁ cp₁ cq₁)
... | _ | _ | _ | _ | pl-branch _ ps₂ | ~choose _ du₂ | cover-ok _ cp₂ | pick1-ok cq₁ | lv-cover _ lp₂ | lv-pick1 lq₁ =
  m-cover1 (dual-conforms-meets∞ ps₂ du₂ lp₂ lq₁ cp₂ cq₁)

dual-conforms-progress∞ :
  ∀ {Γ Δ ρ₁ ρ₂ σ τ p q s s′} →
  PlainProto∞ s →
  dual∞ s ~ s′ →
  LiveProc∞ p →
  LiveProc∞ q →
  Conforms∞ Γ ρ₁ p s →
  Conforms∞ Δ ρ₂ q s′ →
  Progress∞ (mc σ τ p q)
dual-conforms-progress∞ ps du lp lq cp cq =
  progress∞ (dual-conforms-meets∞ ps du lp lq cp cq)

dual-conforms-channel∞ :
  ∀ {p q s s′} →
  PlainProto∞ s →
  dual∞ s ~ s′ →
  LiveProc∞ p →
  LiveProc∞ q →
  Conforms∞ [] none p s →
  Conforms∞ [] none q s′ →
  Channel∞ p q s s′
dual-conforms-channel∞ ps du lp lq cp cq =
  channel∞ (dual-conforms-meets∞ ps du lp lq cp cq) cp cq du

------------------------------------------------------------------------
-- Concrete coinductive progress witnesses from dual conformance alone.
------------------------------------------------------------------------

natS-plain : PlainProto∞ natS
plainObs natS-plain = pl-recv refl natS-send-plain
  where
  natS-send-plain : PlainProto∞ (Muro.Rec.unfold Muro.Rec.natEnv (Muro.Rec.g-send nat (Muro.Rec.c-var "X")))
  plainObs natS-send-plain = pl-send refl natS-plain

natP-live : LiveProc∞ natP
liveAct natP-live = lv-get natP-put-live
  where
  natP-put-live : LiveProc∞ (unfoldP Muro.Rec.natPEnv (pg-put nat (var "n") (pc-var "X")))
  liveAct natP-put-live = lv-put refl natP-live

cliP-live : LiveProc∞ cliP
liveAct cliP-live = lv-put refl cliP-get-live
  where
  cliP-get-live : LiveProc∞ (unfoldP Muro.Rec.cliPEnv (pg-get nat "m" (pc-var "Y")))
  liveAct cliP-get-live = lv-get cliP-live

forever-channel∞ : Channel∞ natP cliP natS natBack
forever-channel∞ =
  dual-conforms-channel∞ natS-plain nat-dual natP-live cliP-live
    (nat-ok {[]} {none}) (cli-ok {[]} {none})

forever-dual-progress∞ : Progress∞ (mc none none natP cliP)
forever-dual-progress∞ = channel-progress∞ forever-channel∞

routeS-plain : PlainProto∞ routeS
plainObs routeS-plain = pl-irecv routeS-arm-plain routeS-end-plain
  where
  routeS-send-plain : PlainProto∞ (Muro.Rec.unfold Muro.Rec.routeEnv (Muro.Rec.g-send nat (Muro.Rec.c-var "X")))
  plainObs routeS-send-plain = pl-send refl routeS-plain

  routeS-arm-plain : PlainProto∞
    (Muro.Rec.unfold Muro.Rec.routeEnv
      (Muro.Rec.g-recv nat (Muro.Rec.c-emb (Muro.Rec.g-send nat (Muro.Rec.c-var "X")))))
  plainObs routeS-arm-plain = pl-recv refl routeS-send-plain

  routeS-end-plain : PlainProto∞ (Muro.Rec.unfold Muro.Rec.routeEnv Muro.Rec.g-end)
  plainObs routeS-end-plain = pl-end

routeP-live : LiveProc∞ routeP
liveAct routeP-live = lv-iget routeP-arm-live routeP-end-live
  where
  routeP-put-live : LiveProc∞ (unfoldP routePEnv (pg-put nat (var "n") (pc-var "X")))
  liveAct routeP-put-live = lv-put refl routeP-live

  routeP-arm-live : LiveProc∞
    (unfoldP routePEnv (pg-get nat "n" (pc-emb (pg-put nat (var "n") (pc-var "X")))))
  liveAct routeP-arm-live = lv-get routeP-put-live

  routeP-end-live : LiveProc∞ (unfoldP routePEnv pg-done)
  liveAct routeP-end-live = lv-done

onceP-live : LiveProc∞ onceP
liveAct onceP-live = lv-put refl lv-1
  where
  lv-4 : LiveProc∞ wR4
  liveAct lv-4 = lv-done

  lv-3 : LiveProc∞ wR3
  liveAct lv-3 = lv-put refl lv-4

  lv-2 : LiveProc∞ wR2
  liveAct lv-2 = lv-get lv-3

  lv-1 : LiveProc∞ wR1
  liveAct lv-1 = lv-put refl lv-2

wire-dual-progress∞ : Progress∞ (mc none none routeP onceP)
wire-dual-progress∞ =
  dual-conforms-progress∞ routeS-plain route-dual routeP-live onceP-live
    (route-ok {[]} {none}) (once-ok {[]})

wire-dual-ends :
  progress∞-reach wire-dual-progress∞ (wire-reach {none} {none}) ≡
  inj₁ (stopped both-done)
wire-dual-ends = refl

stream-plain : (n : ℕ) → PlainProto∞ (stream n)
plainObs (stream-plain n) = pl-esend (stream-plain (nsuc n))

puts-live : LiveProc∞ puts
liveAct puts-live = lv-put refl puts-live

takes-live : LiveProc∞ takes
liveAct takes-live = lv-get takes-live

stream-dual-progress∞ : Progress∞ (mc none none puts takes)
stream-dual-progress∞ =
  dual-conforms-progress∞
    (stream-plain nzero) (~-refl (dual∞ (stream nzero)))
    puts-live takes-live (stream-ok nzero {[]} {none}) (stream-dual-ok nzero {[]} {none})
