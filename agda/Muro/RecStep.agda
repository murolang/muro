------------------------------------------------------------------------
-- Progress for a coinductive meeting.
--
-- `Meets∞` in `Muro.Rec` is one observation, then the continuations.
-- `_⇄∞_` is that observation as a step on configurations, defined
-- here without a `Meets∞` premise. `sent`, `applyTy`, and `ext` are
-- the language. `rec-progress` says a `Meets∞` derivation gives
-- `Finished∞` or a `_⇄∞_` step from every configuration a finite
-- chain of those steps reaches. The chain is inductive, so the
-- recursion is structural. Each process is observed once, under the
-- guard of `act`.
--
-- The actions are the ones `MStep` names: `p-done`, `p-stop`, `put`
-- against `get` when `sent` holds, `pick` against `cover`, and a
-- literal bit against `iget`. A `case` on a received constructor is
-- not an action of `MStep`. An evidence bound is a conformance rule
-- and is not a separate meeting rule. A buffer, a crash, and a third
-- party are not this step.
--
-- The hypothesis is `Meets∞`. That is the acceptance predicate of
-- this model. `lib/muro/meet.ex` is a mirror of the elaboration and
-- the bisimulation, tested, not proved equal to `Meets∞`.
-- `accept-nostuckʳ` is the compiled graph, a different statement.
-- `done-finished`, `halt-not-finished∞`, `forever-steps`,
-- `forever-again`, `flag-steps`, `stream-steps`, and `wire-ends`
-- are the concrete meetings.
------------------------------------------------------------------------

{-# OPTIONS --safe --guardedness #-}

module Muro.RecStep where

open import Data.Bool.Base using (true)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using ([])
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym)

¬_ : Set → Set
¬ A = A → ⊥

open import Muro.Session using
  ( Idx; Ty; nat; bit
  ; ValExpr; lit; var
  ; b0; b1; one
  ; applyTy; sent
  )
open import Muro.Rec using
  ( ∞Proc; PStep; p-done; p-stop; p-put; p-get
  ; p-pick0; p-pick1; p-cover; p-iget
  ; Meets∞; MStep
  ; m-done; m-stop; m-put-get; m-get-put
  ; m-pick0; m-pick1; m-cover0; m-cover1
  ; m-iget-b0; m-iget-b1; m-b0-iget; m-b1-iget
  ; ext; nat-eq
  ; PG; pg-done; pg-put; pg-get; pg-iget
  ; PC; pc-emb; pc-var
  ; unfoldP
  ; natP; cliP; forever
  ; routePEnv; routeP; onceP; wire
  ; flagP; downP; flag-meet
  ; puts; takes; stream-meet
  )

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
