------------------------------------------------------------------------
-- Rendezvous crash-stop progress on the processes the meeting accepts.
--
-- `MeetsF` is that meeting. A receive carries its failure arm on the
-- process, and the continuation that meets is the success
-- continuation. `ArmsOk` is the arm obligation, asked separately.
--
-- `meet-fail-direct` says `ArmsOk` of both processes and a `MeetsF`
-- derivation give `FinalS` or a `_↣_` step from every configuration
-- a finite chain reaches from `initS`. The chain is inductive, so
-- the recursion is structural.
--
-- `to-meet` and `from-meet` say `MeetsF σ τ P Q` if and only if
-- `Meetsρ σ τ (erase P) (erase Q)`. `from-decide` reads a `yes`
-- answer of `decide` on those erasures as `MeetsF`. The progress
-- statement names `MeetsF`.
--
-- The buffered step stays `fail-nostuck`. `rec` is outside this
-- fragment. A reason payload is outside `ArmsOk`. `lib/muro/meet.ex`
-- steps the success continuation of a receive. That module is a
-- mirror of this meeting, tested, not proved equal to `MeetsF`.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.FailDirect where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.String.Base using (String)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

open import Muro.Session using
  ( Idx; none; Ty; nat; bit
  ; Val; zero; b0; b1
  ; ValExpr; lit
  ; Proc; done; stop; put; get; pick0; pick1; cover; iget; mget
  ; applyTy; sent
  ; Spine; Raw; FEnv; rawSpine; lenEnv; rawOf
  ; true≢false; just-inj
  )
open import Muro.AsyncFail
open import Muro.Meet hiding (AtField; at-here; at-there; OpensRec; op-nil; op-cell)
open import Muro.AsyncStep using (AtField; at-here; at-there; OpensRec; op-nil; op-cell)

open SConf

------------------------------------------------------------------------
-- The meeting. The failure arm is on the receive. It is not asked
-- again as a premise.
------------------------------------------------------------------------

data MeetsF (σ τ : Idx) : FProc → FProc → Set where
  f-done : MeetsF σ τ fdone fdone
  f-stop : MeetsF σ τ fstop fstop

  f-put-get : ∀ {A B v x P Q arm} →
    applyTy σ A ≡ applyTy τ B →
    sent v ≡ true →
    MeetsF σ (ext x v τ) P Q →
    MeetsF σ τ (fput A v P) (fget B x Q arm)

  f-get-put : ∀ {A B v x P Q arm} →
    applyTy σ A ≡ applyTy τ B →
    sent v ≡ true →
    MeetsF (ext x v σ) τ P Q →
    MeetsF σ τ (fget A x P arm) (fput B v Q)

  f-pick0-cover : ∀ {P Q R arm} →
    MeetsF σ τ P Q →
    MeetsF σ τ (fpick0 P) (fcover Q R arm)
  f-pick1-cover : ∀ {P Q R arm} →
    MeetsF σ τ P R →
    MeetsF σ τ (fpick1 P) (fcover Q R arm)
  f-cover-pick0 : ∀ {P Q R arm} →
    MeetsF σ τ P R →
    MeetsF σ τ (fcover P Q arm) (fpick0 R)
  f-cover-pick1 : ∀ {P Q R arm} →
    MeetsF σ τ Q R →
    MeetsF σ τ (fcover P Q arm) (fpick1 R)

  f-iget-b0 : ∀ {x P Q arm R} →
    MeetsF (ext x (lit b0) σ) τ P R →
    MeetsF σ τ (figet x P Q arm) (fput bit (lit b0) R)
  f-iget-b1 : ∀ {x P Q arm R} →
    MeetsF (ext x (lit b1) σ) τ Q R →
    MeetsF σ τ (figet x P Q arm) (fput bit (lit b1) R)
  f-b0-iget : ∀ {x P Q R arm} →
    MeetsF σ (ext x (lit b0) τ) P Q →
    MeetsF σ τ (fput bit (lit b0) P) (figet x Q R arm)
  f-b1-iget : ∀ {x P Q R arm} →
    MeetsF σ (ext x (lit b1) τ) P R →
    MeetsF σ τ (fput bit (lit b1) P) (figet x Q R arm)

  f-put-mget : ∀ {A B v x ps mf R P} →
    applyTy σ A ≡ applyTy τ B →
    sent v ≡ true →
    FSelectsV v ps R →
    MeetsF σ (ext x v τ) P R →
    MeetsF σ τ (fput A v P) (fmget B x ps mf)

  f-mget-put : ∀ {A B v x ps mf R Q} →
    applyTy σ A ≡ applyTy τ B →
    sent v ≡ true →
    FSelectsV v ps R →
    MeetsF (ext x v σ) τ R Q →
    MeetsF σ τ (fmget A x ps mf) (fput B v Q)

moveF : ∀ {σ τ P Q P′ Q′} →
        P ≡ P′ → Q ≡ Q′ → MeetsF σ τ P′ Q′ → MeetsF σ τ P Q
moveF refl refl m = m

shiftτ : ∀ {σ P Q ρ ρ′} → ρ′ ≡ ρ → MeetsF σ ρ P Q → MeetsF σ ρ′ P Q
shiftτ refl m = m

shiftσ : ∀ {τ P Q ρ ρ′} → ρ′ ≡ ρ → MeetsF ρ τ P Q → MeetsF ρ′ τ P Q
shiftσ refl m = m

shiftR : ∀ {σ τ P R R′} → R ≡ R′ → MeetsF σ τ P R → MeetsF σ τ P R′
shiftR refl m = m

shiftL : ∀ {σ τ Q R R′} → R ≡ R′ → MeetsF σ τ R Q → MeetsF σ τ R′ Q
shiftL refl m = m

------------------------------------------------------------------------
-- `MeetsF` is the erased meeting, and the erased meeting is `MeetsF`.
-- The recursive call of `from-meet` is the subderivation.
------------------------------------------------------------------------

to-meet : ∀ {σ τ P Q} → MeetsF σ τ P Q → Meetsρ σ τ (erase P) (erase Q)
to-meet f-done = done-done
to-meet f-stop = stop-stop
to-meet (f-put-get ty fv m) = put-get ty fv (to-meet m)
to-meet (f-get-put ty fv m) = get-put ty fv (to-meet m)
to-meet (f-pick0-cover m) = pick0-cover (to-meet m)
to-meet (f-pick1-cover m) = pick1-cover (to-meet m)
to-meet (f-cover-pick0 m) = cover-pick0 (to-meet m)
to-meet (f-cover-pick1 m) = cover-pick1 (to-meet m)
to-meet (f-iget-b0 m) = iget-b0 (to-meet m)
to-meet (f-iget-b1 m) = iget-b1 (to-meet m)
to-meet (f-b0-iget m) = b0-iget (to-meet m)
to-meet (f-b1-iget m) = b1-iget (to-meet m)
to-meet (f-put-mget ty fv sel m) =
  put-mget ty fv (selects-complete (toS-selectsV sel)) (to-meet m)
to-meet (f-mget-put ty fv sel m) =
  mget-put ty fv (selects-complete (toS-selectsV sel)) (to-meet m)

from-meet : ∀ {σ τ P Q} → Meetsρ σ τ (erase P) (erase Q) → MeetsF σ τ P Q
from-meet {P = P} {Q = Q} m = go P Q (erase P) (erase Q) refl refl m
  where
  go : ∀ {σ τ} (P Q : FProc) PL PR →
       erase P ≡ PL → erase Q ≡ PR →
       Meetsρ σ τ PL PR → MeetsF σ τ P Q
  go P Q .done .done eqP eqQ done-done =
    moveF (fromDone P eqP) (fromDone Q eqQ) f-done
  go P Q .stop .stop eqP eqQ stop-stop =
    moveF (fromStop P eqP) (fromStop Q eqQ) f-stop
  go P Q .(put A v P1) .(get B x Q1) eqP eqQ
      (put-get {A = A} {B = B} {v = v} {x = x} {P = P1} {Q = Q1} ty fv m′)
      with fromPut P eqP | fromGet Q eqQ
  ... | P′ , eqF , erP | arm , Q′ , eqG , erQ =
    moveF eqF eqG
      (f-put-get {arm = arm} ty fv
        (go P′ Q′ P1 Q1 erP erQ m′))
  go P Q .(get A x P1) .(put B v Q1) eqP eqQ
      (get-put {A = A} {B = B} {v = v} {x = x} {P = P1} {Q = Q1} ty fv m′)
      with fromGet P eqP | fromPut Q eqQ
  ... | arm , P′ , eqF , erP | Q′ , eqG , erQ =
    moveF eqF eqG
      (f-get-put {arm = arm} ty fv
        (go P′ Q′ P1 Q1 erP erQ m′))
  go P Q .(pick0 P1) .(cover Q1 R1) eqP eqQ
      (pick0-cover {P = P1} {Q = Q1} {R = R1} m′)
      with fromPick0 P eqP | fromCover Q eqQ
  ... | P′ , eqF , erP | arm , Q′ , _ , eqG , erQ , _ =
    moveF eqF eqG (f-pick0-cover {arm = arm} (go P′ Q′ P1 Q1 erP erQ m′))
  go P Q .(pick1 P1) .(cover Q1 R1) eqP eqQ
      (pick1-cover {P = P1} {Q = Q1} {R = R1} m′)
      with fromPick1 P eqP | fromCover Q eqQ
  ... | P′ , eqF , erP | arm , _ , R′ , eqG , _ , erR =
    moveF eqF eqG (f-pick1-cover {arm = arm} (go P′ R′ P1 R1 erP erR m′))
  go P Q .(cover P1 Q1) .(pick0 R1) eqP eqQ
      (cover-pick0 {P = P1} {Q = Q1} {R = R1} m′)
      with fromCover P eqP | fromPick0 Q eqQ
  ... | arm , P′ , _ , eqF , erP , _ | R′ , eqG , erR =
    moveF eqF eqG (f-cover-pick0 {arm = arm} (go P′ R′ P1 R1 erP erR m′))
  go P Q .(cover P1 Q1) .(pick1 R1) eqP eqQ
      (cover-pick1 {P = P1} {Q = Q1} {R = R1} m′)
      with fromCover P eqP | fromPick1 Q eqQ
  ... | arm , _ , Q′ , eqF , _ , erQ | R′ , eqG , erR =
    moveF eqF eqG (f-cover-pick1 {arm = arm} (go Q′ R′ Q1 R1 erQ erR m′))
  go P Q .(iget x P1 Q1) .(put bit (lit b0) R1) eqP eqQ
      (iget-b0 {x = x} {P = P1} {Q = Q1} {R = R1} m′)
      with fromIget P eqP | fromPut Q eqQ
  ... | arm , P′ , _ , eqF , erP , _ | R′ , eqG , erR =
    moveF eqF eqG
      (f-iget-b0 {arm = arm} (go P′ R′ P1 R1 erP erR m′))
  go P Q .(iget x P1 Q1) .(put bit (lit b1) R1) eqP eqQ
      (iget-b1 {x = x} {P = P1} {Q = Q1} {R = R1} m′)
      with fromIget P eqP | fromPut Q eqQ
  ... | arm , _ , Q′ , eqF , _ , erQ | R′ , eqG , erR =
    moveF eqF eqG
      (f-iget-b1 {arm = arm} (go Q′ R′ Q1 R1 erQ erR m′))
  go P Q .(put bit (lit b0) P1) .(iget x Q1 R1) eqP eqQ
      (b0-iget {x = x} {P = P1} {Q = Q1} {R = R1} m′)
      with fromPut P eqP | fromIget Q eqQ
  ... | P′ , eqF , erP | arm , Q′ , _ , eqG , erQ , _ =
    moveF eqF eqG
      (f-b0-iget {arm = arm} (go P′ Q′ P1 Q1 erP erQ m′))
  go P Q .(put bit (lit b1) P1) .(iget x Q1 R1) eqP eqQ
      (b1-iget {x = x} {P = P1} {Q = Q1} {R = R1} m′)
      with fromPut P eqP | fromIget Q eqQ
  ... | P′ , eqF , erP | arm , _ , R′ , eqG , _ , erR =
    moveF eqF eqG
      (f-b1-iget {arm = arm} (go P′ R′ P1 R1 erP erR m′))
  go P Q .(put A v P1) .(mget B x ps) eqP eqQ
      (put-mget {A = A} {B = B} {v = v} {x = x} {ps = ps} {R = R} {P = P1}
         ty fv sel m′)
      with fromPut P eqP | fromMget Q eqQ
  ... | P′ , eqF , erP | fps , mf , eqG , erArms
      with selects-sound sel
  ... | selects kn pk
      with rearm fps erArms (fromS-picks pk)
  ... | R′ , fpk , erR =
    moveF eqF eqG
      (f-put-mget {mf = mf} ty fv (fselectsV kn fpk)
        (go P′ R′ P1 R erP erR m′))
  go P Q .(mget A x ps) .(put B v Q1) eqP eqQ
      (mget-put {A = A} {B = B} {v = v} {x = x} {ps = ps} {R = R} {P = Q1}
         ty fv sel m′)
      with fromMget P eqP | fromPut Q eqQ
  ... | fps , mf , eqF , erArms | Q′ , eqG , erQ
      with selects-sound sel
  ... | selects kn pk
      with rearm fps erArms (fromS-picks pk)
  ... | R′ , fpk , erR =
    moveF eqF eqG
      (f-mget-put {mf = mf} ty fv (fselectsV kn fpk)
        (go R′ Q′ R Q1 erR erQ m′))

from-decide : ∀ {P Q m} →
              decide (erase P) (erase Q) ≡ yes m →
              MeetsF none none P Q
from-decide eq = from-meet (takeYes eq)

------------------------------------------------------------------------
-- A value selects one continuation. The result process is read off
-- the arm list, so two selections of one value agree.
------------------------------------------------------------------------

at-val : ∀ {y xs sp A A′} {v : Val A} {v′ : Val A′} →
         AtField y xs sp A v → AtField y xs sp A′ v′ →
         Σ (A ≡ A′) (λ eq → subst Val eq v ≡ v′)
at-val (at-here _) (at-here _) = refl , refl
at-val (at-here eq) (at-there neq _) = ⊥-elim (neq eq)
at-val (at-there neq _) (at-here eq) = ⊥-elim (neq eq)
at-val (at-there _ ih) (at-there _ ih′) = at-val ih ih′

open-env : ∀ {fs bs row e e′} →
           OpensRec {fs} bs row e → OpensRec bs row e′ → e ≡ e′
open-env op-nil op-nil = refl
open-env (op-cell _ rv ih) (op-cell _ rv′ ih′)
  rewrite open-env ih ih′ | just-inj (trans (sym rv) rv′) = refl

-- A witness that is not an index may differ. The equality of the
-- two witnesses moves the second proof onto the first.
move : ∀ {A B : Set} {f : A → B} {x y z} → y ≡ x → f y ≡ z → f x ≡ z
move refl q = q

move2 : ∀ {A B C : Set} {f : A → B → C} {a a′ b b′ z} →
        a′ ≡ a → b′ ≡ b → f a′ b′ ≡ z → f a b ≡ z
move2 refl refl q = q

spine-env : ∀ {sp rs rs′} {xs : List String} {e e′ : FEnv} →
            rawSpine sp ≡ just rs → lenEnv xs rs ≡ just e →
            rawSpine sp ≡ just rs′ → lenEnv xs rs′ ≡ just e′ →
            e ≡ e′
spine-env {xs = xs} spq en spq′ en′ =
  just-inj (trans (sym en)
    (move {f = lenEnv xs} (sym (just-inj (trans (sym spq) spq′))) en′))

pairSame : ∀ {A B} {a : Val A} {b : Val B} {ra ra′ rb rb′ e e′ x y} →
           rawOf a ≡ just ra → rawOf b ≡ just rb →
           lenEnv (x ∷ y ∷ []) (ra ∷ rb ∷ []) ≡ just e →
           rawOf a ≡ just ra′ → rawOf b ≡ just rb′ →
           lenEnv (x ∷ y ∷ []) (ra′ ∷ rb′ ∷ []) ≡ just e′ →
           e ≡ e′
pairSame {x = x} {y = y} qa qb en qa′ qb′ en′ =
  just-inj (trans (sym en)
    (move2 {f = λ ra rb → lenEnv (x ∷ y ∷ []) (ra ∷ rb ∷ [])}
           (sym (just-inj (trans (sym qa) qa′)))
           (sym (just-inj (trans (sym qb) qb′)))
           en′))

mutual
  fnat-uniq : ∀ {v ps i R R′} →
              FNatPicks v ps i R → FNatPicks v ps i R′ → R ≡ R′
  fnat-uniq fnat-bare fnat-bare = refl
  fnat-uniq (fnat-named _) (fnat-named _) = refl
  fnat-uniq (fnat-suc n) (fnat-suc n′) = fnat-uniq n n′

  fhit-uniq : ∀ {a c sp R R′} → FHit a c sp R → FHit a c sp R′ → R ≡ R′
  fhit-uniq fhit-bare fhit-bare = refl
  fhit-uniq {sp = sp} (fhit-named {xs = xs} {p = p} {rs = rs} _ spq en)
            (fhit-named {rs = rs′} _ spq′ en′) =
    cong (λ e → fsubstProc e p)
         (spine-env {sp = sp} {rs = rs} {rs′ = rs′} {xs = xs} spq en spq′ en′)
  fhit-uniq {sp = sp} (fhit-fork {xs = xs} {rs = rs} _ spq en at pk)
            (fhit-fork {rs = rs′} _ spq′ en′ at′ pk′) =
    cong₂ (λ e R → fsubstProc e R)
          (spine-env {sp = sp} {rs = rs} {rs′ = rs′} {xs = xs} spq en spq′ en′)
          (fpicks-at at pk at′ pk′)

  fctor-uniq : ∀ {cs c sp ps R R′} →
               FCtorPicks cs c sp ps R → FCtorPicks cs c sp ps R′ → R ≡ R′
  fctor-uniq (fcp-here _ h) (fcp-here _ h′) = fhit-uniq h h′
  fctor-uniq (fcp-here eq _) (fcp-there eq′ _) =
    ⊥-elim (true≢false (trans (sym eq) eq′))
  fctor-uniq (fcp-there eq _) (fcp-here eq′ _) =
    ⊥-elim (true≢false (trans (sym eq′) eq))
  fctor-uniq (fcp-there _ k) (fcp-there _ k′) = fctor-uniq k k′

  fpicks-uniq : ∀ {A v ps R R′} → FPicks A v ps R → FPicks A v ps R′ → R ≡ R′
  fpicks-uniq fpicks-b0-bare fpicks-b0-bare = refl
  fpicks-uniq fpicks-b0-named fpicks-b0-named = refl
  fpicks-uniq fpicks-b1-bare fpicks-b1-bare = refl
  fpicks-uniq fpicks-b1-named fpicks-b1-named = refl
  fpicks-uniq (fpicks-nat n) (fpicks-nat n′) = fnat-uniq n n′
  fpicks-uniq (fpicks-dat k) (fpicks-dat k′) = fctor-uniq k k′
  fpicks-uniq (fpicks-pair {a = a} {b = b} {ra = ra} {rb = rb} {P = P} qa qb en)
              (fpicks-pair {ra = ra′} {rb = rb′} qa′ qb′ en′) =
    cong (λ e → fsubstProc e P)
         (pairSame {a = a} {b = b} {ra = ra} {ra′ = ra′} {rb = rb} {rb′ = rb′}
                   qa qb en qa′ qb′ en′)
  fpicks-uniq (fpicks-rec {P = P} op) (fpicks-rec op′) =
    cong (λ e → fsubstProc e P) (open-env op op′)

  fpicks-at : ∀ {y xs sp A v qs R A′ v′ R′} →
              AtField y xs sp A v → FPicks A v qs R →
              AtField y xs sp A′ v′ → FPicks A′ v′ qs R′ →
              R ≡ R′
  fpicks-at at pk at′ pk′ with at-val at at′
  ... | refl , refl = fpicks-uniq pk pk′

known-same : ∀ {A} {v : ValExpr A} {u u′} → Known v u → Known v u′ → u ≡ u′
known-same kn kn′ = just-inj (trans (sym (known-complete kn)) (known-complete kn′))

fsel-uniq : ∀ {A} {v : ValExpr A} {ps R R′} →
            FSelectsV v ps R → FSelectsV v ps R′ → R ≡ R′
fsel-uniq {A} {ps = ps} (fselectsV kn pk) (fselectsV kn′ pk′) =
  fpicks-uniq pk (subst (λ u → FPicks A u ps _) (sym (known-same kn kn′)) pk′)

------------------------------------------------------------------------
-- A reachable configuration keeps the arms and, while both parties
-- are alive, the meeting. A dead party makes that obligation vacuous.
------------------------------------------------------------------------

record OkD (c : SConf) : Set where
  field
    heldL : ArmsOk (mR c) (lp c)
    heldR : ArmsOk (mL c) (rp c)
    whenL : deadL c ≡ true → mL c ≡ true
    whenR : deadR c ≡ true → mR c ≡ true
    joint : deadL c ≡ false → deadR c ≡ false →
            MeetsF (σ c) (τ c) (lp c) (rp c)

open OkD

live-halt : ∀ {b P Q} → b ≡ false → P ≡ Q → fhalt Q ≡ true → stopped b P ≡ true
live-halt refl refl h = h

deadGone : (d : SConf) → deadL d ≡ true ⊎ deadR d ≡ true →
          deadL d ≡ false → deadR d ≡ false →
          MeetsF (σ d) (τ d) (lp d) (rp d)
deadGone _ (inj₁ eq) p _ = ⊥-elim (true≢false (trans (sym eq) p))
deadGone _ (inj₂ eq) _ q = ⊥-elim (true≢false (trans (sym eq) q))

keepD : ∀ {c e} →
       mL e ≡ mL c → mR e ≡ mR c →
       deadL e ≡ deadL c → deadR e ≡ deadR c →
       OkD c →
       ArmsOk (mR e) (lp e) → ArmsOk (mL e) (rp e) →
       (deadL e ≡ false → deadR e ≡ false →
         MeetsF (σ e) (τ e) (lp e) (rp e)) →
       OkD e
keepD refl refl refl refl ok aL aR lv = record
  { heldL = aL
  ; heldR = aR
  ; whenL = whenL ok
  ; whenR = whenR ok
  ; joint = lv
  }

-- `refl` on the step's process equality substitutes the neutral
-- process by the constructor before the meeting is matched.
put-get-keep : ∀ {c A v P B x Q arm τ′} →
               lp c ≡ fput A v P → rp c ≡ fget B x Q arm →
               Ext x v (τ c) τ′ →
               MeetsF (σ c) (τ c) (lp c) (rp c) →
               MeetsF (σ c) τ′ P Q
put-get-keep {c} {v = v} {P = P} {x = x} {Q = Q} {τ′ = τ′} refl refl ex m =
  go m
  where
  go : MeetsF (σ c) (τ c) (fput _ v P) (fget _ x Q _) →
       MeetsF (σ c) τ′ P Q
  go (f-put-get _ _ ih) = shiftτ (ext-complete ex) ih

get-put-keep : ∀ {c A B v P x Q arm σ′} →
               lp c ≡ fget A x P arm → rp c ≡ fput B v Q →
               Ext x v (σ c) σ′ →
               MeetsF (σ c) (τ c) (lp c) (rp c) →
               MeetsF σ′ (τ c) P Q
get-put-keep {c} {v = v} {P = P} {x = x} {Q = Q} {σ′ = σ′} refl refl ex m =
  go m
  where
  go : MeetsF (σ c) (τ c) (fget _ x P _) (fput _ v Q) →
       MeetsF σ′ (τ c) P Q
  go (f-get-put _ _ ih) = shiftσ (ext-complete ex) ih

pick0-keep : ∀ {c P Q R arm} →
             lp c ≡ fpick0 P → rp c ≡ fcover Q R arm →
             MeetsF (σ c) (τ c) (lp c) (rp c) →
             MeetsF (σ c) (τ c) P Q
pick0-keep {c} {P = P} {Q = Q} refl refl m = go m
  where
  go : MeetsF (σ c) (τ c) (fpick0 P) (fcover Q _ _) →
       MeetsF (σ c) (τ c) P Q
  go (f-pick0-cover ih) = ih

pick1-keep : ∀ {c P Q R arm} →
             lp c ≡ fpick1 P → rp c ≡ fcover Q R arm →
             MeetsF (σ c) (τ c) (lp c) (rp c) →
             MeetsF (σ c) (τ c) P R
pick1-keep {c} {P = P} {R = R} refl refl m = go m
  where
  go : MeetsF (σ c) (τ c) (fpick1 P) (fcover _ R _) →
       MeetsF (σ c) (τ c) P R
  go (f-pick1-cover ih) = ih

cover0-keep : ∀ {c P Q R arm} →
              lp c ≡ fcover P Q arm → rp c ≡ fpick0 R →
              MeetsF (σ c) (τ c) (lp c) (rp c) →
              MeetsF (σ c) (τ c) P R
cover0-keep {c} {P = P} {R = R} refl refl m = go m
  where
  go : MeetsF (σ c) (τ c) (fcover P _ _) (fpick0 R) →
       MeetsF (σ c) (τ c) P R
  go (f-cover-pick0 ih) = ih

cover1-keep : ∀ {c P Q R arm} →
              lp c ≡ fcover P Q arm → rp c ≡ fpick1 R →
              MeetsF (σ c) (τ c) (lp c) (rp c) →
              MeetsF (σ c) (τ c) Q R
cover1-keep {c} {Q = Q} {R = R} refl refl m = go m
  where
  go : MeetsF (σ c) (τ c) (fcover _ Q _) (fpick1 R) →
       MeetsF (σ c) (τ c) Q R
  go (f-cover-pick1 ih) = ih

iget0-keep : ∀ {c x P Q arm R σ′} →
             lp c ≡ figet x P Q arm → rp c ≡ fput bit (lit b0) R →
             Ext x (lit b0) (σ c) σ′ →
             MeetsF (σ c) (τ c) (lp c) (rp c) →
             MeetsF σ′ (τ c) P R
iget0-keep {c} {x = x} {P = P} {R = R} {σ′ = σ′} refl refl ex m = go m
  where
  go : MeetsF (σ c) (τ c) (figet x P _ _) (fput bit (lit b0) R) →
       MeetsF σ′ (τ c) P R
  go (f-iget-b0 ih) = shiftσ (ext-complete ex) ih

iget1-keep : ∀ {c x P Q arm R σ′} →
             lp c ≡ figet x P Q arm → rp c ≡ fput bit (lit b1) R →
             Ext x (lit b1) (σ c) σ′ →
             MeetsF (σ c) (τ c) (lp c) (rp c) →
             MeetsF σ′ (τ c) Q R
iget1-keep {c} {x = x} {Q = Q} {R = R} {σ′ = σ′} refl refl ex m = go m
  where
  go : MeetsF (σ c) (τ c) (figet x _ Q _) (fput bit (lit b1) R) →
       MeetsF σ′ (τ c) Q R
  go (f-iget-b1 ih) = shiftσ (ext-complete ex) ih

b0-keep : ∀ {c x P Q R arm τ′} →
          lp c ≡ fput bit (lit b0) P → rp c ≡ figet x Q R arm →
          Ext x (lit b0) (τ c) τ′ →
          MeetsF (σ c) (τ c) (lp c) (rp c) →
          MeetsF (σ c) τ′ P Q
b0-keep {c} {x = x} {P = P} {Q = Q} {τ′ = τ′} refl refl ex m = go m
  where
  go : MeetsF (σ c) (τ c) (fput bit (lit b0) P) (figet x Q _ _) →
       MeetsF (σ c) τ′ P Q
  go (f-b0-iget ih) = shiftτ (ext-complete ex) ih

b1-keep : ∀ {c x P Q R arm τ′} →
          lp c ≡ fput bit (lit b1) P → rp c ≡ figet x Q R arm →
          Ext x (lit b1) (τ c) τ′ →
          MeetsF (σ c) (τ c) (lp c) (rp c) →
          MeetsF (σ c) τ′ P R
b1-keep {c} {x = x} {P = P} {R = R} {τ′ = τ′} refl refl ex m = go m
  where
  go : MeetsF (σ c) (τ c) (fput bit (lit b1) P) (figet x _ R _) →
       MeetsF (σ c) τ′ P R
  go (f-b1-iget ih) = shiftτ (ext-complete ex) ih

put-mget-keep : ∀ {c A v P B x ps mf R τ′} →
                lp c ≡ fput A v P → rp c ≡ fmget B x ps mf →
                (fsel : FSelectsV v ps R) → Ext x v (τ c) τ′ →
                MeetsF (σ c) (τ c) (lp c) (rp c) →
                MeetsF (σ c) τ′ P R
put-mget-keep {c} {v = v} {P = P} {x = x} {ps = ps} {R = R} {τ′ = τ′}
              refl refl fsel ex m = go m
  where
  go : MeetsF (σ c) (τ c) (fput _ v P) (fmget _ x ps _) →
       MeetsF (σ c) τ′ P R
  go (f-put-mget {R = R0} _ _ fsel0 ih) =
    shiftR (fsel-uniq fsel0 fsel) (shiftτ (ext-complete ex) ih)

mget-put-keep : ∀ {c A B v Q x ps mf R σ′} →
                lp c ≡ fmget A x ps mf → rp c ≡ fput B v Q →
                (fsel : FSelectsV v ps R) → Ext x v (σ c) σ′ →
                MeetsF (σ c) (τ c) (lp c) (rp c) →
                MeetsF σ′ (τ c) R Q
mget-put-keep {c} {v = v} {Q = Q} {x = x} {ps = ps} {R = R} {σ′ = σ′}
              refl refl fsel ex m = go m
  where
  go : MeetsF (σ c) (τ c) (fmget _ x ps _) (fput _ v Q) →
       MeetsF σ′ (τ c) R Q
  go (f-mget-put {R = R0} _ _ fsel0 ih) =
    shiftL (fsel-uniq fsel0 fsel) (shiftσ (ext-complete ex) ih)

preserveF : ∀ {c e} → OkD c → c ↣ e → OkD e
preserveF {c} {e = tgt} ok
  (s-put-get {A = A} {B = B} {v = v} {x = x} {P = P} {Q = Q} {arm = arm} {τ′ = τ′}
     eqL eqR eL eR _ _ ex) =
  keepD {e = tgt} refl refl refl refl ok
    (body-put (armsAt eqL (heldL ok)))
    (body-get (armsAt eqR (heldR ok)))
    (λ _ _ → put-get-keep {c = c} {A = A} {v = v} {P = P} {B = B} {x = x} {Q = Q}
               {arm = arm} {τ′ = τ′} eqL eqR ex (joint ok eL eR))
preserveF {c} {e = tgt} ok
  (s-get-put {A = A} {B = B} {v = v} {x = x} {P = P} {Q = Q} {arm = arm} {σ′ = σ′}
     eqL eqR eL eR _ _ ex) =
  keepD {e = tgt} refl refl refl refl ok
    (body-get (armsAt eqL (heldL ok)))
    (body-put (armsAt eqR (heldR ok)))
    (λ _ _ → get-put-keep {c = c} {A = A} {B = B} {v = v} {P = P} {x = x} {Q = Q}
               {arm = arm} {σ′ = σ′} eqL eqR ex (joint ok eL eR))
preserveF {c} {e = tgt} ok
  (s-pick0-cover {P = P} {Q = Q} {R = R} {arm = arm} eqL eqR eL eR) =
  keepD {e = tgt} refl refl refl refl ok
    (body-pick0 (armsAt eqL (heldL ok)))
    (proj₁ (body-cover (armsAt eqR (heldR ok))))
    (λ _ _ → pick0-keep {c = c} {P = P} {Q = Q} {R = R} {arm = arm}
               eqL eqR (joint ok eL eR))
preserveF {c} {e = tgt} ok
  (s-pick1-cover {P = P} {Q = Q} {R = R} {arm = arm} eqL eqR eL eR) =
  keepD {e = tgt} refl refl refl refl ok
    (body-pick1 (armsAt eqL (heldL ok)))
    (proj₂ (body-cover (armsAt eqR (heldR ok))))
    (λ _ _ → pick1-keep {c = c} {P = P} {Q = Q} {R = R} {arm = arm}
               eqL eqR (joint ok eL eR))
preserveF {c} {e = tgt} ok
  (s-cover-pick0 {P = P} {Q = Q} {R = R} {arm = arm} eqL eqR eL eR) =
  keepD {e = tgt} refl refl refl refl ok
    (proj₁ (body-cover (armsAt eqL (heldL ok))))
    (body-pick0 (armsAt eqR (heldR ok)))
    (λ _ _ → cover0-keep {c = c} {P = P} {Q = Q} {R = R} {arm = arm}
               eqL eqR (joint ok eL eR))
preserveF {c} {e = tgt} ok
  (s-cover-pick1 {P = P} {Q = Q} {R = R} {arm = arm} eqL eqR eL eR) =
  keepD {e = tgt} refl refl refl refl ok
    (proj₂ (body-cover (armsAt eqL (heldL ok))))
    (body-pick1 (armsAt eqR (heldR ok)))
    (λ _ _ → cover1-keep {c = c} {P = P} {Q = Q} {R = R} {arm = arm}
               eqL eqR (joint ok eL eR))
preserveF {c} {e = tgt} ok
  (s-iget-b0 {x = x} {P = P} {Q = Q} {arm = arm} {R = R} {σ′ = σ′} eqL eqR eL eR ex) =
  keepD {e = tgt} refl refl refl refl ok
    (proj₁ (body-iget (armsAt eqL (heldL ok))))
    (body-put (armsAt eqR (heldR ok)))
    (λ _ _ → iget0-keep {c = c} {x = x} {P = P} {Q = Q} {arm = arm} {R = R} {σ′ = σ′}
               eqL eqR ex (joint ok eL eR))
preserveF {c} {e = tgt} ok
  (s-iget-b1 {x = x} {P = P} {Q = Q} {arm = arm} {R = R} {σ′ = σ′} eqL eqR eL eR ex) =
  keepD {e = tgt} refl refl refl refl ok
    (proj₂ (body-iget (armsAt eqL (heldL ok))))
    (body-put (armsAt eqR (heldR ok)))
    (λ _ _ → iget1-keep {c = c} {x = x} {P = P} {Q = Q} {arm = arm} {R = R} {σ′ = σ′}
               eqL eqR ex (joint ok eL eR))
preserveF {c} {e = tgt} ok
  (s-b0-iget {x = x} {P = P} {Q = Q} {R = R} {arm = arm} {τ′ = τ′} eqL eqR eL eR ex) =
  keepD {e = tgt} refl refl refl refl ok
    (body-put (armsAt eqL (heldL ok)))
    (proj₁ (body-iget (armsAt eqR (heldR ok))))
    (λ _ _ → b0-keep {c = c} {x = x} {P = P} {Q = Q} {R = R} {arm = arm} {τ′ = τ′}
               eqL eqR ex (joint ok eL eR))
preserveF {c} {e = tgt} ok
  (s-b1-iget {x = x} {P = P} {Q = Q} {R = R} {arm = arm} {τ′ = τ′} eqL eqR eL eR ex) =
  keepD {e = tgt} refl refl refl refl ok
    (body-put (armsAt eqL (heldL ok)))
    (proj₂ (body-iget (armsAt eqR (heldR ok))))
    (λ _ _ → b1-keep {c = c} {x = x} {P = P} {Q = Q} {R = R} {arm = arm} {τ′ = τ′}
               eqL eqR ex (joint ok eL eR))
preserveF {c} {e = tgt} ok
  (s-put-mget {A = A} {B = B} {v = v} {x = x} {ps = ps} {mf = mf} {R = R} {P = P} {τ′ = τ′}
     eqL eqR eL eR _ _ fsel ex) =
  keepD {e = tgt} refl refl refl refl ok
    (body-put (armsAt eqL (heldL ok)))
    (arms-sel (mget-arms (armsAt eqR (heldR ok))) fsel)
    (λ _ _ → put-mget-keep {c = c} {A = A} {v = v} {P = P} {B = B} {x = x} {ps = ps}
               {mf = mf} {R = R} {τ′ = τ′} eqL eqR fsel ex (joint ok eL eR))
preserveF {c} {e = tgt} ok
  (s-mget-put {A = A} {B = B} {v = v} {x = x} {ps = ps} {mf = mf} {R = R} {Q = Q} {σ′ = σ′}
     eqL eqR eL eR _ _ fsel ex) =
  keepD {e = tgt} refl refl refl refl ok
    (arms-sel (mget-arms (armsAt eqL (heldL ok))) fsel)
    (body-put (armsAt eqR (heldR ok)))
    (λ _ _ → mget-put-keep {c = c} {A = A} {B = B} {v = v} {Q = Q} {x = x} {ps = ps}
               {mf = mf} {R = R} {σ′ = σ′} eqL eqR fsel ex (joint ok eL eR))
preserveF ok (s-crash-l _ mEq _) = record
  { heldL = heldL ok
  ; heldR = heldR ok
  ; whenL = λ _ → mEq
  ; whenR = whenR ok
  ; joint = λ p _ → ⊥-elim (true≢false p)
  }
preserveF ok (s-crash-r _ mEq _) = record
  { heldL = heldL ok
  ; heldR = heldR ok
  ; whenL = whenL ok
  ; whenR = λ _ → mEq
  ; joint = λ _ q → ⊥-elim (true≢false q)
  }
preserveF {e = tgt} ok (s-putL-gone eq _ eR) =
  keepD {e = tgt} refl refl refl refl ok
    (body-put (armsAt eq (heldL ok))) (heldR ok) (deadGone tgt (inj₂ eR))
preserveF {e = tgt} ok (s-putR-gone eq _ eL) =
  keepD {e = tgt} refl refl refl refl ok
    (heldL ok) (body-put (armsAt eq (heldR ok))) (deadGone tgt (inj₁ eL))
preserveF {e = tgt} ok (s-pick0L-gone eq _ eR) =
  keepD {e = tgt} refl refl refl refl ok
    (body-pick0 (armsAt eq (heldL ok))) (heldR ok) (deadGone tgt (inj₂ eR))
preserveF {e = tgt} ok (s-pick1L-gone eq _ eR) =
  keepD {e = tgt} refl refl refl refl ok
    (body-pick1 (armsAt eq (heldL ok))) (heldR ok) (deadGone tgt (inj₂ eR))
preserveF {e = tgt} ok (s-pick0R-gone eq _ eL) =
  keepD {e = tgt} refl refl refl refl ok
    (heldL ok) (body-pick0 (armsAt eq (heldR ok))) (deadGone tgt (inj₁ eL))
preserveF {e = tgt} ok (s-pick1R-gone eq _ eL) =
  keepD {e = tgt} refl refl refl refl ok
    (heldL ok) (body-pick1 (armsAt eq (heldR ok))) (deadGone tgt (inj₁ eL))
preserveF {e = tgt} ok (s-failL-get eq _ eR) =
  keepD {e = tgt} refl refl refl refl ok
    (arm-get (whenR ok eR) (armsAt eq (heldL ok))) (heldR ok) (deadGone tgt (inj₂ eR))
preserveF {e = tgt} ok (s-failR-get eq _ eL) =
  keepD {e = tgt} refl refl refl refl ok
    (heldL ok) (arm-get (whenL ok eL) (armsAt eq (heldR ok))) (deadGone tgt (inj₁ eL))
preserveF {e = tgt} ok (s-failL-cover eq _ eR) =
  keepD {e = tgt} refl refl refl refl ok
    (arm-cover (whenR ok eR) (armsAt eq (heldL ok))) (heldR ok) (deadGone tgt (inj₂ eR))
preserveF {e = tgt} ok (s-failR-cover eq _ eL) =
  keepD {e = tgt} refl refl refl refl ok
    (heldL ok) (arm-cover (whenL ok eL) (armsAt eq (heldR ok))) (deadGone tgt (inj₁ eL))
preserveF {e = tgt} ok (s-failL-iget eq _ eR) =
  keepD {e = tgt} refl refl refl refl ok
    (arm-iget (whenR ok eR) (armsAt eq (heldL ok))) (heldR ok) (deadGone tgt (inj₂ eR))
preserveF {e = tgt} ok (s-failR-iget eq _ eL) =
  keepD {e = tgt} refl refl refl refl ok
    (heldL ok) (arm-iget (whenL ok eL) (armsAt eq (heldR ok))) (deadGone tgt (inj₁ eL))
preserveF {e = tgt} ok (s-failL-mget eq _ eR) =
  keepD {e = tgt} refl refl refl refl ok
    (arm-mget (whenR ok eR) (armsAt eq (heldL ok))) (heldR ok) (deadGone tgt (inj₂ eR))
preserveF {e = tgt} ok (s-failR-mget eq _ eL) =
  keepD {e = tgt} refl refl refl refl ok
    (heldL ok) (arm-mget (whenL ok eL) (armsAt eq (heldR ok))) (deadGone tgt (inj₁ eL))

------------------------------------------------------------------------
-- While both parties are alive the meeting gives the step. One live
-- party takes the failure arm, or finishes. `fhalt` reads that end.
------------------------------------------------------------------------

stepLive : ∀ {c} (ok : OkD c) →
                deadL c ≡ false → deadR c ≡ false →
                FinalS c ⊎ Σ SConf (λ e → c ↣ e)
stepLive {c} ok eL eR =
  finish (lp c) (rp c) (joint ok eL eR) refl refl
  where
  finish : (P Q : FProc) → MeetsF (σ c) (τ c) P Q →
           lp c ≡ P → rp c ≡ Q →
           FinalS c ⊎ Σ SConf (λ e → c ↣ e)
  finish fdone fdone f-done eqL eqR =
    inj₁ (mkFinalS (live-halt eL eqL refl) (live-halt eR eqR refl))
  finish fstop fstop f-stop eqL eqR =
    inj₁ (mkFinalS (live-halt eL eqL refl) (live-halt eR eqR refl))
  finish (fput A v P) (fget B x Q arm) (f-put-get ty fv _) eqL eqR =
    inj₂ (seenS (s-put-get eqL eqR eL eR ty (send-sound fv) (ext-sound x v (τ c))))
  finish (fget A x P arm) (fput B v Q) (f-get-put ty fv _) eqL eqR =
    inj₂ (seenS (s-get-put eqL eqR eL eR ty (send-sound fv) (ext-sound x v (σ c))))
  finish (fpick0 P) (fcover Q R arm) (f-pick0-cover _) eqL eqR =
    inj₂ (seenS (s-pick0-cover eqL eqR eL eR))
  finish (fpick1 P) (fcover Q R arm) (f-pick1-cover _) eqL eqR =
    inj₂ (seenS (s-pick1-cover eqL eqR eL eR))
  finish (fcover P Q arm) (fpick0 R) (f-cover-pick0 _) eqL eqR =
    inj₂ (seenS (s-cover-pick0 eqL eqR eL eR))
  finish (fcover P Q arm) (fpick1 R) (f-cover-pick1 _) eqL eqR =
    inj₂ (seenS (s-cover-pick1 eqL eqR eL eR))
  finish (figet x P Q arm) (fput bit (lit b0) R) (f-iget-b0 _) eqL eqR =
    inj₂ (seenS (s-iget-b0 eqL eqR eL eR (ext-sound x (lit b0) (σ c))))
  finish (figet x P Q arm) (fput bit (lit b1) R) (f-iget-b1 _) eqL eqR =
    inj₂ (seenS (s-iget-b1 eqL eqR eL eR (ext-sound x (lit b1) (σ c))))
  finish (fput bit (lit b0) P) (figet x Q R arm) (f-b0-iget _) eqL eqR =
    inj₂ (seenS (s-b0-iget eqL eqR eL eR (ext-sound x (lit b0) (τ c))))
  finish (fput bit (lit b1) P) (figet x Q R arm) (f-b1-iget _) eqL eqR =
    inj₂ (seenS (s-b1-iget eqL eqR eL eR (ext-sound x (lit b1) (τ c))))
  finish (fput A v P) (fmget B x ps mf) (f-put-mget ty fv sel _) eqL eqR =
    inj₂ (seenS (s-put-mget eqL eqR eL eR ty (send-sound fv) sel (ext-sound x v (τ c))))
  finish (fmget A x ps mf) (fput B v Q) (f-mget-put ty fv sel _) eqL eqR =
    inj₂ (seenS (s-mget-put eqL eqR eL eR ty (send-sound fv) sel (ext-sound x v (σ c))))

leftLive : ∀ {c} (ok : OkD c) → deadL c ≡ false → deadR c ≡ true →
        FinalS c ⊎ Σ SConf (λ e → c ↣ e)
leftLive {c} ok eL eR =
  go (lp c) (armsTrue (whenR ok eR) (heldL ok)) refl
  where
  go : (P : FProc) → ArmsOk true P → lp c ≡ P →
       FinalS c ⊎ Σ SConf (λ e → c ↣ e)
  go fdone _ eq =
    inj₁ (mkFinalS (live-halt eL eq refl) (stopped-yes eR))
  go fstop _ eq =
    inj₁ (mkFinalS (live-halt eL eq refl) (stopped-yes eR))
  go (fput _ _ _) (ok-put _) eq = inj₂ (seenS (s-putL-gone eq eL eR))
  go (fpick0 _) (ok-pick0 _) eq = inj₂ (seenS (s-pick0L-gone eq eL eR))
  go (fpick1 _) (ok-pick1 _) eq = inj₂ (seenS (s-pick1L-gone eq eL eR))
  go (fget _ _ _ nothing) () _
  go (fget _ _ _ (just _)) _ eq = inj₂ (seenS (s-failL-get eq eL eR))
  go (fcover _ _ nothing) () _
  go (fcover _ _ (just _)) _ eq = inj₂ (seenS (s-failL-cover eq eL eR))
  go (figet _ _ _ nothing) () _
  go (figet _ _ _ (just _)) _ eq = inj₂ (seenS (s-failL-iget eq eL eR))
  go (fmget _ _ _ nothing) () _
  go (fmget _ _ _ (just _)) _ eq = inj₂ (seenS (s-failL-mget eq eL eR))

rightLive : ∀ {c} (ok : OkD c) → deadR c ≡ false → deadL c ≡ true →
        FinalS c ⊎ Σ SConf (λ e → c ↣ e)
rightLive {c} ok eR eL =
  go (rp c) (armsTrue (whenL ok eL) (heldR ok)) refl
  where
  go : (P : FProc) → ArmsOk true P → rp c ≡ P →
       FinalS c ⊎ Σ SConf (λ e → c ↣ e)
  go fdone _ eq =
    inj₁ (mkFinalS (stopped-yes eL) (live-halt eR eq refl))
  go fstop _ eq =
    inj₁ (mkFinalS (stopped-yes eL) (live-halt eR eq refl))
  go (fput _ _ _) (ok-put _) eq = inj₂ (seenS (s-putR-gone eq eR eL))
  go (fpick0 _) (ok-pick0 _) eq = inj₂ (seenS (s-pick0R-gone eq eR eL))
  go (fpick1 _) (ok-pick1 _) eq = inj₂ (seenS (s-pick1R-gone eq eR eL))
  go (fget _ _ _ nothing) () _
  go (fget _ _ _ (just _)) _ eq = inj₂ (seenS (s-failR-get eq eR eL))
  go (fcover _ _ nothing) () _
  go (fcover _ _ (just _)) _ eq = inj₂ (seenS (s-failR-cover eq eR eL))
  go (figet _ _ _ nothing) () _
  go (figet _ _ _ (just _)) _ eq = inj₂ (seenS (s-failR-iget eq eR eL))
  go (fmget _ _ _ nothing) () _
  go (fmget _ _ _ (just _)) _ eq = inj₂ (seenS (s-failR-mget eq eR eL))

progressF : ∀ {c} → OkD c → FinalS c ⊎ Σ SConf (λ e → c ↣ e)
progressF {c} ok with deadL c in eL | deadR c in eR
... | false | false = stepLive ok eL eR
... | true | true = inj₁ (mkFinalS (stopped-yes eL) (stopped-yes eR))
... | false | true = leftLive ok eL eR
... | true | false = rightLive ok eR eL

initOk : ∀ mL₀ mR₀ P Q →
         ArmsOk mR₀ P → ArmsOk mL₀ Q →
         MeetsF none none P Q →
         OkD (initS mL₀ mR₀ P Q)
initOk mL₀ mR₀ P Q aL aR m = record
  { heldL = aL
  ; heldR = aR
  ; whenL = λ ()
  ; whenR = λ ()
  ; joint = λ _ _ → m
  }

meet-fail-direct : ∀ (mL₀ mR₀ : Bool) (P Q : FProc) →
                   ArmsOk mR₀ P → ArmsOk mL₀ Q →
                   MeetsF none none P Q →
                   ∀ {d} → ReachS (initS mL₀ mR₀ P Q) d →
                   FinalS d ⊎ Σ SConf (λ e → d ↣ e)
meet-fail-direct mL₀ mR₀ P Q aL aR m r =
  walk (initOk mL₀ mR₀ P Q aL aR m) r
  where
  walk : ∀ {c d} → OkD c → ReachS c d →
         FinalS d ⊎ Σ SConf (λ e → d ↣ e)
  walk ok ρhere = progressF ok
  walk ok (ρthere st r′) = walk (preserveF ok st) r′

------------------------------------------------------------------------
-- Concrete meetings. `done` and `stop` are final. A nat send meets
-- the receive, and that derivation is its own erasure round trip.
-- The sender then stops, and the receiver's arm runs.
------------------------------------------------------------------------

done-direct :
  meet-fail-direct false false fdone fdone ok-done ok-done f-done ρhere
  ≡ inj₁ (mkFinalS refl refl)
done-direct = refl

stop-direct :
  meet-fail-direct false false fstop fstop ok-stop ok-stop f-stop ρhere
  ≡ inj₁ (mkFinalS refl refl)
stop-direct = refl

receiver : FProc
receiver = fget nat "x" fdone (just fdone)

sender : FProc
sender = fput nat (lit zero) fdone

zero-meet : MeetsF none none receiver sender
zero-meet = f-get-put refl refl f-done

pair-round : from-meet (to-meet zero-meet) ≡ zero-meet
pair-round = refl

start : SConf
start = initS false true receiver sender

crashed : SConf
crashed = record start { deadR = true }

armed : SConf
armed = record crashed { lp = fdone }

crash-step : start ↣ crashed
crash-step = s-crash-r refl refl refl

arm-step : crashed ↣ armed
arm-step = s-failL-get refl refl refl

crash-open :
  meet-fail-direct false true receiver sender
    (ok-get-yes ok-done ok-done) (ok-put ok-done) zero-meet
    (ρthere crash-step ρhere)
  ≡ inj₂ (armed , arm-step)
crash-open = refl

crash-done :
  meet-fail-direct false true receiver sender
    (ok-get-yes ok-done ok-done) (ok-put ok-done) zero-meet
    (ρthere crash-step (ρthere arm-step ρhere))
  ≡ inj₁ (mkFinalS refl refl)
crash-done = refl
