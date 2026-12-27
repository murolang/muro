------------------------------------------------------------------------
-- Rendezvous crash-stop progress on the processes the meeting accepts.
--
-- `MeetsF` is that meeting. A receive carries its failure arm on the
-- process, and the continuation that meets is the success
-- continuation. `ArmsOk` is the arm obligation, asked separately.
-- `decideFρ` and `decideF` decide `MeetsF` directly over `FProc` by
-- structural recursion on the success-spine bound `fsize P + fsize Q`,
-- without calling `erase`. `checkMeetF` and `acceptMeetF` combine
-- `arms?` and `decideF` directly over `(P, Q : FProc)`, and
-- `accept-meet-fail-direct` proves rendezvous crash-stop progress
-- directly from `acceptMeetF mL₀ mR₀ P Q ≡ true`.
--
-- `meet-fail-direct` says `ArmsOk` of both processes and a `MeetsF`
-- derivation give `FinalS` or a `_↣_` step from every configuration
-- a finite chain reaches from `initS`. The chain is inductive, so
-- the recursion is structural.
--
-- `to-meet` and `from-meet` say `MeetsF σ τ P Q` if and only if
-- `Meetsρ σ τ (erase P) (erase Q)`. `from-decide` reads a `yes`
-- answer of `decide` on those erasures as `MeetsF`, and
-- `decideFρ-agrees` / `decideF-agrees` prove that `decideFρ` and
-- `decideF` return the exact same verdict as `Muro.Meet.decideρ` and
-- `Muro.Meet.decide` on `(erase P, erase Q)`.
--
-- Direct buffered crash-stop checking and progress over `FConf` are
-- in `Muro.AsyncFailDirect`. `rec` is outside this fragment. A reason
-- payload is outside `ArmsOk`. `lib/muro/meet.ex` steps the success
-- continuation of a receive. That module is a mirror of this meeting,
-- tested, not proved equal to `MeetsF`.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.FailDirect where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; _+_; _≤_; _<_; z≤n; s≤s)
  renaming (zero to nzero; suc to nsuc)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-pred; m≤m+n; m≤n+m)
open import Data.Nat.Show using (show)
open import Data.String.Base using (String)
open import Data.String.Properties using (_≟_; _==_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using (Dec; does)
  renaming (yes to yes′; no to no′)

open import Muro.Session using
  ( Idx; none; Ty; nat; bit; unit; pair; rec; vec; dat
  ; Ctor; ctor; ctorsOf; Fld
  ; Pat; pPair; pRec; patBinders
  ; Val; zero; suc; b0; b1; tt; tup; con
  ; ValExpr; lit; var; call
  ; Proc; done; stop; put; get; pick0; pick1; cover; iget; mget
  ; applyTy; ty≟; sent; sent?
  ; Spine; snil; scons; Raw; FEnv; rawSpine; lenEnv; rawOf
  ; shadowF; shadows; openPair; openRec; ground
  ; true≢false; false≢true; just-inj
  )
open import Muro.AsyncFail
open import Muro.Meet hiding
  ( AtField; at-here; at-there
  ; OpensRec; op-nil; op-cell
  ; open-sound; open-complete
  )
open import Muro.AsyncStep using
  ( AtField; at-here; at-there
  ; OpensRec; op-nil; op-cell
  ; open-sound; open-complete
  )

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

------------------------------------------------------------------------
-- Direct size and arm selection on `FProc`, with no `erase`.
------------------------------------------------------------------------

farmSize : FPArm → ℕ
fsize : FProc → ℕ
fsizeArms : List FPArm → ℕ

farmSize (fbare P) = fsize P
farmSize (fnamed _ _ P) = fsize P
farmSize (fprod _ P) = fsize P
farmSize (ffork _ _ _ qs) = fsizeArms qs

fsize fdone = nzero
fsize fstop = nzero
fsize (fput _ _ P) = nsuc (fsize P)
fsize (fget _ _ P _) = nsuc (fsize P)
fsize (fpick0 P) = nsuc (fsize P)
fsize (fpick1 P) = nsuc (fsize P)
fsize (fcover P Q _) = nsuc (fsize P + fsize Q)
fsize (figet _ P Q _) = nsuc (fsize P + fsize Q)
fsize (fmget _ _ ps _) = nsuc (fsizeArms ps)

fsizeArms [] = nzero
fsizeArms (a ∷ ps) = farmSize a + fsizeArms ps

fltSucL : (n : ℕ) (Q : FProc) → n + fsize Q < nsuc n + fsize Q
fltSucL _ _ = s≤s ≤-refl

fshrinkPut : ∀ m n → m + n < m + nsuc n
fshrinkPut nzero _ = s≤s ≤-refl
fshrinkPut (nsuc m) n = s≤s (fshrinkPut m n)

fltSucR : (P : FProc) (n : ℕ) → fsize P + n < fsize P + nsuc n
fltSucR P n = fshrinkPut (fsize P) n

fleAddR : ∀ a b c → a ≤ b → a + c ≤ b + c
fleAddR nzero b c z≤n = m≤n+m c b
fleAddR (nsuc a) (nsuc b) c (s≤s le) = s≤s (fleAddR a b c le)
fleAddR (nsuc _) nzero _ ()

fltCoverL : (P Q R : FProc) → fsize P + fsize R < nsuc (fsize P + fsize Q) + fsize R
fltCoverL P Q R =
  s≤s (fleAddR (fsize P) (fsize P + fsize Q) (fsize R) (m≤m+n (fsize P) (fsize Q)))

fltCoverR : (P Q R : FProc) → fsize Q + fsize R < nsuc (fsize P + fsize Q) + fsize R
fltCoverR P Q R =
  s≤s (fleAddR (fsize Q) (fsize P + fsize Q) (fsize R) (m≤n+m (fsize Q) (fsize P)))

fltArmL : (R : FProc) (ps : List FPArm) (Q : FProc) → fsize R ≤ fsizeArms ps →
          fsize R + fsize Q < nsuc (fsizeArms ps) + fsize Q
fltArmL R ps Q le = s≤s (fleAddR (fsize R) (fsizeArms ps) (fsize Q) le)

fshrinkArm : ∀ m r arms → r ≤ arms → m + r < m + nsuc arms
fshrinkArm nzero _ _ le = s≤s le
fshrinkArm (nsuc m) r arms le = s≤s (fshrinkArm m r arms le)

fltArmR : (P R : FProc) (ps : List FPArm) → fsize R ≤ fsizeArms ps →
          fsize P + fsize R < fsize P + nsuc (fsizeArms ps)
fltArmR P R ps le = fshrinkArm (fsize P) (fsize R) (fsizeArms ps) le

fb1≤ : (a b : FPArm) → farmSize b ≤ fsizeArms (a ∷ b ∷ [])
fb1≤ a b =
  ≤-trans (m≤m+n (farmSize b) nzero) (m≤n+m (farmSize b + nzero) (farmSize a))

fsuc≤0 : ∀ {m} → nsuc m ≤ nzero → ⊥
fsuc≤0 ()

fnotBoth : ∀ {a b} → a < b → b ≤ nzero → ⊥
fnotBoth a<b b≤z = fsuc≤0 (≤-trans a<b b≤z)

fboundNext : ∀ {a b n} → a < b → b ≤ nsuc n → a ≤ n
fboundNext a<b b≤ = ≤-pred (≤-trans a<b b≤)

n≤1+n : ∀ n → n ≤ nsuc n
n≤1+n nzero = z≤n
n≤1+n (nsuc n) = s≤s (n≤1+n n)

-- Rendezvous drops both process heads in one step.
fltBoth : ∀ a b → a + b < nsuc a + nsuc b
fltBoth a b = ≤-trans (fshrinkPut a b) (n≤1+n (a + nsuc b))

fltPickCovL : (P Q R : FProc) → fsize P + fsize Q < nsuc (fsize P) + nsuc (fsize Q + fsize R)
fltPickCovL P Q R =
  ≤-trans (fshrinkArm (fsize P) (fsize Q) (fsize Q + fsize R) (m≤m+n (fsize Q) (fsize R)))
          (n≤1+n (fsize P + nsuc (fsize Q + fsize R)))

fltPickCovR : (P Q R : FProc) → fsize P + fsize R < nsuc (fsize P) + nsuc (fsize Q + fsize R)
fltPickCovR P Q R =
  ≤-trans (fshrinkArm (fsize P) (fsize R) (fsize Q + fsize R) (m≤n+m (fsize R) (fsize Q)))
          (n≤1+n (fsize P + nsuc (fsize Q + fsize R)))

fltCovPickL′ : (P Q : FProc) (r : ℕ) → fsize P + r < nsuc (fsize P + fsize Q) + nsuc r
fltCovPickL′ P Q r =
  ≤-trans (fshrinkPut (fsize P) r)
    (≤-trans (fleAddR (fsize P) (fsize P + fsize Q) (nsuc r) (m≤m+n (fsize P) (fsize Q)))
             (n≤1+n ((fsize P + fsize Q) + nsuc r)))

fltCovPickR′ : (P Q : FProc) (r : ℕ) → fsize Q + r < nsuc (fsize P + fsize Q) + nsuc r
fltCovPickR′ P Q r =
  ≤-trans (fshrinkPut (fsize Q) r)
    (≤-trans (fleAddR (fsize Q) (fsize P + fsize Q) (nsuc r) (m≤n+m (fsize Q) (fsize P)))
             (n≤1+n ((fsize P + fsize Q) + nsuc r)))

fltPutMget : (P R : FProc) (ps : List FPArm) → fsize R ≤ fsizeArms ps →
             fsize P + fsize R < nsuc (fsize P) + nsuc (fsizeArms ps)
fltPutMget P R ps le = ≤-trans (fltArmR P R ps le) (n≤1+n (fsize P + nsuc (fsizeArms ps)))

fltMgetPut : (R Q : FProc) (ps : List FPArm) → fsize R ≤ fsizeArms ps →
             fsize R + fsize Q < nsuc (fsizeArms ps) + nsuc (fsize Q)
fltMgetPut R Q ps le =
  ≤-trans (fshrinkPut (fsize R) (fsize Q))
    (≤-trans (fleAddR (fsize R) (fsizeArms ps) (nsuc (fsize Q)) le)
             (n≤1+n (fsizeArms ps + nsuc (fsize Q))))

mutual
  fsize-fsubst : (e : FEnv) (P : FProc) → fsize (fsubstProc e P) ≡ fsize P
  fsize-arms-fsubst : (e : FEnv) (ps : List FPArm) →
                      fsizeArms (fsubstAs e ps) ≡ fsizeArms ps

  fsize-fsubst [] _ = refl
  fsize-fsubst (_ ∷ _) fdone = refl
  fsize-fsubst (_ ∷ _) fstop = refl
  fsize-fsubst e@(_ ∷ _) (fput _ _ P) rewrite fsize-fsubst e P = refl
  fsize-fsubst e@(_ ∷ _) (fget _ x P _) rewrite fsize-fsubst (shadowF x e) P = refl
  fsize-fsubst e@(_ ∷ _) (fpick0 P) rewrite fsize-fsubst e P = refl
  fsize-fsubst e@(_ ∷ _) (fpick1 P) rewrite fsize-fsubst e P = refl
  fsize-fsubst e@(_ ∷ _) (fcover P Q _)
    rewrite fsize-fsubst e P | fsize-fsubst e Q = refl
  fsize-fsubst e@(_ ∷ _) (figet x P Q _)
    rewrite fsize-fsubst (shadowF x e) P | fsize-fsubst (shadowF x e) Q = refl
  fsize-fsubst e@(_ ∷ _) (fmget _ x ps _)
    rewrite fsize-arms-fsubst (shadowF x e) ps = refl

  fsize-arms-fsubst _ [] = refl
  fsize-arms-fsubst e (fbare P ∷ ps)
    rewrite fsize-fsubst e P | fsize-arms-fsubst e ps = refl
  fsize-arms-fsubst e (fnamed _ xs P ∷ ps)
    rewrite fsize-fsubst (shadows xs e) P | fsize-arms-fsubst e ps = refl
  fsize-arms-fsubst e (fprod pat P ∷ ps)
    rewrite fsize-fsubst (shadows (patBinders pat) e) P | fsize-arms-fsubst e ps = refl
  fsize-arms-fsubst e (ffork _ xs _ qs ∷ ps)
    rewrite fsize-arms-fsubst (shadows xs e) qs | fsize-arms-fsubst e ps = refl

fleSubst : (e : FEnv) (P : FProc) (ps : List FPArm) →
           fsize (fsubstProc e P) ≤ fsize P + fsizeArms ps
fleSubst e P ps rewrite fsize-fsubst e P = m≤m+n (fsize P) (fsizeArms ps)

fsubstLe : (e : FEnv) (P : FProc) → fsize (fsubstProc e P) ≤ fsize P
fsubstLe e P rewrite fsize-fsubst e P = ≤-refl

fboundFork : (e : FEnv) (R : FProc) (qs ps : List FPArm) →
             fsize R ≤ fsizeArms qs →
             fsize (fsubstProc e R) ≤ fsizeArms qs + fsizeArms ps
fboundFork e R qs ps le =
  ≤-trans (fsubstLe e R) (≤-trans le (m≤m+n (fsizeArms qs) (fsizeArms ps)))

fpickArm : Maybe FEnv → (P : FProc) → (ps : List FPArm) →
           Maybe (Σ FProc (λ R → fsize R ≤ fsize P + fsizeArms ps))
fpickArm nothing _ _ = nothing
fpickArm (just e) P ps = just (fsubstProc e P , fleSubst e P ps)

fopenHit : (k c : String) (xs : List String) (P : FProc) (sp : Spine) (ps : List FPArm) →
           Maybe (Σ FProc (λ R → fsize R ≤ fsize P + fsizeArms ps))
fopenHit k c xs P sp ps with k == c | rawSpine sp
... | false | _ = nothing
... | true | nothing = nothing
... | true | just rs with lenEnv xs rs
... | nothing = nothing
... | just e = just (fsubstProc e P , fleSubst e P ps)

fpickNat : Val nat → (ps : List FPArm) → ℕ →
           Maybe (Σ FProc (λ R → fsize R ≤ fsizeArms ps))
fpickNat zero [] _ = nothing
fpickNat zero (fbare P ∷ ps) _ = just (P , m≤m+n (fsize P) (fsizeArms ps))
fpickNat zero (fnamed c [] P ∷ ps) i with c == show i
... | true = just (P , m≤m+n (fsize P) (fsizeArms ps))
... | false = nothing
fpickNat zero (fnamed _ (_ ∷ _) _ ∷ _) _ = nothing
fpickNat zero (fprod _ _ ∷ _) _ = nothing
fpickNat zero (ffork _ _ _ _ ∷ _) _ = nothing
fpickNat (suc _) [] _ = nothing
fpickNat (suc v) (q ∷ ps) i with fpickNat v ps (nsuc i)
... | nothing = nothing
... | just (R , le) = just (R , ≤-trans le (m≤n+m (fsizeArms ps) (farmSize q)))

mutual
  ffindIn : String → Spine → List Ctor → (ps : List FPArm) →
            Maybe (Σ FProc (λ R → fsize R ≤ fsizeArms ps))
  ffindIn _ _ [] _ = nothing
  ffindIn _ _ (_ ∷ _) [] = nothing
  ffindIn name sp (ctor n _ ∷ cs) (fbare P ∷ ps) with name == n
  ... | true = just (P , m≤m+n (fsize P) (fsizeArms ps))
  ... | false = liftM (ffindIn name sp cs ps)
    where
    liftM : Maybe (Σ FProc (λ R → fsize R ≤ fsizeArms ps)) →
            Maybe (Σ FProc (λ R → fsize R ≤ fsize P + fsizeArms ps))
    liftM nothing = nothing
    liftM (just (R , le)) = just (R , ≤-trans le (m≤n+m (fsizeArms ps) (fsize P)))
  ffindIn name sp (ctor n _ ∷ cs) (fnamed k xs P ∷ ps) with name == n
  ... | true = fopenHit k name xs P sp ps
  ... | false = liftM (ffindIn name sp cs ps)
    where
    liftM : Maybe (Σ FProc (λ R → fsize R ≤ fsizeArms ps)) →
            Maybe (Σ FProc (λ R → fsize R ≤ fsize P + fsizeArms ps))
    liftM nothing = nothing
    liftM (just (R , le)) = just (R , ≤-trans le (m≤n+m (fsizeArms ps) (fsize P)))
  ffindIn name sp (ctor n _ ∷ cs) (fprod _ P ∷ ps) with name == n
  ... | true = nothing
  ... | false = liftM (ffindIn name sp cs ps)
    where
    liftM : Maybe (Σ FProc (λ R → fsize R ≤ fsizeArms ps)) →
            Maybe (Σ FProc (λ R → fsize R ≤ fsize P + fsizeArms ps))
    liftM nothing = nothing
    liftM (just (R , le)) = just (R , ≤-trans le (m≤n+m (fsizeArms ps) (fsize P)))
  ffindIn name sp (ctor n _ ∷ cs) (ffork k xs y qs ∷ ps) with name == n
  ... | true = fopenForkHit k name xs y qs sp ps
  ... | false = liftM (ffindIn name sp cs ps)
    where
    liftM : Maybe (Σ FProc (λ R → fsize R ≤ fsizeArms ps)) →
            Maybe (Σ FProc (λ R → fsize R ≤ fsizeArms qs + fsizeArms ps))
    liftM nothing = nothing
    liftM (just (R , le)) = just (R , ≤-trans le (m≤n+m (fsizeArms ps) (fsizeArms qs)))

  fopenForkHit : (k c : String) (xs : List String) (y : String) (qs : List FPArm)
                 (sp : Spine) (ps : List FPArm) →
                 Maybe (Σ FProc (λ R → fsize R ≤ fsizeArms qs + fsizeArms ps))
  fopenForkHit k c xs y qs sp ps with k == c | rawSpine sp
  ... | false | _ = nothing
  ... | true | nothing = nothing
  ... | true | just rs with lenEnv xs rs
  ... | nothing = nothing
  ... | just e = fseekHit xs y e qs sp ps

  fseekHit : (xs : List String) (y : String) (e : FEnv) (qs : List FPArm)
             (sp : Spine) (ps : List FPArm) →
             Maybe (Σ FProc (λ R → fsize R ≤ fsizeArms qs + fsizeArms ps))
  fseekHit [] _ _ _ _ _ = nothing
  fseekHit (_ ∷ _) _ _ _ snil _ = nothing
  fseekHit (x ∷ xs) y e qs (scons A v sp) ps with x ≟ y
  ... | no′ _ = fseekHit xs y e qs sp ps
  ... | yes′ _ with farmPick A v qs
  ... | nothing = nothing
  ... | just (R , le) = just (fsubstProc e R , fboundFork e R qs ps le)

  farmPick : (A : Ty) → Val A → (ps : List FPArm) →
             Maybe (Σ FProc (λ R → fsize R ≤ fsizeArms ps))
  farmPick bit b0 [] = nothing
  farmPick bit b0 (_ ∷ []) = nothing
  farmPick bit b0 (_ ∷ _ ∷ _ ∷ _) = nothing
  farmPick bit b0 (fbare P ∷ q ∷ []) = just (P , m≤m+n (fsize P) (fsizeArms (q ∷ [])))
  farmPick bit b0 (fnamed _ [] P ∷ q ∷ []) = just (P , m≤m+n (fsize P) (fsizeArms (q ∷ [])))
  farmPick bit b0 (fnamed _ (_ ∷ _) _ ∷ _ ∷ []) = nothing
  farmPick bit b0 (fprod _ _ ∷ _ ∷ []) = nothing
  farmPick bit b0 (ffork _ _ _ _ ∷ _ ∷ []) = nothing
  farmPick bit b1 [] = nothing
  farmPick bit b1 (_ ∷ []) = nothing
  farmPick bit b1 (_ ∷ _ ∷ _ ∷ _) = nothing
  farmPick bit b1 (a ∷ fbare Q ∷ []) = just (Q , fb1≤ a (fbare Q))
  farmPick bit b1 (a ∷ fnamed c [] Q ∷ []) = just (Q , fb1≤ a (fnamed c [] Q))
  farmPick bit b1 (_ ∷ fnamed _ (_ ∷ _) _ ∷ []) = nothing
  farmPick bit b1 (_ ∷ fprod _ _ ∷ []) = nothing
  farmPick bit b1 (_ ∷ ffork _ _ _ _ ∷ []) = nothing
  farmPick (dat d _) (con c sp) ps = ffindIn c sp (ctorsOf d) ps
  farmPick nat v ps = fpickNat v ps nzero
  farmPick unit _ _ = nothing
  farmPick (vec _ _) _ _ = nothing
  farmPick (pair _ _) (tup _ _) (_ ∷ _ ∷ _) = nothing
  farmPick (pair _ _) (tup _ _) [] = nothing
  farmPick (pair _ _) (tup a b) (fprod (pPair x y) P ∷ []) =
    fpickArm (openPair x y a b) P []
  farmPick (pair _ _) (tup _ _) (fprod (pRec _) _ ∷ []) = nothing
  farmPick (pair _ _) (tup _ _) (fbare _ ∷ []) = nothing
  farmPick (pair _ _) (tup _ _) (fnamed _ _ _ ∷ []) = nothing
  farmPick (pair _ _) (tup _ _) (ffork _ _ _ _ ∷ []) = nothing
  farmPick (rec _) (Val.rec _) (_ ∷ _ ∷ _) = nothing
  farmPick (rec _) (Val.rec _) [] = nothing
  farmPick (rec _) (Val.rec row) (fprod (pRec bs) P ∷ []) =
    fpickArm (openRec bs row) P []
  farmPick (rec _) (Val.rec _) (fprod (pPair _ _) _ ∷ []) = nothing
  farmPick (rec _) (Val.rec _) (fbare _ ∷ []) = nothing
  farmPick (rec _) (Val.rec _) (fnamed _ _ _ ∷ []) = nothing
  farmPick (rec _) (Val.rec _) (ffork _ _ _ _ ∷ []) = nothing

farmExprPickV : ∀ {A} → ValExpr A → (ps : List FPArm) →
                Maybe (Σ FProc (λ R → fsize R ≤ fsizeArms ps))
farmExprPickV v ps with ground v
... | nothing = nothing
... | just u = farmPick _ u ps

fprocEq : ∀ {B : FProc → Set} {R : FProc} {le : B R} {R0 : FProc} {b : B R0} →
          just (R0 , b) ≡ just (R , le) → R0 ≡ R
fprocEq refl = refl

fnothing≢just : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
fnothing≢just ()

fnat-sound : (v : Val nat) (ps : List FPArm) (i : ℕ) →
             ∀ {R bd} →
             fpickNat v ps i ≡ just (R , bd) → FNatPicks v ps i R
fnat-sound zero [] _ ()
fnat-sound zero (fbare P ∷ ps) i eq =
  subst (FNatPicks zero (fbare P ∷ ps) i) (fprocEq eq) fnat-bare
fnat-sound zero (fnamed c [] P ∷ ps) i eq with c == show i in nb
... | true =
  subst (FNatPicks zero (fnamed c [] P ∷ ps) i) (fprocEq eq) (fnat-named nb)
... | false = ⊥-elim (fnothing≢just eq)
fnat-sound zero (fnamed _ (_ ∷ _) _ ∷ _) _ ()
fnat-sound zero (fprod _ _ ∷ _) _ ()
fnat-sound zero (ffork _ _ _ _ ∷ _) _ ()
fnat-sound (suc _) [] _ ()
fnat-sound (suc v) (_ ∷ ps) i eq with fpickNat v ps (nsuc i) in pq
... | nothing = ⊥-elim (fnothing≢just eq)
... | just (_ , _) =
  subst (FNatPicks (suc v) (_ ∷ ps) i) (fprocEq eq)
        (fnat-suc (fnat-sound v ps (nsuc i) pq))

fnat-complete : ∀ {v ps i R} → FNatPicks v ps i R →
                Σ (fsize R ≤ fsizeArms ps) (λ bd → fpickNat v ps i ≡ just (R , bd))
fnat-complete (fnat-bare {P} {ps}) = m≤m+n (fsize P) (fsizeArms ps) , refl
fnat-complete (fnat-named {P = P} {ps = tail} nb) rewrite nb =
  m≤m+n (fsize P) (fsizeArms tail) , refl
fnat-complete (fnat-suc {q = q} {ps = tail} pk) with fnat-complete pk
... | bd , eq rewrite eq =
  ≤-trans bd (m≤n+m (fsizeArms tail) (farmSize q)) , refl

FSeekPack : (y : String) (xs : List String) (sp : Spine) (e : FEnv)
            (qs ps : List FPArm) (R : FProc) → Set
FSeekPack y xs sp e qs ps R =
  Σ Ty (λ A → Σ (Val A) (λ v → Σ FProc (λ R0 →
    AtField y xs sp A v × FPicks A v qs R0 × (fsubstProc e R0 ≡ R))))

mutual
  fpicks-complete : ∀ {A v ps R} → FPicks A v ps R →
                    Σ (fsize R ≤ fsizeArms ps)
                      (λ bd → farmPick A v ps ≡ just (R , bd))
  fctor-complete : ∀ {cs c sp arms R} → FCtorPicks cs c sp arms R →
                   Σ (fsize R ≤ fsizeArms arms)
                     (λ bd → ffindIn c sp cs arms ≡ just (R , bd))
  fseek-complete : ∀ {y xs sp A v R} (e : FEnv) (qs ps : List FPArm) →
                   AtField y xs sp A v → FPicks A v qs R →
                   Σ (fsize (fsubstProc e R) ≤ fsizeArms qs + fsizeArms ps)
                     (λ bd → fseekHit xs y e qs sp ps ≡ just (fsubstProc e R , bd))

  fpicks-complete (fpicks-b0-bare {P} {q}) =
    m≤m+n (fsize P) (fsizeArms (q ∷ [])) , refl
  fpicks-complete (fpicks-b0-named {P = P} {q = q}) =
    m≤m+n (fsize P) (fsizeArms (q ∷ [])) , refl
  fpicks-complete (fpicks-b1-bare {a} {P}) = fb1≤ a (fbare P) , refl
  fpicks-complete (fpicks-b1-named {a} {k} {P}) = fb1≤ a (fnamed k [] P) , refl
  fpicks-complete (fpicks-nat pk) = fnat-complete pk
  fpicks-complete (fpicks-dat h) = fctor-complete h
  fpicks-complete (fpicks-pair {e = e} {P = P} ra≡ rb≡ len)
    rewrite ra≡ | rb≡ | just-inj len = fleSubst e P [] , refl
  fpicks-complete (fpicks-rec {e = e} {P = P} op)
    rewrite open-complete op = fleSubst e P [] , refl

  fctor-complete (fcp-here {ps = ps} nb (fhit-bare {P = P})) rewrite nb =
    m≤m+n (fsize P) (fsizeArms ps) , refl
  fctor-complete (fcp-here {ps = ps} nb (fhit-named {p = P} {e = e} kc rsp len))
    rewrite nb | kc | rsp | len = fleSubst e P ps , refl
  fctor-complete
    (fcp-here {ps = ps} nb
      (fhit-fork {xs = xs} {y = y} {qs = qs} {sp = sp} {e = e} kc rsp len at pk))
    rewrite nb | kc | rsp | len
    with fseek-complete e qs ps at pk
  ... | bd , seq rewrite seq = bd , refl
  fctor-complete (fcp-there {a = fbare P} {ps = ps} nb inner) with fctor-complete inner
  ... | bd , eq rewrite nb | eq = ≤-trans bd (m≤n+m (fsizeArms ps) (fsize P)) , refl
  fctor-complete (fcp-there {a = fnamed _ _ P} {ps = ps} nb inner) with fctor-complete inner
  ... | bd , eq rewrite nb | eq = ≤-trans bd (m≤n+m (fsizeArms ps) (fsize P)) , refl
  fctor-complete (fcp-there {a = fprod _ P} {ps = ps} nb inner) with fctor-complete inner
  ... | bd , eq rewrite nb | eq = ≤-trans bd (m≤n+m (fsizeArms ps) (fsize P)) , refl
  fctor-complete (fcp-there {a = ffork _ _ _ qs} {ps = ps} nb inner) with fctor-complete inner
  ... | bd , eq rewrite nb | eq =
    ≤-trans bd (m≤n+m (fsizeArms ps) (fsizeArms qs)) , refl

  fseek-complete {y = y} {R = R} e qs ps (at-here {x = x} x≡y) pk with x ≟ y
  ... | no′ np = ⊥-elim (np x≡y)
  ... | yes′ _ with fpicks-complete pk
  ... | bd , aeq rewrite aeq = fboundFork e R qs ps bd , refl
  fseek-complete {y = y} e qs ps (at-there {x = x} neq ih) pk with x ≟ y
  ... | yes′ x≡y = ⊥-elim (neq x≡y)
  ... | no′ _ with fseek-complete e qs ps ih pk
  ... | bd , eq rewrite eq = bd , refl

mutual
  fpicks-sound : ∀ {A : Ty} (v : Val A) (ps : List FPArm) {R bd} →
                 farmPick A v ps ≡ just (R , bd) → FPicks A v ps R
  ffind-sound : (name : String) (sp : Spine) (cs : List Ctor) (ps : List FPArm) →
                ∀ {R bd} →
                ffindIn name sp cs ps ≡ just (R , bd) → FCtorPicks cs name sp ps R
  fseek-pack : (xs : List String) (y : String) (e : FEnv) (qs : List FPArm)
               (sp : Spine) (ps : List FPArm) →
               ∀ {R bd} →
               fseekHit xs y e qs sp ps ≡ just (R , bd) → FSeekPack y xs sp e qs ps R
  fnamedYes : (name : String) (sp : Spine) (n : String) (fs : List Fld)
              (cs : List Ctor) (k : String) (xs : List String) (P : FProc)
              (ps : List FPArm) →
              ∀ {R bd} →
              (name == n) ≡ true →
              fopenHit k name xs P sp ps ≡ just (R , bd) →
              FCtorPicks (ctor n fs ∷ cs) name sp (fnamed k xs P ∷ ps) R
  fforkYes : (name : String) (sp : Spine) (n : String) (fs : List Fld)
             (cs : List Ctor) (k : String) (xs : List String) (y : String)
             (qs ps : List FPArm) →
             ∀ {R bd} →
             (name == n) ≡ true →
             fopenForkHit k name xs y qs sp ps ≡ just (R , bd) →
             FCtorPicks (ctor n fs ∷ cs) name sp (ffork k xs y qs ∷ ps) R

  fpicks-sound {bit} b0 [] ()
  fpicks-sound {bit} b0 (_ ∷ []) ()
  fpicks-sound {bit} b0 (_ ∷ _ ∷ _ ∷ _) ()
  fpicks-sound {bit} b0 (fbare P ∷ q ∷ []) eq =
    subst (FPicks bit b0 (fbare P ∷ q ∷ [])) (fprocEq eq) fpicks-b0-bare
  fpicks-sound {bit} b0 (fnamed k [] P ∷ q ∷ []) eq =
    subst (FPicks bit b0 (fnamed k [] P ∷ q ∷ [])) (fprocEq eq) fpicks-b0-named
  fpicks-sound {bit} b0 (fnamed _ (_ ∷ _) _ ∷ _ ∷ []) ()
  fpicks-sound {bit} b0 (fprod _ _ ∷ _ ∷ []) ()
  fpicks-sound {bit} b0 (ffork _ _ _ _ ∷ _ ∷ []) ()
  fpicks-sound {bit} b1 [] ()
  fpicks-sound {bit} b1 (_ ∷ []) ()
  fpicks-sound {bit} b1 (_ ∷ _ ∷ _ ∷ _) ()
  fpicks-sound {bit} b1 (a ∷ fbare P ∷ []) eq =
    subst (FPicks bit b1 (a ∷ fbare P ∷ [])) (fprocEq eq) fpicks-b1-bare
  fpicks-sound {bit} b1 (a ∷ fnamed k [] P ∷ []) eq =
    subst (FPicks bit b1 (a ∷ fnamed k [] P ∷ [])) (fprocEq eq) fpicks-b1-named
  fpicks-sound {bit} b1 (_ ∷ fnamed _ (_ ∷ _) _ ∷ []) ()
  fpicks-sound {bit} b1 (_ ∷ fprod _ _ ∷ []) ()
  fpicks-sound {bit} b1 (_ ∷ ffork _ _ _ _ ∷ []) ()
  fpicks-sound {nat} v ps eq = fpicks-nat (fnat-sound v ps nzero eq)
  fpicks-sound {dat d _} (con c sp) ps eq =
    fpicks-dat (ffind-sound c sp (ctorsOf d) ps eq)
  fpicks-sound {unit} _ _ ()
  fpicks-sound {vec _ _} _ _ ()
  fpicks-sound (tup _ _) (_ ∷ _ ∷ _) ()
  fpicks-sound (tup _ _) [] ()
  fpicks-sound {pair A B} (tup a b) (fprod (pPair x y) P ∷ []) eq
    with rawOf a in ra | rawOf b in rb
  ... | nothing | _ = ⊥-elim (fnothing≢just eq)
  ... | just _ | nothing = ⊥-elim (fnothing≢just eq)
  ... | just _ | just _ =
    subst (λ z → FPicks (pair A B) (tup a b) (fprod (pPair x y) P ∷ []) z)
          (fprocEq eq)
          (fpicks-pair ra rb refl)
  fpicks-sound (tup _ _) (fprod (pRec _) _ ∷ []) ()
  fpicks-sound (tup _ _) (fbare _ ∷ []) ()
  fpicks-sound (tup _ _) (fnamed _ _ _ ∷ []) ()
  fpicks-sound (tup _ _) (ffork _ _ _ _ ∷ []) ()
  fpicks-sound (Val.rec _) (_ ∷ _ ∷ _) ()
  fpicks-sound (Val.rec _) [] ()
  fpicks-sound (Val.rec row) (fprod (pRec bs) P ∷ []) eq with openRec bs row in oq
  ... | nothing = ⊥-elim (fnothing≢just eq)
  ... | just _ =
    subst (FPicks _ (Val.rec row) (fprod (pRec bs) P ∷ [])) (fprocEq eq)
          (fpicks-rec (open-sound bs row oq))
  fpicks-sound (Val.rec _) (fprod (pPair _ _) _ ∷ []) ()
  fpicks-sound (Val.rec _) (fbare _ ∷ []) ()
  fpicks-sound (Val.rec _) (fnamed _ _ _ ∷ []) ()
  fpicks-sound (Val.rec _) (ffork _ _ _ _ ∷ []) ()

  ffind-sound _ _ [] _ ()
  ffind-sound _ _ (_ ∷ _) [] ()
  ffind-sound name sp (ctor n fs ∷ cs) (fbare P ∷ ps) eq with name == n in nb
  ... | true =
    subst (λ z → FCtorPicks (ctor n fs ∷ cs) name sp (fbare P ∷ ps) z) (fprocEq eq)
          (fcp-here nb fhit-bare)
  ... | false with ffindIn name sp cs ps in fq
  ... | nothing = ⊥-elim (fnothing≢just eq)
  ... | just (_ , _) =
    subst (λ z → FCtorPicks (ctor n fs ∷ cs) name sp (fbare P ∷ ps) z) (fprocEq eq)
          (fcp-there nb (ffind-sound name sp cs ps fq))
  ffind-sound name sp (ctor n fs ∷ cs) (fnamed k xs P ∷ ps) eq with name == n in nb
  ... | true = fnamedYes name sp n fs cs k xs P ps nb eq
  ... | false with ffindIn name sp cs ps in fq
  ... | nothing = ⊥-elim (fnothing≢just eq)
  ... | just (_ , _) =
    subst (λ z → FCtorPicks (ctor n fs ∷ cs) name sp (fnamed k xs P ∷ ps) z)
          (fprocEq eq)
          (fcp-there nb (ffind-sound name sp cs ps fq))
  ffind-sound name sp (ctor n fs ∷ cs) (fprod pat Q ∷ ps) eq with name == n in nb
  ... | true = ⊥-elim (fnothing≢just eq)
  ... | false with ffindIn name sp cs ps in fq
  ... | nothing = ⊥-elim (fnothing≢just eq)
  ... | just (_ , _) =
    subst (λ z → FCtorPicks (ctor n fs ∷ cs) name sp (fprod pat Q ∷ ps) z)
          (fprocEq eq)
          (fcp-there nb (ffind-sound name sp cs ps fq))
  ffind-sound name sp (ctor n fs ∷ cs) (ffork k xs y qs ∷ ps) eq with name == n in nb
  ... | true = fforkYes name sp n fs cs k xs y qs ps nb eq
  ... | false with ffindIn name sp cs ps in fq
  ... | nothing = ⊥-elim (fnothing≢just eq)
  ... | just (_ , _) =
    subst (λ z → FCtorPicks (ctor n fs ∷ cs) name sp (ffork k xs y qs ∷ ps) z)
          (fprocEq eq)
          (fcp-there nb (ffind-sound name sp cs ps fq))

  fnamedYes name sp n fs cs k xs P ps nb eq
    with k == name in kc | rawSpine sp in rsp
  ... | false | _ = ⊥-elim (fnothing≢just eq)
  ... | true | nothing = ⊥-elim (fnothing≢just eq)
  ... | true | just rs with lenEnv xs rs in lq
  ... | nothing = ⊥-elim (fnothing≢just eq)
  ... | just _ =
    subst (λ z → FCtorPicks (ctor n fs ∷ cs) name sp (fnamed k xs P ∷ ps) z)
          (fprocEq eq)
          (fcp-here nb (fhit-named kc rsp lq))

  fforkYes name sp n fs cs k xs y qs ps nb eq
    with k == name in kc | rawSpine sp in rsp
  ... | false | _ = ⊥-elim (fnothing≢just eq)
  ... | true | nothing = ⊥-elim (fnothing≢just eq)
  ... | true | just rs with lenEnv xs rs in lq
  ... | nothing = ⊥-elim (fnothing≢just eq)
  ... | just e with fseekHit xs y e qs sp ps in sq
  ... | nothing = ⊥-elim (fnothing≢just eq)
  ... | just (_ , _) with fseek-pack xs y e qs sp ps sq
  ... | _ , _ , R0 , at , pk , pr =
    subst (λ z → FCtorPicks (ctor n fs ∷ cs) name sp (ffork k xs y qs ∷ ps) z)
          (fprocEq eq)
          (fcp-here nb
            (subst (λ z → FHit (ffork k xs y qs) name sp z) pr
                   (fhit-fork kc rsp lq at pk)))

  fseek-pack [] _ _ _ _ _ eq = ⊥-elim (fnothing≢just eq)
  fseek-pack (_ ∷ _) _ _ _ snil _ ()
  fseek-pack (x ∷ xs) y e qs (scons B v sp) ps {R = R} eq with x ≟ y
  ... | no′ neq = packTail (fseek-pack xs y e qs sp ps eq)
    where
    packTail : FSeekPack y xs sp e qs ps R →
               FSeekPack y (x ∷ xs) (scons B v sp) e qs ps R
    packTail (A , w , R0 , at , pk , pr) =
      A , w , R0 , at-there neq at , pk , pr
  ... | yes′ x≡y with farmPick B v qs in aq
  ... | nothing = ⊥-elim (fnothing≢just eq)
  ... | just (R0 , _) =
    B , v , R0 , at-here x≡y , fpicks-sound v qs aq , fprocEq eq

fselV-sound : ∀ {A} {v : ValExpr A} {ps R bd} →
              farmExprPickV v ps ≡ just (R , bd) → FSelectsV v ps R
fselV-sound {v = v} {ps = ps} eq with ground v in gq
... | nothing = ⊥-elim (fnothing≢just eq)
... | just u = fselectsV (known-sound gq) (fpicks-sound u ps eq)

fselV-complete : ∀ {A} {v : ValExpr A} {ps R} → FSelectsV v ps R →
                 Σ (fsize R ≤ fsizeArms ps)
                   (λ bd → farmExprPickV v ps ≡ just (R , bd))
fselV-complete (fselectsV kn pk) with fpicks-complete pk
... | bd , pe rewrite known-complete kn = bd , pe

------------------------------------------------------------------------
-- Direct rendezvous decision over `FProc`, with no `erase`.
------------------------------------------------------------------------

dec-put-get : ∀ {σ τ A B v x P Q arm} →
              Dec (applyTy σ A ≡ applyTy τ B) →
              Dec (sent v ≡ true) →
              Dec (MeetsF σ (ext x v τ) P Q) →
              Dec (MeetsF σ τ (fput A v P) (fget B x Q arm))
dec-put-get (yes′ eq) (yes′ fv) (yes′ m) = yes′ (f-put-get eq fv m)
dec-put-get (yes′ _) (yes′ _) (no′ ¬m) = no′ (λ { (f-put-get _ _ m) → ¬m m })
dec-put-get (yes′ _) (no′ ¬fv) _ = no′ (λ { (f-put-get _ fv _) → ¬fv fv })
dec-put-get (no′ ¬eq) _ _ = no′ (λ { (f-put-get eq _ _) → ¬eq eq })

dec-get-put : ∀ {σ τ A B v x P Q arm} →
              Dec (applyTy σ A ≡ applyTy τ B) →
              Dec (sent v ≡ true) →
              Dec (MeetsF (ext x v σ) τ P Q) →
              Dec (MeetsF σ τ (fget A x P arm) (fput B v Q))
dec-get-put (yes′ eq) (yes′ fv) (yes′ m) = yes′ (f-get-put eq fv m)
dec-get-put (yes′ _) (yes′ _) (no′ ¬m) = no′ (λ { (f-get-put _ _ m) → ¬m m })
dec-get-put (yes′ _) (no′ ¬fv) _ = no′ (λ { (f-get-put _ fv _) → ¬fv fv })
dec-get-put (no′ ¬eq) _ _ = no′ (λ { (f-get-put eq _ _) → ¬eq eq })

dec-put-mget : ∀ {σ τ A B v x ps mf R P} →
               Dec (applyTy σ A ≡ applyTy τ B) →
               Dec (sent v ≡ true) →
               FSelectsV v ps R →
               Dec (MeetsF σ (ext x v τ) P R) →
               Dec (MeetsF σ τ (fput A v P) (fmget B x ps mf))
dec-put-mget (yes′ eq) (yes′ fv) sel (yes′ m) = yes′ (f-put-mget eq fv sel m)
dec-put-mget (yes′ _) (yes′ _) sel (no′ ¬m) =
  no′ (λ { (f-put-mget _ _ sel′ m) → ¬m (shiftR (fsel-uniq sel′ sel) m) })
dec-put-mget (yes′ _) (no′ ¬fv) _ _ = no′ (λ { (f-put-mget _ fv _ _) → ¬fv fv })
dec-put-mget (no′ ¬eq) _ _ _ = no′ (λ { (f-put-mget eq _ _ _) → ¬eq eq })

dec-mget-put : ∀ {σ τ A B v x ps mf R Q} →
               Dec (applyTy σ A ≡ applyTy τ B) →
               Dec (sent v ≡ true) →
               FSelectsV v ps R →
               Dec (MeetsF (ext x v σ) τ R Q) →
               Dec (MeetsF σ τ (fmget A x ps mf) (fput B v Q))
dec-mget-put (yes′ eq) (yes′ fv) sel (yes′ m) = yes′ (f-mget-put eq fv sel m)
dec-mget-put (yes′ _) (yes′ _) sel (no′ ¬m) =
  no′ (λ { (f-mget-put _ _ sel′ m) → ¬m (shiftL (fsel-uniq sel′ sel) m) })
dec-mget-put (yes′ _) (no′ ¬fv) _ _ = no′ (λ { (f-mget-put _ fv _ _) → ¬fv fv })
dec-mget-put (no′ ¬eq) _ _ _ = no′ (λ { (f-mget-put eq _ _ _) → ¬eq eq })

decideFN : (n : ℕ) (σ τ : Idx) (P Q : FProc) →
           fsize P + fsize Q ≤ n → Dec (MeetsF σ τ P Q)
decideFN nzero _ _ fdone fdone _ = yes′ f-done
decideFN nzero _ _ fstop fstop _ = yes′ f-stop
decideFN nzero _ _ fdone fstop _ = no′ (λ ())
decideFN nzero _ _ fstop fdone _ = no′ (λ ())
decideFN nzero _ _ fdone (fput _ _ _) ()
decideFN nzero _ _ fdone (fget _ _ _ _) ()
decideFN nzero _ _ fdone (fpick0 _) ()
decideFN nzero _ _ fdone (fpick1 _) ()
decideFN nzero _ _ fdone (fcover _ _ _) ()
decideFN nzero _ _ fdone (figet _ _ _ _) ()
decideFN nzero _ _ fdone (fmget _ _ _ _) ()
decideFN nzero _ _ fstop (fput _ _ _) ()
decideFN nzero _ _ fstop (fget _ _ _ _) ()
decideFN nzero _ _ fstop (fpick0 _) ()
decideFN nzero _ _ fstop (fpick1 _) ()
decideFN nzero _ _ fstop (fcover _ _ _) ()
decideFN nzero _ _ fstop (figet _ _ _ _) ()
decideFN nzero _ _ fstop (fmget _ _ _ _) ()
decideFN nzero _ _ (fput _ _ _) _ ()
decideFN nzero _ _ (fget _ _ _ _) _ ()
decideFN nzero _ _ (fpick0 _) _ ()
decideFN nzero _ _ (fpick1 _) _ ()
decideFN nzero _ _ (fcover _ _ _) _ ()
decideFN nzero _ _ (figet _ _ _ _) _ ()
decideFN nzero _ _ (fmget _ _ _ _) _ ()

decideFN (nsuc _) _ _ fdone fdone _ = yes′ f-done
decideFN (nsuc _) _ _ fdone fstop _ = no′ (λ ())
decideFN (nsuc _) _ _ fdone (fput _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ fdone (fget _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ fdone (fpick0 _) _ = no′ (λ ())
decideFN (nsuc _) _ _ fdone (fpick1 _) _ = no′ (λ ())
decideFN (nsuc _) _ _ fdone (fcover _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ fdone (figet _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ fdone (fmget _ _ _ _) _ = no′ (λ ())

decideFN (nsuc _) _ _ fstop fstop _ = yes′ f-stop
decideFN (nsuc _) _ _ fstop fdone _ = no′ (λ ())
decideFN (nsuc _) _ _ fstop (fput _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ fstop (fget _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ fstop (fpick0 _) _ = no′ (λ ())
decideFN (nsuc _) _ _ fstop (fpick1 _) _ = no′ (λ ())
decideFN (nsuc _) _ _ fstop (fcover _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ fstop (figet _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ fstop (fmget _ _ _ _) _ = no′ (λ ())

decideFN (nsuc n) σ τ (fpick0 P) (fcover Q R _) le with
  decideFN n σ τ P Q (fboundNext (fltPickCovL P Q R) le)
... | yes′ m = yes′ (f-pick0-cover m)
... | no′ ¬m = no′ (λ { (f-pick0-cover m) → ¬m m })
decideFN (nsuc _) _ _ (fpick0 _) fdone _ = no′ (λ ())
decideFN (nsuc _) _ _ (fpick0 _) fstop _ = no′ (λ ())
decideFN (nsuc _) _ _ (fpick0 _) (fput _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fpick0 _) (fget _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fpick0 _) (fpick0 _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fpick0 _) (fpick1 _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fpick0 _) (figet _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fpick0 _) (fmget _ _ _ _) _ = no′ (λ ())

decideFN (nsuc n) σ τ (fpick1 P) (fcover Q R _) le with
  decideFN n σ τ P R (fboundNext (fltPickCovR P Q R) le)
... | yes′ m = yes′ (f-pick1-cover m)
... | no′ ¬m = no′ (λ { (f-pick1-cover m) → ¬m m })
decideFN (nsuc _) _ _ (fpick1 _) fdone _ = no′ (λ ())
decideFN (nsuc _) _ _ (fpick1 _) fstop _ = no′ (λ ())
decideFN (nsuc _) _ _ (fpick1 _) (fput _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fpick1 _) (fget _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fpick1 _) (fpick0 _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fpick1 _) (fpick1 _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fpick1 _) (figet _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fpick1 _) (fmget _ _ _ _) _ = no′ (λ ())

decideFN (nsuc n) σ τ (fcover P Q _) (fpick0 R) le with
  decideFN n σ τ P R (fboundNext (fltCovPickL′ P Q (fsize R)) le)
... | yes′ m = yes′ (f-cover-pick0 m)
... | no′ ¬m = no′ (λ { (f-cover-pick0 m) → ¬m m })
decideFN (nsuc n) σ τ (fcover P Q _) (fpick1 R) le with
  decideFN n σ τ Q R (fboundNext (fltCovPickR′ P Q (fsize R)) le)
... | yes′ m = yes′ (f-cover-pick1 m)
... | no′ ¬m = no′ (λ { (f-cover-pick1 m) → ¬m m })
decideFN (nsuc _) _ _ (fcover _ _ _) fdone _ = no′ (λ ())
decideFN (nsuc _) _ _ (fcover _ _ _) fstop _ = no′ (λ ())
decideFN (nsuc _) _ _ (fcover _ _ _) (fput _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fcover _ _ _) (fget _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fcover _ _ _) (fcover _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fcover _ _ _) (figet _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fcover _ _ _) (fmget _ _ _ _) _ = no′ (λ ())

decideFN (nsuc n) σ τ (fget A x P _) (fput B v Q) le =
  dec-get-put (ty≟ (applyTy σ A) (applyTy τ B)) (sent? v)
    (decideFN n (ext x v σ) τ P Q (fboundNext (fltBoth (fsize P) (fsize Q)) le))
decideFN (nsuc _) _ _ (fget _ _ _ _) fdone _ = no′ (λ ())
decideFN (nsuc _) _ _ (fget _ _ _ _) fstop _ = no′ (λ ())
decideFN (nsuc _) _ _ (fget _ _ _ _) (fget _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fget _ _ _ _) (fpick0 _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fget _ _ _ _) (fpick1 _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fget _ _ _ _) (fcover _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fget _ _ _ _) (figet _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fget _ _ _ _) (fmget _ _ _ _) _ = no′ (λ ())

decideFN (nsuc n) σ τ (fmget A x ps _) (fput B v Q) le
  with farmExprPickV v ps in pq
... | nothing =
  no′ (λ { (f-mget-put _ _ sel _) →
    fnothing≢just (trans (sym pq) (proj₂ (fselV-complete sel))) })
... | just (R , bd) =
  dec-mget-put (ty≟ (applyTy σ A) (applyTy τ B)) (sent? v) (fselV-sound pq)
    (decideFN n (ext x v σ) τ R Q (fboundNext (fltMgetPut R Q ps bd) le))
decideFN (nsuc _) _ _ (fmget _ _ _ _) fdone _ = no′ (λ ())
decideFN (nsuc _) _ _ (fmget _ _ _ _) fstop _ = no′ (λ ())
decideFN (nsuc _) _ _ (fmget _ _ _ _) (fget _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fmget _ _ _ _) (fpick0 _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fmget _ _ _ _) (fpick1 _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fmget _ _ _ _) (fcover _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fmget _ _ _ _) (figet _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fmget _ _ _ _) (fmget _ _ _ _) _ = no′ (λ ())

decideFN (nsuc n) σ τ (figet x P Q _) (fput bit (lit b0) R) le with
  decideFN n (ext x (lit b0) σ) τ P R (fboundNext (fltCovPickL′ P Q (fsize R)) le)
... | yes′ m = yes′ (f-iget-b0 m)
... | no′ ¬m = no′ (λ { (f-iget-b0 m) → ¬m m })
decideFN (nsuc n) σ τ (figet x P Q _) (fput bit (lit b1) R) le with
  decideFN n (ext x (lit b1) σ) τ Q R (fboundNext (fltCovPickR′ P Q (fsize R)) le)
... | yes′ m = yes′ (f-iget-b1 m)
... | no′ ¬m = no′ (λ { (f-iget-b1 m) → ¬m m })
decideFN (nsuc _) _ _ (figet _ _ _ _) (fput bit (var _) _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (figet _ _ _ _) (fput bit (call _ _) _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (figet _ _ _ _) (fput nat _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (figet _ _ _ _) (fput unit _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (figet _ _ _ _) (fput (pair _ _) _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (figet _ _ _ _) (fput (rec _) _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (figet _ _ _ _) (fput (vec _ _) _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (figet _ _ _ _) (fput (dat _ _) _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (figet _ _ _ _) fdone _ = no′ (λ ())
decideFN (nsuc _) _ _ (figet _ _ _ _) fstop _ = no′ (λ ())
decideFN (nsuc _) _ _ (figet _ _ _ _) (fget _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (figet _ _ _ _) (fpick0 _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (figet _ _ _ _) (fpick1 _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (figet _ _ _ _) (fcover _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (figet _ _ _ _) (figet _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (figet _ _ _ _) (fmget _ _ _ _) _ = no′ (λ ())

decideFN (nsuc n) σ τ (fput A v P) (fget B x Q _) le =
  dec-put-get (ty≟ (applyTy σ A) (applyTy τ B)) (sent? v)
    (decideFN n σ (ext x v τ) P Q (fboundNext (fltBoth (fsize P) (fsize Q)) le))
decideFN (nsuc n) σ τ (fput A v P) (fmget B x ps _) le
  with farmExprPickV v ps in pq
... | nothing =
  no′ (λ { (f-put-mget _ _ sel _) →
    fnothing≢just (trans (sym pq) (proj₂ (fselV-complete sel))) })
... | just (R , bd) =
  dec-put-mget (ty≟ (applyTy σ A) (applyTy τ B)) (sent? v) (fselV-sound pq)
    (decideFN n σ (ext x v τ) P R (fboundNext (fltPutMget P R ps bd) le))
decideFN (nsuc n) σ τ (fput bit (lit b0) P) (figet x Q R _) le with
  decideFN n σ (ext x (lit b0) τ) P Q (fboundNext (fltPickCovL P Q R) le)
... | yes′ m = yes′ (f-b0-iget m)
... | no′ ¬m = no′ (λ { (f-b0-iget m) → ¬m m })
decideFN (nsuc n) σ τ (fput bit (lit b1) P) (figet x Q R _) le with
  decideFN n σ (ext x (lit b1) τ) P R (fboundNext (fltPickCovR P Q R) le)
... | yes′ m = yes′ (f-b1-iget m)
... | no′ ¬m = no′ (λ { (f-b1-iget m) → ¬m m })
decideFN (nsuc _) _ _ (fput bit (var _) _) (figet _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fput bit (call _ _) _) (figet _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fput nat _ _) (figet _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fput unit _ _) (figet _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fput (pair _ _) _ _) (figet _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fput (rec _) _ _) (figet _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fput (vec _ _) _ _) (figet _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fput (dat _ _) _ _) (figet _ _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fput _ _ _) fdone _ = no′ (λ ())
decideFN (nsuc _) _ _ (fput _ _ _) fstop _ = no′ (λ ())
decideFN (nsuc _) _ _ (fput _ _ _) (fput _ _ _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fput _ _ _) (fpick0 _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fput _ _ _) (fpick1 _) _ = no′ (λ ())
decideFN (nsuc _) _ _ (fput _ _ _) (fcover _ _ _) _ = no′ (λ ())

decideFρ : (σ τ : Idx) (P Q : FProc) → Dec (MeetsF σ τ P Q)
decideFρ σ τ P Q = decideFN (fsize P + fsize Q) σ τ P Q ≤-refl

decideF : (P Q : FProc) → Dec (MeetsF none none P Q)
decideF = decideFρ none none

isYesAns : ∀ {σ τ P Q} → Answerρ σ τ P Q → Bool
isYesAns (yes _) = true
isYesAns (no _) = false

decideFρ-agrees : ∀ (σ τ : Idx) (P Q : FProc) →
                  does (decideFρ σ τ P Q) ≡ isYesAns (decideρ σ τ (erase P) (erase Q))
decideFρ-agrees σ τ P Q with decideFρ σ τ P Q | decideρ σ τ (erase P) (erase Q)
... | yes′ _ | yes _ = refl
... | yes′ m | no ¬m = ⊥-elim (¬m (to-meet m))
... | no′ ¬m | yes m = ⊥-elim (¬m (from-meet m))
... | no′ _ | no _ = refl

decideF-agrees : ∀ (P Q : FProc) →
                 does (decideF P Q) ≡ isYesAns (decide (erase P) (erase Q))
decideF-agrees = decideFρ-agrees none none

checkMeetF : (mL₀ mR₀ : Bool) (P Q : FProc) →
             Dec (ArmsOk mR₀ P × ArmsOk mL₀ Q × MeetsF none none P Q)
checkMeetF mL₀ mR₀ P Q with arms? mR₀ P | arms? mL₀ Q | decideF P Q
... | yes′ aL | yes′ aR | yes′ m = yes′ (aL , aR , m)
... | no′ ¬aL | _ | _ = no′ (λ { (aL , _ , _) → ¬aL aL })
... | _ | no′ ¬aR | _ = no′ (λ { (_ , aR , _) → ¬aR aR })
... | _ | _ | no′ ¬m = no′ (λ { (_ , _ , m) → ¬m m })

acceptMeetF : Bool → Bool → FProc → FProc → Bool
acceptMeetF mL₀ mR₀ P Q = does (checkMeetF mL₀ mR₀ P Q)

from-acceptMeetF : ∀ {mL₀ mR₀ P Q} →
                   acceptMeetF mL₀ mR₀ P Q ≡ true →
                   ArmsOk mR₀ P × ArmsOk mL₀ Q × MeetsF none none P Q
from-acceptMeetF {mL₀} {mR₀} {P} {Q} eq with checkMeetF mL₀ mR₀ P Q
... | yes′ triple = triple
... | no′ _ = ⊥-elim (false≢true eq)

accept-meet-fail-direct :
  ∀ (mL₀ mR₀ : Bool) (P Q : FProc) →
  acceptMeetF mL₀ mR₀ P Q ≡ true →
  ∀ {d} → ReachS (initS mL₀ mR₀ P Q) d →
  FinalS d ⊎ Σ SConf (λ e → d ↣ e)
accept-meet-fail-direct mL₀ mR₀ P Q acc r with from-acceptMeetF acc
... | aL , aR , m = meet-fail-direct mL₀ mR₀ P Q aL aR m r

zero-decides-direct : does (decideF receiver sender) ≡ true
zero-decides-direct = refl

accept-receiver-sender : acceptMeetF false true receiver sender ≡ true
accept-receiver-sender = refl

refuse-missing-arm-direct : acceptMeetF false true missS freeT ≡ false
refuse-missing-arm-direct = refl

accept-send-direct : acceptMeetF false true sendS sendT ≡ true
accept-send-direct = refl
