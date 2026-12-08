------------------------------------------------------------------------
-- Crash-stop steps of a finite two-party meeting.
--
-- `_⇝_` is an inductive relation. A live party steps by the same
-- rules as `Muro.AsyncStep._↦_`. A marked party that has not halted
-- may become dead. A dead party takes no further step. A message
-- already queued toward the survivor may arrive or may be dropped.
-- A message queued toward a dead party is dropped. A `put` or a
-- `pick` aimed at a dead party is consumed and is not enqueued.
-- The survivor takes the failure arm when it is at a receive, the
-- peer is dead, and the incoming queue is empty.
--
-- `erase` drops the arms. That is the process the crash-free check
-- sees. `fail-nostuck` says acceptance of the erased pair, together
-- with `ArmsOk`, is enough: every reachable crash configuration is
-- final or has a step. `drop-exposes` is a reachable bad head after
-- a drop. `fail-noreception` is the crash-free prefix, both parties
-- still alive.
--
-- The failure arm is not `fits`-checked, so a consumed `put` does
-- not ask for `Sendable`. The reason name is not a field: it is not
-- a slot of the step. `rec` and `call` are outside this fragment.
-- Recursion is structural on processes, queues, and derivations.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.AsyncFail where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; _<_; _≤_; z≤n; s≤s)
  renaming (zero to nzero; suc to nsuc)
open import Data.Nat.Show using (show)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Data.String.Properties using (_==_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable.Core using (does)

open import Muro.Session hiding (yes; no; asBit; ArmsOk; ¬_; arm)
open import Muro.Async hiding (does; ok)
open import Muro.AsyncStep
import Muro.Meet as Sync

------------------------------------------------------------------------
-- Processes. Each receive carries an optional failure arm.
------------------------------------------------------------------------

mutual
  data FProc : Set where
    fdone  : FProc
    fstop  : FProc
    fput   : (A : Ty) → ValExpr A → FProc → FProc
    fget   : (A : Ty) → String → FProc → Maybe FProc → FProc
    fpick0 : FProc → FProc
    fpick1 : FProc → FProc
    fcover : FProc → FProc → Maybe FProc → FProc
    figet  : String → FProc → FProc → Maybe FProc → FProc
    fmget  : (A : Ty) → String → List FPArm → Maybe FProc → FProc

  data FPArm : Set where
    fbare  : FProc → FPArm
    fnamed : String → List String → FProc → FPArm
    fprod  : Pat → FProc → FPArm
    ffork  : String → List String → String → List FPArm → FPArm

mutual
  erase : FProc → Proc
  erase fdone = done
  erase fstop = stop
  erase (fput A v P) = put A v (erase P)
  erase (fget A x P _) = get A x (erase P)
  erase (fpick0 P) = pick0 (erase P)
  erase (fpick1 P) = pick1 (erase P)
  erase (fcover P Q _) = cover (erase P) (erase Q)
  erase (figet x P Q _) = iget x (erase P) (erase Q)
  erase (fmget A x ps _) = mget A x (eraseArms ps)

  eraseArms : List FPArm → List PArm
  eraseArms [] = []
  eraseArms (a ∷ as) = eraseArm a ∷ eraseArms as

  eraseArm : FPArm → PArm
  eraseArm (fbare P) = bare (erase P)
  eraseArm (fnamed c xs P) = named c xs (erase P)
  eraseArm (fprod pat P) = prod pat (erase P)
  eraseArm (ffork c xs y qs) = fork c xs y (eraseArms qs)

fhalt : FProc → Bool
fhalt fdone = true
fhalt fstop = true
fhalt (fput _ _ _) = false
fhalt (fget _ _ _ _) = false
fhalt (fpick0 _) = false
fhalt (fpick1 _) = false
fhalt (fcover _ _ _) = false
fhalt (figet _ _ _ _) = false
fhalt (fmget _ _ _ _) = false

fhalt-erase : ∀ P → fhalt P ≡ halt (erase P)
fhalt-erase fdone = refl
fhalt-erase fstop = refl
fhalt-erase (fput _ _ _) = refl
fhalt-erase (fget _ _ _ _) = refl
fhalt-erase (fpick0 _) = refl
fhalt-erase (fpick1 _) = refl
fhalt-erase (fcover _ _ _) = refl
fhalt-erase (figet _ _ _ _) = refl
fhalt-erase (fmget _ _ _ _) = refl

-- The failure arm sees the outer environment. The success
-- continuation of a receive shadows the payload name. There is no
-- reason binder.
mutual
  fsubstProc : FEnv → FProc → FProc
  fsubstProc [] P = P
  fsubstProc e@(_ ∷ _) fdone = fdone
  fsubstProc e@(_ ∷ _) fstop = fstop
  fsubstProc e@(_ ∷ _) (fput A v P) = fput A (substVal e v) (fsubstProc e P)
  fsubstProc e@(_ ∷ _) (fget A x P arm) =
    fget A x (fsubstProc (shadowF x e) P) (fsubstM e arm)
  fsubstProc e@(_ ∷ _) (fpick0 P) = fpick0 (fsubstProc e P)
  fsubstProc e@(_ ∷ _) (fpick1 P) = fpick1 (fsubstProc e P)
  fsubstProc e@(_ ∷ _) (fcover P Q arm) =
    fcover (fsubstProc e P) (fsubstProc e Q) (fsubstM e arm)
  fsubstProc e@(_ ∷ _) (figet x P Q arm) =
    figet x (fsubstProc (shadowF x e) P) (fsubstProc (shadowF x e) Q) (fsubstM e arm)
  fsubstProc e@(_ ∷ _) (fmget A x ps arm) =
    fmget A x (fsubstAs (shadowF x e) ps) (fsubstM e arm)

  fsubstM : FEnv → Maybe FProc → Maybe FProc
  fsubstM _ nothing = nothing
  fsubstM e (just P) = just (fsubstProc e P)

  fsubstA : FEnv → FPArm → FPArm
  fsubstA e (fbare P) = fbare (fsubstProc e P)
  fsubstA e (fnamed c xs P) = fnamed c xs (fsubstProc (shadows xs e) P)
  fsubstA e (fprod pat P) = fprod pat (fsubstProc (shadows (patBinders pat) e) P)
  fsubstA e (ffork c xs y qs) = ffork c xs y (fsubstAs (shadows xs e) qs)

  fsubstAs : FEnv → List FPArm → List FPArm
  fsubstAs _ [] = []
  fsubstAs e (a ∷ as) = fsubstA e a ∷ fsubstAs e as

mutual
  erase-fsubst : ∀ e P → erase (fsubstProc e P) ≡ substProc e (erase P)
  erase-fsubst [] P = refl
  erase-fsubst (_ ∷ _) fdone = refl
  erase-fsubst (_ ∷ _) fstop = refl
  erase-fsubst e@(_ ∷ _) (fput A v P) =
    cong (put A (substVal e v)) (erase-fsubst e P)
  erase-fsubst e@(_ ∷ _) (fget A x P _) =
    cong (get A x) (erase-fsubst (shadowF x e) P)
  erase-fsubst e@(_ ∷ _) (fpick0 P) = cong pick0 (erase-fsubst e P)
  erase-fsubst e@(_ ∷ _) (fpick1 P) = cong pick1 (erase-fsubst e P)
  erase-fsubst e@(_ ∷ _) (fcover P Q _) =
    cong₂ cover (erase-fsubst e P) (erase-fsubst e Q)
  erase-fsubst e@(_ ∷ _) (figet x P Q _) =
    cong₂ (iget x) (erase-fsubst (shadowF x e) P) (erase-fsubst (shadowF x e) Q)
  erase-fsubst e@(_ ∷ _) (fmget A x ps _) =
    cong (mget A x) (erase-fsubstAs (shadowF x e) ps)

  erase-fsubstAs : ∀ e ps → eraseArms (fsubstAs e ps) ≡ substArms e (eraseArms ps)
  erase-fsubstAs _ [] = refl
  erase-fsubstAs e (fbare P ∷ as) =
    cong₂ _∷_ (cong bare (erase-fsubst e P)) (erase-fsubstAs e as)
  erase-fsubstAs e (fnamed c xs P ∷ as) =
    cong₂ _∷_ (cong (named c xs) (erase-fsubst (shadows xs e) P)) (erase-fsubstAs e as)
  erase-fsubstAs e (fprod pat P ∷ as) =
    cong₂ _∷_ (cong (prod pat) (erase-fsubst (shadows (patBinders pat) e) P))
      (erase-fsubstAs e as)
  erase-fsubstAs e (ffork c xs y qs ∷ as) =
    cong₂ _∷_ (cong (fork c xs y) (erase-fsubstAs (shadows xs e) qs))
      (erase-fsubstAs e as)

------------------------------------------------------------------------
-- Arm obligation. `m` is the peer's mark. `arms?` decides it.
------------------------------------------------------------------------

data ArmsOk : Bool → FProc → Set
data ArmsOkA : Bool → FPArm → Set
data ArmsOkAs : Bool → List FPArm → Set

data ArmsOk where
  ok-done  : ∀ {m} → ArmsOk m fdone
  ok-stop  : ∀ {m} → ArmsOk m fstop
  ok-put   : ∀ {m A v P} → ArmsOk m P → ArmsOk m (fput A v P)
  ok-pick0 : ∀ {m P} → ArmsOk m P → ArmsOk m (fpick0 P)
  ok-pick1 : ∀ {m P} → ArmsOk m P → ArmsOk m (fpick1 P)
  ok-get-no  : ∀ {A x P} → ArmsOk false P → ArmsOk false (fget A x P nothing)
  ok-get-yes : ∀ {A x P F} → ArmsOk true P → ArmsOk true F →
               ArmsOk true (fget A x P (just F))
  ok-cover-no  : ∀ {P Q} → ArmsOk false P → ArmsOk false Q →
                 ArmsOk false (fcover P Q nothing)
  ok-cover-yes : ∀ {P Q F} → ArmsOk true P → ArmsOk true Q → ArmsOk true F →
                 ArmsOk true (fcover P Q (just F))
  ok-iget-no  : ∀ {x P Q} → ArmsOk false P → ArmsOk false Q →
                ArmsOk false (figet x P Q nothing)
  ok-iget-yes : ∀ {x P Q F} → ArmsOk true P → ArmsOk true Q → ArmsOk true F →
                ArmsOk true (figet x P Q (just F))
  ok-mget-no  : ∀ {A x ps} → ArmsOkAs false ps →
                ArmsOk false (fmget A x ps nothing)
  ok-mget-yes : ∀ {A x ps F} → ArmsOkAs true ps → ArmsOk true F →
                ArmsOk true (fmget A x ps (just F))

data ArmsOkA where
  okA-bare  : ∀ {m P} → ArmsOk m P → ArmsOkA m (fbare P)
  okA-named : ∀ {m c xs P} → ArmsOk m P → ArmsOkA m (fnamed c xs P)
  okA-prod  : ∀ {m pat P} → ArmsOk m P → ArmsOkA m (fprod pat P)
  okA-fork  : ∀ {m c xs y qs} → ArmsOkAs m qs → ArmsOkA m (ffork c xs y qs)

data ArmsOkAs where
  okAs-nil  : ∀ {m} → ArmsOkAs m []
  okAs-cons : ∀ {m a as} → ArmsOkA m a → ArmsOkAs m as → ArmsOkAs m (a ∷ as)

mutual
  arms? : (m : Bool) (P : FProc) → Dec (ArmsOk m P)
  arms? _ fdone = yes ok-done
  arms? _ fstop = yes ok-stop
  arms? m (fput _ _ P) with arms? m P
  ... | yes p = yes (ok-put p)
  ... | no ¬p = no (λ { (ok-put p) → ¬p p })
  arms? m (fpick0 P) with arms? m P
  ... | yes p = yes (ok-pick0 p)
  ... | no ¬p = no (λ { (ok-pick0 p) → ¬p p })
  arms? m (fpick1 P) with arms? m P
  ... | yes p = yes (ok-pick1 p)
  ... | no ¬p = no (λ { (ok-pick1 p) → ¬p p })
  arms? false (fget _ _ P nothing) with arms? false P
  ... | yes p = yes (ok-get-no p)
  ... | no ¬p = no (λ { (ok-get-no p) → ¬p p })
  arms? false (fget _ _ _ (just _)) = no (λ ())
  arms? true (fget _ _ _ nothing) = no (λ ())
  arms? true (fget _ _ P (just F)) with arms? true P | arms? true F
  ... | yes p | yes f = yes (ok-get-yes p f)
  ... | no ¬p | _ = no (λ { (ok-get-yes p _) → ¬p p })
  ... | yes _ | no ¬f = no (λ { (ok-get-yes _ f) → ¬f f })
  arms? false (fcover P Q nothing) with arms? false P | arms? false Q
  ... | yes p | yes q = yes (ok-cover-no p q)
  ... | no ¬p | _ = no (λ { (ok-cover-no p _) → ¬p p })
  ... | yes _ | no ¬q = no (λ { (ok-cover-no _ q) → ¬q q })
  arms? false (fcover _ _ (just _)) = no (λ ())
  arms? true (fcover _ _ nothing) = no (λ ())
  arms? true (fcover P Q (just F)) with arms? true P | arms? true Q | arms? true F
  ... | yes p | yes q | yes f = yes (ok-cover-yes p q f)
  ... | no ¬p | _ | _ = no (λ { (ok-cover-yes p _ _) → ¬p p })
  ... | yes _ | no ¬q | _ = no (λ { (ok-cover-yes _ q _) → ¬q q })
  ... | yes _ | yes _ | no ¬f = no (λ { (ok-cover-yes _ _ f) → ¬f f })
  arms? false (figet _ P Q nothing) with arms? false P | arms? false Q
  ... | yes p | yes q = yes (ok-iget-no p q)
  ... | no ¬p | _ = no (λ { (ok-iget-no p _) → ¬p p })
  ... | yes _ | no ¬q = no (λ { (ok-iget-no _ q) → ¬q q })
  arms? false (figet _ _ _ (just _)) = no (λ ())
  arms? true (figet _ _ _ nothing) = no (λ ())
  arms? true (figet _ P Q (just F)) with arms? true P | arms? true Q | arms? true F
  ... | yes p | yes q | yes f = yes (ok-iget-yes p q f)
  ... | no ¬p | _ | _ = no (λ { (ok-iget-yes p _ _) → ¬p p })
  ... | yes _ | no ¬q | _ = no (λ { (ok-iget-yes _ q _) → ¬q q })
  ... | yes _ | yes _ | no ¬f = no (λ { (ok-iget-yes _ _ f) → ¬f f })
  arms? false (fmget _ _ ps nothing) with armsAs? false ps
  ... | yes p = yes (ok-mget-no p)
  ... | no ¬p = no (λ { (ok-mget-no p) → ¬p p })
  arms? false (fmget _ _ _ (just _)) = no (λ ())
  arms? true (fmget _ _ _ nothing) = no (λ ())
  arms? true (fmget _ _ ps (just F)) with armsAs? true ps | arms? true F
  ... | yes p | yes f = yes (ok-mget-yes p f)
  ... | no ¬p | _ = no (λ { (ok-mget-yes p _) → ¬p p })
  ... | yes _ | no ¬f = no (λ { (ok-mget-yes _ f) → ¬f f })

  armsA? : (m : Bool) (a : FPArm) → Dec (ArmsOkA m a)
  armsA? m (fbare P) with arms? m P
  ... | yes p = yes (okA-bare p)
  ... | no ¬p = no (λ { (okA-bare p) → ¬p p })
  armsA? m (fnamed _ _ P) with arms? m P
  ... | yes p = yes (okA-named p)
  ... | no ¬p = no (λ { (okA-named p) → ¬p p })
  armsA? m (fprod _ P) with arms? m P
  ... | yes p = yes (okA-prod p)
  ... | no ¬p = no (λ { (okA-prod p) → ¬p p })
  armsA? m (ffork _ _ _ qs) with armsAs? m qs
  ... | yes p = yes (okA-fork p)
  ... | no ¬p = no (λ { (okA-fork p) → ¬p p })

  armsAs? : (m : Bool) (ps : List FPArm) → Dec (ArmsOkAs m ps)
  armsAs? _ [] = yes okAs-nil
  armsAs? m (a ∷ as) with armsA? m a | armsAs? m as
  ... | yes p | yes q = yes (okAs-cons p q)
  ... | no ¬p | _ = no (λ { (okAs-cons p _) → ¬p p })
  ... | yes _ | no ¬q = no (λ { (okAs-cons _ q) → ¬q q })

mutual
  arms-fsubst : ∀ {m} e P → ArmsOk m P → ArmsOk m (fsubstProc e P)
  arms-fsubst [] P p = p
  arms-fsubst (_ ∷ _) .fdone ok-done = ok-done
  arms-fsubst (_ ∷ _) .fstop ok-stop = ok-stop
  arms-fsubst e@(_ ∷ _) .(fput _ _ _) (ok-put p) = ok-put (arms-fsubst e _ p)
  arms-fsubst e@(_ ∷ _) .(fpick0 _) (ok-pick0 p) = ok-pick0 (arms-fsubst e _ p)
  arms-fsubst e@(_ ∷ _) .(fpick1 _) (ok-pick1 p) = ok-pick1 (arms-fsubst e _ p)
  arms-fsubst e@(_ ∷ _) .(fget _ _ _ nothing) (ok-get-no {x = x} p) =
    ok-get-no (arms-fsubst (shadowF x e) _ p)
  arms-fsubst e@(_ ∷ _) .(fget _ _ _ (just _)) (ok-get-yes {x = x} p f) =
    ok-get-yes (arms-fsubst (shadowF x e) _ p) (arms-fsubst e _ f)
  arms-fsubst e@(_ ∷ _) .(fcover _ _ nothing) (ok-cover-no p q) =
    ok-cover-no (arms-fsubst e _ p) (arms-fsubst e _ q)
  arms-fsubst e@(_ ∷ _) .(fcover _ _ (just _)) (ok-cover-yes p q f) =
    ok-cover-yes (arms-fsubst e _ p) (arms-fsubst e _ q) (arms-fsubst e _ f)
  arms-fsubst e@(_ ∷ _) .(figet _ _ _ nothing) (ok-iget-no {x = x} p q) =
    ok-iget-no (arms-fsubst (shadowF x e) _ p) (arms-fsubst (shadowF x e) _ q)
  arms-fsubst e@(_ ∷ _) .(figet _ _ _ (just _)) (ok-iget-yes {x = x} p q f) =
    ok-iget-yes (arms-fsubst (shadowF x e) _ p) (arms-fsubst (shadowF x e) _ q)
      (arms-fsubst e _ f)
  arms-fsubst e@(_ ∷ _) .(fmget _ _ _ nothing) (ok-mget-no {x = x} ps) =
    ok-mget-no (arms-fsubstAs (shadowF x e) _ ps)
  arms-fsubst e@(_ ∷ _) .(fmget _ _ _ (just _)) (ok-mget-yes {x = x} ps f) =
    ok-mget-yes (arms-fsubstAs (shadowF x e) _ ps) (arms-fsubst e _ f)

  arms-fsubstA : ∀ {m} e a → ArmsOkA m a → ArmsOkA m (fsubstA e a)
  arms-fsubstA e (fbare _) (okA-bare p) = okA-bare (arms-fsubst e _ p)
  arms-fsubstA e (fnamed _ xs _) (okA-named p) =
    okA-named (arms-fsubst (shadows xs e) _ p)
  arms-fsubstA e (fprod pat _) (okA-prod p) =
    okA-prod (arms-fsubst (shadows (patBinders pat) e) _ p)
  arms-fsubstA e (ffork _ xs _ _) (okA-fork ps) =
    okA-fork (arms-fsubstAs (shadows xs e) _ ps)

  arms-fsubstAs : ∀ {m} e ps → ArmsOkAs m ps → ArmsOkAs m (fsubstAs e ps)
  arms-fsubstAs _ [] okAs-nil = okAs-nil
  arms-fsubstAs e (a ∷ as) (okAs-cons p q) =
    okAs-cons (arms-fsubstA e a p) (arms-fsubstAs e as q)

------------------------------------------------------------------------
-- The arm a carried value selects, on `FProc`. The result is
-- `fsubstProc` of that arm, so the continuation is the subterm.
------------------------------------------------------------------------

data FNatPicks : Val nat → List FPArm → ℕ → FProc → Set where
  fnat-bare  : ∀ {P ps i} → FNatPicks zero (fbare P ∷ ps) i P
  fnat-named : ∀ {c P ps i} → (c == show i) ≡ true →
               FNatPicks zero (fnamed c [] P ∷ ps) i P
  fnat-suc   : ∀ {v q ps i R} → FNatPicks v ps (nsuc i) R →
               FNatPicks (suc v) (q ∷ ps) i R

data FPicks : (A : Ty) → Val A → List FPArm → FProc → Set
data FHit : FPArm → String → Spine → FProc → Set
data FCtorPicks : List Ctor → String → Spine → List FPArm → FProc → Set

data FHit where
  fhit-bare  : ∀ {P c sp} → FHit (fbare P) c sp P
  fhit-named : ∀ {k c xs p sp rs e} →
               (k == c) ≡ true →
               rawSpine sp ≡ just rs →
               lenEnv xs rs ≡ just e →
               FHit (fnamed k xs p) c sp (fsubstProc e p)
  fhit-fork  : ∀ {k c xs y qs sp rs e A v R} →
               (k == c) ≡ true →
               rawSpine sp ≡ just rs →
               lenEnv xs rs ≡ just e →
               AtField y xs sp A v →
               FPicks A v qs R →
               FHit (ffork k xs y qs) c sp (fsubstProc e R)

data FCtorPicks where
  fcp-here  : ∀ {n fs cs c sp a ps R} →
              (c == n) ≡ true → FHit a c sp R →
              FCtorPicks (ctor n fs ∷ cs) c sp (a ∷ ps) R
  fcp-there : ∀ {n fs cs c sp a ps R} →
              (c == n) ≡ false → FCtorPicks cs c sp ps R →
              FCtorPicks (ctor n fs ∷ cs) c sp (a ∷ ps) R

data FPicks where
  fpicks-b0-bare  : ∀ {P q} → FPicks bit b0 (fbare P ∷ q ∷ []) P
  fpicks-b0-named : ∀ {k P q} → FPicks bit b0 (fnamed k [] P ∷ q ∷ []) P
  fpicks-b1-bare  : ∀ {a P} → FPicks bit b1 (a ∷ fbare P ∷ []) P
  fpicks-b1-named : ∀ {a k P} → FPicks bit b1 (a ∷ fnamed k [] P ∷ []) P
  fpicks-nat      : ∀ {v ps R} → FNatPicks v ps nzero R → FPicks nat v ps R
  fpicks-dat      : ∀ {d as c sp ps R} →
                    FCtorPicks (ctorsOf d) c sp ps R →
                    FPicks (dat d as) (con c sp) ps R
  fpicks-pair     : ∀ {A B x y a b ra rb e P} →
                    rawOf a ≡ just ra → rawOf b ≡ just rb →
                    lenEnv (x ∷ y ∷ []) (ra ∷ rb ∷ []) ≡ just e →
                    FPicks (pair A B) (tup a b) (fprod (pPair x y) P ∷ [])
                          (fsubstProc e P)
  fpicks-rec      : ∀ {fs bs row e P} →
                    OpensRec {fs} bs row e →
                    FPicks (rec fs) (rec row) (fprod (pRec bs) P ∷ [])
                          (fsubstProc e P)

data FSelects : Carrier → List FPArm → FProc → Set where
  fselects : ∀ {A orig ready u ps R} →
             Known {A} ready u → FPicks A u ps R →
             FSelects (car A orig ready) ps R

data FSelectsV {A : Ty} : ValExpr A → List FPArm → FProc → Set where
  fselectsV : ∀ {v u ps R} → Sync.Known v u → FPicks A u ps R →
              FSelectsV v ps R

mutual
  erase-fpicks : ∀ {A v ps R} → FPicks A v ps R →
                 Picks A v (eraseArms ps) (erase R)
  erase-fpicks fpicks-b0-bare = picks-b0-bare
  erase-fpicks fpicks-b0-named = picks-b0-named
  erase-fpicks fpicks-b1-bare = picks-b1-bare
  erase-fpicks fpicks-b1-named = picks-b1-named
  erase-fpicks (fpicks-nat n) = picks-nat (erase-fnat n)
  erase-fpicks (fpicks-dat k) = picks-dat (erase-fctor k)
  erase-fpicks (fpicks-pair {e = e} {P = P} ra rb en)
    rewrite erase-fsubst e P = picks-pair ra rb en
  erase-fpicks (fpicks-rec {e = e} {P = P} op)
    rewrite erase-fsubst e P = picks-rec op

  erase-fnat : ∀ {v ps i R} → FNatPicks v ps i R →
               NatPicks v (eraseArms ps) i (erase R)
  erase-fnat fnat-bare = nat-bare
  erase-fnat (fnat-named eq) = nat-named eq
  erase-fnat (fnat-suc n) = nat-suc (erase-fnat n)

  erase-fhit : ∀ {a c sp R} → FHit a c sp R →
               Hit (eraseArm a) c sp (erase R)
  erase-fhit fhit-bare = hit-bare
  erase-fhit (fhit-named {p = P} {e = e} eq sp en)
    rewrite erase-fsubst e P = hit-named eq sp en
  erase-fhit (fhit-fork {e = e} {R = R} eq sp en at pk)
    rewrite erase-fsubst e R = hit-fork eq sp en at (erase-fpicks pk)

  erase-fctor : ∀ {cs c sp ps R} → FCtorPicks cs c sp ps R →
                CtorPicks cs c sp (eraseArms ps) (erase R)
  erase-fctor (fcp-here eq h) = cp-here eq (erase-fhit h)
  erase-fctor (fcp-there eq k) = cp-there eq (erase-fctor k)

erase-fselects : ∀ {ca ps R} → FSelects ca ps R →
                 Selects ca (eraseArms ps) (erase R)
erase-fselects (fselects kn pk) = selects kn (erase-fpicks pk)

mutual
  arms-fpicks : ∀ {m A v ps R} → ArmsOkAs m ps → FPicks A v ps R → ArmsOk m R
  arms-fpicks (okAs-cons (okA-bare p) _) fpicks-b0-bare = p
  arms-fpicks (okAs-cons (okA-named p) _) fpicks-b0-named = p
  arms-fpicks (okAs-cons _ (okAs-cons (okA-bare p) _)) fpicks-b1-bare = p
  arms-fpicks (okAs-cons _ (okAs-cons (okA-named p) _)) fpicks-b1-named = p
  arms-fpicks ps (fpicks-nat n) = arms-fnat ps n
  arms-fpicks ps (fpicks-dat k) = arms-fctor ps k
  arms-fpicks (okAs-cons (okA-prod p) _) (fpicks-pair {e = e} {P = P} _ _ _) =
    arms-fsubst e P p
  arms-fpicks (okAs-cons (okA-prod p) _) (fpicks-rec {e = e} {P = P} _) =
    arms-fsubst e P p

  arms-fnat : ∀ {m v ps i R} → ArmsOkAs m ps → FNatPicks v ps i R → ArmsOk m R
  arms-fnat (okAs-cons (okA-bare p) _) fnat-bare = p
  arms-fnat (okAs-cons (okA-named p) _) (fnat-named _) = p
  arms-fnat (okAs-cons _ ps) (fnat-suc n) = arms-fnat ps n

  arms-fhit : ∀ {m a c sp R} → ArmsOkA m a → FHit a c sp R → ArmsOk m R
  arms-fhit (okA-bare p) fhit-bare = p
  arms-fhit (okA-named p) (fhit-named {p = P} {e = e} _ _ _) = arms-fsubst e P p
  arms-fhit (okA-fork ps) (fhit-fork {e = e} {R = R} _ _ _ _ pk) =
    arms-fsubst e R (arms-fpicks ps pk)

  arms-fctor : ∀ {m cs c sp ps R} → ArmsOkAs m ps → FCtorPicks cs c sp ps R →
               ArmsOk m R
  arms-fctor (okAs-cons a _) (fcp-here _ h) = arms-fhit a h
  arms-fctor (okAs-cons _ ps) (fcp-there _ k) = arms-fctor ps k

------------------------------------------------------------------------
-- Invert `Picks` on an erased arm list. The `FProc` is the arm the
-- value actually selects.
------------------------------------------------------------------------

mutual
  rearm : ∀ {A v ps R} (fps : List FPArm) → eraseArms fps ≡ ps →
          Picks A v ps R → Σ FProc (λ R′ → FPicks A v fps R′ × erase R′ ≡ R)
  rearm fps eq picks-b0-bare = rearm-b0 fps eq
  rearm fps eq picks-b0-named = rearm-b0n fps eq
  rearm fps eq picks-b1-bare = rearm-b1 fps eq
  rearm fps eq picks-b1-named = rearm-b1n fps eq
  rearm fps eq (picks-nat n) =
    let R′ , fn , er = rearm-nat fps eq n in R′ , fpicks-nat fn , er
  rearm fps eq (picks-dat k) =
    let R′ , fk , er = rearm-ctor fps eq k in R′ , fpicks-dat fk , er
  rearm fps eq (picks-pair ra rb en) = rearm-pair fps eq ra rb en
  rearm fps eq (picks-rec op) = rearm-rec fps eq op

  rearm-b0 : ∀ {P q} (fps : List FPArm) → eraseArms fps ≡ bare P ∷ q ∷ [] →
             Σ FProc (λ R → FPicks bit b0 fps R × erase R ≡ P)
  rearm-b0 [] ()
  rearm-b0 (_ ∷ []) ()
  rearm-b0 (_ ∷ _ ∷ _ ∷ _) ()
  rearm-b0 (fnamed _ _ _ ∷ _ ∷ []) ()
  rearm-b0 (fprod _ _ ∷ _ ∷ []) ()
  rearm-b0 (ffork _ _ _ _ ∷ _ ∷ []) ()
  rearm-b0 (fbare P′ ∷ _ ∷ []) refl = P′ , fpicks-b0-bare , refl

  rearm-b0n : ∀ {k P q} (fps : List FPArm) → eraseArms fps ≡ named k [] P ∷ q ∷ [] →
              Σ FProc (λ R → FPicks bit b0 fps R × erase R ≡ P)
  rearm-b0n [] ()
  rearm-b0n (_ ∷ []) ()
  rearm-b0n (_ ∷ _ ∷ _ ∷ _) ()
  rearm-b0n (fbare _ ∷ _ ∷ []) ()
  rearm-b0n (fprod _ _ ∷ _ ∷ []) ()
  rearm-b0n (ffork _ _ _ _ ∷ _ ∷ []) ()
  rearm-b0n (fnamed _ (_ ∷ _) _ ∷ _ ∷ []) ()
  rearm-b0n (fnamed _ [] P′ ∷ _ ∷ []) refl = P′ , fpicks-b0-named , refl

  rearm-b1 : ∀ {a P} (fps : List FPArm) → eraseArms fps ≡ a ∷ bare P ∷ [] →
             Σ FProc (λ R → FPicks bit b1 fps R × erase R ≡ P)
  rearm-b1 [] ()
  rearm-b1 (_ ∷ []) ()
  rearm-b1 (_ ∷ _ ∷ _ ∷ _) ()
  rearm-b1 (_ ∷ fnamed _ _ _ ∷ []) ()
  rearm-b1 (_ ∷ fprod _ _ ∷ []) ()
  rearm-b1 (_ ∷ ffork _ _ _ _ ∷ []) ()
  rearm-b1 (_ ∷ fbare P′ ∷ []) refl = P′ , fpicks-b1-bare , refl

  rearm-b1n : ∀ {a k P} (fps : List FPArm) → eraseArms fps ≡ a ∷ named k [] P ∷ [] →
              Σ FProc (λ R → FPicks bit b1 fps R × erase R ≡ P)
  rearm-b1n [] ()
  rearm-b1n (_ ∷ []) ()
  rearm-b1n (_ ∷ _ ∷ _ ∷ _) ()
  rearm-b1n (_ ∷ fbare _ ∷ []) ()
  rearm-b1n (_ ∷ fprod _ _ ∷ []) ()
  rearm-b1n (_ ∷ ffork _ _ _ _ ∷ []) ()
  rearm-b1n (_ ∷ fnamed _ (_ ∷ _) _ ∷ []) ()
  rearm-b1n (_ ∷ fnamed _ [] P′ ∷ []) refl = P′ , fpicks-b1-named , refl

  rearm-nat : ∀ {v i R ps} (fps : List FPArm) → eraseArms fps ≡ ps → NatPicks v ps i R →
              Σ FProc (λ R′ → FNatPicks v fps i R′ × erase R′ ≡ R)
  rearm-nat [] () nat-bare
  rearm-nat (fnamed _ _ _ ∷ _) () nat-bare
  rearm-nat (fprod _ _ ∷ _) () nat-bare
  rearm-nat (ffork _ _ _ _ ∷ _) () nat-bare
  rearm-nat (fbare P′ ∷ _) refl nat-bare = P′ , fnat-bare , refl
  rearm-nat [] () (nat-named _)
  rearm-nat (fbare _ ∷ _) () (nat-named _)
  rearm-nat (fprod _ _ ∷ _) () (nat-named _)
  rearm-nat (ffork _ _ _ _ ∷ _) () (nat-named _)
  rearm-nat (fnamed _ (_ ∷ _) _ ∷ _) () (nat-named _)
  rearm-nat (fnamed _ [] P′ ∷ _) refl (nat-named eq) = P′ , fnat-named eq , refl
  rearm-nat [] () (nat-suc _)
  rearm-nat (_ ∷ rest) refl (nat-suc n) with rearm-nat rest refl n
  ... | R′ , n′ , er = R′ , fnat-suc n′ , er

  rearm-hit : ∀ {c sp R} (fa : FPArm) {a} → eraseArm fa ≡ a → Hit a c sp R →
              Σ FProc (λ R′ → FHit fa c sp R′ × erase R′ ≡ R)
  rearm-hit (fnamed _ _ _) () hit-bare
  rearm-hit (fprod _ _) () hit-bare
  rearm-hit (ffork _ _ _ _) () hit-bare
  rearm-hit (fbare P′) refl hit-bare = P′ , fhit-bare , refl
  rearm-hit (fbare _) () (hit-named _ _ _)
  rearm-hit (fprod _ _) () (hit-named _ _ _)
  rearm-hit (ffork _ _ _ _) () (hit-named _ _ _)
  rearm-hit (fnamed _ _ p) refl (hit-named {e = e} eq sp en) =
    fsubstProc e p , fhit-named eq sp en , erase-fsubst e p
  rearm-hit (fbare _) () (hit-fork _ _ _ _ _)
  rearm-hit (fnamed _ _ _) () (hit-fork _ _ _ _ _)
  rearm-hit (fprod _ _) () (hit-fork _ _ _ _ _)
  rearm-hit (ffork _ _ _ qs) refl (hit-fork {e = e} eq sp en at pk)
    with rearm qs refl pk
  ... | R′ , fpk , er =
    fsubstProc e R′ , fhit-fork eq sp en at fpk ,
    trans (erase-fsubst e R′) (cong (substProc e) er)

  rearm-ctor : ∀ {cs c sp R ps} (fps : List FPArm) → eraseArms fps ≡ ps →
               CtorPicks cs c sp ps R →
               Σ FProc (λ R′ → FCtorPicks cs c sp fps R′ × erase R′ ≡ R)
  rearm-ctor [] () (cp-here _ _)
  rearm-ctor [] () (cp-there _ _)
  rearm-ctor (fa ∷ _) refl (cp-here eq h) with rearm-hit fa refl h
  ... | R′ , fh , er = R′ , fcp-here eq fh , er
  rearm-ctor (_ ∷ rest) refl (cp-there eq k) with rearm-ctor rest refl k
  ... | R′ , fk , er = R′ , fcp-there eq fk , er

  rearm-pair : ∀ {A B x y a b ra rb e P} (fps : List FPArm) →
               eraseArms fps ≡ prod (pPair x y) P ∷ [] →
               rawOf a ≡ just ra → rawOf b ≡ just rb →
               lenEnv (x ∷ y ∷ []) (ra ∷ rb ∷ []) ≡ just e →
               Σ FProc (λ R → FPicks (pair A B) (tup a b) fps R ×
                              erase R ≡ substProc e P)
  rearm-pair [] () _ _ _
  rearm-pair (_ ∷ _ ∷ _) () _ _ _
  rearm-pair (fbare _ ∷ []) () _ _ _
  rearm-pair (fnamed _ _ _ ∷ []) () _ _ _
  rearm-pair (ffork _ _ _ _ ∷ []) () _ _ _
  rearm-pair (fprod (pRec _) _ ∷ []) () _ _ _
  rearm-pair {e = e} (fprod (pPair _ _) P′ ∷ []) refl ra rb en =
    fsubstProc e P′ , fpicks-pair ra rb en , erase-fsubst e P′

  rearm-rec : ∀ {fs bs row e P} (fps : List FPArm) →
              eraseArms fps ≡ prod (pRec bs) P ∷ [] →
              OpensRec {fs} bs row e →
              Σ FProc (λ R → FPicks (rec fs) (rec row) fps R ×
                             erase R ≡ substProc e P)
  rearm-rec [] () _
  rearm-rec (_ ∷ _ ∷ _) () _
  rearm-rec (fbare _ ∷ []) () _
  rearm-rec (fnamed _ _ _ ∷ []) () _
  rearm-rec (ffork _ _ _ _ ∷ []) () _
  rearm-rec (fprod (pPair _ _) _ ∷ []) () _
  rearm-rec {e = e} (fprod (pRec _) P′ ∷ []) refl op =
    fsubstProc e P′ , fpicks-rec op , erase-fsubst e P′

------------------------------------------------------------------------
-- `Meet` has its own copy of `Picks`. One bridge each way, so `rearm`
-- stays on `AsyncStep`.
------------------------------------------------------------------------

mutual
  fromS-at : ∀ {y xs sp A v} → Sync.AtField y xs sp A v → AtField y xs sp A v
  fromS-at (Sync.at-here eq) = at-here eq
  fromS-at (Sync.at-there np q) = at-there np (fromS-at q)

  fromS-open : ∀ {fs bs row e} → Sync.OpensRec {fs} bs row e → OpensRec bs row e
  fromS-open Sync.op-nil = op-nil
  fromS-open (Sync.op-cell n≡m rv ih) = op-cell n≡m rv (fromS-open ih)

  fromS-nat : ∀ {v ps i R} → Sync.NatPicks v ps i R → NatPicks v ps i R
  fromS-nat Sync.nat-bare = nat-bare
  fromS-nat (Sync.nat-named eq) = nat-named eq
  fromS-nat (Sync.nat-suc n) = nat-suc (fromS-nat n)

  fromS-hit : ∀ {a c sp R} → Sync.Hit a c sp R → Hit a c sp R
  fromS-hit Sync.hit-bare = hit-bare
  fromS-hit (Sync.hit-named eq sp en) = hit-named eq sp en
  fromS-hit (Sync.hit-fork eq sp en at pk) =
    hit-fork eq sp en (fromS-at at) (fromS-picks pk)

  fromS-ctor : ∀ {cs c sp ps R} → Sync.CtorPicks cs c sp ps R → CtorPicks cs c sp ps R
  fromS-ctor (Sync.cp-here eq h) = cp-here eq (fromS-hit h)
  fromS-ctor (Sync.cp-there eq k) = cp-there eq (fromS-ctor k)

  fromS-picks : ∀ {A v ps R} → Sync.Picks A v ps R → Picks A v ps R
  fromS-picks Sync.picks-b0-bare = picks-b0-bare
  fromS-picks Sync.picks-b0-named = picks-b0-named
  fromS-picks Sync.picks-b1-bare = picks-b1-bare
  fromS-picks Sync.picks-b1-named = picks-b1-named
  fromS-picks (Sync.picks-nat n) = picks-nat (fromS-nat n)
  fromS-picks (Sync.picks-dat k) = picks-dat (fromS-ctor k)
  fromS-picks (Sync.picks-pair ra rb en) = picks-pair ra rb en
  fromS-picks (Sync.picks-rec op) = picks-rec (fromS-open op)

mutual
  toS-at : ∀ {y xs sp A v} → AtField y xs sp A v → Sync.AtField y xs sp A v
  toS-at (at-here eq) = Sync.at-here eq
  toS-at (at-there np q) = Sync.at-there np (toS-at q)

  toS-open : ∀ {fs bs row e} → OpensRec {fs} bs row e → Sync.OpensRec bs row e
  toS-open op-nil = Sync.op-nil
  toS-open (op-cell n≡m rv ih) = Sync.op-cell n≡m rv (toS-open ih)

  toS-nat : ∀ {v ps i R} → NatPicks v ps i R → Sync.NatPicks v ps i R
  toS-nat nat-bare = Sync.nat-bare
  toS-nat (nat-named eq) = Sync.nat-named eq
  toS-nat (nat-suc n) = Sync.nat-suc (toS-nat n)

  toS-hit : ∀ {a c sp R} → Hit a c sp R → Sync.Hit a c sp R
  toS-hit hit-bare = Sync.hit-bare
  toS-hit (hit-named eq sp en) = Sync.hit-named eq sp en
  toS-hit (hit-fork eq sp en at pk) =
    Sync.hit-fork eq sp en (toS-at at) (toS-picks pk)

  toS-ctor : ∀ {cs c sp ps R} → CtorPicks cs c sp ps R → Sync.CtorPicks cs c sp ps R
  toS-ctor (cp-here eq h) = Sync.cp-here eq (toS-hit h)
  toS-ctor (cp-there eq k) = Sync.cp-there eq (toS-ctor k)

  toS-picks : ∀ {A v ps R} → Picks A v ps R → Sync.Picks A v ps R
  toS-picks picks-b0-bare = Sync.picks-b0-bare
  toS-picks picks-b0-named = Sync.picks-b0-named
  toS-picks picks-b1-bare = Sync.picks-b1-bare
  toS-picks picks-b1-named = Sync.picks-b1-named
  toS-picks (picks-nat n) = Sync.picks-nat (toS-nat n)
  toS-picks (picks-dat k) = Sync.picks-dat (toS-ctor k)
  toS-picks (picks-pair ra rb en) = Sync.picks-pair ra rb en
  toS-picks (picks-rec op) = Sync.picks-rec (toS-open op)

toS-selectsV : ∀ {A} {v : ValExpr A} {ps R} → FSelectsV v ps R →
               Sync.Selects v (eraseArms ps) (erase R)
toS-selectsV (fselectsV kn pk) = Sync.selects kn (toS-picks (erase-fpicks pk))

------------------------------------------------------------------------
-- Inversion of `erase`. The continuation is the subterm.
------------------------------------------------------------------------

fromPut : ∀ {A} {v : ValExpr A} {Q} (P : FProc) → erase P ≡ put A v Q →
          Σ FProc (λ P′ → P ≡ fput A v P′ × erase P′ ≡ Q)
fromPut (fput _ _ P′) refl = P′ , refl , refl
fromPut fdone ()
fromPut fstop ()
fromPut (fget _ _ _ _) ()
fromPut (fpick0 _) ()
fromPut (fpick1 _) ()
fromPut (fcover _ _ _) ()
fromPut (figet _ _ _ _) ()
fromPut (fmget _ _ _ _) ()

fromGet : ∀ {A x Q} (P : FProc) → erase P ≡ get A x Q →
          Σ (Maybe FProc) (λ arm → Σ FProc (λ P′ →
            P ≡ fget A x P′ arm × erase P′ ≡ Q))
fromGet (fget _ _ P′ arm) refl = arm , P′ , refl , refl
fromGet fdone ()
fromGet fstop ()
fromGet (fput _ _ _) ()
fromGet (fpick0 _) ()
fromGet (fpick1 _) ()
fromGet (fcover _ _ _) ()
fromGet (figet _ _ _ _) ()
fromGet (fmget _ _ _ _) ()

fromPick0 : ∀ {Q} (P : FProc) → erase P ≡ pick0 Q →
            Σ FProc (λ P′ → P ≡ fpick0 P′ × erase P′ ≡ Q)
fromPick0 (fpick0 P′) refl = P′ , refl , refl
fromPick0 fdone ()
fromPick0 fstop ()
fromPick0 (fput _ _ _) ()
fromPick0 (fpick1 _) ()
fromPick0 (fget _ _ _ _) ()
fromPick0 (fcover _ _ _) ()
fromPick0 (figet _ _ _ _) ()
fromPick0 (fmget _ _ _ _) ()

fromPick1 : ∀ {Q} (P : FProc) → erase P ≡ pick1 Q →
            Σ FProc (λ P′ → P ≡ fpick1 P′ × erase P′ ≡ Q)
fromPick1 (fpick1 P′) refl = P′ , refl , refl
fromPick1 fdone ()
fromPick1 fstop ()
fromPick1 (fput _ _ _) ()
fromPick1 (fpick0 _) ()
fromPick1 (fget _ _ _ _) ()
fromPick1 (fcover _ _ _) ()
fromPick1 (figet _ _ _ _) ()
fromPick1 (fmget _ _ _ _) ()

fromCover : ∀ {Q R} (P : FProc) → erase P ≡ cover Q R →
            Σ (Maybe FProc) (λ arm → Σ FProc (λ P′ → Σ FProc (λ R′ →
              P ≡ fcover P′ R′ arm × erase P′ ≡ Q × erase R′ ≡ R)))
fromCover (fcover P′ R′ arm) refl = arm , P′ , R′ , refl , refl , refl
fromCover fdone ()
fromCover fstop ()
fromCover (fput _ _ _) ()
fromCover (fpick0 _) ()
fromCover (fpick1 _) ()
fromCover (fget _ _ _ _) ()
fromCover (figet _ _ _ _) ()
fromCover (fmget _ _ _ _) ()

fromIget : ∀ {x Q R} (P : FProc) → erase P ≡ iget x Q R →
           Σ (Maybe FProc) (λ arm → Σ FProc (λ P′ → Σ FProc (λ R′ →
             P ≡ figet x P′ R′ arm × erase P′ ≡ Q × erase R′ ≡ R)))
fromIget (figet _ P′ R′ arm) refl = arm , P′ , R′ , refl , refl , refl
fromIget fdone ()
fromIget fstop ()
fromIget (fput _ _ _) ()
fromIget (fpick0 _) ()
fromIget (fpick1 _) ()
fromIget (fget _ _ _ _) ()
fromIget (fcover _ _ _) ()
fromIget (fmget _ _ _ _) ()

fromMget : ∀ {A x ps} (P : FProc) → erase P ≡ mget A x ps →
           Σ (List FPArm) (λ fps → Σ (Maybe FProc) (λ mf →
             P ≡ fmget A x fps mf × eraseArms fps ≡ ps))
fromMget (fmget _ _ fps mf) refl = fps , mf , refl , refl
fromMget fdone ()
fromMget fstop ()
fromMget (fput _ _ _) ()
fromMget (fpick0 _) ()
fromMget (fpick1 _) ()
fromMget (fget _ _ _ _) ()
fromMget (fcover _ _ _) ()
fromMget (figet _ _ _ _) ()

fromDone : ∀ P → erase P ≡ done → P ≡ fdone
fromDone fdone refl = refl
fromDone fstop ()
fromDone (fput _ _ _) ()
fromDone (fget _ _ _ _) ()
fromDone (fpick0 _) ()
fromDone (fpick1 _) ()
fromDone (fcover _ _ _) ()
fromDone (figet _ _ _ _) ()
fromDone (fmget _ _ _ _) ()

fromStop : ∀ P → erase P ≡ stop → P ≡ fstop
fromStop fstop refl = refl
fromStop fdone ()
fromStop (fput _ _ _) ()
fromStop (fget _ _ _ _) ()
fromStop (fpick0 _) ()
fromStop (fpick1 _) ()
fromStop (fcover _ _ _) ()
fromStop (figet _ _ _ _) ()
fromStop (fmget _ _ _ _) ()

armsAt : ∀ {m P Q} → P ≡ Q → ArmsOk m P → ArmsOk m Q
armsAt refl p = p

body-put : ∀ {m A v P} → ArmsOk m (fput A v P) → ArmsOk m P
body-put (ok-put p) = p

body-pick0 : ∀ {m P} → ArmsOk m (fpick0 P) → ArmsOk m P
body-pick0 (ok-pick0 p) = p

body-pick1 : ∀ {m P} → ArmsOk m (fpick1 P) → ArmsOk m P
body-pick1 (ok-pick1 p) = p

body-get : ∀ {m A x P arm} → ArmsOk m (fget A x P arm) → ArmsOk m P
body-get (ok-get-no p) = p
body-get (ok-get-yes p _) = p

body-cover : ∀ {m P Q arm} → ArmsOk m (fcover P Q arm) → ArmsOk m P × ArmsOk m Q
body-cover (ok-cover-no p q) = p , q
body-cover (ok-cover-yes p q _) = p , q

body-iget : ∀ {m x P Q arm} → ArmsOk m (figet x P Q arm) → ArmsOk m P × ArmsOk m Q
body-iget (ok-iget-no p q) = p , q
body-iget (ok-iget-yes p q _) = p , q

mget-arms : ∀ {m A x ps mf} → ArmsOk m (fmget A x ps mf) → ArmsOkAs m ps
mget-arms (ok-mget-no ps) = ps
mget-arms (ok-mget-yes ps _) = ps

arm-get : ∀ {m A x P F} → m ≡ true → ArmsOk m (fget A x P (just F)) → ArmsOk m F
arm-get refl (ok-get-yes _ f) = f

arm-cover : ∀ {m P Q F} → m ≡ true → ArmsOk m (fcover P Q (just F)) → ArmsOk m F
arm-cover refl (ok-cover-yes _ _ f) = f

arm-iget : ∀ {m x P Q F} → m ≡ true → ArmsOk m (figet x P Q (just F)) → ArmsOk m F
arm-iget refl (ok-iget-yes _ _ f) = f

arm-mget : ∀ {m A x ps F} → m ≡ true → ArmsOk m (fmget A x ps (just F)) → ArmsOk m F
arm-mget refl (ok-mget-yes _ f) = f

armsTrue : ∀ {m P} → m ≡ true → ArmsOk m P → ArmsOk true P
armsTrue refl p = p

------------------------------------------------------------------------
-- Buffered crash configurations.
------------------------------------------------------------------------

module AsyncHalf where

  record FConf : Set where
    constructor mkF
    field
      cap : ℕ
      lp rp : FProc
      l2r r2l : List Msg
      lv rv : VEnv
      σ τ : Idx
      mL mR : Bool
      deadL deadR : Bool

  open FConf

  -- A dead party counts as halted. The process text is irrelevant.
  stopped : Bool → FProc → Bool
  stopped true _ = true
  stopped false P = fhalt P

  stopped-yes : ∀ {b P} → b ≡ true → stopped b P ≡ true
  stopped-yes refl = refl

  stop-halt : ∀ {b P} → b ≡ false → halt (erase P) ≡ true → stopped b P ≡ true
  stop-halt {P = P} refl hp rewrite sym (fhalt-erase P) = hp

  eraseC : FConf → Conf
  eraseC c = mk (cap c) (erase (lp c)) (erase (rp c))
                (l2r c) (r2l c) (lv c) (rv c) (σ c) (τ c)

  initF : ℕ → Bool → Bool → FProc → FProc → FConf
  initF k mL₀ mR₀ P Q =
    mkF k P Q [] [] [] [] none none mL₀ mR₀ false false

  fenqL : FConf → FProc → Msg → FConf
  fenqL c P m = record c { lp = P ; l2r = snoc (l2r c) m }

  fenqR : FConf → FProc → Msg → FConf
  fenqR c P m = record c { rp = P ; r2l = snoc (r2l c) m }

  fdeqL : FConf → String → FProc → List Msg → Carrier → Idx → FConf
  fdeqL c x P rest ca σ′ =
    record c { lp = P ; r2l = rest ; lv = bindV x ca (lv c) ; σ = σ′ }

  fdeqR : FConf → String → FProc → List Msg → Carrier → Idx → FConf
  fdeqR c x P rest ca τ′ =
    record c { rp = P ; l2r = rest ; rv = bindV x ca (rv c) ; τ = τ′ }

  -- Named so a `with` on a dead flag does not rewrite the copied
  -- field inside the target. An inline record update does.
  fcovL : FConf → FProc → List Msg → FConf
  fcovL c P rest = record c { lp = P ; r2l = rest }

  fcovR : FConf → FProc → List Msg → FConf
  fcovR c P rest = record c { rp = P ; l2r = rest }

  -- Live sends require the peer alive. A dead peer uses the consumed
  -- rules below, which do not ask `Sendable`: the failure arm is not
  -- `fits`-checked. `drop-l2r` and `drop-r2l` are drop-in when the
  -- sender is dead and drop-out when the receiver is dead.
  data _⇝_ : FConf → FConf → Set where
    put-l : ∀ {c A} {v : ValExpr A} {P B w} →
            lp c ≡ fput A v P →
            deadL c ≡ false → deadR c ≡ false →
            length (l2r c) < cap c →
            Sendable v → Inst (σ c) A B → Prepared (lv c) v w →
            c ⇝ fenqL c P (pay B (car A v w))
    put-r : ∀ {c A} {v : ValExpr A} {P B w} →
            rp c ≡ fput A v P →
            deadR c ≡ false → deadL c ≡ false →
            length (r2l c) < cap c →
            Sendable v → Inst (τ c) A B → Prepared (rv c) v w →
            c ⇝ fenqR c P (pay B (car A v w))

    pick0-l : ∀ {c P} → lp c ≡ fpick0 P →
              deadL c ≡ false → deadR c ≡ false →
              length (l2r c) < cap c →
              c ⇝ fenqL c P (lab false)
    pick1-l : ∀ {c P} → lp c ≡ fpick1 P →
              deadL c ≡ false → deadR c ≡ false →
              length (l2r c) < cap c →
              c ⇝ fenqL c P (lab true)
    pick0-r : ∀ {c P} → rp c ≡ fpick0 P →
              deadR c ≡ false → deadL c ≡ false →
              length (r2l c) < cap c →
              c ⇝ fenqR c P (lab false)
    pick1-r : ∀ {c P} → rp c ≡ fpick1 P →
              deadR c ≡ false → deadL c ≡ false →
              length (r2l c) < cap c →
              c ⇝ fenqR c P (lab true)

    get-l : ∀ {c A x P arm rest ca B σ′} →
            lp c ≡ fget A x P arm → deadL c ≡ false →
            r2l c ≡ pay B ca ∷ rest →
            Inst (σ c) A B → Extends x ca (σ c) σ′ →
            c ⇝ fdeqL c x P rest ca σ′
    get-r : ∀ {c A x P arm rest ca B τ′} →
            rp c ≡ fget A x P arm → deadR c ≡ false →
            l2r c ≡ pay B ca ∷ rest →
            Inst (τ c) A B → Extends x ca (τ c) τ′ →
            c ⇝ fdeqR c x P rest ca τ′

    cover0-l : ∀ {c P Q arm rest} →
               lp c ≡ fcover P Q arm → deadL c ≡ false →
               r2l c ≡ lab false ∷ rest →
               c ⇝ fcovL c P rest
    cover1-l : ∀ {c P Q arm rest} →
               lp c ≡ fcover P Q arm → deadL c ≡ false →
               r2l c ≡ lab true ∷ rest →
               c ⇝ fcovL c Q rest
    cover0-r : ∀ {c P Q arm rest} →
               rp c ≡ fcover P Q arm → deadR c ≡ false →
               l2r c ≡ lab false ∷ rest →
               c ⇝ fcovR c P rest
    cover1-r : ∀ {c P Q arm rest} →
               rp c ≡ fcover P Q arm → deadR c ≡ false →
               l2r c ≡ lab true ∷ rest →
               c ⇝ fcovR c Q rest

    iget0-l : ∀ {c x P Q arm rest ca σ′} →
              lp c ≡ figet x P Q arm → deadL c ≡ false →
              r2l c ≡ pay bit ca ∷ rest →
              BitOf ca b0 → Extends x ca (σ c) σ′ →
              c ⇝ fdeqL c x P rest ca σ′
    iget1-l : ∀ {c x P Q arm rest ca σ′} →
              lp c ≡ figet x P Q arm → deadL c ≡ false →
              r2l c ≡ pay bit ca ∷ rest →
              BitOf ca b1 → Extends x ca (σ c) σ′ →
              c ⇝ fdeqL c x Q rest ca σ′
    iget0-r : ∀ {c x P Q arm rest ca τ′} →
              rp c ≡ figet x P Q arm → deadR c ≡ false →
              l2r c ≡ pay bit ca ∷ rest →
              BitOf ca b0 → Extends x ca (τ c) τ′ →
              c ⇝ fdeqR c x P rest ca τ′
    iget1-r : ∀ {c x P Q arm rest ca τ′} →
              rp c ≡ figet x P Q arm → deadR c ≡ false →
              l2r c ≡ pay bit ca ∷ rest →
              BitOf ca b1 → Extends x ca (τ c) τ′ →
              c ⇝ fdeqR c x Q rest ca τ′

    mget-l : ∀ {c A x ps mf R rest ca B σ′} →
             lp c ≡ fmget A x ps mf → deadL c ≡ false →
             r2l c ≡ pay B ca ∷ rest →
             Inst (σ c) A B → FSelects ca ps R → Extends x ca (σ c) σ′ →
             c ⇝ fdeqL c x R rest ca σ′
    mget-r : ∀ {c A x ps mf R rest ca B τ′} →
             rp c ≡ fmget A x ps mf → deadR c ≡ false →
             l2r c ≡ pay B ca ∷ rest →
             Inst (τ c) A B → FSelects ca ps R → Extends x ca (τ c) τ′ →
             c ⇝ fdeqR c x R rest ca τ′

    crash-l : ∀ {c} → deadL c ≡ false → mL c ≡ true → fhalt (lp c) ≡ false →
              c ⇝ record c { deadL = true }
    crash-r : ∀ {c} → deadR c ≡ false → mR c ≡ true → fhalt (rp c) ≡ false →
              c ⇝ record c { deadR = true }

    drop-l2r : ∀ {c m rest} → l2r c ≡ m ∷ rest →
               (deadL c ≡ true ⊎ deadR c ≡ true) →
               c ⇝ record c { l2r = rest }
    drop-r2l : ∀ {c m rest} → r2l c ≡ m ∷ rest →
               (deadL c ≡ true ⊎ deadR c ≡ true) →
               c ⇝ record c { r2l = rest }

    putL-gone : ∀ {c A v P} → lp c ≡ fput A v P →
                deadL c ≡ false → deadR c ≡ true →
                c ⇝ record c { lp = P }
    putR-gone : ∀ {c A v P} → rp c ≡ fput A v P →
                deadR c ≡ false → deadL c ≡ true →
                c ⇝ record c { rp = P }
    pick0L-gone : ∀ {c P} → lp c ≡ fpick0 P →
                  deadL c ≡ false → deadR c ≡ true →
                  c ⇝ record c { lp = P }
    pick1L-gone : ∀ {c P} → lp c ≡ fpick1 P →
                  deadL c ≡ false → deadR c ≡ true →
                  c ⇝ record c { lp = P }
    pick0R-gone : ∀ {c P} → rp c ≡ fpick0 P →
                  deadR c ≡ false → deadL c ≡ true →
                  c ⇝ record c { rp = P }
    pick1R-gone : ∀ {c P} → rp c ≡ fpick1 P →
                  deadR c ≡ false → deadL c ≡ true →
                  c ⇝ record c { rp = P }

    failL-get : ∀ {c A x P F} → lp c ≡ fget A x P (just F) →
                deadL c ≡ false → deadR c ≡ true → r2l c ≡ [] →
                c ⇝ record c { lp = F }
    failR-get : ∀ {c A x P F} → rp c ≡ fget A x P (just F) →
                deadR c ≡ false → deadL c ≡ true → l2r c ≡ [] →
                c ⇝ record c { rp = F }
    failL-cover : ∀ {c P Q F} → lp c ≡ fcover P Q (just F) →
                  deadL c ≡ false → deadR c ≡ true → r2l c ≡ [] →
                  c ⇝ record c { lp = F }
    failR-cover : ∀ {c P Q F} → rp c ≡ fcover P Q (just F) →
                  deadR c ≡ false → deadL c ≡ true → l2r c ≡ [] →
                  c ⇝ record c { rp = F }
    failL-iget : ∀ {c x P Q F} → lp c ≡ figet x P Q (just F) →
                 deadL c ≡ false → deadR c ≡ true → r2l c ≡ [] →
                 c ⇝ record c { lp = F }
    failR-iget : ∀ {c x P Q F} → rp c ≡ figet x P Q (just F) →
                 deadR c ≡ false → deadL c ≡ true → l2r c ≡ [] →
                 c ⇝ record c { rp = F }
    failL-mget : ∀ {c A x ps F} → lp c ≡ fmget A x ps (just F) →
                 deadL c ≡ false → deadR c ≡ true → r2l c ≡ [] →
                 c ⇝ record c { lp = F }
    failR-mget : ∀ {c A x ps F} → rp c ≡ fmget A x ps (just F) →
                 deadR c ≡ false → deadL c ≡ true → l2r c ≡ [] →
                 c ⇝ record c { rp = F }

  data FinalF (c : FConf) : Set where
    mkFinalF : l2r c ≡ [] → r2l c ≡ [] →
               stopped (deadL c) (lp c) ≡ true →
               stopped (deadR c) (rp c) ≡ true →
               FinalF c

  data ReachF (c : FConf) : FConf → Set where
    ρhere  : ReachF c c
    ρthere : ∀ {e d} → c ⇝ e → ReachF e d → ReachF c d

  StuckF : FConf → Set
  StuckF c = ¬ FinalF c × (∀ e → ¬ (c ⇝ e))

  seen : ∀ {c e} → c ⇝ e → Σ FConf (λ d → c ⇝ d)
  seen {e = e} st = e , st

  -- `live` is the crash-free safety of the erasure. It is vacuous
  -- once either party is dead.
  record OkF (c : FConf) : Set where
    field
      armsL : ArmsOk (mR c) (lp c)
      armsR : ArmsOk (mL c) (rp c)
      markL : deadL c ≡ true → mL c ≡ true
      markR : deadR c ≡ true → mR c ≡ true
      live  : deadL c ≡ false → deadR c ≡ false → Safe (eraseC c)

  -- `d` is explicit. `eraseC` does not invert, so the target
  -- configuration is not solved from the erased step alone.
  liveDead : (d : FConf) → deadL d ≡ true ⊎ deadR d ≡ true →
             deadL d ≡ false → deadR d ≡ false → Safe (eraseC d)
  liveDead _ (inj₁ eq) p _ = ⊥-elim (true≢false (trans (sym eq) p))
  liveDead _ (inj₂ eq) _ q = ⊥-elim (true≢false (trans (sym eq) q))

  liveStep : ∀ {c} (d : FConf) (ok : OkF c) (eL : deadL c ≡ false) (eR : deadR c ≡ false) →
             eraseC c ↦ eraseC d →
             deadL d ≡ false → deadR d ≡ false → Safe (eraseC d)
  liveStep _ ok eL eR st _ _ =
    step-safe (OkF.live ok eL eR) (explore-complete (OkF.live ok eL eR) st)

  -- Marks and dead flags are unchanged on every step except a
  -- crash. The four `refl`s are those equalities. A crash builds
  -- its own `OkF` and does not call `keep`.
  keep : ∀ {c e} →
         mL e ≡ mL c → mR e ≡ mR c →
         deadL e ≡ deadL c → deadR e ≡ deadR c →
         (ok : OkF c) →
         ArmsOk (mR e) (lp e) → ArmsOk (mL e) (rp e) →
         (deadL e ≡ false → deadR e ≡ false → Safe (eraseC e)) →
         OkF e
  keep {e = tgt} refl refl refl refl ok aL aR lv = record
    { armsL = aL
    ; armsR = aR
    ; markL = OkF.markL ok
    ; markR = OkF.markR ok
    ; live = lv
    }

  -- The erasure of a queue step is the crash-free step. These are
  -- definitional, so `liveStep` can take the raw `_↦_` constructor.
  fenqL≡ : ∀ c P m → enqL (eraseC c) (erase P) m ≡ eraseC (fenqL c P m)
  fenqL≡ c P m = refl

  fenqR≡ : ∀ c P m → enqR (eraseC c) (erase P) m ≡ eraseC (fenqR c P m)
  fenqR≡ c P m = refl

  fdeqL≡ : ∀ c x P rest ca σ′ →
           deqL (eraseC c) x (erase P) rest ca σ′ ≡ eraseC (fdeqL c x P rest ca σ′)
  fdeqL≡ c x P rest ca σ′ = refl

  fdeqR≡ : ∀ c x P rest ca τ′ →
           deqR (eraseC c) x (erase P) rest ca τ′ ≡ eraseC (fdeqR c x P rest ca τ′)
  fdeqR≡ c x P rest ca τ′ = refl

  fcovL≡ : ∀ c P rest →
           afterCovL (eraseC c) (erase P) rest ≡
           eraseC (fcovL c P rest)
  fcovL≡ c P rest = refl

  fcovR≡ : ∀ c P rest →
           afterCovR (eraseC c) (erase P) rest ≡
           eraseC (fcovR c P rest)
  fcovR≡ c P rest = refl

  preserve : ∀ {c e} → OkF c → c ⇝ e → OkF e
  preserve {e = tgt} ok (put-l {P = P} eq eL eR room snd i pr) =
    keep {e = tgt} refl refl refl refl ok (body-put (armsAt eq (OkF.armsL ok))) (OkF.armsR ok)
      (liveStep tgt ok eL eR (put-l (cong erase eq) room snd i pr))
  preserve {e = tgt} ok (put-r {P = P} eq eR eL room snd i pr) =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok) (body-put (armsAt eq (OkF.armsR ok)))
      (liveStep tgt ok eL eR (put-r (cong erase eq) room snd i pr))
  preserve {e = tgt} ok (pick0-l {P = P} eq eL eR room) =
    keep {e = tgt} refl refl refl refl ok (body-pick0 (armsAt eq (OkF.armsL ok))) (OkF.armsR ok)
      (liveStep tgt ok eL eR (pick0-l (cong erase eq) room))
  preserve {e = tgt} ok (pick1-l {P = P} eq eL eR room) =
    keep {e = tgt} refl refl refl refl ok (body-pick1 (armsAt eq (OkF.armsL ok))) (OkF.armsR ok)
      (liveStep tgt ok eL eR (pick1-l (cong erase eq) room))
  preserve {e = tgt} ok (pick0-r {P = P} eq eR eL room) =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok) (body-pick0 (armsAt eq (OkF.armsR ok)))
      (liveStep tgt ok eL eR (pick0-r (cong erase eq) room))
  preserve {e = tgt} ok (pick1-r {P = P} eq eR eL room) =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok) (body-pick1 (armsAt eq (OkF.armsR ok)))
      (liveStep tgt ok eL eR (pick1-r (cong erase eq) room))

  preserve {c} {e = tgt} ok (get-l {P = P} eq eL q i ex) with deadR c in eR
  ... | true =
    keep {e = tgt} refl refl refl refl ok (body-get (armsAt eq (OkF.armsL ok))) (OkF.armsR ok)
      (liveDead tgt (inj₂ eR))
  ... | false =
    keep {e = tgt} refl refl refl refl ok (body-get (armsAt eq (OkF.armsL ok))) (OkF.armsR ok)
      (liveStep tgt ok eL eR (get-l (cong erase eq) q i ex))
  preserve {c} {e = tgt} ok (get-r {P = P} eq eR q i ex) with deadL c in eL
  ... | true =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok) (body-get (armsAt eq (OkF.armsR ok)))
      (liveDead tgt (inj₁ eL))
  ... | false =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok) (body-get (armsAt eq (OkF.armsR ok)))
      (liveStep tgt ok eL eR (get-r (cong erase eq) q i ex))

  preserve {c} {e = tgt} ok (cover0-l eq eL q) with deadR c in eR
  ... | true =
    keep {e = tgt} refl refl refl refl ok (proj₁ (body-cover (armsAt eq (OkF.armsL ok)))) (OkF.armsR ok)
      (liveDead tgt (inj₂ eR))
  ... | false =
    keep {e = tgt} refl refl refl refl ok (proj₁ (body-cover (armsAt eq (OkF.armsL ok)))) (OkF.armsR ok)
      (liveStep tgt ok eL eR (cover0-l (cong erase eq) q))
  preserve {c} {e = tgt} ok (cover1-l eq eL q) with deadR c in eR
  ... | true =
    keep {e = tgt} refl refl refl refl ok (proj₂ (body-cover (armsAt eq (OkF.armsL ok)))) (OkF.armsR ok)
      (liveDead tgt (inj₂ eR))
  ... | false =
    keep {e = tgt} refl refl refl refl ok (proj₂ (body-cover (armsAt eq (OkF.armsL ok)))) (OkF.armsR ok)
      (liveStep tgt ok eL eR (cover1-l (cong erase eq) q))
  preserve {c} {e = tgt} ok (cover0-r eq eR q) with deadL c in eL
  ... | true =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok) (proj₁ (body-cover (armsAt eq (OkF.armsR ok))))
      (liveDead tgt (inj₁ eL))
  ... | false =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok) (proj₁ (body-cover (armsAt eq (OkF.armsR ok))))
      (liveStep tgt ok eL eR (cover0-r (cong erase eq) q))
  preserve {c} {e = tgt} ok (cover1-r eq eR q) with deadL c in eL
  ... | true =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok) (proj₂ (body-cover (armsAt eq (OkF.armsR ok))))
      (liveDead tgt (inj₁ eL))
  ... | false =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok) (proj₂ (body-cover (armsAt eq (OkF.armsR ok))))
      (liveStep tgt ok eL eR (cover1-r (cong erase eq) q))

  preserve {c} {e = tgt} ok (iget0-l eq eL q b ex) with deadR c in eR
  ... | true =
    keep {e = tgt} refl refl refl refl ok (proj₁ (body-iget (armsAt eq (OkF.armsL ok)))) (OkF.armsR ok)
      (liveDead tgt (inj₂ eR))
  ... | false =
    keep {e = tgt} refl refl refl refl ok (proj₁ (body-iget (armsAt eq (OkF.armsL ok)))) (OkF.armsR ok)
      (liveStep tgt ok eL eR (iget0-l (cong erase eq) q b ex))
  preserve {c} {e = tgt} ok (iget1-l eq eL q b ex) with deadR c in eR
  ... | true =
    keep {e = tgt} refl refl refl refl ok (proj₂ (body-iget (armsAt eq (OkF.armsL ok)))) (OkF.armsR ok)
      (liveDead tgt (inj₂ eR))
  ... | false =
    keep {e = tgt} refl refl refl refl ok (proj₂ (body-iget (armsAt eq (OkF.armsL ok)))) (OkF.armsR ok)
      (liveStep tgt ok eL eR (iget1-l (cong erase eq) q b ex))
  preserve {c} {e = tgt} ok (iget0-r eq eR q b ex) with deadL c in eL
  ... | true =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok) (proj₁ (body-iget (armsAt eq (OkF.armsR ok))))
      (liveDead tgt (inj₁ eL))
  ... | false =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok) (proj₁ (body-iget (armsAt eq (OkF.armsR ok))))
      (liveStep tgt ok eL eR (iget0-r (cong erase eq) q b ex))
  preserve {c} {e = tgt} ok (iget1-r eq eR q b ex) with deadL c in eL
  ... | true =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok) (proj₂ (body-iget (armsAt eq (OkF.armsR ok))))
      (liveDead tgt (inj₁ eL))
  ... | false =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok) (proj₂ (body-iget (armsAt eq (OkF.armsR ok))))
      (liveStep tgt ok eL eR (iget1-r (cong erase eq) q b ex))

  preserve {c} {e = tgt} ok (mget-l eq eL q i (fselects kn pk) ex) with deadR c in eR
  ... | true =
    keep {e = tgt} refl refl refl refl ok (arms-fpicks (mget-arms (armsAt eq (OkF.armsL ok))) pk)
      (OkF.armsR ok) (liveDead tgt (inj₂ eR))
  ... | false =
    keep {e = tgt} refl refl refl refl ok (arms-fpicks (mget-arms (armsAt eq (OkF.armsL ok))) pk)
      (OkF.armsR ok)
      (liveStep tgt ok eL eR
        (mget-l (cong erase eq) q i (erase-fselects (fselects kn pk)) ex))
  preserve {c} {e = tgt} ok (mget-r eq eR q i (fselects kn pk) ex) with deadL c in eL
  ... | true =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok)
      (arms-fpicks (mget-arms (armsAt eq (OkF.armsR ok))) pk)
      (liveDead tgt (inj₁ eL))
  ... | false =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok)
      (arms-fpicks (mget-arms (armsAt eq (OkF.armsR ok))) pk)
      (liveStep tgt ok eL eR
        (mget-r (cong erase eq) q i (erase-fselects (fselects kn pk)) ex))

  preserve ok (crash-l _ mEq _) = record
    { armsL = OkF.armsL ok
    ; armsR = OkF.armsR ok
    ; markL = λ _ → mEq
    ; markR = OkF.markR ok
    ; live = λ p _ → ⊥-elim (true≢false p)
    }
  preserve ok (crash-r _ mEq _) = record
    { armsL = OkF.armsL ok
    ; armsR = OkF.armsR ok
    ; markL = OkF.markL ok
    ; markR = λ _ → mEq
    ; live = λ _ q → ⊥-elim (true≢false q)
    }

  preserve {e = tgt} ok (drop-l2r _ d) =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok) (OkF.armsR ok) (liveDead tgt d)
  preserve {e = tgt} ok (drop-r2l _ d) =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok) (OkF.armsR ok) (liveDead tgt d)

  preserve {e = tgt} ok (putL-gone eq _ eR) =
    keep {e = tgt} refl refl refl refl ok (body-put (armsAt eq (OkF.armsL ok))) (OkF.armsR ok)
      (liveDead tgt (inj₂ eR))
  preserve {e = tgt} ok (putR-gone eq _ eL) =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok) (body-put (armsAt eq (OkF.armsR ok)))
      (liveDead tgt (inj₁ eL))
  preserve {e = tgt} ok (pick0L-gone eq _ eR) =
    keep {e = tgt} refl refl refl refl ok (body-pick0 (armsAt eq (OkF.armsL ok))) (OkF.armsR ok)
      (liveDead tgt (inj₂ eR))
  preserve {e = tgt} ok (pick1L-gone eq _ eR) =
    keep {e = tgt} refl refl refl refl ok (body-pick1 (armsAt eq (OkF.armsL ok))) (OkF.armsR ok)
      (liveDead tgt (inj₂ eR))
  preserve {e = tgt} ok (pick0R-gone eq _ eL) =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok) (body-pick0 (armsAt eq (OkF.armsR ok)))
      (liveDead tgt (inj₁ eL))
  preserve {e = tgt} ok (pick1R-gone eq _ eL) =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok) (body-pick1 (armsAt eq (OkF.armsR ok)))
      (liveDead tgt (inj₁ eL))

  preserve {e = tgt} ok (failL-get eq _ eR _) =
    keep {e = tgt} refl refl refl refl ok (arm-get (OkF.markR ok eR) (armsAt eq (OkF.armsL ok)))
      (OkF.armsR ok) (liveDead tgt (inj₂ eR))
  preserve {e = tgt} ok (failR-get eq _ eL _) =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok)
      (arm-get (OkF.markL ok eL) (armsAt eq (OkF.armsR ok)))
      (liveDead tgt (inj₁ eL))
  preserve {e = tgt} ok (failL-cover eq _ eR _) =
    keep {e = tgt} refl refl refl refl ok (arm-cover (OkF.markR ok eR) (armsAt eq (OkF.armsL ok)))
      (OkF.armsR ok) (liveDead tgt (inj₂ eR))
  preserve {e = tgt} ok (failR-cover eq _ eL _) =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok)
      (arm-cover (OkF.markL ok eL) (armsAt eq (OkF.armsR ok)))
      (liveDead tgt (inj₁ eL))
  preserve {e = tgt} ok (failL-iget eq _ eR _) =
    keep {e = tgt} refl refl refl refl ok (arm-iget (OkF.markR ok eR) (armsAt eq (OkF.armsL ok)))
      (OkF.armsR ok) (liveDead tgt (inj₂ eR))
  preserve {e = tgt} ok (failR-iget eq _ eL _) =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok)
      (arm-iget (OkF.markL ok eL) (armsAt eq (OkF.armsR ok)))
      (liveDead tgt (inj₁ eL))
  preserve {e = tgt} ok (failL-mget eq _ eR _) =
    keep {e = tgt} refl refl refl refl ok (arm-mget (OkF.markR ok eR) (armsAt eq (OkF.armsL ok)))
      (OkF.armsR ok) (liveDead tgt (inj₂ eR))
  preserve {e = tgt} ok (failR-mget eq _ eL _) =
    keep {e = tgt} refl refl refl refl ok (OkF.armsL ok)
      (arm-mget (OkF.markL ok eL) (armsAt eq (OkF.armsR ok)))
      (liveDead tgt (inj₁ eL))

  lift : ∀ {c e} → deadL c ≡ false → deadR c ≡ false →
         eraseC c ↦ e → Σ FConf (λ d → c ⇝ d)
  lift {c} eL eR (put-l eq room snd i pr) with fromPut (lp c) eq
  ... | _ , eqF , _ = seen (put-l eqF eL eR room snd i pr)
  lift {c} eL eR (put-r eq room snd i pr) with fromPut (rp c) eq
  ... | _ , eqF , _ = seen (put-r eqF eR eL room snd i pr)
  lift {c} eL eR (pick0-l eq room) with fromPick0 (lp c) eq
  ... | _ , eqF , _ = seen (pick0-l eqF eL eR room)
  lift {c} eL eR (pick1-l eq room) with fromPick1 (lp c) eq
  ... | _ , eqF , _ = seen (pick1-l eqF eL eR room)
  lift {c} eL eR (pick0-r eq room) with fromPick0 (rp c) eq
  ... | _ , eqF , _ = seen (pick0-r eqF eR eL room)
  lift {c} eL eR (pick1-r eq room) with fromPick1 (rp c) eq
  ... | _ , eqF , _ = seen (pick1-r eqF eR eL room)
  lift {c} eL eR (get-l eq q i ex) with fromGet (lp c) eq
  ... | _ , _ , eqF , _ = seen (get-l eqF eL q i ex)
  lift {c} eL eR (get-r eq q i ex) with fromGet (rp c) eq
  ... | _ , _ , eqF , _ = seen (get-r eqF eR q i ex)
  lift {c} eL eR (cover0-l eq q) with fromCover (lp c) eq
  ... | _ , _ , _ , eqF , _ , _ = seen (cover0-l eqF eL q)
  lift {c} eL eR (cover1-l eq q) with fromCover (lp c) eq
  ... | _ , _ , _ , eqF , _ , _ = seen (cover1-l eqF eL q)
  lift {c} eL eR (cover0-r eq q) with fromCover (rp c) eq
  ... | _ , _ , _ , eqF , _ , _ = seen (cover0-r eqF eR q)
  lift {c} eL eR (cover1-r eq q) with fromCover (rp c) eq
  ... | _ , _ , _ , eqF , _ , _ = seen (cover1-r eqF eR q)
  lift {c} eL eR (iget0-l eq q b ex) with fromIget (lp c) eq
  ... | _ , _ , _ , eqF , _ , _ = seen (iget0-l eqF eL q b ex)
  lift {c} eL eR (iget1-l eq q b ex) with fromIget (lp c) eq
  ... | _ , _ , _ , eqF , _ , _ = seen (iget1-l eqF eL q b ex)
  lift {c} eL eR (iget0-r eq q b ex) with fromIget (rp c) eq
  ... | _ , _ , _ , eqF , _ , _ = seen (iget0-r eqF eR q b ex)
  lift {c} eL eR (iget1-r eq q b ex) with fromIget (rp c) eq
  ... | _ , _ , _ , eqF , _ , _ = seen (iget1-r eqF eR q b ex)
  lift {c} eL eR (mget-l eq q i (selects kn pk) ex) with fromMget (lp c) eq
  ... | fps , _ , eqF , er with rearm fps er pk
  ... | _ , fpk , _ = seen (mget-l eqF eL q i (fselects kn fpk) ex)
  lift {c} eL eR (mget-r eq q i (selects kn pk) ex) with fromMget (rp c) eq
  ... | fps , _ , eqF , er with rearm fps er pk
  ... | _ , fpk , _ = seen (mget-r eqF eR q i (fselects kn fpk) ex)

  soloL : ∀ {c} (ok : OkF c) → deadL c ≡ false → deadR c ≡ true →
          l2r c ≡ [] → r2l c ≡ [] →
          FinalF c ⊎ Σ FConf (λ e → c ⇝ e)
  soloL {c} ok eL eR qL qR =
    go (lp c) (armsTrue (OkF.markR ok eR) (OkF.armsL ok)) refl
    where
    go : (P : FProc) → ArmsOk true P → lp c ≡ P →
         FinalF c ⊎ Σ FConf (λ e → c ⇝ e)
    go fdone _ eq =
      inj₁ (mkFinalF qL qR (stop-halt eL (cong halt (cong erase eq)))
                            (stopped-yes eR))
    go fstop _ eq =
      inj₁ (mkFinalF qL qR (stop-halt eL (cong halt (cong erase eq)))
                            (stopped-yes eR))
    go (fput _ _ _) (ok-put _) eq = inj₂ (seen (putL-gone eq eL eR))
    go (fpick0 _) (ok-pick0 _) eq = inj₂ (seen (pick0L-gone eq eL eR))
    go (fpick1 _) (ok-pick1 _) eq = inj₂ (seen (pick1L-gone eq eL eR))
    go (fget _ _ _ nothing) () _
    go (fget _ _ _ (just _)) _ eq = inj₂ (seen (failL-get eq eL eR qR))
    go (fcover _ _ nothing) () _
    go (fcover _ _ (just _)) _ eq = inj₂ (seen (failL-cover eq eL eR qR))
    go (figet _ _ _ nothing) () _
    go (figet _ _ _ (just _)) _ eq = inj₂ (seen (failL-iget eq eL eR qR))
    go (fmget _ _ _ nothing) () _
    go (fmget _ _ _ (just _)) _ eq = inj₂ (seen (failL-mget eq eL eR qR))

  soloR : ∀ {c} (ok : OkF c) → deadR c ≡ false → deadL c ≡ true →
          l2r c ≡ [] → r2l c ≡ [] →
          FinalF c ⊎ Σ FConf (λ e → c ⇝ e)
  soloR {c} ok eR eL qL qR =
    go (rp c) (armsTrue (OkF.markL ok eL) (OkF.armsR ok)) refl
    where
    go : (P : FProc) → ArmsOk true P → rp c ≡ P →
         FinalF c ⊎ Σ FConf (λ e → c ⇝ e)
    go fdone _ eq =
      inj₁ (mkFinalF qL qR (stopped-yes eL)
                            (stop-halt eR (cong halt (cong erase eq))))
    go fstop _ eq =
      inj₁ (mkFinalF qL qR (stopped-yes eL)
                            (stop-halt eR (cong halt (cong erase eq))))
    go (fput _ _ _) (ok-put _) eq = inj₂ (seen (putR-gone eq eR eL))
    go (fpick0 _) (ok-pick0 _) eq = inj₂ (seen (pick0R-gone eq eR eL))
    go (fpick1 _) (ok-pick1 _) eq = inj₂ (seen (pick1R-gone eq eR eL))
    go (fget _ _ _ nothing) () _
    go (fget _ _ _ (just _)) _ eq = inj₂ (seen (failR-get eq eR eL qL))
    go (fcover _ _ nothing) () _
    go (fcover _ _ (just _)) _ eq = inj₂ (seen (failR-cover eq eR eL qL))
    go (figet _ _ _ nothing) () _
    go (figet _ _ _ (just _)) _ eq = inj₂ (seen (failR-iget eq eR eL qL))
    go (fmget _ _ _ nothing) () _
    go (fmget _ _ _ (just _)) _ eq = inj₂ (seen (failR-mget eq eR eL qL))

  progress-live : ∀ {c} (ok : OkF c) → deadL c ≡ false → deadR c ≡ false →
                  FinalF c ⊎ Σ FConf (λ e → c ⇝ e)
  progress-live ok eL eR with safe-progress (OkF.live ok eL eR)
  ... | inj₁ (mkFinal a b hp hq) =
    inj₁ (mkFinalF a b (stop-halt eL hp) (stop-halt eR hq))
  ... | inj₂ (_ , st) = inj₂ (lift eL eR st)

  progress-both : ∀ {c} → deadL c ≡ true → deadR c ≡ true →
                  FinalF c ⊎ Σ FConf (λ e → c ⇝ e)
  progress-both {c} eL eR with l2r c in qL | r2l c in qR
  ... | [] | [] = inj₁ (mkFinalF qL qR (stopped-yes eL) (stopped-yes eR))
  ... | m ∷ rest | _ = inj₂ (seen (drop-l2r qL (inj₁ eL)))
  ... | [] | m ∷ rest = inj₂ (seen (drop-r2l qR (inj₁ eL)))

  progress-right : ∀ {c} (ok : OkF c) → deadL c ≡ false → deadR c ≡ true →
                   FinalF c ⊎ Σ FConf (λ e → c ⇝ e)
  progress-right {c} ok eL eR with l2r c in qL | r2l c in qR
  ... | m ∷ rest | _ = inj₂ (seen (drop-l2r qL (inj₂ eR)))
  ... | [] | m ∷ rest = inj₂ (seen (drop-r2l qR (inj₂ eR)))
  ... | [] | [] = soloL ok eL eR qL qR

  progress-left : ∀ {c} (ok : OkF c) → deadL c ≡ true → deadR c ≡ false →
                  FinalF c ⊎ Σ FConf (λ e → c ⇝ e)
  progress-left {c} ok eL eR with l2r c in qL | r2l c in qR
  ... | m ∷ rest | _ = inj₂ (seen (drop-l2r qL (inj₁ eL)))
  ... | [] | m ∷ rest = inj₂ (seen (drop-r2l qR (inj₁ eL)))
  ... | [] | [] = soloR ok eR eL qL qR

  progress : ∀ {c} → OkF c → FinalF c ⊎ Σ FConf (λ e → c ⇝ e)
  progress {c} ok with deadL c in eL | deadR c in eR
  ... | false | false = progress-live ok eL eR
  ... | true | true = progress-both eL eR
  ... | false | true = progress-right ok eL eR
  ... | true | false = progress-left ok eL eR

  okInit : ∀ k mL₀ mR₀ P Q →
           ArmsOk mR₀ P → ArmsOk mL₀ Q →
           kind (check (init k (erase P) (erase Q))) ≡ is-yes →
           OkF (initF k mL₀ mR₀ P Q)
  okInit k mL₀ mR₀ P Q aL aR eq = record
    { armsL = aL
    ; armsR = aR
    ; markL = λ ()
    ; markR = λ ()
    ; live = λ _ _ → fromYes (check (init k (erase P) (erase Q))) eq
    }

  fail-nostuck : ∀ k mL₀ mR₀ (P Q : FProc) →
                 ArmsOk mR₀ P → ArmsOk mL₀ Q →
                 kind (check (init k (erase P) (erase Q))) ≡ is-yes →
                 ∀ {d} → ReachF (initF k mL₀ mR₀ P Q) d →
                 FinalF d ⊎ Σ FConf (λ e → d ⇝ e)
  fail-nostuck k mL₀ mR₀ P Q aL aR eq r = go (okInit k mL₀ mR₀ P Q aL aR eq) r
    where
    go : ∀ {c d} → OkF c → ReachF c d → FinalF d ⊎ Σ FConf (λ e → d ⇝ e)
    go ok ρhere = progress ok
    go ok (ρthere st r′) = go (preserve ok st) r′

  -- Both parties alive. A bad head in that prefix is a reception
  -- fault of the erased meeting, which `Safe` rules out.
  fail-noreception : ∀ k mL₀ mR₀ (P Q : FProc) →
                     ArmsOk mR₀ P → ArmsOk mL₀ Q →
                     kind (check (init k (erase P) (erase Q))) ≡ is-yes →
                     ∀ {d} → ReachF (initF k mL₀ mR₀ P Q) d →
                     deadL d ≡ false → deadR d ≡ false →
                     ∀ {m s} → classify (eraseC d) ≡ isRecv m s → ⊥
  fail-noreception k mL₀ mR₀ P Q aL aR eq r eL′ eR′ cl =
    no-recv (along (okInit k mL₀ mR₀ P Q aL aR eq) r eL′ eR′) cl
    where
    along : ∀ {c d} → OkF c → ReachF c d →
            deadL d ≡ false → deadR d ≡ false → Safe (eraseC d)
    along ok ρhere eL′ eR′ = OkF.live ok eL′ eR′
    along ok (ρthere st r′) eL′ eR′ = along (preserve ok st) r′ eL′ eR′

  ------------------------------------------------------------------------
  -- A drop can expose a head the receiver does not name. The erased
  -- meeting is accepted. The configuration is reachable. It is not
  -- stuck: another drop is a step. The unrestricted claim, a bad head
  -- at every reachable configuration, is false.
  ------------------------------------------------------------------------

  k3 : ℕ
  k3 = nsuc (nsuc (nsuc nzero))

  dexL : FProc
  dexL = fget nat "x"
           (fget bit "y"
             (fget nat "z" fdone (just fdone))
             (just fdone))
           (just fdone)

  dexR dexR2 dexR3 : FProc
  dexR3 = fput nat (lit one) fdone
  dexR2 = fput bit (lit b0) dexR3
  dexR  = fput nat (lit zero) dexR2

  msg0 msg1 : Msg
  msg0 = pay nat (car nat (lit zero) (lit zero))
  msg1 = pay bit (car bit (lit b0) (lit b0))

  dex0 dex1 dex2 dex3 dex4 : FConf
  dex0 = initF k3 false true dexL dexR
  dex1 = fenqR dex0 dexR2 msg0
  dex2 = fenqR dex1 dexR3 msg1
  dex3 = record dex2 { deadR = true }
  dex4 = record dex3 { r2l = msg1 ∷ [] }

  dex-put0 : dex0 ⇝ dex1
  dex-put0 = put-r refl refl refl (s≤s z≤n) (send-lit refl) inst-none
               (prep res-lit norm-lit)

  dex-put1 : dex1 ⇝ dex2
  dex-put1 = put-r refl refl refl (s≤s (s≤s z≤n)) (send-lit refl) inst-none
               (prep res-lit norm-lit)

  dex-crash : dex2 ⇝ dex3
  dex-crash = crash-r refl refl refl

  dex-drop : dex3 ⇝ dex4
  dex-drop = drop-r2l refl (inj₂ refl)

  dex-step : dex4 ⇝ record dex4 { r2l = [] }
  dex-step = drop-r2l refl (inj₂ refl)

  dex-reach : ReachF dex0 dex4
  dex-reach = ρthere dex-put0 (ρthere dex-put1 (ρthere dex-crash (ρthere dex-drop ρhere)))

  dex-check : kind (check (init k3 (erase dexL) (erase dexR))) ≡ is-yes
  dex-check = refl

  dex-armsL : does (arms? true dexL) ≡ true
  dex-armsL = refl

  dex-armsR : does (arms? false dexR) ≡ true
  dex-armsR = refl

  dex-recv : classify (eraseC dex4) ≡ isRecv msg1 sideL
  dex-recv = refl

  arms-of : ∀ {m P} → does (arms? m P) ≡ true → ArmsOk m P
  arms-of {m} {P} eq with arms? m P
  ... | yes p = p
  ... | no _ = ⊥-elim (true≢false (sym eq))

  unrestricted-noreception-false :
    ¬ (∀ k mL₀ mR₀ (P Q : FProc) →
       ArmsOk mR₀ P → ArmsOk mL₀ Q →
       kind (check (init k (erase P) (erase Q))) ≡ is-yes →
       ∀ {d} → ReachF (initF k mL₀ mR₀ P Q) d →
       ∀ {m s} → classify (eraseC d) ≡ isRecv m s → ⊥)
  unrestricted-noreception-false claim =
    claim k3 false true dexL dexR
      (arms-of dex-armsL) (arms-of dex-armsR) dex-check dex-reach dex-recv

  ------------------------------------------------------------------------
  -- The five `may fail` meetings. The verdict is the meeting: arms
  -- and the erased check. `may-fail-hold` checks; its `leads_to`
  -- refusal is a temporal fact, outside this module.
  ------------------------------------------------------------------------

  reportDecl : Decl
  reportDecl = mkDecl "Report" nzero (ctor "ok" [] ∷ [])

  reportTy : Ty
  reportTy = dat reportDecl []

  okV : Val reportTy
  okV = con "ok" snil

  ctlS ctlT : FProc
  ctlS = fget reportTy "r" fdone nothing
  ctlT = fput reportTy (lit okV) fdone

  ex-control-armsS : does (arms? false ctlS) ≡ true
  ex-control-armsS = refl

  ex-control-armsT : does (arms? false ctlT) ≡ true
  ex-control-armsT = refl

  ex-control : kind (check (init k1 (erase ctlS) (erase ctlT))) ≡ is-yes
  ex-control = refl

  freeS freeT : FProc
  freeS = fget reportTy "r" fdone (just fdone)
  freeT = ctlT

  ex-free-armsS : does (arms? true freeS) ≡ true
  ex-free-armsS = refl

  ex-free-armsT : does (arms? false freeT) ≡ true
  ex-free-armsT = refl

  ex-free : kind (check (init k1 (erase freeS) (erase freeT))) ≡ is-yes
  ex-free = refl

  holdS : FProc
  holdS = fget reportTy "r" fdone (just fstop)

  ex-hold-armsS : does (arms? true holdS) ≡ true
  ex-hold-armsS = refl

  ex-hold-armsT : does (arms? false freeT) ≡ true
  ex-hold-armsT = refl

  ex-hold : kind (check (init k1 (erase holdS) (erase freeT))) ≡ is-yes
  ex-hold = refl

  sendS sendT : FProc
  sendS = fput nat (lit zero) (fget reportTy "r" fdone (just fdone))
  sendT = fget nat "n" (fput reportTy (lit okV) fdone) nothing

  ex-send-armsS : does (arms? true sendS) ≡ true
  ex-send-armsS = refl

  ex-send-armsT : does (arms? false sendT) ≡ true
  ex-send-armsT = refl

  ex-send : kind (check (init k1 (erase sendS) (erase sendT))) ≡ is-yes
  ex-send = refl

  missS : FProc
  missS = ctlS

  ex-missing : does (arms? true missS) ≡ false
  ex-missing = refl

------------------------------------------------------------------------
-- Rendezvous. No queue, so a drop cannot expose a bad head. A put
-- aimed at a dead peer is consumed. A receive from a dead peer takes
-- the arm. `FinalS` counts a dead party as halted, which is not
-- `Finished`: dead is not `stop`, and `done` against `stop` is not
-- finished.
------------------------------------------------------------------------

module Rendezvous where

  open AsyncHalf using (stopped; stopped-yes; stop-halt)

  record SConf : Set where
    constructor mkS
    field
      σ τ : Idx
      lp rp : FProc
      mL mR : Bool
      deadL deadR : Bool

  open SConf

  initS : Bool → Bool → FProc → FProc → SConf
  initS mL₀ mR₀ P Q = mkS none none P Q mL₀ mR₀ false false

  eraseS : SConf → Sync.MConf
  eraseS c = Sync.mc (σ c) (τ c) (erase (lp c)) (erase (rp c))

  data _↣_ : SConf → SConf → Set where
    s-put-get : ∀ {c A B} {v : ValExpr A} {x P Q arm τ′} →
                lp c ≡ fput A v P → rp c ≡ fget B x Q arm →
                deadL c ≡ false → deadR c ≡ false →
                applyTy (σ c) A ≡ applyTy (τ c) B →
                Sync.Sendable v → Sync.Ext x v (τ c) τ′ →
                c ↣ record c { lp = P ; rp = Q ; τ = τ′ }
    s-get-put : ∀ {c A B} {v : ValExpr B} {x P Q arm σ′} →
                lp c ≡ fget A x P arm → rp c ≡ fput B v Q →
                deadL c ≡ false → deadR c ≡ false →
                applyTy (σ c) A ≡ applyTy (τ c) B →
                Sync.Sendable v → Sync.Ext x v (σ c) σ′ →
                c ↣ record c { lp = P ; rp = Q ; σ = σ′ }

    s-pick0-cover : ∀ {c P Q R arm} →
                    lp c ≡ fpick0 P → rp c ≡ fcover Q R arm →
                    deadL c ≡ false → deadR c ≡ false →
                    c ↣ record c { lp = P ; rp = Q }
    s-pick1-cover : ∀ {c P Q R arm} →
                    lp c ≡ fpick1 P → rp c ≡ fcover Q R arm →
                    deadL c ≡ false → deadR c ≡ false →
                    c ↣ record c { lp = P ; rp = R }
    s-cover-pick0 : ∀ {c P Q R arm} →
                    lp c ≡ fcover P Q arm → rp c ≡ fpick0 R →
                    deadL c ≡ false → deadR c ≡ false →
                    c ↣ record c { lp = P ; rp = R }
    s-cover-pick1 : ∀ {c P Q R arm} →
                    lp c ≡ fcover P Q arm → rp c ≡ fpick1 R →
                    deadL c ≡ false → deadR c ≡ false →
                    c ↣ record c { lp = Q ; rp = R }

    s-iget-b0 : ∀ {c x P Q arm R σ′} →
                lp c ≡ figet x P Q arm → rp c ≡ fput bit (lit b0) R →
                deadL c ≡ false → deadR c ≡ false →
                Sync.Ext x (lit b0) (σ c) σ′ →
                c ↣ record c { lp = P ; rp = R ; σ = σ′ }
    s-iget-b1 : ∀ {c x P Q arm R σ′} →
                lp c ≡ figet x P Q arm → rp c ≡ fput bit (lit b1) R →
                deadL c ≡ false → deadR c ≡ false →
                Sync.Ext x (lit b1) (σ c) σ′ →
                c ↣ record c { lp = Q ; rp = R ; σ = σ′ }
    s-b0-iget : ∀ {c x P Q R arm τ′} →
                lp c ≡ fput bit (lit b0) P → rp c ≡ figet x Q R arm →
                deadL c ≡ false → deadR c ≡ false →
                Sync.Ext x (lit b0) (τ c) τ′ →
                c ↣ record c { lp = P ; rp = Q ; τ = τ′ }
    s-b1-iget : ∀ {c x P Q R arm τ′} →
                lp c ≡ fput bit (lit b1) P → rp c ≡ figet x Q R arm →
                deadL c ≡ false → deadR c ≡ false →
                Sync.Ext x (lit b1) (τ c) τ′ →
                c ↣ record c { lp = P ; rp = R ; τ = τ′ }

    s-put-mget : ∀ {c A B} {v : ValExpr A} {x ps mf R P τ′} →
                 lp c ≡ fput A v P → rp c ≡ fmget B x ps mf →
                 deadL c ≡ false → deadR c ≡ false →
                 applyTy (σ c) A ≡ applyTy (τ c) B →
                 Sync.Sendable v → FSelectsV v ps R →
                 Sync.Ext x v (τ c) τ′ →
                 c ↣ record c { lp = P ; rp = R ; τ = τ′ }
    s-mget-put : ∀ {c A B} {v : ValExpr B} {x ps mf R Q σ′} →
                 lp c ≡ fmget A x ps mf → rp c ≡ fput B v Q →
                 deadL c ≡ false → deadR c ≡ false →
                 applyTy (σ c) A ≡ applyTy (τ c) B →
                 Sync.Sendable v → FSelectsV v ps R →
                 Sync.Ext x v (σ c) σ′ →
                 c ↣ record c { lp = R ; rp = Q ; σ = σ′ }

    s-crash-l : ∀ {c} → deadL c ≡ false → mL c ≡ true → fhalt (lp c) ≡ false →
                c ↣ record c { deadL = true }
    s-crash-r : ∀ {c} → deadR c ≡ false → mR c ≡ true → fhalt (rp c) ≡ false →
                c ↣ record c { deadR = true }

    s-putL-gone : ∀ {c A v P} → lp c ≡ fput A v P →
                  deadL c ≡ false → deadR c ≡ true →
                  c ↣ record c { lp = P }
    s-putR-gone : ∀ {c A v P} → rp c ≡ fput A v P →
                  deadR c ≡ false → deadL c ≡ true →
                  c ↣ record c { rp = P }
    s-pick0L-gone : ∀ {c P} → lp c ≡ fpick0 P →
                    deadL c ≡ false → deadR c ≡ true →
                    c ↣ record c { lp = P }
    s-pick1L-gone : ∀ {c P} → lp c ≡ fpick1 P →
                    deadL c ≡ false → deadR c ≡ true →
                    c ↣ record c { lp = P }
    s-pick0R-gone : ∀ {c P} → rp c ≡ fpick0 P →
                    deadR c ≡ false → deadL c ≡ true →
                    c ↣ record c { rp = P }
    s-pick1R-gone : ∀ {c P} → rp c ≡ fpick1 P →
                    deadR c ≡ false → deadL c ≡ true →
                    c ↣ record c { rp = P }

    s-failL-get : ∀ {c A x P F} → lp c ≡ fget A x P (just F) →
                  deadL c ≡ false → deadR c ≡ true →
                  c ↣ record c { lp = F }
    s-failR-get : ∀ {c A x P F} → rp c ≡ fget A x P (just F) →
                  deadR c ≡ false → deadL c ≡ true →
                  c ↣ record c { rp = F }
    s-failL-cover : ∀ {c P Q F} → lp c ≡ fcover P Q (just F) →
                    deadL c ≡ false → deadR c ≡ true →
                    c ↣ record c { lp = F }
    s-failR-cover : ∀ {c P Q F} → rp c ≡ fcover P Q (just F) →
                    deadR c ≡ false → deadL c ≡ true →
                    c ↣ record c { rp = F }
    s-failL-iget : ∀ {c x P Q F} → lp c ≡ figet x P Q (just F) →
                   deadL c ≡ false → deadR c ≡ true →
                   c ↣ record c { lp = F }
    s-failR-iget : ∀ {c x P Q F} → rp c ≡ figet x P Q (just F) →
                   deadR c ≡ false → deadL c ≡ true →
                   c ↣ record c { rp = F }
    s-failL-mget : ∀ {c A x ps F} → lp c ≡ fmget A x ps (just F) →
                   deadL c ≡ false → deadR c ≡ true →
                   c ↣ record c { lp = F }
    s-failR-mget : ∀ {c A x ps F} → rp c ≡ fmget A x ps (just F) →
                   deadR c ≡ false → deadL c ≡ true →
                   c ↣ record c { rp = F }

  data FinalS (c : SConf) : Set where
    mkFinalS : stopped (deadL c) (lp c) ≡ true →
               stopped (deadR c) (rp c) ≡ true →
               FinalS c

  data ReachS (c : SConf) : SConf → Set where
    ρhere  : ReachS c c
    ρthere : ∀ {e d} → c ↣ e → ReachS e d → ReachS c d

  seenS : ∀ {c e} → c ↣ e → Σ SConf (λ d → c ↣ d)
  seenS {e = e} st = e , st

  record OkS (c : SConf) : Set where
    field
      armsL : ArmsOk (mR c) (lp c)
      armsR : ArmsOk (mL c) (rp c)
      markL : deadL c ≡ true → mL c ≡ true
      markR : deadR c ≡ true → mR c ≡ true
      live  : deadL c ≡ false → deadR c ≡ false →
              Sync.Meetsρ (σ c) (τ c) (erase (lp c)) (erase (rp c))

  open OkS

  deadVac : (d : SConf) → deadL d ≡ true ⊎ deadR d ≡ true →
            deadL d ≡ false → deadR d ≡ false →
            Sync.Meetsρ (σ d) (τ d) (erase (lp d)) (erase (rp d))
  deadVac _ (inj₁ eq) p _ = ⊥-elim (true≢false (trans (sym eq) p))
  deadVac _ (inj₂ eq) _ q = ⊥-elim (true≢false (trans (sym eq) q))

  keepS : ∀ {c e} →
          mL e ≡ mL c → mR e ≡ mR c →
          deadL e ≡ deadL c → deadR e ≡ deadR c →
          OkS c →
          ArmsOk (mR e) (lp e) → ArmsOk (mL e) (rp e) →
          (deadL e ≡ false → deadR e ≡ false →
            Sync.Meetsρ (σ e) (τ e) (erase (lp e)) (erase (rp e))) →
          OkS e
  keepS {e = tgt} refl refl refl refl ok aL aR lv = record
    { armsL = aL
    ; armsR = aR
    ; markL = OkS.markL ok
    ; markR = OkS.markR ok
    ; live = lv
    }

  put-get-live : ∀ {c A v P B x Q arm τ′} →
                 lp c ≡ fput A v P → rp c ≡ fget B x Q arm →
                 Sync.Ext x v (τ c) τ′ →
                 Sync.Meetsρ (σ c) (τ c) (erase (lp c)) (erase (rp c)) →
                 Sync.Meetsρ (σ c) τ′ (erase P) (erase Q)
  put-get-live {c} {v = v} {P = P} {x = x} {Q = Q} {τ′ = τ′} refl refl ex m =
    go m
    where
    go : Sync.Meetsρ (σ c) (τ c) (put _ v (erase P)) (get _ x (erase Q)) →
         Sync.Meetsρ (σ c) τ′ (erase P) (erase Q)
    go (Sync.put-get _ _ ih) =
      subst (λ ρ → Sync.Meetsρ (σ c) ρ (erase P) (erase Q))
            (sym (Sync.ext-complete ex)) ih

  get-put-live : ∀ {c A B v P x Q arm σ′} →
                 lp c ≡ fget A x P arm → rp c ≡ fput B v Q →
                 Sync.Ext x v (σ c) σ′ →
                 Sync.Meetsρ (σ c) (τ c) (erase (lp c)) (erase (rp c)) →
                 Sync.Meetsρ σ′ (τ c) (erase P) (erase Q)
  get-put-live {c} {v = v} {P = P} {x = x} {Q = Q} {σ′ = σ′} refl refl ex m =
    go m
    where
    go : Sync.Meetsρ (σ c) (τ c) (get _ x (erase P)) (put _ v (erase Q)) →
         Sync.Meetsρ σ′ (τ c) (erase P) (erase Q)
    go (Sync.get-put _ _ ih) =
      subst (λ ρ → Sync.Meetsρ ρ (τ c) (erase P) (erase Q))
            (sym (Sync.ext-complete ex)) ih

  pick0-cover-live : ∀ {c P Q R arm} →
                     lp c ≡ fpick0 P → rp c ≡ fcover Q R arm →
                     Sync.Meetsρ (σ c) (τ c) (erase (lp c)) (erase (rp c)) →
                     Sync.Meetsρ (σ c) (τ c) (erase P) (erase Q)
  pick0-cover-live {c} {P = P} {Q = Q} {R = R} refl refl m = go m
    where
    go : Sync.Meetsρ (σ c) (τ c) (pick0 (erase P)) (cover (erase Q) (erase R)) →
         Sync.Meetsρ (σ c) (τ c) (erase P) (erase Q)
    go (Sync.pick0-cover ih) = ih

  pick1-cover-live : ∀ {c P Q R arm} →
                     lp c ≡ fpick1 P → rp c ≡ fcover Q R arm →
                     Sync.Meetsρ (σ c) (τ c) (erase (lp c)) (erase (rp c)) →
                     Sync.Meetsρ (σ c) (τ c) (erase P) (erase R)
  pick1-cover-live {c} {P = P} {Q = Q} {R = R} refl refl m = go m
    where
    go : Sync.Meetsρ (σ c) (τ c) (pick1 (erase P)) (cover (erase Q) (erase R)) →
         Sync.Meetsρ (σ c) (τ c) (erase P) (erase R)
    go (Sync.pick1-cover ih) = ih

  cover-pick0-live : ∀ {c P Q R arm} →
                     lp c ≡ fcover P Q arm → rp c ≡ fpick0 R →
                     Sync.Meetsρ (σ c) (τ c) (erase (lp c)) (erase (rp c)) →
                     Sync.Meetsρ (σ c) (τ c) (erase P) (erase R)
  cover-pick0-live {c} {P = P} {Q = Q} {R = R} refl refl m = go m
    where
    go : Sync.Meetsρ (σ c) (τ c) (cover (erase P) (erase Q)) (pick0 (erase R)) →
         Sync.Meetsρ (σ c) (τ c) (erase P) (erase R)
    go (Sync.cover-pick0 ih) = ih

  cover-pick1-live : ∀ {c P Q R arm} →
                     lp c ≡ fcover P Q arm → rp c ≡ fpick1 R →
                     Sync.Meetsρ (σ c) (τ c) (erase (lp c)) (erase (rp c)) →
                     Sync.Meetsρ (σ c) (τ c) (erase Q) (erase R)
  cover-pick1-live {c} {P = P} {Q = Q} {R = R} refl refl m = go m
    where
    go : Sync.Meetsρ (σ c) (τ c) (cover (erase P) (erase Q)) (pick1 (erase R)) →
         Sync.Meetsρ (σ c) (τ c) (erase Q) (erase R)
    go (Sync.cover-pick1 ih) = ih

  iget-b0-live : ∀ {c x P Q arm R σ′} →
                 lp c ≡ figet x P Q arm → rp c ≡ fput bit (lit b0) R →
                 Sync.Ext x (lit b0) (σ c) σ′ →
                 Sync.Meetsρ (σ c) (τ c) (erase (lp c)) (erase (rp c)) →
                 Sync.Meetsρ σ′ (τ c) (erase P) (erase R)
  iget-b0-live {c} {x = x} {P = P} {Q = Q} {R = R} {σ′ = σ′} refl refl ex m =
    go m
    where
    go : Sync.Meetsρ (σ c) (τ c) (iget x (erase P) (erase Q)) (put bit (lit b0) (erase R)) →
         Sync.Meetsρ σ′ (τ c) (erase P) (erase R)
    go (Sync.iget-b0 ih) =
      subst (λ ρ → Sync.Meetsρ ρ (τ c) (erase P) (erase R))
            (sym (Sync.ext-complete ex)) ih

  iget-b1-live : ∀ {c x P Q arm R σ′} →
                 lp c ≡ figet x P Q arm → rp c ≡ fput bit (lit b1) R →
                 Sync.Ext x (lit b1) (σ c) σ′ →
                 Sync.Meetsρ (σ c) (τ c) (erase (lp c)) (erase (rp c)) →
                 Sync.Meetsρ σ′ (τ c) (erase Q) (erase R)
  iget-b1-live {c} {x = x} {P = P} {Q = Q} {R = R} {σ′ = σ′} refl refl ex m =
    go m
    where
    go : Sync.Meetsρ (σ c) (τ c) (iget x (erase P) (erase Q)) (put bit (lit b1) (erase R)) →
         Sync.Meetsρ σ′ (τ c) (erase Q) (erase R)
    go (Sync.iget-b1 ih) =
      subst (λ ρ → Sync.Meetsρ ρ (τ c) (erase Q) (erase R))
            (sym (Sync.ext-complete ex)) ih

  b0-iget-live : ∀ {c x P Q R arm τ′} →
                 lp c ≡ fput bit (lit b0) P → rp c ≡ figet x Q R arm →
                 Sync.Ext x (lit b0) (τ c) τ′ →
                 Sync.Meetsρ (σ c) (τ c) (erase (lp c)) (erase (rp c)) →
                 Sync.Meetsρ (σ c) τ′ (erase P) (erase Q)
  b0-iget-live {c} {x = x} {P = P} {Q = Q} {R = R} {τ′ = τ′} refl refl ex m =
    go m
    where
    go : Sync.Meetsρ (σ c) (τ c) (put bit (lit b0) (erase P)) (iget x (erase Q) (erase R)) →
         Sync.Meetsρ (σ c) τ′ (erase P) (erase Q)
    go (Sync.b0-iget ih) =
      subst (λ ρ → Sync.Meetsρ (σ c) ρ (erase P) (erase Q))
            (sym (Sync.ext-complete ex)) ih

  b1-iget-live : ∀ {c x P Q R arm τ′} →
                 lp c ≡ fput bit (lit b1) P → rp c ≡ figet x Q R arm →
                 Sync.Ext x (lit b1) (τ c) τ′ →
                 Sync.Meetsρ (σ c) (τ c) (erase (lp c)) (erase (rp c)) →
                 Sync.Meetsρ (σ c) τ′ (erase P) (erase R)
  b1-iget-live {c} {x = x} {P = P} {Q = Q} {R = R} {τ′ = τ′} refl refl ex m =
    go m
    where
    go : Sync.Meetsρ (σ c) (τ c) (put bit (lit b1) (erase P)) (iget x (erase Q) (erase R)) →
         Sync.Meetsρ (σ c) τ′ (erase P) (erase R)
    go (Sync.b1-iget ih) =
      subst (λ ρ → Sync.Meetsρ (σ c) ρ (erase P) (erase R))
            (sym (Sync.ext-complete ex)) ih

  put-mget-live : ∀ {c A v P B x ps mf R τ′} →
                  lp c ≡ fput A v P → rp c ≡ fmget B x ps mf →
                  (fsel : FSelectsV v ps R) → Sync.Ext x v (τ c) τ′ →
                  Sync.Meetsρ (σ c) (τ c) (erase (lp c)) (erase (rp c)) →
                  Sync.Meetsρ (σ c) τ′ (erase P) (erase R)
  put-mget-live {c} {v = v} {P = P} {x = x} {ps = ps} {R = R} {τ′ = τ′}
                refl refl fsel ex m = go m
    where
    go : Sync.Meetsρ (σ c) (τ c) (put _ v (erase P)) (mget _ x (eraseArms ps)) →
         Sync.Meetsρ (σ c) τ′ (erase P) (erase R)
    go (Sync.put-mget {R = R0} _ _ sel ih) =
      subst (λ ρ → Sync.Meetsρ (σ c) ρ (erase P) (erase R))
            (sym (Sync.ext-complete ex))
        (subst (λ proc → Sync.Meetsρ (σ c) (Sync.ext x v (τ c)) (erase P) proc)
               (just-inj (trans (sym sel) (Sync.selects-complete (toS-selectsV fsel))))
               ih)

  mget-put-live : ∀ {c A B v Q x ps mf R σ′} →
                  lp c ≡ fmget A x ps mf → rp c ≡ fput B v Q →
                  (fsel : FSelectsV v ps R) → Sync.Ext x v (σ c) σ′ →
                  Sync.Meetsρ (σ c) (τ c) (erase (lp c)) (erase (rp c)) →
                  Sync.Meetsρ σ′ (τ c) (erase R) (erase Q)
  mget-put-live {c} {v = v} {Q = Q} {x = x} {ps = ps} {R = R} {σ′ = σ′}
                refl refl fsel ex m = go m
    where
    go : Sync.Meetsρ (σ c) (τ c) (mget _ x (eraseArms ps)) (put _ v (erase Q)) →
         Sync.Meetsρ σ′ (τ c) (erase R) (erase Q)
    go (Sync.mget-put {R = R0} _ _ sel ih) =
      subst (λ ρ → Sync.Meetsρ ρ (τ c) (erase R) (erase Q))
            (sym (Sync.ext-complete ex))
        (subst (λ proc → Sync.Meetsρ (Sync.ext x v (σ c)) (τ c) proc (erase Q))
               (just-inj (trans (sym sel) (Sync.selects-complete (toS-selectsV fsel))))
               ih)

  -- The picked value sits under FSelectsV. Naming it in a FPicks hole
  -- is born before that pattern variable is in scope.
  arms-sel : ∀ {m A} {v : ValExpr A} {ps R} →
             ArmsOkAs m ps → FSelectsV v ps R → ArmsOk m R
  arms-sel as (fselectsV _ pk) = arms-fpicks as pk

  preserveS : ∀ {c e} → OkS c → c ↣ e → OkS e
  preserveS {c} {e = tgt} ok
    (s-put-get {A = A} {B = B} {v = v} {x = x} {P = P} {Q = Q} {arm = arm} {τ′ = τ′}
       eqL eqR eL eR _ _ ex) =
    keepS {e = tgt} refl refl refl refl ok (body-put (armsAt eqL (armsL ok))) (body-get (armsAt eqR (armsR ok)))
      (λ _ _ → put-get-live {c = c} {A = A} {v = v} {P = P} {B = B} {x = x} {Q = Q}
                 {arm = arm} {τ′ = τ′} eqL eqR ex (live ok eL eR))
  preserveS {c} {e = tgt} ok
    (s-get-put {A = A} {B = B} {v = v} {x = x} {P = P} {Q = Q} {arm = arm} {σ′ = σ′}
       eqL eqR eL eR _ _ ex) =
    keepS {e = tgt} refl refl refl refl ok (body-get (armsAt eqL (armsL ok))) (body-put (armsAt eqR (armsR ok)))
      (λ _ _ → get-put-live {c = c} {A = A} {B = B} {v = v} {P = P} {x = x} {Q = Q}
                 {arm = arm} {σ′ = σ′} eqL eqR ex (live ok eL eR))
  preserveS {c} {e = tgt} ok
    (s-pick0-cover {P = P} {Q = Q} {R = R} {arm = arm} eqL eqR eL eR) =
    keepS {e = tgt} refl refl refl refl ok (body-pick0 (armsAt eqL (armsL ok)))
      (proj₁ (body-cover (armsAt eqR (armsR ok))))
      (λ _ _ → pick0-cover-live {c = c} {P = P} {Q = Q} {R = R} {arm = arm}
                 eqL eqR (live ok eL eR))
  preserveS {c} {e = tgt} ok
    (s-pick1-cover {P = P} {Q = Q} {R = R} {arm = arm} eqL eqR eL eR) =
    keepS {e = tgt} refl refl refl refl ok (body-pick1 (armsAt eqL (armsL ok)))
      (proj₂ (body-cover (armsAt eqR (armsR ok))))
      (λ _ _ → pick1-cover-live {c = c} {P = P} {Q = Q} {R = R} {arm = arm}
                 eqL eqR (live ok eL eR))
  preserveS {c} {e = tgt} ok
    (s-cover-pick0 {P = P} {Q = Q} {R = R} {arm = arm} eqL eqR eL eR) =
    keepS {e = tgt} refl refl refl refl ok (proj₁ (body-cover (armsAt eqL (armsL ok))))
      (body-pick0 (armsAt eqR (armsR ok)))
      (λ _ _ → cover-pick0-live {c = c} {P = P} {Q = Q} {R = R} {arm = arm}
                 eqL eqR (live ok eL eR))
  preserveS {c} {e = tgt} ok
    (s-cover-pick1 {P = P} {Q = Q} {R = R} {arm = arm} eqL eqR eL eR) =
    keepS {e = tgt} refl refl refl refl ok (proj₂ (body-cover (armsAt eqL (armsL ok))))
      (body-pick1 (armsAt eqR (armsR ok)))
      (λ _ _ → cover-pick1-live {c = c} {P = P} {Q = Q} {R = R} {arm = arm}
                 eqL eqR (live ok eL eR))
  preserveS {c} {e = tgt} ok
    (s-iget-b0 {x = x} {P = P} {Q = Q} {arm = arm} {R = R} {σ′ = σ′} eqL eqR eL eR ex) =
    keepS {e = tgt} refl refl refl refl ok (proj₁ (body-iget (armsAt eqL (armsL ok))))
      (body-put (armsAt eqR (armsR ok)))
      (λ _ _ → iget-b0-live {c = c} {x = x} {P = P} {Q = Q} {arm = arm} {R = R} {σ′ = σ′}
                 eqL eqR ex (live ok eL eR))
  preserveS {c} {e = tgt} ok
    (s-iget-b1 {x = x} {P = P} {Q = Q} {arm = arm} {R = R} {σ′ = σ′} eqL eqR eL eR ex) =
    keepS {e = tgt} refl refl refl refl ok (proj₂ (body-iget (armsAt eqL (armsL ok))))
      (body-put (armsAt eqR (armsR ok)))
      (λ _ _ → iget-b1-live {c = c} {x = x} {P = P} {Q = Q} {arm = arm} {R = R} {σ′ = σ′}
                 eqL eqR ex (live ok eL eR))
  preserveS {c} {e = tgt} ok
    (s-b0-iget {x = x} {P = P} {Q = Q} {R = R} {arm = arm} {τ′ = τ′} eqL eqR eL eR ex) =
    keepS {e = tgt} refl refl refl refl ok (body-put (armsAt eqL (armsL ok)))
      (proj₁ (body-iget (armsAt eqR (armsR ok))))
      (λ _ _ → b0-iget-live {c = c} {x = x} {P = P} {Q = Q} {R = R} {arm = arm} {τ′ = τ′}
                 eqL eqR ex (live ok eL eR))
  preserveS {c} {e = tgt} ok
    (s-b1-iget {x = x} {P = P} {Q = Q} {R = R} {arm = arm} {τ′ = τ′} eqL eqR eL eR ex) =
    keepS {e = tgt} refl refl refl refl ok (body-put (armsAt eqL (armsL ok)))
      (proj₂ (body-iget (armsAt eqR (armsR ok))))
      (λ _ _ → b1-iget-live {c = c} {x = x} {P = P} {Q = Q} {R = R} {arm = arm} {τ′ = τ′}
                 eqL eqR ex (live ok eL eR))
  preserveS {c} {e = tgt} ok
    (s-put-mget {A = A} {B = B} {v = v} {x = x} {ps = ps} {mf = mf} {R = R} {P = P} {τ′ = τ′}
       eqL eqR eL eR _ _ fsel ex) =
    keepS {e = tgt} refl refl refl refl ok (body-put (armsAt eqL (armsL ok)))
      (arms-sel (mget-arms (armsAt eqR (armsR ok))) fsel)
      (λ _ _ → put-mget-live {c = c} {A = A} {v = v} {P = P} {B = B} {x = x} {ps = ps}
                 {mf = mf} {R = R} {τ′ = τ′} eqL eqR fsel ex (live ok eL eR))
  preserveS {c} {e = tgt} ok
    (s-mget-put {A = A} {B = B} {v = v} {x = x} {ps = ps} {mf = mf} {R = R} {Q = Q} {σ′ = σ′}
       eqL eqR eL eR _ _ fsel ex) =
    keepS {e = tgt} refl refl refl refl ok
      (arms-sel (mget-arms (armsAt eqL (armsL ok))) fsel)
      (body-put (armsAt eqR (armsR ok)))
      (λ _ _ → mget-put-live {c = c} {A = A} {B = B} {v = v} {Q = Q} {x = x} {ps = ps}
                 {mf = mf} {R = R} {σ′ = σ′} eqL eqR fsel ex (live ok eL eR))

  preserveS ok (s-crash-l _ mEq _) = record
    { armsL = armsL ok
    ; armsR = armsR ok
    ; markL = λ _ → mEq
    ; markR = markR ok
    ; live = λ p _ → ⊥-elim (true≢false p)
    }
  preserveS ok (s-crash-r _ mEq _) = record
    { armsL = armsL ok
    ; armsR = armsR ok
    ; markL = markL ok
    ; markR = λ _ → mEq
    ; live = λ _ q → ⊥-elim (true≢false q)
    }

  preserveS {e = tgt} ok (s-putL-gone eq _ eR) =
    keepS {e = tgt} refl refl refl refl ok (body-put (armsAt eq (armsL ok))) (armsR ok) (deadVac tgt (inj₂ eR))
  preserveS {e = tgt} ok (s-putR-gone eq _ eL) =
    keepS {e = tgt} refl refl refl refl ok (armsL ok) (body-put (armsAt eq (armsR ok))) (deadVac tgt (inj₁ eL))
  preserveS {e = tgt} ok (s-pick0L-gone eq _ eR) =
    keepS {e = tgt} refl refl refl refl ok (body-pick0 (armsAt eq (armsL ok))) (armsR ok) (deadVac tgt (inj₂ eR))
  preserveS {e = tgt} ok (s-pick1L-gone eq _ eR) =
    keepS {e = tgt} refl refl refl refl ok (body-pick1 (armsAt eq (armsL ok))) (armsR ok) (deadVac tgt (inj₂ eR))
  preserveS {e = tgt} ok (s-pick0R-gone eq _ eL) =
    keepS {e = tgt} refl refl refl refl ok (armsL ok) (body-pick0 (armsAt eq (armsR ok))) (deadVac tgt (inj₁ eL))
  preserveS {e = tgt} ok (s-pick1R-gone eq _ eL) =
    keepS {e = tgt} refl refl refl refl ok (armsL ok) (body-pick1 (armsAt eq (armsR ok))) (deadVac tgt (inj₁ eL))

  preserveS {e = tgt} ok (s-failL-get eq _ eR) =
    keepS {e = tgt} refl refl refl refl ok (arm-get (markR ok eR) (armsAt eq (armsL ok))) (armsR ok)
      (deadVac tgt (inj₂ eR))
  preserveS {e = tgt} ok (s-failR-get eq _ eL) =
    keepS {e = tgt} refl refl refl refl ok (armsL ok) (arm-get (markL ok eL) (armsAt eq (armsR ok)))
      (deadVac tgt (inj₁ eL))
  preserveS {e = tgt} ok (s-failL-cover eq _ eR) =
    keepS {e = tgt} refl refl refl refl ok (arm-cover (markR ok eR) (armsAt eq (armsL ok))) (armsR ok)
      (deadVac tgt (inj₂ eR))
  preserveS {e = tgt} ok (s-failR-cover eq _ eL) =
    keepS {e = tgt} refl refl refl refl ok (armsL ok) (arm-cover (markL ok eL) (armsAt eq (armsR ok)))
      (deadVac tgt (inj₁ eL))
  preserveS {e = tgt} ok (s-failL-iget eq _ eR) =
    keepS {e = tgt} refl refl refl refl ok (arm-iget (markR ok eR) (armsAt eq (armsL ok))) (armsR ok)
      (deadVac tgt (inj₂ eR))
  preserveS {e = tgt} ok (s-failR-iget eq _ eL) =
    keepS {e = tgt} refl refl refl refl ok (armsL ok) (arm-iget (markL ok eL) (armsAt eq (armsR ok)))
      (deadVac tgt (inj₁ eL))
  preserveS {e = tgt} ok (s-failL-mget eq _ eR) =
    keepS {e = tgt} refl refl refl refl ok (arm-mget (markR ok eR) (armsAt eq (armsL ok))) (armsR ok)
      (deadVac tgt (inj₂ eR))
  preserveS {e = tgt} ok (s-failR-mget eq _ eL) =
    keepS {e = tgt} refl refl refl refl ok (armsL ok) (arm-mget (markL ok eL) (armsAt eq (armsR ok)))
      (deadVac tgt (inj₁ eL))

  liftS : ∀ {c e} → deadL c ≡ false → deadR c ≡ false →
          Sync._⇄_ (eraseS c) e → Σ SConf (λ d → c ↣ d)
  liftS {c} eL eR st =
    go eL eR (erase (lp c)) (erase (rp c)) refl refl st
    where
    go : ∀ {e} → deadL c ≡ false → deadR c ≡ false →
         (PL PR : Proc) → erase (lp c) ≡ PL → erase (rp c) ≡ PR →
         Sync._⇄_ (Sync.mc (σ c) (τ c) PL PR) e →
         Σ SConf (λ d → c ↣ d)
    go eL₀ eR₀ .(put _ v P) .(get _ x Q) eqL eqR
       (Sync.step-put-get {v = v} {x = x} {P = P} {Q = Q} ty snd ex)
       with fromPut (lp c) eqL | fromGet (rp c) eqR
    ... | _ , eqF , _ | _ , _ , eqG , _ =
      seenS (s-put-get eqF eqG eL₀ eR₀ ty snd ex)
    go eL₀ eR₀ .(get _ x P) .(put _ v Q) eqL eqR
       (Sync.step-get-put {v = v} {x = x} {P = P} {Q = Q} ty snd ex)
       with fromGet (lp c) eqL | fromPut (rp c) eqR
    ... | _ , _ , eqF , _ | _ , eqG , _ =
      seenS (s-get-put eqF eqG eL₀ eR₀ ty snd ex)
    go eL₀ eR₀ .(pick0 P) .(cover Q R) eqL eqR
       (Sync.step-pick0-cover {P = P} {Q = Q} {R = R})
       with fromPick0 (lp c) eqL | fromCover (rp c) eqR
    ... | _ , eqF , _ | _ , _ , _ , eqG , _ , _ =
      seenS (s-pick0-cover eqF eqG eL₀ eR₀)
    go eL₀ eR₀ .(pick1 P) .(cover Q R) eqL eqR
       (Sync.step-pick1-cover {P = P} {Q = Q} {R = R})
       with fromPick1 (lp c) eqL | fromCover (rp c) eqR
    ... | _ , eqF , _ | _ , _ , _ , eqG , _ , _ =
      seenS (s-pick1-cover eqF eqG eL₀ eR₀)
    go eL₀ eR₀ .(cover P Q) .(pick0 R) eqL eqR
       (Sync.step-cover-pick0 {P = P} {Q = Q} {R = R})
       with fromCover (lp c) eqL | fromPick0 (rp c) eqR
    ... | _ , _ , _ , eqF , _ , _ | _ , eqG , _ =
      seenS (s-cover-pick0 eqF eqG eL₀ eR₀)
    go eL₀ eR₀ .(cover P Q) .(pick1 R) eqL eqR
       (Sync.step-cover-pick1 {P = P} {Q = Q} {R = R})
       with fromCover (lp c) eqL | fromPick1 (rp c) eqR
    ... | _ , _ , _ , eqF , _ , _ | _ , eqG , _ =
      seenS (s-cover-pick1 eqF eqG eL₀ eR₀)
    go eL₀ eR₀ .(iget x P Q) .(put bit (lit b0) R) eqL eqR
       (Sync.step-iget-b0 {x = x} {P = P} {Q = Q} {R = R} ex)
       with fromIget (lp c) eqL | fromPut (rp c) eqR
    ... | _ , _ , _ , eqF , _ , _ | _ , eqG , _ =
      seenS (s-iget-b0 eqF eqG eL₀ eR₀ ex)
    go eL₀ eR₀ .(iget x P Q) .(put bit (lit b1) R) eqL eqR
       (Sync.step-iget-b1 {x = x} {P = P} {Q = Q} {R = R} ex)
       with fromIget (lp c) eqL | fromPut (rp c) eqR
    ... | _ , _ , _ , eqF , _ , _ | _ , eqG , _ =
      seenS (s-iget-b1 eqF eqG eL₀ eR₀ ex)
    go eL₀ eR₀ .(put bit (lit b0) P) .(iget x Q R) eqL eqR
       (Sync.step-b0-iget {x = x} {P = P} {Q = Q} {R = R} ex)
       with fromPut (lp c) eqL | fromIget (rp c) eqR
    ... | _ , eqF , _ | _ , _ , _ , eqG , _ , _ =
      seenS (s-b0-iget eqF eqG eL₀ eR₀ ex)
    go eL₀ eR₀ .(put bit (lit b1) P) .(iget x Q R) eqL eqR
       (Sync.step-b1-iget {x = x} {P = P} {Q = Q} {R = R} ex)
       with fromPut (lp c) eqL | fromIget (rp c) eqR
    ... | _ , eqF , _ | _ , _ , _ , eqG , _ , _ =
      seenS (s-b1-iget eqF eqG eL₀ eR₀ ex)
    go eL₀ eR₀ .(put _ v P) .(mget _ x ps) eqL eqR
       (Sync.step-put-mget {v = v} {x = x} {ps = ps} {P = P} ty snd (Sync.selects kn pk) ex)
       with fromPut (lp c) eqL | fromMget (rp c) eqR
    ... | _ , eqF , _ | fps , _ , eqG , er with rearm fps er (fromS-picks pk)
    ... | R′ , fpk , _ =
      seenS (s-put-mget eqF eqG eL₀ eR₀ ty snd (fselectsV kn fpk) ex)
    go eL₀ eR₀ .(mget _ x ps) .(put _ v Q) eqL eqR
       (Sync.step-mget-put {v = v} {x = x} {ps = ps} {P = Q} ty snd (Sync.selects kn pk) ex)
       with fromMget (lp c) eqL | fromPut (rp c) eqR
    ... | fps , _ , eqF , er | _ , eqG , _ with rearm fps er (fromS-picks pk)
    ... | R′ , fpk , _ =
      seenS (s-mget-put eqF eqG eL₀ eR₀ ty snd (fselectsV kn fpk) ex)

  soloLS : ∀ {c} (ok : OkS c) → deadL c ≡ false → deadR c ≡ true →
           FinalS c ⊎ Σ SConf (λ e → c ↣ e)
  soloLS {c} ok eL eR =
    go (lp c) (armsTrue (markR ok eR) (armsL ok)) refl
    where
    go : (P : FProc) → ArmsOk true P → lp c ≡ P →
         FinalS c ⊎ Σ SConf (λ e → c ↣ e)
    go fdone _ eq =
      inj₁ (mkFinalS (stop-halt eL (cong halt (cong erase eq))) (stopped-yes eR))
    go fstop _ eq =
      inj₁ (mkFinalS (stop-halt eL (cong halt (cong erase eq))) (stopped-yes eR))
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

  soloRS : ∀ {c} (ok : OkS c) → deadR c ≡ false → deadL c ≡ true →
           FinalS c ⊎ Σ SConf (λ e → c ↣ e)
  soloRS {c} ok eR eL =
    go (rp c) (armsTrue (markL ok eL) (armsR ok)) refl
    where
    go : (P : FProc) → ArmsOk true P → rp c ≡ P →
         FinalS c ⊎ Σ SConf (λ e → c ↣ e)
    go fdone _ eq =
      inj₁ (mkFinalS (stopped-yes eL) (stop-halt eR (cong halt (cong erase eq))))
    go fstop _ eq =
      inj₁ (mkFinalS (stopped-yes eL) (stop-halt eR (cong halt (cong erase eq))))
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

  -- `both-done` asks the processes to be `done`. `erase (lp c)` does
  -- not reduce to that, so the halt bits are read while the
  -- processes are still variables.
  finished-halt : ∀ {σ τ P Q} →
                  Sync.Finished (Sync.mc σ τ P Q) →
                  halt P ≡ true × halt Q ≡ true
  finished-halt Sync.both-done = refl , refl
  finished-halt Sync.both-stop = refl , refl

  progress-liveS : ∀ {c} (ok : OkS c) →
                   deadL c ≡ false → deadR c ≡ false →
                   FinalS c ⊎ Σ SConf (λ e → c ↣ e)
  progress-liveS ok eL eR with Sync.head (live ok eL eR)
  ... | inj₁ fin =
    inj₁ (mkFinalS (stop-halt eL (proj₁ (finished-halt fin)))
                   (stop-halt eR (proj₂ (finished-halt fin))))
  ... | inj₂ (_ , st) = inj₂ (liftS eL eR st)

  progressS : ∀ {c} → OkS c → FinalS c ⊎ Σ SConf (λ e → c ↣ e)
  progressS {c} ok with deadL c in eL | deadR c in eR
  ... | false | false = progress-liveS ok eL eR
  ... | true | true = inj₁ (mkFinalS (stopped-yes eL) (stopped-yes eR))
  ... | false | true = soloLS ok eL eR
  ... | true | false = soloRS ok eR eL

  -- `decide P Q` does not reduce while P and Q are variables, so
  -- `refl` cannot match it. The answer is a variable of `go`.
  takeYes : ∀ {P Q m} → Sync.decide P Q ≡ Sync.yes m →
            Sync.Meetsρ none none P Q
  takeYes {P} {Q} {m} eq = go (Sync.decide P Q) eq
    where
    go : (a : Sync.Answer P Q) → a ≡ Sync.yes m →
         Sync.Meetsρ none none P Q
    go (Sync.yes m′) refl = m′
    go (Sync.no _) ()

  okInitS : ∀ mL₀ mR₀ P Q →
            ArmsOk mR₀ P → ArmsOk mL₀ Q →
            ∀ {m} → Sync.decide (erase P) (erase Q) ≡ Sync.yes m →
            OkS (initS mL₀ mR₀ P Q)
  okInitS mL₀ mR₀ P Q aL aR eq = record
    { armsL = aL
    ; armsR = aR
    ; markL = λ ()
    ; markR = λ ()
    ; live = λ _ _ → takeYes eq
    }

  meet-fail-nostuck : ∀ (mL₀ mR₀ : Bool) (P Q : FProc) →
                      ArmsOk mR₀ P → ArmsOk mL₀ Q →
                      ∀ {m} → Sync.decide (erase P) (erase Q) ≡ Sync.yes m →
                      ∀ {d} → ReachS (initS mL₀ mR₀ P Q) d →
                      FinalS d ⊎ Σ SConf (λ e → d ↣ e)
  meet-fail-nostuck mL₀ mR₀ P Q aL aR eq r =
    go (okInitS mL₀ mR₀ P Q aL aR eq) r
    where
    go : ∀ {c d} → OkS c → ReachS c d → FinalS d ⊎ Σ SConf (λ e → d ↣ e)
    go ok ρhere = progressS ok
    go ok (ρthere st r′) = go (preserveS ok st) r′

open AsyncHalf public
open Rendezvous public
