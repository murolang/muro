------------------------------------------------------------------------
-- Direct buffered crash-stop checking and progress on `FProc` and
-- `FConf`, without `erase` or `eraseC`.
--
-- `checkF` explores the live queue configurations of `FConf` directly
-- by structural recursion on `fmeasure c = fsize (lp c) + fsize (rp c)`.
-- Each receive carries its optional failure arm on `FProc`; `reactLF`
-- and `reactRF` step the live continuations on `FConf` directly, and
-- `fromLF` and `fromRF` construct `_⇝_` steps on `FConf` without
-- inverting `erase`.
--
-- `fail-direct` proves that `ArmsOk mR₀ P`, `ArmsOk mL₀ Q`, and
-- `kindF (checkF (initF k mL₀ mR₀ P Q)) ≡ is-yes` imply every reachable
-- crash configuration is `FinalF` or has a `_⇝_` step.
-- `acceptAsyncF` combines `arms?` and `checkF` into one direct Boolean
-- check on `(P, Q : FProc)`, giving `accept-fail-direct`.
-- `fail-noreception-direct` rules out a live reception fault
-- `classifyF d ≡ isRecvF m s` while both parties remain alive, and
-- `unrestricted-noreception-direct-false` shows a post-crash drop can
-- expose an unmatched head that still steps by another drop.
--
-- `rec` and `call` with open variables are outside this fragment.
-- `lib/muro/async.ex` and `lib/muro/fail.ex` are tested Elixir mirrors,
-- not proved equal to `acceptAsyncF`.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.AsyncFailDirect where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; _+_; _≤_; _<_; z≤n; s≤s)
  renaming (zero to nzero; suc to nsuc)
open import Data.Nat.Properties using (≤-refl; m≤m+n; m≤n+m; _<?_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable.Core using (does)
  renaming (yes to yes′; no to no′)

open import Muro.Session using
  ( Idx; Ty; nat; bit
  ; Val; b0; b1
  ; ValExpr; applyTy; ty≟; sent; sent?; known
  ; true≢false; false≢true
  )
open import Muro.Async using
  ( Carrier; car; Msg; pay; lab; Side; sideL; sideR
  ; TakePay; tbad; tpay; takePay
  ; TakeLab; lbad; l0; l1; takeLab
  ; TakeBit; bbad; bb0; bb1; takeBit
  ; prepare; extCar; bindV; asBit; snoc
  ; All; anil; acons
  ; Fault; freception; forphan; fdead
  ; Kind; is-yes; is-recv; is-orphan; is-dead
  ; _∈_; here; there
  ; k1
  )
open import Muro.AsyncStep using
  ( send-sound; send-complete
  ; Inst; inst-sound; inst-complete
  ; Prepared; prepared-sound; prepared-complete
  ; bit-sound; bit-complete
  ; Extends; extends-sound; extends-complete
  ; known-of; known-step
  ; ty-diag; pay-from
  )
open import Muro.AsyncFail using
  ( FProc; fdone; fstop; fput; fget; fpick0; fpick1; fcover; figet; fmget
  ; FPArm; fhalt
  ; ArmsOk; arms?; armsAt
  ; body-put; body-pick0; body-pick1; body-get; body-cover; body-iget
  ; mget-arms; arm-get; arm-cover; arm-iget; arm-mget; armsTrue; arms-fpicks
  ; FSelects; fselects
  ; FConf; stopped; stopped-yes; initF
  ; fenqL; fenqR; fdeqL; fdeqR; fcovL; fcovR
  ; _⇝_
  ; put-l; put-r; pick0-l; pick1-l; pick0-r; pick1-r
  ; get-l; get-r; cover0-l; cover1-l; cover0-r; cover1-r
  ; iget0-l; iget1-l; iget0-r; iget1-r; mget-l; mget-r
  ; crash-l; crash-r; drop-l2r; drop-r2l
  ; putL-gone; putR-gone; pick0L-gone; pick1L-gone; pick0R-gone; pick1R-gone
  ; failL-get; failR-get; failL-cover; failR-cover
  ; failL-iget; failR-iget; failL-mget; failR-mget
  ; FinalF; mkFinalF; ReachF; ρhere; ρthere; seen
  ; k3; dexL; dexR; msg1; dex4; dex-reach
  ; ctlS; ctlT; freeS; freeT; holdS; sendS; sendT; missS
  )
open import Muro.FailDirect using
  ( fsize; fsizeArms
  ; fltSucL; fltSucR; fltCoverL; fltCoverR; fltArmL; fltArmR; fshrinkArm
  ; fnotBoth; fboundNext
  ; farmPick; fpicks-sound; fpicks-complete; fnothing≢just
  ; live-halt
  )
open FConf

------------------------------------------------------------------------
-- Direct measure, payload helpers, and arm selection on `FConf`.
------------------------------------------------------------------------

fmeasure : FConf → ℕ
fmeasure c = fsize (lp c) + fsize (rp c)

mkPayLF : (c : FConf) {A : Ty} → ValExpr A → Msg
mkPayLF c {A} v = pay (applyTy (σ c) A) (car A v (prepare (lv c) v))

mkPayRF : (c : FConf) {A : Ty} → ValExpr A → Msg
mkPayRF c {A} v = pay (applyTy (τ c) A) (car A v (prepare (rv c) v))

afterPutLF : (c : FConf) {A : Ty} (v : ValExpr A) (P : FProc) → FConf
afterPutLF c v P = fenqL c P (mkPayLF c v)

afterPutRF : (c : FConf) {A : Ty} (v : ValExpr A) (P : FProc) → FConf
afterPutRF c v P = fenqR c P (mkPayRF c v)

afterLabLF : (c : FConf) (b : Bool) (P : FProc) → FConf
afterLabLF c b P = fenqL c P (lab b)

afterLabRF : (c : FConf) (b : Bool) (P : FProc) → FConf
afterLabRF c b P = fenqR c P (lab b)

afterGetLF : (c : FConf) (x : String) (P : FProc) (rest : List Msg) (ca : Carrier) → FConf
afterGetLF c x P rest ca = fdeqL c x P rest ca (extCar x ca (σ c))

afterGetRF : (c : FConf) (x : String) (P : FProc) (rest : List Msg) (ca : Carrier) → FConf
afterGetRF c x P rest ca = fdeqR c x P rest ca (extCar x ca (τ c))

farmExprPick : ∀ {A} → ValExpr A → (ps : List FPArm) →
               Maybe (Σ FProc (λ R → fsize R ≤ fsizeArms ps))
farmExprPick v ps with known v
... | nothing = nothing
... | just u = farmPick _ u ps

farmOfCar : Carrier → (ps : List FPArm) →
            Maybe (Σ FProc (λ R → fsize R ≤ fsizeArms ps))
farmOfCar (car _ _ ready) ps = farmExprPick ready ps

fselects-sound : ∀ {ca ps R bd} →
                 farmOfCar ca ps ≡ just (R , bd) → FSelects ca ps R
fselects-sound {car _ _ ready} {ps} eq with known ready in kn
... | nothing = ⊥-elim (fnothing≢just eq)
... | just u = fselects (known-of kn) (fpicks-sound u ps eq)

fselects-complete : ∀ {ca ps R} → FSelects ca ps R →
                    Σ (fsize R ≤ fsizeArms ps)
                      (λ bd → farmOfCar ca ps ≡ just (R , bd))
fselects-complete (fselects kn pk) with fpicks-complete pk
... | bd , pe rewrite known-step kn = bd , pe

------------------------------------------------------------------------
-- One side's live queue action on `FConf`.
------------------------------------------------------------------------

data ActF (c : FConf) : Set where
  doesF  : (c′ : FConf) → fmeasure c′ < fmeasure c → ActF c
  waitsF : ActF c
  badsF  : Msg → ActF c

data TakeArmF (ps : List FPArm) : Set where
  abadF : TakeArmF ps
  aarmF : (R : FProc) → Carrier → fsize R ≤ fsizeArms ps → TakeArmF ps

takeArmF : Idx → Ty → (ps : List FPArm) → Msg → TakeArmF ps
takeArmF _ _ _ (lab _) = abadF
takeArmF ρ A ps (pay w ca) with ty≟ (applyTy ρ A) w
... | no′ _ = abadF
... | yes′ _ with farmOfCar ca ps
... | nothing = abadF
... | just (R , le) = aarmF R ca le

sendPutLF : (c : FConf) {A : Ty} (v : ValExpr A) (P : FProc) →
            lp c ≡ fput A v P → ActF c
sendPutLF c v P eq with length (l2r c) <? cap c
... | no′ _ = waitsF
... | yes′ _ with sent? v
... | no′ _ = waitsF
... | yes′ _ = doesF (afterPutLF c v P) (drop eq)
  where
  drop : lp c ≡ fput _ v P → fsize P + fsize (rp c) < fmeasure c
  drop refl = fltSucL (fsize P) (rp c)

sendPutRF : (c : FConf) {A : Ty} (v : ValExpr A) (P : FProc) →
            rp c ≡ fput A v P → ActF c
sendPutRF c v P eq with length (r2l c) <? cap c
... | no′ _ = waitsF
... | yes′ _ with sent? v
... | no′ _ = waitsF
... | yes′ _ = doesF (afterPutRF c v P) (drop eq)
  where
  drop : rp c ≡ fput _ v P → fsize (lp c) + fsize P < fmeasure c
  drop refl = fltSucR (lp c) (fsize P)

sendLabLF : (c : FConf) (b : Bool) (P : FProc) →
            (lp c ≡ fpick0 P) ⊎ (lp c ≡ fpick1 P) → ActF c
sendLabLF c b P eq with length (l2r c) <? cap c
... | no′ _ = waitsF
... | yes′ _ = doesF (afterLabLF c b P) (drop eq)
  where
  drop : (lp c ≡ fpick0 P) ⊎ (lp c ≡ fpick1 P) → fsize P + fsize (rp c) < fmeasure c
  drop (inj₁ refl) = fltSucL (fsize P) (rp c)
  drop (inj₂ refl) = fltSucL (fsize P) (rp c)

sendLabRF : (c : FConf) (b : Bool) (P : FProc) →
            (rp c ≡ fpick0 P) ⊎ (rp c ≡ fpick1 P) → ActF c
sendLabRF c b P eq with length (r2l c) <? cap c
... | no′ _ = waitsF
... | yes′ _ = doesF (afterLabRF c b P) (drop eq)
  where
  drop : (rp c ≡ fpick0 P) ⊎ (rp c ≡ fpick1 P) → fsize (lp c) + fsize P < fmeasure c
  drop (inj₁ refl) = fltSucR (lp c) (fsize P)
  drop (inj₂ refl) = fltSucR (lp c) (fsize P)

recvGetLF : (c : FConf) (A : Ty) (x : String) (P : FProc) (arm : Maybe FProc) →
            lp c ≡ fget A x P arm → ActF c
recvGetLF c A x P arm eq with r2l c
... | [] = waitsF
... | m ∷ rest with takePay (σ c) A m
... | tbad = badsF m
... | tpay ca = doesF (afterGetLF c x P rest ca) (drop eq)
  where
  drop : lp c ≡ fget A x P arm → fsize P + fsize (rp c) < fmeasure c
  drop refl = fltSucL (fsize P) (rp c)

recvGetRF : (c : FConf) (A : Ty) (x : String) (P : FProc) (arm : Maybe FProc) →
            rp c ≡ fget A x P arm → ActF c
recvGetRF c A x P arm eq with l2r c
... | [] = waitsF
... | m ∷ rest with takePay (τ c) A m
... | tbad = badsF m
... | tpay ca = doesF (afterGetRF c x P rest ca) (drop eq)
  where
  drop : rp c ≡ fget A x P arm → fsize (lp c) + fsize P < fmeasure c
  drop refl = fltSucR (lp c) (fsize P)

fcovL0 : (c : FConf) (P Q : FProc) (arm : Maybe FProc) →
         lp c ≡ fcover P Q arm → fsize P + fsize (rp c) < fmeasure c
fcovL0 c P Q _ refl = fltCoverL P Q (rp c)

fcovL1 : (c : FConf) (P Q : FProc) (arm : Maybe FProc) →
         lp c ≡ fcover P Q arm → fsize Q + fsize (rp c) < fmeasure c
fcovL1 c P Q _ refl = fltCoverR P Q (rp c)

fcovR0 : (c : FConf) (P Q : FProc) (arm : Maybe FProc) →
         rp c ≡ fcover P Q arm → fsize (lp c) + fsize P < fmeasure c
fcovR0 c P Q _ refl =
  fshrinkArm (fsize (lp c)) (fsize P) (fsize P + fsize Q) (m≤m+n (fsize P) (fsize Q))

fcovR1 : (c : FConf) (P Q : FProc) (arm : Maybe FProc) →
         rp c ≡ fcover P Q arm → fsize (lp c) + fsize Q < fmeasure c
fcovR1 c P Q _ refl =
  fshrinkArm (fsize (lp c)) (fsize Q) (fsize P + fsize Q) (m≤n+m (fsize Q) (fsize P))

figL0 : (c : FConf) (x : String) (P Q : FProc) (arm : Maybe FProc) →
        lp c ≡ figet x P Q arm → fsize P + fsize (rp c) < fmeasure c
figL0 c _ P Q _ refl = fltCoverL P Q (rp c)

figL1 : (c : FConf) (x : String) (P Q : FProc) (arm : Maybe FProc) →
        lp c ≡ figet x P Q arm → fsize Q + fsize (rp c) < fmeasure c
figL1 c _ P Q _ refl = fltCoverR P Q (rp c)

figR0 : (c : FConf) (x : String) (P Q : FProc) (arm : Maybe FProc) →
        rp c ≡ figet x P Q arm → fsize (lp c) + fsize P < fmeasure c
figR0 c _ P Q _ refl =
  fshrinkArm (fsize (lp c)) (fsize P) (fsize P + fsize Q) (m≤m+n (fsize P) (fsize Q))

figR1 : (c : FConf) (x : String) (P Q : FProc) (arm : Maybe FProc) →
        rp c ≡ figet x P Q arm → fsize (lp c) + fsize Q < fmeasure c
figR1 c _ P Q _ refl =
  fshrinkArm (fsize (lp c)) (fsize Q) (fsize P + fsize Q) (m≤n+m (fsize Q) (fsize P))

recvCoverLF : (c : FConf) (P Q : FProc) (arm : Maybe FProc) →
              lp c ≡ fcover P Q arm → ActF c
recvCoverLF c P Q arm eq with r2l c
... | [] = waitsF
... | m ∷ rest with takeLab m
... | lbad = badsF m
... | l0 = doesF (fcovL c P rest) (fcovL0 c P Q arm eq)
... | l1 = doesF (fcovL c Q rest) (fcovL1 c P Q arm eq)

recvCoverRF : (c : FConf) (P Q : FProc) (arm : Maybe FProc) →
              rp c ≡ fcover P Q arm → ActF c
recvCoverRF c P Q arm eq with l2r c
... | [] = waitsF
... | m ∷ rest with takeLab m
... | lbad = badsF m
... | l0 = doesF (fcovR c P rest) (fcovR0 c P Q arm eq)
... | l1 = doesF (fcovR c Q rest) (fcovR1 c P Q arm eq)

recvIgetLF : (c : FConf) (x : String) (P Q : FProc) (arm : Maybe FProc) →
             lp c ≡ figet x P Q arm → ActF c
recvIgetLF c x P Q arm eq with r2l c
... | [] = waitsF
... | m ∷ rest with takeBit m
... | bbad = badsF m
... | bb0 ca = doesF (afterGetLF c x P rest ca) (figL0 c x P Q arm eq)
... | bb1 ca = doesF (afterGetLF c x Q rest ca) (figL1 c x P Q arm eq)

recvIgetRF : (c : FConf) (x : String) (P Q : FProc) (arm : Maybe FProc) →
             rp c ≡ figet x P Q arm → ActF c
recvIgetRF c x P Q arm eq with l2r c
... | [] = waitsF
... | m ∷ rest with takeBit m
... | bbad = badsF m
... | bb0 ca = doesF (afterGetRF c x P rest ca) (figR0 c x P Q arm eq)
... | bb1 ca = doesF (afterGetRF c x Q rest ca) (figR1 c x P Q arm eq)

recvMgetLF : (c : FConf) (A : Ty) (x : String) (ps : List FPArm) (mf : Maybe FProc) →
             lp c ≡ fmget A x ps mf → ActF c
recvMgetLF c A x ps mf eq with r2l c
... | [] = waitsF
... | m ∷ rest with takeArmF (σ c) A ps m
... | abadF = badsF m
... | aarmF R ca le = doesF (afterGetLF c x R rest ca) (drop eq le)
  where
  drop : lp c ≡ fmget A x ps mf → fsize R ≤ fsizeArms ps →
         fsize R + fsize (rp c) < fmeasure c
  drop refl bd = fltArmL R ps (rp c) bd

recvMgetRF : (c : FConf) (A : Ty) (x : String) (ps : List FPArm) (mf : Maybe FProc) →
             rp c ≡ fmget A x ps mf → ActF c
recvMgetRF c A x ps mf eq with l2r c
... | [] = waitsF
... | m ∷ rest with takeArmF (τ c) A ps m
... | abadF = badsF m
... | aarmF R ca le = doesF (afterGetRF c x R rest ca) (drop eq le)
  where
  drop : rp c ≡ fmget A x ps mf → fsize R ≤ fsizeArms ps →
         fsize (lp c) + fsize R < fmeasure c
  drop refl bd = fltArmR (lp c) R ps bd

reactOnLF : (c : FConf) (P : FProc) → lp c ≡ P → ActF c
reactOnLF _ fdone _ = waitsF
reactOnLF _ fstop _ = waitsF
reactOnLF c (fput _ v P) eq = sendPutLF c v P eq
reactOnLF c (fget A x P arm) eq = recvGetLF c A x P arm eq
reactOnLF c (fpick0 P) eq = sendLabLF c false P (inj₁ eq)
reactOnLF c (fpick1 P) eq = sendLabLF c true P (inj₂ eq)
reactOnLF c (fcover P Q arm) eq = recvCoverLF c P Q arm eq
reactOnLF c (figet x P Q arm) eq = recvIgetLF c x P Q arm eq
reactOnLF c (fmget A x ps mf) eq = recvMgetLF c A x ps mf eq

reactLF : (c : FConf) → ActF c
reactLF c = reactOnLF c (lp c) refl

reactOnRF : (c : FConf) (P : FProc) → rp c ≡ P → ActF c
reactOnRF _ fdone _ = waitsF
reactOnRF _ fstop _ = waitsF
reactOnRF c (fput _ v P) eq = sendPutRF c v P eq
reactOnRF c (fget A x P arm) eq = recvGetRF c A x P arm eq
reactOnRF c (fpick0 P) eq = sendLabRF c false P (inj₁ eq)
reactOnRF c (fpick1 P) eq = sendLabRF c true P (inj₂ eq)
reactOnRF c (fcover P Q arm) eq = recvCoverRF c P Q arm eq
reactOnRF c (figet x P Q arm) eq = recvIgetRF c x P Q arm eq
reactOnRF c (fmget A x ps mf) eq = recvMgetRF c A x ps mf eq

reactRF : (c : FConf) → ActF c
reactRF c = reactOnRF c (rp c) refl

------------------------------------------------------------------------
-- Direct classification and safety search on `FConf`.
------------------------------------------------------------------------

fhalt? : (P : FProc) → Maybe (fhalt P ≡ true)
fhalt? fdone = just refl
fhalt? fstop = just refl
fhalt? (fput _ _ _) = nothing
fhalt? (fget _ _ _ _) = nothing
fhalt? (fpick0 _) = nothing
fhalt? (fpick1 _) = nothing
fhalt? (fcover _ _ _) = nothing
fhalt? (figet _ _ _ _) = nothing
fhalt? (fmget _ _ _ _) = nothing

ChildF : FConf → Set
ChildF c = Σ FConf (λ d → fmeasure d < fmeasure c)

data ClassF (c : FConf) : Set where
  isFinalF  : (a : l2r c ≡ []) (b : r2l c ≡ [])
              (d : fhalt (lp c) ≡ true) (e : fhalt (rp c) ≡ true) → ClassF c
  isOrphanF : ClassF c
  isDeadF   : ClassF c
  isRecvF   : Msg → Side → ClassF c
  isGoF     : (c0 : FConf) → fmeasure c0 < fmeasure c →
              List (ChildF c) → ClassF c

idleOnF : (c : FConf) → Maybe (fhalt (lp c) ≡ true) → Maybe (fhalt (rp c) ≡ true) →
          (lq rq : List Msg) → l2r c ≡ lq → r2l c ≡ rq → ClassF c
idleOnF _ (just hp) (just hq) [] [] eqL eqR = isFinalF eqL eqR hp hq
idleOnF _ (just _) (just _) [] (_ ∷ _) _ _ = isOrphanF
idleOnF _ (just _) (just _) (_ ∷ _) _ _ _ = isOrphanF
idleOnF _ (just _) nothing _ _ _ _ = isDeadF
idleOnF _ nothing _ _ _ _ _ = isDeadF

idleF : (c : FConf) → ClassF c
idleF c = idleOnF c (fhalt? (lp c)) (fhalt? (rp c)) (l2r c) (r2l c) refl refl

mergeF : ∀ {c} → ActF c → ActF c → ClassF c
mergeF (badsF m) _ = isRecvF m sideL
mergeF (doesF _ _) (badsF m) = isRecvF m sideR
mergeF waitsF (badsF m) = isRecvF m sideR
mergeF (doesF c1 lt1) (doesF c2 lt2) = isGoF c1 lt1 ((c2 , lt2) ∷ [])
mergeF (doesF c1 lt1) waitsF = isGoF c1 lt1 []
mergeF waitsF (doesF c2 lt2) = isGoF c2 lt2 []
mergeF {c} waitsF waitsF = idleF c

classifyF : (c : FConf) → ClassF c
classifyF c = mergeF (reactLF c) (reactRF c)

data SafeAtF (c : FConf) : ClassF c → Set where
  s-finalF : (a : l2r c ≡ []) (b : r2l c ≡ [])
             (d : fhalt (lp c) ≡ true) (e : fhalt (rp c) ≡ true) →
             SafeAtF c (isFinalF a b d e)
  s-goF    : (c0 : FConf) (lt : fmeasure c0 < fmeasure c) (cs : List (ChildF c)) →
             SafeAtF c0 (classifyF c0) →
             All (λ p → SafeAtF (proj₁ p) (classifyF (proj₁ p))) cs →
             SafeAtF c (isGoF c0 lt cs)

SafeF : FConf → Set
SafeF c = SafeAtF c (classifyF c)

data ResultF (c : FConf) : Set where
  okF  : SafeF c → ResultF c
  badF : Fault → ResultF c

kindF : ∀ {c} → ResultF c → Kind
kindF (okF _) = is-yes
kindF (badF (freception _ _)) = is-recv
kindF (badF forphan) = is-orphan
kindF (badF fdead) = is-dead

checkFN : (n : ℕ) (c : FConf) → fmeasure c ≤ n → ResultF c
checkFC : (n : ℕ) (c : FConf) (le : fmeasure c ≤ n) (cl : ClassF c) →
          classifyF c ≡ cl → ResultF c
nextGoF : (n : ℕ) (c : FConf) (le : fmeasure c ≤ nsuc n)
          (c0 : FConf) (lt : fmeasure c0 < fmeasure c) (cs : List (ChildF c))
          (eq : classifyF c ≡ isGoF c0 lt cs) →
          ResultF c0 → ResultF c
onOneF  : {c : FConf} (c0 : FConf) (lt : fmeasure c0 < fmeasure c)
          (d : FConf) (ltd : fmeasure d < fmeasure c)
          (eq : classifyF c ≡ isGoF c0 lt ((d , ltd) ∷ []))
          (s0 : SafeF c0) → ResultF d → ResultF c

checkFN n c le = checkFC n c le (classifyF c) refl

checkFC nzero c _ (isFinalF a b d e) eq =
  okF (subst (SafeAtF c) (sym eq) (s-finalF a b d e))
checkFC nzero _ _ isOrphanF _ = badF forphan
checkFC nzero _ _ isDeadF _ = badF fdead
checkFC nzero _ _ (isRecvF m s) _ = badF (freception m s)
checkFC nzero _ le (isGoF _ lt _) _ = ⊥-elim (fnotBoth lt le)
checkFC (nsuc _) c _ (isFinalF a b d e) eq =
  okF (subst (SafeAtF c) (sym eq) (s-finalF a b d e))
checkFC (nsuc _) _ _ isOrphanF _ = badF forphan
checkFC (nsuc _) _ _ isDeadF _ = badF fdead
checkFC (nsuc _) _ _ (isRecvF m s) _ = badF (freception m s)
checkFC (nsuc n′) c le (isGoF c0 lt cs) eq =
  nextGoF n′ c le c0 lt cs eq (checkFN n′ c0 (fboundNext lt le))

nextGoF _ _ _ _ _ _ _ (badF f) = badF f
nextGoF _ c _ c0 lt [] eq (okF s0) =
  okF (subst (SafeAtF c) (sym eq) (s-goF c0 lt [] s0 anil))
nextGoF n c le c0 lt ((d , ltd) ∷ []) eq (okF s0) =
  onOneF c0 lt d ltd eq s0 (checkFN n d (fboundNext ltd le))
nextGoF n c le c0 lt cs eq (okF s0) = more s0
  where
  kids : (ps : List (ChildF c)) → Fault ⊎ All (λ p → SafeF (proj₁ p)) ps
  kids [] = inj₂ anil
  kids ((d′ , ltd′) ∷ ps) =
    join (checkFN n d′ (fboundNext ltd′ le)) (kids ps)
    where
    join : ResultF d′ → Fault ⊎ All (λ q → SafeF (proj₁ q)) ps →
           Fault ⊎ All (λ q → SafeF (proj₁ q)) ((d′ , ltd′) ∷ ps)
    join (badF f) _ = inj₁ f
    join (okF _) (inj₁ f) = inj₁ f
    join (okF s) (inj₂ ss) = inj₂ (acons s ss)
  more : SafeF c0 → ResultF c
  more s0′ with kids cs
  ... | inj₁ f = badF f
  ... | inj₂ ss = okF (subst (SafeAtF c) (sym eq) (s-goF c0 lt cs s0′ ss))

onOneF _ _ _ _ _ _ (badF f) = badF f
onOneF {c} c0 lt d ltd eq s0 (okF s) =
  okF (subst (SafeAtF c) (sym eq)
        (s-goF c0 lt ((d , ltd) ∷ []) s0 (acons s anil)))

checkF : (c : FConf) → ResultF c
checkF c = checkFN (fmeasure c) c ≤-refl

fromYesF : ∀ {c} (r : ResultF c) → kindF r ≡ is-yes → SafeF c
fromYesF (okF s) refl = s
fromYesF (badF (freception _ _)) ()
fromYesF (badF forphan) ()
fromYesF (badF fdead) ()

------------------------------------------------------------------------
-- Direct step tree and local safety properties on `FConf`.
------------------------------------------------------------------------

data StepAtF (c : FConf) : ClassF c → FConf → Set where
  to0F : ∀ {c0 lt cs} → StepAtF c (isGoF c0 lt cs) c0
  toSF : ∀ {c0 lt cs} {p : ChildF c} → p ∈ cs → StepAtF c (isGoF c0 lt cs) (proj₁ p)

_⟶ᶠ_ : FConf → FConf → Set
c ⟶ᶠ d = StepAtF c (classifyF c) d

lookF : (c : FConf) {p : ChildF c} (cs : List (ChildF c)) → p ∈ cs →
        All (λ q → SafeF (proj₁ q)) cs → SafeF (proj₁ p)
lookF _ (_ ∷ _) here (acons s _) = s
lookF c (_ ∷ xs) (there m) (acons _ ss) = lookF c xs m ss

step-safeAtF : ∀ {c cl d} → SafeAtF c cl → StepAtF c cl d → SafeF d
step-safeAtF (s-finalF _ _ _ _) ()
step-safeAtF {c} {d = d} (s-goF c0 lt cs s0 ss) st = take s0 ss st
  where
  take : SafeF c0 → All (λ q → SafeF (proj₁ q)) cs →
         StepAtF c (isGoF c0 lt cs) d → SafeF d
  take s0′ _ to0F = s0′
  take _ ss′ (toSF mem) = lookF c cs mem ss′

step-safeF : ∀ {c d} → SafeF c → c ⟶ᶠ d → SafeF d
step-safeF = step-safeAtF

data LocalAtF (c : FConf) (cl : ClassF c) : Set where
  lfinF  : (a : l2r c ≡ []) (b : r2l c ≡ [])
           (d : fhalt (lp c) ≡ true) (e : fhalt (rp c) ≡ true) →
           cl ≡ isFinalF a b d e → LocalAtF c cl
  lstepF : (c′ : FConf) → StepAtF c cl c′ → LocalAtF c cl

localAtF : ∀ {c cl} → SafeAtF c cl → LocalAtF c cl
localAtF (s-finalF a b d e) = lfinF a b d e refl
localAtF (s-goF c0 _ _ _ _) = lstepF c0 to0F

localF : ∀ {c} → SafeF c → LocalAtF c (classifyF c)
localF = localAtF

notSafeF : ∀ {c cl} → SafeAtF c cl →
           (∀ {a b d e} → cl ≢ isFinalF a b d e) →
           (∀ {c0 lt cs} → cl ≢ isGoF c0 lt cs) → ⊥
notSafeF (s-finalF _ _ _ _) ¬f _ = ¬f refl
notSafeF (s-goF _ _ _ _ _) _ ¬g = ¬g refl

no-classF : ∀ {c cl} → SafeF c → classifyF c ≡ cl →
            (∀ {a b d e} → cl ≢ isFinalF a b d e) →
            (∀ {c0 lt cs} → cl ≢ isGoF {c} c0 lt cs) → ⊥
no-classF {c} okp eq ¬f ¬g = notSafeF (subst (SafeAtF c) eq okp) ¬f ¬g

no-recvF : ∀ {c m s} → SafeF c → classifyF c ≡ isRecvF m s → ⊥
no-recvF okp eq = no-classF okp eq (λ {_} {_} {_} {_} ()) (λ {_} {_} {_} ())

------------------------------------------------------------------------
-- Direct bridge between `reactLF` / `reactRF` and live `_⇝_` steps on
-- `FConf` (no `eraseC`, no `_↦_`).
------------------------------------------------------------------------

just-injF : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
just-injF refl = refl

actTargetF : ∀ {c} → ActF c → Maybe FConf
actTargetF (doesF d _) = just d
actTargetF waitsF = nothing
actTargetF (badsF _) = nothing

doesF-tgt : ∀ {c d lt e lt′} → doesF {c} d lt ≡ doesF e lt′ → d ≡ e
doesF-tgt eq = just-injF (cong actTargetF eq)

waitsF≢doesF : ∀ {c d lt} → waitsF {c} ≡ doesF d lt → ⊥
waitsF≢doesF ()

badsF≢doesF : ∀ {c m d lt} → badsF {c} m ≡ doesF d lt → ⊥
badsF≢doesF ()

put-targetLF : ∀ {c A} {v : ValExpr A} {P B w} →
               Inst (σ c) A B → Prepared (lv c) v w →
               fenqL c P (pay B (car A v w)) ≡ afterPutLF c v P
put-targetLF i pr rewrite inst-complete i | prepared-complete pr = refl

put-targetRF : ∀ {c A} {v : ValExpr A} {P B w} →
               Inst (τ c) A B → Prepared (rv c) v w →
               fenqR c P (pay B (car A v w)) ≡ afterPutRF c v P
put-targetRF i pr rewrite inst-complete i | prepared-complete pr = refl

get-targetLF : ∀ {c x P rest ca σ′} →
               Extends x ca (σ c) σ′ →
               fdeqL c x P rest ca σ′ ≡ afterGetLF c x P rest ca
get-targetLF ex rewrite extends-complete ex = refl

get-targetRF : ∀ {c x P rest ca τ′} →
               Extends x ca (τ c) τ′ →
               fdeqR c x P rest ca τ′ ≡ afterGetRF c x P rest ca
get-targetRF ex rewrite extends-complete ex = refl

queue-tyF : ∀ {ρ A B ca rest q} → Inst ρ A B →
            q ≡ pay B ca ∷ rest →
            q ≡ pay (applyTy ρ A) ca ∷ rest
queue-tyF i eq rewrite inst-complete i = eq

reactLF-put : ∀ {c A} {v : ValExpr A} {P}
              (eq : lp c ≡ fput A v P)
              (room : length (l2r c) < cap c)
              (sv : sent v ≡ true) →
              Σ (fmeasure (afterPutLF c v P) < fmeasure c)
                (λ lt → reactLF c ≡ doesF (afterPutLF c v P) lt)
reactLF-put {c} {A} {v} {P} eq room sv = onProc eq
  where
  onProc : lp c ≡ fput A v P →
           Σ (fmeasure (afterPutLF c v P) < fmeasure c)
             (λ lt → reactLF c ≡ doesF (afterPutLF c v P) lt)
  onProc refl with length (l2r c) <? cap c
  ... | no′ ¬r = ⊥-elim (¬r room)
  ... | yes′ _ with sent? v
  ... | no′ ¬s = ⊥-elim (¬s sv)
  ... | yes′ _ = _ , refl

reactRF-put : ∀ {c A} {v : ValExpr A} {P}
              (eq : rp c ≡ fput A v P)
              (room : length (r2l c) < cap c)
              (sv : sent v ≡ true) →
              Σ (fmeasure (afterPutRF c v P) < fmeasure c)
                (λ lt → reactRF c ≡ doesF (afterPutRF c v P) lt)
reactRF-put {c} {A} {v} {P} eq room sv = onProc eq
  where
  onProc : rp c ≡ fput A v P →
           Σ (fmeasure (afterPutRF c v P) < fmeasure c)
             (λ lt → reactRF c ≡ doesF (afterPutRF c v P) lt)
  onProc refl with length (r2l c) <? cap c
  ... | no′ ¬r = ⊥-elim (¬r room)
  ... | yes′ _ with sent? v
  ... | no′ ¬s = ⊥-elim (¬s sv)
  ... | yes′ _ = _ , refl

reactLF-pick0 : ∀ {c P} (eq : lp c ≡ fpick0 P) (room : length (l2r c) < cap c) →
                Σ (fmeasure (afterLabLF c false P) < fmeasure c)
                  (λ lt → reactLF c ≡ doesF (afterLabLF c false P) lt)
reactLF-pick0 {c} {P} eq room = onProc eq
  where
  onProc : lp c ≡ fpick0 P →
           Σ (fmeasure (afterLabLF c false P) < fmeasure c)
             (λ lt → reactLF c ≡ doesF (afterLabLF c false P) lt)
  onProc refl with length (l2r c) <? cap c
  ... | yes′ _ = _ , refl
  ... | no′ ¬r = ⊥-elim (¬r room)

reactLF-pick1 : ∀ {c P} (eq : lp c ≡ fpick1 P) (room : length (l2r c) < cap c) →
                Σ (fmeasure (afterLabLF c true P) < fmeasure c)
                  (λ lt → reactLF c ≡ doesF (afterLabLF c true P) lt)
reactLF-pick1 {c} {P} eq room = onProc eq
  where
  onProc : lp c ≡ fpick1 P →
           Σ (fmeasure (afterLabLF c true P) < fmeasure c)
             (λ lt → reactLF c ≡ doesF (afterLabLF c true P) lt)
  onProc refl with length (l2r c) <? cap c
  ... | yes′ _ = _ , refl
  ... | no′ ¬r = ⊥-elim (¬r room)

reactRF-pick0 : ∀ {c P} (eq : rp c ≡ fpick0 P) (room : length (r2l c) < cap c) →
                Σ (fmeasure (afterLabRF c false P) < fmeasure c)
                  (λ lt → reactRF c ≡ doesF (afterLabRF c false P) lt)
reactRF-pick0 {c} {P} eq room = onProc eq
  where
  onProc : rp c ≡ fpick0 P →
           Σ (fmeasure (afterLabRF c false P) < fmeasure c)
             (λ lt → reactRF c ≡ doesF (afterLabRF c false P) lt)
  onProc refl with length (r2l c) <? cap c
  ... | yes′ _ = _ , refl
  ... | no′ ¬r = ⊥-elim (¬r room)

reactRF-pick1 : ∀ {c P} (eq : rp c ≡ fpick1 P) (room : length (r2l c) < cap c) →
                Σ (fmeasure (afterLabRF c true P) < fmeasure c)
                  (λ lt → reactRF c ≡ doesF (afterLabRF c true P) lt)
reactRF-pick1 {c} {P} eq room = onProc eq
  where
  onProc : rp c ≡ fpick1 P →
           Σ (fmeasure (afterLabRF c true P) < fmeasure c)
             (λ lt → reactRF c ≡ doesF (afterLabRF c true P) lt)
  onProc refl with length (r2l c) <? cap c
  ... | yes′ _ = _ , refl
  ... | no′ ¬r = ⊥-elim (¬r room)

reactLF-get : ∀ {c A x P arm rest ca}
              (eq : lp c ≡ fget A x P arm)
              (q : r2l c ≡ pay (applyTy (σ c) A) ca ∷ rest) →
              Σ (fmeasure (afterGetLF c x P rest ca) < fmeasure c)
                (λ lt → reactLF c ≡ doesF (afterGetLF c x P rest ca) lt)
reactLF-get {c} {A} {x} {P} {arm} {rest} {ca} eq q = onProc eq
  where
  Goal : Set
  Goal = Σ (fmeasure (afterGetLF c x P rest ca) < fmeasure c)
           (λ lt → reactLF c ≡ doesF (afterGetLF c x P rest ca) lt)
  onProc : lp c ≡ fget A x P arm → Goal
  onProc refl = onQueue q
    where
    onQueue : r2l c ≡ pay (applyTy (σ c) A) ca ∷ rest → Goal
    onQueue refl rewrite ty-diag {applyTy (σ c) A} = _ , refl

reactRF-get : ∀ {c A x P arm rest ca}
              (eq : rp c ≡ fget A x P arm)
              (q : l2r c ≡ pay (applyTy (τ c) A) ca ∷ rest) →
              Σ (fmeasure (afterGetRF c x P rest ca) < fmeasure c)
                (λ lt → reactRF c ≡ doesF (afterGetRF c x P rest ca) lt)
reactRF-get {c} {A} {x} {P} {arm} {rest} {ca} eq q = onProc eq
  where
  Goal : Set
  Goal = Σ (fmeasure (afterGetRF c x P rest ca) < fmeasure c)
           (λ lt → reactRF c ≡ doesF (afterGetRF c x P rest ca) lt)
  onProc : rp c ≡ fget A x P arm → Goal
  onProc refl = onQueue q
    where
    onQueue : l2r c ≡ pay (applyTy (τ c) A) ca ∷ rest → Goal
    onQueue refl rewrite ty-diag {applyTy (τ c) A} = _ , refl

reactLF-cov0 : ∀ {c P Q arm rest} (eq : lp c ≡ fcover P Q arm)
               (q : r2l c ≡ lab false ∷ rest) →
               Σ (fmeasure (fcovL c P rest) < fmeasure c)
                 (λ lt → reactLF c ≡ doesF (fcovL c P rest) lt)
reactLF-cov0 {c} {P} {Q} {arm} {rest} eq q = onProc eq
  where
  Goal : Set
  Goal = Σ (fmeasure (fcovL c P rest) < fmeasure c)
           (λ lt → reactLF c ≡ doesF (fcovL c P rest) lt)
  onProc : lp c ≡ fcover P Q arm → Goal
  onProc refl = onQueue q
    where
    onQueue : r2l c ≡ lab false ∷ rest → Goal
    onQueue refl = _ , refl

reactLF-cov1 : ∀ {c P Q arm rest} (eq : lp c ≡ fcover P Q arm)
               (q : r2l c ≡ lab true ∷ rest) →
               Σ (fmeasure (fcovL c Q rest) < fmeasure c)
                 (λ lt → reactLF c ≡ doesF (fcovL c Q rest) lt)
reactLF-cov1 {c} {P} {Q} {arm} {rest} eq q = onProc eq
  where
  Goal : Set
  Goal = Σ (fmeasure (fcovL c Q rest) < fmeasure c)
           (λ lt → reactLF c ≡ doesF (fcovL c Q rest) lt)
  onProc : lp c ≡ fcover P Q arm → Goal
  onProc refl = onQueue q
    where
    onQueue : r2l c ≡ lab true ∷ rest → Goal
    onQueue refl = _ , refl

reactRF-cov0 : ∀ {c P Q arm rest} (eq : rp c ≡ fcover P Q arm)
               (q : l2r c ≡ lab false ∷ rest) →
               Σ (fmeasure (fcovR c P rest) < fmeasure c)
                 (λ lt → reactRF c ≡ doesF (fcovR c P rest) lt)
reactRF-cov0 {c} {P} {Q} {arm} {rest} eq q = onProc eq
  where
  Goal : Set
  Goal = Σ (fmeasure (fcovR c P rest) < fmeasure c)
           (λ lt → reactRF c ≡ doesF (fcovR c P rest) lt)
  onProc : rp c ≡ fcover P Q arm → Goal
  onProc refl = onQueue q
    where
    onQueue : l2r c ≡ lab false ∷ rest → Goal
    onQueue refl = _ , refl

reactRF-cov1 : ∀ {c P Q arm rest} (eq : rp c ≡ fcover P Q arm)
               (q : l2r c ≡ lab true ∷ rest) →
               Σ (fmeasure (fcovR c Q rest) < fmeasure c)
                 (λ lt → reactRF c ≡ doesF (fcovR c Q rest) lt)
reactRF-cov1 {c} {P} {Q} {arm} {rest} eq q = onProc eq
  where
  Goal : Set
  Goal = Σ (fmeasure (fcovR c Q rest) < fmeasure c)
           (λ lt → reactRF c ≡ doesF (fcovR c Q rest) lt)
  onProc : rp c ≡ fcover P Q arm → Goal
  onProc refl = onQueue q
    where
    onQueue : l2r c ≡ lab true ∷ rest → Goal
    onQueue refl = _ , refl

reactLF-ig0 : ∀ {c x P Q arm rest ca}
              (eq : lp c ≡ figet x P Q arm)
              (q : r2l c ≡ pay bit ca ∷ rest)
              (b : asBit ca ≡ just b0) →
              Σ (fmeasure (afterGetLF c x P rest ca) < fmeasure c)
                (λ lt → reactLF c ≡ doesF (afterGetLF c x P rest ca) lt)
reactLF-ig0 {c} {x} {P} {Q} {arm} {rest} {ca} eq q b = onProc eq
  where
  Goal : Set
  Goal = Σ (fmeasure (afterGetLF c x P rest ca) < fmeasure c)
           (λ lt → reactLF c ≡ doesF (afterGetLF c x P rest ca) lt)
  onProc : lp c ≡ figet x P Q arm → Goal
  onProc refl = onQueue q
    where
    onQueue : r2l c ≡ pay bit ca ∷ rest → Goal
    onQueue refl rewrite b = _ , refl

reactLF-ig1 : ∀ {c x P Q arm rest ca}
              (eq : lp c ≡ figet x P Q arm)
              (q : r2l c ≡ pay bit ca ∷ rest)
              (b : asBit ca ≡ just b1) →
              Σ (fmeasure (afterGetLF c x Q rest ca) < fmeasure c)
                (λ lt → reactLF c ≡ doesF (afterGetLF c x Q rest ca) lt)
reactLF-ig1 {c} {x} {P} {Q} {arm} {rest} {ca} eq q b = onProc eq
  where
  Goal : Set
  Goal = Σ (fmeasure (afterGetLF c x Q rest ca) < fmeasure c)
           (λ lt → reactLF c ≡ doesF (afterGetLF c x Q rest ca) lt)
  onProc : lp c ≡ figet x P Q arm → Goal
  onProc refl = onQueue q
    where
    onQueue : r2l c ≡ pay bit ca ∷ rest → Goal
    onQueue refl rewrite b = _ , refl

reactRF-ig0 : ∀ {c x P Q arm rest ca}
              (eq : rp c ≡ figet x P Q arm)
              (q : l2r c ≡ pay bit ca ∷ rest)
              (b : asBit ca ≡ just b0) →
              Σ (fmeasure (afterGetRF c x P rest ca) < fmeasure c)
                (λ lt → reactRF c ≡ doesF (afterGetRF c x P rest ca) lt)
reactRF-ig0 {c} {x} {P} {Q} {arm} {rest} {ca} eq q b = onProc eq
  where
  Goal : Set
  Goal = Σ (fmeasure (afterGetRF c x P rest ca) < fmeasure c)
           (λ lt → reactRF c ≡ doesF (afterGetRF c x P rest ca) lt)
  onProc : rp c ≡ figet x P Q arm → Goal
  onProc refl = onQueue q
    where
    onQueue : l2r c ≡ pay bit ca ∷ rest → Goal
    onQueue refl rewrite b = _ , refl

reactRF-ig1 : ∀ {c x P Q arm rest ca}
              (eq : rp c ≡ figet x P Q arm)
              (q : l2r c ≡ pay bit ca ∷ rest)
              (b : asBit ca ≡ just b1) →
              Σ (fmeasure (afterGetRF c x Q rest ca) < fmeasure c)
                (λ lt → reactRF c ≡ doesF (afterGetRF c x Q rest ca) lt)
reactRF-ig1 {c} {x} {P} {Q} {arm} {rest} {ca} eq q b = onProc eq
  where
  Goal : Set
  Goal = Σ (fmeasure (afterGetRF c x Q rest ca) < fmeasure c)
           (λ lt → reactRF c ≡ doesF (afterGetRF c x Q rest ca) lt)
  onProc : rp c ≡ figet x P Q arm → Goal
  onProc refl = onQueue q
    where
    onQueue : l2r c ≡ pay bit ca ∷ rest → Goal
    onQueue refl rewrite b = _ , refl

reactLF-mg : ∀ {c A x ps mf R rest ca le}
             (eq : lp c ≡ fmget A x ps mf)
             (q : r2l c ≡ pay (applyTy (σ c) A) ca ∷ rest)
             (sel : farmOfCar ca ps ≡ just (R , le)) →
             Σ (fmeasure (afterGetLF c x R rest ca) < fmeasure c)
               (λ lt → reactLF c ≡ doesF (afterGetLF c x R rest ca) lt)
reactLF-mg {c} {A} {x} {ps} {mf} {R} {rest} {ca} {le} eq q sel = onProc eq
  where
  Goal : Set
  Goal = Σ (fmeasure (afterGetLF c x R rest ca) < fmeasure c)
           (λ lt → reactLF c ≡ doesF (afterGetLF c x R rest ca) lt)
  onProc : lp c ≡ fmget A x ps mf → Goal
  onProc refl = onQueue q
    where
    onQueue : r2l c ≡ pay (applyTy (σ c) A) ca ∷ rest → Goal
    onQueue refl = onArm sel
      where
      onArm : farmOfCar ca ps ≡ just (R , le) → Goal
      onArm eqa rewrite ty-diag {applyTy (σ c) A} | eqa = _ , refl

reactRF-mg : ∀ {c A x ps mf R rest ca le}
             (eq : rp c ≡ fmget A x ps mf)
             (q : l2r c ≡ pay (applyTy (τ c) A) ca ∷ rest)
             (sel : farmOfCar ca ps ≡ just (R , le)) →
             Σ (fmeasure (afterGetRF c x R rest ca) < fmeasure c)
               (λ lt → reactRF c ≡ doesF (afterGetRF c x R rest ca) lt)
reactRF-mg {c} {A} {x} {ps} {mf} {R} {rest} {ca} {le} eq q sel = onProc eq
  where
  Goal : Set
  Goal = Σ (fmeasure (afterGetRF c x R rest ca) < fmeasure c)
           (λ lt → reactRF c ≡ doesF (afterGetRF c x R rest ca) lt)
  onProc : rp c ≡ fmget A x ps mf → Goal
  onProc refl = onQueue q
    where
    onQueue : l2r c ≡ pay (applyTy (τ c) A) ca ∷ rest → Goal
    onQueue refl = onArm sel
      where
      onArm : farmOfCar ca ps ≡ just (R , le) → Goal
      onArm eqa rewrite ty-diag {applyTy (τ c) A} | eqa = _ , refl

fromLF : ∀ {c d lt} → deadL c ≡ false → deadR c ≡ false →
         reactLF c ≡ doesF d lt → c ⇝ d
fromLF {c} {d} {lt} eL eR eq = go (lp c) refl eq
  where
  go : (P : FProc) → lp c ≡ P → reactLF c ≡ doesF d lt → c ⇝ d
  go fdone p eq′ = caseDone p eq′
    where
    caseDone : lp c ≡ fdone → reactLF c ≡ doesF d lt → c ⇝ d
    caseDone refl eq″ = ⊥-elim (waitsF≢doesF eq″)
  go fstop p eq′ = caseStop p eq′
    where
    caseStop : lp c ≡ fstop → reactLF c ≡ doesF d lt → c ⇝ d
    caseStop refl eq″ = ⊥-elim (waitsF≢doesF eq″)
  go (fput A v P) p eq′ = casePut p eq′
    where
    casePut : lp c ≡ fput A v P → reactLF c ≡ doesF d lt → c ⇝ d
    casePut refl eq″ with length (l2r c) <? cap c
    ... | no′ _ = ⊥-elim (waitsF≢doesF eq″)
    ... | yes′ room with sent? v
    ... | no′ _ = ⊥-elim (waitsF≢doesF eq″)
    ... | yes′ sv =
      subst (_⇝_ c) (doesF-tgt eq″)
        (put-l refl eL eR room (send-sound sv) (inst-sound (σ c) A)
               (prepared-sound (lv c) v))
  go (fpick0 P) p eq′ = casePick0 p eq′
    where
    casePick0 : lp c ≡ fpick0 P → reactLF c ≡ doesF d lt → c ⇝ d
    casePick0 refl eq″ with length (l2r c) <? cap c
    ... | no′ _ = ⊥-elim (waitsF≢doesF eq″)
    ... | yes′ room = subst (_⇝_ c) (doesF-tgt eq″) (pick0-l refl eL eR room)
  go (fpick1 P) p eq′ = casePick1 p eq′
    where
    casePick1 : lp c ≡ fpick1 P → reactLF c ≡ doesF d lt → c ⇝ d
    casePick1 refl eq″ with length (l2r c) <? cap c
    ... | no′ _ = ⊥-elim (waitsF≢doesF eq″)
    ... | yes′ room = subst (_⇝_ c) (doesF-tgt eq″) (pick1-l refl eL eR room)
  go (fget A x P arm) p eq′ = caseGet p eq′
    where
    caseGet : lp c ≡ fget A x P arm → reactLF c ≡ doesF d lt → c ⇝ d
    caseGet refl eq″ = onQ (r2l c) refl eq″
      where
      onQ : (q : List Msg) → r2l c ≡ q → reactLF c ≡ doesF d lt → c ⇝ d
      onQ [] qeq eq‴ = onEmpty qeq eq‴
        where
        onEmpty : r2l c ≡ [] → reactLF c ≡ doesF d lt → c ⇝ d
        onEmpty refl eq⁴ = ⊥-elim (waitsF≢doesF eq⁴)
      onQ (m ∷ rest) qeq eq‴ = onCons qeq eq‴
        where
        onCons : r2l c ≡ m ∷ rest → reactLF c ≡ doesF d lt → c ⇝ d
        onCons refl eq⁴ with takePay (σ c) A m in teq
        ... | tbad = ⊥-elim (badsF≢doesF eq⁴)
        ... | tpay ca =
          subst (_⇝_ c) (doesF-tgt eq⁴)
            (get-l refl eL (cong (_∷ rest) (pay-from (σ c) A m ca teq))
                   (inst-sound (σ c) A) (extends-sound x ca (σ c)))
  go (fcover P Q arm) p eq′ = caseCov p eq′
    where
    caseCov : lp c ≡ fcover P Q arm → reactLF c ≡ doesF d lt → c ⇝ d
    caseCov refl eq″ = onQ (r2l c) refl eq″
      where
      onQ : (q : List Msg) → r2l c ≡ q → reactLF c ≡ doesF d lt → c ⇝ d
      onQ [] qeq eq‴ = onEmpty qeq eq‴
        where
        onEmpty : r2l c ≡ [] → reactLF c ≡ doesF d lt → c ⇝ d
        onEmpty refl eq⁴ = ⊥-elim (waitsF≢doesF eq⁴)
      onQ (lab false ∷ rest) qeq eq‴ = on0 qeq eq‴
        where
        on0 : r2l c ≡ lab false ∷ rest → reactLF c ≡ doesF d lt → c ⇝ d
        on0 refl eq⁴ = subst (_⇝_ c) (doesF-tgt eq⁴) (cover0-l refl eL refl)
      onQ (lab true ∷ rest) qeq eq‴ = on1 qeq eq‴
        where
        on1 : r2l c ≡ lab true ∷ rest → reactLF c ≡ doesF d lt → c ⇝ d
        on1 refl eq⁴ = subst (_⇝_ c) (doesF-tgt eq⁴) (cover1-l refl eL refl)
      onQ (pay w ca ∷ rest) qeq eq‴ = onBad qeq eq‴
        where
        onBad : r2l c ≡ pay w ca ∷ rest → reactLF c ≡ doesF d lt → c ⇝ d
        onBad refl eq⁴ = ⊥-elim (badsF≢doesF eq⁴)
  go (figet x P Q arm) p eq′ = caseIg p eq′
    where
    caseIg : lp c ≡ figet x P Q arm → reactLF c ≡ doesF d lt → c ⇝ d
    caseIg refl eq″ = onQ (r2l c) refl eq″
      where
      onQ : (q : List Msg) → r2l c ≡ q → reactLF c ≡ doesF d lt → c ⇝ d
      onQ [] qeq eq‴ = onEmpty qeq eq‴
        where
        onEmpty : r2l c ≡ [] → reactLF c ≡ doesF d lt → c ⇝ d
        onEmpty refl eq⁴ = ⊥-elim (waitsF≢doesF eq⁴)
      onQ (lab b ∷ rest) qeq eq‴ = onLab qeq eq‴
        where
        onLab : r2l c ≡ lab b ∷ rest → reactLF c ≡ doesF d lt → c ⇝ d
        onLab refl eq⁴ = ⊥-elim (badsF≢doesF eq⁴)
      onQ (pay w ca ∷ rest) qeq eq‴ = onPay qeq eq‴
        where
        onPay : r2l c ≡ pay w ca ∷ rest → reactLF c ≡ doesF d lt → c ⇝ d
        onPay refl eq⁴ with ty≟ w bit
        ... | no′ _ = ⊥-elim (badsF≢doesF eq⁴)
        ... | yes′ wb with asBit ca in beq
        ... | nothing = ⊥-elim (badsF≢doesF eq⁴)
        ... | just b0 =
          subst (_⇝_ c) (doesF-tgt eq⁴)
            (iget0-l refl eL (cong (λ t → pay t ca ∷ rest) wb)
                     (bit-sound beq) (extends-sound x ca (σ c)))
        ... | just b1 =
          subst (_⇝_ c) (doesF-tgt eq⁴)
            (iget1-l refl eL (cong (λ t → pay t ca ∷ rest) wb)
                     (bit-sound beq) (extends-sound x ca (σ c)))
  go (fmget A x ps mf) p eq′ = caseMg p eq′
    where
    caseMg : lp c ≡ fmget A x ps mf → reactLF c ≡ doesF d lt → c ⇝ d
    caseMg refl eq″ = onQ (r2l c) refl eq″
      where
      onQ : (q : List Msg) → r2l c ≡ q → reactLF c ≡ doesF d lt → c ⇝ d
      onQ [] qeq eq‴ = onEmpty qeq eq‴
        where
        onEmpty : r2l c ≡ [] → reactLF c ≡ doesF d lt → c ⇝ d
        onEmpty refl eq⁴ = ⊥-elim (waitsF≢doesF eq⁴)
      onQ (lab b ∷ rest) qeq eq‴ = onLab qeq eq‴
        where
        onLab : r2l c ≡ lab b ∷ rest → reactLF c ≡ doesF d lt → c ⇝ d
        onLab refl eq⁴ = ⊥-elim (badsF≢doesF eq⁴)
      onQ (pay w ca ∷ rest) qeq eq‴ = onPay qeq eq‴
        where
        onPay : r2l c ≡ pay w ca ∷ rest → reactLF c ≡ doesF d lt → c ⇝ d
        onPay refl eq⁴ with ty≟ (applyTy (σ c) A) w
        ... | no′ _ = ⊥-elim (badsF≢doesF eq⁴)
        ... | yes′ aw = onW aw
          where
          onW : applyTy (σ c) A ≡ w → c ⇝ d
          onW refl with farmOfCar ca ps in seq
          ... | nothing = ⊥-elim (badsF≢doesF eq⁴)
          ... | just (_ , _) =
            subst (_⇝_ c) (doesF-tgt eq⁴)
              (mget-l refl eL refl (inst-sound (σ c) A) (fselects-sound seq)
                      (extends-sound x ca (σ c)))

fromRF : ∀ {c d lt} → deadL c ≡ false → deadR c ≡ false →
         reactRF c ≡ doesF d lt → c ⇝ d
fromRF {c} {d} {lt} eL eR eq = go (rp c) refl eq
  where
  go : (P : FProc) → rp c ≡ P → reactRF c ≡ doesF d lt → c ⇝ d
  go fdone p eq′ = caseDone p eq′
    where
    caseDone : rp c ≡ fdone → reactRF c ≡ doesF d lt → c ⇝ d
    caseDone refl eq″ = ⊥-elim (waitsF≢doesF eq″)
  go fstop p eq′ = caseStop p eq′
    where
    caseStop : rp c ≡ fstop → reactRF c ≡ doesF d lt → c ⇝ d
    caseStop refl eq″ = ⊥-elim (waitsF≢doesF eq″)
  go (fput A v P) p eq′ = casePut p eq′
    where
    casePut : rp c ≡ fput A v P → reactRF c ≡ doesF d lt → c ⇝ d
    casePut refl eq″ with length (r2l c) <? cap c
    ... | no′ _ = ⊥-elim (waitsF≢doesF eq″)
    ... | yes′ room with sent? v
    ... | no′ _ = ⊥-elim (waitsF≢doesF eq″)
    ... | yes′ sv =
      subst (_⇝_ c) (doesF-tgt eq″)
        (put-r refl eR eL room (send-sound sv) (inst-sound (τ c) A)
               (prepared-sound (rv c) v))
  go (fpick0 P) p eq′ = casePick0 p eq′
    where
    casePick0 : rp c ≡ fpick0 P → reactRF c ≡ doesF d lt → c ⇝ d
    casePick0 refl eq″ with length (r2l c) <? cap c
    ... | no′ _ = ⊥-elim (waitsF≢doesF eq″)
    ... | yes′ room = subst (_⇝_ c) (doesF-tgt eq″) (pick0-r refl eR eL room)
  go (fpick1 P) p eq′ = casePick1 p eq′
    where
    casePick1 : rp c ≡ fpick1 P → reactRF c ≡ doesF d lt → c ⇝ d
    casePick1 refl eq″ with length (r2l c) <? cap c
    ... | no′ _ = ⊥-elim (waitsF≢doesF eq″)
    ... | yes′ room = subst (_⇝_ c) (doesF-tgt eq″) (pick1-r refl eR eL room)
  go (fget A x P arm) p eq′ = caseGet p eq′
    where
    caseGet : rp c ≡ fget A x P arm → reactRF c ≡ doesF d lt → c ⇝ d
    caseGet refl eq″ = onQ (l2r c) refl eq″
      where
      onQ : (q : List Msg) → l2r c ≡ q → reactRF c ≡ doesF d lt → c ⇝ d
      onQ [] qeq eq‴ = onEmpty qeq eq‴
        where
        onEmpty : l2r c ≡ [] → reactRF c ≡ doesF d lt → c ⇝ d
        onEmpty refl eq⁴ = ⊥-elim (waitsF≢doesF eq⁴)
      onQ (m ∷ rest) qeq eq‴ = onCons qeq eq‴
        where
        onCons : l2r c ≡ m ∷ rest → reactRF c ≡ doesF d lt → c ⇝ d
        onCons refl eq⁴ with takePay (τ c) A m in teq
        ... | tbad = ⊥-elim (badsF≢doesF eq⁴)
        ... | tpay ca =
          subst (_⇝_ c) (doesF-tgt eq⁴)
            (get-r refl eR (cong (_∷ rest) (pay-from (τ c) A m ca teq))
                   (inst-sound (τ c) A) (extends-sound x ca (τ c)))
  go (fcover P Q arm) p eq′ = caseCov p eq′
    where
    caseCov : rp c ≡ fcover P Q arm → reactRF c ≡ doesF d lt → c ⇝ d
    caseCov refl eq″ = onQ (l2r c) refl eq″
      where
      onQ : (q : List Msg) → l2r c ≡ q → reactRF c ≡ doesF d lt → c ⇝ d
      onQ [] qeq eq‴ = onEmpty qeq eq‴
        where
        onEmpty : l2r c ≡ [] → reactRF c ≡ doesF d lt → c ⇝ d
        onEmpty refl eq⁴ = ⊥-elim (waitsF≢doesF eq⁴)
      onQ (lab false ∷ rest) qeq eq‴ = on0 qeq eq‴
        where
        on0 : l2r c ≡ lab false ∷ rest → reactRF c ≡ doesF d lt → c ⇝ d
        on0 refl eq⁴ = subst (_⇝_ c) (doesF-tgt eq⁴) (cover0-r refl eR refl)
      onQ (lab true ∷ rest) qeq eq‴ = on1 qeq eq‴
        where
        on1 : l2r c ≡ lab true ∷ rest → reactRF c ≡ doesF d lt → c ⇝ d
        on1 refl eq⁴ = subst (_⇝_ c) (doesF-tgt eq⁴) (cover1-r refl eR refl)
      onQ (pay w ca ∷ rest) qeq eq‴ = onBad qeq eq‴
        where
        onBad : l2r c ≡ pay w ca ∷ rest → reactRF c ≡ doesF d lt → c ⇝ d
        onBad refl eq⁴ = ⊥-elim (badsF≢doesF eq⁴)
  go (figet x P Q arm) p eq′ = caseIg p eq′
    where
    caseIg : rp c ≡ figet x P Q arm → reactRF c ≡ doesF d lt → c ⇝ d
    caseIg refl eq″ = onQ (l2r c) refl eq″
      where
      onQ : (q : List Msg) → l2r c ≡ q → reactRF c ≡ doesF d lt → c ⇝ d
      onQ [] qeq eq‴ = onEmpty qeq eq‴
        where
        onEmpty : l2r c ≡ [] → reactRF c ≡ doesF d lt → c ⇝ d
        onEmpty refl eq⁴ = ⊥-elim (waitsF≢doesF eq⁴)
      onQ (lab b ∷ rest) qeq eq‴ = onLab qeq eq‴
        where
        onLab : l2r c ≡ lab b ∷ rest → reactRF c ≡ doesF d lt → c ⇝ d
        onLab refl eq⁴ = ⊥-elim (badsF≢doesF eq⁴)
      onQ (pay w ca ∷ rest) qeq eq‴ = onPay qeq eq‴
        where
        onPay : l2r c ≡ pay w ca ∷ rest → reactRF c ≡ doesF d lt → c ⇝ d
        onPay refl eq⁴ with ty≟ w bit
        ... | no′ _ = ⊥-elim (badsF≢doesF eq⁴)
        ... | yes′ wb with asBit ca in beq
        ... | nothing = ⊥-elim (badsF≢doesF eq⁴)
        ... | just b0 =
          subst (_⇝_ c) (doesF-tgt eq⁴)
            (iget0-r refl eR (cong (λ t → pay t ca ∷ rest) wb)
                     (bit-sound beq) (extends-sound x ca (τ c)))
        ... | just b1 =
          subst (_⇝_ c) (doesF-tgt eq⁴)
            (iget1-r refl eR (cong (λ t → pay t ca ∷ rest) wb)
                     (bit-sound beq) (extends-sound x ca (τ c)))
  go (fmget A x ps mf) p eq′ = caseMg p eq′
    where
    caseMg : rp c ≡ fmget A x ps mf → reactRF c ≡ doesF d lt → c ⇝ d
    caseMg refl eq″ = onQ (l2r c) refl eq″
      where
      onQ : (q : List Msg) → l2r c ≡ q → reactRF c ≡ doesF d lt → c ⇝ d
      onQ [] qeq eq‴ = onEmpty qeq eq‴
        where
        onEmpty : l2r c ≡ [] → reactRF c ≡ doesF d lt → c ⇝ d
        onEmpty refl eq⁴ = ⊥-elim (waitsF≢doesF eq⁴)
      onQ (lab b ∷ rest) qeq eq‴ = onLab qeq eq‴
        where
        onLab : l2r c ≡ lab b ∷ rest → reactRF c ≡ doesF d lt → c ⇝ d
        onLab refl eq⁴ = ⊥-elim (badsF≢doesF eq⁴)
      onQ (pay w ca ∷ rest) qeq eq‴ = onPay qeq eq‴
        where
        onPay : l2r c ≡ pay w ca ∷ rest → reactRF c ≡ doesF d lt → c ⇝ d
        onPay refl eq⁴ with ty≟ (applyTy (τ c) A) w
        ... | no′ _ = ⊥-elim (badsF≢doesF eq⁴)
        ... | yes′ aw = onW aw
          where
          onW : applyTy (τ c) A ≡ w → c ⇝ d
          onW refl with farmOfCar ca ps in seq
          ... | nothing = ⊥-elim (badsF≢doesF eq⁴)
          ... | just (_ , _) =
            subst (_⇝_ c) (doesF-tgt eq⁴)
              (mget-r refl eR refl (inst-sound (τ c) A) (fselects-sound seq)
                      (extends-sound x ca (τ c)))

data SideStepF (c d : FConf) : Set where
  onLF : (lt : fmeasure d < fmeasure c) → reactLF c ≡ doesF d lt → SideStepF c d
  onRF : (lt : fmeasure d < fmeasure c) → reactRF c ≡ doesF d lt → SideStepF c d

castSideF : ∀ {c d e} → e ≡ d → SideStepF c e → SideStepF c d
castSideF refl s = s

onSideLF : ∀ {c d e} → e ≡ d →
           Σ (fmeasure e < fmeasure c) (λ lt → reactLF c ≡ doesF e lt) →
           SideStepF c d
onSideLF eq (lt , pr) = castSideF eq (onLF lt pr)

onSideRF : ∀ {c d e} → e ≡ d →
           Σ (fmeasure e < fmeasure c) (λ lt → reactRF c ≡ doesF e lt) →
           SideStepF c d
onSideRF eq (lt , pr) = castSideF eq (onRF lt pr)

explore-soundF : ∀ {c d} → deadL c ≡ false → deadR c ≡ false → c ⟶ᶠ d → c ⇝ d
explore-soundF {c} {d} eL eR st with reactLF c in eqL | reactRF c in eqR
... | doesF c1 lt1 | doesF c2 lt2 = takeBoth st
  where
  takeBoth : StepAtF c (isGoF c1 lt1 ((c2 , lt2) ∷ [])) d → c ⇝ d
  takeBoth to0F = fromLF eL eR eqL
  takeBoth (toSF here) = fromRF eL eR eqR
  takeBoth (toSF (there ()))
... | doesF c1 lt1 | waitsF = takeL st
  where
  takeL : StepAtF c (isGoF c1 lt1 []) d → c ⇝ d
  takeL to0F = fromLF eL eR eqL
  takeL (toSF ())
... | waitsF | doesF c2 lt2 = takeR st
  where
  takeR : StepAtF c (isGoF c2 lt2 []) d → c ⇝ d
  takeR to0F = fromRF eL eR eqR
  takeR (toSF ())
... | badsF m | _ = noStep st
  where
  noStep : StepAtF c (isRecvF m sideL) d → c ⇝ d
  noStep ()
... | doesF _ _ | badsF m = noStep st
  where
  noStep : StepAtF c (isRecvF m sideR) d → c ⇝ d
  noStep ()
... | waitsF | badsF m = noStep st
  where
  noStep : StepAtF c (isRecvF m sideR) d → c ⇝ d
  noStep ()
... | waitsF | waitsF = ⊥-elim (no-idle st)
  where
  no-final : ∀ {a b hp hq e} → StepAtF c (isFinalF a b hp hq) e → ⊥
  no-final ()
  no-idle : StepAtF c (idleF c) d → ⊥
  no-idle st′ = go (fhalt? (lp c)) (fhalt? (rp c)) (l2r c) (r2l c) refl refl st′
    where
    go : (hL : Maybe (fhalt (lp c) ≡ true)) (hR : Maybe (fhalt (rp c) ≡ true))
         (lq rq : List Msg) (qL : l2r c ≡ lq) (qR : r2l c ≡ rq) →
         StepAtF c (idleOnF c hL hR lq rq qL qR) d → ⊥
    go (just _) (just _) [] [] _ _ st″ = no-final st″
    go (just _) (just _) [] (_ ∷ _) _ _ ()
    go (just _) (just _) (_ ∷ _) _ _ _ ()
    go (just _) nothing _ _ _ _ ()
    go nothing _ _ _ _ _ ()

side-⟶ᶠ : ∀ {c d} → SafeF c → SideStepF c d → c ⟶ᶠ d
side-⟶ᶠ {c} {d} safe (onLF lt p) = left p (reactRF c) refl
  where
  left : reactLF c ≡ doesF d lt → (a : ActF c) → reactRF c ≡ a → c ⟶ᶠ d
  left p′ (doesF _ _) eq rewrite p′ | eq = to0F
  left p′ waitsF eq rewrite p′ | eq = to0F
  left p′ (badsF m) eq = ⊥-elim (no-recvF safe (recvR p′ eq))
    where
    recvR : reactLF c ≡ doesF d lt → reactRF c ≡ badsF m →
            classifyF c ≡ isRecvF m sideR
    recvR p″ q =
      trans (cong (λ a → mergeF a (reactRF c)) p″)
            (cong (mergeF (doesF d lt)) q)
side-⟶ᶠ {c} {d} safe (onRF lt p) = right p (reactLF c) refl
  where
  right : reactRF c ≡ doesF d lt → (a : ActF c) → reactLF c ≡ a → c ⟶ᶠ d
  right p′ (doesF _ _) eq rewrite eq | p′ = toSF here
  right p′ waitsF eq rewrite eq | p′ = to0F
  right _ (badsF m) eq = ⊥-elim (no-recvF safe (cong (λ a → mergeF a (reactRF c)) eq))

safe-progressF : ∀ {c} → deadL c ≡ false → deadR c ≡ false →
                 SafeF c → FinalF c ⊎ Σ FConf (λ e → c ⇝ e)
safe-progressF eL eR safe with localF safe
... | lfinF a b hp hq _ =
  inj₁ (mkFinalF a b (live-halt eL refl hp) (live-halt eR refl hq))
... | lstepF e st = inj₂ (e , explore-soundF eL eR st)

------------------------------------------------------------------------
-- Direct crash-stop invariant and progress on `FConf`.
------------------------------------------------------------------------

record OkFD (c : FConf) : Set where
  field
    armsL : ArmsOk (mR c) (lp c)
    armsR : ArmsOk (mL c) (rp c)
    markL : deadL c ≡ true → mL c ≡ true
    markR : deadR c ≡ true → mR c ≡ true
    liveF : deadL c ≡ false → deadR c ≡ false → SafeF c

open OkFD

liveDeadFD : (d : FConf) → deadL d ≡ true ⊎ deadR d ≡ true →
             deadL d ≡ false → deadR d ≡ false → SafeF d
liveDeadFD _ (inj₁ eq) p _ = ⊥-elim (true≢false (trans (sym eq) p))
liveDeadFD _ (inj₂ eq) _ q = ⊥-elim (true≢false (trans (sym eq) q))

liveStepFD : ∀ {c} (d : FConf) (ok : OkFD c)
             (eL : deadL c ≡ false) (eR : deadR c ≡ false) →
             SideStepF c d →
             deadL d ≡ false → deadR d ≡ false → SafeF d
liveStepFD _ ok eL eR side _ _ =
  step-safeF (liveF ok eL eR) (side-⟶ᶠ (liveF ok eL eR) side)

keepFD : ∀ {c e} →
         mL e ≡ mL c → mR e ≡ mR c →
         deadL e ≡ deadL c → deadR e ≡ deadR c →
         OkFD c →
         ArmsOk (mR e) (lp e) → ArmsOk (mL e) (rp e) →
         (deadL e ≡ false → deadR e ≡ false → SafeF e) →
         OkFD e
keepFD refl refl refl refl ok aL aR lv = record
  { armsL = aL
  ; armsR = aR
  ; markL = markL ok
  ; markR = markR ok
  ; liveF = lv
  }

preserveFD : ∀ {c e} → OkFD c → c ⇝ e → OkFD e
preserveFD {c} {e = tgt} ok
  (put-l {v = v} {P = P} {B = B} {w = w} eq eL eR room snd i pr) =
  keepFD {e = tgt} refl refl refl refl ok
    (body-put (armsAt eq (armsL ok))) (armsR ok)
    (liveStepFD tgt ok eL eR
      (onSideLF (sym (put-targetLF {c = c} {v = v} {P = P} {B = B} {w = w} i pr))
                (reactLF-put {c = c} {v = v} {P = P} eq room (send-complete snd))))
preserveFD {c} {e = tgt} ok
  (put-r {v = v} {P = P} {B = B} {w = w} eq eR eL room snd i pr) =
  keepFD {e = tgt} refl refl refl refl ok
    (armsL ok) (body-put (armsAt eq (armsR ok)))
    (liveStepFD tgt ok eL eR
      (onSideRF (sym (put-targetRF {c = c} {v = v} {P = P} {B = B} {w = w} i pr))
                (reactRF-put {c = c} {v = v} {P = P} eq room (send-complete snd))))
preserveFD {e = tgt} ok (pick0-l eq eL eR room) =
  keepFD {e = tgt} refl refl refl refl ok
    (body-pick0 (armsAt eq (armsL ok))) (armsR ok)
    (liveStepFD tgt ok eL eR (let (lt , p) = reactLF-pick0 eq room in onLF lt p))
preserveFD {e = tgt} ok (pick1-l eq eL eR room) =
  keepFD {e = tgt} refl refl refl refl ok
    (body-pick1 (armsAt eq (armsL ok))) (armsR ok)
    (liveStepFD tgt ok eL eR (let (lt , p) = reactLF-pick1 eq room in onLF lt p))
preserveFD {e = tgt} ok (pick0-r eq eR eL room) =
  keepFD {e = tgt} refl refl refl refl ok
    (armsL ok) (body-pick0 (armsAt eq (armsR ok)))
    (liveStepFD tgt ok eL eR (let (lt , p) = reactRF-pick0 eq room in onRF lt p))
preserveFD {e = tgt} ok (pick1-r eq eR eL room) =
  keepFD {e = tgt} refl refl refl refl ok
    (armsL ok) (body-pick1 (armsAt eq (armsR ok)))
    (liveStepFD tgt ok eL eR (let (lt , p) = reactRF-pick1 eq room in onRF lt p))

preserveFD {c} {e = tgt} ok
  (get-l {x = x} {P = P} {rest = rest} {ca = ca} {σ′ = σ′} eq eL q i ex)
  with deadR c in eR
... | true =
  keepFD {e = tgt} refl refl refl refl ok
    (body-get (armsAt eq (armsL ok))) (armsR ok) (liveDeadFD tgt (inj₂ eR))
... | false =
  keepFD {e = tgt} refl refl refl refl ok
    (body-get (armsAt eq (armsL ok))) (armsR ok)
    (liveStepFD tgt ok eL eR
      (onSideLF (sym (get-targetLF {c = c} {x = x} {P = P} {rest = rest} {ca = ca} {σ′ = σ′} ex))
                (reactLF-get eq (queue-tyF i q))))
preserveFD {c} {e = tgt} ok
  (get-r {x = x} {P = P} {rest = rest} {ca = ca} {τ′ = τ′} eq eR q i ex)
  with deadL c in eL
... | true =
  keepFD {e = tgt} refl refl refl refl ok
    (armsL ok) (body-get (armsAt eq (armsR ok))) (liveDeadFD tgt (inj₁ eL))
... | false =
  keepFD {e = tgt} refl refl refl refl ok
    (armsL ok) (body-get (armsAt eq (armsR ok)))
    (liveStepFD tgt ok eL eR
      (onSideRF (sym (get-targetRF {c = c} {x = x} {P = P} {rest = rest} {ca = ca} {τ′ = τ′} ex))
                (reactRF-get eq (queue-tyF i q))))

preserveFD {c} {e = tgt} ok (cover0-l eq eL q) with deadR c in eR
... | true =
  keepFD {e = tgt} refl refl refl refl ok
    (proj₁ (body-cover (armsAt eq (armsL ok)))) (armsR ok) (liveDeadFD tgt (inj₂ eR))
... | false =
  keepFD {e = tgt} refl refl refl refl ok
    (proj₁ (body-cover (armsAt eq (armsL ok)))) (armsR ok)
    (liveStepFD tgt ok eL eR (let (lt , p) = reactLF-cov0 eq q in onLF lt p))
preserveFD {c} {e = tgt} ok (cover1-l eq eL q) with deadR c in eR
... | true =
  keepFD {e = tgt} refl refl refl refl ok
    (proj₂ (body-cover (armsAt eq (armsL ok)))) (armsR ok) (liveDeadFD tgt (inj₂ eR))
... | false =
  keepFD {e = tgt} refl refl refl refl ok
    (proj₂ (body-cover (armsAt eq (armsL ok)))) (armsR ok)
    (liveStepFD tgt ok eL eR (let (lt , p) = reactLF-cov1 eq q in onLF lt p))
preserveFD {c} {e = tgt} ok (cover0-r eq eR q) with deadL c in eL
... | true =
  keepFD {e = tgt} refl refl refl refl ok
    (armsL ok) (proj₁ (body-cover (armsAt eq (armsR ok)))) (liveDeadFD tgt (inj₁ eL))
... | false =
  keepFD {e = tgt} refl refl refl refl ok
    (armsL ok) (proj₁ (body-cover (armsAt eq (armsR ok))))
    (liveStepFD tgt ok eL eR (let (lt , p) = reactRF-cov0 eq q in onRF lt p))
preserveFD {c} {e = tgt} ok (cover1-r eq eR q) with deadL c in eL
... | true =
  keepFD {e = tgt} refl refl refl refl ok
    (armsL ok) (proj₂ (body-cover (armsAt eq (armsR ok)))) (liveDeadFD tgt (inj₁ eL))
... | false =
  keepFD {e = tgt} refl refl refl refl ok
    (armsL ok) (proj₂ (body-cover (armsAt eq (armsR ok))))
    (liveStepFD tgt ok eL eR (let (lt , p) = reactRF-cov1 eq q in onRF lt p))

preserveFD {c} {e = tgt} ok
  (iget0-l {x = x} {P = P} {rest = rest} {ca = ca} {σ′ = σ′} eq eL q b ex)
  with deadR c in eR
... | true =
  keepFD {e = tgt} refl refl refl refl ok
    (proj₁ (body-iget (armsAt eq (armsL ok)))) (armsR ok) (liveDeadFD tgt (inj₂ eR))
... | false =
  keepFD {e = tgt} refl refl refl refl ok
    (proj₁ (body-iget (armsAt eq (armsL ok)))) (armsR ok)
    (liveStepFD tgt ok eL eR
      (onSideLF (sym (get-targetLF {c = c} {x = x} {P = P} {rest = rest} {ca = ca} {σ′ = σ′} ex))
                (reactLF-ig0 eq q (bit-complete b))))
preserveFD {c} {e = tgt} ok
  (iget1-l {x = x} {Q = Q} {rest = rest} {ca = ca} {σ′ = σ′} eq eL q b ex)
  with deadR c in eR
... | true =
  keepFD {e = tgt} refl refl refl refl ok
    (proj₂ (body-iget (armsAt eq (armsL ok)))) (armsR ok) (liveDeadFD tgt (inj₂ eR))
... | false =
  keepFD {e = tgt} refl refl refl refl ok
    (proj₂ (body-iget (armsAt eq (armsL ok)))) (armsR ok)
    (liveStepFD tgt ok eL eR
      (onSideLF (sym (get-targetLF {c = c} {x = x} {P = Q} {rest = rest} {ca = ca} {σ′ = σ′} ex))
                (reactLF-ig1 eq q (bit-complete b))))
preserveFD {c} {e = tgt} ok
  (iget0-r {x = x} {P = P} {rest = rest} {ca = ca} {τ′ = τ′} eq eR q b ex)
  with deadL c in eL
... | true =
  keepFD {e = tgt} refl refl refl refl ok
    (armsL ok) (proj₁ (body-iget (armsAt eq (armsR ok)))) (liveDeadFD tgt (inj₁ eL))
... | false =
  keepFD {e = tgt} refl refl refl refl ok
    (armsL ok) (proj₁ (body-iget (armsAt eq (armsR ok))))
    (liveStepFD tgt ok eL eR
      (onSideRF (sym (get-targetRF {c = c} {x = x} {P = P} {rest = rest} {ca = ca} {τ′ = τ′} ex))
                (reactRF-ig0 eq q (bit-complete b))))
preserveFD {c} {e = tgt} ok
  (iget1-r {x = x} {Q = Q} {rest = rest} {ca = ca} {τ′ = τ′} eq eR q b ex)
  with deadL c in eL
... | true =
  keepFD {e = tgt} refl refl refl refl ok
    (armsL ok) (proj₂ (body-iget (armsAt eq (armsR ok)))) (liveDeadFD tgt (inj₁ eL))
... | false =
  keepFD {e = tgt} refl refl refl refl ok
    (armsL ok) (proj₂ (body-iget (armsAt eq (armsR ok))))
    (liveStepFD tgt ok eL eR
      (onSideRF (sym (get-targetRF {c = c} {x = x} {P = Q} {rest = rest} {ca = ca} {τ′ = τ′} ex))
                (reactRF-ig1 eq q (bit-complete b))))

preserveFD {c} {e = tgt} ok
  (mget-l {x = x} {R = R} {rest = rest} {ca = ca} {σ′ = σ′} eq eL q i fsel@(fselects _ pk) ex)
  with deadR c in eR
... | true =
  keepFD {e = tgt} refl refl refl refl ok
    (arms-fpicks (mget-arms (armsAt eq (armsL ok))) pk)
    (armsR ok) (liveDeadFD tgt (inj₂ eR))
... | false with fselects-complete fsel
... | bd , aeq =
  keepFD {e = tgt} refl refl refl refl ok
    (arms-fpicks (mget-arms (armsAt eq (armsL ok))) pk)
    (armsR ok)
    (liveStepFD tgt ok eL eR
      (onSideLF (sym (get-targetLF {c = c} {x = x} {P = R} {rest = rest} {ca = ca} {σ′ = σ′} ex))
                (reactLF-mg {le = bd} eq (queue-tyF i q) aeq)))
preserveFD {c} {e = tgt} ok
  (mget-r {x = x} {R = R} {rest = rest} {ca = ca} {τ′ = τ′} eq eR q i fsel@(fselects _ pk) ex)
  with deadL c in eL
... | true =
  keepFD {e = tgt} refl refl refl refl ok
    (armsL ok) (arms-fpicks (mget-arms (armsAt eq (armsR ok))) pk)
    (liveDeadFD tgt (inj₁ eL))
... | false with fselects-complete fsel
... | bd , aeq =
  keepFD {e = tgt} refl refl refl refl ok
    (armsL ok) (arms-fpicks (mget-arms (armsAt eq (armsR ok))) pk)
    (liveStepFD tgt ok eL eR
      (onSideRF (sym (get-targetRF {c = c} {x = x} {P = R} {rest = rest} {ca = ca} {τ′ = τ′} ex))
                (reactRF-mg {le = bd} eq (queue-tyF i q) aeq)))

preserveFD ok (crash-l _ mEq _) = record
  { armsL = armsL ok
  ; armsR = armsR ok
  ; markL = λ _ → mEq
  ; markR = markR ok
  ; liveF = λ p _ → ⊥-elim (true≢false p)
  }
preserveFD ok (crash-r _ mEq _) = record
  { armsL = armsL ok
  ; armsR = armsR ok
  ; markL = markL ok
  ; markR = λ _ → mEq
  ; liveF = λ _ q → ⊥-elim (true≢false q)
  }

preserveFD {e = tgt} ok (drop-l2r _ d) =
  keepFD {e = tgt} refl refl refl refl ok (armsL ok) (armsR ok) (liveDeadFD tgt d)
preserveFD {e = tgt} ok (drop-r2l _ d) =
  keepFD {e = tgt} refl refl refl refl ok (armsL ok) (armsR ok) (liveDeadFD tgt d)

preserveFD {e = tgt} ok (putL-gone eq _ eR) =
  keepFD {e = tgt} refl refl refl refl ok (body-put (armsAt eq (armsL ok))) (armsR ok)
    (liveDeadFD tgt (inj₂ eR))
preserveFD {e = tgt} ok (putR-gone eq _ eL) =
  keepFD {e = tgt} refl refl refl refl ok (armsL ok) (body-put (armsAt eq (armsR ok)))
    (liveDeadFD tgt (inj₁ eL))
preserveFD {e = tgt} ok (pick0L-gone eq _ eR) =
  keepFD {e = tgt} refl refl refl refl ok (body-pick0 (armsAt eq (armsL ok))) (armsR ok)
    (liveDeadFD tgt (inj₂ eR))
preserveFD {e = tgt} ok (pick1L-gone eq _ eR) =
  keepFD {e = tgt} refl refl refl refl ok (body-pick1 (armsAt eq (armsL ok))) (armsR ok)
    (liveDeadFD tgt (inj₂ eR))
preserveFD {e = tgt} ok (pick0R-gone eq _ eL) =
  keepFD {e = tgt} refl refl refl refl ok (armsL ok) (body-pick0 (armsAt eq (armsR ok)))
    (liveDeadFD tgt (inj₁ eL))
preserveFD {e = tgt} ok (pick1R-gone eq _ eL) =
  keepFD {e = tgt} refl refl refl refl ok (armsL ok) (body-pick1 (armsAt eq (armsR ok)))
    (liveDeadFD tgt (inj₁ eL))

preserveFD {e = tgt} ok (failL-get eq _ eR _) =
  keepFD {e = tgt} refl refl refl refl ok (arm-get (markR ok eR) (armsAt eq (armsL ok)))
    (armsR ok) (liveDeadFD tgt (inj₂ eR))
preserveFD {e = tgt} ok (failR-get eq _ eL _) =
  keepFD {e = tgt} refl refl refl refl ok (armsL ok)
    (arm-get (markL ok eL) (armsAt eq (armsR ok))) (liveDeadFD tgt (inj₁ eL))
preserveFD {e = tgt} ok (failL-cover eq _ eR _) =
  keepFD {e = tgt} refl refl refl refl ok (arm-cover (markR ok eR) (armsAt eq (armsL ok)))
    (armsR ok) (liveDeadFD tgt (inj₂ eR))
preserveFD {e = tgt} ok (failR-cover eq _ eL _) =
  keepFD {e = tgt} refl refl refl refl ok (armsL ok)
    (arm-cover (markL ok eL) (armsAt eq (armsR ok))) (liveDeadFD tgt (inj₁ eL))
preserveFD {e = tgt} ok (failL-iget eq _ eR _) =
  keepFD {e = tgt} refl refl refl refl ok (arm-iget (markR ok eR) (armsAt eq (armsL ok)))
    (armsR ok) (liveDeadFD tgt (inj₂ eR))
preserveFD {e = tgt} ok (failR-iget eq _ eL _) =
  keepFD {e = tgt} refl refl refl refl ok (armsL ok)
    (arm-iget (markL ok eL) (armsAt eq (armsR ok))) (liveDeadFD tgt (inj₁ eL))
preserveFD {e = tgt} ok (failL-mget eq _ eR _) =
  keepFD {e = tgt} refl refl refl refl ok (arm-mget (markR ok eR) (armsAt eq (armsL ok)))
    (armsR ok) (liveDeadFD tgt (inj₂ eR))
preserveFD {e = tgt} ok (failR-mget eq _ eL _) =
  keepFD {e = tgt} refl refl refl refl ok (armsL ok)
    (arm-mget (markL ok eL) (armsAt eq (armsR ok))) (liveDeadFD tgt (inj₁ eL))

soloLFD : ∀ {c} (ok : OkFD c) → deadL c ≡ false → deadR c ≡ true →
          l2r c ≡ [] → r2l c ≡ [] →
          FinalF c ⊎ Σ FConf (λ e → c ⇝ e)
soloLFD {c} ok eL eR qL qR =
  go (lp c) (armsTrue (markR ok eR) (armsL ok)) refl
  where
  go : (P : FProc) → ArmsOk true P → lp c ≡ P →
       FinalF c ⊎ Σ FConf (λ e → c ⇝ e)
  go fdone _ eq =
    inj₁ (mkFinalF qL qR (live-halt eL eq refl) (stopped-yes eR))
  go fstop _ eq =
    inj₁ (mkFinalF qL qR (live-halt eL eq refl) (stopped-yes eR))
  go (fput _ _ _) (ArmsOk.ok-put _) eq = inj₂ (seen (putL-gone eq eL eR))
  go (fpick0 _) (ArmsOk.ok-pick0 _) eq = inj₂ (seen (pick0L-gone eq eL eR))
  go (fpick1 _) (ArmsOk.ok-pick1 _) eq = inj₂ (seen (pick1L-gone eq eL eR))
  go (fget _ _ _ nothing) () _
  go (fget _ _ _ (just _)) _ eq = inj₂ (seen (failL-get eq eL eR qR))
  go (fcover _ _ nothing) () _
  go (fcover _ _ (just _)) _ eq = inj₂ (seen (failL-cover eq eL eR qR))
  go (figet _ _ _ nothing) () _
  go (figet _ _ _ (just _)) _ eq = inj₂ (seen (failL-iget eq eL eR qR))
  go (fmget _ _ _ nothing) () _
  go (fmget _ _ _ (just _)) _ eq = inj₂ (seen (failL-mget eq eL eR qR))

soloRFD : ∀ {c} (ok : OkFD c) → deadR c ≡ false → deadL c ≡ true →
          l2r c ≡ [] → r2l c ≡ [] →
          FinalF c ⊎ Σ FConf (λ e → c ⇝ e)
soloRFD {c} ok eR eL qL qR =
  go (rp c) (armsTrue (markL ok eL) (armsR ok)) refl
  where
  go : (P : FProc) → ArmsOk true P → rp c ≡ P →
       FinalF c ⊎ Σ FConf (λ e → c ⇝ e)
  go fdone _ eq =
    inj₁ (mkFinalF qL qR (stopped-yes eL) (live-halt eR eq refl))
  go fstop _ eq =
    inj₁ (mkFinalF qL qR (stopped-yes eL) (live-halt eR eq refl))
  go (fput _ _ _) (ArmsOk.ok-put _) eq = inj₂ (seen (putR-gone eq eR eL))
  go (fpick0 _) (ArmsOk.ok-pick0 _) eq = inj₂ (seen (pick0R-gone eq eR eL))
  go (fpick1 _) (ArmsOk.ok-pick1 _) eq = inj₂ (seen (pick1R-gone eq eR eL))
  go (fget _ _ _ nothing) () _
  go (fget _ _ _ (just _)) _ eq = inj₂ (seen (failR-get eq eR eL qL))
  go (fcover _ _ nothing) () _
  go (fcover _ _ (just _)) _ eq = inj₂ (seen (failR-cover eq eR eL qL))
  go (figet _ _ _ nothing) () _
  go (figet _ _ _ (just _)) _ eq = inj₂ (seen (failR-iget eq eR eL qL))
  go (fmget _ _ _ nothing) () _
  go (fmget _ _ _ (just _)) _ eq = inj₂ (seen (failR-mget eq eR eL qL))

progress-bothFD : ∀ {c} → deadL c ≡ true → deadR c ≡ true →
                  FinalF c ⊎ Σ FConf (λ e → c ⇝ e)
progress-bothFD {c} eL eR with l2r c in qL | r2l c in qR
... | [] | [] = inj₁ (mkFinalF qL qR (stopped-yes eL) (stopped-yes eR))
... | _ ∷ _ | _ = inj₂ (seen (drop-l2r qL (inj₁ eL)))
... | [] | _ ∷ _ = inj₂ (seen (drop-r2l qR (inj₁ eL)))

progress-rightFD : ∀ {c} (ok : OkFD c) → deadL c ≡ false → deadR c ≡ true →
                   FinalF c ⊎ Σ FConf (λ e → c ⇝ e)
progress-rightFD {c} ok eL eR with l2r c in qL | r2l c in qR
... | _ ∷ _ | _ = inj₂ (seen (drop-l2r qL (inj₂ eR)))
... | [] | _ ∷ _ = inj₂ (seen (drop-r2l qR (inj₂ eR)))
... | [] | [] = soloLFD ok eL eR qL qR

progress-leftFD : ∀ {c} (ok : OkFD c) → deadL c ≡ true → deadR c ≡ false →
                  FinalF c ⊎ Σ FConf (λ e → c ⇝ e)
progress-leftFD {c} ok eL eR with l2r c in qL | r2l c in qR
... | _ ∷ _ | _ = inj₂ (seen (drop-l2r qL (inj₁ eL)))
... | [] | _ ∷ _ = inj₂ (seen (drop-r2l qR (inj₁ eL)))
... | [] | [] = soloRFD ok eR eL qL qR

progressFD : ∀ {c} → OkFD c → FinalF c ⊎ Σ FConf (λ e → c ⇝ e)
progressFD {c} ok with deadL c in eL | deadR c in eR
... | false | false = safe-progressF eL eR (liveF ok eL eR)
... | true | true = progress-bothFD eL eR
... | false | true = progress-rightFD ok eL eR
... | true | false = progress-leftFD ok eL eR

okInitFD : ∀ k mL₀ mR₀ P Q →
           ArmsOk mR₀ P → ArmsOk mL₀ Q →
           kindF (checkF (initF k mL₀ mR₀ P Q)) ≡ is-yes →
           OkFD (initF k mL₀ mR₀ P Q)
okInitFD k mL₀ mR₀ P Q aL aR eq = record
  { armsL = aL
  ; armsR = aR
  ; markL = λ ()
  ; markR = λ ()
  ; liveF = λ _ _ → fromYesF (checkF (initF k mL₀ mR₀ P Q)) eq
  }

fail-direct :
  ∀ k mL₀ mR₀ (P Q : FProc) →
  ArmsOk mR₀ P → ArmsOk mL₀ Q →
  kindF (checkF (initF k mL₀ mR₀ P Q)) ≡ is-yes →
  ∀ {d} → ReachF (initF k mL₀ mR₀ P Q) d →
  FinalF d ⊎ Σ FConf (λ e → d ⇝ e)
fail-direct k mL₀ mR₀ P Q aL aR eq r =
  walk (okInitFD k mL₀ mR₀ P Q aL aR eq) r
  where
  walk : ∀ {c d} → OkFD c → ReachF c d → FinalF d ⊎ Σ FConf (λ e → d ⇝ e)
  walk ok ρhere = progressFD ok
  walk ok (ρthere st r′) = walk (preserveFD ok st) r′

fail-noreception-direct :
  ∀ k mL₀ mR₀ (P Q : FProc) →
  ArmsOk mR₀ P → ArmsOk mL₀ Q →
  kindF (checkF (initF k mL₀ mR₀ P Q)) ≡ is-yes →
  ∀ {d} → ReachF (initF k mL₀ mR₀ P Q) d →
  deadL d ≡ false → deadR d ≡ false →
  ∀ {m s} → classifyF d ≡ isRecvF m s → ⊥
fail-noreception-direct k mL₀ mR₀ P Q aL aR eq r eL′ eR′ cl =
  no-recvF (along (okInitFD k mL₀ mR₀ P Q aL aR eq) r eL′ eR′) cl
  where
  along : ∀ {c d} → OkFD c → ReachF c d →
          deadL d ≡ false → deadR d ≡ false → SafeF d
  along ok ρhere eL″ eR″ = liveF ok eL″ eR″
  along ok (ρthere st r′) eL″ eR″ = along (preserveFD ok st) r′ eL″ eR″

------------------------------------------------------------------------
-- Combined direct Boolean acceptance over `(P, Q : FProc)`.
------------------------------------------------------------------------

isYesKind : Kind → Bool
isYesKind is-yes = true
isYesKind is-recv = false
isYesKind is-orphan = false
isYesKind is-dead = false

kind-from-yes : ∀ {k} → isYesKind k ≡ true → k ≡ is-yes
kind-from-yes {is-yes} _ = refl
kind-from-yes {is-recv} ()
kind-from-yes {is-orphan} ()
kind-from-yes {is-dead} ()

andL : ∀ (a b : Bool) → a ∧ b ≡ true → a ≡ true
andL true _ _ = refl
andL false _ ()

andR : ∀ (a b : Bool) → a ∧ b ≡ true → b ≡ true
andR true true _ = refl
andR true false ()
andR false _ ()

arms-ofF : ∀ {m P} → does (arms? m P) ≡ true → ArmsOk m P
arms-ofF {m} {P} eq with arms? m P
... | yes′ p = p
... | no′ _ = ⊥-elim (false≢true eq)

acceptAsyncF : ℕ → Bool → Bool → FProc → FProc → Bool
acceptAsyncF k mL₀ mR₀ P Q =
  does (arms? mR₀ P) ∧
  (does (arms? mL₀ Q) ∧ isYesKind (kindF (checkF (initF k mL₀ mR₀ P Q))))

accept-fail-direct :
  ∀ k mL₀ mR₀ (P Q : FProc) →
  acceptAsyncF k mL₀ mR₀ P Q ≡ true →
  ∀ {d} → ReachF (initF k mL₀ mR₀ P Q) d →
  FinalF d ⊎ Σ FConf (λ e → d ⇝ e)
accept-fail-direct k mL₀ mR₀ P Q acc r =
  let a1 = andL (does (arms? mR₀ P)) _ acc
      rest = andR (does (arms? mR₀ P)) _ acc
      a2 = andL (does (arms? mL₀ Q)) _ rest
      ky = kind-from-yes (andR (does (arms? mL₀ Q)) _ rest)
  in fail-direct k mL₀ mR₀ P Q (arms-ofF a1) (arms-ofF a2) ky r

------------------------------------------------------------------------
-- Direct counterexample to post-crash no-reception, and concrete
-- `may fail` meetings checked directly on `FConf`.
------------------------------------------------------------------------

dex-checkF : kindF (checkF (initF k3 false true dexL dexR)) ≡ is-yes
dex-checkF = refl

dex-recvF : classifyF dex4 ≡ isRecvF msg1 sideL
dex-recvF = refl

unrestricted-noreception-direct-false :
  (∀ k mL₀ mR₀ (P Q : FProc) →
     ArmsOk mR₀ P → ArmsOk mL₀ Q →
     kindF (checkF (initF k mL₀ mR₀ P Q)) ≡ is-yes →
     ∀ {d} → ReachF (initF k mL₀ mR₀ P Q) d →
     ∀ {m s} → classifyF d ≡ isRecvF m s → ⊥) → ⊥
unrestricted-noreception-direct-false claim =
  claim k3 false true dexL dexR
    (arms-ofF refl) (arms-ofF refl) dex-checkF dex-reach dex-recvF

ex-control-direct : acceptAsyncF k1 false false ctlS ctlT ≡ true
ex-control-direct = refl

ex-free-direct : acceptAsyncF k1 false true freeS freeT ≡ true
ex-free-direct = refl

ex-hold-direct : acceptAsyncF k1 false true holdS freeT ≡ true
ex-hold-direct = refl

ex-send-direct : acceptAsyncF k1 false true sendS sendT ≡ true
ex-send-direct = refl

ex-missing-direct : acceptAsyncF k1 false true missS freeT ≡ false
ex-missing-direct = refl
