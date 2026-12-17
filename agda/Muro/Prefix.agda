------------------------------------------------------------------------
-- A list of directed moves is a legal prefix of a finite protocol.
--
-- Every constructor of `Muro.Session.Proto` is covered: `end`, `send`,
-- `recv`, `dsend`, `drecv`, `esend`, `erecv`, `isend`, `irecv`,
-- `choose`, `branch`, and `pcase`. A move is a value sent or received,
-- or a label that selects an arm. The empty list is a legal prefix of
-- every protocol.
--
-- A dependent `Nat` sent or received (`dsend` / `drecv` at `nat`)
-- instantiates later vector lengths and evidence bounds that name it,
-- with lexical shadowing under inner binders of the same name. An
-- immediate `pcase (byVal y)` continuation resolves to the arm named
-- by the exchanged constructor, bit, or bounded numeral when `y` is
-- the binder just exchanged and that label appears in the arm list.
-- Any other `pcase` continuation (`byRun`, `bySplit`, another name, or
-- a missing arm) is reached as a resting protocol: the empty tail
-- stops there, and no further move steps a `pcase` head. An evidence
-- action requires a closed numeral bound (either written as `nlit w`
-- or instantiated to one by an earlier dependent `Nat`) and a value at
-- most `w`; an unresolved variable bound allows no move. An indexed
-- bit (`isend` / `irecv`) steps on `b0` to the left arm and on `b1` to
-- the right arm.
--
-- `Leg` is the inductive specification. `accept` decides it, and
-- `accept-sound` says every accepted list has a derivation.
-- `accept-complete` in `Muro.Deriv` proves completeness via the
-- Brzozowski derivative (`accept-δ*`).
--
-- This is not a source syntax. None of these constructors is added to
-- `Tm`. Guarded recursive protocols live in `Muro.DerivRec` and
-- `Muro.DerivAdeq`. Named session continuations, `byRun` / `bySplit`
-- case evaluation, and the numeric positions of the C stepper are not
-- part of this judgment. The Elixir checker (`lib/muro/prefix.ex`) is
-- a separate implementation and does not compute this derivative.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.Prefix where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; _≤_; z≤n; s≤s)
  renaming (zero to nzero; suc to nsuc)
open import Data.Nat.Properties using () renaming (_≤?_ to _≤?ℕ_)
open import Data.Nat.Show using (show)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.String.Base using (String)
open import Data.String.Properties using () renaming (_≟_ to _≟s_)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Nullary.Decidable.Core
  using () renaming (yes to yes′; no to no′)

open import Muro.Session using (
  Proto; Ty; Fields; noFields; named; NExp; nlit; nvar;
  Scrut; byVal; byRun; bySplit;
  Val; fits; toℕ; valCtor;
  end; send; recv; dsend; drecv; esend; erecv;
  isend; irecv; choose; branch; pcase;
  nat; bit; unit; pair; vec; dat;
  zero; suc; b0; b1; tt; rep; con; ty≟;
  Decl; mkDecl; Ctor; ctor; Spine; snil)
  renaming (rec to trec)

------------------------------------------------------------------------
-- A directed move. `out` is send. `inn` is receive. `say` carries a
-- value of the payload type. `sel` carries the bit that selects an
-- arm: `b0` is the left arm and `b1` is the right arm.
------------------------------------------------------------------------

data Dir : Set where
  out : Dir
  inn : Dir

data Mv : Set where
  say : Dir → (A : Ty) → Val A → Mv
  sel : Dir → Val bit → Mv

------------------------------------------------------------------------
-- Closed `Nat` index environments. A dependent `Nat` move binds its
-- name to `toℕ v`; any other binder of that name drops an outer `Nat`
-- binding so shadowed vector lengths are not instantiated.
------------------------------------------------------------------------

CIdx : Set
CIdx = List (String × ℕ)

lookupC : String → CIdx → Maybe ℕ
lookupC _ [] = nothing
lookupC x ((y , n) ∷ ρ) with x ≟s y
... | yes′ _ = just n
... | no′ _ = lookupC x ρ

dropC : String → CIdx → CIdx
dropC _ [] = []
dropC x ((y , n) ∷ ρ) with x ≟s y
... | yes′ _ = dropC x ρ
... | no′ _ = (y , n) ∷ dropC x ρ

extValC : String → (A : Ty) → Val A → CIdx → CIdx
extValC x nat v ρ = (x , toℕ v) ∷ dropC x ρ
extValC x bit _ ρ = dropC x ρ
extValC x unit _ ρ = dropC x ρ
extValC x (pair _ _) _ ρ = dropC x ρ
extValC x (trec _) _ ρ = dropC x ρ
extValC x (vec _ _) _ ρ = dropC x ρ
extValC x (dat _ _) _ ρ = dropC x ρ

subN : CIdx → NExp → NExp
subN _ (nlit n) = nlit n
subN ρ (nvar x) with lookupC x ρ
... | just n = nlit n
... | nothing = nvar x

mutual
  subTy : CIdx → Ty → Ty
  subTy _ nat = nat
  subTy _ bit = bit
  subTy _ unit = unit
  subTy ρ (pair A B) = pair (subTy ρ A) (subTy ρ B)
  subTy ρ (trec fs) = trec (subFields ρ fs)
  subTy ρ (vec A e) = vec (subTy ρ A) (subN ρ e)
  subTy ρ (dat d as) = dat d (subTys ρ as)

  subFields : CIdx → Fields → Fields
  subFields _ noFields = noFields
  subFields ρ (named n A fs) = named n (subTy ρ A) (subFields ρ fs)

  subTys : CIdx → List Ty → List Ty
  subTys _ [] = []
  subTys ρ (A ∷ as) = subTy ρ A ∷ subTys ρ as

mutual
  subProto : CIdx → Proto → Proto
  subProto _ end = end
  subProto ρ (send A S) = send (subTy ρ A) (subProto ρ S)
  subProto ρ (recv A S) = recv (subTy ρ A) (subProto ρ S)
  subProto ρ (dsend y A S) = dsend y (subTy ρ A) (subProto (dropC y ρ) S)
  subProto ρ (drecv y A S) = drecv y (subTy ρ A) (subProto (dropC y ρ) S)
  subProto ρ (esend y e S) = esend y (subN ρ e) (subProto ρ S)
  subProto ρ (erecv y e S) = erecv y (subN ρ e) (subProto ρ S)
  subProto ρ (isend y S T) = isend y (subProto (dropC y ρ) S) (subProto (dropC y ρ) T)
  subProto ρ (irecv y S T) = irecv y (subProto (dropC y ρ) S) (subProto (dropC y ρ) T)
  subProto ρ (choose S T) = choose (subProto ρ S) (subProto ρ T)
  subProto ρ (branch S T) = branch (subProto ρ S) (subProto ρ T)
  subProto ρ (pcase scrut arms) = pcase scrut (subArms ρ arms)

  subArms : CIdx → List (String × Proto) → List (String × Proto)
  subArms _ [] = []
  subArms ρ ((c , S) ∷ as) = (c , subProto ρ S) ∷ subArms ρ as

subDep : String → (A : Ty) → Val A → Proto → Proto
subDep x nat v S = subProto ((x , toℕ v) ∷ []) S
subDep _ bit _ S = S
subDep _ unit _ S = S
subDep _ (pair _ _) _ S = S
subDep _ (trec _) _ S = S
subDep _ (vec _ _) _ S = S
subDep _ (dat _ _) _ S = S

------------------------------------------------------------------------
-- Arm lookup and case resolution. `ArmAt` and `NoArm` are polymorphic
-- in the arm target so finite `Proto` arms and `Muro.DerivRec` table
-- indices share the same relation and lookup function.
------------------------------------------------------------------------

data ArmAt {A : Set} (c : String) : List (String × A) → A → Set where
  arm-here  : ∀ {d x as} → c ≡ d → ArmAt c ((d , x) ∷ as) x
  arm-there : ∀ {d y as x} → c ≢ d → ArmAt c as x → ArmAt c ((d , y) ∷ as) x

data NoArm {A : Set} (c : String) : List (String × A) → Set where
  no-nil  : NoArm c []
  no-cons : ∀ {d y as} → c ≢ d → NoArm c as → NoArm c ((d , y) ∷ as)

findArm : ∀ {A : Set} → String → List (String × A) → Maybe A
findArm _ [] = nothing
findArm c ((d , x) ∷ as) with c ≟s d
... | yes′ _ = just x
... | no′ _ = findArm c as

just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
just-inj refl = refl

nothing≢just : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
nothing≢just ()

just≢nothing : ∀ {A : Set} {x : A} → just x ≡ nothing → ⊥
just≢nothing ()

armAt-find : ∀ {A : Set} {c : String} {as : List (String × A)} {x : A} →
  ArmAt c as x → findArm c as ≡ just x
armAt-find {c = c} (arm-here {d = d} eq) with c ≟s d
... | yes′ _ = refl
... | no′ ¬eq = ⊥-elim (¬eq eq)
armAt-find {c = c} (arm-there {d = d} ¬eq h) with c ≟s d
... | yes′ eq = ⊥-elim (¬eq eq)
... | no′ _ = armAt-find h

noArm-find : ∀ {A : Set} {c : String} {as : List (String × A)} →
  NoArm c as → findArm c as ≡ nothing
noArm-find no-nil = refl
noArm-find {c = c} (no-cons {d = d} ¬eq h) with c ≟s d
... | yes′ eq = ⊥-elim (¬eq eq)
... | no′ _ = noArm-find h

findArm-just : ∀ {A : Set} (c : String) (as : List (String × A)) {x : A} →
  findArm c as ≡ just x → ArmAt c as x
findArm-just _ [] eq = ⊥-elim (nothing≢just eq)
findArm-just c ((d , y) ∷ as) eq with c ≟s d
... | yes′ c≡d with just-inj eq
...   | refl = arm-here c≡d
findArm-just c ((d , _) ∷ as) eq | no′ c≢d =
  arm-there c≢d (findArm-just c as eq)

findArm-nothing : ∀ {A : Set} (c : String) (as : List (String × A)) →
  findArm c as ≡ nothing → NoArm c as
findArm-nothing _ [] _ = no-nil
findArm-nothing c ((d , _) ∷ as) eq with c ≟s d
... | yes′ _ = ⊥-elim (just≢nothing eq)
... | no′ c≢d = no-cons c≢d (findArm-nothing c as eq)

data NotValCase : Proto → Set where
  nvc-end     : NotValCase end
  nvc-send    : ∀ {A S} → NotValCase (send A S)
  nvc-recv    : ∀ {A S} → NotValCase (recv A S)
  nvc-dsend   : ∀ {x A S} → NotValCase (dsend x A S)
  nvc-drecv   : ∀ {x A S} → NotValCase (drecv x A S)
  nvc-esend   : ∀ {x e S} → NotValCase (esend x e S)
  nvc-erecv   : ∀ {x e S} → NotValCase (erecv x e S)
  nvc-isend   : ∀ {x S T} → NotValCase (isend x S T)
  nvc-irecv   : ∀ {x S T} → NotValCase (irecv x S T)
  nvc-choose  : ∀ {S T} → NotValCase (choose S T)
  nvc-branch  : ∀ {S T} → NotValCase (branch S T)
  nvc-byRun   : ∀ {f x R arms} → NotValCase (pcase (byRun f x R) arms)
  nvc-bySplit : ∀ {f ts R arms} → NotValCase (pcase (bySplit f ts R) arms)

data Resolves (x : String) : Maybe String → Proto → Proto → Set where
  res-plain : ∀ {mc S} →
    NotValCase S →
    Resolves x mc S S

  res-hit : ∀ {c y arms T} →
    x ≡ y →
    ArmAt c arms T →
    Resolves x (just c) (pcase (byVal y) arms) T

  res-miss-arm : ∀ {c y arms} →
    x ≡ y →
    NoArm c arms →
    Resolves x (just c) (pcase (byVal y) arms) (pcase (byVal y) arms)

  res-miss-name : ∀ {c y arms} →
    x ≢ y →
    Resolves x (just c) (pcase (byVal y) arms) (pcase (byVal y) arms)

  res-no-label : ∀ {y arms} →
    Resolves x nothing (pcase (byVal y) arms) (pcase (byVal y) arms)

-- The protocol is matched before the label, so a head other than
-- `pcase (byVal _)` reduces without knowing which label was exchanged.
labelByVal : String → Maybe String → String → List (String × Proto) → Proto
labelByVal _ nothing y arms = pcase (byVal y) arms
labelByVal x (just c) y arms with x ≟s y
... | no′ _ = pcase (byVal y) arms
... | yes′ _ with findArm c arms
...   | just T = T
...   | nothing = pcase (byVal y) arms

afterLabel : String → Maybe String → Proto → Proto
afterLabel _ _ end = end
afterLabel _ _ (send A S) = send A S
afterLabel _ _ (recv A S) = recv A S
afterLabel _ _ (dsend y A S) = dsend y A S
afterLabel _ _ (drecv y A S) = drecv y A S
afterLabel _ _ (esend y e S) = esend y e S
afterLabel _ _ (erecv y e S) = erecv y e S
afterLabel _ _ (isend y S T) = isend y S T
afterLabel _ _ (irecv y S T) = irecv y S T
afterLabel _ _ (choose S T) = choose S T
afterLabel _ _ (branch S T) = branch S T
afterLabel x mc (pcase (byVal y) arms) = labelByVal x mc y arms
afterLabel _ _ (pcase (byRun f y R) arms) = pcase (byRun f y R) arms
afterLabel _ _ (pcase (bySplit f ts R) arms) = pcase (bySplit f ts R) arms

afterNat : String → Val nat → Proto → Proto
afterNat x v S = afterLabel x (just (show (toℕ v))) S

stepDep : String → (A : Ty) → Val A → Proto → Proto
stepDep x A v S = afterLabel x (valCtor v) (subDep x A v S)

resolves-afterLabel : ∀ x mc S → Resolves x mc S (afterLabel x mc S)
resolves-afterLabel _ _ end = res-plain nvc-end
resolves-afterLabel _ _ (send _ _) = res-plain nvc-send
resolves-afterLabel _ _ (recv _ _) = res-plain nvc-recv
resolves-afterLabel _ _ (dsend _ _ _) = res-plain nvc-dsend
resolves-afterLabel _ _ (drecv _ _ _) = res-plain nvc-drecv
resolves-afterLabel _ _ (esend _ _ _) = res-plain nvc-esend
resolves-afterLabel _ _ (erecv _ _ _) = res-plain nvc-erecv
resolves-afterLabel _ _ (isend _ _ _) = res-plain nvc-isend
resolves-afterLabel _ _ (irecv _ _ _) = res-plain nvc-irecv
resolves-afterLabel _ _ (choose _ _) = res-plain nvc-choose
resolves-afterLabel _ _ (branch _ _) = res-plain nvc-branch
resolves-afterLabel _ _ (pcase (byRun _ _ _) _) = res-plain nvc-byRun
resolves-afterLabel _ _ (pcase (bySplit _ _ _) _) = res-plain nvc-bySplit
resolves-afterLabel _ nothing (pcase (byVal _) _) = res-no-label
resolves-afterLabel x (just c) (pcase (byVal y) arms) with x ≟s y
... | no′ ¬eq = res-miss-name ¬eq
... | yes′ eq with findArm c arms in feq
... | just T = res-hit eq (findArm-just c arms feq)
... | nothing = res-miss-arm eq (findArm-nothing c arms feq)

resolves-det : ∀ {x mc S T} → Resolves x mc S T → afterLabel x mc S ≡ T
resolves-det (res-plain nvc-end) = refl
resolves-det (res-plain nvc-send) = refl
resolves-det (res-plain nvc-recv) = refl
resolves-det (res-plain nvc-dsend) = refl
resolves-det (res-plain nvc-drecv) = refl
resolves-det (res-plain nvc-esend) = refl
resolves-det (res-plain nvc-erecv) = refl
resolves-det (res-plain nvc-isend) = refl
resolves-det (res-plain nvc-irecv) = refl
resolves-det (res-plain nvc-choose) = refl
resolves-det (res-plain nvc-branch) = refl
resolves-det (res-plain nvc-byRun) = refl
resolves-det (res-plain nvc-bySplit) = refl
resolves-det {x = x} (res-hit {c = c} {y = y} {arms = arms} eq h) with x ≟s y
... | no′ ¬eq = ⊥-elim (¬eq eq)
... | yes′ _ rewrite armAt-find h = refl
resolves-det {x = x} (res-miss-arm {c = c} {y = y} {arms = arms} eq h) with x ≟s y
... | no′ ¬eq = ⊥-elim (¬eq eq)
... | yes′ _ rewrite noArm-find h = refl
resolves-det {x = x} (res-miss-name {y = y} ¬eq) with x ≟s y
... | yes′ eq = ⊥-elim (¬eq eq)
... | no′ _ = refl
resolves-det res-no-label = refl

------------------------------------------------------------------------
-- `Leg ms S` is a derivation that `ms` is a legal prefix of `S`.
-- The empty list stops at any protocol. Each other rule consumes
-- one move and continues on the protocol that move selects.
------------------------------------------------------------------------

data Leg : List Mv → Proto → Set where
  halt : ∀ {S} → Leg [] S

  go-send : ∀ {A v ms S} →
    fits v ≡ true → Leg ms S →
    Leg (say out A v ∷ ms) (send A S)

  go-recv : ∀ {A v ms S} →
    fits v ≡ true → Leg ms S →
    Leg (say inn A v ∷ ms) (recv A S)

  go-dsend : ∀ {x A v ms S S′} →
    fits v ≡ true →
    Resolves x (valCtor v) (subDep x A v S) S′ →
    Leg ms S′ →
    Leg (say out A v ∷ ms) (dsend x A S)

  go-drecv : ∀ {x A v ms S S′} →
    fits v ≡ true →
    Resolves x (valCtor v) (subDep x A v S) S′ →
    Leg ms S′ →
    Leg (say inn A v ∷ ms) (drecv x A S)

  go-esend : ∀ {x w v ms S S′} →
    toℕ v ≤ w →
    Resolves x (just (show (toℕ v))) S S′ →
    Leg ms S′ →
    Leg (say out nat v ∷ ms) (esend x (nlit w) S)

  go-erecv : ∀ {x w v ms S S′} →
    toℕ v ≤ w →
    Resolves x (just (show (toℕ v))) S S′ →
    Leg ms S′ →
    Leg (say inn nat v ∷ ms) (erecv x (nlit w) S)

  go-i0-out : ∀ {x ms S T} → Leg ms S → Leg (say out bit b0 ∷ ms) (isend x S T)
  go-i1-out : ∀ {x ms S T} → Leg ms T → Leg (say out bit b1 ∷ ms) (isend x S T)
  go-i0-inn : ∀ {x ms S T} → Leg ms S → Leg (say inn bit b0 ∷ ms) (irecv x S T)
  go-i1-inn : ∀ {x ms S T} → Leg ms T → Leg (say inn bit b1 ∷ ms) (irecv x S T)

  go-c0 : ∀ {ms S T} → Leg ms S → Leg (sel out b0 ∷ ms) (choose S T)
  go-c1 : ∀ {ms S T} → Leg ms T → Leg (sel out b1 ∷ ms) (choose S T)
  go-b0 : ∀ {ms S T} → Leg ms S → Leg (sel inn b0 ∷ ms) (branch S T)
  go-b1 : ∀ {ms S T} → Leg ms T → Leg (sel inn b1 ∷ ms) (branch S T)

------------------------------------------------------------------------
-- Worked derivations: plain, dependent, evidence, indexed, and `pcase`.
------------------------------------------------------------------------

wire : Proto
wire = send nat (recv bit end)

two : Leg (say out nat zero ∷ say inn bit b0 ∷ []) wire
two = go-send refl (go-recv refl halt)

rest : Proto
rest = recv bit end

mid : Leg (say inn bit b1 ∷ []) rest
mid = go-recv refl halt

from-cont : Leg (say inn bit b1 ∷ []) (recv bit end)
from-cont = mid

halt-dep : Leg [] (dsend "n" nat end)
halt-dep = halt

sizedProto : Proto
sizedProto = drecv "n" nat (send (vec nat (nvar "n")) end)

sized-two :
  Leg (say inn nat (suc (suc zero)) ∷
       say out (vec nat (nlit (nsuc (nsuc nzero)))) (rep zero) ∷ [])
      sizedProto
sized-two =
  go-drecv refl (res-plain nvc-send)
    (go-send refl halt)

windowProto : Proto
windowProto = drecv "w" nat (esend "d" (nvar "w") end)

window-ok :
  Leg (say inn nat (suc (suc zero)) ∷ say out nat (suc zero) ∷ [])
      windowProto
window-ok =
  go-drecv refl (res-plain nvc-esend)
    (go-esend (s≤s z≤n) (res-plain nvc-end) halt)

pieceD : Decl
pieceD = mkDecl "Piece" nzero (ctor "chunk" [] ∷ ctor "req" [] ∷ [])

pieceTy : Ty
pieceTy = dat pieceD []

caseProto : Proto
caseProto =
  drecv "p" pieceTy
    (pcase (byVal "p")
      (("chunk" , end) ∷ ("req" , send bit end) ∷ []))

case-req :
  Leg (say inn pieceTy (con "req" snil) ∷ say out bit b1 ∷ [])
      caseProto
case-req =
  go-drecv refl (res-hit refl (arm-there (λ ()) (arm-here refl)))
    (go-send refl halt)

evCaseProto : Proto
evCaseProto =
  erecv "d" (nlit (nsuc nzero))
    (pcase (byVal "d")
      (("0" , end) ∷ ("1" , send unit end) ∷ []))

evCase-one :
  Leg (say inn nat (suc zero) ∷ say out unit tt ∷ [])
      evCaseProto
evCase-one =
  go-erecv (s≤s z≤n) (res-hit refl (arm-there (λ ()) (arm-here refl)))
    (go-send refl halt)

idxProto : Proto
idxProto = isend "b" (recv unit end) (send nat end)

idx-left : Leg (say out bit b0 ∷ say inn unit tt ∷ []) idxProto
idx-left = go-i0-out (go-recv refl halt)

idx-right : Leg (say out bit b1 ∷ say out nat zero ∷ []) idxProto
idx-right = go-i1-out (go-send refl halt)

runCaseProto : Proto
runCaseProto =
  drecv "p" pieceTy
    (pcase (byRun "classify" "p" pieceTy)
      (("chunk" , send bit end) ∷ ("req" , end) ∷ []))

-- Stopping before a `byRun` case is legal; stepping past it is not.
runCase-stop : Leg (say inn pieceTy (con "chunk" snil) ∷ []) runCaseProto
runCase-stop = go-drecv refl (res-plain nvc-byRun) halt

------------------------------------------------------------------------
-- Refusals. Each of these has no derivation.
------------------------------------------------------------------------

bad-dir : ¬ Leg (say inn nat zero ∷ []) (send nat end)
bad-dir ()

bad-end : ¬ Leg (say out nat zero ∷ []) end
bad-end ()

bad-pick : ¬ Leg (sel out b0 ∷ []) (send nat end)
bad-pick ()

bad-idx-sel : ¬ Leg (sel out b0 ∷ []) idxProto
bad-idx-sel ()

bad-bare-case : ¬ Leg (say out bit b0 ∷ []) (pcase (byVal "b") (("b0" , end) ∷ []))
bad-bare-case ()

bad-free-bound : ¬ Leg (say out nat zero ∷ []) (esend "d" (nvar "w") end)
bad-free-bound ()

bad-over-bound :
  ¬ Leg (say out nat (suc (suc zero)) ∷ []) (esend "d" (nlit (nsuc nzero)) end)
bad-over-bound (go-esend (s≤s ()) _ _)

bad-sized-len :
  ¬ Leg (say inn nat (suc zero) ∷
         say out (vec nat (nlit (nsuc (nsuc nzero)))) (rep zero) ∷ [])
        sizedProto
bad-sized-len (go-drecv _ (res-plain nvc-send) ())

-- A `pcase` head offers no move. Matching a concrete data value
-- under `--without-K` gets stuck on the declaration's strings, so
-- the `byRun` refusal is this fact applied to a resting continuation.
after-nvc : ∀ {x mc S} → NotValCase S → afterLabel x mc S ≡ S
after-nvc nvc-end = refl
after-nvc nvc-send = refl
after-nvc nvc-recv = refl
after-nvc nvc-dsend = refl
after-nvc nvc-drecv = refl
after-nvc nvc-esend = refl
after-nvc nvc-erecv = refl
after-nvc nvc-isend = refl
after-nvc nvc-irecv = refl
after-nvc nvc-choose = refl
after-nvc nvc-branch = refl
after-nvc nvc-byRun = refl
after-nvc nvc-bySplit = refl

stuck-case : ∀ {m ms sc as} → ¬ Leg (m ∷ ms) (pcase sc as)
stuck-case ()

-- The payload type of the move and the payload type of the protocol
-- stay different variables. `go-drecv` repeats that type, and
-- `--without-K` will not split a pattern in which one variable
-- occurs twice.
drecv-rest : ∀ {x A B} {v : Val A} {m ms S} →
  A ≡ B →
  NotValCase (subDep x A v S) →
  ¬ Leg (m ∷ ms) (subDep x A v S) →
  ¬ Leg (say inn A v ∷ m ∷ ms) (drecv x B S)
drecv-rest _ nvc no (go-drecv _ r l) =
  no (subst (λ P → Leg (_ ∷ _) P)
            (trans (sym (resolves-det r)) (after-nvc nvc))
            l)

bad-runCase-more :
  ¬ Leg (say inn pieceTy (con "chunk" snil) ∷ say out bit b0 ∷ [])
        runCaseProto
bad-runCase-more = drecv-rest refl nvc-byRun stuck-case

-- `go-recv` repeats the payload type. The two occurrences stay
-- different variables; the equation is not matched.
bad-recv : ∀ {A B} {v : Val A} {S} →
  fits v ≡ false →
  A ≡ B →
  ¬ Leg (say inn A v ∷ []) (recv B S)
bad-recv eq _ (go-recv ok _) = unfit (trans (sym ok) eq)
  where
  unfit : true ≡ false → ⊥
  unfit ()

emptyD : Decl
emptyD = mkDecl "Empty" nzero []

bad-ctor :
  ¬ Leg (say inn (dat emptyD []) (con {emptyD} {[]} "nope" snil) ∷ [])
        (recv (dat emptyD []) end)
bad-ctor = bad-recv refl refl

------------------------------------------------------------------------
-- Decision. Completeness is `accept-complete` in `Muro.Deriv`.
------------------------------------------------------------------------

mutual
  accept : List Mv → Proto → Bool
  accept [] _ = true
  accept (say out A v ∷ ms) (send B S) with ty≟ A B
  ... | no′ _ = false
  ... | yes′ refl = fits v ∧ accept ms S
  accept (say inn A v ∷ ms) (recv B S) with ty≟ A B
  ... | no′ _ = false
  ... | yes′ refl = fits v ∧ accept ms S
  accept (say out A v ∷ ms) (dsend x B S) with ty≟ A B
  ... | no′ _ = false
  ... | yes′ refl = fits v ∧ accept ms (stepDep x A v S)
  accept (say inn A v ∷ ms) (drecv x B S) with ty≟ A B
  ... | no′ _ = false
  ... | yes′ refl = fits v ∧ accept ms (stepDep x A v S)
  accept (say out A v ∷ ms) (esend x (nlit w) S) with ty≟ A nat
  ... | no′ _ = false
  ... | yes′ refl with toℕ v ≤?ℕ w
  ...   | no′ _ = false
  ...   | yes′ _ = accept ms (afterNat x v S)
  accept (say inn A v ∷ ms) (erecv x (nlit w) S) with ty≟ A nat
  ... | no′ _ = false
  ... | yes′ refl with toℕ v ≤?ℕ w
  ...   | no′ _ = false
  ...   | yes′ _ = accept ms (afterNat x v S)
  accept (say out A v ∷ ms) (isend _ S T) with ty≟ A bit
  ... | no′ _ = false
  ... | yes′ refl = arm v ms S T
  accept (say inn A v ∷ ms) (irecv _ S T) with ty≟ A bit
  ... | no′ _ = false
  ... | yes′ refl = arm v ms S T
  accept (sel out b ∷ ms) (choose S T) = arm b ms S T
  accept (sel inn b ∷ ms) (branch S T) = arm b ms S T
  accept _ _ = false

  -- The bit is split only after the protocol matches.
  arm : Val bit → List Mv → Proto → Proto → Bool
  arm b0 ms S _ = accept ms S
  arm b1 ms _ T = accept ms T

two-accepts : accept (say out nat zero ∷ say inn bit b0 ∷ []) wire ≡ true
two-accepts = refl

mid-accepts : accept (say inn bit b1 ∷ []) rest ≡ true
mid-accepts = refl

case-req-accepts :
  accept (say inn pieceTy (con "req" snil) ∷ say out bit b1 ∷ []) caseProto ≡ true
case-req-accepts = refl

sized-two-accepts :
  accept (say inn nat (suc (suc zero)) ∷
          say out (vec nat (nlit (nsuc (nsuc nzero)))) (rep zero) ∷ [])
         sizedProto ≡ true
sized-two-accepts = refl

∧-true : ∀ {a b} → a ∧ b ≡ true → a ≡ true × b ≡ true
∧-true {true} {b} eq = refl , eq
∧-true {false} {_} ()

false-elim : ∀ {A : Set} → false ≡ true → A
false-elim ()

mutual
  accept-sound : ∀ ms S → accept ms S ≡ true → Leg ms S
  accept-sound [] _ _ = halt
  accept-sound (say out A v ∷ ms) S eq = say-out A v ms S eq
  accept-sound (say inn A v ∷ ms) S eq = say-inn A v ms S eq
  accept-sound (sel out b ∷ ms) S eq = sel-out b ms S eq
  accept-sound (sel inn b ∷ ms) S eq = sel-inn b ms S eq

  iout-sound : ∀ (b : Val bit) ms x S T →
    arm b ms S T ≡ true → Leg (say out bit b ∷ ms) (isend x S T)
  iout-sound b0 ms _ S _ eq = go-i0-out (accept-sound ms S eq)
  iout-sound b1 ms _ _ T eq = go-i1-out (accept-sound ms T eq)

  iinn-sound : ∀ (b : Val bit) ms x S T →
    arm b ms S T ≡ true → Leg (say inn bit b ∷ ms) (irecv x S T)
  iinn-sound b0 ms _ S _ eq = go-i0-inn (accept-sound ms S eq)
  iinn-sound b1 ms _ _ T eq = go-i1-inn (accept-sound ms T eq)

  say-out : ∀ A v ms S →
    accept (say out A v ∷ ms) S ≡ true → Leg (say out A v ∷ ms) S
  say-out A v ms (send B S) eq with ty≟ A B
  ... | yes′ refl =
    go-send (proj₁ (∧-true eq)) (accept-sound ms S (proj₂ (∧-true eq)))
  ... | no′ _ = false-elim eq
  say-out A v ms (dsend x B S) eq with ty≟ A B
  ... | yes′ refl =
    go-dsend (proj₁ (∧-true eq))
             (resolves-afterLabel x (valCtor v) (subDep x A v S))
             (accept-sound ms (stepDep x A v S) (proj₂ (∧-true eq)))
  ... | no′ _ = false-elim eq
  say-out A v ms (esend x (nlit w) S) eq with ty≟ A nat
  ... | no′ _ = false-elim eq
  ... | yes′ refl with toℕ v ≤?ℕ w
  ...   | no′ _ = false-elim eq
  ...   | yes′ le =
    go-esend le
             (resolves-afterLabel x (just (show (toℕ v))) S)
             (accept-sound ms (afterNat x v S) eq)
  say-out _ _ _ (esend _ (nvar _) _) ()
  say-out A v ms (isend x S T) eq with ty≟ A bit
  ... | yes′ refl = iout-sound v ms x S T eq
  ... | no′ _ = false-elim eq
  say-out _ _ _ end ()
  say-out _ _ _ (recv _ _) ()
  say-out _ _ _ (drecv _ _ _) ()
  say-out _ _ _ (erecv _ _ _) ()
  say-out _ _ _ (irecv _ _ _) ()
  say-out _ _ _ (choose _ _) ()
  say-out _ _ _ (branch _ _) ()
  say-out _ _ _ (pcase _ _) ()

  say-inn : ∀ A v ms S →
    accept (say inn A v ∷ ms) S ≡ true → Leg (say inn A v ∷ ms) S
  say-inn A v ms (recv B S) eq with ty≟ A B
  ... | yes′ refl =
    go-recv (proj₁ (∧-true eq)) (accept-sound ms S (proj₂ (∧-true eq)))
  ... | no′ _ = false-elim eq
  say-inn A v ms (drecv x B S) eq with ty≟ A B
  ... | yes′ refl =
    go-drecv (proj₁ (∧-true eq))
             (resolves-afterLabel x (valCtor v) (subDep x A v S))
             (accept-sound ms (stepDep x A v S) (proj₂ (∧-true eq)))
  ... | no′ _ = false-elim eq
  say-inn A v ms (erecv x (nlit w) S) eq with ty≟ A nat
  ... | no′ _ = false-elim eq
  ... | yes′ refl with toℕ v ≤?ℕ w
  ...   | no′ _ = false-elim eq
  ...   | yes′ le =
    go-erecv le
             (resolves-afterLabel x (just (show (toℕ v))) S)
             (accept-sound ms (afterNat x v S) eq)
  say-inn _ _ _ (erecv _ (nvar _) _) ()
  say-inn A v ms (irecv x S T) eq with ty≟ A bit
  ... | yes′ refl = iinn-sound v ms x S T eq
  ... | no′ _ = false-elim eq
  say-inn _ _ _ end ()
  say-inn _ _ _ (send _ _) ()
  say-inn _ _ _ (dsend _ _ _) ()
  say-inn _ _ _ (esend _ _ _) ()
  say-inn _ _ _ (isend _ _ _) ()
  say-inn _ _ _ (choose _ _) ()
  say-inn _ _ _ (branch _ _) ()
  say-inn _ _ _ (pcase _ _) ()

  sel-out : ∀ b ms S →
    accept (sel out b ∷ ms) S ≡ true → Leg (sel out b ∷ ms) S
  sel-out b0 ms (choose S _) eq = go-c0 (accept-sound ms S eq)
  sel-out b1 ms (choose _ T) eq = go-c1 (accept-sound ms T eq)
  sel-out _ _ end ()
  sel-out _ _ (send _ _) ()
  sel-out _ _ (recv _ _) ()
  sel-out _ _ (dsend _ _ _) ()
  sel-out _ _ (drecv _ _ _) ()
  sel-out _ _ (esend _ _ _) ()
  sel-out _ _ (erecv _ _ _) ()
  sel-out _ _ (isend _ _ _) ()
  sel-out _ _ (irecv _ _ _) ()
  sel-out _ _ (branch _ _) ()
  sel-out _ _ (pcase _ _) ()

  sel-inn : ∀ b ms S →
    accept (sel inn b ∷ ms) S ≡ true → Leg (sel inn b ∷ ms) S
  sel-inn b0 ms (branch S _) eq = go-b0 (accept-sound ms S eq)
  sel-inn b1 ms (branch _ T) eq = go-b1 (accept-sound ms T eq)
  sel-inn _ _ end ()
  sel-inn _ _ (send _ _) ()
  sel-inn _ _ (recv _ _) ()
  sel-inn _ _ (dsend _ _ _) ()
  sel-inn _ _ (drecv _ _ _) ()
  sel-inn _ _ (esend _ _ _) ()
  sel-inn _ _ (erecv _ _ _) ()
  sel-inn _ _ (isend _ _ _) ()
  sel-inn _ _ (irecv _ _ _) ()
  sel-inn _ _ (choose _ _) ()
  sel-inn _ _ (pcase _ _) ()

------------------------------------------------------------------------
-- Index substitution. `subProto []` is the identity. Composition
-- applies the right environment first: a name it closes stays closed.
-- `afterLabel` commutes with that substitution, and `stepDep` is
-- `afterLabel` of one closed binding.
------------------------------------------------------------------------

lookup-++ˡ : ∀ x ρ₁ ρ₂ {n} → lookupC x ρ₁ ≡ just n → lookupC x (ρ₁ ++ ρ₂) ≡ just n
lookup-++ˡ _ [] _ ()
lookup-++ˡ x ((y , m) ∷ ρ₁) ρ₂ eq with x ≟s y | eq
... | yes′ _ | refl = refl
... | no′ _ | eq′ = lookup-++ˡ x ρ₁ ρ₂ eq′

lookup-++ʳ : ∀ x ρ₁ ρ₂ → lookupC x ρ₁ ≡ nothing → lookupC x (ρ₁ ++ ρ₂) ≡ lookupC x ρ₂
lookup-++ʳ _ [] _ _ = refl
lookup-++ʳ x ((y , _) ∷ ρ₁) ρ₂ eq with x ≟s y | eq
... | yes′ _ | ()
... | no′ _ | eq′ = lookup-++ʳ x ρ₁ ρ₂ eq′

dropC-++ : ∀ x ρ₁ ρ₂ → dropC x (ρ₁ ++ ρ₂) ≡ dropC x ρ₁ ++ dropC x ρ₂
dropC-++ _ [] _ = refl
dropC-++ x ((y , n) ∷ ρ₁) ρ₂ with x ≟s y
... | yes′ _ = dropC-++ x ρ₁ ρ₂
... | no′ _ = cong ((y , n) ∷_) (dropC-++ x ρ₁ ρ₂)

subN-comp : ∀ ρ₁ ρ₂ e → subN ρ₁ (subN ρ₂ e) ≡ subN (ρ₂ ++ ρ₁) e
subN-comp _ _ (nlit _) = refl
subN-comp ρ₁ ρ₂ (nvar x) with lookupC x ρ₂ in eq
... | just n rewrite lookup-++ˡ x ρ₂ ρ₁ eq = refl
... | nothing rewrite lookup-++ʳ x ρ₂ ρ₁ eq = refl

mutual
  subTy-comp : ∀ ρ₁ ρ₂ A → subTy ρ₁ (subTy ρ₂ A) ≡ subTy (ρ₂ ++ ρ₁) A
  subTy-comp _ _ nat = refl
  subTy-comp _ _ bit = refl
  subTy-comp _ _ unit = refl
  subTy-comp ρ₁ ρ₂ (pair A B) = cong₂ pair (subTy-comp ρ₁ ρ₂ A) (subTy-comp ρ₁ ρ₂ B)
  subTy-comp ρ₁ ρ₂ (trec fs) = cong trec (subFields-comp ρ₁ ρ₂ fs)
  subTy-comp ρ₁ ρ₂ (vec A e) = cong₂ vec (subTy-comp ρ₁ ρ₂ A) (subN-comp ρ₁ ρ₂ e)
  subTy-comp ρ₁ ρ₂ (dat d as) = cong (dat d) (subTys-comp ρ₁ ρ₂ as)

  subFields-comp : ∀ ρ₁ ρ₂ fs → subFields ρ₁ (subFields ρ₂ fs) ≡ subFields (ρ₂ ++ ρ₁) fs
  subFields-comp _ _ noFields = refl
  subFields-comp ρ₁ ρ₂ (named n A fs) =
    cong₂ (named n) (subTy-comp ρ₁ ρ₂ A) (subFields-comp ρ₁ ρ₂ fs)

  subTys-comp : ∀ ρ₁ ρ₂ as → subTys ρ₁ (subTys ρ₂ as) ≡ subTys (ρ₂ ++ ρ₁) as
  subTys-comp _ _ [] = refl
  subTys-comp ρ₁ ρ₂ (A ∷ as) = cong₂ _∷_ (subTy-comp ρ₁ ρ₂ A) (subTys-comp ρ₁ ρ₂ as)

mutual
  subProto-comp : ∀ ρ₁ ρ₂ S → subProto ρ₁ (subProto ρ₂ S) ≡ subProto (ρ₂ ++ ρ₁) S
  subProto-comp _ _ end = refl
  subProto-comp ρ₁ ρ₂ (send A S) = cong₂ send (subTy-comp ρ₁ ρ₂ A) (subProto-comp ρ₁ ρ₂ S)
  subProto-comp ρ₁ ρ₂ (recv A S) = cong₂ recv (subTy-comp ρ₁ ρ₂ A) (subProto-comp ρ₁ ρ₂ S)
  subProto-comp ρ₁ ρ₂ (dsend y A S) =
    cong₂ (dsend y) (subTy-comp ρ₁ ρ₂ A)
      (trans (subProto-comp (dropC y ρ₁) (dropC y ρ₂) S)
             (cong (λ ρ → subProto ρ S) (sym (dropC-++ y ρ₂ ρ₁))))
  subProto-comp ρ₁ ρ₂ (drecv y A S) =
    cong₂ (drecv y) (subTy-comp ρ₁ ρ₂ A)
      (trans (subProto-comp (dropC y ρ₁) (dropC y ρ₂) S)
             (cong (λ ρ → subProto ρ S) (sym (dropC-++ y ρ₂ ρ₁))))
  subProto-comp ρ₁ ρ₂ (esend y e S) =
    cong₂ (esend y) (subN-comp ρ₁ ρ₂ e) (subProto-comp ρ₁ ρ₂ S)
  subProto-comp ρ₁ ρ₂ (erecv y e S) =
    cong₂ (erecv y) (subN-comp ρ₁ ρ₂ e) (subProto-comp ρ₁ ρ₂ S)
  subProto-comp ρ₁ ρ₂ (isend y S T) =
    cong₂ (isend y)
      (trans (subProto-comp (dropC y ρ₁) (dropC y ρ₂) S)
             (cong (λ ρ → subProto ρ S) (sym (dropC-++ y ρ₂ ρ₁))))
      (trans (subProto-comp (dropC y ρ₁) (dropC y ρ₂) T)
             (cong (λ ρ → subProto ρ T) (sym (dropC-++ y ρ₂ ρ₁))))
  subProto-comp ρ₁ ρ₂ (irecv y S T) =
    cong₂ (irecv y)
      (trans (subProto-comp (dropC y ρ₁) (dropC y ρ₂) S)
             (cong (λ ρ → subProto ρ S) (sym (dropC-++ y ρ₂ ρ₁))))
      (trans (subProto-comp (dropC y ρ₁) (dropC y ρ₂) T)
             (cong (λ ρ → subProto ρ T) (sym (dropC-++ y ρ₂ ρ₁))))
  subProto-comp ρ₁ ρ₂ (choose S T) = cong₂ choose (subProto-comp ρ₁ ρ₂ S) (subProto-comp ρ₁ ρ₂ T)
  subProto-comp ρ₁ ρ₂ (branch S T) = cong₂ branch (subProto-comp ρ₁ ρ₂ S) (subProto-comp ρ₁ ρ₂ T)
  subProto-comp ρ₁ ρ₂ (pcase scrut as) = cong (pcase scrut) (subArms-comp ρ₁ ρ₂ as)

  subArms-comp : ∀ ρ₁ ρ₂ as → subArms ρ₁ (subArms ρ₂ as) ≡ subArms (ρ₂ ++ ρ₁) as
  subArms-comp _ _ [] = refl
  subArms-comp ρ₁ ρ₂ ((c , S) ∷ as) =
    cong₂ (λ S′ as′ → (c , S′) ∷ as′) (subProto-comp ρ₁ ρ₂ S) (subArms-comp ρ₁ ρ₂ as)

mutual
  subN-id : ∀ e → subN [] e ≡ e
  subN-id (nlit _) = refl
  subN-id (nvar _) = refl

  subTy-id : ∀ A → subTy [] A ≡ A
  subTy-id nat = refl
  subTy-id bit = refl
  subTy-id unit = refl
  subTy-id (pair A B) = cong₂ pair (subTy-id A) (subTy-id B)
  subTy-id (trec fs) = cong trec (subFields-id fs)
  subTy-id (vec A e) = cong₂ vec (subTy-id A) (subN-id e)
  subTy-id (dat d as) = cong (dat d) (subTys-id as)

  subFields-id : ∀ fs → subFields [] fs ≡ fs
  subFields-id noFields = refl
  subFields-id (named n A fs) = cong₂ (named n) (subTy-id A) (subFields-id fs)

  subTys-id : ∀ as → subTys [] as ≡ as
  subTys-id [] = refl
  subTys-id (A ∷ as) = cong₂ _∷_ (subTy-id A) (subTys-id as)

mutual
  subProto-id : ∀ S → subProto [] S ≡ S
  subProto-id end = refl
  subProto-id (send A S) = cong₂ send (subTy-id A) (subProto-id S)
  subProto-id (recv A S) = cong₂ recv (subTy-id A) (subProto-id S)
  subProto-id (dsend y A S) = cong₂ (dsend y) (subTy-id A) (subProto-id S)
  subProto-id (drecv y A S) = cong₂ (drecv y) (subTy-id A) (subProto-id S)
  subProto-id (esend y e S) = cong₂ (esend y) (subN-id e) (subProto-id S)
  subProto-id (erecv y e S) = cong₂ (erecv y) (subN-id e) (subProto-id S)
  subProto-id (isend y S T) = cong₂ (isend y) (subProto-id S) (subProto-id T)
  subProto-id (irecv y S T) = cong₂ (irecv y) (subProto-id S) (subProto-id T)
  subProto-id (choose S T) = cong₂ choose (subProto-id S) (subProto-id T)
  subProto-id (branch S T) = cong₂ branch (subProto-id S) (subProto-id T)
  subProto-id (pcase scrut as) = cong (pcase scrut) (subArms-id as)

  subArms-id : ∀ as → subArms [] as ≡ as
  subArms-id [] = refl
  subArms-id ((c , S) ∷ as) =
    cong₂ (λ S′ as′ → (c , S′) ∷ as′) (subProto-id S) (subArms-id as)

mapProto : CIdx → Maybe Proto → Maybe Proto
mapProto _ nothing = nothing
mapProto ρ (just T) = just (subProto ρ T)

findArm-sub : ∀ ρ c as → findArm c (subArms ρ as) ≡ mapProto ρ (findArm c as)
findArm-sub _ _ [] = refl
findArm-sub ρ c ((d , _) ∷ as) with c ≟s d
... | yes′ _ = refl
... | no′ _ = findArm-sub ρ c as

afterLabel-sub : ∀ ρ x mc S →
  afterLabel x mc (subProto ρ S) ≡ subProto ρ (afterLabel x mc S)
afterLabel-sub _ _ _ end = refl
afterLabel-sub _ _ _ (send _ _) = refl
afterLabel-sub _ _ _ (recv _ _) = refl
afterLabel-sub _ _ _ (dsend _ _ _) = refl
afterLabel-sub _ _ _ (drecv _ _ _) = refl
afterLabel-sub _ _ _ (esend _ _ _) = refl
afterLabel-sub _ _ _ (erecv _ _ _) = refl
afterLabel-sub _ _ _ (isend _ _ _) = refl
afterLabel-sub _ _ _ (irecv _ _ _) = refl
afterLabel-sub _ _ _ (choose _ _) = refl
afterLabel-sub _ _ _ (branch _ _) = refl
afterLabel-sub _ _ _ (pcase (byRun _ _ _) _) = refl
afterLabel-sub _ _ _ (pcase (bySplit _ _ _) _) = refl
afterLabel-sub ρ x nothing (pcase (byVal _) _) = refl
afterLabel-sub ρ x (just c) (pcase (byVal y) as) with x ≟s y
... | no′ _ = refl
... | yes′ _ rewrite findArm-sub ρ c as with findArm c as
... | just _ = refl
... | nothing = refl

-- `afterLabel` either leaves the protocol where it is or steps into
-- the arm the label names. A miss, another name, and a head that is
-- not `pcase (byVal _)` stay put.
data Landed (S : Proto) : Proto → Set where
  landed-same : Landed S S
  landed-arm  : ∀ {c y as T} →
    S ≡ pcase (byVal y) as → ArmAt c as T → Landed S T

afterLabel-landed : ∀ x mc S → Landed S (afterLabel x mc S)
afterLabel-landed _ _ end = landed-same
afterLabel-landed _ _ (send _ _) = landed-same
afterLabel-landed _ _ (recv _ _) = landed-same
afterLabel-landed _ _ (dsend _ _ _) = landed-same
afterLabel-landed _ _ (drecv _ _ _) = landed-same
afterLabel-landed _ _ (esend _ _ _) = landed-same
afterLabel-landed _ _ (erecv _ _ _) = landed-same
afterLabel-landed _ _ (isend _ _ _) = landed-same
afterLabel-landed _ _ (irecv _ _ _) = landed-same
afterLabel-landed _ _ (choose _ _) = landed-same
afterLabel-landed _ _ (branch _ _) = landed-same
afterLabel-landed _ _ (pcase (byRun _ _ _) _) = landed-same
afterLabel-landed _ _ (pcase (bySplit _ _ _) _) = landed-same
afterLabel-landed _ nothing (pcase (byVal _) _) = landed-same
afterLabel-landed x (just c) (pcase (byVal y) as) with x ≟s y
... | no′ _ = landed-same
... | yes′ _ with findArm c as in eq
... | just T = landed-arm refl (findArm-just c as eq)
... | nothing = landed-same

stepDep-sub : ∀ x A v S →
  Σ CIdx (λ ρ → stepDep x A v S ≡ subProto ρ (afterLabel x (valCtor v) S))
stepDep-sub x nat v S =
  ((x , toℕ v) ∷ []) , afterLabel-sub ((x , toℕ v) ∷ []) x (valCtor v) S
stepDep-sub x bit v S = [] , sym (subProto-id (afterLabel x (valCtor v) S))
stepDep-sub x unit v S = [] , sym (subProto-id (afterLabel x (valCtor v) S))
stepDep-sub x (pair _ _) v S = [] , sym (subProto-id (afterLabel x (valCtor v) S))
stepDep-sub x (trec _) v S = [] , sym (subProto-id (afterLabel x (valCtor v) S))
stepDep-sub x (vec _ _) v S = [] , sym (subProto-id (afterLabel x (valCtor v) S))
stepDep-sub x (dat _ _) v S = [] , sym (subProto-id (afterLabel x (valCtor v) S))
