------------------------------------------------------------------------
-- Checker mirror of examples/real_proj.muro.
-- EvReal is a spec telescope whose codomain is an identity, so a run
-- that uses it is refused and a run that only erases it is accepted.
-- The dyadic inequality and proj_ok are the book and Muro.Reals.
-- Here the erased Cauchy hypothesis is Unit, which is enough for the
-- telescope to check. Binders are de Bruijn: the innermost is var zero.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.ExampleReals where

open import Data.Fin.Base using (zero; suc)
open import Data.List.Base using (List; []; _∷_)
open import Data.String.Base using (String)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Muro.Base
open import Muro.Syntax
open import Muro.Check

-- dyad num exp. The example builds no values of Q.
dyadTy : Tm 0
dyadTy =
  pi affine nat
    (pi affine nat
      (dty 0))

qDecl : DataDecl
qDecl =
  mkData "Q" [] []
    (mkCtor "dyad" dyadTy ∷ [])

-- Π (seq : Π (+ n : Nat) → Q) → Π (mod : Π (+ k : Nat) → Nat) → Type
cauchyTy : Tm 0
cauchyTy =
  pi affine (pi reuse nat (dty 0))
    (pi affine (pi reuse nat nat)
      typ)

cauchyTm : Tm 0
cauchyTm =
  lam affine (pi reuse nat (dty 0))
    (lam affine (pi reuse nat nat)
      unit)

markTy : Tm 0
markTy = typ

markTm : Tm 0
markTm = idt nat ze ze

-- seq at var 1, mod at var 0, once both are bound.
cauAt : Tm 2
cauAt = app (app (def 0) (var (suc zero))) (var zero)

seqTy : Tm 0
seqTy = pi reuse nat (dty 0)

-- Π (+ seq) → Π (+ mod) → Π (- cau : Cauchy seq mod) → Mark
evRealTm : Tm 0
evRealTm =
  pi reuse seqTy
    (pi reuse (pi reuse nat nat)
      (pi erased cauAt
        (def 1)))

asRealTm : Tm 0
asRealTm =
  lam reuse seqTy
    (lam reuse (pi reuse nat nat)
      (lam erased cauAt
        rfl))

-- The residual. The real is erased. The float is the value.
holdTy : Tm 0
holdTy =
  pi erased (def 2)
    (pi affine f32ty
      f32ty)

holdTm : Tm 0
holdTm =
  lam erased (def 2)
    (lam affine f32ty
      (var zero))

-- addt on a reusable Tensor F32. The real stays erased.
addFTy : Tm 0
addFTy =
  pi erased (def 2)
    (pi erased i64
      (pi reuse (tensor f32ty (var zero))
        (tensor f32ty (var (suc zero)))))

addFTm : Tm 0
addFTm =
  lam erased (def 2)
    (lam erased i64
      (lam reuse (tensor f32ty (var zero))
        (addt (var zero) (var zero))))

-- A live parameter that the body does not use. The codomain is Nat.
idleTy : Tm 0
idleTy = pi affine (def 2) nat

idleTm : Tm 0
idleTm = lam affine (def 2) ze

realBook : Sig
realBook =
  mkSig (qDecl ∷ [])
    ( mkDef "Cauchy" spec cauchyTy cauchyTm ∷
      mkDef "Mark"   spec markTy   markTm   ∷
      mkDef "EvReal" spec typ      evRealTm ∷
      mkDef "asReal" evid (def 2)  asRealTm ∷
      mkDef "hold"   run  holdTy   holdTm   ∷
      mkDef "addF"   run  addFTy   addFTm   ∷
      mkDef "idle"   run  idleTy   idleTm   ∷
      [] )

real-checks : checkSig! realBook ≡ ok tt
real-checks = refl

data IsFail {A : Set} : Result A → Set where
  is-fail : (e : String) → IsFail (fail e)

-- The body uses the live real, whose type is not a run type.
badUseTy : Tm 0
badUseTy = pi affine (def 2) nat

badUseTm : Tm 0
badUseTm = lam affine (def 2) (var zero)

badUseBook : Sig
badUseBook =
  mkSig (qDecl ∷ [])
    ( mkDef "Cauchy" spec cauchyTy cauchyTm ∷
      mkDef "Mark"   spec markTy   markTm   ∷
      mkDef "EvReal" spec typ      evRealTm ∷
      mkDef "badArg" run  badUseTy badUseTm ∷
      [] )

evreal-use-rejected : IsFail (checkSig! badUseBook)
evreal-use-rejected = is-fail _

-- The result type is EvReal.
badResBook : Sig
badResBook =
  mkSig (qDecl ∷ [])
    ( mkDef "Cauchy" spec cauchyTy cauchyTm ∷
      mkDef "Mark"   spec markTy   markTm   ∷
      mkDef "EvReal" spec typ      evRealTm ∷
      mkDef "badRes" run  (def 2)  rfl      ∷
      [] )

evreal-result-rejected : IsFail (checkSig! badResBook)
evreal-result-rejected = is-fail _
