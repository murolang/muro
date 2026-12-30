------------------------------------------------------------------------
-- From a signature the checker accepts to WfSig, and the consistency
-- facts that follow.
--
-- checkSig-sound returns DefOk: a TyR for the declared type and a Chk
-- for the body. Chk has three constructors.
--
--   chk    a real ⇐ derivation of the body at the declared type.
--          forget-⇐ makes it a ⊨ derivation, which is what WfSig asks.
--   chk′   a derivation of a different term. The only constructor is
--          chk′ (⇐-conv D ≈-refl) in inferConv-sound, the image of
--          an inf′. infer-sound does build inf′, and only for a pair
--          whose component is inf′. forget-⇐ does not apply to chk′.
--   miss   a premise was off the type its rule requires. There is no
--          derivation to forget.
--
-- So checkSig k σ ≡ ok tt and GoodSig σ do not by themselves give
-- WfSig σ. The missing premise is that every body is chk. Real is
-- that premise. It is not a restatement of WfSig: it is a case of
-- the checker's own result. ty-miss on the declared type is not an
-- obstacle. WfSig does not ask the type to be well-formed.
--
-- The checker refuses a λ unfold at a declared family. Muro.FamilyGap
-- records that refusal (checker-rejects-familyBook) and that the λ
-- three-zeros has no ⊨ derivation (three-zeros-untyped). Real stays
-- the premise of checkSig-wf because check-sound can still return
-- miss.
--
-- Empty-nf and progress-raw⇐ hold for every signature. They do not use
-- GoodSig, WfData, FragSig, or Real. progress-⇐ takes ClashFree σ to
-- rule out a closed Nat constructor-clash path lambda under pdiscr.
-- Preservation uses preservation-σ, which needs WfSig, which needs Real.
--
-- Normalisingσ is still a hypothesis. Empty-evid-fromσ needs it.
-- This module does not prove normalisation.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.SigWf where

open import Data.Empty using (⊥)
open import Data.Product.Base using (_×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

open import Muro.Base
open import Muro.Syntax
open import Muro.Env
open import Muro.Judgement
open import Muro.Convert
open import Muro.Typing using (WfSig; forget-⇐; _,_⊨[_]_∶_)
open import Muro.Frag using (FragSig)
open import Muro.Soundness using (Chk; chk; DefOk; checkSig-sound)
open import Muro.Soundness.Views using (GoodSig)
open import Muro.Check using (checkSig)
open import Muro.WfData using (WfData; checkDatas-sound)
open import Muro.Consistency
  using (Empty-nf; NatClash; ClashFree; progress-raw⇐; progress-⇐; Prog; preservation-σ; Normalisingσ; Empty-evid-fromσ)

-- The body the checker returned is the term it checked.
data Real {σ n} {Γ : Ctx n} {m e A u} : Chk {σ} Γ m e A u → Set where
  of-chk : (D : σ , Γ ⊢[ m ] e ⇐ A ⊣ u) → Real (chk D)

real-forget : ∀ {σ n} {Γ : Ctx n} {m e A u} {c : Chk {σ} Γ m e A u}
  → Real c → σ , Γ ⊨[ m ] e ∶ A
real-forget (of-chk D) = forget-⇐ D

-- The Chk inside a DefOk. The use vector is the one the checker returned.
bodyChk : ∀ {σ d} (okd : DefOk σ d)
  → Chk {σ} ε (Def.dmode d) (Def.dbody d) (Def.dtype d) (proj₁ (proj₂ okd))
bodyChk okd = proj₂ (proj₂ okd)

checkSig-wf : ∀ k σ (G : GoodSig σ) (eq : checkSig k σ ≡ ok tt)
  → (∀ i d (leq : lookupDef σ i ≡ ok d)
       → Real {σ = σ} (bodyChk {d = d} (checkSig-sound k σ G eq i d leq)))
  → WfSig σ
checkSig-wf k σ G eq real i d leq =
  real-forget (real i d leq)

-- Acceptance and the fragment give GoodSig and WfData. WfSig needs
-- Real on top of that. FragSig is not derived from the checker.
accepted : ∀ k σ → checkSig k σ ≡ ok tt → FragSig σ → GoodSig σ × WfData σ
accepted = checkDatas-sound

accepted-wf : ∀ k σ (eq : checkSig k σ ≡ ok tt) (fs : FragSig σ)
  → (∀ i d (leq : lookupDef σ i ≡ ok d)
       → Real {σ = σ} (bodyChk {d = d} (checkSig-sound k σ (proj₁ (checkDatas-sound k σ eq fs)) eq i d leq)))
  → WfSig σ
accepted-wf k σ eq fs real =
  checkSig-wf k σ (proj₁ (checkDatas-sound k σ eq fs)) eq real

-- No closed normal evidence of Empty, for every signature, accepted or not.
accepted-Empty-nf : ∀ {σ e u} →
  Nf σ evid e → σ , ε ⊢[ evid ] e ⇐ empty ⊣ u → ⊥
accepted-Empty-nf = Empty-nf

-- Closed evidence progresses or exposes a Nat clash path, for every signature.
accepted-progress-raw : ∀ {σ e A u} →
  σ , ε ⊢[ evid ] e ⇐ A ⊣ u → Prog {σ} e ⊎ NatClash σ
accepted-progress-raw = progress-raw⇐

-- Closed evidence progresses under ClashFree σ.
accepted-progress : ∀ {σ e A u} →
  ClashFree σ → σ , ε ⊢[ evid ] e ⇐ A ⊣ u → Prog {σ} e
accepted-progress = progress-⇐

-- A step preserves closed evidence of Empty once every body is chk.
accepted-pres : ∀ k σ (eq : checkSig k σ ≡ ok tt) (fs : FragSig σ)
  → (∀ i d (leq : lookupDef σ i ≡ ok d)
       → Real {σ = σ} (bodyChk {d = d} (checkSig-sound k σ (proj₁ (checkDatas-sound k σ eq fs)) eq i d leq)))
  → ∀ {e e′}
  → σ , ε ⊨[ evid ] e ∶ empty
  → σ ⊢[ evid ] e ⟶ e′
  → σ , ε ⊨[ evid ] e′ ∶ empty
accepted-pres k σ eq fs real =
  preservation-σ (accepted-wf k σ eq fs real)

-- No closed evidence of Empty, if closed evidence normalises.
accepted-Empty-from : ∀ k σ (eq : checkSig k σ ≡ ok tt) (fs : FragSig σ)
  → (∀ i d (leq : lookupDef σ i ≡ ok d)
       → Real {σ = σ} (bodyChk {d = d} (checkSig-sound k σ (proj₁ (checkDatas-sound k σ eq fs)) eq i d leq)))
  → Normalisingσ σ
  → ∀ {e u} → σ , ε ⊢[ evid ] e ⇐ empty ⊣ u → ⊥
accepted-Empty-from k σ eq fs real =
  Empty-evid-fromσ (accepted-wf k σ eq fs real)
