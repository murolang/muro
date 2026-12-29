------------------------------------------------------------------------
-- S-expression harness for cross-checking Muro.DerivRec against Elixir.
--
-- Each non-empty input line is `(deriv-rec S (m1 m2 ...))` where `S`
-- is a recursive `SExp` and `m1 m2 ...` are `Mv` moves.
-- `decideDerivRecLine` runs `Muro.DerivRec.loadS` and `δ*` and prints
-- `ill-formed`, `ok <idx> <table>`, `none <table>`, or `bad`.
--
-- This module imports `Muro.Rec` and `Muro.DerivRec`, so it carries
-- `--safe --guardedness`.
------------------------------------------------------------------------

{-# OPTIONS --safe --guardedness #-}
module Muro.Agree.DerivRec where

open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Show using (show)
open import Data.Product using (_×_; _,_; ∃)
open import Data.String.Base using (String; _++_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Negation using (¬_)

open import Muro.Prefix using (Mv)
open import Muro.Rec using
  ( SExp; end; send; recv; dsend; drecv; esend; erecv
  ; isend; irecv; choose; branch; pcase; svar; mu
  )
open import Muro.DerivRec using
  ( Slot; s-end; s-send; s-recv; s-choose; s-branch; s-inert
  ; Table; loadS; δ*; Leg; closure; leg-δ*; δ*-sound; δ*-closed
  )
open import Muro.Agree.Deriv using
  ( S; atm; lst; _>>=_; mmap; seq2; eqStr; parseSexp
  ; splitLines; joinLines; joinSpaces
  ; tyOf; nexpOf; scrutOf; mvsOf; showTy
  )

------------------------------------------------------------------------
-- Parsing SExp from S-expressions.
------------------------------------------------------------------------

mutual
  sexpOf : S → Maybe SExp
  sexpOf (atm s) = if eqStr s "end" then just end else nothing
  sexpOf (lst (atm s ∷ atm x ∷ [])) =
    if eqStr s "svar" then just (svar x) else nothing
  sexpOf (lst (atm s ∷ a ∷ b ∷ [])) =
    if eqStr s "send" then seq2 (tyOf a) (sexpOf b) send
    else if eqStr s "recv" then seq2 (tyOf a) (sexpOf b) recv
    else if eqStr s "choose" then seq2 (sexpOf a) (sexpOf b) choose
    else if eqStr s "branch" then seq2 (sexpOf a) (sexpOf b) branch
    else if eqStr s "pcase" then spcaseOf a b
    else if eqStr s "mu" then muOf a b
    else nothing
  sexpOf (lst (atm s ∷ atm x ∷ a ∷ b ∷ [])) =
    if eqStr s "dsend" then seq2 (tyOf a) (sexpOf b) (dsend x)
    else if eqStr s "drecv" then seq2 (tyOf a) (sexpOf b) (drecv x)
    else if eqStr s "esend" then seq2 (nexpOf a) (sexpOf b) (esend x)
    else if eqStr s "erecv" then seq2 (nexpOf a) (sexpOf b) (erecv x)
    else if eqStr s "isend" then seq2 (sexpOf a) (sexpOf b) (isend x)
    else if eqStr s "irecv" then seq2 (sexpOf a) (sexpOf b) (irecv x)
    else nothing
  sexpOf _ = nothing

  muOf : S → S → Maybe SExp
  muOf (atm x) s = mmap (mu x) (sexpOf s)
  muOf _ _ = nothing

  spcaseOf : S → S → Maybe SExp
  spcaseOf sc (lst as) = seq2 (scrutOf sc) (sarmsOf as) pcase
  spcaseOf _ _ = nothing

  sarmsOf : List S → Maybe (List (String × SExp))
  sarmsOf [] = just []
  sarmsOf (lst (atm c ∷ p ∷ []) ∷ rest) =
    seq2 (sexpOf p) (sarmsOf rest) (λ q qs → (c , q) ∷ qs)
  sarmsOf _ = nothing

------------------------------------------------------------------------
-- Canonical printing of a compiled recursive slot table.
------------------------------------------------------------------------

showSlot : Slot → String
showSlot s-end = "s-end"
showSlot (s-send A j) = "(s-send " ++ showTy A ++ " " ++ show j ++ ")"
showSlot (s-recv A j) = "(s-recv " ++ showTy A ++ " " ++ show j ++ ")"
showSlot (s-choose j k) = "(s-choose " ++ show j ++ " " ++ show k ++ ")"
showSlot (s-branch j k) = "(s-branch " ++ show j ++ " " ++ show k ++ ")"
showSlot s-inert = "s-inert"

showTable : Table → String
showTable t = "(" ++ joinSpaces (map showSlot t) ++ ")"

------------------------------------------------------------------------
-- Query evaluation and general correctness lemmas.
------------------------------------------------------------------------

queryRecOf : S → Maybe (SExp × List Mv)
queryRecOf (lst (atm s ∷ p ∷ ms ∷ [])) =
  if eqStr s "deriv-rec" then seq2 (sexpOf p) (mvsOf ms) _,_ else nothing
queryRecOf _ = nothing

onDerivRec : Maybe (SExp × List Mv) → String
onDerivRec nothing = "bad"
onDerivRec (just (s , ms)) with loadS s
... | nothing = "ill-formed"
... | just (t , i) with δ* t ms i
...   | just j  = "ok " ++ show j ++ " " ++ showTable t
...   | nothing = "none " ++ showTable t

onDerivRec-ill : ∀ s ms → loadS s ≡ nothing → onDerivRec (just (s , ms)) ≡ "ill-formed"
onDerivRec-ill s ms eq rewrite eq = refl

onDerivRec-ok : ∀ s t i ms j →
  loadS s ≡ just (t , i) →
  δ* t ms i ≡ just j →
  onDerivRec (just (s , ms)) ≡ "ok " ++ show j ++ " " ++ showTable t
onDerivRec-ok s t i ms j lq dq rewrite lq | dq = refl

onDerivRec-none : ∀ s t i ms →
  loadS s ≡ just (t , i) →
  δ* t ms i ≡ nothing →
  onDerivRec (just (s , ms)) ≡ "none " ++ showTable t
onDerivRec-none s t i ms lq dq rewrite lq | dq = refl

onDerivRec-leg : ∀ s t i ms →
  loadS s ≡ just (t , i) →
  Leg t ms i →
  ∃ λ j → j ∈ closure t × onDerivRec (just (s , ms)) ≡ "ok " ++ show j ++ " " ++ showTable t
onDerivRec-leg s t i ms lq l with leg-δ* l
... | j , dq = j , δ*-closed {t} {ms} {i} {j} dq , onDerivRec-ok s t i ms j lq dq

onDerivRec-refuse : ∀ s t i ms →
  loadS s ≡ just (t , i) →
  ¬ Leg t ms i →
  onDerivRec (just (s , ms)) ≡ "none " ++ showTable t
onDerivRec-refuse s t i ms lq ¬l with δ* t ms i in dq
... | just _ with ¬l (δ*-sound dq)
...   | ()
onDerivRec-refuse s t i ms lq _ | nothing = onDerivRec-none s t i ms lq dq

decideDerivRecLine : String → String
decideDerivRecLine line = onDerivRec (parseSexp line >>= queryRecOf)

decideDerivRec : String → String
decideDerivRec txt = joinLines (map decideDerivRecLine (splitLines txt))

private
  ex-loop :
    decideDerivRecLine
      "(deriv-rec (mu \"X\" (send nat (svar \"X\"))) ((say out nat 0) (say out nat 1)))"
      ≡ "ok 0 ((s-send nat 0))"
  ex-loop = refl

  ex-shadow :
    decideDerivRecLine
      "(deriv-rec (mu \"Z\" (mu \"Y\" (choose (recv bit (svar \"Y\")) (mu \"Y\" (send nat (svar \"Z\")))))) ((sel out b1) (say out nat 0) (sel out b0) (say inn bit b0)))"
      ≡ "ok 0 ((s-choose 1 2) (s-recv bit 0) (s-send nat 0))"
  ex-shadow = refl

  ex-unguarded :
    decideDerivRecLine
      "(deriv-rec (mu \"X\" (svar \"X\")) ())"
      ≡ "ill-formed"
  ex-unguarded = refl

  ex-free :
    decideDerivRecLine
      "(deriv-rec (svar \"X\") ())"
      ≡ "ill-formed"
  ex-free = refl

  ex-inert :
    decideDerivRecLine
      "(deriv-rec (dsend \"n\" nat end) ((say out nat 0)))"
      ≡ "none (s-inert)"
  ex-inert = refl
