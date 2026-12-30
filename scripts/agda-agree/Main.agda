------------------------------------------------------------------------
-- Read one signature or protocol-derivative batch file and print the
-- Agda reference verdict.
--
-- Modes:
--   agree FILE              check a signature with Muro.Agree.decide
--   agree --deriv FILE      evaluate finite Muro.Deriv queries
--   agree --deriv-rec FILE  evaluate recursive Muro.DerivRec queries
--
-- This module is the IO shell. It is not part of the --safe tree.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}
module Main where

open import Data.List.Base using (List; []; _∷_)
open import Data.String.Base using (String; _++_)
open import Data.Unit.Base using (⊤)
open import Function.Base using (case_of_)
open import IO.Primitive.Core using (IO; _>>=_)
open import IO.Primitive.Finite using (readFile; putStr)
open import Muro.Agree using (decide)
open import Muro.Agree.Deriv using (decideDeriv)
open import Muro.Agree.DerivRec using (decideDerivRec)

postulate
  getArgs : IO (List String)

{-# FOREIGN GHC import qualified System.Environment #-}
{-# FOREIGN GHC import qualified Data.Text #-}
{-# COMPILE GHC getArgs = fmap (fmap Data.Text.pack) System.Environment.getArgs #-}

usage : String
usage = "usage: agree [--deriv | --deriv-rec] FILE\n"

nl : String
nl = "\n"

main : IO ⊤
main =
  getArgs >>= λ args →
  case args of λ where
    (path ∷ []) →
      readFile path >>= λ txt →
      putStr (decide txt ++ nl)
    ("--deriv" ∷ path ∷ []) →
      readFile path >>= λ txt →
      putStr (decideDeriv txt ++ nl)
    ("--deriv-rec" ∷ path ∷ []) →
      readFile path >>= λ txt →
      putStr (decideDerivRec txt ++ nl)
    _ → putStr usage
