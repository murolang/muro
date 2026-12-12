------------------------------------------------------------------------
-- Read one signature file and print checkSig's verdict.
-- The first argument is the path. The fuel is the first line of the file.
-- This module is the IO shell. It is not part of the --safe tree.
------------------------------------------------------------------------

module Main where

open import Data.List.Base using (List; []; _∷_)
open import Data.String.Base using (String; _++_)
open import Data.Unit.Base using (⊤)
open import Function.Base using (case_of_)
open import IO.Primitive.Core using (IO; _>>=_)
open import IO.Primitive.Finite using (readFile; putStr)
open import Muro.Agree using (decide)

postulate
  getArgs : IO (List String)

{-# FOREIGN GHC import qualified System.Environment #-}
{-# FOREIGN GHC import qualified Data.Text #-}
{-# COMPILE GHC getArgs = fmap (fmap Data.Text.pack) System.Environment.getArgs #-}

usage : String
usage = "usage: agree FILE\n"

nl : String
nl = "\n"

main : IO ⊤
main =
  getArgs >>= λ args →
  case args of λ where
    (path ∷ []) →
      readFile path >>= λ txt →
      putStr (decide txt ++ nl)
    _ → putStr usage
