------------------------------------------------------------------------
-- A syntactic filter on the natural number stored in `flit`.
--
-- `finite32 n` is true when n is below 2^32 and bits 23 through 30 are
-- not all ones. Those bits are the binary32 exponent field. The filter
-- admits zeros, subnormals, finite normals, and both signed zeros. It
-- refuses an infinity or a NaN pattern.
--
-- This is not an interpretation. No function in this module sends a
-- pattern to a rational, a real, or a float, and none of them computes
-- an F32 operation. Check uses the Bool as a premise of the literal rule.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.F32Bits where

open import Data.Bool.Base using (Bool; not; if_then_else_; _∧_)
open import Data.Nat.Base using (ℕ; zero; suc; _<ᵇ_; _≡ᵇ_; _∸_)

-- Halve once. Structural on n.
div2 : ℕ → ℕ
div2 zero          = zero
div2 (suc zero)    = zero
div2 (suc (suc n)) = suc (div2 n)

-- Shift right by k bits. Structural on k.
shiftr : ℕ → ℕ → ℕ
shiftr zero    n = n
shiftr (suc k) n = shiftr k (div2 n)

-- Low 8 bits of a value that is below 512. `shiftr 23` of a natural
-- below 2^32 is below 512, so one subtraction covers that range.
-- A larger input is already rejected by the width test in `finite32`.
low8 : ℕ → ℕ
low8 n = if n <ᵇ 256 then n else n ∸ 256

-- 2^32. A pattern that does not fit in 32 bits is not a binary32 name.
two³² : ℕ
two³² = 4294967296

finite32 : ℕ → Bool
finite32 n = (n <ᵇ two³²) ∧ not (low8 (shiftr 23 n) ≡ᵇ 255)
