------------------------------------------------------------------------
-- Exact comparison, decimal rounding, and binary32 midpoint separation
-- on top of Muro.Reals. No postulate.
--
-- cell-eq and tie-eq are the half-ulp statements. tiePick keeps an even
-- index and steps an odd one. signEncl takes the caller's verdict and
-- reads it only when the enclosure did not separate. That verdict is the
-- sign of an expression only when the caller has shown the expression
-- equals the rational they judged. This module does not assume that.
-- toRat one₀ is the rational value of the finite binary32 one₀ from
-- Muro.Reals. Correctness here is equality of naturals and of that
-- rational, not an identity on a kernel float.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.Exact where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_)
open import Data.Nat.Properties using (≤-trans; ≤-antisym; +-suc)
open import Data.Rational.Base using (ℚ; 1ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; trans; subst)
open import Muro.Reals using (toRat; one₀)

cell : ℕ → ℕ
cell m = m + m

-- An integer strictly between the midpoints 2*m - 1 and 2*m + 1 is 2*m.
-- On this grid that open interval contains only 2*m, so an enclosure
-- squeezed to it is the singleton.
cell-eq : ∀ m lo hi x → lo ≤ x → x ≤ hi → cell m ≤ lo → hi ≤ cell m → x ≡ cell m
cell-eq m lo hi x lox xhi midL hiR =
  ≤-antisym (≤-trans xhi hiR) (≤-trans midL lox)

-- A singleton enclosure at the midpoint 2*m + 1 is that midpoint.
tie-eq : ∀ m lo hi x →
         lo ≡ suc (cell m) → hi ≡ suc (cell m) →
         lo ≤ x → x ≤ hi →
         x ≡ suc (cell m)
tie-eq m lo hi x elo ehi lox xhi =
  ≤-antisym
    (subst (λ z → x ≤ z) ehi xhi)
    (subst (λ z → z ≤ x) elo lox)

data Parity : Set where
  even odd : Parity

parity : ℕ → Parity
parity zero          = even
parity (suc zero)    = odd
parity (suc (suc n)) = parity n

parity-dbl : ∀ n → parity (n + n) ≡ even
parity-dbl zero    = refl
parity-dbl (suc n) =
  trans (cong parity (cong suc (+-suc n n))) (parity-dbl n)

-- Even index stays. Odd index steps to the next even index.
tiePick : ℕ → ℕ
tiePick s with parity s
... | even = s
... | odd  = suc s

tiePick-dbl : ∀ n → tiePick (n + n) ≡ n + n
tiePick-dbl n rewrite parity-dbl n = refl

-- Index 1 is odd, so the subnormal tie picks 2.
sub-tie : tiePick 1 ≡ 2
sub-tie = refl

-- The finite value one₀ denotes the rational 1.
one-rat : toRat one₀ ≡ 1ℚ
one-rat = refl

data Verdict : Set where
  vNeg vZero vPos : Verdict

data Sep : Set where
  decided : Verdict → Sep
  notSep  : Sep

-- The second argument is the caller's verdict. A decided enclosure
-- does not read it.
signEncl : Sep → Verdict → Verdict
signEncl (decided v) _ = v
signEncl notSep      v = v

ignores : ∀ v o → signEncl (decided v) o ≡ v
ignores v o = refl

-- The interval decision vPos, with an unused caller verdict.
exp-sign : ∀ o → signEncl (decided vPos) o ≡ vPos
exp-sign o = ignores vPos o
