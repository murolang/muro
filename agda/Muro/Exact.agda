------------------------------------------------------------------------
-- Nat midpoint lemmas and the rational value of one₀, on top of
-- Muro.Reals. No postulate.
--
-- cell-eq is the collapsed-bound lemma: lo ≤ x ≤ hi, cell m ≤ lo, and
-- hi ≤ cell m give x ≡ cell m. strict-cell is the open interval for
-- m = suc k: lo ≤ x ≤ hi, suc (k + k) < lo, and hi < suc (cell (suc k))
-- give x ≡ cell (suc k). pred-low says suc (pred (cell (suc k))) ≤ lo
-- is that same lower bound. tiePick keeps an even index and steps an
-- odd one. signEncl takes the caller's verdict and reads it only when
-- the enclosure did not separate. That verdict is the sign of an
-- expression only when the caller has shown the expression equals the
-- rational they judged. This module does not assume that.
-- toRat one₀ is the rational value of the finite binary32 one₀ from
-- Muro.Reals. Correctness here is equality of naturals and of that
-- rational, not an identity on a kernel float.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.Exact where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; pred; s≤s)
open import Data.Nat.Properties using (≤-trans; ≤-antisym; +-suc)
open import Data.Rational.Base using (ℚ; 1ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; trans; subst)
open import Muro.Reals using (toRat; one₀)

cell : ℕ → ℕ
cell m = m + m

-- Collapsed bounds. cell m ≤ lo and hi ≤ cell m, with lo ≤ x ≤ hi,
-- give x ≡ cell m. The two bounds name one point.
cell-eq : ∀ m lo hi x → lo ≤ x → x ≤ hi → cell m ≤ lo → hi ≤ cell m → x ≡ cell m
cell-eq m lo hi x lox xhi midL hiR =
  ≤-antisym (≤-trans xhi hiR) (≤-trans midL lox)

-- 2 * (suc k) = suc (suc (2 * k)).
dbl-suc : ∀ k → suc k + suc k ≡ suc (suc (k + k))
dbl-suc k = cong suc (+-suc k k)

-- suc (pred (2 * (suc k))) reduces to 2 * (suc k).
pred-dbl : ∀ k → suc (pred (cell (suc k))) ≡ cell (suc k)
pred-dbl k = refl

-- suc (pred (2 * (suc k))) ≤ lo is 2 * k + 1 < lo.
pred-low : ∀ k lo → suc (pred (cell (suc k))) ≤ lo → suc (k + k) < lo
pred-low k lo le =
  subst (λ z → z ≤ lo) (dbl-suc k)
        (subst (λ z → z ≤ lo) (pred-dbl k) le)

-- suc (k + k) < lo peels to cell (suc k) ≤ lo.
low-le : ∀ k lo → suc (k + k) < lo → cell (suc k) ≤ lo
low-le k lo lt = subst (λ z → z ≤ lo) (sym (dbl-suc k)) lt

-- hi < suc c peels to hi ≤ c.
hi-le : ∀ {hi c} → hi < suc c → hi ≤ c
hi-le (s≤s le) = le

-- Open interval around 2 * (suc k).
-- suc (k + k) < lo is 2 * k + 1 < lo.
-- hi < suc (cell (suc k)) is hi < 2 * (suc k) + 1.
-- With lo ≤ x ≤ hi, x ≡ 2 * (suc k).
strict-cell : ∀ k lo hi x →
              lo ≤ x → x ≤ hi →
              suc (k + k) < lo →
              hi < suc (cell (suc k)) →
              x ≡ cell (suc k)
strict-cell k lo hi x lox xhi low high =
  cell-eq (suc k) lo hi x lox xhi (low-le k lo low) (hi-le high)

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
