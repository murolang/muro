------------------------------------------------------------------------
-- Evidence-side constructive Cauchy reals, and an absolute-error
-- projection onto a finite binary32 value.
--
-- `Real` in this module is the sequence-plus-modulus representation
-- from the reals memo: `seq n` approximates, and `mod k` is a point
-- after which two approximations differ by at most `1/2^k`. The Muro
-- book spells this carrier `EvReal` and keeps it in evidence. It is
-- not a classical `CReal`: there is no completeness axiom and no
-- excluded middle. The memo's computable `Real` and its `embed` into
-- `CReal` are not defined here.
--
-- A finite binary32 value is an exact dyadic `m · 2^e` with
-- `|m| < 2^24` and `-149 ≤ e ≤ 104`. That box covers every finite
-- value, subnormal and normal. The pair `(m, e)` is not unique.
-- `toRat` is the value. NaN and the infinities are constructors of
-- `F32` and are outside `approx`.
--
-- `approx` is a witness, not the limit statement. It names an index
-- past the modulus and a rational inequality
-- `|seq n − toRat f| + 1/2^k ≤ ε`. That comparison is decidable.
-- `abs≤` is the limit reading of an absolute error, stated without
-- ordering the reals: for every extra precision `j` there is an index
-- after which every approximant lies within `ε + 1/2^j` of the
-- rational. `proj-ok` derives `abs≤` from the witness by the Cauchy
-- modulus and the triangle inequality.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.Reals where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; z≤n; NonZero; nonZero)
open import Data.Nat.Properties as ℕP using (m^n≢0; <ᵇ⇒<)
open import Data.Integer.Base as ℤ using (ℤ; +0; +[1+_]; -[1+_])
import Data.Integer.Properties as ℤP
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Rational.Base as ℚ
  using ( ℚ; mkℚ; 0ℚ; 1ℚ; ½
        ; -_; _+_; _*_; _-_; _≤_; _/_; ∣_∣
        ; NonNegative; nonNegative
        )
open import Data.Rational.Properties as ℚP
  using ( +-assoc; +-comm; +-identityˡ; +-identityʳ; +-inverseˡ; +-inverseʳ
        ; +-monoʳ-≤; neg-distrib-+
        ; *-zeroʳ; *-monoˡ-≤-nonNeg
        ; ≤-refl; ≤-trans; ≤ᵇ⇒≤; _≤?_
        ; ∣-p∣≡∣p∣; ∣p+q∣≤∣p∣+∣q∣; 0≤p⇒∣p∣≡p
        )
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
import Relation.Binary.PropositionalEquality.Properties as ≡P

------------------------------------------------------------------------
-- Powers of one half. `½^ k` is `1/2^k`.
------------------------------------------------------------------------

½^ : ℕ → ℚ
½^ zero    = 1ℚ
½^ (suc k) = ½ * ½^ k

0≤1ℚ : 0ℚ ≤ 1ℚ
0≤1ℚ = ≤ᵇ⇒≤ tt

0≤½ : 0ℚ ≤ ½
0≤½ = ≤ᵇ⇒≤ tt

0≤½^ : ∀ k → 0ℚ ≤ ½^ k
0≤½^ zero    = 0≤1ℚ
0≤½^ (suc k) = begin
  0ℚ        ≡⟨ *-zeroʳ ½ ⟨
  ½ * 0ℚ    ≤⟨ *-monoˡ-≤-nonNeg ½ {{nonNegative 0≤½}} (0≤½^ k) ⟩
  ½ * ½^ k  ∎
  where open ℚP.≤-Reasoning

------------------------------------------------------------------------
-- The constructive real. `mod k` is a point after which any two
-- approximants differ by at most `1/2^k`, the same convention as the
-- reals memo.
------------------------------------------------------------------------

record Real : Set where
  constructor mk
  field
    seq    : ℕ → ℚ
    mod    : ℕ → ℕ
    cauchy : ∀ k m n → mod k ℕ.≤ m → mod k ℕ.≤ n → ∣ seq m - seq n ∣ ≤ ½^ k

open Real public

------------------------------------------------------------------------
-- Finite binary32 as an exact dyadic. The exponent bounds are the
-- binary32 range: the least positive subnormal is `1 · 2^-149`, and
-- the greatest finite value is `(2^24 - 1) · 2^104`.
------------------------------------------------------------------------

record Fin32 : Set where
  constructor mkFin
  field
    mant     : ℤ
    exp      : ℤ
    mant-fit : ℤ.∣ mant ∣ ℕ.< 2 ^ 24
    exp-lo   : (ℤ.- (ℤ.+ 149)) ℤ.≤ exp
    exp-hi   : exp ℤ.≤ (ℤ.+ 104)

open Fin32 public

data Sign : Set where
  pos neg : Sign

-- NaN and the infinities are not finite. `approx` takes a `Fin32`.
data F32 : Set where
  nan  : F32
  inf  : Sign → F32
  fin  : Fin32 → F32

toRat : Fin32 → ℚ
toRat f = scale (mant f) (exp f)
  where
    scale : ℤ → ℤ → ℚ
    scale m (ℤ.+ e)      = (m ℤ.* (ℤ.+ (2 ^ e))) / 1
    scale m (-[1+ e ]) = (m / (2 ^ suc e)) {{m^n≢0 2 (suc e)}}

-- `1 · 2^0` and `2 · 2^-1` are the same rational, both inside the box.
one₀ : Fin32
one₀ = mkFin (ℤ.+ 1) (ℤ.+ 0)
  (<ᵇ⇒< 1 (2 ^ 24) tt)
  (ℤP.≤ᵇ⇒≤ tt)
  (ℤP.≤ᵇ⇒≤ tt)

one₋ : Fin32
one₋ = mkFin (ℤ.+ 2) -[1+ 0 ]
  (<ᵇ⇒< 2 (2 ^ 24) tt)
  (ℤP.≤ᵇ⇒≤ tt)
  (ℤP.≤ᵇ⇒≤ tt)

reps-agree : toRat one₀ ≡ toRat one₋
reps-agree = refl

------------------------------------------------------------------------
-- Constant reals, used for the embedding of a finite value and for
-- the sanity lemmas.
------------------------------------------------------------------------

∣0∣≡0 : ∣ 0ℚ ∣ ≡ 0ℚ
∣0∣≡0 = 0≤p⇒∣p∣≡p (≤-refl {0ℚ})

p-p≡0 : ∀ p → p - p ≡ 0ℚ
p-p≡0 p = +-inverseʳ p

∣p-p∣≡0 : ∀ p → ∣ p - p ∣ ≡ 0ℚ
∣p-p∣≡0 p = trans (cong ∣_∣ (p-p≡0 p)) ∣0∣≡0

∣p-p∣≤½^ : ∀ p k → ∣ p - p ∣ ≤ ½^ k
∣p-p∣≤½^ p k = begin
  ∣ p - p ∣  ≡⟨ ∣p-p∣≡0 p ⟩
  0ℚ         ≤⟨ 0≤½^ k ⟩
  ½^ k       ∎
  where open ℚP.≤-Reasoning

const : ℚ → Real
const c = mk (λ _ → c) (λ _ → 0) (λ k _ _ _ _ → ∣p-p∣≤½^ c k)

-- The rational embedding is the constant sequence at `toRat f`,
-- with a modulus that is already satisfied at index 0.
toReal : Fin32 → Real
toReal f = const (toRat f)

------------------------------------------------------------------------
-- `approx r f ε` is a checkable witness: some precision `k`, some
-- index `n` at or after `mod k`, and
-- `|seq n − toRat f| + 1/2^k ≤ ε`.
-- It is not `abs≤ (toRat f) r ε`. The slack `1/2^k` is part of the
-- witness, so an exact value is witnessed at `ε = 1/2^k`, not at `0`.
------------------------------------------------------------------------

approx : Real → Fin32 → ℚ → Set
approx r f ε =
  Σ ℕ (λ k →
  Σ ℕ (λ n →
    mod r k ℕ.≤ n × (∣ seq r n - toRat f ∣ + ½^ k ≤ ε)))

-- The gap test at a chosen index is a rational comparison, so a
-- concrete witness is decided by computation.
gap≤? : (r : Real) (f : Fin32) (ε : ℚ) (k n : ℕ) →
        Dec (∣ seq r n - toRat f ∣ + ½^ k ≤ ε)
gap≤? r f ε k n = (∣ seq r n - toRat f ∣ + ½^ k) ≤? ε

witnessAt? : (r : Real) (f : Fin32) (ε : ℚ) (k n : ℕ) →
             Dec (mod r k ℕ.≤ n × (∣ seq r n - toRat f ∣ + ½^ k ≤ ε))
witnessAt? r f ε k n with mod r k ℕP.≤? n | gap≤? r f ε k n
... | yes p | yes q = yes (p , q)
... | no ¬p | _     = no (λ { (p , _) → ¬p p })
... | yes _ | no ¬q = no (λ { (_ , q) → ¬q q })

approx-mono : ∀ {r f ε ε′} → ε ≤ ε′ → approx r f ε → approx r f ε′
approx-mono ε≤ε′ (k , n , past , gap) = k , n , past , ≤-trans gap ε≤ε′

-- Exact constant: the witness pays `1/2^k` and no more.
const-approx : ∀ f k → approx (const (toRat f)) f (½^ k)
const-approx f k = k , 0 , z≤n , gap
  where
    c = toRat f
    gap : ∣ c - c ∣ + ½^ k ≤ ½^ k
    gap = begin
      ∣ c - c ∣ + ½^ k  ≡⟨ cong (_+ ½^ k) (∣p-p∣≡0 c) ⟩
      0ℚ + ½^ k         ≡⟨ +-identityˡ (½^ k) ⟩
      ½^ k              ∎
      where open ℚP.≤-Reasoning

------------------------------------------------------------------------
-- `|x − r| ≤ ε` for a rational `x`, a real `r`, and a rational `ε`.
-- For every extra precision `j` there is an `N` such that every
-- `m ≥ N` satisfies `|x − seq m| ≤ ε + 1/2^j`.
------------------------------------------------------------------------

abs≤ : ℚ → Real → ℚ → Set
abs≤ x r ε =
  ∀ j → Σ ℕ (λ N →
    ∀ m → N ℕ.≤ m → ∣ x - seq r m ∣ ≤ ε + ½^ j)

-- `(x − b) + (b − c) ≡ x − c`.
bridge : ∀ x b c → (x - b) + (b - c) ≡ x - c
bridge x b c = begin
  (x - b) + (b - c)                ≡⟨ +-assoc x (- b) (b - c) ⟩
  x + ((- b) + (b - c))            ≡⟨ cong (x +_) (sym (+-assoc (- b) b (- c))) ⟩
  x + (((- b) + b) + (- c))        ≡⟨ cong (λ h → x + (h + (- c))) (+-inverseˡ b) ⟩
  x + (0ℚ + (- c))                 ≡⟨ cong (x +_) (+-identityˡ (- c)) ⟩
  x + (- c)                        ∎
  where open ≡P.≡-Reasoning

neg-involutive : ∀ p → - (- p) ≡ p
neg-involutive (mkℚ +[1+ _ ] _ _) = refl
neg-involutive (mkℚ +0       _ _) = refl
neg-involutive (mkℚ -[1+ _ ] _ _) = refl

-- `-(p − q) ≡ q − p`, so the absolute value does not see the order.
neg-flip : ∀ p q → - (p - q) ≡ q - p
neg-flip p q = begin
  - (p - q)            ≡⟨ neg-distrib-+ p (- q) ⟩
  (- p) + (- (- q))    ≡⟨ cong ((- p) +_) (neg-involutive q) ⟩
  (- p) + q            ≡⟨ +-comm (- p) q ⟩
  q + (- p)            ∎
  where open ≡P.≡-Reasoning

∣p-q∣≡∣q-p∣ : ∀ p q → ∣ p - q ∣ ≡ ∣ q - p ∣
∣p-q∣≡∣q-p∣ p q = begin
  ∣ p - q ∣      ≡⟨ cong ∣_∣ (sym (neg-flip q p)) ⟩
  ∣ - (q - p) ∣  ≡⟨ ∣-p∣≡∣p∣ (q - p) ⟩
  ∣ q - p ∣      ∎
  where open ≡P.≡-Reasoning

-- `0 ≤ δ` gives `ε ≤ ε + δ`.
≤+ : ∀ {ε δ} → 0ℚ ≤ δ → ε ≤ ε + δ
≤+ {ε} {δ} 0≤δ = begin
  ε        ≡⟨ +-identityʳ ε ⟨
  ε + 0ℚ   ≤⟨ +-monoʳ-≤ ε 0≤δ ⟩
  ε + δ    ∎
  where open ℚP.≤-Reasoning

-- From the witness, every later approximant stays inside `ε`, and the
-- extra `1/2^j` is room the limit statement asks for.
proj-ok : ∀ r ε f → approx r f ε → abs≤ (toRat f) r ε
proj-ok r ε f (k , n , past , gap) j = mod r k , later
  where
    x  = toRat f
    sn = seq r n

    later : ∀ m → mod r k ℕ.≤ m → ∣ x - seq r m ∣ ≤ ε + ½^ j
    later m mk≤m = begin
      ∣ x - seq r m ∣
        ≡⟨ cong ∣_∣ (sym (bridge x sn (seq r m))) ⟩
      ∣ (x - sn) + (sn - seq r m) ∣
        ≤⟨ ∣p+q∣≤∣p∣+∣q∣ (x - sn) (sn - seq r m) ⟩
      ∣ x - sn ∣ + ∣ sn - seq r m ∣
        ≤⟨ +-monoʳ-≤ ∣ x - sn ∣ (cauchy r k n m past mk≤m) ⟩
      ∣ x - sn ∣ + ½^ k
        ≡⟨ cong (_+ ½^ k) (∣p-q∣≡∣q-p∣ x sn) ⟩
      ∣ sn - x ∣ + ½^ k
        ≤⟨ gap ⟩
      ε
        ≤⟨ ≤+ (0≤½^ j) ⟩
      ε + ½^ j
      ∎
      where open ℚP.≤-Reasoning

-- The constant embedding meets the limit statement at every `1/2^k`,
-- and also at error 0. The witness `approx` cannot state the zero:
-- it always adds a positive slack. The limit statement can.
toReal-ok : ∀ f k → abs≤ (toRat f) (toReal f) (½^ k)
toReal-ok f k = proj-ok (toReal f) (½^ k) f (const-approx f k)

const-exact : ∀ c → abs≤ c (const c) 0ℚ
const-exact c j = 0 , λ _ _ → begin
  ∣ c - c ∣  ≡⟨ ∣p-p∣≡0 c ⟩
  0ℚ         ≤⟨ 0≤½^ j ⟩
  ½^ j       ≡⟨ +-identityˡ (½^ j) ⟨
  0ℚ + ½^ j  ∎
  where open ℚP.≤-Reasoning

toReal-exact : ∀ f → abs≤ (toRat f) (toReal f) 0ℚ
toReal-exact f = const-exact (toRat f)
