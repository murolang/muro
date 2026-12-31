------------------------------------------------------------------------
-- Safe Agda model of part of the computable Cauchy representation,
-- parameterized classical CReal axioms and the irrational-power case split,
-- and the erased bridge statements.
--
-- Not a proof of std:real-comp.muro. mul, sqrt, compare, and the quotients
-- are absent. csqrt2-sq and csqrt2-irrat are record fields, not the Muro
-- proofs of those facts.
--
-- Everything in this module checks under --safe --without-K with zero
-- postulates:
--   1. CompReal stores only seq : Nat -> Q and mod : Nat -> Nat (matching
--      the runtime data Real in std:real-comp.muro, without storing a
--      Cauchy proof inside the run value).
--   2. Cauchy and EqReal are external predicates on CompReal; ofRat,
--      neg, add, and sub have explicit Cauchy proofs (doubleReal x is
--      definitionally add x x, so add-cauchy cx cx supplies its Cauchy
--      proof), and EqReal satisfies reflexivity, symmetry,
--      double-negation, and add commutativity.
--   3. ClassicalReals and LEM are explicit record/function parameters
--      (not postulates), and irrational-power proves the elimination-form
--      IrrationalPower theorem by the classical case split on whether
--      sqrt(2)^sqrt(2) is rational.
--   4. Bridge packages the types of embed, embed-zero, embed-one,
--      Cauchy-guarded add-agree and mul-agree, neg-agree, and
--      embed-eqReal, and derives sub-agree and double-agree with zero
--      postulates.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}
module Muro.RealBridge where

open import Data.Empty using (⊥)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _⊔_)
open import Data.Nat.Properties as ℕP using (m≤m⊔n; m≤n⊔m; ⊔-comm)
open import Data.Rational.Base as ℚ
  using (ℚ; 0ℚ; 1ℚ; ½; -_; _+_; _*_; _-_; _≤_; ∣_∣)
open import Data.Rational.Properties as ℚP
  using ( +-assoc; +-comm; +-identityˡ; +-identityʳ; +-inverseʳ
        ; +-mono-≤; neg-distrib-+; *-distribʳ-+
        ; ≤-refl; ≤-trans; ≤ᵇ⇒≤
        ; ∣-p∣≡∣p∣; ∣p+q∣≤∣p∣+∣q∣
        )
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
import Relation.Binary.PropositionalEquality.Properties as ≡P

open import Muro.Reals using (½^; 0≤½^; ∣p-p∣≤½^; ≤+; neg-involutive)

------------------------------------------------------------------------
-- Computable layer: sequence + modulus representation (std:real-comp.muro)
------------------------------------------------------------------------

record CompReal : Set where
  constructor mkComp
  field
    seq : ℕ → ℚ
    mod : ℕ → ℕ

open CompReal public

Cauchy : CompReal → Set
Cauchy x =
  ∀ k m n → mod x k ℕ.≤ m → mod x k ℕ.≤ n → ∣ seq x m - seq x n ∣ ≤ ½^ k

twoHalf : ℕ → ℚ
twoHalf k = ½^ k + ½^ k

-- Matches EqReal in std:real-comp.muro: |seq x (mod x k) - seq y (mod y k)| <= 2 * 2^{-k}.
EqReal : CompReal → CompReal → Set
EqReal x y =
  ∀ k → ∣ seq x (mod x k) - seq y (mod y k) ∣ ≤ twoHalf k

ofRat : ℚ → CompReal
ofRat q = mkComp (λ _ → q) (λ _ → zero)

neg : CompReal → CompReal
neg x = mkComp (λ n → - seq x n) (mod x)

add : CompReal → CompReal → CompReal
add x y = mkComp
  (λ n → seq x n + seq y n)
  (λ k → mod x (suc k) ⊔ mod y (suc k))

sub : CompReal → CompReal → CompReal
sub x y = add x (neg y)

doubleReal : CompReal → CompReal
doubleReal x = add x x

------------------------------------------------------------------------
-- Constructive soundness of the computable operations
------------------------------------------------------------------------

½+½≡1 : ½ + ½ ≡ 1ℚ
½+½≡1 = refl

½^+½^≡½^ : ∀ k → ½^ (suc k) + ½^ (suc k) ≡ ½^ k
½^+½^≡½^ k = begin
  (½ * ½^ k) + (½ * ½^ k)  ≡⟨ sym (*-distribʳ-+ (½^ k) ½ ½) ⟩
  (½ + ½) * ½^ k           ≡⟨ cong (_* ½^ k) ½+½≡1 ⟩
  1ℚ * ½^ k                ≡⟨ *-comm-1 (½^ k) ⟩
  ½^ k                     ∎
  where
    open ≡P.≡-Reasoning
    *-comm-1 : ∀ q → 1ℚ * q ≡ q
    *-comm-1 q = ℚP.*-identityˡ q

neg-diff : ∀ p q → (- p) - (- q) ≡ - (p - q)
neg-diff p q = sym (neg-distrib-+ p (- q))

sum-diff-rearrange : ∀ a b c d → (a + b) - (c + d) ≡ (a - c) + (b - d)
sum-diff-rearrange a b c d = begin
  (a + b) + (- (c + d))          ≡⟨ cong ((a + b) +_) (neg-distrib-+ c d) ⟩
  (a + b) + ((- c) + (- d))      ≡⟨ +-assoc a b ((- c) + (- d)) ⟩
  a + (b + ((- c) + (- d)))      ≡⟨ cong (a +_) (sym (+-assoc b (- c) (- d))) ⟩
  a + ((b + (- c)) + (- d))      ≡⟨ cong (λ z → a + (z + (- d))) (+-comm b (- c)) ⟩
  a + (((- c) + b) + (- d))      ≡⟨ cong (a +_) (+-assoc (- c) b (- d)) ⟩
  a + ((- c) + (b + (- d)))      ≡⟨ sym (+-assoc a (- c) (b - d)) ⟩
  (a - c) + (b - d)              ∎
  where open ≡P.≡-Reasoning

ofRat-cauchy : ∀ q → Cauchy (ofRat q)
ofRat-cauchy q k _ _ _ _ = ∣p-p∣≤½^ q k

neg-cauchy : ∀ {x} → Cauchy x → Cauchy (neg x)
neg-cauchy {x} cx k m n hm hn = begin
  ∣ (- seq x m) - (- seq x n) ∣
    ≡⟨ cong ∣_∣ (neg-diff (seq x m) (seq x n)) ⟩
  ∣ - (seq x m - seq x n) ∣
    ≡⟨ ∣-p∣≡∣p∣ (seq x m - seq x n) ⟩
  ∣ seq x m - seq x n ∣
    ≤⟨ cx k m n hm hn ⟩
  ½^ k
  ∎
  where open ℚP.≤-Reasoning

add-cauchy : ∀ {x y} → Cauchy x → Cauchy y → Cauchy (add x y)
add-cauchy {x} {y} cx cy k m n hm hn = begin
  ∣ (seq x m + seq y m) - (seq x n + seq y n) ∣
    ≡⟨ cong ∣_∣ (sum-diff-rearrange (seq x m) (seq y m) (seq x n) (seq y n)) ⟩
  ∣ (seq x m - seq x n) + (seq y m - seq y n) ∣
    ≤⟨ ∣p+q∣≤∣p∣+∣q∣ (seq x m - seq x n) (seq y m - seq y n) ⟩
  ∣ seq x m - seq x n ∣ + ∣ seq y m - seq y n ∣
    ≤⟨ +-mono-≤ (cx (suc k) m n (ℕP.≤-trans (m≤m⊔n (mod x (suc k)) (mod y (suc k))) hm)
                                (ℕP.≤-trans (m≤m⊔n (mod x (suc k)) (mod y (suc k))) hn))
                (cy (suc k) m n (ℕP.≤-trans (m≤n⊔m (mod x (suc k)) (mod y (suc k))) hm)
                                (ℕP.≤-trans (m≤n⊔m (mod x (suc k)) (mod y (suc k))) hn)) ⟩
  ½^ (suc k) + ½^ (suc k)
    ≡⟨ ½^+½^≡½^ k ⟩
  ½^ k
  ∎
  where open ℚP.≤-Reasoning

sub-cauchy : ∀ {x y} → Cauchy x → Cauchy y → Cauchy (sub x y)
sub-cauchy {x} {y} cx cy = add-cauchy {x} {neg y} cx (neg-cauchy {y} cy)

∣p-p∣≤twoHalf : ∀ p k → ∣ p - p ∣ ≤ twoHalf k
∣p-p∣≤twoHalf p k = ≤-trans (∣p-p∣≤½^ p k) (≤+ (0≤½^ k))

eqReal-refl : ∀ x → EqReal x x
eqReal-refl x k = ∣p-p∣≤twoHalf (seq x (mod x k)) k

eqReal-sym : ∀ {x y} → EqReal x y → EqReal y x
eqReal-sym {x} {y} xy k = begin
  ∣ seq y (mod y k) - seq x (mod x k) ∣
    ≡⟨ Muro.Reals.∣p-q∣≡∣q-p∣ (seq y (mod y k)) (seq x (mod x k)) ⟩
  ∣ seq x (mod x k) - seq y (mod y k) ∣
    ≤⟨ xy k ⟩
  twoHalf k
  ∎
  where open ℚP.≤-Reasoning

neg-invol-eqReal : ∀ x → EqReal (neg (neg x)) x
neg-invol-eqReal x k = begin
  ∣ (- (- seq x idx)) - seq x idx ∣
    ≡⟨ cong (λ q → ∣ q - seq x idx ∣) (neg-involutive (seq x idx)) ⟩
  ∣ seq x idx - seq x idx ∣
    ≤⟨ ∣p-p∣≤twoHalf (seq x idx) k ⟩
  twoHalf k
  ∎
  where
    open ℚP.≤-Reasoning
    idx = mod x k

add-comm-eqReal : ∀ x y → EqReal (add x y) (add y x)
add-comm-eqReal x y k = begin
  ∣ (seq x nxy + seq y nxy) - (seq y nyx + seq x nyx) ∣
    ≡⟨ cong (λ idx → ∣ (seq x nxy + seq y nxy) - (seq y idx + seq x idx) ∣)
            (⊔-comm (mod y (suc k)) (mod x (suc k))) ⟩
  ∣ (seq x nxy + seq y nxy) - (seq y nxy + seq x nxy) ∣
    ≡⟨ cong (λ q → ∣ q - (seq y nxy + seq x nxy) ∣) (+-comm (seq x nxy) (seq y nxy)) ⟩
  ∣ (seq y nxy + seq x nxy) - (seq y nxy + seq x nxy) ∣
    ≤⟨ ∣p-p∣≤twoHalf (seq y nxy + seq x nxy) k ⟩
  twoHalf k
  ∎
  where
    open ℚP.≤-Reasoning
    nxy = mod (add x y) k
    nyx = mod (add y x) k

------------------------------------------------------------------------
-- Parameterized classical layer and IrrationalPower (zero postulates)
------------------------------------------------------------------------

LEM : Set₁
LEM = ∀ (P : Set) → P ⊎ ¬ P

record ClassicalReals : Set₁ where
  field
    CReal         : Set
    czero         : CReal
    cone          : CReal
    cadd          : CReal → CReal → CReal
    cmul          : CReal → CReal → CReal
    cneg          : CReal → CReal
    cle           : CReal → CReal → Set
    cpow          : CReal → CReal → CReal
    Rational      : CReal → Set

    ctwo-rat      : Rational (cadd cone cone)
    csqrt2        : CReal
    csqrt2-nonneg : cle czero csqrt2
    csqrt2-sq     : cmul csqrt2 csqrt2 ≡ cadd cone cone
    csqrt2-irrat  : ¬ Rational csqrt2
    cpow-two      : ∀ a → cpow a (cadd cone cone) ≡ cmul a a
    cpow-mul      : ∀ a b c → cle czero a → cpow (cpow a b) c ≡ cpow a (cmul b c)

  Irrational : CReal → Set
  Irrational x = ¬ Rational x

  -- Elimination-form existence matching std:real-class.muro:
  -- there exist irrationals a and b whose power a^b is rational.
  IrrationalPower : Set₁
  IrrationalPower =
    ∀ (Q : Set) →
    (∀ a b → Irrational a → Irrational b → Rational (cpow a b) → Q) →
    Q

irrational-power : (C : ClassicalReals) → LEM → ClassicalReals.IrrationalPower C
irrational-power C lem Q k = go (lem (Rational (cpow csqrt2 csqrt2)))
  where
    open ClassicalReals C

    tower-eq : cpow (cpow csqrt2 csqrt2) csqrt2 ≡ cadd cone cone
    tower-eq =
      trans (cpow-mul csqrt2 csqrt2 csqrt2 csqrt2-nonneg)
        (trans (cong (cpow csqrt2) csqrt2-sq)
          (trans (cpow-two csqrt2) csqrt2-sq))

    tower-rat : Rational (cpow (cpow csqrt2 csqrt2) csqrt2)
    tower-rat = subst Rational (sym tower-eq) ctwo-rat

    go : Rational (cpow csqrt2 csqrt2) ⊎ ¬ Rational (cpow csqrt2 csqrt2) → Q
    go (inj₁ rat)   = k csqrt2 csqrt2 csqrt2-irrat csqrt2-irrat rat
    go (inj₂ irrat) = k (cpow csqrt2 csqrt2) csqrt2 irrat csqrt2-irrat tower-rat

------------------------------------------------------------------------
-- Parameterized erased bridge between CompReal and ClassicalReals
------------------------------------------------------------------------

record Bridge (C : ClassicalReals) : Set where
  open ClassicalReals C
  field
    embed        : CompReal → CReal
    embed-zero   : embed (ofRat 0ℚ) ≡ czero
    embed-one    : embed (ofRat 1ℚ) ≡ cone
    add-agree    : ∀ x y → Cauchy x → Cauchy y →
                   embed (add x y) ≡ cadd (embed x) (embed y)
    mul-op       : CompReal → CompReal → CompReal
    mul-agree    : ∀ x y → Cauchy x → Cauchy y →
                   embed (mul-op x y) ≡ cmul (embed x) (embed y)
    neg-agree    : ∀ x →
                   embed (neg x) ≡ cneg (embed x)
    embed-eqReal : ∀ {x y} → EqReal x y →
                   embed x ≡ embed y

  sub-agree : ∀ x y → Cauchy x → Cauchy y →
              embed (sub x y) ≡ cadd (embed x) (cneg (embed y))
  sub-agree x y cx cy =
    trans (add-agree x (neg y) cx (neg-cauchy {y} cy))
          (cong (cadd (embed x)) (neg-agree y))

  double-agree : ∀ x → Cauchy x →
                 embed (doubleReal x) ≡ cadd (embed x) (embed x)
  double-agree x cx = add-agree x x cx cx
