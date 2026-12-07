------------------------------------------------------------------------
-- Evidence that wrapping word operations are monoid operations.
--
-- `wlaw` is one evidence form, not a new term constructor. `decide`
-- accepts associativity, commutativity, and both identity laws of
-- addi, muli, andi, ori, and xori, at U8, U32, U64, and I64. The
-- carrier of an I64 equation is the `i64` constructor. A word literal
-- or an ofNat of a closed numeral is the identity constant when its
-- residue is the constant. Subterms are compared as written.
-- Nothing here executes the schema at 2^64.
--
-- The named theorems are the ℕ facts. addi and muli are residues of
-- ℕ addition and multiplication. andi, ori, and xori are the bitwise
-- operations of Muro.Word. Identity is stated for every ℕ as agreement
-- with the residue, and again as agreement with x when x is already a
-- residue.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.WordLaw where

open import Data.Bool.Base using (Bool; true; false; T; _∧_; _∨_; not)
open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; is-just)
open import Data.Nat.Base
  using ( ℕ; zero; suc; _+_; _*_; _∸_; _≡ᵇ_; _<_; _≤_; z≤n; s≤s
        ; NonZero; nonZero; ≢-nonZero; _%_; _/_)
open import Data.Nat.DivMod
  using ( m%n%n≡m%n; %-distribˡ-+; %-distribˡ-*; m*n%n≡0
        ; m<n⇒m%n≡m; m%n<n; [m+kn]%n≡m%n; m≡m%n+[m/n]*n
        ; m<n⇒m/n≡0; m/n≡1+[m∸n]/n; n%1≡0)
open import Data.Nat.Properties
  using ( +-assoc; +-comm; +-identityˡ; +-identityʳ
        ; *-assoc; *-comm; *-identityˡ; *-identityʳ; *-zeroˡ
        ; *-distribʳ-+
        ; +-mono-≤; *-monoʳ-≤; ≤-trans; ≤-pred
        ; m≤m+n; m≤n+m; m∸n≤m; m∸[m∸n]≡n; +-∸-assoc
        ; m+n∸n≡m; n<1+n; *-distribˡ-∸; 0∸n≡0; +-suc
        ; [m+n]∸[m+o]≡n∸o)
open import Data.Product.Base using (Σ; _,_; proj₂)
open import Data.String.Base using (String)
open import Data.Unit.Base using (⊤)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Binary.PropositionalEquality.Properties
  using (module ≡-Reasoning)

open import Muro.Base using (Result; ok; fail; fromBool)
open import Muro.Syntax
open import Muro.Word
  using ( modulus; bits; _%w_; pow2
        ; wrapAddN; wrapMulN
        ; andB; andN; notN; orN; xorN
        ; ℕ←)
open import Muro.WordLink using (same)

------------------------------------------------------------------------
-- Arithmetic modulo a concrete nonzero d.
------------------------------------------------------------------------

n%n≡0 : ∀ n .{{_ : NonZero n}} → n % n ≡ 0
n%n≡0 n = trans (cong (_% n) (sym (*-identityˡ n))) (m*n%n≡0 1 n)

pullˡ+ : ∀ d a z .{{_ : NonZero d}} → ((a % d) + z) % d ≡ (a + z) % d
pullˡ+ d a z = trans (%-distribˡ-+ (a % d) z d)
  (trans (cong (λ v → (v + (z % d)) % d) (m%n%n≡m%n a d))
         (sym (%-distribˡ-+ a z d)))

pullʳ+ : ∀ d x b .{{_ : NonZero d}} → (x + (b % d)) % d ≡ (x + b) % d
pullʳ+ d x b =
  trans (cong (_% d) (+-comm x (b % d)))
  (trans (pullˡ+ d b x)
         (cong (_% d) (+-comm b x)))

add-assoc′ : ∀ d x y z .{{_ : NonZero d}} →
  (((x + y) % d) + z) % d ≡ (x + ((y + z) % d)) % d
add-assoc′ d x y z =
  trans (pullˡ+ d (x + y) z)
  (trans (cong (_% d) (+-assoc x y z))
         (sym (pullʳ+ d x (y + z))))

add-comm′ : ∀ d x y .{{_ : NonZero d}} → (x + y) % d ≡ (y + x) % d
add-comm′ d x y = cong (_% d) (+-comm x y)

pullˡ* : ∀ d a z .{{_ : NonZero d}} → ((a % d) * z) % d ≡ (a * z) % d
pullˡ* d a z = trans (%-distribˡ-* (a % d) z d)
  (trans (cong (λ v → (v * (z % d)) % d) (m%n%n≡m%n a d))
         (sym (%-distribˡ-* a z d)))

pullʳ* : ∀ d x b .{{_ : NonZero d}} → (x * (b % d)) % d ≡ (x * b) % d
pullʳ* d x b =
  trans (cong (_% d) (*-comm x (b % d)))
  (trans (pullˡ* d b x)
         (cong (_% d) (*-comm b x)))

mul-assoc′ : ∀ d x y z .{{_ : NonZero d}} →
  (((x * y) % d) * z) % d ≡ (x * ((y * z) % d)) % d
mul-assoc′ d x y z =
  trans (pullˡ* d (x * y) z)
  (trans (cong (_% d) (*-assoc x y z))
         (sym (pullʳ* d x (y * z))))

mul-comm′ : ∀ d x y .{{_ : NonZero d}} → (x * y) % d ≡ (y * x) % d
mul-comm′ d x y = cong (_% d) (*-comm x y)

------------------------------------------------------------------------
-- addi and muli. Case on the kind so `%w` is a concrete modulus.
------------------------------------------------------------------------

addi-assoc : ∀ k x y z →
  wrapAddN k (wrapAddN k x y) z ≡ wrapAddN k x (wrapAddN k y z)
addi-assoc ku8  x y z = add-assoc′ 256 x y z
addi-assoc ku32 x y z = add-assoc′ 4294967296 x y z
addi-assoc ku64 x y z = add-assoc′ 18446744073709551616 x y z
addi-assoc ki64 x y z = add-assoc′ 18446744073709551616 x y z

addi-comm : ∀ k x y → wrapAddN k x y ≡ wrapAddN k y x
addi-comm ku8  x y = add-comm′ 256 x y
addi-comm ku32 x y = add-comm′ 4294967296 x y
addi-comm ku64 x y = add-comm′ 18446744073709551616 x y
addi-comm ki64 x y = add-comm′ 18446744073709551616 x y

addi-idˡ : ∀ k x → wrapAddN k 0 x ≡ x %w k
addi-idˡ ku8  _ = refl
addi-idˡ ku32 _ = refl
addi-idˡ ku64 _ = refl
addi-idˡ ki64 _ = refl

addi-idʳ : ∀ k x → wrapAddN k x 0 ≡ x %w k
addi-idʳ ku8  x = cong (_% 256) (+-identityʳ x)
addi-idʳ ku32 x = cong (_% 4294967296) (+-identityʳ x)
addi-idʳ ku64 x = cong (_% 18446744073709551616) (+-identityʳ x)
addi-idʳ ki64 x = cong (_% 18446744073709551616) (+-identityʳ x)

muli-assoc : ∀ k x y z →
  wrapMulN k (wrapMulN k x y) z ≡ wrapMulN k x (wrapMulN k y z)
muli-assoc ku8  x y z = mul-assoc′ 256 x y z
muli-assoc ku32 x y z = mul-assoc′ 4294967296 x y z
muli-assoc ku64 x y z = mul-assoc′ 18446744073709551616 x y z
muli-assoc ki64 x y z = mul-assoc′ 18446744073709551616 x y z

muli-comm : ∀ k x y → wrapMulN k x y ≡ wrapMulN k y x
muli-comm ku8  x y = mul-comm′ 256 x y
muli-comm ku32 x y = mul-comm′ 4294967296 x y
muli-comm ku64 x y = mul-comm′ 18446744073709551616 x y
muli-comm ki64 x y = mul-comm′ 18446744073709551616 x y

muli-idˡ : ∀ k x → wrapMulN k 1 x ≡ x %w k
muli-idˡ ku8  x = cong (_% 256) (*-identityˡ x)
muli-idˡ ku32 x = cong (_% 4294967296) (*-identityˡ x)
muli-idˡ ku64 x = cong (_% 18446744073709551616) (*-identityˡ x)
muli-idˡ ki64 x = cong (_% 18446744073709551616) (*-identityˡ x)

muli-idʳ : ∀ k x → wrapMulN k x 1 ≡ x %w k
muli-idʳ ku8  x = cong (_% 256) (*-identityʳ x)
muli-idʳ ku32 x = cong (_% 4294967296) (*-identityʳ x)
muli-idʳ ku64 x = cong (_% 18446744073709551616) (*-identityʳ x)
muli-idʳ ki64 x = cong (_% 18446744073709551616) (*-identityʳ x)

------------------------------------------------------------------------
-- Powers of two, as successors, so division by a power is total.
------------------------------------------------------------------------

suc*2 : ∀ n → suc n * 2 ≡ suc (suc (n * 2))
suc*2 n = refl

pow2-shape : ∀ w → Σ ℕ (λ n → pow2 w ≡ suc n)
pow2-shape zero = 0 , refl
pow2-shape (suc w) with pow2-shape w
... | n , eq = suc (n * 2) , trans (cong (_* 2) eq) (suc*2 n)

pow2≢0 : ∀ w → pow2 w ≢ 0
pow2≢0 w eq with pow2-shape w
... | n , eq2 = suc≢0 (trans (sym eq2) eq)
  where
  suc≢0 : ∀ {m} → suc m ≡ 0 → ⊥
  suc≢0 ()

instance
  pow2-nonzero : ∀ {w} → NonZero (pow2 w)
  pow2-nonzero {w} = ≢-nonZero (pow2≢0 w)

-- The instance on `_ % _` is irrelevant, but search still tries to see
-- `pow2 w` as a successor. Name the instance so that search does not run.
remP : ∀ w → ℕ → ℕ
remP w x = _%_ x (pow2 w) {{pow2-nonzero {w}}}

modulus≡pow2 : ∀ k → modulus k ≡ pow2 (bits k)
modulus≡pow2 ku8  = refl
modulus≡pow2 ku32 = refl
modulus≡pow2 ku64 = refl
modulus≡pow2 ki64 = refl

%w≡%pow : ∀ k n → n %w k ≡ _%_ n (pow2 (bits k)) {{pow2-nonzero {bits k}}}
%w≡%pow ku8  _ = refl
%w≡%pow ku32 _ = refl
%w≡%pow ku64 _ = refl
%w≡%pow ki64 _ = refl

------------------------------------------------------------------------
-- Low-bit decomposition. Amounts are concrete 2, so the instance is
-- the standard one.
------------------------------------------------------------------------

%2≤1 : ∀ n → n % 2 ≤ 1
%2≤1 n = ≤-pred (m%n<n n 2)

*≤1 : ∀ a b → a ≤ 1 → b ≤ 1 → a * b ≤ 1
*≤1 zero b _ _ = z≤n
*≤1 (suc zero) b _ b≤ = ≤-trans (≤-reflexive′ (*-identityˡ b)) b≤
  where
  ≤-reflexive′ : ∀ {m n} → m ≡ n → m ≤ n
  ≤-reflexive′ refl = n≤n
    where
    n≤n : ∀ {m} → m ≤ m
    n≤n {zero} = z≤n
    n≤n {suc m} = s≤s n≤n
*≤1 (suc (suc _)) _ (s≤s ()) _

bit≤1 : ∀ x y → (x % 2) * (y % 2) ≤ 1
bit≤1 x y = *≤1 (x % 2) (y % 2) (%2≤1 x) (%2≤1 y)

bit<2 : ∀ x y → (x % 2) * (y % 2) < 2
bit<2 x y = s≤s (bit≤1 x y)

1∸<2 : ∀ r → 1 ∸ r < 2
1∸<2 zero = s≤s (s≤s z≤n)
1∸<2 (suc n) = s≤s (subst (λ k → k ≤ 1) (sym (0∸n≡0 n)) z≤n)

two* : ∀ n → 2 * n ≡ n + n
two* n = cong (n +_) (+-identityʳ n)

+-2 : ∀ n → n + 2 ≡ suc (suc n)
+-2 n =
  trans (+-suc n 1)
  (trans (cong suc (+-suc n 0))
         (cong suc (cong suc (+-identityʳ n))))

*2-suc : ∀ n → 2 * suc n ≡ 2 * n + 2
*2-suc n =
  trans (two* (suc n))
  (trans (cong suc (+-suc n n))
  (trans (cong (λ z → suc (suc z)) (sym (two* n)))
         (sym (+-2 (2 * n)))))

+2%2 : ∀ n → (n + 2) % 2 ≡ n % 2
+2%2 n = begin
  (n + 2) % 2               ≡⟨ %-distribˡ-+ n 2 2 ⟩
  ((n % 2) + (2 % 2)) % 2   ≡⟨ cong (λ z → ((n % 2) + z) % 2) (n%n≡0 2) ⟩
  ((n % 2) + 0) % 2         ≡⟨ cong (_% 2) (+-identityʳ (n % 2)) ⟩
  (n % 2) % 2               ≡⟨ m%n%n≡m%n n 2 ⟩
  n % 2                     ∎
  where open ≡-Reasoning

+2/2 : ∀ n → (n + 2) / 2 ≡ suc (n / 2)
+2/2 n = begin
  (n + 2) / 2            ≡⟨ m/n≡1+[m∸n]/n (m≤n+m 2 n) ⟩
  1 + ((n + 2) ∸ 2) / 2  ≡⟨ cong (λ z → 1 + z / 2) (m+n∸n≡m n 2) ⟩
  1 + n / 2              ≡⟨⟩
  suc (n / 2)            ∎
  where open ≡-Reasoning

add-mod2 : ∀ bit rec → bit < 2 → (bit + 2 * rec) % 2 ≡ bit
add-mod2 bit zero lt =
  trans (cong (_% 2) (+-identityʳ bit)) (m<n⇒m%n≡m lt)
add-mod2 bit (suc rec) lt =
  trans (cong (_% 2) (cong (bit +_) (*2-suc rec)))
  (trans (cong (_% 2) (sym (+-assoc bit (2 * rec) 2)))
  (trans (+2%2 (bit + 2 * rec))
         (add-mod2 bit rec lt)))

add-div2 : ∀ bit rec → bit < 2 → (bit + 2 * rec) / 2 ≡ rec
add-div2 bit zero lt =
  trans (cong (_/ 2) (+-identityʳ bit)) (m<n⇒m/n≡0 lt)
add-div2 bit (suc rec) lt =
  trans (cong (_/ 2) (cong (bit +_) (*2-suc rec)))
  (trans (cong (_/ 2) (sym (+-assoc bit (2 * rec) 2)))
  (trans (+2/2 (bit + 2 * rec))
         (cong suc (add-div2 bit rec lt))))

------------------------------------------------------------------------
-- andB. The result stays inside the width. Associativity, commutativity,
-- the zero on the left, and the all-ones identity are by induction on
-- the width.
------------------------------------------------------------------------

m<n⇒m≤pred : ∀ {m n} → m < n → m ≤ n ∸ 1
m<n⇒m≤pred {n = zero} ()
m<n⇒m≤pred {n = suc n} (s≤s le) = le

≤pred⇒< : ∀ m n → 0 < n → m ≤ n ∸ 1 → m < n
≤pred⇒< _ (suc _) _ le = s≤s le

0<pow2 : ∀ w → 0 < pow2 w
0<pow2 w with pow2-shape w
... | _ , eq = subst (λ z → 0 < z) (sym eq) (s≤s z≤n)

1≤pow2 : ∀ w → 1 ≤ pow2 w
1≤pow2 w = 0<⇒1≤ (0<pow2 w)
  where
  0<⇒1≤ : ∀ {n} → 0 < n → 1 ≤ n
  0<⇒1≤ {suc _} (s≤s _) = s≤s z≤n

ones-split : ∀ p → 1 ≤ p → 1 + 2 * (p ∸ 1) ≡ 2 * p ∸ 1
ones-split (suc q) _ = begin
  1 + 2 * q               ≡⟨ cong (1 +_) (two* q) ⟩
  1 + (q + q)             ≡⟨⟩
  suc (q + q)             ≡⟨⟩
  suc (suc (q + q)) ∸ 1   ≡⟨ cong (_∸ 1) (sym (double-suc q)) ⟩
  2 * suc q ∸ 1           ∎
  where
  open ≡-Reasoning
  double-suc : ∀ q → 2 * suc q ≡ suc (suc (q + q))
  double-suc q =
    trans (*2-suc q)
    (trans (+-2 (2 * q))
           (cong (λ z → suc (suc z)) (two* q)))

stepEq : ∀ {a a′ b b′} → a ≡ a′ → b ≡ b′ → a + 2 * b ≡ a′ + 2 * b′
stepEq refl refl = refl

andB-bound : ∀ w x y → andB w x y < pow2 w
andB-bound zero _ _ = s≤s z≤n
andB-bound (suc w) x y =
  let p = pow2 w
      bit = (x % 2) * (y % 2)
      rec = andB w (x / 2) (y / 2)
      rec≤ = m<n⇒m≤pred (andB-bound w (x / 2) (y / 2))
      sum≤ = +-mono-≤ (bit≤1 x y) (*-monoʳ-≤ 2 rec≤)
      sum≤′ = subst (λ n → bit + 2 * rec ≤ n) (ones-split p (1≤pow2 w)) sum≤
      below = ≤pred⇒< (bit + 2 * rec) (2 * p) (0<2* p (0<pow2 w)) sum≤′
  in subst (λ n → bit + 2 * rec < n) (*-comm 2 p) below
  where
  0<2* : ∀ p → 0 < p → 0 < 2 * p
  0<2* (suc _) _ = s≤s z≤n

and-reˡ : ∀ {w} a b u q → a % 2 ≡ u → a / 2 ≡ q →
  andB (suc w) a b ≡ u * (b % 2) + 2 * andB w q (b / 2)
and-reˡ _ _ _ _ refl refl = refl

and-reʳ : ∀ {w} a b u q → b % 2 ≡ u → b / 2 ≡ q →
  andB (suc w) a b ≡ (a % 2) * u + 2 * andB w (a / 2) q
and-reʳ _ _ _ _ refl refl = refl

andB-mod2 : ∀ w x y → andB (suc w) x y % 2 ≡ (x % 2) * (y % 2)
andB-mod2 w x y = add-mod2 ((x % 2) * (y % 2)) (andB w (x / 2) (y / 2)) (bit<2 x y)

andB-div2 : ∀ w x y → andB (suc w) x y / 2 ≡ andB w (x / 2) (y / 2)
andB-div2 w x y = add-div2 ((x % 2) * (y % 2)) (andB w (x / 2) (y / 2)) (bit<2 x y)

andB-assoc : ∀ w x y z → andB w (andB w x y) z ≡ andB w x (andB w y z)
andB-assoc zero _ _ _ = refl
andB-assoc (suc w) x y z =
  trans (and-reˡ {w} (andB (suc w) x y) z _ _ (andB-mod2 w x y) (andB-div2 w x y))
  (trans (stepEq (*-assoc (x % 2) (y % 2) (z % 2))
                 (andB-assoc w (x / 2) (y / 2) (z / 2)))
         (sym (and-reʳ {w} x (andB (suc w) y z) _ _ (andB-mod2 w y z) (andB-div2 w y z))))

andB-comm : ∀ w x y → andB w x y ≡ andB w y x
andB-comm zero _ _ = refl
andB-comm (suc w) x y =
  stepEq (*-comm (x % 2) (y % 2)) (andB-comm w (x / 2) (y / 2))

andB-zeroˡ : ∀ w x → andB w 0 x ≡ 0
andB-zeroˡ zero _ = refl
andB-zeroˡ (suc w) x rewrite andB-zeroˡ w (x / 2) =
  trans (cong (_+ 0) (*-zeroˡ (x % 2))) refl

------------------------------------------------------------------------
-- x modulo 2p, for a successor modulus, then transported to 2^w.
------------------------------------------------------------------------

x%*2 : ∀ n x → x % (suc n * 2) ≡ (x % 2) + 2 * ((x / 2) % suc n)
x%*2 n x =
  let r = x % 2
      q = x / 2
      s = q % suc n
      t = q / suc n
      p = suc n
      repr = begin
        x                                         ≡⟨ m≡m%n+[m/n]*n x 2 ⟩
        r + q * 2                                 ≡⟨ cong (r +_) (cong (_* 2) (m≡m%n+[m/n]*n q p)) ⟩
        r + (s + t * p) * 2                       ≡⟨ cong (r +_) (*-distribʳ-+ 2 s (t * p)) ⟩
        r + (s * 2 + (t * p) * 2)                 ≡⟨ cong (r +_) (cong₂ _+_ (*-comm s 2) (*-assoc t p 2)) ⟩
        r + (2 * s + t * (p * 2))                 ≡⟨ sym (+-assoc r (2 * s) (t * (p * 2))) ⟩
        (r + 2 * s) + t * (p * 2)                 ∎
      reduced = [m+kn]%n≡m%n (r + 2 * s) t (p * 2)
      small = r2s< n x
  in trans (%-cong (p * 2) repr)
     (trans reduced (m<n⇒m%n≡m small))
  where
  open ≡-Reasoning
  %-cong : ∀ d {a b} .{{_ : NonZero d}} → a ≡ b → a % d ≡ b % d
  %-cong _ refl = refl
  r2s< : ∀ n x → (x % 2) + 2 * ((x / 2) % suc n) < suc n * 2
  r2s< n x =
    let r = x % 2
        s = (x / 2) % suc n
        p = suc n
        s≤ = m<n⇒m≤pred (m%n<n (x / 2) p)
        sum≤ = +-mono-≤ (%2≤1 x) (*-monoʳ-≤ 2 s≤)
        at = subst (λ z → r + 2 * s ≤ z) (ones-split p (s≤s z≤n)) sum≤
        under = ≤pred⇒< (r + 2 * s) (2 * p) (s≤s z≤n) at
    in subst (λ z → r + 2 * s < z) (*-comm 2 p) under

transport% : ∀ {p q} (eq : p ≡ q) (ip : NonZero (p * 2)) (iq : NonZero (q * 2)) →
  ∀ x → _%_ x (p * 2) {{ip}} ≡ _%_ x (q * 2) {{iq}}
transport% refl _ _ _ = refl

transport-rem : ∀ {p q} (ip : NonZero p) (iq : NonZero q) →
  p ≡ q → ∀ z → _%_ z p {{ip}} ≡ _%_ z q {{iq}}
transport-rem _ _ refl _ = refl

x%pow : ∀ w x → remP (suc w) x ≡ (x % 2) + 2 * remP w (x / 2)
x%pow w x = go (pow2-shape w)
  where
  -- A `with` on `pow2-shape` abstracts `pow2 w` out of a goal that only
  -- mentions it under `pow2 (suc w)`, which Agda cannot type. Match the
  -- shape in a helper instead.
  go : Σ ℕ (λ n → pow2 w ≡ suc n) →
       remP (suc w) x ≡ (x % 2) + 2 * remP w (x / 2)
  go (n , eq) =
    trans (transport% eq (pow2-nonzero {suc w}) (nonZero {suc (n * 2)}) x)
    (trans (x%*2 n x)
           (cong (λ s → (x % 2) + 2 * s)
                 (sym (transport-rem (pow2-nonzero {w}) nonZero eq (x / 2)))))

------------------------------------------------------------------------
-- All-ones is the and identity. notW is the width-bounded complement.
------------------------------------------------------------------------

ones-mod : ∀ w → (pow2 (suc w) ∸ 1) % 2 ≡ 1
ones-mod w =
  trans (cong (_% 2) (ones-eq w))
        (add-mod2 1 (pow2 w ∸ 1) (s≤s (s≤s z≤n)))
  where
  ones-eq : ∀ w → pow2 (suc w) ∸ 1 ≡ 1 + 2 * (pow2 w ∸ 1)
  ones-eq w =
    trans (cong (_∸ 1) (*-comm (pow2 w) 2))
          (sym (ones-split (pow2 w) (1≤pow2 w)))

ones-div : ∀ w → (pow2 (suc w) ∸ 1) / 2 ≡ pow2 w ∸ 1
ones-div w =
  trans (cong (_/ 2) (ones-eq w))
        (add-div2 1 (pow2 w ∸ 1) (s≤s (s≤s z≤n)))
  where
  ones-eq : ∀ w → pow2 (suc w) ∸ 1 ≡ 1 + 2 * (pow2 w ∸ 1)
  ones-eq w =
    trans (cong (_∸ 1) (*-comm (pow2 w) 2))
          (sym (ones-split (pow2 w) (1≤pow2 w)))

andB-ones : ∀ w x → andB w (pow2 w ∸ 1) x ≡ remP w x
andB-ones zero x = sym (n%1≡0 x)
andB-ones (suc w) x =
  trans (and-reˡ {w} (pow2 (suc w) ∸ 1) x _ _ (ones-mod w) (ones-div w))
  (trans (stepEq (*-identityˡ (x % 2)) (andB-ones w (x / 2)))
         (sym (x%pow w x)))

notW : ℕ → ℕ → ℕ
notW w x = (pow2 w ∸ 1) ∸ remP w x

notW-suc : ∀ w x → notW (suc w) x ≡ (1 ∸ (x % 2)) + 2 * notW w (x / 2)
notW-suc w x =
  let p = pow2 w
      r = x % 2
      s = remP w (x / 2)
      split = sub-split (p ∸ 1) r s (%2≤1 x)
                (m<n⇒m≤pred (m%n<n (x / 2) p {{pow2-nonzero {w}}}))
  in begin
    (pow2 (suc w) ∸ 1) ∸ remP (suc w) x
      ≡⟨ cong ((p * 2 ∸ 1) ∸_) (x%pow w x) ⟩
    (p * 2 ∸ 1) ∸ (r + 2 * s)
      ≡⟨ cong (λ m → (m ∸ 1) ∸ (r + 2 * s)) (*-comm p 2) ⟩
    (2 * p ∸ 1) ∸ (r + 2 * s)
      ≡⟨ cong (_∸ (r + 2 * s)) (sym (ones-split p (1≤pow2 w))) ⟩
    (1 + 2 * (p ∸ 1)) ∸ (r + 2 * s)
      ≡⟨ split ⟩
    (1 ∸ r) + 2 * ((p ∸ 1) ∸ s)
      ≡⟨⟩
    (1 ∸ r) + 2 * notW w (x / 2)
  ∎
  where
  open ≡-Reasoning
  sub-split : ∀ a r b → r ≤ 1 → b ≤ a →
    (1 + 2 * a) ∸ (r + 2 * b) ≡ (1 ∸ r) + 2 * (a ∸ b)
  sub-split a zero b _ b≤a =
    trans (cong ((1 + 2 * a) ∸_) (+-identityˡ (2 * b)))
    (trans (+-∸-assoc 1 (*-monoʳ-≤ 2 b≤a))
           (cong (1 +_) (sym (*-distribˡ-∸ 2 a b))))
  sub-split a (suc zero) b _ _ =
    trans ([m+n]∸[m+o]≡n∸o 1 (2 * a) (2 * b))
          (sym (*-distribˡ-∸ 2 a b))
  sub-split _ (suc (suc _)) _ (s≤s ()) _

notW-mod2 : ∀ w x → notW (suc w) x % 2 ≡ 1 ∸ (x % 2)
notW-mod2 w x =
  trans (cong (_% 2) (notW-suc w x))
        (add-mod2 (1 ∸ (x % 2)) (notW w (x / 2)) (1∸<2 (x % 2)))

notW-div2 : ∀ w x → notW (suc w) x / 2 ≡ notW w (x / 2)
notW-div2 w x =
  trans (cong (_/ 2) (notW-suc w x))
        (add-div2 (1 ∸ (x % 2)) (notW w (x / 2)) (1∸<2 (x % 2)))

------------------------------------------------------------------------
-- Lift andB and notW to a word kind. `%w` drops because the bitwise
-- result is already a residue.
------------------------------------------------------------------------

%w< : ∀ k n → n %w k < modulus k
%w< ku8  n = m%n<n n 256
%w< ku32 n = m%n<n n 4294967296
%w< ku64 n = m%n<n n 18446744073709551616
%w< ki64 n = m%n<n n 18446744073709551616

drop% : ∀ k n → n < modulus k → n %w k ≡ n
drop% ku8  n lt = m<n⇒m%n≡m lt
drop% ku32 n lt = m<n⇒m%n≡m lt
drop% ku64 n lt = m<n⇒m%n≡m lt
drop% ki64 n lt = m<n⇒m%n≡m lt

%w-idem : ∀ k n → (n %w k) %w k ≡ n %w k
%w-idem k n = drop% k (n %w k) (%w< k n)

0%w : ∀ k → 0 %w k ≡ 0
0%w ku8  = refl
0%w ku32 = refl
0%w ku64 = refl
0%w ki64 = refl

andB<mod : ∀ k a b → andB (bits k) a b < modulus k
andB<mod k a b =
  subst (λ n → andB (bits k) a b < n) (sym (modulus≡pow2 k))
        (andB-bound (bits k) a b)

andN≡ : ∀ k x y → andN k x y ≡ andB (bits k) (x %w k) (y %w k)
andN≡ k x y = drop% k (andB (bits k) (x %w k) (y %w k))
                     (andB<mod k (x %w k) (y %w k))

andN-res : ∀ k x y → andN k x y %w k ≡ andN k x y
andN-res k x y = drop% k (andN k x y) (%w< k (andB (bits k) (x %w k) (y %w k)))

andi-assoc : ∀ k x y z → andN k (andN k x y) z ≡ andN k x (andN k y z)
andi-assoc k x y z = begin
  andN k (andN k x y) z
    ≡⟨ andN≡ k (andN k x y) z ⟩
  andB (bits k) ((andN k x y) %w k) (z %w k)
    ≡⟨ cong₂ (andB (bits k)) (andN-res k x y) refl ⟩
  andB (bits k) (andN k x y) (z %w k)
    ≡⟨ cong (λ a → andB (bits k) a (z %w k)) (andN≡ k x y) ⟩
  andB (bits k) (andB (bits k) (x %w k) (y %w k)) (z %w k)
    ≡⟨ andB-assoc (bits k) (x %w k) (y %w k) (z %w k) ⟩
  andB (bits k) (x %w k) (andB (bits k) (y %w k) (z %w k))
    ≡⟨ cong (andB (bits k) (x %w k)) (sym (andN≡ k y z)) ⟩
  andB (bits k) (x %w k) (andN k y z)
    ≡⟨ cong (andB (bits k) (x %w k)) (sym (andN-res k y z)) ⟩
  andB (bits k) (x %w k) ((andN k y z) %w k)
    ≡⟨ sym (andN≡ k x (andN k y z)) ⟩
  andN k x (andN k y z)
  ∎
  where open ≡-Reasoning

andi-comm : ∀ k x y → andN k x y ≡ andN k y x
andi-comm k x y =
  trans (andN≡ k x y)
  (trans (andB-comm (bits k) (x %w k) (y %w k))
         (sym (andN≡ k y x)))

andi-zeroˡ : ∀ k y → andN k 0 y ≡ 0
andi-zeroˡ k y =
  trans (andN≡ k 0 y)
  (trans (cong (λ a → andB (bits k) a (y %w k)) (0%w k))
         (andB-zeroˡ (bits k) (y %w k)))

pred< : ∀ k → modulus k ∸ 1 < modulus k
pred< ku8  = n<1+n 255
pred< ku32 = n<1+n 4294967295
pred< ku64 = n<1+n 18446744073709551615
pred< ki64 = n<1+n 18446744073709551615

res≤pred : ∀ k x → x %w k ≤ modulus k ∸ 1
res≤pred k x = m<n⇒m≤pred (%w< k x)

notN< : ∀ k x → notN k x < modulus k
notN< k x = ≤-<-trans (m∸n≤m (modulus k ∸ 1) (x %w k)) (pred< k)
  where
  ≤-<-trans : ∀ {a b c} → a ≤ b → b < c → a < c
  ≤-<-trans z≤n       (s≤s _) = s≤s z≤n
  ≤-<-trans (s≤s a≤b) (s≤s b<c) = s≤s (≤-<-trans a≤b b<c)

notN-res : ∀ k x → notN k x %w k ≡ notN k x
notN-res k x = drop% k (notN k x) (notN< k x)

notN-notN : ∀ k x → notN k (notN k x) ≡ x %w k
notN-notN k x =
  trans (cong ((modulus k ∸ 1) ∸_) (notN-res k x))
        (m∸[m∸n]≡n (res≤pred k x))

notN-zero : ∀ k → notN k 0 ≡ modulus k ∸ 1
notN-zero k rewrite 0%w k = refl

notN≡notW : ∀ k x → notN k x ≡ notW (bits k) x
notN≡notW k x =
  trans (cong (λ m → (m ∸ 1) ∸ (x %w k)) (modulus≡pow2 k))
        (cong ((pow2 (bits k) ∸ 1) ∸_) (%w≡%pow k x))

andi-idˡ : ∀ k x → andN k (modulus k ∸ 1) x ≡ x %w k
andi-idˡ k x = begin
  andN k (modulus k ∸ 1) x
    ≡⟨ andN≡ k (modulus k ∸ 1) x ⟩
  andB (bits k) ((modulus k ∸ 1) %w k) (x %w k)
    ≡⟨ cong (λ a → andB (bits k) a (x %w k)) ones≡ ⟩
  andB (bits k) (pow2 (bits k) ∸ 1) (x %w k)
    ≡⟨ andB-ones (bits k) (x %w k) ⟩
  _%_ (x %w k) (pow2 (bits k)) {{pow2-nonzero {bits k}}}
    ≡⟨ sym (%w≡%pow k (x %w k)) ⟩
  (x %w k) %w k
    ≡⟨ %w-idem k x ⟩
  x %w k
  ∎
  where
  open ≡-Reasoning
  ones≡ : (modulus k ∸ 1) %w k ≡ pow2 (bits k) ∸ 1
  ones≡ =
    trans (drop% k (modulus k ∸ 1) (pred< k))
          (cong (_∸ 1) (modulus≡pow2 k))

andi-idʳ : ∀ k x → andN k x (modulus k ∸ 1) ≡ x %w k
andi-idʳ k x = trans (andi-comm k x (modulus k ∸ 1)) (andi-idˡ k x)

------------------------------------------------------------------------
-- ori is the De Morgan dual of andi. Associativity uses andi-assoc
-- and double complement. The identity is 0.
------------------------------------------------------------------------

ori-comm : ∀ k x y → orN k x y ≡ orN k y x
ori-comm k x y = cong (notN k) (andi-comm k (notN k x) (notN k y))

ori-assoc : ∀ k x y z → orN k (orN k x y) z ≡ orN k x (orN k y z)
ori-assoc k x y z =
  let nx = notN k x
      ny = notN k y
      nz = notN k z
      a  = andN k nx ny
      step = trans (notN-notN k a) (andN-res k nx ny)
      inner = sym (trans (notN-notN k (andN k ny nz)) (andN-res k ny nz))
  in trans (cong (λ t → notN k (andN k t nz)) step)
     (trans (cong (notN k) (andi-assoc k nx ny nz))
            (cong (λ t → notN k (andN k nx t)) inner))

ori-idˡ : ∀ k y → orN k 0 y ≡ y %w k
ori-idˡ k y =
  trans (cong (λ t → notN k (andN k t (notN k y))) (notN-zero k))
  (trans (cong (notN k) (andi-idˡ k (notN k y)))
  (trans (cong (notN k) (notN-res k y))
         (notN-notN k y)))

ori-idʳ : ∀ k x → orN k x 0 ≡ x %w k
ori-idʳ k x = trans (ori-comm k x 0) (ori-idˡ k x)

------------------------------------------------------------------------
-- xori. The bit schedule is the one the GPU lowering uses for a
-- non-commutative check elsewhere; here it is only the proof that the
-- Word.agda definition associates. Commutativity and the zero identity
-- are the De Morgan form, so they do not need the schedule.
------------------------------------------------------------------------

bor : ℕ → ℕ → ℕ
bor u v = 1 ∸ ((1 ∸ u) * (1 ∸ v))

bxor : ℕ → ℕ → ℕ
bxor u v = u * (1 ∸ v) + (1 ∸ u) * v

data Bit : ℕ → Set where
  b0 : Bit zero
  b1 : Bit (suc zero)

bitView : ∀ n → n ≤ 1 → Bit n
bitView zero _ = b0
bitView (suc zero) _ = b1
bitView (suc (suc _)) (s≤s ())

bor-bxor : ∀ u v → u ≤ 1 → v ≤ 1 →
  bor (u * (1 ∸ v)) ((1 ∸ u) * v) ≡ bxor u v
bor-bxor u v pu pv with bitView u pu | bitView v pv
... | b0 | b0 = refl
... | b0 | b1 = refl
... | b1 | b0 = refl
... | b1 | b1 = refl

bxor-assoc : ∀ u v w → u ≤ 1 → v ≤ 1 → w ≤ 1 →
  bxor (bxor u v) w ≡ bxor u (bxor v w)
bxor-assoc u v w pu pv pw with bitView u pu | bitView v pv | bitView w pw
... | b0 | b0 | b0 = refl
... | b0 | b0 | b1 = refl
... | b0 | b1 | b0 = refl
... | b0 | b1 | b1 = refl
... | b1 | b0 | b0 = refl
... | b1 | b0 | b1 = refl
... | b1 | b1 | b0 = refl
... | b1 | b1 | b1 = refl

bxor<2 : ∀ u v → u ≤ 1 → v ≤ 1 → bxor u v < 2
bxor<2 u v pu pv with bitView u pu | bitView v pv
... | b0 | b0 = s≤s z≤n
... | b0 | b1 = s≤s (s≤s z≤n)
... | b1 | b0 = s≤s (s≤s z≤n)
... | b1 | b1 = s≤s z≤n

xorB : ℕ → ℕ → ℕ → ℕ
xorB zero    _ _ = 0
xorB (suc w) x y = bxor (x % 2) (y % 2) + 2 * xorB w (x / 2) (y / 2)

xorB-assoc : ∀ w x y z → xorB w (xorB w x y) z ≡ xorB w x (xorB w y z)
xorB-assoc zero _ _ _ = refl
xorB-assoc (suc w) x y z =
  trans (xor-reˡ {w} (xorB (suc w) x y) z _ _ (xorB-mod w x y) (xorB-div w x y))
  (trans (stepEq (bxor-assoc (x % 2) (y % 2) (z % 2) (%2≤1 x) (%2≤1 y) (%2≤1 z))
                 (xorB-assoc w (x / 2) (y / 2) (z / 2)))
         (sym (xor-reʳ {w} x (xorB (suc w) y z) _ _ (xorB-mod w y z) (xorB-div w y z))))
  where
  xor-reˡ : ∀ {w} a b u q → a % 2 ≡ u → a / 2 ≡ q →
    xorB (suc w) a b ≡ bxor u (b % 2) + 2 * xorB w q (b / 2)
  xor-reˡ _ _ _ _ refl refl = refl
  xor-reʳ : ∀ {w} a b u q → b % 2 ≡ u → b / 2 ≡ q →
    xorB (suc w) a b ≡ bxor (a % 2) u + 2 * xorB w (a / 2) q
  xor-reʳ _ _ _ _ refl refl = refl
  xorB-mod : ∀ w x y → xorB (suc w) x y % 2 ≡ bxor (x % 2) (y % 2)
  xorB-mod w x y = add-mod2 (bxor (x % 2) (y % 2)) (xorB w (x / 2) (y / 2)) (bxor<2 (x % 2) (y % 2) (%2≤1 x) (%2≤1 y))
  xorB-div : ∀ w x y → xorB (suc w) x y / 2 ≡ xorB w (x / 2) (y / 2)
  xorB-div w x y = add-div2 (bxor (x % 2) (y % 2)) (xorB w (x / 2) (y / 2)) (bxor<2 (x % 2) (y % 2) (%2≤1 x) (%2≤1 y))

orW : ℕ → ℕ → ℕ → ℕ
orW w x y = notW w (andB w (notW w x) (notW w y))

xorW : ℕ → ℕ → ℕ → ℕ
xorW w x y = orW w (andB w x (notW w y)) (andB w (notW w x) y)

orW-suc : ∀ w x y →
  orW (suc w) x y ≡ bor (x % 2) (y % 2) + 2 * orW w (x / 2) (y / 2)
orW-suc w x y =
  let a = notW (suc w) x
      b = notW (suc w) y
      c = andB (suc w) a b
      bit = cong (1 ∸_) (andB-mod2 w a b)
      high = cong (notW w) (andB-div2 w a b)
      bits = cong₂ (λ p q → 1 ∸ (p * q)) (notW-mod2 w x) (notW-mod2 w y)
      highs =
        cong₂ (λ p q → notW w (andB w p q)) (notW-div2 w x) (notW-div2 w y)
  in trans (notW-suc w c)
     (trans (stepEq bit high)
            (stepEq bits highs))

xorW-suc : ∀ w x y →
  xorW (suc w) x y ≡ bxor (x % 2) (y % 2) + 2 * xorW w (x / 2) (y / 2)
xorW-suc w x y =
  let u = andB (suc w) x (notW (suc w) y)
      v = andB (suc w) (notW (suc w) x) y
      u% = trans (andB-mod2 w x (notW (suc w) y))
                 (cong ((x % 2) *_) (notW-mod2 w y))
      v% = trans (andB-mod2 w (notW (suc w) x) y)
                 (cong (_* (y % 2)) (notW-mod2 w x))
      u/ = trans (andB-div2 w x (notW (suc w) y))
                 (cong (andB w (x / 2)) (notW-div2 w y))
      v/ = trans (andB-div2 w (notW (suc w) x) y)
                 (cong (λ p → andB w p (y / 2)) (notW-div2 w x))
      low = trans (cong₂ bor u% v%)
                  (bor-bxor (x % 2) (y % 2) (%2≤1 x) (%2≤1 y))
  in trans (orW-suc w u v)
     (trans (stepEq low (cong₂ (orW w) u/ v/))
            refl)

xorW≡xorB : ∀ w x y → xorW w x y ≡ xorB w x y
xorW≡xorB zero _ _ = refl
xorW≡xorB (suc w) x y =
  trans (xorW-suc w x y)
        (cong (λ r → bxor (x % 2) (y % 2) + 2 * r)
              (xorW≡xorB w (x / 2) (y / 2)))

orN≡orW : ∀ k x y → orN k x y ≡ orW (bits k) x y
orN≡orW k x y =
  let w = bits k
      a = notN k x
      b = notN k y
      inner =
        trans (andN≡ k a b)
        (trans (cong₂ (andB w) (notN-res k x) (notN-res k y))
               (cong₂ (andB w) (notN≡notW k x) (notN≡notW k y)))
  in trans (cong (notN k) inner)
           (notN≡notW k (andB w (notW w x) (notW w y)))

notW-idem : ∀ k n → notW (bits k) n ≡ notW (bits k) (n %w k)
notW-idem k n =
  cong ((pow2 (bits k) ∸ 1) ∸_)
       (trans (sym (%w≡%pow k n)) (sym (res%pow k n)))
  where
  res%pow : ∀ k′ n′ → remP (bits k′) (n′ %w k′) ≡ n′ %w k′
  res%pow ku8  n′ = %w-idem ku8 n′
  res%pow ku32 n′ = %w-idem ku32 n′
  res%pow ku64 n′ = %w-idem ku64 n′
  res%pow ki64 n′ = %w-idem ki64 n′

and-notʳ : ∀ k x y →
  andN k x (notN k y) ≡ andB (bits k) (x %w k) (notW (bits k) (y %w k))
and-notʳ k x y =
  trans (andN≡ k x (notN k y))
  (trans (cong (andB (bits k) (x %w k)) (notN-res k y))
  (trans (cong (andB (bits k) (x %w k)) (notN≡notW k y))
         (cong (andB (bits k) (x %w k)) (notW-idem k y))))

and-notˡ : ∀ k x y →
  andN k (notN k x) y ≡ andB (bits k) (notW (bits k) (x %w k)) (y %w k)
and-notˡ k x y =
  trans (andN≡ k (notN k x) y)
  (trans (cong₂ (andB (bits k)) (notN-res k x) refl)
  (trans (cong₂ (andB (bits k)) (notN≡notW k x) refl)
         (cong₂ (andB (bits k)) (notW-idem k x) refl)))

xorN≡xorW : ∀ k x y → xorN k x y ≡ xorW (bits k) (x %w k) (y %w k)
xorN≡xorW k x y =
  trans (cong₂ (orN k) (and-notʳ k x y) (and-notˡ k x y))
        (orN≡orW k (andB (bits k) (x %w k) (notW (bits k) (y %w k)))
                   (andB (bits k) (notW (bits k) (x %w k)) (y %w k)))

xorN≡xorB : ∀ k x y → xorN k x y ≡ xorB (bits k) (x %w k) (y %w k)
xorN≡xorB k x y = trans (xorN≡xorW k x y) (xorW≡xorB (bits k) (x %w k) (y %w k))

xorN< : ∀ k x y → xorN k x y < modulus k
xorN< k x y = notN< k (andN k (notN k (andN k x (notN k y))) (notN k (andN k (notN k x) y)))

xorN-res : ∀ k x y → xorN k x y %w k ≡ xorN k x y
xorN-res k x y = drop% k (xorN k x y) (xorN< k x y)

xori-assoc : ∀ k x y z → xorN k (xorN k x y) z ≡ xorN k x (xorN k y z)
xori-assoc k x y z =
  let w = bits k
      xy = xorN k x y
      yz = xorN k y z
  in trans (xorN≡xorB k xy z)
     (trans (cong₂ (xorB w) (trans (xorN-res k x y) (xorN≡xorB k x y)) refl)
     (trans (xorB-assoc w (x %w k) (y %w k) (z %w k))
     (trans (sym (cong₂ (xorB w) refl (trans (xorN-res k y z) (xorN≡xorB k y z))))
            (sym (xorN≡xorB k x yz)))))

xori-comm : ∀ k x y → xorN k x y ≡ xorN k y x
xori-comm k x y =
  trans (cong₂ (orN k) (andi-comm k x (notN k y)) (andi-comm k (notN k x) y))
        (ori-comm k (andN k (notN k y) x) (andN k y (notN k x)))

xori-idˡ : ∀ k y → xorN k 0 y ≡ y %w k
xori-idˡ k y =
  trans (cong₂ (orN k)
               (andi-zeroˡ k (notN k y))
               (trans (cong (λ c → andN k c y) (notN-zero k)) (andi-idˡ k y)))
        (trans (ori-idˡ k (y %w k)) (%w-idem k y))

xori-idʳ : ∀ k x → xorN k x 0 ≡ x %w k
xori-idʳ k x = trans (xori-comm k x 0) (xori-idˡ k x)

------------------------------------------------------------------------
-- Below the modulus the identity laws are judgemental equalities with x.
------------------------------------------------------------------------

addi-idˡ-< : ∀ k x → x < modulus k → wrapAddN k 0 x ≡ x
addi-idˡ-< k x lt = trans (addi-idˡ k x) (drop% k x lt)

addi-idʳ-< : ∀ k x → x < modulus k → wrapAddN k x 0 ≡ x
addi-idʳ-< k x lt = trans (addi-idʳ k x) (drop% k x lt)

muli-idˡ-< : ∀ k x → x < modulus k → wrapMulN k 1 x ≡ x
muli-idˡ-< k x lt = trans (muli-idˡ k x) (drop% k x lt)

muli-idʳ-< : ∀ k x → x < modulus k → wrapMulN k x 1 ≡ x
muli-idʳ-< k x lt = trans (muli-idʳ k x) (drop% k x lt)

andi-idˡ-< : ∀ k x → x < modulus k → andN k (modulus k ∸ 1) x ≡ x
andi-idˡ-< k x lt = trans (andi-idˡ k x) (drop% k x lt)

andi-idʳ-< : ∀ k x → x < modulus k → andN k x (modulus k ∸ 1) ≡ x
andi-idʳ-< k x lt = trans (andi-idʳ k x) (drop% k x lt)

ori-idˡ-< : ∀ k y → y < modulus k → orN k 0 y ≡ y
ori-idˡ-< k y lt = trans (ori-idˡ k y) (drop% k y lt)

ori-idʳ-< : ∀ k x → x < modulus k → orN k x 0 ≡ x
ori-idʳ-< k x lt = trans (ori-idʳ k x) (drop% k x lt)

xori-idˡ-< : ∀ k y → y < modulus k → xorN k 0 y ≡ y
xori-idˡ-< k y lt = trans (xori-idˡ k y) (drop% k y lt)

xori-idʳ-< : ∀ k x → x < modulus k → xorN k x 0 ≡ x
xori-idʳ-< k x lt = trans (xori-idʳ k x) (drop% k x lt)

------------------------------------------------------------------------
-- The decision procedure. One refusal for every other goal. A constant
-- is a word literal or ofNat of a closed numeral (ze / suc) whose
-- residue is 0, 1, or the all-ones pattern of that kind.
------------------------------------------------------------------------

shapeMsg : String
shapeMsg = "wlaw accepts associativity, commutativity, and left and right identity of addi, muli, andi, ori, and xori at U8, U32, U64, and I64"

tm≡ᵇ : ∀ {n} → Tm n → Tm n → Bool
tm≡ᵇ u v = is-just (same u v)

goalKind : ∀ {n} → Tm n → Maybe WKind
goalKind i64                       = just ki64
goalKind (word (wty ku8) [])       = just ku8
goalKind (word (wty ku32) [])      = just ku32
goalKind (word (wty ku64) [])      = just ku64
goalKind _                         = nothing

closedℕ : ∀ {n} → Tm n → Maybe ℕ
closedℕ t with ℕ← t
... | just (m , _) = just m
... | nothing      = nothing

constOf : ∀ {n} → WKind → ℕ → WKind → Tm n → Bool
constOf k c k′ t with closedℕ t
... | just m  = wk≡ᵇ k k′ ∧ ((m %w k) ≡ᵇ c)
... | nothing = false

isConst : ∀ {n} → WKind → ℕ → Tm n → Bool
isConst k c (word (wlit k2 n) [])    = wk≡ᵇ k k2 ∧ ((n %w k) ≡ᵇ c)
isConst k c (word (wof k2) (t ∷ [])) = constOf k c k2 t
isConst _ _ _                        = false

law? : WOp → Bool
law? wadd = true
law? wmul = true
law? wand = true
law? wor  = true
law? wxor = true
law? _    = false

idConst : WOp → WKind → Maybe ℕ
idConst wadd _ = just 0
idConst wmul _ = just 1
idConst wand k = just (modulus k ∸ 1)
idConst wor  _ = just 0
idConst wxor _ = just 0
idConst _    _ = nothing

assoc? : ∀ {n} → Tm n → Tm n → Bool
assoc? (word op (word op1 (x ∷ y ∷ []) ∷ z ∷ []))
       (word op2 (x2 ∷ word op3 (y2 ∷ z2 ∷ []) ∷ [])) =
  law? op ∧ wop≡ᵇ op op1 ∧ wop≡ᵇ op op2 ∧ wop≡ᵇ op op3
  ∧ tm≡ᵇ x x2 ∧ tm≡ᵇ y y2 ∧ tm≡ᵇ z z2
assoc? _ _ = false

comm? : ∀ {n} → Tm n → Tm n → Bool
comm? (word op (x ∷ y ∷ [])) (word op2 (y2 ∷ x2 ∷ [])) =
  law? op ∧ wop≡ᵇ op op2 ∧ tm≡ᵇ x x2 ∧ tm≡ᵇ y y2
comm? _ _ = false

idCheck : ∀ {n} → WKind → WOp → Tm n → Tm n → Tm n → Bool
idCheck k op c x rhs with idConst op k
... | just v  = isConst k v c ∧ tm≡ᵇ x rhs
... | nothing = false

idL? : ∀ {n} → WKind → Tm n → Tm n → Bool
idL? k (word op (c ∷ x ∷ [])) rhs = idCheck k op c x rhs
idL? _ _ _ = false

idR? : ∀ {n} → WKind → Tm n → Tm n → Bool
idR? k (word op (x ∷ c ∷ [])) rhs = idCheck k op c x rhs
idR? _ _ _ = false

lawAt : ∀ {n} → WKind → Tm n → Tm n → Bool
lawAt k lhs rhs = assoc? lhs rhs ∨ comm? lhs rhs ∨ idL? k lhs rhs ∨ idR? k lhs rhs

decide : ∀ {n} → Tm n → Result ⊤
decide (idt A lhs rhs) with goalKind A
... | just k  = fromBool shapeMsg (lawAt k lhs rhs)
... | nothing = fail shapeMsg
decide _ = fail shapeMsg
