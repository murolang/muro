------------------------------------------------------------------------
-- Flat indexed buffers of fixed-width words (U8, U32, U64, I64).
--
-- This module specifies the pure functional reference semantics of a
-- fixed-length word buffer outside Tm (matching Muro.Bytes and
-- Muro.String). The Elixir kernel spells the type {:bufty, e}, scoped
-- allocation {:withbuf, e, n, init, r, f}, and total U64-indexed
-- operations {:buflen, b}, {:bufget, b, i}, {:bufset, b, i, v}, and
-- {:bufswap, b, i, v}. Native backends lower writes in place using the
-- affine single-use invariant enforced by Muro.Check and Muro.IR.Check.
-- That lowering is tested against this reference semantics, not proved
-- here.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.Buf where

open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; _%_; z≤n; s≤s)
open import Data.Nat.DivMod using (m%n<n)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; cong)

data Elem : Set where
  u8  : Elem
  u32 : Elem
  u64 : Elem
  i64 : Elem

mod64 : ℕ
mod64 = 18446744073709551616

modulus : Elem → ℕ
modulus u8  = 256
modulus u32 = 4294967296
modulus u64 = mod64
modulus i64 = mod64

mask : Elem → ℕ → ℕ
mask u8  v = v % 256
mask u32 v = v % 4294967296
mask u64 v = v % mod64
mask i64 v = v % mod64

Buf : Set
Buf = List ℕ

data Opt (A : Set) : Set where
  none : Opt A
  some : A → Opt A

mkBuf : Elem → ℕ → ℕ → Buf
mkBuf _ zero    _ = []
mkBuf w (suc n) v = mask w v ∷ mkBuf w n v

withBuf : ∀ {R : Set} → Elem → ℕ → ℕ → (Buf → R) → R
withBuf w n v f = f (mkBuf w n v)

len : Buf → ℕ
len = length

bufLen : Buf → ℕ × Buf
bufLen b = (len b , b)

get : Buf → ℕ → Opt ℕ
get []       _       = none
get (x ∷ _)  zero    = some x
get (_ ∷ xs) (suc i) = get xs i

bufGet : Buf → ℕ → Opt ℕ × Buf
bufGet b i = (get b i , b)

set : Elem → Buf → ℕ → ℕ → Buf
set _ []       _       _ = []
set w (_ ∷ xs) zero    v = mask w v ∷ xs
set w (x ∷ xs) (suc i) v = x ∷ set w xs i v

swap : Elem → Buf → ℕ → ℕ → Opt ℕ × Buf
swap w b i v = (get b i , set w b i v)

------------------------------------------------------------------------
-- Range invariant.
------------------------------------------------------------------------

mask<modulus : ∀ w v → mask w v < modulus w
mask<modulus u8  v = m%n<n v 256
mask<modulus u32 v = m%n<n v 4294967296
mask<modulus u64 v = m%n<n v mod64
mask<modulus i64 v = m%n<n v mod64

data InRange (w : Elem) : Buf → Set where
  ir-[] : InRange w []
  ir-∷  : ∀ {x xs} → x < modulus w → InRange w xs → InRange w (x ∷ xs)

mkBuf-inRange : ∀ w n v → InRange w (mkBuf w n v)
mkBuf-inRange _ zero    _ = ir-[]
mkBuf-inRange w (suc n) v = ir-∷ (mask<modulus w v) (mkBuf-inRange w n v)

set-inRange : ∀ w {b} → InRange w b → ∀ i v → InRange w (set w b i v)
set-inRange _ ir-[]       _       _ = ir-[]
set-inRange w (ir-∷ _  r) zero    v = ir-∷ (mask<modulus w v) r
set-inRange w (ir-∷ x< r) (suc i) v = ir-∷ x< (set-inRange w r i v)

------------------------------------------------------------------------
-- Algebraic laws.
------------------------------------------------------------------------

len-mkBuf : ∀ w n v → len (mkBuf w n v) ≡ n
len-mkBuf _ zero    _ = refl
len-mkBuf w (suc n) v = cong suc (len-mkBuf w n v)

len-set : ∀ w b i v → len (set w b i v) ≡ len b
len-set _ []       _       _ = refl
len-set _ (_ ∷ _)  zero    _ = refl
len-set w (_ ∷ xs) (suc i) v = cong suc (len-set w xs i v)

get-mkBuf : ∀ w n v i → i < n → get (mkBuf w n v) i ≡ some (mask w v)
get-mkBuf _ (suc _) _ zero    (s≤s _) = refl
get-mkBuf w (suc n) v (suc i) (s≤s p) = get-mkBuf w n v i p

get-set-same : ∀ w b i v → i < len b → get (set w b i v) i ≡ some (mask w v)
get-set-same _ (_ ∷ _)  zero    _ (s≤s _) = refl
get-set-same w (_ ∷ xs) (suc i) v (s≤s p) = get-set-same w xs i v p

get-set-other : ∀ w b i j v → i ≢ j → get (set w b i v) j ≡ get b j
get-set-other _ []       _       _       _ _  = refl
get-set-other _ (_ ∷ _)  zero    zero    _ ne = ⊥-elim (ne refl)
get-set-other _ (_ ∷ _)  zero    (suc _) _ _  = refl
get-set-other _ (_ ∷ _)  (suc _) zero    _ _  = refl
get-set-other w (_ ∷ xs) (suc i) (suc j) v ne =
  get-set-other w xs i j v (λ eq → ne (cong suc eq))

get-oob : ∀ b i → len b ≤ i → get b i ≡ none
get-oob []       _       _       = refl
get-oob (_ ∷ xs) (suc i) (s≤s p) = get-oob xs i p

set-oob : ∀ w b i v → len b ≤ i → set w b i v ≡ b
set-oob _ []       _       _ _       = refl
set-oob w (x ∷ xs) (suc i) v (s≤s p) = cong (x ∷_) (set-oob w xs i v p)

swap-fst : ∀ w b i v → proj₁ (swap w b i v) ≡ get b i
swap-fst _ _ _ _ = refl

swap-snd : ∀ w b i v → proj₂ (swap w b i v) ≡ set w b i v
swap-snd _ _ _ _ = refl

bufLen-pair : ∀ b → bufLen b ≡ (proj₁ (bufLen b) , b)
bufLen-pair _ = refl

bufGet-pair : ∀ b i → bufGet b i ≡ (proj₁ (bufGet b i) , b)
bufGet-pair _ _ = refl

bufSwap-eq : ∀ w b i v → swap w b i v ≡ (proj₁ (bufGet b i) , set w b i v)
bufSwap-eq _ _ _ _ = refl

get-idx-cong : ∀ b {i j} → i ≡ j → get b i ≡ get b j
get-idx-cong b = cong (get b)

withBuf-elim :
  ∀ {R : Set} (P : R → Set) w n v (f : Buf → R) →
  (∀ b → len b ≡ n → (∀ i → i < n → get b i ≡ some (mask w v)) → P (f b)) →
  P (withBuf w n v f)
withBuf-elim P w n v f k = k (mkBuf w n v) (len-mkBuf w n v) (get-mkBuf w n v)

------------------------------------------------------------------------
-- Concrete checks.
------------------------------------------------------------------------

ex-mk : mkBuf u32 3 7 ≡ (7 ∷ 7 ∷ 7 ∷ [])
ex-mk = refl

ex-mask-u8 : mkBuf u8 2 257 ≡ (1 ∷ 1 ∷ [])
ex-mask-u8 = refl

ex-set-get : get (set u32 (mkBuf u32 3 0) 1 42) 1 ≡ some 42
ex-set-get = refl

ex-get-oob : get (mkBuf u32 3 0) 3 ≡ none
ex-get-oob = refl

ex-set-oob : set u32 (mkBuf u32 2 5) 2 99 ≡ (5 ∷ 5 ∷ [])
ex-set-oob = refl

ex-swap : swap u32 (10 ∷ 20 ∷ []) 1 99 ≡ (some 20 , (10 ∷ 99 ∷ []))
ex-swap = refl

ex-with : withBuf u32 3 1 (λ b → proj₁ (bufGet (set u32 b 2 9) 2)) ≡ some 9
ex-with = refl
