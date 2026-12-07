------------------------------------------------------------------------
-- Fractional buffer shares. One closed algebra, separate from grades.
--
-- A share of a buffer whose whole is `w` is a natural number `k`.
-- `k ≡ 0` is the unit (no permission). `k ≡ w`, when `0 < w`, is the
-- full permission and the only share that may write or free. A proper
-- reader is `0 < k` and `k < w`. The fraction is `k/w`: the denominator
-- is the parameter `w`, not a canonical rational and not a user-defined
-- PCM. Composition is addition, and it is defined exactly when the sum
-- is at most `w`. Equality of shares is equality of naturals.
--
-- `Muro.Grade` and `Muro.Base.Qty` are not imported. A grade counts
-- uses of a binder. A share says who may read or write one buffer.
-- Nothing here turns a grade into a share, or a share into a grade.
--
-- Drop is the relation `Drop1`, not a consequence of composition.
-- `keep` is the only reflexive case. `·-no-discard` says composition
-- never shrinks a share, and `drop-strict-not-comp` says a drop that
-- loses shares is not composition with anything.
--
-- Lifetimes and borrowing are not in this file. Neither is a heap.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.Own.Share where

open import Data.Bool.Base using (Bool; true; false; T; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; _≤ᵇ_; z≤n; s≤s)
open import Data.Nat.Properties using
  ( +-comm; +-assoc; +-identityʳ; +-cancelˡ-≤
  ; ≤-refl; ≤-trans; ≤ᵇ⇒≤; ≤⇒≤ᵇ
  ; m≤m+n; <-irrefl; <-≤-trans; ≤-<-trans; <⇒≤
  ; n≤0⇒n≡0; n>0⇒n≢0; n≮n
  )
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

------------------------------------------------------------------------
-- Composition. `k ·[ w ] m` is `just (k + m)` when `k + m ≤ w`,
-- and `nothing` otherwise.
------------------------------------------------------------------------

_·[_]_ : ℕ → ℕ → ℕ → Maybe ℕ
k ·[ w ] m = if (k + m) ≤ᵇ w then just (k + m) else nothing

bind : ∀ {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
bind (just x) f = f x
bind nothing  _ = nothing

just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
just-inj refl = refl

nothing≢just : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
nothing≢just ()

T→≡ : ∀ {b} → T b → b ≡ true
T→≡ {true}  _  = refl
T→≡ {false} ()

≡→T : ∀ {b} → b ≡ true → T b
≡→T refl = tt

true≢false : true ≡ false → ⊥
true≢false ()

------------------------------------------------------------------------
-- The sum is exactly the composite, and it stays under the whole.
-- Case on the boolean directly so the lemma is not a `with` function:
-- a `with` here does not reduce when a later proof instantiates it.
------------------------------------------------------------------------

-- Abstract so a caller with a symbolic `(k + m) ≤ᵇ w` does not make
-- Agda invert that test. Outside this block the lemmas are used only
-- through their types.
abstract
  if-just : ∀ {A : Set} (b : Bool) (x r : A) →
    (if b then just x else nothing) ≡ just r → (b ≡ true) × (x ≡ r)
  if-just true  x r eq = refl , just-inj eq
  if-just false _ _ eq = ⊥-elim (nothing≢just eq)

  ·-exact : ∀ {w k m r} → k ·[ w ] m ≡ just r → r ≡ k + m
  ·-exact {w = w} {k = k} {m = m} {r = r} eq =
    sym (proj₂ (if-just ((k + m) ≤ᵇ w) (k + m) r eq))

  ·-bound : ∀ {w k m r} → k ·[ w ] m ≡ just r → r ≤ w
  ·-bound {w = w} {k = k} {m = m} {r = r} eq =
    subst (λ z → z ≤ w) (proj₂ (if-just ((k + m) ≤ᵇ w) (k + m) r eq))
          (≤ᵇ⇒≤ (k + m) w (≡→T (proj₁ (if-just ((k + m) ≤ᵇ w) (k + m) r eq))))

·-no-discard : ∀ {w k m r} → k ·[ w ] m ≡ just r → k ≤ r
·-no-discard {w = w} {k = k} {m = m} {r = r} eq =
  subst (λ z → k ≤ z) (sym (·-exact {w = w} {k = k} {m = m} {r = r} eq)) (m≤m+n k m)

------------------------------------------------------------------------
-- Definedness is decidable. The witness is the sum.
------------------------------------------------------------------------

Defined : ℕ → ℕ → ℕ → Set
Defined w k m = Σ ℕ (λ r → k ·[ w ] m ≡ just r)

defined? : ∀ w k m → Dec (Defined w k m)
defined? w k m = go ((k + m) ≤ᵇ w)
  where
  go : (b : Bool) → Dec (Σ ℕ (λ r → (if b then just (k + m) else nothing) ≡ just r))
  go true  = yes ((k + m) , refl)
  go false = no (λ { (_ , eq) → nothing≢just eq })

------------------------------------------------------------------------
-- Commutative, associative, unital when the share is valid (`k ≤ w`).
--
-- Both associations of a partial sum are defined exactly when the
-- total is at most `w`. A partial sum of a total that fits also fits,
-- so the intermediate test does not cut a defined triple.
------------------------------------------------------------------------

·-comm : ∀ w k m → k ·[ w ] m ≡ m ·[ w ] k
·-comm w k m rewrite +-comm k m = refl

sum-≤ᵇ : ∀ a n w → T ((a + n) ≤ᵇ w) → T (a ≤ᵇ w)
sum-≤ᵇ a n w p = ≤⇒≤ᵇ (≤-trans (m≤m+n a n) (≤ᵇ⇒≤ (a + n) w p))

not-sum : ∀ a n w → (a ≤ᵇ w) ≡ false → ((a + n) ≤ᵇ w) ≡ false
not-sum a n w eq with (a + n) ≤ᵇ w in p
... | false = refl
... | true  = ⊥-elim (true≢false (trans (sym (T→≡ (sum-≤ᵇ a n w (≡→T p)))) eq))

collapse-l : ∀ w k m n →
  bind (k ·[ w ] m) (λ km → km ·[ w ] n)
  ≡ (if ((k + m) + n) ≤ᵇ w then just ((k + m) + n) else nothing)
collapse-l w k m n with (k + m) ≤ᵇ w in eq
... | true  = refl
... | false rewrite not-sum (k + m) n w eq = refl

collapse-r : ∀ w k m n →
  bind (m ·[ w ] n) (λ mn → k ·[ w ] mn)
  ≡ (if (k + (m + n)) ≤ᵇ w then just (k + (m + n)) else nothing)
collapse-r w k m n with (m + n) ≤ᵇ w in eq
... | true  = refl
... | false rewrite +-comm k (m + n) | not-sum (m + n) k w eq = refl

·-assoc : ∀ w k m n →
  bind (k ·[ w ] m) (λ km → km ·[ w ] n)
  ≡ bind (m ·[ w ] n) (λ mn → k ·[ w ] mn)
·-assoc w k m n =
  trans (collapse-l w k m n)
    (trans (cong (λ s → if s ≤ᵇ w then just s else nothing) (+-assoc k m n))
           (sym (collapse-r w k m n)))

·-unitˡ : ∀ w k → k ≤ w → 0 ·[ w ] k ≡ just k
·-unitˡ w k k≤w with k ≤ᵇ w in p
... | true  = refl
... | false = ⊥-elim (true≢false (trans (sym (T→≡ (≤⇒≤ᵇ k≤w))) p))

·-unitʳ : ∀ w k → k ≤ w → k ·[ w ] 0 ≡ just k
·-unitʳ w k k≤w = trans (·-comm w k 0) (·-unitˡ w k k≤w)

------------------------------------------------------------------------
-- A write needs the whole share. A positive remainder does not compose
-- with it, so no live reader coexists with a writer.
------------------------------------------------------------------------

record Writable (w k : ℕ) : Set where
  constructor writable
  field
    whole-pos : 0 < w
    holds-all : k ≡ w

record Reader (w k : ℕ) : Set where
  constructor reader
  field
    positive : 0 < k
    proper   : k < w

plus-≤ˡ : ∀ m n → m + n ≤ m → n ≡ 0
plus-≤ˡ m n le =
  n≤0⇒n≡0 (+-cancelˡ-≤ m n 0
    (subst (λ z → m + n ≤ z) (sym (+-identityʳ m)) le))

write-excl : ∀ {w k r} → Writable w k → 0 < r → k ·[ w ] r ≡ nothing
write-excl {w} {r = r} (writable w>0 refl) r>0 with (w + r) ≤ᵇ w in p
... | false = refl
... | true  = ⊥-elim (n>0⇒n≢0 r>0 (plus-≤ˡ w r (≤ᵇ⇒≤ (w + r) w (≡→T p))))

reader-not-writable : ∀ {w k} → Reader w k → ¬ Writable w k
reader-not-writable (reader _ k<w) (writable _ refl) = <-irrefl refl k<w

-- An outstanding positive share blocks the write, whatever the local
-- share is. Joining is the only way back to the whole.
reader-blocks : ∀ {w k r x} → 0 < r → k ·[ w ] r ≡ just x → ¬ Writable w k
reader-blocks r>0 eq wrt =
  nothing≢just (trans (sym (write-excl wrt r>0)) eq)

-- The whole composes with the unit and with nothing else.
full-only-unit : ∀ {w r x} → 0 < w → w ·[ w ] r ≡ just x → r ≡ 0
full-only-unit {w} {r} w>0 eq with (w + r) ≤ᵇ w in p
... | true  = plus-≤ˡ w r (≤ᵇ⇒≤ (w + r) w (≡→T p))
... | false = ⊥-elim (nothing≢just eq)

------------------------------------------------------------------------
-- Split and join. The parts sum to the whole: nothing is gained or
-- lost. `·-exact` is that equation for every defined composite.
------------------------------------------------------------------------

split-join : ∀ w k m → k + m ≡ w → k ·[ w ] m ≡ just w
split-join w k m eq rewrite eq with w ≤ᵇ w in p
... | true  = refl
... | false = ⊥-elim (true≢false (trans (sym (T→≡ (≤⇒≤ᵇ (≤-refl {x = w})))) p))

join-split : ∀ {w k m r} → k ·[ w ] m ≡ just r → r ≡ w → k + m ≡ w
join-split {w = w} {k = k} {m = m} {r = r} eq r≡w =
  trans (sym (·-exact {w = w} {k = k} {m = m} {r = r} eq)) r≡w

------------------------------------------------------------------------
-- Drop. `keep` changes nothing and is the only reflexive case.
-- `lose` throws away a strictly smaller residual of a proper reader
-- share. It does not apply to the whole, and it cannot land on the
-- whole unless it started there (`keep` of the whole).
------------------------------------------------------------------------

data Drop1 (w : ℕ) : ℕ → ℕ → Set where
  keep : ∀ {k} → Drop1 w k k
  lose : ∀ {k q} → k < w → q < k → Drop1 w k q

drop1-keeps-full : ∀ {w k q} → Drop1 w k q → k ≡ w → q ≡ w
drop1-keeps-full keep               refl = refl
drop1-keeps-full (lose k<w _)       refl = ⊥-elim (<-irrefl refl k<w)

drop1-no-writer : ∀ {w k q} → Drop1 w k q → q ≡ w → k ≡ w
drop1-no-writer keep                 q≡w = q≡w
drop1-no-writer (lose k<w q<k)       refl =
  ⊥-elim (<-irrefl refl (≤-<-trans (<⇒≤ q<k) k<w))

-- A drop never grows a share. A strict one was already below the whole.
drop1-≤ : ∀ {w k q} → Drop1 w k q → q ≤ k
drop1-≤ keep           = ≤-refl
drop1-≤ (lose _ q<k)   = <⇒≤ q<k

drop1-strict-< : ∀ {w k q} → Drop1 w k q → k ≢ q → k < w
drop1-strict-< keep         neq = ⊥-elim (neq refl)
drop1-strict-< (lose k<w _) _   = k<w

-- The source is at most the whole when the residual is. `keep` copies
-- the residual bound. `lose` is already strict.
drop1-src-≤ : ∀ {w k q} → Drop1 w k q → q ≤ w → k ≤ w
drop1-src-≤ keep         q≤w = q≤w
drop1-src-≤ (lose k<w _) _   = <⇒≤ k<w

-- A strict loss is not composition. Composition only adds.
drop-strict-not-comp : ∀ {w k q m} → q < k → ¬ (k ·[ w ] m ≡ just q)
drop-strict-not-comp {w = w} {k = k} {q = q} {m = m} q<k eq =
  n≮n q (subst (λ z → q < z)
           (sym (·-exact {w = w} {k = k} {m = m} {r = q} eq))
           (<-≤-trans q<k (m≤m+n k m)))
