------------------------------------------------------------------------
-- Finite maps of shares. Address `i` holds `lookup p i`, and an
-- address past the end holds 0. Composition is pointwise `Muro.Own.Share`
-- composition: it is defined when every address sums to at most the
-- whole, and the carrier keeps the longer list, including a zero head.
--
-- Laws are the share laws lifted along that carrier. Associativity is
-- equality of the `Maybe Perm` results, not merely agreement of lookups.
-- A positive share of `f` at an address where `p` already holds the
-- whole makes `p ⋆ f` undefined (`full-excludes`).
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.Own.Perm where

open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; _≤ᵇ_; z≤n; s≤s)
open import Data.Nat.Properties using
  ( _≟_; n>0⇒n≢0; +-identityˡ; +-identityʳ; ≤⇒≤ᵇ )
open import Data.Product.Base using (_×_; _,_; Σ)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

open import Muro.Own.Share

Perm : Set
Perm = List ℕ

lookup : Perm → ℕ → ℕ
lookup []       _       = 0
lookup (k ∷ _)  zero    = k
lookup (_ ∷ p)  (suc a) = lookup p a

------------------------------------------------------------------------
-- Update one address. Extending past the end pads with zeros, which
-- is the same share the lookup already reported.
------------------------------------------------------------------------

set : Perm → ℕ → ℕ → Perm
set []       zero    v = v ∷ []
set []       (suc a) v = 0 ∷ set [] a v
set (_ ∷ p)  zero    v = v ∷ p
set (k ∷ p)  (suc a) v = k ∷ set p a v

lookup-set-eq : ∀ p a v → lookup (set p a v) a ≡ v
lookup-set-eq []       zero    v = refl
lookup-set-eq []       (suc a) v = lookup-set-eq [] a v
lookup-set-eq (_ ∷ _)  zero    v = refl
lookup-set-eq (_ ∷ p)  (suc a) v = lookup-set-eq p a v

lookup-set-neq : ∀ p a b v → a ≢ b → lookup (set p a v) b ≡ lookup p b
lookup-set-neq [] zero zero v neq = ⊥-elim (neq refl)
lookup-set-neq [] zero (suc _) v neq = refl
lookup-set-neq [] (suc _) zero v neq = refl
lookup-set-neq [] (suc a) (suc b) v neq =
  lookup-set-neq [] a b v (λ eq → neq (cong suc eq))
lookup-set-neq (_ ∷ _) zero zero v neq = ⊥-elim (neq refl)
lookup-set-neq (_ ∷ _) zero (suc _) v neq = refl
lookup-set-neq (_ ∷ _) (suc _) zero v neq = refl
lookup-set-neq (_ ∷ p) (suc a) (suc b) v neq =
  lookup-set-neq p a b v (λ eq → neq (cong suc eq))

lookup-snoc : ∀ p v → lookup (p ++ (v ∷ [])) (length p) ≡ v
lookup-snoc []       v = refl
lookup-snoc (_ ∷ p)  v = lookup-snoc p v

lookup-snoc-old : ∀ p v a → a < length p → lookup (p ++ (v ∷ [])) a ≡ lookup p a
lookup-snoc-old (k ∷ _)  v zero    _         = refl
lookup-snoc-old (_ ∷ p)  v (suc a) (s≤s a<)  = lookup-snoc-old p v a a<
lookup-snoc-old []       _ _       ()

------------------------------------------------------------------------
-- Pointwise composition.
------------------------------------------------------------------------

consM : Maybe ℕ → Maybe Perm → Maybe Perm
consM (just x) (just xs) = just (x ∷ xs)
consM _        _         = nothing

_⋆[_]_ : Perm → ℕ → Perm → Maybe Perm
[]       ⋆[ w ] []       = just []
[]       ⋆[ w ] (m ∷ ms) = consM (0 ·[ w ] m) ([] ⋆[ w ] ms)
(k ∷ ks) ⋆[ w ] []       = consM (k ·[ w ] 0) (ks ⋆[ w ] [])
(k ∷ ks) ⋆[ w ] (m ∷ ms) = consM (k ·[ w ] m) (ks ⋆[ w ] ms)

consM-cong : ∀ {a b : Maybe ℕ} {c d : Maybe Perm} →
  a ≡ b → c ≡ d → consM a c ≡ consM b d
consM-cong refl refl = refl

-- `consM` does not reduce when its first argument is a stuck sum, so
-- the right-hand unit of `consM` is a lemma rather than `refl`.
consM-nothingʳ : ∀ (mx : Maybe ℕ) → consM mx nothing ≡ nothing
consM-nothingʳ (just _) = refl
consM-nothingʳ nothing  = refl

------------------------------------------------------------------------
-- Lookup agrees with the share composite. This is what the frame
-- rule reads: the share at `a` in a defined composite is the sum.
------------------------------------------------------------------------

lookup-⋆ : ∀ {w p q r} (a : ℕ) → p ⋆[ w ] q ≡ just r →
  lookup p a ·[ w ] lookup q a ≡ just (lookup r a)
lookup-⋆ {p = []} {q = []} zero eq with just-inj eq
... | refl = refl
lookup-⋆ {p = []} {q = []} (suc a) eq with just-inj eq
... | refl = refl
lookup-⋆ {w = w} {p = []} {q = m ∷ ms} zero eq with 0 ·[ w ] m
... | nothing = ⊥-elim (nothing≢just eq)
... | just _ with [] ⋆[ w ] ms
... | nothing = ⊥-elim (nothing≢just eq)
... | just _ with just-inj eq
... | refl = refl
lookup-⋆ {w = w} {p = []} {q = m ∷ ms} (suc a) eq with 0 ·[ w ] m
... | nothing = ⊥-elim (nothing≢just eq)
... | just _ with [] ⋆[ w ] ms in eqt
... | nothing = ⊥-elim (nothing≢just eq)
... | just rs with just-inj eq
... | refl = lookup-⋆ {w = w} {p = []} {q = ms} {r = rs} a eqt
lookup-⋆ {w = w} {p = k ∷ ks} {q = []} zero eq with k ·[ w ] 0
... | nothing = ⊥-elim (nothing≢just eq)
... | just _ with ks ⋆[ w ] []
... | nothing = ⊥-elim (nothing≢just eq)
... | just _ with just-inj eq
... | refl = refl
lookup-⋆ {w = w} {p = k ∷ ks} {q = []} (suc a) eq with k ·[ w ] 0
... | nothing = ⊥-elim (nothing≢just eq)
... | just _ with ks ⋆[ w ] [] in eqt
... | nothing = ⊥-elim (nothing≢just eq)
... | just rs with just-inj eq
... | refl = lookup-⋆ {w = w} {p = ks} {q = []} {r = rs} a eqt
lookup-⋆ {w = w} {p = k ∷ ks} {q = m ∷ ms} zero eq with k ·[ w ] m
... | nothing = ⊥-elim (nothing≢just eq)
... | just _ with ks ⋆[ w ] ms
... | nothing = ⊥-elim (nothing≢just eq)
... | just _ with just-inj eq
... | refl = refl
lookup-⋆ {w = w} {p = k ∷ ks} {q = m ∷ ms} (suc a) eq with k ·[ w ] m
... | nothing = ⊥-elim (nothing≢just eq)
... | just _ with ks ⋆[ w ] ms in eqt
... | nothing = ⊥-elim (nothing≢just eq)
... | just rs with just-inj eq
... | refl = lookup-⋆ {w = w} {p = ks} {q = ms} {r = rs} a eqt

------------------------------------------------------------------------
-- Validity: every stored share, and every implicit zero, is ≤ w.
------------------------------------------------------------------------

All≤ : ℕ → Perm → Set
All≤ w p = ∀ a → lookup p a ≤ w

all≤-⋆ : ∀ {w p q r} → p ⋆[ w ] q ≡ just r → All≤ w r
all≤-⋆ {w} {p} {q} {r} eq a =
  ·-bound {w = w} {k = lookup p a} {m = lookup q a} {r = lookup r a}
          (lookup-⋆ {w = w} {p = p} {q = q} {r = r} a eq)

------------------------------------------------------------------------
-- The whole share at `a` in `p` leaves `q` with no share there.
------------------------------------------------------------------------

full-excludes : ∀ {w p q r a} →
  0 < w →
  lookup p a ≡ w →
  p ⋆[ w ] q ≡ just r →
  lookup q a ≡ 0
full-excludes {w} {p} {q} {r} {a} w>0 eqp eq =
  full-only-unit w>0
    (subst (λ z → (z ·[ w ] lookup q a) ≡ just (lookup r a)) eqp
           (lookup-⋆ {w = w} {p = p} {q = q} {r = r} a eq))

not-full-if-rest : ∀ {w p q r a} →
  0 < w →
  0 < lookup q a →
  p ⋆[ w ] q ≡ just r →
  lookup p a ≢ w
not-full-if-rest {w} {p} {q} {r} {a} w>0 q>0 eq refl =
  n>0⇒n≢0 q>0 (full-excludes {w} {p} {q} {r} {a} w>0 refl eq)

------------------------------------------------------------------------
-- Unit, commutativity.
------------------------------------------------------------------------

⋆-unitˡ : ∀ w p → All≤ w p → [] ⋆[ w ] p ≡ just p
⋆-unitˡ w []       _   = refl
⋆-unitˡ w (k ∷ ks) all =
  consM-cong (·-unitˡ w k (all zero)) (⋆-unitˡ w ks (λ a → all (suc a)))

⋆-unitʳ : ∀ w p → All≤ w p → p ⋆[ w ] [] ≡ just p
⋆-unitʳ w []       _   = refl
⋆-unitʳ w (k ∷ ks) all =
  consM-cong (·-unitʳ w k (all zero)) (⋆-unitʳ w ks (λ a → all (suc a)))

⋆-comm : ∀ w p q → p ⋆[ w ] q ≡ q ⋆[ w ] p
⋆-comm w []       []       = refl
⋆-comm w []       (m ∷ ms) rewrite ·-comm w 0 m | ⋆-comm w [] ms = refl
⋆-comm w (k ∷ ks) []       rewrite ·-comm w k 0 | ⋆-comm w ks [] = refl
⋆-comm w (k ∷ ks) (m ∷ ms) rewrite ·-comm w k m | ⋆-comm w ks ms = refl

------------------------------------------------------------------------
-- Associativity. Pushing a composite through one more composition
-- splits into the head share and the tail map. The head is `·-assoc`.
-- The tail is the inductive hypothesis.
------------------------------------------------------------------------

bind-consˡ : ∀ {w} (mx : Maybe ℕ) (mt : Maybe Perm) n ns →
  bind (consM mx mt) (λ pq → pq ⋆[ w ] (n ∷ ns))
  ≡ consM (bind mx (λ x → x ·[ w ] n)) (bind mt (λ t → t ⋆[ w ] ns))
bind-consˡ nothing    _        _ _ = refl
bind-consˡ {w} (just x) nothing n ns = sym (consM-nothingʳ (x ·[ w ] n))
bind-consˡ (just _)   (just _) _ _ = refl

bind-consʳ : ∀ {w} k ks (my : Maybe ℕ) (mt : Maybe Perm) →
  bind (consM my mt) (λ qs → (k ∷ ks) ⋆[ w ] qs)
  ≡ consM (bind my (λ y → k ·[ w ] y)) (bind mt (λ t → ks ⋆[ w ] t))
bind-consʳ _ _  nothing   _        = refl
bind-consʳ {w} k _ (just y) nothing = sym (consM-nothingʳ (k ·[ w ] y))
bind-consʳ _ _  (just _)  (just _) = refl

bind-nilˡ : ∀ {w} (mx : Maybe ℕ) (mt : Maybe Perm) →
  bind (consM mx mt) (λ pq → pq ⋆[ w ] [])
  ≡ consM (bind mx (λ x → x ·[ w ] 0)) (bind mt (λ t → t ⋆[ w ] []))
bind-nilˡ nothing   _        = refl
bind-nilˡ {w} (just x) nothing = sym (consM-nothingʳ (x ·[ w ] 0))
bind-nilˡ (just _)  (just _) = refl

bind-nilʳ : ∀ {w} (my : Maybe ℕ) (mt : Maybe Perm) →
  bind (consM my mt) (λ qs → [] ⋆[ w ] qs)
  ≡ consM (bind my (λ y → 0 ·[ w ] y)) (bind mt (λ t → [] ⋆[ w ] t))
bind-nilʳ nothing   _        = refl
bind-nilʳ {w} (just y) nothing = sym (consM-nothingʳ (0 ·[ w ] y))
bind-nilʳ (just _)  (just _) = refl

⋆-assoc : ∀ w p q s →
  bind (p ⋆[ w ] q) (λ pq → pq ⋆[ w ] s)
  ≡ bind (q ⋆[ w ] s) (λ qs → p ⋆[ w ] qs)
⋆-assoc w [] [] [] = refl
⋆-assoc w [] [] (n ∷ ns) =
  trans (consM-cong (·-assoc w 0 0 n) (⋆-assoc w [] [] ns))
        (sym (bind-nilʳ (0 ·[ w ] n) ([] ⋆[ w ] ns)))
⋆-assoc w [] (m ∷ ms) [] =
  trans (bind-nilˡ (0 ·[ w ] m) ([] ⋆[ w ] ms))
    (trans (consM-cong (·-assoc w 0 m 0) (⋆-assoc w [] ms []))
           (sym (bind-nilʳ (m ·[ w ] 0) (ms ⋆[ w ] []))))
⋆-assoc w (k ∷ ks) [] [] =
  trans (bind-nilˡ (k ·[ w ] 0) (ks ⋆[ w ] []))
        (consM-cong (·-assoc w k 0 0) (⋆-assoc w ks [] []))
⋆-assoc w [] (m ∷ ms) (n ∷ ns) =
  trans (bind-consˡ (0 ·[ w ] m) ([] ⋆[ w ] ms) n ns)
    (trans (consM-cong (·-assoc w 0 m n) (⋆-assoc w [] ms ns))
           (sym (bind-nilʳ (m ·[ w ] n) (ms ⋆[ w ] ns))))
⋆-assoc w (k ∷ ks) [] (n ∷ ns) =
  trans (bind-consˡ (k ·[ w ] 0) (ks ⋆[ w ] []) n ns)
    (trans (consM-cong (·-assoc w k 0 n) (⋆-assoc w ks [] ns))
           (sym (bind-consʳ k ks (0 ·[ w ] n) ([] ⋆[ w ] ns))))
⋆-assoc w (k ∷ ks) (m ∷ ms) [] =
  trans (bind-nilˡ (k ·[ w ] m) (ks ⋆[ w ] ms))
    (trans (consM-cong (·-assoc w k m 0) (⋆-assoc w ks ms []))
           (sym (bind-consʳ k ks (m ·[ w ] 0) (ms ⋆[ w ] []))))
⋆-assoc w (k ∷ ks) (m ∷ ms) (n ∷ ns) =
  trans (bind-consˡ (k ·[ w ] m) (ks ⋆[ w ] ms) n ns)
    (trans (consM-cong (·-assoc w k m n) (⋆-assoc w ks ms ns))
           (sym (bind-consʳ k ks (m ·[ w ] n) (ms ⋆[ w ] ns))))

------------------------------------------------------------------------
-- Definedness of map composition is decidable, by the same recursion
-- as the operation. A `nothing` head or a failed tail is a refusal.
------------------------------------------------------------------------

consM-tail : ∀ {x : ℕ} {mt : Maybe Perm} {r} →
  consM (just x) mt ≡ just r →
  Σ Perm (λ ys → mt ≡ just ys × r ≡ x ∷ ys)
consM-tail {mt = nothing}  eq = ⊥-elim (nothing≢just eq)
consM-tail {mt = just ys}  refl = ys , refl , refl

-- A failed tail is a failed composition. The third component of
-- `consM-tail` is only the reconstructed list, so it is dropped.
refuse-tail : ∀ {w p q} {x : ℕ} {r : Perm} →
  ¬ (Σ Perm (λ ys → p ⋆[ w ] q ≡ just ys)) →
  consM (just x) (p ⋆[ w ] q) ≡ just r →
  ⊥
refuse-tail ¬t eq with consM-tail eq
... | ys , eqt , _ = ¬t (ys , eqt)

-- Case on the head and the tail decision as arguments, so the boolean
-- inside a share sum is never a `with` scrutinee.
extend : ∀ {w p q} (mx : Maybe ℕ) →
  Dec (Σ Perm (λ ys → p ⋆[ w ] q ≡ just ys)) →
  Dec (Σ Perm (λ r → consM mx (p ⋆[ w ] q) ≡ just r))
extend nothing _ = no (λ { (_ , eq) → nothing≢just eq })
extend (just x) (yes (ys , eqt)) =
  yes (x ∷ ys , cong (λ t → consM (just x) t) eqt)
extend {w} {p} {q} (just x) (no ¬t) =
  no (λ { (_ , eq) → refuse-tail {w = w} {p = p} {q = q} {x = x} ¬t eq })

defined-perm? : ∀ w p q → Dec (Σ Perm (λ r → p ⋆[ w ] q ≡ just r))
defined-perm? w [] [] = yes ([] , refl)
defined-perm? w [] (m ∷ ms) =
  extend {w = w} {p = []} {q = ms} (0 ·[ w ] m) (defined-perm? w [] ms)
defined-perm? w (k ∷ ks) [] =
  extend {w = w} {p = ks} {q = []} (k ·[ w ] 0) (defined-perm? w ks [])
defined-perm? w (k ∷ ks) (m ∷ ms) =
  extend {w = w} {p = ks} {q = ms} (k ·[ w ] m) (defined-perm? w ks ms)

------------------------------------------------------------------------
-- Drop, pointwise. `keep` is the only reflexive case. It keeps a live
-- full share and cannot manufacture one. It is not composition: a
-- strict loss fails `drop-strict-not-comp`.
------------------------------------------------------------------------

Drop : ℕ → Perm → Perm → Set
Drop w p q = ∀ a → Drop1 w (lookup p a) (lookup q a)

drop-keeps-full : ∀ {w p q a} → Drop w p q → lookup p a ≡ w → lookup q a ≡ w
drop-keeps-full {a = a} d eq = drop1-keeps-full (d a) eq

drop-no-writer : ∀ {w p q a} → Drop w p q → lookup q a ≡ w → lookup p a ≡ w
drop-no-writer {a = a} d eq = drop1-no-writer (d a) eq

all≤-set : ∀ {w p a v} → All≤ w p → v ≤ w → All≤ w (set p a v)
all≤-set {w = w} {p = p} {a = a} {v = v} all v≤w b with a ≟ b
... | yes refl = subst (λ z → z ≤ w) (sym (lookup-set-eq p a v)) v≤w
... | no  neq  = subst (λ z → z ≤ w) (sym (lookup-set-neq p a b v neq)) (all b)

all≤-snoc : ∀ {w p v} → All≤ w p → v ≤ w → All≤ w (p ++ (v ∷ []))
all≤-snoc {p = []}     _   v≤w zero    = v≤w
all≤-snoc {p = []}     _   _   (suc _) = z≤n
all≤-snoc {p = _ ∷ ks} all v≤w zero    = all zero
all≤-snoc {p = _ ∷ ks} all v≤w (suc a) =
  all≤-snoc {p = ks} (λ b → all (suc b)) v≤w a

------------------------------------------------------------------------
-- The list `⋆` returns when every address fits. A missing side is the
-- unit, so the stored share is the one that is present, not `k + 0`.
-- `zip⋆-set` is how a frame survives a write to one address: the frame
-- share there is 0, and the updated local share is written into both
-- representations.
------------------------------------------------------------------------

zip⋆ : Perm → Perm → Perm
zip⋆ []       []       = []
zip⋆ []       (m ∷ ms) = m ∷ zip⋆ [] ms
zip⋆ (k ∷ ks) []       = k ∷ zip⋆ ks []
zip⋆ (k ∷ ks) (m ∷ ms) = (k + m) ∷ zip⋆ ks ms

zip⋆-unitʳ : ∀ p → zip⋆ p [] ≡ p
zip⋆-unitʳ []       = refl
zip⋆-unitʳ (_ ∷ ks) = cong (_ ∷_) (zip⋆-unitʳ ks)

zip⋆-set : ∀ p f a k' → lookup f a ≡ 0 →
  zip⋆ (set p a k') f ≡ set (zip⋆ p f) a k'
zip⋆-set [] [] zero k' eq rewrite eq = refl
zip⋆-set [] (m ∷ ms) zero k' eq rewrite eq | +-identityʳ k' = refl
zip⋆-set (_ ∷ _) [] zero k' _ = refl
zip⋆-set (_ ∷ _) (m ∷ _) zero k' eq rewrite eq | +-identityʳ k' = refl
zip⋆-set [] [] (suc a) k' _ =
  cong (0 ∷_) (zip⋆-unitʳ (set [] a k'))
zip⋆-set [] (m ∷ ms) (suc a) k' eq =
  trans (cong (_∷ zip⋆ (set [] a k') ms) (+-identityˡ m))
        (cong (m ∷_) (zip⋆-set [] ms a k' eq))
zip⋆-set (k ∷ ks) [] (suc a) k' eq =
  cong (k ∷_) (zip⋆-set ks [] a k' eq)
zip⋆-set (k ∷ ks) (m ∷ ms) (suc a) k' eq =
  cong ((k + m) ∷_) (zip⋆-set ks ms a k' eq)

-- A sum that fits is the composite `⋆` returns.
·-≤ : ∀ {w k m} → k + m ≤ w → k ·[ w ] m ≡ just (k + m)
·-≤ {w} {k} {m} le with (k + m) ≤ᵇ w in p
... | true  = refl
... | false = ⊥-elim (true≢false (trans (sym (T→≡ (≤⇒≤ᵇ le))) p))

⋆-zip : ∀ {w} p f → (∀ a → lookup p a + lookup f a ≤ w) →
  p ⋆[ w ] f ≡ just (zip⋆ p f)
⋆-zip [] [] _ = refl
⋆-zip [] (m ∷ ms) bound =
  consM-cong
    (·-unitˡ _ m (subst (_≤ _) (+-identityˡ m) (bound zero)))
    (⋆-zip [] ms (λ a → bound (suc a)))
⋆-zip (k ∷ ks) [] bound =
  consM-cong
    (·-unitʳ _ k (subst (_≤ _) (+-identityʳ k) (bound zero)))
    (⋆-zip ks [] (λ a → bound (suc a)))
⋆-zip {w} (k ∷ ks) (m ∷ ms) bound =
  consM-cong (·-≤ {w = w} {k = k} {m = m} (bound zero))
             (⋆-zip {w} ks ms (λ a → bound (suc a)))

⋆-sum : ∀ {w p f pf} → p ⋆[ w ] f ≡ just pf →
  ∀ a → lookup p a + lookup f a ≤ w
⋆-sum {w = w} {p = p} {f = f} {pf = pf} eq a =
  let e = lookup-⋆ {w = w} {p = p} {q = f} {r = pf} a eq
  in subst (_≤ w)
       (·-exact {w = w} {k = lookup p a} {m = lookup f a} {r = lookup pf a} e)
       (·-bound {w = w} {k = lookup p a} {m = lookup f a} {r = lookup pf a} e)

⋆-set-bound : ∀ {w p f a k'} →
  (∀ b → lookup p b + lookup f b ≤ w) →
  lookup f a ≡ 0 →
  k' ≤ w →
  ∀ b → lookup (set p a k') b + lookup f b ≤ w
⋆-set-bound {p = p} {f = f} {a = a} {k' = k'} bound eq0 k'≤ b with a ≟ b
... | yes refl =
  subst (λ z → z + lookup f a ≤ _) (sym (lookup-set-eq p a k'))
    (subst (λ z → k' + z ≤ _) (sym eq0)
      (subst (_≤ _) (sym (+-identityʳ k')) k'≤))
... | no neq =
  subst (λ z → z + lookup f b ≤ _) (sym (lookup-set-neq p a b k' neq)) (bound b)

-- Replacing the local share at one address commutes with composition
-- when the frame holds nothing there. The new share must itself fit.
⋆-set : ∀ {w p f pf a k'} →
  p ⋆[ w ] f ≡ just pf →
  lookup f a ≡ 0 →
  k' ≤ w →
  set p a k' ⋆[ w ] f ≡ just (set pf a k')
⋆-set {w = w} {p = p} {f = f} {pf = pf} {a = a} {k' = k'} eq eq0 k'≤ =
  let summed = ⋆-sum {w = w} {p = p} {f = f} {pf = pf} eq
      z1 = ⋆-zip {w} p f summed
      z2 = ⋆-zip {w} (set p a k') f
            (⋆-set-bound {w = w} {p = p} {f = f} {a = a} {k' = k'} summed eq0 k'≤)
      pf≡ = just-inj (trans (sym eq) z1)
  in trans z2
       (cong just (trans (zip⋆-set p f a k' eq0)
                         (cong (λ z → set z a k') (sym pf≡))))

lookup-zip : ∀ p f a → lookup (zip⋆ p f) a ≡ lookup p a + lookup f a
lookup-zip []       []       _       = refl
lookup-zip []       (_ ∷ _)  zero    = sym (+-identityˡ _)
lookup-zip []       (_ ∷ ms) (suc a) = lookup-zip [] ms a
lookup-zip (_ ∷ _)  []       zero    = sym (+-identityʳ _)
lookup-zip (_ ∷ ks) []       (suc a) = lookup-zip ks [] a
lookup-zip (_ ∷ _)  (_ ∷ _)  zero    = refl
lookup-zip (_ ∷ ks) (_ ∷ ms) (suc a) = lookup-zip ks ms a

-- A suffix of shares, after a run of zero shares as long as `p`.
-- Composition appends that suffix. Addresses inside `p` are unchanged.
pad : ℕ → Perm → Perm
pad zero    s = s
pad (suc n) s = 0 ∷ pad n s

⋆-pad : ∀ {w p s} → All≤ w p → All≤ w s →
  p ⋆[ w ] pad (length p) s ≡ just (p ++ s)
⋆-pad {w} {[]}    {s} _   s≤ = ⋆-unitˡ w s s≤
⋆-pad {w} {k ∷ ks} {s} p≤ s≤ =
  consM-cong (·-unitʳ w k (p≤ zero))
             (⋆-pad {w} {ks} {s} (λ a → p≤ (suc a)) s≤)
