------------------------------------------------------------------------
-- Schedules emitted by the WGSL backend for workgroup tree reduction
-- and inclusive scan, and the identity and injective write maps.
--
-- A workgroup holds 64 lanes, which is 2^6. A tile pads on the right
-- with the monoid identity and folds by a balanced tree. Arrays longer
-- than one workgroup are reduced in passes: each pass replaces a tile
-- by its fold, and the next pass consumes that shorter list. The scan
-- pass is Hillis-Steele inside the tile (offsets 1, 2, 4, ..., 32).
-- Later tiles are shifted by the exclusive prefix of the tile sums,
-- and that prefix scan is the same schedule on a shorter list.
--
-- `gscatter` is not in the library. An injective `Fin n → Fin m` need
-- not hit every output when n is smaller than m, so "exactly one
-- writer for every slot" is the identity-map theorem only.
--
-- A slot with one writer receives one value. The order in which
-- threads commit does not change that value.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.Gpu where

open import Data.Fin.Base as F using (Fin; toℕ; fromℕ<; cast)
open import Data.Fin.Properties as FP using (toℕ<n; toℕ-fromℕ<)
open import Data.List.Base as L
  using (List; []; _∷_; _++_; _∷ʳ_; length; map; concat; take; drop
        ; replicate; zipWith)
open import Data.List.Properties as LP
  using (length-++; length-take; length-drop; length-replicate
        ; length-map; map-++; ++-identityʳ; ++-assoc; take++drop≡id)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.Nat.Base
  using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; _⊓_; z≤n; s≤s
        ; z<s; s<s; s≤s⁻¹; s<s⁻¹)
open import Data.Nat.Properties as ℕP
  using ( +-suc; +-identityˡ; +-identityʳ; +-assoc; _≤?_
        ; ≤-refl; ≤-trans; ≤-reflexive; m≤m+n; m≤n+m; n≤1+n
        ; m+[n∸m]≡n; m+n∸n≡m; m∸n≤m; m≤n⇒m⊓n≡m; m≤n⇒m∸n≡0; ∸-+-assoc; ∸-monoʳ-≤
        ; suc-injective; ≰⇒>; module ≤-Reasoning)
open import Data.Product.Base using (_×_; _,_; Σ; ∃; proj₁; proj₂)
open import Data.Vec.Base as V using (Vec; lookup; tabulate; toList; fromList; cast)
open import Data.Vec.Properties as VP
  using (lookup∘tabulate; toList∘fromList; toList-cast; length-toList)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

record Monoid (A : Set) : Set where
  infixr 6 _⊕_
  field
    ε   : A
    _⊕_ : A → A → A
    assoc : ∀ x y z → (x ⊕ y) ⊕ z ≡ x ⊕ (y ⊕ z)
    idl : ∀ x → ε ⊕ x ≡ x
    idr : ∀ x → x ⊕ ε ≡ x

------------------------------------------------------------------------
-- Write maps. `ExactlyOne f j` is a single thread whose write lands
-- on slot j, plus the proof that no other thread lands there.
------------------------------------------------------------------------

ExactlyOne : ∀ {n m} → (Fin n → Fin m) → Fin m → Set
ExactlyOne f j =
  Σ (Fin _) λ t → f t ≡ j × (∀ t' → f t' ≡ j → t' ≡ t)

identity-exactly-one : ∀ {n} (j : Fin n) → ExactlyOne {n} {n} (λ t → t) j
identity-exactly-one j = j , refl , λ t' eq → eq

injective-at-most-one : ∀ {n m} (f : Fin n → Fin m) →
  (∀ t t' → f t ≡ f t' → t ≡ t') →
  ∀ j t t' → f t ≡ j → f t' ≡ j → t ≡ t'
injective-at-most-one f inj j t t' p q = inj t t' (trans p (sym q))

image-exactly-one : ∀ {n m} (f : Fin n → Fin m) →
  (∀ t t' → f t ≡ f t' → t ≡ t') →
  ∀ t j → f t ≡ j → ExactlyOne f j
image-exactly-one f inj t j p = t , p , λ t' q → inj t' t (trans q (sym p))

module _ {A : Set} (M : Monoid A) where
  open Monoid M

  ------------------------------------------------------------------------
  -- fold (x ∷ xs) = x ⊕ fold xs, so the left operand is the earlier one.
  ------------------------------------------------------------------------

  fold : List A → A
  fold [] = ε
  fold (x ∷ xs) = x ⊕ fold xs

  fold-++ : ∀ xs ys → fold (xs ++ ys) ≡ fold xs ⊕ fold ys
  fold-++ [] ys = sym (idl (fold ys))
  fold-++ (x ∷ xs) ys = begin
    x ⊕ fold (xs ++ ys)          ≡⟨ cong (x ⊕_) (fold-++ xs ys) ⟩
    x ⊕ (fold xs ⊕ fold ys)      ≡⟨ sym (assoc x (fold xs) (fold ys)) ⟩
    (x ⊕ fold xs) ⊕ fold ys      ∎
    where open ≡-Reasoning

  fold-reps : ∀ n → fold (replicate n ε) ≡ ε
  fold-reps zero = refl
  fold-reps (suc n) = trans (idl (fold (replicate n ε))) (fold-reps n)

  fold-pad : ∀ xs n → fold (xs ++ replicate n ε) ≡ fold xs
  fold-pad xs n = begin
    fold (xs ++ replicate n ε)   ≡⟨ fold-++ xs (replicate n ε) ⟩
    fold xs ⊕ fold (replicate n ε) ≡⟨ cong (fold xs ⊕_) (fold-reps n) ⟩
    fold xs ⊕ ε                  ≡⟨ idr (fold xs) ⟩
    fold xs                      ∎
    where open ≡-Reasoning

  ------------------------------------------------------------------------
  -- A full binary tree whose leaves are a list of length 2^h.
  ------------------------------------------------------------------------

  pow2 : ℕ → ℕ
  pow2 zero = 1
  pow2 (suc h) = pow2 h * 2

  *2≡+ : ∀ n → n * 2 ≡ n + n
  *2≡+ zero = refl
  *2≡+ (suc n) = begin
    (suc n) * 2          ≡⟨⟩
    suc (suc (n * 2))    ≡⟨ cong (λ n → suc (suc n)) (*2≡+ n) ⟩
    suc (suc (n + n))    ≡⟨ cong suc (sym (+-suc n n)) ⟩
    suc (n + suc n)      ≡⟨⟩
    suc n + suc n        ∎
    where open ≡-Reasoning

  n≤n*2 : ∀ n → n ≤ n * 2
  n≤n*2 n = subst (n ≤_) (sym (*2≡+ n)) (m≤m+n n n)

  data Pow : ℕ → List A → Set where
    tip : (x : A) → Pow zero (x ∷ [])
    bin : ∀ {h ys zs} → Pow h ys → Pow h zs → Pow (suc h) (ys ++ zs)

  tree : ∀ {h xs} → Pow h xs → A
  tree (tip x) = x
  tree (bin p q) = tree p ⊕ tree q

  tree-fold : ∀ {h xs} (p : Pow h xs) → tree p ≡ fold xs
  tree-fold (tip x) = sym (idr x)
  tree-fold (bin {_} {ys} {zs} p q) = begin
    tree p ⊕ tree q        ≡⟨ cong₂ _⊕_ (tree-fold p) (tree-fold q) ⟩
    fold ys ⊕ fold zs      ≡⟨ sym (fold-++ ys zs) ⟩
    fold (ys ++ zs)        ∎
    where open ≡-Reasoning

  powOf : ∀ h xs → length xs ≡ pow2 h → Pow h xs
  powOf zero [] ()
  powOf zero (x ∷ []) _ = tip x
  powOf zero (_ ∷ _ ∷ _) ()
  powOf (suc h) xs eq =
    subst (Pow (suc h)) (take++drop≡id (pow2 h) xs)
      (bin (powOf h (take (pow2 h) xs) (len-take h xs eq))
           (powOf h (drop (pow2 h) xs) (len-drop h xs eq)))
    where
    len-take : ∀ h xs → length xs ≡ pow2 (suc h) →
               length (take (pow2 h) xs) ≡ pow2 h
    len-take h xs eq = begin
      length (take (pow2 h) xs)  ≡⟨ length-take (pow2 h) xs ⟩
      pow2 h ⊓ length xs         ≡⟨ cong (pow2 h ⊓_) eq ⟩
      pow2 h ⊓ (pow2 h * 2)      ≡⟨ m≤n⇒m⊓n≡m (n≤n*2 (pow2 h)) ⟩
      pow2 h                     ∎
      where open ≡-Reasoning
    len-drop : ∀ h xs → length xs ≡ pow2 (suc h) →
               length (drop (pow2 h) xs) ≡ pow2 h
    len-drop h xs eq = begin
      length (drop (pow2 h) xs)       ≡⟨ length-drop (pow2 h) xs ⟩
      length xs ∸ pow2 h              ≡⟨ cong (_∸ pow2 h) eq ⟩
      (pow2 h * 2) ∸ pow2 h           ≡⟨ cong (_∸ pow2 h) (*2≡+ (pow2 h)) ⟩
      (pow2 h + pow2 h) ∸ pow2 h      ≡⟨ m+n∸n≡m (pow2 h) (pow2 h) ⟩
      pow2 h                          ∎
      where open ≡-Reasoning

  ------------------------------------------------------------------------
  -- Tiles of 64. `group` walks the list, so the recursion is structural.
  ------------------------------------------------------------------------

  tile : ℕ
  tile = 64

  tile≡ : tile ≡ pow2 6
  tile≡ = refl

  flush : List A → List (List A)
  flush [] = []
  flush xs@(_ ∷ _) = xs ∷ []

  group : ℕ → List A → List A → List (List A)
  group _ acc [] = flush acc
  group zero acc (x ∷ xs) = acc ∷ group 63 (x ∷ []) xs
  group (suc k) acc (x ∷ xs) = group k (acc ∷ʳ x) xs

  chunks : List A → List (List A)
  chunks xs = group tile [] xs

  snoc-++ : ∀ (xs : List A) (x : A) (ys : List A) →
            (xs ∷ʳ x) ++ ys ≡ xs ++ (x ∷ ys)
  snoc-++ xs x ys = ++-assoc xs (x ∷ []) ys

  concat-group : ∀ k (acc xs : List A) → concat (group k acc xs) ≡ acc ++ xs
  concat-group k [] [] = refl
  concat-group k (_ ∷ _) [] = refl
  concat-group zero acc (x ∷ xs) = begin
    acc ++ concat (group 63 (x ∷ []) xs)
      ≡⟨ cong (acc ++_) (concat-group 63 (x ∷ []) xs) ⟩
    acc ++ ((x ∷ []) ++ xs)   ∎
    where open ≡-Reasoning
  concat-group (suc k) acc (x ∷ xs) = begin
    concat (group k (acc ∷ʳ x) xs)  ≡⟨ concat-group k (acc ∷ʳ x) xs ⟩
    (acc ∷ʳ x) ++ xs                ≡⟨ snoc-++ acc x xs ⟩
    acc ++ (x ∷ xs)                 ∎
    where open ≡-Reasoning

  concat-chunks : ∀ xs → concat (chunks xs) ≡ xs
  concat-chunks xs = concat-group tile [] xs

  len-snoc : ∀ (xs : List A) (x : A) → length (xs ∷ʳ x) ≡ suc (length xs)
  len-snoc xs x = begin
    length (xs ++ (x ∷ []))     ≡⟨ length-++ xs ⟩
    length xs + 1               ≡⟨ +-suc (length xs) 0 ⟩
    suc (length xs + 0)         ≡⟨ cong suc (+-identityʳ (length xs)) ⟩
    suc (length xs)             ∎
    where open ≡-Reasoning

  step-le : ∀ (acc : List A) (x : A) k → length acc + suc k ≤ tile →
            length (acc ∷ʳ x) + k ≤ tile
  step-le acc x k le = subst (_≤ tile) (sym eq) le
    where
    eq : length (acc ∷ʳ x) + k ≡ length acc + suc k
    eq = begin
      length (acc ∷ʳ x) + k    ≡⟨ cong (_+ k) (len-snoc acc x) ⟩
      suc (length acc) + k     ≡⟨⟩
      suc (length acc + k)     ≡⟨ sym (+-suc (length acc) k) ⟩
      length acc + suc k       ∎
      where open ≡-Reasoning

  acc-le : ∀ (acc : List A) → length acc + 0 ≤ tile → length acc ≤ tile
  acc-le acc le = subst (_≤ tile) (+-identityʳ (length acc)) le

  all-short : ∀ k (acc xs : List A) → length acc + k ≤ tile →
              All (λ c → length c ≤ tile) (group k acc xs)
  all-short k [] [] _ = All.[]
  all-short k (x ∷ acc) [] le =
    ≤-trans (m≤m+n (length (x ∷ acc)) k) le All.∷ All.[]
  all-short zero acc (x ∷ xs) le =
    acc-le acc le All.∷ all-short 63 (x ∷ []) xs ≤-refl
  all-short (suc k) acc (x ∷ xs) le =
    all-short k (acc ∷ʳ x) xs (step-le acc x k le)

  len≤ : ∀ k acc xs → length (group k acc xs) ≤ suc (length xs ∸ k)
  len≤ k [] [] = z≤n
  len≤ k (_ ∷ _) [] = subst (suc zero ≤_) (cong suc (z∸ k)) ≤-refl
    where
    z∸ : ∀ n → zero ≡ zero ∸ n
    z∸ zero = refl
    z∸ (suc _) = refl
  len≤ (suc k) acc (x ∷ xs) = len≤ k (acc ∷ʳ x) xs
  len≤ zero acc (x ∷ xs) =
    s≤s (≤-trans (len≤ 63 (x ∷ []) xs) (s≤s (m∸n≤m (length xs) 63)))

  one≤63 : 1 ≤ 63
  one≤63 = s≤s (z≤n {n = 62})

  suc-∸ : ∀ n k → suc k ≤ n → suc (n ∸ suc k) ≡ n ∸ k
  suc-∸ zero zero ()
  suc-∸ zero (suc _) ()
  suc-∸ (suc n) zero (s≤s _) = refl
  suc-∸ (suc n) (suc k) (s≤s le) = suc-∸ n k le

  ≤suc-pred : ∀ n b → n ≤ suc b → n ∸ 1 ≤ b
  ≤suc-pred zero b _ = z≤n
  ≤suc-pred (suc n) b (s≤s le) = le

  shrink : ∀ xs b → tile < length xs → length xs ≤ suc b →
           length (chunks xs) ≤ b
  shrink xs b big le =
    ≤-trans stepped (≤-trans (∸-monoʳ-≤ (length xs) one≤63) (≤suc-pred (length xs) b le))
    where
    wide : 64 ≤ length xs
    wide = ≤-trans (n≤1+n tile) big
    stepped : length (chunks xs) ≤ length xs ∸ 63
    stepped =
      subst (length (chunks xs) ≤_)
            (suc-∸ (length xs) 63 wide)
            (len≤ tile [] xs)

  ------------------------------------------------------------------------
  -- One workgroup: pad to 64 with ε and fold the tree.
  ------------------------------------------------------------------------

  pad : List A → List A
  pad xs = xs ++ replicate (tile ∸ length xs) ε

  length-pad : ∀ xs → length xs ≤ tile → length (pad xs) ≡ tile
  length-pad xs le = begin
    length (xs ++ replicate (tile ∸ length xs) ε)
      ≡⟨ length-++ xs ⟩
    length xs + length (replicate (tile ∸ length xs) ε)
      ≡⟨ cong (length xs +_) (length-replicate (tile ∸ length xs)) ⟩
    length xs + (tile ∸ length xs)
      ≡⟨ m+[n∸m]≡n le ⟩
    tile ∎
    where open ≡-Reasoning

  reduceTile : (xs : List A) → length xs ≤ tile → A
  reduceTile xs le =
    tree (powOf 6 (pad xs) (trans (length-pad xs le) tile≡))

  reduceTile-fold : ∀ xs le → reduceTile xs le ≡ fold xs
  reduceTile-fold xs le = begin
    tree (powOf 6 (pad xs) _)  ≡⟨ tree-fold (powOf 6 (pad xs) _) ⟩
    fold (pad xs)              ≡⟨ fold-pad xs (tile ∸ length xs) ⟩
    fold xs                    ∎
    where open ≡-Reasoning

  map-tile : ∀ cs → All (λ c → length c ≤ tile) cs → List A
  map-tile [] All.[] = []
  map-tile (c ∷ cs) (p All.∷ ps) = reduceTile c p ∷ map-tile cs ps

  map-tile-fold : ∀ cs ps → map-tile cs ps ≡ map fold cs
  map-tile-fold [] All.[] = refl
  map-tile-fold (c ∷ cs) (p All.∷ ps) =
    cong₂ _∷_ (reduceTile-fold c p) (map-tile-fold cs ps)

  fold-map-fold : ∀ xss → fold (map fold xss) ≡ fold (concat xss)
  fold-map-fold [] = refl
  fold-map-fold (xs ∷ xss) = begin
    fold xs ⊕ fold (map fold xss)     ≡⟨ cong (fold xs ⊕_) (fold-map-fold xss) ⟩
    fold xs ⊕ fold (concat xss)       ≡⟨ sym (fold-++ xs (concat xss)) ⟩
    fold (xs ++ concat xss)           ∎
    where open ≡-Reasoning

  len-zero : ∀ (xs : List A) → length xs ≤ 0 → xs ≡ []
  len-zero [] _ = refl
  len-zero (_ ∷ _) ()

  parts-le : ∀ xs b → ¬ (length xs ≤ tile) → length xs ≤ suc b →
            length (map-tile (chunks xs) (all-short tile [] xs ≤-refl)) ≤ b
  parts-le xs b big le =
    subst (λ n → n ≤ b) eq (shrink xs b (≰⇒> big) le)
    where
    cs = chunks xs
    ps = all-short tile [] xs ≤-refl
    eq : length cs ≡ length (map-tile cs ps)
    eq = sym (trans (cong length (map-tile-fold cs ps)) (length-map fold cs))

  go : (b : ℕ) → (xs : List A) → length xs ≤ b → A
  go zero xs le = ε
  go (suc b) xs le with length xs ≤? tile
  ... | yes short = reduceTile xs short
  ... | no big =
    go b (map-tile (chunks xs) (all-short tile [] xs ≤-refl))
         (parts-le xs b big le)

  go-fold : ∀ b xs le → go b xs le ≡ fold xs
  go-fold zero [] _ = refl
  go-fold zero (_ ∷ _) ()
  go-fold (suc b) xs le with length xs ≤? tile
  ... | yes short = reduceTile-fold xs short
  ... | no big = begin
    go b parts (parts-le xs b big le)  ≡⟨ go-fold b parts (parts-le xs b big le) ⟩
    fold parts                         ≡⟨ cong fold (map-tile-fold cs ps) ⟩
    fold (map fold cs)                 ≡⟨ fold-map-fold cs ⟩
    fold (concat cs)                   ≡⟨ cong fold (concat-chunks xs) ⟩
    fold xs                            ∎
    where
    open ≡-Reasoning
    cs = chunks xs
    ps = all-short tile [] xs ≤-refl
    parts = map-tile cs ps

  reduceSch : List A → A
  reduceSch xs = go (length xs) xs ≤-refl

  reduce-fold : ∀ xs → reduceSch xs ≡ fold xs
  reduce-fold xs = go-fold (length xs) xs ≤-refl

  ------------------------------------------------------------------------
  -- Inclusive scan. `scanSeq` is the sequential prefix fold: position i
  -- is `fold` of the first suc i elements. The schedule is Hillis-Steele
  -- inside a tile of 64 (offsets 1, 2, 4, ..., 32) and, past one
  -- workgroup, the same schedule on the tile sums, added back as the
  -- exclusive prefix.
  ------------------------------------------------------------------------

  nth : List A → ℕ → A
  nth [] _ = ε
  nth (x ∷ _) zero = x
  nth (_ ∷ xs) (suc i) = nth xs i

  fromNth : ∀ n → (∀ i → suc i ≤ n → A) → List A
  fromNth zero _ = []
  fromNth (suc n) f = f zero (s≤s z≤n) ∷ fromNth n (λ i lt → f (suc i) (s≤s lt))

  length-fromNth : ∀ n f → length (fromNth n f) ≡ n
  length-fromNth zero _ = refl
  length-fromNth (suc n) f = cong suc (length-fromNth n _)

  nth-fromNth : ∀ n f i (lt : suc i ≤ n) → nth (fromNth n f) i ≡ f i lt
  nth-fromNth (suc n) f zero (s≤s z≤n) = refl
  nth-fromNth (suc n) f (suc i) (s≤s lt) =
    nth-fromNth n (λ j l → f (suc j) (s≤s l)) i lt
  nth-fromNth zero _ _ ()

  drop-take-1 : ∀ xs i → suc i ≤ length xs →
                drop i (take (suc i) xs) ≡ nth xs i ∷ []
  drop-take-1 (x ∷ xs) zero (s≤s _) = refl
  drop-take-1 (x ∷ xs) (suc i) (s≤s lt) = drop-take-1 xs i lt
  drop-take-1 [] _ ()

  nth-step : ∀ w xs i → suc i ≤ length xs → Dec (w ≤ i) → A
  nth-step w xs i _ (yes _) = nth xs (i ∸ w) ⊕ nth xs i
  nth-step _ xs i _ (no _) = nth xs i

  step : ℕ → List A → List A
  step w xs = fromNth (length xs) (λ i lt → nth-step w xs i lt (w ≤? i))

  length-step : ∀ w xs → length (step w xs) ≡ length xs
  length-step w xs = length-fromNth (length xs) _

  -- `≤?` is a copattern, so matching it does not rewrite the copy closed
  -- over by `step`. Remember the equation and transport the step.
  step-yes : ∀ w xs i lt → w ≤ i →
             nth (step w xs) i ≡ nth xs (i ∸ w) ⊕ nth xs i
  step-yes w xs i lt w≤i with w ≤? i in eq
  ... | yes _ =
    trans (nth-fromNth (length xs) _ i lt) (cong (nth-step w xs i lt) eq)
  ... | no ¬w = ⊥-elim (¬w w≤i)

  step-no : ∀ w xs i lt → ¬ (w ≤ i) → nth (step w xs) i ≡ nth xs i
  step-no w xs i lt w≰i with w ≤? i in eq
  ... | yes w≤i = ⊥-elim (w≰i w≤i)
  ... | no _ =
    trans (nth-fromNth (length xs) _ i lt) (cong (nth-step w xs i lt) eq)

  hillis : ℕ → List A → List A
  hillis zero xs = xs
  hillis (suc k) xs = step (pow2 k) (hillis k xs)

  length-hillis : ∀ k xs → length (hillis k xs) ≡ length xs
  length-hillis zero xs = refl
  length-hillis (suc k) xs =
    trans (length-step (pow2 k) (hillis k xs)) (length-hillis k xs)

  hillis-lt : ∀ k xs i → suc i ≤ length xs → suc i ≤ length (hillis k xs)
  hillis-lt k xs i lt = subst (suc i ≤_) (sym (length-hillis k xs)) lt

  suc-∸≤ : ∀ w i → w ≤ i → suc i ∸ w ≡ suc (i ∸ w)
  suc-∸≤ zero i _ = refl
  suc-∸≤ (suc w) (suc i) (s≤s le) = suc-∸≤ w i le
  suc-∸≤ (suc _) zero ()

  arith-ww : ∀ w i → w ≤ i → suc i ∸ (w + w) ≡ suc (i ∸ w) ∸ w
  arith-ww w i le = begin
    suc i ∸ (w + w)  ≡⟨ ∸-+-assoc (suc i) w w ⟨
    (suc i ∸ w) ∸ w  ≡⟨ cong (_∸ w) (suc-∸≤ w i le) ⟩
    suc (i ∸ w) ∸ w  ∎
    where open ≡-Reasoning

  take-take : ∀ m n (xs : List A) → m ≤ n → take m (take n xs) ≡ take m xs
  take-take zero _ _ _ = refl
  take-take (suc _) zero _ ()
  take-take (suc m) (suc n) [] _ = refl
  take-take (suc m) (suc n) (x ∷ xs) (s≤s le) = cong (x ∷_) (take-take m n xs le)

  drop-++ : ∀ k (xs ys : List A) → k ≤ length xs → drop k (xs ++ ys) ≡ drop k xs ++ ys
  drop-++ zero xs ys _ = refl
  drop-++ (suc _) [] _ ()
  drop-++ (suc k) (x ∷ xs) ys (s≤s le) = drop-++ k xs ys le

  take-++-≤ : ∀ n (xs ys : List A) → n ≤ length xs → take n (xs ++ ys) ≡ take n xs
  take-++-≤ zero _ _ _ = refl
  take-++-≤ (suc _) [] _ ()
  take-++-≤ (suc n) (x ∷ xs) ys (s≤s le) = cong (x ∷_) (take-++-≤ n xs ys le)

  left-lt : ∀ {w i n} → w ≤ i → suc i ≤ n → suc (i ∸ w) ≤ n
  left-lt {w} {i} w≤i si≤n = ≤-trans (s≤s (m∸n≤m i w)) si≤n

  window-join : ∀ (xs : List A) i w → w ≤ i → suc i ≤ length xs →
    fold (drop (suc (i ∸ w) ∸ w) (take (suc (i ∸ w)) xs)) ⊕
    fold (drop (suc i ∸ w) (take (suc i) xs))
    ≡
    fold (drop (suc i ∸ (w + w)) (take (suc i) xs))
  window-join xs i w w≤i si≤len = begin
    fold (drop k L) ⊕ fold (drop (suc i ∸ w) P)
      ≡⟨ cong (fold (drop k L) ⊕_) (cong fold right) ⟩
    fold (drop k L) ⊕ fold S
      ≡⟨ sym (fold-++ (drop k L) S) ⟩
    fold (drop k L ++ S)
      ≡⟨ cong fold (sym dropped) ⟩
    fold (drop k P)
      ≡⟨ cong (λ n → fold (drop n P)) (sym (arith-ww w i w≤i)) ⟩
    fold (drop (suc i ∸ (w + w)) P) ∎
    where
    open ≡-Reasoning
    e = i ∸ w
    P = take (suc i) xs
    L = take (suc e) xs
    k = suc e ∸ w
    S = drop (suc e) P
    e≤i = m∸n≤m i w
    se≤si = s≤s e≤i
    se≤len = ≤-trans se≤si si≤len
    lenL : length L ≡ suc e
    lenL = begin
      length (take (suc e) xs) ≡⟨ length-take (suc e) xs ⟩
      suc e ⊓ length xs         ≡⟨ m≤n⇒m⊓n≡m se≤len ⟩
      suc e                     ∎
    k≤L : k ≤ length L
    k≤L = subst (k ≤_) (sym lenL) (m∸n≤m (suc e) w)
    split : P ≡ L ++ S
    split = begin
      P ≡⟨ sym (take++drop≡id (suc e) P) ⟩
      take (suc e) P ++ S
        ≡⟨ cong (_++ S) (take-take (suc e) (suc i) xs se≤si) ⟩
      L ++ S ∎
    dropped : drop k P ≡ drop k L ++ S
    dropped = begin
      drop k P           ≡⟨ cong (drop k) split ⟩
      drop k (L ++ S)    ≡⟨ drop-++ k L S k≤L ⟩
      drop k L ++ S      ∎
    right : drop (suc i ∸ w) P ≡ S
    right = cong (λ n → drop n P) (suc-∸≤ w i w≤i)

  open-pow : ∀ w i → suc i ∸ (w + w) ≡ suc i ∸ (w * 2)
  open-pow w i = cong (suc i ∸_) (sym (*2≡+ w))

  hillis-nth : ∀ k (xs : List A) i → suc i ≤ length xs →
               nth (hillis k xs) i ≡ fold (drop (suc i ∸ pow2 k) (take (suc i) xs))
  hillis-nth zero xs i lt =
    trans (sym (idr (nth xs i)))
          (cong fold (sym (drop-take-1 xs i lt)))
  hillis-nth (suc k) xs i lt with pow2 k ≤? i
  ... | yes w≤i =
    let w = pow2 k in
    begin
      nth (hillis (suc k) xs) i
        ≡⟨ step-yes w (hillis k xs) i (hillis-lt k xs i lt) w≤i ⟩
      nth (hillis k xs) (i ∸ w) ⊕ nth (hillis k xs) i
        ≡⟨ cong₂ _⊕_
             (hillis-nth k xs (i ∸ w) (left-lt w≤i lt))
             (hillis-nth k xs i lt) ⟩
      fold (drop (suc (i ∸ w) ∸ w) (take (suc (i ∸ w)) xs)) ⊕
      fold (drop (suc i ∸ w) (take (suc i) xs))
        ≡⟨ window-join xs i w w≤i lt ⟩
      fold (drop (suc i ∸ (w + w)) (take (suc i) xs))
        ≡⟨ cong (λ n → fold (drop (suc i ∸ n) (take (suc i) xs))) (sym (*2≡+ w)) ⟩
      fold (drop (suc i ∸ pow2 (suc k)) (take (suc i) xs)) ∎
    where open ≡-Reasoning
  ... | no w≰i =
    let w = pow2 k
        si≤w = ≰⇒> w≰i
        both : suc i ∸ w ≡ suc i ∸ (w + w)
        both =
          trans (m≤n⇒m∸n≡0 si≤w)
                (sym (m≤n⇒m∸n≡0 (≤-trans si≤w (m≤m+n w w))))
    in begin
      nth (hillis (suc k) xs) i
        ≡⟨ step-no w (hillis k xs) i (hillis-lt k xs i lt) w≰i ⟩
      nth (hillis k xs) i
        ≡⟨ hillis-nth k xs i lt ⟩
      fold (drop (suc i ∸ w) (take (suc i) xs))
        ≡⟨ cong (λ n → fold (drop n (take (suc i) xs))) both ⟩
      fold (drop (suc i ∸ (w + w)) (take (suc i) xs))
        ≡⟨ cong (λ n → fold (drop (suc i ∸ n) (take (suc i) xs))) (sym (*2≡+ w)) ⟩
      fold (drop (suc i ∸ pow2 (suc k)) (take (suc i) xs)) ∎
    where open ≡-Reasoning

  nth-take : ∀ n (xs : List A) i → suc i ≤ n → suc i ≤ length xs → nth (take n xs) i ≡ nth xs i
  nth-take (suc n) (x ∷ xs) zero _ _ = refl
  nth-take (suc n) (x ∷ xs) (suc i) (s≤s p) (s≤s q) = nth-take n xs i p q
  nth-take zero _ _ () _
  nth-take (suc _) [] _ _ ()

  scanSeq : List A → List A
  scanSeq [] = []
  scanSeq (x ∷ xs) = (x ⊕ ε) ∷ map (x ⊕_) (scanSeq xs)

  length-scanSeq : ∀ xs → length (scanSeq xs) ≡ length xs
  length-scanSeq [] = refl
  length-scanSeq (x ∷ xs) = cong suc (trans (length-map (x ⊕_) (scanSeq xs)) (length-scanSeq xs))

  nth-map : ∀ (f : A → A) xs i → suc i ≤ length xs → nth (map f xs) i ≡ f (nth xs i)
  nth-map _ (x ∷ _) zero _ = refl
  nth-map f (_ ∷ xs) (suc i) (s≤s lt) = nth-map f xs i lt
  nth-map _ [] _ ()

  scanSeq-nth : ∀ xs i → suc i ≤ length xs → nth (scanSeq xs) i ≡ fold (take (suc i) xs)
  scanSeq-nth (x ∷ xs) zero _ = refl
  scanSeq-nth (x ∷ xs) (suc i) (s≤s lt) =
    trans (nth-map (x ⊕_) (scanSeq xs) i (subst (suc i ≤_) (sym (length-scanSeq xs)) lt))
          (cong (x ⊕_) (scanSeq-nth xs i lt))
  scanSeq-nth [] _ ()

  list-ext : ∀ xs ys → length xs ≡ length ys →
             (∀ i → suc i ≤ length xs → nth xs i ≡ nth ys i) → xs ≡ ys
  list-ext [] [] _ _ = refl
  list-ext (x ∷ xs) (y ∷ ys) eq f =
    cong₂ _∷_ (f zero (s≤s z≤n))
              (list-ext xs ys (suc-injective eq) (λ i lt → f (suc i) (s≤s lt)))
  list-ext [] (_ ∷ _) () _
  list-ext (_ ∷ _) [] () _

  under-tile : ∀ (xs : List A) i → suc i ≤ length xs → length xs ≤ tile → suc i ∸ pow2 6 ≡ 0
  under-tile xs i si≤len len≤tile =
    m≤n⇒m∸n≡0 (≤-trans si≤len (subst (length xs ≤_) tile≡ len≤tile))

  scanTile : (xs : List A) → length xs ≤ tile → List A
  scanTile xs le = take (length xs) (hillis 6 (pad xs))

  length-scanTile : ∀ xs le → length (scanTile xs le) ≡ length xs
  length-scanTile xs le = begin
    length (take (length xs) (hillis 6 (pad xs)))
      ≡⟨ length-take (length xs) (hillis 6 (pad xs)) ⟩
    length xs ⊓ length (hillis 6 (pad xs))
      ≡⟨ cong (length xs ⊓_) (length-hillis 6 (pad xs)) ⟩
    length xs ⊓ length (pad xs)
      ≡⟨ cong (length xs ⊓_) (length-pad xs le) ⟩
    length xs ⊓ tile
      ≡⟨ m≤n⇒m⊓n≡m (subst (length xs ≤_) tile≡ le) ⟩
    length xs ∎
    where open ≡-Reasoning

  scanTile-nth : ∀ (xs : List A) le i → suc i ≤ length xs →
                 nth (scanTile xs le) i ≡ fold (take (suc i) xs)
  scanTile-nth xs le i lt =
    begin
      nth (scanTile xs le) i
        ≡⟨ nth-take (length xs) (hillis 6 (pad xs)) i lt
             (subst (suc i ≤_) (sym (length-hillis 6 (pad xs)))
                    (≤-trans lt (subst (length xs ≤_) (sym (length-pad xs le)) le))) ⟩
      nth (hillis 6 (pad xs)) i
        ≡⟨ hillis-nth 6 (pad xs) i
             (subst (suc i ≤_) (sym (length-pad xs le)) (≤-trans lt le)) ⟩
      fold (drop (suc i ∸ pow2 6) (take (suc i) (pad xs)))
        ≡⟨ cong (λ n → fold (drop n (take (suc i) (pad xs)))) (under-tile xs i lt le) ⟩
      fold (take (suc i) (pad xs))
        ≡⟨ cong fold (take-++-≤ (suc i) xs (replicate (tile ∸ length xs) ε) lt) ⟩
      fold (take (suc i) xs) ∎
    where open ≡-Reasoning

  scanTile-seq : ∀ xs le → scanTile xs le ≡ scanSeq xs
  scanTile-seq xs le =
    list-ext (scanTile xs le) (scanSeq xs)
             (trans (length-scanTile xs le) (sym (length-scanSeq xs)))
             (λ i lt →
               trans (scanTile-nth xs le i (subst (suc i ≤_) (length-scanTile xs le) lt))
                     (sym (scanSeq-nth xs i (subst (suc i ≤_) (length-scanTile xs le) lt))))

  map-map : ∀ (f g : A → A) xs → map f (map g xs) ≡ map (λ z → f (g z)) xs
  map-map _ _ [] = refl
  map-map f g (x ∷ xs) = cong (f (g x) ∷_) (map-map f g xs)

  map-idr : ∀ xs → map (_⊕ ε) xs ≡ xs
  map-idr [] = refl
  map-idr (x ∷ xs) = cong₂ _∷_ (idr x) (map-idr xs)

  map-idl : ∀ xs → map (ε ⊕_) xs ≡ xs
  map-idl [] = refl
  map-idl (x ∷ xs) = cong₂ _∷_ (idl x) (map-idl xs)

  edge : ∀ x → x ⊕ ε ≡ ε ⊕ x
  edge x = trans (idr x) (sym (idl x))

  scanSeq-++ : ∀ xs ys →
    scanSeq (xs ++ ys) ≡ scanSeq xs ++ map (fold xs ⊕_) (scanSeq ys)
  scanSeq-++ [] ys = sym (map-idl (scanSeq ys))
  scanSeq-++ (x ∷ xs) ys = begin
    (x ⊕ ε) ∷ map (x ⊕_) (scanSeq (xs ++ ys))
      ≡⟨ cong ((x ⊕ ε) ∷_) (cong (map (x ⊕_)) (scanSeq-++ xs ys)) ⟩
    (x ⊕ ε) ∷ map (x ⊕_) (scanSeq xs ++ map (fold xs ⊕_) (scanSeq ys))
      ≡⟨ cong ((x ⊕ ε) ∷_) (map-++ (x ⊕_) (scanSeq xs) (map (fold xs ⊕_) (scanSeq ys))) ⟩
    (x ⊕ ε) ∷ (map (x ⊕_) (scanSeq xs) ++ map (x ⊕_) (map (fold xs ⊕_) (scanSeq ys)))
      ≡⟨ cong ((x ⊕ ε) ∷_) (cong (map (x ⊕_) (scanSeq xs) ++_)
            (map-map (x ⊕_) (fold xs ⊕_) (scanSeq ys))) ⟩
    (x ⊕ ε) ∷ (map (x ⊕_) (scanSeq xs) ++ map (λ z → x ⊕ (fold xs ⊕ z)) (scanSeq ys))
      ≡⟨ cong ((x ⊕ ε) ∷_) (cong (map (x ⊕_) (scanSeq xs) ++_)
            (ext-map (scanSeq ys))) ⟩
    scanSeq (x ∷ xs) ++ map (fold (x ∷ xs) ⊕_) (scanSeq ys) ∎
    where
    open ≡-Reasoning
    ext-map : ∀ zs → map (λ z → x ⊕ (fold xs ⊕ z)) zs ≡ map (fold (x ∷ xs) ⊕_) zs
    ext-map [] = refl
    ext-map (z ∷ zs) = cong₂ _∷_ (sym (assoc x (fold xs) z)) (ext-map zs)

  -- `++ []` is not definitional, so the nil case of scanSeq-++ names it.
  -- The cons case ends on the unfolded scanSeq cons, which is definitional.

  join : A → List (List A) → List A
  join _ [] = []
  join p (c ∷ cs) = map (p ⊕_) (scanSeq c) ++ join (p ⊕ fold c) cs

  scan-concat : ∀ cs → scanSeq (concat cs) ≡ join ε cs
  scan-concat [] = refl
  scan-concat (c ∷ cs) = begin
    scanSeq (c ++ concat cs)
      ≡⟨ scanSeq-++ c (concat cs) ⟩
    scanSeq c ++ map (fold c ⊕_) (scanSeq (concat cs))
      ≡⟨ cong (scanSeq c ++_) (cong (map (fold c ⊕_)) (scan-concat cs)) ⟩
    scanSeq c ++ map (fold c ⊕_) (join ε cs)
      ≡⟨ cong (scanSeq c ++_) (join-shift (fold c) ε cs) ⟩
    scanSeq c ++ join (fold c ⊕ ε) cs
      ≡⟨ cong (λ r → scanSeq c ++ join r cs) (edge (fold c)) ⟩
    scanSeq c ++ join (ε ⊕ fold c) cs
      ≡⟨ cong (_++ join (ε ⊕ fold c) cs) (sym (map-idl (scanSeq c))) ⟩
    map (ε ⊕_) (scanSeq c) ++ join (ε ⊕ fold c) cs ∎
    where
    open ≡-Reasoning
    -- join (p ⊕ q) distributes over the prefix p. q is ε in the use above
    -- only after idl; the lemma keeps both.
    join-shift : ∀ p q ds → map (p ⊕_) (join q ds) ≡ join (p ⊕ q) ds
    join-shift _ _ [] = refl
    join-shift p q (d ∷ ds) = begin
      map (p ⊕_) (map (q ⊕_) (scanSeq d) ++ join (q ⊕ fold d) ds)
        ≡⟨ map-++ (p ⊕_) (map (q ⊕_) (scanSeq d)) (join (q ⊕ fold d) ds) ⟩
      map (p ⊕_) (map (q ⊕_) (scanSeq d)) ++ map (p ⊕_) (join (q ⊕ fold d) ds)
        ≡⟨ cong₂ _++_ (map-map (p ⊕_) (q ⊕_) (scanSeq d)) (join-shift p (q ⊕ fold d) ds) ⟩
      map (λ z → p ⊕ (q ⊕ z)) (scanSeq d) ++ join (p ⊕ (q ⊕ fold d)) ds
        ≡⟨ cong₂ _++_ (shift-op (scanSeq d)) (cong (λ r → join r ds) (sym (assoc p q (fold d)))) ⟩
      map ((p ⊕ q) ⊕_) (scanSeq d) ++ join ((p ⊕ q) ⊕ fold d) ds ∎
      where
      open ≡-Reasoning
      shift-op : ∀ zs → map (λ z → p ⊕ (q ⊕ z)) zs ≡ map ((p ⊕ q) ⊕_) zs
      shift-op [] = refl
      shift-op (z ∷ zs) = cong₂ _∷_ (sym (assoc p q z)) (shift-op zs)

  prefs : A → List (List A) → List A
  prefs _ [] = []
  prefs p (c ∷ cs) = p ∷ prefs (p ⊕ fold c) cs

  length-prefs : ∀ p cs → length (prefs p cs) ≡ length cs
  length-prefs _ [] = refl
  length-prefs p (c ∷ cs) = cong suc (length-prefs (p ⊕ fold c) cs)

  shift : List A → List (List A) → List A
  shift [] _ = []
  shift (_ ∷ _) [] = []
  shift (p ∷ ps) (c ∷ cs) = map (p ⊕_) c ++ shift ps cs

  shift-prefs : ∀ p cs → shift (prefs p cs) (map scanSeq cs) ≡ join p cs
  shift-prefs _ [] = refl
  shift-prefs p (c ∷ cs) =
    cong (map (p ⊕_) (scanSeq c) ++_) (shift-prefs (p ⊕ fold c) cs)

  butLast : ∀ {B : Set} → List B → List B
  butLast [] = []
  butLast (_ ∷ []) = []
  butLast (x ∷ y ∷ xs) = x ∷ butLast (y ∷ xs)

  -- Exclusive prefix of an inclusive scan: ε in front, drop the last sum.
  exclusive : List A → List A
  exclusive xs = ε ∷ butLast xs

  butLast-map : ∀ {B : Set} (f : B → A) (xs : List B) →
                butLast (map f xs) ≡ map f (butLast xs)
  butLast-map _ [] = refl
  butLast-map _ (_ ∷ []) = refl
  butLast-map f (x ∷ y ∷ xs) = cong (f x ∷_) (butLast-map f (y ∷ xs))

  -- Pushing a left factor through `prefs` is associativity at each tile sum.
  prefs-map : ∀ p q cs → prefs (p ⊕ q) cs ≡ map (p ⊕_) (prefs q cs)
  prefs-map _ _ [] = refl
  prefs-map p q (c ∷ cs) = begin
    (p ⊕ q) ∷ prefs ((p ⊕ q) ⊕ fold c) cs
      ≡⟨ cong ((p ⊕ q) ∷_) (cong (λ r → prefs r cs) (assoc p q (fold c))) ⟩
    (p ⊕ q) ∷ prefs (p ⊕ (q ⊕ fold c)) cs
      ≡⟨ cong ((p ⊕ q) ∷_) (prefs-map p (q ⊕ fold c) cs) ⟩
    (p ⊕ q) ∷ map (p ⊕_) (prefs (q ⊕ fold c) cs) ∎
    where open ≡-Reasoning

  -- Dropping the last tile sum of an inclusive scan of the folds leaves
  -- `prefs` of the first sum. The head identity slides by associativity.
  heads : ∀ s t → (s ⊕ ε) ⊕ t ≡ s ⊕ (t ⊕ ε)
  heads s t =
    trans (assoc s ε t)
          (trans (cong (s ⊕_) (idl t)) (sym (cong (s ⊕_) (idr t))))

  but≡ : ∀ c cs → butLast (scanSeq (map fold (c ∷ cs))) ≡ prefs (fold c ⊕ ε) cs
  but≡ _ [] = refl
  but≡ c (d ∷ cs) = begin
    (s ⊕ ε) ∷ butLast (map (s ⊕_) rest)
      ≡⟨ cong ((s ⊕ ε) ∷_) (butLast-map (s ⊕_) rest) ⟩
    (s ⊕ ε) ∷ map (s ⊕_) (butLast rest)
      ≡⟨ cong ((s ⊕ ε) ∷_) (cong (map (s ⊕_)) (but≡ d cs)) ⟩
    (s ⊕ ε) ∷ map (s ⊕_) (prefs (t ⊕ ε) cs)
      ≡⟨ cong ((s ⊕ ε) ∷_) (sym (prefs-map s (t ⊕ ε) cs)) ⟩
    (s ⊕ ε) ∷ prefs (s ⊕ (t ⊕ ε)) cs
      ≡⟨ cong ((s ⊕ ε) ∷_) (cong (λ r → prefs r cs) (sym (heads s t))) ⟩
    (s ⊕ ε) ∷ prefs ((s ⊕ ε) ⊕ t) cs ∎
    where
    open ≡-Reasoning
    s = fold c
    t = fold d
    rest = scanSeq (map fold (d ∷ cs))

  -- Add the exclusive prefix of the tile sums onto each tile scan.
  addBack : List A → List (List A) → List A
  addBack prefixes tiles = shift (exclusive prefixes) tiles

  addBack-join : ∀ cs →
    addBack (scanSeq (map fold cs)) (map scanSeq cs) ≡ join ε cs
  addBack-join [] = refl
  addBack-join (c ∷ cs) = begin
    map (ε ⊕_) (scanSeq c) ++
      shift (butLast (scanSeq (map fold (c ∷ cs)))) (map scanSeq cs)
      ≡⟨ cong (map (ε ⊕_) (scanSeq c) ++_)
            (cong (λ ps → shift ps (map scanSeq cs)) (but≡ c cs)) ⟩
    map (ε ⊕_) (scanSeq c) ++ shift (prefs (fold c ⊕ ε) cs) (map scanSeq cs)
      ≡⟨ cong (map (ε ⊕_) (scanSeq c) ++_) (shift-prefs (fold c ⊕ ε) cs) ⟩
    map (ε ⊕_) (scanSeq c) ++ join (fold c ⊕ ε) cs
      ≡⟨ cong (λ r → map (ε ⊕_) (scanSeq c) ++ join r cs) (edge (fold c)) ⟩
    map (ε ⊕_) (scanSeq c) ++ join (ε ⊕ fold c) cs ∎
    where open ≡-Reasoning

  mapTiles : ∀ cs → All (λ c → length c ≤ tile) cs → List (List A)
  mapTiles [] All.[] = []
  mapTiles (c ∷ cs) (p All.∷ ps) = scanTile c p ∷ mapTiles cs ps

  mapTiles-seq : ∀ cs ps → mapTiles cs ps ≡ map scanSeq cs
  mapTiles-seq [] All.[] = refl
  mapTiles-seq (c ∷ cs) (p All.∷ ps) =
    cong₂ _∷_ (scanTile-seq c p) (mapTiles-seq cs ps)

  -- Fuel is the length. Each pass replaces the list by one sum per tile,
  -- and `shrink` puts that shorter list under the predecessor.
  scanGo : (b : ℕ) → (xs : List A) → length xs ≤ b → List A
  scanGo zero [] _ = []
  scanGo zero (_ ∷ _) ()
  scanGo (suc b) xs le with length xs ≤? tile
  ... | yes short = scanTile xs short
  ... | no big =
    addBack
      (scanGo b (map fold (chunks xs))
         (subst (_≤ b) (sym (length-map fold (chunks xs)))
            (shrink xs b (≰⇒> big) le)))
      (mapTiles (chunks xs) (all-short tile [] xs ≤-refl))

  scanGo-seq : ∀ b xs le → scanGo b xs le ≡ scanSeq xs
  scanGo-seq zero [] _ = refl
  scanGo-seq zero (_ ∷ _) ()
  scanGo-seq (suc b) xs le with length xs ≤? tile
  ... | yes short = scanTile-seq xs short
  ... | no big = begin
    addBack (scanGo b sums bound) (mapTiles cs ps)
      ≡⟨ cong (λ p → addBack p (mapTiles cs ps)) (scanGo-seq b sums bound) ⟩
    addBack (scanSeq sums) (mapTiles cs ps)
      ≡⟨ cong (addBack (scanSeq sums)) (mapTiles-seq cs ps) ⟩
    addBack (scanSeq (map fold cs)) (map scanSeq cs)
      ≡⟨ addBack-join cs ⟩
    join ε cs
      ≡⟨ sym (scan-concat cs) ⟩
    scanSeq (concat cs)
      ≡⟨ cong scanSeq (concat-chunks xs) ⟩
    scanSeq xs ∎
    where
    open ≡-Reasoning
    cs = chunks xs
    ps = all-short tile [] xs ≤-refl
    sums = map fold cs
    bound = subst (_≤ b) (sym (length-map fold cs)) (shrink xs b (≰⇒> big) le)

  scanSch : List A → List A
  scanSch xs = scanGo (length xs) xs ≤-refl

  scan-fold : ∀ xs → scanSch xs ≡ scanSeq xs
  scan-fold xs = scanGo-seq (length xs) xs ≤-refl

  scan-length : ∀ xs → length (scanSch xs) ≡ length xs
  scan-length xs = trans (cong length (scan-fold xs)) (length-scanSeq xs)
