------------------------------------------------------------------------
-- A write while a reader share is live is rejected. The same write is
-- accepted after that share is joined back.
--
-- The whole is 2. Address 0 starts as the full local share. `spl`
-- moves one half into the complementary map, which is the live reader.
-- `wr` under that half has no `Auth` derivation. `jn` requires the
-- complementary half to still be there and restores the full local
-- share. `wr` is then authorized, and `exec` stores 7 in the cell.
--
-- `exec` does not consult tokens. The rejection is the missing `Auth`
-- derivation. Erasing the ghost steps leaves the physical write, and
-- the heap result is the same.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.Own.Example where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (suc-injective)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl)
open import Relation.Nullary.Negation.Core using (¬_)

open import Muro.Own.Share using (Drop1; lose; keep)
open import Muro.Own.Perm using (Perm; lookup; All≤; Drop; _⋆[_]_ ; drop-keeps-full; drop-no-writer)
open import Muro.Own.Heap using (Heap; Slot; live)
open import Muro.Own.Run

z≢s : ∀ {n} → 0 ≡ suc n → ⊥
z≢s ()

1≢2 : 1 ≡ 2 → ⊥
1≢2 eq = z≢s (suc-injective eq)

------------------------------------------------------------------------
-- The two halves compose to the whole. The whole does not compose
-- with a leftover half.
------------------------------------------------------------------------

halves : (1 ∷ []) ⋆[ 2 ] (1 ∷ []) ≡ just (2 ∷ [])
halves = refl

blocked : (2 ∷ []) ⋆[ 2 ] (1 ∷ []) ≡ nothing
blocked = refl

------------------------------------------------------------------------
-- Maps used by the derivation. `held1` is the live reader.
------------------------------------------------------------------------

held0 : Perm
held0 = 0 ∷ []

full : Perm
full = 2 ∷ []

half : Perm
half = 1 ∷ []

all0 : All≤ 2 held0
all0 zero    = z≤n
all0 (suc _) = z≤n

all2 : All≤ 2 full
all2 zero    = s≤s (s≤s z≤n)
all2 (suc _) = z≤n

------------------------------------------------------------------------
-- Write from the full share.
------------------------------------------------------------------------

accepted : Auth 2 held0 full (wr 0 0 7 ∷ []) held0 full
accepted = do-wr (s≤s z≤n) refl (done all0 all2)

------------------------------------------------------------------------
-- After the split, the local map is a half and the reader is live.
-- The write has no derivation. Joining the reader back is `rejoined`,
-- and the write is the same `accepted` derivation.
------------------------------------------------------------------------

rejected : ∀ {held' p'} → ¬ Auth 2 half half (wr 0 0 7 ∷ []) held' p'
rejected (do-wr _ eq _) = 1≢2 eq

split-then-write : ∀ {held' p'} →
  ¬ Auth 2 held0 full (spl 0 1 1 ∷ wr 0 0 7 ∷ []) held' p'
split-then-write (do-spl refl refl refl later) = rejected later

rejoined : Auth 2 held0 full (spl 0 1 1 ∷ jn 0 1 1 ∷ wr 0 0 7 ∷ []) held0 full
rejoined = do-spl refl refl refl (do-jn refl refl refl (s≤s z≤n) accepted)

------------------------------------------------------------------------
-- The authorized program writes the cell. The ghost steps do not.
------------------------------------------------------------------------

buf : Heap
buf = live (0 ∷ []) ∷ []

runs : exec (spl 0 1 1 ∷ jn 0 1 1 ∷ wr 0 0 7 ∷ []) buf
     ≡ just (live (7 ∷ []) ∷ [] , wrote 0 0 7 ∷ [])
runs = refl

erased-write : erase (spl 0 1 1 ∷ jn 0 1 1 ∷ wr 0 0 7 ∷ []) ≡ wr 0 0 7 ∷ []
erased-write = refl

same-run : exec (spl 0 1 1 ∷ jn 0 1 1 ∷ wr 0 0 7 ∷ []) buf
         ≡ exec (erase (spl 0 1 1 ∷ jn 0 1 1 ∷ wr 0 0 7 ∷ [])) buf
same-run = erase-exec (spl 0 1 1 ∷ jn 0 1 1 ∷ wr 0 0 7 ∷ []) buf

-- Erasing the rejected program does not give it an `Auth` derivation.
still-rejected : ∀ {held' p'} → ¬ Auth 2 half half (erase (wr 0 0 7 ∷ [])) held' p'
still-rejected = rejected

------------------------------------------------------------------------
-- Drop throws away the local half. It does not produce a writer, and
-- a full local share cannot be dropped below the whole.
------------------------------------------------------------------------

drop-half : Drop 2 half (0 ∷ [])
drop-half zero    = lose (s≤s (s≤s z≤n)) z≤n
drop-half (suc _) = keep

half-drop-no-writer : lookup (0 ∷ []) 0 ≡ 2 → lookup half 0 ≡ 2
half-drop-no-writer =
  drop-no-writer {w = 2} {p = half} {q = 0 ∷ []} {a = 0} drop-half

full-survives : ∀ {q} → Drop 2 full q → lookup q 0 ≡ 2
full-survives {q} d =
  drop-keeps-full {w = 2} {p = full} {q = q} {a = 0} d refl
