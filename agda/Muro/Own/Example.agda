------------------------------------------------------------------------
-- A write while a reader share is live is refused by the machine.
-- The same write is accepted after that share is joined back.
--
-- The whole is 2. Address 0 starts as the full local share. `spl`
-- moves one half into the complementary map, which is the live reader.
-- `wr` under that half has no `Auth` derivation, and `exec` returns
-- `stop refused` of the heap it was given. `writeCell` on that same
-- heap would have stored 7. `jn` requires the complementary half to
-- still be there and restores the full local share. `wr` is then
-- authorized, and `exec` stores 7 in the cell.
--
-- Erasing the split deletes the step that moved the half. `exec` of
-- the remaining write, still started from the full share, stores 7.
-- The two heaps differ. This program has no `Auth` derivation, so it
-- is outside `erase-agrees`. Ghost steps are what the checked machine
-- reads. `exec0` would ignore the split, and that is a different
-- machine.
--
-- Dropping the local half leaves a share at address 0 that is not the
-- whole. A full local share dropped to any `q` is still full there.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.Own.Example where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (suc-injective)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (_×_; _,_; Σ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans)
open import Relation.Nullary.Negation.Core using (¬_)

open import Muro.Own.Share using (Drop1; lose; keep)
open import Muro.Own.Perm using
  ( Perm; lookup; All≤; Drop; _⋆[_]_ ; pad
  ; drop-keeps-full; drop-no-writer )
open import Muro.Own.Heap using (Heap; live; writeCell)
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
-- Maps used by the derivation. `held1` is not a name here: `half` is
-- the live reader after the split, and `held0` is the empty complement.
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

comp0 : Comp 2 held0 full
comp0 = full , refl

accepted : Auth 2 held0 full (wr 0 0 7 ∷ []) held0 full
accepted = do-wr (s≤s z≤n) refl (done all0 all2 comp0)

-- The complementary share of that write is empty.
accepted-clear : lookup held0 0 ≡ 0
accepted-clear = auth-write-clear accepted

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
-- The machine. A live cell, a half-share write that would have stored
-- 7, and the refusal that leaves the cell alone.
------------------------------------------------------------------------

buf : Heap
buf = live (0 ∷ []) ∷ []

would-write : writeCell 0 0 7 buf ≡ just (live (7 ∷ []) ∷ [])
would-write = refl

half-write-refused : exec 2 (wr 0 0 7 ∷ []) half half buf ≡ stop refused buf
half-write-refused = refl

half-write-class :
  exec 2 (wr 0 0 7 ∷ []) half half buf ≡ stop refused buf
half-write-class =
  unauth-exec {w = 2} {held = half} {p = half} {a = 0} {i = 0} {v = 7} {h = buf}
    would-write (λ { (_ , eq) → 1≢2 eq })

-- The split moves the half, and the following write is refused.
-- The heap is the one the machine started with.
split-write-refused :
  exec 2 (spl 0 1 1 ∷ wr 0 0 7 ∷ []) held0 full buf ≡ stop refused buf
split-write-refused = refl

-- Joining the half back authorizes the write. The cell becomes 7.
runs : exec 2 (spl 0 1 1 ∷ jn 0 1 1 ∷ wr 0 0 7 ∷ []) held0 full buf
     ≡ done held0 full (live (7 ∷ []) ∷ []) (wrote 0 0 7 ∷ [])
runs = refl

-- The same derivation, on the same heap, agrees with the erased machine.
erase-agrees-rejoined :
  Agree0
    (exec 2 (spl 0 1 1 ∷ jn 0 1 1 ∷ wr 0 0 7 ∷ []) held0 full buf)
    (exec0 (spl 0 1 1 ∷ jn 0 1 1 ∷ wr 0 0 7 ∷ []) buf)
erase-agrees-rejoined = erase-agrees rejoined buf

------------------------------------------------------------------------
-- Erasing the split leaves a write that still starts from the full
-- share, so the checked machine performs it. The heaps do not agree.
-- `split-then-write` says this program has no `Auth` derivation.
-- `erase-agrees` does not apply to it. The ownership check is what
-- stops the write.
------------------------------------------------------------------------

erased-write : erase (spl 0 1 1 ∷ wr 0 0 7 ∷ []) ≡ wr 0 0 7 ∷ []
erased-write = refl

erased-performs :
  exec 2 (erase (spl 0 1 1 ∷ wr 0 0 7 ∷ [])) held0 full buf
  ≡ done held0 full (live (7 ∷ []) ∷ []) (wrote 0 0 7 ∷ [])
erased-performs = refl

erase-changes-heap :
  exec 2 (spl 0 1 1 ∷ wr 0 0 7 ∷ []) held0 full buf
  ≢ exec 2 (erase (spl 0 1 1 ∷ wr 0 0 7 ∷ [])) held0 full buf
erase-changes-heap eq =
  stop≢done (trans (trans (sym split-write-refused) eq) erased-performs)

-- Erasing the rejected program does not give it an `Auth` derivation.
still-rejected : ∀ {held' p'} →
  ¬ Auth 2 half half (erase (wr 0 0 7 ∷ [])) held' p'
still-rejected = rejected

------------------------------------------------------------------------
-- A suffix share at address 1, which this program does not touch.
-- `pad 1` is a zero at address 0 and then the suffix. The join and the
-- split are at address 0, where that frame holds 0.
------------------------------------------------------------------------

suf≤ : All≤ 2 (1 ∷ [])
suf≤ zero    = s≤s z≤n
suf≤ (suc _) = z≤n

suffix-composite : full ⋆[ 2 ] pad 1 (1 ∷ []) ≡ just (2 ∷ 1 ∷ [])
suffix-composite = refl

suffix-held : held0 ⋆[ 2 ] (full ++ (1 ∷ [])) ≡ just (2 ∷ 1 ∷ [])
suffix-held = refl

outside-one :
  lookup (2 ∷ 1 ∷ []) 1 ≡ lookup (pad 1 (1 ∷ [])) 1
outside-one =
  frame-outside {w = 2} {p = full} {f = pad 1 (1 ∷ [])}
    {pf = 2 ∷ 1 ∷ []} {a = 1} refl refl

suffix-instance :
  Σ (List Act × Perm) (λ (acts' , pf') →
    full ⋆[ 2 ] pad 1 (1 ∷ []) ≡ just pf' ×
    SamePhys (spl 0 1 1 ∷ jn 0 1 1 ∷ wr 0 0 7 ∷ []) acts' ×
    Auth 2 held0 (full ++ (1 ∷ [])) acts' held0 pf')
suffix-instance =
  frame-suffix rejoined suf≤ suffix-held
    (disj-spl (disj-jn refl (disj-wr disj-[])))

------------------------------------------------------------------------
-- Drop throws away the local half. The share that remains at address 0
-- is not the whole, so it is not a writer. A full local share cannot
-- be dropped below the whole.
------------------------------------------------------------------------

drop-half : Drop 2 half (0 ∷ [])
drop-half zero    = lose (s≤s (s≤s z≤n)) (s≤s z≤n)
drop-half (suc _) = keep

drop-half-not-full : ∀ {q} → Drop 2 half q → lookup q 0 ≢ 2
drop-half-not-full {q} d eq =
  1≢2 (drop-no-writer {w = 2} {p = half} {q = q} {a = 0} d eq)

half-dropped-not-writable : lookup (0 ∷ []) 0 ≢ 2
half-dropped-not-writable = drop-half-not-full {q = 0 ∷ []} drop-half

dropped-write-refused :
  exec 2 (drp (0 ∷ []) ∷ wr 0 0 7 ∷ []) held0 half buf ≡ stop refused buf
dropped-write-refused = refl

full-survives : ∀ {q} → Drop 2 full q → lookup q 0 ≡ 2
full-survives {q} d =
  drop-keeps-full {w = 2} {p = full} {q = q} {a = 0} d refl
