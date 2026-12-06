------------------------------------------------------------------------
-- Footprint runs over the buffer heap.
--
-- A program is a list of actions. `rd`, `wr`, `alc`, and `fre` are the
-- physical steps. `spl`, `jn`, and `drp` are ghost steps: `exec` skips
-- them, and `erase` deletes them. The dynamic machine does not read
-- permission tokens. Authorization is the relation `Auth`. An action
-- list with no `Auth` derivation is rejected even when `exec` would
-- still move the heap.
--
-- Shares live in two maps. `p` is the local map. `held` is the
-- complementary map: the reader shares that `spl` moved out of `p`.
-- `jn` moves a complementary share back. Neither step forges a share.
-- `spl-no-gain` and `jn-no-gain` say the two maps add to the same total
-- at the address they touch. Drop is `Drop` from `Muro.Own.Perm`. It
-- applies only to the local map, it cannot discard a full share, and
-- `drop-preserves-write` says it cannot create a writer.
--
-- The whole `w` is a parameter of every lemma, not of the module.
-- Exclusivity assumes `0 < w`. When `w` is zero the full share and the
-- unit are the same number.
--
-- This file does not import the IR. `Muro.Own.Image` is the layer that
-- places a pure `ev` step beside these actions.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.Own.Run where

open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using
  ( +-comm; +-identityʳ; _≟_; ≤-trans; <-≤-trans; n≤1+n )
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

open import Muro.Own.Share using
  ( _·[_]_; ·-exact; ·-no-discard; nothing≢just; just-inj )
open import Muro.Own.Perm
open import Muro.Own.Heap

------------------------------------------------------------------------
-- Actions, observations, dynamic execution.
------------------------------------------------------------------------

data Act : Set where
  rd  : ℕ → ℕ → Act
  wr  : ℕ → ℕ → ℕ → Act
  alc : List ℕ → Act
  fre : ℕ → Act
  spl : ℕ → ℕ → ℕ → Act
  jn  : ℕ → ℕ → ℕ → Act
  drp : Perm → Act

data Obs : Set where
  saw       : ℕ → Obs
  wrote     : ℕ → ℕ → ℕ → Obs
  allocated : ℕ → Obs
  freed     : ℕ → Obs

andThen : ∀ {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
andThen nothing  _ = nothing
andThen (just x) f = f x

mapObs : Obs → Maybe (Heap × List Obs) → Maybe (Heap × List Obs)
mapObs _ nothing           = nothing
mapObs o (just (h , os))   = just (h , o ∷ os)

exec : List Act → Heap → Maybe (Heap × List Obs)
exec []                h = just (h , [])
exec (rd a i ∷ xs)     h = andThen (readCell a i h) (λ v → mapObs (saw v) (exec xs h))
exec (wr a i v ∷ xs)   h = andThen (writeCell a i v h) (λ h1 → mapObs (wrote a i v) (exec xs h1))
exec (alc buf ∷ xs)    h = mapObs (allocated (proj₂ (allocBuf buf h))) (exec xs (proj₁ (allocBuf buf h)))
exec (fre a ∷ xs)      h = andThen (freeCell a h) (λ h1 → mapObs (freed a) (exec xs h1))
exec (spl _ _ _ ∷ xs)  h = exec xs h
exec (jn _ _ _ ∷ xs)   h = exec xs h
exec (drp _ ∷ xs)      h = exec xs h

×-inj : ∀ {A B : Set} {a c : A} {b d : B} → (a , b) ≡ (c , d) → a ≡ c × b ≡ d
×-inj refl = refl , refl

------------------------------------------------------------------------
-- Authorization.
--
-- `Auth w held p acts held' p'` says `acts` may run from local map `p`
-- and complementary map `held`, ending at `held'` and `p'`.
-- A write or a free demands the whole local share. A read demands a
-- positive local share. Split moves `m` into `held` only where `held`
-- was empty. Join moves it back only when `held` still has it.
------------------------------------------------------------------------

data Auth (w : ℕ) : Perm → Perm → List Act → Perm → Perm → Set where
  done : ∀ {held p} →
    All≤ w held → All≤ w p →
    Auth w held p [] held p
  do-rd : ∀ {held p acts held' p' a i} →
    0 < lookup p a →
    Auth w held p acts held' p' →
    Auth w held p (rd a i ∷ acts) held' p'
  do-wr : ∀ {held p acts held' p' a i v} →
    0 < w →
    lookup p a ≡ w →
    Auth w held p acts held' p' →
    Auth w held p (wr a i v ∷ acts) held' p'
  do-alc : ∀ {held p acts held' p' buf} →
    lookup held (length p) ≡ 0 →
    Auth w held (p ++ (w ∷ [])) acts held' p' →
    Auth w held p (alc buf ∷ acts) held' p'
  do-fre : ∀ {held p acts held' p' a} →
    0 < w →
    lookup p a ≡ w →
    Auth w held (set p a 0) acts held' p' →
    Auth w held p (fre a ∷ acts) held' p'
  do-spl : ∀ {held p acts held' p' a k m} →
    lookup p a ≡ w →
    lookup held a ≡ 0 →
    k + m ≡ w →
    Auth w (set held a m) (set p a k) acts held' p' →
    Auth w held p (spl a k m ∷ acts) held' p'
  do-jn : ∀ {held p acts held' p' a k m} →
    lookup p a ≡ k →
    lookup held a ≡ m →
    k + m ≡ w →
    0 < w →
    Auth w (set held a 0) (set p a w) acts held' p' →
    Auth w held p (jn a k m ∷ acts) held' p'
  do-drp : ∀ {held p acts held' p' r} →
    Drop w p r →
    Auth w held r acts held' p' →
    Auth w held p (drp r ∷ acts) held' p'

------------------------------------------------------------------------
-- Algebra on a step: split and join do not change the sum of the two
-- maps at the address they touch.
------------------------------------------------------------------------

spl-no-gain : ∀ held p a k m →
  lookup held a ≡ 0 →
  k + m ≡ lookup p a →
  lookup (set held a m) a + lookup (set p a k) a ≡
    lookup held a + lookup p a
spl-no-gain held p a k m eqh sum rewrite eqh =
  trans (cong₂ _+_ (lookup-set-eq held a m) (lookup-set-eq p a k))
        (trans (+-comm m k) sum)

jn-no-gain : ∀ held p a w k m →
  lookup p a ≡ k →
  lookup held a ≡ m →
  k + m ≡ w →
  lookup (set held a 0) a + lookup (set p a w) a ≡
    lookup held a + lookup p a
jn-no-gain held p a w k m eqp eqh sum rewrite eqp | eqh =
  trans (cong₂ _+_ (lookup-set-eq held a 0) (lookup-set-eq p a w))
        (trans (sym sum) (+-comm k m))

------------------------------------------------------------------------
-- A write is the whole local share. A positive complementary share
-- therefore rules the write out, when the two maps compose.
------------------------------------------------------------------------

read-positive : ∀ {w held p acts held' p' a i} →
  Auth w held p (rd a i ∷ acts) held' p' →
  0 < lookup p a
read-positive (do-rd pos _) = pos

write-full : ∀ {w held p acts held' p' a i v} →
  Auth w held p (wr a i v ∷ acts) held' p' →
  lookup p a ≡ w
write-full (do-wr _ full _) = full

free-full : ∀ {w held p acts held' p' a} →
  Auth w held p (fre a ∷ acts) held' p' →
  lookup p a ≡ w
free-full (do-fre _ full _) = full

held-blocks-write : ∀ {w held p hp acts held' p' a i v} →
  0 < w →
  0 < lookup held a →
  held ⋆[ w ] p ≡ just hp →
  ¬ Auth w held p (wr a i v ∷ acts) held' p'
held-blocks-write {w = w} {held = held} {p = p} {hp = hp} {a = a} w>0 held>0 eq (do-wr _ full _) =
  not-full-if-rest {w = w} {p = p} {q = held} {r = hp} {a = a} w>0 held>0
    (trans (sym (⋆-comm w held p)) eq) full

-- Dropping local shares cannot reveal a write the original map did not have.
drop-preserves-write : ∀ {w held p r acts held' p' a i v} →
  Drop w p r →
  Auth w held r (wr a i v ∷ acts) held' p' →
  lookup p a ≡ w
drop-preserves-write {w = w} {p = p} {r = r} {a = a} d (do-wr _ full _) =
  drop-no-writer {w = w} {p = p} {q = r} {a = a} d full

------------------------------------------------------------------------
-- Read/write programs. The local map and the complementary map are
-- the same at the end as at the start: these steps do not transfer shares.
------------------------------------------------------------------------

data OnlyRW : List Act → Set where
  orw-[] : OnlyRW []
  orw-rd : ∀ {a i acts} → OnlyRW acts → OnlyRW (rd a i ∷ acts)
  orw-wr : ∀ {a i v acts} → OnlyRW acts → OnlyRW (wr a i v ∷ acts)

-- A positive local share stays positive in any defined extension.
share-pos : ∀ {w p f pf a} →
  0 < lookup p a →
  p ⋆[ w ] f ≡ just pf →
  0 < lookup pf a
share-pos {w} {p} {f} {pf} {a} pos eq =
  <-≤-trans pos
    (·-no-discard {w = w} {k = lookup p a} {m = lookup f a} {r = lookup pf a}
      (lookup-⋆ {w = w} {p = p} {q = f} {r = pf} a eq))

-- The whole local share stays the whole share when the extension composes.
frame-full : ∀ {w p f pf a} →
  0 < w →
  lookup p a ≡ w →
  p ⋆[ w ] f ≡ just pf →
  lookup pf a ≡ w
frame-full {w} {p} {f} {pf} {a} w>0 full eq =
  let comp = subst (λ z → (z ·[ w ] (lookup f a)) ≡ just (lookup pf a))
                   full (lookup-⋆ {w = w} {p = p} {q = f} {r = pf} a eq)
      rest = full-excludes {w} {p} {q = f} {r = pf} {a} w>0 full eq
  in trans (·-exact {w = w} {k = w} {m = lookup f a} {r = lookup pf a} comp)
           (trans (cong (w +_) rest) (+-identityʳ w))

-- Frame. A read/write program authorized by `p` is authorized by any
-- defined extension `p ⋆ f`. `held` is untouched.
frame : ∀ {w held p f pf acts} →
  0 < w →
  Auth w held p acts held p →
  OnlyRW acts →
  p ⋆[ w ] f ≡ just pf →
  Auth w held pf acts held pf
frame {w = w} {p = p} {f = f} {pf = pf} w>0 (done held≤ _) orw-[] eq =
  done held≤ (all≤-⋆ {w = w} {p = p} {q = f} {r = pf} eq)
frame {w = w} {p = p} {f = f} {pf = pf} w>0 (do-rd {a = a} pos later) (orw-rd orw) eq =
  do-rd (share-pos {w = w} {p = p} {f = f} {pf = pf} {a = a} pos eq)
        (frame w>0 later orw eq)
frame {w = w} {p = p} {f = f} {pf = pf} w>0 (do-wr {a = a} w>0' full later) (orw-wr orw) eq =
  do-wr w>0' (frame-full {w = w} {p = p} {f = f} {pf = pf} {a = a} w>0' full eq)
        (frame w>0 later orw eq)
frame _ (do-alc _ _) () _
frame _ (do-fre _ _ _) () _
frame _ (do-spl _ _ _ _) () _
frame _ (do-jn _ _ _ _ _) () _
frame _ (do-drp _ _) () _

------------------------------------------------------------------------
-- Cells the program does not fully own are unchanged.
------------------------------------------------------------------------

rw-stable : ∀ {w held p acts h h' os a} →
  Auth w held p acts held p →
  OnlyRW acts →
  exec acts h ≡ just (h' , os) →
  lookup p a ≢ w →
  slot h a ≡ slot h' a
rw-stable {a = a} (done _ _) orw-[] eq _ with ×-inj (just-inj eq)
... | refl , refl = refl
rw-stable {h = h} {a = a} (do-rd {acts = xs} {a = b} {i = i} _ later) (orw-rd orw) eq neq
  with readCell b i h
... | nothing = ⊥-elim (nothing≢just eq)
... | just _ with exec xs h in eeq
... | nothing = ⊥-elim (nothing≢just eq)
... | just _ with just-inj eq
... | refl = rw-stable later orw eeq neq
rw-stable {h = h} {a = a} (do-wr {acts = xs} {a = b} {i = i} {v = v} _ full later) (orw-wr orw) eq neq
  with writeCell b i v h in weq
... | nothing = ⊥-elim (nothing≢just eq)
... | just h1 with exec xs h1 in eeq
... | nothing = ⊥-elim (nothing≢just eq)
... | just _ with just-inj eq
... | refl =
  trans (sym (write-other b a i v h h1 b≢a weq))
        (rw-stable later orw eeq neq)
  where
  b≢a : b ≢ a
  b≢a refl = neq full

frame-slot : ∀ {w held p f pf acts h h' os a} →
  0 < w →
  Auth w held p acts held p →
  OnlyRW acts →
  p ⋆[ w ] f ≡ just pf →
  0 < lookup f a →
  exec acts h ≡ just (h' , os) →
  slot h a ≡ slot h' a
frame-slot {w = w} {p = p} {f = f} {pf = pf} {a = a} w>0 auth orw eq fpos run =
  rw-stable auth orw run
    (not-full-if-rest {w = w} {p = p} {q = f} {r = pf} {a = a} w>0 fpos eq)

held-slot : ∀ {w held p hp acts h h' os a} →
  0 < w →
  Auth w held p acts held p →
  OnlyRW acts →
  held ⋆[ w ] p ≡ just hp →
  0 < lookup held a →
  exec acts h ≡ just (h' , os) →
  slot h a ≡ slot h' a
held-slot {w = w} {held = held} {p = p} {hp = hp} {a = a} w>0 auth orw eq held>0 run =
  rw-stable auth orw run
    (not-full-if-rest {w = w} {p = p} {q = held} {r = hp} {a = a} w>0 held>0
      (trans (sym (⋆-comm w held p)) eq))

------------------------------------------------------------------------
-- A pre-existing cell that changes was written or freed under the
-- whole local share. Ghost steps only move the maps the cause is
-- stated under.
------------------------------------------------------------------------

data Cause (w a : ℕ) : Perm → Perm → List Act → Set where
  wr-here : ∀ {held p i v acts} →
    0 < w → lookup p a ≡ w →
    Cause w a held p (wr a i v ∷ acts)
  fre-here : ∀ {held p acts} →
    0 < w → lookup p a ≡ w →
    Cause w a held p (fre a ∷ acts)
  rd-later : ∀ {held p b i acts} →
    Cause w a held p acts →
    Cause w a held p (rd b i ∷ acts)
  wr-later : ∀ {held p b i v acts} →
    b ≢ a →
    Cause w a held p acts →
    Cause w a held p (wr b i v ∷ acts)
  fre-later : ∀ {held p b acts} →
    b ≢ a →
    Cause w a held (set p b 0) acts →
    Cause w a held p (fre b ∷ acts)
  alc-later : ∀ {held p buf acts} →
    Cause w a held (p ++ (w ∷ [])) acts →
    Cause w a held p (alc buf ∷ acts)
  spl-later : ∀ {held p b k m acts} →
    Cause w a (set held b m) (set p b k) acts →
    Cause w a held p (spl b k m ∷ acts)
  jn-later : ∀ {held p b k m acts} →
    Cause w a (set held b 0) (set p b w) acts →
    Cause w a held p (jn b k m ∷ acts)
  drp-later : ∀ {held p r acts} →
    Cause w a held r acts →
    Cause w a held p (drp r ∷ acts)

lt-suc : ∀ {i n} → i < n → i < suc n
lt-suc {n = n} i<n = ≤-trans i<n (n≤1+n n)

covered-safe : ∀ {w held p acts held' p' h h' os a} →
  Auth w held p acts held' p' →
  exec acts h ≡ just (h' , os) →
  a < length h →
  slot h a ≢ slot h' a →
  Cause w a held p acts
covered-safe (done _ _) eq _ diff with ×-inj (just-inj eq)
... | refl , refl = ⊥-elim (diff refl)
covered-safe {h = h} {a = a} (do-rd {acts = xs} {a = b} {i = i} _ later) eq a< diff
  with readCell b i h
... | nothing = ⊥-elim (nothing≢just eq)
... | just _ with exec xs h in eeq
... | nothing = ⊥-elim (nothing≢just eq)
... | just _ with just-inj eq
... | refl = rd-later (covered-safe later eeq a< diff)
covered-safe {h = h} {a = a} (do-wr {acts = xs} {a = b} {i = i} {v = v} w>0 full later) eq a< diff
  with writeCell b i v h in weq
... | nothing = ⊥-elim (nothing≢just eq)
... | just h1 with exec xs h1 in eeq
... | nothing = ⊥-elim (nothing≢just eq)
... | just _ with just-inj eq
... | refl with a ≟ b
... | yes refl = wr-here w>0 full
... | no  neq  =
  wr-later (λ z → neq (sym z))
    (covered-safe later eeq
      (subst (λ n → a < n) (sym (write-length b i v h h1 weq)) a<)
      (λ eqS → diff (trans (sym (write-other b a i v h h1 (λ z → neq (sym z)) weq)) eqS)))
covered-safe {h = h} {a = a} (do-fre {acts = xs} {a = b} w>0 full later) eq a< diff
  with freeCell b h in feq
... | nothing = ⊥-elim (nothing≢just eq)
... | just h1 with exec xs h1 in eeq
... | nothing = ⊥-elim (nothing≢just eq)
... | just _ with just-inj eq
... | refl with a ≟ b
... | yes refl = fre-here w>0 full
... | no  neq  =
  fre-later (λ z → neq (sym z))
    (covered-safe later eeq
      (subst (λ n → a < n) (sym (free-length b h h1 feq)) a<)
      (λ eqS → diff (trans (sym (free-other b a h h1 (λ z → neq (sym z)) feq)) eqS)))
covered-safe {h = h} {a = a} (do-alc {acts = xs} {buf = buf} _ later) eq a< diff
  with exec xs (proj₁ (allocBuf buf h)) in eeq
... | nothing = ⊥-elim (nothing≢just eq)
... | just _ with just-inj eq
... | refl =
  alc-later
    (covered-safe later eeq
      (subst (λ n → a < n) (sym (alloc-longer buf h)) (lt-suc a<))
      (λ eqS → diff (trans (sym (alloc-old buf h a a<)) eqS)))
covered-safe (do-spl _ _ _ later) eq a< diff =
  spl-later (covered-safe later eq a< diff)
covered-safe (do-jn _ _ _ _ later) eq a< diff =
  jn-later (covered-safe later eq a< diff)
covered-safe (do-drp _ later) eq a< diff =
  drp-later (covered-safe later eq a< diff)

------------------------------------------------------------------------
-- Erasure. Ghost steps contribute neither a heap update nor an
-- observation. Erasing them does not add a write.
------------------------------------------------------------------------

erase : List Act → List Act
erase []               = []
erase (rd a i ∷ xs)    = rd a i ∷ erase xs
erase (wr a i v ∷ xs)  = wr a i v ∷ erase xs
erase (alc buf ∷ xs)   = alc buf ∷ erase xs
erase (fre a ∷ xs)     = fre a ∷ erase xs
erase (spl _ _ _ ∷ xs) = erase xs
erase (jn _ _ _ ∷ xs)  = erase xs
erase (drp _ ∷ xs)     = erase xs

erase-exec : ∀ acts h → exec acts h ≡ exec (erase acts) h
erase-exec [] h = refl
erase-exec (rd a i ∷ xs) h with readCell a i h
... | nothing = refl
... | just _ rewrite erase-exec xs h = refl
erase-exec (wr a i v ∷ xs) h with writeCell a i v h
... | nothing = refl
... | just h1 rewrite erase-exec xs h1 = refl
erase-exec (alc buf ∷ xs) h rewrite erase-exec xs (proj₁ (allocBuf buf h)) = refl
erase-exec (fre a ∷ xs) h with freeCell a h
... | nothing = refl
... | just h1 rewrite erase-exec xs h1 = refl
erase-exec (spl _ _ _ ∷ xs) h = erase-exec xs h
erase-exec (jn _ _ _ ∷ xs) h = erase-exec xs h
erase-exec (drp _ ∷ xs) h = erase-exec xs h

data Writes (a : ℕ) : List Act → Set where
  wr-now   : ∀ {i v xs} → Writes a (wr a i v ∷ xs)
  wr-rest  : ∀ {x xs} → Writes a xs → Writes a (x ∷ xs)

erase-writes : ∀ acts a → Writes a (erase acts) → Writes a acts
erase-writes [] a ()
erase-writes (rd _ _ ∷ xs) a (wr-rest w) = wr-rest (erase-writes xs a w)
erase-writes (wr _ _ _ ∷ xs) a wr-now = wr-now
erase-writes (wr _ _ _ ∷ xs) a (wr-rest w) = wr-rest (erase-writes xs a w)
erase-writes (alc _ ∷ xs) a (wr-rest w) = wr-rest (erase-writes xs a w)
erase-writes (fre _ ∷ xs) a (wr-rest w) = wr-rest (erase-writes xs a w)
erase-writes (spl _ _ _ ∷ xs) a w = wr-rest (erase-writes xs a w)
erase-writes (jn _ _ _ ∷ xs) a w = wr-rest (erase-writes xs a w)
erase-writes (drp _ ∷ xs) a w = wr-rest (erase-writes xs a w)
