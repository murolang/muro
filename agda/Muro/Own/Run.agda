------------------------------------------------------------------------
-- Footprint runs over the buffer heap.
--
-- `exec` is the machine. It threads the whole `w`, the complementary
-- map `held`, the local map `p`, and the heap. A write or a free whose
-- local share is not the whole stops with `refused` and returns the
-- heap it was given. A read of an empty local share, a split or a join
-- whose shares do not match, a drop that is not `Drop`, and an
-- allocation into a share that is already held, stop the same way.
-- `missing` is a heap failure: the cell is not live, the index is out
-- of range, or the allocation address is not the old length. That stop
-- also returns the heap it was given. Ghost steps (`spl`, `jn`, `drp`)
-- are checked. They move maps and do not change the heap.
--
-- `safe` says an `Auth` program never stops with `refused`. It finishes
-- at the maps `Auth` names, or it stops with `missing`. The accepted
-- class is read, write, alloc, free, split, join, and drop.
-- `unauth-write` is the stuck case: a live in-range cell whose local
-- share is not the whole is `halt refused` of the starting heap.
--
-- `frame` extends an authorized program by any disjoint frame map `f`
-- with `p ⋆[ w ] f` defined. `Disj` records where that is possible.
-- A join or an allocation at `a` needs `lookup f a ≡ 0`: the framed
-- action would not be the same join, the whole share does not compose
-- with a positive frame share, and an allocation there would replace a
-- framed cell. A strict drop at `a` needs `lookup p a + lookup f a < w`:
-- `Drop1` cannot lose part of a full share, so a frame that completes a
-- partial share to the whole cannot be dropped. Reads, writes, and
-- frees need no extra fact, because a full local share already forces
-- `lookup f a ≡ 0` (`owned-excludes`). The framed drop is `drp` of the
-- composite residual, so `SamePhys` allows the two residual maps to
-- differ. `held` is not extended.
--
-- `frame-slot` says a successful or partial run leaves a cell where `f`
-- holds a positive share unchanged, for the same class and the same
-- `Disj`. `frame-suffix` is the frame whose map is a zero prefix as long
-- as `p` followed by an arbitrary suffix. `frame-outside` says an
-- address the local map does not own is held by the frame in the
-- composite. `frame-rw` is the read/write corollary: the maps are
-- unchanged, and any composable `f` is allowed, with no extra premise.
--
-- `covered-safe` says a pre-existing cell whose slot changes along
-- `exec` was written or freed under the whole local share.
--
-- `exec0` is the erased machine. It does not read a share or a map,
-- and it has no `refused` stop. `step0` performs `readCell`,
-- `writeCell`, `allocBuf`, and `freeCell`. A ghost step (`spl`, `jn`,
-- `drp`) is a heap no-op. A heap failure is still `missing` and
-- returns the heap the step was given. `erase-agrees` says that every
-- `Auth` derivation, on every starting heap, makes `exec` and `exec0`
-- agree on the stop or the finish, the heap, and the observations.
-- The maps stay on the checked result. The proof is the same reason
-- as `safe`: the `refused` branch is empty, so the residual footprint
-- step is the step `exec0` takes. The class is the whole of `Auth`.
--
-- `erase` still deletes ghost steps, and `erase-writes` says erasure
-- does not invent a write. `erase-id` is the identity on programs with
-- no ghost step. Deleting those steps and running `exec` on what
-- remains is not heap-equivalent. `erase-changes-heap` in
-- `Muro.Own.Example` is an unauthorized program: the split has no
-- `Auth` derivation, and removing it turns a `refused` stop into a
-- write that stores 7. That pair is outside `erase-agrees`.
--
-- The whole `w` is a parameter of every lemma, not of the module.
-- When `w` is zero the full share and the unit are the same number.
-- `owned-excludes` covers that case. Exclusivity of a positive reader
-- still assumes `0 < w`.
--
-- This file does not import the IR. `Muro.Own.Image` places a pure
-- `ev` step beside these actions.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.Own.Run where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using
  ( +-comm; +-identityʳ; +-identityˡ
  ; _≟_; _<?_; _≤?_
  ; ≤-refl; ≤-trans; <⇒≤; <-≤-trans
  ; n≤1+n; m≤m+n
  ; n≤0⇒n≡0; n>0⇒n≢0; ≮⇒≥
  ; +-mono-≤
  )
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

open import Muro.Own.Share using
  ( _·[_]_
  ; ·-exact; ·-bound; ·-no-discard
  ; nothing≢just; just-inj
  ; Drop1; keep; lose
  ; drop1-≤; drop1-strict-<; drop1-src-≤
  )
open import Muro.Own.Perm
open import Muro.Own.Heap

------------------------------------------------------------------------
-- Actions and observations.
------------------------------------------------------------------------

data Act : Set where
  rd  : ℕ → ℕ → Act
  wr  : ℕ → ℕ → ℕ → Act
  alc : ℕ → List ℕ → Act
  fre : ℕ → Act
  spl : ℕ → ℕ → ℕ → Act
  jn  : ℕ → ℕ → ℕ → Act
  drp : Perm → Act

data Obs : Set where
  saw       : ℕ → Obs
  wrote     : ℕ → ℕ → ℕ → Obs
  allocated : ℕ → Obs
  freed     : ℕ → Obs

------------------------------------------------------------------------
-- One step. `refused` is an ownership stop. `missing` is a heap stop.
-- Both carry the heap that was passed in, before any update.
------------------------------------------------------------------------

data StopWhy : Set where
  refused : StopWhy
  missing : StopWhy

data One : Set where
  halt : StopWhy → Heap → One
  go   : Perm → Perm → Heap → Maybe Obs → One

data Out : Set where
  stop : StopWhy → Heap → Out
  done : Perm → Perm → Heap → List Obs → Out

writable? : ∀ w p a → Dec (0 < w × lookup p a ≡ w)
writable? w p a with 0 <? w
... | no ¬w = no (λ { (pos , _) → ¬w pos })
... | yes w>0 with lookup p a ≟ w
... | yes eq = yes (w>0 , eq)
... | no ¬eq = no (λ { (_ , eq) → ¬eq eq })

fresh? : ∀ held p a → Dec (lookup p a ≡ 0 × lookup held a ≡ 0)
fresh? held p a with lookup p a ≟ 0
... | no ¬p = no (λ { (eq , _) → ¬p eq })
... | yes eqp with lookup held a ≟ 0
... | no ¬h = no (λ { (_ , eq) → ¬h eq })
... | yes eqh = yes (eqp , eqh)

split? : ∀ w held p a k m →
  Dec (lookup p a ≡ w × lookup held a ≡ 0 × k + m ≡ w)
split? w held p a k m with lookup p a ≟ w
... | no ¬p = no (λ { (eq , _) → ¬p eq })
... | yes eqp with lookup held a ≟ 0
... | no ¬h = no (λ { (_ , eq , _) → ¬h eq })
... | yes eqh with (k + m) ≟ w
... | no ¬s = no (λ { (_ , _ , eq) → ¬s eq })
... | yes eqs = yes (eqp , eqh , eqs)

join? : ∀ w held p a k m →
  Dec (lookup p a ≡ k × lookup held a ≡ m × k + m ≡ w × 0 < w)
join? w held p a k m with lookup p a ≟ k
... | no ¬p = no (λ { (eq , _) → ¬p eq })
... | yes eqp with lookup held a ≟ m
... | no ¬h = no (λ { (_ , eq , _) → ¬h eq })
... | yes eqh with (k + m) ≟ w
... | no ¬s = no (λ { (_ , _ , eq , _) → ¬s eq })
... | yes eqs with 0 <? w
... | no ¬w = no (λ { (_ , _ , _ , pos) → ¬w pos })
... | yes pos = yes (eqp , eqh , eqs , pos)

drop1? : ∀ w k q → Dec (Drop1 w k q)
drop1? w k q with k ≟ q
... | yes refl = yes keep
... | no ¬eq with k <? w
... | no ¬< = no (λ { keep → ¬eq refl ; (lose k<w _) → ¬< k<w })
... | yes k<w with q ≤? k
... | yes q≤k = yes (lose k<w q≤k)
... | no ¬≤ = no (λ { keep → ¬eq refl ; (lose _ q≤k) → ¬≤ q≤k })

-- Both lists are finite. Past the end of either, lookup is 0, so the
-- decision is the pointwise `drop1?` up to the longer list.
dropAll? : ∀ w → (p r : Perm) → Dec (Drop w p r)
dropAll? w [] [] = yes (λ _ → keep)
dropAll? w [] (q ∷ rs) with drop1? w 0 q
... | no ¬d = no (λ d → ¬d (d zero))
... | yes d0 with dropAll? w [] rs
... | no ¬t = no (λ d → ¬t (λ a → d (suc a)))
... | yes dt = yes (λ { zero → d0 ; (suc a) → dt a })
dropAll? w (k ∷ ks) [] with drop1? w k 0
... | no ¬d = no (λ d → ¬d (d zero))
... | yes d0 with dropAll? w ks []
... | no ¬t = no (λ d → ¬t (λ a → d (suc a)))
... | yes dt = yes (λ { zero → d0 ; (suc a) → dt a })
dropAll? w (k ∷ ks) (q ∷ rs) with drop1? w k q
... | no ¬d = no (λ d → ¬d (d zero))
... | yes d0 with dropAll? w ks rs
... | no ¬t = no (λ d → ¬t (λ a → d (suc a)))
... | yes dt = yes (λ { zero → d0 ; (suc a) → dt a })

step : ℕ → Act → Perm → Perm → Heap → One
step w (rd a i) held p h with 0 <? lookup p a
... | no _ = halt refused h
... | yes _ with readCell a i h
... | nothing = halt missing h
... | just v = go held p h (just (saw v))
step w (wr a i v) held p h with writable? w p a
... | no _ = halt refused h
... | yes _ with writeCell a i v h
... | nothing = halt missing h
... | just h1 = go held p h1 (just (wrote a i v))
step w (fre a) held p h with writable? w p a
... | no _ = halt refused h
... | yes _ with freeCell a h
... | nothing = halt missing h
... | just h1 = go held (set p a 0) h1 (just (freed a))
step w (alc a buf) held p h with fresh? held p a
... | no _ = halt refused h
... | yes _ with a ≟ length h
... | no _ = halt missing h
... | yes _ =
  go held (set p a w) (proj₁ (allocBuf buf h)) (just (allocated a))
step w (spl a k m) held p h with split? w held p a k m
... | no _ = halt refused h
... | yes _ = go (set held a m) (set p a k) h nothing
step w (jn a k m) held p h with join? w held p a k m
... | no _ = halt refused h
... | yes _ = go (set held a 0) (set p a w) h nothing
step w (drp r) held p h with dropAll? w p r
... | no _ = halt refused h
... | yes _ = go held r h nothing

cons : Obs → Out → Out
cons _ (stop why h) = stop why h
cons o (done held p h os) = done held p h (o ∷ os)

exec : ℕ → List Act → Perm → Perm → Heap → Out
exec _ [] held p h = done held p h []
exec w (x ∷ xs) held p h with step w x held p h
... | halt why h' = stop why h'
... | go held' p' h' nothing = exec w xs held' p' h'
... | go held' p' h' (just o) = cons o (exec w xs held' p' h')

heapOf : Out → Heap
heapOf (stop _ h) = h
heapOf (done _ _ h _) = h

heap-cons : ∀ o out → heapOf (cons o out) ≡ heapOf out
heap-cons _ (stop _ _) = refl
heap-cons _ (done _ _ _ _) = refl

------------------------------------------------------------------------
-- Authorization. A write or a free demands the whole local share. A
-- read demands a positive local share. Split moves `m` into `held`
-- only where `held` was empty and the local share was the whole. Join
-- moves it back only when `held` still has it. Allocation names its
-- address: both maps hold 0 there, and the machine appends the buffer
-- only when that address is the old length. The local map becomes
-- `set p a w`, which is `p ++ (w ∷ [])` when `a` is `length p`.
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
  do-alc : ∀ {held p acts held' p' a buf} →
    lookup p a ≡ 0 →
    lookup held a ≡ 0 →
    Auth w held (set p a w) acts held' p' →
    Auth w held p (alc a buf ∷ acts) held' p'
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
-- An authorized program does not stop on ownership. `safe-done` is the
-- maps `Auth` already named. `safe-miss` is a heap stop.
------------------------------------------------------------------------

data Safe (held' p' : Perm) : Out → Set where
  safe-done : ∀ {h os} → Safe held' p' (done held' p' h os)
  safe-miss : ∀ {h} → Safe held' p' (stop missing h)

safe-cons : ∀ {held' p' o out} → Safe held' p' out → Safe held' p' (cons o out)
safe-cons safe-done = safe-done
safe-cons safe-miss = safe-miss

safe : ∀ {w held p acts held' p'} →
  Auth w held p acts held' p' →
  ∀ h → Safe held' p' (exec w acts held p h)
safe (done _ _) _ = safe-done
safe {w = w} {p = p} (do-rd {a = a} {i = i} pos later) h
  with 0 <? lookup p a
... | no ¬p = ⊥-elim (¬p pos)
... | yes _ with readCell a i h
... | nothing = safe-miss
... | just _ = safe-cons (safe later h)
safe {w = w} {p = p} (do-wr {a = a} {i = i} {v = v} w>0 full later) h
  with writable? w p a
... | no ¬w = ⊥-elim (¬w (w>0 , full))
... | yes _ with writeCell a i v h
... | nothing = safe-miss
... | just h1 = safe-cons (safe later h1)
safe {w = w} {held = held} {p = p}
     (do-alc {a = b} {buf = buf} zp zh later) h
  with fresh? held p b
... | no ¬f = ⊥-elim (¬f (zp , zh))
... | yes _ with b ≟ length h
... | no _ = safe-miss
... | yes _ = safe-cons (safe later (proj₁ (allocBuf buf h)))
safe {w = w} {p = p} (do-fre {a = a} w>0 full later) h
  with writable? w p a
... | no ¬w = ⊥-elim (¬w (w>0 , full))
... | yes _ with freeCell a h
... | nothing = safe-miss
... | just h1 = safe-cons (safe later h1)
safe {w = w} {held = held} {p = p}
     (do-spl {a = a} {k = k} {m = m} full eqh sum later) h
  with split? w held p a k m
... | no ¬s = ⊥-elim (¬s (full , eqh , sum))
... | yes _ = safe later h
safe {w = w} {held = held} {p = p}
     (do-jn {a = a} {k = k} {m = m} eqp eqh sum w>0 later) h
  with join? w held p a k m
... | no ¬j = ⊥-elim (¬j (eqp , eqh , sum , w>0))
... | yes _ = safe later h
safe {w = w} {p = p} (do-drp {r = r} d later) h
  with dropAll? w p r
... | no ¬d = ⊥-elim (¬d d)
... | yes _ = safe later h

------------------------------------------------------------------------
-- A live in-range write without the whole local share does not run.
-- `writeCell` would return the updated heap. `step` and `exec` return
-- `refused` and the heap they were given.
------------------------------------------------------------------------

unauth-write : ∀ {w held p a i v h h'} →
  writeCell a i v h ≡ just h' →
  ¬ (0 < w × lookup p a ≡ w) →
  step w (wr a i v) held p h ≡ halt refused h
unauth-write {w = w} {p = p} {a = a} _ ¬own with writable? w p a
... | yes own = ⊥-elim (¬own own)
... | no _ = refl

unauth-exec : ∀ {w held p a i v h h'} →
  writeCell a i v h ≡ just h' →
  ¬ (0 < w × lookup p a ≡ w) →
  exec w (wr a i v ∷ []) held p h ≡ stop refused h
unauth-exec {w = w} {p = p} {a = a} _ ¬own with writable? w p a
... | yes own = ⊥-elim (¬own own)
... | no _ = refl

unauth-free : ∀ {w held p a h h'} →
  freeCell a h ≡ just h' →
  ¬ (0 < w × lookup p a ≡ w) →
  exec w (fre a ∷ []) held p h ≡ stop refused h
unauth-free {w = w} {p = p} {a = a} _ ¬own with writable? w p a
... | yes own = ⊥-elim (¬own own)
... | no _ = refl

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

drop-preserves-write : ∀ {w held p r acts held' p' a i v} →
  Drop w p r →
  Auth w held r (wr a i v ∷ acts) held' p' →
  lookup p a ≡ w
drop-preserves-write {w = w} {p = p} {r = r} {a = a} d (do-wr _ full _) =
  drop-no-writer {w = w} {p = p} {q = r} {a = a} d full

------------------------------------------------------------------------
-- Bounds. `auth-≤` is the start. `auth-end-≤` is the end, which `done`
-- stores and every other constructor only passes on. `lift-set` reads
-- a bound on `set p a v` back onto `p`.
------------------------------------------------------------------------

lift-set : ∀ {w p a v} → All≤ w (set p a v) → lookup p a ≤ w → All≤ w p
lift-set {p = p} {a = a} {v = v} all old≤ b with a ≟ b
... | yes refl = old≤
... | no neq = subst (_≤ _) (lookup-set-neq p a b v neq) (all b)

drop-all≤ : ∀ {w p r} → Drop w p r → All≤ w r → All≤ w p
drop-all≤ d r≤ a = drop1-src-≤ (d a) (r≤ a)

auth-≤ : ∀ {w held p acts held' p'} →
  Auth w held p acts held' p' →
  All≤ w held × All≤ w p
auth-≤ (done h≤ p≤) = h≤ , p≤
auth-≤ (do-rd _ later) = auth-≤ later
auth-≤ (do-wr _ _ later) = auth-≤ later
auth-≤ {w = w} (do-fre {p = p} {a = a} _ full later) =
  let h≤ , s≤ = auth-≤ later
  in h≤ , lift-set {w = w} {p = p} {a = a} {v = 0} s≤
           (subst (_≤ w) (sym full) ≤-refl)
auth-≤ {w = w} (do-alc {p = p} {a = a} zp _ later) =
  let h≤ , s≤ = auth-≤ later
  in h≤ , lift-set {w = w} {p = p} {a = a} {v = w} s≤
           (subst (_≤ w) (sym zp) z≤n)
auth-≤ {w = w}
       (do-spl {held = held} {p = p} {a = a} {k = k} {m = m} full eqh _ later) =
  let h≤ , p≤ = auth-≤ later
  in lift-set {w = w} {p = held} {a = a} {v = m} h≤
       (subst (_≤ w) (sym eqh) z≤n)
   , lift-set {w = w} {p = p} {a = a} {v = k} p≤
       (subst (_≤ w) (sym full) ≤-refl)
auth-≤ {w = w}
       (do-jn {held = held} {p = p} {a = a} {k = k} {m = m} eqp eqh sum _ later) =
  let h≤ , p≤ = auth-≤ later
      k≤w = subst (λ n → k ≤ n) sum (m≤m+n k m)
      m≤w = subst (λ n → m ≤ n) sum
              (subst (λ n → m ≤ n) (+-comm m k) (m≤m+n m k))
  in lift-set {w = w} {p = held} {a = a} {v = 0} h≤
       (subst (_≤ w) (sym eqh) m≤w)
   , lift-set {w = w} {p = p} {a = a} {v = w} p≤
       (subst (_≤ w) (sym eqp) k≤w)
auth-≤ {w = w} (do-drp {p = p} {r = r} d later) =
  let h≤ , r≤ = auth-≤ later
  in h≤ , drop-all≤ {w = w} {p = p} {r = r} d r≤

auth-end-≤ : ∀ {w held p acts held' p'} →
  Auth w held p acts held' p' →
  All≤ w held' × All≤ w p'
auth-end-≤ (done h≤ p≤) = h≤ , p≤
auth-end-≤ (do-rd _ later) = auth-end-≤ later
auth-end-≤ (do-wr _ _ later) = auth-end-≤ later
auth-end-≤ (do-alc _ _ later) = auth-end-≤ later
auth-end-≤ (do-fre _ _ later) = auth-end-≤ later
auth-end-≤ (do-spl _ _ _ later) = auth-end-≤ later
auth-end-≤ (do-jn _ _ _ _ later) = auth-end-≤ later
auth-end-≤ (do-drp _ later) = auth-end-≤ later

------------------------------------------------------------------------
-- Read/write programs. The maps do not change.
------------------------------------------------------------------------

data OnlyRW : List Act → Set where
  orw-[] : OnlyRW []
  orw-rd : ∀ {a i acts} → OnlyRW acts → OnlyRW (rd a i ∷ acts)
  orw-wr : ∀ {a i v acts} → OnlyRW acts → OnlyRW (wr a i v ∷ acts)

onlyrw-fixed : ∀ {w held p acts held' p'} →
  Auth w held p acts held' p' →
  OnlyRW acts →
  held' ≡ held × p' ≡ p
onlyrw-fixed (done _ _) orw-[] = refl , refl
onlyrw-fixed (do-rd _ later) (orw-rd orw) = onlyrw-fixed later orw
onlyrw-fixed (do-wr _ _ later) (orw-wr orw) = onlyrw-fixed later orw
onlyrw-fixed (do-alc _ _ _) ()
onlyrw-fixed (do-fre _ _ _) ()
onlyrw-fixed (do-spl _ _ _ _) ()
onlyrw-fixed (do-jn _ _ _ _ _) ()
onlyrw-fixed (do-drp _ _) ()

------------------------------------------------------------------------
-- Where a frame map `f` may be added. The three extra premises are
-- the join, the allocation, and the strict drop. See the module header.
------------------------------------------------------------------------

data Disj (w : ℕ) (f : Perm) : Perm → Perm → List Act → Set where
  disj-[] : ∀ {held p} → Disj w f held p []
  disj-rd : ∀ {held p a i acts} →
    Disj w f held p acts →
    Disj w f held p (rd a i ∷ acts)
  disj-wr : ∀ {held p a i v acts} →
    Disj w f held p acts →
    Disj w f held p (wr a i v ∷ acts)
  disj-fre : ∀ {held p a acts} →
    Disj w f held (set p a 0) acts →
    Disj w f held p (fre a ∷ acts)
  disj-spl : ∀ {held p a k m acts} →
    Disj w f (set held a m) (set p a k) acts →
    Disj w f held p (spl a k m ∷ acts)
  disj-jn : ∀ {held p a k m acts} →
    lookup f a ≡ 0 →
    Disj w f (set held a 0) (set p a w) acts →
    Disj w f held p (jn a k m ∷ acts)
  disj-alc : ∀ {held p a buf acts} →
    lookup f a ≡ 0 →
    Disj w f held (set p a w) acts →
    Disj w f held p (alc a buf ∷ acts)
  disj-drp : ∀ {held p r acts} →
    (∀ a → lookup r a ≢ lookup p a → lookup p a + lookup f a < w) →
    Disj w f held r acts →
    Disj w f held p (drp r ∷ acts)

-- The empty frame holds 0 everywhere, so the three premises hold.
disj-empty : ∀ {w held p acts held' p'} →
  Auth w held p acts held' p' →
  Disj w [] held p acts
disj-empty (done _ _) = disj-[]
disj-empty (do-rd _ later) = disj-rd (disj-empty later)
disj-empty (do-wr _ _ later) = disj-wr (disj-empty later)
disj-empty (do-fre _ _ later) = disj-fre (disj-empty later)
disj-empty (do-spl _ _ _ later) = disj-spl (disj-empty later)
disj-empty (do-jn _ _ _ _ later) = disj-jn refl (disj-empty later)
disj-empty (do-alc _ _ later) = disj-alc refl (disj-empty later)
disj-empty {w = w} (do-drp {p = p} d later) =
  disj-drp
    (λ a neq →
      subst (λ n → n < w) (sym (+-identityʳ (lookup p a)))
        (drop1-strict-< (d a) (λ eq → neq (sym eq))))
    (disj-empty later)

-- A read/write program never joins, allocates, or drops.
disj-only : ∀ {w f held p acts} → OnlyRW acts → Disj w f held p acts
disj-only orw-[] = disj-[]
disj-only (orw-rd orw) = disj-rd (disj-only orw)
disj-only (orw-wr orw) = disj-wr (disj-only orw)

-- Physical actions agree. A drop may name a different residual map,
-- because the framed residual is the composite with `f`.
data SamePhys : List Act → List Act → Set where
  sp-[]  : SamePhys [] []
  sp-rd  : ∀ {a i xs ys} → SamePhys xs ys →
           SamePhys (rd a i ∷ xs) (rd a i ∷ ys)
  sp-wr  : ∀ {a i v xs ys} → SamePhys xs ys →
           SamePhys (wr a i v ∷ xs) (wr a i v ∷ ys)
  sp-alc : ∀ {a buf xs ys} → SamePhys xs ys →
           SamePhys (alc a buf ∷ xs) (alc a buf ∷ ys)
  sp-fre : ∀ {a xs ys} → SamePhys xs ys →
           SamePhys (fre a ∷ xs) (fre a ∷ ys)
  sp-spl : ∀ {a k m xs ys} → SamePhys xs ys →
           SamePhys (spl a k m ∷ xs) (spl a k m ∷ ys)
  sp-jn  : ∀ {a k m xs ys} → SamePhys xs ys →
           SamePhys (jn a k m ∷ xs) (jn a k m ∷ ys)
  sp-drp : ∀ {r r' xs ys} → SamePhys xs ys →
           SamePhys (drp r ∷ xs) (drp r' ∷ ys)

same-only : ∀ {xs ys} → OnlyRW xs → SamePhys xs ys → xs ≡ ys
same-only orw-[] sp-[] = refl
same-only (orw-rd orw) (sp-rd sp) = cong (_ ∷_) (same-only orw sp)
same-only (orw-wr orw) (sp-wr sp) = cong (_ ∷_) (same-only orw sp)

------------------------------------------------------------------------
-- Composition with a frame.
------------------------------------------------------------------------

-- The whole local share leaves the frame with nothing there, including
-- when the whole is zero and the unit is the same number.
owned-excludes : ∀ {w p f pf a} →
  lookup p a ≡ w →
  p ⋆[ w ] f ≡ just pf →
  lookup f a ≡ 0
owned-excludes {w = w} {p = p} {f = f} {pf = pf} {a = a} full eq
  with 0 <? w
... | yes w>0 = full-excludes {w} {p} {q = f} {r = pf} {a} w>0 full eq
... | no ¬< =
  let w≡0 = n≤0⇒n≡0 (≮⇒≥ ¬<)
      e = subst (λ z → (z ·[ w ] lookup f a) ≡ just (lookup pf a))
            full
            (lookup-⋆ {w = w} {p = p} {q = f} {r = pf} a eq)
      pf≡ = ·-exact {w = w} {k = w} {m = lookup f a} {r = lookup pf a} e
      pf≤ = ·-bound {w = w} {k = w} {m = lookup f a} {r = lookup pf a} e
      pf≡0 = n≤0⇒n≡0 (subst (λ n → lookup pf a ≤ n) w≡0 pf≤)
      zero≡ = subst (λ n → 0 ≡ n + lookup f a) w≡0 (trans (sym pf≡0) pf≡)
  in trans (sym (+-identityˡ (lookup f a))) (sym zero≡)

lookup-sum : ∀ {w p f pf} a →
  p ⋆[ w ] f ≡ just pf →
  lookup pf a ≡ lookup p a + lookup f a
lookup-sum {w = w} {p = p} {f = f} {pf = pf} a eq =
  ·-exact {w = w} {k = lookup p a} {m = lookup f a} {r = lookup pf a}
    (lookup-⋆ {w = w} {p = p} {q = f} {r = pf} a eq)

frame-full : ∀ {w p f pf a} →
  lookup p a ≡ w →
  p ⋆[ w ] f ≡ just pf →
  lookup pf a ≡ w
frame-full {w = w} {p = p} {f = f} {pf = pf} {a = a} full eq =
  let eq0 = owned-excludes {w = w} {p = p} {f = f} {pf = pf} {a = a} full eq
      ex = lookup-sum {w = w} {p = p} {f = f} {pf = pf} a eq
  in trans ex
       (trans (cong (_+ lookup f a) full)
         (trans (cong (w +_) eq0) (+-identityʳ w)))

lookup-⋆-zero : ∀ {w p f pf a} →
  lookup f a ≡ 0 →
  p ⋆[ w ] f ≡ just pf →
  lookup pf a ≡ lookup p a
lookup-⋆-zero {w = w} {p = p} {f = f} {pf = pf} {a = a} eq0 eq =
  trans (lookup-sum {w = w} {p = p} {f = f} {pf = pf} a eq)
        (trans (cong (lookup p a +_) eq0) (+-identityʳ (lookup p a)))

-- An address the program does not own is the frame's share.
frame-outside : ∀ {w p f pf a} →
  lookup p a ≡ 0 →
  p ⋆[ w ] f ≡ just pf →
  lookup pf a ≡ lookup f a
frame-outside {w = w} {p = p} {f = f} {pf = pf} {a = a} eq0 eq =
  trans (lookup-sum {w = w} {p = p} {f = f} {pf = pf} a eq)
        (trans (cong (_+ lookup f a) eq0) (+-identityˡ (lookup f a)))

share-pos : ∀ {w p f pf a} →
  0 < lookup p a →
  p ⋆[ w ] f ≡ just pf →
  0 < lookup pf a
share-pos {w} {p} {f} {pf} {a} pos eq =
  <-≤-trans pos
    (·-no-discard {w = w} {k = lookup p a} {m = lookup f a} {r = lookup pf a}
      (lookup-⋆ {w = w} {p = p} {q = f} {r = pf} a eq))

-- A drop of `k` to `q`, beside a frame share `m`. Equal shares stay
-- equal. A strict loss stays strict, which needs `k + m < w`.
frame-drop1 : ∀ {w k q m} →
  Drop1 w k q →
  (k ≢ q → k + m < w) →
  Drop1 w (k + m) (q + m)
frame-drop1 keep _ = keep
frame-drop1 {k = k} {q = q} {m = m} (lose _ q≤k) strict with k ≟ q
... | yes refl = keep
... | no ¬eq = lose (strict ¬eq) (+-mono-≤ q≤k ≤-refl)

-- A residual is pointwise at most the map that was dropped, so it
-- still composes with the frame.
drop-⋆ : ∀ {w p f pf r} →
  p ⋆[ w ] f ≡ just pf →
  Drop w p r →
  r ⋆[ w ] f ≡ just (zip⋆ r f)
drop-⋆ {w = w} {p = p} {f = f} {pf = pf} {r = r} eq d =
  ⋆-zip {w} r f (λ a →
    ≤-trans (+-mono-≤ (drop1-≤ (d a)) ≤-refl)
            (⋆-sum {w = w} {p = p} {f = f} {pf = pf} eq a))

drop-frame : ∀ {w p f pf r} →
  p ⋆[ w ] f ≡ just pf →
  Drop w p r →
  (∀ a → lookup r a ≢ lookup p a → lookup p a + lookup f a < w) →
  Σ Perm (λ rf → r ⋆[ w ] f ≡ just rf × Drop w pf rf)
drop-frame {w = w} {p = p} {f = f} {pf = pf} {r = r} eq d strict =
  let eqr = drop-⋆ {w = w} {p = p} {f = f} {pf = pf} {r = r} eq d
      rf = zip⋆ r f
      each : ∀ a → Drop1 w (lookup pf a) (lookup rf a)
      each a =
        subst₂ (Drop1 w)
          (sym (lookup-sum {w = w} {p = p} {f = f} {pf = pf} a eq))
          (sym (lookup-zip r f a))
          (frame-drop1 (d a) (λ neq → strict a (λ eq → neq (sym eq))))
  in rf , eqr , each

------------------------------------------------------------------------
-- Frame. The end local map is the composite of the end map with the
-- same `f`. Held is not extended. The action list agrees physically.
------------------------------------------------------------------------

frame : ∀ {w held p f pf acts held' p'} →
  Auth w held p acts held' p' →
  p ⋆[ w ] f ≡ just pf →
  Disj w f held p acts →
  Σ (List Act × Perm) (λ (acts' , pf') →
    p' ⋆[ w ] f ≡ just pf' ×
    SamePhys acts acts' ×
    Auth w held pf acts' held' pf')
frame {w = w} {p = p} {f = f} {pf = pf} (done held≤ _) eq disj-[] =
  ([] , pf) , eq , sp-[] ,
  done held≤ (all≤-⋆ {w = w} {p = p} {q = f} {r = pf} eq)
frame {w = w} {p = p} {f = f} {pf = pf}
      (do-rd {a = a} {i = i} pos later) eq (disj-rd d)
  with frame later eq d
... | (acts' , pf') , eq' , sp , auth' =
  (rd a i ∷ acts' , pf') , eq' , sp-rd sp ,
  do-rd (share-pos {w = w} {p = p} {f = f} {pf = pf} {a = a} pos eq) auth'
frame {w = w} {p = p} {f = f} {pf = pf}
      (do-wr {a = a} {i = i} {v = v} w>0 full later) eq (disj-wr d)
  with frame later eq d
... | (acts' , pf') , eq' , sp , auth' =
  (wr a i v ∷ acts' , pf') , eq' , sp-wr sp ,
  do-wr w>0 (frame-full {w = w} {p = p} {f = f} {pf = pf} {a = a} full eq) auth'
frame {w = w} {p = p} {f = f} {pf = pf}
      (do-fre {a = a} w>0 full later) eq (disj-fre d)
  with owned-excludes {w = w} {p = p} {f = f} {pf = pf} {a = a} full eq
... | eq0
  with ⋆-set {w = w} {p = p} {f = f} {pf = pf} {a = a} {k' = 0} eq eq0 z≤n
... | eqS
  with frame later eqS d
... | (acts' , pf') , eq' , sp , auth' =
  (fre a ∷ acts' , pf') , eq' , sp-fre sp ,
  do-fre w>0 (frame-full {w = w} {p = p} {f = f} {pf = pf} {a = a} full eq) auth'
frame {w = w} {p = p} {f = f} {pf = pf}
      (do-spl {a = a} {k = k} {m = m} full eqh sum later) eq (disj-spl d)
  with owned-excludes {w = w} {p = p} {f = f} {pf = pf} {a = a} full eq
... | eq0
  with ⋆-set {w = w} {p = p} {f = f} {pf = pf} {a = a} {k' = k} eq eq0
         (subst (λ n → k ≤ n) sum (m≤m+n k m))
... | eqS
  with frame later eqS d
... | (acts' , pf') , eq' , sp , auth' =
  (spl a k m ∷ acts' , pf') , eq' , sp-spl sp ,
  do-spl (frame-full {w = w} {p = p} {f = f} {pf = pf} {a = a} full eq)
         eqh sum auth'
frame {w = w} {p = p} {f = f} {pf = pf}
      (do-jn {a = a} {k = k} {m = m} eqp eqh sum w>0 later) eq (disj-jn eq0 d)
  with ⋆-set {w = w} {p = p} {f = f} {pf = pf} {a = a} {k' = w} eq eq0 ≤-refl
... | eqS
  with frame later eqS d
... | (acts' , pf') , eq' , sp , auth' =
  (jn a k m ∷ acts' , pf') , eq' , sp-jn sp ,
  do-jn (trans (lookup-⋆-zero {w = w} {p = p} {f = f} {pf = pf} {a = a} eq0 eq) eqp)
        eqh sum w>0 auth'
frame {w = w} {p = p} {f = f} {pf = pf}
      (do-alc {a = a} {buf = buf} zp zh later) eq (disj-alc eq0 d)
  with ⋆-set {w = w} {p = p} {f = f} {pf = pf} {a = a} {k' = w} eq eq0 ≤-refl
... | eqS
  with frame later eqS d
... | (acts' , pf') , eq' , sp , auth' =
  (alc a buf ∷ acts' , pf') , eq' , sp-alc sp ,
  do-alc (trans (lookup-⋆-zero {w = w} {p = p} {f = f} {pf = pf} {a = a} eq0 eq) zp)
         zh auth'
frame {w = w} {p = p} {f = f} {pf = pf}
      (do-drp {r = r} d later) eq (disj-drp strict cont)
  with drop-frame {w = w} {p = p} {f = f} {pf = pf} {r = r} eq d strict
... | rf , eqr , dropf
  with frame later eqr cont
... | (acts' , pf') , eq' , sp , auth' =
  (drp rf ∷ acts' , pf') , eq' , sp-drp sp ,
  do-drp dropf auth'

-- Read/write corollary. Any composable frame, including a suffix.
-- The maps at the end are the maps at the start.
frame-rw : ∀ {w held p f pf acts} →
  Auth w held p acts held p →
  OnlyRW acts →
  p ⋆[ w ] f ≡ just pf →
  Auth w held pf acts held pf
frame-rw auth orw eq
  with onlyrw-fixed auth orw
... | refl , refl
  with frame auth eq (disj-only orw)
... | (acts' , pf') , eq' , sp , auth'
  rewrite same-only orw sp | just-inj (trans (sym eq) eq') = auth'

-- A suffix of shares after a zero prefix as long as `p`. The end
-- equation is the composite with that same padded map. It is `p' ++ s`
-- when the program does not change the length of `p`. Allocation and
-- `set` can change that length, so the theorem states the composite.
frame-suffix : ∀ {w held p s acts held' p'} →
  Auth w held p acts held' p' →
  All≤ w s →
  Disj w (pad (length p) s) held p acts →
  Σ (List Act × Perm) (λ (acts' , pf') →
    p' ⋆[ w ] pad (length p) s ≡ just pf' ×
    SamePhys acts acts' ×
    Auth w held (p ++ s) acts' held' pf')
frame-suffix {w = w} {p = p} {s = s} auth s≤ d
  with auth-≤ auth
... | _ , p≤ = frame auth (⋆-pad {w = w} {p = p} {s = s} p≤ s≤) d

-- The same suffix on a read/write program. The end map is the append.
frame-suffix-rw : ∀ {w held p s acts} →
  Auth w held p acts held p →
  OnlyRW acts →
  All≤ w s →
  Auth w held (p ++ s) acts held (p ++ s)
frame-suffix-rw {w = w} {p = p} {s = s} auth orw s≤
  with auth-≤ auth
... | _ , p≤ =
  frame-rw auth orw (⋆-pad {w = w} {p = p} {s = s} p≤ s≤)

------------------------------------------------------------------------
-- Cells a positive frame share names are not written, freed, or
-- allocated. The result heap is whatever `exec` returns, including a
-- later `missing` stop.
------------------------------------------------------------------------

framed-apart : ∀ {w p f pf a b} →
  0 < w →
  lookup p b ≡ w →
  p ⋆[ w ] f ≡ just pf →
  0 < lookup f a →
  b ≢ a
framed-apart {w = w} {p = p} {f = f} {pf = pf} {a = a} w>0 full eq fpos b≡a =
  not-full-if-rest {w = w} {p = p} {q = f} {r = pf} {a = a} w>0 fpos eq
    (subst (λ z → lookup p z ≡ w) b≡a full)

share-apart : ∀ {f a b} → 0 < lookup f a → lookup f b ≡ 0 → b ≢ a
share-apart pos eq refl = n>0⇒n≢0 pos eq

carry-eq : ∀ {h h1 a o out} →
  slot h1 a ≡ slot h a →
  slot h1 a ≡ slot (heapOf out) a →
  slot h a ≡ slot (heapOf (cons o out)) a
carry-eq {a = a} {o = o} {out = out} same ih =
  trans (sym same)
    (trans ih (cong (λ z → slot z a) (sym (heap-cons o out))))

frame-slot : ∀ {w held p f pf acts held' p' h a} →
  Auth w held p acts held' p' →
  p ⋆[ w ] f ≡ just pf →
  Disj w f held p acts →
  0 < lookup f a →
  slot h a ≡ slot (heapOf (exec w acts held p h)) a
frame-slot {a = a} (done _ _) _ disj-[] _ = refl
frame-slot {w = w} {held = held} {p = p} {f = f} {pf = pf} {h = h} {a = a}
           (do-rd {acts = acts} {a = b} {i = i} pos later) eq (disj-rd d) fpos
  with 0 <? lookup p b
... | no ¬p = ⊥-elim (¬p pos)
... | yes _ with readCell b i h
... | nothing = refl
... | just v =
  carry-eq {h = h} {h1 = h} {a = a} {o = saw v}
           {out = exec w acts held p h} refl
           (frame-slot {held = held} {p = p} {h = h} {a = a} later eq d fpos)
frame-slot {w = w} {held = held} {p = p} {f = f} {pf = pf} {h = h} {a = a}
           (do-wr {acts = acts} {a = b} {i = i} {v = v} w>0 full later) eq (disj-wr d) fpos
  with writable? w p b
... | no ¬w = ⊥-elim (¬w (w>0 , full))
... | yes _ with writeCell b i v h in weq
... | nothing = refl
... | just h1 =
  carry-eq {h = h} {h1 = h1} {a = a} {o = wrote b i v}
           {out = exec w acts held p h1}
           (write-other b a i v h h1
             (framed-apart {w = w} {p = p} {f = f} {pf = pf} {a = a} {b = b}
                w>0 full eq fpos)
             weq)
           (frame-slot {held = held} {p = p} {h = h1} {a = a} later eq d fpos)
frame-slot {w = w} {held = held} {p = p} {f = f} {pf = pf} {h = h} {a = a}
           (do-fre {acts = acts} {a = b} w>0 full later) eq (disj-fre d) fpos
  with writable? w p b
... | no ¬w = ⊥-elim (¬w (w>0 , full))
... | yes _
  with owned-excludes {w = w} {p = p} {f = f} {pf = pf} {a = b} full eq
... | eq0
  with ⋆-set {w = w} {p = p} {f = f} {pf = pf} {a = b} {k' = 0} eq eq0 z≤n
... | eqS
  with freeCell b h in feq
... | nothing = refl
... | just h1 =
  carry-eq {h = h} {h1 = h1} {a = a} {o = freed b}
           {out = exec w acts held (set p b 0) h1}
           (free-other b a h h1
             (framed-apart {w = w} {p = p} {f = f} {pf = pf} {a = a} {b = b}
                w>0 full eq fpos)
             feq)
           (frame-slot {held = held} {p = set p b 0} {h = h1} {a = a}
              later eqS d fpos)
frame-slot {w = w} {held = held} {p = p} {f = f} {pf = pf} {h = h} {a = a}
           (do-alc {acts = acts} {a = b} {buf = buf} zp zh later) eq (disj-alc eq0 d) fpos
  with fresh? held p b
... | no ¬f = ⊥-elim (¬f (zp , zh))
... | yes _
  with ⋆-set {w = w} {p = p} {f = f} {pf = pf} {a = b} {k' = w} eq eq0 ≤-refl
... | eqS
  with b ≟ length h
... | no _ = refl
... | yes b≡
  with share-apart {f = f} {a = a} {b = b} fpos eq0
... | b≢a =
  carry-eq {h = h} {h1 = proj₁ (allocBuf buf h)} {a = a} {o = allocated b}
           {out = exec w acts held (set p b w) (proj₁ (allocBuf buf h))}
           (slot-alloc-neq buf h a (λ eqL → b≢a (trans b≡ (sym eqL))))
           (frame-slot {held = held} {p = set p b w}
              {h = proj₁ (allocBuf buf h)} {a = a} later eqS d fpos)
frame-slot {w = w} {held = held} {p = p} {f = f} {pf = pf} {h = h} {a = a}
           (do-spl {a = b} {k = k} {m = m} full eqh sum later) eq (disj-spl d) fpos
  with split? w held p b k m
... | no ¬s = ⊥-elim (¬s (full , eqh , sum))
... | yes _
  with owned-excludes {w = w} {p = p} {f = f} {pf = pf} {a = b} full eq
... | eq0
  with ⋆-set {w = w} {p = p} {f = f} {pf = pf} {a = b} {k' = k} eq eq0
         (subst (λ n → k ≤ n) sum (m≤m+n k m))
... | eqS =
  frame-slot {held = set held b m} {p = set p b k} {h = h} {a = a}
    later eqS d fpos
frame-slot {w = w} {held = held} {p = p} {f = f} {pf = pf} {h = h} {a = a}
           (do-jn {a = b} {k = k} {m = m} eqp eqh sum w>0 later) eq (disj-jn eq0 d) fpos
  with join? w held p b k m
... | no ¬j = ⊥-elim (¬j (eqp , eqh , sum , w>0))
... | yes _
  with ⋆-set {w = w} {p = p} {f = f} {pf = pf} {a = b} {k' = w} eq eq0 ≤-refl
... | eqS =
  frame-slot {held = set held b 0} {p = set p b w} {h = h} {a = a}
    later eqS d fpos
frame-slot {w = w} {held = held} {p = p} {f = f} {pf = pf} {h = h} {a = a}
           (do-drp {r = r} dr later) eq (disj-drp _ d) fpos
  with dropAll? w p r
... | no ¬d = ⊥-elim (¬d dr)
... | yes _ =
  frame-slot {held = held} {p = r} {h = h} {a = a} later
    (drop-⋆ {w = w} {p = p} {f = f} {pf = pf} {r = r} eq dr) d fpos

-- Read/write: a cell the local map does not fully own stays.
rw-stable : ∀ {w held p acts h a} →
  Auth w held p acts held p →
  OnlyRW acts →
  lookup p a ≢ w →
  slot h a ≡ slot (heapOf (exec w acts held p h)) a
rw-stable (done _ _) orw-[] _ = refl
rw-stable {w = w} {held = held} {p = p} {h = h} {a = a}
          (do-rd {acts = acts} {a = b} {i = i} pos later) (orw-rd orw) neq
  with 0 <? lookup p b
... | no ¬p = ⊥-elim (¬p pos)
... | yes _ with readCell b i h
... | nothing = refl
... | just v =
  carry-eq {h = h} {h1 = h} {a = a} {o = saw v}
           {out = exec w acts held p h} refl
           (rw-stable {held = held} {p = p} {h = h} {a = a} later orw neq)
rw-stable {w = w} {held = held} {p = p} {h = h} {a = a}
          (do-wr {acts = acts} {a = b} {i = i} {v = v} w>0 full later) (orw-wr orw) neq
  with writable? w p b
... | no ¬w = ⊥-elim (¬w (w>0 , full))
... | yes _ with writeCell b i v h in weq
... | nothing = refl
... | just h1 =
  carry-eq {h = h} {h1 = h1} {a = a} {o = wrote b i v}
           {out = exec w acts held p h1}
           (write-other b a i v h h1
             (λ eq → neq (subst (λ z → lookup p z ≡ w) eq full)) weq)
           (rw-stable {held = held} {p = p} {h = h1} {a = a} later orw neq)
rw-stable (do-alc _ _ _) () _
rw-stable (do-fre _ _ _) () _
rw-stable (do-spl _ _ _ _) () _
rw-stable (do-jn _ _ _ _ _) () _
rw-stable (do-drp _ _) () _

-- A positive complementary share, on a read/write program, rules out
-- the whole local share wherever the two maps compose. A join would
-- move that share back into the local map, after which a write is
-- authorized, so this is stated for `OnlyRW`.
held-slot : ∀ {w held p hp acts h a} →
  Auth w held p acts held p →
  OnlyRW acts →
  held ⋆[ w ] p ≡ just hp →
  0 < lookup held a →
  slot h a ≡ slot (heapOf (exec w acts held p h)) a
held-slot {w = w} {held = held} {p = p} {hp = hp} {a = a} auth orw eq held>0 =
  let comp = lookup-⋆ {w = w} {p = held} {q = p} {r = hp} a eq
      w>0 = <-≤-trans held>0
              (≤-trans
                (·-no-discard {w = w} {k = lookup held a} {m = lookup p a}
                   {r = lookup hp a} comp)
                (·-bound {w = w} {k = lookup held a} {m = lookup p a}
                   {r = lookup hp a} comp))
  in rw-stable auth orw
       (not-full-if-rest {w = w} {p = p} {q = held} {r = hp} {a = a} w>0 held>0
         (trans (sym (⋆-comm w held p)) eq))

------------------------------------------------------------------------
-- A pre-existing cell that changes was written or freed under the
-- whole local share.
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
  alc-later : ∀ {held p b buf acts} →
    Cause w a held (set p b w) acts →
    Cause w a held p (alc b buf ∷ acts)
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

carry-diff : ∀ {h h1 a o out} →
  slot h1 a ≡ slot h a →
  slot h a ≢ slot (heapOf (cons o out)) a →
  slot h1 a ≢ slot (heapOf out) a
carry-diff {a = a} {o = o} {out = out} same diff eq =
  diff (trans (sym same)
         (trans eq (cong (λ z → slot z a) (sym (heap-cons o out)))))

covered-safe : ∀ {w held p acts held' p' h a} →
  Auth w held p acts held' p' →
  a < length h →
  slot h a ≢ slot (heapOf (exec w acts held p h)) a →
  Cause w a held p acts
covered-safe (done _ _) _ diff = ⊥-elim (diff refl)
covered-safe {w = w} {held = held} {p = p} {h = h} {a = a}
             (do-rd {acts = acts} {a = b} {i = i} pos later) a< diff
  with 0 <? lookup p b
... | no ¬p = ⊥-elim (¬p pos)
... | yes _ with readCell b i h
... | nothing = ⊥-elim (diff refl)
... | just v =
  rd-later
    (covered-safe {held = held} {p = p} {h = h} {a = a} later a<
      (carry-diff {h = h} {h1 = h} {a = a} {o = saw v}
         {out = exec w acts held p h} refl diff))
covered-safe {w = w} {held = held} {p = p} {h = h} {a = a}
             (do-wr {acts = acts} {a = b} {i = i} {v = v} w>0 full later) a< diff
  with writable? w p b
... | no ¬w = ⊥-elim (¬w (w>0 , full))
... | yes _ with writeCell b i v h in weq
... | nothing = ⊥-elim (diff refl)
... | just h1 with a ≟ b
... | yes refl = wr-here w>0 full
... | no neq =
  wr-later (λ z → neq (sym z))
    (covered-safe {held = held} {p = p} {h = h1} {a = a} later
      (subst (λ n → a < n) (sym (write-length b i v h h1 weq)) a<)
      (carry-diff {h = h} {h1 = h1} {a = a} {o = wrote b i v}
         {out = exec w acts held p h1}
         (write-other b a i v h h1 (λ z → neq (sym z)) weq) diff))
covered-safe {w = w} {held = held} {p = p} {h = h} {a = a}
             (do-fre {acts = acts} {a = b} w>0 full later) a< diff
  with writable? w p b
... | no ¬w = ⊥-elim (¬w (w>0 , full))
... | yes _ with freeCell b h in feq
... | nothing = ⊥-elim (diff refl)
... | just h1 with a ≟ b
... | yes refl = fre-here w>0 full
... | no neq =
  fre-later (λ z → neq (sym z))
    (covered-safe {held = held} {p = set p b 0} {h = h1} {a = a} later
      (subst (λ n → a < n) (sym (free-length b h h1 feq)) a<)
      (carry-diff {h = h} {h1 = h1} {a = a} {o = freed b}
         {out = exec w acts held (set p b 0) h1}
         (free-other b a h h1 (λ z → neq (sym z)) feq) diff))
covered-safe {w = w} {held = held} {p = p} {h = h} {a = a}
             (do-alc {acts = acts} {a = b} {buf = buf} zp zh later) a< diff
  with fresh? held p b
... | no ¬f = ⊥-elim (¬f (zp , zh))
... | yes _ with b ≟ length h
... | no _ = ⊥-elim (diff refl)
... | yes _
  with alloc-longer buf h
... | len≡ =
  alc-later
    (covered-safe {held = held} {p = set p b w}
       {h = proj₁ (allocBuf buf h)} {a = a} later
      (subst (λ n → a < n) (sym len≡) (lt-suc a<))
      (carry-diff {h = h} {h1 = proj₁ (allocBuf buf h)} {a = a}
         {o = allocated b}
         {out = exec w acts held (set p b w) (proj₁ (allocBuf buf h))}
         (alloc-old buf h a a<) diff))
covered-safe {w = w} {held = held} {p = p} {h = h} {a = a}
             (do-spl {a = b} {k = k} {m = m} full eqh sum later) a< diff
  with split? w held p b k m
... | no ¬s = ⊥-elim (¬s (full , eqh , sum))
... | yes _ =
  spl-later
    (covered-safe {held = set held b m} {p = set p b k} {h = h} {a = a}
       later a< diff)
covered-safe {w = w} {held = held} {p = p} {h = h} {a = a}
             (do-jn {a = b} {k = k} {m = m} eqp eqh sum w>0 later) a< diff
  with join? w held p b k m
... | no ¬j = ⊥-elim (¬j (eqp , eqh , sum , w>0))
... | yes _ =
  jn-later
    (covered-safe {held = set held b 0} {p = set p b w} {h = h} {a = a}
       later a< diff)
covered-safe {w = w} {held = held} {p = p} {h = h} {a = a}
             (do-drp {r = r} d later) a< diff
  with dropAll? w p r
... | no ¬d = ⊥-elim (¬d d)
... | yes _ =
  drp-later
    (covered-safe {held = held} {p = r} {h = h} {a = a} later a< diff)

------------------------------------------------------------------------
-- The erased machine. No share, no complementary map, no whole, and
-- no `refused`. Ghost steps do not touch the heap. A heap failure
-- returns the heap the step was given, as `step` does for `missing`.
------------------------------------------------------------------------

data One0 : Set where
  halt0 : Heap → One0
  go0   : Heap → Maybe Obs → One0

data Out0 : Set where
  stop0 : Heap → Out0
  done0 : Heap → List Obs → Out0

step0 : Act → Heap → One0
step0 (rd a i) h with readCell a i h
... | nothing = halt0 h
... | just v  = go0 h (just (saw v))
step0 (wr a i v) h with writeCell a i v h
... | nothing = halt0 h
... | just h1 = go0 h1 (just (wrote a i v))
step0 (alc a buf) h with a ≟ length h
... | no _  = halt0 h
... | yes _ = go0 (proj₁ (allocBuf buf h)) (just (allocated a))
step0 (fre a) h with freeCell a h
... | nothing = halt0 h
... | just h1 = go0 h1 (just (freed a))
step0 (spl _ _ _) h = go0 h nothing
step0 (jn _ _ _)  h = go0 h nothing
step0 (drp _)     h = go0 h nothing

cons0 : Obs → Out0 → Out0
cons0 _ (stop0 h)     = stop0 h
cons0 o (done0 h os)  = done0 h (o ∷ os)

exec0 : List Act → Heap → Out0
exec0 []       h = done0 h []
exec0 (x ∷ xs) h with step0 x h
... | halt0 h'           = stop0 h'
... | go0 h' nothing     = exec0 xs h'
... | go0 h' (just o)    = cons0 o (exec0 xs h')

------------------------------------------------------------------------
-- Agreement of a checked run and an erased run. A heap failure is
-- `missing` on the checked side and `stop0` of that same heap on the
-- erased side. A finish is the same heap and the same observations.
-- The permission maps are only on the checked result, so they are
-- not part of the relation. A stop on either machine drops a prefix
-- observation: `cons` and `cons0` both do, and `agree0-cons` keeps that.
------------------------------------------------------------------------

data Agree0 : Out → Out0 → Set where
  agree-miss : ∀ {h} → Agree0 (stop missing h) (stop0 h)
  agree-done : ∀ {held p h os} → Agree0 (done held p h os) (done0 h os)

agree0-cons : ∀ {o out out0} →
  Agree0 out out0 →
  Agree0 (cons o out) (cons0 o out0)
agree0-cons agree-miss = agree-miss
agree0-cons agree-done = agree-done

-- Structural recursion on `Auth`. Each `no` branch is the empty
-- permission check from `safe`. The `yes` branch is the footprint
-- step `step0` takes, on the same heap.
erase-agrees : ∀ {w held p acts held' p'} →
  Auth w held p acts held' p' →
  ∀ h → Agree0 (exec w acts held p h) (exec0 acts h)
erase-agrees (done _ _) _ = agree-done
erase-agrees {w = w} {p = p} (do-rd {a = a} {i = i} pos later) h
  with 0 <? lookup p a
... | no ¬p = ⊥-elim (¬p pos)
... | yes _ with readCell a i h
... | nothing = agree-miss
... | just _  = agree0-cons (erase-agrees later h)
erase-agrees {w = w} {p = p} (do-wr {a = a} {i = i} {v = v} w>0 full later) h
  with writable? w p a
... | no ¬w = ⊥-elim (¬w (w>0 , full))
... | yes _ with writeCell a i v h
... | nothing = agree-miss
... | just h1 = agree0-cons (erase-agrees later h1)
erase-agrees {w = w} {held = held} {p = p}
             (do-alc {a = b} {buf = buf} zp zh later) h
  with fresh? held p b
... | no ¬f = ⊥-elim (¬f (zp , zh))
... | yes _ with b ≟ length h
... | no _  = agree-miss
... | yes _ = agree0-cons (erase-agrees later (proj₁ (allocBuf buf h)))
erase-agrees {w = w} {p = p} (do-fre {a = a} w>0 full later) h
  with writable? w p a
... | no ¬w = ⊥-elim (¬w (w>0 , full))
... | yes _ with freeCell a h
... | nothing = agree-miss
... | just h1 = agree0-cons (erase-agrees later h1)
erase-agrees {w = w} {held = held} {p = p}
             (do-spl {a = a} {k = k} {m = m} full eqh sum later) h
  with split? w held p a k m
... | no ¬s = ⊥-elim (¬s (full , eqh , sum))
... | yes _ = erase-agrees later h
erase-agrees {w = w} {held = held} {p = p}
             (do-jn {a = a} {k = k} {m = m} eqp eqh sum w>0 later) h
  with join? w held p a k m
... | no ¬j = ⊥-elim (¬j (eqp , eqh , sum , w>0))
... | yes _ = erase-agrees later h
erase-agrees {w = w} {p = p} (do-drp {r = r} d later) h
  with dropAll? w p r
... | no ¬d = ⊥-elim (¬d d)
... | yes _ = erase-agrees later h

------------------------------------------------------------------------
-- Erasure deletes ghost steps. It does not invent a write. Running
-- the checked machine on the deleted program is not a heap
-- equivalence: `exec` reads the shares those steps move. An `Auth`
-- derivation is covered by `erase-agrees`: the ghost steps stay in
-- the list and `exec0` treats them as heap no-ops.
------------------------------------------------------------------------

erase : List Act → List Act
erase []                 = []
erase (rd a i ∷ xs)      = rd a i ∷ erase xs
erase (wr a i v ∷ xs)    = wr a i v ∷ erase xs
erase (alc a buf ∷ xs)   = alc a buf ∷ erase xs
erase (fre a ∷ xs)       = fre a ∷ erase xs
erase (spl _ _ _ ∷ xs)   = erase xs
erase (jn _ _ _ ∷ xs)    = erase xs
erase (drp _ ∷ xs)       = erase xs

data NoGhost : List Act → Set where
  ng-[]  : NoGhost []
  ng-rd  : ∀ {a i xs} → NoGhost xs → NoGhost (rd a i ∷ xs)
  ng-wr  : ∀ {a i v xs} → NoGhost xs → NoGhost (wr a i v ∷ xs)
  ng-alc : ∀ {a buf xs} → NoGhost xs → NoGhost (alc a buf ∷ xs)
  ng-fre : ∀ {a xs} → NoGhost xs → NoGhost (fre a ∷ xs)

erase-id : ∀ {xs} → NoGhost xs → erase xs ≡ xs
erase-id ng-[] = refl
erase-id (ng-rd ng) = cong (_ ∷_) (erase-id ng)
erase-id (ng-wr ng) = cong (_ ∷_) (erase-id ng)
erase-id (ng-alc ng) = cong (_ ∷_) (erase-id ng)
erase-id (ng-fre ng) = cong (_ ∷_) (erase-id ng)

data Writes (a : ℕ) : List Act → Set where
  wr-now  : ∀ {i v xs} → Writes a (wr a i v ∷ xs)
  wr-rest : ∀ {x xs} → Writes a xs → Writes a (x ∷ xs)

erase-writes : ∀ acts a → Writes a (erase acts) → Writes a acts
erase-writes [] _ ()
erase-writes (rd _ _ ∷ xs) a (wr-rest w) = wr-rest (erase-writes xs a w)
erase-writes (wr .a _ _ ∷ xs) a wr-now = wr-now
erase-writes (wr _ _ _ ∷ xs) a (wr-rest w) = wr-rest (erase-writes xs a w)
erase-writes (alc _ _ ∷ xs) a (wr-rest w) = wr-rest (erase-writes xs a w)
erase-writes (fre _ ∷ xs) a (wr-rest w) = wr-rest (erase-writes xs a w)
erase-writes (spl _ _ _ ∷ xs) a w = wr-rest (erase-writes xs a w)
erase-writes (jn _ _ _ ∷ xs) a w = wr-rest (erase-writes xs a w)
erase-writes (drp _ ∷ xs) a w = wr-rest (erase-writes xs a w)

stop≢done : ∀ {why h held p h' os} →
  stop why h ≢ done held p h' os
stop≢done ()
