------------------------------------------------------------------------
-- Footprint runs over the buffer heap.
--
-- `exec` is the machine. It threads the whole `w`, the complementary
-- map `held`, the local map `p`, and the heap. A write or a free stops
-- with `refused` and returns the heap it was given when the local share
-- is not the whole, and also when the complementary share at that
-- address is positive (`0 < lookup held a`), even if the local share is
-- the whole. A read of an empty local share, a split or a join whose
-- shares do not match, a drop that is not `Drop`, and an allocation
-- into a share that is already held, stop the same way.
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
-- `held-refuses-write` and `held-refuses-free` are the stuck case for a
-- positive complementary share. `held-refuses-exec` and
-- `held-refuses-exec-free` are that fact for a program that starts with
-- the write or the free. `overlap-step-refused` is the closed program
-- `overlap-refuted` rules out, on a live cell. An `Auth` write has
-- `lookup held a ≡ 0` (`auth-write-clear`), so `safe` still holds.
--
-- `frame` extends an authorized program by a disjoint frame map `f`
-- with `p ⋆[ w ] f` defined and `held ⋆[ w ] pf` defined. The second
-- equation is the `Auth` invariant of the framed maps. `p ⋆ f` alone
-- does not give it. `Disj` records where a join, an allocation, or a
-- strict drop needs an extra fact.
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
-- unchanged. `Disj` needs no extra premise on a read/write program.
-- The complement must still compose with the framed local map.
--
-- `covered-safe` says a pre-existing cell whose slot changes along
-- an authorized `exec` was written or freed under the whole local share.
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
-- `owned-excludes` covers that case. A positive complementary share
-- forces `0 < w`, because `Auth` keeps `held ⋆[ w ] p` defined.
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
  ; _≟_; _<?_
  ; ≤-refl; ≤-trans; <⇒≤; <-≤-trans; <-irrefl
  ; n≤1+n; m≤m+n
  ; n≤0⇒n≡0; n>0⇒n≢0; ≮⇒≥
  ; +-mono-≤; +-mono-<-≤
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
  ; Writable; writable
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
... | yes k<w with q <? k
... | yes q<k = yes (lose k<w q<k)
... | no ¬<q = no (λ { keep → ¬eq refl ; (lose _ q<k) → ¬<q q<k })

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
... | yes _ with 0 <? lookup held a
... | yes _ = halt refused h
... | no _ with writeCell a i v h
... | nothing = halt missing h
... | just h1 = go held p h1 (just (wrote a i v))
step w (fre a) held p h with writable? w p a
... | no _ = halt refused h
... | yes _ with 0 <? lookup held a
... | yes _ = halt refused h
... | no _ with freeCell a h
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
--
-- `held ⋆[ w ] p` is defined at every `Auth` derivation. `done` stores
-- that proof for the maps it names. A free stores `lookup held a ≡ 0`:
-- the continuation holds 0 locally, so its composite does not force
-- the complementary share beside the writer to be empty. A drop stores
-- the composite of the map it shrinks: a smaller local share is easier
-- to compose, so the continuation's composite does not force the
-- source composite. `auth-comp` and `auth-end-comp` collect the
-- invariant at the start maps and at the end maps.
------------------------------------------------------------------------

Comp : ℕ → Perm → Perm → Set
Comp w held p = Σ Perm (λ hp → held ⋆[ w ] p ≡ just hp)

data Auth (w : ℕ) : Perm → Perm → List Act → Perm → Perm → Set where
  done : ∀ {held p} →
    All≤ w held → All≤ w p →
    Comp w held p →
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
    lookup held a ≡ 0 →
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
    Comp w held p →
    Auth w held r acts held' p' →
    Auth w held p (drp r ∷ acts) held' p'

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
-- A positive complementary share refuses a write or a free, including
-- when the local share is the whole. The heap is the one passed in.
-- `exec` of a program that starts with that action stops the same way,
-- whatever follows the action.
------------------------------------------------------------------------

held-refuses-write : ∀ {w held p h a i v} →
  0 < lookup held a →
  step w (wr a i v) held p h ≡ halt refused h
held-refuses-write {w = w} {held = held} {p = p} {a = a} pos
  with writable? w p a
... | no _ = refl
... | yes _ with 0 <? lookup held a
... | yes _ = refl
... | no ¬pos = ⊥-elim (¬pos pos)

held-refuses-free : ∀ {w held p h a} →
  0 < lookup held a →
  step w (fre a) held p h ≡ halt refused h
held-refuses-free {w = w} {held = held} {p = p} {a = a} pos
  with writable? w p a
... | no _ = refl
... | yes _ with 0 <? lookup held a
... | yes _ = refl
... | no ¬pos = ⊥-elim (¬pos pos)

held-refuses-exec : ∀ {w held p h a i v xs} →
  0 < lookup held a →
  exec w (wr a i v ∷ xs) held p h ≡ stop refused h
held-refuses-exec {w = w} {held = held} {p = p} {h = h} {a = a} {i = i} {v = v}
    pos
  with step w (wr a i v) held p h
     | held-refuses-write {w = w} {held = held} {p = p} {h = h} {a = a}
         {i = i} {v = v} pos
... | halt refused .h | refl = refl

held-refuses-exec-free : ∀ {w held p h a xs} →
  0 < lookup held a →
  exec w (fre a ∷ xs) held p h ≡ stop refused h
held-refuses-exec-free {w = w} {held = held} {p = p} {h = h} {a = a} pos
  with step w (fre a) held p h
     | held-refuses-free {w = w} {held = held} {p = p} {h = h} {a = a} pos
... | halt refused .h | refl = refl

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
free-full (do-fre _ full _ _) = full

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
auth-≤ (done h≤ p≤ _) = h≤ , p≤
auth-≤ (do-rd _ later) = auth-≤ later
auth-≤ (do-wr _ _ later) = auth-≤ later
auth-≤ {w = w} (do-fre {p = p} {a = a} _ full _ later) =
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
auth-≤ {w = w} (do-drp {p = p} {r = r} d _ later) =
  let h≤ , r≤ = auth-≤ later
  in h≤ , drop-all≤ {w = w} {p = p} {r = r} d r≤

auth-end-≤ : ∀ {w held p acts held' p'} →
  Auth w held p acts held' p' →
  All≤ w held' × All≤ w p'
auth-end-≤ (done h≤ p≤ _) = h≤ , p≤
auth-end-≤ (do-rd _ later) = auth-end-≤ later
auth-end-≤ (do-wr _ _ later) = auth-end-≤ later
auth-end-≤ (do-alc _ _ later) = auth-end-≤ later
auth-end-≤ (do-fre _ _ _ later) = auth-end-≤ later
auth-end-≤ (do-spl _ _ _ later) = auth-end-≤ later
auth-end-≤ (do-jn _ _ _ _ later) = auth-end-≤ later
auth-end-≤ (do-drp _ _ later) = auth-end-≤ later

------------------------------------------------------------------------
-- Composition. `done` stores it. Read and write keep the maps, so
-- they keep the composite. Split and join preserve the sum at the
-- address they touch. Allocation replaces an empty local share with
-- the whole beside an empty complement. A free clears a whole local
-- share whose complement is empty. A drop only shrinks the local map,
-- so a composite with `held` stays defined.
------------------------------------------------------------------------

⋆-bounds : ∀ {w held p hp} →
  held ⋆[ w ] p ≡ just hp →
  ∀ a → lookup held a + lookup p a ≤ w
⋆-bounds {w = w} {held = held} {p = p} {hp = hp} eq =
  ⋆-sum {w = w} {p = held} {f = p} {pf = hp} eq

from-bounds : ∀ {w held p} →
  (∀ a → lookup held a + lookup p a ≤ w) →
  Comp w held p
from-bounds {w = w} {held = held} {p = p} b =
  zip⋆ held p , ⋆-zip {w} held p b

sum-≤w : ∀ {w n} → n ≡ w → n ≤ w
sum-≤w {w = w} eq = subst (_≤ w) (sym eq) ≤-refl

zero-≤w : ∀ {w n} → n ≡ 0 → n ≤ w
zero-≤w {w = w} eq = subst (_≤ w) (sym eq) z≤n

-- Split. Forward: the two updated maps. Backward: the maps split from.
spl-fwd-at : ∀ {w held p hp a k m} →
  held ⋆[ w ] p ≡ just hp →
  k + m ≡ w →
  ∀ b → lookup (set held a m) b + lookup (set p a k) b ≤ w
spl-fwd-at {w = w} {held = held} {p = p} {hp = hp} {a = a} {k = k} {m = m}
    eq sum b = atB (a ≟ b)
  where
  atB : Dec (a ≡ b) →
       lookup (set held a m) b + lookup (set p a k) b ≤ w
  atB (yes refl) =
    sum-≤w
      (trans (cong₂ _+_ (lookup-set-eq held a m) (lookup-set-eq p a k))
             (trans (+-comm m k) sum))
  atB (no neq) =
    subst (_≤ w)
      (sym (cong₂ _+_ (lookup-set-neq held a b m neq)
                      (lookup-set-neq p a b k neq)))
      (⋆-bounds {w = w} {held = held} {p = p} {hp = hp} eq b)

spl-back-at : ∀ {w held p hp a k m} →
  set held a m ⋆[ w ] set p a k ≡ just hp →
  lookup held a ≡ 0 →
  lookup p a ≡ w →
  ∀ b → lookup held b + lookup p b ≤ w
spl-back-at {w = w} {held = held} {p = p} {hp = hp} {a = a} {k = k} {m = m}
    eq eqh full b = atB (a ≟ b)
  where
  atB : Dec (a ≡ b) → lookup held b + lookup p b ≤ w
  atB (yes refl) =
    sum-≤w (trans (cong₂ _+_ eqh full) (+-identityˡ w))
  atB (no neq) =
    subst (_≤ w)
      (cong₂ _+_ (lookup-set-neq held a b m neq)
                 (lookup-set-neq p a b k neq))
      (⋆-bounds {w = w} {held = set held a m} {p = set p a k} {hp = hp} eq b)

comp-spl : ∀ {w held p hp a k m} →
  held ⋆[ w ] p ≡ just hp →
  lookup held a ≡ 0 →
  lookup p a ≡ w →
  k + m ≡ w →
  Comp w (set held a m) (set p a k)
comp-spl {w = w} {held = held} {p = p} {a = a} {k = k} {m = m} eq _ _ sum =
  from-bounds {w = w} {held = set held a m} {p = set p a k}
    (spl-fwd-at {w = w} {held = held} {p = p} {a = a} {k = k} {m = m} eq sum)

comp-spl-back : ∀ {w held p hp a k m} →
  set held a m ⋆[ w ] set p a k ≡ just hp →
  lookup held a ≡ 0 →
  lookup p a ≡ w →
  k + m ≡ w →
  Comp w held p
comp-spl-back {w = w} {held = held} {p = p} {a = a} {k = k} {m = m}
    eq eqh full _ =
  from-bounds {w = w} {held = held} {p = p}
    (spl-back-at {w = w} {held = held} {p = p} {a = a} {k = k} {m = m}
       eq eqh full)

-- Join. The updated maps hold 0 and the whole. The source sum is `k + m`.
jn-fwd-at : ∀ {w held p hp a} →
  held ⋆[ w ] p ≡ just hp →
  ∀ b → lookup (set held a 0) b + lookup (set p a w) b ≤ w
jn-fwd-at {w = w} {held = held} {p = p} {hp = hp} {a = a} eq b = atB (a ≟ b)
  where
  atB : Dec (a ≡ b) →
       lookup (set held a 0) b + lookup (set p a w) b ≤ w
  atB (yes refl) =
    sum-≤w
      (trans (cong₂ _+_ (lookup-set-eq held a 0) (lookup-set-eq p a w))
             (+-identityˡ w))
  atB (no neq) =
    subst (_≤ w)
      (sym (cong₂ _+_ (lookup-set-neq held a b 0 neq)
                      (lookup-set-neq p a b w neq)))
      (⋆-bounds {w = w} {held = held} {p = p} {hp = hp} eq b)

jn-back-at : ∀ {w held p hp a k m} →
  set held a 0 ⋆[ w ] set p a w ≡ just hp →
  lookup held a ≡ m →
  lookup p a ≡ k →
  k + m ≡ w →
  ∀ b → lookup held b + lookup p b ≤ w
jn-back-at {w = w} {held = held} {p = p} {hp = hp} {a = a} {k = k} {m = m}
    eq eqh eqp sum b = atB (a ≟ b)
  where
  atB : Dec (a ≡ b) → lookup held b + lookup p b ≤ w
  atB (yes refl) =
    sum-≤w (trans (cong₂ _+_ eqh eqp) (trans (+-comm m k) sum))
  atB (no neq) =
    subst (_≤ w)
      (cong₂ _+_ (lookup-set-neq held a b 0 neq)
                 (lookup-set-neq p a b w neq))
      (⋆-bounds {w = w} {held = set held a 0} {p = set p a w} {hp = hp} eq b)

comp-jn : ∀ {w held p hp a k m} →
  held ⋆[ w ] p ≡ just hp →
  lookup held a ≡ m →
  lookup p a ≡ k →
  k + m ≡ w →
  Comp w (set held a 0) (set p a w)
comp-jn {w = w} {held = held} {p = p} {a = a} eq _ _ _ =
  from-bounds {w = w} {held = set held a 0} {p = set p a w}
    (jn-fwd-at {w = w} {held = held} {p = p} {a = a} eq)

comp-jn-back : ∀ {w held p hp a k m} →
  set held a 0 ⋆[ w ] set p a w ≡ just hp →
  lookup held a ≡ m →
  lookup p a ≡ k →
  k + m ≡ w →
  Comp w held p
comp-jn-back {w = w} {held = held} {p = p} {a = a} {k = k} {m = m}
    eq eqh eqp sum =
  from-bounds {w = w} {held = held} {p = p}
    (jn-back-at {w = w} {held = held} {p = p} {a = a} {k = k} {m = m}
       eq eqh eqp sum)

-- Allocation. `set p a w` beside `lookup held a ≡ 0`. The old local
-- share is 0, so the backward direction is the empty sum.
alc-fwd-at : ∀ {w held p hp a} →
  held ⋆[ w ] p ≡ just hp →
  lookup held a ≡ 0 →
  ∀ b → lookup held b + lookup (set p a w) b ≤ w
alc-fwd-at {w = w} {held = held} {p = p} {hp = hp} {a = a} eq zh b = atB (a ≟ b)
  where
  atB : Dec (a ≡ b) → lookup held b + lookup (set p a w) b ≤ w
  atB (yes refl) =
    sum-≤w (trans (cong₂ _+_ zh (lookup-set-eq p a w)) (+-identityˡ w))
  atB (no neq) =
    subst (_≤ w)
      (sym (cong (lookup held b +_) (lookup-set-neq p a b w neq)))
      (⋆-bounds {w = w} {held = held} {p = p} {hp = hp} eq b)

alc-back-at : ∀ {w held p hp a} →
  held ⋆[ w ] set p a w ≡ just hp →
  lookup held a ≡ 0 →
  lookup p a ≡ 0 →
  ∀ b → lookup held b + lookup p b ≤ w
alc-back-at {w = w} {held = held} {p = p} {hp = hp} {a = a} eq zh zp b =
  atB (a ≟ b)
  where
  atB : Dec (a ≡ b) → lookup held b + lookup p b ≤ w
  atB (yes refl) =
    zero-≤w (trans (cong₂ _+_ zh zp) (+-identityˡ 0))
  atB (no neq) =
    subst (_≤ w)
      (cong (lookup held b +_) (lookup-set-neq p a b w neq))
      (⋆-bounds {w = w} {held = held} {p = set p a w} {hp = hp} eq b)

comp-alc : ∀ {w held p hp a} →
  held ⋆[ w ] p ≡ just hp →
  lookup held a ≡ 0 →
  lookup p a ≡ 0 →
  Comp w held (set p a w)
comp-alc {w = w} {held = held} {p = p} {a = a} eq zh _ =
  from-bounds {w = w} {held = held} {p = set p a w}
    (alc-fwd-at {w = w} {held = held} {p = p} {a = a} eq zh)

comp-alc-back : ∀ {w held p hp a} →
  held ⋆[ w ] set p a w ≡ just hp →
  lookup held a ≡ 0 →
  lookup p a ≡ 0 →
  Comp w held p
comp-alc-back {w = w} {held = held} {p = p} {a = a} eq zh zp =
  from-bounds {w = w} {held = held} {p = p}
    (alc-back-at {w = w} {held = held} {p = p} {a = a} eq zh zp)

-- Free. The whole local share composes only with an empty complement.
-- Forward clears that local share. Backward puts it back beside the
-- empty complement the step recorded.
comp-free : ∀ {w held p hp a} →
  held ⋆[ w ] p ≡ just hp →
  lookup p a ≡ w →
  0 < w →
  Comp w held (set p a 0)
comp-free {w = w} {held = held} {p = p} {hp = hp} {a = a} eq full w>0 =
  let hz = full-excludes {w = w} {p = p} {q = held} {r = hp} {a = a}
             w>0 full (trans (sym (⋆-comm w held p)) eq)
  in from-bounds {w = w} {held = held} {p = set p a 0} (alc-fwd-clear eq hz)
  where
  alc-fwd-clear : ∀ {hp' : Perm} →
    held ⋆[ w ] p ≡ just hp' →
    lookup held a ≡ 0 →
    ∀ b → lookup held b + lookup (set p a 0) b ≤ w
  alc-fwd-clear {hp' = hp'} eq' hz b = atB (a ≟ b)
    where
    atB : Dec (a ≡ b) → lookup held b + lookup (set p a 0) b ≤ w
    atB (yes refl) =
      zero-≤w (trans (cong₂ _+_ hz (lookup-set-eq p a 0)) (+-identityˡ 0))
    atB (no neq) =
      subst (_≤ w)
        (sym (cong (lookup held b +_) (lookup-set-neq p a b 0 neq)))
        (⋆-bounds {w = w} {held = held} {p = p} {hp = hp'} eq' b)

free-back-at : ∀ {w held p hp a} →
  held ⋆[ w ] set p a 0 ≡ just hp →
  lookup held a ≡ 0 →
  lookup p a ≡ w →
  ∀ b → lookup held b + lookup p b ≤ w
free-back-at {w = w} {held = held} {p = p} {hp = hp} {a = a} eq hz full b =
  atB (a ≟ b)
  where
  atB : Dec (a ≡ b) → lookup held b + lookup p b ≤ w
  atB (yes refl) =
    sum-≤w (trans (cong₂ _+_ hz full) (+-identityˡ w))
  atB (no neq) =
    subst (_≤ w)
      (cong (lookup held b +_) (lookup-set-neq p a b 0 neq))
      (⋆-bounds {w = w} {held = held} {p = set p a 0} {hp = hp} eq b)

comp-free-back : ∀ {w held p hp a} →
  held ⋆[ w ] set p a 0 ≡ just hp →
  lookup held a ≡ 0 →
  lookup p a ≡ w →
  Comp w held p
comp-free-back {w = w} {held = held} {p = p} {a = a} eq hz full =
  from-bounds {w = w} {held = held} {p = p}
    (free-back-at {w = w} {held = held} {p = p} {a = a} eq hz full)

-- Drop shrinks the local map. The same `held` still composes.
comp-drop : ∀ {w held p hp r} →
  held ⋆[ w ] p ≡ just hp →
  Drop w p r →
  Comp w held r
comp-drop {w = w} {held = held} {p = p} {hp = hp} {r = r} eq d =
  from-bounds {w = w} {held = held} {p = r} (λ a →
    ≤-trans (+-mono-≤ ≤-refl (drop1-≤ (d a)))
            (⋆-bounds {w = w} {held = held} {p = p} {hp = hp} eq a))

------------------------------------------------------------------------
-- The invariant, at the start maps and at the end maps.
------------------------------------------------------------------------

auth-comp : ∀ {w held p acts held' p'} →
  Auth w held p acts held' p' →
  Comp w held p
auth-comp (done _ _ c) = c
auth-comp (do-rd _ later) = auth-comp later
auth-comp (do-wr _ _ later) = auth-comp later
auth-comp {w = w} {held = held} {p = p} (do-alc {a = a} zp zh later) =
  let _ , eq = auth-comp later
  in comp-alc-back {w = w} {held = held} {p = p} {a = a} eq zh zp
auth-comp {w = w} {held = held} {p = p} (do-fre {a = a} _ full hz later) =
  let _ , eq = auth-comp later
  in comp-free-back {w = w} {held = held} {p = p} {a = a} eq hz full
auth-comp {w = w} {held = held} {p = p}
    (do-spl {a = a} {k = k} {m = m} full hz sum later) =
  let _ , eq = auth-comp later
  in comp-spl-back {w = w} {held = held} {p = p} {a = a} {k = k} {m = m}
       eq hz full sum
auth-comp {w = w} {held = held} {p = p}
    (do-jn {a = a} {k = k} {m = m} eqp eqh sum _ later) =
  let _ , eq = auth-comp later
  in comp-jn-back {w = w} {held = held} {p = p} {a = a} {k = k} {m = m}
       eq eqh eqp sum
auth-comp (do-drp _ c _) = c

auth-end-comp : ∀ {w held p acts held' p'} →
  Auth w held p acts held' p' →
  Comp w held' p'
auth-end-comp (done _ _ c) = c
auth-end-comp (do-rd _ later) = auth-end-comp later
auth-end-comp (do-wr _ _ later) = auth-end-comp later
auth-end-comp (do-alc _ _ later) = auth-end-comp later
auth-end-comp (do-fre _ _ _ later) = auth-end-comp later
auth-end-comp (do-spl _ _ _ later) = auth-end-comp later
auth-end-comp (do-jn _ _ _ _ later) = auth-end-comp later
auth-end-comp (do-drp _ _ later) = auth-end-comp later

-- A positive complementary share forces a positive whole, because the
-- composite is at most that whole.
share-pos-whole : ∀ {w held p hp a} →
  held ⋆[ w ] p ≡ just hp →
  0 < lookup held a →
  0 < w
share-pos-whole {w = w} {held = held} {p = p} {hp = hp} {a = a} eq held>0 =
  let cell = lookup-⋆ {w = w} {p = held} {q = p} {r = hp} a eq
  in <-≤-trans held>0
       (≤-trans
         (·-no-discard {w = w} {k = lookup held a} {m = lookup p a}
            {r = lookup hp a} cell)
         (·-bound {w = w} {k = lookup held a} {m = lookup p a}
            {r = lookup hp a} cell))

-- A live reader does not coexist with a writer. Composition is the
-- `Auth` invariant, not a premise. The end maps carry the same fact.
reader-excludes-write : ∀ {w held p acts held' p' a} →
  Auth w held p acts held' p' →
  0 < lookup held a →
  ¬ Writable w (lookup p a)
reader-excludes-write {w = w} {held = held} {p = p} {a = a} auth held>0
    (writable _ full) =
  let hp , eq = auth-comp auth
  in not-full-if-rest {w = w} {p = p} {q = held} {r = hp} {a = a}
       (share-pos-whole {w = w} {held = held} {p = p} {hp = hp} {a = a}
          eq held>0)
       held>0
       (trans (sym (⋆-comm w held p)) eq)
       full

reader-excludes-write-end : ∀ {w held p acts held' p' a} →
  Auth w held p acts held' p' →
  0 < lookup held' a →
  ¬ Writable w (lookup p' a)
reader-excludes-write-end {w = w} {held' = held'} {p' = p'} {a = a} auth held>0
    (writable _ full) =
  let hp , eq = auth-end-comp auth
  in not-full-if-rest {w = w} {p = p'} {q = held'} {r = hp} {a = a}
       (share-pos-whole {w = w} {held = held'} {p = p'} {hp = hp} {a = a}
          eq held>0)
       held>0
       (trans (sym (⋆-comm w held' p')) eq)
       full

-- An `Auth` write does not store `lookup held a ≡ 0`. Composition and
-- `reader-excludes-write` give it. `do-fre` stores the same equation.
auth-write-clear : ∀ {w held p acts held' p' a i v} →
  Auth w held p (wr a i v ∷ acts) held' p' →
  lookup held a ≡ 0
auth-write-clear auth@(do-wr w>0 full _) =
  n≤0⇒n≡0 (≮⇒≥ (λ pos →
    reader-excludes-write auth pos (writable w>0 full)))

------------------------------------------------------------------------
-- An authorized program does not stop on ownership. `safe-done` is the
-- maps `Auth` already named. `safe-miss` is a heap stop. The write
-- clause sits here because it needs `auth-write-clear`. A free uses
-- the empty complementary share `do-fre` stores.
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
safe (done _ _ _) _ = safe-done
safe {w = w} {p = p} (do-rd {a = a} {i = i} pos later) h
  with 0 <? lookup p a
... | no ¬p = ⊥-elim (¬p pos)
... | yes _ with readCell a i h
... | nothing = safe-miss
... | just _ = safe-cons (safe later h)
safe {w = w} {held = held} {p = p}
     (auth@(do-wr {a = a} {i = i} {v = v} w>0 full later)) h
  with writable? w p a
... | no ¬w = ⊥-elim (¬w (w>0 , full))
... | yes _ with 0 <? lookup held a
... | yes pos = ⊥-elim (n>0⇒n≢0 pos (auth-write-clear auth))
... | no _ with writeCell a i v h
... | nothing = safe-miss
... | just h1 = safe-cons (safe later h1)
safe {w = w} {held = held} {p = p}
     (do-alc {a = b} {buf = buf} zp zh later) h
  with fresh? held p b
... | no ¬f = ⊥-elim (¬f (zp , zh))
... | yes _ with b ≟ length h
... | no _ = safe-miss
... | yes _ = safe-cons (safe later (proj₁ (allocBuf buf h)))
safe {w = w} {held = held} {p = p} (do-fre {a = a} w>0 full hz later) h
  with writable? w p a
... | no ¬w = ⊥-elim (¬w (w>0 , full))
... | yes _ with 0 <? lookup held a
... | yes pos = ⊥-elim (n>0⇒n≢0 pos hz)
... | no _ with freeCell a h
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
safe {w = w} {p = p} (do-drp {r = r} d _ later) h
  with dropAll? w p r
... | no ¬d = ⊥-elim (¬d d)
... | yes _ = safe later h

held-blocks-write : ∀ {w held p acts held' p' a i v} →
  0 < lookup held a →
  ¬ Auth w held p (wr a i v ∷ acts) held' p'
held-blocks-write {w = w} {held = held} {p = p} {a = a} held>0 auth =
  let hp , eq = auth-comp auth
  in reader-excludes-write auth held>0
       (writable
         (share-pos-whole {w = w} {held = held} {p = p} {hp = hp} {a = a}
            eq held>0)
         (write-full auth))

-- Closed use. The two halves compose, and the reader is not a writer.
halves-⋆ : (1 ∷ []) ⋆[ 2 ] (1 ∷ []) ≡ just (2 ∷ [])
halves-⋆ = refl

half≤ : All≤ 2 (1 ∷ [])
half≤ zero    = s≤s z≤n
half≤ (suc _) = z≤n

halves-auth : Auth 2 (1 ∷ []) (1 ∷ []) [] (1 ∷ []) (1 ∷ [])
halves-auth = done half≤ half≤ ((2 ∷ []) , halves-⋆)

halves-not-writable : ¬ Writable 2 (lookup (1 ∷ []) 0)
halves-not-writable = reader-excludes-write {a = 0} halves-auth (s≤s z≤n)

halves-end-not-writable : ¬ Writable 2 (lookup (1 ∷ []) 0)
halves-end-not-writable = reader-excludes-write-end {a = 0} halves-auth (s≤s z≤n)

-- The reported counterexample. A complementary reader beside a local
-- writer does not compose, so it is not an `Auth` derivation. The
-- continuation may be any program: the write does not change the maps.
overlap-⋆ : (1 ∷ []) ⋆[ 2 ] (2 ∷ []) ≡ nothing
overlap-⋆ = refl

overlap-no-auth : ∀ {acts held' p'} →
  ¬ Auth 2 (1 ∷ []) (2 ∷ []) (wr 0 0 7 ∷ acts) held' p'
overlap-no-auth (do-wr _ _ later) =
  let _ , eq = auth-comp later
  in nothing≢just (trans (sym overlap-⋆) eq)

overlap-refuted :
  ¬ Auth 2 (1 ∷ []) (2 ∷ []) (wr 0 0 7 ∷ []) (1 ∷ []) (2 ∷ [])
overlap-refuted = held-blocks-write (s≤s z≤n)

-- The same program on a live cell. The local share is the whole, so
-- `writeCell` would store 7. The complementary share is positive, so
-- `step` and `exec` refuse and leave that heap unchanged. A free of
-- the same address is refused the same way.
overlap-live : Heap
overlap-live = live (0 ∷ []) ∷ []

overlap-would-write :
  writeCell 0 0 7 overlap-live ≡ just (live (7 ∷ []) ∷ [])
overlap-would-write = refl

overlap-step-refused :
  step 2 (wr 0 0 7) (1 ∷ []) (2 ∷ []) overlap-live
    ≡ halt refused overlap-live
overlap-step-refused =
  held-refuses-write {w = 2} {held = 1 ∷ []} {p = 2 ∷ []}
    {h = overlap-live} {a = 0} {i = 0} {v = 7} (s≤s z≤n)

overlap-exec-refused :
  exec 2 (wr 0 0 7 ∷ []) (1 ∷ []) (2 ∷ []) overlap-live
    ≡ stop refused overlap-live
overlap-exec-refused =
  held-refuses-exec {w = 2} {held = 1 ∷ []} {p = 2 ∷ []}
    {h = overlap-live} {a = 0} {i = 0} {v = 7} {xs = []} (s≤s z≤n)

overlap-free-step-refused :
  step 2 (fre 0) (1 ∷ []) (2 ∷ []) overlap-live ≡ halt refused overlap-live
overlap-free-step-refused =
  held-refuses-free {w = 2} {held = 1 ∷ []} {p = 2 ∷ []}
    {h = overlap-live} {a = 0} (s≤s z≤n)

overlap-free-exec-refused :
  exec 2 (fre 0 ∷ []) (1 ∷ []) (2 ∷ []) overlap-live ≡ stop refused overlap-live
overlap-free-exec-refused =
  held-refuses-exec-free {w = 2} {held = 1 ∷ []} {p = 2 ∷ []}
    {h = overlap-live} {a = 0} {xs = []} (s≤s z≤n)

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
onlyrw-fixed (done _ _ _) orw-[] = refl , refl
onlyrw-fixed (do-rd _ later) (orw-rd orw) = onlyrw-fixed later orw
onlyrw-fixed (do-wr _ _ later) (orw-wr orw) = onlyrw-fixed later orw
onlyrw-fixed (do-alc _ _ _) ()
onlyrw-fixed (do-fre _ _ _ _) ()
onlyrw-fixed (do-spl _ _ _ _) ()
onlyrw-fixed (do-jn _ _ _ _ _) ()
onlyrw-fixed (do-drp _ _ _) ()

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
disj-empty (done _ _ _) = disj-[]
disj-empty (do-rd _ later) = disj-rd (disj-empty later)
disj-empty (do-wr _ _ later) = disj-wr (disj-empty later)
disj-empty (do-fre _ _ _ later) = disj-fre (disj-empty later)
disj-empty (do-spl _ _ _ later) = disj-spl (disj-empty later)
disj-empty (do-jn _ _ _ _ later) = disj-jn refl (disj-empty later)
disj-empty (do-alc _ _ later) = disj-alc refl (disj-empty later)
disj-empty {w = w} (do-drp {p = p} d _ later) =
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

-- A drop of `k` to `q`, beside a frame share `m`. `keep` stays `keep`.
-- `lose` is a strictly smaller residual, so it stays strict, which
-- needs `k + m < w`.
frame-drop1 : ∀ {w k q m} →
  Drop1 w k q →
  (k ≢ q → k + m < w) →
  Drop1 w (k + m) (q + m)
frame-drop1 keep _ = keep
frame-drop1 {k = k} {q = q} {m = m} (lose _ q<k) strict =
  lose (strict (λ eq → <-irrefl (sym eq) q<k))
       (+-mono-<-≤ q<k ≤-refl)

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
-- `held ⋆ pf` is required because the result is an `Auth` derivation.
-- Each step preserves it: read and write keep both maps, split and
-- join and allocation and free update them by the forward lemmas, and
-- a drop shrinks the framed local map under the same complement.
------------------------------------------------------------------------

frame : ∀ {w held p f pf hpf acts held' p'} →
  Auth w held p acts held' p' →
  p ⋆[ w ] f ≡ just pf →
  held ⋆[ w ] pf ≡ just hpf →
  Disj w f held p acts →
  Σ (List Act × Perm) (λ (acts' , pf') →
    p' ⋆[ w ] f ≡ just pf' ×
    SamePhys acts acts' ×
    Auth w held pf acts' held' pf')
frame {w = w} {p = p} {f = f} {pf = pf} {hpf = hpf}
      (done held≤ _ _) eq eqH disj-[] =
  ([] , pf) , eq , sp-[] ,
  done held≤ (all≤-⋆ {w = w} {p = p} {q = f} {r = pf} eq) (hpf , eqH)
frame {w = w} {p = p} {f = f} {pf = pf}
      (do-rd {a = a} {i = i} pos later) eq eqH (disj-rd d)
  with frame later eq eqH d
... | (acts' , pf') , eq' , sp , auth' =
  (rd a i ∷ acts' , pf') , eq' , sp-rd sp ,
  do-rd (share-pos {w = w} {p = p} {f = f} {pf = pf} {a = a} pos eq) auth'
frame {w = w} {p = p} {f = f} {pf = pf}
      (do-wr {a = a} {i = i} {v = v} w>0 full later) eq eqH (disj-wr d)
  with frame later eq eqH d
... | (acts' , pf') , eq' , sp , auth' =
  (wr a i v ∷ acts' , pf') , eq' , sp-wr sp ,
  do-wr w>0 (frame-full {w = w} {p = p} {f = f} {pf = pf} {a = a} full eq) auth'
frame {w = w} {held = held} {p = p} {f = f} {pf = pf}
      (do-fre {a = a} w>0 full hz later) eq eqH (disj-fre d)
  with owned-excludes {w = w} {p = p} {f = f} {pf = pf} {a = a} full eq
... | eq0
  with ⋆-set {w = w} {p = p} {f = f} {pf = pf} {a = a} {k' = 0} eq eq0 z≤n
... | eqS
  with comp-free {w = w} {held = held} {p = pf} {a = a} eqH
         (frame-full {w = w} {p = p} {f = f} {pf = pf} {a = a} full eq) w>0
... | _ , eqH'
  with frame later eqS eqH' d
... | (acts' , pf') , eq' , sp , auth' =
  (fre a ∷ acts' , pf') , eq' , sp-fre sp ,
  do-fre w>0 (frame-full {w = w} {p = p} {f = f} {pf = pf} {a = a} full eq)
         hz auth'
frame {w = w} {held = held} {p = p} {f = f} {pf = pf}
      (do-spl {a = a} {k = k} {m = m} full eqh sum later) eq eqH (disj-spl d)
  with owned-excludes {w = w} {p = p} {f = f} {pf = pf} {a = a} full eq
... | eq0
  with ⋆-set {w = w} {p = p} {f = f} {pf = pf} {a = a} {k' = k} eq eq0
         (subst (λ n → k ≤ n) sum (m≤m+n k m))
... | eqS
  with comp-spl {w = w} {held = held} {p = pf} {a = a} {k = k} {m = m}
         eqH eqh
         (frame-full {w = w} {p = p} {f = f} {pf = pf} {a = a} full eq) sum
... | _ , eqH'
  with frame later eqS eqH' d
... | (acts' , pf') , eq' , sp , auth' =
  (spl a k m ∷ acts' , pf') , eq' , sp-spl sp ,
  do-spl (frame-full {w = w} {p = p} {f = f} {pf = pf} {a = a} full eq)
         eqh sum auth'
frame {w = w} {held = held} {p = p} {f = f} {pf = pf}
      (do-jn {a = a} {k = k} {m = m} eqp eqh sum w>0 later) eq eqH (disj-jn eq0 d)
  with ⋆-set {w = w} {p = p} {f = f} {pf = pf} {a = a} {k' = w} eq eq0 ≤-refl
... | eqS
  with comp-jn {w = w} {held = held} {p = pf} {a = a} {k = k} {m = m} eqH eqh
         (trans (lookup-⋆-zero {w = w} {p = p} {f = f} {pf = pf} {a = a} eq0 eq) eqp)
         sum
... | _ , eqH'
  with frame later eqS eqH' d
... | (acts' , pf') , eq' , sp , auth' =
  (jn a k m ∷ acts' , pf') , eq' , sp-jn sp ,
  do-jn (trans (lookup-⋆-zero {w = w} {p = p} {f = f} {pf = pf} {a = a} eq0 eq) eqp)
        eqh sum w>0 auth'
frame {w = w} {held = held} {p = p} {f = f} {pf = pf}
      (do-alc {a = a} {buf = buf} zp zh later) eq eqH (disj-alc eq0 d)
  with ⋆-set {w = w} {p = p} {f = f} {pf = pf} {a = a} {k' = w} eq eq0 ≤-refl
... | eqS
  with comp-alc {w = w} {held = held} {p = pf} {a = a} eqH zh
         (trans (lookup-⋆-zero {w = w} {p = p} {f = f} {pf = pf} {a = a} eq0 eq) zp)
... | _ , eqH'
  with frame later eqS eqH' d
... | (acts' , pf') , eq' , sp , auth' =
  (alc a buf ∷ acts' , pf') , eq' , sp-alc sp ,
  do-alc (trans (lookup-⋆-zero {w = w} {p = p} {f = f} {pf = pf} {a = a} eq0 eq) zp)
         zh auth'
frame {w = w} {held = held} {p = p} {f = f} {pf = pf} {hpf = hpf}
      (do-drp {r = r} d _ later) eq eqH (disj-drp strict cont)
  with drop-frame {w = w} {p = p} {f = f} {pf = pf} {r = r} eq d strict
... | rf , eqr , dropf
  with comp-drop {w = w} {held = held} {p = pf} {r = rf} eqH dropf
... | _ , eqH'
  with frame later eqr eqH' cont
... | (acts' , pf') , eq' , sp , auth' =
  (drp rf ∷ acts' , pf') , eq' , sp-drp sp ,
  do-drp dropf (hpf , eqH) auth'

-- Read/write corollary. The maps at the end are the maps at the start.
-- The complement must compose with the framed local map.
frame-rw : ∀ {w held p f pf hpf acts} →
  Auth w held p acts held p →
  OnlyRW acts →
  p ⋆[ w ] f ≡ just pf →
  held ⋆[ w ] pf ≡ just hpf →
  Auth w held pf acts held pf
frame-rw auth orw eq eqH
  with frame auth eq eqH (disj-only orw)
... | (acts' , pf') , eq' , sp , auth'
  rewrite same-only orw sp | just-inj (trans (sym eq) eq') = auth'

-- A suffix of shares after a zero prefix as long as `p`. The end
-- equation is the composite with that same padded map. It is `p' ++ s`
-- when the program does not change the length of `p`. Allocation and
-- `set` can change that length, so the theorem states the composite.
-- The complement must compose with `p ++ s`.
frame-suffix : ∀ {w held p s hps acts held' p'} →
  Auth w held p acts held' p' →
  All≤ w s →
  held ⋆[ w ] (p ++ s) ≡ just hps →
  Disj w (pad (length p) s) held p acts →
  Σ (List Act × Perm) (λ (acts' , pf') →
    p' ⋆[ w ] pad (length p) s ≡ just pf' ×
    SamePhys acts acts' ×
    Auth w held (p ++ s) acts' held' pf')
frame-suffix {w = w} {p = p} {s = s} auth s≤ eqH d
  with auth-≤ auth
... | _ , p≤ = frame auth (⋆-pad {w = w} {p = p} {s = s} p≤ s≤) eqH d

-- The same suffix on a read/write program. The end map is the append.
frame-suffix-rw : ∀ {w held p s hps acts} →
  Auth w held p acts held p →
  OnlyRW acts →
  All≤ w s →
  held ⋆[ w ] (p ++ s) ≡ just hps →
  Auth w held (p ++ s) acts held (p ++ s)
frame-suffix-rw {w = w} {p = p} {s = s} auth orw s≤ eqH
  with auth-≤ auth
... | _ , p≤ =
  frame-rw auth orw (⋆-pad {w = w} {p = p} {s = s} p≤ s≤) eqH

-- `held ⋆ p` and `p ⋆ f` do not give `held ⋆ pf`. At whole 2 each pair
-- of halves composes, and the framed local share is the whole, which
-- does not compose with the remaining half.
frame-comp-gap :
  ((1 ∷ []) ⋆[ 2 ] (1 ∷ []) ≡ just (2 ∷ [])) ×
  ((1 ∷ []) ⋆[ 2 ] (2 ∷ []) ≡ nothing)
frame-comp-gap = refl , refl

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
frame-slot {a = a} (done _ _ _) _ disj-[] _ = refl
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
           (auth@(do-wr {acts = acts} {a = b} {i = i} {v = v} w>0 full later))
           eq (disj-wr d) fpos
  with writable? w p b
... | no ¬w = ⊥-elim (¬w (w>0 , full))
... | yes _ with 0 <? lookup held b
... | yes pos = ⊥-elim (n>0⇒n≢0 pos (auth-write-clear auth))
... | no _ with writeCell b i v h in weq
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
           (do-fre {acts = acts} {a = b} w>0 full hz later) eq (disj-fre d) fpos
  with writable? w p b
... | no ¬w = ⊥-elim (¬w (w>0 , full))
... | yes _ with 0 <? lookup held b
... | yes pos = ⊥-elim (n>0⇒n≢0 pos hz)
... | no _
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
           (do-drp {r = r} dr _ later) eq (disj-drp _ d) fpos
  with dropAll? w p r
... | no ¬d = ⊥-elim (¬d dr)
... | yes _ =
  frame-slot {held = held} {p = r} {h = h} {a = a} later
    (drop-⋆ {w = w} {p = p} {f = f} {pf = pf} {r = r} eq dr) d fpos

-- Read/write: a cell the local map does not fully own stays.
-- `done` repeats the start maps at the end. Match it while those
-- two occurrences are different variables.
done-stable : ∀ {w held p held' p' h a} →
  Auth w held p [] held' p' →
  slot h a ≡ slot (heapOf (exec w [] held p h)) a
done-stable (done _ _ _) = refl

rw-stable : ∀ {w held p acts h a} →
  Auth w held p acts held p →
  OnlyRW acts →
  lookup p a ≢ w →
  slot h a ≡ slot (heapOf (exec w acts held p h)) a
rw-stable {acts = []} {h = h} {a = a} auth _ _ =
  done-stable {h = h} {a = a} auth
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
          (auth@(do-wr {acts = acts} {a = b} {i = i} {v = v} w>0 full later))
          (orw-wr orw) neq
  with writable? w p b
... | no ¬w = ⊥-elim (¬w (w>0 , full))
... | yes _ with 0 <? lookup held b
... | yes pos = ⊥-elim (n>0⇒n≢0 pos (auth-write-clear auth))
... | no _ with writeCell b i v h in weq
... | nothing = refl
... | just h1 =
  carry-eq {h = h} {h1 = h1} {a = a} {o = wrote b i v}
           {out = exec w acts held p h1}
           (write-other b a i v h h1
             (λ eq → neq (subst (λ z → lookup p z ≡ w) eq full)) weq)
           (rw-stable {held = held} {p = p} {h = h1} {a = a} later orw neq)
rw-stable (do-alc _ _ _) () _
rw-stable (do-fre _ _ _ _) () _
rw-stable (do-spl _ _ _ _) () _
rw-stable (do-jn _ _ _ _ _) () _
rw-stable (do-drp _ _ _) () _

-- A positive complementary share, on a read/write program, rules out
-- the whole local share. Composition is the `Auth` invariant.
-- A join would move that share back into the local map, after which
-- a write is authorized, so this is stated for `OnlyRW`.
held-slot : ∀ {w held p acts h a} →
  Auth w held p acts held p →
  OnlyRW acts →
  0 < lookup held a →
  slot h a ≡ slot (heapOf (exec w acts held p h)) a
held-slot {w = w} {held = held} {p = p} {a = a} auth orw held>0 =
  let hp , eq = auth-comp auth
  in rw-stable auth orw
       (not-full-if-rest {w = w} {p = p} {q = held} {r = hp} {a = a}
         (share-pos-whole {w = w} {held = held} {p = p} {hp = hp} {a = a}
            eq held>0)
         held>0
         (trans (sym (⋆-comm w held p)) eq))

------------------------------------------------------------------------
-- A pre-existing cell that an authorized run changes was written or
-- freed under the whole local share.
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
covered-safe (done _ _ _) _ diff = ⊥-elim (diff refl)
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
             (auth@(do-wr {acts = acts} {a = b} {i = i} {v = v} w>0 full later))
             a< diff
  with writable? w p b
... | no ¬w = ⊥-elim (¬w (w>0 , full))
... | yes _ with 0 <? lookup held b
... | yes pos = ⊥-elim (n>0⇒n≢0 pos (auth-write-clear auth))
... | no _ with writeCell b i v h in weq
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
             (do-fre {acts = acts} {a = b} w>0 full hz later) a< diff
  with writable? w p b
... | no ¬w = ⊥-elim (¬w (w>0 , full))
... | yes _ with 0 <? lookup held b
... | yes pos = ⊥-elim (n>0⇒n≢0 pos hz)
... | no _ with freeCell b h in feq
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
             (do-drp {r = r} d _ later) a< diff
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
erase-agrees (done _ _ _) _ = agree-done
erase-agrees {w = w} {p = p} (do-rd {a = a} {i = i} pos later) h
  with 0 <? lookup p a
... | no ¬p = ⊥-elim (¬p pos)
... | yes _ with readCell a i h
... | nothing = agree-miss
... | just _  = agree0-cons (erase-agrees later h)
erase-agrees {w = w} {held = held} {p = p}
             (auth@(do-wr {a = a} {i = i} {v = v} w>0 full later)) h
  with writable? w p a
... | no ¬w = ⊥-elim (¬w (w>0 , full))
... | yes _ with 0 <? lookup held a
... | yes pos = ⊥-elim (n>0⇒n≢0 pos (auth-write-clear auth))
... | no _ with writeCell a i v h
... | nothing = agree-miss
... | just h1 = agree0-cons (erase-agrees later h1)
erase-agrees {w = w} {held = held} {p = p}
             (do-alc {a = b} {buf = buf} zp zh later) h
  with fresh? held p b
... | no ¬f = ⊥-elim (¬f (zp , zh))
... | yes _ with b ≟ length h
... | no _  = agree-miss
... | yes _ = agree0-cons (erase-agrees later (proj₁ (allocBuf buf h)))
erase-agrees {w = w} {held = held} {p = p}
             (do-fre {a = a} w>0 full hz later) h
  with writable? w p a
... | no ¬w = ⊥-elim (¬w (w>0 , full))
... | yes _ with 0 <? lookup held a
... | yes pos = ⊥-elim (n>0⇒n≢0 pos hz)
... | no _ with freeCell a h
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
erase-agrees {w = w} {p = p} (do-drp {r = r} d _ later) h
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
