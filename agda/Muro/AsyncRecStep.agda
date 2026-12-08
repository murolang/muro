------------------------------------------------------------------------
-- Declarative steps of a recursive asynchronous meeting.
--
-- `_↦ʳ_` is an inductive relation on the configurations of
-- `Muro.AsyncRec`. A send enqueues at the back when the outgoing
-- queue is shorter than the buffer. A receive dequeues a head of
-- the tag, label, bit, or arm the block names. A full queue waits.
-- An empty queue waits. A head of the wrong shape is not a step.
--
-- The relation does not mention the search. `view`, `merge`,
-- `reactL`, `reactR`, `onL`, `onR`, `explore`, `okB`, and `budget`
-- are used only in the bridges that follow the rules.
-- `At` reads the code table. `InAlpha` reads the alphabet.
-- `AtA` reads one alphabet entry. `FitsTag`, `ArmAt`, and `ConOfA`
-- are the payload conditions. `snoc`, `nth`, and `setNth` are the
-- list operations.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.AsyncRecStep where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; s≤s; z≤n)
open import Data.Product using (Σ; _×_; _,_)
open import Data.String.Base using (String)
open import Data.String.Properties using (_==_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; subst; cong; inspect; [_])
open import Relation.Nullary.Negation.Core using (¬_)

open import Muro.AsyncRec
open Graph

false≢true : false ≡ true → ⊥
false≢true ()

true≢false : true ≡ false → ⊥
true≢false ()

nothing≢just : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
nothing≢just ()

just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
just-inj refl = refl

zero≢suc : ∀ {k} → just zero ≡ just (suc k) → ⊥
zero≢suc ()

------------------------------------------------------------------------
-- Where a block sits in the code table. `lookB` is this projection.
------------------------------------------------------------------------

data At : List Block → ℕ → Block → Set where
  at-here  : ∀ {b bs} → At (b ∷ bs) zero b
  at-there : ∀ {n b bs c} → At bs n c → At (b ∷ bs) (suc n) c

at-sound : ∀ {bs i b} → At bs i b → lookB bs i ≡ just b
at-sound at-here = refl
at-sound (at-there p) = at-sound p

at-complete : ∀ {bs i b} → lookB bs i ≡ just b → At bs i b
at-complete {[]} ()
at-complete {_ ∷ _} {zero} refl = at-here
at-complete {_ ∷ bs} {suc n} eq = at-there (at-complete {bs} {n} eq)

------------------------------------------------------------------------
-- A position in the alphabet. `eqA` is equality of atoms. `findA`
-- is the search this relation replaces.
------------------------------------------------------------------------

data InGo (i : ℕ) (a : Atom) : List Atom → ℕ → Set where
  ingo-here  : ∀ {x xs} → eqA a x ≡ true → InGo i a (x ∷ xs) i
  ingo-there : ∀ {x xs k} → eqA a x ≡ false →
               InGo (suc i) a xs k → InGo i a (x ∷ xs) k

InAlpha : Atom → List Atom → ℕ → Set
InAlpha a as k = InGo zero a as k

inGo-sound : ∀ {i a as k} → InGo i a as k → findGo i a as ≡ just k
inGo-sound {a = a} (ingo-here {x = x} eq) with eqA a x
... | true = refl
... | false = ⊥-elim (false≢true eq)
inGo-sound {a = a} (ingo-there {x = x} eq p) with eqA a x
... | true = ⊥-elim (true≢false eq)
... | false = inGo-sound p

inGo-complete : ∀ {i a as k} → findGo i a as ≡ just k → InGo i a as k
inGo-complete {as = []} ()
inGo-complete {i} {a} {x ∷ xs} eq with eqA a x in b
... | true = subst (λ k → InGo i a (x ∷ xs) k) (just-inj eq) (ingo-here b)
... | false = ingo-there b (inGo-complete eq)

in-sound : ∀ {a as k} → InAlpha a as k → findA a as ≡ just k
in-sound p = inGo-sound p

in-complete : ∀ {a as k} → findA a as ≡ just k → InAlpha a as k
in-complete eq = inGo-complete eq

------------------------------------------------------------------------
-- One alphabet entry. `nthA` is this projection.
------------------------------------------------------------------------

data AtA : List Atom → ℕ → Atom → Set where
  ata-here  : ∀ {a as} → AtA (a ∷ as) zero a
  ata-there : ∀ {n a as b} → AtA as n b → AtA (a ∷ as) (suc n) b

ata-sound : ∀ {as n a} → AtA as n a → nthA as n ≡ just a
ata-sound ata-here = refl
ata-sound (ata-there p) = ata-sound p

ata-complete : ∀ {as n a} → nthA as n ≡ just a → AtA as n a
ata-complete {[]} ()
ata-complete {_ ∷ _} {zero} refl = ata-here
ata-complete {_ ∷ as} {suc n} eq = ata-there (ata-complete {as} {n} eq)

------------------------------------------------------------------------
-- The buffer has room when the queue is shorter than the capacity.
-- `room` is that comparison as a Boolean. `lt` is its recursion.
------------------------------------------------------------------------

lt-sound : ∀ m n → m < n → lt m n ≡ true
lt-sound zero (suc _) (s≤s _) = refl
lt-sound (suc m) (suc n) (s≤s le) = lt-sound m n le

lt-complete : ∀ m n → lt m n ≡ true → m < n
lt-complete zero (suc _) _ = s≤s z≤n
lt-complete (suc m) (suc n) eq = s≤s (lt-complete m n eq)
lt-complete zero zero ()
lt-complete (suc _) zero ()

-- Hidden so a caller that also mentions the queue length does not
-- unfold `lt` and invert it.
abstract
  room-sound : ∀ {cap q} → length q < cap → room cap q ≡ true
  room-sound {cap} {q} le = lt-sound (length q) cap le

abstract
  room-complete : ∀ {cap q} → room cap q ≡ true → length q < cap
  room-complete {cap} {q} eq = lt-complete (length q) cap eq

------------------------------------------------------------------------
-- A slot holds alphabet index `k` when the environment stores `suc k`.
-- `slotVal` is that projection: empty is `zero`, and a missing slot
-- is `nothing`.
------------------------------------------------------------------------

slot-sound : ∀ {env s k} → nth env s ≡ just (suc k) → slotVal env s ≡ just k
slot-sound {env} {s} {k = k} eq with nth env s | eq
... | just (suc .k) | refl = refl
... | just zero | ()
... | nothing | ()

-- Hidden so a caller that has already matched `slotVal` does not
-- invert `nth` to recover the environment.
abstract
  slot-complete : ∀ {env s k} → slotVal env s ≡ just k → nth env s ≡ just (suc k)
  slot-complete {env} {s} {k} eq with nth env s
  ... | nothing = ⊥-elim (nothing≢just eq)
  ... | just zero = ⊥-elim (nothing≢just eq)
  ... | just (suc i) = cong (λ n → just (suc n)) (just-inj eq)

------------------------------------------------------------------------
-- A tag admits an atom. `fits` is this match.
------------------------------------------------------------------------

data FitsTag : Tag → Atom → Set where
  fit-nat : ∀ {n} → FitsTag tagNat (aNat n)
  fit-bit : ∀ {b} → FitsTag tagBit (aBit b)
  fit-dat : ∀ {d s} → FitsTag (tagDat d) (aCon s)

fits-sound : ∀ {t a} → FitsTag t a → fits t a ≡ true
fits-sound fit-nat = refl
fits-sound fit-bit = refl
fits-sound fit-dat = refl

fits-complete : ∀ {t a} → fits t a ≡ true → FitsTag t a
fits-complete {tagNat} {aNat _} _ = fit-nat
fits-complete {tagNat} {aBit _} ()
fits-complete {tagNat} {aCon _} ()
fits-complete {tagBit} {aNat _} ()
fits-complete {tagBit} {aBit _} _ = fit-bit
fits-complete {tagBit} {aCon _} ()
fits-complete {tagDat _} {aNat _} ()
fits-complete {tagDat _} {aBit _} ()
fits-complete {tagDat _} {aCon _} _ = fit-dat

------------------------------------------------------------------------
-- A constructor atom carries its name. `conOf` is this match.
------------------------------------------------------------------------

data ConOfA : Atom → String → Set where
  con-of : ∀ {s} → ConOfA (aCon s) s

con-sound : ∀ {a s} → ConOfA a s → conOf a ≡ just s
con-sound con-of = refl

con-complete : ∀ {a s} → conOf a ≡ just s → ConOfA a s
con-complete {aNat _} ()
con-complete {aBit _} ()
con-complete {aCon _} refl = con-of

------------------------------------------------------------------------
-- An arm list selects the continuation of a name. `_==_` is string
-- equality. `armTo` is the search this relation replaces.
------------------------------------------------------------------------

data ArmAt (name : String) : List (String × ℕ) → ℕ → Set where
  arm-here  : ∀ {y j rest} → (name == y) ≡ true →
              ArmAt name ((y , j) ∷ rest) j
  arm-there : ∀ {y j rest k} → (name == y) ≡ false →
              ArmAt name rest k → ArmAt name ((y , j) ∷ rest) k

arm-sound : ∀ {name arms j} → ArmAt name arms j → armTo name arms ≡ just j
arm-sound {name} (arm-here {y = y} eq) with name == y
... | true = refl
... | false = ⊥-elim (false≢true eq)
arm-sound {name} (arm-there {y = y} eq p) with name == y
... | true = ⊥-elim (true≢false eq)
... | false = arm-sound p

arm-complete : ∀ {name arms j} → armTo name arms ≡ just j → ArmAt name arms j
arm-complete {arms = []} ()
arm-complete {name} {(y , j0) ∷ rest} eq with name == y in b
... | true = subst (ArmAt name ((y , j0) ∷ rest)) (just-inj eq) (arm-here b)
... | false = arm-there b (arm-complete eq)

------------------------------------------------------------------------
-- Halted blocks. `isHalt` is this pair of constructors.
------------------------------------------------------------------------

data Halted : Block → Set where
  h-done : Halted bDone
  h-stop : Halted bStop

isHalt-complete : ∀ b → isHalt b ≡ true → Halted b
isHalt-complete bDone _ = h-done
isHalt-complete bStop _ = h-stop
isHalt-complete (bPut _ _) ()
isHalt-complete (bEcho _ _) ()
isHalt-complete (bGrow _ _) ()
isHalt-complete (bGet _ _ _) ()
isHalt-complete (bPick0 _) ()
isHalt-complete (bPick1 _) ()
isHalt-complete (bCover _ _) ()
isHalt-complete (bIget _ _ _) ()
isHalt-complete (bMget _ _ _) ()

isHalt-sound : ∀ {b} → Halted b → isHalt b ≡ true
isHalt-sound h-done = refl
isHalt-sound h-stop = refl

------------------------------------------------------------------------
-- The step. `snoc` appends one token. `nth` reads a slot. `setNth`
-- writes a slot. The tail `rest` is the queue without its head.
------------------------------------------------------------------------

data _↦ʳ_ {g : Graph} : RConf → RConf → Set where
  -- `InAlpha` meets `findA` by `in-sound` and `in-complete`.
  -- `length < cap` meets `room` by `room-sound` and `room-complete`.
  put-l : ∀ {il ir l2r r2l el er a i k} →
          At (codeL g) il (bPut a i) →
          InAlpha a (alpha g) k →
          length l2r < cap g →
          rc il ir l2r r2l el er ↦ʳ rc i ir (snoc l2r (pay k)) r2l el er
  put-r : ∀ {il ir l2r r2l el er a i k} →
          At (codeR g) ir (bPut a i) →
          InAlpha a (alpha g) k →
          length r2l < cap g →
          rc il ir l2r r2l el er ↦ʳ rc il i l2r (snoc r2l (pay k)) el er

  -- `nth env s ≡ just (suc k)` meets `slotVal` by `slot-sound` and
  -- `slot-complete`. The queued token is the index already stored.
  echo-l : ∀ {il ir l2r r2l el er s i k} →
           At (codeL g) il (bEcho s i) →
           nth el s ≡ just (suc k) →
           length l2r < cap g →
           rc il ir l2r r2l el er ↦ʳ rc i ir (snoc l2r (pay k)) r2l el er
  echo-r : ∀ {il ir l2r r2l el er s i k} →
           At (codeR g) ir (bEcho s i) →
           nth er s ≡ just (suc k) →
           length r2l < cap g →
           rc il ir l2r r2l el er ↦ʳ rc il i l2r (snoc r2l (pay k)) el er

  -- The stored atom is a nat. The sent index is `suc` of that nat
  -- inside the alphabet.
  grow-l : ∀ {il ir l2r r2l el er s i k m j} →
           At (codeL g) il (bGrow s i) →
           nth el s ≡ just (suc k) →
           AtA (alpha g) k (aNat m) →
           InAlpha (aNat (suc m)) (alpha g) j →
           length l2r < cap g →
           rc il ir l2r r2l el er ↦ʳ rc i ir (snoc l2r (pay j)) r2l el er
  grow-r : ∀ {il ir l2r r2l el er s i k m j} →
           At (codeR g) ir (bGrow s i) →
           nth er s ≡ just (suc k) →
           AtA (alpha g) k (aNat m) →
           InAlpha (aNat (suc m)) (alpha g) j →
           length r2l < cap g →
           rc il ir l2r r2l el er ↦ʳ rc il i l2r (snoc r2l (pay j)) el er

  -- The label is the Boolean the choice wrote.
  pick0-l : ∀ {il ir l2r r2l el er i} →
            At (codeL g) il (bPick0 i) →
            length l2r < cap g →
            rc il ir l2r r2l el er ↦ʳ rc i ir (snoc l2r (lab false)) r2l el er
  pick1-l : ∀ {il ir l2r r2l el er i} →
            At (codeL g) il (bPick1 i) →
            length l2r < cap g →
            rc il ir l2r r2l el er ↦ʳ rc i ir (snoc l2r (lab true)) r2l el er
  pick0-r : ∀ {il ir l2r r2l el er i} →
            At (codeR g) ir (bPick0 i) →
            length r2l < cap g →
            rc il ir l2r r2l el er ↦ʳ rc il i l2r (snoc r2l (lab false)) el er
  pick1-r : ∀ {il ir l2r r2l el er i} →
            At (codeR g) ir (bPick1 i) →
            length r2l < cap g →
            rc il ir l2r r2l el er ↦ʳ rc il i l2r (snoc r2l (lab true)) el er

  -- `AtA` meets `nthA` by `ata-sound` and `ata-complete`.
  -- `FitsTag` meets `fits` by `fits-sound` and `fits-complete`.
  get-l : ∀ {il ir l2r rest el er t s i k a} →
          At (codeL g) il (bGet t s i) →
          AtA (alpha g) k a →
          FitsTag t a →
          rc il ir l2r (pay k ∷ rest) el er ↦ʳ
            rc i ir l2r rest (setNth s (suc k) el) er
  get-r : ∀ {il ir rest r2l el er t s i k a} →
          At (codeR g) ir (bGet t s i) →
          AtA (alpha g) k a →
          FitsTag t a →
          rc il ir (pay k ∷ rest) r2l el er ↦ʳ
            rc il i rest r2l el (setNth s (suc k) er)

  cover0-l : ∀ {il ir l2r rest el er i j} →
             At (codeL g) il (bCover i j) →
             rc il ir l2r (lab false ∷ rest) el er ↦ʳ rc i ir l2r rest el er
  cover1-l : ∀ {il ir l2r rest el er i j} →
             At (codeL g) il (bCover i j) →
             rc il ir l2r (lab true ∷ rest) el er ↦ʳ rc j ir l2r rest el er
  cover0-r : ∀ {il ir rest r2l el er i j} →
             At (codeR g) ir (bCover i j) →
             rc il ir (lab false ∷ rest) r2l el er ↦ʳ rc il i rest r2l el er
  cover1-r : ∀ {il ir rest r2l el er i j} →
             At (codeR g) ir (bCover i j) →
             rc il ir (lab true ∷ rest) r2l el er ↦ʳ rc il j rest r2l el er

  iget0-l : ∀ {il ir l2r rest el er s i j k} →
            At (codeL g) il (bIget s i j) →
            AtA (alpha g) k (aBit false) →
            rc il ir l2r (pay k ∷ rest) el er ↦ʳ
              rc i ir l2r rest (setNth s (suc k) el) er
  iget1-l : ∀ {il ir l2r rest el er s i j k} →
            At (codeL g) il (bIget s i j) →
            AtA (alpha g) k (aBit true) →
            rc il ir l2r (pay k ∷ rest) el er ↦ʳ
              rc j ir l2r rest (setNth s (suc k) el) er
  iget0-r : ∀ {il ir rest r2l el er s i j k} →
            At (codeR g) ir (bIget s i j) →
            AtA (alpha g) k (aBit false) →
            rc il ir (pay k ∷ rest) r2l el er ↦ʳ
              rc il i rest r2l el (setNth s (suc k) er)
  iget1-r : ∀ {il ir rest r2l el er s i j k} →
            At (codeR g) ir (bIget s i j) →
            AtA (alpha g) k (aBit true) →
            rc il ir (pay k ∷ rest) r2l el er ↦ʳ
              rc il j rest r2l el (setNth s (suc k) er)

  -- `ConOfA` meets `conOf` by `con-sound` and `con-complete`.
  -- `ArmAt` meets `armTo` by `arm-sound` and `arm-complete`.
  mget-l : ∀ {il ir l2r rest el er t s arms k a name j} →
           At (codeL g) il (bMget t s arms) →
           AtA (alpha g) k a →
           FitsTag t a →
           ConOfA a name →
           ArmAt name arms j →
           rc il ir l2r (pay k ∷ rest) el er ↦ʳ
             rc j ir l2r rest (setNth s (suc k) el) er
  mget-r : ∀ {il ir rest r2l el er t s arms k a name j} →
           At (codeR g) ir (bMget t s arms) →
           AtA (alpha g) k a →
           FitsTag t a →
           ConOfA a name →
           ArmAt name arms j →
           rc il ir (pay k ∷ rest) r2l el er ↦ʳ
             rc il j rest r2l el (setNth s (suc k) er)

------------------------------------------------------------------------
-- Both instruction pointers are halted blocks and both queues are
-- empty. `done` against `stop` is final.
------------------------------------------------------------------------

data Finalʳ {g : Graph} (c : RConf) : Set where
  fin : ∀ {bl br} →
        At (codeL g) (ilOf c) bl → Halted bl →
        At (codeR g) (irOf c) br → Halted br →
        l2rOf c ≡ [] → r2lOf c ≡ [] →
        Finalʳ c

data Reach↦ {g : Graph} : RConf → RConf → Set where
  ρhere  : ∀ {c} → Reach↦ c c
  ρthere : ∀ {c e d} → _↦ʳ_ {g} c e → Reach↦ {g} e d → Reach↦ {g} c d

Stuckʳ : ∀ {g} → RConf → Set
Stuckʳ {g} c = ¬ Finalʳ {g} c × (∀ d → ¬ (_↦ʳ_ {g} c d))

------------------------------------------------------------------------
-- A checked step is one of these rules.
------------------------------------------------------------------------

go-inj : ∀ {c d} → AGo c ≡ AGo d → c ≡ d
go-inj refl = refl

bad≢go : ∀ {f d} → ABad f ≡ AGo d → ⊥
bad≢go ()

wait≢go : ∀ {d} → AWait ≡ AGo d → ⊥
wait≢go ()

castTo : ∀ {g c d e} → d ≡ e → _↦ʳ_ {g} c d → _↦ʳ_ {g} c e
castTo refl st = st

-- `enqL` cases on `room`. The proof is the same case: the Boolean
-- and `room-sound` are abstracted together, so the true branch is
-- the enqueue and the false branch is `false ≡ true`.
abstract
  sentL : ∀ {g il ir l2r r2l el er t i} →
          length l2r < cap g →
          enqL g (rc il ir l2r r2l el er) t i ≡
            AGo (rc i ir (snoc l2r t) r2l el er)
  sentL {g} {il} {ir} {l2r} {r2l} {el} {er} {t} {i} le
    with room (cap g) l2r | room-sound {cap = cap g} {q = l2r} le
  ... | true | _ = refl
  ... | false | p = ⊥-elim (false≢true p)

abstract
  sentR : ∀ {g il ir l2r r2l el er t i} →
          length r2l < cap g →
          enqR g (rc il ir l2r r2l el er) t i ≡
            AGo (rc il i l2r (snoc r2l t) el er)
  sentR {g} {il} {ir} {l2r} {r2l} {el} {er} {t} {i} le
    with room (cap g) r2l | room-sound {cap = cap g} {q = r2l} le
  ... | true | _ = refl
  ... | false | p = ⊥-elim (false≢true p)

-- Transparent, so a goal of the enqueue equality solves the
-- configuration. `sentL` stays abstract and does not.
enqueueL : ∀ {g il ir l2r r2l el er t i} →
           length l2r < cap g →
           enqL g (rc il ir l2r r2l el er) t i ≡
             AGo (rc i ir (snoc l2r t) r2l el er)
enqueueL {g} {il} {ir} {l2r} {r2l} {el} {er} {t} {i} le =
  sentL {g} {il} {ir} {l2r} {r2l} {el} {er} {t} {i} le

enqueueR : ∀ {g il ir l2r r2l el er t i} →
           length r2l < cap g →
           enqR g (rc il ir l2r r2l el er) t i ≡
             AGo (rc il i l2r (snoc r2l t) el er)
enqueueR {g} {il} {ir} {l2r} {r2l} {el} {er} {t} {i} le =
  sentR {g} {il} {ir} {l2r} {r2l} {el} {er} {t} {i} le

react-put-l : ∀ {g il ir l2r r2l el er a i k} →
              At (codeL g) il (bPut a i) →
              InAlpha a (alpha g) k →
              length l2r < cap g →
              reactL g (rc il ir l2r r2l el er) ≡
                AGo (rc i ir (snoc l2r (pay k)) r2l el er)
react-put-l {g} {il} {ir} {l2r} {r2l} {el} {er} {i = i} {k = k}
          at ina le rewrite at-sound at | in-sound ina =
  enqueueL {g} {il} {ir} {l2r} {r2l} {el} {er} {t = pay k} {i = i} le

react-put-r : ∀ {g il ir l2r r2l el er a i k} →
              At (codeR g) ir (bPut a i) →
              InAlpha a (alpha g) k →
              length r2l < cap g →
              reactR g (rc il ir l2r r2l el er) ≡
                AGo (rc il i l2r (snoc r2l (pay k)) el er)
react-put-r {g} {il} {ir} {l2r} {r2l} {el} {er} {i = i} {k = k}
          at ina le rewrite at-sound at | in-sound ina =
  enqueueR {g} {il} {ir} {l2r} {r2l} {el} {er} {t = pay k} {i = i} le

react-echo-l : ∀ {g il ir l2r r2l el er s i k} →
               At (codeL g) il (bEcho s i) →
               nth el s ≡ just (suc k) →
               length l2r < cap g →
               reactL g (rc il ir l2r r2l el er) ≡
                 AGo (rc i ir (snoc l2r (pay k)) r2l el er)
react-echo-l {g} {il} {ir} {l2r} {r2l} {el} {er} {s} {i} {k} at held le
  rewrite at-sound at with nth el s | held
... | nothing | ()
... | just zero | ()
... | just (suc .k) | refl =
    enqueueL {g} {il} {ir} {l2r} {r2l} {el} {er} {t = pay k} {i} le

react-echo-r : ∀ {g il ir l2r r2l el er s i k} →
               At (codeR g) ir (bEcho s i) →
               nth er s ≡ just (suc k) →
               length r2l < cap g →
               reactR g (rc il ir l2r r2l el er) ≡
                 AGo (rc il i l2r (snoc r2l (pay k)) el er)
react-echo-r {g} {il} {ir} {l2r} {r2l} {el} {er} {s} {i} {k} at held le
  rewrite at-sound at with nth er s | held
... | nothing | ()
... | just zero | ()
... | just (suc .k) | refl =
    enqueueR {g} {il} {ir} {l2r} {r2l} {el} {er} {t = pay k} {i} le

react-grow-l : ∀ {g il ir l2r r2l el er s i k m j} →
               At (codeL g) il (bGrow s i) →
               nth el s ≡ just (suc k) →
               AtA (alpha g) k (aNat m) →
               InAlpha (aNat (suc m)) (alpha g) j →
               length l2r < cap g →
               reactL g (rc il ir l2r r2l el er) ≡
                 AGo (rc i ir (snoc l2r (pay j)) r2l el er)
react-grow-l {g} {il} {ir} {l2r} {r2l} {el} {er} {s} {i} {k} {m} {j}
          at held ata ina le
  rewrite at-sound at with nth el s | held
... | nothing | ()
... | just zero | ()
... | just (suc .k) | refl with nthA (alpha g) k | ata-sound ata
... | nothing | ()
... | just (aBit _) | ()
... | just (aCon _) | ()
... | just (aNat .m) | refl with findA (aNat (suc m)) (alpha g) | in-sound ina
... | nothing | ()
... | just .j | refl =
    enqueueL {g} {il} {ir} {l2r} {r2l} {el} {er} {t = pay j} {i} le

react-grow-r : ∀ {g il ir l2r r2l el er s i k m j} →
               At (codeR g) ir (bGrow s i) →
               nth er s ≡ just (suc k) →
               AtA (alpha g) k (aNat m) →
               InAlpha (aNat (suc m)) (alpha g) j →
               length r2l < cap g →
               reactR g (rc il ir l2r r2l el er) ≡
                 AGo (rc il i l2r (snoc r2l (pay j)) el er)
react-grow-r {g} {il} {ir} {l2r} {r2l} {el} {er} {s} {i} {k} {m} {j}
          at held ata ina le
  rewrite at-sound at with nth er s | held
... | nothing | ()
... | just zero | ()
... | just (suc .k) | refl with nthA (alpha g) k | ata-sound ata
... | nothing | ()
... | just (aBit _) | ()
... | just (aCon _) | ()
... | just (aNat .m) | refl with findA (aNat (suc m)) (alpha g) | in-sound ina
... | nothing | ()
... | just .j | refl =
    enqueueR {g} {il} {ir} {l2r} {r2l} {el} {er} {t = pay j} {i} le

react-pick0-l : ∀ {g il ir l2r r2l el er i} →
                At (codeL g) il (bPick0 i) →
                length l2r < cap g →
                reactL g (rc il ir l2r r2l el er) ≡
                  AGo (rc i ir (snoc l2r (lab false)) r2l el er)
react-pick0-l {g} {il} {ir} {l2r} {r2l} {el} {er} {i} at le
  rewrite at-sound at =
  enqueueL {g} {il} {ir} {l2r} {r2l} {el} {er} {t = lab false} {i} le

react-pick1-l : ∀ {g il ir l2r r2l el er i} →
                At (codeL g) il (bPick1 i) →
                length l2r < cap g →
                reactL g (rc il ir l2r r2l el er) ≡
                  AGo (rc i ir (snoc l2r (lab true)) r2l el er)
react-pick1-l {g} {il} {ir} {l2r} {r2l} {el} {er} {i} at le
  rewrite at-sound at =
  enqueueL {g} {il} {ir} {l2r} {r2l} {el} {er} {t = lab true} {i} le

react-pick0-r : ∀ {g il ir l2r r2l el er i} →
                At (codeR g) ir (bPick0 i) →
                length r2l < cap g →
                reactR g (rc il ir l2r r2l el er) ≡
                  AGo (rc il i l2r (snoc r2l (lab false)) el er)
react-pick0-r {g} {il} {ir} {l2r} {r2l} {el} {er} {i} at le
  rewrite at-sound at =
  enqueueR {g} {il} {ir} {l2r} {r2l} {el} {er} {t = lab false} {i} le

react-pick1-r : ∀ {g il ir l2r r2l el er i} →
                At (codeR g) ir (bPick1 i) →
                length r2l < cap g →
                reactR g (rc il ir l2r r2l el er) ≡
                  AGo (rc il i l2r (snoc r2l (lab true)) el er)
react-pick1-r {g} {il} {ir} {l2r} {r2l} {el} {er} {i} at le
  rewrite at-sound at =
  enqueueR {g} {il} {ir} {l2r} {r2l} {el} {er} {t = lab true} {i} le

react-get-l : ∀ {g il ir l2r rest el er t s i k a} →
              At (codeL g) il (bGet t s i) →
              AtA (alpha g) k a →
              FitsTag t a →
              reactL g (rc il ir l2r (pay k ∷ rest) el er) ≡
                AGo (rc i ir l2r rest (setNth s (suc k) el) er)
react-get-l {g} {t = t} {k = k} {a = a} at ata fit
  rewrite at-sound at with nthA (alpha g) k | ata-sound ata
... | nothing | ()
... | just .a | refl with fits t a | fits-sound fit
... | false | ()
... | true | refl = refl

react-get-r : ∀ {g il ir rest r2l el er t s i k a} →
              At (codeR g) ir (bGet t s i) →
              AtA (alpha g) k a →
              FitsTag t a →
              reactR g (rc il ir (pay k ∷ rest) r2l el er) ≡
                AGo (rc il i rest r2l el (setNth s (suc k) er))
react-get-r {g} {t = t} {k = k} {a = a} at ata fit
  rewrite at-sound at with nthA (alpha g) k | ata-sound ata
... | nothing | ()
... | just .a | refl with fits t a | fits-sound fit
... | false | ()
... | true | refl = refl

react-cover0-l : ∀ {g il ir l2r rest el er i j} →
                 At (codeL g) il (bCover i j) →
                 reactL g (rc il ir l2r (lab false ∷ rest) el er) ≡
                   AGo (rc i ir l2r rest el er)
react-cover0-l at rewrite at-sound at = refl

react-cover1-l : ∀ {g il ir l2r rest el er i j} →
                 At (codeL g) il (bCover i j) →
                 reactL g (rc il ir l2r (lab true ∷ rest) el er) ≡
                   AGo (rc j ir l2r rest el er)
react-cover1-l at rewrite at-sound at = refl

react-cover0-r : ∀ {g il ir rest r2l el er i j} →
                 At (codeR g) ir (bCover i j) →
                 reactR g (rc il ir (lab false ∷ rest) r2l el er) ≡
                   AGo (rc il i rest r2l el er)
react-cover0-r at rewrite at-sound at = refl

react-cover1-r : ∀ {g il ir rest r2l el er i j} →
                 At (codeR g) ir (bCover i j) →
                 reactR g (rc il ir (lab true ∷ rest) r2l el er) ≡
                   AGo (rc il j rest r2l el er)
react-cover1-r at rewrite at-sound at = refl

react-iget0-l : ∀ {g il ir l2r rest el er s i j k} →
                At (codeL g) il (bIget s i j) →
                AtA (alpha g) k (aBit false) →
                reactL g (rc il ir l2r (pay k ∷ rest) el er) ≡
                  AGo (rc i ir l2r rest (setNth s (suc k) el) er)
react-iget0-l {g} {k = k} at ata
  rewrite at-sound at with nthA (alpha g) k | ata-sound ata
... | nothing | ()
... | just (aNat _) | ()
... | just (aCon _) | ()
... | just (aBit true) | ()
... | just (aBit false) | refl = refl

react-iget1-l : ∀ {g il ir l2r rest el er s i j k} →
                At (codeL g) il (bIget s i j) →
                AtA (alpha g) k (aBit true) →
                reactL g (rc il ir l2r (pay k ∷ rest) el er) ≡
                  AGo (rc j ir l2r rest (setNth s (suc k) el) er)
react-iget1-l {g} {k = k} at ata
  rewrite at-sound at with nthA (alpha g) k | ata-sound ata
... | nothing | ()
... | just (aNat _) | ()
... | just (aCon _) | ()
... | just (aBit false) | ()
... | just (aBit true) | refl = refl

react-iget0-r : ∀ {g il ir rest r2l el er s i j k} →
                At (codeR g) ir (bIget s i j) →
                AtA (alpha g) k (aBit false) →
                reactR g (rc il ir (pay k ∷ rest) r2l el er) ≡
                  AGo (rc il i rest r2l el (setNth s (suc k) er))
react-iget0-r {g} {k = k} at ata
  rewrite at-sound at with nthA (alpha g) k | ata-sound ata
... | nothing | ()
... | just (aNat _) | ()
... | just (aCon _) | ()
... | just (aBit true) | ()
... | just (aBit false) | refl = refl

react-iget1-r : ∀ {g il ir rest r2l el er s i j k} →
                At (codeR g) ir (bIget s i j) →
                AtA (alpha g) k (aBit true) →
                reactR g (rc il ir (pay k ∷ rest) r2l el er) ≡
                  AGo (rc il j rest r2l el (setNth s (suc k) er))
react-iget1-r {g} {k = k} at ata
  rewrite at-sound at with nthA (alpha g) k | ata-sound ata
... | nothing | ()
... | just (aNat _) | ()
... | just (aCon _) | ()
... | just (aBit false) | ()
... | just (aBit true) | refl = refl

react-mget-l : ∀ {g il ir l2r rest el er t s arms k a name j} →
               At (codeL g) il (bMget t s arms) →
               AtA (alpha g) k a →
               FitsTag t a →
               ConOfA a name →
               ArmAt name arms j →
               reactL g (rc il ir l2r (pay k ∷ rest) el er) ≡
                 AGo (rc j ir l2r rest (setNth s (suc k) el) er)
react-mget-l {g} {t = t} {arms = arms} {k = k} {a = a} {name = name} {j = j}
           at ata fit con arm
  rewrite at-sound at with nthA (alpha g) k | ata-sound ata
... | nothing | ()
... | just .a | refl with fits t a | fits-sound fit
... | false | ()
... | true | refl with conOf a | con-sound con
... | nothing | ()
... | just .name | refl with armTo name arms | arm-sound arm
... | nothing | ()
... | just .j | refl = refl

react-mget-r : ∀ {g il ir rest r2l el er t s arms k a name j} →
               At (codeR g) ir (bMget t s arms) →
               AtA (alpha g) k a →
               FitsTag t a →
               ConOfA a name →
               ArmAt name arms j →
               reactR g (rc il ir (pay k ∷ rest) r2l el er) ≡
                 AGo (rc il j rest r2l el (setNth s (suc k) er))
react-mget-r {g} {t = t} {arms = arms} {k = k} {a = a} {name = name} {j = j}
           at ata fit con arm
  rewrite at-sound at with nthA (alpha g) k | ata-sound ata
... | nothing | ()
... | just .a | refl with fits t a | fits-sound fit
... | false | ()
... | true | refl with conOf a | con-sound con
... | nothing | ()
... | just .name | refl with armTo name arms | arm-sound arm
... | nothing | ()
... | just .j | refl = refl

step-act : ∀ {g c d} → _↦ʳ_ {g} c d →
           reactL g c ≡ AGo d ⊎ reactR g c ≡ AGo d
step-act (put-l at ina le) = inj₁ (react-put-l at ina le)
step-act (put-r at ina le) = inj₂ (react-put-r at ina le)
step-act (echo-l at held le) = inj₁ (react-echo-l at held le)
step-act (echo-r at held le) = inj₂ (react-echo-r at held le)
step-act (grow-l at held ata ina le) = inj₁ (react-grow-l at held ata ina le)
step-act (grow-r at held ata ina le) = inj₂ (react-grow-r at held ata ina le)
step-act (pick0-l at le) = inj₁ (react-pick0-l at le)
step-act (pick1-l at le) = inj₁ (react-pick1-l at le)
step-act (pick0-r at le) = inj₂ (react-pick0-r at le)
step-act (pick1-r at le) = inj₂ (react-pick1-r at le)
step-act (get-l at ata fit) = inj₁ (react-get-l at ata fit)
step-act (get-r at ata fit) = inj₂ (react-get-r at ata fit)
step-act (cover0-l at) = inj₁ (react-cover0-l at)
step-act (cover1-l at) = inj₁ (react-cover1-l at)
step-act (cover0-r at) = inj₂ (react-cover0-r at)
step-act (cover1-r at) = inj₂ (react-cover1-r at)
step-act (iget0-l at ata) = inj₁ (react-iget0-l at ata)
step-act (iget1-l at ata) = inj₁ (react-iget1-l at ata)
step-act (iget0-r at ata) = inj₂ (react-iget0-r at ata)
step-act (iget1-r at ata) = inj₂ (react-iget1-r at ata)
step-act (mget-l at ata fit con arm) = inj₁ (react-mget-l at ata fit con arm)
step-act (mget-r at ata fit con arm) = inj₂ (react-mget-r at ata fit con arm)

------------------------------------------------------------------------
-- The other direction. A successful `AGo` is one rule.
------------------------------------------------------------------------

fromL-put : ∀ {g il ir l2r r2l el er d a i} →
            lookB (codeL g) il ≡ just (bPut a i) →
            onL g (rc il ir l2r r2l el er) (bPut a i) ≡ AGo d →
            _↦ʳ_ {g} (rc il ir l2r r2l el er) d
-- `inspect` keeps `room ≡ true`. A bare `refl` under `with` does not
-- meet the type of the abstract `room-complete`.
fromL-put {g} {il} {ir} {l2r} {r2l} {el} {er} {a = a} lq eq
  with findA a (alpha g) in fq
... | nothing = ⊥-elim (bad≢go eq)
... | just k with room (cap g) l2r | inspect (room (cap g)) l2r
... | false | _ = ⊥-elim (wait≢go eq)
... | true | [ rq ] =
    castTo (go-inj eq)
      (put-l (at-complete lq) (in-complete fq)
             (room-complete {cap = cap g} {q = l2r} rq))

fromL-echo : ∀ {g il ir l2r r2l el er d s i} →
             lookB (codeL g) il ≡ just (bEcho s i) →
             onL g (rc il ir l2r r2l el er) (bEcho s i) ≡ AGo d →
             _↦ʳ_ {g} (rc il ir l2r r2l el er) d
fromL-echo {g} {il} {ir} {l2r} {r2l} {el} {er} {s = s} lq eq
  with slotVal el s | inspect (slotVal el) s
... | nothing | _ = ⊥-elim (wait≢go eq)
... | just k | [ sq ] with room (cap g) l2r | inspect (room (cap g)) l2r
... | false | _ = ⊥-elim (wait≢go eq)
... | true | [ rq ] =
    castTo (go-inj eq)
      (echo-l (at-complete lq)
              (slot-complete {env = el} {s = s} {k = k} sq)
              (room-complete {cap = cap g} {q = l2r} rq))

fromL-grow : ∀ {g il ir l2r r2l el er d s i} →
             lookB (codeL g) il ≡ just (bGrow s i) →
             onL g (rc il ir l2r r2l el er) (bGrow s i) ≡ AGo d →
             _↦ʳ_ {g} (rc il ir l2r r2l el er) d
fromL-grow {g} {il} {ir} {l2r} {r2l} {el} {er} {s = s} lq eq
  with slotVal el s | inspect (slotVal el) s
... | nothing | _ = ⊥-elim (wait≢go eq)
... | just k | [ sq ] with nthA (alpha g) k in nq
... | nothing = ⊥-elim (wait≢go eq)
... | just (aBit _) = ⊥-elim (wait≢go eq)
... | just (aCon _) = ⊥-elim (wait≢go eq)
... | just (aNat m) with findA (aNat (suc m)) (alpha g) in fq
... | nothing = ⊥-elim (bad≢go eq)
... | just j with room (cap g) l2r | inspect (room (cap g)) l2r
... | false | _ = ⊥-elim (wait≢go eq)
... | true | [ rq ] =
    castTo (go-inj eq)
      (grow-l (at-complete lq)
              (slot-complete {env = el} {s = s} {k = k} sq)
              (ata-complete nq) (in-complete fq)
              (room-complete {cap = cap g} {q = l2r} rq))

fromL-pick0 : ∀ {g il ir l2r r2l el er d i} →
              lookB (codeL g) il ≡ just (bPick0 i) →
              onL g (rc il ir l2r r2l el er) (bPick0 i) ≡ AGo d →
              _↦ʳ_ {g} (rc il ir l2r r2l el er) d
fromL-pick0 {g} {l2r = l2r} lq eq
  with room (cap g) l2r | inspect (room (cap g)) l2r
... | false | _ = ⊥-elim (wait≢go eq)
... | true | [ rq ] =
    castTo (go-inj eq)
      (pick0-l (at-complete lq) (room-complete {cap = cap g} {q = l2r} rq))

fromL-pick1 : ∀ {g il ir l2r r2l el er d i} →
              lookB (codeL g) il ≡ just (bPick1 i) →
              onL g (rc il ir l2r r2l el er) (bPick1 i) ≡ AGo d →
              _↦ʳ_ {g} (rc il ir l2r r2l el er) d
fromL-pick1 {g} {l2r = l2r} lq eq
  with room (cap g) l2r | inspect (room (cap g)) l2r
... | false | _ = ⊥-elim (wait≢go eq)
... | true | [ rq ] =
    castTo (go-inj eq)
      (pick1-l (at-complete lq) (room-complete {cap = cap g} {q = l2r} rq))

fromL-get : ∀ {g il ir l2r r2l el er d t s i} →
            lookB (codeL g) il ≡ just (bGet t s i) →
            onL g (rc il ir l2r r2l el er) (bGet t s i) ≡ AGo d →
            _↦ʳ_ {g} (rc il ir l2r r2l el er) d
fromL-get {g} {il} {ir} {l2r} {r2l = r2l} {el = el} {er = er} {t = t} lq eq with r2l
... | [] = ⊥-elim (wait≢go eq)
... | lab _ ∷ _ = ⊥-elim (bad≢go eq)
... | pay k ∷ rest with nthA (alpha g) k in nq
... | nothing = ⊥-elim (bad≢go eq)
... | just a with fits t a in ft
... | false = ⊥-elim (bad≢go eq)
... | true =
    castTo (go-inj eq)
      (get-l (at-complete lq) (ata-complete nq) (fits-complete ft))

fromL-cover : ∀ {g il ir l2r r2l el er d i j} →
              lookB (codeL g) il ≡ just (bCover i j) →
              onL g (rc il ir l2r r2l el er) (bCover i j) ≡ AGo d →
              _↦ʳ_ {g} (rc il ir l2r r2l el er) d
fromL-cover {r2l = r2l} lq eq with r2l
... | [] = ⊥-elim (wait≢go eq)
... | pay _ ∷ _ = ⊥-elim (bad≢go eq)
... | lab false ∷ _ = castTo (go-inj eq) (cover0-l (at-complete lq))
... | lab true ∷ _ = castTo (go-inj eq) (cover1-l (at-complete lq))

fromL-iget : ∀ {g il ir l2r r2l el er d s i j} →
             lookB (codeL g) il ≡ just (bIget s i j) →
             onL g (rc il ir l2r r2l el er) (bIget s i j) ≡ AGo d →
             _↦ʳ_ {g} (rc il ir l2r r2l el er) d
fromL-iget {g} {r2l = r2l} lq eq with r2l
... | [] = ⊥-elim (wait≢go eq)
... | lab _ ∷ _ = ⊥-elim (bad≢go eq)
... | pay k ∷ rest with nthA (alpha g) k in nq
... | nothing = ⊥-elim (bad≢go eq)
... | just (aNat _) = ⊥-elim (bad≢go eq)
... | just (aCon _) = ⊥-elim (bad≢go eq)
... | just (aBit false) =
    castTo (go-inj eq) (iget0-l (at-complete lq) (ata-complete nq))
... | just (aBit true) =
    castTo (go-inj eq) (iget1-l (at-complete lq) (ata-complete nq))

fromL-mget : ∀ {g il ir l2r r2l el er d t s arms} →
             lookB (codeL g) il ≡ just (bMget t s arms) →
             onL g (rc il ir l2r r2l el er) (bMget t s arms) ≡ AGo d →
             _↦ʳ_ {g} (rc il ir l2r r2l el er) d
fromL-mget {g} {r2l = r2l} {t = t} {arms = arms} lq eq with r2l
... | [] = ⊥-elim (wait≢go eq)
... | lab _ ∷ _ = ⊥-elim (bad≢go eq)
... | pay k ∷ rest with nthA (alpha g) k in nq
... | nothing = ⊥-elim (bad≢go eq)
... | just a with fits t a in ft
... | false = ⊥-elim (bad≢go eq)
... | true with conOf a in cq
... | nothing = ⊥-elim (bad≢go eq)
... | just name with armTo name arms in aq
... | nothing = ⊥-elim (bad≢go eq)
... | just j =
    castTo (go-inj eq)
      (mget-l (at-complete lq) (ata-complete nq) (fits-complete ft)
              (con-complete cq) (arm-complete aq))

fromL-on : ∀ {g il ir l2r r2l el er d} (b : Block) →
           lookB (codeL g) il ≡ just b →
           onL g (rc il ir l2r r2l el er) b ≡ AGo d →
           _↦ʳ_ {g} (rc il ir l2r r2l el er) d
fromL-on bDone _ eq = ⊥-elim (wait≢go eq)
fromL-on bStop _ eq = ⊥-elim (wait≢go eq)
fromL-on (bPut _ _) lq eq = fromL-put lq eq
fromL-on (bEcho _ _) lq eq = fromL-echo lq eq
fromL-on (bGrow _ _) lq eq = fromL-grow lq eq
fromL-on (bPick0 _) lq eq = fromL-pick0 lq eq
fromL-on (bPick1 _) lq eq = fromL-pick1 lq eq
fromL-on (bGet _ _ _) lq eq = fromL-get lq eq
fromL-on (bCover _ _) lq eq = fromL-cover lq eq
fromL-on (bIget _ _ _) lq eq = fromL-iget lq eq
fromL-on (bMget _ _ _) lq eq = fromL-mget lq eq

fromL : ∀ {g c d} → reactL g c ≡ AGo d → _↦ʳ_ {g} c d
fromL {g} {rc il ir l2r r2l el er} {d} eq with lookB (codeL g) il in lq
... | nothing = ⊥-elim (wait≢go eq)
... | just b = fromL-on b lq eq

fromR-put : ∀ {g il ir l2r r2l el er d a i} →
            lookB (codeR g) ir ≡ just (bPut a i) →
            onR g (rc il ir l2r r2l el er) (bPut a i) ≡ AGo d →
            _↦ʳ_ {g} (rc il ir l2r r2l el er) d
fromR-put {g} {il} {ir} {l2r} {r2l} {el} {er} {a = a} lq eq
  with findA a (alpha g) in fq
... | nothing = ⊥-elim (bad≢go eq)
... | just k with room (cap g) r2l | inspect (room (cap g)) r2l
... | false | _ = ⊥-elim (wait≢go eq)
... | true | [ rq ] =
    castTo (go-inj eq)
      (put-r (at-complete lq) (in-complete fq)
             (room-complete {cap = cap g} {q = r2l} rq))

fromR-echo : ∀ {g il ir l2r r2l el er d s i} →
             lookB (codeR g) ir ≡ just (bEcho s i) →
             onR g (rc il ir l2r r2l el er) (bEcho s i) ≡ AGo d →
             _↦ʳ_ {g} (rc il ir l2r r2l el er) d
fromR-echo {g} {r2l = r2l} {er = er} {s = s} lq eq
  with slotVal er s | inspect (slotVal er) s
... | nothing | _ = ⊥-elim (wait≢go eq)
... | just k | [ sq ] with room (cap g) r2l | inspect (room (cap g)) r2l
... | false | _ = ⊥-elim (wait≢go eq)
... | true | [ rq ] =
    castTo (go-inj eq)
      (echo-r (at-complete lq)
              (slot-complete {env = er} {s = s} {k = k} sq)
              (room-complete {cap = cap g} {q = r2l} rq))

fromR-grow : ∀ {g il ir l2r r2l el er d s i} →
             lookB (codeR g) ir ≡ just (bGrow s i) →
             onR g (rc il ir l2r r2l el er) (bGrow s i) ≡ AGo d →
             _↦ʳ_ {g} (rc il ir l2r r2l el er) d
fromR-grow {g} {r2l = r2l} {er = er} {s = s} lq eq
  with slotVal er s | inspect (slotVal er) s
... | nothing | _ = ⊥-elim (wait≢go eq)
... | just k | [ sq ] with nthA (alpha g) k in nq
... | nothing = ⊥-elim (wait≢go eq)
... | just (aBit _) = ⊥-elim (wait≢go eq)
... | just (aCon _) = ⊥-elim (wait≢go eq)
... | just (aNat m) with findA (aNat (suc m)) (alpha g) in fq
... | nothing = ⊥-elim (bad≢go eq)
... | just j with room (cap g) r2l | inspect (room (cap g)) r2l
... | false | _ = ⊥-elim (wait≢go eq)
... | true | [ rq ] =
    castTo (go-inj eq)
      (grow-r (at-complete lq)
              (slot-complete {env = er} {s = s} {k = k} sq)
              (ata-complete nq) (in-complete fq)
              (room-complete {cap = cap g} {q = r2l} rq))

fromR-pick0 : ∀ {g il ir l2r r2l el er d i} →
              lookB (codeR g) ir ≡ just (bPick0 i) →
              onR g (rc il ir l2r r2l el er) (bPick0 i) ≡ AGo d →
              _↦ʳ_ {g} (rc il ir l2r r2l el er) d
fromR-pick0 {g} {r2l = r2l} lq eq
  with room (cap g) r2l | inspect (room (cap g)) r2l
... | false | _ = ⊥-elim (wait≢go eq)
... | true | [ rq ] =
    castTo (go-inj eq)
      (pick0-r (at-complete lq) (room-complete {cap = cap g} {q = r2l} rq))

fromR-pick1 : ∀ {g il ir l2r r2l el er d i} →
              lookB (codeR g) ir ≡ just (bPick1 i) →
              onR g (rc il ir l2r r2l el er) (bPick1 i) ≡ AGo d →
              _↦ʳ_ {g} (rc il ir l2r r2l el er) d
fromR-pick1 {g} {r2l = r2l} lq eq
  with room (cap g) r2l | inspect (room (cap g)) r2l
... | false | _ = ⊥-elim (wait≢go eq)
... | true | [ rq ] =
    castTo (go-inj eq)
      (pick1-r (at-complete lq) (room-complete {cap = cap g} {q = r2l} rq))

fromR-get : ∀ {g il ir l2r r2l el er d t s i} →
            lookB (codeR g) ir ≡ just (bGet t s i) →
            onR g (rc il ir l2r r2l el er) (bGet t s i) ≡ AGo d →
            _↦ʳ_ {g} (rc il ir l2r r2l el er) d
fromR-get {g} {ir} {l2r = l2r} {r2l = r2l} {el = el} {er = er} {t = t} lq eq with l2r
... | [] = ⊥-elim (wait≢go eq)
... | lab _ ∷ _ = ⊥-elim (bad≢go eq)
... | pay k ∷ rest with nthA (alpha g) k in nq
... | nothing = ⊥-elim (bad≢go eq)
... | just a with fits t a in ft
... | false = ⊥-elim (bad≢go eq)
... | true =
    castTo (go-inj eq)
      (get-r (at-complete lq) (ata-complete nq) (fits-complete ft))

fromR-cover : ∀ {g il ir l2r r2l el er d i j} →
              lookB (codeR g) ir ≡ just (bCover i j) →
              onR g (rc il ir l2r r2l el er) (bCover i j) ≡ AGo d →
              _↦ʳ_ {g} (rc il ir l2r r2l el er) d
fromR-cover {l2r = l2r} lq eq with l2r
... | [] = ⊥-elim (wait≢go eq)
... | pay _ ∷ _ = ⊥-elim (bad≢go eq)
... | lab false ∷ _ = castTo (go-inj eq) (cover0-r (at-complete lq))
... | lab true ∷ _ = castTo (go-inj eq) (cover1-r (at-complete lq))

fromR-iget : ∀ {g il ir l2r r2l el er d s i j} →
             lookB (codeR g) ir ≡ just (bIget s i j) →
             onR g (rc il ir l2r r2l el er) (bIget s i j) ≡ AGo d →
             _↦ʳ_ {g} (rc il ir l2r r2l el er) d
fromR-iget {g} {l2r = l2r} lq eq with l2r
... | [] = ⊥-elim (wait≢go eq)
... | lab _ ∷ _ = ⊥-elim (bad≢go eq)
... | pay k ∷ rest with nthA (alpha g) k in nq
... | nothing = ⊥-elim (bad≢go eq)
... | just (aNat _) = ⊥-elim (bad≢go eq)
... | just (aCon _) = ⊥-elim (bad≢go eq)
... | just (aBit false) =
    castTo (go-inj eq) (iget0-r (at-complete lq) (ata-complete nq))
... | just (aBit true) =
    castTo (go-inj eq) (iget1-r (at-complete lq) (ata-complete nq))

fromR-mget : ∀ {g il ir l2r r2l el er d t s arms} →
             lookB (codeR g) ir ≡ just (bMget t s arms) →
             onR g (rc il ir l2r r2l el er) (bMget t s arms) ≡ AGo d →
             _↦ʳ_ {g} (rc il ir l2r r2l el er) d
fromR-mget {g} {l2r = l2r} {t = t} {arms = arms} lq eq with l2r
... | [] = ⊥-elim (wait≢go eq)
... | lab _ ∷ _ = ⊥-elim (bad≢go eq)
... | pay k ∷ rest with nthA (alpha g) k in nq
... | nothing = ⊥-elim (bad≢go eq)
... | just a with fits t a in ft
... | false = ⊥-elim (bad≢go eq)
... | true with conOf a in cq
... | nothing = ⊥-elim (bad≢go eq)
... | just name with armTo name arms in aq
... | nothing = ⊥-elim (bad≢go eq)
... | just j =
    castTo (go-inj eq)
      (mget-r (at-complete lq) (ata-complete nq) (fits-complete ft)
              (con-complete cq) (arm-complete aq))

fromR-on : ∀ {g il ir l2r r2l el er d} (b : Block) →
           lookB (codeR g) ir ≡ just b →
           onR g (rc il ir l2r r2l el er) b ≡ AGo d →
           _↦ʳ_ {g} (rc il ir l2r r2l el er) d
fromR-on bDone _ eq = ⊥-elim (wait≢go eq)
fromR-on bStop _ eq = ⊥-elim (wait≢go eq)
fromR-on (bPut _ _) lq eq = fromR-put lq eq
fromR-on (bEcho _ _) lq eq = fromR-echo lq eq
fromR-on (bGrow _ _) lq eq = fromR-grow lq eq
fromR-on (bPick0 _) lq eq = fromR-pick0 lq eq
fromR-on (bPick1 _) lq eq = fromR-pick1 lq eq
fromR-on (bGet _ _ _) lq eq = fromR-get lq eq
fromR-on (bCover _ _) lq eq = fromR-cover lq eq
fromR-on (bIget _ _ _) lq eq = fromR-iget lq eq
fromR-on (bMget _ _ _) lq eq = fromR-mget lq eq

fromR : ∀ {g c d} → reactR g c ≡ AGo d → _↦ʳ_ {g} c d
fromR {g} {rc il ir l2r r2l el er} {d} eq with lookB (codeR g) ir in lq
... | nothing = ⊥-elim (wait≢go eq)
... | just b = fromR-on b lq eq

------------------------------------------------------------------------
-- Adequacy. A child of the view is a step, and a step of a locally
-- safe configuration is a child of the view.
------------------------------------------------------------------------

no-empty : ∀ {A : Set} {P : A → Set} {x : A} → Any P [] → ⊥
no-empty ()

-- `idle` is `onIdle` at the two queues and the halted bit. Each of
-- the eight shapes is final or a fault, and both have no children.
-- The equalities are arguments, so the match does not abstract them
-- out from under `refl`.
kids-empty : ∀ {g c} (lq rq : List Tok) (h : Bool) →
             (eqL : l2rOf c ≡ lq) (eqR : r2lOf c ≡ rq) (eqH : halted g c ≡ h) →
             kidsV (onIdle g c lq rq h eqL eqR eqH) ≡ []
kids-empty [] [] true _ _ _ = refl
kids-empty [] [] false _ _ _ = refl
kids-empty [] (_ ∷ _) true _ _ _ = refl
kids-empty [] (_ ∷ _) false _ _ _ = refl
kids-empty (_ ∷ _) [] true _ _ _ = refl
kids-empty (_ ∷ _) [] false _ _ _ = refl
kids-empty (_ ∷ _) (_ ∷ _) true _ _ _ = refl
kids-empty (_ ∷ _) (_ ∷ _) false _ _ _ = refl

idle-kids : ∀ {g c} → kidsV (idle g c) ≡ []
idle-kids {g} {c} =
  kids-empty (l2rOf c) (r2lOf c) (halted g c) refl refl refl

idle-empty : ∀ {g c d} → Any (_≡_ d) (kidsV (idle g c)) → ⊥
idle-empty {g} {c} {d = d} has rewrite idle-kids {g} {c} =
  no-empty {A = RConf} {P = _≡_ d} {x = d} has

on-two : ∀ {g c d c1 c2} →
         Any (_≡_ d) (c1 ∷ c2 ∷ []) →
         reactL g c ≡ AGo c1 → reactR g c ≡ AGo c2 →
         _↦ʳ_ {g} c d
on-two (here refl) eqL _ = fromL eqL
on-two (there (here refl)) _ eqR = fromR eqR
on-two (there (there ())) _ _

on-one : ∀ {g c d c1} →
         Any (_≡_ d) (c1 ∷ []) →
         reactL g c ≡ AGo c1 ⊎ reactR g c ≡ AGo c1 →
         _↦ʳ_ {g} c d
on-one (here refl) (inj₁ eq) = fromL eq
on-one (here refl) (inj₂ eq) = fromR eq
on-one (there ()) _

explore-soundʳ : ∀ {g c d} → Any (_≡_ d) (kidsV (view g c)) → _↦ʳ_ {g} c d
explore-soundʳ {g} {c} {d} has with reactL g c in eqL | reactR g c in eqR
... | ABad _ | _ = ⊥-elim (no-empty {A = RConf} {P = _≡_ d} {x = d} has)
... | AGo _ | ABad _ = ⊥-elim (no-empty {A = RConf} {P = _≡_ d} {x = d} has)
... | AWait | ABad _ = ⊥-elim (no-empty {A = RConf} {P = _≡_ d} {x = d} has)
... | AGo c1 | AGo c2 = on-two has eqL eqR
... | AGo c1 | AWait = on-one has (inj₁ eqL)
... | AWait | AGo c2 = on-one has (inj₂ eqR)
... | AWait | AWait = ⊥-elim (idle-empty has)

left-kid : ∀ {g c d} → localB (view g c) ≡ true → reactL g c ≡ AGo d →
           Any (_≡_ d) (kidsV (view g c))
left-kid {g} {c} safe eq rewrite eq with reactR g c
... | ABad _ = ⊥-elim (false≢true safe)
... | AWait = here refl
... | AGo _ = here refl

right-kid : ∀ {g c d} → localB (view g c) ≡ true → reactR g c ≡ AGo d →
            Any (_≡_ d) (kidsV (view g c))
right-kid {g} {c} safe eq rewrite eq with reactL g c
... | ABad _ = ⊥-elim (false≢true safe)
... | AWait = here refl
... | AGo _ = there (here refl)

explore-completeʳ : ∀ {g c d} → localB (view g c) ≡ true → _↦ʳ_ {g} c d →
                    Any (_≡_ d) (kidsV (view g c))
explore-completeʳ safe st with step-act st
... | inj₁ eq = left-kid safe eq
... | inj₂ eq = right-kid safe eq

------------------------------------------------------------------------
-- Acceptance. `verdict` of `decideR` is `yes` only for `accepted`,
-- and that constructor carries `okB` and membership of the start.
------------------------------------------------------------------------

HaltedAt : (g : Graph) (c : RConf) → Set
HaltedAt g c =
  Σ Block (λ bl → Σ Block (λ br →
    At (codeL g) (ilOf c) bl × Halted bl ×
    At (codeR g) (irOf c) br × Halted br))

halted-info : ∀ {g c} → halted g c ≡ true → HaltedAt g c
halted-info {g} {c = rc il ir _ _ _ _} eq
  with lookB (codeL g) il in lq | lookB (codeR g) ir in rq
... | nothing | nothing = ⊥-elim (false≢true eq)
... | nothing | just _ = ⊥-elim (false≢true eq)
... | just _ | nothing = ⊥-elim (false≢true eq)
... | just bl | just br =
    bl , br , at-complete lq , isHalt-complete bl (and-left eq) ,
    at-complete rq , isHalt-complete br (and-right eq)

final-of : ∀ {g c} → l2rOf c ≡ [] → r2lOf c ≡ [] → halted g c ≡ true →
           Finalʳ {g} c
final-of {g} {c} a b eq with halted-info {g} {c} eq
... | bl , br , atl , hl , atr , hr =
    fin {g} {c} {bl = bl} {br = br} atl hl atr hr a b

no≢yes : ∀ {f} → no f ≡ yes → ⊥
no≢yes ()

-- Match the result as an argument. A `with` on `decideR` unfolds
-- the search, and the `in` equality then names that unfolding
-- rather than the constructor.
unpack-yes : ∀ {g} (r : Result g) → verdict r ≡ yes → decideR g ≡ r →
             Σ (List RConf) (λ s →
               Σ (okB g s ≡ true) (λ ok →
                 Σ (Any (_≡_ (init g)) s) (λ has →
                   decideR g ≡ accepted s ok has)))
unpack-yes (accepted s ok has) _ eq = s , ok , has , eq
unpack-yes (rejected _) bad _ = ⊥-elim (no≢yes bad)

accepted-of : ∀ {g} → verdict (decideR g) ≡ yes →
              Σ (List RConf) (λ s →
                Σ (okB g s ≡ true) (λ ok →
                  Σ (Any (_≡_ (init g)) s) (λ has →
                    decideR g ≡ accepted s ok has)))
accepted-of {g} eq = unpack-yes (decideR g) eq refl

path-local : ∀ {g s c d} → okB g s ≡ true → Any (_≡_ c) s →
             Reach↦ {g} c d → localB (view g d) ≡ true
path-local {g} {s} {c} ok has ρhere = local-true {g} {s} {c} ok has
path-local {g} {s} {c} ok has (ρthere {e = mid} st later) =
  path-local {g} {s} {c = mid} ok
    (elem→any {c = mid} {xs = s}
      (kid-elem {g} {s} {c} {d = mid}
        (kids-true {g} {s} {c} ok has)
        (explore-completeʳ {g} {c} {d = mid}
          (local-true {g} {s} {c} ok has) st)))
    later

-- `view` does not reduce to a constructor. `inspect` keeps
-- `view ≡ VGo`, and that equality moves the head of `kidsV` onto
-- the child list `explore-soundʳ` reads. `localB` of `VBad` is
-- `false`, so acceptance rules that view out.
kids-head : ∀ {g c k ks} → view g c ≡ VGo k ks →
            Any (_≡_ k) (kidsV (view g c))
kids-head {k = k} {ks = ks} eq =
  subst (λ v → Any (_≡_ k) (kidsV v)) (sym eq)
        (here {x = k} {xs = ks} refl)

local-progress : ∀ {g c} → localB (view g c) ≡ true →
                 Finalʳ {g} c ⊎ Σ RConf (λ e → _↦ʳ_ {g} c e)
local-progress {g} {c} ok with view g c | inspect (view g) c
... | VFinal a b h | [ _ ] = inj₁ (final-of a b h)
... | VBad _ | [ _ ] = ⊥-elim (false≢true ok)
... | VGo k ks | [ eq ] = inj₂ (k , explore-soundʳ (kids-head eq))

accept-nostuckʳ : ∀ {g} → verdict (decideR g) ≡ yes →
                  ∀ {d} → Reach↦ {g} (init g) d →
                  Finalʳ {g} d ⊎ Σ RConf (λ e → _↦ʳ_ {g} d e)
accept-nostuckʳ {g} eq {d} reach with accepted-of eq
... | _ , ok , has , _ = local-progress (path-local ok has reach)

accept-final-emptyʳ : ∀ {g} → verdict (decideR g) ≡ yes →
                      ∀ {d} → Reach↦ {g} (init g) d →
                      (∀ e → ¬ (_↦ʳ_ {g} d e)) →
                      l2rOf d ≡ [] × r2lOf d ≡ []
accept-final-emptyʳ eq reach nostep with accept-nostuckʳ eq reach
... | inj₁ (fin _ _ _ _ a b) = a , b
... | inj₂ (e , st) = ⊥-elim (nostep e st)

------------------------------------------------------------------------
-- The converse, from the absence of a stuck configuration to `check`,
-- is not a theorem. `growLoop` receives a nat and sends its successor.
-- `sendLoop` sends zero and receives. The successor stays at one, so
-- the alphabet `check` would have built is closed under the step.
-- `check` still answers `fUnbounded`, because the successor sits on a
-- cycle. The search on that graph accepts, and acceptance gives the
-- step theorem above.
--
-- `fUnguarded` and `fFree` fail in `compile`, before a graph exists.
------------------------------------------------------------------------

growLoop : RProc
growLoop = rmu "X" (rget tagNat "n" (rgrow "n" (rvar "X")))

sendLoop : RProc
sendLoop = rmu "Y" (rput (aNat zero) (rget tagNat "m" (rvar "Y")))

converse-refused : check (suc zero) growLoop sendLoop ≡ no fUnbounded
converse-refused = refl

codeOf : COut → List Block
codeOf (cfail _) = []
codeOf (cok _ n _ bs) = materialise n zero bs

entryOf : COut → ℕ
entryOf (cfail _) = zero
entryOf (cok e _ _ _) = e

slotOf : COut → ℕ
slotOf (cfail _) = zero
slotOf (cok _ _ s _) = s

gapL : COut
gapL = compile growLoop [] [] [] zero zero

gapR : COut
gapR = compile sendLoop [] [] [] zero zero

gapG : Graph
gapG = gr (codeOf gapL) (codeOf gapR)
          (alphabet (codeOf gapL) (codeOf gapR))
          (suc zero) (entryOf gapL) (entryOf gapR) (slotOf gapL) (slotOf gapR)

converse-search : verdict (decideR gapG) ≡ yes
converse-search = refl

converse-steps : ∀ {d} → Reach↦ {gapG} (init gapG) d →
                 Finalʳ {gapG} d ⊎ Σ RConf (λ e → _↦ʳ_ {gapG} d e)
converse-steps = accept-nostuckʳ converse-search
