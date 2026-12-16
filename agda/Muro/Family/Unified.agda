------------------------------------------------------------------------
-- Unified keyed-family step relation and rule-implied safety lemmas.
--
-- One state and one step relation cover arrive, open, meet/retry,
-- resolve, give-up, withdraw, revert, revert_once, resolve_once,
-- close_keys, drop_key (both Step.drop_key and Graph.drop_key),
-- redeliver, and stay, for any number of keys, kinds, once steps, and
-- instances, with or without `may revert` and `never reverted`.
--
-- Main theorems (all under --safe --without-K):
-- - `reach-inv`            : every reachable state satisfies `UnifiedInv`
-- - `fact-exact→` / `←`    : `facts s k kd ≡ true` iff `SomeResolved s k kd`
-- - `once-fact-exact→` / `←`: `onceFacts s o ≡ true` iff `ResolvedOnce s o`
-- - `until-open`           : Lemma 1 (opened antecedent)
-- - `until-resolved`       : Lemma 1 (some_resolved antecedent)
-- - `until-once-open`      : Lemma 2 (opened antecedent)
-- - `until-once-resolved`  : Lemma 2 (some_resolved antecedent)
-- - `once-every-obligation`: Lemma 4 (built-in for-every-key obligation)
-- - `once-every-open`      : Lemma 4 (opened once step + member)
-- - `once-every-resolved`  : Lemma 4 (resolved once step + member)
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Muro.Family.Unified where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; T; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_)
open import Data.Nat.Properties
  using (_≟_; _<?_; m<n⇒m<1+n; n<1+n; <⇒≢)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Nullary.Decidable.Core
  using (Dec; yes; no; ⌊_⌋)

------------------------------------------------------------------------
-- Small boolean and list helpers.
------------------------------------------------------------------------

true≢false : true ≡ false → ⊥
true≢false ()

false≢true : false ≡ true → ⊥
false≢true ()

T→≡true : ∀ {b} → T b → b ≡ true
T→≡true {true}  _ = refl
T→≡true {false} ()

≡true→T : ∀ {b} → b ≡ true → T b
≡true→T refl = tt

nat-yes : ∀ m n → m ≡ n → ⌊ m ≟ n ⌋ ≡ true
nat-yes m n eq with m ≟ n
... | yes _  = refl
... | no ¬eq = ⊥-elim (¬eq eq)

nat-no : ∀ m n → m ≢ n → ⌊ m ≟ n ⌋ ≡ false
nat-no m n ¬eq with m ≟ n
... | yes eq = ⊥-elim (¬eq eq)
... | no _   = refl

∧-true-elim : ∀ {a b} → a ∧ b ≡ true → a ≡ true × b ≡ true
∧-true-elim {true}  {true}  refl = refl , refl
∧-true-elim {true}  {false} ()
∧-true-elim {false} {_}     ()

∧-true-intro : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
∧-true-intro refl refl = refl

∨-true-elim : ∀ {a b} → a ∨ b ≡ true → a ≡ true ⊎ b ≡ true
∨-true-elim {true}  {_}    refl = inj₁ refl
∨-true-elim {false} {true} refl = inj₂ refl
∨-true-elim {false} {false} ()

∨-true-introˡ : ∀ {a b} → a ≡ true → a ∨ b ≡ true
∨-true-introˡ refl = refl

∨-true-introʳ : ∀ {a b} → b ≡ true → a ∨ b ≡ true
∨-true-introʳ {false} refl = refl
∨-true-introʳ {true}  refl = refl

∨-false-elim : ∀ {a b} → a ∨ b ≡ false → a ≡ false × b ≡ false
∨-false-elim {false} {false} refl = refl , refl
∨-false-elim {true}  {_}     ()
∨-false-elim {false} {true}  ()

∨-cong : ∀ {a b c d} → a ≡ b → c ≡ d → a ∨ c ≡ b ∨ d
∨-cong refl refl = refl

∧-cong : ∀ {a b c d} → a ≡ b → c ≡ d → a ∧ c ≡ b ∧ d
∧-cong refl refl = refl

elem : ℕ → List ℕ → Bool
elem n []       = false
elem n (x ∷ xs) = if ⌊ n ≟ x ⌋ then true else elem n xs

elem-sound : ∀ n xs → elem n xs ≡ true → Any (_≡ n) xs
elem-sound n []       ()
elem-sound n (x ∷ xs) eq with n ≟ x
... | yes p = here (sym p)
... | no _  = there (elem-sound n xs eq)

elem-complete : ∀ n xs → Any (_≡ n) xs → elem n xs ≡ true
elem-complete n (x ∷ xs) (here eq) rewrite nat-yes n x (sym eq) = refl
elem-complete n (x ∷ xs) (there m) with n ≟ x
... | yes _ = refl
... | no _  = elem-complete n xs m

elem-false : ∀ n xs → elem n xs ≡ false → ¬ Any (_≡ n) xs
elem-false n xs eq mem = true≢false (trans (sym (elem-complete n xs mem)) eq)

------------------------------------------------------------------------
-- Function updates.
------------------------------------------------------------------------

set1 : ∀ {A : Set} → (ℕ → A) → ℕ → A → ℕ → A
set1 f a v x = if ⌊ x ≟ a ⌋ then v else f x

set1-hit : ∀ {A : Set} (f : ℕ → A) a v → set1 f a v a ≡ v
set1-hit f a v rewrite nat-yes a a refl = refl

set1-miss : ∀ {A : Set} (f : ℕ → A) a v x → x ≢ a → set1 f a v x ≡ f x
set1-miss f a v x ¬eq rewrite nat-no x a ¬eq = refl

set2 : ∀ {A : Set} → (ℕ → ℕ → A) → ℕ → ℕ → A → ℕ → ℕ → A
set2 f k d v k' d' = if ⌊ k' ≟ k ⌋ ∧ ⌊ d' ≟ d ⌋ then v else f k' d'

set2-hit : ∀ {A : Set} (f : ℕ → ℕ → A) k d v → set2 f k d v k d ≡ v
set2-hit f k d v rewrite nat-yes k k refl | nat-yes d d refl = refl

set2-miss : ∀ {A : Set} (f : ℕ → ℕ → A) k d v k' d' →
            ¬ (k' ≡ k × d' ≡ d) → set2 f k d v k' d' ≡ f k' d'
set2-miss f k d v k' d' ¬both with k' ≟ k | d' ≟ d
... | yes ek | yes ed = ⊥-elim (¬both (ek , ed))
... | yes _  | no _   = refl
... | no _   | _      = refl

dropKeyFacts : ℕ → (ℕ → ℕ → Bool) → ℕ → ℕ → Bool
dropKeyFacts k fs k' d' = if ⌊ k' ≟ k ⌋ then false else fs k' d'

dropKeyFacts-hit : ∀ k fs d' → dropKeyFacts k fs k d' ≡ false
dropKeyFacts-hit k fs d' rewrite nat-yes k k refl = refl

dropKeyFacts-miss : ∀ k fs k' d' → k' ≢ k → dropKeyFacts k fs k' d' ≡ fs k' d'
dropKeyFacts-miss k fs k' d' ¬eq rewrite nat-no k' k ¬eq = refl

------------------------------------------------------------------------
-- Family specification.
------------------------------------------------------------------------

data HoldRule : Set where
  rNever   : HoldRule
  rEarlier : HoldRule
  rAny     : HoldRule
  rNamed   : (whileKinds untilKinds untilOnces : List ℕ) → HoldRule

whileKindsOf : HoldRule → List ℕ
whileKindsOf (rNamed ws _ _) = ws
whileKindsOf _               = []

untilKindsOf : HoldRule → List ℕ
untilKindsOf (rNamed _ uk _) = uk
untilKindsOf _               = []

untilOncesOf : HoldRule → List ℕ
untilOncesOf (rNamed _ _ uo) = uo
untilOncesOf _               = []

data OnceSpec : Set where
  oUnheld   : OnceSpec
  oForEvery : (targetKind : ℕ) → OnceSpec

record Fam : Set where
  field
    mayRevert       : Bool
    mayRedeliver    : Bool
    restampOnRevert : Bool
    ruleOf          : ℕ → HoldRule
    oneWayKind      : ℕ → Bool
    onceSpec        : ℕ → Maybe OnceSpec
    oneWayOnce      : ℕ → Bool
    hasHeldOnce     : Bool
    heldOnceOk      : ∀ o B → onceSpec o ≡ just (oForEvery B) → hasHeldOnce ≡ true
    noSelfUntil     : ∀ kd → elem kd (untilKindsOf (ruleOf kd)) ≡ false

open Fam public

------------------------------------------------------------------------
-- Phases, rows, and unified family state.
------------------------------------------------------------------------

data RPhase : Set where
  popen      : RPhase
  pheld      : RPhase
  pres       : RPhase
  pgaveup    : RPhase
  pwithdrawn : RPhase

isOpen : RPhase → Bool
isOpen popen = true
isOpen _     = false

isHeld : RPhase → Bool
isHeld pheld = true
isHeld _     = false

isResolved : RPhase → Bool
isResolved pres    = true
isResolved pgaveup = true
isResolved _       = false

isUnresolved : RPhase → Bool
isUnresolved popen = true
isUnresolved pheld = true
isUnresolved _     = false

-- Open or resolved (including give-up): carries the `until` obligations
-- and blocks revert of a dependency.
isOblig : RPhase → Bool
isOblig popen   = true
isOblig pres    = true
isOblig pgaveup = true
isOblig _       = false

res⇒oblig : ∀ {ph} → isResolved ph ≡ true → isOblig ph ≡ true
res⇒oblig {pres}    refl = refl
res⇒oblig {pgaveup} refl = refl

data OncePhase : Set where
  gheld : OncePhase
  gopen : OncePhase
  gres  : OncePhase

isGRes : OncePhase → Bool
isGRes gres  = true
isGRes gopen = false
isGRes gheld = false

gheld≢gopen : gheld ≡ gopen → ⊥
gheld≢gopen ()

gheld≢gres : gheld ≡ gres → ⊥
gheld≢gres ()

gopen≢gres : gopen ≡ gres → ⊥
gopen≢gres ()

record Row : Set where
  constructor mkRow
  field
    key      : ℕ
    index    : ℕ
    id       : ℕ
    kind     : ℕ
    phase    : RPhase
    born     : ℕ
    openedAt : ℕ

open Row public

record UState : Set where
  constructor mkState
  field
    rows      : List Row
    facts     : ℕ → ℕ → Bool
    onceFacts : ℕ → Bool
    oncePhase : ℕ → OncePhase
    closed    : Bool
    members   : List ℕ
    tick      : ℕ
    next      : ℕ

open UState public

initOncePhase : Fam → ℕ → OncePhase
initOncePhase fam o with onceSpec fam o
... | just oUnheld       = gopen
... | just (oForEvery _) = gheld
... | nothing            = gheld

initState : Fam → UState
initState fam = mkState
  []
  (λ _ _ → false)
  (λ _ → false)
  (initOncePhase fam)
  false
  []
  zero
  zero

------------------------------------------------------------------------
-- Row and member queries and transformations.
------------------------------------------------------------------------

hasResolved : List Row → ℕ → ℕ → Bool
hasResolved []       k kd = false
hasResolved (r ∷ rs) k kd =
  (⌊ key r ≟ k ⌋ ∧ ⌊ kind r ≟ kd ⌋ ∧ isResolved (phase r)) ∨ hasResolved rs k kd

hasUnresolved : List Row → ℕ → ℕ → Bool
hasUnresolved []       k kd = false
hasUnresolved (r ∷ rs) k kd =
  (⌊ key r ≟ k ⌋ ∧ ⌊ kind r ≟ kd ⌋ ∧ isUnresolved (phase r)) ∨ hasUnresolved rs k kd

hasEarlierUnresolved : List Row → ℕ → ℕ → Bool
hasEarlierUnresolved []       k ix = false
hasEarlierUnresolved (r ∷ rs) k ix =
  (⌊ key r ≟ k ⌋ ∧ ⌊ index r <? ix ⌋ ∧ isUnresolved (phase r)) ∨ hasEarlierUnresolved rs k ix

hasOtherOpen : List Row → ℕ → ℕ → Bool
hasOtherOpen []       k selfId = false
hasOtherOpen (r ∷ rs) k selfId =
  (⌊ key r ≟ k ⌋ ∧ not ⌊ id r ≟ selfId ⌋ ∧ isOpen (phase r)) ∨ hasOtherOpen rs k selfId

allWhileClear : List Row → ℕ → List ℕ → Bool
allWhileClear rs k []       = true
allWhileClear rs k (w ∷ ws) = not (hasUnresolved rs k w) ∧ allWhileClear rs k ws

allUntilKind : (ℕ → ℕ → Bool) → ℕ → List ℕ → Bool
allUntilKind fs k []       = true
allUntilKind fs k (u ∷ us) = fs k u ∧ allUntilKind fs k us

allUntilOnce : (ℕ → Bool) → List ℕ → Bool
allUntilOnce ofs []       = true
allUntilOnce ofs (o ∷ os) = ofs o ∧ allUntilOnce ofs os

allUntilKind-sound : ∀ fs k us u → allUntilKind fs k us ≡ true → Any (_≡ u) us → fs k u ≡ true
allUntilKind-sound fs k (x ∷ xs) u eq (here refl) = proj₁ (∧-true-elim eq)
allUntilKind-sound fs k (x ∷ xs) u eq (there mem) =
  allUntilKind-sound fs k xs u (proj₂ (∧-true-elim eq)) mem

allUntilOnce-sound : ∀ ofs os o → allUntilOnce ofs os ≡ true → Any (_≡ o) os → ofs o ≡ true
allUntilOnce-sound ofs (x ∷ xs) o eq (here refl) = proj₁ (∧-true-elim eq)
allUntilOnce-sound ofs (x ∷ xs) o eq (there mem) =
  allUntilOnce-sound ofs xs o (proj₂ (∧-true-elim eq)) mem

opens? : Fam → UState → ℕ → ℕ → ℕ → ℕ → Bool
opens? fam s k ix selfId kd with ruleOf fam kd
... | rNever           = true
... | rEarlier         = not (hasEarlierUnresolved (rows s) k ix)
... | rAny             = not (hasOtherOpen (rows s) k selfId)
... | rNamed ws uk uo  =
  allWhileClear (rows s) k ws ∧ allUntilKind (facts s) k uk ∧ allUntilOnce (onceFacts s) uo

opens-untilKind : ∀ fam s k ix selfId kd u →
                  opens? fam s k ix selfId kd ≡ true →
                  Any (_≡ u) (untilKindsOf (ruleOf fam kd)) →
                  facts s k u ≡ true
opens-untilKind fam s k ix selfId kd u eq mem with ruleOf fam kd
... | rNever          = ⊥-elim (⊥-any mem)
  where ⊥-any : ∀ {A : Set} {P : A → Set} → Any P [] → ⊥
        ⊥-any ()
... | rEarlier        = ⊥-elim (⊥-any mem)
  where ⊥-any : ∀ {A : Set} {P : A → Set} → Any P [] → ⊥
        ⊥-any ()
... | rAny            = ⊥-elim (⊥-any mem)
  where ⊥-any : ∀ {A : Set} {P : A → Set} → Any P [] → ⊥
        ⊥-any ()
... | rNamed ws uk uo =
  let _ , rest = ∧-true-elim {allWhileClear (rows s) k ws} {allUntilKind (facts s) k uk ∧ allUntilOnce (onceFacts s) uo} eq
      ukOk , _ = ∧-true-elim {allUntilKind (facts s) k uk} {allUntilOnce (onceFacts s) uo} rest
  in allUntilKind-sound (facts s) k uk u ukOk mem

opens-untilOnce : ∀ fam s k ix selfId kd o →
                  opens? fam s k ix selfId kd ≡ true →
                  Any (_≡ o) (untilOncesOf (ruleOf fam kd)) →
                  onceFacts s o ≡ true
opens-untilOnce fam s k ix selfId kd o eq mem with ruleOf fam kd
... | rNever          = ⊥-elim (⊥-any mem)
  where ⊥-any : ∀ {A : Set} {P : A → Set} → Any P [] → ⊥
        ⊥-any ()
... | rEarlier        = ⊥-elim (⊥-any mem)
  where ⊥-any : ∀ {A : Set} {P : A → Set} → Any P [] → ⊥
        ⊥-any ()
... | rAny            = ⊥-elim (⊥-any mem)
  where ⊥-any : ∀ {A : Set} {P : A → Set} → Any P [] → ⊥
        ⊥-any ()
... | rNamed ws uk uo =
  let _ , rest = ∧-true-elim {allWhileClear (rows s) k ws} {allUntilKind (facts s) k uk ∧ allUntilOnce (onceFacts s) uo} eq
      _ , uoOk = ∧-true-elim {allUntilKind (facts s) k uk} {allUntilOnce (onceFacts s) uo} rest
  in allUntilOnce-sound (onceFacts s) uo o uoOk mem

addMember : ℕ → List ℕ → List ℕ
addMember k ms = if elem k ms then ms else k ∷ ms

dropMember : ℕ → List ℕ → List ℕ
dropMember k []       = []
dropMember k (x ∷ xs) = if ⌊ x ≟ k ⌋ then dropMember k xs else x ∷ dropMember k xs

allMembersHave : List ℕ → (ℕ → ℕ → Bool) → ℕ → Bool
allMembersHave []       fs B = true
allMembersHave (k ∷ ks) fs B = fs k B ∧ allMembersHave ks fs B

allMembersHave-sound : ∀ ms fs B → allMembersHave ms fs B ≡ true →
                       ∀ k → T (elem k ms) → fs k B ≡ true
allMembersHave-sound []       fs B _  k ()
allMembersHave-sound (x ∷ xs) fs B eq k tk with k ≟ x
... | yes refl = proj₁ (∧-true-elim eq)
... | no _     = allMembersHave-sound xs fs B (proj₂ (∧-true-elim eq)) k tk

allMembersHave-complete : ∀ ms fs B →
                          (∀ k → T (elem k ms) → fs k B ≡ true) →
                          allMembersHave ms fs B ≡ true
allMembersHave-complete []       fs B _ = refl
allMembersHave-complete (x ∷ xs) fs B f =
  ∧-true-intro
    (f x (≡true→T (elem-complete x (x ∷ xs) (here refl))))
    (allMembersHave-complete xs fs B
      (λ k tk → f k (≡true→T (elem-complete k (x ∷ xs) (there (elem-sound k xs (T→≡true tk)))))))

sealPhase : Maybe OnceSpec → OncePhase → Bool → List ℕ → (ℕ → ℕ → Bool) → OncePhase
sealPhase (just (oForEvery B)) gheld true ms fs =
  if allMembersHave ms fs B then gopen else gheld
sealPhase _                    ph    _    _  _  = ph

sealOnce : Fam → Bool → List ℕ → (ℕ → ℕ → Bool) → (ℕ → OncePhase) → ℕ → OncePhase
sealOnce fam cl ms fs op o = sealPhase (onceSpec fam o) (op o) cl ms fs

setRowPhase : ℕ → RPhase → List Row → List Row
setRowPhase ident ph []       = []
setRowPhase ident ph (r ∷ rs) =
  if ⌊ id r ≟ ident ⌋ then record r { phase = ph } ∷ setRowPhase ident ph rs
  else r ∷ setRowPhase ident ph rs

openRowAt : ℕ → ℕ → List Row → List Row
openRowAt ident t []       = []
openRowAt ident t (r ∷ rs) =
  if ⌊ id r ≟ ident ⌋ then record r { phase = popen ; openedAt = t } ∷ openRowAt ident t rs
  else r ∷ openRowAt ident t rs

revertRow : Bool → ℕ → ℕ → List Row → List Row
revertRow true  ident t rs = openRowAt ident t rs
revertRow false ident _ rs = setRowPhase ident popen rs

dropKeyRows : ℕ → List Row → List Row
dropKeyRows k []       = []
dropKeyRows k (r ∷ rs) = if ⌊ key r ≟ k ⌋ then dropKeyRows k rs else r ∷ dropKeyRows k rs

------------------------------------------------------------------------
-- Guards as propositions.
------------------------------------------------------------------------

NotBehindRule : HoldRule → Row → Row → Set
NotBehindRule rNever           _      _     = ⊤
NotBehindRule rEarlier         target other = ¬ (index target < index other)
NotBehindRule rAny             target other = ¬ (index target < index other)
NotBehindRule (rNamed wh uk _) target _     =
  elem (kind target) wh ≡ false × elem (kind target) uk ≡ false

NotBehind : Fam → Row → Row → Set
NotBehind fam target other = NotBehindRule (ruleOf fam (kind other)) target other

IdleKey : List Row → ℕ → Set
IdleKey rs k = ∀ q → Any (_≡ q) rs → key q ≡ k → isUnresolved (phase q) ≡ false

NotFrozen : Fam → UState → Set
NotFrozen fam s = ∀ o B → onceSpec fam o ≡ just (oForEvery B) → oncePhase s o ≡ gheld

OnceUnlocked : Fam → UState → ℕ → Set
OnceUnlocked fam s kd =
  ∀ o B → onceSpec fam o ≡ just (oForEvery B) → B ≡ kd → oncePhase s o ≡ gheld

NoOnceWaiter : Fam → List Row → ℕ → Set
NoOnceWaiter fam rs o =
  ∀ q → Any (_≡ q) rs → isOblig (phase q) ≡ true →
  elem o (untilOncesOf (ruleOf fam (kind q))) ≡ false

------------------------------------------------------------------------
-- The unified step relation.
------------------------------------------------------------------------

data Act : Set where
  actArrive      : (k kd ix : ℕ) → Act
  actOpen        : (ident : ℕ) → Act
  actMeet        : (ident : ℕ) → Act
  actResolve     : (ident : ℕ) → Act
  actGiveUp      : (ident : ℕ) → Act
  actWithdraw    : (ident : ℕ) → Act
  actRevert      : (ident : ℕ) → Act
  actCloseKeys   : Act
  actDropKey     : (k : ℕ) → Act
  actDropMember  : (k : ℕ) → Act
  actResolveOnce : (o : ℕ) → Act
  actRevertOnce  : (o : ℕ) → Act
  actRedeliver   : Act
  actStay        : Act

data Step (fam : Fam) : UState → Act → UState → Set where

  sArrive : ∀ {s k kd ix} →
    (hasHeldOnce fam ≡ true → (closed s ≡ false) ⊎ T (elem k (members s))) →
    (∀ q → Any (_≡ q) (rows s) → ¬ (key q ≡ k × index q ≡ ix)) →
    let ph  = if opens? fam s k ix (next s) kd then popen else pheld
        ms' = if hasHeldOnce fam then addMember k (members s) else members s
        nr  = mkRow k ix (next s) kd ph (tick s) (tick s)
    in Step fam s (actArrive k kd ix) (record s
         { rows    = nr ∷ rows s
         ; members = ms'
         ; tick    = suc (tick s)
         ; next    = suc (next s)
         })

  sOpen : ∀ {s ident r} →
    Any (_≡ r) (rows s) →
    id r ≡ ident →
    phase r ≡ pheld →
    opens? fam s (key r) (index r) (id r) (kind r) ≡ true →
    Step fam s (actOpen ident) (record s
      { rows = openRowAt ident (tick s) (rows s)
      ; tick = suc (tick s)
      })

  sMeet : ∀ {s ident r} →
    Any (_≡ r) (rows s) →
    id r ≡ ident →
    phase r ≡ popen →
    Step fam s (actMeet ident) s

  sResolve : ∀ {s ident r} →
    Any (_≡ r) (rows s) →
    id r ≡ ident →
    phase r ≡ popen →
    let rs' = setRowPhase ident pres (rows s)
        fs' = set2 (facts s) (key r) (kind r) true
        op' = sealOnce fam (closed s) (members s) fs' (oncePhase s)
    in Step fam s (actResolve ident) (record s
         { rows      = rs'
         ; facts     = fs'
         ; oncePhase = op'
         ; tick      = suc (tick s)
         })

  sGiveUp : ∀ {s ident r} →
    Any (_≡ r) (rows s) →
    id r ≡ ident →
    phase r ≡ popen →
    let rs' = setRowPhase ident pgaveup (rows s)
        fs' = set2 (facts s) (key r) (kind r) true
        op' = sealOnce fam (closed s) (members s) fs' (oncePhase s)
    in Step fam s (actGiveUp ident) (record s
         { rows      = rs'
         ; facts     = fs'
         ; oncePhase = op'
         ; tick      = suc (tick s)
         })

  sWithdraw : ∀ {s ident r} →
    Any (_≡ r) (rows s) →
    id r ≡ ident →
    phase r ≡ pheld →
    Step fam s (actWithdraw ident) (record s
      { rows = setRowPhase ident pwithdrawn (rows s)
      ; tick = suc (tick s)
      })

  sRevert : ∀ {s ident r} →
    mayRevert fam ≡ true →
    Any (_≡ r) (rows s) →
    id r ≡ ident →
    isResolved (phase r) ≡ true →
    oneWayKind fam (kind r) ≡ false →
    (∀ q → Any (_≡ q) (rows s) → id q ≢ id r → key q ≡ key r →
           isOblig (phase q) ≡ true → NotBehind fam r q) →
    OnceUnlocked fam s (kind r) →
    let rs' = revertRow (restampOnRevert fam) ident (tick s) (rows s)
        fs' = set2 (facts s) (key r) (kind r) (hasResolved rs' (key r) (kind r))
    in Step fam s (actRevert ident) (record s
         { rows  = rs'
         ; facts = fs'
         ; tick  = suc (tick s)
         })

  sCloseKeys : ∀ {s} →
    hasHeldOnce fam ≡ true →
    closed s ≡ false →
    let op' = sealOnce fam true (members s) (facts s) (oncePhase s)
    in Step fam s actCloseKeys (record s
         { closed    = true
         ; oncePhase = op'
         ; tick      = suc (tick s)
         })

  sDropKey : ∀ {s k} →
    NotFrozen fam s →
    IdleKey (rows s) k →
    let rs' = dropKeyRows k (rows s)
        fs' = dropKeyFacts k (facts s)
        ms' = dropMember k (members s)
        op' = sealOnce fam (closed s) ms' fs' (oncePhase s)
    in Step fam s (actDropKey k) (record s
         { rows      = rs'
         ; facts     = fs'
         ; members   = ms'
         ; oncePhase = op'
         ; tick      = suc (tick s)
         })

  sDropMember : ∀ {s k} →
    hasHeldOnce fam ≡ true →
    NotFrozen fam s →
    T (elem k (members s)) →
    IdleKey (rows s) k →
    let ms' = dropMember k (members s)
        op' = sealOnce fam (closed s) ms' (facts s) (oncePhase s)
    in Step fam s (actDropMember k) (record s
         { members   = ms'
         ; oncePhase = op'
         ; tick      = suc (tick s)
         })

  sResolveOnce : ∀ {s o sp} →
    onceSpec fam o ≡ just sp →
    oncePhase s o ≡ gopen →
    Step fam s (actResolveOnce o) (record s
      { oncePhase = set1 (oncePhase s) o gres
      ; onceFacts = set1 (onceFacts s) o true
      ; tick      = suc (tick s)
      })

  sRevertOnce : ∀ {s o} →
    mayRevert fam ≡ true →
    onceSpec fam o ≡ just oUnheld →
    oncePhase s o ≡ gres →
    oneWayOnce fam o ≡ false →
    NoOnceWaiter fam (rows s) o →
    Step fam s (actRevertOnce o) (record s
      { oncePhase = set1 (oncePhase s) o gopen
      ; onceFacts = set1 (onceFacts s) o false
      ; tick      = suc (tick s)
      })

  sRedeliver : ∀ {s} →
    mayRedeliver fam ≡ true →
    Step fam s actRedeliver s

  sStay : ∀ {s} →
    Step fam s actStay s

data Reach (fam : Fam) : UState → Set where
  r-init : Reach fam (initState fam)
  r-step : ∀ {s a s'} → Reach fam s → Step fam s a s' → Reach fam s'

------------------------------------------------------------------------
-- Book atoms as state predicates.
------------------------------------------------------------------------

Opened : UState → ℕ → ℕ → Set
Opened s k kd =
  Σ Row (λ r → Any (_≡ r) (rows s) × key r ≡ k × kind r ≡ kd × phase r ≡ popen)

Held : UState → ℕ → ℕ → Set
Held s k kd =
  Σ Row (λ r → Any (_≡ r) (rows s) × key r ≡ k × kind r ≡ kd × phase r ≡ pheld)

SomeResolved : UState → ℕ → ℕ → Set
SomeResolved s k kd =
  Σ Row (λ r → Any (_≡ r) (rows s) × key r ≡ k × kind r ≡ kd × isResolved (phase r) ≡ true)

OpenedOnce : UState → ℕ → Set
OpenedOnce s o = oncePhase s o ≡ gopen

ResolvedOnce : UState → ℕ → Set
ResolvedOnce s o = oncePhase s o ≡ gres

Member : UState → ℕ → Set
Member s k = T (elem k (members s))

hasResolved-sound : ∀ rs k kd → hasResolved rs k kd ≡ true →
                    Σ Row (λ r → Any (_≡ r) rs × key r ≡ k × kind r ≡ kd × isResolved (phase r) ≡ true)
hasResolved-sound []       k kd ()
hasResolved-sound (r ∷ rs) k kd eq with ∨-true-elim eq
... | inj₁ h =
  let ek , rest = ∧-true-elim h
      ed , er   = ∧-true-elim rest
  in r , here refl , ≟-yes ek , ≟-yes ed , er
  where
    ≟-yes : ∀ {m n} → ⌊ m ≟ n ⌋ ≡ true → m ≡ n
    ≟-yes {m} {n} p with m ≟ n | p
    ... | yes q | _ = q
    ... | no _  | ()
... | inj₂ t =
  let q , mq , qk , qd , qr = hasResolved-sound rs k kd t
  in q , there mq , qk , qd , qr

hasResolved-complete : ∀ rs k kd r →
                       Any (_≡ r) rs → key r ≡ k → kind r ≡ kd → isResolved (phase r) ≡ true →
                       hasResolved rs k kd ≡ true
hasResolved-complete (r ∷ rs) k kd .r (here refl) ek ed er
  rewrite nat-yes (key r) k ek | nat-yes (kind r) kd ed | er = refl
hasResolved-complete (x ∷ rs) k kd r (there m) ek ed er =
  ∨-true-introʳ (hasResolved-complete rs k kd r m ek ed er)

------------------------------------------------------------------------
-- List structural invariants (ids, clock).
------------------------------------------------------------------------

idsOf : List Row → List ℕ
idsOf []       = []
idsOf (r ∷ rs) = id r ∷ idsOf rs

Distinct : List ℕ → Set
Distinct []       = ⊤
Distinct (x ∷ xs) = (¬ Any (_≡ x) xs) × Distinct xs

id-mem : ∀ {r rs} → Any (_≡ r) rs → Any (_≡ id r) (idsOf rs)
id-mem (here refl) = here refl
id-mem (there m)   = there (id-mem m)

unique-id : ∀ {rs r q} → Distinct (idsOf rs) →
            Any (_≡ r) rs → Any (_≡ q) rs → id r ≡ id q → r ≡ q
unique-id {[]}     _            ()
unique-id {x ∷ xs} (fresh , _)  (here refl) (here refl) _  = refl
unique-id {x ∷ xs} (fresh , _)  (here refl) (there mq)  eq =
  ⊥-elim (fresh (subst (λ i → Any (_≡ i) (idsOf xs)) (sym eq) (id-mem mq)))
unique-id {x ∷ xs} (fresh , _)  (there mr)  (here refl) eq =
  ⊥-elim (fresh (subst (λ i → Any (_≡ i) (idsOf xs)) eq (id-mem mr)))
unique-id {x ∷ xs} (_ , dist)   (there mr)  (there mq)  eq =
  unique-id dist mr mq eq

Below : ℕ → List Row → Set
Below n rs = ∀ r → Any (_≡ r) rs → id r < n

Clock : ℕ → List Row → Set
Clock t rs = ∀ r → Any (_≡ r) rs → born r < t × openedAt r < t

------------------------------------------------------------------------
-- Unified invariant.
------------------------------------------------------------------------

FactExact : List Row → (ℕ → ℕ → Bool) → Set
FactExact rs fs = ∀ k kd → fs k kd ≡ hasResolved rs k kd

OnceFactExact : (ℕ → OncePhase) → (ℕ → Bool) → Set
OnceFactExact op ofs = ∀ o → ofs o ≡ isGRes (op o)

UntilSafe : Fam → List Row → (ℕ → ℕ → Bool) → Set
UntilSafe fam rs fs =
  ∀ r → Any (_≡ r) rs → isOblig (phase r) ≡ true →
  ∀ B → Any (_≡ B) (untilKindsOf (ruleOf fam (kind r))) →
  fs (key r) B ≡ true

OnceUntilSafe : Fam → List Row → (ℕ → Bool) → Set
OnceUntilSafe fam rs ofs =
  ∀ r → Any (_≡ r) rs → isOblig (phase r) ≡ true →
  ∀ o → Any (_≡ o) (untilOncesOf (ruleOf fam (kind r))) →
  ofs o ≡ true

OnceEveryInv : Fam → Bool → List ℕ → (ℕ → ℕ → Bool) → (ℕ → OncePhase) → Set
OnceEveryInv fam cl ms fs op =
  ∀ o B → onceSpec fam o ≡ just (oForEvery B) →
  (op o ≡ gopen ⊎ op o ≡ gres) →
  cl ≡ true × (∀ k → T (elem k ms) → fs k B ≡ true)

record UnifiedInv (fam : Fam) (s : UState) : Set where
  constructor mkInv
  field
    idsBelow      : Below (next s) (rows s)
    idsDistinct   : Distinct (idsOf (rows s))
    clockOk       : Clock (tick s) (rows s)
    factExact     : FactExact (rows s) (facts s)
    onceFactExact : OnceFactExact (oncePhase s) (onceFacts s)
    untilSafe     : UntilSafe fam (rows s) (facts s)
    onceUntilSafe : OnceUntilSafe fam (rows s) (onceFacts s)
    onceEveryInv  : OnceEveryInv fam (closed s) (members s) (facts s) (oncePhase s)

open UnifiedInv public

------------------------------------------------------------------------
-- Initial state invariant.
------------------------------------------------------------------------

initOnce-not-res : ∀ fam o → isGRes (initOncePhase fam o) ≡ false
initOnce-not-res fam o with onceSpec fam o
... | just oUnheld       = refl
... | just (oForEvery _) = refl
... | nothing            = refl

init-onceEvery : ∀ fam → OnceEveryInv fam false [] (λ _ _ → false) (initOncePhase fam)
init-onceEvery fam o B spec ph with onceSpec fam o | spec
... | just (oForEvery _) | refl with ph
... | inj₁ ()
... | inj₂ ()

init-inv : ∀ fam → UnifiedInv fam (initState fam)
init-inv fam = mkInv
  (λ r ())
  tt
  (λ r ())
  (λ k kd → refl)
  (λ o → sym (initOnce-not-res fam o))
  (λ r ())
  (λ r ())
  (init-onceEvery fam)

------------------------------------------------------------------------
-- Row transformation lemmas.
------------------------------------------------------------------------

idsOf-setPhase : ∀ ident ph rs → idsOf (setRowPhase ident ph rs) ≡ idsOf rs
idsOf-setPhase ident ph []       = refl
idsOf-setPhase ident ph (r ∷ rs) with id r ≟ ident
... | yes _ = cong (id r ∷_) (idsOf-setPhase ident ph rs)
... | no _  = cong (id r ∷_) (idsOf-setPhase ident ph rs)

idsOf-openRowAt : ∀ ident t rs → idsOf (openRowAt ident t rs) ≡ idsOf rs
idsOf-openRowAt ident t []       = refl
idsOf-openRowAt ident t (r ∷ rs) with id r ≟ ident
... | yes _ = cong (id r ∷_) (idsOf-openRowAt ident t rs)
... | no _  = cong (id r ∷_) (idsOf-openRowAt ident t rs)

idsOf-revertRow : ∀ b ident t rs → idsOf (revertRow b ident t rs) ≡ idsOf rs
idsOf-revertRow true  ident t rs = idsOf-openRowAt ident t rs
idsOf-revertRow false ident _ rs = idsOf-setPhase ident popen rs

setPhase-mem : ∀ ident ph rs {q} → Any (_≡ q) (setRowPhase ident ph rs) →
               Σ Row (λ r → Any (_≡ r) rs ×
                 ((id r ≡ ident × q ≡ record r { phase = ph }) ⊎ (id r ≢ ident × q ≡ r)))
setPhase-mem ident ph []       ()
setPhase-mem ident ph (r ∷ rs) m with id r ≟ ident
... | yes eq with m
...   | here refl = r , here refl , inj₁ (eq , refl)
...   | there mt  = let r' , mr' , st = setPhase-mem ident ph rs mt in r' , there mr' , st
setPhase-mem ident ph (r ∷ rs) m | no ¬eq with m
...   | here refl = r , here refl , inj₂ (¬eq , refl)
...   | there mt  = let r' , mr' , st = setPhase-mem ident ph rs mt in r' , there mr' , st

openRowAt-mem : ∀ ident t rs {q} → Any (_≡ q) (openRowAt ident t rs) →
                Σ Row (λ r → Any (_≡ r) rs ×
                  ((id r ≡ ident × q ≡ record r { phase = popen ; openedAt = t })
                   ⊎ (id r ≢ ident × q ≡ r)))
openRowAt-mem ident t []       ()
openRowAt-mem ident t (r ∷ rs) m with id r ≟ ident
... | yes eq with m
...   | here refl = r , here refl , inj₁ (eq , refl)
...   | there mt  = let r' , mr' , st = openRowAt-mem ident t rs mt in r' , there mr' , st
openRowAt-mem ident t (r ∷ rs) m | no ¬eq with m
...   | here refl = r , here refl , inj₂ (¬eq , refl)
...   | there mt  = let r' , mr' , st = openRowAt-mem ident t rs mt in r' , there mr' , st

dropKeyRows-mem : ∀ {k rs q} → Any (_≡ q) (dropKeyRows k rs) → Any (_≡ q) rs × key q ≢ k
dropKeyRows-mem {rs = []} ()
dropKeyRows-mem {k} {r ∷ rs} {q} m with key r ≟ k
... | yes _ = let mr , ne = dropKeyRows-mem m in there mr , ne
... | no ¬k with m
...   | here refl = here refl , ¬k
...   | there mt  = let mr , ne = dropKeyRows-mem mt in there mr , ne

dropKeyRows-keep : ∀ {k rs q} → Any (_≡ q) rs → key q ≢ k → Any (_≡ q) (dropKeyRows k rs)
dropKeyRows-keep {k} {r ∷ rs} m ne with key r ≟ k
... | yes eq with m
...   | here refl = ⊥-elim (ne eq)
...   | there mt  = dropKeyRows-keep mt ne
dropKeyRows-keep {k} {r ∷ rs} m ne | no _ with m
...   | here refl = here refl
...   | there mt  = there (dropKeyRows-keep mt ne)

distinct-dropKey : ∀ k {rs} → Distinct (idsOf rs) → Distinct (idsOf (dropKeyRows k rs))
distinct-dropKey k {[]}     tt = tt
distinct-dropKey k {r ∷ rs} (fresh , dist) with key r ≟ k
... | yes _ = distinct-dropKey k dist
... | no _  =
  (λ m → fresh (lift-id m)) , distinct-dropKey k dist
  where
    lift-id : ∀ {x xs} → Any (_≡ x) (idsOf (dropKeyRows k xs)) → Any (_≡ x) (idsOf xs)
    lift-id {xs = []} ()
    lift-id {x} {y ∷ ys} m with key y ≟ k
    ... | yes _ = there (lift-id m)
    ... | no _ with m
    ...   | here eq = here eq
    ...   | there mt = there (lift-id mt)

------------------------------------------------------------------------
-- hasResolved preservation lemmas.
------------------------------------------------------------------------

hasResolved-openRowAt : ∀ ident t rs k kd →
  (∀ r → Any (_≡ r) rs → id r ≡ ident → isResolved (phase r) ≡ false) →
  hasResolved (openRowAt ident t rs) k kd ≡ hasResolved rs k kd
hasResolved-openRowAt ident t []       k kd _ = refl
hasResolved-openRowAt ident t (r ∷ rs) k kd nr with id r ≟ ident
... | yes eq =
  let phf = nr r (here refl) eq
      rec = hasResolved-openRowAt ident t rs k kd (λ q mq → nr q (there mq))
  in ∨-cong (cong (λ z → ⌊ key r ≟ k ⌋ ∧ ⌊ kind r ≟ kd ⌋ ∧ z) (sym phf)) rec
... | no _ =
  ∨-cong refl (hasResolved-openRowAt ident t rs k kd (λ q mq → nr q (there mq)))

hasResolved-setWithdrawn : ∀ ident rs k kd →
  (∀ r → Any (_≡ r) rs → id r ≡ ident → isResolved (phase r) ≡ false) →
  hasResolved (setRowPhase ident pwithdrawn rs) k kd ≡ hasResolved rs k kd
hasResolved-setWithdrawn ident []       k kd _ = refl
hasResolved-setWithdrawn ident (r ∷ rs) k kd nr with id r ≟ ident
... | yes eq =
  let phf = nr r (here refl) eq
      rec = hasResolved-setWithdrawn ident rs k kd (λ q mq → nr q (there mq))
  in ∨-cong (cong (λ z → ⌊ key r ≟ k ⌋ ∧ ⌊ kind r ≟ kd ⌋ ∧ z) (sym phf)) rec
... | no _ =
  ∨-cong refl (hasResolved-setWithdrawn ident rs k kd (λ q mq → nr q (there mq)))

hasResolved-setRes : ∀ ident ph rs r k kd →
  isResolved ph ≡ true →
  Distinct (idsOf rs) →
  Any (_≡ r) rs →
  id r ≡ ident →
  hasResolved (setRowPhase ident ph rs) k kd ≡
    set2 (hasResolved rs) (key r) (kind r) true k kd
hasResolved-setRes ident ph rs r k kd isR dist mr ideq with k ≟ key r | kd ≟ kind r
... | yes refl | yes refl =
  hasResolved-complete (setRowPhase ident ph rs) k kd (record r { phase = ph })
    (go rs mr ideq) refl refl isR
  where
    go : ∀ {r'} qs → Any (_≡ r') qs → id r' ≡ ident →
         Any (_≡ record r' { phase = ph }) (setRowPhase ident ph qs)
    go (q ∷ qs) (here refl) eq rewrite nat-yes (id q) ident eq = here refl
    go (q ∷ qs) (there mt)  eq with id q ≟ ident
    ... | yes _ = there (go qs mt eq)
    ... | no _  = there (go qs mt eq)
... | yes ek | no ¬ed =
  miss rs (λ q mq qid →
    let q≡r = unique-id dist mq mr (trans qid (sym ideq))
    in λ { (_ , d') → ¬ed (trans (sym d') (cong kind q≡r)) })
  where
    hd-eq : ∀ q → ¬ (key q ≡ k × kind q ≡ kd) →
            (⌊ key q ≟ k ⌋ ∧ ⌊ kind q ≟ kd ⌋ ∧ isResolved ph) ≡
            (⌊ key q ≟ k ⌋ ∧ ⌊ kind q ≟ kd ⌋ ∧ isResolved (phase q))
    hd-eq q ¬p with key q ≟ k | kind q ≟ kd
    ... | yes qk | yes qd = ⊥-elim (¬p (qk , qd))
    ... | yes _  | no _   = refl
    ... | no _   | _      = refl

    miss : ∀ qs → (∀ q → Any (_≡ q) qs → id q ≡ ident → ¬ (key q ≡ k × kind q ≡ kd)) →
           hasResolved (setRowPhase ident ph qs) k kd ≡ hasResolved qs k kd
    miss []       _ = refl
    miss (q ∷ qs) f with id q ≟ ident
    ... | no _   = ∨-cong refl (miss qs (λ p mp → f p (there mp)))
    ... | yes eq = ∨-cong (hd-eq q (f q (here refl) eq)) (miss qs (λ p mp → f p (there mp)))
... | no ¬ek | _ =
  miss rs (λ q mq qid →
    let q≡r = unique-id dist mq mr (trans qid (sym ideq))
    in λ { (k' , _) → ¬ek (trans (sym k') (cong key q≡r)) })
  where
    hd-eq : ∀ q → ¬ (key q ≡ k × kind q ≡ kd) →
            (⌊ key q ≟ k ⌋ ∧ ⌊ kind q ≟ kd ⌋ ∧ isResolved ph) ≡
            (⌊ key q ≟ k ⌋ ∧ ⌊ kind q ≟ kd ⌋ ∧ isResolved (phase q))
    hd-eq q ¬p with key q ≟ k | kind q ≟ kd
    ... | yes qk | yes qd = ⊥-elim (¬p (qk , qd))
    ... | yes _  | no _   = refl
    ... | no _   | _      = refl

    miss : ∀ qs → (∀ q → Any (_≡ q) qs → id q ≡ ident → ¬ (key q ≡ k × kind q ≡ kd)) →
           hasResolved (setRowPhase ident ph qs) k kd ≡ hasResolved qs k kd
    miss []       _ = refl
    miss (q ∷ qs) f with id q ≟ ident
    ... | no _   = ∨-cong refl (miss qs (λ p mp → f p (there mp)))
    ... | yes eq = ∨-cong (hd-eq q (f q (here refl) eq)) (miss qs (λ p mp → f p (there mp)))

hasResolved-revert-miss : ∀ b ident t rs r k kd →
  Distinct (idsOf rs) →
  Any (_≡ r) rs →
  id r ≡ ident →
  ¬ (k ≡ key r × kd ≡ kind r) →
  hasResolved (revertRow b ident t rs) k kd ≡ hasResolved rs k kd
hasResolved-revert-miss b ident t rs r k kd dist mr ideq ¬both = go b rs
  (λ q mq qid →
    let q≡r = unique-id dist mq mr (trans qid (sym ideq))
    in λ { (qk , qd) → ¬both (trans (sym qk) (cong key q≡r) , trans (sym qd) (cong kind q≡r)) })
  where
    hd-eq : ∀ q → ¬ (key q ≡ k × kind q ≡ kd) →
            (⌊ key q ≟ k ⌋ ∧ ⌊ kind q ≟ kd ⌋ ∧ false) ≡
            (⌊ key q ≟ k ⌋ ∧ ⌊ kind q ≟ kd ⌋ ∧ isResolved (phase q))
    hd-eq q ¬p with key q ≟ k | kind q ≟ kd
    ... | yes qk | yes qd = ⊥-elim (¬p (qk , qd))
    ... | yes _  | no _   = refl
    ... | no _   | _      = refl

    go : ∀ b' qs → (∀ q → Any (_≡ q) qs → id q ≡ ident → ¬ (key q ≡ k × kind q ≡ kd)) →
         hasResolved (revertRow b' ident t qs) k kd ≡ hasResolved qs k kd
    go true  []       _ = refl
    go true  (q ∷ qs) f with id q ≟ ident
    ... | no _   = ∨-cong refl (go true qs (λ p mp → f p (there mp)))
    ... | yes eq = ∨-cong (hd-eq q (f q (here refl) eq)) (go true qs (λ p mp → f p (there mp)))
    go false []       _ = refl
    go false (q ∷ qs) f with id q ≟ ident
    ... | no _   = ∨-cong refl (go false qs (λ p mp → f p (there mp)))
    ... | yes eq = ∨-cong (hd-eq q (f q (here refl) eq)) (go false qs (λ p mp → f p (there mp)))

hasResolved-dropKey : ∀ k rs k' kd →
  hasResolved (dropKeyRows k rs) k' kd ≡ dropKeyFacts k (hasResolved rs) k' kd
hasResolved-dropKey k rs k' kd with k' ≟ k
... | yes refl = no-key rs
  where
    no-key : ∀ qs → hasResolved (dropKeyRows k' qs) k' kd ≡ false
    no-key []       = refl
    no-key (q ∷ qs) with key q ≟ k'
    ... | yes _  = no-key qs
    ... | no ¬qk rewrite nat-no (key q) k' ¬qk = no-key qs
... | no ¬eq = keep-other rs
  where
    keep-other : ∀ qs → hasResolved (dropKeyRows k qs) k' kd ≡ hasResolved qs k' kd
    keep-other []       = refl
    keep-other (q ∷ qs) with key q ≟ k
    ... | yes refl rewrite nat-no k k' (λ e → ¬eq (sym e)) = keep-other qs
    ... | no _     = ∨-cong refl (keep-other qs)

------------------------------------------------------------------------
-- sealOnce preserves OnceFactExact and OnceEveryInv.
------------------------------------------------------------------------

seal-isGRes : ∀ fam cl ms fs op o →
  isGRes (sealOnce fam cl ms fs op o) ≡ isGRes (op o)
seal-isGRes fam cl ms fs op o with onceSpec fam o | op o | cl
... | just (oForEvery B) | gheld | true with allMembersHave ms fs B
...   | true  = refl
...   | false = refl
seal-isGRes fam cl ms fs op o | just (oForEvery _) | gheld | false = refl
seal-isGRes fam cl ms fs op o | just (oForEvery _) | gopen | _     = refl
seal-isGRes fam cl ms fs op o | just (oForEvery _) | gres  | _     = refl
seal-isGRes fam cl ms fs op o | just oUnheld       | _     | _     = refl
seal-isGRes fam cl ms fs op o | nothing            | _     | _     = refl

seal-onceEvery : ∀ fam cl ms fs op →
  OnceEveryInv fam cl ms fs op →
  OnceEveryInv fam cl ms fs (sealOnce fam cl ms fs op)
seal-onceEvery fam cl ms fs op inv o B spec ph rewrite spec with op o in eqop | cl in eqcl
... | gheld | true with allMembersHave ms fs B in eqall
...   | true  = refl , allMembersHave-sound ms fs B eqall
...   | false = ⊥-elim (no-gheld ph)
  where
    no-gheld : gheld ≡ gopen ⊎ gheld ≡ gres → ⊥
    no-gheld (inj₁ ())
    no-gheld (inj₂ ())
seal-onceEvery fam cl ms fs op inv o B spec ph | gheld | false =
  ⊥-elim (no-gheld ph)
  where
    no-gheld : gheld ≡ gopen ⊎ gheld ≡ gres → ⊥
    no-gheld (inj₁ ())
    no-gheld (inj₂ ())
seal-onceEvery fam cl ms fs op inv o B spec ph | gopen | _ =
  inv o B spec (inj₁ eqop)
seal-onceEvery fam cl ms fs op inv o B spec ph | gres  | _ =
  inv o B spec (inj₂ eqop)

------------------------------------------------------------------------
-- Preservation of UnifiedInv by every step.
------------------------------------------------------------------------

set2-true-mono : ∀ fs k d k' d' → fs k' d' ≡ true → set2 fs k d true k' d' ≡ true
set2-true-mono fs k d k' d' eq with k' ≟ k | d' ≟ d
... | yes _ | yes _ = refl
... | yes _ | no _  = eq
... | no _  | _     = eq

step-inv : ∀ {fam s a s'} → UnifiedInv fam s → Step fam s a s' → UnifiedInv fam s'

-- 1. Arrive
step-inv {fam} {s} inv (sArrive {k = k} {kd = kd} {ix = ix} admit _) =
  mkInv below' dist' clk' fe' ofe' us' ous' oei'
  where
    b   = opens? fam s k ix (next s) kd
    ph  = if b then popen else pheld
    nr  = mkRow k ix (next s) kd ph (tick s) (tick s)
    rs' = nr ∷ rows s
    ms' = if hasHeldOnce fam then addMember k (members s) else members s

    below' : Below (suc (next s)) rs'
    below' _ (here refl) = n<1+n (next s)
    below' q (there mq)  = m<n⇒m<1+n (idsBelow inv q mq)

    freshId : ¬ Any (_≡ next s) (idsOf (rows s))
    freshId m = no-lt (go (rows s) (idsBelow inv) m)
      where
        go : ∀ qs → Below (next s) qs → Any (_≡ next s) (idsOf qs) → next s < next s
        go (q ∷ qs) bl (here eq) = subst (_< next s) eq (bl q (here refl))
        go (q ∷ qs) bl (there mt) = go qs (λ p mp → bl p (there mp)) mt
        no-lt : next s < next s → ⊥
        no-lt lt = <⇒≢ lt refl

    dist' : Distinct (idsOf rs')
    dist' = freshId , idsDistinct inv

    clk' : Clock (suc (tick s)) rs'
    clk' _ (here refl) = n<1+n (tick s) , n<1+n (tick s)
    clk' q (there mq)  =
      let bn , op = clockOk inv q mq
      in m<n⇒m<1+n bn , m<n⇒m<1+n op

    nr-not-res : isResolved ph ≡ false
    nr-not-res with b
    ... | true  = refl
    ... | false = refl

    fe' : FactExact rs' (facts s)
    fe' k' kd' =
      trans (factExact inv k' kd')
            (sym (cong (_∨ hasResolved (rows s) k' kd')
                       (trans (cong (λ z → ⌊ k ≟ k' ⌋ ∧ ⌊ kd ≟ kd' ⌋ ∧ z) nr-not-res)
                              (∧-false ⌊ k ≟ k' ⌋ ⌊ kd ≟ kd' ⌋))))
      where
        ∧-false : ∀ x y → x ∧ y ∧ false ≡ false
        ∧-false true  true  = refl
        ∧-false true  false = refl
        ∧-false false _     = refl

    ofe' : OnceFactExact (oncePhase s) (onceFacts s)
    ofe' = onceFactExact inv

    us' : UntilSafe fam rs' (facts s)
    us' _ (here refl) ob B mem with opens? fam s k ix (next s) kd in eqb
    ... | true  = opens-untilKind fam s k ix (next s) kd B eqb mem
    ... | false = ⊥-elim (false≢true ob)
    us' q (there mq) ob B mem = untilSafe inv q mq ob B mem

    ous' : OnceUntilSafe fam rs' (onceFacts s)
    ous' _ (here refl) ob o mem with opens? fam s k ix (next s) kd in eqb
    ... | true  = opens-untilOnce fam s k ix (next s) kd o eqb mem
    ... | false = ⊥-elim (false≢true ob)
    ous' q (there mq) ob o mem = onceUntilSafe inv q mq ob o mem

    oei' : OnceEveryInv fam (closed s) ms' (facts s) (oncePhase s)
    oei' o B spec op with onceEveryInv inv o B spec op
    ... | cl , mf = cl , mem-ok
      where
        hho : hasHeldOnce fam ≡ true
        hho = heldOnceOk fam o B spec

        inM : T (elem k (members s))
        inM with admit hho
        ... | inj₁ cf = ⊥-elim (true≢false (trans (sym cl) cf))
        ... | inj₂ tm = tm

        ms'-eq : ms' ≡ members s
        ms'-eq rewrite hho | T→≡true inM = refl

        mem-ok : ∀ k' → T (elem k' ms') → facts s k' B ≡ true
        mem-ok k' tk = mf k' (subst (λ z → T (elem k' z)) ms'-eq tk)

-- 2. Open held row
step-inv {fam} {s} inv (sOpen {ident = ident} {r = r} mr ideq phr ok) =
  mkInv below' dist' clk' fe' ofe' us' ous' oei'
  where
    rs' = openRowAt ident (tick s) (rows s)

    below' : Below (next s) rs'
    below' q mq with openRowAt-mem ident (tick s) (rows s) mq
    ... | r' , mr' , inj₁ (_ , refl) = idsBelow inv r' mr'
    ... | r' , mr' , inj₂ (_ , refl) = idsBelow inv r' mr'

    dist' : Distinct (idsOf rs')
    dist' = subst Distinct (sym (idsOf-openRowAt ident (tick s) (rows s))) (idsDistinct inv)

    clk' : Clock (suc (tick s)) rs'
    clk' q mq with openRowAt-mem ident (tick s) (rows s) mq
    ... | r' , mr' , inj₁ (_ , refl) = m<n⇒m<1+n (proj₁ (clockOk inv r' mr')) , n<1+n (tick s)
    ... | r' , mr' , inj₂ (_ , refl) =
      let bn , oa = clockOk inv r' mr' in m<n⇒m<1+n bn , m<n⇒m<1+n oa

    nr-not-res : ∀ q → Any (_≡ q) (rows s) → id q ≡ ident → isResolved (phase q) ≡ false
    nr-not-res q mq qid =
      let q≡r = unique-id (idsDistinct inv) mq mr (trans qid (sym ideq))
      in subst (λ x → isResolved (phase x) ≡ false) (sym q≡r) (cong isResolved phr)

    fe' : FactExact rs' (facts s)
    fe' k' kd' =
      trans (factExact inv k' kd')
            (sym (hasResolved-openRowAt ident (tick s) (rows s) k' kd' nr-not-res))

    ofe' : OnceFactExact (oncePhase s) (onceFacts s)
    ofe' = onceFactExact inv

    us' : UntilSafe fam rs' (facts s)
    us' q mq ob B mem with openRowAt-mem ident (tick s) (rows s) mq
    ... | r' , mr' , inj₁ (qid , refl) =
      let r'≡r = unique-id (idsDistinct inv) mr' mr (trans qid (sym ideq))
      in subst (λ x → facts s (key x) B ≡ true) (sym r'≡r)
               (opens-untilKind fam s (key r) (index r) (id r) (kind r) B ok
                  (subst (λ x → Any (_≡ B) (untilKindsOf (ruleOf fam (kind x)))) r'≡r mem))
    ... | r' , mr' , inj₂ (_ , refl) = untilSafe inv r' mr' ob B mem

    ous' : OnceUntilSafe fam rs' (onceFacts s)
    ous' q mq ob o mem with openRowAt-mem ident (tick s) (rows s) mq
    ... | r' , mr' , inj₁ (qid , refl) =
      let r'≡r = unique-id (idsDistinct inv) mr' mr (trans qid (sym ideq))
      in opens-untilOnce fam s (key r) (index r) (id r) (kind r) o ok
           (subst (λ x → Any (_≡ o) (untilOncesOf (ruleOf fam (kind x)))) r'≡r mem)
    ... | r' , mr' , inj₂ (_ , refl) = onceUntilSafe inv r' mr' ob o mem

    oei' : OnceEveryInv fam (closed s) (members s) (facts s) (oncePhase s)
    oei' = onceEveryInv inv

-- 3. Meet / retry
step-inv inv (sMeet _ _ _) = inv

-- 4. Resolve
step-inv {fam} {s} inv (sResolve {ident = ident} {r = r} mr ideq phr) =
  mkInv below' dist' clk' fe' ofe' us' ous' oei'
  where
    rs' = setRowPhase ident pres (rows s)
    fs' = set2 (facts s) (key r) (kind r) true
    op' = sealOnce fam (closed s) (members s) fs' (oncePhase s)

    below' : Below (next s) rs'
    below' q mq with setPhase-mem ident pres (rows s) mq
    ... | r' , mr' , inj₁ (_ , refl) = idsBelow inv r' mr'
    ... | r' , mr' , inj₂ (_ , refl) = idsBelow inv r' mr'

    dist' : Distinct (idsOf rs')
    dist' = subst Distinct (sym (idsOf-setPhase ident pres (rows s))) (idsDistinct inv)

    clk' : Clock (suc (tick s)) rs'
    clk' q mq with setPhase-mem ident pres (rows s) mq
    ... | r' , mr' , inj₁ (_ , refl) =
      let bn , oa = clockOk inv r' mr' in m<n⇒m<1+n bn , m<n⇒m<1+n oa
    ... | r' , mr' , inj₂ (_ , refl) =
      let bn , oa = clockOk inv r' mr' in m<n⇒m<1+n bn , m<n⇒m<1+n oa

    fe' : FactExact rs' fs'
    fe' k' kd' =
      trans (set2-eq (facts s) (hasResolved (rows s)) (factExact inv) (key r) (kind r) true k' kd')
            (sym (hasResolved-setRes ident pres (rows s) r k' kd' refl (idsDistinct inv) mr ideq))
      where
        set2-eq : ∀ f g → (∀ a b → f a b ≡ g a b) → ∀ k d v a b →
                  set2 f k d v a b ≡ set2 g k d v a b
        set2-eq f g fg k d v a b with a ≟ k | b ≟ d
        ... | yes _ | yes _ = refl
        ... | yes _ | no _  = fg a b
        ... | no _  | _     = fg a b

    ofe' : OnceFactExact op' (onceFacts s)
    ofe' o = trans (onceFactExact inv o)
                   (sym (seal-isGRes fam (closed s) (members s) fs' (oncePhase s) o))

    us' : UntilSafe fam rs' fs'
    us' q mq ob B mem with setPhase-mem ident pres (rows s) mq
    ... | r' , mr' , inj₁ (qid , refl) =
      let r'≡r = unique-id (idsDistinct inv) mr' mr (trans qid (sym ideq))
          ob0  = subst (λ x → isOblig (phase x) ≡ true) (sym r'≡r) (cong isOblig phr)
      in set2-true-mono (facts s) (key r) (kind r) (key r') B
           (untilSafe inv r' mr' ob0 B mem)
    ... | r' , mr' , inj₂ (_ , refl) =
      set2-true-mono (facts s) (key r) (kind r) (key r') B
        (untilSafe inv r' mr' ob B mem)

    ous' : OnceUntilSafe fam rs' (onceFacts s)
    ous' q mq ob o mem with setPhase-mem ident pres (rows s) mq
    ... | r' , mr' , inj₁ (qid , refl) =
      let r'≡r = unique-id (idsDistinct inv) mr' mr (trans qid (sym ideq))
          ob0  = subst (λ x → isOblig (phase x) ≡ true) (sym r'≡r) (cong isOblig phr)
      in onceUntilSafe inv r' mr' ob0 o mem
    ... | r' , mr' , inj₂ (_ , refl) = onceUntilSafe inv r' mr' ob o mem

    oei0 : OnceEveryInv fam (closed s) (members s) fs' (oncePhase s)
    oei0 o B spec op =
      let cl , mf = onceEveryInv inv o B spec op
      in cl , (λ k' tk → set2-true-mono (facts s) (key r) (kind r) k' B (mf k' tk))

    oei' : OnceEveryInv fam (closed s) (members s) fs' op'
    oei' = seal-onceEvery fam (closed s) (members s) fs' (oncePhase s) oei0

-- 5. GiveUp (same effect on facts and seal as Resolve, phase is pgaveup)
step-inv {fam} {s} inv (sGiveUp {ident = ident} {r = r} mr ideq phr) =
  mkInv below' dist' clk' fe' ofe' us' ous' oei'
  where
    rs' = setRowPhase ident pgaveup (rows s)
    fs' = set2 (facts s) (key r) (kind r) true
    op' = sealOnce fam (closed s) (members s) fs' (oncePhase s)

    below' : Below (next s) rs'
    below' q mq with setPhase-mem ident pgaveup (rows s) mq
    ... | r' , mr' , inj₁ (_ , refl) = idsBelow inv r' mr'
    ... | r' , mr' , inj₂ (_ , refl) = idsBelow inv r' mr'

    dist' : Distinct (idsOf rs')
    dist' = subst Distinct (sym (idsOf-setPhase ident pgaveup (rows s))) (idsDistinct inv)

    clk' : Clock (suc (tick s)) rs'
    clk' q mq with setPhase-mem ident pgaveup (rows s) mq
    ... | r' , mr' , inj₁ (_ , refl) =
      let bn , oa = clockOk inv r' mr' in m<n⇒m<1+n bn , m<n⇒m<1+n oa
    ... | r' , mr' , inj₂ (_ , refl) =
      let bn , oa = clockOk inv r' mr' in m<n⇒m<1+n bn , m<n⇒m<1+n oa

    fe' : FactExact rs' fs'
    fe' k' kd' =
      trans (set2-eq (facts s) (hasResolved (rows s)) (factExact inv) (key r) (kind r) true k' kd')
            (sym (hasResolved-setRes ident pgaveup (rows s) r k' kd' refl (idsDistinct inv) mr ideq))
      where
        set2-eq : ∀ f g → (∀ a b → f a b ≡ g a b) → ∀ k d v a b →
                  set2 f k d v a b ≡ set2 g k d v a b
        set2-eq f g fg k d v a b with a ≟ k | b ≟ d
        ... | yes _ | yes _ = refl
        ... | yes _ | no _  = fg a b
        ... | no _  | _     = fg a b

    ofe' : OnceFactExact op' (onceFacts s)
    ofe' o = trans (onceFactExact inv o)
                   (sym (seal-isGRes fam (closed s) (members s) fs' (oncePhase s) o))

    us' : UntilSafe fam rs' fs'
    us' q mq ob B mem with setPhase-mem ident pgaveup (rows s) mq
    ... | r' , mr' , inj₁ (qid , refl) =
      let r'≡r = unique-id (idsDistinct inv) mr' mr (trans qid (sym ideq))
          ob0  = subst (λ x → isOblig (phase x) ≡ true) (sym r'≡r) (cong isOblig phr)
      in set2-true-mono (facts s) (key r) (kind r) (key r') B
           (untilSafe inv r' mr' ob0 B mem)
    ... | r' , mr' , inj₂ (_ , refl) =
      set2-true-mono (facts s) (key r) (kind r) (key r') B
        (untilSafe inv r' mr' ob B mem)

    ous' : OnceUntilSafe fam rs' (onceFacts s)
    ous' q mq ob o mem with setPhase-mem ident pgaveup (rows s) mq
    ... | r' , mr' , inj₁ (qid , refl) =
      let r'≡r = unique-id (idsDistinct inv) mr' mr (trans qid (sym ideq))
          ob0  = subst (λ x → isOblig (phase x) ≡ true) (sym r'≡r) (cong isOblig phr)
      in onceUntilSafe inv r' mr' ob0 o mem
    ... | r' , mr' , inj₂ (_ , refl) = onceUntilSafe inv r' mr' ob o mem

    oei0 : OnceEveryInv fam (closed s) (members s) fs' (oncePhase s)
    oei0 o B spec op =
      let cl , mf = onceEveryInv inv o B spec op
      in cl , (λ k' tk → set2-true-mono (facts s) (key r) (kind r) k' B (mf k' tk))

    oei' : OnceEveryInv fam (closed s) (members s) fs' op'
    oei' = seal-onceEvery fam (closed s) (members s) fs' (oncePhase s) oei0

-- 6. Withdraw
step-inv {fam} {s} inv (sWithdraw {ident = ident} {r = r} mr ideq phr) =
  mkInv below' dist' clk' fe' ofe' us' ous' oei'
  where
    rs' = setRowPhase ident pwithdrawn (rows s)

    below' : Below (next s) rs'
    below' q mq with setPhase-mem ident pwithdrawn (rows s) mq
    ... | r' , mr' , inj₁ (_ , refl) = idsBelow inv r' mr'
    ... | r' , mr' , inj₂ (_ , refl) = idsBelow inv r' mr'

    dist' : Distinct (idsOf rs')
    dist' = subst Distinct (sym (idsOf-setPhase ident pwithdrawn (rows s))) (idsDistinct inv)

    clk' : Clock (suc (tick s)) rs'
    clk' q mq with setPhase-mem ident pwithdrawn (rows s) mq
    ... | r' , mr' , inj₁ (_ , refl) =
      let bn , oa = clockOk inv r' mr' in m<n⇒m<1+n bn , m<n⇒m<1+n oa
    ... | r' , mr' , inj₂ (_ , refl) =
      let bn , oa = clockOk inv r' mr' in m<n⇒m<1+n bn , m<n⇒m<1+n oa

    nr-not-res : ∀ q → Any (_≡ q) (rows s) → id q ≡ ident → isResolved (phase q) ≡ false
    nr-not-res q mq qid =
      let q≡r = unique-id (idsDistinct inv) mq mr (trans qid (sym ideq))
      in subst (λ x → isResolved (phase x) ≡ false) (sym q≡r) (cong isResolved phr)

    fe' : FactExact rs' (facts s)
    fe' k' kd' =
      trans (factExact inv k' kd')
            (sym (hasResolved-setWithdrawn ident (rows s) k' kd' nr-not-res))

    ofe' : OnceFactExact (oncePhase s) (onceFacts s)
    ofe' = onceFactExact inv

    us' : UntilSafe fam rs' (facts s)
    us' q mq ob B mem with setPhase-mem ident pwithdrawn (rows s) mq
    ... | r' , mr' , inj₁ (_ , refl) = ⊥-elim (false≢true ob)
    ... | r' , mr' , inj₂ (_ , refl) = untilSafe inv r' mr' ob B mem

    ous' : OnceUntilSafe fam rs' (onceFacts s)
    ous' q mq ob o mem with setPhase-mem ident pwithdrawn (rows s) mq
    ... | r' , mr' , inj₁ (_ , refl) = ⊥-elim (false≢true ob)
    ... | r' , mr' , inj₂ (_ , refl) = onceUntilSafe inv r' mr' ob o mem

    oei' : OnceEveryInv fam (closed s) (members s) (facts s) (oncePhase s)
    oei' = onceEveryInv inv

-- 7. Revert
step-inv {fam} {s} inv (sRevert {ident = ident} {r = r} _ mr ideq phr _ mirror unlock) =
  mkInv below' dist' clk' fe' ofe' us' ous' oei'
  where
    rs' = revertRow (restampOnRevert fam) ident (tick s) (rows s)
    fs' = set2 (facts s) (key r) (kind r) (hasResolved rs' (key r) (kind r))

    revert-mem : ∀ {q} → Any (_≡ q) rs' →
                 Σ Row (λ r' → Any (_≡ r') (rows s) ×
                   key q ≡ key r' × kind q ≡ kind r' × id q ≡ id r' ×
                   born q ≡ born r' ×
                   ((id r' ≡ ident × phase q ≡ popen ×
                     (openedAt q ≡ openedAt r' ⊎ openedAt q ≡ tick s))
                    ⊎ (id r' ≢ ident × q ≡ r')))
    revert-mem {q} mq with restampOnRevert fam
    ... | true with openRowAt-mem ident (tick s) (rows s) mq
    ...   | r' , mr' , inj₁ (qid , refl) =
            r' , mr' , refl , refl , refl , refl , inj₁ (qid , refl , inj₂ refl)
    ...   | r' , mr' , inj₂ (¬qid , refl) =
            r' , mr' , refl , refl , refl , refl , inj₂ (¬qid , refl)
    revert-mem {q} mq | false with setPhase-mem ident popen (rows s) mq
    ...   | r' , mr' , inj₁ (qid , refl) =
            r' , mr' , refl , refl , refl , refl , inj₁ (qid , refl , inj₁ refl)
    ...   | r' , mr' , inj₂ (¬qid , refl) =
            r' , mr' , refl , refl , refl , refl , inj₂ (¬qid , refl)

    below' : Below (next s) rs'
    below' q mq with revert-mem mq
    ... | r' , mr' , _ , _ , eid , _ , _ = subst (_< next s) (sym eid) (idsBelow inv r' mr')

    dist' : Distinct (idsOf rs')
    dist' = subst Distinct (sym (idsOf-revertRow (restampOnRevert fam) ident (tick s) (rows s)))
                  (idsDistinct inv)

    clk' : Clock (suc (tick s)) rs'
    clk' q mq with revert-mem mq
    ... | r' , mr' , _ , _ , _ , ebn , inj₁ (_ , _ , inj₁ eoa) =
      let bn , oa = clockOk inv r' mr'
      in subst (_< suc (tick s)) (sym ebn) (m<n⇒m<1+n bn)
       , subst (_< suc (tick s)) (sym eoa) (m<n⇒m<1+n oa)
    ... | r' , mr' , _ , _ , _ , ebn , inj₁ (_ , _ , inj₂ eoa) =
      let bn , _ = clockOk inv r' mr'
      in subst (_< suc (tick s)) (sym ebn) (m<n⇒m<1+n bn)
       , subst (_< suc (tick s)) (sym eoa) (n<1+n (tick s))
    ... | r' , mr' , _ , _ , _ , _ , inj₂ (_ , refl) =
      let bn , oa = clockOk inv r' mr' in m<n⇒m<1+n bn , m<n⇒m<1+n oa

    fe' : FactExact rs' fs'
    fe' k' kd' with k' ≟ key r | kd' ≟ kind r
    ... | yes refl | yes refl = refl
    ... | yes _    | no ¬ed   =
      trans (factExact inv k' kd')
            (sym (hasResolved-revert-miss (restampOnRevert fam) ident (tick s) (rows s)
                    r k' kd' (idsDistinct inv) mr ideq (λ { (_ , ed) → ¬ed ed })))
    ... | no ¬ek   | _        =
      trans (factExact inv k' kd')
            (sym (hasResolved-revert-miss (restampOnRevert fam) ident (tick s) (rows s)
                    r k' kd' (idsDistinct inv) mr ideq (λ { (ek , _) → ¬ek ek })))

    ofe' : OnceFactExact (oncePhase s) (onceFacts s)
    ofe' = onceFactExact inv

    not-target : ∀ r' → Any (_≡ r') (rows s) → isOblig (phase r') ≡ true →
                 ∀ B → Any (_≡ B) (untilKindsOf (ruleOf fam (kind r'))) →
                 ¬ (key r' ≡ key r × B ≡ kind r)
    not-target r' mr' ob' B mem (ek , eB) with id r' ≟ id r
    ... | yes same =
      let r'≡r = unique-id (idsDistinct inv) mr' mr same
          memr : Any (_≡ kind r) (untilKindsOf (ruleOf fam (kind r)))
          memr = subst (λ x → Any (_≡ x) (untilKindsOf (ruleOf fam (kind r)))) eB
                   (subst (λ y → Any (_≡ B) (untilKindsOf (ruleOf fam (kind y)))) r'≡r mem)
      in elem-false (kind r) (untilKindsOf (ruleOf fam (kind r))) (noSelfUntil fam (kind r)) memr
    ... | no ¬same =
      let nb = mirror r' mr' ¬same ek ob'
      in clash (ruleOf fam (kind r')) refl nb
      where
        clash : ∀ rl → ruleOf fam (kind r') ≡ rl → NotBehindRule rl r r' → ⊥
        clash rNever eq _ with subst (λ x → Any (_≡ B) (untilKindsOf x)) eq mem
        ... | ()
        clash rEarlier eq _ with subst (λ x → Any (_≡ B) (untilKindsOf x)) eq mem
        ... | ()
        clash rAny eq _ with subst (λ x → Any (_≡ B) (untilKindsOf x)) eq mem
        ... | ()
        clash (rNamed wh uk uo) eq (_ , nuk) =
          let memuk = subst (λ x → Any (_≡ kind r) (untilKindsOf x)) eq
                        (subst (λ b → Any (_≡ b) (untilKindsOf (ruleOf fam (kind r')))) eB mem)
          in elem-false (kind r) uk nuk memuk

    us' : UntilSafe fam rs' fs'
    us' q mq ob B mem with revert-mem mq
    ... | r' , mr' , ek , ed , _ , _ , inj₁ (qid , _ , _) =
      let r'≡r = unique-id (idsDistinct inv) mr' mr (trans qid (sym ideq))
          ob0  = subst (λ x → isOblig (phase x) ≡ true) (sym r'≡r) (res⇒oblig phr)
          mem' = subst (λ k → Any (_≡ B) (untilKindsOf (ruleOf fam k))) ed mem
          ¬b   = not-target r' mr' ob0 B mem'
          old  = untilSafe inv r' mr' ob0 B mem'
      in subst (λ k → fs' k B ≡ true) (sym ek)
           (trans (set2-miss (facts s) (key r) (kind r) (hasResolved rs' (key r) (kind r))
                    (key r') B ¬b)
                  old)
    ... | r' , mr' , _ , _ , _ , _ , inj₂ (_ , refl) =
      let ¬b  = not-target r' mr' ob B mem
          old = untilSafe inv r' mr' ob B mem
      in trans (set2-miss (facts s) (key r) (kind r) (hasResolved rs' (key r) (kind r))
                 (key r') B ¬b)
               old

    ous' : OnceUntilSafe fam rs' (onceFacts s)
    ous' q mq ob o mem with revert-mem mq
    ... | r' , mr' , _ , ed , _ , _ , inj₁ (qid , _ , _) =
      let r'≡r = unique-id (idsDistinct inv) mr' mr (trans qid (sym ideq))
          ob0  = subst (λ x → isOblig (phase x) ≡ true) (sym r'≡r) (res⇒oblig phr)
          mem' = subst (λ k → Any (_≡ o) (untilOncesOf (ruleOf fam k))) ed mem
      in onceUntilSafe inv r' mr' ob0 o mem'
    ... | r' , mr' , _ , _ , _ , _ , inj₂ (_ , refl) =
      onceUntilSafe inv r' mr' ob o mem

    oei' : OnceEveryInv fam (closed s) (members s) fs' (oncePhase s)
    oei' o B spec op =
      let cl , mf = onceEveryInv inv o B spec op
      in cl , λ k' tk →
        let ¬b : ¬ (k' ≡ key r × B ≡ kind r)
            ¬b (_ , eB) =
              let gh = unlock o B spec eB
              in case-op op gh
        in trans (set2-miss (facts s) (key r) (kind r) (hasResolved rs' (key r) (kind r)) k' B ¬b)
                 (mf k' tk)
      where
        case-op : oncePhase s o ≡ gopen ⊎ oncePhase s o ≡ gres → oncePhase s o ≡ gheld → ⊥
        case-op (inj₁ op') gh = gheld≢gopen (trans (sym gh) op')
        case-op (inj₂ rs)  gh = gheld≢gres  (trans (sym gh) rs)

-- 8. CloseKeys
step-inv {fam} {s} inv (sCloseKeys hho notCl) =
  mkInv (idsBelow inv) (idsDistinct inv) clk' (factExact inv) ofe'
        (untilSafe inv) (onceUntilSafe inv) oei'
  where
    op' = sealOnce fam true (members s) (facts s) (oncePhase s)

    clk' : Clock (suc (tick s)) (rows s)
    clk' q mq = let bn , oa = clockOk inv q mq in m<n⇒m<1+n bn , m<n⇒m<1+n oa

    ofe' : OnceFactExact op' (onceFacts s)
    ofe' o = trans (onceFactExact inv o)
                   (sym (seal-isGRes fam true (members s) (facts s) (oncePhase s) o))

    oei0 : OnceEveryInv fam true (members s) (facts s) (oncePhase s)
    oei0 o B spec op =
      let cl , _ = onceEveryInv inv o B spec op
      in ⊥-elim (true≢false (trans (sym cl) notCl))

    oei' : OnceEveryInv fam true (members s) (facts s) op'
    oei' = seal-onceEvery fam true (members s) (facts s) (oncePhase s) oei0

-- 9. DropKey (Step.drop_key: drops rows, facts, and member of key k)
step-inv {fam} {s} inv (sDropKey {k = k} nf idle) =
  mkInv below' dist' clk' fe' ofe' us' ous' oei'
  where
    rs' = dropKeyRows k (rows s)
    fs' = dropKeyFacts k (facts s)
    ms' = dropMember k (members s)
    op' = sealOnce fam (closed s) ms' fs' (oncePhase s)

    below' : Below (next s) rs'
    below' q mq = idsBelow inv q (proj₁ (dropKeyRows-mem mq))

    dist' : Distinct (idsOf rs')
    dist' = distinct-dropKey k (idsDistinct inv)

    clk' : Clock (suc (tick s)) rs'
    clk' q mq =
      let bn , oa = clockOk inv q (proj₁ (dropKeyRows-mem mq))
      in m<n⇒m<1+n bn , m<n⇒m<1+n oa

    fe' : FactExact rs' fs'
    fe' k' kd' =
      trans (drop-eq (facts s) (hasResolved (rows s)) (factExact inv) k k' kd')
            (sym (hasResolved-dropKey k (rows s) k' kd'))
      where
        drop-eq : ∀ f g → (∀ a b → f a b ≡ g a b) → ∀ k₀ a b →
                  dropKeyFacts k₀ f a b ≡ dropKeyFacts k₀ g a b
        drop-eq f g fg k₀ a b with a ≟ k₀
        ... | yes _ = refl
        ... | no _  = fg a b

    ofe' : OnceFactExact op' (onceFacts s)
    ofe' o = trans (onceFactExact inv o)
                   (sym (seal-isGRes fam (closed s) ms' fs' (oncePhase s) o))

    us' : UntilSafe fam rs' fs'
    us' q mq ob B mem =
      let mr , ¬qk = dropKeyRows-mem mq
      in trans (dropKeyFacts-miss k (facts s) (key q) B ¬qk)
               (untilSafe inv q mr ob B mem)

    ous' : OnceUntilSafe fam rs' (onceFacts s)
    ous' q mq ob o mem = onceUntilSafe inv q (proj₁ (dropKeyRows-mem mq)) ob o mem

    oei0 : OnceEveryInv fam (closed s) ms' fs' (oncePhase s)
    oei0 o B spec op =
      let gh = nf o B spec
      in ⊥-elim (case-op op gh)
      where
        case-op : oncePhase s o ≡ gopen ⊎ oncePhase s o ≡ gres → oncePhase s o ≡ gheld → ⊥
        case-op (inj₁ op') gh = gheld≢gopen (trans (sym gh) op')
        case-op (inj₂ rs)  gh = gheld≢gres  (trans (sym gh) rs)

    oei' : OnceEveryInv fam (closed s) ms' fs' op'
    oei' = seal-onceEvery fam (closed s) ms' fs' (oncePhase s) oei0

-- 10. DropMember (Graph.drop_key: clears member of key k, keeps resolved rows & facts)
step-inv {fam} {s} inv (sDropMember {k = k} _ nf _ _) =
  mkInv (idsBelow inv) (idsDistinct inv) clk' (factExact inv) ofe'
        (untilSafe inv) (onceUntilSafe inv) oei'
  where
    ms' = dropMember k (members s)
    op' = sealOnce fam (closed s) ms' (facts s) (oncePhase s)

    clk' : Clock (suc (tick s)) (rows s)
    clk' q mq = let bn , oa = clockOk inv q mq in m<n⇒m<1+n bn , m<n⇒m<1+n oa

    ofe' : OnceFactExact op' (onceFacts s)
    ofe' o = trans (onceFactExact inv o)
                   (sym (seal-isGRes fam (closed s) ms' (facts s) (oncePhase s) o))

    oei0 : OnceEveryInv fam (closed s) ms' (facts s) (oncePhase s)
    oei0 o B spec op =
      let gh = nf o B spec
      in ⊥-elim (case-op op gh)
      where
        case-op : oncePhase s o ≡ gopen ⊎ oncePhase s o ≡ gres → oncePhase s o ≡ gheld → ⊥
        case-op (inj₁ op') gh = gheld≢gopen (trans (sym gh) op')
        case-op (inj₂ rs)  gh = gheld≢gres  (trans (sym gh) rs)

    oei' : OnceEveryInv fam (closed s) ms' (facts s) op'
    oei' = seal-onceEvery fam (closed s) ms' (facts s) (oncePhase s) oei0

-- 11. ResolveOnce
step-inv {fam} {s} inv (sResolveOnce {o = o} _ isOp) =
  mkInv (idsBelow inv) (idsDistinct inv) clk' (factExact inv) ofe'
        (untilSafe inv) ous' oei'
  where
    op'  = set1 (oncePhase s) o gres
    ofs' = set1 (onceFacts s) o true

    clk' : Clock (suc (tick s)) (rows s)
    clk' q mq = let bn , oa = clockOk inv q mq in m<n⇒m<1+n bn , m<n⇒m<1+n oa

    ofe' : OnceFactExact op' ofs'
    ofe' o' with o' ≟ o
    ... | yes refl = refl
    ... | no _     = onceFactExact inv o'

    ous' : OnceUntilSafe fam (rows s) ofs'
    ous' q mq ob o' mem with o' ≟ o
    ... | yes refl = refl
    ... | no _     = onceUntilSafe inv q mq ob o' mem

    oei' : OnceEveryInv fam (closed s) (members s) (facts s) op'
    oei' o' B spec ph with o' ≟ o
    ... | yes refl = onceEveryInv inv o' B spec (inj₁ isOp)
    ... | no _     = onceEveryInv inv o' B spec ph

-- 12. RevertOnce
step-inv {fam} {s} inv (sRevertOnce {o = o} _ unh _ _ noW) =
  mkInv (idsBelow inv) (idsDistinct inv) clk' (factExact inv) ofe'
        (untilSafe inv) ous' oei'
  where
    op'  = set1 (oncePhase s) o gopen
    ofs' = set1 (onceFacts s) o false

    clk' : Clock (suc (tick s)) (rows s)
    clk' q mq = let bn , oa = clockOk inv q mq in m<n⇒m<1+n bn , m<n⇒m<1+n oa

    ofe' : OnceFactExact op' ofs'
    ofe' o' with o' ≟ o
    ... | yes refl = refl
    ... | no _     = onceFactExact inv o'

    ous' : OnceUntilSafe fam (rows s) ofs'
    ous' q mq ob o' mem with o' ≟ o
    ... | yes refl =
      ⊥-elim (elem-false o' (untilOncesOf (ruleOf fam (kind q))) (noW q mq ob) mem)
    ... | no _     = onceUntilSafe inv q mq ob o' mem

    oei' : OnceEveryInv fam (closed s) (members s) (facts s) op'
    oei' o' B spec ph with o' ≟ o
    ... | yes refl = ⊥-elim (unh≢fe (trans (sym unh) spec))
      where
        unh≢fe : just oUnheld ≡ just (oForEvery B) → ⊥
        unh≢fe ()
    ... | no _     = onceEveryInv inv o' B spec ph

-- 13. Redeliver and Stay
step-inv inv (sRedeliver _) = inv
step-inv inv sStay          = inv

------------------------------------------------------------------------
-- Reachability preserves UnifiedInv.
------------------------------------------------------------------------

reach-inv : ∀ {fam s} → Reach fam s → UnifiedInv fam s
reach-inv {fam} r-init       = init-inv fam
reach-inv (r-step r st)      = step-inv (reach-inv r) st

------------------------------------------------------------------------
-- FactExact and OnceFactExact on every reachable state.
------------------------------------------------------------------------

fact-exact→ : ∀ {fam s} → Reach fam s → ∀ k kd →
              facts s k kd ≡ true → SomeResolved s k kd
fact-exact→ {s = s} r k kd eq =
  hasResolved-sound (rows s) k kd (trans (sym (factExact (reach-inv r) k kd)) eq)

fact-exact← : ∀ {fam s} → Reach fam s → ∀ k kd →
              SomeResolved s k kd → facts s k kd ≡ true
fact-exact← {s = s} r k kd (q , mq , ek , ed , qr) =
  trans (factExact (reach-inv r) k kd)
        (hasResolved-complete (rows s) k kd q mq ek ed qr)

once-fact-exact→ : ∀ {fam s} → Reach fam s → ∀ o →
                   onceFacts s o ≡ true → ResolvedOnce s o
once-fact-exact→ {s = s} r o eq = go (oncePhase s o) (trans (sym (onceFactExact (reach-inv r) o)) eq)
  where
    go : ∀ ph → isGRes ph ≡ true → ph ≡ gres
    go gres  refl = refl
    go gopen ()
    go gheld ()

once-fact-exact← : ∀ {fam s} → Reach fam s → ∀ o →
                   ResolvedOnce s o → onceFacts s o ≡ true
once-fact-exact← r o eq = trans (onceFactExact (reach-inv r) o) (cong isGRes eq)

------------------------------------------------------------------------
-- Rule-implied safety lemmas over every reachable state (any number
-- of keys and instances, with or without `may revert`).
------------------------------------------------------------------------

-- Lemma 1 (open antecedent):
-- Rule `A held until B resolved` implies
-- `always ((opened k A) implies (some_resolved k B))`.
until-open : ∀ {fam s} → Reach fam s → ∀ k A B →
             Any (_≡ B) (untilKindsOf (ruleOf fam A)) →
             Opened s k A → SomeResolved s k B
until-open {fam} {s} reach k A B mem (r , mr , ek , eA , phr) =
  let inv  = reach-inv reach
      mem' = subst (λ x → Any (_≡ B) (untilKindsOf (ruleOf fam x))) (sym eA) mem
      fk   = untilSafe inv r mr (cong isOblig phr) B mem'
      fk'  = subst (λ x → facts s x B ≡ true) ek fk
  in fact-exact→ reach k B fk'

-- Lemma 1 (some_resolved antecedent):
-- Rule `A held until B resolved` implies
-- `always ((some_resolved k A) implies (some_resolved k B))`.
until-resolved : ∀ {fam s} → Reach fam s → ∀ k A B →
                 Any (_≡ B) (untilKindsOf (ruleOf fam A)) →
                 SomeResolved s k A → SomeResolved s k B
until-resolved {fam} {s} reach k A B mem (r , mr , ek , eA , phr) =
  let inv  = reach-inv reach
      mem' = subst (λ x → Any (_≡ B) (untilKindsOf (ruleOf fam x))) (sym eA) mem
      fk   = untilSafe inv r mr (res⇒oblig phr) B mem'
      fk'  = subst (λ x → facts s x B ≡ true) ek fk
  in fact-exact→ reach k B fk'

-- Lemma 2 (open antecedent):
-- Rule `A held until S resolved` (S once, held or unheld, with or without
-- `never reverted`) implies `always ((opened k A) implies (resolved S))`.
until-once-open : ∀ {fam s} → Reach fam s → ∀ k A o →
                  Any (_≡ o) (untilOncesOf (ruleOf fam A)) →
                  Opened s k A → ResolvedOnce s o
until-once-open {fam} {s} reach k A o mem (r , mr , _ , eA , phr) =
  let inv  = reach-inv reach
      mem' = subst (λ x → Any (_≡ o) (untilOncesOf (ruleOf fam x))) (sym eA) mem
      fo   = onceUntilSafe inv r mr (cong isOblig phr) o mem'
  in once-fact-exact→ reach o fo

-- Lemma 2 (some_resolved antecedent):
-- Rule `A held until S resolved` implies
-- `always ((some_resolved k A) implies (resolved S))`.
until-once-resolved : ∀ {fam s} → Reach fam s → ∀ k A o →
                      Any (_≡ o) (untilOncesOf (ruleOf fam A)) →
                      SomeResolved s k A → ResolvedOnce s o
until-once-resolved {fam} {s} reach k A o mem (r , mr , _ , eA , phr) =
  let inv  = reach-inv reach
      mem' = subst (λ x → Any (_≡ o) (untilOncesOf (ruleOf fam x))) (sym eA) mem
      fo   = onceUntilSafe inv r mr (res⇒oblig phr) o mem'
  in once-fact-exact→ reach o fo

-- Lemma 4 (built-in `for every key` obligation):
-- `S once, held until B resolved for every key` implies that whenever
-- S is open or resolved, the key set is closed and every member key k
-- has `some_resolved k B`.
once-every-obligation : ∀ {fam s} → Reach fam s → ∀ o B →
                        onceSpec fam o ≡ just (oForEvery B) →
                        (OpenedOnce s o ⊎ ResolvedOnce s o) →
                        closed s ≡ true × (∀ k → Member s k → SomeResolved s k B)
once-every-obligation reach o B spec ph =
  let cl , mf = onceEveryInv (reach-inv reach) o B spec ph
  in cl , (λ k mk → fact-exact→ reach k B (mf k mk))

-- Lemma 4 (formula, open once step):
-- `always (((opened S) and (member k)) implies (some_resolved k B))`.
once-every-open : ∀ {fam s} → Reach fam s → ∀ k o B →
                  onceSpec fam o ≡ just (oForEvery B) →
                  OpenedOnce s o → Member s k → SomeResolved s k B
once-every-open reach k o B spec op mk =
  proj₂ (once-every-obligation reach o B spec (inj₁ op)) k mk

-- Lemma 4 (formula, resolved once step):
-- `always (((resolved S) and (member k)) implies (some_resolved k B))`.
once-every-resolved : ∀ {fam s} → Reach fam s → ∀ k o B →
                      onceSpec fam o ≡ just (oForEvery B) →
                      ResolvedOnce s o → Member s k → SomeResolved s k B
once-every-resolved reach k o B spec rs mk =
  proj₂ (once-every-obligation reach o B spec (inj₂ rs)) k mk
