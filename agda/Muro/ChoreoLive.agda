------------------------------------------------------------------------
-- Deadlock freedom for a finite choreography, with no crashes.
--
-- The execution model is synchronous rendezvous. `msg a b ℓ A` is one
-- send and one receive. A choice is a synchronous multicast step:
-- `pick p ℓ` is the chooser selecting `ℓ`, and every other role of the
-- choreography takes that arm in the same step. `Ready` requires every
-- other role to be at its `bra p`. An asynchronous reading, where a
-- role learns the choice only when it interacts, is not this model.
-- There are no queues.
--
-- `g ─[ e ]→ᵍ g′` is the written-order step, plus a message firing
-- under a prefix message that shares no role with it. A choice fires
-- only at the head. A message does not fire under a choice.
--
-- `local g r` is `g ↾ r`: send to a peer, receive from a peer, `sel`
-- when `r` is the chooser, `bra` from the chooser otherwise, and end.
-- A role other than the chooser is an end of that choice, so the local
-- type branches. Plain merge of that local type would drop the choice,
-- and an action inside a branch could then fire before the choice.
-- Plain merge is the restriction of the local type to a peer who is
-- not the chooser. `restrict-agrees` says that restriction is
-- `projectBin`.
--
-- `WellFormed` is the structural part of `Muro.Choreo.check/4`.
-- `choreo-progress` says every reachable projected system is all end,
-- or it can step. That system is every role running its full local
-- projection. It is not about processes that conform pairwise.
-- The design note is `agda/Muro/ChoreoLive.md`.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.ChoreoLive where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Data.String.Properties using (_≟_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

open import Muro.Session using (Ty; unit)
open import Muro.Choreo using (
  DecEq; yes′; no′; ok; Role; role; role-eq; GType; endG; comm; choice;
  Bin; bend; bsend; brecv;
  Part; sameR; internal; external; merged;
  mmap; project-comm; project-choice; parts-of; cons-m; projectBin; projects)
open import Muro.ChoreoPrefix using (Ev; msg; pick; Arm; here; there)

------------------------------------------------------------------------
-- Local types.
------------------------------------------------------------------------

data Local : Set where
  endL : Local
  send : Role → String → Ty → Local → Local
  recv : Role → String → Ty → Local → Local
  sel  : List (String × Local) → Local
  bra  : Role → List (String × Local) → Local

data AtLeast2 {A : Set} : List A → Set where
  two+ : ∀ {x y xs} → AtLeast2 (x ∷ y ∷ xs)

------------------------------------------------------------------------
-- Maybe.
------------------------------------------------------------------------

mapL : {A B : Set} → (A → B) → Maybe A → Maybe B
mapL _ nothing = nothing
mapL f (just x) = just (f x)

bind : {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
bind nothing _ = nothing
bind (just x) f = f x

two : {A : Set} → List A → Maybe (List A)
two (x ∷ y ∷ xs) = just (x ∷ y ∷ xs)
two _ = nothing

is-just : {A : Set} → Maybe A → Bool
is-just (just _) = true
is-just nothing = false

IsJust : {A : Set} → Maybe A → Set
IsJust m = is-just m ≡ true

just-eq : ∀ {A : Set} {m : Maybe A} → IsJust m → Σ A (λ x → m ≡ just x)
just-eq {m = just x} refl = x , refl
just-eq {m = nothing} ()

true≢false : ¬ (true ≡ false)
true≢false ()

-- Abstract the bool before matching it. Matching `{true}` directly makes
-- Agda invert the function that produced the bool, and a nested
-- `wf-ok` exceeds the inversion depth.
∧-split : ∀ {a b} → a ∧ b ≡ true → a ≡ true × b ≡ true
∧-split {a} eq with a
... | true = refl , eq
... | false = ⊥-elim (true≢false (sym eq))

∧-intro : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
∧-intro {a} {b} ea eb with a | b
... | true | true = refl
... | true | false = ⊥-elim (true≢false (sym eb))
... | false | _ = ⊥-elim (true≢false (sym ea))

------------------------------------------------------------------------
-- Projection.
------------------------------------------------------------------------

consL : String → Maybe Local → Maybe (List (String × Local)) → Maybe (List (String × Local))
consL ℓ (just L) (just as) = just ((ℓ , L) ∷ as)
consL _ (just _) nothing = nothing
consL _ nothing _ = nothing

local-comm : {r : Role} (a b : Role) → String → Ty →
  DecEq (a ≡ b) → DecEq (r ≡ a) → DecEq (r ≡ b) → Maybe Local → Maybe Local
local-comm _ _ _ _ (yes′ _) _ _ _ = nothing
local-comm _ b ℓ A (no′ _) (yes′ _) _ m = mapL (send b ℓ A) m
local-comm a _ ℓ A (no′ _) (no′ _) (yes′ _) m = mapL (recv a ℓ A) m
local-comm _ _ _ _ (no′ _) (no′ _) (no′ _) m = m

local-choice : {r : Role} (p : Role) → DecEq (r ≡ p) →
  Maybe (List (String × Local)) → Maybe Local
local-choice _ (yes′ _) m = bind m (λ as → mapL sel (two as))
local-choice p (no′ _) m = bind m (λ as → mapL (bra p) (two as))

mutual
  local : GType → Role → Maybe Local
  local endG _ = just endL
  local (comm a b ℓ A g) r =
    local-comm a b ℓ A (role-eq a b) (role-eq r a) (role-eq r b) (local g r)
  local (choice p bs) r = local-choice p (role-eq r p) (locals bs r)

  locals : List (String × GType) → Role → Maybe (List (String × Local))
  locals [] _ = just []
  locals ((ℓ , g) ∷ bs) r = consL ℓ (local g r) (locals bs r)

------------------------------------------------------------------------
-- The judgment `g ↾ r ≡ L`.
------------------------------------------------------------------------

mutual
  infix 4 _↾_≡_

  data _↾_≡_ : GType → Role → Local → Set where
    jend : ∀ {r} → endG ↾ r ≡ endL

    jsend : ∀ {a b ℓ A g r L} →
      ¬ (a ≡ b) →
      r ≡ a →
      g ↾ r ≡ L →
      comm a b ℓ A g ↾ r ≡ send b ℓ A L

    jrecv : ∀ {a b ℓ A g r L} →
      ¬ (a ≡ b) →
      ¬ (r ≡ a) →
      r ≡ b →
      g ↾ r ≡ L →
      comm a b ℓ A g ↾ r ≡ recv a ℓ A L

    jskip : ∀ {a b ℓ A g r L} →
      ¬ (a ≡ b) →
      ¬ (r ≡ a) →
      ¬ (r ≡ b) →
      g ↾ r ≡ L →
      comm a b ℓ A g ↾ r ≡ L

    jsel : ∀ {p bs r as} →
      r ≡ p →
      AllL bs r as →
      AtLeast2 as →
      choice p bs ↾ r ≡ sel as

    jbra : ∀ {p bs r as} →
      ¬ (r ≡ p) →
      AllL bs r as →
      AtLeast2 as →
      choice p bs ↾ r ≡ bra p as

  data AllL : List (String × GType) → Role → List (String × Local) → Set where
    al[] : ∀ {r} → AllL [] r []
    al∷  : ∀ {ℓ g L bs as r} →
      g ↾ r ≡ L →
      AllL bs r as →
      AllL ((ℓ , g) ∷ bs) r ((ℓ , L) ∷ as)

two-id : ∀ {A : Set} {as : List A} → AtLeast2 as → two as ≡ just as
two-id two+ = refl

two-inv : ∀ {A : Set} {as bs : List A} → two as ≡ just bs → as ≡ bs × AtLeast2 as
two-inv {as = []} ()
two-inv {as = _ ∷ []} ()
two-inv {as = x ∷ y ∷ xs} refl = refl , two+

nothing-just : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
nothing-just ()

just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
just-inj refl = refl

-- Case on the arm list. `two` reduces there, so the equality is `refl`
-- without a `with` on `two`.
choice-sel : ∀ {p bs r} as L →
  r ≡ p →
  mapL sel (two as) ≡ just L →
  AllL bs r as →
  choice p bs ↾ r ≡ L
choice-sel [] _ _ eq _ = ⊥-elim (nothing-just eq)
choice-sel (_ ∷ []) _ _ eq _ = ⊥-elim (nothing-just eq)
choice-sel (x ∷ y ∷ xs) .(sel (x ∷ y ∷ xs)) rp refl al = jsel rp al two+

choice-bra : ∀ {p bs r} as L →
  ¬ (r ≡ p) →
  mapL (bra p) (two as) ≡ just L →
  AllL bs r as →
  choice p bs ↾ r ≡ L
choice-bra [] _ _ eq _ = ⊥-elim (nothing-just eq)
choice-bra (_ ∷ []) _ _ eq _ = ⊥-elim (nothing-just eq)
choice-bra {p} (x ∷ y ∷ xs) .(bra p (x ∷ y ∷ xs)) ¬rp refl al = jbra ¬rp al two+

mutual
  local-sound : ∀ g r L → local g r ≡ just L → g ↾ r ≡ L
  local-sound endG _ .endL refl = jend
  local-sound (comm a b ℓ A g) r L eq with role-eq a b
  local-sound (comm a b ℓ A g) r L eq | yes′ _ = ⊥-elim (nothing-just eq)
  local-sound (comm a b ℓ A g) r L eq | no′ ¬ab with role-eq r a
  local-sound (comm a b ℓ A g) r L eq | no′ ¬ab | yes′ refl =
    send-case (local g r) (local-sound g r) eq
    where
    send-case : ∀ m → (∀ K → m ≡ just K → g ↾ r ≡ K) →
      mapL (send b ℓ A) m ≡ just L → comm a b ℓ A g ↾ r ≡ L
    send-case (just K) rec refl = jsend ¬ab refl (rec K refl)
    send-case nothing _ eq′ = ⊥-elim (nothing-just eq′)
  local-sound (comm a b ℓ A g) r L eq | no′ ¬ab | no′ ¬ra with role-eq r b
  local-sound (comm a b ℓ A g) r L eq | no′ ¬ab | no′ ¬ra | yes′ refl =
    recv-case (local g r) (local-sound g r) eq
    where
    recv-case : ∀ m → (∀ K → m ≡ just K → g ↾ r ≡ K) →
      mapL (recv a ℓ A) m ≡ just L → comm a b ℓ A g ↾ r ≡ L
    recv-case (just K) rec refl = jrecv ¬ab ¬ra refl (rec K refl)
    recv-case nothing _ eq′ = ⊥-elim (nothing-just eq′)
  local-sound (comm a b ℓ A g) r L eq | no′ ¬ab | no′ ¬ra | no′ ¬rb =
    jskip ¬ab ¬ra ¬rb (local-sound g r L eq)
  -- `in lks` keeps `locals bs r ≡ just as`. A `with` alone does not.
  local-sound (choice p bs) r L eq with role-eq r p | locals bs r in lks
  local-sound (choice p bs) r L eq | yes′ refl | nothing = ⊥-elim (nothing-just eq)
  local-sound (choice p bs) r L eq | yes′ refl | just as =
    choice-sel as L refl eq (locals-sound bs r as lks)
  local-sound (choice p bs) r L eq | no′ ¬rp | nothing = ⊥-elim (nothing-just eq)
  local-sound (choice p bs) r L eq | no′ ¬rp | just as =
    choice-bra as L ¬rp eq (locals-sound bs r as lks)

  locals-sound : ∀ bs r as → locals bs r ≡ just as → AllL bs r as
  locals-sound [] _ .[] refl = al[]
  locals-sound ((ℓ , g) ∷ bs) r as eq with local g r in lq | locals bs r in lks
  locals-sound ((ℓ , g) ∷ bs) r as eq | nothing | _ = ⊥-elim (nothing-just eq)
  locals-sound ((ℓ , g) ∷ bs) r as eq | just _ | nothing = ⊥-elim (nothing-just eq)
  locals-sound ((ℓ , g) ∷ bs) r .((ℓ , L) ∷ as′) refl | just L | just as′ =
    al∷ (local-sound g r L lq) (locals-sound bs r as′ lks)

mutual
  local-complete : ∀ {g r L} → g ↾ r ≡ L → local g r ≡ just L
  local-complete jend = refl
  local-complete (jsend {a} {b} {ℓ} {A} {g} {r} ¬ab refl d) with role-eq a b
  ... | yes′ eq = ⊥-elim (¬ab eq)
  ... | no′ _ with role-eq r a
  ... | no′ ¬ra = ⊥-elim (¬ra refl)
  ... | yes′ _ = cong (mapL (send b ℓ A)) (local-complete d)
  local-complete (jrecv {a} {b} {ℓ} {A} {g} {r} ¬ab ¬ra refl d) with role-eq a b
  ... | yes′ eq = ⊥-elim (¬ab eq)
  ... | no′ _ with role-eq r a
  ... | yes′ eq = ⊥-elim (¬ra eq)
  ... | no′ _ with role-eq r b
  ... | no′ ¬rb = ⊥-elim (¬rb refl)
  ... | yes′ _ = cong (mapL (recv a ℓ A)) (local-complete d)
  local-complete (jskip {a} {b} {_} {_} {g} {r} ¬ab ¬ra ¬rb d) with role-eq a b
  ... | yes′ eq = ⊥-elim (¬ab eq)
  ... | no′ _ with role-eq r a
  ... | yes′ eq = ⊥-elim (¬ra eq)
  ... | no′ _ with role-eq r b
  ... | yes′ eq = ⊥-elim (¬rb eq)
  ... | no′ _ = local-complete d
  local-complete (jsel {p} {bs} {r} {as} refl al two) with role-eq r p
  ... | no′ ¬rp = ⊥-elim (¬rp refl)
  ... | yes′ _ = sel-complete (locals-complete al) two
  local-complete (jbra {p} {bs} {r} {as} ¬rp al two) with role-eq r p
  ... | yes′ eq = ⊥-elim (¬rp eq)
  ... | no′ _ = bra-complete (locals-complete al) two

  locals-complete : ∀ {bs r as} → AllL bs r as → locals bs r ≡ just as
  locals-complete al[] = refl
  locals-complete (al∷ {ℓ} d ds) rewrite local-complete d | locals-complete ds = refl

  sel-complete : ∀ {as m} → m ≡ just as → AtLeast2 as →
    bind m (λ bs → mapL sel (two bs)) ≡ just (sel as)
  sel-complete refl two rewrite two-id two = refl

  bra-complete : ∀ {p as m} → m ≡ just as → AtLeast2 as →
    bind m (λ bs → mapL (bra p) (two bs)) ≡ just (bra p as)
  bra-complete refl two rewrite two-id two = refl

------------------------------------------------------------------------
-- Restriction to one peer. Plain merge is the third-party case.
------------------------------------------------------------------------

mutual
  restricts : List (String × Local) → Role → Maybe (List Bin)
  restricts [] _ = just []
  restricts ((_ , L) ∷ as) s = cons-m (restrictL L s) (restricts as s)

  restrictL : Local → Role → Maybe Bin
  restrictL endL _ = just bend
  restrictL (send q _ A k) s with role-eq s q
  ... | yes′ _ = mmap (bsend A) (restrictL k s)
  ... | no′ _ = restrictL k s
  restrictL (recv q _ A k) s with role-eq s q
  ... | yes′ _ = mmap (brecv A) (restrictL k s)
  ... | no′ _ = restrictL k s
  restrictL (sel as) s = project-choice internal (restricts as s)
  restrictL (bra q as) s with role-eq s q
  ... | yes′ _ = project-choice external (restricts as s)
  ... | no′ _ = project-choice merged (restricts as s)

bind-mapL : {A B C : Set} (f : A → B) (h : B → Maybe C) (m : Maybe A) →
  bind (mapL f m) h ≡ bind m (λ x → h (f x))
bind-mapL _ _ nothing = refl
bind-mapL _ _ (just _) = refl

bind-mmap : (f : Bin → Bin) (h : Local → Maybe Bin) (m : Maybe Local) →
  bind m (λ L → mmap f (h L)) ≡ mmap f (bind m h)
bind-mmap _ _ nothing = refl
bind-mmap _ h (just L) with h L
... | just _ = refl
... | nothing = refl

cons-bind : ∀ ℓ (m : Maybe Local) (ms : Maybe (List (String × Local))) {s} →
  bind (consL ℓ m ms) (λ as → restricts as s) ≡
  cons-m (bind m (λ L → restrictL L s)) (bind ms (λ as → restricts as s))
cons-bind _ nothing _ = refl
cons-bind _ (just L) nothing {s} with restrictL L s
... | just _ = refl
... | nothing = refl
cons-bind _ (just _) (just _) = refl

-- Fewer than two arms: `project-choice` refuses, and so does `two`.
short-part : ∀ (k : Part) (as : List (String × Local)) s →
  two as ≡ nothing → project-choice k (restricts as s) ≡ nothing
short-part k [] s refl with k
... | internal = refl
... | external = refl
... | merged = refl
... | sameR = refl
short-part k ((_ , L) ∷ []) s refl with restrictL L s | k
... | just _ | internal = refl
... | just _ | external = refl
... | just _ | merged = refl
... | just _ | sameR = refl
... | nothing | internal = refl
... | nothing | external = refl
... | nothing | merged = refl
... | nothing | sameR = refl
short-part _ (_ ∷ _ ∷ _) _ ()

-- `restrictL (send b ℓ A L) s` when the peer test is already known.
-- The local and the peer are explicit: a λ-bound continuation does not
-- fill an implicit.
send-hit : (b : Role) (ℓ : String) (A : Ty) (L : Local) (s : Role) → s ≡ b →
  restrictL (send b ℓ A L) s ≡ mmap (bsend A) (restrictL L s)
send-hit b ℓ A L s refl with role-eq s b
... | yes′ _ = refl
... | no′ ¬eq = ⊥-elim (¬eq refl)

send-miss : (b : Role) (ℓ : String) (A : Ty) (L : Local) (s : Role) → ¬ (s ≡ b) →
  restrictL (send b ℓ A L) s ≡ restrictL L s
send-miss b ℓ A L s ¬eq with role-eq s b
... | yes′ eq = ⊥-elim (¬eq eq)
... | no′ _ = refl

recv-hit : (a : Role) (ℓ : String) (A : Ty) (L : Local) (s : Role) → s ≡ a →
  restrictL (recv a ℓ A L) s ≡ mmap (brecv A) (restrictL L s)
recv-hit a ℓ A L s refl with role-eq s a
... | yes′ _ = refl
... | no′ ¬eq = ⊥-elim (¬eq refl)

recv-miss : (a : Role) (ℓ : String) (A : Ty) (L : Local) (s : Role) → ¬ (s ≡ a) →
  restrictL (recv a ℓ A L) s ≡ restrictL L s
recv-miss a ℓ A L s ¬eq with role-eq s a
... | yes′ eq = ⊥-elim (¬eq eq)
... | no′ _ = refl

bind-ext : {A B : Set} {f g : A → Maybe B} (m : Maybe A) →
  (∀ x → f x ≡ g x) → bind m f ≡ bind m g
bind-ext nothing _ = refl
bind-ext (just x) e = e x

-- The six comparisons are the ones `local` and `project-comm` branch on.
comm-agrees : ∀ a b ℓ A (m : Maybe Local) (pm : Maybe Bin) {r s} →
  bind m (λ L → restrictL L s) ≡ pm →
  (ab : DecEq (a ≡ b)) (rs : DecEq (r ≡ s))
  (ra : DecEq (r ≡ a)) (sb : DecEq (s ≡ b))
  (rb : DecEq (r ≡ b)) (sa : DecEq (s ≡ a)) →
  ¬ (r ≡ s) →
  bind (local-comm a b ℓ A ab ra rb m) (λ L → restrictL L s) ≡
  project-comm A pm ab rs ra sb rb sa
comm-agrees _ _ _ _ _ _ _ (yes′ _) _ _ _ _ _ _ = refl
comm-agrees _ _ _ _ _ _ _ (no′ _) (yes′ eq) _ _ _ _ ¬rs = ⊥-elim (¬rs eq)
comm-agrees _ _ _ _ _ _ _ (no′ ¬ab) (no′ _) (yes′ ra) _ (yes′ rb) _ _ =
  ⊥-elim (¬ab (trans (sym ra) rb))
comm-agrees _ b ℓ A m _ {s = s} ih (no′ _) (no′ _) (yes′ _) (yes′ sb) (no′ _) _ _ =
  trans (bind-mapL (send b ℓ A) (λ L → restrictL L s) m)
    (trans (bind-ext m (λ L → send-hit b ℓ A L s sb))
      (trans (bind-mmap (bsend A) (λ L → restrictL L s) m)
        (cong (mmap (bsend A)) ih)))
comm-agrees _ b ℓ A m _ {s = s} ih (no′ _) (no′ _) (yes′ _) (no′ ¬sb) (no′ _) _ _ =
  trans (bind-mapL (send b ℓ A) (λ L → restrictL L s) m)
    (trans (bind-ext m (λ L → send-miss b ℓ A L s ¬sb)) ih)
comm-agrees a _ ℓ A m _ {s = s} ih (no′ _) (no′ _) (no′ _) _ (yes′ _) (yes′ sa) _ =
  trans (bind-mapL (recv a ℓ A) (λ L → restrictL L s) m)
    (trans (bind-ext m (λ L → recv-hit a ℓ A L s sa))
      (trans (bind-mmap (brecv A) (λ L → restrictL L s) m)
        (cong (mmap (brecv A)) ih)))
comm-agrees a _ ℓ A m _ {s = s} ih (no′ _) (no′ _) (no′ _) _ (yes′ _) (no′ ¬sa) _ =
  trans (bind-mapL (recv a ℓ A) (λ L → restrictL L s) m)
    (trans (bind-ext m (λ L → recv-miss a ℓ A L s ¬sa)) ih)
comm-agrees _ _ _ _ _ _ ih (no′ _) (no′ _) (no′ _) _ (no′ _) _ _ = ih

-- `s` is the chooser, so the branch restricts by nesting a branch.
bra-hit : ∀ s as →
  restrictL (bra s as) s ≡ project-choice external (restricts as s)
bra-hit s as with role-eq s s
... | yes′ _ = refl
... | no′ ¬eq = ⊥-elim (¬eq refl)

bra-miss : ∀ {q s} → ¬ (s ≡ q) → ∀ as →
  restrictL (bra q as) s ≡ project-choice merged (restricts as s)
bra-miss {q} {s} ¬eq as with role-eq s q
... | yes′ eq = ⊥-elim (¬eq eq)
... | no′ _ = refl

choice-agrees : ∀ p {r s} (m : Maybe (List (String × Local))) → ¬ (r ≡ s) →
  bind (local-choice p (role-eq r p) m) (λ L → restrictL L s) ≡
  project-choice (parts-of (role-eq r s) (role-eq r p) (role-eq s p))
    (bind m (λ as → restricts as s))
choice-agrees p {r} {s} m ¬rs with role-eq r s | role-eq r p | role-eq s p
choice-agrees p m ¬rs | yes′ eq | _ | _ = ⊥-elim (¬rs eq)
choice-agrees p nothing ¬rs | no′ _ | yes′ _ | _ = refl
choice-agrees p {s = s} (just []) ¬rs | no′ _ | yes′ _ | _ = refl
choice-agrees p {s = s} (just as@(_ ∷ [])) ¬rs | no′ _ | yes′ _ | _ =
  sym (short-part internal as s refl)
choice-agrees p {s = s} (just (_ ∷ _ ∷ _)) ¬rs | no′ _ | yes′ _ | _ = refl
choice-agrees p nothing ¬rs | no′ _ | no′ _ | yes′ _ = refl
choice-agrees p {s = s} (just []) ¬rs | no′ _ | no′ _ | yes′ refl = refl
choice-agrees p {s = s} (just as@(_ ∷ [])) ¬rs | no′ _ | no′ _ | yes′ refl =
  sym (short-part external as s refl)
choice-agrees p {s = s} (just as@(_ ∷ _ ∷ _)) ¬rs | no′ _ | no′ _ | yes′ refl =
  bra-hit s as
choice-agrees p nothing ¬rs | no′ _ | no′ _ | no′ _ = refl
choice-agrees p {s = s} (just []) ¬rs | no′ _ | no′ _ | no′ _ = refl
choice-agrees p {s = s} (just as@(_ ∷ [])) ¬rs | no′ _ | no′ _ | no′ _ =
  sym (short-part merged as s refl)
choice-agrees p {s = s} (just as@(_ ∷ _ ∷ _)) ¬rs | no′ _ | no′ _ | no′ ¬sp =
  bra-miss ¬sp as

mutual
  restrict-agrees : ∀ g r s → ¬ (r ≡ s) →
    bind (local g r) (λ L → restrictL L s) ≡ projectBin g r s
  restrict-agrees endG r s ¬rs with role-eq r s
  ... | yes′ eq = ⊥-elim (¬rs eq)
  ... | no′ _ = refl
  restrict-agrees (comm a b ℓ A g) r s ¬rs =
    comm-agrees a b ℓ A (local g r) (projectBin g r s) (restrict-agrees g r s ¬rs)
      (role-eq a b) (role-eq r s) (role-eq r a) (role-eq s b)
      (role-eq r b) (role-eq s a) ¬rs
  restrict-agrees (choice p bs) r s ¬rs =
    trans (choice-agrees p (locals bs r) ¬rs)
      (cong (project-choice (parts-of (role-eq r s) (role-eq r p) (role-eq s p)))
        (restricts-agree bs r s ¬rs))

  restricts-agree : ∀ bs r s → ¬ (r ≡ s) →
    bind (locals bs r) (λ as → restricts as s) ≡ projects bs r s
  restricts-agree [] _ _ _ = refl
  restricts-agree ((ℓ , g) ∷ bs) r s ¬rs =
    trans (cons-bind ℓ (local g r) (locals bs r))
      (cong₂ cons-m (restrict-agrees g r s ¬rs) (restricts-agree bs r s ¬rs))
------------------------------------------------------------------------
-- Well-formedness. The boolean is exactly the structural part of
-- `Muro.Choreo.check/4`: distinct roles, every name declared, no
-- self-message, every choice has two branches and distinct labels,
-- and every ordered pair of distinct roles has a pairwise projection.
-- A payload check, an Elixir-atom clash, and the shared preamble are
-- outside this predicate.
------------------------------------------------------------------------

dec : {A : Set} → Dec A → Bool
dec (yes _) = true
dec (no _) = false

≢-sym : ∀ {A : Set} {x y : A} → ¬ (x ≡ y) → ¬ (y ≡ x)
≢-sym ¬eq eq = ¬eq (sym eq)

∧-proj₁ : ∀ {a b} → a ∧ b ≡ true → a ≡ true
∧-proj₁ eq = proj₁ (∧-split eq)

∧-proj₂ : ∀ {a b} → a ∧ b ≡ true → b ≡ true
∧-proj₂ eq = proj₂ (∧-split eq)

-- The two bools are explicit. Inferring them from `a ∧ b` inverts `_∧_`.
left : (a b : Bool) → a ∧ b ≡ true → a ≡ true
left a b eq = ∧-proj₁ {a} {b} eq

right : (a b : Bool) → a ∧ b ≡ true → b ≡ true
right a b eq = ∧-proj₂ {a} {b} eq

not-true : ∀ b → not b ≡ true → b ≡ false
not-true b eq with b
... | false = refl
... | true = ⊥-elim (true≢false (sym eq))

mem : Role → List Role → Bool
mem _ [] = false
mem r (s ∷ rs) = ok (role-eq r s) ∨ mem r rs

distinct? : List Role → Bool
distinct? [] = true
distinct? (r ∷ rs) = not (mem r rs) ∧ distinct? rs

mutual
  covered? : GType → List Role → Bool
  covered? endG _ = true
  covered? (comm a b _ _ g) rs = mem a rs ∧ (mem b rs ∧ covered? g rs)
  covered? (choice p bs) rs = mem p rs ∧ covered*? bs rs

  covered*? : List (String × GType) → List Role → Bool
  covered*? [] _ = true
  covered*? ((_ , g) ∷ bs) rs = covered? g rs ∧ covered*? bs rs

mutual
  no-self? : GType → Bool
  no-self? endG = true
  no-self? (comm a b _ _ g) = not (ok (role-eq a b)) ∧ no-self? g
  no-self? (choice _ bs) = no-self*? bs

  no-self*? : List (String × GType) → Bool
  no-self*? [] = true
  no-self*? ((_ , g) ∷ bs) = no-self? g ∧ no-self*? bs

long? : {A : Set} → List A → Bool
long? (_ ∷ _ ∷ _) = true
long? _ = false

lab-mem : String → List String → Bool
lab-mem _ [] = false
lab-mem ℓ (k ∷ ks) = dec (ℓ ≟ k) ∨ lab-mem ℓ ks

labsG : List (String × GType) → List String
labsG [] = []
labsG ((ℓ , _) ∷ xs) = ℓ ∷ labsG xs

labs-goG : List String → Bool
labs-goG [] = true
labs-goG (ℓ ∷ ls) = not (lab-mem ℓ ls) ∧ labs-goG ls

labs-distinct : List (String × GType) → Bool
labs-distinct bs = labs-goG (labsG bs)

mutual
  choices? : GType → Bool
  choices? endG = true
  choices? (comm _ _ _ _ g) = choices? g
  choices? (choice _ bs) = long? bs ∧ (labs-distinct bs ∧ choices*? bs)

  choices*? : List (String × GType) → Bool
  choices*? [] = true
  choices*? ((_ , g) ∷ bs) = choices? g ∧ choices*? bs

pair-row : GType → Role → List Role → Bool
pair-row _ _ [] = true
pair-row g r (s ∷ ss) =
  (if ok (role-eq r s) then true else is-just (projectBin g r s)) ∧ pair-row g r ss

all-go : GType → List Role → List Role → Bool
all-go _ [] _ = true
all-go g (r ∷ rs) base = pair-row g r base ∧ all-go g rs base

pairs? : GType → List Role → Bool
pairs? g rs = all-go g rs rs

pair-tail : GType → List Role → Bool
pair-tail g rs = choices? g ∧ pairs? g rs

ns-tail : GType → List Role → Bool
ns-tail g rs = no-self? g ∧ pair-tail g rs

cov-tail : GType → List Role → Bool
cov-tail g rs = covered? g rs ∧ ns-tail g rs

wf-ok : GType → List Role → Bool
wf-ok g rs = distinct? rs ∧ cov-tail g rs

WellFormed : GType → List Role → Set
WellFormed g rs = wf-ok g rs ≡ true

wf? : (g : GType) (rs : List Role) → Dec (WellFormed g rs)
wf? g rs with wf-ok g rs
... | true = yes refl
... | false = no (λ ())

wf-dist : ∀ {g rs} → WellFormed g rs → distinct? rs ≡ true
wf-dist {g} {rs} w = left (distinct? rs) (cov-tail g rs) w

wf-cov : ∀ {g rs} → WellFormed g rs → covered? g rs ≡ true
wf-cov {g} {rs} w =
  left (covered? g rs) (ns-tail g rs) (right (distinct? rs) (cov-tail g rs) w)

wf-ns : ∀ {g rs} → WellFormed g rs → no-self? g ≡ true
wf-ns {g} {rs} w =
  left (no-self? g) (pair-tail g rs)
    (right (covered? g rs) (ns-tail g rs) (right (distinct? rs) (cov-tail g rs) w))

wf-ch : ∀ {g rs} → WellFormed g rs → choices? g ≡ true
wf-ch {g} {rs} w =
  left (choices? g) (pairs? g rs)
    (right (no-self? g) (pair-tail g rs)
      (right (covered? g rs) (ns-tail g rs) (right (distinct? rs) (cov-tail g rs) w)))

wf-pairs : ∀ {g rs} → WellFormed g rs → pairs? g rs ≡ true
wf-pairs {g} {rs} w =
  right (choices? g) (pairs? g rs)
    (right (no-self? g) (pair-tail g rs)
      (right (covered? g rs) (ns-tail g rs) (right (distinct? rs) (cov-tail g rs) w)))

wf-parts : ∀ {g rs} → WellFormed g rs →
  distinct? rs ≡ true × covered? g rs ≡ true × no-self? g ≡ true ×
  choices? g ≡ true × pairs? g rs ≡ true
wf-parts {g} {rs} w =
  wf-dist {g} {rs} w , wf-cov {g} {rs} w , wf-ns {g} {rs} w ,
  wf-ch {g} {rs} w , wf-pairs {g} {rs} w

ch-long : ∀ {p bs} → choices? (choice p bs) ≡ true → long? bs ≡ true
ch-long {bs = bs} eq = left (long? bs) (labs-distinct bs ∧ choices*? bs) eq

ch-star : ∀ {p bs} → choices? (choice p bs) ≡ true → choices*? bs ≡ true
ch-star {bs = bs} eq =
  right (labs-distinct bs) (choices*? bs)
    (right (long? bs) (labs-distinct bs ∧ choices*? bs) eq)

ns-open : ∀ {a b ℓ A g} → no-self? (comm a b ℓ A g) ≡ true →
  ¬ (a ≡ b) × no-self? g ≡ true
ns-open {a} {b} eq with role-eq a b
... | yes′ e = ⊥-elim (true≢false (sym eq))
... | no′ ¬ab = ¬ab , eq

ns-close : ∀ {a b ℓ A g} → ¬ (a ≡ b) → no-self? g ≡ true →
  no-self? (comm a b ℓ A g) ≡ true
ns-close {a} {b} ¬ab ns with role-eq a b
... | yes′ eq = ⊥-elim (¬ab eq)
... | no′ _ = ns

ns-arm : ∀ {ℓ bs g} → Arm ℓ bs g → no-self*? bs ≡ true → no-self? g ≡ true
ns-arm (here {g = g} {bs = bs}) ns = left (no-self? g) (no-self*? bs) ns
ns-arm (there {h = h} {bs = bs} _ arm) ns =
  ns-arm arm (right (no-self? h) (no-self*? bs) ns)

ch-arm : ∀ {ℓ bs g} → Arm ℓ bs g → choices*? bs ≡ true → choices? g ≡ true
ch-arm (here {g = g} {bs = bs}) ch = left (choices? g) (choices*? bs) ch
ch-arm (there {h = h} {bs = bs} _ arm) ch =
  ch-arm arm (right (choices? h) (choices*? bs) ch)

cov-open : ∀ {a b ℓ A g rs} → covered? (comm a b ℓ A g) rs ≡ true →
  mem a rs ≡ true × mem b rs ≡ true × covered? g rs ≡ true
cov-open {a} {b} {g = g} {rs} eq =
  left (mem a rs) (mem b rs ∧ covered? g rs) eq ,
  left (mem b rs) (covered? g rs) (right (mem a rs) (mem b rs ∧ covered? g rs) eq) ,
  right (mem b rs) (covered? g rs) (right (mem a rs) (mem b rs ∧ covered? g rs) eq)

cov-close : ∀ {a b ℓ A g rs} →
  mem a rs ≡ true → mem b rs ≡ true → covered? g rs ≡ true →
  covered? (comm a b ℓ A g) rs ≡ true
cov-close ma mb cg = ∧-intro ma (∧-intro mb cg)

cov-arm : ∀ {ℓ bs g rs} → Arm ℓ bs g → covered*? bs rs ≡ true → covered? g rs ≡ true
cov-arm {_} {_} {_} {rs} (here {g = g} {bs = bs}) cov =
  left (covered? g rs) (covered*? bs rs) cov
cov-arm {_} {_} {_} {rs} (there {h = h} {bs = bs} _ arm) cov =
  cov-arm arm (right (covered? h rs) (covered*? bs rs) cov)

cov-branches : ∀ {p bs rs} → covered? (choice p bs) rs ≡ true → covered*? bs rs ≡ true
cov-branches {p} {bs} {rs} eq = right (mem p rs) (covered*? bs rs) eq

------------------------------------------------------------------------
-- One synchronous step. A message may fire under a prefix message
-- that shares no role with it. A choice fires only at the head.
------------------------------------------------------------------------

infix 3 _─[_]→ᵍ_

data _─[_]→ᵍ_ : GType → Ev → GType → Set where
  g-msg : ∀ {a b ℓ A g} →
    ¬ (a ≡ b) →
    comm a b ℓ A g ─[ msg a b ℓ A ]→ᵍ g
  g-pick : ∀ {p ℓ bs g} →
    Arm ℓ bs g →
    choice p bs ─[ pick p ℓ ]→ᵍ g
  g-under : ∀ {a b ℓ A c d k B g g′} →
    g ─[ msg c d k B ]→ᵍ g′ →
    ¬ (a ≡ b) →
    ¬ (c ≡ a) → ¬ (c ≡ b) → ¬ (d ≡ a) → ¬ (d ≡ b) →
    comm a b ℓ A g ─[ msg c d k B ]→ᵍ comm a b ℓ A g′

apart : ∀ {g g′ c d k B} → g ─[ msg c d k B ]→ᵍ g′ → ¬ (c ≡ d)
apart (g-msg ¬cd) = ¬cd
apart (g-under st _ _ _ _ _) = apart st

ns-step : ∀ {g g′ e} → g ─[ e ]→ᵍ g′ → no-self? g ≡ true → no-self? g′ ≡ true
ns-step (g-msg {a} {b} {ℓ} {A} {g} _) ns =
  proj₂ (ns-open {a} {b} {ℓ} {A} {g} ns)
ns-step (g-pick arm) ns = ns-arm arm ns
ns-step (g-under {a} {b} {ℓ} {A} {g = g} {g′ = g′} st ¬ab _ _ _ _) ns =
  ns-close {a} {b} {ℓ} {A} {g = g′} ¬ab
    (ns-step st (proj₂ (ns-open {a} {b} {ℓ} {A} {g} ns)))

ch-step : ∀ {g g′ e} → g ─[ e ]→ᵍ g′ → choices? g ≡ true → choices? g′ ≡ true
ch-step (g-msg _) ch = ch
ch-step (g-pick {p} {bs = bs} arm) ch = ch-arm arm (ch-star {p} {bs} ch)
ch-step (g-under st _ _ _ _ _) ch = ch-step st ch

cov-step : ∀ {g g′ e rs} → g ─[ e ]→ᵍ g′ → covered? g rs ≡ true → covered? g′ rs ≡ true
cov-step {_} {_} {_} {rs} (g-msg {a} {b} {ℓ} {A} {g} _) cov =
  proj₂ (proj₂ (cov-open {a} {b} {ℓ} {A} {g} {rs} cov))
cov-step {_} {_} {_} {rs} (g-pick {p} {bs = bs} arm) cov =
  cov-arm {rs = rs} arm (cov-branches {p} {bs} {rs} cov)
cov-step {_} {_} {_} {rs}
  (g-under {a} {b} {ℓ} {A} {g = g} {g′ = g′} st _ _ _ _ _) cov =
  let ma , mb , inner = cov-open {a} {b} {ℓ} {A} {g} {rs} cov
  in cov-close {a} {b} {ℓ} {A} {g = g′} {rs} ma mb (cov-step {rs = rs} st inner)

fired-cov : ∀ {g g′ c d k B rs} → g ─[ msg c d k B ]→ᵍ g′ →
  covered? g rs ≡ true → mem c rs ≡ true × mem d rs ≡ true
fired-cov {_} {g′} {_} {_} {_} {_} {rs} (g-msg {a} {b} {ℓ} {A} _) cov =
  let mc , md , _ = cov-open {a} {b} {ℓ} {A} {g = g′} {rs} cov in mc , md
fired-cov {_} {_} {_} {_} {_} {_} {rs} (g-under {a} {b} {ℓ} {A} {g = g} st _ _ _ _ _) cov =
  fired-cov {rs = rs} st (proj₂ (proj₂ (cov-open {a} {b} {ℓ} {A} {g} {rs} cov)))

------------------------------------------------------------------------
-- `local` is total exactly on the global types the checker accepts
-- for shape: no self-message, and every choice has two branches.
------------------------------------------------------------------------

map-just : {A B : Set} (f : A → B) (m : Maybe A) → IsJust m → IsJust (mapL f m)
map-just _ (just _) refl = refl
map-just _ nothing ()

mutual
  local-total : ∀ g r → no-self? g ≡ true → choices? g ≡ true → IsJust (local g r)
  local-total endG _ _ _ = refl
  local-total (comm a b ℓ A g) r ns ch with role-eq a b
  local-total (comm a b ℓ A g) r ns ch | yes′ _ = ⊥-elim (true≢false (sym ns))
  local-total (comm a b ℓ A g) r ns ch | no′ ¬ab with role-eq r a
  local-total (comm a b ℓ A g) r ns ch | no′ ¬ab | yes′ _ =
    map-just (send b ℓ A) (local g r) (local-total g r ns ch)
  local-total (comm a b ℓ A g) r ns ch | no′ ¬ab | no′ _ with role-eq r b
  local-total (comm a b ℓ A g) r ns ch | no′ ¬ab | no′ _ | yes′ _ =
    map-just (recv a ℓ A) (local g r) (local-total g r ns ch)
  local-total (comm a b ℓ A g) r ns ch | no′ ¬ab | no′ _ | no′ _ =
    local-total g r ns ch
  local-total (choice p bs) r ns ch with role-eq r p
    | locals-two bs r ns (ch-star {p} {bs} ch) (ch-long {p} {bs} ch)
  local-total (choice p bs) r ns ch | yes′ _ | as , eql , two
    rewrite eql | two-id two = refl
  local-total (choice p bs) r ns ch | no′ _ | as , eql , two
    rewrite eql | two-id two = refl

  locals-total : ∀ bs r → no-self*? bs ≡ true → choices*? bs ≡ true → IsJust (locals bs r)
  locals-total [] _ _ _ = refl
  locals-total ((ℓ , g) ∷ bs) r ns ch with local g r in lg | locals bs r in lb
  locals-total ((ℓ , g) ∷ bs) r ns ch | nothing | _ =
    ⊥-elim (true≢false (sym (subst (λ m → is-just m ≡ true) lg
      (local-total g r
        (left (no-self? g) (no-self*? bs) ns)
        (left (choices? g) (choices*? bs) ch)))))
  locals-total ((ℓ , g) ∷ bs) r ns ch | just _ | nothing =
    ⊥-elim (true≢false (sym (subst (λ m → is-just m ≡ true) lb
      (locals-total bs r
        (right (no-self? g) (no-self*? bs) ns)
        (right (choices? g) (choices*? bs) ch)))))
  locals-total ((ℓ , g) ∷ bs) r ns ch | just _ | just _ = refl

  locals-two : ∀ bs r → no-self*? bs ≡ true → choices*? bs ≡ true → long? bs ≡ true →
    Σ (List (String × Local)) (λ as → locals bs r ≡ just as × AtLeast2 as)
  locals-two [] _ _ _ ()
  locals-two (_ ∷ []) _ _ _ ()
  locals-two ((ℓ , g) ∷ (k , h) ∷ bs) r ns ch refl
    with local g r in eg | local h r in eh | locals bs r in ebs
  locals-two ((ℓ , g) ∷ (k , h) ∷ bs) r ns ch refl | nothing | _ | _ =
    ⊥-elim (true≢false (sym (subst (λ m → is-just m ≡ true) eg
      (local-total g r
        (left (no-self? g) (no-self*? ((k , h) ∷ bs)) ns)
        (left (choices? g) (choices*? ((k , h) ∷ bs)) ch)))))
  locals-two ((ℓ , g) ∷ (k , h) ∷ bs) r ns ch refl | just _ | nothing | _ =
    ⊥-elim (true≢false (sym (subst (λ m → is-just m ≡ true) eh
      (local-total h r
        (left (no-self? h) (no-self*? bs)
          (right (no-self? g) (no-self*? ((k , h) ∷ bs)) ns))
        (left (choices? h) (choices*? bs)
          (right (choices? g) (choices*? ((k , h) ∷ bs)) ch))))))
  locals-two ((ℓ , g) ∷ (k , h) ∷ bs) r ns ch refl | just _ | just _ | nothing =
    ⊥-elim (true≢false (sym (subst (λ m → is-just m ≡ true) ebs
      (locals-total bs r
        (right (no-self? h) (no-self*? bs)
          (right (no-self? g) (no-self*? ((k , h) ∷ bs)) ns))
        (right (choices? h) (choices*? bs)
          (right (choices? g) (choices*? ((k , h) ∷ bs)) ch))))))
  locals-two ((ℓ , g) ∷ (k , h) ∷ bs) r ns ch refl | just Lg | just Lh | just as =
    ((ℓ , Lg) ∷ (k , Lh) ∷ as) , refl , two+

-- A match, not a `with`: a propositional equality can rewrite it.
place′ : Maybe Local → Local
place′ (just L) = L
place′ nothing = endL

place : GType → Role → Local
place g r = place′ (local g r)

place-of : ∀ {g r L} → local g r ≡ just L → place g r ≡ L
place-of eq rewrite eq = refl

local-of-place : ∀ g r → no-self? g ≡ true → choices? g ≡ true →
  local g r ≡ just (place g r)
local-of-place g r ns ch = go (local g r) refl
  where
  go : (m : Maybe Local) → local g r ≡ m → local g r ≡ just (place g r)
  go (just L) eq = trans eq (cong just (sym (place-of {g} {r} {L} eq)))
  go nothing eq =
    ⊥-elim (true≢false (sym (subst (λ m → is-just m ≡ true) eq
      (local-total g r ns ch))))

-- `m` is the argument, so the split does not unify a stuck `local`.
send-place : (b : Role) (ℓ : String) (A : Ty) (m : Maybe Local) → IsJust m →
  place′ (mapL (send b ℓ A) m) ≡ send b ℓ A (place′ m)
send-place _ _ _ (just _) refl = refl
send-place _ _ _ nothing ()

recv-place : (a : Role) (ℓ : String) (A : Ty) (m : Maybe Local) → IsJust m →
  place′ (mapL (recv a ℓ A) m) ≡ recv a ℓ A (place′ m)
recv-place _ _ _ (just _) refl = refl
recv-place _ _ _ nothing ()

place-send : ∀ {a b ℓ A g} → ¬ (a ≡ b) → no-self? g ≡ true → choices? g ≡ true →
  place (comm a b ℓ A g) a ≡ send b ℓ A (place g a)
place-send {a} {b} {ℓ} {A} {g} ¬ab ns ch with role-eq a b
... | yes′ eq = ⊥-elim (¬ab eq)
... | no′ _ with role-eq a a
... | no′ ¬aa = ⊥-elim (¬aa refl)
... | yes′ _ = send-place b ℓ A (local g a) (local-total g a ns ch)

place-recv : ∀ {a b ℓ A g} → ¬ (a ≡ b) → no-self? g ≡ true → choices? g ≡ true →
  place (comm a b ℓ A g) b ≡ recv a ℓ A (place g b)
place-recv {a} {b} {ℓ} {A} {g} ¬ab ns ch with role-eq a b
... | yes′ eq = ⊥-elim (¬ab eq)
... | no′ _ with role-eq b a
... | yes′ eq = ⊥-elim (¬ab (sym eq))
... | no′ _ with role-eq b b
... | no′ ¬bb = ⊥-elim (¬bb refl)
... | yes′ _ = recv-place a ℓ A (local g b) (local-total g b ns ch)

place-skip : ∀ {a b ℓ A g r} → ¬ (a ≡ b) → ¬ (r ≡ a) → ¬ (r ≡ b) →
  no-self? g ≡ true → choices? g ≡ true →
  place (comm a b ℓ A g) r ≡ place g r
place-skip {a} {b} {r = r} ¬ab ¬ra ¬rb _ _ with role-eq a b | role-eq r a | role-eq r b
... | yes′ eq | _ | _ = ⊥-elim (¬ab eq)
... | no′ _ | yes′ eq | _ = ⊥-elim (¬ra eq)
... | no′ _ | no′ _ | yes′ eq = ⊥-elim (¬rb eq)
... | no′ _ | no′ _ | no′ _ = refl

------------------------------------------------------------------------
-- Pairwise projection survives a step, and a step does not drop a
-- pair that already projected.
------------------------------------------------------------------------

mmap-back : ∀ (f : Bin → Bin) m → is-just (mmap f m) ≡ true → is-just m ≡ true
mmap-back _ (just _) refl = refl
mmap-back _ nothing ()

mmap-fwd : ∀ (f : Bin → Bin) m → is-just m ≡ true → is-just (mmap f m) ≡ true
mmap-fwd _ (just _) refl = refl
mmap-fwd _ nothing ()

keeps : ∀ {a b r s} (A : Ty) (m : Maybe Bin)
  (ab : DecEq (a ≡ b)) (rsd : DecEq (r ≡ s))
  (ra : DecEq (r ≡ a)) (sb : DecEq (s ≡ b))
  (rb : DecEq (r ≡ b)) (sa : DecEq (s ≡ a)) →
  is-just (project-comm A m ab rsd ra sb rb sa) ≡ true → is-just m ≡ true
keeps _ _ (yes′ _) _ _ _ _ _ ()
keeps _ _ (no′ _) (yes′ _) _ _ _ _ ()
keeps A m (no′ _) (no′ _) (yes′ _) (yes′ _) _ _ eq = mmap-back (bsend A) m eq
keeps A m (no′ _) (no′ _) (yes′ _) (no′ _) (yes′ _) (yes′ _) eq = mmap-back (brecv A) m eq
keeps _ m (no′ _) (no′ _) (yes′ _) (no′ _) (yes′ _) (no′ _) eq = eq
keeps _ m (no′ _) (no′ _) (yes′ _) (no′ _) (no′ _) _ eq = eq
keeps A m (no′ _) (no′ _) (no′ _) _ (yes′ _) (yes′ _) eq = mmap-back (brecv A) m eq
keeps _ m (no′ _) (no′ _) (no′ _) _ (yes′ _) (no′ _) eq = eq
keeps _ m (no′ _) (no′ _) (no′ _) _ (no′ _) _ eq = eq

lifts : ∀ {a b r s} A (m : Maybe Bin)
  (ab : DecEq (a ≡ b)) (rsd : DecEq (r ≡ s))
  (ra : DecEq (r ≡ a)) (sb : DecEq (s ≡ b))
  (rb : DecEq (r ≡ b)) (sa : DecEq (s ≡ a)) →
  ¬ (a ≡ b) → ¬ (r ≡ s) →
  is-just m ≡ true →
  is-just (project-comm A m ab rsd ra sb rb sa) ≡ true
lifts _ m (yes′ eq) _ _ _ _ _ ¬ab _ _ = ⊥-elim (¬ab eq)
lifts _ m (no′ _) (yes′ eq) _ _ _ _ _ ¬rs _ = ⊥-elim (¬rs eq)
lifts A m (no′ _) (no′ _) (yes′ _) (yes′ _) _ _ _ _ mj = mmap-fwd (bsend A) m mj
lifts A m (no′ _) (no′ _) (yes′ _) (no′ _) (yes′ _) (yes′ _) _ _ mj = mmap-fwd (brecv A) m mj
lifts _ m (no′ _) (no′ _) (yes′ _) (no′ _) (yes′ _) (no′ _) _ _ mj = mj
lifts _ m (no′ _) (no′ _) (yes′ _) (no′ _) (no′ _) _ _ _ mj = mj
lifts A m (no′ _) (no′ _) (no′ _) _ (yes′ _) (yes′ _) _ _ mj = mmap-fwd (brecv A) m mj
lifts _ m (no′ _) (no′ _) (no′ _) _ (yes′ _) (no′ _) _ _ mj = mj
lifts _ m (no′ _) (no′ _) (no′ _) _ (no′ _) _ _ _ mj = mj


------------------------------------------------------------------------
-- A step keeps every pairwise projection. `keeps` drops an outer
-- message. `lifts` puts one back. A choice keeps the chosen arm.
------------------------------------------------------------------------

row-mono : ∀ g h r ss →
  (∀ s → ¬ (r ≡ s) → is-just (projectBin g r s) ≡ true → is-just (projectBin h r s) ≡ true) →
  pair-row g r ss ≡ true → pair-row h r ss ≡ true
row-mono _ _ _ [] _ _ = refl
row-mono g h r (s ∷ ss) hyp eq with role-eq r s
... | yes′ _ = row-mono g h r ss hyp eq
... | no′ ¬rs =
  let pj = left (is-just (projectBin g r s)) (pair-row g r ss) eq
      rest = right (is-just (projectBin g r s)) (pair-row g r ss) eq
  in ∧-intro (hyp s ¬rs pj) (row-mono g h r ss hyp rest)

all-mono : ∀ g h rs base →
  (∀ r s → ¬ (r ≡ s) → is-just (projectBin g r s) ≡ true → is-just (projectBin h r s) ≡ true) →
  all-go g rs base ≡ true → all-go h rs base ≡ true
all-mono _ _ [] _ _ _ = refl
all-mono g h (r ∷ rs) base hyp eq =
  let row = left (pair-row g r base) (all-go g rs base) eq
      rest = right (pair-row g r base) (all-go g rs base) eq
  in ∧-intro (row-mono g h r base (hyp r) row) (all-mono g h rs base hyp rest)

pairs-mono : ∀ g h rs →
  (∀ r s → ¬ (r ≡ s) → is-just (projectBin g r s) ≡ true → is-just (projectBin h r s) ≡ true) →
  pairs? g rs ≡ true → pairs? h rs ≡ true
pairs-mono g h rs hyp = all-mono g h rs rs hyp

comm-keeps-bin : ∀ {a b ℓ A g r s} →
  is-just (projectBin (comm a b ℓ A g) r s) ≡ true →
  is-just (projectBin g r s) ≡ true
comm-keeps-bin {a} {b} {A = A} {g} {r} {s} eq =
  keeps A (projectBin g r s)
    (role-eq a b) (role-eq r s) (role-eq r a) (role-eq s b)
    (role-eq r b) (role-eq s a) eq

comm-lifts-bin : ∀ {a b ℓ A g r s} → ¬ (a ≡ b) → ¬ (r ≡ s) →
  is-just (projectBin g r s) ≡ true →
  is-just (projectBin (comm a b ℓ A g) r s) ≡ true
comm-lifts-bin {a} {b} {A = A} {g} {r} {s} ¬ab ¬rs eq =
  lifts {a} {b} {r} {s} A (projectBin g r s)
    (role-eq a b) (role-eq r s) (role-eq r a) (role-eq s b)
    (role-eq r b) (role-eq s a) ¬ab ¬rs eq

cons-head : ∀ m ms → is-just (cons-m m ms) ≡ true → is-just m ≡ true
cons-head nothing _ ()
cons-head (just _) nothing ()
cons-head (just _) (just _) refl = refl

cons-tail : ∀ m ms → is-just (cons-m m ms) ≡ true → is-just ms ≡ true
cons-tail nothing _ ()
cons-tail (just _) nothing ()
cons-tail (just _) (just _) refl = refl

choice-back : ∀ k m → is-just (project-choice k m) ≡ true → IsJust m
choice-back sameR _ ()
choice-back internal nothing ()
choice-back internal (just _) _ = refl
choice-back external nothing ()
choice-back external (just _) _ = refl
choice-back merged nothing ()
choice-back merged (just _) _ = refl

projects-arm : ∀ {ℓ bs g r s} → Arm ℓ bs g →
  is-just (projects bs r s) ≡ true → is-just (projectBin g r s) ≡ true
projects-arm {r = r} {s = s} (here {g = g} {bs = bs}) eq =
  cons-head (projectBin g r s) (projects bs r s) eq
projects-arm {r = r} {s = s} (there {h = h} {bs = bs} _ arm) eq =
  projects-arm arm (cons-tail (projectBin h r s) (projects bs r s) eq)

choice-keeps : ∀ {p ℓ bs g r s} → Arm ℓ bs g →
  is-just (projectBin (choice p bs) r s) ≡ true →
  is-just (projectBin g r s) ≡ true
choice-keeps {p} {bs = bs} {r = r} {s = s} arm eq =
  projects-arm arm
    (choice-back (parts-of (role-eq r s) (role-eq r p) (role-eq s p))
      (projects bs r s) eq)

pair-step : ∀ {g g′ e} → g ─[ e ]→ᵍ g′ → ∀ {r s} → ¬ (r ≡ s) →
  is-just (projectBin g r s) ≡ true → is-just (projectBin g′ r s) ≡ true
pair-step (g-msg {a} {b} {ℓ} {A} {g} _) {r} {s} _ pj =
  comm-keeps-bin {a} {b} {ℓ} {A} {g} {r} {s} pj
pair-step (g-pick {p} {ℓ} {bs} {g} arm) {r} {s} _ pj =
  choice-keeps {p} {ℓ} {bs} {g} {r} {s} arm pj
pair-step (g-under {a} {b} {ℓ} {A} {g = g} {g′ = g′} st ¬ab _ _ _ _) {r} {s} ¬rs pj =
  comm-lifts-bin {a} {b} {ℓ} {A} {g = g′} {r} {s} ¬ab ¬rs
    (pair-step st {r} {s} ¬rs (comm-keeps-bin {a} {b} {ℓ} {A} {g} {r} {s} pj))

pairs-step : ∀ {g g′ e rs} → g ─[ e ]→ᵍ g′ → pairs? g rs ≡ true → pairs? g′ rs ≡ true
pairs-step {g} {g′} {_} {rs} st eq =
  pairs-mono g g′ rs (λ r s ¬rs → pair-step st {r} {s} ¬rs) eq

wf-step : ∀ {g g′ e rs} → WellFormed g rs → g ─[ e ]→ᵍ g′ → WellFormed g′ rs
wf-step {g} {g′} {rs = rs} w st =
  ∧-intro (wf-dist {g} {rs} w)
    (∧-intro (cov-step {g} {g′} {rs = rs} st (wf-cov {g} {rs} w))
      (∧-intro (ns-step {g} {g′} st (wf-ns {g} {rs} w))
        (∧-intro (ch-step {g} {g′} st (wf-ch {g} {rs} w))
          (pairs-step {g} {g′} {rs = rs} st (wf-pairs {g} {rs} w)))))

------------------------------------------------------------------------
-- Which arm a label picks. `armL` is the function. `ArmL` is the proof
-- that the label occurs, so a missing label is not a step.
------------------------------------------------------------------------

data ArmL (ℓ : String) : List (String × Local) → Local → Set where
  at : ∀ {L as} → ArmL ℓ ((ℓ , L) ∷ as) L
  skip : ∀ {k L as M} → ¬ (k ≡ ℓ) → ArmL ℓ as M → ArmL ℓ ((k , L) ∷ as) M

armL : String → List (String × Local) → Local
armL _ [] = endL
armL ℓ ((k , L) ∷ as) with ℓ ≟ k
... | yes _ = L
... | no _ = armL ℓ as

armL-here : ∀ ℓ L as → armL ℓ ((ℓ , L) ∷ as) ≡ L
armL-here ℓ L as with ℓ ≟ ℓ
... | yes _ = refl
... | no ¬e = ⊥-elim (¬e refl)

armL-there : ∀ {ℓ k L as M} → ¬ (k ≡ ℓ) → armL ℓ as ≡ M →
  armL ℓ ((k , L) ∷ as) ≡ M
armL-there {ℓ} {k} ¬k eq with ℓ ≟ k
... | yes e = ⊥-elim (¬k (sym e))
... | no _ = eq

armL-agrees : ∀ {ℓ as M} → ArmL ℓ as M → armL ℓ as ≡ M
armL-agrees {ℓ} (at {L} {as}) = armL-here ℓ L as
armL-agrees {ℓ} (skip {k} {L} {as} {M} ¬k aw) =
  armL-there {ℓ} {k} {L} {as} {M} ¬k (armL-agrees aw)

-- `L` is a variable, so the judgment splits. `place` does not.
view-choice : ∀ {q bs r L} → choice q bs ↾ r ≡ L →
  (Σ (List (String × Local)) (λ as → r ≡ q × L ≡ sel as × AllL bs r as)) ⊎
  (Σ (List (String × Local)) (λ as → ¬ (r ≡ q) × L ≡ bra q as × AllL bs r as))
view-choice (jsel eq al _) = inj₁ (_ , eq , refl , al)
view-choice (jbra ¬eq al _) = inj₂ (_ , ¬eq , refl , al)

role-j : ∀ g r → no-self? g ≡ true → choices? g ≡ true → g ↾ r ≡ place g r
role-j g r ns ch = local-sound g r (place g r) (local-of-place g r ns ch)

choice-pack : ∀ {q bs r} → no-self? (choice q bs) ≡ true → choices? (choice q bs) ≡ true →
  Σ (List (String × Local)) (λ as → AllL bs r as ×
    ((r ≡ q × place (choice q bs) r ≡ sel as) ⊎
     (¬ (r ≡ q) × place (choice q bs) r ≡ bra q as)))
choice-pack {q} {bs} {r} ns ch with view-choice (role-j (choice q bs) r ns ch)
... | inj₁ (as , eqr , eqL , al) = as , al , inj₁ (eqr , eqL)
... | inj₂ (as , ¬eq , eqL , al) = as , al , inj₂ (¬eq , eqL)

arm-witness : ∀ {ℓ bs g r as} → Arm ℓ bs g → AllL bs r as → ArmL ℓ as (place g r)
arm-witness (here {ℓ = ℓ}) (al∷ {ℓ = k} {g = g} {L = L} {as = as} {r = r} d _) =
  subst (λ M → ArmL ℓ ((k , L) ∷ as) M)
    (sym (place-of {g} {r} {L} (local-complete {g} {r} {L} d))) at
arm-witness (there ¬k arm) (al∷ _ rest) = skip ¬k (arm-witness arm rest)

-- `cut` ignores its role on `sel` and would cut any `sel`. `Ready p ℓ`
-- puts only the chooser at `sel` and every other role at `bra p`, so a
-- pick cuts only the chooser's `sel`. `cut-place` applies `cut q` to
-- `place (choice q bs)`, and `choice-pack` says that place is `sel`
-- only for the chooser `q`.
cut : Role → String → Local → Local
cut _ ℓ (sel as) = armL ℓ as
cut p ℓ (bra q as) with role-eq p q
... | yes′ _ = armL ℓ as
... | no′ _ = bra q as
cut _ _ L = L

cut-bra : ∀ q ℓ as → cut q ℓ (bra q as) ≡ armL ℓ as
cut-bra q ℓ as with role-eq q q
... | yes′ _ = refl
... | no′ ¬q = ⊥-elim (¬q refl)

cut-place : ∀ {q ℓ bs g r} → Arm ℓ bs g →
  no-self? (choice q bs) ≡ true → choices? (choice q bs) ≡ true →
  cut q ℓ (place (choice q bs) r) ≡ place g r
cut-place {q} {ℓ} {bs} {_} {r} arm ns ch with choice-pack {q} {bs} {r} ns ch
... | as , al , inj₁ (_ , peq) =
  trans (cong (cut q ℓ) peq) (trans refl (armL-agrees (arm-witness arm al)))
... | as , al , inj₂ (_ , peq) =
  trans (cong (cut q ℓ) peq)
    (trans (cut-bra q ℓ as) (armL-agrees (arm-witness arm al)))

------------------------------------------------------------------------
-- A system is one local type per declared role, in that order.
------------------------------------------------------------------------

System : Set
System = List (Role × Local)

buildP : (Role → Local) → List Role → System
buildP _ [] = []
buildP f (r ∷ rs) = (r , f r) ∷ buildP f rs

build : GType → List Role → System
build g rs = buildP (place g) rs

sys-of : (g : GType) (rs : List Role) → WellFormed g rs → System
sys-of g rs _ = build g rs

data Lookup (r : Role) (L : Local) : System → Set where
  here  : ∀ {S} → Lookup r L ((r , L) ∷ S)
  later : ∀ {q M S} → ¬ (r ≡ q) → Lookup r L S → Lookup r L ((q , M) ∷ S)

-- `upd` and `set` case on an explicit `DecEq`, so a caller that
-- abstracts `role-eq` still reduces them.
upd-on : {r q : Role} → DecEq (r ≡ q) → (Role → Local) → Local → Local
upd-on (yes′ _) _ L = L
upd-on {q = q} (no′ _) f _ = f q

upd : (Role → Local) → Role → Local → Role → Local
upd f r L q = upd-on {r} {q} (role-eq r q) f L

mutual
  set-on : {r q : Role} → DecEq (r ≡ q) → Local → Local → System → System
  set-on {q = q} (yes′ _) L _ S = (q , L) ∷ S
  set-on {r = r} {q = q} (no′ _) L M S = (q , M) ∷ set r L S

  set : Role → Local → System → System
  set _ _ [] = []
  set r L ((q , M) ∷ S) = set-on {r} {q} (role-eq r q) L M S

data Has (r : Role) : List Role → Set where
  hhere  : ∀ {rs} → Has r (r ∷ rs)
  hlater : ∀ {q rs} → ¬ (r ≡ q) → Has r rs → Has r (q ∷ rs)

mem-here : ∀ r rs → mem r (r ∷ rs) ≡ true
mem-here r rs with role-eq r r
... | yes′ _ = refl
... | no′ ¬r = ⊥-elim (¬r refl)

mem-has : ∀ r rs → mem r rs ≡ true → Has r rs
mem-has _ [] ()
mem-has r (s ∷ rs) eq with role-eq r s
... | yes′ refl = hhere
... | no′ ¬eq = hlater ¬eq (mem-has r rs eq)

or-intro : ∀ a {b} → b ≡ true → a ∨ b ≡ true
or-intro a eq with a
... | false = eq
... | true = refl

mem-tail : ∀ r q rs → mem q rs ≡ true → mem q (r ∷ rs) ≡ true
mem-tail r q rs eq = or-intro (ok (role-eq q r)) eq

upd-hit : ∀ f r L → upd f r L r ≡ L
upd-hit f r L with role-eq r r
... | yes′ _ = refl
... | no′ ¬r = ⊥-elim (¬r refl)

upd-miss : ∀ f r L q → ¬ (r ≡ q) → upd f r L q ≡ f q
upd-miss f r L q ¬eq with role-eq r q
... | yes′ eq = ⊥-elim (¬eq eq)
... | no′ _ = refl

-- The `with` stays inside these two helpers. A `with` on `role-eq` at the
-- call of `upd-miss` abstracts `upd`, and the equality no longer matches.
mem-head-apart : ∀ r q rs → mem r (q ∷ rs) ≡ false → ¬ (r ≡ q)
mem-head-apart r q rs eq with role-eq r q
... | yes′ _ = ⊥-elim (true≢false eq)
... | no′ ¬rq = ¬rq

mem-tail-false : ∀ r q rs → mem r (q ∷ rs) ≡ false → mem r rs ≡ false
mem-tail-false r q rs eq with role-eq r q
... | yes′ _ = ⊥-elim (true≢false eq)
... | no′ _ = eq

build-upd-miss : ∀ f r L rs → mem r rs ≡ false → buildP (upd f r L) rs ≡ buildP f rs
build-upd-miss _ _ _ [] _ = refl
build-upd-miss f r L (q ∷ rs) memf =
  trans (cong (λ L′ → (q , L′) ∷ buildP (upd f r L) rs)
      (upd-miss f r L q (mem-head-apart r q rs memf)))
    (cong (λ S → (q , f q) ∷ S)
      (build-upd-miss f r L rs (mem-tail-false r q rs memf)))

set-hit : ∀ f r L rs → distinct? rs ≡ true → Has r rs →
  set r L (buildP f rs) ≡ buildP (upd f r L) rs
set-hit _ _ _ [] _ ()
set-hit f r L (s ∷ rs) dst h with role-eq r s
set-hit f r L (s ∷ rs) dst hhere | yes′ _ =
  cong (λ S → (s , L) ∷ S)
    (sym (build-upd-miss f r L rs
      (not-true (mem s rs) (left (not (mem s rs)) (distinct? rs) dst))))
set-hit _ _ _ (_ ∷ _) _ (hlater ¬rs _) | yes′ eq = ⊥-elim (¬rs eq)
set-hit _ _ _ (_ ∷ _) _ hhere | no′ ¬rs = ⊥-elim (¬rs refl)
set-hit f r L (s ∷ rs) dst (hlater _ h) | no′ ¬rs =
  cong (λ S → (s , f s) ∷ S)
    (set-hit f r L rs (right (not (mem s rs)) (distinct? rs) dst) h)

set-two : ∀ f a b La Lb rs → distinct? rs ≡ true → Has a rs → Has b rs →
  set a La (set b Lb (buildP f rs)) ≡ buildP (upd (upd f b Lb) a La) rs
set-two f a b La Lb rs dst ha hb =
  trans (cong (set a La) (set-hit f b Lb rs dst hb))
    (set-hit (upd f b Lb) a La rs dst ha)

build-cong : ∀ f h rs → (∀ r → mem r rs ≡ true → f r ≡ h r) → buildP f rs ≡ buildP h rs
build-cong _ _ [] _ = refl
build-cong f h (r ∷ rs) hyp =
  cong₂ (λ L S → (r , L) ∷ S) (hyp r (mem-here r rs))
    (build-cong f h rs (λ q mq → hyp q (mem-tail r q rs mq)))

mem-lookup : ∀ f r rs → mem r rs ≡ true → Lookup r (f r) (buildP f rs)
mem-lookup _ _ [] ()
mem-lookup f r (s ∷ rs) eq with role-eq r s
... | yes′ refl = here
... | no′ ¬eq = later ¬eq (mem-lookup f r rs eq)

cons-inj : ∀ {r s : Role} {L M : Local} {S T : System} →
  (r , L) ∷ S ≡ (s , M) ∷ T → r ≡ s × L ≡ M × S ≡ T
cons-inj refl = refl , refl , refl

nil-cons : ∀ {x : Role × Local} {xs} → x ∷ xs ≡ [] → ⊥
nil-cons ()

-- `buildP` does not reduce under a stuck list, so the lookup is matched
-- with the system as a variable and the `buildP` equation beside it.
lookup-place : ∀ {f r L rs} → Lookup r L (buildP f rs) → f r ≡ L
lookup-place {f} {rs = rs} lk = lp lk f rs refl
  where
  lp : ∀ {r L S} → Lookup r L S → (f : Role → Local) → (rs : List Role) →
    S ≡ buildP f rs → f r ≡ L
  lp here _ [] eq = ⊥-elim (nil-cons eq)
  lp (later _ _) _ [] eq = ⊥-elim (nil-cons eq)
  lp {r} here f (s ∷ rs) eq =
    let rq , LM , _ = cons-inj eq
    in trans (cong f rq) (sym LM)
  lp (later _ lk) f (_ ∷ rs) eq =
    let _ , _ , tail = cons-inj eq
    in lp lk f rs tail

lookup-has : ∀ {f r L rs} → Lookup r L (buildP f rs) → Has r rs
lookup-has {f} {rs = rs} lk = lh f lk rs refl
  where
  lh : (f : Role → Local) → ∀ {r L S} → Lookup r L S → (rs : List Role) →
    S ≡ buildP f rs → Has r rs
  lh _ here [] eq = ⊥-elim (nil-cons eq)
  lh _ (later _ _) [] eq = ⊥-elim (nil-cons eq)
  lh _ {r} here (s ∷ _) eq =
    let rq , _ , _ = cons-inj eq
    in subst (λ z → Has z (s ∷ _)) (sym rq) hhere
  lh f (later {q = q} ¬eq lk) (s ∷ rs) eq =
    let qs , _ , tail = cons-inj eq
    in hlater (λ e → ¬eq (trans e (sym qs))) (lh f lk rs tail)

------------------------------------------------------------------------
-- A message step, read off the local judgments.
------------------------------------------------------------------------

to-j : ∀ {g r L} → no-self? g ≡ true → choices? g ≡ true → place g r ≡ L → g ↾ r ≡ L
to-j {g} {r} ns ch eq = subst (λ L → g ↾ r ≡ L) eq (role-j g r ns ch)

stable-j : ∀ {g g′ c d k B r L} →
  g ─[ msg c d k B ]→ᵍ g′ → ¬ (r ≡ c) → ¬ (r ≡ d) →
  g ↾ r ≡ L → g′ ↾ r ≡ L
stable-j (g-msg _) ¬rc _ (jsend _ refl _) = ⊥-elim (¬rc refl)
stable-j (g-msg _) _ ¬rd (jrecv _ _ refl _) = ⊥-elim (¬rd refl)
stable-j (g-msg _) _ _ (jskip _ _ _ d) = d
stable-j (g-under st _ _ _ _ _) ¬rc ¬rd (jsend ¬ab refl d) =
  jsend ¬ab refl (stable-j st ¬rc ¬rd d)
stable-j (g-under st _ _ _ _ _) ¬rc ¬rd (jrecv ¬ab ¬ra refl d) =
  jrecv ¬ab ¬ra refl (stable-j st ¬rc ¬rd d)
stable-j (g-under st _ _ _ _ _) ¬rc ¬rd (jskip ¬ab ¬ra ¬rb d) =
  jskip ¬ab ¬ra ¬rb (stable-j st ¬rc ¬rd d)

place-stable : ∀ {g g′ c d k B r} →
  g ─[ msg c d k B ]→ᵍ g′ →
  no-self? g ≡ true → choices? g ≡ true →
  ¬ (r ≡ c) → ¬ (r ≡ d) →
  place g′ r ≡ place g r
place-stable {g} {g′} {r = r} st ns ch ¬rc ¬rd =
  place-of {g = g′} {r} (local-complete {g = g′} {r}
    (stable-j st ¬rc ¬rd (role-j g r ns ch)))

fired : ∀ {g g′ c d k B} →
  g ─[ msg c d k B ]→ᵍ g′ →
  no-self? g ≡ true → choices? g ≡ true →
  place g c ≡ send d k B (place g′ c) × place g d ≡ recv c k B (place g′ d)
fired (g-msg {a} {b} {ℓ} {A} {g} ¬ab) ns ch =
  let nsg = proj₂ (ns-open {a} {b} {ℓ} {A} {g} ns)
  in place-send {a} {b} {ℓ} {A} {g} ¬ab nsg ch , place-recv {a} {b} {ℓ} {A} {g} ¬ab nsg ch
fired (g-under {a} {b} {ℓ} {A} {c = c} {d = d} {k = k} {B = B} {g = g} {g′ = g′} st ¬ab ¬ca ¬cb ¬da ¬db) ns ch =
  let nsg = proj₂ (ns-open {a} {b} {ℓ} {A} {g} ns)
      send-i , recv-i = fired st nsg ch
      nsg′ = ns-step st nsg
      ch′ = ch-step st ch
      skip-c = place-skip {a} {b} {ℓ} {A} {g} {r = c} ¬ab ¬ca ¬cb nsg ch
      skip-c′ = place-skip {a} {b} {ℓ} {A} {g = g′} {r = c} ¬ab ¬ca ¬cb nsg′ ch′
      skip-d = place-skip {a} {b} {ℓ} {A} {g} {r = d} ¬ab ¬da ¬db nsg ch
      skip-d′ = place-skip {a} {b} {ℓ} {A} {g = g′} {r = d} ¬ab ¬da ¬db nsg′ ch′
  in trans skip-c (trans send-i (cong (send d k B) (sym skip-c′)))
   , trans skip-d (trans recv-i (cong (recv c k B) (sym skip-d′)))

-- Match `jrecv` while the receiver and the receive fields are still
-- variables. The caller instantiates them with `refl`.
fire-send-go : ∀ {a b ℓ A g r a′ ℓ′ A′ La Lb} →
  r ≡ b →
  a ≡ a′ →
  ℓ ≡ ℓ′ →
  A ≡ A′ →
  ¬ (a ≡ b) →
  g ↾ a ≡ La →
  comm a b ℓ A g ↾ r ≡ recv a′ ℓ′ A′ Lb →
  Σ GType (λ g′ → comm a b ℓ A g ─[ msg a b ℓ A ]→ᵍ g′ × g′ ↾ a ≡ La × g′ ↾ b ≡ Lb)
fire-send-go {g = g} {Lb = Lb} eqr _ _ _ ¬ab da (jrecv _ _ rb db) =
  g , g-msg ¬ab , da , subst (λ z → g ↾ z ≡ Lb) rb db
fire-send-go eqr _ _ _ _ _ (jskip _ _ ¬rb _) = ⊥-elim (¬rb eqr)

mutual
  fire-send : ∀ {a b ℓ A g La Lb} → ¬ (a ≡ b) →
    g ↾ a ≡ La →
    comm a b ℓ A g ↾ b ≡ recv a ℓ A Lb →
    Σ GType (λ g′ → comm a b ℓ A g ─[ msg a b ℓ A ]→ᵍ g′ × g′ ↾ a ≡ La × g′ ↾ b ≡ Lb)
  fire-send ¬ab da pr = fire-send-go refl refl refl refl ¬ab da pr

  fire-under : ∀ {p q m B g0 a b ℓ A La Lb} →
    ¬ (a ≡ b) → ¬ (p ≡ q) → ¬ (a ≡ p) → ¬ (a ≡ q) →
    g0 ↾ a ≡ send b ℓ A La →
    comm p q m B g0 ↾ b ≡ recv a ℓ A Lb →
    Σ GType (λ g′ → comm p q m B g0 ─[ msg a b ℓ A ]→ᵍ g′ × g′ ↾ a ≡ La × g′ ↾ b ≡ Lb)
  fire-under {p} {q} {m} {B} ¬ab ¬pq ¬ap ¬aq da (jskip _ ¬bp ¬bq db) =
    let g′ , st , ea , eb = fire-j ¬ab da db
    in comm p q m B g′ , g-under st ¬pq ¬ap ¬aq ¬bp ¬bq ,
       jskip ¬pq ¬ap ¬aq ea , jskip ¬pq ¬bp ¬bq eb
  fire-under _ _ ¬ap _ _ (jrecv _ _ refl _) = ⊥-elim (¬ap refl)

  fire-j : ∀ {g a b ℓ A La Lb} → ¬ (a ≡ b) →
    g ↾ a ≡ send b ℓ A La →
    g ↾ b ≡ recv a ℓ A Lb →
    Σ GType (λ g′ → g ─[ msg a b ℓ A ]→ᵍ g′ × g′ ↾ a ≡ La × g′ ↾ b ≡ Lb)
  fire-j ¬ab (jsend ¬ab′ refl da) jb = fire-send ¬ab da jb
  fire-j ¬ab (jskip {a = p} {b = q} {ℓ = m} {A = B} {g = g0} ¬pq ¬ap ¬aq da) jb =
    fire-under {p} {q} {m} {B} {g0} ¬ab ¬pq ¬ap ¬aq da jb

-- The `with` stays inside the helper. A `with` on `role-eq` at the call
-- abstracts `upd`, and the helper's result no longer matches the goal.
upd-both-hit : ∀ f c L d M → upd (upd f d M) c L c ≡ L
upd-both-hit f c L d M with role-eq c c
... | yes′ _ = refl
... | no′ ¬cc = ⊥-elim (¬cc refl)

upd-both-mid : ∀ f c L d M → ¬ (c ≡ d) → upd (upd f d M) c L d ≡ M
upd-both-mid f c L d M ¬cd with role-eq c d
... | yes′ eq = ⊥-elim (¬cd eq)
... | no′ _ with role-eq d d
... | yes′ _ = refl
... | no′ ¬dd = ⊥-elim (¬dd refl)

upd-both-miss : ∀ f c L d M r → ¬ (c ≡ r) → ¬ (d ≡ r) →
  upd (upd f d M) c L r ≡ f r
upd-both-miss f c L d M r ¬cr ¬dr =
  trans (upd-miss (upd f d M) c L r ¬cr) (upd-miss f d M r ¬dr)

msg-point : ∀ {g g′ c d k B r} →
  g ─[ msg c d k B ]→ᵍ g′ →
  no-self? g ≡ true → choices? g ≡ true →
  upd (upd (place g) d (place g′ d)) c (place g′ c) r ≡ place g′ r
msg-point {g} {g′} {c} {d} {r = r} st ns ch = go (role-eq c r) (role-eq d r)
  where
  go : DecEq (c ≡ r) → DecEq (d ≡ r) →
    upd (upd (place g) d (place g′ d)) c (place g′ c) r ≡ place g′ r
  go (yes′ refl) _ =
    upd-both-hit (place g) c (place g′ c) d (place g′ d)
  go (no′ ¬cr) (yes′ refl) =
    upd-both-mid (place g) c (place g′ c) d (place g′ d) ¬cr
  go (no′ ¬cr) (no′ ¬dr) =
    trans (upd-both-miss (place g) c (place g′ c) d (place g′ d) r ¬cr ¬dr)
      (sym (place-stable st ns ch (≢-sym ¬cr) (≢-sym ¬dr)))

msg-eq : ∀ {g g′ c d k B rs} →
  g ─[ msg c d k B ]→ᵍ g′ →
  no-self? g ≡ true → choices? g ≡ true →
  distinct? rs ≡ true → Has c rs → Has d rs →
  set c (place g′ c) (set d (place g′ d) (build g rs)) ≡ build g′ rs
msg-eq {g} {g′} {c} {d} {rs = rs} st ns ch dst hc hd =
  trans (set-two (place g) c d (place g′ c) (place g′ d) rs dst hc hd)
    (build-cong _ (place g′) rs (λ _ _ → msg-point st ns ch))

------------------------------------------------------------------------
-- A choice step. Every role is `sel` or `bra`, so a send cannot sit
-- in the system and a pick cannot fire under a message.
------------------------------------------------------------------------

data Rest (p : Role) (ℓ : String) : System → Set where
  rz : Rest p ℓ []
  r-cons : ∀ {r as M S} → ¬ (r ≡ p) → ArmL ℓ as M → Rest p ℓ S →
    Rest p ℓ ((r , bra p as) ∷ S)

data Ready (p : Role) (ℓ : String) : System → Set where
  r-here : ∀ {as M S} → ArmL ℓ as M → Rest p ℓ S →
    Ready p ℓ ((p , sel as) ∷ S)
  r-later : ∀ {r as M S} → ¬ (r ≡ p) → ArmL ℓ as M → Ready p ℓ S →
    Ready p ℓ ((r , bra p as) ∷ S)

apply : Role → String → System → System
apply _ _ [] = []
apply p ℓ ((r , L) ∷ S) = (r , cut p ℓ L) ∷ apply p ℓ S

infix 3 _─[_]→ˢ_

data _─[_]→ˢ_ : System → Ev → System → Set where
  s-msg : ∀ {a b ℓ A La Lb S} →
    ¬ (a ≡ b) →
    Lookup a (send b ℓ A La) S →
    Lookup b (recv a ℓ A Lb) S →
    S ─[ msg a b ℓ A ]→ˢ set a La (set b Lb S)
  s-pick : ∀ {p ℓ S} →
    Ready p ℓ S →
    S ─[ pick p ℓ ]→ˢ apply p ℓ S

step-msg : ∀ {g g′ c d k B rs} (w : WellFormed g rs) →
  (st : g ─[ msg c d k B ]→ᵍ g′) →
  sys-of g rs w ─[ msg c d k B ]→ˢ
    sys-of g′ rs (wf-step {g} {g′} {msg c d k B} {rs} w st)
step-msg {g} {g′} {c} {d} {k} {B} {rs} w st =
  let ns = wf-ns {g} {rs} w
      ch = wf-ch {g} {rs} w
      mc , md = fired-cov {g} {g′} {c} {d} {k} {B} {rs} st (wf-cov {g} {rs} w)
      send-eq , recv-eq = fired {g} {g′} {c} {d} {k} {B} st ns ch
      lkc = subst (λ L → Lookup c L (build g rs)) send-eq (mem-lookup (place g) c rs mc)
      lkd = subst (λ L → Lookup d L (build g rs)) recv-eq (mem-lookup (place g) d rs md)
  in subst (λ S → build g rs ─[ msg c d k B ]→ˢ S)
       (msg-eq {g} {g′} {c} {d} {k} {B} {rs} st ns ch (wf-dist {g} {rs} w) (mem-has c rs mc) (mem-has d rs md))
       (s-msg (apart st) lkc lkd)

apply-point : ∀ p ℓ f h rs →
  (∀ r → mem r rs ≡ true → cut p ℓ (f r) ≡ h r) →
  apply p ℓ (buildP f rs) ≡ buildP h rs
apply-point _ _ _ _ [] _ = refl
apply-point p ℓ f h (r ∷ rs) hyp =
  cong₂ (λ L S → (r , L) ∷ S) (hyp r (mem-here r rs))
    (apply-point p ℓ f h rs (λ q mq → hyp q (mem-tail r q rs mq)))

apply-eq : ∀ {q ℓ bs g rs} → Arm ℓ bs g →
  no-self? (choice q bs) ≡ true → choices? (choice q bs) ≡ true →
  apply q ℓ (build (choice q bs) rs) ≡ build g rs
apply-eq {q} {ℓ} {bs} {g} {rs} arm ns ch =
  apply-point q ℓ (place (choice q bs)) (place g) rs
    (λ r _ → cut-place {q} {ℓ} {bs} {g} {r} arm ns ch)

cov-chooser : ∀ {q bs rs} → covered? (choice q bs) rs ≡ true → mem q rs ≡ true
cov-chooser {q} {bs} {rs} eq = left (mem q rs) (covered*? bs rs) eq

mem-false-tail : ∀ {q r rs} → mem q (r ∷ rs) ≡ false → mem q rs ≡ false
mem-false-tail {q} {r} eq with role-eq q r
... | yes′ _ = ⊥-elim (true≢false eq)
... | no′ _ = eq

mem-clash : ∀ {q r rs} → mem q (r ∷ rs) ≡ false → r ≡ q → ⊥
mem-clash {q} {rs = rs} memf refl = true≢false (trans (sym (mem-here q rs)) memf)

mem-skip : ∀ {q r rs} → ¬ (r ≡ q) → mem q (r ∷ rs) ≡ true → mem q rs ≡ true
mem-skip {q} {r} ¬rq eq with role-eq q r
... | yes′ e = ⊥-elim (¬rq (sym e))
... | no′ _ = eq

mk-rest : ∀ {q ℓ bs g} (rs : List Role) → Arm ℓ bs g →
  mem q rs ≡ false → distinct? rs ≡ true →
  no-self? (choice q bs) ≡ true → choices? (choice q bs) ≡ true →
  Rest q ℓ (build (choice q bs) rs)
mk-rest [] _ _ _ _ _ = rz
mk-rest {q} {ℓ} {bs} (r ∷ rs) arm memf dst ns ch with choice-pack {q} {bs} {r} ns ch
... | as , al , inj₂ (¬rq , peq) =
  subst (λ L → Rest q ℓ ((r , L) ∷ build (choice q bs) rs)) (sym peq)
    (r-cons ¬rq (arm-witness arm al)
      (mk-rest rs arm (mem-false-tail {q} {r} {rs} memf) (right (not (mem r rs)) (distinct? rs) dst) ns ch))
... | _ , _ , inj₁ (eq , _) = ⊥-elim (mem-clash {q} {r} {rs} memf eq)

-- `role-eq` is an argument. A `with` on it would abstract `place` in the
-- goal and leave `choice-pack`'s equality about the unabstracted `place`.
mutual
  ready-hit : ∀ {ℓ bs g} (r : Role) (rs : List Role) → Arm ℓ bs g →
    distinct? (r ∷ rs) ≡ true →
    no-self? (choice r bs) ≡ true → choices? (choice r bs) ≡ true →
    Ready r ℓ (build (choice r bs) (r ∷ rs))
  ready-hit {ℓ} {bs} r rs arm dst ns ch with choice-pack {q = r} {bs} {r} ns ch
  ... | as , al , inj₁ (_ , peq) =
    subst (λ L → Ready r ℓ ((r , L) ∷ build (choice r bs) rs)) (sym peq)
      (r-here (arm-witness arm al)
        (mk-rest rs arm
          (not-true (mem r rs) (left (not (mem r rs)) (distinct? rs) dst))
          (right (not (mem r rs)) (distinct? rs) dst) ns ch))
  ... | _ , _ , inj₂ (¬eq , _) = ⊥-elim (¬eq refl)

  ready-miss : ∀ {q ℓ bs g} (r : Role) (rs : List Role) → Arm ℓ bs g →
    ¬ (r ≡ q) → mem q (r ∷ rs) ≡ true → distinct? (r ∷ rs) ≡ true →
    no-self? (choice q bs) ≡ true → choices? (choice q bs) ≡ true →
    Ready q ℓ (build (choice q bs) (r ∷ rs))
  ready-miss {q} {ℓ} {bs} r rs arm ¬rq memt dst ns ch with choice-pack {q} {bs} {r} ns ch
  ... | as , al , inj₂ (_ , peq) =
    subst (λ L → Ready q ℓ ((r , L) ∷ build (choice q bs) rs)) (sym peq)
      (r-later ¬rq (arm-witness arm al)
        (mk-ready rs arm (mem-skip {q} {r} {rs} ¬rq memt)
          (right (not (mem r rs)) (distinct? rs) dst) ns ch))
  ... | _ , _ , inj₁ (eqp , _) = ⊥-elim (¬rq eqp)

  mk-ready : ∀ {q ℓ bs g} (rs : List Role) → Arm ℓ bs g →
    mem q rs ≡ true → distinct? rs ≡ true →
    no-self? (choice q bs) ≡ true → choices? (choice q bs) ≡ true →
    Ready q ℓ (build (choice q bs) rs)
  mk-ready [] _ () _ _ _
  mk-ready {q} {ℓ} {bs} (r ∷ rs) arm memt dst ns ch = on (role-eq r q)
    where
    on : DecEq (r ≡ q) → Ready q ℓ (build (choice q bs) (r ∷ rs))
    on (yes′ refl) = ready-hit r rs arm dst ns ch
    on (no′ ¬rq) = ready-miss r rs arm ¬rq memt dst ns ch

step-pick : ∀ {q ℓ bs g rs} (w : WellFormed (choice q bs) rs) → (arm : Arm ℓ bs g) →
  sys-of (choice q bs) rs w ─[ pick q ℓ ]→ˢ
    sys-of g rs (wf-step {choice q bs} {g} {pick q ℓ} {rs} w (g-pick arm))
step-pick {q} {ℓ} {bs} {rs = rs} w arm =
  let ns = wf-ns {g = choice q bs} {rs} w
      ch = wf-ch {g = choice q bs} {rs} w
      rd = mk-ready rs arm
        (cov-chooser {q} {bs} {rs} (wf-cov {g = choice q bs} {rs} w))
        (wf-dist {g = choice q bs} {rs} w) ns ch
  in subst (λ S → build (choice q bs) rs ─[ pick q ℓ ]→ˢ S) (apply-eq arm ns ch) (s-pick rd)

proj-step : ∀ {g g′ e rs} (w : WellFormed g rs) → g ─[ e ]→ᵍ g′ →
  Σ (WellFormed g′ rs) (λ w′ → sys-of g rs w ─[ e ]→ˢ sys-of g′ rs w′)
proj-step {g} {g′} {e} {rs} w st@(g-msg _) =
  wf-step {g} {g′} {e} {rs} w st , step-msg {g} {g′} {rs = rs} w st
proj-step {g} {g′} {e} {rs} w st@(g-under _ _ _ _ _ _) =
  wf-step {g} {g′} {e} {rs} w st , step-msg {g} {g′} {rs = rs} w st
proj-step {g} {g′} {e} {rs} w (g-pick arm) =
  wf-step {g} {g′} {e} {rs} w (g-pick arm) , step-pick {rs = rs} w arm

------------------------------------------------------------------------
-- The other direction. A system step is a global step.
------------------------------------------------------------------------

data IsBuild (g : GType) : List Role → System → Set where
  ib[] : IsBuild g [] []
  ib∷  : ∀ {r L rs S} → place g r ≡ L → IsBuild g rs S →
    IsBuild g (r ∷ rs) ((r , L) ∷ S)

is-build : ∀ g rs → IsBuild g rs (build g rs)
is-build _ [] = ib[]
is-build g (r ∷ rs) = ib∷ refl (is-build g rs)

find : ∀ {g p ℓ rs S} → Ready p ℓ S → IsBuild g rs S →
  Σ (List (String × Local)) (λ as → Σ Local (λ M → place g p ≡ sel as × ArmL ℓ as M))
find (r-here {as} {M} aw _) (ib∷ peq _) = as , M , peq , aw
find (r-later _ _ rd) (ib∷ _ ib) = find rd ib

sel-inj : ∀ {as bs} → sel as ≡ sel bs → as ≡ bs
sel-inj refl = refl

sel≢bra : ∀ {as q bs} → sel as ≡ bra q bs → ⊥
sel≢bra ()

open-sel : ∀ {q bs p as} →
  place (choice q bs) p ≡ sel as →
  no-self? (choice q bs) ≡ true → choices? (choice q bs) ≡ true →
  p ≡ q × AllL bs p as
open-sel {q} {bs} {p} {as} peq ns ch with view-choice (role-j (choice q bs) p ns ch)
... | inj₁ (as′ , eqp , eqL , al) =
  eqp , subst (AllL bs p) (sel-inj (trans (sym eqL) peq)) al
... | inj₂ (_ , _ , eqL , _) = ⊥-elim (sel≢bra (trans (sym peq) eqL))

from-armL : ∀ {ℓ bs r as M} → AllL bs r as → ArmL ℓ as M →
  Σ GType (λ g → Arm ℓ bs g × g ↾ r ≡ M)
from-armL al[] ()
from-armL (al∷ d _) at = _ , here , d
from-armL (al∷ _ rest) (skip ¬k aw) =
  let g , arm , j = from-armL rest aw in g , there ¬k arm , j

data Shape : Local → Set where
  is-sel : ∀ {as} → Shape (sel as)
  is-bra : ∀ {q as} → Shape (bra q as)

data Plain : Local → Set where
  plain-end : Plain endL
  plain-send : ∀ {q ℓ A L} → Plain (send q ℓ A L)
  plain-recv : ∀ {q ℓ A L} → Plain (recv q ℓ A L)

shape-plain : ∀ {L} → Shape L → Plain L → ⊥
shape-plain is-sel ()
shape-plain is-bra ()

mutual
  ready-shape : ∀ {p ℓ r L S} → Ready p ℓ S → Lookup r L S → Shape L
  ready-shape (r-here _ _) here = is-sel
  ready-shape (r-here _ rest) (later _ lk) = rest-shape rest lk
  ready-shape (r-later _ _ _) here = is-bra
  ready-shape (r-later _ _ rd) (later _ lk) = ready-shape rd lk

  rest-shape : ∀ {p ℓ r L S} → Rest p ℓ S → Lookup r L S → Shape L
  rest-shape rz ()
  rest-shape (r-cons _ _ _) here = is-bra
  rest-shape (r-cons _ _ rest) (later _ lk) = rest-shape rest lk

ready-end : ∀ {p ℓ rs} → Ready p ℓ (build endG rs) → ⊥
ready-end {rs = []} ()
ready-end {rs = _ ∷ _} ()

ready-comm-wf : ∀ {a b ℓ A g p k rs} (w : WellFormed (comm a b ℓ A g) rs) →
  Ready p k (build (comm a b ℓ A g) rs) → ⊥
ready-comm-wf {a} {b} {ℓ} {A} {g} {rs = rs} w rd =
  let ¬ab , nsg = ns-open {a} {b} {ℓ} {A} {g} (wf-ns {g = comm a b ℓ A g} {rs} w)
      ma , _ , _ = cov-open {a} {b} {ℓ} {A} {g} {rs} (wf-cov {g = comm a b ℓ A g} {rs} w)
  in shape-plain
       (ready-shape rd (mem-lookup (place (comm a b ℓ A g)) a rs ma))
       (subst Plain (sym (place-send {a} {b} {ℓ} {A} {g} ¬ab nsg (wf-ch {g = comm a b ℓ A g} {rs} w))) plain-send)

finish : ∀ {q bs p ℓ rs g′} → p ≡ q → (w′ : WellFormed g′ rs) →
  choice q bs ─[ pick q ℓ ]→ᵍ g′ →
  apply q ℓ (build (choice q bs) rs) ≡ build g′ rs →
  Σ GType (λ h → Σ (WellFormed h rs) (λ w′ →
    choice q bs ─[ pick p ℓ ]→ᵍ h × apply p ℓ (build (choice q bs) rs) ≡ sys-of h rs w′))
finish {q} {bs} {p} {ℓ} {rs} {g′} eqp w′ st aeq =
  g′ , w′ ,
  subst (λ z → choice q bs ─[ pick z ℓ ]→ᵍ g′) (sym eqp) st ,
  subst (λ z → apply z ℓ (build (choice q bs) rs) ≡ build g′ rs) (sym eqp) aeq

unstep-choice : ∀ {q bs p ℓ rs} (w : WellFormed (choice q bs) rs) →
  Ready p ℓ (build (choice q bs) rs) →
  Σ GType (λ g′ → Σ (WellFormed g′ rs) (λ w′ →
    choice q bs ─[ pick p ℓ ]→ᵍ g′ ×
    apply p ℓ (build (choice q bs) rs) ≡ sys-of g′ rs w′))
unstep-choice {q} {bs} {ℓ = ℓ} {rs = rs} w rd =
  let ns = wf-ns {g = choice q bs} {rs} w
      ch = wf-ch {g = choice q bs} {rs} w
      as , _ , peq , aw = find rd (is-build (choice q bs) rs)
      eqp , al = open-sel peq ns ch
      g′ , arm , _ = from-armL al aw
  in finish eqp
       (wf-step {choice q bs} {g′} {pick q ℓ} {rs} w (g-pick arm))
       (g-pick arm)
       (apply-eq {q} {ℓ} {bs} {g′} {rs} arm ns ch)

unstep-pick : ∀ {g p ℓ rs} (w : WellFormed g rs) → Ready p ℓ (build g rs) →
  Σ GType (λ g′ → Σ (WellFormed g′ rs) (λ w′ →
    g ─[ pick p ℓ ]→ᵍ g′ × apply p ℓ (build g rs) ≡ sys-of g′ rs w′))
unstep-pick {endG} _ rd = ⊥-elim (ready-end rd)
unstep-pick {comm _ _ _ _ _} w rd = ⊥-elim (ready-comm-wf w rd)
unstep-pick {choice _ _} w rd = unstep-choice w rd

unstep-msg : ∀ {g a b ℓ A La Lb rs} (w : WellFormed g rs) → ¬ (a ≡ b) →
  Lookup a (send b ℓ A La) (build g rs) →
  Lookup b (recv a ℓ A Lb) (build g rs) →
  Σ GType (λ g′ → Σ (WellFormed g′ rs) (λ w′ →
    g ─[ msg a b ℓ A ]→ᵍ g′ ×
    set a La (set b Lb (build g rs)) ≡ sys-of g′ rs w′))
unstep-msg {g} {a} {b} {ℓ = ℓ} {A = A} {La = La} {Lb = Lb} {rs} w ¬ab lka lkb =
  let ns = wf-ns {g} {rs} w
      ch = wf-ch {g} {rs} w
      g′ , st , ja , jb = fire-j ¬ab (to-j {g} {a} ns ch (lookup-place lka)) (to-j {g} {b} ns ch (lookup-place lkb))
      eq = trans (cong (λ L → set a L (set b Lb (build g rs)))
                   (sym (place-of {g = g′} {r = a} {L = La} (local-complete {g = g′} {r = a} {L = La} ja))))
             (trans (cong (λ L → set a (place g′ a) (set b L (build g rs)))
                       (sym (place-of {g = g′} {r = b} {L = Lb} (local-complete {g = g′} {r = b} {L = Lb} jb))))
               (msg-eq {g} {g′} {a} {b} {rs = rs} st ns ch (wf-dist {g} {rs} w) (lookup-has lka) (lookup-has lkb)))
  in g′ , wf-step {g} {g′} {msg a b ℓ A} {rs} w st , st , eq

proj-unstep : ∀ {g S′ e rs} (w : WellFormed g rs) → sys-of g rs w ─[ e ]→ˢ S′ →
  Σ GType (λ g′ → Σ (WellFormed g′ rs) (λ w′ → g ─[ e ]→ᵍ g′ × S′ ≡ sys-of g′ rs w′))
proj-unstep {g} {rs = rs} w (s-msg ¬ab lka lkb) = unstep-msg {g} {rs = rs} w ¬ab lka lkb
proj-unstep {g} {rs = rs} w (s-pick rd) = unstep-pick {g} {rs = rs} w rd

------------------------------------------------------------------------
-- Reachability and progress.
------------------------------------------------------------------------

data Reachˢ : System → System → Set where
  rnil  : ∀ {S} → Reachˢ S S
  rstep : ∀ {S T U e} → S ─[ e ]→ˢ T → Reachˢ T U → Reachˢ S U

data AllEnd : System → Set where
  ae[] : AllEnd []
  ae∷  : ∀ {r S} → AllEnd S → AllEnd ((r , endL) ∷ S)

ends-of : ∀ rs → AllEnd (build endG rs)
ends-of [] = ae[]
ends-of (r ∷ rs) = ae∷ (ends-of rs)

head-arm : ∀ {bs} → long? bs ≡ true →
  Σ String (λ ℓ → Σ GType (λ g → Σ (List (String × GType)) (λ rest →
    bs ≡ (ℓ , g) ∷ rest × Arm ℓ bs g)))
head-arm {[]} ()
head-arm {_ ∷ []} ()
head-arm {((ℓ , g) ∷ (k , h) ∷ rest)} refl =
  ℓ , g , ((k , h) ∷ rest) , refl , here

move-reach : ∀ {S T U} → S ≡ T → Reachˢ S U → Reachˢ T U
move-reach refl ρ = ρ

correspond : ∀ {g rs S} (w : WellFormed g rs) → Reachˢ (sys-of g rs w) S →
  Σ GType (λ g′ → Σ (WellFormed g′ rs) (λ w′ → S ≡ sys-of g′ rs w′))
correspond {g} {rs} w rnil = g , w , refl
correspond {g} {rs} w (rstep {T = T} st ρ) with proj-unstep {g} {T} {rs = rs} w st
... | g₁ , w₁ , _ , refl =
  let g′ , w′ , eq′ = correspond {g = g₁} {rs} w₁ ρ
  in g′ , w′ , eq′

progress-at : ∀ {g rs} (w : WellFormed g rs) →
  AllEnd (sys-of g rs w) ⊎ Σ Ev (λ e → Σ System (λ S → sys-of g rs w ─[ e ]→ˢ S))
progress-at {endG} {rs} _ = inj₁ (ends-of rs)
progress-at {comm a b ℓ A g} {rs} w =
  let ¬ab , _ = ns-open {a} {b} {ℓ} {A} {g} (wf-ns {g = comm a b ℓ A g} {rs} w)
      st = g-msg {a} {b} {ℓ} {A} {g} ¬ab
      _ , stp = proj-step {comm a b ℓ A g} {g} {msg a b ℓ A} {rs} w st
  in inj₂ (msg a b ℓ A , _ , stp)
progress-at {choice p bs} {rs} w =
  let ℓ , h , _ , _ , arm = head-arm (ch-long {p} {bs} (wf-ch {g = choice p bs} {rs} w))
      st = g-pick {p} {ℓ} {bs} {g = h} arm
      _ , stp = proj-step {choice p bs} {h} {pick p ℓ} {rs} w st
  in inj₂ (pick p ℓ , _ , stp)

move-prog : ∀ {S T} → S ≡ T →
  (AllEnd S ⊎ Σ Ev (λ e → Σ System (λ U → S ─[ e ]→ˢ U))) →
  (AllEnd T ⊎ Σ Ev (λ e → Σ System (λ U → T ─[ e ]→ˢ U)))
move-prog refl p = p

choreo-progress : ∀ {g rs} (w : WellFormed g rs) → ∀ {S} → Reachˢ (sys-of g rs w) S →
  AllEnd S ⊎ Σ Ev (λ e → Σ System (λ S′ → S ─[ e ]→ˢ S′))
choreo-progress {g} {rs} w ρ =
  let g′ , w′ , eq = correspond {g} {rs} w ρ
  in move-prog (sym eq) (progress-at {g = g′} {rs} w′)

------------------------------------------------------------------------
-- Computed examples. The shapes are the ones the Elixir tests transcribe.
------------------------------------------------------------------------

aR bR cR dR : Role
aR = role "a"
bR = role "b"
cR = role "c"
dR = role "d"

ex-ping ex-self ex-indep ex-chain ex-pick ex-one ex-untold : GType
ex-ping = comm aR bR "ping" unit endG
ex-self = comm aR aR "x" unit endG
ex-indep = comm aR bR "m" unit (comm cR dR "n" unit endG)
ex-chain = comm aR bR "ab" unit (comm bR cR "bc" unit (comm cR aR "ca" unit endG))
ex-pick = choice aR (("l" , endG) ∷ ("r" , comm aR bR "x" unit endG) ∷ [])
ex-one = choice aR (("only" , endG) ∷ [])
ex-untold =
  choice (role "coordinator")
    (("commit" , comm (role "alice") (role "bob") "go" unit endG) ∷
     ("abort" , comm (role "bob") (role "alice") "stop" unit endG) ∷ [])

ex-ping-a : local ex-ping aR ≡ just (send bR "ping" unit endL)
ex-ping-a = refl

ex-ping-b : local ex-ping bR ≡ just (recv aR "ping" unit endL)
ex-ping-b = refl

ex-ping-c : local ex-ping cR ≡ just endL
ex-ping-c = refl

ex-self-b : local ex-self bR ≡ nothing
ex-self-b = refl

ex-indep-c : local ex-indep cR ≡ just (send dR "n" unit endL)
ex-indep-c = refl

ex-indep-a : local ex-indep aR ≡ just (send bR "m" unit endL)
ex-indep-a = refl

ex-chain-a : local ex-chain aR ≡ just (send bR "ab" unit (recv cR "ca" unit endL))
ex-chain-a = refl

ex-pick-a : local ex-pick aR ≡
  just (sel (("l" , endL) ∷ ("r" , send bR "x" unit endL) ∷ []))
ex-pick-a = refl

ex-pick-b : local ex-pick bR ≡
  just (bra aR (("l" , endL) ∷ ("r" , recv aR "x" unit endL) ∷ []))
ex-pick-b = refl

ex-one-b : local ex-one bR ≡ nothing
ex-one-b = refl

ex-untold-ab : projectBin ex-untold (role "alice") (role "bob") ≡ nothing
ex-untold-ab = refl

ex-untold-alice : IsJust (local ex-untold (role "alice"))
ex-untold-alice = refl

ex-ping-agree : bind (local ex-ping aR) (λ L → restrictL L bR) ≡ projectBin ex-ping aR bR
ex-ping-agree = refl

rs2 : List Role
rs2 = aR ∷ bR ∷ []

rs3 : List Role
rs3 = aR ∷ bR ∷ cR ∷ []

ex-ping-wf : WellFormed ex-ping rs2
ex-ping-wf = refl

ex-chain-wf : WellFormed ex-chain rs3
ex-chain-wf = refl

ex-pick-wf : WellFormed ex-pick rs2
ex-pick-wf = refl

ex-self-bad : wf-ok ex-self rs2 ≡ false
ex-self-bad = refl

ex-one-bad : wf-ok ex-one rs2 ≡ false
ex-one-bad = refl

ex-untold-bad : wf-ok ex-untold (role "coordinator" ∷ role "alice" ∷ role "bob" ∷ []) ≡ false
ex-untold-bad = refl

ex-dup-bad : wf-ok endG (aR ∷ aR ∷ []) ≡ false
ex-dup-bad = refl

ping-apart : ¬ (aR ≡ bR)
ping-apart = proj₁ (ns-open {a = aR} {b = bR} {ℓ = "ping"} {A = unit} {g = endG}
  (wf-ns {g = ex-ping} {rs = rs2} ex-ping-wf))

ex-ping-go : sys-of ex-ping rs2 ex-ping-wf ─[ msg aR bR "ping" unit ]→ˢ
  sys-of endG rs2 (wf-step {ex-ping} {endG} {msg aR bR "ping" unit} {rs2} ex-ping-wf (g-msg ping-apart))
ex-ping-go = proj₂ (proj-step {ex-ping} {endG} {msg aR bR "ping" unit} {rs2} ex-ping-wf
  (g-msg {aR} {bR} {"ping"} {unit} {endG} ping-apart))
