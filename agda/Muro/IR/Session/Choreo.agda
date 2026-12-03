------------------------------------------------------------------------
-- The participant `Muro.IR.Session.choreography/3` builds for one role
-- of a choreography, and its state machine.
--
-- `local g r` is the protocol role `r` follows with all of its peers
-- at once, in the written order. A message from `a` to `b` is a send
-- of `a` to peer `b` and a receive of `b` from peer `a`, labelled with
-- the message label. Any other role skips it. A choice by `p` is a
-- split of `p` to `all` and a split of every other role from peer `p`.
-- More than two arms nest to the right, and each split keeps the labels
-- of the arms it and its nested splits offer, in written order. `local`
-- is partial where `Muro.Choreo.check_decl/2` refuses a declaration: a
-- role that messages itself, and a choice of fewer than two arms.
--
-- Theorem 2. `restrict n s` reads the binary session a participant
-- node runs with the single peer `s`: the actions with `s`, a choice by
-- `s` as a branch, the role's own choice as a choose, and a choice by a
-- third role as the one session every arm agrees on. `restrict-agrees`
-- proves that restricting role `r`'s participant to any peer `s ≠ r` is
-- the pairwise projection `projectBin g r s` of `Muro.Choreo`, as a
-- `Maybe`: one is refused exactly when the other is. `restrict-project`
-- reads it on `Proto`. `restrictM` reads the same restriction off the
-- machine's table, following its transitions, and `machine-restrict`
-- proves it equal to `projectBin g r s` for the machine of role `r`.
-- The machine is the image of the participant (`img-machine`), so it
-- also runs exactly the participant's moves (`run-sound`,
-- `run-complete`).
--
-- `view r es` is the local trace role `r` sees of a list of global
-- events: its sends, its receives, its own choices, and the choices of
-- every other role. `LRun` runs a machine on those labelled events: a
-- send or a receive names its peer, label, and payload type, and an arm
-- is taken by its label through the nested splits (`Pick`), the first
-- arm written with that label. `choreo-run` proves that every legal
-- prefix `GLeg es g` of `Muro.ChoreoPrefix` is a run of every role's
-- machine on its view.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.IR.Session.Choreo where

open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.List.Properties using (length-++)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _⊔_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; m≤m⊔n; m≤n⊔m; ⊔-mono-≤; m⊔n≤m+n)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.String.Base using (String)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Negation.Core using (¬_)

open import Muro.Session using (Proto; Ty)
open import Muro.Prefix using (Dir; out; inn)
open import Muro.Choreo using (
  DecEq; yes′; no′; Role; role-eq; GType; endG; comm; choice;
  Bin; bend; bsend; brecv; bchoose; bbranch; bin-eq; ⌊_⌋;
  mmap; project-end; project-comm; internal; external; merged;
  parts-of; nestc; nestb; nest-choose; nest-branch; merge-step;
  merge-from; merge-all; project-choice; cons-m; projectBin; projects;
  erase; project)
open import Muro.ChoreoPrefix using (
  Ev; msg; pick; Arm; here; there; smsg; spick; GLeg; ghalt; gstep)
open import Muro.IR.Session.Machine

------------------------------------------------------------------------
-- Maybe.
------------------------------------------------------------------------

bindM : {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
bindM nothing _ = nothing
bindM (just x) f = f x

mapN : {A B : Set} → (A → B) → Maybe A → Maybe B
mapN _ nothing = nothing
mapN f (just x) = just (f x)

bind-map : {A B C : Set} (f : A → B) (h : B → Maybe C) (m : Maybe A) →
  bindM (mapN f m) h ≡ bindM m (λ x → h (f x))
bind-map _ _ nothing = refl
bind-map _ _ (just _) = refl

bind-ext : {A B : Set} {f g : A → Maybe B} (m : Maybe A) →
  (∀ x → f x ≡ g x) → bindM m f ≡ bindM m g
bind-ext nothing _ = refl
bind-ext (just x) e = e x

bind-mmap : {A : Set} (f : Bin → Bin) (h : A → Maybe Bin) (m : Maybe A) →
  bindM m (λ x → mmap f (h x)) ≡ mmap f (bindM m h)
bind-mmap _ _ nothing = refl
bind-mmap _ _ (just _) = refl

------------------------------------------------------------------------
-- The participant of one role.
------------------------------------------------------------------------

local-comm : (a b : Role) {r : Role} → String → Ty →
  DecEq (a ≡ b) → DecEq (r ≡ a) → DecEq (r ≡ b) → Maybe Node → Maybe Node
local-comm a b ℓ A (yes′ _) _ _ m = nothing
local-comm a b ℓ A (no′ _) (yes′ _) _ m = mapN (npay out (just (peer b , ℓ ∷ [])) A) m
local-comm a b ℓ A (no′ _) (no′ _) (yes′ _) m = mapN (npay inn (just (peer a , ℓ ∷ [])) A) m
local-comm a b ℓ A (no′ _) (no′ _) (no′ _) m = m

-- The right-nested split of two or more arms.
nest2 : Dir → Peer → String × Node → String × Node → List (String × Node) → Node
nest2 d q (l , a) (m , b) [] = nsplit d (just (q , l ∷ m ∷ [])) a b
nest2 d q (l , a) (m , b) (x ∷ xs) =
  nsplit d (just (q , l ∷ m ∷ map proj₁ (x ∷ xs))) a (nest2 d q (m , b) x xs)

nestM : Dir → Peer → List (String × Node) → Maybe Node
nestM _ _ [] = nothing
nestM _ _ (_ ∷ []) = nothing
nestM d q (x ∷ y ∷ zs) = just (nest2 d q x y zs)

local-choice : {r : Role} (p : Role) → DecEq (r ≡ p) →
  Maybe (List (String × Node)) → Maybe Node
local-choice p (yes′ _) m = bindM m (nestM out all)
local-choice p (no′ _) m = bindM m (nestM inn (peer p))

consL : String → Maybe Node → Maybe (List (String × Node)) → Maybe (List (String × Node))
consL ℓ (just n) (just as) = just ((ℓ , n) ∷ as)
consL _ (just _) nothing = nothing
consL _ nothing _ = nothing

mutual
  local : GType → Role → Maybe Node
  local endG r = just nend
  local (comm a b ℓ A g) r =
    local-comm a b ℓ A (role-eq a b) (role-eq r a) (role-eq r b) (local g r)
  local (choice p bs) r = local-choice p (role-eq r p) (locals bs r)

  locals : List (String × GType) → Role → Maybe (List (String × Node))
  locals [] r = just []
  locals ((ℓ , g) ∷ bs) r = consL ℓ (local g r) (locals bs r)

-- The machine of role `r`.
choreoM : GType → Role → Maybe Machine
choreoM g r = mapN lowerM (local g r)

------------------------------------------------------------------------
-- Restriction to one peer.
------------------------------------------------------------------------

payB : Dir → Ty → Bin → Bin
payB out = bsend
payB inn = brecv

r-pay : {s q : Role} → DecEq (s ≡ q) → Dir → Ty → Maybe Bin → Maybe Bin
r-pay (yes′ _) d A m = mmap (payB d A) m
r-pay (no′ _) _ _ m = m

both : (Bin → Bin → Bin) → Maybe Bin → Maybe Bin → Maybe Bin
both f (just x) (just y) = just (f x y)
both _ (just _) nothing = nothing
both _ nothing _ = nothing

mergeM : Maybe Bin → Maybe Bin → Maybe Bin
mergeM (just x) (just y) = merge-step (bin-eq x y) (just x)
mergeM (just _) nothing = nothing
mergeM nothing _ = nothing

r-branch : {s q : Role} → DecEq (s ≡ q) → Maybe Bin → Maybe Bin → Maybe Bin
r-branch (yes′ _) = both bbranch
r-branch (no′ _) = mergeM

restrict : Node → Role → Maybe Bin
restrict nend s = just bend
restrict (npay d (just (peer q , _)) A k) s = r-pay (role-eq s q) d A (restrict k s)
restrict (npay _ (just (all , _)) _ _) s = nothing
restrict (npay _ nothing _ _) s = nothing
restrict (nsplit out (just (all , _)) l r) s = both bchoose (restrict l s) (restrict r s)
restrict (nsplit inn (just (peer q , _)) l r) s =
  r-branch (role-eq s q) (restrict l s) (restrict r s)
restrict (nsplit out (just (peer _ , _)) _ _) s = nothing
restrict (nsplit inn (just (all , _)) _ _) s = nothing
restrict (nsplit _ nothing _ _) s = nothing

restricts : List (String × Node) → Role → Maybe (List Bin)
restricts [] s = just []
restricts ((_ , n) ∷ as) s = cons-m (restrict n s) (restricts as s)

------------------------------------------------------------------------
-- A comparison decides one way.
------------------------------------------------------------------------

r-pay-irr : ∀ {s q} (x y : DecEq (s ≡ q)) d A m → r-pay x d A m ≡ r-pay y d A m
r-pay-irr (yes′ _) (yes′ _) _ _ _ = refl
r-pay-irr (no′ _) (no′ _) _ _ _ = refl
r-pay-irr (yes′ e) (no′ ¬e) _ _ _ = ⊥-elim (¬e e)
r-pay-irr (no′ ¬e) (yes′ e) _ _ _ = ⊥-elim (¬e e)

r-branch-irr : ∀ {s q} (x y : DecEq (s ≡ q)) l r → r-branch x l r ≡ r-branch y l r
r-branch-irr (yes′ _) (yes′ _) _ _ = refl
r-branch-irr (no′ _) (no′ _) _ _ = refl
r-branch-irr (yes′ e) (no′ ¬e) _ _ = ⊥-elim (¬e e)
r-branch-irr (no′ ¬e) (yes′ e) _ _ = ⊥-elim (¬e e)

step-irr : ∀ {b x} (d e : DecEq (b ≡ x)) m → merge-step d m ≡ merge-step e m
step-irr (yes′ _) (yes′ _) _ = refl
step-irr (no′ _) (no′ _) _ = refl
step-irr (yes′ e) (no′ ¬e) _ = ⊥-elim (¬e e)
step-irr (no′ ¬e) (yes′ e) _ = ⊥-elim (¬e e)

------------------------------------------------------------------------
-- Nested merge is plain merge.
------------------------------------------------------------------------

Shape : Bin → Maybe Bin → Set
Shape b m = m ≡ nothing ⊎ m ≡ just b

step-shape : ∀ {b x} (d : DecEq (b ≡ x)) {m} → Shape b m → Shape b (merge-step d m)
step-shape (yes′ _) s = s
step-shape (no′ _) _ = inj₁ refl

from-shape : ∀ b xs → Shape b (merge-from b xs)
from-shape b [] = inj₂ refl
from-shape b (x ∷ xs) = step-shape (bin-eq b x) (from-shape b xs)

merge-self : ∀ a m → Shape a m → mergeM (just a) m ≡ m
merge-self a .nothing (inj₁ refl) = refl
merge-self a .(just a) (inj₂ refl) = step-irr (bin-eq a a) (yes′ refl) (just a)

merge-other : ∀ a b m → ¬ a ≡ b → Shape b m → mergeM (just a) m ≡ nothing
merge-other a b .nothing _ (inj₁ refl) = refl
merge-other a b .(just b) ¬e (inj₂ refl) = step-irr (bin-eq a b) (no′ ¬e) (just a)

merge-nest-go : ∀ a b xs (d : DecEq (a ≡ b)) →
  mergeM (just a) (merge-from b xs) ≡ merge-step d (merge-from a xs)
merge-nest-go a .a xs (yes′ refl) = merge-self a (merge-from a xs) (from-shape a xs)
merge-nest-go a b xs (no′ ¬e) = merge-other a b (merge-from b xs) ¬e (from-shape b xs)

merge-nest : ∀ a b xs → mergeM (just a) (merge-from b xs) ≡ merge-from a (b ∷ xs)
merge-nest a b xs = merge-nest-go a b xs (bin-eq a b)

------------------------------------------------------------------------
-- The three kinds of choice, arm list by arm list.
------------------------------------------------------------------------

choose-two : ∀ ma mb →
  both bchoose ma mb ≡ project-choice internal (cons-m ma (cons-m mb (just [])))
choose-two (just _) (just _) = refl
choose-two (just _) nothing = refl
choose-two nothing _ = refl

choose-more : ∀ ma mb mc mr →
  both bchoose ma (project-choice internal (cons-m mb (cons-m mc mr))) ≡
  project-choice internal (cons-m ma (cons-m mb (cons-m mc mr)))
choose-more (just _) (just _) (just _) (just _) = refl
choose-more (just _) (just _) (just _) nothing = refl
choose-more (just _) (just _) nothing _ = refl
choose-more (just _) nothing _ _ = refl
choose-more nothing _ _ _ = refl

branch-two : ∀ ma mb →
  both bbranch ma mb ≡ project-choice external (cons-m ma (cons-m mb (just [])))
branch-two (just _) (just _) = refl
branch-two (just _) nothing = refl
branch-two nothing _ = refl

branch-more : ∀ ma mb mc mr →
  both bbranch ma (project-choice external (cons-m mb (cons-m mc mr))) ≡
  project-choice external (cons-m ma (cons-m mb (cons-m mc mr)))
branch-more (just _) (just _) (just _) (just _) = refl
branch-more (just _) (just _) (just _) nothing = refl
branch-more (just _) (just _) nothing _ = refl
branch-more (just _) nothing _ _ = refl
branch-more nothing _ _ _ = refl

merge-two : ∀ ma mb →
  mergeM ma mb ≡ project-choice merged (cons-m ma (cons-m mb (just [])))
merge-two (just _) (just _) = refl
merge-two (just _) nothing = refl
merge-two nothing _ = refl

merge-more : ∀ ma mb mc mr →
  mergeM ma (project-choice merged (cons-m mb (cons-m mc mr))) ≡
  project-choice merged (cons-m ma (cons-m mb (cons-m mc mr)))
merge-more (just a) (just b) (just c) (just ws) = merge-nest a b (c ∷ ws)
merge-more (just _) (just _) (just _) nothing = refl
merge-more (just _) (just _) nothing _ = refl
merge-more (just _) nothing _ _ = refl
merge-more nothing _ _ _ = refl

module _ (s : Role) where

  nest-internal : ∀ x y zs →
    restrict (nest2 out all x y zs) s ≡ project-choice internal (restricts (x ∷ y ∷ zs) s)
  nest-internal (l , a) (m , b) [] = choose-two (restrict a s) (restrict b s)
  nest-internal (l , a) (m , b) ((k , c) ∷ zs) =
    trans (cong (both bchoose (restrict a s)) (nest-internal (m , b) (k , c) zs))
          (choose-more (restrict a s) (restrict b s) (restrict c s) (restricts zs s))

  module _ {p : Role} (sp : s ≡ p) where

    nest-external : ∀ x y zs →
      restrict (nest2 inn (peer p) x y zs) s ≡
      project-choice external (restricts (x ∷ y ∷ zs) s)
    nest-external (l , a) (m , b) [] =
      trans (r-branch-irr (role-eq s p) (yes′ sp) (restrict a s) (restrict b s))
            (branch-two (restrict a s) (restrict b s))
    nest-external (l , a) (m , b) ((k , c) ∷ zs) =
      trans (r-branch-irr (role-eq s p) (yes′ sp) (restrict a s) _)
      (trans (cong (both bbranch (restrict a s)) (nest-external (m , b) (k , c) zs))
             (branch-more (restrict a s) (restrict b s) (restrict c s) (restricts zs s)))

  module _ {p : Role} (¬sp : ¬ s ≡ p) where

    nest-merged : ∀ x y zs →
      restrict (nest2 inn (peer p) x y zs) s ≡
      project-choice merged (restricts (x ∷ y ∷ zs) s)
    nest-merged (l , a) (m , b) [] =
      trans (r-branch-irr (role-eq s p) (no′ ¬sp) (restrict a s) (restrict b s))
            (merge-two (restrict a s) (restrict b s))
    nest-merged (l , a) (m , b) ((k , c) ∷ zs) =
      trans (r-branch-irr (role-eq s p) (no′ ¬sp) (restrict a s) _)
      (trans (cong (mergeM (restrict a s)) (nest-merged (m , b) (k , c) zs))
             (merge-more (restrict a s) (restrict b s) (restrict c s) (restricts zs s)))

  -- Fewer than two arms: both sides refuse.
  few-choose : ∀ mb → nothing ≡ project-choice internal (cons-m mb (just []))
  few-choose (just _) = refl
  few-choose nothing = refl

  few-branch : ∀ mb → nothing ≡ project-choice external (cons-m mb (just []))
  few-branch (just _) = refl
  few-branch nothing = refl

  few-merge : ∀ mb → nothing ≡ project-choice merged (cons-m mb (just []))
  few-merge (just _) = refl
  few-merge nothing = refl

  arms-internal : ∀ as →
    bindM (nestM out all as) (λ n → restrict n s) ≡ project-choice internal (restricts as s)
  arms-internal [] = refl
  arms-internal ((_ , a) ∷ []) = few-choose (restrict a s)
  arms-internal (x ∷ y ∷ zs) = nest-internal x y zs

  arms-external : ∀ {p} → s ≡ p → ∀ as →
    bindM (nestM inn (peer p) as) (λ n → restrict n s) ≡
    project-choice external (restricts as s)
  arms-external _ [] = refl
  arms-external _ ((_ , a) ∷ []) = few-branch (restrict a s)
  arms-external sp (x ∷ y ∷ zs) = nest-external sp x y zs

  arms-merged : ∀ {p} → ¬ s ≡ p → ∀ as →
    bindM (nestM inn (peer p) as) (λ n → restrict n s) ≡
    project-choice merged (restricts as s)
  arms-merged _ [] = refl
  arms-merged _ ((_ , a) ∷ []) = few-merge (restrict a s)
  arms-merged ¬sp (x ∷ y ∷ zs) = nest-merged ¬sp x y zs

------------------------------------------------------------------------
-- Theorem 2, first part: restriction is pairwise projection.
------------------------------------------------------------------------

end-agree : ∀ {r s} (d : DecEq (r ≡ s)) → ¬ r ≡ s → just bend ≡ project-end d
end-agree (yes′ e) ¬rs = ⊥-elim (¬rs e)
end-agree (no′ _) _ = refl

comm-agree : (a b : Role) {r s : Role} (ℓ : String) (A : Ty)
  (m : Maybe Node) (pm : Maybe Bin) →
  bindM m (λ n → restrict n s) ≡ pm →
  (ab : DecEq (a ≡ b)) (rs : DecEq (r ≡ s))
  (ra : DecEq (r ≡ a)) (sb : DecEq (s ≡ b))
  (rb : DecEq (r ≡ b)) (sa : DecEq (s ≡ a)) → ¬ r ≡ s →
  bindM (local-comm a b ℓ A ab ra rb m) (λ n → restrict n s) ≡
  project-comm A pm ab rs ra sb rb sa
comm-agree a b {s = s} ℓ A m pm ih (yes′ _) rs ra sb rb sa ¬rs = refl
comm-agree a b ℓ A m pm ih (no′ _) (yes′ e) ra sb rb sa ¬rs = ⊥-elim (¬rs e)
comm-agree a b {s = s} ℓ A m pm ih (no′ ¬ab) (no′ _) (yes′ ra) (yes′ sb) rb sa ¬rs =
  trans (bind-map (npay out (just (peer b , ℓ ∷ [])) A) (λ n → restrict n s) m)
  (trans (bind-ext m (λ n → r-pay-irr (role-eq s b) (yes′ sb) out A (restrict n s)))
  (trans (bind-mmap (bsend A) (λ n → restrict n s) m) (cong (mmap (bsend A)) ih)))
comm-agree a b ℓ A m pm ih (no′ ¬ab) (no′ _) (yes′ ra) (no′ _) (yes′ rb) sa ¬rs =
  ⊥-elim (¬ab (trans (sym ra) rb))
comm-agree a b {s = s} ℓ A m pm ih (no′ ¬ab) (no′ _) (yes′ ra) (no′ ¬sb) (no′ _) sa ¬rs =
  trans (bind-map (npay out (just (peer b , ℓ ∷ [])) A) (λ n → restrict n s) m)
  (trans (bind-ext m (λ n → r-pay-irr (role-eq s b) (no′ ¬sb) out A (restrict n s))) ih)
comm-agree a b {s = s} ℓ A m pm ih (no′ ¬ab) (no′ _) (no′ _) sb (yes′ rb) (yes′ sa) ¬rs =
  trans (bind-map (npay inn (just (peer a , ℓ ∷ [])) A) (λ n → restrict n s) m)
  (trans (bind-ext m (λ n → r-pay-irr (role-eq s a) (yes′ sa) inn A (restrict n s)))
  (trans (bind-mmap (brecv A) (λ n → restrict n s) m) (cong (mmap (brecv A)) ih)))
comm-agree a b {s = s} ℓ A m pm ih (no′ ¬ab) (no′ _) (no′ _) sb (yes′ rb) (no′ ¬sa) ¬rs =
  trans (bind-map (npay inn (just (peer a , ℓ ∷ [])) A) (λ n → restrict n s) m)
  (trans (bind-ext m (λ n → r-pay-irr (role-eq s a) (no′ ¬sa) inn A (restrict n s))) ih)
comm-agree a b ℓ A m pm ih (no′ ¬ab) (no′ _) (no′ _) sb (no′ _) sa ¬rs = ih

choice-agree : (p : Role) {r s : Role} (m : Maybe (List (String × Node))) →
  (rs : DecEq (r ≡ s)) (rp : DecEq (r ≡ p)) (sp : DecEq (s ≡ p)) → ¬ r ≡ s →
  bindM (local-choice p rp m) (λ n → restrict n s) ≡
  project-choice (parts-of rs rp sp) (bindM m (λ as → restricts as s))
choice-agree p m (yes′ e) rp sp ¬rs = ⊥-elim (¬rs e)
choice-agree p nothing (no′ _) (yes′ _) sp ¬rs = refl
choice-agree p {s = s} (just as) (no′ _) (yes′ _) sp ¬rs = arms-internal s as
choice-agree p nothing (no′ _) (no′ _) (yes′ _) ¬rs = refl
choice-agree p {s = s} (just as) (no′ _) (no′ _) (yes′ e) ¬rs = arms-external s e as
choice-agree p nothing (no′ _) (no′ _) (no′ _) ¬rs = refl
choice-agree p {s = s} (just as) (no′ _) (no′ _) (no′ ¬e) ¬rs = arms-merged s ¬e as

cons-agree : ∀ {s} ℓ (mn : Maybe Node) (mas : Maybe (List (String × Node))) →
  bindM (consL ℓ mn mas) (λ as → restricts as s) ≡
  cons-m (bindM mn (λ n → restrict n s)) (bindM mas (λ as → restricts as s))
cons-agree ℓ nothing _ = refl
cons-agree {s} ℓ (just n) nothing with restrict n s
... | just _ = refl
... | nothing = refl
cons-agree ℓ (just n) (just as) = refl

mutual
  restrict-agrees : ∀ g r s → ¬ r ≡ s →
    bindM (local g r) (λ n → restrict n s) ≡ projectBin g r s
  restrict-agrees endG r s ¬rs = end-agree (role-eq r s) ¬rs
  restrict-agrees (comm a b ℓ A g) r s ¬rs =
    comm-agree a b ℓ A (local g r) (projectBin g r s) (restrict-agrees g r s ¬rs)
      (role-eq a b) (role-eq r s) (role-eq r a) (role-eq s b)
      (role-eq r b) (role-eq s a) ¬rs
  restrict-agrees (choice p bs) r s ¬rs =
    trans (choice-agree p (locals bs r) (role-eq r s) (role-eq r p) (role-eq s p) ¬rs)
          (cong (project-choice (parts-of (role-eq r s) (role-eq r p) (role-eq s p)))
                (restricts-agree bs r s ¬rs))

  restricts-agree : ∀ bs r s → ¬ r ≡ s →
    bindM (locals bs r) (λ as → restricts as s) ≡ projects bs r s
  restricts-agree [] r s ¬rs = refl
  restricts-agree ((ℓ , g) ∷ bs) r s ¬rs =
    trans (cons-agree ℓ (local g r) (locals bs r))
          (cong₂ cons-m (restrict-agrees g r s ¬rs) (restricts-agree bs r s ¬rs))

-- On `Proto`: restriction erased is `Muro.Choreo.project`.
restrict-project : ∀ g r s → ¬ r ≡ s →
  erase (bindM (local g r) (λ n → restrict n s)) ≡ project g r s
restrict-project g r s ¬rs = cong erase (restrict-agrees g r s ¬rs)

------------------------------------------------------------------------
-- The same restriction read off the machine's table. `restrictAt`
-- follows transitions from a state, at most `f` states deep. The table
-- of a node is at least as long as the node is deep, so its length is
-- enough fuel. `machine-restrict` is Theorem 2 on the machine itself.
------------------------------------------------------------------------

depth : Node → ℕ
depth nend = 0
depth (npay _ _ _ c) = suc (depth c)
depth (nsplit _ _ l r) = suc (depth l ⊔ depth r)

module _ (s : Role) where

  mutual
    restrictAt : List State → Dest → ℕ → Maybe Bin
    restrictAt M done _ = just bend
    restrictAt M (at _) zero = nothing
    restrictAt M (at i) (suc f) = restrictSt M (M ! i) f

    restrictSt : List State → Maybe State → ℕ → Maybe Bin
    restrictSt M (just (pay d (just (peer q , _)) A k)) f =
      r-pay (role-eq s q) d A (restrictAt M k f)
    restrictSt M (just (split out (just (all , _)) kl kr)) f =
      both bchoose (restrictAt M kl f) (restrictAt M kr f)
    restrictSt M (just (split inn (just (peer q , _)) kl kr)) f =
      r-branch (role-eq s q) (restrictAt M kl f) (restrictAt M kr f)
    restrictSt M (just (pay _ (just (all , _)) _ _)) _ = nothing
    restrictSt M (just (pay _ nothing _ _)) _ = nothing
    restrictSt M (just (split out (just (peer _ , _)) _ _)) _ = nothing
    restrictSt M (just (split inn (just (all , _)) _ _)) _ = nothing
    restrictSt M (just (split _ nothing _ _)) _ = nothing
    restrictSt M nothing _ = nothing

  st-pay : ∀ M d m A k c f → restrictAt M k f ≡ restrict c s →
    restrictSt M (just (pay d m A k)) f ≡ restrict (npay d m A c) s
  st-pay M d (just (peer q , _)) A k c f e = cong (r-pay (role-eq s q) d A) e
  st-pay M d (just (all , _)) A k c f e = refl
  st-pay M d nothing A k c f e = refl

  st-split : ∀ M d m kl kr l r f →
    restrictAt M kl f ≡ restrict l s → restrictAt M kr f ≡ restrict r s →
    restrictSt M (just (split d m kl kr)) f ≡ restrict (nsplit d m l r) s
  st-split M out (just (all , _)) kl kr l r f el er = cong₂ (both bchoose) el er
  st-split M inn (just (peer q , _)) kl kr l r f el er = cong₂ (r-branch (role-eq s q)) el er
  st-split M out (just (peer _ , _)) kl kr l r f el er = refl
  st-split M inn (just (all , _)) kl kr l r f el er = refl
  st-split M out nothing kl kr l r f el er = refl
  st-split M inn nothing kl kr l r f el er = refl

  restrict-at : ∀ {M n k} → Img M n k → ∀ f → depth n ≤ f →
    restrictAt M k f ≡ restrict n s
  restrict-at iend f _ = refl
  restrict-at {M} (ipay {n = i} {d} {m} {A} {c} {k} p im) (suc f) (s≤s le)
    rewrite p = st-pay M d m A k c f (restrict-at im f le)
  restrict-at {M} (isplit {n = i} {d} {m} {l} {r} {kl} {kr} p il ir) (suc f) (s≤s le)
    rewrite p =
    st-split M d m kl kr l r f
      (restrict-at il f (≤-trans (m≤m⊔n (depth l) (depth r)) le))
      (restrict-at ir f (≤-trans (m≤n⊔m (depth l) (depth r)) le))

depth-states : ∀ o n → depth n ≤ length (states o n)
depth-states o nend = z≤n
depth-states o (npay _ _ _ c) = s≤s (depth-states (suc o) c)
depth-states o (nsplit _ _ l r) =
  s≤s (≤-trans (⊔-mono-≤ (depth-states (suc o) l) (depth-states o′ r))
        (≤-trans (m⊔n≤m+n (length ls) (length rs))
                 (≤-reflexive (sym (length-++ ls)))))
  where
  ls = states (suc o) l
  o′ = suc o + length ls
  rs = states o′ r

-- Restricting a machine to one peer.
restrictM : Machine → Role → Maybe Bin
restrictM M s = restrictAt s (table M) (start M) (length (table M))

machine-restrict-node : ∀ n s → restrictM (lowerM n) s ≡ restrict n s
machine-restrict-node n s =
  restrict-at s (img-machine n) (length (states 0 n)) (depth-states 0 n)

-- Theorem 2, on the machine: role `r`'s machine restricted to any peer
-- `s ≠ r` is the pairwise projection, and it is refused exactly when
-- the pairwise projection is.
machine-restrict : ∀ g r s → ¬ r ≡ s →
  bindM (choreoM g r) (λ M → restrictM M s) ≡ projectBin g r s
machine-restrict g r s ¬rs =
  trans (bind-map lowerM (λ M → restrictM M s) (local g r))
  (trans (bind-ext (local g r) (λ n → machine-restrict-node n s))
         (restrict-agrees g r s ¬rs))

machine-project : ∀ g r s → ¬ r ≡ s →
  erase (bindM (choreoM g r) (λ M → restrictM M s)) ≡ project g r s
machine-project g r s ¬rs = cong erase (machine-restrict g r s ¬rs)

------------------------------------------------------------------------
-- Local views of global events.
------------------------------------------------------------------------

data LEv : Set where
  lsend   : Role → String → Ty → LEv
  lrecv   : Role → String → Ty → LEv
  lchoose : String → LEv
  lbranch : Role → String → LEv

view-msg : (a b : Role) {r : Role} → String → Ty →
  DecEq (r ≡ a) → DecEq (r ≡ b) → List LEv → List LEv
view-msg a b ℓ A (yes′ _) _ es = lsend b ℓ A ∷ es
view-msg a b ℓ A (no′ _) (yes′ _) es = lrecv a ℓ A ∷ es
view-msg a b ℓ A (no′ _) (no′ _) es = es

view-pick : {r : Role} (p : Role) → String → DecEq (r ≡ p) → LEv
view-pick p ℓ (yes′ _) = lchoose ℓ
view-pick p ℓ (no′ _) = lbranch p ℓ

view : Role → List Ev → List LEv
view r [] = []
view r (msg a b ℓ A ∷ es) = view-msg a b ℓ A (role-eq r a) (role-eq r b) (view r es)
view r (pick p ℓ ∷ es) = view-pick p ℓ (role-eq r p) ∷ view r es

------------------------------------------------------------------------
-- Labelled runs of a machine.
------------------------------------------------------------------------

-- Taking arm `ℓ` from a split: the first label is `ℓ`, or the last of
-- two is, or the split nests and the arm is further right.
data Pick (M : List State) (d : Dir) (q : Peer) (ℓ : String) : Dest → Dest → Set where
  pleft : ∀ {n ls kl kr} →
    M ! n ≡ just (split d (just (q , ℓ ∷ ls)) kl kr) →
    Pick M d q ℓ (at n) kl
  plast : ∀ {n l kl kr} →
    M ! n ≡ just (split d (just (q , l ∷ ℓ ∷ [])) kl kr) → ¬ l ≡ ℓ →
    Pick M d q ℓ (at n) kr
  pmore : ∀ {n l m x xs kl kr k} →
    M ! n ≡ just (split d (just (q , l ∷ m ∷ x ∷ xs)) kl kr) → ¬ l ≡ ℓ →
    Pick M d q ℓ kr k →
    Pick M d q ℓ (at n) k

data LRun (M : List State) : Dest → List LEv → Set where
  lhalt   : ∀ {k} → LRun M k []
  lsend   : ∀ {n b ℓ A k es} →
    M ! n ≡ just (pay out (just (peer b , ℓ ∷ [])) A k) → LRun M k es →
    LRun M (at n) (lsend b ℓ A ∷ es)
  lrecv   : ∀ {n a ℓ A k es} →
    M ! n ≡ just (pay inn (just (peer a , ℓ ∷ [])) A k) → LRun M k es →
    LRun M (at n) (lrecv a ℓ A ∷ es)
  lchoose : ∀ {ℓ k k′ es} →
    Pick M out all ℓ k k′ → LRun M k′ es →
    LRun M k (lchoose ℓ ∷ es)
  lbranch : ∀ {p ℓ k k′ es} →
    Pick M inn (peer p) ℓ k k′ → LRun M k′ es →
    LRun M k (lbranch p ℓ ∷ es)

------------------------------------------------------------------------
-- Theorem 2, second part: a legal global prefix is a run of every
-- role's machine on that role's view.
------------------------------------------------------------------------

data ArmN (ℓ : String) : List (String × Node) → Node → Set where
  ahere  : ∀ {n as} → ArmN ℓ ((ℓ , n) ∷ as) n
  athere : ∀ {k m as n} → ¬ k ≡ ℓ → ArmN ℓ as n → ArmN ℓ ((k , m) ∷ as) n

consL-inv : ∀ {ℓ} mn mas {as} → consL ℓ mn mas ≡ just as →
  Σ Node (λ n → Σ (List (String × Node)) (λ as′ →
    mn ≡ just n × mas ≡ just as′ × as ≡ (ℓ , n) ∷ as′))
consL-inv (just n) (just as′) refl = n , as′ , refl , refl , refl

arm-local : ∀ (r : Role) {ℓ bs g} → Arm ℓ bs g → ∀ {as} → locals bs r ≡ just as →
  Σ Node (λ n → ArmN ℓ as n × local g r ≡ just n)
arm-local r (here {g = g} {bs = bs}) e with consL-inv (local g r) (locals bs r) e
... | n , _ , en , _ , refl = n , ahere , en
arm-local r (there {h = h} {bs = bs} ¬e a) e with consL-inv (local h r) (locals bs r) e
... | _ , _ , _ , es , refl with arm-local r a es
... | n , a′ , en = n , athere ¬e a′ , en

pick-nest : ∀ {M d q ℓ k n} x y zs → ArmN ℓ (x ∷ y ∷ zs) n →
  Img M (nest2 d q x y zs) k → Σ Dest (λ k′ → Pick M d q ℓ k k′ × Img M n k′)
pick-nest (l , a) (m , b) [] ahere (isplit p ia ib) = _ , pleft p , ia
pick-nest (l , a) (m , b) [] (athere ¬e ahere) (isplit p ia ib) = _ , plast p ¬e , ib
pick-nest (l , a) (m , b) [] (athere ¬e (athere _ ())) _
pick-nest (l , a) (m , b) ((k , c) ∷ zs) ahere (isplit p ia ir) = _ , pleft p , ia
pick-nest (l , a) (m , b) ((k , c) ∷ zs) (athere ¬e arm) (isplit p ia ir)
  with pick-nest (m , b) (k , c) zs arm ir
... | k′ , pk , i′ = k′ , pmore p ¬e pk , i′

msg-run : ∀ {M n k es} (a b : Role) {r : Role} (ℓ : String) (A : Ty)
  (ab : DecEq (a ≡ b)) (ra : DecEq (r ≡ a)) (rb : DecEq (r ≡ b)) (m : Maybe Node) →
  local-comm a b ℓ A ab ra rb m ≡ just n → Img M n k →
  (∀ {n′ k′} → m ≡ just n′ → Img M n′ k′ → LRun M k′ es) →
  LRun M k (view-msg a b ℓ A ra rb es)
msg-run a b ℓ A (yes′ _) ra rb m () i ih
msg-run a b ℓ A (no′ _) (yes′ _) rb (just n′) refl (ipay p i) ih = lsend p (ih refl i)
msg-run a b ℓ A (no′ _) (no′ _) (yes′ _) (just n′) refl (ipay p i) ih = lrecv p (ih refl i)
msg-run a b ℓ A (no′ _) (no′ _) (no′ _) m e i ih = ih e i

pick-run : ∀ {M n k es} {r : Role} (p : Role) (ℓ : String) {g : GType}
  (rp : DecEq (r ≡ p)) (m : Maybe (List (String × Node))) →
  local-choice p rp m ≡ just n → Img M n k →
  (∀ {as} → m ≡ just as → Σ Node (λ n′ → ArmN ℓ as n′ × local g r ≡ just n′)) →
  (∀ {n′ k′} → local g r ≡ just n′ → Img M n′ k′ → LRun M k′ es) →
  LRun M k (view-pick p ℓ rp ∷ es)
pick-run p ℓ (yes′ _) (just (x ∷ y ∷ zs)) refl i arm ih with arm refl
... | n′ , a , e with pick-nest x y zs a i
... | k′ , pk , i′ = lchoose pk (ih e i′)
pick-run p ℓ (no′ _) (just (x ∷ y ∷ zs)) refl i arm ih with arm refl
... | n′ , a , e with pick-nest x y zs a i
... | k′ , pk , i′ = lbranch pk (ih e i′)

run-view : ∀ {es g} (r : Role) {M n k} → GLeg es g → local g r ≡ just n →
  Img M n k → LRun M k (view r es)
run-view r ghalt _ _ = lhalt
run-view r (gstep (smsg {a} {b} {ℓ} {A} {g}) l) e i =
  msg-run a b ℓ A (role-eq a b) (role-eq r a) (role-eq r b) (local g r) e i
    (λ e′ i′ → run-view r l e′ i′)
run-view r (gstep (spick {p} {ℓ} {bs} {g} a) l) e i =
  pick-run p ℓ {g = g} (role-eq r p) (locals bs r) e i (arm-local r a)
    (λ e′ i′ → run-view r l e′ i′)

-- Every legal global prefix runs on every role's machine.
choreo-run : ∀ {es g} (r : Role) {n} → GLeg es g → local g r ≡ just n →
  LRun (table (lowerM n)) (start (lowerM n)) (view r es)
choreo-run r {n} l e = run-view r l e (img-machine n)
