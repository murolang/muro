------------------------------------------------------------------------
-- Recursive global types, pairwise binary projection, n-ary local
-- projection, well-formedness, and synchronous global steps.
--
-- `RGType` adds `rmuG` and `rvarG` to the global types of `Muro.Choreo`.
-- `RBin` and `RLocal` add `rbmu` / `rbvar` and `muL` / `varL` to `Bin`
-- and `Local`. `make-bmu` and `make-lmu` collapse a vacuous loop
-- `μX. X` to `end` and drop a binder `X` that does not occur free in
-- its body, so a role or a pair that takes no part in a loop projects
-- to `end` instead of an unguarded `μX. X`.
--
-- `projectBinR` projects a pair of distinct roles (`projectBinR-clean`
-- shows every projection is free of unguarded leading recursion
-- variables), `⌊_⌋ᴿ` erases `RBin` to `RSExp`, and `pairwise-dualR`
-- proves pairwise duality. `localR` projects one role across every
-- peer; `restrictLR` restricts that local type to one peer, and
-- `restrict-agreesR` proves
-- `bind (localR g r) (λ L → restrictLR L s) ≡ projectBinR g r s`.
--
-- `WellFormedR` checks distinct roles, role coverage, no self-message,
-- choices with at least two distinct labels, closed guarded recursion,
-- and pairwise binary projectability for every ordered pair of distinct
-- roles. `_─[_]→ᵍʳ_` adds `g-mu` (one guarded unfolding) to `g-msg`,
-- `g-pick`, and `g-under`, and `wfR-step` preserves `WellFormedR`.
-- `headL` reads one finite `LStep RLocal` observation from `RLocal`,
-- and `unfold-place-head` proves that unfolding `rmuG` preserves
-- `headL` at every role by propositional equality.
-- `embedG`, `embedBin`, and `embedLocal` embed finite `GType`, `Bin`,
-- and `Local` (`Muro.Choreo`, `Muro.ChoreoLive`), and
-- `projectBinR-embedG`, `localR-embedG`, `wfR-ok-embedG` (`wf-to-wfR`,
-- `wfR-to-wf`), and `embedG-step` / `embedG-unstep` prove that
-- `RGType` is a conservative extension of finite choreographies.
--
-- No coinduction is used in this module, so it carries `--safe` alone.
-- The coinductive local denotation and `choreo-progress∞` live in
-- `Muro.ChoreoRecLive`.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.ChoreoRec where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; _∨_; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Data.String.Properties using (_≟_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

open import Muro.Session using (Ty; unit; nat; ty≟)
open import Muro.Choreo using (
  DecEq; yes′; no′; ok; Role; role; role-eq; GType; endG; comm; choice;
  Bin; bend; bsend; brecv; bchoose; bbranch; bin-eq;
  Part; sameR; internal; external; merged; parts-of;
  mmap; project-end; project-comm; nestc; nestb; nest-choose; nest-branch;
  merge-step; merge-from; merge-all; project-choice; cons-m; projectBin; projects)
open import Muro.ChoreoPrefix using (Ev; msg; pick; Arm; here; there)
open import Muro.ChoreoLive using (
  Local; AtLeast2; two+; mapL; bind; two; is-just; IsJust;
  true≢false; ∧-split; ∧-intro; left; right; not-true;
  two-id; two-inv; nothing-just; just-inj; dec; ≢-sym;
  mem; distinct?; long?; lab-mem;
  consL; local-comm; local-choice; local; locals;
  covered?; covered*?; no-self?; no-self*?;
  labsG; labs-goG; labs-distinct; choices?; choices*?;
  pair-row; all-go; pairs?; pair-tail; ns-tail; cov-tail;
  wf-ok; WellFormed; _─[_]→ᵍ_;
  Has; hhere; hlater; mem-here; mem-has; or-intro; mem-tail)
  renaming (endL to fendL; send to fsendL; recv to frecvL; sel to fselL; bra to fbraL;
            g-msg to fg-msg; g-pick to fg-pick; g-under to fg-under)

false≢true : false ≡ true → ⊥
false≢true ()

∨-false : ∀ a b → a ∨ b ≡ false → a ≡ false × b ≡ false
∨-false false b eq = refl , eq
∨-false true _ ()

------------------------------------------------------------------------
-- Guardedness context for recursion variables.
------------------------------------------------------------------------

data GStat : Set where
  gung ggua : GStat

GCtx : Set
GCtx = List (String × GStat)

guardCtx : GCtx → GCtx
guardCtx [] = []
guardCtx ((x , _) ∷ Γ) = (x , ggua) ∷ guardCtx Γ

findCtx : String → GCtx → Maybe GStat
findCtx _ [] = nothing
findCtx x ((y , s) ∷ Γ) with x ≟ y
... | yes _ = just s
... | no _ = findCtx x Γ

isSomeStat : Maybe GStat → Bool
isSomeStat (just _) = true
isSomeStat nothing = false

isGuaStat : Maybe GStat → Bool
isGuaStat (just ggua) = true
isGuaStat _ = false

------------------------------------------------------------------------
-- Recursive global types, binary session syntax, and local types.
------------------------------------------------------------------------

data RGType : Set where
  rendG   : RGType
  rcomm   : Role → Role → String → Ty → RGType → RGType
  rchoice : Role → List (String × RGType) → RGType
  rmuG    : String → RGType → RGType
  rvarG   : String → RGType

mutual
  embedG : GType → RGType
  embedG endG = rendG
  embedG (comm a b ℓ A g) = rcomm a b ℓ A (embedG g)
  embedG (choice p bs) = rchoice p (embedBs bs)

  embedBs : List (String × GType) → List (String × RGType)
  embedBs [] = []
  embedBs ((ℓ , g) ∷ bs) = (ℓ , embedG g) ∷ embedBs bs

data RBin : Set where
  rbend    : RBin
  rbsend   : Ty → RBin → RBin
  rbrecv   : Ty → RBin → RBin
  rbchoose : RBin → RBin → RBin
  rbbranch : RBin → RBin → RBin
  rbmu     : String → RBin → RBin
  rbvar    : String → RBin

data RSExp : Set where
  rsend-end : RSExp
  rsend-s   : Ty → RSExp → RSExp
  rrecv-s   : Ty → RSExp → RSExp
  rchoose-s : RSExp → RSExp → RSExp
  rbranch-s : RSExp → RSExp → RSExp
  rmu-s     : String → RSExp → RSExp
  rvar-s    : String → RSExp

dualRS : RSExp → RSExp
dualRS rsend-end = rsend-end
dualRS (rsend-s A s) = rrecv-s A (dualRS s)
dualRS (rrecv-s A s) = rsend-s A (dualRS s)
dualRS (rchoose-s s t) = rbranch-s (dualRS s) (dualRS t)
dualRS (rbranch-s s t) = rchoose-s (dualRS s) (dualRS t)
dualRS (rmu-s x s) = rmu-s x (dualRS s)
dualRS (rvar-s x) = rvar-s x

⌊_⌋ᴿ : RBin → RSExp
⌊ rbend ⌋ᴿ = rsend-end
⌊ rbsend A b ⌋ᴿ = rsend-s A ⌊ b ⌋ᴿ
⌊ rbrecv A b ⌋ᴿ = rrecv-s A ⌊ b ⌋ᴿ
⌊ rbchoose b c ⌋ᴿ = rchoose-s ⌊ b ⌋ᴿ ⌊ c ⌋ᴿ
⌊ rbbranch b c ⌋ᴿ = rbranch-s ⌊ b ⌋ᴿ ⌊ c ⌋ᴿ
⌊ rbmu x b ⌋ᴿ = rmu-s x ⌊ b ⌋ᴿ
⌊ rbvar x ⌋ᴿ = rvar-s x

rbin-dual : RBin → RBin
rbin-dual rbend = rbend
rbin-dual (rbsend A b) = rbrecv A (rbin-dual b)
rbin-dual (rbrecv A b) = rbsend A (rbin-dual b)
rbin-dual (rbchoose b c) = rbbranch (rbin-dual b) (rbin-dual c)
rbin-dual (rbbranch b c) = rbchoose (rbin-dual b) (rbin-dual c)
rbin-dual (rbmu x b) = rbmu x (rbin-dual b)
rbin-dual (rbvar x) = rbvar x

⌊-dual⌋ᴿ : ∀ b → ⌊ rbin-dual b ⌋ᴿ ≡ dualRS ⌊ b ⌋ᴿ
⌊-dual⌋ᴿ rbend = refl
⌊-dual⌋ᴿ (rbsend A b) = cong (rrecv-s A) (⌊-dual⌋ᴿ b)
⌊-dual⌋ᴿ (rbrecv A b) = cong (rsend-s A) (⌊-dual⌋ᴿ b)
⌊-dual⌋ᴿ (rbchoose b c) = cong₂ rbranch-s (⌊-dual⌋ᴿ b) (⌊-dual⌋ᴿ c)
⌊-dual⌋ᴿ (rbbranch b c) = cong₂ rchoose-s (⌊-dual⌋ᴿ b) (⌊-dual⌋ᴿ c)
⌊-dual⌋ᴿ (rbmu x b) = cong (rmu-s x) (⌊-dual⌋ᴿ b)
⌊-dual⌋ᴿ (rbvar _) = refl

rbsend-inj : ∀ {A b B c} → rbsend A b ≡ rbsend B c → A ≡ B × b ≡ c
rbsend-inj refl = refl , refl

rbrecv-inj : ∀ {A b B c} → rbrecv A b ≡ rbrecv B c → A ≡ B × b ≡ c
rbrecv-inj refl = refl , refl

rbchoose-inj : ∀ {b c d e} → rbchoose b c ≡ rbchoose d e → b ≡ d × c ≡ e
rbchoose-inj refl = refl , refl

rbbranch-inj : ∀ {b c d e} → rbbranch b c ≡ rbbranch d e → b ≡ d × c ≡ e
rbbranch-inj refl = refl , refl

rbmu-inj : ∀ {x b y c} → rbmu x b ≡ rbmu y c → x ≡ y × b ≡ c
rbmu-inj refl = refl , refl

rbvar-inj : ∀ {x y} → rbvar x ≡ rbvar y → x ≡ y
rbvar-inj refl = refl

rbin-eq : (b c : RBin) → DecEq (b ≡ c)
rbin-eq rbend rbend = yes′ refl
rbin-eq rbend (rbsend _ _) = no′ (λ ())
rbin-eq rbend (rbrecv _ _) = no′ (λ ())
rbin-eq rbend (rbchoose _ _) = no′ (λ ())
rbin-eq rbend (rbbranch _ _) = no′ (λ ())
rbin-eq rbend (rbmu _ _) = no′ (λ ())
rbin-eq rbend (rbvar _) = no′ (λ ())
rbin-eq (rbsend _ _) rbend = no′ (λ ())
rbin-eq (rbsend A b) (rbsend B c) with ty≟ A B | rbin-eq b c
... | no ¬e | _ = no′ (λ q → ¬e (proj₁ (rbsend-inj q)))
... | yes _ | no′ ¬e = no′ (λ q → ¬e (proj₂ (rbsend-inj q)))
... | yes eA | yes′ eb = yes′ (cong₂ rbsend eA eb)
rbin-eq (rbsend _ _) (rbrecv _ _) = no′ (λ ())
rbin-eq (rbsend _ _) (rbchoose _ _) = no′ (λ ())
rbin-eq (rbsend _ _) (rbbranch _ _) = no′ (λ ())
rbin-eq (rbsend _ _) (rbmu _ _) = no′ (λ ())
rbin-eq (rbsend _ _) (rbvar _) = no′ (λ ())
rbin-eq (rbrecv _ _) rbend = no′ (λ ())
rbin-eq (rbrecv _ _) (rbsend _ _) = no′ (λ ())
rbin-eq (rbrecv A b) (rbrecv B c) with ty≟ A B | rbin-eq b c
... | no ¬e | _ = no′ (λ q → ¬e (proj₁ (rbrecv-inj q)))
... | yes _ | no′ ¬e = no′ (λ q → ¬e (proj₂ (rbrecv-inj q)))
... | yes eA | yes′ eb = yes′ (cong₂ rbrecv eA eb)
rbin-eq (rbrecv _ _) (rbchoose _ _) = no′ (λ ())
rbin-eq (rbrecv _ _) (rbbranch _ _) = no′ (λ ())
rbin-eq (rbrecv _ _) (rbmu _ _) = no′ (λ ())
rbin-eq (rbrecv _ _) (rbvar _) = no′ (λ ())
rbin-eq (rbchoose _ _) rbend = no′ (λ ())
rbin-eq (rbchoose _ _) (rbsend _ _) = no′ (λ ())
rbin-eq (rbchoose _ _) (rbrecv _ _) = no′ (λ ())
rbin-eq (rbchoose b c) (rbchoose d e) with rbin-eq b d | rbin-eq c e
... | no′ ¬e | _ = no′ (λ q → ¬e (proj₁ (rbchoose-inj q)))
... | yes′ _ | no′ ¬e = no′ (λ q → ¬e (proj₂ (rbchoose-inj q)))
... | yes′ eb | yes′ ec = yes′ (cong₂ rbchoose eb ec)
rbin-eq (rbchoose _ _) (rbbranch _ _) = no′ (λ ())
rbin-eq (rbchoose _ _) (rbmu _ _) = no′ (λ ())
rbin-eq (rbchoose _ _) (rbvar _) = no′ (λ ())
rbin-eq (rbbranch _ _) rbend = no′ (λ ())
rbin-eq (rbbranch _ _) (rbsend _ _) = no′ (λ ())
rbin-eq (rbbranch _ _) (rbrecv _ _) = no′ (λ ())
rbin-eq (rbbranch _ _) (rbchoose _ _) = no′ (λ ())
rbin-eq (rbbranch b c) (rbbranch d e) with rbin-eq b d | rbin-eq c e
... | no′ ¬e | _ = no′ (λ q → ¬e (proj₁ (rbbranch-inj q)))
... | yes′ _ | no′ ¬e = no′ (λ q → ¬e (proj₂ (rbbranch-inj q)))
... | yes′ eb | yes′ ec = yes′ (cong₂ rbbranch eb ec)
rbin-eq (rbbranch _ _) (rbmu _ _) = no′ (λ ())
rbin-eq (rbbranch _ _) (rbvar _) = no′ (λ ())
rbin-eq (rbmu _ _) rbend = no′ (λ ())
rbin-eq (rbmu _ _) (rbsend _ _) = no′ (λ ())
rbin-eq (rbmu _ _) (rbrecv _ _) = no′ (λ ())
rbin-eq (rbmu _ _) (rbchoose _ _) = no′ (λ ())
rbin-eq (rbmu _ _) (rbbranch _ _) = no′ (λ ())
rbin-eq (rbmu x b) (rbmu y c) with x ≟ y | rbin-eq b c
... | no ¬e | _ = no′ (λ q → ¬e (proj₁ (rbmu-inj q)))
... | yes _ | no′ ¬e = no′ (λ q → ¬e (proj₂ (rbmu-inj q)))
... | yes ex | yes′ eb = yes′ (cong₂ rbmu ex eb)
rbin-eq (rbmu _ _) (rbvar _) = no′ (λ ())
rbin-eq (rbvar _) rbend = no′ (λ ())
rbin-eq (rbvar _) (rbsend _ _) = no′ (λ ())
rbin-eq (rbvar _) (rbrecv _ _) = no′ (λ ())
rbin-eq (rbvar _) (rbchoose _ _) = no′ (λ ())
rbin-eq (rbvar _) (rbbranch _ _) = no′ (λ ())
rbin-eq (rbvar _) (rbmu _ _) = no′ (λ ())
rbin-eq (rbvar x) (rbvar y) with x ≟ y
... | yes ex = yes′ (cong rbvar ex)
... | no ¬e = no′ (λ q → ¬e (rbvar-inj q))

rbin-eq-refl : ∀ b → ok (rbin-eq b b) ≡ true
rbin-eq-refl b with rbin-eq b b
... | yes′ _ = refl
... | no′ ¬e = ⊥-elim (¬e refl)

------------------------------------------------------------------------
-- Binary projection and pairwise duality on `RGType`.
------------------------------------------------------------------------

isVarB : String → RBin → Bool
isVarB x (rbvar y) = dec (x ≟ y)
isVarB _ _ = false

mentionsB : String → RBin → Bool
mentionsB _ rbend = false
mentionsB x (rbsend _ b) = mentionsB x b
mentionsB x (rbrecv _ b) = mentionsB x b
mentionsB x (rbchoose b c) = mentionsB x b ∨ mentionsB x c
mentionsB x (rbbranch b c) = mentionsB x b ∨ mentionsB x c
mentionsB x (rbmu y b) = if dec (x ≟ y) then false else mentionsB x b
mentionsB x (rbvar y) = dec (x ≟ y)

make-bmu : String → RBin → RBin
make-bmu x b =
  if isVarB x b then rbend
  else if mentionsB x b then rbmu x b
  else b

isVarB-dual : ∀ x b → isVarB x (rbin-dual b) ≡ isVarB x b
isVarB-dual _ rbend = refl
isVarB-dual _ (rbsend _ _) = refl
isVarB-dual _ (rbrecv _ _) = refl
isVarB-dual _ (rbchoose _ _) = refl
isVarB-dual _ (rbbranch _ _) = refl
isVarB-dual _ (rbmu _ _) = refl
isVarB-dual _ (rbvar _) = refl

mentionsB-dual : ∀ x b → mentionsB x (rbin-dual b) ≡ mentionsB x b
mentionsB-dual _ rbend = refl
mentionsB-dual x (rbsend _ b) = mentionsB-dual x b
mentionsB-dual x (rbrecv _ b) = mentionsB-dual x b
mentionsB-dual x (rbchoose b c) = cong₂ _∨_ (mentionsB-dual x b) (mentionsB-dual x c)
mentionsB-dual x (rbbranch b c) = cong₂ _∨_ (mentionsB-dual x b) (mentionsB-dual x c)
mentionsB-dual x (rbmu y b) with x ≟ y
... | yes _ = refl
... | no _ = mentionsB-dual x b
mentionsB-dual _ (rbvar _) = refl

make-bmu-dual : ∀ x b → rbin-dual (make-bmu x b) ≡ make-bmu x (rbin-dual b)
make-bmu-dual x b rewrite isVarB-dual x b | mentionsB-dual x b with isVarB x b
... | true = refl
... | false with mentionsB x b
... | true = refl
... | false = refl

rmmap : (RBin → RBin) → Maybe RBin → Maybe RBin
rmmap _ nothing = nothing
rmmap f (just b) = just (f b)

project-endR : {r s : Role} → DecEq (r ≡ s) → Maybe RBin
project-endR d = if ok d then nothing else just rbend

project-varR : String → {r s : Role} → DecEq (r ≡ s) → Maybe RBin
project-varR x d = if ok d then nothing else just (rbvar x)

project-commR : {a b r s : Role} →
  Ty → Maybe RBin →
  DecEq (a ≡ b) → DecEq (r ≡ s) →
  DecEq (r ≡ a) → DecEq (s ≡ b) →
  DecEq (r ≡ b) → DecEq (s ≡ a) →
  Maybe RBin
project-commR A m ab rs ra sb rb sa =
  if ok ab then nothing
  else if ok rs then nothing
  else if ok ra ∧ ok sb then rmmap (rbsend A) m
  else if ok rb ∧ ok sa then rmmap (rbrecv A) m
  else m

nestcR : RBin → RBin → List RBin → RBin
nestcR b c [] = rbchoose b c
nestcR b c (d ∷ ds) = rbchoose b (nestcR c d ds)

nestbR : RBin → RBin → List RBin → RBin
nestbR b c [] = rbbranch b c
nestbR b c (d ∷ ds) = rbbranch b (nestbR c d ds)

nest-chooseR : List RBin → Maybe RBin
nest-chooseR [] = nothing
nest-chooseR (_ ∷ []) = nothing
nest-chooseR (b ∷ c ∷ ds) = just (nestcR b c ds)

nest-branchR : List RBin → Maybe RBin
nest-branchR [] = nothing
nest-branchR (_ ∷ []) = nothing
nest-branchR (b ∷ c ∷ ds) = just (nestbR b c ds)

merge-stepR : {b x : RBin} → DecEq (b ≡ x) → Maybe RBin → Maybe RBin
merge-stepR d m = if ok d then m else nothing

merge-fromR : RBin → List RBin → Maybe RBin
merge-fromR b [] = just b
merge-fromR b (x ∷ xs) = merge-stepR (rbin-eq b x) (merge-fromR b xs)

merge-allR : List RBin → Maybe RBin
merge-allR [] = nothing
merge-allR (_ ∷ []) = nothing
merge-allR (b ∷ x ∷ xs) = merge-fromR b (x ∷ xs)

project-choiceR : Part → Maybe (List RBin) → Maybe RBin
project-choiceR sameR _ = nothing
project-choiceR internal nothing = nothing
project-choiceR internal (just cs) = nest-chooseR cs
project-choiceR external nothing = nothing
project-choiceR external (just cs) = nest-branchR cs
project-choiceR merged nothing = nothing
project-choiceR merged (just cs) = merge-allR cs

rcons-m : Maybe RBin → Maybe (List RBin) → Maybe (List RBin)
rcons-m nothing _ = nothing
rcons-m (just _) nothing = nothing
rcons-m (just b) (just cs) = just (b ∷ cs)

mutual
  projectBinR : RGType → Role → Role → Maybe RBin
  projectBinR rendG r s = project-endR (role-eq r s)
  projectBinR (rvarG x) r s = project-varR x (role-eq r s)
  projectBinR (rmuG x g) r s = rmmap (make-bmu x) (projectBinR g r s)
  projectBinR (rcomm a b _ A g) r s =
    project-commR A (projectBinR g r s)
      (role-eq a b) (role-eq r s)
      (role-eq r a) (role-eq s b)
      (role-eq r b) (role-eq s a)
  projectBinR (rchoice p bs) r s =
    project-choiceR
      (parts-of (role-eq r s) (role-eq r p) (role-eq s p))
      (projectsR bs r s)

  projectsR : List (String × RGType) → Role → Role → Maybe (List RBin)
  projectsR [] _ _ = just []
  projectsR ((_ , g) ∷ bs) r s = rcons-m (projectBinR g r s) (projectsR bs r s)

eraseR : Maybe RBin → Maybe RSExp
eraseR nothing = nothing
eraseR (just b) = just ⌊ b ⌋ᴿ

projectR : RGType → Role → Role → Maybe RSExp
projectR g r s = eraseR (projectBinR g r s)

nestcR-dual : ∀ b c ds →
  rbin-dual (nestcR b c ds) ≡ nestbR (rbin-dual b) (rbin-dual c) (map rbin-dual ds)
nestcR-dual _ _ [] = refl
nestcR-dual b c (d ∷ ds) = cong (rbbranch (rbin-dual b)) (nestcR-dual c d ds)

nestbR-dual : ∀ b c ds →
  rbin-dual (nestbR b c ds) ≡ nestcR (rbin-dual b) (rbin-dual c) (map rbin-dual ds)
nestbR-dual _ _ [] = refl
nestbR-dual b c (d ∷ ds) = cong (rbchoose (rbin-dual b)) (nestbR-dual c d ds)

nest-chooseR-dual : ∀ cs n →
  nest-chooseR cs ≡ just n →
  nest-branchR (map rbin-dual cs) ≡ just (rbin-dual n)
nest-chooseR-dual [] _ ()
nest-chooseR-dual (_ ∷ []) _ ()
nest-chooseR-dual (b ∷ c ∷ ds) .(nestcR b c ds) refl =
  cong just (sym (nestcR-dual b c ds))

nest-branchR-dual : ∀ cs n →
  nest-branchR cs ≡ just n →
  nest-chooseR (map rbin-dual cs) ≡ just (rbin-dual n)
nest-branchR-dual [] _ ()
nest-branchR-dual (_ ∷ []) _ ()
nest-branchR-dual (b ∷ c ∷ ds) .(nestbR b c ds) refl =
  cong just (sym (nestbR-dual b c ds))

merge-fromR-dual : ∀ b xs d →
  merge-fromR b xs ≡ just d →
  merge-fromR (rbin-dual b) (map rbin-dual xs) ≡ just (rbin-dual d)
merge-fromR-dual b [] .b refl = refl
merge-fromR-dual b (x ∷ xs) d eq with rbin-eq b x
... | no′ _ = ⊥-elim (nothing-just eq)
... | yes′ refl rewrite rbin-eq-refl (rbin-dual b) = merge-fromR-dual b xs d eq

merge-allR-dual : ∀ cs d →
  merge-allR cs ≡ just d →
  merge-allR (map rbin-dual cs) ≡ just (rbin-dual d)
merge-allR-dual [] _ ()
merge-allR-dual (_ ∷ []) _ ()
merge-allR-dual (b ∷ x ∷ xs) d eq = merge-fromR-dual b (x ∷ xs) d eq

commR-dual : ∀ {a b r s} A (m m′ : Maybe RBin) {c} →
  (∀ d → m ≡ just d → m′ ≡ just (rbin-dual d)) →
  (ab : DecEq (a ≡ b)) (rs : DecEq (r ≡ s)) (sr : DecEq (s ≡ r))
  (ra : DecEq (r ≡ a)) (sb : DecEq (s ≡ b))
  (rb : DecEq (r ≡ b)) (sa : DecEq (s ≡ a)) →
  project-commR A m ab rs ra sb rb sa ≡ just c →
  project-commR A m′ ab sr sa rb sb ra ≡ just (rbin-dual c)
commR-dual _ _ _ _ (yes′ _) _ _ _ _ _ _ ()
commR-dual _ _ _ _ (no′ _) (yes′ _) _ _ _ _ _ ()
commR-dual _ _ _ _ (no′ _) (no′ ¬rs) (yes′ sr) _ _ _ _ _ = ⊥-elim (¬rs (sym sr))
commR-dual _ _ _ _ (no′ ¬ab) (no′ _) (no′ _) (yes′ ra) _ (yes′ rb) _ _ =
  ⊥-elim (¬ab (trans (sym ra) rb))
commR-dual _ _ _ _ (no′ ¬ab) (no′ _) (no′ _) _ (yes′ sb) _ (yes′ sa) _ =
  ⊥-elim (¬ab (trans (sym sa) sb))
commR-dual A (just d) m′ ih (no′ _) (no′ _) (no′ _) (yes′ _) (yes′ _) (no′ _) (no′ _) refl
  rewrite ih d refl = refl
commR-dual _ nothing _ _ (no′ _) (no′ _) (no′ _) (yes′ _) (yes′ _) (no′ _) (no′ _) ()
commR-dual _ m m′ ih (no′ _) (no′ _) (no′ _) (yes′ _) (no′ _) (no′ _) (yes′ _) eq = ih _ eq
commR-dual _ m m′ ih (no′ _) (no′ _) (no′ _) (yes′ _) (no′ _) (no′ _) (no′ _) eq = ih _ eq
commR-dual A (just d) m′ ih (no′ _) (no′ _) (no′ _) (no′ _) (no′ _) (yes′ _) (yes′ _) refl
  rewrite ih d refl = refl
commR-dual _ nothing _ _ (no′ _) (no′ _) (no′ _) (no′ _) (no′ _) (yes′ _) (yes′ _) ()
commR-dual _ m m′ ih (no′ _) (no′ _) (no′ _) (no′ _) (yes′ _) (yes′ _) (no′ _) eq = ih _ eq
commR-dual _ m m′ ih (no′ _) (no′ _) (no′ _) (no′ _) (no′ _) (yes′ _) (no′ _) eq = ih _ eq
commR-dual _ m m′ ih (no′ _) (no′ _) (no′ _) (no′ _) (yes′ _) (no′ _) (no′ _) eq = ih _ eq
commR-dual _ m m′ ih (no′ _) (no′ _) (no′ _) (no′ _) (no′ _) (no′ _) (yes′ _) eq = ih _ eq
commR-dual _ m m′ ih (no′ _) (no′ _) (no′ _) (no′ _) (no′ _) (no′ _) (no′ _) eq = ih _ eq

choiceR-dual : ∀ {r s p} (m m′ : Maybe (List RBin)) {c} →
  (∀ cs → m ≡ just cs → m′ ≡ just (map rbin-dual cs)) →
  (rs : DecEq (r ≡ s)) (sr : DecEq (s ≡ r))
  (rp : DecEq (r ≡ p)) (sp : DecEq (s ≡ p)) →
  project-choiceR (parts-of rs rp sp) m ≡ just c →
  project-choiceR (parts-of sr sp rp) m′ ≡ just (rbin-dual c)
choiceR-dual _ _ _ (yes′ _) _ _ _ ()
choiceR-dual _ _ _ (no′ ¬rs) (yes′ sr) _ _ _ = ⊥-elim (¬rs (sym sr))
choiceR-dual _ _ _ (no′ ¬rs) (no′ _) (yes′ rp) (yes′ sp) _ =
  ⊥-elim (¬rs (trans rp (sym sp)))
choiceR-dual nothing _ _ (no′ _) (no′ _) (yes′ _) (no′ _) ()
choiceR-dual (just cs) m′ ih (no′ _) (no′ _) (yes′ _) (no′ _) eq
  rewrite ih cs refl = nest-chooseR-dual cs _ eq
choiceR-dual nothing _ _ (no′ _) (no′ _) (no′ _) (yes′ _) ()
choiceR-dual (just cs) m′ ih (no′ _) (no′ _) (no′ _) (yes′ _) eq
  rewrite ih cs refl = nest-branchR-dual cs _ eq
choiceR-dual nothing _ _ (no′ _) (no′ _) (no′ _) (no′ _) ()
choiceR-dual (just cs) m′ ih (no′ _) (no′ _) (no′ _) (no′ _) eq
  rewrite ih cs refl = merge-allR-dual cs _ eq

mutual
  projectBinR-dual : ∀ g r s b →
    projectBinR g r s ≡ just b →
    projectBinR g s r ≡ just (rbin-dual b)
  projectBinR-dual rendG r s b eq with role-eq r s | role-eq s r
  projectBinR-dual rendG _ _ _ () | yes′ _ | _
  projectBinR-dual rendG _ _ _ _ | no′ ¬rs | yes′ sr = ⊥-elim (¬rs (sym sr))
  projectBinR-dual rendG _ _ .rbend refl | no′ _ | no′ _ = refl
  projectBinR-dual (rvarG x) r s b eq with role-eq r s | role-eq s r
  projectBinR-dual (rvarG _) _ _ _ () | yes′ _ | _
  projectBinR-dual (rvarG _) _ _ _ _ | no′ ¬rs | yes′ sr = ⊥-elim (¬rs (sym sr))
  projectBinR-dual (rvarG x) _ _ .(rbvar x) refl | no′ _ | no′ _ = refl
  projectBinR-dual (rmuG x g) r s b eq with projectBinR g r s in pg
  projectBinR-dual (rmuG _ _) _ _ _ () | nothing
  projectBinR-dual (rmuG x g) r s .(make-bmu x b1) refl | just b1
    rewrite projectBinR-dual g r s b1 pg = cong just (sym (make-bmu-dual x b1))
  projectBinR-dual (rcomm a b _ A g) r s c eq =
    commR-dual A (projectBinR g r s) (projectBinR g s r) (projectBinR-dual g r s)
      (role-eq a b) (role-eq r s) (role-eq s r)
      (role-eq r a) (role-eq s b) (role-eq r b) (role-eq s a) eq
  projectBinR-dual (rchoice p bs) r s c eq =
    choiceR-dual (projectsR bs r s) (projectsR bs s r) (projectsR-dual bs r s)
      (role-eq r s) (role-eq s r) (role-eq r p) (role-eq s p) eq

  projectsR-dual : ∀ bs r s cs →
    projectsR bs r s ≡ just cs →
    projectsR bs s r ≡ just (map rbin-dual cs)
  projectsR-dual [] _ _ .[] refl = refl
  projectsR-dual ((_ , g) ∷ bs) r s cs eq
    with projectBinR g r s in pg | projectsR bs r s in pbs
  projectsR-dual ((_ , _) ∷ _) _ _ _ () | nothing | _
  projectsR-dual ((_ , _) ∷ _) _ _ _ () | just _ | nothing
  projectsR-dual ((_ , g) ∷ bs) r s .(b ∷ ds) refl | just b | just ds
    rewrite projectBinR-dual g r s b pg | projectsR-dual bs r s ds pbs = refl

pairwise-dualR : ∀ g r s S →
  projectR g r s ≡ just S →
  projectR g s r ≡ just (dualRS S)
pairwise-dualR g r s S eq with projectBinR g r s in beq
pairwise-dualR _ _ _ _ () | nothing
pairwise-dualR g r s .(⌊ b ⌋ᴿ) refl | just b
  rewrite projectBinR-dual g r s b beq = cong just (⌊-dual⌋ᴿ b)

------------------------------------------------------------------------
-- Full local projection `localR`, restriction `restrictLR`, and
-- `restrict-agreesR`.
------------------------------------------------------------------------

data RLocal : Set where
  endL  : RLocal
  sendL : Role → String → Ty → RLocal → RLocal
  recvL : Role → String → Ty → RLocal → RLocal
  selL  : List (String × RLocal) → RLocal
  braL  : Role → List (String × RLocal) → RLocal
  muL   : String → RLocal → RLocal
  varL  : String → RLocal

isVarL : String → RLocal → Bool
isVarL x (varL y) = dec (x ≟ y)
isVarL _ _ = false

mutual
  mentionsL : String → RLocal → Bool
  mentionsL _ endL = false
  mentionsL x (sendL _ _ _ k) = mentionsL x k
  mentionsL x (recvL _ _ _ k) = mentionsL x k
  mentionsL x (selL as) = mentionsArmsL x as
  mentionsL x (braL _ as) = mentionsArmsL x as
  mentionsL x (muL y k) = if dec (x ≟ y) then false else mentionsL x k
  mentionsL x (varL y) = dec (x ≟ y)

  mentionsArmsL : String → List (String × RLocal) → Bool
  mentionsArmsL _ [] = false
  mentionsArmsL x ((_ , k) ∷ as) = mentionsL x k ∨ mentionsArmsL x as

make-lmu : String → RLocal → RLocal
make-lmu x L =
  if isVarL x L then endL
  else if mentionsL x L then muL x L
  else L

consLR : String → Maybe RLocal → Maybe (List (String × RLocal)) → Maybe (List (String × RLocal))
consLR ℓ (just L) (just as) = just ((ℓ , L) ∷ as)
consLR _ (just _) nothing = nothing
consLR _ nothing _ = nothing

local-commR : {r : Role} (a b : Role) → String → Ty →
  DecEq (a ≡ b) → DecEq (r ≡ a) → DecEq (r ≡ b) → Maybe RLocal → Maybe RLocal
local-commR _ _ _ _ (yes′ _) _ _ _ = nothing
local-commR _ b ℓ A (no′ _) (yes′ _) _ m = mapL (sendL b ℓ A) m
local-commR a _ ℓ A (no′ _) (no′ _) (yes′ _) m = mapL (recvL a ℓ A) m
local-commR _ _ _ _ (no′ _) (no′ _) (no′ _) m = m

local-choiceR : {r : Role} (p : Role) → DecEq (r ≡ p) →
  Maybe (List (String × RLocal)) → Maybe RLocal
local-choiceR _ (yes′ _) m = bind m (λ as → mapL selL (two as))
local-choiceR p (no′ _) m = bind m (λ as → mapL (braL p) (two as))

mutual
  localR : RGType → Role → Maybe RLocal
  localR rendG _ = just endL
  localR (rvarG x) _ = just (varL x)
  localR (rmuG x g) r = mapL (make-lmu x) (localR g r)
  localR (rcomm a b ℓ A g) r =
    local-commR a b ℓ A (role-eq a b) (role-eq r a) (role-eq r b) (localR g r)
  localR (rchoice p bs) r = local-choiceR p (role-eq r p) (localsR bs r)

  localsR : List (String × RGType) → Role → Maybe (List (String × RLocal))
  localsR [] _ = just []
  localsR ((ℓ , g) ∷ bs) r = consLR ℓ (localR g r) (localsR bs r)

mutual
  restrictsLR : List (String × RLocal) → Role → Maybe (List RBin)
  restrictsLR [] _ = just []
  restrictsLR ((_ , L) ∷ as) s = rcons-m (restrictLR L s) (restrictsLR as s)

  restrictLR : RLocal → Role → Maybe RBin
  restrictLR endL _ = just rbend
  restrictLR (varL x) _ = just (rbvar x)
  restrictLR (muL x k) s = rmmap (make-bmu x) (restrictLR k s)
  restrictLR (sendL q _ A k) s with role-eq s q
  ... | yes′ _ = rmmap (rbsend A) (restrictLR k s)
  ... | no′ _ = restrictLR k s
  restrictLR (recvL q _ A k) s with role-eq s q
  ... | yes′ _ = rmmap (rbrecv A) (restrictLR k s)
  ... | no′ _ = restrictLR k s
  restrictLR (selL as) s = project-choiceR internal (restrictsLR as s)
  restrictLR (braL q as) s with role-eq s q
  ... | yes′ _ = project-choiceR external (restrictsLR as s)
  ... | no′ _ = project-choiceR merged (restrictsLR as s)

data AllNoVarB (x : String) : List RBin → Set where
  anv-nil  : AllNoVarB x []
  anv-cons : ∀ {b bs} → mentionsB x b ≡ false → AllNoVarB x bs → AllNoVarB x (b ∷ bs)

nestcR-anv : ∀ x b c ds → AllNoVarB x (b ∷ c ∷ ds) → mentionsB x (nestcR b c ds) ≡ false
nestcR-anv _ _ _ [] (anv-cons mb (anv-cons mc anv-nil)) rewrite mb | mc = refl
nestcR-anv x b c (d ∷ ds) (anv-cons mb rest@(anv-cons _ (anv-cons _ _)))
  rewrite mb | nestcR-anv x c d ds rest = refl

nestbR-anv : ∀ x b c ds → AllNoVarB x (b ∷ c ∷ ds) → mentionsB x (nestbR b c ds) ≡ false
nestbR-anv _ _ _ [] (anv-cons mb (anv-cons mc anv-nil)) rewrite mb | mc = refl
nestbR-anv x b c (d ∷ ds) (anv-cons mb rest@(anv-cons _ (anv-cons _ _)))
  rewrite mb | nestbR-anv x c d ds rest = refl

merge-fromR-anv : ∀ x b xs d → mentionsB x b ≡ false → merge-fromR b xs ≡ just d → mentionsB x d ≡ false
merge-fromR-anv _ _ [] _ mb refl = mb
merge-fromR-anv x b (y ∷ xs) d mb eq with rbin-eq b y
... | no′ _ = ⊥-elim (nothing-just eq)
... | yes′ _ = merge-fromR-anv x b xs d mb eq

choiceR-anv : ∀ x k cs b → AllNoVarB x cs → project-choiceR k (just cs) ≡ just b → mentionsB x b ≡ false
choiceR-anv _ sameR _ _ _ ()
choiceR-anv _ internal [] _ _ ()
choiceR-anv _ internal (_ ∷ []) _ _ ()
choiceR-anv x internal (b1 ∷ b2 ∷ ds) _ anv refl = nestcR-anv x b1 b2 ds anv
choiceR-anv _ external [] _ _ ()
choiceR-anv _ external (_ ∷ []) _ _ ()
choiceR-anv x external (b1 ∷ b2 ∷ ds) _ anv refl = nestbR-anv x b1 b2 ds anv
choiceR-anv _ merged [] _ _ ()
choiceR-anv _ merged (_ ∷ []) _ _ ()
choiceR-anv x merged (b1 ∷ b2 ∷ ds) d (anv-cons mb1 _) eq = merge-fromR-anv x b1 (b2 ∷ ds) d mb1 eq

no-mention-not-var : ∀ x b → mentionsB x b ≡ false → isVarB x b ≡ false
no-mention-not-var _ rbend _ = refl
no-mention-not-var _ (rbsend _ _) _ = refl
no-mention-not-var _ (rbrecv _ _) _ = refl
no-mention-not-var _ (rbchoose _ _) _ = refl
no-mention-not-var _ (rbbranch _ _) _ = refl
no-mention-not-var _ (rbmu _ _) _ = refl
no-mention-not-var _ (rbvar _) eq = eq

make-bmu-unused : ∀ x b → mentionsB x b ≡ false → make-bmu x b ≡ b
make-bmu-unused x b eq rewrite no-mention-not-var x b eq | eq = refl

make-bmu-same : ∀ x → make-bmu x (rbvar x) ≡ rbend
make-bmu-same x with x ≟ x
... | yes _ = refl
... | no ¬e = ⊥-elim (¬e refl)

mentionsB-make-same : ∀ x b → mentionsB x (make-bmu x b) ≡ false
mentionsB-make-same x b with isVarB x b
... | true = refl
... | false with mentionsB x b in mb
... | false = mb
... | true with x ≟ x
...   | yes _ = refl
...   | no ¬e = ⊥-elim (¬e refl)

mentionsB-make-other : ∀ x y b → ¬ (x ≡ y) → mentionsB x b ≡ false →
  mentionsB x (make-bmu y b) ≡ false
mentionsB-make-other x y b ¬xy mb with isVarB y b
... | true = refl
... | false with mentionsB y b
... | false = mb
... | true with x ≟ y
...   | yes ex = ⊥-elim (¬xy ex)
...   | no _ = mb

mutual
  restrict-no-var : ∀ x L s b →
    mentionsL x L ≡ false →
    restrictLR L s ≡ just b →
    mentionsB x b ≡ false
  restrict-no-var _ endL _ .rbend _ refl = refl
  restrict-no-var _ (varL _) _ .(rbvar _) mL refl = mL
  restrict-no-var x (muL y k) s b mL eq with restrictLR k s in rk
  restrict-no-var _ (muL _ _) _ _ _ () | nothing
  restrict-no-var x (muL y k) s .(make-bmu y b1) mL refl | just b1 with x ≟ y
  ... | yes refl = mentionsB-make-same x b1
  ... | no ¬xy = mentionsB-make-other x y b1 ¬xy (restrict-no-var x k s b1 mL rk)
  restrict-no-var x (sendL q _ A k) s b mL eq with role-eq s q
  ... | no′ _ = restrict-no-var x k s b mL eq
  ... | yes′ _ with restrictLR k s in rk
  restrict-no-var _ (sendL _ _ _ _) _ _ _ () | yes′ _ | nothing
  restrict-no-var x (sendL _ _ A k) s .(rbsend A b1) mL refl | yes′ _ | just b1 =
    restrict-no-var x k s b1 mL rk
  restrict-no-var x (recvL q _ A k) s b mL eq with role-eq s q
  ... | no′ _ = restrict-no-var x k s b mL eq
  ... | yes′ _ with restrictLR k s in rk
  restrict-no-var _ (recvL _ _ _ _) _ _ _ () | yes′ _ | nothing
  restrict-no-var x (recvL _ _ A k) s .(rbrecv A b1) mL refl | yes′ _ | just b1 =
    restrict-no-var x k s b1 mL rk
  restrict-no-var x (selL as) s b mL eq with restrictsLR as s in ras
  ... | nothing = ⊥-elim (nothing-just eq)
  ... | just cs = choiceR-anv x internal cs b (restricts-no-var x as s cs mL ras) eq
  restrict-no-var x (braL q as) s b mL eq with role-eq s q
  ... | yes′ _ with restrictsLR as s in ras
  ...   | nothing = ⊥-elim (nothing-just eq)
  ...   | just cs = choiceR-anv x external cs b (restricts-no-var x as s cs mL ras) eq
  restrict-no-var x (braL q as) s b mL eq | no′ _ with restrictsLR as s in ras
  ...   | nothing = ⊥-elim (nothing-just eq)
  ...   | just cs = choiceR-anv x merged cs b (restricts-no-var x as s cs mL ras) eq

  restricts-no-var : ∀ x as s cs →
    mentionsArmsL x as ≡ false →
    restrictsLR as s ≡ just cs →
    AllNoVarB x cs
  restricts-no-var _ [] _ .[] _ refl = anv-nil
  restricts-no-var x ((_ , L) ∷ as) s cs mA eq
    with restrictLR L s in rL | restrictsLR as s in rAs
  restricts-no-var _ ((_ , _) ∷ _) _ _ _ () | nothing | _
  restricts-no-var _ ((_ , _) ∷ _) _ _ _ () | just _ | nothing
  restricts-no-var x ((_ , L) ∷ as) s .(b ∷ ds) mA refl | just b | just ds =
    let mL , mRest = ∨-false (mentionsL x L) (mentionsArmsL x as) mA
    in anv-cons (restrict-no-var x L s b mL rL) (restricts-no-var x as s ds mRest rAs)

isVarL-eq : ∀ x L → isVarL x L ≡ true → L ≡ varL x
isVarL-eq x (varL y) eq with x ≟ y
... | yes refl = refl
... | no _ = ⊥-elim (false≢true eq)
isVarL-eq _ endL ()
isVarL-eq _ (sendL _ _ _ _) ()
isVarL-eq _ (recvL _ _ _ _) ()
isVarL-eq _ (selL _) ()
isVarL-eq _ (braL _ _) ()
isVarL-eq _ (muL _ _) ()

restrict-make-lmu : ∀ x L s →
  restrictLR (make-lmu x L) s ≡ rmmap (make-bmu x) (restrictLR L s)
restrict-make-lmu x L s with isVarL x L in iv
... | true rewrite isVarL-eq x L iv | make-bmu-same x = refl
... | false with mentionsL x L in mL
... | true = refl
... | false with restrictLR L s in rL
...   | nothing = refl
...   | just b = cong just (sym (make-bmu-unused x b (restrict-no-var x L s b mL rL)))

bind-mapLR : {A B C : Set} (f : A → B) (h : B → Maybe C) (m : Maybe A) →
  bind (mapL f m) h ≡ bind m (λ x → h (f x))
bind-mapLR _ _ nothing = refl
bind-mapLR _ _ (just _) = refl

bind-rmmap : (f : RBin → RBin) (h : RLocal → Maybe RBin) (m : Maybe RLocal) →
  bind m (λ L → rmmap f (h L)) ≡ rmmap f (bind m h)
bind-rmmap _ _ nothing = refl
bind-rmmap _ h (just L) with h L
... | just _ = refl
... | nothing = refl

bind-extR : {A B : Set} {f g : A → Maybe B} (m : Maybe A) →
  (∀ x → f x ≡ g x) → bind m f ≡ bind m g
bind-extR nothing _ = refl
bind-extR (just x) e = e x

cons-bindR : ∀ ℓ (m : Maybe RLocal) (ms : Maybe (List (String × RLocal))) {s} →
  bind (consLR ℓ m ms) (λ as → restrictsLR as s) ≡
  rcons-m (bind m (λ L → restrictLR L s)) (bind ms (λ as → restrictsLR as s))
cons-bindR _ nothing _ = refl
cons-bindR _ (just L) nothing {s} with restrictLR L s
... | just _ = refl
... | nothing = refl
cons-bindR _ (just _) (just _) = refl

short-partR : ∀ (k : Part) (as : List (String × RLocal)) s →
  two as ≡ nothing → project-choiceR k (restrictsLR as s) ≡ nothing
short-partR k [] _ refl with k
... | internal = refl
... | external = refl
... | merged = refl
... | sameR = refl
short-partR k ((_ , L) ∷ []) s refl with restrictLR L s | k
... | just _ | internal = refl
... | just _ | external = refl
... | just _ | merged = refl
... | just _ | sameR = refl
... | nothing | internal = refl
... | nothing | external = refl
... | nothing | merged = refl
... | nothing | sameR = refl
short-partR _ (_ ∷ _ ∷ _) _ ()

send-hitR : (b : Role) (ℓ : String) (A : Ty) (L : RLocal) (s : Role) → s ≡ b →
  restrictLR (sendL b ℓ A L) s ≡ rmmap (rbsend A) (restrictLR L s)
send-hitR b _ _ _ s refl with role-eq s b
... | yes′ _ = refl
... | no′ ¬e = ⊥-elim (¬e refl)

send-missR : (b : Role) (ℓ : String) (A : Ty) (L : RLocal) (s : Role) → ¬ (s ≡ b) →
  restrictLR (sendL b ℓ A L) s ≡ restrictLR L s
send-missR b _ _ _ s ¬e with role-eq s b
... | yes′ eq = ⊥-elim (¬e eq)
... | no′ _ = refl

recv-hitR : (a : Role) (ℓ : String) (A : Ty) (L : RLocal) (s : Role) → s ≡ a →
  restrictLR (recvL a ℓ A L) s ≡ rmmap (rbrecv A) (restrictLR L s)
recv-hitR a _ _ _ s refl with role-eq s a
... | yes′ _ = refl
... | no′ ¬e = ⊥-elim (¬e refl)

recv-missR : (a : Role) (ℓ : String) (A : Ty) (L : RLocal) (s : Role) → ¬ (s ≡ a) →
  restrictLR (recvL a ℓ A L) s ≡ restrictLR L s
recv-missR a _ _ _ s ¬e with role-eq s a
... | yes′ eq = ⊥-elim (¬e eq)
... | no′ _ = refl

comm-agreesR : ∀ a b ℓ A (m : Maybe RLocal) (pm : Maybe RBin) {r s} →
  bind m (λ L → restrictLR L s) ≡ pm →
  (ab : DecEq (a ≡ b)) (rs : DecEq (r ≡ s))
  (ra : DecEq (r ≡ a)) (sb : DecEq (s ≡ b))
  (rb : DecEq (r ≡ b)) (sa : DecEq (s ≡ a)) →
  ¬ (r ≡ s) →
  bind (local-commR a b ℓ A ab ra rb m) (λ L → restrictLR L s) ≡
  project-commR A pm ab rs ra sb rb sa
comm-agreesR _ _ _ _ _ _ _ (yes′ _) _ _ _ _ _ _ = refl
comm-agreesR _ _ _ _ _ _ _ (no′ _) (yes′ eq) _ _ _ _ ¬rs = ⊥-elim (¬rs eq)
comm-agreesR _ _ _ _ _ _ _ (no′ ¬ab) (no′ _) (yes′ ra) _ (yes′ rb) _ _ =
  ⊥-elim (¬ab (trans (sym ra) rb))
comm-agreesR _ b ℓ A m _ {s = s} ih (no′ _) (no′ _) (yes′ _) (yes′ sb) (no′ _) _ _ =
  trans (bind-mapLR (sendL b ℓ A) (λ L → restrictLR L s) m)
    (trans (bind-extR m (λ L → send-hitR b ℓ A L s sb))
      (trans (bind-rmmap (rbsend A) (λ L → restrictLR L s) m)
        (cong (rmmap (rbsend A)) ih)))
comm-agreesR _ b ℓ A m _ {s = s} ih (no′ _) (no′ _) (yes′ _) (no′ ¬sb) (no′ _) _ _ =
  trans (bind-mapLR (sendL b ℓ A) (λ L → restrictLR L s) m)
    (trans (bind-extR m (λ L → send-missR b ℓ A L s ¬sb)) ih)
comm-agreesR a _ ℓ A m _ {s = s} ih (no′ _) (no′ _) (no′ _) _ (yes′ _) (yes′ sa) _ =
  trans (bind-mapLR (recvL a ℓ A) (λ L → restrictLR L s) m)
    (trans (bind-extR m (λ L → recv-hitR a ℓ A L s sa))
      (trans (bind-rmmap (rbrecv A) (λ L → restrictLR L s) m)
        (cong (rmmap (rbrecv A)) ih)))
comm-agreesR a _ ℓ A m _ {s = s} ih (no′ _) (no′ _) (no′ _) _ (yes′ _) (no′ ¬sa) _ =
  trans (bind-mapLR (recvL a ℓ A) (λ L → restrictLR L s) m)
    (trans (bind-extR m (λ L → recv-missR a ℓ A L s ¬sa)) ih)
comm-agreesR _ _ _ _ _ _ ih (no′ _) (no′ _) (no′ _) _ (no′ _) _ _ = ih

bra-hitR : ∀ s as →
  restrictLR (braL s as) s ≡ project-choiceR external (restrictsLR as s)
bra-hitR s _ with role-eq s s
... | yes′ _ = refl
... | no′ ¬e = ⊥-elim (¬e refl)

bra-missR : ∀ {q s} → ¬ (s ≡ q) → ∀ as →
  restrictLR (braL q as) s ≡ project-choiceR merged (restrictsLR as s)
bra-missR {q} {s} ¬e _ with role-eq s q
... | yes′ eq = ⊥-elim (¬e eq)
... | no′ _ = refl

choice-agreesR : ∀ p {r s} (m : Maybe (List (String × RLocal))) → ¬ (r ≡ s) →
  bind (local-choiceR p (role-eq r p) m) (λ L → restrictLR L s) ≡
  project-choiceR (parts-of (role-eq r s) (role-eq r p) (role-eq s p))
    (bind m (λ as → restrictsLR as s))
choice-agreesR p {r} {s} m ¬rs with role-eq r s | role-eq r p | role-eq s p
choice-agreesR _ _ ¬rs | yes′ eq | _ | _ = ⊥-elim (¬rs eq)
choice-agreesR _ nothing _ | no′ _ | yes′ _ | _ = refl
choice-agreesR _ (just []) _ | no′ _ | yes′ _ | _ = refl
choice-agreesR _ {s = s} (just as@(_ ∷ [])) _ | no′ _ | yes′ _ | _ =
  sym (short-partR internal as s refl)
choice-agreesR _ (just (_ ∷ _ ∷ _)) _ | no′ _ | yes′ _ | _ = refl
choice-agreesR _ nothing _ | no′ _ | no′ _ | yes′ _ = refl
choice-agreesR _ (just []) _ | no′ _ | no′ _ | yes′ refl = refl
choice-agreesR _ {s = s} (just as@(_ ∷ [])) _ | no′ _ | no′ _ | yes′ refl =
  sym (short-partR external as s refl)
choice-agreesR _ {s = s} (just as@(_ ∷ _ ∷ _)) _ | no′ _ | no′ _ | yes′ refl =
  bra-hitR s as
choice-agreesR _ nothing _ | no′ _ | no′ _ | no′ _ = refl
choice-agreesR _ (just []) _ | no′ _ | no′ _ | no′ _ = refl
choice-agreesR _ {s = s} (just as@(_ ∷ [])) _ | no′ _ | no′ _ | no′ _ =
  sym (short-partR merged as s refl)
choice-agreesR _ {s = s} (just as@(_ ∷ _ ∷ _)) _ | no′ _ | no′ _ | no′ ¬sp =
  bra-missR ¬sp as

mutual
  restrict-agreesR : ∀ g r s → ¬ (r ≡ s) →
    bind (localR g r) (λ L → restrictLR L s) ≡ projectBinR g r s
  restrict-agreesR rendG r s ¬rs with role-eq r s
  ... | yes′ eq = ⊥-elim (¬rs eq)
  ... | no′ _ = refl
  restrict-agreesR (rvarG _) r s ¬rs with role-eq r s
  ... | yes′ eq = ⊥-elim (¬rs eq)
  ... | no′ _ = refl
  restrict-agreesR (rmuG x g) r s ¬rs =
    trans (bind-mapLR (make-lmu x) (λ L → restrictLR L s) (localR g r))
      (trans (bind-extR (localR g r) (λ L → restrict-make-lmu x L s))
        (trans (bind-rmmap (make-bmu x) (λ L → restrictLR L s) (localR g r))
          (cong (rmmap (make-bmu x)) (restrict-agreesR g r s ¬rs))))
  restrict-agreesR (rcomm a b ℓ A g) r s ¬rs =
    comm-agreesR a b ℓ A (localR g r) (projectBinR g r s) (restrict-agreesR g r s ¬rs)
      (role-eq a b) (role-eq r s) (role-eq r a) (role-eq s b)
      (role-eq r b) (role-eq s a) ¬rs
  restrict-agreesR (rchoice p bs) r s ¬rs =
    trans (choice-agreesR p (localsR bs r) ¬rs)
      (cong (project-choiceR (parts-of (role-eq r s) (role-eq r p) (role-eq s p)))
        (restricts-agreeR bs r s ¬rs))

  restricts-agreeR : ∀ bs r s → ¬ (r ≡ s) →
    bind (localsR bs r) (λ as → restrictsLR as s) ≡ projectsR bs r s
  restricts-agreeR [] _ _ _ = refl
  restricts-agreeR ((ℓ , g) ∷ bs) r s ¬rs =
    trans (cons-bindR ℓ (localR g r) (localsR bs r))
      (cong₂ rcons-m (restrict-agreesR g r s ¬rs) (restricts-agreeR bs r s ¬rs))

------------------------------------------------------------------------
-- Substitution on `RGType`, `RBin`, and `RLocal`, and commutation with
-- `projectBinR` and `localR` when the replacement is closed.
------------------------------------------------------------------------

mutual
  substG : String → RGType → RGType → RGType
  substG _ _ rendG = rendG
  substG x h (rvarG y) with x ≟ y
  ... | yes _ = h
  ... | no _ = rvarG y
  substG x h (rmuG y g) with x ≟ y
  ... | yes _ = rmuG y g
  ... | no _ = rmuG y (substG x h g)
  substG x h (rcomm a b ℓ A g) = rcomm a b ℓ A (substG x h g)
  substG x h (rchoice p bs) = rchoice p (substBs x h bs)

  substBs : String → RGType → List (String × RGType) → List (String × RGType)
  substBs _ _ [] = []
  substBs x h ((ℓ , g) ∷ bs) = (ℓ , substG x h g) ∷ substBs x h bs

substB : String → RBin → RBin → RBin
substB _ _ rbend = rbend
substB x c (rbvar y) with x ≟ y
... | yes _ = c
... | no _ = rbvar y
substB x c (rbmu y b) with x ≟ y
... | yes _ = rbmu y b
... | no _ = rbmu y (substB x c b)
substB x c (rbsend A b) = rbsend A (substB x c b)
substB x c (rbrecv A b) = rbrecv A (substB x c b)
substB x c (rbchoose b d) = rbchoose (substB x c b) (substB x c d)
substB x c (rbbranch b d) = rbbranch (substB x c b) (substB x c d)

mutual
  substL : String → RLocal → RLocal → RLocal
  substL _ _ endL = endL
  substL x h (varL y) with x ≟ y
  ... | yes _ = h
  ... | no _ = varL y
  substL x h (muL y k) with x ≟ y
  ... | yes _ = muL y k
  ... | no _ = muL y (substL x h k)
  substL x h (sendL q ℓ A k) = sendL q ℓ A (substL x h k)
  substL x h (recvL q ℓ A k) = recvL q ℓ A (substL x h k)
  substL x h (selL as) = selL (substArmsL x h as)
  substL x h (braL q as) = braL q (substArmsL x h as)

  substArmsL : String → RLocal → List (String × RLocal) → List (String × RLocal)
  substArmsL _ _ [] = []
  substArmsL x h ((ℓ , k) ∷ as) = (ℓ , substL x h k) ∷ substArmsL x h as

mutual
  mentionsG : String → RGType → Bool
  mentionsG _ rendG = false
  mentionsG x (rvarG y) = dec (x ≟ y)
  mentionsG x (rmuG y g) = if dec (x ≟ y) then false else mentionsG x g
  mentionsG x (rcomm _ _ _ _ g) = mentionsG x g
  mentionsG x (rchoice _ bs) = mentionsBs x bs

  mentionsBs : String → List (String × RGType) → Bool
  mentionsBs _ [] = false
  mentionsBs x ((_ , g) ∷ bs) = mentionsG x g ∨ mentionsBs x bs

ClosedG : RGType → Set
ClosedG h = ∀ z → mentionsG z h ≡ false

ClosedB : RBin → Set
ClosedB c = ∀ z → mentionsB z c ≡ false

ClosedL : RLocal → Set
ClosedL L = ∀ z → mentionsL z L ≡ false

substB-unused : ∀ x c b → mentionsB x b ≡ false → substB x c b ≡ b
substB-unused _ _ rbend _ = refl
substB-unused x c (rbvar y) eq with x ≟ y
... | yes _ = ⊥-elim (true≢false eq)
... | no _ = refl
substB-unused x c (rbmu y b) eq with x ≟ y
... | yes _ = refl
... | no _ = cong (rbmu y) (substB-unused x c b eq)
substB-unused x c (rbsend A b) eq = cong (rbsend A) (substB-unused x c b eq)
substB-unused x c (rbrecv A b) eq = cong (rbrecv A) (substB-unused x c b eq)
substB-unused x c (rbchoose b d) eq =
  let mb , md = ∨-false (mentionsB x b) (mentionsB x d) eq
  in cong₂ rbchoose (substB-unused x c b mb) (substB-unused x c d md)
substB-unused x c (rbbranch b d) eq =
  let mb , md = ∨-false (mentionsB x b) (mentionsB x d) eq
  in cong₂ rbbranch (substB-unused x c b mb) (substB-unused x c d md)

mutual
  substL-unused : ∀ x h L → mentionsL x L ≡ false → substL x h L ≡ L
  substL-unused _ _ endL _ = refl
  substL-unused x _ (varL y) eq with x ≟ y
  ... | yes _ = ⊥-elim (true≢false eq)
  ... | no _ = refl
  substL-unused x h (muL y k) eq with x ≟ y
  ... | yes _ = refl
  ... | no _ = cong (muL y) (substL-unused x h k eq)
  substL-unused x h (sendL q ℓ A k) eq = cong (sendL q ℓ A) (substL-unused x h k eq)
  substL-unused x h (recvL q ℓ A k) eq = cong (recvL q ℓ A) (substL-unused x h k eq)
  substL-unused x h (selL as) eq = cong selL (substArmsL-unused x h as eq)
  substL-unused x h (braL q as) eq = cong (braL q) (substArmsL-unused x h as eq)

  substArmsL-unused : ∀ x h as → mentionsArmsL x as ≡ false → substArmsL x h as ≡ as
  substArmsL-unused _ _ [] _ = refl
  substArmsL-unused x h ((ℓ , k) ∷ as) eq =
    let mk , mas = ∨-false (mentionsL x k) (mentionsArmsL x as) eq
    in cong₂ (λ k′ as′ → (ℓ , k′) ∷ as′)
         (substL-unused x h k mk) (substArmsL-unused x h as mas)

isVarB-subst : ∀ x y c b → ¬ (x ≡ y) → ClosedB c →
  isVarB y (substB x c b) ≡ isVarB y b
isVarB-subst _ _ _ rbend _ _ = refl
isVarB-subst _ _ _ (rbsend _ _) _ _ = refl
isVarB-subst _ _ _ (rbrecv _ _) _ _ = refl
isVarB-subst _ _ _ (rbchoose _ _) _ _ = refl
isVarB-subst _ _ _ (rbbranch _ _) _ _ = refl
isVarB-subst x _ _ (rbmu z _) _ _ with x ≟ z
... | yes _ = refl
... | no _ = refl
isVarB-subst x y c (rbvar z) ¬xy cl with x ≟ z
... | no _ = refl
... | yes refl with y ≟ x
...   | yes yx = ⊥-elim (¬xy (sym yx))
...   | no _ = no-mention-not-var y c (cl y)

mentionsB-subst : ∀ x y c b → ¬ (x ≡ y) → ClosedB c →
  mentionsB y (substB x c b) ≡ mentionsB y b
mentionsB-subst _ _ _ rbend _ _ = refl
mentionsB-subst x y c (rbsend _ b) ¬xy cl = mentionsB-subst x y c b ¬xy cl
mentionsB-subst x y c (rbrecv _ b) ¬xy cl = mentionsB-subst x y c b ¬xy cl
mentionsB-subst x y c (rbchoose b d) ¬xy cl =
  cong₂ _∨_ (mentionsB-subst x y c b ¬xy cl) (mentionsB-subst x y c d ¬xy cl)
mentionsB-subst x y c (rbbranch b d) ¬xy cl =
  cong₂ _∨_ (mentionsB-subst x y c b ¬xy cl) (mentionsB-subst x y c d ¬xy cl)
mentionsB-subst x y c (rbmu z b) ¬xy cl with x ≟ z
... | yes _ = refl
... | no _ with y ≟ z
...   | yes _ = refl
...   | no _ = mentionsB-subst x y c b ¬xy cl
mentionsB-subst x y c (rbvar z) ¬xy cl with x ≟ z
... | no _ = refl
... | yes refl with y ≟ x
...   | yes yx = ⊥-elim (¬xy (sym yx))
...   | no _ = cl y

make-bmu-subst : ∀ x y c b → ¬ (x ≡ y) → ClosedB c →
  make-bmu y (substB x c b) ≡ substB x c (make-bmu y b)
make-bmu-subst x y c b ¬xy cl
  rewrite isVarB-subst x y c b ¬xy cl | mentionsB-subst x y c b ¬xy cl
  with isVarB y b
... | true = refl
... | false with mentionsB y b
...   | false = refl
...   | true with x ≟ y
...     | yes xy = ⊥-elim (¬xy xy)
...     | no _ = refl

no-mentionL-not-var : ∀ x L → mentionsL x L ≡ false → isVarL x L ≡ false
no-mentionL-not-var _ endL _ = refl
no-mentionL-not-var _ (sendL _ _ _ _) _ = refl
no-mentionL-not-var _ (recvL _ _ _ _) _ = refl
no-mentionL-not-var _ (selL _) _ = refl
no-mentionL-not-var _ (braL _ _) _ = refl
no-mentionL-not-var _ (muL _ _) _ = refl
no-mentionL-not-var _ (varL _) eq = eq

mentionsL-make-same : ∀ x L → mentionsL x (make-lmu x L) ≡ false
mentionsL-make-same x L with isVarL x L
... | true = refl
... | false with mentionsL x L in mL
... | false = mL
... | true with x ≟ x
...   | yes _ = refl
...   | no ¬e = ⊥-elim (¬e refl)

mentionsL-make-other : ∀ x y L → ¬ (x ≡ y) → mentionsL x L ≡ false →
  mentionsL x (make-lmu y L) ≡ false
mentionsL-make-other x y L ¬xy mL with isVarL y L
... | true = refl
... | false with mentionsL y L
... | false = mL
... | true with x ≟ y
...   | yes xy = ⊥-elim (¬xy xy)
...   | no _ = mL

isVarL-subst : ∀ x y h L → ¬ (x ≡ y) → ClosedL h →
  isVarL y (substL x h L) ≡ isVarL y L
isVarL-subst _ _ _ endL _ _ = refl
isVarL-subst _ _ _ (sendL _ _ _ _) _ _ = refl
isVarL-subst _ _ _ (recvL _ _ _ _) _ _ = refl
isVarL-subst _ _ _ (selL _) _ _ = refl
isVarL-subst _ _ _ (braL _ _) _ _ = refl
isVarL-subst x _ _ (muL z _) _ _ with x ≟ z
... | yes _ = refl
... | no _ = refl
isVarL-subst x y h (varL z) ¬xy cl with x ≟ z
... | no _ = refl
... | yes refl with y ≟ x
...   | yes yx = ⊥-elim (¬xy (sym yx))
...   | no _ = no-mentionL-not-var y h (cl y)

mutual
  mentionsL-subst : ∀ x y h L → ¬ (x ≡ y) → ClosedL h →
    mentionsL y (substL x h L) ≡ mentionsL y L
  mentionsL-subst _ _ _ endL _ _ = refl
  mentionsL-subst x y h (sendL _ _ _ k) ¬xy cl = mentionsL-subst x y h k ¬xy cl
  mentionsL-subst x y h (recvL _ _ _ k) ¬xy cl = mentionsL-subst x y h k ¬xy cl
  mentionsL-subst x y h (selL as) ¬xy cl = mentionsArmsL-subst x y h as ¬xy cl
  mentionsL-subst x y h (braL _ as) ¬xy cl = mentionsArmsL-subst x y h as ¬xy cl
  mentionsL-subst x y h (muL z k) ¬xy cl with x ≟ z
  ... | yes _ = refl
  ... | no _ with y ≟ z
  ...   | yes _ = refl
  ...   | no _ = mentionsL-subst x y h k ¬xy cl
  mentionsL-subst x y h (varL z) ¬xy cl with x ≟ z
  ... | no _ = refl
  ... | yes refl with y ≟ x
  ...   | yes yx = ⊥-elim (¬xy (sym yx))
  ...   | no _ = cl y

  mentionsArmsL-subst : ∀ x y h as → ¬ (x ≡ y) → ClosedL h →
    mentionsArmsL y (substArmsL x h as) ≡ mentionsArmsL y as
  mentionsArmsL-subst _ _ _ [] _ _ = refl
  mentionsArmsL-subst x y h ((_ , k) ∷ as) ¬xy cl =
    cong₂ _∨_ (mentionsL-subst x y h k ¬xy cl) (mentionsArmsL-subst x y h as ¬xy cl)

make-lmu-subst : ∀ x y h L → ¬ (x ≡ y) → ClosedL h →
  make-lmu y (substL x h L) ≡ substL x h (make-lmu y L)
make-lmu-subst x y h L ¬xy cl
  rewrite isVarL-subst x y h L ¬xy cl | mentionsL-subst x y h L ¬xy cl
  with isVarL y L
... | true = refl
... | false with mentionsL y L
...   | false = refl
...   | true with x ≟ y
...     | yes xy = ⊥-elim (¬xy xy)
...     | no _ = refl

-- A closed `RGType` projects to closed `RLocal` and closed `RBin`.
mutual
  localR-no-var : ∀ x g r L → mentionsG x g ≡ false → localR g r ≡ just L → mentionsL x L ≡ false
  localR-no-var _ rendG _ .endL _ refl = refl
  localR-no-var _ (rvarG _) _ .(varL _) mg refl = mg
  localR-no-var x (rmuG y g) r L mg eq with localR g r in lg
  localR-no-var _ (rmuG _ _) _ _ _ () | nothing
  localR-no-var x (rmuG y g) r .(make-lmu y L1) mg refl | just L1 with x ≟ y
  ... | yes refl = mentionsL-make-same x L1
  ... | no ¬xy = mentionsL-make-other x y L1 ¬xy (localR-no-var x g r L1 mg lg)
  localR-no-var x (rcomm a b ℓ A g) r L mg eq with role-eq a b | role-eq r a | role-eq r b | localR g r in lg
  localR-no-var _ (rcomm _ _ _ _ _) _ _ _ () | yes′ _ | _ | _ | _
  localR-no-var _ (rcomm _ _ _ _ _) _ _ _ () | no′ _ | yes′ _ | _ | nothing
  localR-no-var x (rcomm _ _ _ _ g) r .(sendL _ _ _ L1) mg refl | no′ _ | yes′ _ | _ | just L1 =
    localR-no-var x g r L1 mg lg
  localR-no-var _ (rcomm _ _ _ _ _) _ _ _ () | no′ _ | no′ _ | yes′ _ | nothing
  localR-no-var x (rcomm _ _ _ _ g) r .(recvL _ _ _ L1) mg refl | no′ _ | no′ _ | yes′ _ | just L1 =
    localR-no-var x g r L1 mg lg
  localR-no-var _ (rcomm _ _ _ _ _) _ _ _ () | no′ _ | no′ _ | no′ _ | nothing
  localR-no-var x (rcomm _ _ _ _ g) r L1 mg refl | no′ _ | no′ _ | no′ _ | just L1 =
    localR-no-var x g r L1 mg lg
  localR-no-var x (rchoice p bs) r L mg eq with role-eq r p | localsR bs r in lks
  localR-no-var _ (rchoice _ _) _ _ _ () | yes′ _ | nothing
  localR-no-var _ (rchoice _ _) _ _ _ () | no′ _ | nothing
  localR-no-var x (rchoice _ bs) r L mg eq | yes′ _ | just as with two as in tw
  localR-no-var _ (rchoice _ _) _ _ _ () | yes′ _ | just _ | nothing
  localR-no-var x (rchoice _ bs) r .(selL as′) mg refl | yes′ _ | just as | just as′
    rewrite sym (proj₁ (two-inv tw)) = localsR-no-var x bs r as mg lks
  localR-no-var x (rchoice _ bs) r L mg eq | no′ _ | just as with two as in tw
  localR-no-var _ (rchoice _ _) _ _ _ () | no′ _ | just _ | nothing
  localR-no-var x (rchoice p bs) r .(braL p as′) mg refl | no′ _ | just as | just as′
    rewrite sym (proj₁ (two-inv tw)) = localsR-no-var x bs r as mg lks

  localsR-no-var : ∀ x bs r as → mentionsBs x bs ≡ false → localsR bs r ≡ just as → mentionsArmsL x as ≡ false
  localsR-no-var _ [] _ .[] _ refl = refl
  localsR-no-var x ((_ , g) ∷ bs) r as mbs eq with localR g r in lg | localsR bs r in lks
  localsR-no-var _ ((_ , _) ∷ _) _ _ _ () | nothing | _
  localsR-no-var _ ((_ , _) ∷ _) _ _ _ () | just _ | nothing
  localsR-no-var x ((_ , g) ∷ bs) r .((_ , L) ∷ as′) mbs refl | just L | just as′ =
    let mg , mrest = ∨-false (mentionsG x g) (mentionsBs x bs) mbs
    in cong₂ _∨_ (localR-no-var x g r L mg lg) (localsR-no-var x bs r as′ mrest lks)

projectBinR-no-var : ∀ x g r s b → ¬ (r ≡ s) →
  mentionsG x g ≡ false → projectBinR g r s ≡ just b → mentionsB x b ≡ false
projectBinR-no-var x g r s b ¬rs mg eq
  with localR g r in lg | restrict-agreesR g r s ¬rs
... | nothing | req = ⊥-elim (nothing-just (trans req eq))
... | just L | req = restrict-no-var x L s b (localR-no-var x g r L mg lg) (trans req eq)

two-substArmsL : ∀ x h as → mapL (substArmsL x h) (two as) ≡ two (substArmsL x h as)
two-substArmsL _ _ [] = refl
two-substArmsL _ _ (_ ∷ []) = refl
two-substArmsL _ _ (_ ∷ _ ∷ _) = refl

mutual
  localR-subst : ∀ x h g r L Lh →
    ClosedL Lh →
    localR g r ≡ just L →
    localR h r ≡ just Lh →
    localR (substG x h g) r ≡ just (substL x Lh L)
  localR-subst _ _ rendG _ .endL _ _ refl _ = refl
  localR-subst x _ (rvarG y) r .(varL y) _ _ refl lh with x ≟ y
  ... | yes _ = lh
  ... | no _ = refl
  localR-subst x h (rmuG y g) r L Lh cl eq lh with x ≟ y
  localR-subst x h (rmuG y g) r L Lh cl eq lh | yes refl with localR g r
  localR-subst _ _ (rmuG _ _) _ _ _ _ () _ | yes refl | nothing
  localR-subst x _ (rmuG .x _) _ .(make-lmu x L1) Lh _ refl _ | yes refl | just L1 =
    cong just (sym (substL-unused x Lh (make-lmu x L1) (mentionsL-make-same x L1)))
  localR-subst x h (rmuG y g) r L Lh cl eq lh | no ¬xy with localR g r in lg
  localR-subst _ _ (rmuG _ _) _ _ _ _ () _ | no _ | nothing
  localR-subst x h (rmuG y g) r .(make-lmu y L1) Lh cl refl lh | no ¬xy | just L1
    rewrite localR-subst x h g r L1 Lh cl lg lh =
    cong just (make-lmu-subst x y Lh L1 ¬xy cl)
  localR-subst x h (rcomm a b ℓ A g) r L Lh cl eq lh
    with role-eq a b | role-eq r a | role-eq r b | localR g r in lg
  localR-subst _ _ (rcomm _ _ _ _ _) _ _ _ _ () _ | yes′ _ | _ | _ | _
  localR-subst _ _ (rcomm _ _ _ _ _) _ _ _ _ () _ | no′ _ | yes′ _ | _ | nothing
  localR-subst x h (rcomm _ b ℓ A g) r .(sendL b ℓ A L1) Lh cl refl lh | no′ _ | yes′ _ | _ | just L1
    rewrite localR-subst x h g r L1 Lh cl lg lh = refl
  localR-subst _ _ (rcomm _ _ _ _ _) _ _ _ _ () _ | no′ _ | no′ _ | yes′ _ | nothing
  localR-subst x h (rcomm a _ ℓ A g) r .(recvL a ℓ A L1) Lh cl refl lh | no′ _ | no′ _ | yes′ _ | just L1
    rewrite localR-subst x h g r L1 Lh cl lg lh = refl
  localR-subst x h (rcomm _ _ _ _ g) r L Lh cl eq lh | no′ _ | no′ _ | no′ _ | _ =
    localR-subst x h g r L Lh cl (trans lg eq) lh
  localR-subst x h (rchoice p bs) r L Lh cl eq lh with role-eq r p | localsR bs r in lks
  localR-subst _ _ (rchoice _ _) _ _ _ _ () _ | yes′ _ | nothing
  localR-subst _ _ (rchoice _ _) _ _ _ _ () _ | no′ _ | nothing
  localR-subst x h (rchoice _ bs) r L Lh cl eq lh | yes′ _ | just as
    rewrite localsR-subst x h bs r as Lh cl lks lh
    with two as in tw
  localR-subst _ _ (rchoice _ _) _ _ _ _ () _ | yes′ _ | just _ | nothing
  localR-subst x h (rchoice _ _) _ .(selL as′) Lh _ refl _ | yes′ _ | just as | just as′
    with two-substArmsL x Lh as
  ... | tsq rewrite tw = cong (mapL selL) (sym tsq)
  localR-subst x h (rchoice p bs) r L Lh cl eq lh | no′ _ | just as
    rewrite localsR-subst x h bs r as Lh cl lks lh
    with two as in tw
  localR-subst _ _ (rchoice _ _) _ _ _ _ () _ | no′ _ | just _ | nothing
  localR-subst x h (rchoice p _) _ .(braL p as′) Lh _ refl _ | no′ _ | just as | just as′
    with two-substArmsL x Lh as
  ... | tsq rewrite tw = cong (mapL (braL p)) (sym tsq)

  localsR-subst : ∀ x h bs r as Lh →
    ClosedL Lh →
    localsR bs r ≡ just as →
    localR h r ≡ just Lh →
    localsR (substBs x h bs) r ≡ just (substArmsL x Lh as)
  localsR-subst _ _ [] _ .[] _ _ refl _ = refl
  localsR-subst x h ((ℓ , g) ∷ bs) r as Lh cl eq lh
    with localR g r in lg | localsR bs r in lks
  localsR-subst _ _ ((_ , _) ∷ _) _ _ _ _ () _ | nothing | _
  localsR-subst _ _ ((_ , _) ∷ _) _ _ _ _ () _ | just _ | nothing
  localsR-subst x h ((ℓ , g) ∷ bs) r .((ℓ , L1) ∷ as1) Lh cl refl lh | just L1 | just as1
    rewrite localR-subst x h g r L1 Lh cl lg lh
          | localsR-subst x h bs r as1 Lh cl lks lh = refl

nestcR-subst : ∀ x c b1 b2 ds →
  nestcR (substB x c b1) (substB x c b2) (map (substB x c) ds) ≡
  substB x c (nestcR b1 b2 ds)
nestcR-subst _ _ _ _ [] = refl
nestcR-subst x c b1 b2 (d ∷ ds) = cong (rbchoose (substB x c b1)) (nestcR-subst x c b2 d ds)

nestbR-subst : ∀ x c b1 b2 ds →
  nestbR (substB x c b1) (substB x c b2) (map (substB x c) ds) ≡
  substB x c (nestbR b1 b2 ds)
nestbR-subst _ _ _ _ [] = refl
nestbR-subst x c b1 b2 (d ∷ ds) = cong (rbbranch (substB x c b1)) (nestbR-subst x c b2 d ds)

merge-fromR-subst : ∀ x c b xs d →
  merge-fromR b xs ≡ just d →
  merge-fromR (substB x c b) (map (substB x c) xs) ≡ just (substB x c d)
merge-fromR-subst _ _ b [] .b refl = refl
merge-fromR-subst x c b (y ∷ xs) d eq with rbin-eq b y
... | no′ _ = ⊥-elim (nothing-just eq)
... | yes′ refl rewrite rbin-eq-refl (substB x c b) = merge-fromR-subst x c b xs d eq

choiceR-subst : ∀ x c k cs d →
  project-choiceR k (just cs) ≡ just d →
  project-choiceR k (just (map (substB x c) cs)) ≡ just (substB x c d)
choiceR-subst _ _ sameR _ _ ()
choiceR-subst _ _ internal [] _ ()
choiceR-subst _ _ internal (_ ∷ []) _ ()
choiceR-subst x c internal (b1 ∷ b2 ∷ ds) _ refl = cong just (nestcR-subst x c b1 b2 ds)
choiceR-subst _ _ external [] _ ()
choiceR-subst _ _ external (_ ∷ []) _ ()
choiceR-subst x c external (b1 ∷ b2 ∷ ds) _ refl = cong just (nestbR-subst x c b1 b2 ds)
choiceR-subst _ _ merged [] _ ()
choiceR-subst _ _ merged (_ ∷ []) _ ()
choiceR-subst x c merged (b1 ∷ b2 ∷ ds) d eq = merge-fromR-subst x c b1 (b2 ∷ ds) d eq

commR-subst : ∀ {a b r s} x c A (m m′ : Maybe RBin) {d} →
  (∀ b1 → m ≡ just b1 → m′ ≡ just (substB x c b1)) →
  (ab : DecEq (a ≡ b)) (rs : DecEq (r ≡ s))
  (ra : DecEq (r ≡ a)) (sb : DecEq (s ≡ b))
  (rb : DecEq (r ≡ b)) (sa : DecEq (s ≡ a)) →
  project-commR A m ab rs ra sb rb sa ≡ just d →
  project-commR A m′ ab rs ra sb rb sa ≡ just (substB x c d)
commR-subst _ _ _ _ _ _ (yes′ _) _ _ _ _ _ ()
commR-subst _ _ _ _ _ _ (no′ _) (yes′ _) _ _ _ _ ()
commR-subst _ _ _ nothing _ _ (no′ _) (no′ _) (yes′ _) (yes′ _) _ _ ()
commR-subst _ _ A (just b1) m′ ih (no′ _) (no′ _) (yes′ _) (yes′ _) _ _ refl
  rewrite ih b1 refl = refl
commR-subst _ _ _ nothing _ _ (no′ _) (no′ _) (yes′ _) (no′ _) (yes′ _) (yes′ _) ()
commR-subst _ _ A (just b1) m′ ih (no′ _) (no′ _) (yes′ _) (no′ _) (yes′ _) (yes′ _) refl
  rewrite ih b1 refl = refl
commR-subst _ _ _ m _ ih (no′ _) (no′ _) (yes′ _) (no′ _) (yes′ _) (no′ _) eq = ih _ eq
commR-subst _ _ _ m _ ih (no′ _) (no′ _) (yes′ _) (no′ _) (no′ _) _ eq = ih _ eq
commR-subst _ _ _ nothing _ _ (no′ _) (no′ _) (no′ _) _ (yes′ _) (yes′ _) ()
commR-subst _ _ A (just b1) m′ ih (no′ _) (no′ _) (no′ _) _ (yes′ _) (yes′ _) refl
  rewrite ih b1 refl = refl
commR-subst _ _ _ m _ ih (no′ _) (no′ _) (no′ _) _ (yes′ _) (no′ _) eq = ih _ eq
commR-subst _ _ _ m _ ih (no′ _) (no′ _) (no′ _) _ (no′ _) _ eq = ih _ eq

mutual
  projectBinR-subst : ∀ x h g r s b c →
    ClosedB c →
    projectBinR g r s ≡ just b →
    projectBinR h r s ≡ just c →
    projectBinR (substG x h g) r s ≡ just (substB x c b)
  projectBinR-subst _ _ rendG r s b _ _ eq _ with role-eq r s
  projectBinR-subst _ _ rendG _ _ _ _ _ () _ | yes′ _
  projectBinR-subst _ _ rendG _ _ .rbend _ _ refl _ | no′ _ = refl
  projectBinR-subst x _ (rvarG y) r s b _ _ eq ch with role-eq r s in rs
  projectBinR-subst _ _ (rvarG _) _ _ _ _ _ () _ | yes′ _
  projectBinR-subst x _ (rvarG y) _ _ .(rbvar y) _ _ refl ch | no′ _ with x ≟ y
  ... | yes _ = ch
  ... | no _ rewrite rs = refl
  projectBinR-subst x h (rmuG y g) r s b c cl eq ch with x ≟ y
  projectBinR-subst x h (rmuG y g) r s b c cl eq ch | yes refl with projectBinR g r s
  projectBinR-subst _ _ (rmuG _ _) _ _ _ _ _ () _ | yes refl | nothing
  projectBinR-subst x _ (rmuG .x _) _ _ .(make-bmu x b1) c _ refl _ | yes refl | just b1 =
    cong just (sym (substB-unused x c (make-bmu x b1) (mentionsB-make-same x b1)))
  projectBinR-subst x h (rmuG y g) r s b c cl eq ch | no ¬xy with projectBinR g r s in pg
  projectBinR-subst _ _ (rmuG _ _) _ _ _ _ _ () _ | no _ | nothing
  projectBinR-subst x h (rmuG y g) r s .(make-bmu y b1) c cl refl ch | no ¬xy | just b1
    rewrite projectBinR-subst x h g r s b1 c cl pg ch =
    cong just (make-bmu-subst x y c b1 ¬xy cl)
  projectBinR-subst x h (rcomm a b _ A g) r s d c cl eq ch =
    commR-subst x c A (projectBinR g r s) (projectBinR (substG x h g) r s)
      (λ b1 pg → projectBinR-subst x h g r s b1 c cl pg ch)
      (role-eq a b) (role-eq r s) (role-eq r a) (role-eq s b)
      (role-eq r b) (role-eq s a) eq
  projectBinR-subst x h (rchoice p bs) r s d c cl eq ch
    with projectsR bs r s in pbs
  projectBinR-subst x h (rchoice p bs) r s d c cl eq ch | nothing
    with parts-of (role-eq r s) (role-eq r p) (role-eq s p)
  projectBinR-subst _ _ (rchoice _ _) _ _ _ _ _ () _ | nothing | sameR
  projectBinR-subst _ _ (rchoice _ _) _ _ _ _ _ () _ | nothing | internal
  projectBinR-subst _ _ (rchoice _ _) _ _ _ _ _ () _ | nothing | external
  projectBinR-subst _ _ (rchoice _ _) _ _ _ _ _ () _ | nothing | merged
  projectBinR-subst x h (rchoice p bs) r s d c cl eq ch | just cs
    rewrite projectsR-subst x h bs r s cs c cl pbs ch =
    choiceR-subst x c (parts-of (role-eq r s) (role-eq r p) (role-eq s p)) cs d eq

  projectsR-subst : ∀ x h bs r s cs c →
    ClosedB c →
    projectsR bs r s ≡ just cs →
    projectBinR h r s ≡ just c →
    projectsR (substBs x h bs) r s ≡ just (map (substB x c) cs)
  projectsR-subst _ _ [] _ _ .[] _ _ refl _ = refl
  projectsR-subst x h ((_ , g) ∷ bs) r s cs c cl eq ch
    with projectBinR g r s in pg | projectsR bs r s in pbs
  projectsR-subst _ _ ((_ , _) ∷ _) _ _ _ _ _ () _ | nothing | _
  projectsR-subst _ _ ((_ , _) ∷ _) _ _ _ _ _ () _ | just _ | nothing
  projectsR-subst x h ((_ , g) ∷ bs) r s .(b1 ∷ ds) c cl refl ch | just b1 | just ds
    rewrite projectBinR-subst x h g r s b1 c cl pg ch
          | projectsR-subst x h bs r s ds c cl pbs ch = refl

------------------------------------------------------------------------
-- Clean binary projections (`cleanB`), clean local projections
-- (`cleanL`), and finite one-step observation `headL`.
------------------------------------------------------------------------

anyHeadVarB : RBin → Bool
anyHeadVarB (rbvar _) = true
anyHeadVarB (rbmu _ b) = anyHeadVarB b
anyHeadVarB _ = false

cleanB : RBin → Bool
cleanB rbend = true
cleanB (rbvar _) = true
cleanB (rbsend _ b) = cleanB b
cleanB (rbrecv _ b) = cleanB b
cleanB (rbchoose b c) = cleanB b ∧ cleanB c
cleanB (rbbranch b c) = cleanB b ∧ cleanB c
cleanB (rbmu _ b) = not (anyHeadVarB b) ∧ cleanB b

clean-head-varB : ∀ b → cleanB b ≡ true → anyHeadVarB b ≡ true → Σ String (λ z → b ≡ rbvar z)
clean-head-varB rbend _ ()
clean-head-varB (rbsend _ _) _ ()
clean-head-varB (rbrecv _ _) _ ()
clean-head-varB (rbchoose _ _) _ ()
clean-head-varB (rbbranch _ _) _ ()
clean-head-varB (rbvar z) _ _ = z , refl
clean-head-varB (rbmu _ b) cl hv =
  let nh = not-true (anyHeadVarB b) (left (not (anyHeadVarB b)) (cleanB b) cl)
  in ⊥-elim (false≢true (trans (sym nh) hv))

clean-make-bmu : ∀ x b → cleanB b ≡ true → cleanB (make-bmu x b) ≡ true
clean-make-bmu x b cl with isVarB x b in iv
... | true = refl
... | false with mentionsB x b in mb
... | false = cl
... | true with anyHeadVarB b in hv
...   | false = ∧-intro refl cl
...   | true with clean-head-varB b cl hv
...     | z , refl with x ≟ z
...       | yes _ = ⊥-elim (true≢false iv)
...       | no _ = ⊥-elim (false≢true mb)

data AllCleanB : List RBin → Set where
  ac-nil  : AllCleanB []
  ac-cons : ∀ {b bs} → cleanB b ≡ true → AllCleanB bs → AllCleanB (b ∷ bs)

nestcR-clean : ∀ b c ds → AllCleanB (b ∷ c ∷ ds) → cleanB (nestcR b c ds) ≡ true
nestcR-clean _ _ [] (ac-cons cb (ac-cons cc ac-nil)) = ∧-intro cb cc
nestcR-clean b c (d ∷ ds) (ac-cons cb rest@(ac-cons _ (ac-cons _ _))) =
  ∧-intro cb (nestcR-clean c d ds rest)

nestbR-clean : ∀ b c ds → AllCleanB (b ∷ c ∷ ds) → cleanB (nestbR b c ds) ≡ true
nestbR-clean _ _ [] (ac-cons cb (ac-cons cc ac-nil)) = ∧-intro cb cc
nestbR-clean b c (d ∷ ds) (ac-cons cb rest@(ac-cons _ (ac-cons _ _))) =
  ∧-intro cb (nestbR-clean c d ds rest)

merge-fromR-clean : ∀ b xs d → cleanB b ≡ true → merge-fromR b xs ≡ just d → cleanB d ≡ true
merge-fromR-clean _ [] _ cb refl = cb
merge-fromR-clean b (y ∷ xs) d cb eq with rbin-eq b y
... | no′ _ = ⊥-elim (nothing-just eq)
... | yes′ _ = merge-fromR-clean b xs d cb eq

choiceR-clean : ∀ k cs b → AllCleanB cs → project-choiceR k (just cs) ≡ just b → cleanB b ≡ true
choiceR-clean sameR _ _ _ ()
choiceR-clean internal [] _ _ ()
choiceR-clean internal (_ ∷ []) _ _ ()
choiceR-clean internal (b1 ∷ b2 ∷ ds) _ ac refl = nestcR-clean b1 b2 ds ac
choiceR-clean external [] _ _ ()
choiceR-clean external (_ ∷ []) _ _ ()
choiceR-clean external (b1 ∷ b2 ∷ ds) _ ac refl = nestbR-clean b1 b2 ds ac
choiceR-clean merged [] _ _ ()
choiceR-clean merged (_ ∷ []) _ _ ()
choiceR-clean merged (b1 ∷ b2 ∷ ds) d (ac-cons cb1 _) eq = merge-fromR-clean b1 (b2 ∷ ds) d cb1 eq

commR-clean : ∀ {a b r s} A (m : Maybe RBin) {d} →
  (∀ b1 → m ≡ just b1 → cleanB b1 ≡ true) →
  (ab : DecEq (a ≡ b)) (rs : DecEq (r ≡ s))
  (ra : DecEq (r ≡ a)) (sb : DecEq (s ≡ b))
  (rb : DecEq (r ≡ b)) (sa : DecEq (s ≡ a)) →
  project-commR A m ab rs ra sb rb sa ≡ just d →
  cleanB d ≡ true
commR-clean _ _ _ (yes′ _) _ _ _ _ _ ()
commR-clean _ _ _ (no′ _) (yes′ _) _ _ _ _ ()
commR-clean _ nothing _ (no′ _) (no′ _) (yes′ _) (yes′ _) _ _ ()
commR-clean _ (just b1) ih (no′ _) (no′ _) (yes′ _) (yes′ _) _ _ refl = ih b1 refl
commR-clean _ nothing _ (no′ _) (no′ _) (yes′ _) (no′ _) (yes′ _) (yes′ _) ()
commR-clean _ (just b1) ih (no′ _) (no′ _) (yes′ _) (no′ _) (yes′ _) (yes′ _) refl = ih b1 refl
commR-clean _ m ih (no′ _) (no′ _) (yes′ _) (no′ _) (yes′ _) (no′ _) eq = ih _ eq
commR-clean _ m ih (no′ _) (no′ _) (yes′ _) (no′ _) (no′ _) _ eq = ih _ eq
commR-clean _ nothing _ (no′ _) (no′ _) (no′ _) _ (yes′ _) (yes′ _) ()
commR-clean _ (just b1) ih (no′ _) (no′ _) (no′ _) _ (yes′ _) (yes′ _) refl = ih b1 refl
commR-clean _ m ih (no′ _) (no′ _) (no′ _) _ (yes′ _) (no′ _) eq = ih _ eq
commR-clean _ m ih (no′ _) (no′ _) (no′ _) _ (no′ _) _ eq = ih _ eq

mutual
  projectBinR-clean : ∀ g r s b → projectBinR g r s ≡ just b → cleanB b ≡ true
  projectBinR-clean rendG r s b eq with role-eq r s
  projectBinR-clean rendG _ _ _ () | yes′ _
  projectBinR-clean rendG _ _ .rbend refl | no′ _ = refl
  projectBinR-clean (rvarG _) r s b eq with role-eq r s
  projectBinR-clean (rvarG _) _ _ _ () | yes′ _
  projectBinR-clean (rvarG _) _ _ .(rbvar _) refl | no′ _ = refl
  projectBinR-clean (rmuG x g) r s b eq with projectBinR g r s in pg
  projectBinR-clean (rmuG _ _) _ _ _ () | nothing
  projectBinR-clean (rmuG x g) r s .(make-bmu x b1) refl | just b1 =
    clean-make-bmu x b1 (projectBinR-clean g r s b1 pg)
  projectBinR-clean (rcomm a b _ A g) r s d eq =
    commR-clean A (projectBinR g r s) (projectBinR-clean g r s)
      (role-eq a b) (role-eq r s) (role-eq r a) (role-eq s b)
      (role-eq r b) (role-eq s a) eq
  projectBinR-clean (rchoice p bs) r s d eq with projectsR bs r s in pbs
  projectBinR-clean (rchoice p bs) r s d eq | nothing
    with parts-of (role-eq r s) (role-eq r p) (role-eq s p)
  projectBinR-clean (rchoice _ _) _ _ _ () | nothing | sameR
  projectBinR-clean (rchoice _ _) _ _ _ () | nothing | internal
  projectBinR-clean (rchoice _ _) _ _ _ () | nothing | external
  projectBinR-clean (rchoice _ _) _ _ _ () | nothing | merged
  projectBinR-clean (rchoice p bs) r s d eq | just cs =
    choiceR-clean (parts-of (role-eq r s) (role-eq r p) (role-eq s p)) cs d
      (projectsR-clean bs r s cs pbs) eq

  projectsR-clean : ∀ bs r s cs → projectsR bs r s ≡ just cs → AllCleanB cs
  projectsR-clean [] _ _ .[] refl = ac-nil
  projectsR-clean ((_ , g) ∷ bs) r s cs eq
    with projectBinR g r s in pg | projectsR bs r s in pbs
  projectsR-clean ((_ , _) ∷ _) _ _ _ () | nothing | _
  projectsR-clean ((_ , _) ∷ _) _ _ _ () | just _ | nothing
  projectsR-clean ((_ , g) ∷ bs) r s .(b1 ∷ ds) refl | just b1 | just ds =
    ac-cons (projectBinR-clean g r s b1 pg) (projectsR-clean bs r s ds pbs)

anyHeadVarL : RLocal → Bool
anyHeadVarL (varL _) = true
anyHeadVarL (muL _ k) = anyHeadVarL k
anyHeadVarL _ = false

mutual
  cleanL : RLocal → Bool
  cleanL endL = true
  cleanL (varL _) = true
  cleanL (sendL _ _ _ k) = cleanL k
  cleanL (recvL _ _ _ k) = cleanL k
  cleanL (selL as) = cleanArmsL as
  cleanL (braL _ as) = cleanArmsL as
  cleanL (muL _ k) = not (anyHeadVarL k) ∧ cleanL k

  cleanArmsL : List (String × RLocal) → Bool
  cleanArmsL [] = true
  cleanArmsL ((_ , k) ∷ as) = cleanL k ∧ cleanArmsL as

clean-head-var : ∀ L → cleanL L ≡ true → anyHeadVarL L ≡ true → Σ String (λ z → L ≡ varL z)
clean-head-var endL _ ()
clean-head-var (sendL _ _ _ _) _ ()
clean-head-var (recvL _ _ _ _) _ ()
clean-head-var (selL _) _ ()
clean-head-var (braL _ _) _ ()
clean-head-var (varL z) _ _ = z , refl
clean-head-var (muL _ k) cl hv =
  let nh = not-true (anyHeadVarL k) (left (not (anyHeadVarL k)) (cleanL k) cl)
  in ⊥-elim (false≢true (trans (sym nh) hv))

clean-make-lmu : ∀ x L → cleanL L ≡ true → cleanL (make-lmu x L) ≡ true
clean-make-lmu x L cl with isVarL x L in iv
... | true = refl
... | false with mentionsL x L in mL
... | false = cl
... | true with anyHeadVarL L in hv
...   | false = ∧-intro refl cl
...   | true with clean-head-var L cl hv
...     | z , refl with x ≟ z
...       | yes _ = ⊥-elim (true≢false iv)
...       | no _ = ⊥-elim (false≢true mL)

mutual
  localR-clean : ∀ g r L → localR g r ≡ just L → cleanL L ≡ true
  localR-clean rendG _ .endL refl = refl
  localR-clean (rvarG _) _ .(varL _) refl = refl
  localR-clean (rmuG x g) r L eq with localR g r in lg
  localR-clean (rmuG _ _) _ _ () | nothing
  localR-clean (rmuG x g) r .(make-lmu x L1) refl | just L1 =
    clean-make-lmu x L1 (localR-clean g r L1 lg)
  localR-clean (rcomm a b _ _ g) r L eq
    with role-eq a b | role-eq r a | role-eq r b | localR g r in lg
  localR-clean (rcomm _ _ _ _ _) _ _ () | yes′ _ | _ | _ | _
  localR-clean (rcomm _ _ _ _ _) _ _ () | no′ _ | yes′ _ | _ | nothing
  localR-clean (rcomm _ _ _ _ g) r .(sendL _ _ _ L1) refl | no′ _ | yes′ _ | _ | just L1 =
    localR-clean g r L1 lg
  localR-clean (rcomm _ _ _ _ _) _ _ () | no′ _ | no′ _ | yes′ _ | nothing
  localR-clean (rcomm _ _ _ _ g) r .(recvL _ _ _ L1) refl | no′ _ | no′ _ | yes′ _ | just L1 =
    localR-clean g r L1 lg
  localR-clean (rcomm _ _ _ _ g) r L eq | no′ _ | no′ _ | no′ _ | _ =
    localR-clean g r L (trans lg eq)
  localR-clean (rchoice p bs) r L eq with role-eq r p | localsR bs r in lks
  localR-clean (rchoice _ _) _ _ () | yes′ _ | nothing
  localR-clean (rchoice _ _) _ _ () | no′ _ | nothing
  localR-clean (rchoice _ bs) r L eq | yes′ _ | just as with two as in tw
  localR-clean (rchoice _ _) _ _ () | yes′ _ | just _ | nothing
  localR-clean (rchoice _ bs) r .(selL as′) refl | yes′ _ | just as | just as′
    rewrite sym (proj₁ (two-inv tw)) = localsR-clean bs r as lks
  localR-clean (rchoice _ bs) r L eq | no′ _ | just as with two as in tw
  localR-clean (rchoice _ _) _ _ () | no′ _ | just _ | nothing
  localR-clean (rchoice p bs) r .(braL p as′) refl | no′ _ | just as | just as′
    rewrite sym (proj₁ (two-inv tw)) = localsR-clean bs r as lks

  localsR-clean : ∀ bs r as → localsR bs r ≡ just as → cleanArmsL as ≡ true
  localsR-clean [] _ .[] refl = refl
  localsR-clean ((_ , g) ∷ bs) r as eq with localR g r in lg | localsR bs r in lks
  localsR-clean ((_ , _) ∷ _) _ _ () | nothing | _
  localsR-clean ((_ , _) ∷ _) _ _ () | just _ | nothing
  localsR-clean ((_ , g) ∷ bs) r .((_ , L1) ∷ as1) refl | just L1 | just as1 =
    ∧-intro (localR-clean g r L1 lg) (localsR-clean bs r as1 lks)

data LStep (P A : Set) : Set where
  l-end  : LStep P A
  l-send : Role → String → Ty → P → LStep P A
  l-recv : Role → String → Ty → P → LStep P A
  l-sel  : A → LStep P A
  l-bra  : Role → A → LStep P A

lmuDepth : RLocal → ℕ
lmuDepth (muL _ k) = suc (lmuDepth k)
lmuDepth _ = zero

headLN : ℕ → RLocal → LStep RLocal (List (String × RLocal))
headLN _ endL = l-end
headLN _ (varL _) = l-end
headLN _ (sendL q ℓ A k) = l-send q ℓ A k
headLN _ (recvL q ℓ A k) = l-recv q ℓ A k
headLN _ (selL as) = l-sel as
headLN _ (braL q as) = l-bra q as
headLN zero (muL _ _) = l-end
headLN (suc n) (muL x k) = headLN n (substL x (muL x k) k)

headL : RLocal → LStep RLocal (List (String × RLocal))
headL L = headLN (lmuDepth L) L

lmuDepth-subst : ∀ x h L → anyHeadVarL L ≡ false → lmuDepth (substL x h L) ≡ lmuDepth L
lmuDepth-subst _ _ endL _ = refl
lmuDepth-subst _ _ (sendL _ _ _ _) _ = refl
lmuDepth-subst _ _ (recvL _ _ _ _) _ = refl
lmuDepth-subst _ _ (selL _) _ = refl
lmuDepth-subst _ _ (braL _ _) _ = refl
lmuDepth-subst _ _ (varL _) ()
lmuDepth-subst x h (muL y k) hv with x ≟ y
... | yes _ = refl
... | no _ = cong suc (lmuDepth-subst x h k hv)

unfold-make-head : ∀ x L → cleanL L ≡ true →
  headL (make-lmu x L) ≡ headL (substL x (make-lmu x L) L)
unfold-make-head x L cl with isVarL x L in iv
unfold-make-head x L cl | true rewrite isVarL-eq x L iv with x ≟ x
... | yes _ = refl
... | no ¬e = ⊥-elim (¬e refl)
unfold-make-head x L cl | false with mentionsL x L in mL
unfold-make-head x L cl | false | false rewrite substL-unused x L L mL = refl
unfold-make-head x L cl | false | true with anyHeadVarL L in hv
unfold-make-head x L cl | false | true | false =
  cong (λ n → headLN n (substL x (muL x L) L))
       (sym (lmuDepth-subst x (muL x L) L hv))
unfold-make-head x L cl | false | true | true with clean-head-var L cl hv
... | z , refl with x ≟ z
... | yes _ = ⊥-elim (true≢false iv)
... | no _ = ⊥-elim (false≢true mL)

------------------------------------------------------------------------
-- Well-formedness of recursive global types.
------------------------------------------------------------------------

mutual
  coveredR? : RGType → List Role → Bool
  coveredR? rendG _ = true
  coveredR? (rvarG _) _ = true
  coveredR? (rmuG _ g) rs = coveredR? g rs
  coveredR? (rcomm a b _ _ g) rs = mem a rs ∧ (mem b rs ∧ coveredR? g rs)
  coveredR? (rchoice p bs) rs = mem p rs ∧ coveredR*? bs rs

  coveredR*? : List (String × RGType) → List Role → Bool
  coveredR*? [] _ = true
  coveredR*? ((_ , g) ∷ bs) rs = coveredR? g rs ∧ coveredR*? bs rs

mutual
  no-selfR? : RGType → Bool
  no-selfR? rendG = true
  no-selfR? (rvarG _) = true
  no-selfR? (rmuG _ g) = no-selfR? g
  no-selfR? (rcomm a b _ _ g) = not (ok (role-eq a b)) ∧ no-selfR? g
  no-selfR? (rchoice _ bs) = no-selfR*? bs

  no-selfR*? : List (String × RGType) → Bool
  no-selfR*? [] = true
  no-selfR*? ((_ , g) ∷ bs) = no-selfR? g ∧ no-selfR*? bs

labsR : List (String × RGType) → List String
labsR [] = []
labsR ((ℓ , _) ∷ xs) = ℓ ∷ labsR xs

labs-distinctR : List (String × RGType) → Bool
labs-distinctR bs = labs-goG (labsR bs)

mutual
  choicesR? : RGType → Bool
  choicesR? rendG = true
  choicesR? (rvarG _) = true
  choicesR? (rmuG _ g) = choicesR? g
  choicesR? (rcomm _ _ _ _ g) = choicesR? g
  choicesR? (rchoice _ bs) = long? bs ∧ (labs-distinctR bs ∧ choicesR*? bs)

  choicesR*? : List (String × RGType) → Bool
  choicesR*? [] = true
  choicesR*? ((_ , g) ∷ bs) = choicesR? g ∧ choicesR*? bs

mutual
  guardedG : GCtx → RGType → Bool
  guardedG _ rendG = true
  guardedG Γ (rvarG x) = isGuaStat (findCtx x Γ)
  guardedG Γ (rmuG x g) = guardedG ((x , gung) ∷ Γ) g
  guardedG Γ (rcomm _ _ _ _ g) = guardedG (guardCtx Γ) g
  guardedG Γ (rchoice _ bs) = guardedBs (guardCtx Γ) bs

  guardedBs : GCtx → List (String × RGType) → Bool
  guardedBs _ [] = true
  guardedBs Γ ((_ , g) ∷ bs) = guardedG Γ g ∧ guardedBs Γ bs

pair-rowR : RGType → Role → List Role → Bool
pair-rowR _ _ [] = true
pair-rowR g r (s ∷ ss) =
  (if ok (role-eq r s) then true else is-just (projectBinR g r s)) ∧ pair-rowR g r ss

all-goR : RGType → List Role → List Role → Bool
all-goR _ [] _ = true
all-goR g (r ∷ rs) base = pair-rowR g r base ∧ all-goR g rs base

pairsR? : RGType → List Role → Bool
pairsR? g rs = all-goR g rs rs

gua-tailR : RGType → List Role → Bool
gua-tailR g rs = guardedG [] g ∧ pairsR? g rs

ch-tailR : RGType → List Role → Bool
ch-tailR g rs = choicesR? g ∧ gua-tailR g rs

ns-tailR : RGType → List Role → Bool
ns-tailR g rs = no-selfR? g ∧ ch-tailR g rs

cov-tailR : RGType → List Role → Bool
cov-tailR g rs = coveredR? g rs ∧ ns-tailR g rs

wfR-ok : RGType → List Role → Bool
wfR-ok g rs = distinct? rs ∧ cov-tailR g rs

record WellFormedR (g : RGType) (rs : List Role) : Set where
  constructor wfR
  field wfR-proof : wfR-ok g rs ≡ true

open WellFormedR public

wfR? : (g : RGType) (rs : List Role) → Dec (WellFormedR g rs)
wfR? g rs with wfR-ok g rs in eq
... | true = yes (wfR eq)
... | false = no (λ w → true≢false (trans (sym (wfR-proof w)) eq))

wfR-dist : ∀ {g rs} → WellFormedR g rs → distinct? rs ≡ true
wfR-dist {g} {rs} w = left (distinct? rs) (cov-tailR g rs) (wfR-proof w)

wfR-cov : ∀ {g rs} → WellFormedR g rs → coveredR? g rs ≡ true
wfR-cov {g} {rs} w =
  left (coveredR? g rs) (ns-tailR g rs) (right (distinct? rs) (cov-tailR g rs) (wfR-proof w))

wfR-ns : ∀ {g rs} → WellFormedR g rs → no-selfR? g ≡ true
wfR-ns {g} {rs} w =
  left (no-selfR? g) (ch-tailR g rs)
    (right (coveredR? g rs) (ns-tailR g rs) (right (distinct? rs) (cov-tailR g rs) (wfR-proof w)))

wfR-ch : ∀ {g rs} → WellFormedR g rs → choicesR? g ≡ true
wfR-ch {g} {rs} w =
  left (choicesR? g) (gua-tailR g rs)
    (right (no-selfR? g) (ch-tailR g rs)
      (right (coveredR? g rs) (ns-tailR g rs) (right (distinct? rs) (cov-tailR g rs) (wfR-proof w))))

wfR-gua : ∀ {g rs} → WellFormedR g rs → guardedG [] g ≡ true
wfR-gua {g} {rs} w =
  left (guardedG [] g) (pairsR? g rs)
    (right (choicesR? g) (gua-tailR g rs)
      (right (no-selfR? g) (ch-tailR g rs)
        (right (coveredR? g rs) (ns-tailR g rs) (right (distinct? rs) (cov-tailR g rs) (wfR-proof w)))))

wfR-pairs : ∀ {g rs} → WellFormedR g rs → pairsR? g rs ≡ true
wfR-pairs {g} {rs} w =
  right (guardedG [] g) (pairsR? g rs)
    (right (choicesR? g) (gua-tailR g rs)
      (right (no-selfR? g) (ch-tailR g rs)
        (right (coveredR? g rs) (ns-tailR g rs) (right (distinct? rs) (cov-tailR g rs) (wfR-proof w)))))

wfR-pack : ∀ {g rs} →
  distinct? rs ≡ true → coveredR? g rs ≡ true → no-selfR? g ≡ true →
  choicesR? g ≡ true → guardedG [] g ≡ true → pairsR? g rs ≡ true →
  WellFormedR g rs
wfR-pack d c n ch gu p =
  wfR (∧-intro d (∧-intro c (∧-intro n (∧-intro ch (∧-intro gu p)))))

------------------------------------------------------------------------
-- Closedness from `guardedG []`, and totality of `localR` (`placeR`).
------------------------------------------------------------------------

notInCtx : String → GCtx → Bool
notInCtx _ [] = true
notInCtx z ((x , _) ∷ Γ) = not (dec (z ≟ x)) ∧ notInCtx z Γ

notIn-guard : ∀ z Γ → notInCtx z (guardCtx Γ) ≡ notInCtx z Γ
notIn-guard _ [] = refl
notIn-guard z ((x , _) ∷ Γ) = cong (λ b → not (dec (z ≟ x)) ∧ b) (notIn-guard z Γ)

notIn-find : ∀ z Γ → notInCtx z Γ ≡ true → findCtx z Γ ≡ nothing
notIn-find _ [] _ = refl
notIn-find z ((x , _) ∷ Γ) eq with z ≟ x
... | yes _ = ⊥-elim (false≢true (left false (notInCtx z Γ) eq))
... | no _ = notIn-find z Γ eq

mutual
  guarded-no-free : ∀ z Γ g → notInCtx z Γ ≡ true → guardedG Γ g ≡ true → mentionsG z g ≡ false
  guarded-no-free _ _ rendG _ _ = refl
  guarded-no-free z Γ (rvarG y) nic gu with z ≟ y
  ... | no _ = refl
  ... | yes refl rewrite notIn-find z Γ nic = ⊥-elim (false≢true gu)
  guarded-no-free z Γ (rmuG y g) nic gu with z ≟ y in zy
  ... | yes _ = refl
  ... | no _ =
    guarded-no-free z ((y , gung) ∷ Γ) g
      (subst (λ d → not (dec d) ∧ notInCtx z Γ ≡ true) (sym zy) nic) gu
  guarded-no-free z Γ (rcomm _ _ _ _ g) nic gu =
    guarded-no-free z (guardCtx Γ) g (trans (notIn-guard z Γ) nic) gu
  guarded-no-free z Γ (rchoice _ bs) nic gu =
    guardedBs-no-free z (guardCtx Γ) bs (trans (notIn-guard z Γ) nic) gu

  guardedBs-no-free : ∀ z Γ bs → notInCtx z Γ ≡ true → guardedBs Γ bs ≡ true → mentionsBs z bs ≡ false
  guardedBs-no-free _ _ [] _ _ = refl
  guardedBs-no-free z Γ ((_ , g) ∷ bs) nic gu =
    let gg = left (guardedG Γ g) (guardedBs Γ bs) gu
        gbs = right (guardedG Γ g) (guardedBs Γ bs) gu
    in cong₂ _∨_ (guarded-no-free z Γ g nic gg) (guardedBs-no-free z Γ bs nic gbs)

guarded-closed : ∀ {g} → guardedG [] g ≡ true → ClosedG g
guarded-closed {g} gu z = guarded-no-free z [] g refl gu

map-justR : {A B : Set} (f : A → B) (m : Maybe A) → IsJust m → IsJust (mapL f m)
map-justR _ (just _) refl = refl
map-justR _ nothing ()

chR-long : ∀ {p bs} → choicesR? (rchoice p bs) ≡ true → long? bs ≡ true
chR-long {bs = bs} eq = left (long? bs) (labs-distinctR bs ∧ choicesR*? bs) eq

chR-star : ∀ {p bs} → choicesR? (rchoice p bs) ≡ true → choicesR*? bs ≡ true
chR-star {bs = bs} eq =
  right (labs-distinctR bs) (choicesR*? bs)
    (right (long? bs) (labs-distinctR bs ∧ choicesR*? bs) eq)

nsR-open : ∀ {a b ℓ A g} → no-selfR? (rcomm a b ℓ A g) ≡ true →
  ¬ (a ≡ b) × no-selfR? g ≡ true
nsR-open {a} {b} eq with role-eq a b
... | yes′ _ = ⊥-elim (true≢false (sym eq))
... | no′ ¬ab = ¬ab , eq

nsR-close : ∀ {a b ℓ A g} → ¬ (a ≡ b) → no-selfR? g ≡ true →
  no-selfR? (rcomm a b ℓ A g) ≡ true
nsR-close {a} {b} ¬ab ns with role-eq a b
... | yes′ eq = ⊥-elim (¬ab eq)
... | no′ _ = ns

covR-open : ∀ {a b ℓ A g rs} → coveredR? (rcomm a b ℓ A g) rs ≡ true →
  mem a rs ≡ true × mem b rs ≡ true × coveredR? g rs ≡ true
covR-open {a} {b} {g = g} {rs} eq =
  left (mem a rs) (mem b rs ∧ coveredR? g rs) eq ,
  left (mem b rs) (coveredR? g rs) (right (mem a rs) (mem b rs ∧ coveredR? g rs) eq) ,
  right (mem b rs) (coveredR? g rs) (right (mem a rs) (mem b rs ∧ coveredR? g rs) eq)

covR-close : ∀ {a b ℓ A g rs} →
  mem a rs ≡ true → mem b rs ≡ true → coveredR? g rs ≡ true →
  coveredR? (rcomm a b ℓ A g) rs ≡ true
covR-close ma mb cg = ∧-intro ma (∧-intro mb cg)

covR-chooser : ∀ {q bs rs} → coveredR? (rchoice q bs) rs ≡ true → mem q rs ≡ true
covR-chooser {q} {bs} {rs} eq = left (mem q rs) (coveredR*? bs rs) eq

covR-branches : ∀ {p bs rs} → coveredR? (rchoice p bs) rs ≡ true → coveredR*? bs rs ≡ true
covR-branches {p} {bs} {rs} eq = right (mem p rs) (coveredR*? bs rs) eq

mutual
  localR-total : ∀ g r → no-selfR? g ≡ true → choicesR? g ≡ true → IsJust (localR g r)
  localR-total rendG _ _ _ = refl
  localR-total (rvarG _) _ _ _ = refl
  localR-total (rmuG x g) r ns ch = map-justR (make-lmu x) (localR g r) (localR-total g r ns ch)
  localR-total (rcomm a b ℓ A g) r ns ch with role-eq a b
  localR-total (rcomm _ _ _ _ _) _ ns _ | yes′ _ = ⊥-elim (true≢false (sym ns))
  localR-total (rcomm a b ℓ A g) r ns ch | no′ _ with role-eq r a
  ... | yes′ _ = map-justR (sendL b ℓ A) (localR g r) (localR-total g r ns ch)
  ... | no′ _ with role-eq r b
  ...   | yes′ _ = map-justR (recvL a ℓ A) (localR g r) (localR-total g r ns ch)
  ...   | no′ _ = localR-total g r ns ch
  localR-total (rchoice p bs) r ns ch
    with role-eq r p | localsR-two bs r ns (chR-star {p} {bs} ch) (chR-long {p} {bs} ch)
  ... | yes′ _ | _ , eql , tw rewrite eql | two-id tw = refl
  ... | no′ _ | _ , eql , tw rewrite eql | two-id tw = refl

  localsR-total : ∀ bs r → no-selfR*? bs ≡ true → choicesR*? bs ≡ true → IsJust (localsR bs r)
  localsR-total [] _ _ _ = refl
  localsR-total ((_ , g) ∷ bs) r ns ch with localR g r in lg | localsR bs r in lb
  ... | nothing | _ =
      ⊥-elim (true≢false (sym (subst (λ m → is-just m ≡ true) lg
        (localR-total g r (left (no-selfR? g) (no-selfR*? bs) ns)
                          (left (choicesR? g) (choicesR*? bs) ch)))))
  ... | just _ | nothing =
      ⊥-elim (true≢false (sym (subst (λ m → is-just m ≡ true) lb
        (localsR-total bs r (right (no-selfR? g) (no-selfR*? bs) ns)
                            (right (choicesR? g) (choicesR*? bs) ch)))))
  ... | just _ | just _ = refl

  localsR-two : ∀ bs r → no-selfR*? bs ≡ true → choicesR*? bs ≡ true → long? bs ≡ true →
    Σ (List (String × RLocal)) (λ as → localsR bs r ≡ just as × AtLeast2 as)
  localsR-two [] _ _ _ ()
  localsR-two (_ ∷ []) _ _ _ ()
  localsR-two ((ℓ , g) ∷ (k , h) ∷ bs) r ns ch refl
    with localR g r in eg | localR h r in eh | localsR bs r in ebs
  ... | nothing | _ | _ =
      ⊥-elim (true≢false (sym (subst (λ m → is-just m ≡ true) eg
        (localR-total g r (left (no-selfR? g) (no-selfR*? ((k , h) ∷ bs)) ns)
                          (left (choicesR? g) (choicesR*? ((k , h) ∷ bs)) ch)))))
  ... | just _ | nothing | _ =
      ⊥-elim (true≢false (sym (subst (λ m → is-just m ≡ true) eh
        (localR-total h r
          (left (no-selfR? h) (no-selfR*? bs) (right (no-selfR? g) (no-selfR*? ((k , h) ∷ bs)) ns))
          (left (choicesR? h) (choicesR*? bs) (right (choicesR? g) (choicesR*? ((k , h) ∷ bs)) ch))))))
  ... | just _ | just _ | nothing =
      ⊥-elim (true≢false (sym (subst (λ m → is-just m ≡ true) ebs
        (localsR-total bs r
          (right (no-selfR? h) (no-selfR*? bs) (right (no-selfR? g) (no-selfR*? ((k , h) ∷ bs)) ns))
          (right (choicesR? h) (choicesR*? bs) (right (choicesR? g) (choicesR*? ((k , h) ∷ bs)) ch))))))
  ... | just Lg | just Lh | just as =
      ((ℓ , Lg) ∷ (k , Lh) ∷ as) , refl , two+

placeR′ : Maybe RLocal → RLocal
placeR′ (just L) = L
placeR′ nothing = endL

placeR : RGType → Role → RLocal
placeR g r = placeR′ (localR g r)

placeR-of : ∀ {g r L} → localR g r ≡ just L → placeR g r ≡ L
placeR-of eq rewrite eq = refl

localR-of-placeR : ∀ g r → no-selfR? g ≡ true → choicesR? g ≡ true →
  localR g r ≡ just (placeR g r)
localR-of-placeR g r ns ch = go (localR g r) refl
  where
  go : (m : Maybe RLocal) → localR g r ≡ m → localR g r ≡ just (placeR g r)
  go (just L) eq = trans eq (cong just (sym (placeR-of {g} {r} {L} eq)))
  go nothing eq =
    ⊥-elim (true≢false (sym (subst (λ m → is-just m ≡ true) eq
      (localR-total g r ns ch))))

send-placeR : (b : Role) (ℓ : String) (A : Ty) (m : Maybe RLocal) → IsJust m →
  placeR′ (mapL (sendL b ℓ A) m) ≡ sendL b ℓ A (placeR′ m)
send-placeR _ _ _ (just _) refl = refl
send-placeR _ _ _ nothing ()

recv-placeR : (a : Role) (ℓ : String) (A : Ty) (m : Maybe RLocal) → IsJust m →
  placeR′ (mapL (recvL a ℓ A) m) ≡ recvL a ℓ A (placeR′ m)
recv-placeR _ _ _ (just _) refl = refl
recv-placeR _ _ _ nothing ()

placeR-send : ∀ {a b ℓ A g} → ¬ (a ≡ b) → no-selfR? g ≡ true → choicesR? g ≡ true →
  placeR (rcomm a b ℓ A g) a ≡ sendL b ℓ A (placeR g a)
placeR-send {a} {b} {ℓ} {A} {g} ¬ab ns ch with role-eq a b
... | yes′ eq = ⊥-elim (¬ab eq)
... | no′ _ with role-eq a a
...   | no′ ¬aa = ⊥-elim (¬aa refl)
...   | yes′ _ = send-placeR b ℓ A (localR g a) (localR-total g a ns ch)

placeR-recv : ∀ {a b ℓ A g} → ¬ (a ≡ b) → no-selfR? g ≡ true → choicesR? g ≡ true →
  placeR (rcomm a b ℓ A g) b ≡ recvL a ℓ A (placeR g b)
placeR-recv {a} {b} {ℓ} {A} {g} ¬ab ns ch with role-eq a b
... | yes′ eq = ⊥-elim (¬ab eq)
... | no′ _ with role-eq b a
...   | yes′ eq = ⊥-elim (¬ab (sym eq))
...   | no′ _ with role-eq b b
...     | no′ ¬bb = ⊥-elim (¬bb refl)
...     | yes′ _ = recv-placeR a ℓ A (localR g b) (localR-total g b ns ch)

placeR-skip : ∀ {a b ℓ A g r} → ¬ (a ≡ b) → ¬ (r ≡ a) → ¬ (r ≡ b) →
  placeR (rcomm a b ℓ A g) r ≡ placeR g r
placeR-skip {a} {b} {r = r} ¬ab ¬ra ¬rb with role-eq a b | role-eq r a | role-eq r b
... | yes′ eq | _ | _ = ⊥-elim (¬ab eq)
... | no′ _ | yes′ eq | _ = ⊥-elim (¬ra eq)
... | no′ _ | no′ _ | yes′ eq = ⊥-elim (¬rb eq)
... | no′ _ | no′ _ | no′ _ = refl

choice-placeR : ∀ {q bs} r →
  no-selfR? (rchoice q bs) ≡ true → choicesR? (rchoice q bs) ≡ true →
  Σ (List (String × RLocal)) (λ as →
    localsR bs r ≡ just as ×
    ((r ≡ q × placeR (rchoice q bs) r ≡ selL as) ⊎
     (¬ (r ≡ q) × placeR (rchoice q bs) r ≡ braL q as)))
choice-placeR {q} {bs} r ns ch
  with role-eq r q | localsR-two bs r ns (chR-star {q} {bs} ch) (chR-long {q} {bs} ch)
... | yes′ eq | as , eql , tw rewrite eql | two-id tw = as , refl , inj₁ (eq , refl)
... | no′ ¬eq | as , eql , tw rewrite eql | two-id tw = as , refl , inj₂ (¬eq , refl)

unfold-place-head : ∀ {x g0} r →
  no-selfR? g0 ≡ true → choicesR? g0 ≡ true → guardedG [] (rmuG x g0) ≡ true →
  headL (placeR (rmuG x g0) r) ≡ headL (placeR (substG x (rmuG x g0) g0) r)
unfold-place-head {x} {g0} r ns ch gu =
  let L0 = placeR g0 r
      lg0 = localR-of-placeR g0 r ns ch
      lmu = cong (mapL (make-lmu x)) lg0
      clL0 = localR-clean g0 r L0 lg0
      clMu : ClosedL (make-lmu x L0)
      clMu z = localR-no-var z (rmuG x g0) r (make-lmu x L0) (guarded-closed {rmuG x g0} gu z) lmu
      lsub = localR-subst x (rmuG x g0) g0 r L0 (make-lmu x L0) clMu lg0 lmu
  in trans (cong headL (placeR-of {rmuG x g0} {r} lmu))
       (trans (unfold-make-head x L0 clL0)
         (sym (cong headL (placeR-of {substG x (rmuG x g0) g0} {r} lsub))))

------------------------------------------------------------------------
-- Synchronous global steps and preservation of `WellFormedR`.
------------------------------------------------------------------------

data ArmR : String → List (String × RGType) → RGType → Set where
  hereR  : ∀ {ℓ g bs} → ArmR ℓ ((ℓ , g) ∷ bs) g
  thereR : ∀ {ℓ k h bs g} → ¬ (k ≡ ℓ) → ArmR ℓ bs g → ArmR ℓ ((k , h) ∷ bs) g

infix 3 _─[_]→ᵍʳ_

data _─[_]→ᵍʳ_ : RGType → Ev → RGType → Set where
  g-msg : ∀ {a b ℓ A g} →
    ¬ (a ≡ b) →
    rcomm a b ℓ A g ─[ msg a b ℓ A ]→ᵍʳ g
  g-pick : ∀ {p ℓ bs g} →
    ArmR ℓ bs g →
    rchoice p bs ─[ pick p ℓ ]→ᵍʳ g
  g-under : ∀ {a b ℓ A c d k B g g′} →
    g ─[ msg c d k B ]→ᵍʳ g′ →
    ¬ (a ≡ b) →
    ¬ (c ≡ a) → ¬ (c ≡ b) → ¬ (d ≡ a) → ¬ (d ≡ b) →
    rcomm a b ℓ A g ─[ msg c d k B ]→ᵍʳ rcomm a b ℓ A g′
  g-mu : ∀ {x g e g′} →
    substG x (rmuG x g) g ─[ e ]→ᵍʳ g′ →
    rmuG x g ─[ e ]→ᵍʳ g′

apartR : ∀ {g g′ c d k B} → g ─[ msg c d k B ]→ᵍʳ g′ → ¬ (c ≡ d)
apartR (g-msg ¬cd) = ¬cd
apartR (g-under st _ _ _ _ _) = apartR st
apartR (g-mu st) = apartR st

-- Preservation of `coveredR?`, `no-selfR?`, `choicesR?`, `guardedG []`,
-- and `pairsR?` across `substG x (rmuG x g) g` and across `_─[_]→ᵍʳ_`.

mutual
  covR-subst : ∀ x h g rs → coveredR? g rs ≡ true → coveredR? h rs ≡ true →
    coveredR? (substG x h g) rs ≡ true
  covR-subst _ _ rendG _ _ _ = refl
  covR-subst x _ (rvarG y) _ _ ch with x ≟ y
  ... | yes _ = ch
  ... | no _ = refl
  covR-subst x h (rmuG y g) rs cg ch with x ≟ y
  ... | yes _ = cg
  ... | no _ = covR-subst x h g rs cg ch
  covR-subst x h (rcomm a b ℓ A g) rs cg ch =
    let ma , mb , inner = covR-open {a} {b} {ℓ} {A} {g} {rs} cg
    in covR-close {a} {b} {ℓ} {A} {substG x h g} {rs} ma mb (covR-subst x h g rs inner ch)
  covR-subst x h (rchoice p bs) rs cg ch =
    let mp = covR-chooser {p} {bs} {rs} cg
        cbs = covR-branches {p} {bs} {rs} cg
    in ∧-intro mp (covR*-subst x h bs rs cbs ch)

  covR*-subst : ∀ x h bs rs → coveredR*? bs rs ≡ true → coveredR? h rs ≡ true →
    coveredR*? (substBs x h bs) rs ≡ true
  covR*-subst _ _ [] _ _ _ = refl
  covR*-subst x h ((_ , g) ∷ bs) rs eq ch =
    ∧-intro (covR-subst x h g rs (left (coveredR? g rs) (coveredR*? bs rs) eq) ch)
            (covR*-subst x h bs rs (right (coveredR? g rs) (coveredR*? bs rs) eq) ch)

mutual
  nsR-subst : ∀ x h g → no-selfR? g ≡ true → no-selfR? h ≡ true →
    no-selfR? (substG x h g) ≡ true
  nsR-subst _ _ rendG _ _ = refl
  nsR-subst x _ (rvarG y) _ nh with x ≟ y
  ... | yes _ = nh
  ... | no _ = refl
  nsR-subst x h (rmuG y g) ng nh with x ≟ y
  ... | yes _ = ng
  ... | no _ = nsR-subst x h g ng nh
  nsR-subst x h (rcomm a b ℓ A g) ng nh =
    let ¬ab , inner = nsR-open {a} {b} {ℓ} {A} {g} ng
    in nsR-close {a} {b} {ℓ} {A} {substG x h g} ¬ab (nsR-subst x h g inner nh)
  nsR-subst x h (rchoice _ bs) ng nh = nsR*-subst x h bs ng nh

  nsR*-subst : ∀ x h bs → no-selfR*? bs ≡ true → no-selfR? h ≡ true →
    no-selfR*? (substBs x h bs) ≡ true
  nsR*-subst _ _ [] _ _ = refl
  nsR*-subst x h ((_ , g) ∷ bs) eq nh =
    ∧-intro (nsR-subst x h g (left (no-selfR? g) (no-selfR*? bs) eq) nh)
            (nsR*-subst x h bs (right (no-selfR? g) (no-selfR*? bs) eq) nh)

long-substBs : ∀ x h bs → long? (substBs x h bs) ≡ long? bs
long-substBs _ _ [] = refl
long-substBs _ _ (_ ∷ []) = refl
long-substBs _ _ (_ ∷ _ ∷ _) = refl

labsR-substBs : ∀ x h bs → labsR (substBs x h bs) ≡ labsR bs
labsR-substBs _ _ [] = refl
labsR-substBs x h ((ℓ , _) ∷ bs) = cong (ℓ ∷_) (labsR-substBs x h bs)

mutual
  chR-subst : ∀ x h g → choicesR? g ≡ true → choicesR? h ≡ true →
    choicesR? (substG x h g) ≡ true
  chR-subst _ _ rendG _ _ = refl
  chR-subst x _ (rvarG y) _ chh with x ≟ y
  ... | yes _ = chh
  ... | no _ = refl
  chR-subst x h (rmuG y g) cg chh with x ≟ y
  ... | yes _ = cg
  ... | no _ = chR-subst x h g cg chh
  chR-subst x h (rcomm _ _ _ _ g) cg chh = chR-subst x h g cg chh
  chR-subst x h (rchoice p bs) cg chh =
    let lg = chR-long {p} {bs} cg
        rest = right (long? bs) (labs-distinctR bs ∧ choicesR*? bs) cg
        ld = left (labs-distinctR bs) (choicesR*? bs) rest
        cs = right (labs-distinctR bs) (choicesR*? bs) rest
        lg′ = subst (λ b → b ≡ true) (sym (long-substBs x h bs)) lg
        ld′ = subst (λ ls → labs-goG ls ≡ true) (sym (labsR-substBs x h bs)) ld
    in ∧-intro lg′ (∧-intro ld′ (chR*-subst x h bs cs chh))

  chR*-subst : ∀ x h bs → choicesR*? bs ≡ true → choicesR? h ≡ true →
    choicesR*? (substBs x h bs) ≡ true
  chR*-subst _ _ [] _ _ = refl
  chR*-subst x h ((_ , g) ∷ bs) eq chh =
    ∧-intro (chR-subst x h g (left (choicesR? g) (choicesR*? bs) eq) chh)
            (chR*-subst x h bs (right (choicesR? g) (choicesR*? bs) eq) chh)

record SubCtx (Γ Δ : GCtx) : Set where
  field
    subSome : ∀ z → isSomeStat (findCtx z Γ) ≡ true → isSomeStat (findCtx z Δ) ≡ true
    subGua  : ∀ z → isGuaStat (findCtx z Γ) ≡ true → isGuaStat (findCtx z Δ) ≡ true

subCtx-nil : ∀ Δ → SubCtx [] Δ
subCtx-nil _ = record { subSome = λ _ () ; subGua = λ _ () }

subCtx-push : ∀ y {Γ Δ} → SubCtx Γ Δ → SubCtx ((y , gung) ∷ Γ) ((y , gung) ∷ Δ)
subCtx-push y sub = record
  { subSome = λ z eq → goS z eq
  ; subGua  = λ z eq → goG z eq
  }
  where
  goS : ∀ z → isSomeStat (findCtx z ((y , gung) ∷ _)) ≡ true →
        isSomeStat (findCtx z ((y , gung) ∷ _)) ≡ true
  goS z eq with z ≟ y
  ... | yes _ = refl
  ... | no _ = SubCtx.subSome sub z eq
  goG : ∀ z → isGuaStat (findCtx z ((y , gung) ∷ _)) ≡ true →
        isGuaStat (findCtx z ((y , gung) ∷ _)) ≡ true
  goG z eq with z ≟ y
  ... | yes _ = ⊥-elim (false≢true eq)
  ... | no _ = SubCtx.subGua sub z eq

find-guard-some : ∀ z Γ → isSomeStat (findCtx z (guardCtx Γ)) ≡ isSomeStat (findCtx z Γ)
find-guard-some _ [] = refl
find-guard-some z ((x , _) ∷ Γ) with z ≟ x
... | yes _ = refl
... | no _ = find-guard-some z Γ

find-guard-gua : ∀ z Γ → isGuaStat (findCtx z (guardCtx Γ)) ≡ isSomeStat (findCtx z Γ)
find-guard-gua _ [] = refl
find-guard-gua z ((x , _) ∷ Γ) with z ≟ x
... | yes _ = refl
... | no _ = find-guard-gua z Γ

subCtx-guard : ∀ {Γ Δ} → SubCtx Γ Δ → SubCtx (guardCtx Γ) (guardCtx Δ)
subCtx-guard {Γ} {Δ} sub = record
  { subSome = λ z eq →
      subst (λ b → b ≡ true) (sym (find-guard-some z Δ))
        (SubCtx.subSome sub z (subst (λ b → b ≡ true) (find-guard-some z Γ) eq))
  ; subGua = λ z eq →
      subst (λ b → b ≡ true) (sym (find-guard-gua z Δ))
        (SubCtx.subSome sub z (subst (λ b → b ≡ true) (find-guard-gua z Γ) eq))
  }

mutual
  guardedG-weaken : ∀ {Γ Δ} → SubCtx Γ Δ → ∀ g → guardedG Γ g ≡ true → guardedG Δ g ≡ true
  guardedG-weaken _ rendG _ = refl
  guardedG-weaken sub (rvarG x) eq = SubCtx.subGua sub x eq
  guardedG-weaken sub (rmuG x g) eq = guardedG-weaken (subCtx-push x sub) g eq
  guardedG-weaken sub (rcomm _ _ _ _ g) eq = guardedG-weaken (subCtx-guard sub) g eq
  guardedG-weaken sub (rchoice _ bs) eq = guardedBs-weaken (subCtx-guard sub) bs eq

  guardedBs-weaken : ∀ {Γ Δ} → SubCtx Γ Δ → ∀ bs → guardedBs Γ bs ≡ true → guardedBs Δ bs ≡ true
  guardedBs-weaken _ [] _ = refl
  guardedBs-weaken sub ((_ , g) ∷ bs) eq =
    ∧-intro (guardedG-weaken sub g (left (guardedG _ g) (guardedBs _ bs) eq))
            (guardedBs-weaken sub bs (right (guardedG _ g) (guardedBs _ bs) eq))

record DropCtx (x : String) (Γ Δ : GCtx) : Set where
  field
    dropSome : ∀ z → ¬ (x ≡ z) → isSomeStat (findCtx z Γ) ≡ true → isSomeStat (findCtx z Δ) ≡ true
    dropGua  : ∀ z → ¬ (x ≡ z) → isGuaStat (findCtx z Γ) ≡ true → isGuaStat (findCtx z Δ) ≡ true

dropCtx-base : ∀ x s → DropCtx x ((x , s) ∷ []) []
dropCtx-base x s = record
  { dropSome = λ z ¬xz eq → ⊥-elim (go z ¬xz eq)
  ; dropGua  = λ z ¬xz eq → goG z ¬xz eq
  }
  where
  go : ∀ z → ¬ (x ≡ z) → isSomeStat (findCtx z ((x , s) ∷ [])) ≡ true → ⊥
  go z ¬xz eq with z ≟ x
  ... | yes zx = ¬xz (sym zx)
  ... | no _ = false≢true eq
  goG : ∀ z → ¬ (x ≡ z) → isGuaStat (findCtx z ((x , s) ∷ [])) ≡ true → _
  goG z ¬xz eq with z ≟ x
  ... | yes zx = ⊥-elim (¬xz (sym zx))
  ... | no _ = ⊥-elim (false≢true eq)

dropCtx-shadow : ∀ x {Γ Δ} → DropCtx x Γ Δ → SubCtx ((x , gung) ∷ Γ) ((x , gung) ∷ Δ)
dropCtx-shadow x dr = record
  { subSome = goS
  ; subGua  = goG
  }
  where
  goS : ∀ z → isSomeStat (findCtx z ((x , gung) ∷ _)) ≡ true →
        isSomeStat (findCtx z ((x , gung) ∷ _)) ≡ true
  goS z eq with z ≟ x
  ... | yes _ = refl
  ... | no ¬zx = DropCtx.dropSome dr z (≢-sym ¬zx) eq
  goG : ∀ z → isGuaStat (findCtx z ((x , gung) ∷ _)) ≡ true →
        isGuaStat (findCtx z ((x , gung) ∷ _)) ≡ true
  goG z eq with z ≟ x
  ... | yes _ = ⊥-elim (false≢true eq)
  ... | no ¬zx = DropCtx.dropGua dr z (≢-sym ¬zx) eq

dropCtx-push : ∀ x y {Γ Δ} → ¬ (x ≡ y) → DropCtx x Γ Δ → DropCtx x ((y , gung) ∷ Γ) ((y , gung) ∷ Δ)
dropCtx-push x y ¬xy dr = record
  { dropSome = goS
  ; dropGua  = goG
  }
  where
  goS : ∀ z → ¬ (x ≡ z) → isSomeStat (findCtx z ((y , gung) ∷ _)) ≡ true →
        isSomeStat (findCtx z ((y , gung) ∷ _)) ≡ true
  goS z ¬xz eq with z ≟ y
  ... | yes _ = refl
  ... | no _ = DropCtx.dropSome dr z ¬xz eq
  goG : ∀ z → ¬ (x ≡ z) → isGuaStat (findCtx z ((y , gung) ∷ _)) ≡ true →
        isGuaStat (findCtx z ((y , gung) ∷ _)) ≡ true
  goG z ¬xz eq with z ≟ y
  ... | yes _ = ⊥-elim (false≢true eq)
  ... | no _ = DropCtx.dropGua dr z ¬xz eq

dropCtx-guard : ∀ x {Γ Δ} → DropCtx x Γ Δ → DropCtx x (guardCtx Γ) (guardCtx Δ)
dropCtx-guard _ {Γ} {Δ} dr = record
  { dropSome = λ z ¬xz eq →
      subst (λ b → b ≡ true) (sym (find-guard-some z Δ))
        (DropCtx.dropSome dr z ¬xz (subst (λ b → b ≡ true) (find-guard-some z Γ) eq))
  ; dropGua = λ z ¬xz eq →
      subst (λ b → b ≡ true) (sym (find-guard-gua z Δ))
        (DropCtx.dropSome dr z ¬xz (subst (λ b → b ≡ true) (find-guard-gua z Γ) eq))
  }

mutual
  guardedG-subst : ∀ x h {Γ Δ} → DropCtx x Γ Δ → guardedG [] h ≡ true →
    ∀ g → guardedG Γ g ≡ true → guardedG Δ (substG x h g) ≡ true
  guardedG-subst _ _ _ _ rendG _ = refl
  guardedG-subst x h {Δ = Δ} dr gh (rvarG y) gu with x ≟ y
  ... | yes _ = guardedG-weaken (subCtx-nil Δ) h gh
  ... | no ¬xy = DropCtx.dropGua dr y ¬xy gu
  guardedG-subst x h dr gh (rmuG y g) gu with x ≟ y
  ... | yes refl = guardedG-weaken (dropCtx-shadow x dr) g gu
  ... | no ¬xy = guardedG-subst x h (dropCtx-push x y ¬xy dr) gh g gu
  guardedG-subst x h dr gh (rcomm _ _ _ _ g) gu =
    guardedG-subst x h (dropCtx-guard x dr) gh g gu
  guardedG-subst x h dr gh (rchoice _ bs) gu =
    guardedBs-subst x h (dropCtx-guard x dr) gh bs gu

  guardedBs-subst : ∀ x h {Γ Δ} → DropCtx x Γ Δ → guardedG [] h ≡ true →
    ∀ bs → guardedBs Γ bs ≡ true → guardedBs Δ (substBs x h bs) ≡ true
  guardedBs-subst _ _ _ _ [] _ = refl
  guardedBs-subst x h dr gh ((_ , g) ∷ bs) gu =
    ∧-intro (guardedG-subst x h dr gh g (left (guardedG _ g) (guardedBs _ bs) gu))
            (guardedBs-subst x h dr gh bs (right (guardedG _ g) (guardedBs _ bs) gu))

guardedG-unfold : ∀ {x g} → guardedG [] (rmuG x g) ≡ true →
  guardedG [] (substG x (rmuG x g) g) ≡ true
guardedG-unfold {x} {g} gu = guardedG-subst x (rmuG x g) (dropCtx-base x gung) gu g gu

row-monoR : ∀ g h r ss →
  (∀ s → ¬ (r ≡ s) → is-just (projectBinR g r s) ≡ true → is-just (projectBinR h r s) ≡ true) →
  pair-rowR g r ss ≡ true → pair-rowR h r ss ≡ true
row-monoR _ _ _ [] _ _ = refl
row-monoR g h r (s ∷ ss) hyp eq with role-eq r s
... | yes′ _ = row-monoR g h r ss hyp eq
... | no′ ¬rs =
  let pj = left (is-just (projectBinR g r s)) (pair-rowR g r ss) eq
      rest = right (is-just (projectBinR g r s)) (pair-rowR g r ss) eq
  in ∧-intro (hyp s ¬rs pj) (row-monoR g h r ss hyp rest)

all-monoR : ∀ g h rs base →
  (∀ r s → ¬ (r ≡ s) → is-just (projectBinR g r s) ≡ true → is-just (projectBinR h r s) ≡ true) →
  all-goR g rs base ≡ true → all-goR h rs base ≡ true
all-monoR _ _ [] _ _ _ = refl
all-monoR g h (r ∷ rs) base hyp eq =
  let row = left (pair-rowR g r base) (all-goR g rs base) eq
      rest = right (pair-rowR g r base) (all-goR g rs base) eq
  in ∧-intro (row-monoR g h r base (hyp r) row) (all-monoR g h rs base hyp rest)

pairs-monoR : ∀ g h rs →
  (∀ r s → ¬ (r ≡ s) → is-just (projectBinR g r s) ≡ true → is-just (projectBinR h r s) ≡ true) →
  pairsR? g rs ≡ true → pairsR? h rs ≡ true
pairs-monoR g h rs hyp = all-monoR g h rs rs hyp

pair-unfoldR : ∀ {x g r s} → ¬ (r ≡ s) → guardedG [] (rmuG x g) ≡ true →
  is-just (projectBinR (rmuG x g) r s) ≡ true →
  is-just (projectBinR (substG x (rmuG x g) g) r s) ≡ true
pair-unfoldR {x} {g} {r} {s} ¬rs gu eq with projectBinR g r s in pg
... | nothing = ⊥-elim (false≢true eq)
... | just b1 =
  let c = make-bmu x b1
      pmu : projectBinR (rmuG x g) r s ≡ just c
      pmu = cong (rmmap (make-bmu x)) pg
      clC : ClosedB c
      clC z = projectBinR-no-var z (rmuG x g) r s c ¬rs (guarded-closed {rmuG x g} gu z) pmu
  in subst (λ m → is-just m ≡ true)
       (sym (projectBinR-subst x (rmuG x g) g r s b1 c clC pg pmu)) refl

wfR-unfold : ∀ {x g rs} → WellFormedR (rmuG x g) rs →
  WellFormedR (substG x (rmuG x g) g) rs
wfR-unfold {x} {g} {rs} w =
  let gu = wfR-gua {rmuG x g} {rs} w
      cov = wfR-cov {rmuG x g} {rs} w
      ns = wfR-ns {rmuG x g} {rs} w
      ch = wfR-ch {rmuG x g} {rs} w
  in wfR-pack
       (wfR-dist {rmuG x g} {rs} w)
       (covR-subst x (rmuG x g) g rs cov cov)
       (nsR-subst x (rmuG x g) g ns ns)
       (chR-subst x (rmuG x g) g ch ch)
       (guardedG-unfold {x} {g} gu)
       (pairs-monoR (rmuG x g) (substG x (rmuG x g) g) rs
         (λ r s ¬rs → pair-unfoldR {x} {g} {r} {s} ¬rs gu)
         (wfR-pairs {rmuG x g} {rs} w))

nsR-arm : ∀ {ℓ bs g} → ArmR ℓ bs g → no-selfR*? bs ≡ true → no-selfR? g ≡ true
nsR-arm (hereR {g = g} {bs = bs}) ns = left (no-selfR? g) (no-selfR*? bs) ns
nsR-arm (thereR {h = h} {bs = bs} _ arm) ns =
  nsR-arm arm (right (no-selfR? h) (no-selfR*? bs) ns)

chR-arm : ∀ {ℓ bs g} → ArmR ℓ bs g → choicesR*? bs ≡ true → choicesR? g ≡ true
chR-arm (hereR {g = g} {bs = bs}) ch = left (choicesR? g) (choicesR*? bs) ch
chR-arm (thereR {h = h} {bs = bs} _ arm) ch =
  chR-arm arm (right (choicesR? h) (choicesR*? bs) ch)

covR-arm : ∀ {ℓ bs g rs} → ArmR ℓ bs g → coveredR*? bs rs ≡ true → coveredR? g rs ≡ true
covR-arm {rs = rs} (hereR {g = g} {bs = bs}) cov =
  left (coveredR? g rs) (coveredR*? bs rs) cov
covR-arm {rs = rs} (thereR {h = h} {bs = bs} _ arm) cov =
  covR-arm arm (right (coveredR? h rs) (coveredR*? bs rs) cov)

gua-arm : ∀ {ℓ bs g} → ArmR ℓ bs g → guardedBs [] bs ≡ true → guardedG [] g ≡ true
gua-arm (hereR {g = g} {bs = bs}) gu = left (guardedG [] g) (guardedBs [] bs) gu
gua-arm (thereR {h = h} {bs = bs} _ arm) gu =
  gua-arm arm (right (guardedG [] h) (guardedBs [] bs) gu)

rmmap-back : ∀ (f : RBin → RBin) m → is-just (rmmap f m) ≡ true → is-just m ≡ true
rmmap-back _ (just _) refl = refl
rmmap-back _ nothing ()

rmmap-fwd : ∀ (f : RBin → RBin) m → is-just m ≡ true → is-just (rmmap f m) ≡ true
rmmap-fwd _ (just _) refl = refl
rmmap-fwd _ nothing ()

keepsR : ∀ {a b r s} (A : Ty) (m : Maybe RBin)
  (ab : DecEq (a ≡ b)) (rsd : DecEq (r ≡ s))
  (ra : DecEq (r ≡ a)) (sb : DecEq (s ≡ b))
  (rb : DecEq (r ≡ b)) (sa : DecEq (s ≡ a)) →
  is-just (project-commR A m ab rsd ra sb rb sa) ≡ true → is-just m ≡ true
keepsR _ _ (yes′ _) _ _ _ _ _ ()
keepsR _ _ (no′ _) (yes′ _) _ _ _ _ ()
keepsR A m (no′ _) (no′ _) (yes′ _) (yes′ _) _ _ eq = rmmap-back (rbsend A) m eq
keepsR A m (no′ _) (no′ _) (yes′ _) (no′ _) (yes′ _) (yes′ _) eq = rmmap-back (rbrecv A) m eq
keepsR _ _ (no′ _) (no′ _) (yes′ _) (no′ _) (yes′ _) (no′ _) eq = eq
keepsR _ _ (no′ _) (no′ _) (yes′ _) (no′ _) (no′ _) _ eq = eq
keepsR A m (no′ _) (no′ _) (no′ _) _ (yes′ _) (yes′ _) eq = rmmap-back (rbrecv A) m eq
keepsR _ _ (no′ _) (no′ _) (no′ _) _ (yes′ _) (no′ _) eq = eq
keepsR _ _ (no′ _) (no′ _) (no′ _) _ (no′ _) _ eq = eq

liftsR : ∀ {a b r s} A (m : Maybe RBin)
  (ab : DecEq (a ≡ b)) (rsd : DecEq (r ≡ s))
  (ra : DecEq (r ≡ a)) (sb : DecEq (s ≡ b))
  (rb : DecEq (r ≡ b)) (sa : DecEq (s ≡ a)) →
  ¬ (a ≡ b) → ¬ (r ≡ s) →
  is-just m ≡ true →
  is-just (project-commR A m ab rsd ra sb rb sa) ≡ true
liftsR _ _ (yes′ eq) _ _ _ _ _ ¬ab _ _ = ⊥-elim (¬ab eq)
liftsR _ _ (no′ _) (yes′ eq) _ _ _ _ _ ¬rs _ = ⊥-elim (¬rs eq)
liftsR A m (no′ _) (no′ _) (yes′ _) (yes′ _) _ _ _ _ mj = rmmap-fwd (rbsend A) m mj
liftsR A m (no′ _) (no′ _) (yes′ _) (no′ _) (yes′ _) (yes′ _) _ _ mj = rmmap-fwd (rbrecv A) m mj
liftsR _ _ (no′ _) (no′ _) (yes′ _) (no′ _) (yes′ _) (no′ _) _ _ mj = mj
liftsR _ _ (no′ _) (no′ _) (yes′ _) (no′ _) (no′ _) _ _ _ mj = mj
liftsR A m (no′ _) (no′ _) (no′ _) _ (yes′ _) (yes′ _) _ _ mj = rmmap-fwd (rbrecv A) m mj
liftsR _ _ (no′ _) (no′ _) (no′ _) _ (yes′ _) (no′ _) _ _ mj = mj
liftsR _ _ (no′ _) (no′ _) (no′ _) _ (no′ _) _ _ _ mj = mj

rcons-head : ∀ m ms → is-just (rcons-m m ms) ≡ true → is-just m ≡ true
rcons-head nothing _ ()
rcons-head (just _) nothing ()
rcons-head (just _) (just _) refl = refl

rcons-tail : ∀ m ms → is-just (rcons-m m ms) ≡ true → is-just ms ≡ true
rcons-tail nothing _ ()
rcons-tail (just _) nothing ()
rcons-tail (just _) (just _) refl = refl

choice-backR : ∀ k m → is-just (project-choiceR k m) ≡ true → IsJust m
choice-backR sameR _ ()
choice-backR internal nothing ()
choice-backR internal (just _) _ = refl
choice-backR external nothing ()
choice-backR external (just _) _ = refl
choice-backR merged nothing ()
choice-backR merged (just _) _ = refl

projectsR-arm : ∀ {ℓ bs g r s} → ArmR ℓ bs g →
  is-just (projectsR bs r s) ≡ true → is-just (projectBinR g r s) ≡ true
projectsR-arm {r = r} {s = s} (hereR {g = g} {bs = bs}) eq =
  rcons-head (projectBinR g r s) (projectsR bs r s) eq
projectsR-arm {r = r} {s = s} (thereR {h = h} {bs = bs} _ arm) eq =
  projectsR-arm arm (rcons-tail (projectBinR h r s) (projectsR bs r s) eq)

wfR-comm-body : ∀ {a b ℓ A g rs} → WellFormedR (rcomm a b ℓ A g) rs → WellFormedR g rs
wfR-comm-body {a} {b} {ℓ} {A} {g} {rs} w =
  wfR-pack
    (wfR-dist {rcomm a b ℓ A g} {rs} w)
    (proj₂ (proj₂ (covR-open {a} {b} {ℓ} {A} {g} {rs} (wfR-cov {rcomm a b ℓ A g} {rs} w))))
    (proj₂ (nsR-open {a} {b} {ℓ} {A} {g} (wfR-ns {rcomm a b ℓ A g} {rs} w)))
    (wfR-ch {rcomm a b ℓ A g} {rs} w)
    (wfR-gua {rcomm a b ℓ A g} {rs} w)
    (pairs-monoR (rcomm a b ℓ A g) g rs
      (λ r s _ pj → keepsR A (projectBinR g r s)
        (role-eq a b) (role-eq r s) (role-eq r a) (role-eq s b)
        (role-eq r b) (role-eq s a) pj)
      (wfR-pairs {rcomm a b ℓ A g} {rs} w))

wfR-step : ∀ {g g′ e rs} → WellFormedR g rs → g ─[ e ]→ᵍʳ g′ → WellFormedR g′ rs
wfR-step w (g-msg _) = wfR-comm-body w
wfR-step {rchoice p bs} {g′} {rs = rs} w (g-pick arm) =
  wfR-pack
    (wfR-dist {rchoice p bs} {rs} w)
    (covR-arm {rs = rs} arm (covR-branches {p} {bs} {rs} (wfR-cov {rchoice p bs} {rs} w)))
    (nsR-arm arm (wfR-ns {rchoice p bs} {rs} w))
    (chR-arm arm (chR-star {p} {bs} (wfR-ch {rchoice p bs} {rs} w)))
    (gua-arm arm (wfR-gua {rchoice p bs} {rs} w))
    (pairs-monoR (rchoice p bs) g′ rs
      (λ r s _ eq → projectsR-arm arm
        (choice-backR (parts-of (role-eq r s) (role-eq r p) (role-eq s p))
          (projectsR bs r s) eq))
      (wfR-pairs {rchoice p bs} {rs} w))
wfR-step {rcomm a b ℓ A g} {rcomm .a .b .ℓ .A g′} {rs = rs} w (g-under st ¬ab _ _ _ _) =
  let w1 = wfR-comm-body w
      w1′ = wfR-step w1 st
      ma , mb , _ = covR-open {a} {b} {ℓ} {A} {g} {rs} (wfR-cov {rcomm a b ℓ A g} {rs} w)
  in wfR-pack
       (wfR-dist {rcomm a b ℓ A g} {rs} w)
       (covR-close {a} {b} {ℓ} {A} {g′} {rs} ma mb (wfR-cov {g′} {rs} w1′))
       (nsR-close {a} {b} {ℓ} {A} {g′} ¬ab (wfR-ns {g′} {rs} w1′))
       (wfR-ch {g′} {rs} w1′)
       (wfR-gua {g′} {rs} w1′)
       (pairs-monoR g′ (rcomm a b ℓ A g′) rs
         (λ r s ¬rs pj → liftsR A (projectBinR g′ r s)
           (role-eq a b) (role-eq r s) (role-eq r a) (role-eq s b)
           (role-eq r b) (role-eq s a) ¬ab ¬rs pj)
         (wfR-pairs {g′} {rs} w1′))
wfR-step w (g-mu st) = wfR-step (wfR-unfold w) st

fired-covR : ∀ {g g′ c d k B rs} → g ─[ msg c d k B ]→ᵍʳ g′ →
  WellFormedR g rs → mem c rs ≡ true × mem d rs ≡ true
fired-covR {rcomm a b ℓ A g′} {rs = rs} (g-msg _) w =
  let mc , md , _ = covR-open {a} {b} {ℓ} {A} {g′} {rs} (wfR-cov {rcomm a b ℓ A g′} {rs} w)
  in mc , md
fired-covR (g-under st _ _ _ _ _) w = fired-covR st (wfR-comm-body w)
fired-covR (g-mu st) w = fired-covR st (wfR-unfold w)

------------------------------------------------------------------------
-- Structural unfolding measures for head unrolling (`muDepth`) and
-- out-of-order message search (`firstActDepth`).
------------------------------------------------------------------------

muDepth : RGType → ℕ
muDepth (rmuG _ g) = suc (muDepth g)
muDepth _ = zero

allUng : GCtx → Bool
allUng [] = true
allUng ((_ , gung) ∷ Γ) = allUng Γ
allUng ((_ , ggua) ∷ _) = false

allUng-no-gua : ∀ x Γ → allUng Γ ≡ true → isGuaStat (findCtx x Γ) ≡ false
allUng-no-gua _ [] _ = refl
allUng-no-gua x ((y , gung) ∷ Γ) au with x ≟ y
... | yes _ = refl
... | no _ = allUng-no-gua x Γ au
allUng-no-gua _ ((_ , ggua) ∷ _) ()

muDepth-subst-ung : ∀ x h Γ g → allUng Γ ≡ true → guardedG Γ g ≡ true →
  muDepth (substG x h g) ≡ muDepth g
muDepth-subst-ung _ _ _ rendG _ _ = refl
muDepth-subst-ung _ _ _ (rcomm _ _ _ _ _) _ _ = refl
muDepth-subst-ung _ _ _ (rchoice _ _) _ _ = refl
muDepth-subst-ung _ _ Γ (rvarG y) au gu =
  ⊥-elim (false≢true (trans (sym (allUng-no-gua y Γ au)) gu))
muDepth-subst-ung x h Γ (rmuG y g) au gu with x ≟ y
... | yes _ = refl
... | no _ = cong suc (muDepth-subst-ung x h ((y , gung) ∷ Γ) g au gu)

muDepth-unfold : ∀ {x g} → guardedG [] (rmuG x g) ≡ true →
  muDepth (substG x (rmuG x g) g) ≡ muDepth g
muDepth-unfold {x} {g} gu = muDepth-subst-ung x (rmuG x g) ((x , gung) ∷ []) g refl gu

firstActDepth : Role → RGType → ℕ
firstActDepth _ rendG = zero
firstActDepth _ (rvarG _) = zero
firstActDepth _ (rchoice _ _) = zero
firstActDepth a (rmuG _ g) = suc (firstActDepth a g)
firstActDepth a (rcomm p q _ _ g) =
  if ok (role-eq a p) ∨ ok (role-eq a q) then zero else suc (firstActDepth a g)

spineHitsVar : Role → String → RGType → Bool
spineHitsVar _ _ rendG = false
spineHitsVar _ _ (rchoice _ _) = false
spineHitsVar _ x (rvarG y) = dec (x ≟ y)
spineHitsVar a x (rmuG y g) = if dec (x ≟ y) then false else spineHitsVar a x g
spineHitsVar a x (rcomm p q _ _ g) =
  if ok (role-eq a p) ∨ ok (role-eq a q) then false else spineHitsVar a x g

make-lmu-other-var : ∀ y x → ¬ (x ≡ y) → make-lmu y (varL x) ≡ varL x
make-lmu-other-var y x ¬xy with y ≟ x
... | yes yx = ⊥-elim (¬xy (sym yx))
... | no _ = refl

hits-varL : ∀ a x g → no-selfR? g ≡ true → spineHitsVar a x g ≡ true →
  localR g a ≡ just (varL x)
hits-varL _ _ rendG _ ()
hits-varL _ _ (rchoice _ _) _ ()
hits-varL _ x (rvarG y) _ eq with x ≟ y
... | yes refl = refl
... | no _ = ⊥-elim (false≢true eq)
hits-varL a x (rmuG y g) ns eq with x ≟ y
... | yes _ = ⊥-elim (false≢true eq)
... | no ¬xy rewrite hits-varL a x g ns eq | make-lmu-other-var y x ¬xy = refl
hits-varL a x (rcomm p q _ _ g) ns eq with role-eq a p | role-eq a q
... | yes′ _ | _ = ⊥-elim (false≢true eq)
... | no′ _ | yes′ _ = ⊥-elim (false≢true eq)
... | no′ _ | no′ _ with role-eq p q
...   | yes′ _ = ⊥-elim (true≢false (sym ns))
...   | no′ _ = hits-varL a x g ns eq

depth-subst : ∀ a x h g → spineHitsVar a x g ≡ false →
  firstActDepth a (substG x h g) ≡ firstActDepth a g
depth-subst _ _ _ rendG _ = refl
depth-subst _ _ _ (rchoice _ _) _ = refl
depth-subst _ x _ (rvarG y) eq with x ≟ y
... | yes _ = ⊥-elim (true≢false eq)
... | no _ = refl
depth-subst a x h (rmuG y g) eq with x ≟ y
... | yes _ = refl
... | no _ = cong suc (depth-subst a x h g eq)
depth-subst a x h (rcomm p q _ _ g) eq with role-eq a p | role-eq a q
... | yes′ _ | _ = refl
... | no′ _ | yes′ _ = refl
... | no′ _ | no′ _ = cong suc (depth-subst a x h g eq)

------------------------------------------------------------------------
-- Conservative extension over finite `GType` (`Muro.Choreo` and
-- `Muro.ChoreoLive`).
------------------------------------------------------------------------

embedBin : Bin → RBin
embedBin bend = rbend
embedBin (bsend A b) = rbsend A (embedBin b)
embedBin (brecv A b) = rbrecv A (embedBin b)
embedBin (bchoose b c) = rbchoose (embedBin b) (embedBin c)
embedBin (bbranch b c) = rbbranch (embedBin b) (embedBin c)

embedBin-inj : ∀ {b c} → embedBin b ≡ embedBin c → b ≡ c
embedBin-inj {bend} {bend} _ = refl
embedBin-inj {bend} {bsend _ _} ()
embedBin-inj {bend} {brecv _ _} ()
embedBin-inj {bend} {bchoose _ _} ()
embedBin-inj {bend} {bbranch _ _} ()
embedBin-inj {bsend _ _} {bend} ()
embedBin-inj {bsend _ b} {bsend _ c} eq =
  let eA , eb = rbsend-inj eq in cong₂ bsend eA (embedBin-inj eb)
embedBin-inj {bsend _ _} {brecv _ _} ()
embedBin-inj {bsend _ _} {bchoose _ _} ()
embedBin-inj {bsend _ _} {bbranch _ _} ()
embedBin-inj {brecv _ _} {bend} ()
embedBin-inj {brecv _ _} {bsend _ _} ()
embedBin-inj {brecv _ b} {brecv _ c} eq =
  let eA , eb = rbrecv-inj eq in cong₂ brecv eA (embedBin-inj eb)
embedBin-inj {brecv _ _} {bchoose _ _} ()
embedBin-inj {brecv _ _} {bbranch _ _} ()
embedBin-inj {bchoose _ _} {bend} ()
embedBin-inj {bchoose _ _} {bsend _ _} ()
embedBin-inj {bchoose _ _} {brecv _ _} ()
embedBin-inj {bchoose b₁ b₂} {bchoose c₁ c₂} eq =
  let e₁ , e₂ = rbchoose-inj eq in cong₂ bchoose (embedBin-inj e₁) (embedBin-inj e₂)
embedBin-inj {bchoose _ _} {bbranch _ _} ()
embedBin-inj {bbranch _ _} {bend} ()
embedBin-inj {bbranch _ _} {bsend _ _} ()
embedBin-inj {bbranch _ _} {brecv _ _} ()
embedBin-inj {bbranch _ _} {bchoose _ _} ()
embedBin-inj {bbranch b₁ b₂} {bbranch c₁ c₂} eq =
  let e₁ , e₂ = rbbranch-inj eq in cong₂ bbranch (embedBin-inj e₁) (embedBin-inj e₂)

ok-rbin-embed : ∀ b c → ok (rbin-eq (embedBin b) (embedBin c)) ≡ ok (bin-eq b c)
ok-rbin-embed b c with rbin-eq (embedBin b) (embedBin c) | bin-eq b c
... | yes′ _ | yes′ _ = refl
... | yes′ eq | no′ ¬e = ⊥-elim (¬e (embedBin-inj eq))
... | no′ ¬e | yes′ eq = ⊥-elim (¬e (cong embedBin eq))
... | no′ _ | no′ _ = refl

rmmap-embed-send : ∀ A m → rmmap (rbsend A) (mapL embedBin m) ≡ mapL embedBin (mmap (bsend A) m)
rmmap-embed-send _ nothing = refl
rmmap-embed-send _ (just _) = refl

rmmap-embed-recv : ∀ A m → rmmap (rbrecv A) (mapL embedBin m) ≡ mapL embedBin (mmap (brecv A) m)
rmmap-embed-recv _ nothing = refl
rmmap-embed-recv _ (just _) = refl

project-endR-embed : ∀ {r s} (d : DecEq (r ≡ s)) →
  project-endR d ≡ mapL embedBin (project-end d)
project-endR-embed d with ok d
... | true = refl
... | false = refl

project-commR-embed : ∀ {a b r s} A m
  (ab : DecEq (a ≡ b)) (rs : DecEq (r ≡ s))
  (ra : DecEq (r ≡ a)) (sb : DecEq (s ≡ b))
  (rb : DecEq (r ≡ b)) (sa : DecEq (s ≡ a)) →
  project-commR A (mapL embedBin m) ab rs ra sb rb sa ≡
  mapL embedBin (project-comm A m ab rs ra sb rb sa)
project-commR-embed A m ab rs ra sb rb sa with ok ab
... | true = refl
... | false with ok rs
...   | true = refl
...   | false with ok ra ∧ ok sb
...     | true = rmmap-embed-send A m
...     | false with ok rb ∧ ok sa
...       | true = rmmap-embed-recv A m
...       | false = refl

nestcR-embed : ∀ b c ds →
  nestcR (embedBin b) (embedBin c) (map embedBin ds) ≡ embedBin (nestc b c ds)
nestcR-embed _ _ [] = refl
nestcR-embed b c (d ∷ ds) = cong (rbchoose (embedBin b)) (nestcR-embed c d ds)

nestbR-embed : ∀ b c ds →
  nestbR (embedBin b) (embedBin c) (map embedBin ds) ≡ embedBin (nestb b c ds)
nestbR-embed _ _ [] = refl
nestbR-embed b c (d ∷ ds) = cong (rbbranch (embedBin b)) (nestbR-embed c d ds)

nest-chooseR-embed : ∀ cs →
  nest-chooseR (map embedBin cs) ≡ mapL embedBin (nest-choose cs)
nest-chooseR-embed [] = refl
nest-chooseR-embed (_ ∷ []) = refl
nest-chooseR-embed (b ∷ c ∷ ds) = cong just (nestcR-embed b c ds)

nest-branchR-embed : ∀ cs →
  nest-branchR (map embedBin cs) ≡ mapL embedBin (nest-branch cs)
nest-branchR-embed [] = refl
nest-branchR-embed (_ ∷ []) = refl
nest-branchR-embed (b ∷ c ∷ ds) = cong just (nestbR-embed b c ds)

merge-fromR-embed : ∀ b xs →
  merge-fromR (embedBin b) (map embedBin xs) ≡ mapL embedBin (merge-from b xs)
merge-fromR-embed _ [] = refl
merge-fromR-embed b (x ∷ xs) rewrite ok-rbin-embed b x with ok (bin-eq b x)
... | false = refl
... | true = merge-fromR-embed b xs

merge-allR-embed : ∀ cs →
  merge-allR (map embedBin cs) ≡ mapL embedBin (merge-all cs)
merge-allR-embed [] = refl
merge-allR-embed (_ ∷ []) = refl
merge-allR-embed (b ∷ x ∷ xs) = merge-fromR-embed b (x ∷ xs)

project-choiceR-embed : ∀ k m →
  project-choiceR k (mapL (map embedBin) m) ≡ mapL embedBin (project-choice k m)
project-choiceR-embed sameR nothing = refl
project-choiceR-embed sameR (just _) = refl
project-choiceR-embed internal nothing = refl
project-choiceR-embed internal (just cs) = nest-chooseR-embed cs
project-choiceR-embed external nothing = refl
project-choiceR-embed external (just cs) = nest-branchR-embed cs
project-choiceR-embed merged nothing = refl
project-choiceR-embed merged (just cs) = merge-allR-embed cs

rcons-embed : ∀ m ms →
  rcons-m (mapL embedBin m) (mapL (map embedBin) ms) ≡
  mapL (map embedBin) (cons-m m ms)
rcons-embed nothing _ = refl
rcons-embed (just _) nothing = refl
rcons-embed (just _) (just _) = refl

mutual
  projectBinR-embedG : ∀ g r s →
    projectBinR (embedG g) r s ≡ mapL embedBin (projectBin g r s)
  projectBinR-embedG endG r s = project-endR-embed (role-eq r s)
  projectBinR-embedG (comm a b _ A g) r s
    rewrite projectBinR-embedG g r s =
    project-commR-embed A (projectBin g r s)
      (role-eq a b) (role-eq r s)
      (role-eq r a) (role-eq s b)
      (role-eq r b) (role-eq s a)
  projectBinR-embedG (choice p bs) r s
    rewrite projectsR-embedBs bs r s =
    project-choiceR-embed (parts-of (role-eq r s) (role-eq r p) (role-eq s p))
      (projects bs r s)

  projectsR-embedBs : ∀ bs r s →
    projectsR (embedBs bs) r s ≡ mapL (map embedBin) (projects bs r s)
  projectsR-embedBs [] _ _ = refl
  projectsR-embedBs ((_ , g) ∷ bs) r s
    rewrite projectBinR-embedG g r s | projectsR-embedBs bs r s =
    rcons-embed (projectBin g r s) (projects bs r s)

mutual
  embedLocal : Local → RLocal
  embedLocal fendL = endL
  embedLocal (fsendL q ℓ A k) = sendL q ℓ A (embedLocal k)
  embedLocal (frecvL q ℓ A k) = recvL q ℓ A (embedLocal k)
  embedLocal (fselL as) = selL (embedArmsL as)
  embedLocal (fbraL q as) = braL q (embedArmsL as)

  embedArmsL : List (String × Local) → List (String × RLocal)
  embedArmsL [] = []
  embedArmsL ((ℓ , k) ∷ as) = (ℓ , embedLocal k) ∷ embedArmsL as

mapL-comp : ∀ {A B C : Set} (f : B → C) (g : A → B) (m : Maybe A) →
  mapL f (mapL g m) ≡ mapL (λ x → f (g x)) m
mapL-comp _ _ nothing = refl
mapL-comp _ _ (just _) = refl

local-commR-embed : ∀ {r} a b ℓ A
  (ab : DecEq (a ≡ b)) (ra : DecEq (r ≡ a)) (rb : DecEq (r ≡ b)) m →
  local-commR a b ℓ A ab ra rb (mapL embedLocal m) ≡
  mapL embedLocal (local-comm a b ℓ A ab ra rb m)
local-commR-embed _ _ _ _ (yes′ _) _ _ _ = refl
local-commR-embed _ b ℓ A (no′ _) (yes′ _) _ m =
  trans (mapL-comp (sendL b ℓ A) embedLocal m)
        (sym (mapL-comp embedLocal (fsendL b ℓ A) m))
local-commR-embed a _ ℓ A (no′ _) (no′ _) (yes′ _) m =
  trans (mapL-comp (recvL a ℓ A) embedLocal m)
        (sym (mapL-comp embedLocal (frecvL a ℓ A) m))
local-commR-embed _ _ _ _ (no′ _) (no′ _) (no′ _) _ = refl

two-embedArmsL : ∀ as → two (embedArmsL as) ≡ mapL embedArmsL (two as)
two-embedArmsL [] = refl
two-embedArmsL (_ ∷ []) = refl
two-embedArmsL (_ ∷ _ ∷ _) = refl

local-choiceR-embed : ∀ {r} p (rp : DecEq (r ≡ p)) m →
  local-choiceR p rp (mapL embedArmsL m) ≡
  mapL embedLocal (local-choice p rp m)
local-choiceR-embed _ (yes′ _) nothing = refl
local-choiceR-embed _ (yes′ _) (just as)
  rewrite two-embedArmsL as =
  trans (mapL-comp selL embedArmsL (two as))
        (sym (mapL-comp embedLocal fselL (two as)))
local-choiceR-embed _ (no′ _) nothing = refl
local-choiceR-embed p (no′ _) (just as)
  rewrite two-embedArmsL as =
  trans (mapL-comp (braL p) embedArmsL (two as))
        (sym (mapL-comp embedLocal (fbraL p) (two as)))

consLR-embed : ∀ ℓ m ms →
  consLR ℓ (mapL embedLocal m) (mapL embedArmsL ms) ≡
  mapL embedArmsL (consL ℓ m ms)
consLR-embed _ nothing _ = refl
consLR-embed _ (just _) nothing = refl
consLR-embed _ (just _) (just _) = refl

mutual
  localR-embedG : ∀ g r → localR (embedG g) r ≡ mapL embedLocal (local g r)
  localR-embedG endG _ = refl
  localR-embedG (comm a b ℓ A g) r rewrite localR-embedG g r =
    local-commR-embed a b ℓ A (role-eq a b) (role-eq r a) (role-eq r b) (local g r)
  localR-embedG (choice p bs) r rewrite localsR-embedBs bs r =
    local-choiceR-embed p (role-eq r p) (locals bs r)

  localsR-embedBs : ∀ bs r → localsR (embedBs bs) r ≡ mapL embedArmsL (locals bs r)
  localsR-embedBs [] _ = refl
  localsR-embedBs ((ℓ , g) ∷ bs) r rewrite localR-embedG g r | localsR-embedBs bs r =
    consLR-embed ℓ (local g r) (locals bs r)

mutual
  coveredR-embedG : ∀ g rs → coveredR? (embedG g) rs ≡ covered? g rs
  coveredR-embedG endG _ = refl
  coveredR-embedG (comm a b _ _ g) rs =
    cong (λ c → mem a rs ∧ (mem b rs ∧ c)) (coveredR-embedG g rs)
  coveredR-embedG (choice p bs) rs =
    cong (λ c → mem p rs ∧ c) (coveredR*-embedBs bs rs)

  coveredR*-embedBs : ∀ bs rs → coveredR*? (embedBs bs) rs ≡ covered*? bs rs
  coveredR*-embedBs [] _ = refl
  coveredR*-embedBs ((_ , g) ∷ bs) rs =
    cong₂ _∧_ (coveredR-embedG g rs) (coveredR*-embedBs bs rs)

mutual
  no-selfR-embedG : ∀ g → no-selfR? (embedG g) ≡ no-self? g
  no-selfR-embedG endG = refl
  no-selfR-embedG (comm a b _ _ g) =
    cong (λ c → not (ok (role-eq a b)) ∧ c) (no-selfR-embedG g)
  no-selfR-embedG (choice _ bs) = no-selfR*-embedBs bs

  no-selfR*-embedBs : ∀ bs → no-selfR*? (embedBs bs) ≡ no-self*? bs
  no-selfR*-embedBs [] = refl
  no-selfR*-embedBs ((_ , g) ∷ bs) =
    cong₂ _∧_ (no-selfR-embedG g) (no-selfR*-embedBs bs)

long-embedBs : ∀ bs → long? (embedBs bs) ≡ long? bs
long-embedBs [] = refl
long-embedBs (_ ∷ []) = refl
long-embedBs (_ ∷ _ ∷ _) = refl

labsR-embedBs : ∀ bs → labsR (embedBs bs) ≡ labsG bs
labsR-embedBs [] = refl
labsR-embedBs ((ℓ , _) ∷ bs) = cong (ℓ ∷_) (labsR-embedBs bs)

labs-distinctR-embedBs : ∀ bs → labs-distinctR (embedBs bs) ≡ labs-distinct bs
labs-distinctR-embedBs bs = cong labs-goG (labsR-embedBs bs)

mutual
  choicesR-embedG : ∀ g → choicesR? (embedG g) ≡ choices? g
  choicesR-embedG endG = refl
  choicesR-embedG (comm _ _ _ _ g) = choicesR-embedG g
  choicesR-embedG (choice _ bs) =
    cong₂ _∧_ (long-embedBs bs)
      (cong₂ _∧_ (labs-distinctR-embedBs bs) (choicesR*-embedBs bs))

  choicesR*-embedBs : ∀ bs → choicesR*? (embedBs bs) ≡ choices*? bs
  choicesR*-embedBs [] = refl
  choicesR*-embedBs ((_ , g) ∷ bs) =
    cong₂ _∧_ (choicesR-embedG g) (choicesR*-embedBs bs)

mutual
  guardedG-embedG : ∀ Γ g → guardedG Γ (embedG g) ≡ true
  guardedG-embedG _ endG = refl
  guardedG-embedG Γ (comm _ _ _ _ g) = guardedG-embedG (guardCtx Γ) g
  guardedG-embedG Γ (choice _ bs) = guardedBs-embedBs (guardCtx Γ) bs

  guardedBs-embedBs : ∀ Γ bs → guardedBs Γ (embedBs bs) ≡ true
  guardedBs-embedBs _ [] = refl
  guardedBs-embedBs Γ ((_ , g) ∷ bs) =
    ∧-intro (guardedG-embedG Γ g) (guardedBs-embedBs Γ bs)

is-just-mapL : ∀ {A B : Set} (f : A → B) (m : Maybe A) → is-just (mapL f m) ≡ is-just m
is-just-mapL _ nothing = refl
is-just-mapL _ (just _) = refl

pair-rowR-embedG : ∀ g r ss → pair-rowR (embedG g) r ss ≡ pair-row g r ss
pair-rowR-embedG _ _ [] = refl
pair-rowR-embedG g r (s ∷ ss) with ok (role-eq r s)
... | true = pair-rowR-embedG g r ss
... | false rewrite projectBinR-embedG g r s | is-just-mapL embedBin (projectBin g r s) =
  cong (is-just (projectBin g r s) ∧_) (pair-rowR-embedG g r ss)

all-goR-embedG : ∀ g rs base → all-goR (embedG g) rs base ≡ all-go g rs base
all-goR-embedG _ [] _ = refl
all-goR-embedG g (r ∷ rs) base =
  cong₂ _∧_ (pair-rowR-embedG g r base) (all-goR-embedG g rs base)

pairsR-embedG : ∀ g rs → pairsR? (embedG g) rs ≡ pairs? g rs
pairsR-embedG g rs = all-goR-embedG g rs rs

gua-tailR-embedG : ∀ g rs → gua-tailR (embedG g) rs ≡ pairs? g rs
gua-tailR-embedG g rs rewrite guardedG-embedG [] g = pairsR-embedG g rs

wfR-ok-embedG : ∀ g rs → wfR-ok (embedG g) rs ≡ wf-ok g rs
wfR-ok-embedG g rs =
  cong (distinct? rs ∧_)
    (cong₂ _∧_ (coveredR-embedG g rs)
      (cong₂ _∧_ (no-selfR-embedG g)
        (cong₂ _∧_ (choicesR-embedG g) (gua-tailR-embedG g rs))))

wf-to-wfR : ∀ {g rs} → WellFormed g rs → WellFormedR (embedG g) rs
wf-to-wfR {g} {rs} w = wfR (trans (wfR-ok-embedG g rs) w)

wfR-to-wf : ∀ {g rs} → WellFormedR (embedG g) rs → WellFormed g rs
wfR-to-wf {g} {rs} w = trans (sym (wfR-ok-embedG g rs)) (wfR-proof w)

embedArm : ∀ {ℓ bs g} → Arm ℓ bs g → ArmR ℓ (embedBs bs) (embedG g)
embedArm here = hereR
embedArm (there ¬k arm) = thereR ¬k (embedArm arm)

unembedArm : ∀ {ℓ} bs {h} → ArmR ℓ (embedBs bs) h →
             Σ GType (λ g → h ≡ embedG g × Arm ℓ bs g)
unembedArm [] ()
unembedArm ((_ , g) ∷ _) hereR = g , refl , here
unembedArm ((_ , _) ∷ bs) (thereR ¬k arm) =
  let g′ , eq , a′ = unembedArm bs arm
  in g′ , eq , there ¬k a′

embedG-step : ∀ {g g′ e} → g ─[ e ]→ᵍ g′ → embedG g ─[ e ]→ᵍʳ embedG g′
embedG-step (fg-msg ¬ab) = g-msg ¬ab
embedG-step (fg-pick arm) = g-pick (embedArm arm)
embedG-step (fg-under st ¬ab ¬ca ¬cb ¬da ¬db) =
  g-under (embedG-step st) ¬ab ¬ca ¬cb ¬da ¬db

embedG-unstep : ∀ g {h e} → embedG g ─[ e ]→ᵍʳ h →
                Σ GType (λ g′ → h ≡ embedG g′ × (g ─[ e ]→ᵍ g′))
embedG-unstep endG ()
embedG-unstep (comm _ _ _ _ g) (g-msg ¬ab) = g , refl , fg-msg ¬ab
embedG-unstep (comm a b ℓ A g) (g-under st ¬ab ¬ca ¬cb ¬da ¬db) =
  let g′ , eq , st′ = embedG-unstep g st
  in comm a b ℓ A g′ , cong (rcomm a b ℓ A) eq , fg-under st′ ¬ab ¬ca ¬cb ¬da ¬db
embedG-unstep (choice _ bs) (g-pick arm) =
  let g′ , eq , arm′ = unembedArm bs arm
  in g′ , eq , fg-pick arm′
