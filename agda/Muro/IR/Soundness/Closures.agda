------------------------------------------------------------------------
-- Elaboration soundness for the closure image (`closures: true`).
--
-- The fragment. `L Γ A` is a typed term over a context of live binder
-- types and erased binders. Its types are Nat, Unit, live arrows
-- (`tArr`, a Π whose quantity is affine or reuse), and erased Πs
-- (`tEra D B`, the type `Π (- _ : D) → B` for any closed domain D). It
-- is built from
--   ze, su, one, var,
--   lam (`lLam`, a live λ),
--   app (`lApp`, any function term applied to an argument),
--   an erased λ (`lELam`, the source term `lam erased D b`),
--   an erased application (`lEApp g a`, any term `g` of an erased-Π
--   type applied to `a`; `a` is any source term), and
--   an erased λ applied to its argument (`lDrop D a b`, the source term
--   `app (lam erased D b) a`; D and a are any source terms).
-- `⌈_⌉` embeds it into `Tm`. An application whose head is a λ is the
-- let path of the elaborator, a variable head is the `Appv` path, and a
-- λ with no argument is a `Lam` value. Spines of any length are covered,
-- with live and erased arguments in any order, and a binder of any of
-- these types, including one whose type starts with or contains erased
-- Πs, is applied along its type.
--
-- Source evaluation `sev` is call by value with fuel. A λ is a closure
-- over the source environment. An application evaluates the function,
-- then the argument, then spends one unit of fuel and runs the body.
-- An erased binder has no run value: an erased λ is its body, and an
-- erased application is its function. Neither reads the erased
-- argument or spends fuel.
--
-- `V A v w` relates a source value to an image value at type A: equal
-- numerals at Nat, `ttS`/`ttC` at Unit, at `tArr q A B` every related
-- argument pair applies, at every fuel at which the source application
-- succeeds, to a related result at the same fuel, and at `tEra D B` the
-- relation at B. `RelC env ρ` says each live source binder is
-- `V`-related to the image value its `cfresh` name looks up to in
-- `env`. Other names in `env` are unconstrained.
--
-- `toIR-closures-open`: if `elaborateC` maps `t` to `tm` in the context
-- `cxOf Γ`, `RelC env ρ`, and `sev f ρ t ≡ just v`, then
-- `evC f env tm ≡ just w` with `V A v w`. The image needs no more fuel
-- than the source: a λ applied directly is a `Let` and spends nothing.
-- `toIR-closures` is the closed case. `toIR-closures-nat` reads off the
-- numeral at Nat. `toIR-closures-lay`: the layout returned is the
-- layout of the type.
--
-- Erased arguments. `lDrop-sev-irr` and `lDrop-elab-irr` say the source
-- value and the image of an erased application of a λ do not depend on
-- the erased domain or argument. `applyValueC-erased-irr` says the same
-- of a value applied at an erased Π whose codomain is a fragment type,
-- and `elabC-var-erased-irr` of a variable of erased-Π type applied to
-- its erased argument and one more argument. `Muro.IR.Closures` proves
-- the elaborator side at the head of any spine (`applyC-erased-irr`,
-- `elabC-erased-irr`, `elabC-erased-spine-irr`), inside a value λ
-- (`lam-erased-irr`), in a Π layout (`layC-erased-irr`), and at a value
-- (`applyValueC-erased-step`, `applyValueC-erased-rec`).
--
-- Not in the fragment: pairs, matches, words, definitions,
-- constructors, streams, type variables, and the IR passes.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.IR.Soundness.Closures where

open import Agda.Builtin.String.Properties using (primStringFromListInjective)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Char.Base using (Char)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Base as F
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; <⇒≢; n≤1+n)
open import Data.Nat.Show using (charsInBase)
open import Data.Nat.Show.Properties using (charsInBase-injective)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String; fromList)
open import Data.String.Properties using (_≟_)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using (yes; no)

open import Muro.Base
open import Muro.Syntax
open import Muro.Subst using (closed)
open import Muro.IR using (IRGrade; affineG; reuseG; qtyGrade; size)
open import Muro.IR.Closures

------------------------------------------------------------------------
-- Names.
------------------------------------------------------------------------

ixName : ℕ → String
ixName n = fromList ('b' ∷ charsInBase 10 n)

cons-tail : ∀ {x y : Char} {xs ys} → (x ∷ xs) ≡ (y ∷ ys) → xs ≡ ys
cons-tail refl = refl

ixName-inj : ∀ m n → ixName m ≡ ixName n → m ≡ n
ixName-inj m n eq =
  charsInBase-injective 10 m n (cons-tail (primStringFromListInjective _ _ eq))

ix-ne : ∀ {m n} → m < n → ixName m ≢ ixName n
ix-ne lt eq = <⇒≢ lt (ixName-inj _ _ eq)

clook-hit : ∀ {x v e} → clook ((x , v) ∷ e) x ≡ just v
clook-hit {x} with x ≟ x
... | yes _ = refl
... | no ¬eq = ⊥-elim (¬eq refl)

clook-skip : ∀ {x y v e} → x ≢ y → clook ((y , v) ∷ e) x ≡ clook e x
clook-skip {x} {y} ne with x ≟ y
... | yes eq = ⊥-elim (ne eq)
... | no _ = refl

------------------------------------------------------------------------
-- Inversion of the two binds.
------------------------------------------------------------------------

bindR-inv : ∀ {A B : Set} (r : Result A) (k : A → Result B) {y} →
  (r >>= k) ≡ ok y → Σ A (λ x → r ≡ ok x × k x ≡ ok y)
bindR-inv (ok x) k eq = x , refl , eq
bindR-inv (fail _) k ()

ok-inj : ∀ {A : Set} {x y : A} → ok x ≡ ok y → x ≡ y
ok-inj refl = refl

------------------------------------------------------------------------
-- Types, contexts, and the fragment.
------------------------------------------------------------------------

data LQ : Set where
  lAff lReuse : LQ

lq : LQ → Qty
lq lAff   = affine
lq lReuse = reuse

data Ty : Set where
  tNat tUnit : Ty
  tArr : LQ → Ty → Ty → Ty
  tEra : Tm 0 → Ty → Ty

⌊_⌋ : Ty → ∀ {n} → Tm n
⌊ tNat ⌋ = nat
⌊ tUnit ⌋ = unit
⌊ tArr q A B ⌋ = pi (lq q) ⌊ A ⌋ ⌊ B ⌋
⌊ tEra D B ⌋ = pi erased (closed D) ⌊ B ⌋

layT : Ty → CLay
layT tNat = natL
layT tUnit = unitL
layT (tArr _ A B) = fnL (layT A) (layT B)
layT (tEra _ B) = layT B

layC-ty : ∀ A {n} → layC (⌊ A ⌋ {n}) ≡ ok (layT A)
layC-ty tNat = refl
layC-ty tUnit = refl
layC-ty (tArr lAff A B) {n} rewrite layC-ty A {n} | layC-ty B {suc n} = refl
layC-ty (tArr lReuse A B) {n} rewrite layC-ty A {n} | layC-ty B {suc n} = refl
layC-ty (tEra D B) {n} = layC-ty B {suc n}

layC-inv : ∀ A {n} {l} → layC (⌊ A ⌋ {n}) ≡ ok l → l ≡ layT A
layC-inv A {n} eq = ok-inj (trans (sym eq) (layC-ty A {n}))

-- A type's layout is never opaque, so the argument layout is not read.
bindLay-ty : ∀ A l → bindLay (layT A) l ≡ layT A
bindLay-ty tNat _ = refl
bindLay-ty tUnit _ = refl
bindLay-ty (tArr _ _ _) _ = refl
bindLay-ty (tEra _ B) l = bindLay-ty B l

infixl 5 _▹_

data Cx : Set where
  ∅   : Cx
  _▹_ : Cx → Ty → Cx
  drp : Cx → Cx

len : Cx → ℕ
len ∅ = zero
len (Γ ▹ _) = suc (len Γ)
len (drp Γ) = suc (len Γ)

data Ix : Cx → Ty → Set where
  here  : ∀ {Γ A} → Ix (Γ ▹ A) A
  there : ∀ {Γ A B} → Ix Γ A → Ix (Γ ▹ B) A
  skip  : ∀ {Γ A} → Ix Γ A → Ix (drp Γ) A

ixFin : ∀ {Γ A} → Ix Γ A → Fin (len Γ)
ixFin here = F.zero
ixFin (there i) = F.suc (ixFin i)
ixFin (skip i) = F.suc (ixFin i)

data L : Cx → Ty → Set where
  lZe   : ∀ {Γ} → L Γ tNat
  lSu   : ∀ {Γ} → L Γ tNat → L Γ tNat
  lOne  : ∀ {Γ} → L Γ tUnit
  lVar  : ∀ {Γ A} → Ix Γ A → L Γ A
  lLam  : ∀ {Γ A B} (q : LQ) → L (Γ ▹ A) B → L Γ (tArr q A B)
  lApp  : ∀ {Γ q A B} → L Γ (tArr q A B) → L Γ A → L Γ B
  lDrop : ∀ {Γ B} (D a : Tm (len Γ)) → L (drp Γ) B → L Γ B
  lELam : ∀ {Γ D B} → L (drp Γ) B → L Γ (tEra D B)
  lEApp : ∀ {Γ D B} → L Γ (tEra D B) → Tm (len Γ) → L Γ B

⌈_⌉ : ∀ {Γ A} → L Γ A → Tm (len Γ)
⌈ lZe ⌉ = ze
⌈ lSu t ⌉ = su ⌈ t ⌉
⌈ lOne ⌉ = one
⌈ lVar i ⌉ = var (ixFin i)
⌈ lLam {A = A} q b ⌉ = lam (lq q) ⌊ A ⌋ ⌈ b ⌉
⌈ lApp f a ⌉ = app ⌈ f ⌉ ⌈ a ⌉
⌈ lDrop D a b ⌉ = app (lam erased D ⌈ b ⌉) a
⌈ lELam {D = D} b ⌉ = lam erased (closed D) ⌈ b ⌉
⌈ lEApp g a ⌉ = app ⌈ g ⌉ a

------------------------------------------------------------------------
-- Source values and source evaluation.
------------------------------------------------------------------------

infixl 5 _s∷_

mutual
  data SVal : Set where
    natS : ℕ → SVal
    ttS  : SVal
    cloS : ∀ {Γ A B} → SEnv Γ → LQ → L (Γ ▹ A) B → SVal

  data SEnv : Cx → Set where
    s∅   : SEnv ∅
    _s∷_ : ∀ {Γ A} → SEnv Γ → SVal → SEnv (Γ ▹ A)
    s∘   : ∀ {Γ} → SEnv Γ → SEnv (drp Γ)

slook : ∀ {Γ A} → SEnv Γ → Ix Γ A → SVal
slook (ρ s∷ v) here = v
slook (ρ s∷ _) (there i) = slook ρ i
slook (s∘ ρ) (skip i) = slook ρ i

bindS : Maybe SVal → (SVal → Maybe SVal) → Maybe SVal
bindS nothing  _ = nothing
bindS (just v) k = k v

bindS-inv : ∀ (m : Maybe SVal) (k : SVal → Maybe SVal) {y} →
  bindS m k ≡ just y → Σ SVal (λ x → m ≡ just x × k x ≡ just y)
bindS-inv (just x) k eq = x , refl , eq
bindS-inv nothing k ()

sucS : Maybe SVal → Maybe SVal
sucS (just (natS n)) = just (natS (suc n))
sucS _ = nothing

mutual
  sev : ℕ → ∀ {Γ A} → SEnv Γ → L Γ A → Maybe SVal
  sev f ρ lZe = just (natS 0)
  sev f ρ (lSu t) = sucS (sev f ρ t)
  sev f ρ lOne = just ttS
  sev f ρ (lVar i) = just (slook ρ i)
  sev f ρ (lLam q b) = just (cloS ρ q b)
  sev f ρ (lApp g a) = sappM f (sev f ρ g) (sev f ρ a)
  sev f ρ (lDrop _ _ b) = sev f (s∘ ρ) b
  sev f ρ (lELam b) = sev f (s∘ ρ) b
  sev f ρ (lEApp g _) = sev f ρ g

  sappM : ℕ → Maybe SVal → Maybe SVal → Maybe SVal
  sappM f (just g) (just a) = sapp f g a
  sappM _ _ _ = nothing

  sapp : ℕ → SVal → SVal → Maybe SVal
  sapp zero _ _ = nothing
  sapp (suc f) (cloS ρ q b) a = sev f (ρ s∷ a) b
  sapp (suc f) _ _ = nothing

-- One more unit of fuel does not change a successful source result.
mutual
  sev-mono : ∀ f {Γ A} (ρ : SEnv Γ) (t : L Γ A) {v} →
    sev f ρ t ≡ just v → sev (suc f) ρ t ≡ just v
  sev-mono f ρ lZe eq = eq
  sev-mono f ρ lOne eq = eq
  sev-mono f ρ (lVar i) eq = eq
  sev-mono f ρ (lLam q b) eq = eq
  sev-mono f ρ (lDrop _ _ b) eq = sev-mono f (s∘ ρ) b eq
  sev-mono f ρ (lELam b) eq = sev-mono f (s∘ ρ) b eq
  sev-mono f ρ (lEApp g _) eq = sev-mono f ρ g eq
  sev-mono f ρ (lSu t) eq with sev f ρ t in e
  ... | just (natS n) rewrite sev-mono f ρ t e = eq
  ... | just ttS = ⊥-elim (nj eq)
    where nj : nothing ≡ just _ → ⊥
          nj ()
  ... | just (cloS _ _ _) = ⊥-elim (nj eq)
    where nj : nothing ≡ just _ → ⊥
          nj ()
  ... | nothing = ⊥-elim (nj eq)
    where nj : nothing ≡ just _ → ⊥
          nj ()
  sev-mono f ρ (lApp g a) eq with sev f ρ g in eg | sev f ρ a in ea
  ... | just gv | just av
    rewrite sev-mono f ρ g eg | sev-mono f ρ a ea = sapp-mono f gv av eq
  ... | just _ | nothing = ⊥-elim (nj eq)
    where nj : nothing ≡ just _ → ⊥
          nj ()
  ... | nothing | _ = ⊥-elim (nj eq)
    where nj : nothing ≡ just _ → ⊥
          nj ()

  sapp-mono : ∀ f g a {v} → sapp f g a ≡ just v → sapp (suc f) g a ≡ just v
  sapp-mono zero _ _ ()
  sapp-mono (suc f) (cloS ρ q b) a eq = sev-mono f (ρ s∷ a) b eq
  sapp-mono (suc f) (natS _) _ ()
  sapp-mono (suc f) ttS _ ()

------------------------------------------------------------------------
-- The value relation, the context image, and the environment relation.
------------------------------------------------------------------------

V : Ty → SVal → CVal → Set
V tNat (natS n) (natC m) = n ≡ m
V tNat _ _ = ⊥
V tUnit ttS ttC = ⊤
V tUnit _ _ = ⊥
V (tArr _ A B) g h =
  ∀ a c → V A a c → ∀ f v → sapp f g a ≡ just v →
  Σ CVal (λ w → appvC f (just h) (just c) ≡ just w × V B v w)
V (tEra _ B) g h = V B g h

cxOf : Cx → CCtx
cxOf ∅ = []
cxOf (Γ ▹ A) = cLive (cfresh (cxOf Γ)) (layT A) (tyC (⌊ A ⌋ {len Γ}) []) ∷ cxOf Γ
cxOf (drp Γ) = cGone ∷ cxOf Γ

len-cx : ∀ Γ → length (cxOf Γ) ≡ len Γ
len-cx ∅ = refl
len-cx (Γ ▹ _) = cong suc (len-cx Γ)
len-cx (drp Γ) = cong suc (len-cx Γ)

fresh-cx : ∀ Γ → cfresh (cxOf Γ) ≡ ixName (len Γ)
fresh-cx Γ = cong ixName (len-cx Γ)

ixNm : ∀ {Γ A} → Ix Γ A → String
ixNm {Γ ▹ _} here = cfresh (cxOf Γ)
ixNm (there i) = ixNm i
ixNm (skip i) = ixNm i

-- The scope a binder's type was written at.
ixK : ∀ {Γ A} → Ix Γ A → ℕ
ixK {Γ ▹ _} here = len Γ
ixK (there i) = ixK i
ixK (skip i) = ixK i

ix-look : ∀ {Γ A} (i : Ix Γ A) →
  clookup (cxOf Γ) (toℕ (ixFin i)) ≡ ok (cLive (ixNm i) (layT A) (tyC (⌊ A ⌋ {ixK i}) []))
ix-look here = refl
ix-look (there i) = ix-look i
ix-look (skip i) = ix-look i

data RelC (env : CEnv) : ∀ {Γ} → SEnv Γ → Set where
  r∅    : RelC env s∅
  rLive : ∀ {Γ A} {ρ : SEnv Γ} {v c} →
          RelC env ρ → clook env (cfresh (cxOf Γ)) ≡ just c → V A v c →
          RelC env (_s∷_ {A = A} ρ v)
  rGone : ∀ {Γ} {ρ : SEnv Γ} → RelC env ρ → RelC env (s∘ ρ)

rel-var : ∀ {env Γ A} {ρ : SEnv Γ} → RelC env ρ → (i : Ix Γ A) →
  Σ CVal (λ c → clook env (ixNm i) ≡ just c × V A (slook ρ i) c)
rel-var (rLive rel eq vr) here = _ , eq , vr
rel-var (rLive rel _ _) (there i) = rel-var rel i
rel-var (rGone rel) (skip i) = rel-var rel i

-- A binding at a name no binder of Γ uses keeps the relation.
rel-ext : ∀ {env Γ} {ρ : SEnv Γ} m c → len Γ ≤ m → RelC env ρ →
  RelC ((ixName m , c) ∷ env) ρ
rel-ext m c le r∅ = r∅
rel-ext m c le (rLive {Γ = Γ} rel eq vr) =
  rLive (rel-ext m c (≤-trans (n≤1+n _) le) rel)
        (trans (clook-skip (λ e → ix-ne le (trans (sym (fresh-cx Γ)) e))) eq) vr
rel-ext m c le (rGone rel) = rGone (rel-ext m c (≤-trans (n≤1+n _) le) rel)

rel-fresh : ∀ {env Δ} {ρ : SEnv Δ} Γ c → len Δ ≤ len Γ → RelC env ρ →
  RelC ((cfresh (cxOf Γ) , c) ∷ env) ρ
rel-fresh {env} {ρ = ρ} Γ c le rel =
  subst (λ x → RelC ((x , c) ∷ env) ρ) (sym (fresh-cx Γ)) (rel-ext (len Γ) c le rel)

------------------------------------------------------------------------
-- Spines. A pending argument keeps its own context and source
-- environment. `SpOK` says the image environment is related to each,
-- and each context is no longer than the head's.
------------------------------------------------------------------------

data Pkg (A : Ty) : Set where
  pkg : ∀ {Δ} → SEnv Δ → L Δ A → Pkg A

infixr 5 _sp∷_ _e∷_

data Sp : Ty → Ty → Set where
  sp[]  : ∀ {T} → Sp T T
  _sp∷_ : ∀ {q A B R} → Pkg A → Sp B R → Sp (tArr q A B) R
  -- An erased argument is any source term and the context it was
  -- written in. Neither side evaluates it.
  _e∷_  : ∀ {D B R} → CArg → Sp B R → Sp (tEra D B) R

argsOf : ∀ {T R} → Sp T R → List CArg
argsOf sp[] = []
argsOf (pkg {Δ} _ a sp∷ ps) = carg ⌈ a ⌉ (cxOf Δ) ∷ argsOf ps
argsOf (c e∷ ps) = c ∷ argsOf ps

foldS : ℕ → ∀ {T R} → SVal → Sp T R → Maybe SVal
foldS f g sp[] = just g
foldS f g (pkg ρ a sp∷ ps) =
  bindS (sev f ρ a) (λ av → bindS (sapp f g av) (λ g′ → foldS f g′ ps))
foldS f g (_ e∷ ps) = foldS f g ps

data SpOK (env : CEnv) (b : ℕ) : ∀ {T R} → Sp T R → Set where
  ok[] : ∀ {T} → SpOK env b (sp[] {T})
  ok∷  : ∀ {q A B R Δ} {ρ : SEnv Δ} {a : L Δ A} {ps : Sp B R} →
         RelC env ρ → len Δ ≤ b → SpOK env b ps →
         SpOK env b (_sp∷_ {q = q} (pkg ρ a) ps)
  okE  : ∀ {D B R} {c : CArg} {ps : Sp B R} →
         SpOK env b ps → SpOK env b (_e∷_ {D = D} c ps)

spok-up : ∀ {env b b′ T R} {sp : Sp T R} → b ≤ b′ → SpOK env b sp → SpOK env b′ sp
spok-up le ok[] = ok[]
spok-up le (ok∷ rel l o) = ok∷ rel (≤-trans l le) (spok-up le o)
spok-up le (okE o) = okE (spok-up le o)

spok-fresh : ∀ {env T R} {sp : Sp T R} Γ c → SpOK env (len Γ) sp →
  SpOK ((cfresh (cxOf Γ) , c) ∷ env) (len Γ) sp
spok-fresh Γ c ok[] = ok[]
spok-fresh Γ c (ok∷ rel l o) = ok∷ (rel-fresh Γ c l rel) l (spok-fresh Γ c o)
spok-fresh Γ c (okE o) = okE (spok-fresh Γ c o)

-- An application pushes its argument onto the spine.
app-src : ∀ f (mg ma : Maybe SVal) (k : SVal → Maybe SVal) →
  bindS (sappM f mg ma) k
  ≡ bindS mg (λ g → bindS ma (λ av → bindS (sapp f g av) k))
app-src f nothing _ k = refl
app-src f (just g) nothing k = refl
app-src f (just g) (just a) k = refl

su-inv : ∀ (m : Maybe SVal) {v} → bindS (sucS m) (λ g → just g) ≡ just v →
  Σ ℕ (λ n → m ≡ just (natS n) × v ≡ natS (suc n))
su-inv (just (natS n)) refl = n , refl , refl
su-inv (just ttS) ()
su-inv (just (cloS _ _ _)) ()
su-inv nothing ()

nil-src : ∀ (m : Maybe SVal) {v} → m ≡ just v → bindS m (λ g → just g) ≡ just v
nil-src (just _) eq = eq
nil-src nothing ()

nil-inv : ∀ (m : Maybe SVal) {v} → bindS m (λ g → just g) ≡ just v → m ≡ just v
nil-inv (just _) eq = eq
nil-inv nothing ()

-- A live arrow selects the live branch: the argument is elaborated and
-- applied with one `Appv`, and the rest of the type sees it.
live-step : ∀ (rec : CChild) q A B fun {k} (as : List CArg) {ℓ} (a : Tm ℓ) actx rest →
  applyValueC rec fun (layT (tArr q A B)) (tyC (⌊ tArr q A B ⌋ {k}) as) (carg a actx ∷ rest)
  ≡ (rec a actx >>= λ ae →
       applyValueC rec (Appv fun (proj₁ ae)) (layT B) (tyC (⌊ B ⌋ {suc k}) (carg a actx ∷ as)) rest)
live-step rec lAff A B fun as a actx rest = refl
live-step rec lReuse A B fun as a actx rest = refl

-- A live λ quantity selects the live branch.
lamForm-live : ∀ (rec : CChild) q {ℓ} (A : Tm ℓ) b ctx →
  lamForm rec (eqQty (lq q) erased) (lq q) A b ctx ≡ lamForm rec false (lq q) A b ctx
lamForm-live rec lAff A b ctx = refl
lamForm-live rec lReuse A b ctx = refl

lamArg-live : ∀ (rec : CChild) q {ℓ m} (A : Tm ℓ) b (a : Tm m) actx rest ctx →
  lamArg rec (eqQty (lq q) erased) (lq q) A b a actx rest ctx
  ≡ lamArg rec false (lq q) A b a actx rest ctx
lamArg-live rec lAff A b a actx rest ctx = refl
lamArg-live rec lReuse A b a actx rest ctx = refl

------------------------------------------------------------------------
-- Preservation. `thm` is induction on the elaborator's fuel; `spine`
-- is structural on the head term under that fuel; `valSpine` is
-- structural on the spine.
------------------------------------------------------------------------

Out : Ty → ℕ → CEnv → CTerm → SVal → Set
Out A f env tm v = Σ CVal (λ w → evC f env tm ≡ just w × V A v w)

mutual
  thm : ∀ n {Γ A} (u : L Γ A) (ρ : SEnv Γ) env → RelC env ρ →
    ∀ f v tm lay →
    elabC n (cxOf Γ) ⌈ u ⌉ ≡ ok (tm , lay) →
    sev f ρ u ≡ just v →
    Out A f env tm v
  thm zero u ρ env rel f v tm lay () eqS
  thm (suc n) u ρ env rel f v tm lay eqE eqS =
    spine n u ρ env rel sp[] ok[] f v tm lay eqE (nil-src (sev f ρ u) eqS)

  -- A live value λ is a `Lam`; the closure it evaluates to is related.
  cloV : ∀ n {Γ A B} q (b : L (Γ ▹ A) B) (ρ : SEnv Γ) env → RelC env ρ →
    ∀ btm bl → elabC n (cxOf (Γ ▹ A)) ⌈ b ⌉ ≡ ok (btm , bl) →
    V (tArr q A B) (cloS ρ q b) (cloC env (cfresh (cxOf Γ)) btm)
  cloV n q b ρ env rel btm bl eqB a c vac zero v ()
  cloV n {Γ} {A} q b ρ env rel btm bl eqB a c vac (suc f) v eqA =
    thm n b (_s∷_ {A = A} ρ a) ((cfresh (cxOf Γ) , c) ∷ env)
      (rLive (rel-fresh Γ c ≤-refl rel) (clook-hit {x = cfresh (cxOf Γ)} {v = c} {e = env}) vac) f v btm bl eqB eqA

  spine : ∀ n {Γ T R} (t : L Γ T) (ρ : SEnv Γ) env → RelC env ρ →
    (sp : Sp T R) → SpOK env (len Γ) sp →
    ∀ f v tm lay →
    applyC (rc n) ⌈ t ⌉ (argsOf sp) (cxOf Γ) ≡ ok (tm , lay) →
    bindS (sev f ρ t) (λ g → foldS f g sp) ≡ just v →
    Out R f env tm v

  spine n lZe ρ env rel sp[] ok[] f v tm lay refl refl = natC 0 , refl , refl

  spine n lOne ρ env rel sp[] ok[] f v tm lay refl refl = ttC , refl , tt

  spine n {Γ} (lSu u) ρ env rel sp[] ok[] f v tm lay eqE eqS
    with bindR-inv (rc n ⌈ u ⌉ (cxOf Γ)) _ eqE | su-inv (sev f ρ u) eqS
  ... | (utm , ulay) , eqU , refl | k , eqSu , refl
    with thm n u ρ env rel f (natS k) utm ulay eqU eqSu
  ... | natC .k , evU , refl = natC (suc k) , cong sucC evU , refl
  ... | ttC , _ , ()
  ... | cloC _ _ _ , _ , ()

  spine n {Γ} (lVar i) ρ env rel sp okp f v tm lay eqE eqS
    with rel-var rel i
  ... | c , look , vr =
    valSpine n env sp okp f (slook ρ i) c (Var (ixNm i)) v tm lay {ixK i} [] look vr eqS
      (trans (cong (λ r → nameC (rc n) r (argsOf sp)) (sym (ix-look i))) eqE)

  spine n {Γ} (lApp g a) ρ env rel sp okp f v tm lay eqE eqS =
    spine n g ρ env rel (pkg ρ a sp∷ sp) (ok∷ rel ≤-refl okp) f v tm lay eqE
      (trans (sym (app-src f (sev f ρ g) (sev f ρ a) (λ g′ → foldS f g′ sp))) eqS)

  spine n {Γ} (lDrop D a b) ρ env rel sp okp f v tm lay eqE eqS =
    spine n b (s∘ ρ) env (rGone rel) sp (spok-up (n≤1+n _) okp) f v tm lay eqE eqS

  -- An erased λ is its body under an erased binder, with or without its
  -- argument.
  spine n {Γ} (lELam b) ρ env rel sp[] ok[] f v tm lay eqE eqS =
    thm n b (s∘ ρ) env (rGone rel) f v tm lay eqE (nil-inv (sev f (s∘ ρ) b) eqS)

  spine n {Γ} (lELam b) ρ env rel (carg _ _ e∷ ps) (okE okps) f v tm lay eqE eqS =
    spine n b (s∘ ρ) env (rGone rel) ps (spok-up (n≤1+n _) okps) f v tm lay eqE eqS

  -- An erased application pushes its argument onto the spine unread.
  spine n {Γ} (lEApp g a) ρ env rel sp okp f v tm lay eqE eqS =
    spine n g ρ env rel (carg a (cxOf Γ) e∷ sp) (okE okp) f v tm lay eqE eqS

  spine n {Γ} (lLam {A = A} q b) ρ env rel sp[] ok[] f v tm lay eqE refl
    with bindR-inv (layC (⌊ A ⌋ {len Γ})) _
           (trans (sym (lamForm-live (rc n) q ⌊ A ⌋ ⌈ b ⌉ (cxOf Γ))) eqE)
  ... | l , eqL , e1 with layC-inv A eqL
  ... | refl with bindR-inv (rc n ⌈ b ⌉ (cxOf (Γ ▹ A))) _ e1
  ... | (btm , bl) , eqB , refl =
    cloC env (cfresh (cxOf Γ)) btm , refl , cloV n q b ρ env rel btm bl eqB

  spine n {Γ} (lLam {A = A} q b) ρ env rel (pkg {Δ} ρp a sp∷ ps) (ok∷ relp lep okps)
      f v tm lay eqE eqS
    with bindR-inv (layC (⌊ A ⌋ {len Γ})) _
           (trans (sym (lamArg-live (rc n) q ⌊ A ⌋ ⌈ b ⌉ ⌈ a ⌉ (cxOf Δ) (argsOf ps) (cxOf Γ))) eqE)
  ... | l , eqL , e1 with layC-inv A eqL
  ... | refl with bindR-inv (rc n ⌈ a ⌉ (cxOf Δ)) _ e1
  ... | (atm , al) , eqA , e2
    with bindR-inv
           (applyC (rc n) ⌈ b ⌉ (argsOf ps) (cxOf (Γ ▹ A))) _
           (subst (λ l′ → letBody (cfresh (cxOf Γ)) l′ (qtyGrade (lq q)) atm
                            (applyC (rc n) ⌈ b ⌉ (argsOf ps) (cLive (cfresh (cxOf Γ)) l′ (tyC (⌊ A ⌋ {len Γ}) []) ∷ cxOf Γ))
                          ≡ ok (tm , lay))
                  (bindLay-ty A al) e2)
  ... | (btm , bl) , eqB , refl
    with bindS-inv (sev f ρp a) _ eqS
  ... | av , eqSa , e3 with bindS-inv (sapp f (cloS ρ q b) av) _ e3
  spine n {Γ} (lLam {A = A} q b) ρ env rel (pkg {Δ} ρp a sp∷ ps) (ok∷ relp lep okps)
      zero v tm lay eqE eqS
    | l , eqL , e1 | refl | (atm , al) , eqA , e2 | (btm , bl) , eqB , refl
    | av , eqSa , e3 | g′ , () , eqRest
  spine n {Γ} (lLam {A = A} q b) ρ env rel (pkg {Δ} ρp a sp∷ ps) (ok∷ relp lep okps)
      (suc f) v tm lay eqE eqS
    | l , eqL , e1 | refl | (atm , al) , eqA , e2 | (btm , bl) , eqB , refl
    | av , eqSa , e3 | g′ , eqApp , eqRest
    with thm n a ρp env relp (suc f) av atm al eqA eqSa
  ... | c , evA , vac
    with spine n b (_s∷_ {A = A} ρ av) ((cfresh (cxOf Γ) , c) ∷ env)
           (rLive (rel-fresh Γ c ≤-refl rel) (clook-hit {x = cfresh (cxOf Γ)} {v = c} {e = env}) vac)
           ps (spok-up (n≤1+n _) (spok-fresh Γ c okps))
           (suc f) v btm bl eqB
           (trans (cong (λ m → bindS m (λ g → foldS (suc f) g ps))
                        (sev-mono f (_s∷_ {A = A} ρ av) b eqApp))
                  eqRest)
  ... | w , evB , vw =
    w , trans (cong (letC (suc f) env (cfresh (cxOf Γ)) btm) evA) evB , vw

  valSpine : ∀ n env {T R} (sp : Sp T R) {b} → SpOK env b sp →
    ∀ f g h fun v tm lay {k} (as : List CArg) →
    evC f env fun ≡ just h → V T g h → foldS f g sp ≡ just v →
    applyValueC (rc n) fun (layT T) (tyC (⌊ T ⌋ {k}) as) (argsOf sp) ≡ ok (tm , lay) →
    Out R f env tm v
  valSpine n env sp[] ok[] f g h fun v tm lay as evF vgh refl refl = h , evF , vgh
  valSpine n env (_sp∷_ {q = q} {A = A} {B = B} (pkg {Δ} ρp a) ps) (ok∷ relp _ okps)
      f g h fun v tm lay {k} as evF vgh eqS eqE
    with bindR-inv (rc n ⌈ a ⌉ (cxOf Δ)) _
           (trans (sym (live-step (rc n) q A B fun {k} as ⌈ a ⌉ (cxOf Δ) (argsOf ps))) eqE)
       | bindS-inv (sev f ρp a) _ eqS
  ... | (atm , al) , eqA , e1 | av , eqSa , e2
    with bindS-inv (sapp f g av) _ e2 | thm n a ρp env relp f av atm al eqA eqSa
  ... | g′ , eqApp , eqRest | c , evA , vac
    with vgh av c vac f g′ eqApp
  ... | w′ , evApp , vB =
    valSpine n env ps okps f g′ w′ (Appv fun atm) v tm lay {suc k} (carg ⌈ a ⌉ (cxOf Δ) ∷ as)
      (trans (cong₂ (appvC f) evF evA) evApp) vB eqRest e1
  -- At an erased Π the argument is dropped: no `Appv`, no fuel, and the
  -- same function value.
  valSpine n env (c e∷ ps) (okE okps) f g h fun v tm lay {k} as evF vgh eqS eqE =
    valSpine n env ps okps f g h fun v tm lay {suc k} (c ∷ as) evF vgh eqS eqE

------------------------------------------------------------------------
-- The theorems.
------------------------------------------------------------------------

toIR-closures-open : ∀ {Γ A} (t : L Γ A) (ρ : SEnv Γ) env → RelC env ρ →
  ∀ f v tm lay →
  elaborateC (cxOf Γ) ⌈ t ⌉ ≡ ok (tm , lay) →
  sev f ρ t ≡ just v →
  Σ CVal (λ w → evC f env tm ≡ just w × V A v w)
toIR-closures-open t ρ env rel = thm (size ⌈ t ⌉) t ρ env rel

toIR-closures : ∀ {A} (t : L ∅ A) f v tm lay →
  elaborateC [] ⌈ t ⌉ ≡ ok (tm , lay) →
  sev f s∅ t ≡ just v →
  Σ CVal (λ w → evC f [] tm ≡ just w × V A v w)
toIR-closures t = toIR-closures-open t s∅ [] r∅

toIR-closures-nat : ∀ (t : L ∅ tNat) f n tm lay →
  elaborateC [] ⌈ t ⌉ ≡ ok (tm , lay) →
  sev f s∅ t ≡ just (natS n) →
  evC f [] tm ≡ just (natC n)
toIR-closures-nat t f n tm lay eqE eqS with toIR-closures t f (natS n) tm lay eqE eqS
... | natC .n , ev , refl = ev
... | ttC , _ , ()
... | cloC _ _ _ , _ , ()

-- The erased domain and argument of `lDrop` are read by neither side.
lDrop-sev-irr : ∀ f {Γ B} (ρ : SEnv Γ) (D₁ D₂ a₁ a₂ : Tm (len Γ)) (b : L (drp Γ) B) →
  sev f ρ (lDrop D₁ a₁ b) ≡ sev f ρ (lDrop D₂ a₂ b)
lDrop-sev-irr _ _ _ _ _ _ _ = refl

lDrop-elab-irr : ∀ n ctx {Γ B} (D₁ D₂ a₁ a₂ : Tm (len Γ)) (b : L (drp Γ) B) →
  elabC n ctx ⌈ lDrop D₁ a₁ b ⌉ ≡ elabC n ctx ⌈ lDrop D₂ a₂ b ⌉
lDrop-elab-irr zero _ _ _ _ _ _ = refl
lDrop-elab-irr (suc _) _ _ _ _ _ _ = refl

-- A value applied along a fragment type never reads the arguments its
-- type has taken: they are only consulted at a binder variable, and a
-- fragment type has none.
mutual
  env-irr : ∀ (rec : CChild) T {k} (as₁ as₂ : List CArg) fun lay args →
    applyValueC rec fun lay (tyC (⌊ T ⌋ {k}) as₁) args
    ≡ applyValueC rec fun lay (tyC (⌊ T ⌋ {k}) as₂) args
  env-irr rec T as₁ as₂ fun lay [] = refl
  env-irr rec tNat as₁ as₂ fun lay (c ∷ rest) = refl
  env-irr rec tUnit as₁ as₂ fun lay (c ∷ rest) = refl
  env-irr rec (tArr lAff A B) as₁ as₂ fun lay (c ∷ rest) = live-irr rec B as₁ as₂ fun lay c rest
  env-irr rec (tArr lReuse A B) as₁ as₂ fun lay (c ∷ rest) = live-irr rec B as₁ as₂ fun lay c rest
  env-irr rec (tEra D B) as₁ as₂ fun lay (c ∷ rest) = env-irr rec B (c ∷ as₁) (c ∷ as₂) fun lay rest

  live-irr : ∀ (rec : CChild) B {k} (as₁ as₂ : List CArg) fun lay c rest →
    liveC rec fun lay (tyC (⌊ B ⌋ {suc k}) (c ∷ as₁)) c rest
    ≡ liveC rec fun lay (tyC (⌊ B ⌋ {suc k}) (c ∷ as₂)) c rest
  live-irr rec B as₁ as₂ fun (fnL _ ret) (carg a actx) rest with rec a actx
  ... | ok ae = env-irr rec B (carg a actx ∷ as₁) (carg a actx ∷ as₂) (Appv fun (proj₁ ae)) ret rest
  ... | fail _ = refl
  live-irr rec B as₁ as₂ fun opaqueL (carg a actx) rest with rec a actx
  ... | ok ae = env-irr rec B (carg a actx ∷ as₁) (carg a actx ∷ as₂) (Appv fun (proj₁ ae)) opaqueL rest
  ... | fail _ = refl
  live-irr rec B as₁ as₂ fun natL c rest = refl
  live-irr rec B as₁ as₂ fun unitL c rest = refl

-- A value at an erased Π: the erased argument, its context, and the
-- domain do not change the image.
applyValueC-erased-irr : ∀ (rec : CChild) fun lay {k} (D₁ D₂ : Tm k) B (as : List CArg)
  (c₁ c₂ : CArg) rest →
  applyValueC rec fun lay (tyC (pi erased D₁ (⌊ B ⌋ {suc k})) as) (c₁ ∷ rest)
  ≡ applyValueC rec fun lay (tyC (pi erased D₂ (⌊ B ⌋ {suc k})) as) (c₂ ∷ rest)
applyValueC-erased-irr rec fun lay D₁ D₂ B as c₁ c₂ rest =
  env-irr rec B (c₁ ∷ as) (c₂ ∷ as) fun lay rest

-- A variable of erased-Π type, applied to its erased argument and one
-- more: the erased argument is not read.
elabC-var-erased-irr : ∀ m {Γ D B} (i : Ix Γ (tEra D B)) (a₁ a₂ x : Tm (len Γ)) →
  elabC (suc m) (cxOf Γ) (app (app ⌈ lVar i ⌉ a₁) x)
  ≡ elabC (suc m) (cxOf Γ) (app (app ⌈ lVar i ⌉ a₂) x)
elabC-var-erased-irr m {Γ} {D} {B} i a₁ a₂ x =
  trans (cong (λ r → nameC (rc m) r (carg a₁ (cxOf Γ) ∷ carg x (cxOf Γ) ∷ [])) (ix-look i))
    (trans (applyValueC-erased-irr (rc m) (Var (ixNm i)) (layT B) {ixK i} (closed D) (closed D) B []
              (carg a₁ (cxOf Γ)) (carg a₂ (cxOf Γ)) (carg x (cxOf Γ) ∷ []))
           (sym (cong (λ r → nameC (rc m) r (carg a₂ (cxOf Γ) ∷ carg x (cxOf Γ) ∷ [])) (ix-look i))))

------------------------------------------------------------------------
-- Layouts. The layout the elaborator returns for a fragment term is
-- the layout of its type: `fnL` for every arrow, with no source
-- environment involved. `dflt` fills a spine package; `argsOf` does not
-- read it.
------------------------------------------------------------------------

dflt : ∀ Γ → SEnv Γ
dflt ∅ = s∅
dflt (Γ ▹ _) = dflt Γ s∷ natS 0
dflt (drp Γ) = s∘ (dflt Γ)

mutual
  layThm : ∀ n {Γ A} (u : L Γ A) tm lay →
    elabC n (cxOf Γ) ⌈ u ⌉ ≡ ok (tm , lay) → lay ≡ layT A
  layThm zero u tm lay ()
  layThm (suc n) u tm lay eqE = laySpine n u sp[] tm lay eqE

  laySpine : ∀ n {Γ T R} (t : L Γ T) (sp : Sp T R) tm lay →
    applyC (rc n) ⌈ t ⌉ (argsOf sp) (cxOf Γ) ≡ ok (tm , lay) → lay ≡ layT R
  laySpine n lZe sp[] tm lay refl = refl
  laySpine n lOne sp[] tm lay refl = refl
  laySpine n {Γ} (lSu u) sp[] tm lay eqE
    with bindR-inv (rc n ⌈ u ⌉ (cxOf Γ)) _ eqE
  ... | _ , _ , refl = refl
  laySpine n (lVar i) sp tm lay eqE =
    layValue n sp (Var (ixNm i)) tm lay {ixK i} []
      (trans (cong (λ r → nameC (rc n) r (argsOf sp)) (sym (ix-look i))) eqE)
  laySpine n {Γ} (lApp g a) sp tm lay eqE =
    laySpine n g (pkg (dflt Γ) a sp∷ sp) tm lay eqE
  laySpine n (lDrop D a b) sp tm lay eqE = laySpine n b sp tm lay eqE
  laySpine n (lELam b) sp[] tm lay eqE = layThm n b tm lay eqE
  laySpine n (lELam b) (carg _ _ e∷ ps) tm lay eqE = laySpine n b ps tm lay eqE
  laySpine n {Γ} (lEApp g a) sp tm lay eqE = laySpine n g (carg a (cxOf Γ) e∷ sp) tm lay eqE
  laySpine n {Γ} (lLam {A = A} q b) sp[] tm lay eqE
    with bindR-inv (layC (⌊ A ⌋ {len Γ})) _
           (trans (sym (lamForm-live (rc n) q ⌊ A ⌋ ⌈ b ⌉ (cxOf Γ))) eqE)
  ... | l , eqL , e1 with layC-inv A eqL
  ... | refl with bindR-inv (rc n ⌈ b ⌉ (cxOf (Γ ▹ A))) _ e1
  ... | (btm , bl) , eqB , refl = cong (fnL (layT A)) (layThm n b btm bl eqB)
  laySpine n {Γ} (lLam {A = A} q b) (pkg {Δ} ρp a sp∷ ps) tm lay eqE
    with bindR-inv (layC (⌊ A ⌋ {len Γ})) _
           (trans (sym (lamArg-live (rc n) q ⌊ A ⌋ ⌈ b ⌉ ⌈ a ⌉ (cxOf Δ) (argsOf ps) (cxOf Γ))) eqE)
  ... | l , eqL , e1 with layC-inv A eqL
  ... | refl with bindR-inv (rc n ⌈ a ⌉ (cxOf Δ)) _ e1
  ... | (atm , al) , eqA , e2
    with bindR-inv
           (applyC (rc n) ⌈ b ⌉ (argsOf ps) (cxOf (Γ ▹ A))) _
           (subst (λ l′ → letBody (cfresh (cxOf Γ)) l′ (qtyGrade (lq q)) atm
                            (applyC (rc n) ⌈ b ⌉ (argsOf ps) (cLive (cfresh (cxOf Γ)) l′ (tyC (⌊ A ⌋ {len Γ}) []) ∷ cxOf Γ))
                          ≡ ok (tm , lay))
                  (bindLay-ty A al) e2)
  ... | (btm , bl) , eqB , refl = laySpine n b ps btm bl eqB

  layValue : ∀ n {T R} (sp : Sp T R) fun tm lay {k} (as : List CArg) →
    applyValueC (rc n) fun (layT T) (tyC (⌊ T ⌋ {k}) as) (argsOf sp) ≡ ok (tm , lay) →
    lay ≡ layT R
  layValue n sp[] fun tm lay as refl = refl
  layValue n (_sp∷_ {q = q} {A = A} {B = B} (pkg {Δ} _ a) ps) fun tm lay {k} as eqE
    with bindR-inv (rc n ⌈ a ⌉ (cxOf Δ)) _
           (trans (sym (live-step (rc n) q A B fun {k} as ⌈ a ⌉ (cxOf Δ) (argsOf ps))) eqE)
  ... | (atm , _) , _ , e1 =
    layValue n ps (Appv fun atm) tm lay {suc k} (carg ⌈ a ⌉ (cxOf Δ) ∷ as) e1
  layValue n (c e∷ ps) fun tm lay {k} as eqE = layValue n ps fun tm lay {suc k} (c ∷ as) eqE

toIR-closures-lay : ∀ {Γ A} (t : L Γ A) tm lay →
  elaborateC (cxOf Γ) ⌈ t ⌉ ≡ ok (tm , lay) → lay ≡ layT A
toIR-closures-lay t = layThm (size ⌈ t ⌉) t

------------------------------------------------------------------------
-- Closed examples. Each is `refl` or an instance of the theorem.
------------------------------------------------------------------------

natNat : Ty
natNat = tArr lAff tNat tNat

-- (λ (f : Nat → Nat) → f 1) (λ (x : Nat) → suc x)
-- The function is a `Let` of a `Lam`; the call is one `Appv`.
ex-apply : L ∅ tNat
ex-apply =
  lApp (lLam {A = natNat} lAff (lApp (lVar here) (lSu lZe)))
       (lLam lAff (lSu (lVar here)))

ex-apply-img : elaborateC [] ⌈ ex-apply ⌉
  ≡ ok ( Let "b0" (fnL natL natL) affineG
           (Lam "b0" natL affineG (Su (Var "b0")))
           (Appv (Var "b0") (Su Ze))
       , natL)
ex-apply-img = refl

ex-apply-src : sev 2 s∅ ex-apply ≡ just (natS 2)
ex-apply-src = refl

-- The source spends one unit on the let; the image spends none there.
ex-apply-run : runC 1 (elaborateC [] ⌈ ex-apply ⌉) ≡ just (natC 2)
ex-apply-run = refl

-- let x = 2 in
-- let k = (λ (- e : Unit) → λ (z : Nat) → suc z) f32 in
-- let c = λ (f : Nat → Nat) → λ (g : Nat → Nat) → λ (y : Nat) → f (g y) in
-- c k (λ (z : Nat) → suc (suc z)) x
--
-- `k` ignores an erased parameter; its argument `f32` is a machine
-- term the elaborator would refuse, and it is never elaborated. The
-- inner λs of `c` capture the closures `f` and `g`. `c k g x` is a
-- higher-order application through a variable: three `Appv`s, then
-- one more for `g y` and one for `f` of that result. Each live
-- binder is used once, so the term is affine.
compTy : Ty
compTy = tArr lAff natNat (tArr lAff natNat natNat)

ex-compose-k : ∀ {Γ} → L Γ natNat
ex-compose-k = lDrop unit f32ty (lLam lAff (lSu (lVar here)))

ex-compose-body : L (∅ ▹ tNat ▹ natNat ▹ compTy) tNat
ex-compose-body =
  lApp (lApp (lApp (lVar here) (lVar (there here)))
             (lLam lAff (lSu (lSu (lVar here)))))
       (lVar (there (there here)))

ex-compose-fn : ∀ {Γ} → L Γ compTy
ex-compose-fn =
  lLam lAff
    (lLam lAff
      (lLam lAff
        (lApp (lVar (there (there here)))
              (lApp (lVar (there here)) (lVar here)))))

ex-compose-with : L (∅ ▹ tNat) natNat → L ∅ tNat
ex-compose-with k =
  lApp (lLam {A = tNat} lAff
         (lApp (lLam {A = natNat} lAff
                 (lApp (lLam {A = compTy} lAff ex-compose-body) ex-compose-fn))
               k))
       (lSu (lSu lZe))

ex-compose : L ∅ tNat
ex-compose = ex-compose-with ex-compose-k

ex-compose-src : sev 8 s∅ ex-compose ≡ just (natS 5)
ex-compose-src = refl

ex-compose-run : runC 5 (elaborateC [] ⌈ ex-compose ⌉) ≡ just (natC 5)
ex-compose-run = refl

-- The theorem at the source fuel, for whatever image elaboration returns.
ex-compose-thm : ∀ tm lay → elaborateC [] ⌈ ex-compose ⌉ ≡ ok (tm , lay) →
  evC 8 [] tm ≡ just (natC 5)
ex-compose-thm tm lay eq = toIR-closures-nat ex-compose 8 5 tm lay eq refl

-- The erased argument alone is refused ...
ex-f32-refused : elaborateC [] {0} f32ty ≡ fail "c:unsupported"
ex-f32-refused = refl

-- ... and any other erased domain and argument give the same image.
ex-compose-erased-irr :
  elaborateC [] ⌈ ex-compose ⌉
  ≡ elaborateC [] ⌈ ex-compose-with (lDrop nat ze (lLam lAff (lSu (lVar here)))) ⌉
ex-compose-erased-irr = refl

-- A closure is a value: `λ (y : Nat) → x` under `let x = 2` is a `Lam`
-- whose closure environment holds `x`.
ex-capture : L ∅ natNat
ex-capture = lApp (lLam {A = tNat} lAff (lLam lAff (lVar (there here)))) (lSu (lSu lZe))

ex-capture-img : elaborateC [] ⌈ ex-capture ⌉
  ≡ ok ( Let "b0" natL affineG (Su (Su Ze)) (Lam "b1" natL affineG (Var "b0"))
       , fnL natL natL)
ex-capture-img = refl

ex-capture-run : runC 0 (elaborateC [] ⌈ ex-capture ⌉)
  ≡ just (cloC (("b0" , natC 2) ∷ []) "b1" (Var "b0"))
ex-capture-run = refl

------------------------------------------------------------------------
-- Erased Πs in a binder's type.
------------------------------------------------------------------------

private
  n7 : ∀ {n} → Tm n
  n7 = su (su (su (su (su (su (su ze))))))

eNatNat : Ty
eNatNat = tEra typ natNat

-- let f : Π (- A : Type) → Nat → Nat = λ (- A : Type) → λ (x : Nat) → suc x
-- in f e 2
--
-- `f` is a binder whose type starts with an erased Π. Its layout is
-- `fnL natL natL`; `e` is dropped and `2` is the one `Appv`.
ex-lead-with : Tm 1 → L ∅ tNat
ex-lead-with e =
  lApp (lLam {A = eNatNat} lAff (lApp (lEApp (lVar here) e) (lSu (lSu lZe))))
       (lELam (lLam lAff (lSu (lVar here))))

-- `e` is `F32`, a machine type the elaborator refuses on its own.
ex-lead : L ∅ tNat
ex-lead = ex-lead-with f32ty

ex-lead-img : elaborateC [] ⌈ ex-lead ⌉
  ≡ ok ( Let "b0" (fnL natL natL) affineG
           (Lam "b1" natL affineG (Su (Var "b1")))
           (Appv (Var "b0") (Su (Su Ze)))
       , natL)
ex-lead-img = refl

ex-lead-src : sev 2 s∅ ex-lead ≡ just (natS 3)
ex-lead-src = refl

ex-lead-run : runC 1 (elaborateC [] ⌈ ex-lead ⌉) ≡ just (natC 3)
ex-lead-run = refl

ex-lead-thm : ∀ tm lay → elaborateC [] ⌈ ex-lead ⌉ ≡ ok (tm , lay) →
  evC 2 [] tm ≡ just (natC 3)
ex-lead-thm tm lay eq = toIR-closures-nat ex-lead 2 3 tm lay eq refl

ex-lead-erased-irr : elaborateC [] ⌈ ex-lead ⌉ ≡ elaborateC [] ⌈ ex-lead-with nat ⌉
ex-lead-erased-irr = refl

-- (λ (f : Π (- _ : Nat) → Nat) → f 7) (λ (- n : Nat) → 2)
--
-- Every Π of `f` is erased, so its layout is `natL` and applying it is
-- the variable itself.
ex-only : L ∅ tNat
ex-only = lApp (lLam {A = tEra nat tNat} lAff (lEApp (lVar here) n7)) (lELam (lSu (lSu lZe)))

ex-only-img : elaborateC [] ⌈ ex-only ⌉
  ≡ ok (Let "b0" natL affineG (Su (Su Ze)) (Var "b0") , natL)
ex-only-img = refl

ex-only-run : runC 0 (elaborateC [] ⌈ ex-only ⌉) ≡ just (natC 2)
ex-only-run = refl

ex-only-thm : ∀ tm lay → elaborateC [] ⌈ ex-only ⌉ ≡ ok (tm , lay) →
  evC 1 [] tm ≡ just (natC 2)
ex-only-thm tm lay eq = toIR-closures-nat ex-only 1 2 tm lay eq refl

-- (λ (f : Π (x : Nat) → Π (- A : Type) → Nat → Nat) → f 1 F32 2)
--   (λ (x : Nat) → λ (- A : Type) → λ (y : Nat) → suc y)
--
-- A live, an erased, and a live Π: two `Appv`s.
midTy : Ty
midTy = tArr lAff tNat eNatNat

ex-mid : L ∅ tNat
ex-mid =
  lApp (lLam {A = midTy} lAff
         (lApp (lEApp (lApp (lVar here) (lSu lZe)) f32ty) (lSu (lSu lZe))))
       (lLam lAff (lELam (lLam lAff (lSu (lVar here)))))

ex-mid-run : runC 2 (elaborateC [] ⌈ ex-mid ⌉) ≡ just (natC 3)
ex-mid-run = refl

ex-mid-thm : ∀ tm lay → elaborateC [] ⌈ ex-mid ⌉ ≡ ok (tm , lay) →
  evC 3 [] tm ≡ just (natC 3)
ex-mid-thm tm lay eq = toIR-closures-nat ex-mid 3 3 tm lay eq refl

-- let k : Π (- A : Type) → Nat → Nat = λ (- A : Type) → λ (z : Nat) → suc z in
-- (λ (h : (Π (- A : Type) → Nat → Nat) → Nat) → h k)
--   (λ (g : Π (- A : Type) → Nat → Nat) → g F32 2)
--
-- A higher-order function whose parameter has an erased-Π type.
hTy : Ty
hTy = tArr lAff eNatNat tNat

ex-higher : L ∅ tNat
ex-higher =
  lApp (lLam {A = eNatNat} lAff
         (lApp (lLam {A = hTy} lAff (lApp (lVar here) (lVar (there here))))
               (lLam lAff (lApp (lEApp (lVar here) f32ty) (lSu (lSu lZe))))))
       (lELam (lLam lAff (lSu (lVar here))))

ex-higher-run : runC 2 (elaborateC [] ⌈ ex-higher ⌉) ≡ just (natC 3)
ex-higher-run = refl

ex-higher-thm : ∀ tm lay → elaborateC [] ⌈ ex-higher ⌉ ≡ ok (tm , lay) →
  evC 4 [] tm ≡ just (natC 3)
ex-higher-thm tm lay eq = toIR-closures-nat ex-higher 4 3 tm lay eq refl
