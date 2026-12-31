------------------------------------------------------------------------
-- Declarative typing for the ⊢ fragment, without uses. This is the
-- judgment the metatheory is about.
{-# OPTIONS --safe #-}
--
--   σ , Γ ⊨[ m ] e ∶ A   is   σ , Γ ⊨⁰[ m ] e ∶ A₀  with  σ ⊢[ spec ] A₀ ≈ A
--
-- Conversion sits at the root of every rule and nowhere else, so
-- inversion is pattern matching (conv D c). The rules of ⊨⁰ are those
-- of Muro.Judgement with use vectors, checkBound and combine removed,
-- and the Π / ≡ views folded into the premises. Uses restrict which
-- terms are accepted; they do not change what a term's type is, so the
-- consistency argument can forget them (forget-⇐).
--
-- Data. dty is a spec term of its declared kind. ⊢ infers a bare
-- constructor of a parameter-free, index-free data type whose closed
-- constructor type converts to that data type, and forget-⇒ sends it
-- to t-ctor of an empty spine. ⊨⁰ has no separate rule: a constructor
-- application is typed as a spine (t-ctor), including that empty
-- spine, so a constructor-headed term still has exactly one derivation
-- shape (ctor-inv). The parameters come from the type, the arguments
-- are checked along the instantiated constructor telescope (▹), and
-- the residual must be the data type. match (t-mData)
-- types each branch by BrTy at the constructor's own indices, or skips
-- it when those clash with the scrutinee's (Clash); preservation for
-- ι-data is brApp, a branch applied to the constructor arguments, whose
-- indices are then convertible to the scrutinee's (≈-dty-inj), and
-- Clash-▹: a skipped branch has no constructor application to fire on.
--
-- Proved here:
--   forget-⇒ / forget-⇐   ⊢ is sound for ⊨
--   ⊨-mode                mode weakening along run ≤ evid ≤ spec
--   ⊨-ren                 renaming (contexts related pointwise by Ren)
--   ⊨-sub / ⊨-inst        substitution
--   pres / pres*          preservation: a ⟶ step, taken in any mode,
--                         keeps the type of a derivation in any mode,
--                         given a signature whose bodies have their
--                         declared types (WfSig)
--
-- Every premise of every rule is in a mode ≥ the mode of its
-- conclusion (the equation of a rewrite is read in rwtMode m: evidence,
-- or spec inside a spec term), so substitution and preservation hold
-- in every mode.
--
-- Why not ⊢ itself: ann e A ⟶ e removes the annotation a bidirectional
-- derivation needs (rwt rfl P t has no ⇒ derivation since rfl only
-- checks). Preservation of ⊢ up to re-annotation is not attempted.
------------------------------------------------------------------------

module Muro.Typing where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base as Fin using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_; length; drop)
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-identityʳ; +-suc)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Vec.Base as Vec using ([]; _∷_; lookup; map)
open import Data.Vec.Properties using (lookup-map)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Muro.Base
open import Muro.Syntax
open import Muro.Subst
open import Muro.SubstLemmas
open import Muro.Env
open import Muro.Spine
open import Muro.Reduction
open import Muro.Convert
open import Muro.Data
open import Muro.Judgement
open import Muro.F32Bits using (finite32)
open import Muro.Frag using (UShape)
open import Muro.Check using (unfStepOf; unfSpine; unfFam; applyFam)

------------------------------------------------------------------------
-- Variables: which qty may be used in which mode.
------------------------------------------------------------------------

data VarOk : Mode → Qty → Set where
  v-spec : ∀ {q} → VarOk spec q
  v-run  : ∀ {q} → (q ≡ erased → ⊥) → VarOk run q
  v-evid : ∀ {q} → (q ≡ erased → ⊥) → VarOk evid q

VarOk-mono : ∀ {m m′ q} → m ≤ᵐ m′ → VarOk m q → VarOk m′ q
VarOk-mono {m′ = run}  ≤ᵐ-run (v-run h) = v-run h
VarOk-mono {m′ = evid} ≤ᵐ-run (v-run h) = v-evid h
VarOk-mono {m′ = spec} ≤ᵐ-run (v-run h) = v-spec
VarOk-mono ≤ᵐ-evid v = v
VarOk-mono ≤ᵐ-evsp _ = v-spec
VarOk-mono ≤ᵐ-spec v = v

------------------------------------------------------------------------
-- The judgment.
------------------------------------------------------------------------

infix 3 _,_⊨[_]_∶_ _,_⊨⁰[_]_∶_ _,_⊨_wf _,_⊨[_]_kan _,_⊨[_]_▹_⇝_ _,_⊨[_]_brs⟨_,_,_,_,_⟩_
infix 3 _,_⊢_≈ᵇ⊨_ _,_⊢_≈ᵇ⊨L_

data _,_⊨⁰[_]_∶_ (σ : Sig) {n} (Γ : Ctx n) : Mode → Tm n → Tm n → Set
data _,_⊨[_]_∶_ (σ : Sig) {n} (Γ : Ctx n) : Mode → Tm n → Tm n → Set
data _,_⊨_wf (σ : Sig) {n} (Γ : Ctx n) : Tm n → Set
data _,_⊨[_]_kan (σ : Sig) {n} (Γ : Ctx n) : Mode → Tm n → Set
data _,_⊢_≈ᵇ⊨_ (σ : Sig) {n} (Γ : Ctx n) : Tm n → Tm n → Set
data _,_⊢_≈ᵇ⊨L_ (σ : Sig) {n} (Γ : Ctx n) : List (Tm n) → List (Tm n) → Set
-- Arguments along a telescope: σ , Γ ⊨[ m ] T ▹ as ⇝ R consumes as
-- from T and leaves R (up to ≈).
data _,_⊨[_]_▹_⇝_ (σ : Sig) {n} (Γ : Ctx n)
    : Mode → Tm n → List (Tm n) → Tm n → Set
-- A constructor application: constructor j of data type i, arguments
-- as, at the data type applied to the parameters and indices.
data CtorApp (σ : Sig) {n} (Γ : Ctx n) : Mode → ℕ → ℕ → List (Tm n) → Tm n → Set
-- Branches of a match, one per constructor from index ci on.
data _,_⊨[_]_brs⟨_,_,_,_,_⟩_ (σ : Sig) {n} (Γ : Ctx n)
    : Mode → List (Tm n) → ℕ → List (Tm n) → List (Tm n) → Tm (suc n) → ℕ → List Ctor → Set
-- Arity and result of an uninterpreted F32 operator, without uses.
data F32Shape⊨ (σ : Sig) {n} (Γ : Ctx n) : Mode → FOp → List (Tm n) → Tm n → Set
-- The motive of a match (Judgement.MotiveOk without uses).
Mot⊨ : ∀ (σ : Sig) {n} (Γ : Ctx n) → ℕ → List (Tm n) → List (Qty × Tm 0) → Tm (suc n) → Set

data _,_⊨[_]_∶_ σ Γ where
  conv : ∀ {m e A B}
    → σ , Γ ⊨⁰[ m ] e ∶ A
    → σ ⊢[ spec ] A ≈ B
    → σ , Γ ⊨[ m ] e ∶ B

data _,_⊨_wf σ Γ where
  wf-typ : σ , Γ ⊨ typ wf
  wf-pi  : ∀ {q A B} → σ , Γ ⊨ A wf → σ , ext Γ q A ⊨ B wf → σ , Γ ⊨ pi q A B wf
  wf-el  : ∀ {A} → σ , Γ ⊨[ spec ] A ∶ typ → σ , Γ ⊨ A wf

data _,_⊨⁰[_]_∶_ σ Γ where
  t-var : ∀ {m x}
    → VarOk m (qtyOf Γ x)
    → σ , Γ ⊨⁰[ m ] var x ∶ typOf Γ x

  t-ze  : ∀ {m} → σ , Γ ⊨⁰[ m ] ze ∶ nat
  t-su  : ∀ {m t} → σ , Γ ⊨[ m ] t ∶ nat → σ , Γ ⊨⁰[ m ] su t ∶ nat
  t-one : ∀ {m} → σ , Γ ⊨⁰[ m ] one ∶ unit

  t-nat   : σ , Γ ⊨⁰[ spec ] nat   ∶ typ
  t-unit  : σ , Γ ⊨⁰[ spec ] unit  ∶ typ
  t-empty : σ , Γ ⊨⁰[ spec ] empty ∶ typ

  t-pi : ∀ {q A B}
    → σ , Γ ⊨ A wf
    → σ , ext Γ q A ⊨[ spec ] B ∶ typ
    → σ , Γ ⊨⁰[ spec ] pi q A B ∶ typ

  -- The binder type A is converted to the domain A′ the body is typed
  -- under (⇐-lam of ⊢; ⇒-lam is the case A′ = A).
  t-lam : ∀ {m q A A′ t B}
    → σ , Γ ⊨ A wf
    → σ ⊢[ spec ] A ≈ A′
    → CopyOk σ q A′
    → (B ≡ ivl → ⊥)
    → σ , ext Γ q A′ ⊨[ m ] t ∶ B
    → σ , Γ ⊨⁰[ m ] lam q A t ∶ pi q A′ B

  t-app-aff : ∀ {m f a A B}
    → σ , Γ ⊨[ m ] f ∶ pi affine A B
    → σ , Γ ⊨[ m ] a ∶ A
    → σ , Γ ⊨⁰[ m ] app f a ∶ inst B a

  t-app-era : ∀ {m f a A B}
    → σ , Γ ⊨[ m ] f ∶ pi erased A B
    → σ , Γ ⊨[ spec ] a ∶ A
    → σ , Γ ⊨⁰[ m ] app f a ∶ inst B a

  -- The argument is copyable; ⊨ forgets uses, so Data and closure
  -- arguments (⊢'s ⇒-app-reuse and ⇒-app-copy) share this rule.
  t-app-reuse : ∀ {m f a A B}
    → σ , Γ ⊨[ m ] f ∶ pi reuse A B
    → IsCopy σ A
    → σ , Γ ⊨[ m ] a ∶ A
    → σ , Γ ⊨⁰[ m ] app f a ∶ inst B a

  t-idt : ∀ {A a b}
    → σ , Γ ⊨ A wf
    → σ , Γ ⊨[ spec ] a ∶ A
    → σ , Γ ⊨[ spec ] b ∶ A
    → σ , Γ ⊨⁰[ spec ] idt A a b ∶ typ

  t-rfl : ∀ {m A a b}
    → σ ⊢[ spec ] a ≈ b
    → σ , Γ ⊨⁰[ m ] rfl ∶ idt A a b

  t-rwt : ∀ {m eq A l r P t}
    → σ , Γ ⊨[ rwtMode m ] eq ∶ idt A l r
    → σ , ext Γ affine A ⊨ P wf
    → σ , Γ ⊨[ m ] t ∶ inst P r
    → σ , Γ ⊨⁰[ m ] rwt eq P t ∶ inst P l

  -- The predecessor's quantity is any q: ⊢ binds it at predQty Γ e, and
  -- ⊨ does not depend on which non-erased quantity it was.
  t-mNat : ∀ {m q e P z s}
    → σ , Γ ⊨[ m ] e ∶ nat
    → σ , ext Γ affine nat ⊨ P wf
    → σ , Γ ⊨[ m ] z ∶ inst P ze
    → σ , ext Γ q nat ⊨[ m ] s ∶ motSuc P
    → σ , Γ ⊨⁰[ m ] mNat e P z s ∶ inst P e

  t-mEmp : ∀ {m e P}
    → σ , Γ ⊨[ m ] e ∶ empty
    → σ , ext Γ affine empty ⊨ P wf
    → σ , Γ ⊨⁰[ m ] mEmp e P ∶ inst P e

  t-mUnit : ∀ {m e P u}
    → σ , Γ ⊨[ m ] e ∶ unit
    → σ , ext Γ affine unit ⊨ P wf
    → σ , Γ ⊨[ m ] u ∶ inst P one
    → σ , Γ ⊨⁰[ m ] mUnit e P u ∶ inst P e

  t-dty : ∀ {i d}
    → lookupData σ i ≡ ok d
    → σ , Γ ⊨⁰[ spec ] dty i ∶ dtyType (DataDecl.pqtys d) (DataDecl.idxs d)

  t-ctor : ∀ {m i j as e A}
    → Spine (ctor i j) as e
    → CtorApp σ Γ m i j as A
    → σ , Γ ⊨⁰[ m ] e ∶ A

  t-mData : ∀ {m e di ps is d P ars bs}
    → σ , Γ ⊨[ m ] e ∶ appsFrom (dty di) (ps ++ is)
    → lookupData σ di ≡ ok d
    → ars ≡ ctorFieldArities d
    → length ps ≡ nparams d
    → length is ≡ nidxs d
    → Mot⊨ σ Γ di ps (DataDecl.idxs d) P
    → σ , Γ ⊨[ m ] bs brs⟨ di , ps , is , P , 0 ⟩ DataDecl.ctors d
    → σ , Γ ⊨⁰[ m ] mData e P ars bs ∶ motApp P is e

  t-def : ∀ {m i d}
    → lookupDef σ i ≡ ok d
    → allowedDef (Def.dmode d) m ≡ true
    → σ , Γ ⊨⁰[ m ] def i ∶ closed (Def.dtype d)

  t-ann : ∀ {m e A}
    → σ , Γ ⊨ A wf
    → σ , Γ ⊨[ m ] e ∶ A
    → σ , Γ ⊨⁰[ m ] ann e A ∶ A

  t-prod : ∀ {A B}
    → σ , Γ ⊨[ spec ] A ∶ typ
    → σ , Γ ⊨[ spec ] B ∶ typ
    → σ , Γ ⊨⁰[ spec ] prod A B ∶ typ

  t-pair : ∀ {m a b A B}
    → (A ≡ ivl → ⊥)
    → (B ≡ ivl → ⊥)
    → σ , Γ ⊨[ m ] a ∶ A
    → σ , Γ ⊨[ m ] b ∶ B
    → σ , Γ ⊨⁰[ m ] pair a b ∶ prod A B

  -- let (a, b) = e in t: the body under two affine binders, at the
  -- result type weakened past them.
  t-letp : ∀ {m e t A B C}
    → σ , Γ ⊨[ m ] e ∶ prod A B
    → σ , ext (ext Γ affine A) affine (wk B) ⊨[ m ] t ∶ wk (wk C)
    → σ , Γ ⊨⁰[ m ] letp e t ∶ C

  -- Positivity and the product-body test stay in ⊢. A ν that is typed
  -- has kind K and its body is a term of that kind.
  t-nu : ∀ {F K}
    → σ , ext Γ affine K ⊨[ spec ] F ∶ wk K
    → σ , Γ ⊨⁰[ spec ] nu F ∶ K

  -- Inferred unfold: Stream A, the codomain a product with the seed
  -- type in the tail. The pair shape is UShape, dropped here the way
  -- checkBound is.
  t-unf : ∀ {m q seed S f A}
    → σ , Γ ⊨[ m ] seed ∶ S
    → σ , Γ ⊨[ m ] f ∶ pi q S (prod (wk A) (wk S))
    → σ , Γ ⊨⁰[ m ] unf seed f ∶ nu (prod (wk A) (var zero))

  -- Checked unfold at a stream ν X. Eh × X. The tail is the next
  -- seed, so uncons wraps.
  t-unfG : ∀ {m q seed S A h t T Eh G fam}
    → σ , Γ ⊨[ m ] seed ∶ S
    → σ ⊢[ spec ] A ≈ S
    → unfStepOf S T ≡ ok (G , fam)
    → T ≡ nu (prod (wk Eh) (var zero))
    → σ , ext Γ q S ⊨[ m ] pair h t ∶ wk G
    → σ , Γ ⊨⁰[ m ] unf seed (lam q A (pair h t)) ∶ T

  -- Checked unfold at a declared family. The subject is the pair
  -- instantiated at the seed: the tail is already the proof at the
  -- next indices, and uncons reads it.
  t-unfR : ∀ {m q seed S A h t T G fam}
    → σ , Γ ⊨[ m ] seed ∶ S
    → σ ⊢[ spec ] A ≈ S
    → unfStepOf S T ≡ ok (G , fam)
    → fam ≡ true
    → σ , ext Γ q S ⊨[ m ] pair h t ∶ wk G
    → σ , Γ ⊨⁰[ m ] unf seed (pair (inst h seed) (inst t seed)) ∶ T

  t-ucons : ∀ {m s T T′ G fam}
    → σ , Γ ⊨[ m ] s ∶ T
    → σ ⊢[ spec ] T ≈ T′
    → unfStepOf T T′ ≡ ok (G , fam)
    → σ , Γ ⊨⁰[ m ] ucons s ∶ G

  t-f32ty : σ , Γ ⊨⁰[ spec ] f32ty ∶ typ
  t-wbool : σ , Γ ⊨⁰[ spec ] word wbool [] ∶ typ
  -- One rule. F32Shape⊨ fixes the arity and the result. No equation.
  t-f32 : ∀ {m op ts R}
    → F32Shape⊨ σ Γ m op ts R
    → σ , Γ ⊨⁰[ m ] f32 op ts ∶ R

  -- Interval endpoints, dependent path type, path abstraction, and path application.
  t-i0 : ∀ {m} → σ , Γ ⊨⁰[ m ] i0 ∶ ivl
  t-i1 : ∀ {m} → σ , Γ ⊨⁰[ m ] i1 ∶ ivl
  t-pathP : ∀ {A a0 a1}
    → σ , ext Γ reuse ivl ⊨[ spec ] A ∶ typ
    → σ , Γ ⊨[ spec ] a0 ∶ inst A i0
    → σ , Γ ⊨[ spec ] a1 ∶ inst A i1
    → σ , Γ ⊨⁰[ spec ] pathP A a0 a1 ∶ typ
  t-plam : ∀ {m A a0 a1 t}
    → σ , ext Γ reuse ivl ⊨[ m ] t ∶ A
    → σ , Γ ⊢ inst t i0 ≈ᵇ⊨ a0
    → σ , Γ ⊢ inst t i1 ≈ᵇ⊨ a1
    → σ , Γ ⊨⁰[ m ] plam t ∶ pathP A a0 a1
  t-papp : ∀ {m A a0 a1 p r}
    → σ , Γ ⊨[ m ] p ∶ pathP A a0 a1
    → σ , Γ ⊨[ m ] r ∶ ivl
    → σ , Γ ⊨⁰[ m ] papp p r ∶ inst A r
  t-coe : ∀ {m r s A e}
    → σ , ext Γ reuse ivl ⊨[ m ] A kan
    → σ , Γ ⊨[ m ] r ∶ ivl
    → σ , Γ ⊨[ m ] s ∶ ivl
    → σ , ext Γ reuse ivl ⊨[ spec ] A ∶ typ
    → σ , Γ ⊨[ m ] e ∶ inst A r
    → σ , Γ ⊨⁰[ m ] coe r s A e ∶ inst A s
  t-hcom : ∀ {m r s A x u0 u1 c}
    → σ , Γ ⊨[ m ] r ∶ ivl
    → σ , Γ ⊨[ m ] s ∶ ivl
    → σ , ext Γ reuse ivl ⊨[ spec ] A ∶ typ
    → σ , Γ ⊨[ m ] x ∶ ivl
    → σ , ext Γ reuse ivl ⊨[ m ] u0 ∶ wk (inst A i0)
    → σ , ext Γ reuse ivl ⊨[ m ] u1 ∶ wk (inst A i1)
    → σ , ext Γ reuse ivl ⊨[ m ] c ∶ A
    → σ , Γ ⊢ inst u0 r ≈ᵇ⊨ inst c i0
    → σ , Γ ⊢ inst u1 r ≈ᵇ⊨ inst c i1
    → σ , Γ ⊨⁰[ m ] hcom r s A x u0 u1 c ∶ inst A x
  t-trunc : ∀ {A}
    → σ , Γ ⊨[ spec ] A ∶ typ
    → σ , Γ ⊨⁰[ spec ] trunc A ∶ typ
  t-tinc : ∀ {m A a}
    → σ , Γ ⊨[ m ] a ∶ A
    → σ , Γ ⊨⁰[ m ] tinc a ∶ trunc A
  t-tsquash : ∀ {m A x y r}
    → σ , Γ ⊨[ m ] x ∶ trunc A
    → σ , Γ ⊨[ m ] y ∶ trunc A
    → σ , Γ ⊨[ m ] r ∶ ivl
    → σ , Γ ⊨⁰[ m ] tsquash x y r ∶ trunc A
  t-trec : ∀ {m A B h f e}
    → σ , Γ ⊨[ spec ] A ∶ typ
    → σ , Γ ⊨[ spec ] B ∶ typ
    → σ , Γ ⊨[ m ] h ∶ isPropTy B
    → σ , Γ ⊨[ m ] f ∶ pi affine A (wk B)
    → σ , Γ ⊨[ m ] e ∶ trunc A
    → σ , Γ ⊨⁰[ m ] trec A B h f e ∶ B
  t-quot : ∀ {A R}
    → σ , Γ ⊨[ spec ] A ∶ typ
    → σ , Γ ⊨[ spec ] R ∶ quotRelKind A
    → σ , Γ ⊨⁰[ spec ] quot A R ∶ typ
  t-qcls : ∀ {m A R a}
    → σ , Γ ⊨[ m ] a ∶ A
    → σ , Γ ⊨⁰[ m ] qcls a ∶ quot A R
  t-qeq : ∀ {m A R a b rel r}
    → σ , Γ ⊨[ m ] a ∶ A
    → σ , Γ ⊨[ m ] b ∶ A
    → σ , Γ ⊨[ m ] rel ∶ app (app R a) b
    → σ , Γ ⊨[ m ] r ∶ ivl
    → σ , Γ ⊨⁰[ m ] qeq a b rel r ∶ quot A R
  t-qsquash : ∀ {m A R x y p q r}
    → σ , Γ ⊨[ m ] p ∶ pathP (wk (quot A R)) x y
    → σ , Γ ⊨[ m ] q ∶ pathP (wk (quot A R)) x y
    → σ , Γ ⊨[ m ] r ∶ ivl
    → σ , Γ ⊨⁰[ m ] qsquash p q r ∶ pathP (wk (quot A R)) x y
  t-qind : ∀ {m A R B h f resp e}
    → σ , Γ ⊨[ spec ] A ∶ typ
    → σ , Γ ⊨[ spec ] R ∶ quotRelKind A
    → σ , Γ ⊨[ spec ] B ∶ qindMotKind A R
    → σ , Γ ⊨[ m ] h ∶ qindSetTy A R B
    → σ , Γ ⊨[ m ] f ∶ qindClsTy A B
    → σ , Γ ⊨[ m ] resp ∶ qindRespTy A R B f
    → σ , Γ ⊨[ m ] e ∶ quot A R
    → σ , Γ ⊨⁰[ m ] qind A R B h f resp e ∶ app B e
  t-pdiscr : ∀ {m b p}
    → σ , Γ ⊨[ spec ] b ∶ nat
    → σ , Γ ⊨[ m ] p ∶ pathP nat ze (su b)
    → σ , Γ ⊨⁰[ m ] pdiscr b p ∶ empty

data _,_⊨[_]_kan σ Γ where
  kan⊨-base : ∀ {m A}
    → CoeBase A
    → σ , Γ ⊨[ m ] A kan
  kan⊨-prod : ∀ {m B C}
    → σ , Γ ⊨[ m ] B kan
    → σ , Γ ⊨[ m ] C kan
    → σ , Γ ⊨[ m ] prod B C kan
  kan⊨-pi : ∀ {m q B C}
    → (q ≡ erased → ⊥)
    → CopyOk σ q B
    → σ , Γ ⊨[ m ] B kan
    → σ , ext Γ q B ⊨[ m ] C kan
    → σ , Γ ⊨[ m ] pi q B C kan
  kan⊨-pathP : ∀ {m B a0 a1}
    → σ , ext Γ reuse ivl ⊨[ m ] B kan
    → σ , Γ ⊨[ m ] a0 ∶ inst B i0
    → σ , Γ ⊨[ m ] a1 ∶ inst B i1
    → σ , Γ ⊨[ m ] pathP B a0 a1 kan
  kan⊨-trunc : ∀ {m B}
    → σ , Γ ⊨[ m ] B kan
    → σ , Γ ⊨[ m ] trunc B kan

data _,_⊢_≈ᵇ⊨_ σ Γ where
  ≈ᵇ⊨-conv  : ∀ {u v} → σ ⊢[ spec ] u ≈ v → σ , Γ ⊢ u ≈ᵇ⊨ v
  ≈ᵇ⊨-sym   : ∀ {u v} → σ , Γ ⊢ u ≈ᵇ⊨ v → σ , Γ ⊢ v ≈ᵇ⊨ u
  ≈ᵇ⊨-trans : ∀ {u v w} → σ , Γ ⊢ u ≈ᵇ⊨ v → σ , Γ ⊢ v ≈ᵇ⊨ w → σ , Γ ⊢ u ≈ᵇ⊨ w
  ≈ᵇ⊨-p0    : ∀ {p A u0 u1}
    → σ , Γ ⊨[ spec ] p ∶ pathP A u0 u1
    → σ , Γ ⊢ papp p i0 ≈ᵇ⊨ u0
  ≈ᵇ⊨-p1    : ∀ {p A u0 u1}
    → σ , Γ ⊨[ spec ] p ∶ pathP A u0 u1
    → σ , Γ ⊢ papp p i1 ≈ᵇ⊨ u1
  ≈ᵇ⊨-pi    : ∀ {q A A′ B B′}
    → σ , Γ ⊢ A ≈ᵇ⊨ A′ → σ , ext Γ q A ⊢ B ≈ᵇ⊨ B′
    → σ , Γ ⊢ pi q A B ≈ᵇ⊨ pi q A′ B′
  ≈ᵇ⊨-lam   : ∀ {q A A′ u u′}
    → σ , Γ ⊢ A ≈ᵇ⊨ A′ → σ , ext Γ q A ⊢ u ≈ᵇ⊨ u′
    → σ , Γ ⊢ lam q A u ≈ᵇ⊨ lam q A′ u′
  ≈ᵇ⊨-app   : ∀ {f f′ a a′}
    → σ , Γ ⊢ f ≈ᵇ⊨ f′ → σ , Γ ⊢ a ≈ᵇ⊨ a′
    → σ , Γ ⊢ app f a ≈ᵇ⊨ app f′ a′
  ≈ᵇ⊨-su    : ∀ {u u′}
    → σ , Γ ⊢ u ≈ᵇ⊨ u′ → σ , Γ ⊢ su u ≈ᵇ⊨ su u′
  ≈ᵇ⊨-mData : ∀ {e e′ P ars bs bs′}
    → σ , Γ ⊢ e ≈ᵇ⊨ e′ → σ , Γ ⊢ bs ≈ᵇ⊨L bs′
    → σ , Γ ⊢ mData e P ars bs ≈ᵇ⊨ mData e′ P ars bs′
  ≈ᵇ⊨-mNat  : ∀ {e e′ P P′ z z′ s s′}
    → σ , Γ ⊢ e ≈ᵇ⊨ e′ → σ , ext Γ affine nat ⊢ P ≈ᵇ⊨ P′
    → σ , Γ ⊢ z ≈ᵇ⊨ z′ → σ , ext Γ affine nat ⊢ s ≈ᵇ⊨ s′
    → σ , Γ ⊢ mNat e P z s ≈ᵇ⊨ mNat e′ P′ z′ s′
  ≈ᵇ⊨-mEmp  : ∀ {e e′ P P′}
    → σ , Γ ⊢ e ≈ᵇ⊨ e′ → σ , ext Γ affine empty ⊢ P ≈ᵇ⊨ P′
    → σ , Γ ⊢ mEmp e P ≈ᵇ⊨ mEmp e′ P′
  ≈ᵇ⊨-mUnit : ∀ {e e′ P P′ u u′}
    → σ , Γ ⊢ e ≈ᵇ⊨ e′ → σ , ext Γ affine unit ⊢ P ≈ᵇ⊨ P′ → σ , Γ ⊢ u ≈ᵇ⊨ u′
    → σ , Γ ⊢ mUnit e P u ≈ᵇ⊨ mUnit e′ P′ u′
  ≈ᵇ⊨-idt   : ∀ {A A′ a a′ b b′}
    → σ , Γ ⊢ A ≈ᵇ⊨ A′ → σ , Γ ⊢ a ≈ᵇ⊨ a′ → σ , Γ ⊢ b ≈ᵇ⊨ b′
    → σ , Γ ⊢ idt A a b ≈ᵇ⊨ idt A′ a′ b′
  ≈ᵇ⊨-rwt   : ∀ {e e′ P u u′}
    → σ , Γ ⊢ e ≈ᵇ⊨ e′ → σ , Γ ⊢ u ≈ᵇ⊨ u′
    → σ , Γ ⊢ rwt e P u ≈ᵇ⊨ rwt e′ P u′
  ≈ᵇ⊨-ann   : ∀ {e e′ A A′}
    → σ , Γ ⊢ e ≈ᵇ⊨ e′ → σ , Γ ⊢ A ≈ᵇ⊨ A′
    → σ , Γ ⊢ ann e A ≈ᵇ⊨ ann e′ A′
  ≈ᵇ⊨-prod  : ∀ {A A′ B B′}
    → σ , Γ ⊢ A ≈ᵇ⊨ A′ → σ , Γ ⊢ B ≈ᵇ⊨ B′
    → σ , Γ ⊢ prod A B ≈ᵇ⊨ prod A′ B′
  ≈ᵇ⊨-pair  : ∀ {a a′ b b′}
    → σ , Γ ⊢ a ≈ᵇ⊨ a′ → σ , Γ ⊢ b ≈ᵇ⊨ b′
    → σ , Γ ⊢ pair a b ≈ᵇ⊨ pair a′ b′
  ≈ᵇ⊨-ucons : ∀ {s s′}
    → σ , Γ ⊢ s ≈ᵇ⊨ s′ → σ , Γ ⊢ ucons s ≈ᵇ⊨ ucons s′
  ≈ᵇ⊨-pathP : ∀ {A A′ a0 a0′ a1 a1′}
    → σ , ext Γ reuse ivl ⊢ A ≈ᵇ⊨ A′ → σ , Γ ⊢ a0 ≈ᵇ⊨ a0′ → σ , Γ ⊢ a1 ≈ᵇ⊨ a1′
    → σ , Γ ⊢ pathP A a0 a1 ≈ᵇ⊨ pathP A′ a0′ a1′
  ≈ᵇ⊨-plam  : ∀ {u u′}
    → σ , ext Γ reuse ivl ⊢ u ≈ᵇ⊨ u′ → σ , Γ ⊢ plam u ≈ᵇ⊨ plam u′
  ≈ᵇ⊨-papp  : ∀ {p p′ r r′}
    → σ , Γ ⊢ p ≈ᵇ⊨ p′ → σ , Γ ⊢ r ≈ᵇ⊨ r′
    → σ , Γ ⊢ papp p r ≈ᵇ⊨ papp p′ r′
  ≈ᵇ⊨-coe-refl : ∀ {r A e}
    → σ , Γ ⊢ coe r r A e ≈ᵇ⊨ e
  ≈ᵇ⊨-coe : ∀ {r r′ s s′ A A′ e e′}
    → σ , Γ ⊢ r ≈ᵇ⊨ r′ → σ , Γ ⊢ s ≈ᵇ⊨ s′
    → σ , ext Γ reuse ivl ⊢ A ≈ᵇ⊨ A′ → σ , Γ ⊢ e ≈ᵇ⊨ e′
    → σ , Γ ⊢ coe r s A e ≈ᵇ⊨ coe r′ s′ A′ e′
  ≈ᵇ⊨-hcom-refl : ∀ {r A x u0 u1 c}
    → σ , Γ ⊢ hcom r r A x u0 u1 c ≈ᵇ⊨ inst c x
  ≈ᵇ⊨-hcom0 : ∀ {r s A u0 u1 c}
    → σ , Γ ⊢ hcom r s A i0 u0 u1 c ≈ᵇ⊨ inst u0 s
  ≈ᵇ⊨-hcom1 : ∀ {r s A u0 u1 c}
    → σ , Γ ⊢ hcom r s A i1 u0 u1 c ≈ᵇ⊨ inst u1 s
  ≈ᵇ⊨-hcom : ∀ {r r′ s s′ A A′ x x′ u0 u0′ u1 u1′ c c′}
    → σ , Γ ⊢ r ≈ᵇ⊨ r′ → σ , Γ ⊢ s ≈ᵇ⊨ s′
    → σ , ext Γ reuse ivl ⊢ A ≈ᵇ⊨ A′ → σ , Γ ⊢ x ≈ᵇ⊨ x′
    → σ , ext Γ reuse ivl ⊢ u0 ≈ᵇ⊨ u0′
    → σ , ext Γ reuse ivl ⊢ u1 ≈ᵇ⊨ u1′
    → σ , ext Γ reuse ivl ⊢ c ≈ᵇ⊨ c′
    → σ , Γ ⊢ hcom r s A x u0 u1 c ≈ᵇ⊨ hcom r′ s′ A′ x′ u0′ u1′ c′
  ≈ᵇ⊨-trunc : ∀ {A A′}
    → σ , Γ ⊢ A ≈ᵇ⊨ A′ → σ , Γ ⊢ trunc A ≈ᵇ⊨ trunc A′
  ≈ᵇ⊨-tinc : ∀ {a a′}
    → σ , Γ ⊢ a ≈ᵇ⊨ a′ → σ , Γ ⊢ tinc a ≈ᵇ⊨ tinc a′
  ≈ᵇ⊨-tsquash : ∀ {x x′ y y′ r r′}
    → σ , Γ ⊢ x ≈ᵇ⊨ x′ → σ , Γ ⊢ y ≈ᵇ⊨ y′ → σ , Γ ⊢ r ≈ᵇ⊨ r′
    → σ , Γ ⊢ tsquash x y r ≈ᵇ⊨ tsquash x′ y′ r′
  ≈ᵇ⊨-trec : ∀ {A A′ B B′ h h′ f f′ e e′}
    → σ , Γ ⊢ A ≈ᵇ⊨ A′ → σ , Γ ⊢ B ≈ᵇ⊨ B′ → σ , Γ ⊢ h ≈ᵇ⊨ h′
    → σ , Γ ⊢ f ≈ᵇ⊨ f′ → σ , Γ ⊢ e ≈ᵇ⊨ e′
    → σ , Γ ⊢ trec A B h f e ≈ᵇ⊨ trec A′ B′ h′ f′ e′
  ≈ᵇ⊨-quot : ∀ {A A′ R R′}
    → σ , Γ ⊢ A ≈ᵇ⊨ A′ → σ , Γ ⊢ R ≈ᵇ⊨ R′ → σ , Γ ⊢ quot A R ≈ᵇ⊨ quot A′ R′
  ≈ᵇ⊨-qcls : ∀ {a a′}
    → σ , Γ ⊢ a ≈ᵇ⊨ a′ → σ , Γ ⊢ qcls a ≈ᵇ⊨ qcls a′
  ≈ᵇ⊨-qeq : ∀ {a a′ b b′ rel rel′ r r′}
    → σ , Γ ⊢ a ≈ᵇ⊨ a′ → σ , Γ ⊢ b ≈ᵇ⊨ b′ → σ , Γ ⊢ rel ≈ᵇ⊨ rel′ → σ , Γ ⊢ r ≈ᵇ⊨ r′
    → σ , Γ ⊢ qeq a b rel r ≈ᵇ⊨ qeq a′ b′ rel′ r′
  ≈ᵇ⊨-qsquash : ∀ {p p′ q q′ r r′}
    → σ , Γ ⊢ p ≈ᵇ⊨ p′ → σ , Γ ⊢ q ≈ᵇ⊨ q′ → σ , Γ ⊢ r ≈ᵇ⊨ r′
    → σ , Γ ⊢ qsquash p q r ≈ᵇ⊨ qsquash p′ q′ r′
  ≈ᵇ⊨-qind : ∀ {A A′ R R′ B B′ h h′ f f′ resp resp′ e e′}
    → σ , Γ ⊢ A ≈ᵇ⊨ A′ → σ , Γ ⊢ R ≈ᵇ⊨ R′ → σ , Γ ⊢ B ≈ᵇ⊨ B′
    → σ , Γ ⊢ h ≈ᵇ⊨ h′ → σ , Γ ⊢ f ≈ᵇ⊨ f′ → σ , Γ ⊢ resp ≈ᵇ⊨ resp′ → σ , Γ ⊢ e ≈ᵇ⊨ e′
    → σ , Γ ⊢ qind A R B h f resp e ≈ᵇ⊨ qind A′ R′ B′ h′ f′ resp′ e′
  ≈ᵇ⊨-pdiscr : ∀ {b b′ p p′}
    → σ , Γ ⊢ b ≈ᵇ⊨ b′ → σ , Γ ⊢ p ≈ᵇ⊨ p′
    → σ , Γ ⊢ pdiscr b p ≈ᵇ⊨ pdiscr b′ p′

data _,_⊢_≈ᵇ⊨L_ σ Γ where
  ≈ᵇ⊨L-[] : σ , Γ ⊢ [] ≈ᵇ⊨L []
  ≈ᵇ⊨L-∷  : ∀ {u u′ us us′}
    → σ , Γ ⊢ u ≈ᵇ⊨ u′ → σ , Γ ⊢ us ≈ᵇ⊨L us′
    → σ , Γ ⊢ (u ∷ us) ≈ᵇ⊨L (u′ ∷ us′)

data F32Shape⊨ σ Γ where
  fs-lit : ∀ {m b}
    → finite32 b ≡ true
    → F32Shape⊨ σ Γ m (flit b) [] f32ty
  fs-un : ∀ {m t}
    → (k : F32UnOp)
    → σ , Γ ⊨[ m ] t ∶ f32ty
    → F32Shape⊨ σ Γ m (f32Un k) (t ∷ []) f32ty
  fs-bin : ∀ {m x y}
    → (k : F32BinOp)
    → σ , Γ ⊨[ m ] x ∶ f32ty
    → σ , Γ ⊨[ m ] y ∶ f32ty
    → F32Shape⊨ σ Γ m (f32Bin k) (x ∷ y ∷ []) f32ty
  fs-cmp : ∀ {m x y}
    → (k : F32CmpOp)
    → σ , Γ ⊨[ m ] x ∶ f32ty
    → σ , Γ ⊨[ m ] y ∶ f32ty
    → F32Shape⊨ σ Γ m (f32Cmp k) (x ∷ y ∷ []) (word wbool [])

data _,_⊨[_]_▹_⇝_ σ Γ where
  a-[] : ∀ {m T R}
    → σ ⊢[ spec ] T ≈ R
    → σ , Γ ⊨[ m ] T ▹ [] ⇝ R
  a-∷  : ∀ {m T q A B a as R}
    → σ ⊢[ spec ] T ≈ pi q A B
    → σ , Γ ⊨[ fieldMode q m ] a ∶ A
    → σ , Γ ⊨[ m ] inst B a ▹ as ⇝ R
    → σ , Γ ⊨[ m ] T ▹ (a ∷ as) ⇝ R

data CtorApp σ Γ where
  ca : ∀ {m i j as ps idxs d c T}
    → lookupData σ i ≡ ok d
    → lookupCtor d j ≡ ok c
    → length ps ≡ nparams d
    → length idxs ≡ nidxs d
    → InstParams σ (closed (Ctor.ctype c)) ps T
    → σ , Γ ⊨[ m ] T ▹ as ⇝ appsFrom (dty i) (ps ++ idxs)
    → CtorApp σ Γ m i j as (appsFrom (dty i) (ps ++ idxs))

data _,_⊨[_]_brs⟨_,_,_,_,_⟩_ σ Γ where
  b-[] : ∀ {m di ps is P ci}
    → σ , Γ ⊨[ m ] [] brs⟨ di , ps , is , P , ci ⟩ []
  b-∷  : ∀ {m di ps is P ci c cs b bs T X}
    → InstParams σ (closed (Ctor.ctype c)) ps T
    → BrTy σ di ci (length ps) T P [] X
    → σ , Γ ⊨[ m ] b ∶ X
    → σ , Γ ⊨[ m ] bs brs⟨ di , ps , is , P , suc ci ⟩ cs
    → σ , Γ ⊨[ m ] (b ∷ bs) brs⟨ di , ps , is , P , ci ⟩ (c ∷ cs)
  b-skip : ∀ {m di ps is P ci c cs b bs T}
    → InstParams σ (closed (Ctor.ctype c)) ps T
    → Clash σ (length ps) is T
    → σ , Γ ⊨[ m ] bs brs⟨ di , ps , is , P , suc ci ⟩ cs
    → σ , Γ ⊨[ m ] (b ∷ bs) brs⟨ di , ps , is , P , ci ⟩ (c ∷ cs)

Mot⊨ σ Γ di ps [] P = σ , ext Γ affine (appsFrom (dty di) ps) ⊨ P wf
Mot⊨ σ Γ di ps ((q , T) ∷ ixs) P =
  σ , ext Γ q (closed T) ⊨[ spec ] P ∶ motiveTail di (renList suc ps ++ (var zero ∷ [])) ixs

-- Conversion composes.
conv-≈ : ∀ {σ n} {Γ : Ctx n} {m e A B}
  → σ , Γ ⊨[ m ] e ∶ A → σ ⊢[ spec ] A ≈ B → σ , Γ ⊨[ m ] e ∶ B
conv-≈ (conv D c) c′ = conv D (≈-trans c c′)

≈-≡ : ∀ {σ m n} {A B : Tm n} → A ≡ B → σ ⊢[ m ] A ≈ B
≈-≡ refl = ≈-refl

⊨-≡ : ∀ {σ n} {Γ : Ctx n} {m e A B}
  → A ≡ B → σ , Γ ⊨[ m ] e ∶ A → σ , Γ ⊨[ m ] e ∶ B
⊨-≡ refl D = D

⊨⁰-≡ : ∀ {σ n} {Γ : Ctx n} {m e A B}
  → A ≡ B → σ , Γ ⊨⁰[ m ] e ∶ A → σ , Γ ⊨⁰[ m ] e ∶ B
⊨⁰-≡ refl D = D

⊨⁰-subj : ∀ {σ n} {Γ : Ctx n} {m e e′ A}
  → e ≡ e′ → σ , Γ ⊨⁰[ m ] e ∶ A → σ , Γ ⊨⁰[ m ] e′ ∶ A
⊨⁰-subj refl D = D

⊨-ctx : ∀ {σ n} {Γ Γ′ : Ctx n} {m e A}
  → Γ ≡ Γ′ → σ , Γ ⊨[ m ] e ∶ A → σ , Γ′ ⊨[ m ] e ∶ A
⊨-ctx refl D = D

-- The telescope of ▹ may be converted.
▹-≈ : ∀ {σ n} {Γ : Ctx n} {m T T′ as R}
  → σ ⊢[ spec ] T ≈ T′ → σ , Γ ⊨[ m ] T ▹ as ⇝ R → σ , Γ ⊨[ m ] T′ ▹ as ⇝ R
▹-≈ c (a-[] c′) = a-[] (≈-trans (≈-sym c) c′)
▹-≈ c (a-∷ c′ Da ar) = a-∷ (≈-trans (≈-sym c) c′) Da ar

-- Application at each quantity, the argument in the mode ⊢ checks it.
app-q : ∀ {σ n} {Γ : Ctx n} {m f a A B} q
  → σ , Γ ⊨[ m ] f ∶ pi q A B → CopyOk σ q A
  → σ , Γ ⊨[ fieldMode q m ] a ∶ A
  → σ , Γ ⊨[ m ] app f a ∶ inst B a
app-q affine Df _   Da = conv (t-app-aff Df Da) ≈-refl
app-q erased Df _   Da = conv (t-app-era Df Da) ≈-refl
app-q reuse  Df isd Da = conv (t-app-reuse Df isd Da) ≈-refl

------------------------------------------------------------------------
-- Mode weakening.
------------------------------------------------------------------------

⊨-mode : ∀ {σ n} {Γ : Ctx n} {m m′ e A}
  → m ≤ᵐ m′ → σ , Γ ⊨[ m ] e ∶ A → σ , Γ ⊨[ m′ ] e ∶ A
⊨⁰-mode : ∀ {σ n} {Γ : Ctx n} {m m′ e A}
  → m ≤ᵐ m′ → σ , Γ ⊨⁰[ m ] e ∶ A → σ , Γ ⊨⁰[ m′ ] e ∶ A
▹-mode : ∀ {σ n} {Γ : Ctx n} {m m′ T as R}
  → m ≤ᵐ m′ → σ , Γ ⊨[ m ] T ▹ as ⇝ R → σ , Γ ⊨[ m′ ] T ▹ as ⇝ R
ca-mode : ∀ {σ n} {Γ : Ctx n} {m m′ i j as A}
  → m ≤ᵐ m′ → CtorApp σ Γ m i j as A → CtorApp σ Γ m′ i j as A
brs-mode : ∀ {σ n} {Γ : Ctx n} {m m′ bs di ps is P ci cs}
  → m ≤ᵐ m′ → σ , Γ ⊨[ m ] bs brs⟨ di , ps , is , P , ci ⟩ cs
  → σ , Γ ⊨[ m′ ] bs brs⟨ di , ps , is , P , ci ⟩ cs
f32⊨-mode : ∀ {σ n} {Γ : Ctx n} {m m′ op ts R}
  → m ≤ᵐ m′ → F32Shape⊨ σ Γ m op ts R → F32Shape⊨ σ Γ m′ op ts R
kan⊨-mode : ∀ {σ n} {Γ : Ctx n} {m m′ A}
  → m ≤ᵐ m′ → σ , Γ ⊨[ m ] A kan → σ , Γ ⊨[ m′ ] A kan

fieldMode-mono : ∀ q {m m′} → m ≤ᵐ m′ → fieldMode q m ≤ᵐ fieldMode q m′
fieldMode-mono erased _ = ≤ᵐ-spec
fieldMode-mono affine h = h
fieldMode-mono reuse  h = h

⊨-mode h (conv D c) = conv (⊨⁰-mode h D) c

⊨⁰-mode h (t-var v) = t-var (VarOk-mono h v)
⊨⁰-mode h t-ze = t-ze
⊨⁰-mode h (t-su D) = t-su (⊨-mode h D)
⊨⁰-mode h t-one = t-one
⊨⁰-mode ≤ᵐ-spec t-nat = t-nat
⊨⁰-mode ≤ᵐ-spec t-unit = t-unit
⊨⁰-mode ≤ᵐ-spec t-empty = t-empty
⊨⁰-mode ≤ᵐ-spec (t-pi W D) = t-pi W D
⊨⁰-mode h (t-lam W c rok ni D) = t-lam W c rok ni (⊨-mode h D)
⊨⁰-mode h (t-app-aff Df Da) = t-app-aff (⊨-mode h Df) (⊨-mode h Da)
⊨⁰-mode h (t-app-era Df Da) = t-app-era (⊨-mode h Df) Da
⊨⁰-mode h (t-app-reuse Df isd Da) = t-app-reuse (⊨-mode h Df) isd (⊨-mode h Da)
⊨⁰-mode ≤ᵐ-spec (t-idt W Da Db) = t-idt W Da Db
⊨⁰-mode h (t-rfl c) = t-rfl c
⊨⁰-mode h (t-rwt Deq W Dt) = t-rwt (⊨-mode (rwtMode-mono h) Deq) W (⊨-mode h Dt)
⊨⁰-mode h (t-mNat De W Dz Ds) = t-mNat (⊨-mode h De) W (⊨-mode h Dz) (⊨-mode h Ds)
⊨⁰-mode h (t-mEmp De W) = t-mEmp (⊨-mode h De) W
⊨⁰-mode h (t-mUnit De W Du) = t-mUnit (⊨-mode h De) W (⊨-mode h Du)
⊨⁰-mode ≤ᵐ-spec (t-dty lk) = t-dty lk
⊨⁰-mode h (t-ctor sp c) = t-ctor sp (ca-mode h c)
⊨⁰-mode h (t-mData De lk ars≡ lps lis M Bs) =
  t-mData (⊨-mode h De) lk ars≡ lps lis M (brs-mode h Bs)
⊨⁰-mode h (t-def {d = d} lk al) = t-def lk (allowedDef-mono (Def.dmode d) h al)
⊨⁰-mode h (t-ann W D) = t-ann W (⊨-mode h D)
⊨⁰-mode ≤ᵐ-spec (t-prod DA DB) = t-prod DA DB
⊨⁰-mode h (t-pair niA niB Da Db) = t-pair niA niB (⊨-mode h Da) (⊨-mode h Db)
⊨⁰-mode h (t-letp De Dt) = t-letp (⊨-mode h De) (⊨-mode h Dt)
⊨⁰-mode ≤ᵐ-spec (t-nu D) = t-nu D
⊨⁰-mode h (t-unf Ds Df) = t-unf (⊨-mode h Ds) (⊨-mode h Df)
⊨⁰-mode h (t-unfG Ds c st sh Dp) = t-unfG (⊨-mode h Ds) c st sh (⊨-mode h Dp)
⊨⁰-mode h (t-unfR Ds c st nf Dp) = t-unfR (⊨-mode h Ds) c st nf (⊨-mode h Dp)
⊨⁰-mode h (t-ucons Ds c st) = t-ucons (⊨-mode h Ds) c st
⊨⁰-mode ≤ᵐ-spec t-f32ty = t-f32ty
⊨⁰-mode ≤ᵐ-spec t-wbool = t-wbool
⊨⁰-mode h (t-f32 sh) = t-f32 (f32⊨-mode h sh)
⊨⁰-mode h t-i0 = t-i0
⊨⁰-mode h t-i1 = t-i1
⊨⁰-mode ≤ᵐ-spec (t-pathP DA Da0 Da1) = t-pathP DA Da0 Da1
⊨⁰-mode h (t-plam Dt b0 b1) = t-plam (⊨-mode h Dt) b0 b1
⊨⁰-mode h (t-papp Dp Dr) = t-papp (⊨-mode h Dp) (⊨-mode h Dr)
⊨⁰-mode h (t-coe kanA Dr Ds DA De) =
  t-coe (kan⊨-mode h kanA) (⊨-mode h Dr) (⊨-mode h Ds) DA (⊨-mode h De)
⊨⁰-mode h (t-hcom Dr Ds DA Dx Du0 Du1 Dc b0 b1) =
  t-hcom (⊨-mode h Dr) (⊨-mode h Ds) DA (⊨-mode h Dx)
         (⊨-mode h Du0) (⊨-mode h Du1) (⊨-mode h Dc) b0 b1
⊨⁰-mode ≤ᵐ-spec (t-trunc DA) = t-trunc DA
⊨⁰-mode h (t-tinc Da) = t-tinc (⊨-mode h Da)
⊨⁰-mode h (t-tsquash Dx Dy Dr) = t-tsquash (⊨-mode h Dx) (⊨-mode h Dy) (⊨-mode h Dr)
⊨⁰-mode h (t-trec DA DB Dh Df De) =
  t-trec DA DB (⊨-mode h Dh) (⊨-mode h Df) (⊨-mode h De)
⊨⁰-mode ≤ᵐ-spec (t-quot DA DR) = t-quot DA DR
⊨⁰-mode h (t-qcls Da) = t-qcls (⊨-mode h Da)
⊨⁰-mode h (t-qeq Da Db Drel Dr) =
  t-qeq (⊨-mode h Da) (⊨-mode h Db) (⊨-mode h Drel) (⊨-mode h Dr)
⊨⁰-mode h (t-qsquash Dp Dq Dr) =
  t-qsquash (⊨-mode h Dp) (⊨-mode h Dq) (⊨-mode h Dr)
⊨⁰-mode h (t-qind DA DR DB Dh Df Dresp De) =
  t-qind DA DR DB (⊨-mode h Dh) (⊨-mode h Df) (⊨-mode h Dresp) (⊨-mode h De)
⊨⁰-mode h (t-pdiscr Db Dp) = t-pdiscr Db (⊨-mode h Dp)

f32⊨-mode h (fs-lit p) = fs-lit p
f32⊨-mode h (fs-un k D) = fs-un k (⊨-mode h D)
f32⊨-mode h (fs-bin k Dx Dy) = fs-bin k (⊨-mode h Dx) (⊨-mode h Dy)
f32⊨-mode h (fs-cmp k Dx Dy) = fs-cmp k (⊨-mode h Dx) (⊨-mode h Dy)

kan⊨-mode _ (kan⊨-base cb) = kan⊨-base cb
kan⊨-mode h (kan⊨-prod kB kC) = kan⊨-prod (kan⊨-mode h kB) (kan⊨-mode h kC)
kan⊨-mode h (kan⊨-pi ne rok kB kC) = kan⊨-pi ne rok (kan⊨-mode h kB) (kan⊨-mode h kC)
kan⊨-mode h (kan⊨-pathP kB Da0 Da1) =
  kan⊨-pathP (kan⊨-mode h kB) (⊨-mode h Da0) (⊨-mode h Da1)
kan⊨-mode h (kan⊨-trunc kB) = kan⊨-trunc (kan⊨-mode h kB)

▹-mode h (a-[] c) = a-[] c
▹-mode h (a-∷ {q = q} c Da ar) = a-∷ c (⊨-mode (fieldMode-mono q h) Da) (▹-mode h ar)

ca-mode h (ca lk lkc lps lidx ip ar) = ca lk lkc lps lidx ip (▹-mode h ar)

brs-mode h b-[] = b-[]
brs-mode h (b-∷ ip bt Db Bs) = b-∷ ip bt (⊨-mode h Db) (brs-mode h Bs)
brs-mode h (b-skip ip cl Bs) = b-skip ip cl (brs-mode h Bs)

------------------------------------------------------------------------
-- Contexts: lookup under ext.
------------------------------------------------------------------------

qty-ext-suc : ∀ {n} (Γ : Ctx n) q A (x : Fin n)
  → qtyOf (ext Γ q A) (suc x) ≡ qtyOf Γ x
qty-ext-suc Γ q A x rewrite lookup-map x wkBind Γ = refl

typ-ext-suc : ∀ {n} (Γ : Ctx n) q A (x : Fin n)
  → typOf (ext Γ q A) (suc x) ≡ wk (typOf Γ x)
typ-ext-suc Γ q A x rewrite lookup-map x wkBind Γ = refl

------------------------------------------------------------------------
-- Renaming. Γ renames into Δ along ρ when qtys agree and types are
-- renamed.
------------------------------------------------------------------------

-- dtyType is closed.
dtyType-ren : ∀ {n k} (ρ : Fin n → Fin k) qs ixs
  → ren ρ (dtyType qs ixs) ≡ dtyType qs ixs
dtyType-ren ρ [] [] = refl
dtyType-ren ρ (q ∷ qs) ixs = cong (pi q typ) (dtyType-ren (lift ρ) qs ixs)
dtyType-ren ρ [] ((q , T) ∷ ixs) rewrite closed-ren ρ T = cong (pi q (closed T)) (dtyType-ren (lift ρ) [] ixs)

dtyType-sub : ∀ {n k} (τ : Fin n → Tm k) qs ixs
  → sub τ (dtyType qs ixs) ≡ dtyType qs ixs
dtyType-sub τ [] [] = refl
dtyType-sub τ (q ∷ qs) ixs = cong (pi q typ) (dtyType-sub (lifts τ) qs ixs)
dtyType-sub τ [] ((q , T) ∷ ixs) rewrite closed-sub τ T = cong (pi q (closed T)) (dtyType-sub (lifts τ) [] ixs)


-- unfStepOf commutes with renaming. A bare ν instantiates the first
-- argument; an applied family ignores it and keeps the indices.
applyFam-ren : ∀ {n m} (ρ : Fin n → Fin m) (t : Tm n) (is : List (Tm n))
  → applyFam (ren ρ t) (renList ρ is) ≡ ren ρ (applyFam t is)
applyFam-ren ρ t [] = refl
applyFam-ren ρ (var x) (i ∷ is) = applyFam-ren ρ (app (var x) i) is
applyFam-ren ρ typ (i ∷ is) = applyFam-ren ρ (app typ i) is
applyFam-ren ρ (pi q A B) (i ∷ is) = applyFam-ren ρ (app (pi q A B) i) is
applyFam-ren ρ (lam q A b) (i ∷ is) rewrite sym (ren-inst ρ b i) =
  applyFam-ren ρ (inst b i) is
applyFam-ren ρ (app f a) (i ∷ is) = applyFam-ren ρ (app (app f a) i) is
applyFam-ren ρ nat (i ∷ is) = applyFam-ren ρ (app nat i) is
applyFam-ren ρ ze (i ∷ is) = applyFam-ren ρ (app ze i) is
applyFam-ren ρ (su u) (i ∷ is) = applyFam-ren ρ (app (su u) i) is
applyFam-ren ρ unit (i ∷ is) = applyFam-ren ρ (app unit i) is
applyFam-ren ρ one (i ∷ is) = applyFam-ren ρ (app one i) is
applyFam-ren ρ empty (i ∷ is) = applyFam-ren ρ (app empty i) is
applyFam-ren ρ (dty x) (i ∷ is) = applyFam-ren ρ (app (dty x) i) is
applyFam-ren ρ (ctor x y) (i ∷ is) = applyFam-ren ρ (app (ctor x y) i) is
applyFam-ren ρ (mData e P ars bs) (i ∷ is) = applyFam-ren ρ (app (mData e P ars bs) i) is
applyFam-ren ρ (mNat e P z s) (i ∷ is) = applyFam-ren ρ (app (mNat e P z s) i) is
applyFam-ren ρ (mEmp e P) (i ∷ is) = applyFam-ren ρ (app (mEmp e P) i) is
applyFam-ren ρ (mUnit e P u) (i ∷ is) = applyFam-ren ρ (app (mUnit e P u) i) is
applyFam-ren ρ (idt A a b) (i ∷ is) = applyFam-ren ρ (app (idt A a b) i) is
applyFam-ren ρ rfl (i ∷ is) = applyFam-ren ρ (app rfl i) is
applyFam-ren ρ (rwt e P t) (i ∷ is) = applyFam-ren ρ (app (rwt e P t) i) is
applyFam-ren ρ (def x) (i ∷ is) = applyFam-ren ρ (app (def x) i) is
applyFam-ren ρ (ann e A) (i ∷ is) = applyFam-ren ρ (app (ann e A) i) is
applyFam-ren ρ (prod A B) (i ∷ is) = applyFam-ren ρ (app (prod A B) i) is
applyFam-ren ρ (pair a b) (i ∷ is) = applyFam-ren ρ (app (pair a b) i) is
applyFam-ren ρ (letp e t) (i ∷ is) = applyFam-ren ρ (app (letp e t) i) is
applyFam-ren ρ (nu F) (i ∷ is) = applyFam-ren ρ (app (nu F) i) is
applyFam-ren ρ (unf s f) (i ∷ is) = applyFam-ren ρ (app (unf s f) i) is
applyFam-ren ρ (ucons s) (i ∷ is) = applyFam-ren ρ (app (ucons s) i) is
applyFam-ren ρ i64 (i ∷ is) = applyFam-ren ρ (app i64 i) is
applyFam-ren ρ f32ty (i ∷ is) = applyFam-ren ρ (app f32ty i) is
applyFam-ren ρ (tensor d s) (i ∷ is) = applyFam-ren ρ (app (tensor d s) i) is
applyFam-ren ρ (addi x y) (i ∷ is) = applyFam-ren ρ (app (addi x y) i) is
applyFam-ren ρ (muli x y) (i ∷ is) = applyFam-ren ρ (app (muli x y) i) is
applyFam-ren ρ (addt t u) (i ∷ is) = applyFam-ren ρ (app (addt t u) i) is
applyFam-ren ρ (toi64 t) (i ∷ is) = applyFam-ren ρ (app (toi64 t) i) is
applyFam-ren ρ (packi x y) (i ∷ is) = applyFam-ren ρ (app (packi x y) i) is
applyFam-ren ρ (word op ts) (i ∷ is) = applyFam-ren ρ (app (word op ts) i) is
applyFam-ren ρ (f32 op ts) (i ∷ is) = applyFam-ren ρ (app (f32 op ts) i) is
applyFam-ren ρ ivl (i ∷ is) = applyFam-ren ρ (app ivl i) is
applyFam-ren ρ i0 (i ∷ is) = applyFam-ren ρ (app i0 i) is
applyFam-ren ρ i1 (i ∷ is) = applyFam-ren ρ (app i1 i) is
applyFam-ren ρ (pathP A a b) (i ∷ is) = applyFam-ren ρ (app (pathP A a b) i) is
applyFam-ren ρ (plam t) (i ∷ is) = applyFam-ren ρ (app (plam t) i) is
applyFam-ren ρ (papp p r) (i ∷ is) = applyFam-ren ρ (app (papp p r) i) is
applyFam-ren ρ (coe r s A e) (i ∷ is) = applyFam-ren ρ (app (coe r s A e) i) is
applyFam-ren ρ (hcom r s A x u0 u1 c) (i ∷ is) = applyFam-ren ρ (app (hcom r s A x u0 u1 c) i) is
applyFam-ren ρ (trunc A) (i ∷ is) = applyFam-ren ρ (app (trunc A) i) is
applyFam-ren ρ (tinc a) (i ∷ is) = applyFam-ren ρ (app (tinc a) i) is
applyFam-ren ρ (tsquash x y r) (i ∷ is) = applyFam-ren ρ (app (tsquash x y r) i) is
applyFam-ren ρ (trec A B h f e) (i ∷ is) = applyFam-ren ρ (app (trec A B h f e) i) is
applyFam-ren ρ (quot A R) (i ∷ is) = applyFam-ren ρ (app (quot A R) i) is
applyFam-ren ρ (qcls a) (i ∷ is) = applyFam-ren ρ (app (qcls a) i) is
applyFam-ren ρ (qeq a b rel r) (i ∷ is) = applyFam-ren ρ (app (qeq a b rel r) i) is
applyFam-ren ρ (qsquash p q r) (i ∷ is) = applyFam-ren ρ (app (qsquash p q r) i) is
applyFam-ren ρ (qind A R B h f resp e) (i ∷ is) =
  applyFam-ren ρ (app (qind A R B h f resp e) i) is
applyFam-ren ρ (pdiscr b p) (i ∷ is) =
  applyFam-ren ρ (app (pdiscr b p) i) is

unfFam-ren : ∀ {n m} (ρ : Fin n → Fin m) S F is {G fam}
  → unfFam S F is ≡ ok (G , fam)
  → unfFam (ren ρ S) (ren (lift ρ) F) (renList ρ is) ≡ ok (ren ρ G , fam)
unfFam-ren ρ S F [] refl = cong (λ g → ok (g , false)) (sym (ren-inst ρ F S))
unfFam-ren ρ S (lam q A b) (i ∷ is) refl =
  cong (λ g → ok (g , true))
    (trans (cong (λ t → applyFam t (renList ρ (i ∷ is)))
             (sym (ren-inst ρ (lam q A b) (nu (lam q A b)))))
           (applyFam-ren ρ (inst (lam q A b) (nu (lam q A b))) (i ∷ is)))
unfFam-ren ρ S (var _) (_ ∷ _) ()
unfFam-ren ρ S typ (_ ∷ _) ()
unfFam-ren ρ S (pi _ _ _) (_ ∷ _) ()
unfFam-ren ρ S (app _ _) (_ ∷ _) ()
unfFam-ren ρ S nat (_ ∷ _) ()
unfFam-ren ρ S ze (_ ∷ _) ()
unfFam-ren ρ S (su _) (_ ∷ _) ()
unfFam-ren ρ S unit (_ ∷ _) ()
unfFam-ren ρ S one (_ ∷ _) ()
unfFam-ren ρ S empty (_ ∷ _) ()
unfFam-ren ρ S (dty _) (_ ∷ _) ()
unfFam-ren ρ S (ctor _ _) (_ ∷ _) ()
unfFam-ren ρ S (mData _ _ ars _) (_ ∷ _) ()
unfFam-ren ρ S (mNat _ _ _ _) (_ ∷ _) ()
unfFam-ren ρ S (mEmp _ _) (_ ∷ _) ()
unfFam-ren ρ S (mUnit _ _ _) (_ ∷ _) ()
unfFam-ren ρ S (idt _ _ _) (_ ∷ _) ()
unfFam-ren ρ S rfl (_ ∷ _) ()
unfFam-ren ρ S (rwt _ _ _) (_ ∷ _) ()
unfFam-ren ρ S (def _) (_ ∷ _) ()
unfFam-ren ρ S (ann _ _) (_ ∷ _) ()
unfFam-ren ρ S (prod _ _) (_ ∷ _) ()
unfFam-ren ρ S (pair _ _) (_ ∷ _) ()
unfFam-ren ρ S (letp _ _) (_ ∷ _) ()
unfFam-ren ρ S (nu _) (_ ∷ _) ()
unfFam-ren ρ S (unf _ _) (_ ∷ _) ()
unfFam-ren ρ S (ucons _) (_ ∷ _) ()
unfFam-ren ρ S i64 (_ ∷ _) ()
unfFam-ren ρ S f32ty (_ ∷ _) ()
unfFam-ren ρ S (tensor _ _) (_ ∷ _) ()
unfFam-ren ρ S (addi _ _) (_ ∷ _) ()
unfFam-ren ρ S (muli _ _) (_ ∷ _) ()
unfFam-ren ρ S (addt _ _) (_ ∷ _) ()
unfFam-ren ρ S (toi64 _) (_ ∷ _) ()
unfFam-ren ρ S (packi _ _) (_ ∷ _) ()
unfFam-ren ρ S (word _ _) (_ ∷ _) ()
unfFam-ren ρ S (f32 _ _) (_ ∷ _) ()
unfFam-ren ρ S ivl (_ ∷ _) ()
unfFam-ren ρ S i0 (_ ∷ _) ()
unfFam-ren ρ S i1 (_ ∷ _) ()
unfFam-ren ρ S (pathP _ _ _) (_ ∷ _) ()
unfFam-ren ρ S (plam _) (_ ∷ _) ()
unfFam-ren ρ S (papp _ _) (_ ∷ _) ()
unfFam-ren ρ S (coe _ _ _ _) (_ ∷ _) ()
unfFam-ren ρ S (hcom _ _ _ _ _ _ _) (_ ∷ _) ()
unfFam-ren ρ S (trunc _) (_ ∷ _) ()
unfFam-ren ρ S (tinc _) (_ ∷ _) ()
unfFam-ren ρ S (tsquash _ _ _) (_ ∷ _) ()
unfFam-ren ρ S (trec _ _ _ _ _) (_ ∷ _) ()
unfFam-ren ρ S (quot _ _) (_ ∷ _) ()
unfFam-ren ρ S (qcls _) (_ ∷ _) ()
unfFam-ren ρ S (qeq _ _ _ _) (_ ∷ _) ()
unfFam-ren ρ S (qsquash _ _ _) (_ ∷ _) ()
unfFam-ren ρ S (qind _ _ _ _ _ _ _) (_ ∷ _) ()
unfFam-ren ρ S (pdiscr _ _) (_ ∷ _) ()

unfStepOf-ren : ∀ {n m} (ρ : Fin n → Fin m) (S T : Tm n) {G fam}
  → unfStepOf S T ≡ ok (G , fam)
  → unfStepOf (ren ρ S) (ren ρ T) ≡ ok (ren ρ G , fam)
unfStepOf-ren ρ S (nu F) refl = cong (λ g → ok (g , false)) (sym (ren-inst ρ F S))
unfStepOf-ren ρ S (app f a) eq = go f (a ∷ []) eq
  where
  go : ∀ (h : Tm _) is {G′ fam′}
    → unfSpine S (unspine-go h is) ≡ ok (G′ , fam′)
    → unfSpine (ren ρ S) (unspine-go (ren ρ h) (renList ρ is)) ≡ ok (ren ρ G′ , fam′)
  go (app f′ a′) is eq′ = go f′ (a′ ∷ is) eq′
  go (nu F) is eq′ = unfFam-ren ρ S F is eq′
  go (var _) _ ()
  go typ _ ()
  go (pi _ _ _) _ ()
  go (lam _ _ _) _ ()
  go nat _ ()
  go ze _ ()
  go (su _) _ ()
  go unit _ ()
  go one _ ()
  go empty _ ()
  go (dty _) _ ()
  go (ctor _ _) _ ()
  go (mData _ _ ars _) _ ()
  go (mNat _ _ _ _) _ ()
  go (mEmp _ _) _ ()
  go (mUnit _ _ _) _ ()
  go (idt _ _ _) _ ()
  go rfl _ ()
  go (rwt _ _ _) _ ()
  go (def _) _ ()
  go (ann _ _) _ ()
  go (prod _ _) _ ()
  go (pair _ _) _ ()
  go (letp _ _) _ ()
  go (unf _ _) _ ()
  go (ucons _) _ ()
  go i64 _ ()
  go f32ty _ ()
  go (tensor _ _) _ ()
  go (addi _ _) _ ()
  go (muli _ _) _ ()
  go (addt _ _) _ ()
  go (toi64 _) _ ()
  go (packi _ _) _ ()
  go (word _ _) _ ()
  go (f32 _ _) _ ()
  go ivl _ ()
  go i0 _ ()
  go i1 _ ()
  go (pathP _ _ _) _ ()
  go (plam _) _ ()
  go (papp _ _) _ ()
  go (coe _ _ _ _) _ ()
  go (hcom _ _ _ _ _ _ _) _ ()
  go (trunc _) _ ()
  go (tinc _) _ ()
  go (tsquash _ _ _) _ ()
  go (trec _ _ _ _ _) _ ()
  go (quot _ _) _ ()
  go (qcls _) _ ()
  go (qeq _ _ _ _) _ ()
  go (qsquash _ _ _) _ ()
  go (qind _ _ _ _ _ _ _) _ ()
  go (pdiscr _ _) _ ()
unfStepOf-ren ρ S (var _) ()
unfStepOf-ren ρ S typ ()
unfStepOf-ren ρ S (pi _ _ _) ()
unfStepOf-ren ρ S (lam _ _ _) ()
unfStepOf-ren ρ S nat ()
unfStepOf-ren ρ S ze ()
unfStepOf-ren ρ S (su _) ()
unfStepOf-ren ρ S unit ()
unfStepOf-ren ρ S one ()
unfStepOf-ren ρ S empty ()
unfStepOf-ren ρ S (dty _) ()
unfStepOf-ren ρ S (ctor _ _) ()
unfStepOf-ren ρ S (mData _ _ ars _) ()
unfStepOf-ren ρ S (mNat _ _ _ _) ()
unfStepOf-ren ρ S (mEmp _ _) ()
unfStepOf-ren ρ S (mUnit _ _ _) ()
unfStepOf-ren ρ S (idt _ _ _) ()
unfStepOf-ren ρ S rfl ()
unfStepOf-ren ρ S (rwt _ _ _) ()
unfStepOf-ren ρ S (def _) ()
unfStepOf-ren ρ S (ann _ _) ()
unfStepOf-ren ρ S (prod _ _) ()
unfStepOf-ren ρ S (pair _ _) ()
unfStepOf-ren ρ S (letp _ _) ()
unfStepOf-ren ρ S (unf _ _) ()
unfStepOf-ren ρ S (ucons _) ()
unfStepOf-ren ρ S i64 ()
unfStepOf-ren ρ S f32ty ()
unfStepOf-ren ρ S (tensor _ _) ()
unfStepOf-ren ρ S (addi _ _) ()
unfStepOf-ren ρ S (muli _ _) ()
unfStepOf-ren ρ S (addt _ _) ()
unfStepOf-ren ρ S (toi64 _) ()
unfStepOf-ren ρ S (packi _ _) ()
unfStepOf-ren ρ S (word _ _) ()
unfStepOf-ren ρ S (f32 _ _) ()
unfStepOf-ren ρ S ivl ()
unfStepOf-ren ρ S i0 ()
unfStepOf-ren ρ S i1 ()
unfStepOf-ren ρ S (pathP _ _ _) ()
unfStepOf-ren ρ S (plam _) ()
unfStepOf-ren ρ S (papp _ _) ()
unfStepOf-ren ρ S (coe _ _ _ _) ()
unfStepOf-ren ρ S (hcom _ _ _ _ _ _ _) ()
unfStepOf-ren ρ S (trunc _) ()
unfStepOf-ren ρ S (tinc _) ()
unfStepOf-ren ρ S (tsquash _ _ _) ()
unfStepOf-ren ρ S (trec _ _ _ _ _) ()
unfStepOf-ren ρ S (quot _ _) ()
unfStepOf-ren ρ S (qcls _) ()
unfStepOf-ren ρ S (qeq _ _ _ _) ()
unfStepOf-ren ρ S (qsquash _ _ _) ()
unfStepOf-ren ρ S (qind _ _ _ _ _ _ _) ()
unfStepOf-ren ρ S (pdiscr _ _) ()

Ren : ∀ {n k} → (Fin n → Fin k) → Ctx n → Ctx k → Set
Ren ρ Γ Δ = ∀ x → (qtyOf Δ (ρ x) ≡ qtyOf Γ x) × (typOf Δ (ρ x) ≡ ren ρ (typOf Γ x))

Ren-lift : ∀ {n k} {ρ : Fin n → Fin k} {Γ Δ}
  → Ren ρ Γ Δ → ∀ q A → Ren (lift ρ) (ext Γ q A) (ext Δ q (ren ρ A))
Ren-lift {ρ = ρ} r q A zero = refl , sym (ren-wk ρ A)
Ren-lift {ρ = ρ} {Γ} {Δ} r q A (suc x)
  rewrite qty-ext-suc Δ q (ren ρ A) (ρ x) | typ-ext-suc Δ q (ren ρ A) (ρ x)
        | qty-ext-suc Γ q A x | typ-ext-suc Γ q A x | proj₂ (r x) =
  proj₁ (r x) , sym (ren-wk ρ (typOf Γ x))

-- Weakening by one binder.
Ren-wk : ∀ {n} (Γ : Ctx n) q A → Ren suc Γ (ext Γ q A)
Ren-wk Γ q A x = qty-ext-suc Γ q A x , typ-ext-suc Γ q A x

-- The empty context renames into any context.
Ren-closed : ∀ {n} (Γ : Ctx n) → Ren fromZero ε Γ
Ren-closed Γ ()

-- The codomain of an inferred unfold sits under the Π, so wk commutes
-- with renaming there and the ν variable stays zero.
unf-ren⁰ : ∀ {σ n k m q} {ρ : Fin n → Fin k} {Δ : Ctx k} {seed′ f′}
  (S A : Tm n)
  → σ , Δ ⊨[ m ] seed′ ∶ ren ρ S
  → σ , Δ ⊨[ m ] f′ ∶ ren ρ (pi q S (prod (wk A) (wk S)))
  → σ , Δ ⊨⁰[ m ] unf seed′ f′ ∶ ren ρ (nu (prod (wk A) (var zero)))
unf-ren⁰ {ρ = ρ} S A Ds Df rewrite ren-wk ρ A | ren-wk ρ S = t-unf Ds Df

unf-sub⁰ : ∀ {σ n k m q} {τ : Fin n → Tm k} {Δ : Ctx k} {seed′ f′}
  (S A : Tm n)
  → σ , Δ ⊨[ m ] seed′ ∶ sub τ S
  → σ , Δ ⊨[ m ] f′ ∶ sub τ (pi q S (prod (wk A) (wk S)))
  → σ , Δ ⊨[ m ] unf seed′ f′ ∶ sub τ (nu (prod (wk A) (var zero)))
unf-sub⁰ {τ = τ} S A Ds Df rewrite sub-wk τ A | sub-wk τ S =
  conv (t-unf Ds Df) ≈-refl

⊨-ren : ∀ {σ n k} {ρ : Fin n → Fin k} {Γ Δ m e A}
  → Ren ρ Γ Δ → σ , Γ ⊨[ m ] e ∶ A → σ , Δ ⊨[ m ] ren ρ e ∶ ren ρ A
⊨⁰-ren : ∀ {σ n k} {ρ : Fin n → Fin k} {Γ Δ m e A}
  → Ren ρ Γ Δ → σ , Γ ⊨⁰[ m ] e ∶ A → σ , Δ ⊨⁰[ m ] ren ρ e ∶ ren ρ A
wf-ren : ∀ {σ n k} {ρ : Fin n → Fin k} {Γ Δ A}
  → Ren ρ Γ Δ → σ , Γ ⊨ A wf → σ , Δ ⊨ ren ρ A wf
▹-ren : ∀ {σ n k} {ρ : Fin n → Fin k} {Γ Δ m T as R}
  → Ren ρ Γ Δ → σ , Γ ⊨[ m ] T ▹ as ⇝ R
  → σ , Δ ⊨[ m ] ren ρ T ▹ renList ρ as ⇝ ren ρ R
ca-ren : ∀ {σ n k} {ρ : Fin n → Fin k} {Γ Δ m i j as A}
  → Ren ρ Γ Δ → CtorApp σ Γ m i j as A → CtorApp σ Δ m i j (renList ρ as) (ren ρ A)
brs-ren : ∀ {σ n k} {ρ : Fin n → Fin k} {Γ Δ m bs di ps is P ci cs}
  → Ren ρ Γ Δ → σ , Γ ⊨[ m ] bs brs⟨ di , ps , is , P , ci ⟩ cs
  → σ , Δ ⊨[ m ] renList ρ bs brs⟨ di , renList ρ ps , renList ρ is , ren (lift ρ) P , ci ⟩ cs
mot-ren : ∀ {σ n k} {ρ : Fin n → Fin k} {Γ Δ di ps ixs P}
  → Ren ρ Γ Δ → Mot⊨ σ Γ di ps ixs P → Mot⊨ σ Δ di (renList ρ ps) ixs (ren (lift ρ) P)
f32⊨-ren : ∀ {σ n k} {ρ : Fin n → Fin k} {Γ Δ m op ts R}
  → Ren ρ Γ Δ → F32Shape⊨ σ Γ m op ts R
  → F32Shape⊨ σ Δ m op (renList ρ ts) (ren ρ R)
≈ᵇ⊨-ren : ∀ {σ n k} {ρ : Fin n → Fin k} {Γ Δ u v}
  → Ren ρ Γ Δ → σ , Γ ⊢ u ≈ᵇ⊨ v → σ , Δ ⊢ ren ρ u ≈ᵇ⊨ ren ρ v
≈ᵇ⊨L-ren : ∀ {σ n k} {ρ : Fin n → Fin k} {Γ Δ us vs}
  → Ren ρ Γ Δ → σ , Γ ⊢ us ≈ᵇ⊨L vs → σ , Δ ⊢ renList ρ us ≈ᵇ⊨L renList ρ vs
kan⊨-ren : ∀ {σ n k} {ρ : Fin n → Fin k} {Γ Δ m A}
  → Ren ρ Γ Δ → σ , Γ ⊨[ m ] A kan → σ , Δ ⊨[ m ] ren ρ A kan

ren-notIvl : ∀ {n m} (ρ : Fin n → Fin m) {T : Tm n} → (T ≡ ivl → ⊥) → ren ρ T ≡ ivl → ⊥
ren-notIvl _ {ivl} h refl = h refl
ren-notIvl _ {var _} _ ()
ren-notIvl _ {typ} _ ()
ren-notIvl _ {pi _ _ _} _ ()
ren-notIvl _ {lam _ _ _} _ ()
ren-notIvl _ {app _ _} _ ()
ren-notIvl _ {nat} _ ()
ren-notIvl _ {ze} _ ()
ren-notIvl _ {su _} _ ()
ren-notIvl _ {unit} _ ()
ren-notIvl _ {one} _ ()
ren-notIvl _ {empty} _ ()
ren-notIvl _ {dty _} _ ()
ren-notIvl _ {ctor _ _} _ ()
ren-notIvl _ {mData _ _ _ _} _ ()
ren-notIvl _ {mNat _ _ _ _} _ ()
ren-notIvl _ {mEmp _ _} _ ()
ren-notIvl _ {mUnit _ _ _} _ ()
ren-notIvl _ {idt _ _ _} _ ()
ren-notIvl _ {rfl} _ ()
ren-notIvl _ {rwt _ _ _} _ ()
ren-notIvl _ {def _} _ ()
ren-notIvl _ {ann _ _} _ ()
ren-notIvl _ {prod _ _} _ ()
ren-notIvl _ {pair _ _} _ ()
ren-notIvl _ {letp _ _} _ ()
ren-notIvl _ {nu _} _ ()
ren-notIvl _ {unf _ _} _ ()
ren-notIvl _ {ucons _} _ ()
ren-notIvl _ {i64} _ ()
ren-notIvl _ {f32ty} _ ()
ren-notIvl _ {tensor _ _} _ ()
ren-notIvl _ {addi _ _} _ ()
ren-notIvl _ {muli _ _} _ ()
ren-notIvl _ {addt _ _} _ ()
ren-notIvl _ {toi64 _} _ ()
ren-notIvl _ {packi _ _} _ ()
ren-notIvl _ {word _ _} _ ()
ren-notIvl _ {f32 _ _} _ ()
ren-notIvl _ {i0} _ ()
ren-notIvl _ {i1} _ ()
ren-notIvl _ {pathP _ _ _} _ ()
ren-notIvl _ {plam _} _ ()
ren-notIvl _ {papp _ _} _ ()
ren-notIvl _ {coe _ _ _ _} _ ()
ren-notIvl _ {hcom _ _ _ _ _ _ _} _ ()
ren-notIvl _ {trunc _} _ ()
ren-notIvl _ {tinc _} _ ()
ren-notIvl _ {tsquash _ _ _} _ ()
ren-notIvl _ {trec _ _ _ _ _} _ ()
ren-notIvl _ {quot _ _} _ ()
ren-notIvl _ {qcls _} _ ()
ren-notIvl _ {qeq _ _ _ _} _ ()
ren-notIvl _ {qsquash _ _ _} _ ()
ren-notIvl _ {qind _ _ _ _ _ _ _} _ ()
ren-notIvl _ {pdiscr _ _} _ ()

⊨-ren {ρ = ρ} r (conv D c) = conv (⊨⁰-ren r D) (≈-ren ρ c)

⊨⁰-ren {ρ = ρ} {Γ} {Δ} {m} r (t-var {x = x} v) with r x
... | eq , et =
  subst (λ T → _ , Δ ⊨⁰[ m ] var (ρ x) ∶ T) et
    (t-var (subst (VarOk m) (sym eq) v))
⊨⁰-ren r t-ze = t-ze
⊨⁰-ren r (t-su D) = t-su (⊨-ren r D)
⊨⁰-ren r t-one = t-one
⊨⁰-ren r t-nat = t-nat
⊨⁰-ren r t-unit = t-unit
⊨⁰-ren r t-empty = t-empty
⊨⁰-ren r (t-pi W D) = t-pi (wf-ren r W) (⊨-ren (Ren-lift r _ _) D)
⊨⁰-ren {ρ = ρ} r (t-lam {q = q} W c rok ni D) =
  t-lam (wf-ren r W) (≈-ren ρ c) (CopyOk-ren ρ q rok) (ren-notIvl (lift ρ) ni) (⊨-ren (Ren-lift r _ _) D)
⊨⁰-ren {ρ = ρ} r (t-app-aff {a = a} {B = B} Df Da) rewrite ren-inst ρ B a =
  t-app-aff (⊨-ren r Df) (⊨-ren r Da)
⊨⁰-ren {ρ = ρ} r (t-app-era {a = a} {B = B} Df Da) rewrite ren-inst ρ B a =
  t-app-era (⊨-ren r Df) (⊨-ren r Da)
⊨⁰-ren {ρ = ρ} r (t-app-reuse {a = a} {B = B} Df isd Da) rewrite ren-inst ρ B a =
  t-app-reuse (⊨-ren r Df) (IsCopy-ren ρ isd) (⊨-ren r Da)
⊨⁰-ren r (t-idt W Da Db) = t-idt (wf-ren r W) (⊨-ren r Da) (⊨-ren r Db)
⊨⁰-ren {ρ = ρ} r (t-rfl c) = t-rfl (≈-ren ρ c)
⊨⁰-ren {σ = σ} {ρ = ρ} {Δ = Δ} {m = m} r (t-rwt {eq = eq} {l = l} {r = r′} {P = P} {t = t} Deq W Dt) =
  subst (λ Ty → σ , Δ ⊨⁰[ m ] rwt (ren ρ eq) (ren (lift ρ) P) (ren ρ t) ∶ Ty)
        (sym (ren-inst ρ P l))
        (t-rwt (⊨-ren r Deq) (wf-ren (Ren-lift r _ _) W)
          (⊨-≡ (ren-inst ρ P r′) (⊨-ren r Dt)))
⊨⁰-ren {ρ = ρ} r (t-mNat {e = e} {P = P} De W Dz Ds) rewrite ren-inst ρ P e =
  t-mNat (⊨-ren r De) (wf-ren (Ren-lift r _ _) W)
    (⊨-≡ (ren-inst ρ P ze) (⊨-ren r Dz))
    (⊨-≡ (ren-motSuc ρ P) (⊨-ren (Ren-lift r _ _) Ds))
⊨⁰-ren {ρ = ρ} r (t-mEmp {e = e} {P = P} De W) rewrite ren-inst ρ P e =
  t-mEmp (⊨-ren r De) (wf-ren (Ren-lift r _ _) W)
⊨⁰-ren {ρ = ρ} r (t-mUnit {e = e} {P = P} De W Du) rewrite ren-inst ρ P e =
  t-mUnit (⊨-ren r De) (wf-ren (Ren-lift r _ _) W)
    (⊨-≡ (ren-inst ρ P one) (⊨-ren r Du))
⊨⁰-ren {ρ = ρ} r (t-dty {d = d} lk) rewrite dtyType-ren ρ (DataDecl.pqtys d) (DataDecl.idxs d) =
  t-dty lk
⊨⁰-ren {ρ = ρ} r (t-ctor sp c) = t-ctor (Spine-ren ρ sp) (ca-ren r c)
-- Mot⊨ reduces once the index list is a constructor. Match the
-- declaration so the motive is a subterm, and transport the result
-- type without a rewrite.
⊨⁰-ren {σ = σ} {ρ = ρ} {Δ = Δ} {m = m} r
    (t-mData {e = e} {di} {ps} {is} {d = mkData _ _ [] _} {P = P} {ars = ars} {bs = bs}
       De lk ars≡ lps lis M Bs) =
  subst (λ Ty → σ , Δ ⊨⁰[ m ] ren ρ (mData e P ars bs) ∶ Ty)
        (sym (ren-motApp ρ P is e))
        (t-mData (⊨-≡ (trans (ren-appsFrom ρ (dty di) (ps ++ is))
                             (cong (appsFrom (dty di)) (renList-++ ρ ps is)))
                      (⊨-ren r De))
           lk ars≡ (trans (renList-length ρ ps) lps) (trans (renList-length ρ is) lis)
           (subst (λ A → _ , ext _ affine A ⊨ _ wf) (ren-appsFrom ρ (dty di) ps)
              (wf-ren (Ren-lift r _ _) M))
           (brs-ren r Bs))
⊨⁰-ren {σ = σ} {ρ = ρ} {Δ = Δ} {m = m} r
    (t-mData {e = e} {di} {ps} {is} {d = mkData _ _ ((q , T) ∷ ix) _} {P = P} {ars = ars} {bs = bs}
       De lk ars≡ lps lis M Bs) =
  subst (λ Ty → σ , Δ ⊨⁰[ m ] ren ρ (mData e P ars bs) ∶ Ty)
        (sym (ren-motApp ρ P is e))
        (t-mData (⊨-≡ (trans (ren-appsFrom ρ (dty di) (ps ++ is))
                             (cong (appsFrom (dty di)) (renList-++ ρ ps is)))
                      (⊨-ren r De))
           lk ars≡ (trans (renList-length ρ ps) lps) (trans (renList-length ρ is) lis)
           (⊨-≡ (trans (ren-motiveTail (lift ρ) di _ ix)
                       (cong (λ xs → motiveTail di xs ix) (renList-acc ρ ps)))
              (⊨-ctx (cong (ext _ q) (closed-ren ρ T))
                 (⊨-ren (Ren-lift r q (closed T)) M)))
           (brs-ren r Bs))
⊨⁰-ren {ρ = ρ} r (t-def {d = d} lk al) rewrite closed-ren ρ (Def.dtype d) = t-def lk al
⊨⁰-ren r (t-ann W D) = t-ann (wf-ren r W) (⊨-ren r D)
⊨⁰-ren r (t-prod DA DB) = t-prod (⊨-ren r DA) (⊨-ren r DB)
⊨⁰-ren {ρ = ρ} r (t-pair niA niB Da Db) =
  t-pair (ren-notIvl ρ niA) (ren-notIvl ρ niB) (⊨-ren r Da) (⊨-ren r Db)
⊨⁰-ren {ρ = ρ} r (t-letp {A = A} {B} {C} De Dt) =
  t-letp (⊨-ren r De)
    (⊨-≡ (trans (ren-wk (lift ρ) (wk C)) (cong wk (ren-wk ρ C)))
      (⊨-ctx (cong (ext _ affine) (ren-wk ρ B))
        (⊨-ren (Ren-lift (Ren-lift r affine A) affine (wk B)) Dt)))
⊨⁰-ren {ρ = ρ} r (t-nu {K = K} D) =
  t-nu (⊨-≡ (ren-wk ρ K) (⊨-ren (Ren-lift r affine K) D))
⊨⁰-ren {ρ = ρ} r (t-unf {S = S} {A = A} Ds Df) =
  unf-ren⁰ S A (⊨-ren r Ds) (⊨-ren r Df)
⊨⁰-ren {ρ = ρ} {A = A} r (t-unfG {q = q} {S = S} {Eh = Eh} {G = G} Ds c st sh Dp) =
  t-unfG (⊨-ren r Ds) (≈-ren ρ c) (unfStepOf-ren ρ S A st)
    (trans (cong (ren ρ) sh) (cong (λ E → nu (prod E (var zero))) (ren-wk ρ Eh)))
    (⊨-≡ (ren-wk ρ G) (⊨-ren (Ren-lift r q S) Dp))
⊨⁰-ren {σ = σ} {ρ = ρ} {Δ = Δ} {m = m} r (t-unfR {q = q} {seed = seed} {S = S} {A = A} {h = h} {t = t} {T = T} {G = G} Ds c st nf Dp) =
  subst (λ e → σ , Δ ⊨⁰[ m ] e ∶ ren ρ T)
    (sym (cong₂ (λ x y → unf (ren ρ seed) (pair x y)) (ren-inst ρ h seed) (ren-inst ρ t seed)))
    (t-unfR (⊨-ren r Ds) (≈-ren ρ c) (unfStepOf-ren ρ S T st) nf
      (⊨-≡ (ren-wk ρ G) (⊨-ren (Ren-lift r q S) Dp)))
⊨⁰-ren {ρ = ρ} r (t-ucons {T = T} {T′ = T′} Ds c st) =
  t-ucons (⊨-ren r Ds) (≈-ren ρ c) (unfStepOf-ren ρ T T′ st)
⊨⁰-ren r t-f32ty = t-f32ty
⊨⁰-ren r t-wbool = t-wbool
⊨⁰-ren r (t-f32 sh) = t-f32 (f32⊨-ren r sh)
⊨⁰-ren r t-i0 = t-i0
⊨⁰-ren r t-i1 = t-i1
⊨⁰-ren {ρ = ρ} r (t-pathP {A = A} DA Da0 Da1) =
  t-pathP (⊨-ren (Ren-lift r reuse ivl) DA)
    (⊨-≡ (ren-inst ρ A i0) (⊨-ren r Da0))
    (⊨-≡ (ren-inst ρ A i1) (⊨-ren r Da1))
⊨⁰-ren {σ = σ} {ρ = ρ} {Δ = Δ} r (t-plam {a0 = a0} {a1 = a1} {t = t} Dt b0 b1) =
  t-plam (⊨-ren (Ren-lift r reuse ivl) Dt)
    (subst (λ lhs → σ , Δ ⊢ lhs ≈ᵇ⊨ ren ρ a0) (ren-inst ρ t i0) (≈ᵇ⊨-ren r b0))
    (subst (λ lhs → σ , Δ ⊢ lhs ≈ᵇ⊨ ren ρ a1) (ren-inst ρ t i1) (≈ᵇ⊨-ren r b1))
⊨⁰-ren {ρ = ρ} r (t-papp {A = A} {r = r′} Dp Dr) rewrite ren-inst ρ A r′ =
  t-papp (⊨-ren r Dp) (⊨-ren r Dr)
⊨⁰-ren {ρ = ρ} r (t-coe {r = r₀} {s = s₀} {A = A} kanA Dr Ds DA De)
  rewrite ren-inst ρ A s₀ =
  t-coe (kan⊨-ren (Ren-lift r reuse ivl) kanA) (⊨-ren r Dr) (⊨-ren r Ds)
    (⊨-ren (Ren-lift r reuse ivl) DA)
    (⊨-≡ (ren-inst ρ A r₀) (⊨-ren r De))
⊨⁰-ren {σ = σ} {ρ = ρ} {Δ = Δ} r
    (t-hcom {r = r₀} {s = s₀} {A = A} {x = x₀} {u0 = u0} {u1 = u1} {c = c}
       Dr Ds DA Dx Du0 Du1 Dc b0 b1)
  rewrite ren-inst ρ A x₀ =
  t-hcom (⊨-ren r Dr) (⊨-ren r Ds)
    (⊨-ren (Ren-lift r reuse ivl) DA)
    (⊨-ren r Dx)
    (⊨-≡ (trans (ren-wk ρ (inst A i0)) (cong wk (ren-inst ρ A i0)))
         (⊨-ren (Ren-lift r reuse ivl) Du0))
    (⊨-≡ (trans (ren-wk ρ (inst A i1)) (cong wk (ren-inst ρ A i1)))
         (⊨-ren (Ren-lift r reuse ivl) Du1))
    (⊨-ren (Ren-lift r reuse ivl) Dc)
    (subst (λ lhs → σ , Δ ⊢ lhs ≈ᵇ⊨ inst (ren (lift ρ) c) i0)
      (ren-inst ρ u0 r₀)
      (subst (λ rhs → σ , Δ ⊢ ren ρ (inst u0 r₀) ≈ᵇ⊨ rhs)
        (ren-inst ρ c i0) (≈ᵇ⊨-ren r b0)))
    (subst (λ lhs → σ , Δ ⊢ lhs ≈ᵇ⊨ inst (ren (lift ρ) c) i1)
      (ren-inst ρ u1 r₀)
      (subst (λ rhs → σ , Δ ⊢ ren ρ (inst u1 r₀) ≈ᵇ⊨ rhs)
        (ren-inst ρ c i1) (≈ᵇ⊨-ren r b1)))
⊨⁰-ren r (t-trunc DA) = t-trunc (⊨-ren r DA)
⊨⁰-ren r (t-tinc Da) = t-tinc (⊨-ren r Da)
⊨⁰-ren r (t-tsquash Dx Dy Dr) = t-tsquash (⊨-ren r Dx) (⊨-ren r Dy) (⊨-ren r Dr)
⊨⁰-ren {ρ = ρ} r (t-trec {B = B} DA DB Dh Df De) =
  t-trec (⊨-ren r DA) (⊨-ren r DB)
    (⊨-≡ (ren-isPropTy ρ B) (⊨-ren r Dh))
    (⊨-≡ (cong (pi affine _) (ren-wk ρ B)) (⊨-ren r Df))
    (⊨-ren r De)
⊨⁰-ren {ρ = ρ} r (t-quot {A = A} DA DR) =
  t-quot (⊨-ren r DA) (⊨-≡ (ren-quotRelKind ρ A) (⊨-ren r DR))
⊨⁰-ren r (t-qcls Da) = t-qcls (⊨-ren r Da)
⊨⁰-ren r (t-qeq Da Db Drel Dr) =
  t-qeq (⊨-ren r Da) (⊨-ren r Db) (⊨-ren r Drel) (⊨-ren r Dr)
⊨⁰-ren {ρ = ρ} r (t-qsquash {A = A} {R = R} Dp Dq Dr)
  with ⊨-ren r Dp | ⊨-ren r Dq
... | Dp′ | Dq′ rewrite ren-wk ρ (quot A R) = t-qsquash Dp′ Dq′ (⊨-ren r Dr)
⊨⁰-ren {ρ = ρ} r (t-qind {A = A} {R = R} {B = B} {f = f} DA DR DB Dh Df Dresp De) =
  t-qind (⊨-ren r DA)
    (⊨-≡ (ren-quotRelKind ρ A) (⊨-ren r DR))
    (⊨-≡ (ren-qindMotKind ρ A R) (⊨-ren r DB))
    (⊨-≡ (ren-qindSetTy ρ A R B) (⊨-ren r Dh))
    (⊨-≡ (ren-qindClsTy ρ A B) (⊨-ren r Df))
    (⊨-≡ (ren-qindRespTy ρ A R B f) (⊨-ren r Dresp))
    (⊨-ren r De)
⊨⁰-ren r (t-pdiscr Db Dp) = t-pdiscr (⊨-ren r Db) (⊨-ren r Dp)

≈ᵇ⊨-ren {ρ = ρ} r (≈ᵇ⊨-conv c) = ≈ᵇ⊨-conv (≈-ren ρ c)
≈ᵇ⊨-ren r (≈ᵇ⊨-sym b) = ≈ᵇ⊨-sym (≈ᵇ⊨-ren r b)
≈ᵇ⊨-ren r (≈ᵇ⊨-trans b1 b2) = ≈ᵇ⊨-trans (≈ᵇ⊨-ren r b1) (≈ᵇ⊨-ren r b2)
≈ᵇ⊨-ren r (≈ᵇ⊨-p0 Dp) = ≈ᵇ⊨-p0 (⊨-ren r Dp)
≈ᵇ⊨-ren r (≈ᵇ⊨-p1 Dp) = ≈ᵇ⊨-p1 (⊨-ren r Dp)
≈ᵇ⊨-ren r (≈ᵇ⊨-pi {q = q} {A = A} bA bB) = ≈ᵇ⊨-pi (≈ᵇ⊨-ren r bA) (≈ᵇ⊨-ren (Ren-lift r q A) bB)
≈ᵇ⊨-ren r (≈ᵇ⊨-lam {q = q} {A = A} bA bu) = ≈ᵇ⊨-lam (≈ᵇ⊨-ren r bA) (≈ᵇ⊨-ren (Ren-lift r q A) bu)
≈ᵇ⊨-ren r (≈ᵇ⊨-app bf ba) = ≈ᵇ⊨-app (≈ᵇ⊨-ren r bf) (≈ᵇ⊨-ren r ba)
≈ᵇ⊨-ren r (≈ᵇ⊨-su bu) = ≈ᵇ⊨-su (≈ᵇ⊨-ren r bu)
≈ᵇ⊨-ren r (≈ᵇ⊨-mData be bbs) = ≈ᵇ⊨-mData (≈ᵇ⊨-ren r be) (≈ᵇ⊨L-ren r bbs)
≈ᵇ⊨-ren r (≈ᵇ⊨-mNat be bP bz bs) =
  ≈ᵇ⊨-mNat (≈ᵇ⊨-ren r be) (≈ᵇ⊨-ren (Ren-lift r affine nat) bP)
    (≈ᵇ⊨-ren r bz) (≈ᵇ⊨-ren (Ren-lift r affine nat) bs)
≈ᵇ⊨-ren r (≈ᵇ⊨-mEmp be bP) = ≈ᵇ⊨-mEmp (≈ᵇ⊨-ren r be) (≈ᵇ⊨-ren (Ren-lift r affine empty) bP)
≈ᵇ⊨-ren r (≈ᵇ⊨-mUnit be bP bu) =
  ≈ᵇ⊨-mUnit (≈ᵇ⊨-ren r be) (≈ᵇ⊨-ren (Ren-lift r affine unit) bP) (≈ᵇ⊨-ren r bu)
≈ᵇ⊨-ren r (≈ᵇ⊨-idt bA ba bb) = ≈ᵇ⊨-idt (≈ᵇ⊨-ren r bA) (≈ᵇ⊨-ren r ba) (≈ᵇ⊨-ren r bb)
≈ᵇ⊨-ren r (≈ᵇ⊨-rwt be bu) = ≈ᵇ⊨-rwt (≈ᵇ⊨-ren r be) (≈ᵇ⊨-ren r bu)
≈ᵇ⊨-ren r (≈ᵇ⊨-ann be bA) = ≈ᵇ⊨-ann (≈ᵇ⊨-ren r be) (≈ᵇ⊨-ren r bA)
≈ᵇ⊨-ren r (≈ᵇ⊨-prod bA bB) = ≈ᵇ⊨-prod (≈ᵇ⊨-ren r bA) (≈ᵇ⊨-ren r bB)
≈ᵇ⊨-ren r (≈ᵇ⊨-pair ba bb) = ≈ᵇ⊨-pair (≈ᵇ⊨-ren r ba) (≈ᵇ⊨-ren r bb)
≈ᵇ⊨-ren r (≈ᵇ⊨-ucons bs) = ≈ᵇ⊨-ucons (≈ᵇ⊨-ren r bs)
≈ᵇ⊨-ren r (≈ᵇ⊨-pathP bA ba0 ba1) =
  ≈ᵇ⊨-pathP (≈ᵇ⊨-ren (Ren-lift r reuse ivl) bA) (≈ᵇ⊨-ren r ba0) (≈ᵇ⊨-ren r ba1)
≈ᵇ⊨-ren r (≈ᵇ⊨-plam bu) = ≈ᵇ⊨-plam (≈ᵇ⊨-ren (Ren-lift r reuse ivl) bu)
≈ᵇ⊨-ren r (≈ᵇ⊨-papp bp br) = ≈ᵇ⊨-papp (≈ᵇ⊨-ren r bp) (≈ᵇ⊨-ren r br)
≈ᵇ⊨-ren r ≈ᵇ⊨-coe-refl = ≈ᵇ⊨-coe-refl
≈ᵇ⊨-ren r (≈ᵇ⊨-coe br bs bA be) =
  ≈ᵇ⊨-coe (≈ᵇ⊨-ren r br) (≈ᵇ⊨-ren r bs) (≈ᵇ⊨-ren (Ren-lift r reuse ivl) bA) (≈ᵇ⊨-ren r be)
≈ᵇ⊨-ren {σ = σ} {ρ = ρ} {Δ = Δ} r (≈ᵇ⊨-hcom-refl {r = r₀} {A = A} {x = x} {u0 = u0} {u1 = u1} {c = c}) =
  subst (λ rhs → σ , Δ ⊢ hcom (ren ρ r₀) (ren ρ r₀) (ren (lift ρ) A) (ren ρ x) (ren (lift ρ) u0) (ren (lift ρ) u1) (ren (lift ρ) c) ≈ᵇ⊨ rhs)
    (sym (ren-inst ρ c x)) ≈ᵇ⊨-hcom-refl
≈ᵇ⊨-ren {σ = σ} {ρ = ρ} {Δ = Δ} r (≈ᵇ⊨-hcom0 {r = r₀} {s = s₀} {A = A} {u0 = u0} {u1 = u1} {c = c}) =
  subst (λ rhs → σ , Δ ⊢ hcom (ren ρ r₀) (ren ρ s₀) (ren (lift ρ) A) i0 (ren (lift ρ) u0) (ren (lift ρ) u1) (ren (lift ρ) c) ≈ᵇ⊨ rhs)
    (sym (ren-inst ρ u0 s₀)) ≈ᵇ⊨-hcom0
≈ᵇ⊨-ren {σ = σ} {ρ = ρ} {Δ = Δ} r (≈ᵇ⊨-hcom1 {r = r₀} {s = s₀} {A = A} {u0 = u0} {u1 = u1} {c = c}) =
  subst (λ rhs → σ , Δ ⊢ hcom (ren ρ r₀) (ren ρ s₀) (ren (lift ρ) A) i1 (ren (lift ρ) u0) (ren (lift ρ) u1) (ren (lift ρ) c) ≈ᵇ⊨ rhs)
    (sym (ren-inst ρ u1 s₀)) ≈ᵇ⊨-hcom1
≈ᵇ⊨-ren r (≈ᵇ⊨-hcom br bs bA bx bu0 bu1 bc) =
  ≈ᵇ⊨-hcom (≈ᵇ⊨-ren r br) (≈ᵇ⊨-ren r bs) (≈ᵇ⊨-ren (Ren-lift r reuse ivl) bA)
           (≈ᵇ⊨-ren r bx) (≈ᵇ⊨-ren (Ren-lift r reuse ivl) bu0)
           (≈ᵇ⊨-ren (Ren-lift r reuse ivl) bu1) (≈ᵇ⊨-ren (Ren-lift r reuse ivl) bc)
≈ᵇ⊨-ren r (≈ᵇ⊨-trunc bA) = ≈ᵇ⊨-trunc (≈ᵇ⊨-ren r bA)
≈ᵇ⊨-ren r (≈ᵇ⊨-tinc ba) = ≈ᵇ⊨-tinc (≈ᵇ⊨-ren r ba)
≈ᵇ⊨-ren r (≈ᵇ⊨-tsquash bx by br) =
  ≈ᵇ⊨-tsquash (≈ᵇ⊨-ren r bx) (≈ᵇ⊨-ren r by) (≈ᵇ⊨-ren r br)
≈ᵇ⊨-ren r (≈ᵇ⊨-trec bA bB bh bf be) =
  ≈ᵇ⊨-trec (≈ᵇ⊨-ren r bA) (≈ᵇ⊨-ren r bB) (≈ᵇ⊨-ren r bh) (≈ᵇ⊨-ren r bf) (≈ᵇ⊨-ren r be)
≈ᵇ⊨-ren r (≈ᵇ⊨-quot bA bR) = ≈ᵇ⊨-quot (≈ᵇ⊨-ren r bA) (≈ᵇ⊨-ren r bR)
≈ᵇ⊨-ren r (≈ᵇ⊨-qcls ba) = ≈ᵇ⊨-qcls (≈ᵇ⊨-ren r ba)
≈ᵇ⊨-ren r (≈ᵇ⊨-qeq ba bb brel br) =
  ≈ᵇ⊨-qeq (≈ᵇ⊨-ren r ba) (≈ᵇ⊨-ren r bb) (≈ᵇ⊨-ren r brel) (≈ᵇ⊨-ren r br)
≈ᵇ⊨-ren r (≈ᵇ⊨-qsquash bp bq br) =
  ≈ᵇ⊨-qsquash (≈ᵇ⊨-ren r bp) (≈ᵇ⊨-ren r bq) (≈ᵇ⊨-ren r br)
≈ᵇ⊨-ren r (≈ᵇ⊨-qind bA bR bB bh bf bresp be) =
  ≈ᵇ⊨-qind (≈ᵇ⊨-ren r bA) (≈ᵇ⊨-ren r bR) (≈ᵇ⊨-ren r bB)
           (≈ᵇ⊨-ren r bh) (≈ᵇ⊨-ren r bf) (≈ᵇ⊨-ren r bresp) (≈ᵇ⊨-ren r be)
≈ᵇ⊨-ren r (≈ᵇ⊨-pdiscr bb bp) = ≈ᵇ⊨-pdiscr (≈ᵇ⊨-ren r bb) (≈ᵇ⊨-ren r bp)

≈ᵇ⊨L-ren r ≈ᵇ⊨L-[] = ≈ᵇ⊨L-[]
≈ᵇ⊨L-ren r (≈ᵇ⊨L-∷ bu bus) = ≈ᵇ⊨L-∷ (≈ᵇ⊨-ren r bu) (≈ᵇ⊨L-ren r bus)

f32⊨-ren r (fs-lit p) = fs-lit p
f32⊨-ren r (fs-un k D) = fs-un k (⊨-ren r D)
f32⊨-ren r (fs-bin k Dx Dy) = fs-bin k (⊨-ren r Dx) (⊨-ren r Dy)
f32⊨-ren r (fs-cmp k Dx Dy) = fs-cmp k (⊨-ren r Dx) (⊨-ren r Dy)

▹-ren {ρ = ρ} r (a-[] c) = a-[] (≈-ren ρ c)
▹-ren {ρ = ρ} r (a-∷ {B = B} {a = a} c Da ar) =
  a-∷ (≈-ren ρ c) (⊨-ren r Da)
    (subst (λ T → _ , _ ⊨[ _ ] T ▹ _ ⇝ _) (ren-inst ρ B a) (▹-ren r ar))

ca-ren {ρ = ρ} r (ca {i = i} {ps = ps} {idxs} {c = c} lk lkc lps lidx ip ar)
  rewrite ren-appsFrom ρ (dty i) (ps ++ idxs) | renList-++ ρ ps idxs =
  ca lk lkc (trans (renList-length ρ ps) lps) (trans (renList-length ρ idxs) lidx)
    (subst (λ T → InstParams _ T _ _) (closed-ren ρ (Ctor.ctype c)) (InstParams-ren ρ ip))
    (subst (λ R → _ , _ ⊨[ _ ] _ ▹ _ ⇝ R)
      (trans (ren-appsFrom ρ (dty i) (ps ++ idxs))
        (cong (appsFrom (dty i)) (renList-++ ρ ps idxs)))
      (▹-ren r ar))

brs-ren r b-[] = b-[]
brs-ren {ρ = ρ} r (b-∷ {ps = ps} {c = c} ip bt Db Bs) =
  b-∷ (subst (λ T → InstParams _ T _ _) (closed-ren ρ (Ctor.ctype c)) (InstParams-ren ρ ip))
    (subst (λ k → BrTy _ _ _ k _ _ _ _) (sym (renList-length ρ ps)) (BrTy-ren ρ bt))
    (⊨-ren r Db) (brs-ren r Bs)
brs-ren {ρ = ρ} r (b-skip {ps = ps} {c = c} ip cl Bs) =
  b-skip (subst (λ T → InstParams _ T _ _) (closed-ren ρ (Ctor.ctype c)) (InstParams-ren ρ ip))
    (subst (λ k → Clash _ k _ _) (sym (renList-length ρ ps)) (Clash-ren ρ cl))
    (brs-ren r Bs)

mot-ren {ρ = ρ} {di = di} {ps = ps} {ixs = []} r W =
  subst (λ A → _ , ext _ affine A ⊨ _ wf) (ren-appsFrom ρ (dty di) ps)
    (wf-ren (Ren-lift r _ _) W)
mot-ren {ρ = ρ} {di = di} {ps = ps} {ixs = (q , T) ∷ ixs} r D =
  ⊨-≡ (trans (ren-motiveTail (lift ρ) di _ ixs) (cong (λ xs → motiveTail di xs ixs) (renList-acc ρ ps)))
    (⊨-ctx (cong (ext _ q) (closed-ren ρ T)) (⊨-ren (Ren-lift r q (closed T)) D))

wf-ren r wf-typ = wf-typ
wf-ren r (wf-pi WA WB) = wf-pi (wf-ren r WA) (wf-ren (Ren-lift r _ _) WB)
wf-ren r (wf-el D) = wf-el (⊨-ren r D)

kan⊨-ren {ρ = ρ} _ (kan⊨-base cb) = kan⊨-base (CoeBase-ren ρ cb)
kan⊨-ren r (kan⊨-prod kB kC) = kan⊨-prod (kan⊨-ren r kB) (kan⊨-ren r kC)
kan⊨-ren {ρ = ρ} r (kan⊨-pi {q = q} {B = B} ne rok kB kC) =
  kan⊨-pi ne (CopyOk-ren ρ q rok) (kan⊨-ren r kB) (kan⊨-ren (Ren-lift r q B) kC)
kan⊨-ren {ρ = ρ} r (kan⊨-pathP {B = B} kB Da0 Da1) =
  kan⊨-pathP (kan⊨-ren (Ren-lift r reuse ivl) kB)
    (⊨-≡ (ren-inst ρ B i0) (⊨-ren r Da0))
    (⊨-≡ (ren-inst ρ B i1) (⊨-ren r Da1))
kan⊨-ren r (kan⊨-trunc kB) = kan⊨-trunc (kan⊨-ren r kB)

-- A closed derivation holds in any context.
closed-⊨ : ∀ {σ n} {Γ : Ctx n} {m e A}
  → σ , ε ⊨[ m ] e ∶ A → σ , Γ ⊨[ m ] closed e ∶ closed A
closed-⊨ {Γ = Γ} D = ⊨-ren (Ren-closed Γ) D

------------------------------------------------------------------------
-- applyFam instantiates a λ head. Substitution can turn a neutral index
-- into a λ, so the instantiated goal is the β-reduct of the substituted
-- spine, not the substituted goal. appsFrom never instantiates, and it
-- commutes with substitution on the nose; the two goals are convertible.
applyFam-apps : ∀ {σ n} (t : Tm n) (is : List (Tm n))
  → σ ⊢[ spec ] applyFam t is ≈ appsFrom t is
applyFam-apps t [] = ≈-refl
applyFam-apps (lam q A b) (i ∷ is) =
  ≈-trans (applyFam-apps (inst b i) is)
    (≈-appsFrom (≈-sym (⟶→≈ β)) (≈L-refl is))
applyFam-apps (var x) (i ∷ is) = applyFam-apps (app (var x) i) is
applyFam-apps typ (i ∷ is) = applyFam-apps (app typ i) is
applyFam-apps (pi q A B) (i ∷ is) = applyFam-apps (app (pi q A B) i) is
applyFam-apps (app f a) (i ∷ is) = applyFam-apps (app (app f a) i) is
applyFam-apps nat (i ∷ is) = applyFam-apps (app nat i) is
applyFam-apps ze (i ∷ is) = applyFam-apps (app ze i) is
applyFam-apps (su u) (i ∷ is) = applyFam-apps (app (su u) i) is
applyFam-apps unit (i ∷ is) = applyFam-apps (app unit i) is
applyFam-apps one (i ∷ is) = applyFam-apps (app one i) is
applyFam-apps empty (i ∷ is) = applyFam-apps (app empty i) is
applyFam-apps (dty x) (i ∷ is) = applyFam-apps (app (dty x) i) is
applyFam-apps (ctor x y) (i ∷ is) = applyFam-apps (app (ctor x y) i) is
applyFam-apps (mData e P ars bs) (i ∷ is) = applyFam-apps (app (mData e P ars bs) i) is
applyFam-apps (mNat e P z s) (i ∷ is) = applyFam-apps (app (mNat e P z s) i) is
applyFam-apps (mEmp e P) (i ∷ is) = applyFam-apps (app (mEmp e P) i) is
applyFam-apps (mUnit e P u) (i ∷ is) = applyFam-apps (app (mUnit e P u) i) is
applyFam-apps (idt A a b) (i ∷ is) = applyFam-apps (app (idt A a b) i) is
applyFam-apps rfl (i ∷ is) = applyFam-apps (app rfl i) is
applyFam-apps (rwt e P t) (i ∷ is) = applyFam-apps (app (rwt e P t) i) is
applyFam-apps (def x) (i ∷ is) = applyFam-apps (app (def x) i) is
applyFam-apps (ann e A) (i ∷ is) = applyFam-apps (app (ann e A) i) is
applyFam-apps (prod A B) (i ∷ is) = applyFam-apps (app (prod A B) i) is
applyFam-apps (pair a b) (i ∷ is) = applyFam-apps (app (pair a b) i) is
applyFam-apps (letp e t) (i ∷ is) = applyFam-apps (app (letp e t) i) is
applyFam-apps (nu F) (i ∷ is) = applyFam-apps (app (nu F) i) is
applyFam-apps (unf s f) (i ∷ is) = applyFam-apps (app (unf s f) i) is
applyFam-apps (ucons s) (i ∷ is) = applyFam-apps (app (ucons s) i) is
applyFam-apps i64 (i ∷ is) = applyFam-apps (app i64 i) is
applyFam-apps f32ty (i ∷ is) = applyFam-apps (app f32ty i) is
applyFam-apps (tensor d s) (i ∷ is) = applyFam-apps (app (tensor d s) i) is
applyFam-apps (addi x y) (i ∷ is) = applyFam-apps (app (addi x y) i) is
applyFam-apps (muli x y) (i ∷ is) = applyFam-apps (app (muli x y) i) is
applyFam-apps (addt t u) (i ∷ is) = applyFam-apps (app (addt t u) i) is
applyFam-apps (toi64 t) (i ∷ is) = applyFam-apps (app (toi64 t) i) is
applyFam-apps (packi x y) (i ∷ is) = applyFam-apps (app (packi x y) i) is
applyFam-apps (word op ts) (i ∷ is) = applyFam-apps (app (word op ts) i) is
applyFam-apps (f32 op ts) (i ∷ is) = applyFam-apps (app (f32 op ts) i) is
applyFam-apps ivl (i ∷ is) = applyFam-apps (app ivl i) is
applyFam-apps i0 (i ∷ is) = applyFam-apps (app i0 i) is
applyFam-apps i1 (i ∷ is) = applyFam-apps (app i1 i) is
applyFam-apps (pathP A a b) (i ∷ is) = applyFam-apps (app (pathP A a b) i) is
applyFam-apps (plam t) (i ∷ is) = applyFam-apps (app (plam t) i) is
applyFam-apps (papp p r) (i ∷ is) = applyFam-apps (app (papp p r) i) is
applyFam-apps (coe r s A e) (i ∷ is) = applyFam-apps (app (coe r s A e) i) is
applyFam-apps (hcom r s A x u0 u1 c) (i ∷ is) = applyFam-apps (app (hcom r s A x u0 u1 c) i) is
applyFam-apps (trunc A) (i ∷ is) = applyFam-apps (app (trunc A) i) is
applyFam-apps (tinc a) (i ∷ is) = applyFam-apps (app (tinc a) i) is
applyFam-apps (tsquash x y r) (i ∷ is) = applyFam-apps (app (tsquash x y r) i) is
applyFam-apps (trec A B h f e) (i ∷ is) = applyFam-apps (app (trec A B h f e) i) is
applyFam-apps (quot A R) (i ∷ is) = applyFam-apps (app (quot A R) i) is
applyFam-apps (qcls a) (i ∷ is) = applyFam-apps (app (qcls a) i) is
applyFam-apps (qeq a b rel r) (i ∷ is) = applyFam-apps (app (qeq a b rel r) i) is
applyFam-apps (qsquash p q r) (i ∷ is) = applyFam-apps (app (qsquash p q r) i) is
applyFam-apps (qind A R B h f resp e) (i ∷ is) =
  applyFam-apps (app (qind A R B h f resp e) i) is
applyFam-apps (pdiscr b p) (i ∷ is) =
  applyFam-apps (app (pdiscr b p) i) is

applyFam-sub≈ : ∀ {σ n k} (τ : Fin n → Tm k) (t : Tm n) (is : List (Tm n))
  → σ ⊢[ spec ] sub τ (applyFam t is) ≈ applyFam (sub τ t) (subList τ is)
applyFam-sub≈ τ t is =
  ≈-trans (≈-sub τ (applyFam-apps t is))
    (≈-trans (≈-≡ (sub-appsFrom τ t is))
      (≈-sym (applyFam-apps (sub τ t) (subList τ is))))

unfFam-sub : ∀ {σ n k} (τ : Fin n → Tm k) S F is {G fam}
  → unfFam S F is ≡ ok (G , fam)
  → ∃ λ G′ → unfFam (sub τ S) (sub (lifts τ) F) (subList τ is) ≡ ok (G′ , fam)
           × (σ ⊢[ spec ] sub τ G ≈ G′)
unfFam-sub τ S F [] refl =
  inst (sub (lifts τ) F) (sub τ S) , refl , ≈-≡ (sub-inst τ F S)
unfFam-sub {σ = σ} τ S (lam q A b) idxs@(i ∷ _) refl =
  G′ , refl , ≈-trans (applyFam-sub≈ {σ = σ} τ head idxs) (≈-≡ (cong (λ h → applyFam h (subList τ idxs)) head≡))
  where
  F = lam q A b
  head = inst F (nu F)
  head≡ : sub τ head ≡ inst (sub (lifts τ) F) (nu (sub (lifts τ) F))
  head≡ = sub-inst τ F (nu F)
  G′ = applyFam (inst (sub (lifts τ) F) (nu (sub (lifts τ) F))) (subList τ idxs)
unfFam-sub τ S (var _) (_ ∷ _) ()
unfFam-sub τ S typ (_ ∷ _) ()
unfFam-sub τ S (pi _ _ _) (_ ∷ _) ()
unfFam-sub τ S (app _ _) (_ ∷ _) ()
unfFam-sub τ S nat (_ ∷ _) ()
unfFam-sub τ S ze (_ ∷ _) ()
unfFam-sub τ S (su _) (_ ∷ _) ()
unfFam-sub τ S unit (_ ∷ _) ()
unfFam-sub τ S one (_ ∷ _) ()
unfFam-sub τ S empty (_ ∷ _) ()
unfFam-sub τ S (dty _) (_ ∷ _) ()
unfFam-sub τ S (ctor _ _) (_ ∷ _) ()
unfFam-sub τ S (mData _ _ ars _) (_ ∷ _) ()
unfFam-sub τ S (mNat _ _ _ _) (_ ∷ _) ()
unfFam-sub τ S (mEmp _ _) (_ ∷ _) ()
unfFam-sub τ S (mUnit _ _ _) (_ ∷ _) ()
unfFam-sub τ S (idt _ _ _) (_ ∷ _) ()
unfFam-sub τ S rfl (_ ∷ _) ()
unfFam-sub τ S (rwt _ _ _) (_ ∷ _) ()
unfFam-sub τ S (def _) (_ ∷ _) ()
unfFam-sub τ S (ann _ _) (_ ∷ _) ()
unfFam-sub τ S (prod _ _) (_ ∷ _) ()
unfFam-sub τ S (pair _ _) (_ ∷ _) ()
unfFam-sub τ S (letp _ _) (_ ∷ _) ()
unfFam-sub τ S (nu _) (_ ∷ _) ()
unfFam-sub τ S (unf _ _) (_ ∷ _) ()
unfFam-sub τ S (ucons _) (_ ∷ _) ()
unfFam-sub τ S i64 (_ ∷ _) ()
unfFam-sub τ S f32ty (_ ∷ _) ()
unfFam-sub τ S (tensor _ _) (_ ∷ _) ()
unfFam-sub τ S (addi _ _) (_ ∷ _) ()
unfFam-sub τ S (muli _ _) (_ ∷ _) ()
unfFam-sub τ S (addt _ _) (_ ∷ _) ()
unfFam-sub τ S (toi64 _) (_ ∷ _) ()
unfFam-sub τ S (packi _ _) (_ ∷ _) ()
unfFam-sub τ S (word _ _) (_ ∷ _) ()
unfFam-sub τ S (f32 _ _) (_ ∷ _) ()
unfFam-sub τ S ivl (_ ∷ _) ()
unfFam-sub τ S i0 (_ ∷ _) ()
unfFam-sub τ S i1 (_ ∷ _) ()
unfFam-sub τ S (pathP _ _ _) (_ ∷ _) ()
unfFam-sub τ S (plam _) (_ ∷ _) ()
unfFam-sub τ S (papp _ _) (_ ∷ _) ()
unfFam-sub τ S (coe _ _ _ _) (_ ∷ _) ()
unfFam-sub τ S (hcom _ _ _ _ _ _ _) (_ ∷ _) ()
unfFam-sub τ S (trunc _) (_ ∷ _) ()
unfFam-sub τ S (tinc _) (_ ∷ _) ()
unfFam-sub τ S (tsquash _ _ _) (_ ∷ _) ()
unfFam-sub τ S (trec _ _ _ _ _) (_ ∷ _) ()
unfFam-sub τ S (quot _ _) (_ ∷ _) ()
unfFam-sub τ S (qcls _) (_ ∷ _) ()
unfFam-sub τ S (qeq _ _ _ _) (_ ∷ _) ()
unfFam-sub τ S (qsquash _ _ _) (_ ∷ _) ()
unfFam-sub τ S (qind _ _ _ _ _ _ _) (_ ∷ _) ()
unfFam-sub τ S (pdiscr _ _) (_ ∷ _) ()

unfStepOf-sub : ∀ {σ n k} (τ : Fin n → Tm k) (S T : Tm n) {G fam}
  → unfStepOf S T ≡ ok (G , fam)
  → ∃ λ G′ → unfStepOf (sub τ S) (sub τ T) ≡ ok (G′ , fam)
           × (σ ⊢[ spec ] sub τ G ≈ G′)
unfStepOf-sub τ S (nu F) refl =
  inst (sub (lifts τ) F) (sub τ S) , refl , ≈-≡ (sub-inst τ F S)
unfStepOf-sub {σ = σ} τ S (app f a) eq = go f (a ∷ []) eq
  where
  go : ∀ (h : Tm _) is {G′ fam′}
    → unfSpine S (unspine-go h is) ≡ ok (G′ , fam′)
    → ∃ λ G″ → unfSpine (sub τ S) (unspine-go (sub τ h) (subList τ is)) ≡ ok (G″ , fam′)
             × (σ ⊢[ spec ] sub τ G′ ≈ G″)
  go (app f′ a′) is eq′ = go f′ (a′ ∷ is) eq′
  go (nu F) is eq′ = unfFam-sub τ S F is eq′
  go (var _) _ ()
  go typ _ ()
  go (pi _ _ _) _ ()
  go (lam _ _ _) _ ()
  go nat _ ()
  go ze _ ()
  go (su _) _ ()
  go unit _ ()
  go one _ ()
  go empty _ ()
  go (dty _) _ ()
  go (ctor _ _) _ ()
  go (mData _ _ ars _) _ ()
  go (mNat _ _ _ _) _ ()
  go (mEmp _ _) _ ()
  go (mUnit _ _ _) _ ()
  go (idt _ _ _) _ ()
  go rfl _ ()
  go (rwt _ _ _) _ ()
  go (def _) _ ()
  go (ann _ _) _ ()
  go (prod _ _) _ ()
  go (pair _ _) _ ()
  go (letp _ _) _ ()
  go (unf _ _) _ ()
  go (ucons _) _ ()
  go i64 _ ()
  go f32ty _ ()
  go (tensor _ _) _ ()
  go (addi _ _) _ ()
  go (muli _ _) _ ()
  go (addt _ _) _ ()
  go (toi64 _) _ ()
  go (packi _ _) _ ()
  go (word _ _) _ ()
  go (f32 _ _) _ ()
  go ivl _ ()
  go i0 _ ()
  go i1 _ ()
  go (pathP _ _ _) _ ()
  go (plam _) _ ()
  go (papp _ _) _ ()
  go (coe _ _ _ _) _ ()
  go (hcom _ _ _ _ _ _ _) _ ()
  go (trunc _) _ ()
  go (tinc _) _ ()
  go (tsquash _ _ _) _ ()
  go (trec _ _ _ _ _) _ ()
  go (quot _ _) _ ()
  go (qcls _) _ ()
  go (qeq _ _ _ _) _ ()
  go (qsquash _ _ _) _ ()
  go (qind _ _ _ _ _ _ _) _ ()
  go (pdiscr _ _) _ ()
unfStepOf-sub τ S (var _) ()
unfStepOf-sub τ S typ ()
unfStepOf-sub τ S (pi _ _ _) ()
unfStepOf-sub τ S (lam _ _ _) ()
unfStepOf-sub τ S nat ()
unfStepOf-sub τ S ze ()
unfStepOf-sub τ S (su _) ()
unfStepOf-sub τ S unit ()
unfStepOf-sub τ S one ()
unfStepOf-sub τ S empty ()
unfStepOf-sub τ S (dty _) ()
unfStepOf-sub τ S (ctor _ _) ()
unfStepOf-sub τ S (mData _ _ ars _) ()
unfStepOf-sub τ S (mNat _ _ _ _) ()
unfStepOf-sub τ S (mEmp _ _) ()
unfStepOf-sub τ S (mUnit _ _ _) ()
unfStepOf-sub τ S (idt _ _ _) ()
unfStepOf-sub τ S rfl ()
unfStepOf-sub τ S (rwt _ _ _) ()
unfStepOf-sub τ S (def _) ()
unfStepOf-sub τ S (ann _ _) ()
unfStepOf-sub τ S (prod _ _) ()
unfStepOf-sub τ S (pair _ _) ()
unfStepOf-sub τ S (letp _ _) ()
unfStepOf-sub τ S (unf _ _) ()
unfStepOf-sub τ S (ucons _) ()
unfStepOf-sub τ S i64 ()
unfStepOf-sub τ S f32ty ()
unfStepOf-sub τ S (tensor _ _) ()
unfStepOf-sub τ S (addi _ _) ()
unfStepOf-sub τ S (muli _ _) ()
unfStepOf-sub τ S (addt _ _) ()
unfStepOf-sub τ S (toi64 _) ()
unfStepOf-sub τ S (packi _ _) ()
unfStepOf-sub τ S (word _ _) ()
unfStepOf-sub τ S (f32 _ _) ()
unfStepOf-sub τ S ivl ()
unfStepOf-sub τ S i0 ()
unfStepOf-sub τ S i1 ()
unfStepOf-sub τ S (pathP _ _ _) ()
unfStepOf-sub τ S (plam _) ()
unfStepOf-sub τ S (papp _ _) ()
unfStepOf-sub τ S (coe _ _ _ _) ()
unfStepOf-sub τ S (hcom _ _ _ _ _ _ _) ()
unfStepOf-sub τ S (trunc _) ()
unfStepOf-sub τ S (tinc _) ()
unfStepOf-sub τ S (tsquash _ _ _) ()
unfStepOf-sub τ S (trec _ _ _ _ _) ()
unfStepOf-sub τ S (quot _ _) ()
unfStepOf-sub τ S (qcls _) ()
unfStepOf-sub τ S (qeq _ _ _ _) ()
unfStepOf-sub τ S (qsquash _ _ _) ()
unfStepOf-sub τ S (qind _ _ _ _ _ _ _) ()
unfStepOf-sub τ S (pdiscr _ _) ()

-- Substitution. τ maps Γ into Δ when each τ x has the (substituted)
-- type of x, in mode m₀ if x is usable computationally and in spec if
-- x is erased. m₀ ≤ m: the substituted terms are in a mode below the
-- derivation's, and every premise is in a mode ≥ its conclusion's.
------------------------------------------------------------------------

modeFor : Qty → Mode → Mode
modeFor erased _ = spec
modeFor affine m = m
modeFor reuse  m = m

-- The mode of a binder's argument is at or above the derivation's.
≤ᵐ-modeFor : ∀ q m → m ≤ᵐ modeFor q m
≤ᵐ-modeFor erased m = ≤ᵐ-spec-top
≤ᵐ-modeFor affine m = ≤ᵐ-refl
≤ᵐ-modeFor reuse  m = ≤ᵐ-refl

varOk-modeFor : ∀ q m₀ → VarOk (modeFor q m₀) q
varOk-modeFor erased m₀ = v-spec
varOk-modeFor affine run  = v-run (λ ())
varOk-modeFor affine evid = v-evid (λ ())
varOk-modeFor affine spec = v-spec
varOk-modeFor reuse  run  = v-run (λ ())
varOk-modeFor reuse  evid = v-evid (λ ())
varOk-modeFor reuse  spec = v-spec

-- A variable usable in mode m, substituted by a term in mode m₀ ≤ m.
modeFor-≤ : ∀ {m m₀ q} → VarOk m q → m₀ ≤ᵐ m → modeFor q m₀ ≤ᵐ m
modeFor-≤ v-spec _ = ≤ᵐ-spec-top
modeFor-≤ {q = erased} (v-run h) _ = ⊥-elim (h refl)
modeFor-≤ {q = affine} (v-run h) lm = lm
modeFor-≤ {q = reuse}  (v-run h) lm = lm
modeFor-≤ {q = erased} (v-evid h) _ = ⊥-elim (h refl)
modeFor-≤ {q = affine} (v-evid h) lm = lm
modeFor-≤ {q = reuse}  (v-evid h) lm = lm

Subst : ∀ {n k} → Sig → Mode → (Fin n → Tm k) → Ctx n → Ctx k → Set
Subst σ m₀ τ Γ Δ = ∀ x → σ , Δ ⊨[ modeFor (qtyOf Γ x) m₀ ] τ x ∶ sub τ (typOf Γ x)

Subst-lifts : ∀ {σ n k m₀} {τ : Fin n → Tm k} {Γ Δ}
  → Subst σ m₀ τ Γ Δ → ∀ q A → Subst σ m₀ (lifts τ) (ext Γ q A) (ext Δ q (sub τ A))
Subst-lifts {m₀ = m₀} {τ} s q A zero =
  conv (t-var (varOk-modeFor q m₀)) (≈-≡ (sym (sub-wk τ A)))
Subst-lifts {τ = τ} {Γ} {Δ} s q A (suc x)
  rewrite qty-ext-suc Γ q A x | typ-ext-suc Γ q A x | sub-wk τ (typOf Γ x) =
  ⊨-ren (Ren-wk Δ q (sub τ A)) (s x)

⊨-sub : ∀ {σ n k m₀ m} {τ : Fin n → Tm k} {Γ Δ e A}
  → m₀ ≤ᵐ m → Subst σ m₀ τ Γ Δ
  → σ , Γ ⊨[ m ] e ∶ A → σ , Δ ⊨[ m ] sub τ e ∶ sub τ A
⊨⁰-sub : ∀ {σ n k m₀ m} {τ : Fin n → Tm k} {Γ Δ e A}
  → m₀ ≤ᵐ m → Subst σ m₀ τ Γ Δ
  → σ , Γ ⊨⁰[ m ] e ∶ A → σ , Δ ⊨[ m ] sub τ e ∶ sub τ A
wf-sub : ∀ {σ n k m₀} {τ : Fin n → Tm k} {Γ Δ A}
  → Subst σ m₀ τ Γ Δ
  → σ , Γ ⊨ A wf → σ , Δ ⊨ sub τ A wf
▹-sub : ∀ {σ n k m₀ m} {τ : Fin n → Tm k} {Γ Δ T as R}
  → m₀ ≤ᵐ m → Subst σ m₀ τ Γ Δ
  → σ , Γ ⊨[ m ] T ▹ as ⇝ R → σ , Δ ⊨[ m ] sub τ T ▹ subList τ as ⇝ sub τ R
ca-sub : ∀ {σ n k m₀ m} {τ : Fin n → Tm k} {Γ Δ i j as A}
  → m₀ ≤ᵐ m → Subst σ m₀ τ Γ Δ
  → CtorApp σ Γ m i j as A → CtorApp σ Δ m i j (subList τ as) (sub τ A)
brs-sub : ∀ {σ n k m₀ m} {τ : Fin n → Tm k} {Γ Δ bs di ps is P ci cs}
  → m₀ ≤ᵐ m → Subst σ m₀ τ Γ Δ
  → σ , Γ ⊨[ m ] bs brs⟨ di , ps , is , P , ci ⟩ cs
  → σ , Δ ⊨[ m ] subList τ bs brs⟨ di , subList τ ps , subList τ is , sub (lifts τ) P , ci ⟩ cs
mot-sub : ∀ {σ n k m₀} {τ : Fin n → Tm k} {Γ Δ di ps ixs P}
  → Subst σ m₀ τ Γ Δ
  → Mot⊨ σ Γ di ps ixs P → Mot⊨ σ Δ di (subList τ ps) ixs (sub (lifts τ) P)
f32⊨-sub : ∀ {σ n k m₀ m} {τ : Fin n → Tm k} {Γ Δ op ts R}
  → m₀ ≤ᵐ m → Subst σ m₀ τ Γ Δ
  → F32Shape⊨ σ Γ m op ts R
  → F32Shape⊨ σ Δ m op (subList τ ts) (sub τ R)
≈ᵇ⊨-sub : ∀ {σ n k m₀} {τ : Fin n → Tm k} {Γ Δ u v}
  → Subst σ m₀ τ Γ Δ → σ , Γ ⊢ u ≈ᵇ⊨ v → σ , Δ ⊢ sub τ u ≈ᵇ⊨ sub τ v
≈ᵇ⊨L-sub : ∀ {σ n k m₀} {τ : Fin n → Tm k} {Γ Δ us vs}
  → Subst σ m₀ τ Γ Δ → σ , Γ ⊢ us ≈ᵇ⊨L vs → σ , Δ ⊢ subList τ us ≈ᵇ⊨L subList τ vs
kan⊨-sub : ∀ {σ n k m₀ m} {τ : Fin n → Tm k} {Γ Δ A}
  → m₀ ≤ᵐ m → Subst σ m₀ τ Γ Δ → σ , Γ ⊨[ m ] A kan → σ , Δ ⊨[ m ] sub τ A kan

≤-fieldMode : ∀ {m₀ m} → m₀ ≤ᵐ m → ∀ q → m₀ ≤ᵐ fieldMode q m
≤-fieldMode _  erased = ≤ᵐ-spec-top
≤-fieldMode lm affine = lm
≤-fieldMode lm reuse  = lm

no-⊨-ivl : ∀ {σ n} {Γ : Ctx n} {m T} → σ , Γ ⊨[ m ] ivl ∶ T → ⊥
no-⊨-ivl (conv (t-ctor () _) _)

sub-notIvl : ∀ {n k} {τ : Fin n → Tm k}
  → (∀ x → τ x ≡ ivl → ⊥) → {T : Tm n} → (T ≡ ivl → ⊥) → sub τ T ≡ ivl → ⊥
sub-notIvl h {var x} _ eq = h x eq
sub-notIvl _ {ivl} h refl = h refl
sub-notIvl _ {typ} _ ()
sub-notIvl _ {pi _ _ _} _ ()
sub-notIvl _ {lam _ _ _} _ ()
sub-notIvl _ {app _ _} _ ()
sub-notIvl _ {nat} _ ()
sub-notIvl _ {ze} _ ()
sub-notIvl _ {su _} _ ()
sub-notIvl _ {unit} _ ()
sub-notIvl _ {one} _ ()
sub-notIvl _ {empty} _ ()
sub-notIvl _ {dty _} _ ()
sub-notIvl _ {ctor _ _} _ ()
sub-notIvl _ {mData _ _ _ _} _ ()
sub-notIvl _ {mNat _ _ _ _} _ ()
sub-notIvl _ {mEmp _ _} _ ()
sub-notIvl _ {mUnit _ _ _} _ ()
sub-notIvl _ {idt _ _ _} _ ()
sub-notIvl _ {rfl} _ ()
sub-notIvl _ {rwt _ _ _} _ ()
sub-notIvl _ {def _} _ ()
sub-notIvl _ {ann _ _} _ ()
sub-notIvl _ {prod _ _} _ ()
sub-notIvl _ {pair _ _} _ ()
sub-notIvl _ {letp _ _} _ ()
sub-notIvl _ {nu _} _ ()
sub-notIvl _ {unf _ _} _ ()
sub-notIvl _ {ucons _} _ ()
sub-notIvl _ {i64} _ ()
sub-notIvl _ {f32ty} _ ()
sub-notIvl _ {tensor _ _} _ ()
sub-notIvl _ {addi _ _} _ ()
sub-notIvl _ {muli _ _} _ ()
sub-notIvl _ {addt _ _} _ ()
sub-notIvl _ {toi64 _} _ ()
sub-notIvl _ {packi _ _} _ ()
sub-notIvl _ {word _ _} _ ()
sub-notIvl _ {f32 _ _} _ ()
sub-notIvl _ {i0} _ ()
sub-notIvl _ {i1} _ ()
sub-notIvl _ {pathP _ _ _} _ ()
sub-notIvl _ {plam _} _ ()
sub-notIvl _ {papp _ _} _ ()
sub-notIvl _ {coe _ _ _ _} _ ()
sub-notIvl _ {hcom _ _ _ _ _ _ _} _ ()
sub-notIvl _ {trunc _} _ ()
sub-notIvl _ {tinc _} _ ()
sub-notIvl _ {tsquash _ _ _} _ ()
sub-notIvl _ {trec _ _ _ _ _} _ ()
sub-notIvl _ {quot _ _} _ ()
sub-notIvl _ {qcls _} _ ()
sub-notIvl _ {qeq _ _ _ _} _ ()
sub-notIvl _ {qsquash _ _ _} _ ()
sub-notIvl _ {qind _ _ _ _ _ _ _} _ ()
sub-notIvl _ {pdiscr _ _} _ ()

lifts-notIvl : ∀ {n k} {τ : Fin n → Tm k}
  → (∀ x → τ x ≡ ivl → ⊥) → ∀ x → lifts τ x ≡ ivl → ⊥
lifts-notIvl _ zero ()
lifts-notIvl h (suc x) eq = ren-notIvl suc (h x) eq

inst-notIvl : ∀ {σ n} {Γ : Ctx n} {m s A} {T : Tm (suc n)}
  → σ , Γ ⊨[ m ] s ∶ A → (T ≡ ivl → ⊥) → inst T s ≡ ivl → ⊥
inst-notIvl {σ = σ} {Γ = Γ} {m = m} {s = s} {A = A} Ds = sub-notIvl go
  where
  go : ∀ x → instσ s x ≡ ivl → ⊥
  go zero eq = no-⊨-ivl (subst (λ e → σ , Γ ⊨[ m ] e ∶ A) eq Ds)
  go (suc _) ()

⊨-sub {τ = τ} lm s (conv D c) = conv-≈ (⊨⁰-sub lm s D) (≈-sub τ c)

⊨⁰-sub lm s (t-var {x = x} v) = ⊨-mode (modeFor-≤ v lm) (s x)
⊨⁰-sub lm s t-ze = conv t-ze ≈-refl
⊨⁰-sub lm s (t-su D) = conv (t-su (⊨-sub lm s D)) ≈-refl
⊨⁰-sub lm s t-one = conv t-one ≈-refl
⊨⁰-sub lm s t-nat = conv t-nat ≈-refl
⊨⁰-sub lm s t-unit = conv t-unit ≈-refl
⊨⁰-sub lm s t-empty = conv t-empty ≈-refl
⊨⁰-sub lm s (t-pi W D) =
  conv (t-pi (wf-sub s W) (⊨-sub ≤ᵐ-spec-top (Subst-lifts s _ _) D)) ≈-refl
⊨⁰-sub {σ = σ} {m₀ = m₀} {τ = τ} {Γ = Γ} {Δ = Δ} lm s (t-lam {q = q} W c rok ni D) =
  conv (t-lam (wf-sub s W) (≈-sub τ c) (CopyOk-sub τ q rok)
          (sub-notIvl (lifts-notIvl (λ x eq → no-⊨-ivl (subst (λ e → σ , Δ ⊨[ modeFor (qtyOf Γ x) m₀ ] e ∶ sub τ (typOf Γ x)) eq (s x)))) ni)
          (⊨-sub lm (Subst-lifts s _ _) D)) ≈-refl
⊨⁰-sub {τ = τ} lm s (t-app-aff {a = a} {B = B} Df Da) =
  conv (t-app-aff (⊨-sub lm s Df) (⊨-sub lm s Da)) (≈-≡ (sym (sub-inst τ B a)))
⊨⁰-sub {τ = τ} lm s (t-app-era {a = a} {B = B} Df Da) =
  conv (t-app-era (⊨-sub lm s Df) (⊨-sub ≤ᵐ-spec-top s Da))
    (≈-≡ (sym (sub-inst τ B a)))
⊨⁰-sub {τ = τ} lm s (t-app-reuse {a = a} {B = B} Df isd Da) =
  conv (t-app-reuse (⊨-sub lm s Df) (IsCopy-sub τ isd) (⊨-sub lm s Da))
    (≈-≡ (sym (sub-inst τ B a)))
⊨⁰-sub lm s (t-idt W Da Db) =
  conv (t-idt (wf-sub s W) (⊨-sub ≤ᵐ-spec-top s Da) (⊨-sub ≤ᵐ-spec-top s Db))
    ≈-refl
⊨⁰-sub {τ = τ} lm s (t-rfl c) = conv (t-rfl (≈-sub τ c)) ≈-refl
⊨⁰-sub {τ = τ} lm s (t-rwt {l = l} {r = r} {P = P} Deq W Dt) =
  conv (t-rwt (⊨-sub (≤ᵐ-trans lm (≤ᵐ-rwtMode _)) s Deq) (wf-sub (Subst-lifts s _ _) W)
          (⊨-≡ (sub-inst τ P r) (⊨-sub lm s Dt)))
    (≈-≡ (sym (sub-inst τ P l)))
⊨⁰-sub {τ = τ} lm s (t-mNat {e = e} {P = P} De W Dz Ds) =
  conv (t-mNat (⊨-sub lm s De) (wf-sub (Subst-lifts s _ _) W)
          (⊨-≡ (sub-inst τ P ze) (⊨-sub lm s Dz))
          (⊨-≡ (sub-motSuc τ P) (⊨-sub lm (Subst-lifts s _ _) Ds)))
    (≈-≡ (sym (sub-inst τ P e)))
⊨⁰-sub {τ = τ} lm s (t-mEmp {e = e} {P = P} De W) =
  conv (t-mEmp (⊨-sub lm s De) (wf-sub (Subst-lifts s _ _) W))
    (≈-≡ (sym (sub-inst τ P e)))
⊨⁰-sub {τ = τ} lm s (t-mUnit {e = e} {P = P} De W Du) =
  conv (t-mUnit (⊨-sub lm s De) (wf-sub (Subst-lifts s _ _) W)
          (⊨-≡ (sub-inst τ P one) (⊨-sub lm s Du)))
    (≈-≡ (sym (sub-inst τ P e)))
⊨⁰-sub {τ = τ} lm s (t-dty {d = d} lk) =
  conv (t-dty lk) (≈-≡ (sym (dtyType-sub τ (DataDecl.pqtys d) (DataDecl.idxs d))))
⊨⁰-sub {τ = τ} lm s (t-ctor sp c) = conv (t-ctor (Spine-sub τ sp) (ca-sub lm s c)) ≈-refl
⊨⁰-sub {τ = τ} lm s (t-mData {e = e} {di} {ps} {is} {d = mkData _ _ [] _} {P = P} De lk ars≡ lps lis M Bs) =
  conv (t-mData (⊨-≡ (trans (sub-appsFrom τ (dty di) (ps ++ is)) (cong (appsFrom (dty di)) (subList-++ τ ps is)))
                   (⊨-sub lm s De))
          lk ars≡ (trans (subList-length τ ps) lps) (trans (subList-length τ is) lis)
          (subst (λ A → _ , ext _ affine A ⊨ _ wf) (sub-appsFrom τ (dty di) ps)
             (wf-sub (Subst-lifts s _ _) M))
          (brs-sub lm s Bs))
    (≈-≡ (sym (sub-motApp τ P is e)))
⊨⁰-sub {τ = τ} lm s (t-mData {e = e} {di} {ps} {is} {d = mkData _ _ ((q , T) ∷ ix) _} {P = P} De lk ars≡ lps lis M Bs) =
  conv (t-mData (⊨-≡ (trans (sub-appsFrom τ (dty di) (ps ++ is)) (cong (appsFrom (dty di)) (subList-++ τ ps is)))
                   (⊨-sub lm s De))
          lk ars≡ (trans (subList-length τ ps) lps) (trans (subList-length τ is) lis)
          (⊨-≡ (trans (sub-motiveTail (lifts τ) di _ ix) (cong (λ xs → motiveTail di xs ix) (subList-acc τ ps)))
             (⊨-ctx (cong (ext _ q) (closed-sub τ T))
                (⊨-sub ≤ᵐ-spec-top (Subst-lifts s q (closed T)) M)))
          (brs-sub lm s Bs))
    (≈-≡ (sym (sub-motApp τ P is e)))
⊨⁰-sub {τ = τ} lm s (t-def {d = d} lk al) =
  conv (t-def lk al) (≈-≡ (sym (closed-sub τ (Def.dtype d))))
⊨⁰-sub lm s (t-ann W D) = conv (t-ann (wf-sub s W) (⊨-sub lm s D)) ≈-refl
⊨⁰-sub lm s (t-prod DA DB) =
  conv (t-prod (⊨-sub ≤ᵐ-spec-top s DA) (⊨-sub ≤ᵐ-spec-top s DB)) ≈-refl
⊨⁰-sub {σ = σ} {m₀ = m₀} {τ = τ} {Γ = Γ} {Δ = Δ} lm s (t-pair niA niB Da Db) =
  let sni = λ x eq → no-⊨-ivl (subst (λ e → σ , Δ ⊨[ modeFor (qtyOf Γ x) m₀ ] e ∶ sub τ (typOf Γ x)) eq (s x))
  in conv (t-pair (sub-notIvl sni niA) (sub-notIvl sni niB) (⊨-sub lm s Da) (⊨-sub lm s Db)) ≈-refl
⊨⁰-sub {τ = τ} lm s (t-letp {A = A} {B} {C} De Dt) =
  conv (t-letp (⊨-sub lm s De)
          (⊨-≡ (trans (sub-wk (lifts τ) (wk C)) (cong wk (sub-wk τ C)))
            (⊨-ctx (cong (ext _ affine) (sub-wk τ B))
              (⊨-sub lm (Subst-lifts (Subst-lifts s affine A) affine (wk B)) Dt))))
    ≈-refl
⊨⁰-sub {τ = τ} lm s (t-nu {K = K} D) =
  conv (t-nu (⊨-≡ (sub-wk τ K) (⊨-sub ≤ᵐ-spec-top (Subst-lifts s affine K) D))) ≈-refl
⊨⁰-sub {τ = τ} lm s (t-unf {S = S} {A = A} Ds Df) =
  unf-sub⁰ S A (⊨-sub lm s Ds) (⊨-sub lm s Df)
⊨⁰-sub {σ = σ} {τ = τ} lm s (t-unfG {q = q} {S = S} {T = T} {Eh = Eh} {G = G} Ds c st sh Dp) =
  let G′ , st′ , cG = unfStepOf-sub {σ = σ} τ S T st in
  conv (t-unfG (⊨-sub lm s Ds) (≈-sub τ c) st′
          (trans (cong (sub τ) sh) (cong (λ E → nu (prod E (var zero))) (sub-wk τ Eh)))
          (conv-≈ (⊨-≡ (sub-wk τ G) (⊨-sub lm (Subst-lifts s q S) Dp))
                  (≈-ren suc cG)))
    ≈-refl
⊨⁰-sub {σ = σ} {m = m} {τ = τ} {Δ = Δ} lm s (t-unfR {q = q} {seed = seed} {S = S} {h = h} {t = t} {T = T} {G = G} Ds c st nf Dp) =
  let G′ , st′ , cG = unfStepOf-sub {σ = σ} τ S T st in
  conv (subst (λ e → σ , Δ ⊨⁰[ m ] e ∶ sub τ T)
          (sym (cong₂ (λ x y → unf (sub τ seed) (pair x y)) (sub-inst τ h seed) (sub-inst τ t seed)))
          (t-unfR (⊨-sub lm s Ds) (≈-sub τ c) st′ nf
            (conv-≈ (⊨-≡ (sub-wk τ G) (⊨-sub lm (Subst-lifts s q S) Dp))
                    (≈-ren suc cG))))
    ≈-refl
⊨⁰-sub {σ = σ} {τ = τ} lm s (t-ucons {T = T} {T′ = T′} Ds c st) =
  let G′ , st′ , cG = unfStepOf-sub {σ = σ} τ T T′ st in
  conv (t-ucons (⊨-sub lm s Ds) (≈-sub τ c) st′) (≈-sym cG)
⊨⁰-sub lm s t-f32ty = conv t-f32ty ≈-refl
⊨⁰-sub lm s t-wbool = conv t-wbool ≈-refl
⊨⁰-sub lm s (t-f32 sh) = conv (t-f32 (f32⊨-sub lm s sh)) ≈-refl
⊨⁰-sub lm s t-i0 = conv t-i0 ≈-refl
⊨⁰-sub lm s t-i1 = conv t-i1 ≈-refl
⊨⁰-sub {τ = τ} lm s (t-pathP {A = A} DA Da0 Da1) =
  conv (t-pathP (⊨-sub ≤ᵐ-spec-top (Subst-lifts s reuse ivl) DA)
          (⊨-≡ (sub-inst τ A i0) (⊨-sub ≤ᵐ-spec-top s Da0))
          (⊨-≡ (sub-inst τ A i1) (⊨-sub ≤ᵐ-spec-top s Da1))) ≈-refl
⊨⁰-sub {σ = σ} {τ = τ} {Δ = Δ} lm s (t-plam {a0 = a0} {a1 = a1} {t = t} Dt b0 b1) =
  conv (t-plam (⊨-sub lm (Subst-lifts s reuse ivl) Dt)
          (subst (λ lhs → σ , Δ ⊢ lhs ≈ᵇ⊨ sub τ a0) (sub-inst τ t i0) (≈ᵇ⊨-sub s b0))
          (subst (λ lhs → σ , Δ ⊢ lhs ≈ᵇ⊨ sub τ a1) (sub-inst τ t i1) (≈ᵇ⊨-sub s b1)))
    ≈-refl
⊨⁰-sub {τ = τ} lm s (t-papp {A = A} {r = r} Dp Dr) =
  conv (t-papp (⊨-sub lm s Dp) (⊨-sub lm s Dr)) (≈-≡ (sym (sub-inst τ A r)))
⊨⁰-sub {τ = τ} lm s (t-coe {r = r₀} {s = s₀} {A = A} kanA Dr Ds DA De) =
  conv
    (t-coe (kan⊨-sub lm (Subst-lifts s reuse ivl) kanA) (⊨-sub lm s Dr) (⊨-sub lm s Ds)
      (⊨-sub ≤ᵐ-spec-top (Subst-lifts s reuse ivl) DA)
      (⊨-≡ (sub-inst τ A r₀) (⊨-sub lm s De)))
    (≈-≡ (sym (sub-inst τ A s₀)))
⊨⁰-sub {σ = σ} {τ = τ} {Δ = Δ} lm s
    (t-hcom {r = r₀} {s = s₀} {A = A} {x = x₀} {u0 = u0} {u1 = u1} {c = c}
       Dr Ds DA Dx Du0 Du1 Dc b0 b1) =
  conv
    (t-hcom (⊨-sub lm s Dr) (⊨-sub lm s Ds)
      (⊨-sub ≤ᵐ-spec-top (Subst-lifts s reuse ivl) DA)
      (⊨-sub lm s Dx)
      (⊨-≡ (trans (sub-wk τ (inst A i0)) (cong wk (sub-inst τ A i0)))
           (⊨-sub lm (Subst-lifts s reuse ivl) Du0))
      (⊨-≡ (trans (sub-wk τ (inst A i1)) (cong wk (sub-inst τ A i1)))
           (⊨-sub lm (Subst-lifts s reuse ivl) Du1))
      (⊨-sub lm (Subst-lifts s reuse ivl) Dc)
      (subst (λ lhs → σ , Δ ⊢ lhs ≈ᵇ⊨ inst (sub (lifts τ) c) i0)
        (sub-inst τ u0 r₀)
        (subst (λ rhs → σ , Δ ⊢ sub τ (inst u0 r₀) ≈ᵇ⊨ rhs)
          (sub-inst τ c i0) (≈ᵇ⊨-sub s b0)))
      (subst (λ lhs → σ , Δ ⊢ lhs ≈ᵇ⊨ inst (sub (lifts τ) c) i1)
        (sub-inst τ u1 r₀)
        (subst (λ rhs → σ , Δ ⊢ sub τ (inst u1 r₀) ≈ᵇ⊨ rhs)
          (sub-inst τ c i1) (≈ᵇ⊨-sub s b1))))
    (≈-≡ (sym (sub-inst τ A x₀)))
⊨⁰-sub lm s (t-trunc DA) = conv (t-trunc (⊨-sub ≤ᵐ-spec-top s DA)) ≈-refl
⊨⁰-sub lm s (t-tinc Da) = conv (t-tinc (⊨-sub lm s Da)) ≈-refl
⊨⁰-sub lm s (t-tsquash Dx Dy Dr) =
  conv (t-tsquash (⊨-sub lm s Dx) (⊨-sub lm s Dy) (⊨-sub lm s Dr)) ≈-refl
⊨⁰-sub {τ = τ} lm s (t-trec {B = B} DA DB Dh Df De) =
  conv
    (t-trec (⊨-sub ≤ᵐ-spec-top s DA) (⊨-sub ≤ᵐ-spec-top s DB)
      (⊨-≡ (sub-isPropTy τ B) (⊨-sub lm s Dh))
      (⊨-≡ (cong (pi affine _) (sub-wk τ B)) (⊨-sub lm s Df))
      (⊨-sub lm s De))
    ≈-refl
⊨⁰-sub {τ = τ} lm s (t-quot {A = A} DA DR) =
  conv
    (t-quot (⊨-sub ≤ᵐ-spec-top s DA)
      (⊨-≡ (sub-quotRelKind τ A) (⊨-sub ≤ᵐ-spec-top s DR)))
    ≈-refl
⊨⁰-sub lm s (t-qcls Da) = conv (t-qcls (⊨-sub lm s Da)) ≈-refl
⊨⁰-sub lm s (t-qeq Da Db Drel Dr) =
  conv (t-qeq (⊨-sub lm s Da) (⊨-sub lm s Db) (⊨-sub lm s Drel) (⊨-sub lm s Dr)) ≈-refl
⊨⁰-sub {τ = τ} lm s (t-qsquash {A = A} {R = R} Dp Dq Dr)
  with ⊨-sub lm s Dp | ⊨-sub lm s Dq
... | Dp′ | Dq′ rewrite sub-wk τ (quot A R) =
  conv (t-qsquash Dp′ Dq′ (⊨-sub lm s Dr)) ≈-refl
⊨⁰-sub {τ = τ} lm s (t-qind {A = A} {R = R} {B = B} {f = f} DA DR DB Dh Df Dresp De) =
  conv
    (t-qind (⊨-sub ≤ᵐ-spec-top s DA)
      (⊨-≡ (sub-quotRelKind τ A) (⊨-sub ≤ᵐ-spec-top s DR))
      (⊨-≡ (sub-qindMotKind τ A R) (⊨-sub ≤ᵐ-spec-top s DB))
      (⊨-≡ (sub-qindSetTy τ A R B) (⊨-sub lm s Dh))
      (⊨-≡ (sub-qindClsTy τ A B) (⊨-sub lm s Df))
      (⊨-≡ (sub-qindRespTy τ A R B f) (⊨-sub lm s Dresp))
      (⊨-sub lm s De))
    ≈-refl
⊨⁰-sub lm s (t-pdiscr Db Dp) =
  conv (t-pdiscr (⊨-sub ≤ᵐ-spec-top s Db) (⊨-sub lm s Dp)) ≈-refl

≈ᵇ⊨-sub {τ = τ} s (≈ᵇ⊨-conv c) = ≈ᵇ⊨-conv (≈-sub τ c)
≈ᵇ⊨-sub s (≈ᵇ⊨-sym b) = ≈ᵇ⊨-sym (≈ᵇ⊨-sub s b)
≈ᵇ⊨-sub s (≈ᵇ⊨-trans b1 b2) = ≈ᵇ⊨-trans (≈ᵇ⊨-sub s b1) (≈ᵇ⊨-sub s b2)
≈ᵇ⊨-sub s (≈ᵇ⊨-p0 Dp) = ≈ᵇ⊨-p0 (⊨-sub ≤ᵐ-spec-top s Dp)
≈ᵇ⊨-sub s (≈ᵇ⊨-p1 Dp) = ≈ᵇ⊨-p1 (⊨-sub ≤ᵐ-spec-top s Dp)
≈ᵇ⊨-sub s (≈ᵇ⊨-pi {q = q} {A = A} bA bB) = ≈ᵇ⊨-pi (≈ᵇ⊨-sub s bA) (≈ᵇ⊨-sub (Subst-lifts s q A) bB)
≈ᵇ⊨-sub s (≈ᵇ⊨-lam {q = q} {A = A} bA bu) = ≈ᵇ⊨-lam (≈ᵇ⊨-sub s bA) (≈ᵇ⊨-sub (Subst-lifts s q A) bu)
≈ᵇ⊨-sub s (≈ᵇ⊨-app bf ba) = ≈ᵇ⊨-app (≈ᵇ⊨-sub s bf) (≈ᵇ⊨-sub s ba)
≈ᵇ⊨-sub s (≈ᵇ⊨-su bu) = ≈ᵇ⊨-su (≈ᵇ⊨-sub s bu)
≈ᵇ⊨-sub s (≈ᵇ⊨-mData be bbs) = ≈ᵇ⊨-mData (≈ᵇ⊨-sub s be) (≈ᵇ⊨L-sub s bbs)
≈ᵇ⊨-sub s (≈ᵇ⊨-mNat be bP bz bs) =
  ≈ᵇ⊨-mNat (≈ᵇ⊨-sub s be) (≈ᵇ⊨-sub (Subst-lifts s affine nat) bP)
    (≈ᵇ⊨-sub s bz) (≈ᵇ⊨-sub (Subst-lifts s affine nat) bs)
≈ᵇ⊨-sub s (≈ᵇ⊨-mEmp be bP) = ≈ᵇ⊨-mEmp (≈ᵇ⊨-sub s be) (≈ᵇ⊨-sub (Subst-lifts s affine empty) bP)
≈ᵇ⊨-sub s (≈ᵇ⊨-mUnit be bP bu) =
  ≈ᵇ⊨-mUnit (≈ᵇ⊨-sub s be) (≈ᵇ⊨-sub (Subst-lifts s affine unit) bP) (≈ᵇ⊨-sub s bu)
≈ᵇ⊨-sub s (≈ᵇ⊨-idt bA ba bb) = ≈ᵇ⊨-idt (≈ᵇ⊨-sub s bA) (≈ᵇ⊨-sub s ba) (≈ᵇ⊨-sub s bb)
≈ᵇ⊨-sub s (≈ᵇ⊨-rwt be bu) = ≈ᵇ⊨-rwt (≈ᵇ⊨-sub s be) (≈ᵇ⊨-sub s bu)
≈ᵇ⊨-sub s (≈ᵇ⊨-ann be bA) = ≈ᵇ⊨-ann (≈ᵇ⊨-sub s be) (≈ᵇ⊨-sub s bA)
≈ᵇ⊨-sub s (≈ᵇ⊨-prod bA bB) = ≈ᵇ⊨-prod (≈ᵇ⊨-sub s bA) (≈ᵇ⊨-sub s bB)
≈ᵇ⊨-sub s (≈ᵇ⊨-pair ba bb) = ≈ᵇ⊨-pair (≈ᵇ⊨-sub s ba) (≈ᵇ⊨-sub s bb)
≈ᵇ⊨-sub s (≈ᵇ⊨-ucons bs) = ≈ᵇ⊨-ucons (≈ᵇ⊨-sub s bs)
≈ᵇ⊨-sub s (≈ᵇ⊨-pathP bA ba0 ba1) =
  ≈ᵇ⊨-pathP (≈ᵇ⊨-sub (Subst-lifts s reuse ivl) bA) (≈ᵇ⊨-sub s ba0) (≈ᵇ⊨-sub s ba1)
≈ᵇ⊨-sub s (≈ᵇ⊨-plam bu) = ≈ᵇ⊨-plam (≈ᵇ⊨-sub (Subst-lifts s reuse ivl) bu)
≈ᵇ⊨-sub s (≈ᵇ⊨-papp bp br) = ≈ᵇ⊨-papp (≈ᵇ⊨-sub s bp) (≈ᵇ⊨-sub s br)
≈ᵇ⊨-sub s ≈ᵇ⊨-coe-refl = ≈ᵇ⊨-coe-refl
≈ᵇ⊨-sub s (≈ᵇ⊨-coe br bs bA be) =
  ≈ᵇ⊨-coe (≈ᵇ⊨-sub s br) (≈ᵇ⊨-sub s bs) (≈ᵇ⊨-sub (Subst-lifts s reuse ivl) bA) (≈ᵇ⊨-sub s be)
≈ᵇ⊨-sub {σ = σ} {τ = τ} {Δ = Δ} s (≈ᵇ⊨-hcom-refl {r = r₀} {A = A} {x = x} {u0 = u0} {u1 = u1} {c = c}) =
  subst (λ rhs → σ , Δ ⊢ hcom (sub τ r₀) (sub τ r₀) (sub (lifts τ) A) (sub τ x) (sub (lifts τ) u0) (sub (lifts τ) u1) (sub (lifts τ) c) ≈ᵇ⊨ rhs)
    (sym (sub-inst τ c x)) ≈ᵇ⊨-hcom-refl
≈ᵇ⊨-sub {σ = σ} {τ = τ} {Δ = Δ} s (≈ᵇ⊨-hcom0 {r = r₀} {s = s₀} {A = A} {u0 = u0} {u1 = u1} {c = c}) =
  subst (λ rhs → σ , Δ ⊢ hcom (sub τ r₀) (sub τ s₀) (sub (lifts τ) A) i0 (sub (lifts τ) u0) (sub (lifts τ) u1) (sub (lifts τ) c) ≈ᵇ⊨ rhs)
    (sym (sub-inst τ u0 s₀)) ≈ᵇ⊨-hcom0
≈ᵇ⊨-sub {σ = σ} {τ = τ} {Δ = Δ} s (≈ᵇ⊨-hcom1 {r = r₀} {s = s₀} {A = A} {u0 = u0} {u1 = u1} {c = c}) =
  subst (λ rhs → σ , Δ ⊢ hcom (sub τ r₀) (sub τ s₀) (sub (lifts τ) A) i1 (sub (lifts τ) u0) (sub (lifts τ) u1) (sub (lifts τ) c) ≈ᵇ⊨ rhs)
    (sym (sub-inst τ u1 s₀)) ≈ᵇ⊨-hcom1
≈ᵇ⊨-sub s (≈ᵇ⊨-hcom br bs bA bx bu0 bu1 bc) =
  ≈ᵇ⊨-hcom (≈ᵇ⊨-sub s br) (≈ᵇ⊨-sub s bs) (≈ᵇ⊨-sub (Subst-lifts s reuse ivl) bA)
           (≈ᵇ⊨-sub s bx) (≈ᵇ⊨-sub (Subst-lifts s reuse ivl) bu0)
           (≈ᵇ⊨-sub (Subst-lifts s reuse ivl) bu1) (≈ᵇ⊨-sub (Subst-lifts s reuse ivl) bc)
≈ᵇ⊨-sub s (≈ᵇ⊨-trunc bA) = ≈ᵇ⊨-trunc (≈ᵇ⊨-sub s bA)
≈ᵇ⊨-sub s (≈ᵇ⊨-tinc ba) = ≈ᵇ⊨-tinc (≈ᵇ⊨-sub s ba)
≈ᵇ⊨-sub s (≈ᵇ⊨-tsquash bx by br) =
  ≈ᵇ⊨-tsquash (≈ᵇ⊨-sub s bx) (≈ᵇ⊨-sub s by) (≈ᵇ⊨-sub s br)
≈ᵇ⊨-sub s (≈ᵇ⊨-trec bA bB bh bf be) =
  ≈ᵇ⊨-trec (≈ᵇ⊨-sub s bA) (≈ᵇ⊨-sub s bB) (≈ᵇ⊨-sub s bh) (≈ᵇ⊨-sub s bf) (≈ᵇ⊨-sub s be)
≈ᵇ⊨-sub s (≈ᵇ⊨-quot bA bR) = ≈ᵇ⊨-quot (≈ᵇ⊨-sub s bA) (≈ᵇ⊨-sub s bR)
≈ᵇ⊨-sub s (≈ᵇ⊨-qcls ba) = ≈ᵇ⊨-qcls (≈ᵇ⊨-sub s ba)
≈ᵇ⊨-sub s (≈ᵇ⊨-qeq ba bb brel br) =
  ≈ᵇ⊨-qeq (≈ᵇ⊨-sub s ba) (≈ᵇ⊨-sub s bb) (≈ᵇ⊨-sub s brel) (≈ᵇ⊨-sub s br)
≈ᵇ⊨-sub s (≈ᵇ⊨-qsquash bp bq br) =
  ≈ᵇ⊨-qsquash (≈ᵇ⊨-sub s bp) (≈ᵇ⊨-sub s bq) (≈ᵇ⊨-sub s br)
≈ᵇ⊨-sub s (≈ᵇ⊨-qind bA bR bB bh bf bresp be) =
  ≈ᵇ⊨-qind (≈ᵇ⊨-sub s bA) (≈ᵇ⊨-sub s bR) (≈ᵇ⊨-sub s bB)
           (≈ᵇ⊨-sub s bh) (≈ᵇ⊨-sub s bf) (≈ᵇ⊨-sub s bresp) (≈ᵇ⊨-sub s be)
≈ᵇ⊨-sub s (≈ᵇ⊨-pdiscr bb bp) = ≈ᵇ⊨-pdiscr (≈ᵇ⊨-sub s bb) (≈ᵇ⊨-sub s bp)

≈ᵇ⊨L-sub s ≈ᵇ⊨L-[] = ≈ᵇ⊨L-[]
≈ᵇ⊨L-sub s (≈ᵇ⊨L-∷ bu bus) = ≈ᵇ⊨L-∷ (≈ᵇ⊨-sub s bu) (≈ᵇ⊨L-sub s bus)

f32⊨-sub lm s (fs-lit p) = fs-lit p
f32⊨-sub lm s (fs-un k D) = fs-un k (⊨-sub lm s D)
f32⊨-sub lm s (fs-bin k Dx Dy) = fs-bin k (⊨-sub lm s Dx) (⊨-sub lm s Dy)
f32⊨-sub lm s (fs-cmp k Dx Dy) = fs-cmp k (⊨-sub lm s Dx) (⊨-sub lm s Dy)

▹-sub {τ = τ} lm s (a-[] c) = a-[] (≈-sub τ c)
▹-sub {τ = τ} lm s (a-∷ {q = q} {B = B} {a = a} c Da ar) =
  a-∷ (≈-sub τ c) (⊨-sub (≤-fieldMode lm q) s Da)
    (subst (λ T → _ , _ ⊨[ _ ] T ▹ _ ⇝ _) (sub-inst τ B a) (▹-sub lm s ar))

ca-sub {τ = τ} lm s (ca {i = i} {ps = ps} {idxs} {c = c} lk lkc lps lidx ip ar)
  rewrite sub-appsFrom τ (dty i) (ps ++ idxs) | subList-++ τ ps idxs =
  ca lk lkc (trans (subList-length τ ps) lps) (trans (subList-length τ idxs) lidx)
    (subst (λ T → InstParams _ T _ _) (closed-sub τ (Ctor.ctype c)) (InstParams-sub τ ip))
    (subst (λ R → _ , _ ⊨[ _ ] _ ▹ _ ⇝ R)
      (trans (sub-appsFrom τ (dty i) (ps ++ idxs))
        (cong (appsFrom (dty i)) (subList-++ τ ps idxs)))
      (▹-sub lm s ar))

brs-sub lm s b-[] = b-[]
brs-sub {τ = τ} lm s (b-∷ {ps = ps} {c = c} ip bt Db Bs) =
  b-∷ (subst (λ T → InstParams _ T _ _) (closed-sub τ (Ctor.ctype c)) (InstParams-sub τ ip))
    (subst (λ k → BrTy _ _ _ k _ _ _ _) (sym (subList-length τ ps)) (BrTy-sub τ bt))
    (⊨-sub lm s Db) (brs-sub lm s Bs)
brs-sub {τ = τ} lm s (b-skip {ps = ps} {c = c} ip cl Bs) =
  b-skip (subst (λ T → InstParams _ T _ _) (closed-sub τ (Ctor.ctype c)) (InstParams-sub τ ip))
    (subst (λ k → Clash _ k _ _) (sym (subList-length τ ps)) (Clash-sub τ cl))
    (brs-sub lm s Bs)

mot-sub {τ = τ} {di = di} {ps = ps} {ixs = []} s W =
  subst (λ A → _ , ext _ affine A ⊨ _ wf) (sub-appsFrom τ (dty di) ps)
    (wf-sub (Subst-lifts s _ _) W)
mot-sub {τ = τ} {di = di} {ps = ps} {ixs = (q , T) ∷ ixs} s D =
  ⊨-≡ (trans (sub-motiveTail (lifts τ) di _ ixs) (cong (λ xs → motiveTail di xs ixs) (subList-acc τ ps)))
    (⊨-ctx (cong (ext _ q) (closed-sub τ T)) (⊨-sub ≤ᵐ-spec-top (Subst-lifts s q (closed T)) D))

wf-sub s wf-typ = wf-typ
wf-sub s (wf-pi WA WB) = wf-pi (wf-sub s WA) (wf-sub (Subst-lifts s _ _) WB)
wf-sub s (wf-el D) = wf-el (⊨-sub ≤ᵐ-spec-top s D)

kan⊨-sub {τ = τ} _ _ (kan⊨-base cb) = kan⊨-base (CoeBase-sub τ cb)
kan⊨-sub lm s (kan⊨-prod kB kC) = kan⊨-sub lm s kB ,′ kan⊨-sub lm s kC
  where
    _,′_ = kan⊨-prod
kan⊨-sub {τ = τ} lm s (kan⊨-pi {q = q} {B = B} ne rok kB kC) =
  kan⊨-pi ne (CopyOk-sub τ q rok) (kan⊨-sub lm s kB) (kan⊨-sub lm (Subst-lifts s q B) kC)
kan⊨-sub {τ = τ} lm s (kan⊨-pathP {B = B} kB Da0 Da1) =
  kan⊨-pathP (kan⊨-sub lm (Subst-lifts s reuse ivl) kB)
    (⊨-≡ (sub-inst τ B i0) (⊨-sub lm s Da0))
    (⊨-≡ (sub-inst τ B i1) (⊨-sub lm s Da1))
kan⊨-sub lm s (kan⊨-trunc kB) = kan⊨-trunc (kan⊨-sub lm s kB)

-- Instantiating the last binder.
Subst-inst : ∀ {σ n m₀} {Γ : Ctx n} q A {a}
  → σ , Γ ⊨[ modeFor q m₀ ] a ∶ A
  → Subst σ m₀ (instσ a) (ext Γ q A) Γ
Subst-inst q A {a} Da zero = ⊨-≡ (sym (inst-wk A a)) Da
Subst-inst {m₀ = m₀} {Γ} q A {a} Da (suc x)
  rewrite qty-ext-suc Γ q A x | typ-ext-suc Γ q A x | inst-wk (typOf Γ x) a =
  conv (t-var (varOk-modeFor (qtyOf Γ x) m₀)) ≈-refl

⊨-inst : ∀ {σ n m₀ m} {Γ : Ctx n} {q A t B a}
  → m₀ ≤ᵐ m
  → σ , ext Γ q A ⊨[ m ] t ∶ B
  → σ , Γ ⊨[ modeFor q m₀ ] a ∶ A
  → σ , Γ ⊨[ m ] inst t a ∶ inst B a
⊨-inst {q = q} {A} lm D Da = ⊨-sub lm (Subst-inst q A Da) D

------------------------------------------------------------------------
-- ⊢ is sound for ⊨: forget the uses.
------------------------------------------------------------------------

-- The residual of ▹ may be converted.
▹-R : ∀ {σ n} {Γ : Ctx n} {m T as R R′}
  → σ ⊢[ spec ] R ≈ R′ → σ , Γ ⊨[ m ] T ▹ as ⇝ R → σ , Γ ⊨[ m ] T ▹ as ⇝ R′
▹-R c (a-[] c′) = a-[] (≈-trans c′ c)
▹-R c (a-∷ c′ Da ar) = a-∷ c′ Da (▹-R c ar)

-- One more argument at the end of ▹.
▹-snoc : ∀ {σ n} {Γ : Ctx n} {m T as R q A B a}
  → σ , Γ ⊨[ m ] T ▹ as ⇝ R → σ ⊢[ spec ] R ≈ pi q A B
  → σ , Γ ⊨[ fieldMode q m ] a ∶ A
  → σ , Γ ⊨[ m ] T ▹ (as ++ (a ∷ [])) ⇝ inst B a
▹-snoc (a-[] c′) c Da = a-∷ (≈-trans c′ c) Da (a-[] ≈-refl)
▹-snoc (a-∷ c′ Db ar) c Da = a-∷ c′ Db (▹-snoc ar c Da)

forget-⇒ : ∀ {σ n} {Γ : Ctx n} {m e A u}
  → σ , Γ ⊢[ m ] e ⇒ A ⊣ u → σ , Γ ⊨[ m ] e ∶ A
forget-⇐ : ∀ {σ n} {Γ : Ctx n} {m e A u}
  → σ , Γ ⊢[ m ] e ⇐ A ⊣ u → σ , Γ ⊨[ m ] e ∶ A
forget-wf : ∀ {σ n} {Γ : Ctx n} {A}
  → σ , Γ ⊢ A wf → σ , Γ ⊨ A wf
forget-kan : ∀ {σ n} {Γ : Ctx n} {m A u}
  → σ , Γ ⊢[ m ] A kan⊣ u → σ , Γ ⊨[ m ] A kan
forget-SubOk : ∀ {σ m n} {Γ′ : Ctx m} {Δ : Ctx n} {τ}
  → SubOk σ Γ′ Δ τ → Subst σ spec τ Γ′ Δ
forget-≈ᵇ : ∀ {σ n} {Γ : Ctx n} {u v}
  → σ , Γ ⊢ u ≈ᵇ v → σ , Γ ⊢ u ≈ᵇ⊨ v
forget-≈ᵇL : ∀ {σ n} {Γ : Ctx n} {us vs}
  → σ , Γ ⊢ us ≈ᵇL vs → σ , Γ ⊢ us ≈ᵇ⊨L vs
forget-args : ∀ {σ n} {Γ : Ctx n} {m T as R u}
  → σ , Γ ⊢[ m ] T ▹ as ⇝ R ⊣ u → σ , Γ ⊨[ m ] T ▹ as ⇝ R
forget-brs : ∀ {σ n} {Γ : Ctx n} {m bs di ps is P ci cs u}
  → σ , Γ ⊢[ m ] bs brs⟨ di , ps , is , P , ci ⟩ cs ⊣ u
  → σ , Γ ⊨[ m ] bs brs⟨ di , ps , is , P , ci ⟩ cs
forget-mot : ∀ {σ n} {Γ : Ctx n} {di ps ixs P}
  → MotiveOk σ Γ di ps ixs P → Mot⊨ σ Γ di ps ixs P

forget-⇒ (⇒-var-run h) = conv (t-var (v-run h)) ≈-refl
forget-⇒ (⇒-var-evid h) = conv (t-var (v-evid h)) ≈-refl
forget-⇒ ⇒-var-spec = conv (t-var v-spec) ≈-refl
forget-⇒ ⇒-ze = conv t-ze ≈-refl
forget-⇒ (⇒-su D) = conv (t-su (forget-⇐ D)) ≈-refl
forget-⇒ ⇒-one = conv t-one ≈-refl
forget-⇒ ⇒-nat = conv t-nat ≈-refl
forget-⇒ ⇒-unit = conv t-unit ≈-refl
forget-⇒ ⇒-empty = conv t-empty ≈-refl
forget-⇒ (⇒-pi W D) = conv (t-pi (forget-wf W) (forget-⇐ D)) ≈-refl
forget-⇒ (⇒-lam W rok D ni _) =
  conv (t-lam (forget-wf W) ≈-refl rok ni (forget-⇒ D)) ≈-refl
forget-⇒ (⇒-app-aff Df c Da _) =
  conv (t-app-aff (conv-≈ (forget-⇒ Df) c) (forget-⇐ Da)) ≈-refl
forget-⇒ (⇒-app-era Df c Da) =
  conv (t-app-era (conv-≈ (forget-⇒ Df) c) (forget-⇐ Da)) ≈-refl
forget-⇒ (⇒-app-reuse Df c isd Da _) =
  conv (t-app-reuse (conv-≈ (forget-⇒ Df) c) (c-data isd) (forget-⇐ Da)) ≈-refl
forget-⇒ (⇒-app-copy Df c isc Da _) =
  conv (t-app-reuse (conv-≈ (forget-⇒ Df) c) isc (forget-⇐ Da)) ≈-refl
forget-⇒ (⇒-idt W Da Db) =
  conv (t-idt (forget-wf W) (forget-⇐ Da) (forget-⇐ Db)) ≈-refl
forget-⇒ (⇒-rwt Deq c W Dt) =
  conv (t-rwt (conv-≈ (forget-⇒ Deq) c) (forget-wf W) (forget-⇐ Dt)) ≈-refl
forget-⇒ (⇒-mNat De W Dz Ds _ _) =
  conv (t-mNat (forget-⇐ De) (forget-wf W) (forget-⇐ Dz) (forget-⇐ Ds)) ≈-refl
forget-⇒ (⇒-mEmp De W) = conv (t-mEmp (forget-⇐ De) (forget-wf W)) ≈-refl
forget-⇒ (⇒-mUnit De W Du _) =
  conv (t-mUnit (forget-⇐ De) (forget-wf W) (forget-⇐ Du)) ≈-refl
forget-⇒ (⇒-dty lk) = conv (t-dty lk) ≈-refl
forget-⇒ (⇒-ctor lk np0 ni0 kc cv) =
  conv (t-ctor sp-[] (ca {ps = []} {idxs = []} lk kc (sym np0) (sym ni0) ip-[] (a-[] cv))) ≈-refl
-- MotiveOk reduces once the index list is a constructor. Match the
-- declaration so the motive is a subterm of this derivation.
forget-⇒ (⇒-mData {d = mkData _ _ [] _} De c lk ars≡ lps lis M Bs _) =
  conv (t-mData (conv-≈ (forget-⇒ De) c) lk ars≡ lps lis (forget-wf M) (forget-brs Bs)) ≈-refl
forget-⇒ (⇒-mData {d = mkData _ _ (_ ∷ _) _} De c lk ars≡ lps lis (_ , M) Bs _) =
  conv (t-mData (conv-≈ (forget-⇒ De) c) lk ars≡ lps lis (forget-⇐ M) (forget-brs Bs)) ≈-refl
forget-⇒ (⇒-def lk al) = conv (t-def lk al) ≈-refl
forget-⇒ (⇒-ann W D) = conv (t-ann (forget-wf W) (forget-⇐ D)) ≈-refl
forget-⇒ (⇒-prod DA DB) = conv (t-prod (forget-⇐ DA) (forget-⇐ DB)) ≈-refl
forget-⇒ (⇒-pair Da niA Db niB _) = conv (t-pair niA niB (forget-⇒ Da) (forget-⇒ Db)) ≈-refl
forget-⇒ (⇒-letp De c Dt cT _ _ _) =
  conv (t-letp (conv-≈ (forget-⇒ De) c) (conv-≈ (forget-⇒ Dt) cT)) ≈-refl
forget-⇒ (⇒-nu _ _ _ D) = conv (t-nu (forget-⇐ D)) ≈-refl
forget-⇒ (⇒-unf Ds Df c _ _) =
  conv (t-unf (forget-⇒ Ds) (conv-≈ (forget-⇒ Df) c)) ≈-refl
forget-⇒ (⇒-ucons Ds c st) = conv (t-ucons (forget-⇒ Ds) c st) ≈-refl
forget-⇒ ⇒-f32ty = conv t-f32ty ≈-refl
forget-⇒ ⇒-wboolty = conv t-wbool ≈-refl
forget-⇒ (⇒-f32 sh) = conv (t-f32 (forget-f32 sh)) ≈-refl
  where
  forget-f32 : ∀ {m op ts R u} → F32Shape _ _ m op ts R u → F32Shape⊨ _ _ m op ts R
  forget-f32 (f32-lit p) = fs-lit p
  forget-f32 (f32-un k D) = fs-un k (forget-⇐ D)
  forget-f32 (f32-bin k Dx Dy _) = fs-bin k (forget-⇐ Dx) (forget-⇐ Dy)
  forget-f32 (f32-cmp k Dx Dy _) = fs-cmp k (forget-⇐ Dx) (forget-⇐ Dy)
forget-⇒ (⇒-i0 _) = conv t-i0 ≈-refl
forget-⇒ (⇒-i1 _) = conv t-i1 ≈-refl
forget-⇒ (⇒-pathP DA Da0 Da1) = conv (t-pathP (forget-⇐ DA) (forget-⇐ Da0) (forget-⇐ Da1)) ≈-refl
forget-⇒ (⇒-papp _ Dp c Dr _) = conv (t-papp (conv-≈ (forget-⇒ Dp) c) (forget-⇐ Dr)) ≈-refl
forget-⇒ (⇒-coe _ kanA _ Dr Ds DA De _ _ _) =
  conv (t-coe (forget-kan kanA) (forget-⇐ Dr) (forget-⇐ Ds) (forget-⇐ DA) (forget-⇐ De)) ≈-refl
forget-⇒ (⇒-hcom _ Dr Ds DA Dx Du0 _ Du1 _ Dc _ b0 b1 _ _ _) =
  conv (t-hcom (forget-⇐ Dr) (forget-⇐ Ds) (forget-⇐ DA) (forget-⇐ Dx)
               (forget-⇐ Du0) (forget-⇐ Du1) (forget-⇐ Dc)
               (forget-≈ᵇ b0) (forget-≈ᵇ b1)) ≈-refl
forget-⇒ (⇒-trunc DA) = conv (t-trunc (forget-⇐ DA)) ≈-refl
forget-⇒ (⇒-trec _ DA DB Dh Df De _ _) =
  conv (t-trec (forget-⇐ DA) (forget-⇐ DB) (forget-⇐ Dh) (forget-⇐ Df) (forget-⇐ De)) ≈-refl
forget-⇒ (⇒-quot DA DR) = conv (t-quot (forget-⇐ DA) (forget-⇐ DR)) ≈-refl
forget-⇒ (⇒-qind _ DA DR DB Dh Df Dresp De _ _) =
  conv (t-qind (forget-⇐ DA) (forget-⇐ DR) (forget-⇐ DB)
               (forget-⇐ Dh) (forget-⇐ Df) (forget-⇐ Dresp) (forget-⇐ De))
       ≈-refl
forget-⇒ (⇒-pdiscr _ Db Dp) =
  conv (t-pdiscr (forget-⇐ Db) (forget-⇐ Dp)) ≈-refl

forget-⇐ (⇐-conv D c) = conv-≈ (forget-⇒ D) c
forget-⇐ (⇐-lam W cT c rok ni D _) =
  conv (t-lam (forget-wf W) c rok ni (forget-⇐ D)) (≈-sym cT)
forget-⇐ (⇐-refl cT c _) = conv (t-rfl c) (≈-sym cT)
forget-⇐ (⇐-plam cT _ Dt _ b0 b1) =
  conv (t-plam (forget-⇐ Dt) (forget-≈ᵇ b0) (forget-≈ᵇ b1)) (≈-sym cT)
forget-⇐ (⇐-tinc cT _ Da) = conv (t-tinc (forget-⇐ Da)) (≈-sym cT)
forget-⇐ (⇐-tsquash cT _ Dx Dy Dr _) =
  conv (t-tsquash (forget-⇐ Dx) (forget-⇐ Dy) (forget-⇐ Dr)) (≈-sym cT)
forget-⇐ (⇐-qcls cT _ Da) = conv (t-qcls (forget-⇐ Da)) (≈-sym cT)
forget-⇐ (⇐-qeq cT _ Da Db Drel Dr _) =
  conv (t-qeq (forget-⇐ Da) (forget-⇐ Db) (forget-⇐ Drel) (forget-⇐ Dr)) (≈-sym cT)
forget-⇐ (⇐-qsquash cT _ Dp Dq Dr _) =
  conv (t-qsquash (forget-⇐ Dp) (forget-⇐ Dq) (forget-⇐ Dr)) (≈-sym cT)
forget-⇐ (⇐-ctor sp c lk lps lidx lkc ip Ar cR) =
  conv (t-ctor sp (ca lk lkc lps lidx ip (▹-R cR (forget-args Ar)))) (≈-sym c)
forget-⇐ (⇐-pair cT niA niB Da Db _) = conv (t-pair niA niB (forget-⇐ Da) (forget-⇐ Db)) (≈-sym cT)
forget-⇐ (⇐-letp De c Dt _ _ _) =
  conv (t-letp (conv-≈ (forget-⇒ De) c) (forget-⇐ Dt)) ≈-refl
forget-⇐ (⇐-unf Ds cA c st sh Dp _ _) =
  conv (t-unfG (forget-⇒ Ds) cA st sh (forget-⇐ Dp)) (≈-sym c)
forget-⇐ (⇐-unfR Ds cA c st nf Dp _ _) =
  conv (t-unfR (forget-⇒ Ds) cA st nf (forget-⇐ Dp)) (≈-sym c)
forget-⇐ (⇐-unfA Ds c st sh Dp _ _) =
  conv (t-unfG (forget-⇐ Ds) ≈-refl st sh (forget-⇐ Dp)) (≈-sym c)
forget-⇐ (⇐-unfRA Ds c st nf Dp _ _) =
  conv (t-unfR (forget-⇐ Ds) ≈-refl st nf (forget-⇐ Dp)) (≈-sym c)
forget-⇐ {Γ = Γ}
    (⇐-unfS {seed = seed} {S = S} {h = h} {t = t} {T′ = T′} {G = G} Ds c st Dp _) =
  conv
    (⊨⁰-subj
      (cong₂ (λ x y → unf seed (pair x y)) (inst-wk h seed) (inst-wk t seed))
      (t-unfR {q = affine} {seed = seed} {S = S} {A = S} {h = wk h} {t = wk t}
              {T = T′} {G = G} {fam = true}
        (forget-⇒ Ds) ≈-refl st refl
        (⊨-ren {ρ = suc} {Γ = Γ} {Δ = ext Γ affine S} {e = pair h t} {A = G}
          (Ren-wk Γ affine S) (forget-⇐ Dp))))
    (≈-sym c)
forget-⇐ {Γ = Γ}
    (⇐-unfC {seed = seed} {A = A} {h = h} {t = t} {T′ = T′} {G = G} Ds c st _ Dp _) =
  conv
    (⊨⁰-subj
      (cong₂ (λ x y → unf seed (pair x y)) (inst-wk h seed) (inst-wk t seed))
      (t-unfR {q = affine} {seed = seed} {S = A} {A = A} {h = wk h} {t = wk t}
              {T = T′} {G = G} {fam = true}
        (forget-⇐ Ds) ≈-refl st refl
        (⊨-ren {ρ = suc} {Γ = Γ} {Δ = ext Γ affine A} {e = pair h t} {A = G}
          (Ren-wk Γ affine A) (forget-⇐ Dp))))
    (≈-sym c)

forget-SubOk (sub-instI De) = Subst-inst reuse ivl (⊨-mode ≤ᵐ-spec-top (forget-⇐ De))
forget-SubOk (sub-lift q B sok) = Subst-lifts (forget-SubOk sok) q B
forget-SubOk (sub-consI sok Ds₀) zero =
  ⊨-sub ≤ᵐ-refl (forget-SubOk sok) (forget-⇐ Ds₀)
forget-SubOk (sub-consI {Γ′ = Γ₀} {τ = τ} {s₀ = s₀} sok _) (suc x)
  rewrite qty-ext-suc Γ₀ reuse ivl x | typ-ext-suc Γ₀ reuse ivl x
        | sub-consσ-wk (sub τ s₀) τ (typOf Γ₀ x) =
  forget-SubOk sok x

forget-≈ᵇ (≈ᵇ-conv c) = ≈ᵇ⊨-conv c
forget-≈ᵇ (≈ᵇ-sym b) = ≈ᵇ⊨-sym (forget-≈ᵇ b)
forget-≈ᵇ (≈ᵇ-trans b1 b2) = ≈ᵇ⊨-trans (forget-≈ᵇ b1) (forget-≈ᵇ b2)
forget-≈ᵇ (≈ᵇ-p0 sok Dp₀ cE) =
  ≈ᵇ⊨-p0 (⊨-sub ≤ᵐ-refl (forget-SubOk sok) (conv-≈ (forget-⇒ Dp₀) cE))
forget-≈ᵇ (≈ᵇ-p1 sok Dp₀ cE) =
  ≈ᵇ⊨-p1 (⊨-sub ≤ᵐ-refl (forget-SubOk sok) (conv-≈ (forget-⇒ Dp₀) cE))
forget-≈ᵇ (≈ᵇ-pi bA bB) = ≈ᵇ⊨-pi (forget-≈ᵇ bA) (forget-≈ᵇ bB)
forget-≈ᵇ (≈ᵇ-lam bA bu) = ≈ᵇ⊨-lam (forget-≈ᵇ bA) (forget-≈ᵇ bu)
forget-≈ᵇ (≈ᵇ-app bf ba) = ≈ᵇ⊨-app (forget-≈ᵇ bf) (forget-≈ᵇ ba)
forget-≈ᵇ (≈ᵇ-su bu) = ≈ᵇ⊨-su (forget-≈ᵇ bu)
forget-≈ᵇ (≈ᵇ-mData be bbs) = ≈ᵇ⊨-mData (forget-≈ᵇ be) (forget-≈ᵇL bbs)
forget-≈ᵇ (≈ᵇ-mNat be bP bz bs) = ≈ᵇ⊨-mNat (forget-≈ᵇ be) (forget-≈ᵇ bP) (forget-≈ᵇ bz) (forget-≈ᵇ bs)
forget-≈ᵇ (≈ᵇ-mEmp be bP) = ≈ᵇ⊨-mEmp (forget-≈ᵇ be) (forget-≈ᵇ bP)
forget-≈ᵇ (≈ᵇ-mUnit be bP bu) = ≈ᵇ⊨-mUnit (forget-≈ᵇ be) (forget-≈ᵇ bP) (forget-≈ᵇ bu)
forget-≈ᵇ (≈ᵇ-idt bA ba bb) = ≈ᵇ⊨-idt (forget-≈ᵇ bA) (forget-≈ᵇ ba) (forget-≈ᵇ bb)
forget-≈ᵇ (≈ᵇ-rwt be bu) = ≈ᵇ⊨-rwt (forget-≈ᵇ be) (forget-≈ᵇ bu)
forget-≈ᵇ (≈ᵇ-ann be bA) = ≈ᵇ⊨-ann (forget-≈ᵇ be) (forget-≈ᵇ bA)
forget-≈ᵇ (≈ᵇ-prod bA bB) = ≈ᵇ⊨-prod (forget-≈ᵇ bA) (forget-≈ᵇ bB)
forget-≈ᵇ (≈ᵇ-pair ba bb) = ≈ᵇ⊨-pair (forget-≈ᵇ ba) (forget-≈ᵇ bb)
forget-≈ᵇ (≈ᵇ-ucons bs) = ≈ᵇ⊨-ucons (forget-≈ᵇ bs)
forget-≈ᵇ (≈ᵇ-pathP bA ba0 ba1) = ≈ᵇ⊨-pathP (forget-≈ᵇ bA) (forget-≈ᵇ ba0) (forget-≈ᵇ ba1)
forget-≈ᵇ (≈ᵇ-plam bu) = ≈ᵇ⊨-plam (forget-≈ᵇ bu)
forget-≈ᵇ (≈ᵇ-papp bp br) = ≈ᵇ⊨-papp (forget-≈ᵇ bp) (forget-≈ᵇ br)
forget-≈ᵇ ≈ᵇ-coe-refl = ≈ᵇ⊨-coe-refl
forget-≈ᵇ (≈ᵇ-coe br bs bA be) =
  ≈ᵇ⊨-coe (forget-≈ᵇ br) (forget-≈ᵇ bs) (forget-≈ᵇ bA) (forget-≈ᵇ be)
forget-≈ᵇ ≈ᵇ-hcom-refl = ≈ᵇ⊨-hcom-refl
forget-≈ᵇ ≈ᵇ-hcom0 = ≈ᵇ⊨-hcom0
forget-≈ᵇ ≈ᵇ-hcom1 = ≈ᵇ⊨-hcom1
forget-≈ᵇ (≈ᵇ-hcom br bs bA bx bu0 bu1 bc) =
  ≈ᵇ⊨-hcom (forget-≈ᵇ br) (forget-≈ᵇ bs) (forget-≈ᵇ bA) (forget-≈ᵇ bx)
           (forget-≈ᵇ bu0) (forget-≈ᵇ bu1) (forget-≈ᵇ bc)
forget-≈ᵇ (≈ᵇ-trunc bA) = ≈ᵇ⊨-trunc (forget-≈ᵇ bA)
forget-≈ᵇ (≈ᵇ-tinc ba) = ≈ᵇ⊨-tinc (forget-≈ᵇ ba)
forget-≈ᵇ (≈ᵇ-tsquash bx by br) =
  ≈ᵇ⊨-tsquash (forget-≈ᵇ bx) (forget-≈ᵇ by) (forget-≈ᵇ br)
forget-≈ᵇ (≈ᵇ-trec bA bB bh bf be) =
  ≈ᵇ⊨-trec (forget-≈ᵇ bA) (forget-≈ᵇ bB) (forget-≈ᵇ bh) (forget-≈ᵇ bf) (forget-≈ᵇ be)
forget-≈ᵇ (≈ᵇ-quot bA bR) = ≈ᵇ⊨-quot (forget-≈ᵇ bA) (forget-≈ᵇ bR)
forget-≈ᵇ (≈ᵇ-qcls ba) = ≈ᵇ⊨-qcls (forget-≈ᵇ ba)
forget-≈ᵇ (≈ᵇ-qeq ba bb brel br) =
  ≈ᵇ⊨-qeq (forget-≈ᵇ ba) (forget-≈ᵇ bb) (forget-≈ᵇ brel) (forget-≈ᵇ br)
forget-≈ᵇ (≈ᵇ-qsquash bp bq br) =
  ≈ᵇ⊨-qsquash (forget-≈ᵇ bp) (forget-≈ᵇ bq) (forget-≈ᵇ br)
forget-≈ᵇ (≈ᵇ-qind bA bR bB bh bf bresp be) =
  ≈ᵇ⊨-qind (forget-≈ᵇ bA) (forget-≈ᵇ bR) (forget-≈ᵇ bB)
           (forget-≈ᵇ bh) (forget-≈ᵇ bf) (forget-≈ᵇ bresp) (forget-≈ᵇ be)
forget-≈ᵇ (≈ᵇ-pdiscr bb bp) = ≈ᵇ⊨-pdiscr (forget-≈ᵇ bb) (forget-≈ᵇ bp)

forget-≈ᵇL ≈ᵇL-[] = ≈ᵇ⊨L-[]
forget-≈ᵇL (≈ᵇL-∷ bu bus) = ≈ᵇ⊨L-∷ (forget-≈ᵇ bu) (forget-≈ᵇL bus)

forget-args args-[] = a-[] ≈-refl
forget-args (args-snoc Ar c _ Da _) = ▹-snoc (forget-args Ar) c (forget-⇐ Da)
forget-args (args-snoc-copy Ar c _ Da _) = ▹-snoc (forget-args Ar) c (forget-⇐ Da)

forget-brs brs-[] = b-[]
forget-brs (brs-∷ ip bt Db Bs) = b-∷ ip bt (forget-⇐ Db) (forget-brs Bs)
forget-brs (brs-skip ip cl Bs) = b-skip ip cl (forget-brs Bs)

forget-mot {ixs = []} W = forget-wf W
forget-mot {ixs = (q , T) ∷ ixs} (_ , D) = forget-⇐ D

forget-wf type-Type = wf-typ
forget-wf (type-pi WA WB) = wf-pi (forget-wf WA) (forget-wf WB)
forget-wf (type-el D c) = wf-el (conv-≈ (forget-⇒ D) c)

forget-kan (kan⊢-base cb) = kan⊨-base cb
forget-kan (kan⊢-prod kB kC _) = kan⊨-prod (forget-kan kB) (forget-kan kC)
forget-kan (kan⊢-pi ne rok kB kC _ _ _) = kan⊨-pi ne rok (forget-kan kB) (forget-kan kC)
forget-kan (kan⊢-pathP kB _ Da0 Da1 _) =
  kan⊨-pathP (forget-kan kB) (forget-⇐ Da0) (forget-⇐ Da1)
forget-kan (kan⊢-trunc kB) = kan⊨-trunc (forget-kan kB)

------------------------------------------------------------------------
-- Preservation.
------------------------------------------------------------------------

-- Every def body has its declared type, in its declared mode.
WfSig : Sig → Set
WfSig σ = ∀ i d → lookupDef σ i ≡ ok d
  → σ , ε ⊨[ Def.dmode d ] Def.dbody d ∶ Def.dtype d

WfSig-empty : WfSig σ-empty
WfSig-empty _ _ ()

allowedDef→≤ᵐ : ∀ d m → allowedDef d m ≡ true → d ≤ᵐ m
allowedDef→≤ᵐ run  _    _ = ≤ᵐ-run
allowedDef→≤ᵐ evid run  ()
allowedDef→≤ᵐ evid evid _ = ≤ᵐ-evid
allowedDef→≤ᵐ evid spec _ = ≤ᵐ-evsp
allowedDef→≤ᵐ spec run  ()
allowedDef→≤ᵐ spec evid ()
allowedDef→≤ᵐ spec spec _ = ≤ᵐ-spec

------------------------------------------------------------------------
-- Constructor spines have one derivation shape.
------------------------------------------------------------------------

ctor-inv : ∀ {σ n} {Γ : Ctx n} {m i j as e A}
  → Spine (ctor i j) as e → σ , Γ ⊨⁰[ m ] e ∶ A → CtorApp σ Γ m i j as A
ctor-inv sp (t-ctor sp′ c) with Spine-unique head-ctor head-ctor sp sp′
... | refl , refl = c
ctor-inv (sp-snoc sp) (t-app-aff (conv Df c) _) with ctor-inv sp Df
... | ca {i = i} {ps = ps} {idxs} _ _ _ _ _ _ =
  ⊥-elim (≈-Spine-shape dh-dty (Spine-appsFrom (dty i) (ps ++ idxs)) h-pi c)
ctor-inv (sp-snoc sp) (t-app-era (conv Df c) _) with ctor-inv sp Df
... | ca {i = i} {ps = ps} {idxs} _ _ _ _ _ _ =
  ⊥-elim (≈-Spine-shape dh-dty (Spine-appsFrom (dty i) (ps ++ idxs)) h-pi c)
ctor-inv (sp-snoc sp) (t-app-reuse (conv Df c) _ _) with ctor-inv sp Df
... | ca {i = i} {ps = ps} {idxs} _ _ _ _ _ _ =
  ⊥-elim (≈-Spine-shape dh-dty (Spine-appsFrom (dty i) (ps ++ idxs)) h-pi c)
ctor-inv () (t-var _)
ctor-inv () t-ze
ctor-inv () (t-su _)
ctor-inv () t-one
ctor-inv () t-nat
ctor-inv () t-unit
ctor-inv () t-empty
ctor-inv () (t-pi _ _)
ctor-inv () (t-lam _ _ _ _ _)
ctor-inv () (t-idt _ _ _)
ctor-inv () (t-rfl _)
ctor-inv () (t-rwt _ _ _)
ctor-inv () (t-mNat _ _ _ _)
ctor-inv () (t-mEmp _ _)
ctor-inv () (t-mUnit _ _ _)
ctor-inv () (t-dty _)
ctor-inv () (t-mData _ _ _ _ _ _ _)
ctor-inv () (t-def _ _)
ctor-inv () (t-ann _ _)
ctor-inv () (t-prod _ _)
ctor-inv () (t-pair _ _ _ _)
ctor-inv () (t-letp _ _)
ctor-inv () (t-nu _)
ctor-inv () (t-unf _ _)
ctor-inv () (t-unfG _ _ _ _ _)
ctor-inv () (t-unfR _ _ _ _ _)
ctor-inv () (t-ucons _ _ _)
ctor-inv () t-f32ty
ctor-inv () t-wbool
ctor-inv () (t-f32 _)
ctor-inv () t-i0
ctor-inv () t-i1
ctor-inv () (t-pathP _ _ _)
ctor-inv () (t-plam _ _ _)
ctor-inv () (t-papp _ _)
ctor-inv () (t-coe _ _ _ _ _)
ctor-inv () (t-hcom _ _ _ _ _ _ _ _ _)
ctor-inv () (t-trunc _)
ctor-inv () (t-tinc _)
ctor-inv () (t-tsquash _ _ _)
ctor-inv () (t-trec _ _ _ _ _)
ctor-inv () (t-quot _ _)
ctor-inv () (t-qcls _)
ctor-inv () (t-qeq _ _ _ _)
ctor-inv () (t-qsquash _ _ _)
ctor-inv () (t-qind _ _ _ _ _ _ _)
ctor-inv () (t-pdiscr _ _)

------------------------------------------------------------------------
-- Branches: the branch for constructor k.
------------------------------------------------------------------------

-- The branch for constructor k: typed by BrTy, or skipped on a clash.
data BrAt (σ : Sig) {n} (Γ : Ctx n) (m : Mode) (di np : ℕ) (ps is : List (Tm n))
          (P : Tm (suc n)) (j : ℕ) (c : Ctor) (b : Tm n) : Set where
  br-typed : ∀ {T X}
    → InstParams σ (closed (Ctor.ctype c)) ps T
    → BrTy σ di j np T P [] X
    → σ , Γ ⊨[ m ] b ∶ X
    → BrAt σ Γ m di np ps is P j c b
  br-clash : ∀ {T}
    → InstParams σ (closed (Ctor.ctype c)) ps T
    → Clash σ np is T
    → BrAt σ Γ m di np ps is P j c b

brs-lookup : ∀ {σ n} {Γ : Ctx n} {m bs di ps is P ci cs k b c}
  → σ , Γ ⊨[ m ] bs brs⟨ di , ps , is , P , ci ⟩ cs
  → lookupList bs k ≡ ok b → lookupList cs k ≡ ok c
  → BrAt σ Γ m di (length ps) ps is P (ci + k) c b
brs-lookup {σ = σ} {di = di} {P = P} {ci = ci} {k = zero} (b-∷ {T = T} {X = X} ip bt Db Bs) refl refl =
  br-typed ip (subst (λ j → BrTy σ di j _ T P [] X) (sym (+-identityʳ ci)) bt) Db
brs-lookup {k = zero} (b-skip ip cl Bs) refl refl = br-clash ip cl
brs-lookup {σ = σ} {di = di} {ps = ps} {P = P} {ci = ci} {k = suc k} (b-∷ ip bt Db Bs) lb lc
  with brs-lookup Bs lb lc
... | br-typed {T = T} {X = X} ip′ bt′ Db′ =
  br-typed ip′ (subst (λ j → BrTy σ di j (length ps) T P [] X) (sym (+-suc ci k)) bt′) Db′
... | br-clash ip′ cl = br-clash ip′ cl
brs-lookup {σ = σ} {di = di} {ps = ps} {P = P} {ci = ci} {k = suc k} (b-skip ip cl Bs) lb lc
  with brs-lookup Bs lb lc
... | br-typed {T = T} {X = X} ip′ bt′ Db′ =
  br-typed ip′ (subst (λ j → BrTy σ di j (length ps) T P [] X) (sym (+-suc ci k)) bt′) Db′
... | br-clash ip′ cl = br-clash ip′ cl
brs-lookup {k = zero} b-[] () _
brs-lookup {k = suc _} b-[] () _

-- A branch applied to the constructor arguments has the motive at the
-- indices of the constructor's target and at the constructor
-- application. The telescope ends in a dty spine, which is what
-- separates bt-pi from bt-end at each step; at the end the target is
-- convertible to the type of the application, so their indices agree.
brApp : ∀ {σ n} {Γ : Ctx n} {m i j np T P acc X b R qs} as
  → BrTy σ i j np T P acc X
  → σ , Γ ⊨[ m ] b ∶ X
  → σ , Γ ⊨[ m ] T ▹ as ⇝ R
  → σ ⊢[ spec ] R ≈ appsFrom (dty i) qs
  → σ , Γ ⊨[ m ] appsFrom b as ∶ motApp P (drop np qs) (appsFrom (ctor i j) (acc ++ as))
brApp {i = i} {np = np} {P = P} {acc = acc} {qs = qs} [] (bt-end sp c) Db (a-[] c′) cR rewrite ++-identityʳ acc =
  conv-≈ Db
    (≈-motApp P
      (≈L-drop np (proj₂ (≈-dty-inj sp (Spine-appsFrom (dty i) qs) (≈-trans (≈-sym c) (≈-trans c′ cR)))))
      ≈-refl)
brApp {i = i} {qs = qs} [] (bt-pi c _ _) Db (a-[] c′) cR =
  ⊥-elim (≈-Spine-shape dh-dty (Spine-appsFrom (dty i) qs) h-pi (≈-trans (≈-sym cR) (≈-trans (≈-sym c′) c)))
brApp (a ∷ as) (bt-end sp c) Db (a-∷ c′ _ _) _ =
  ⊥-elim (≈-Spine-shape dh-dty sp h-pi (≈-trans (≈-sym c) c′))
brApp {σ = σ} {Γ = Γ} {m} {i} {j} {np} {P = P} {acc = acc} {b = b} {qs = qs} (a ∷ as) (bt-pi {q = q} c rok bt) Db (a-∷ c′ Da ar) cR
  with ≈-pi-inj (≈-trans (≈-sym c′) c)
... | refl , cA , cB =
  subst (λ xs → σ , Γ ⊨[ m ] appsFrom (app b a) as ∶ motApp P (drop np qs) (appsFrom (ctor i j) xs))
    (++-assoc acc (a ∷ []) as)
    (brApp as (BrTy-inst a bt) (app-q q Db rok (conv-≈ Da cA))
      (▹-≈ (≈-sub (instσ a) cB) ar) cR)

-- A clashing telescope has no constructor application at the
-- scrutinee's indices: along the arguments the telescope stays a
-- clash, and at the end its target indices would be convertible to
-- the clashing ones.
Clash-▹ : ∀ {σ n} {Γ : Ctx n} {m np is T as R i qs}
  → Clash σ np is T
  → σ , Γ ⊨[ m ] T ▹ as ⇝ R
  → σ ⊢[ spec ] R ≈ appsFrom (dty i) qs
  → σ ⊢[ spec ] drop np qs ≈L is → ⊥
Clash-▹ {np = np} {i = i} {qs = qs} (cl-end sp c cl) (a-[] c′) cR cis =
  ClashL-≈L cl
    (≈L-sym (≈L-trans
      (≈L-drop np (proj₂ (≈-dty-inj sp (Spine-appsFrom (dty i) qs) (≈-trans (≈-sym c) (≈-trans c′ cR)))))
      cis))
Clash-▹ {i = i} {qs = qs} (cl-pi c _) (a-[] c′) cR _ =
  ⊥-elim (≈-Spine-shape dh-dty (Spine-appsFrom (dty i) qs) h-pi (≈-trans (≈-sym cR) (≈-trans (≈-sym c′) c)))
Clash-▹ (cl-end sp c _) (a-∷ c′ _ _) _ _ =
  ⊥-elim (≈-Spine-shape dh-dty sp h-pi (≈-trans (≈-sym c) c′))
Clash-▹ (cl-pi c cl) (a-∷ {a = a} c′ _ ar) cR cis with ≈-pi-inj (≈-trans (≈-sym c) c′)
... | refl , _ , cB = Clash-▹ (Clash-≈ (≈-sub (instσ a) cB) (Clash-inst a cl)) ar cR cis

-- ι-data: the scrutinee is a constructor spine of the matched type, so
-- its parameters and indices are (convertible to) those of the match;
-- its branch is not a skipped one (Clash-▹), and applied to the
-- arguments it has the motive at the constructor's indices and at the
-- scrutinee (brApp), hence at the scrutinee's indices.
pres-ιdata : ∀ {σ n} {Γ : Ctx n} {m i j as e di ps₀ is₀ d P bs b}
  → Spine (ctor i j) as e → lookupList bs j ≡ ok b
  → σ , Γ ⊨[ m ] e ∶ appsFrom (dty di) (ps₀ ++ is₀)
  → lookupData σ di ≡ ok d → length ps₀ ≡ nparams d
  → σ , Γ ⊨[ m ] bs brs⟨ di , ps₀ , is₀ , P , 0 ⟩ DataDecl.ctors d
  → σ , Γ ⊨[ m ] appsFrom b as ∶ motApp P is₀ e
pres-ιdata {σ = σ} {Γ = Γ} {m} {as = as} {di = di} {ps₀} {is₀} {P = P} {b = b} sp lkb (conv D c) lk lps Bs
  with ctor-inv sp D
... | ca {ps = ps} {idxs} lk′ lkc lps′ lidx ip ar
  with ≈-dty-inj (Spine-appsFrom (dty _) (ps ++ idxs)) (Spine-appsFrom (dty di) (ps₀ ++ is₀)) c
... | refl , cps with ok-inj (trans (sym lk) lk′)
... | refl with ≈L-++-split (trans lps′ (sym lps)) cps
... | cps′ , cidx with brs-lookup Bs lkb lkc
... | br-typed {T = T′} {X} ip′ bt Db =
  conv-≈
    (subst (λ e → σ , Γ ⊨[ m ] appsFrom b as ∶ motApp P (drop (length ps₀) (ps ++ idxs)) e) (sym (Spine-≡ sp))
      (brApp as bt Db (▹-≈ (InstParams-≈ ≈-refl cps′ ip ip′) ar) ≈-refl))
    (≈-motApp P (subst (λ xs → σ ⊢[ spec ] xs ≈L is₀) (sym (drop-++ (length ps₀) ps idxs (trans lps′ (sym lps)))) cidx) ≈-refl)
... | br-clash ip′ cl =
  ⊥-elim (Clash-▹ (Clash-≈ (InstParams-≈ ≈-refl (≈L-sym cps′) ip′ ip) cl) ar ≈-refl
    (subst (λ xs → σ ⊢[ spec ] xs ≈L is₀) (sym (drop-++ (length ps₀) ps idxs (trans lps′ (sym lps)))) cidx))

≈-prod : ∀ {σ n} {A A′ B B′ : Tm n}
  → σ ⊢[ spec ] A ≈ A′ → σ ⊢[ spec ] B ≈ B′
  → σ ⊢[ spec ] prod A B ≈ prod A′ B′
≈-prod {A′ = A′} {B = B} cA cB =
  ≈-trans (≈-map (λ x → prod x B) (λ d → ⇛-prod d (⇛-refl _)) cA)
          (≈-map (λ x → prod A′ x) (λ d → ⇛-prod (⇛-refl _) d) cB)

≈-nu-inj : ∀ {σ n} {F F′ : Tm (suc n)}
  → σ ⊢[ spec ] nu F ≈ nu F′ → σ ⊢[ spec ] F ≈ F′
≈-nu-inj c with ≈→join c
... | v , tv , uv with nu-⇛* tv
... | F₁ , refl , r1 with nu-⇛* uv
... | _ , refl , r2 = join→≈ r1 r2

nu-⇛-inv : ∀ {σ m n} {F : Tm (suc n)} {u}
  → σ ⊢[ m ] nu F ⇛ u → ∃ λ F′ → u ≡ nu F′
nu-⇛-inv (⇛-nu _) = _ , refl

app-nu-⇛* : ∀ {σ m n} {F : Tm (suc n)} {a u}
  → σ ⊢[ m ] app (nu F) a ⇛* u
  → ∃ λ F′ → ∃ λ a′ → u ≡ app (nu F′) a′
app-nu-⇛* ⇛*-refl = _ , _ , refl
app-nu-⇛* (⇛*-step (⇛-app d da) r) with nu-⇛-inv d
... | _ , refl = app-nu-⇛* r

data NuSpine {n} : Tm n → Set where
  ns-nu  : ∀ {F} → NuSpine (nu F)
  ns-app : ∀ {f a} → NuSpine f → NuSpine (app f a)

ns-step : ∀ {σ m n} {t u : Tm n} → NuSpine t → σ ⊢[ m ] t ⇛ u → NuSpine u
ns-step ns-nu (⇛-nu _) = ns-nu
ns-step (ns-app h) (⇛-app d _) = ns-app (ns-step h d)

ns-star : ∀ {σ m n} {t u : Tm n} → NuSpine t → σ ⊢[ m ] t ⇛* u → NuSpine u
ns-star h ⇛*-refl = h
ns-star h (⇛*-step s r) = ns-star (ns-step h s) r

ns-apps-go : ∀ {n} (f : Tm n) → NuSpine f → ∀ j js → NuSpine (appsFrom f (j ∷ js))
ns-apps-go f hf j [] = ns-app hf
ns-apps-go f hf j (k ∷ ks) = ns-apps-go (app f j) (ns-app hf) k ks

ns-apps : ∀ {n} (F : Tm (suc n)) i is → NuSpine (appsFrom (nu F) (i ∷ is))
ns-apps F i [] = ns-app ns-nu
ns-apps F i (j ∷ js) = ns-apps-go (app (nu F) i) (ns-app ns-nu) j js

appish : ∀ {n} {t : Tm n} → NuSpine t → Bool
appish ns-nu = false
appish (ns-app _) = true

ns-keep : ∀ {σ m n} {t u : Tm n} (h : NuSpine t)
  → appish h ≡ true → (s : σ ⊢[ m ] t ⇛ u) → appish (ns-step h s) ≡ true
ns-keep (ns-app _) refl (⇛-app _ _) = refl

ns-keep* : ∀ {σ m n} {t u : Tm n} (h : NuSpine t)
  → appish h ≡ true → (r : σ ⊢[ m ] t ⇛* u) → appish (ns-star h r) ≡ true
ns-keep* h a ⇛*-refl = a
ns-keep* h a (⇛*-step s r) = ns-keep* (ns-step h s) (ns-keep h a s) r

kill-nu : ∀ {n} {F : Tm (suc n)} (h : NuSpine (nu F)) → appish h ≡ true → ⊥
kill-nu ns-nu ()

appish-go : ∀ {n} {f : Tm n} (hf : NuSpine f) j js → appish (ns-apps-go f hf j js) ≡ true
appish-go hf j [] = refl
appish-go hf j (k ∷ ks) = appish-go (ns-app hf) k ks

appish-apps : ∀ {n} (F : Tm (suc n)) i is → appish (ns-apps F i is) ≡ true
appish-apps F i [] = refl
appish-apps F i (j ∷ js) = appish-go (ns-app ns-nu) j js

nu-app-body : ∀ {σ n} {T : Tm n} {G fam} {P : Tm (suc n)} {f a}
  → unfStepOf T (app f a) ≡ ok (G , fam)
  → σ ⊢[ spec ] nu P ≈ app f a → ⊥
nu-app-body {σ = σ} {T = T} {G = G} {fam = fam} eq c with ≈→join c
... | v , tv , uv with nu-⇛* tv
... | _ , refl , _ = spine eq uv
  where
  spine : ∀ {f a} → unfStepOf T (app f a) ≡ ok (G , fam)
    → σ ⊢[ spec ] app f a ⇛* v → ⊥
  spine {f} {a} eq r = go f a [] eq r
    where
    go : ∀ h i is → unfSpine T (unspine-go h (i ∷ is)) ≡ ok (G , fam)
      → σ ⊢[ spec ] appsFrom h (i ∷ is) ⇛* v → ⊥
    go (app h′ b) i is eq r = go h′ b (i ∷ is) eq r
    go (nu F) i is _ r =
      kill-nu (ns-star (ns-apps F i is) r) (ns-keep* (ns-apps F i is) (appish-apps F i is) r)
    go (var _) _ _ () _
    go typ _ _ () _
    go (pi _ _ _) _ _ () _
    go (lam _ _ _) _ _ () _
    go nat _ _ () _
    go ze _ _ () _
    go (su _) _ _ () _
    go unit _ _ () _
    go one _ _ () _
    go empty _ _ () _
    go (dty _) _ _ () _
    go (ctor _ _) _ _ () _
    go (mData _ _ ars _) _ _ () _
    go (mNat _ _ _ _) _ _ () _
    go (mEmp _ _) _ _ () _
    go (mUnit _ _ _) _ _ () _
    go (idt _ _ _) _ _ () _
    go rfl _ _ () _
    go (rwt _ _ _) _ _ () _
    go (def _) _ _ () _
    go (ann _ _) _ _ () _
    go (prod _ _) _ _ () _
    go (pair _ _) _ _ () _
    go (letp _ _) _ _ () _
    go (unf _ _) _ _ () _
    go (ucons _) _ _ () _
    go i64 _ _ () _
    go f32ty _ _ () _
    go (tensor _ _) _ _ () _
    go (addi _ _) _ _ () _
    go (muli _ _) _ _ () _
    go (addt _ _) _ _ () _
    go (toi64 _) _ _ () _
    go (packi _ _) _ _ () _
    go (word _ _) _ _ () _
    go (f32 _ _) _ _ () _
    go ivl _ _ () _
    go i0 _ _ () _
    go i1 _ _ () _
    go (pathP _ _ _) _ _ () _
    go (plam _) _ _ () _
    go (papp _ _) _ _ () _
    go (coe _ _ _ _) _ _ () _
    go (hcom _ _ _ _ _ _ _) _ _ () _
    go (trunc _) _ _ () _
    go (tinc _) _ _ () _
    go (tsquash _ _ _) _ _ () _
    go (trec _ _ _ _ _) _ _ () _
    go (quot _ _) _ _ () _
    go (qcls _) _ _ () _
    go (qeq _ _ _ _) _ _ () _
    go (qsquash _ _ _) _ _ () _
    go (qind _ _ _ _ _ _ _) _ _ () _
    go (pdiscr _ _) _ _ () _

-- An inferred unfold's uncons goal is the element paired with the
-- stream. The λ's tail is the next seed; wrapping it in the same λ
-- rebuilds the stream.
stream-goal : ∀ {σ n} {Eh : Tm n} {T T′ G fam}
  → σ ⊢[ spec ] nu (prod (wk Eh) (var zero)) ≈ T
  → σ ⊢[ spec ] T ≈ T′
  → unfStepOf T T′ ≡ ok (G , fam)
  → σ ⊢[ spec ] prod Eh (nu (prod (wk Eh) (var zero))) ≈ G
stream-goal {σ = σ} {Eh = Eh} {T = T} {G = G} {fam = fam} cU cT st = go _ st (≈-trans cU cT)
  where
  P = prod (wk Eh) (var zero)
  go : ∀ T′ → unfStepOf T T′ ≡ ok (G , fam) → σ ⊢[ spec ] nu P ≈ T′
    → σ ⊢[ spec ] prod Eh (nu P) ≈ G
  go (nu F) refl cN =
    ≈-trans (≈-prod ≈-refl cU)
      (≈-trans (≈-≡ (sym (cong (λ B → prod B T) (inst-wk Eh T))))
        (≈-sub (instσ T) (≈-nu-inj cN)))
  go (app f a) eq cN = ⊥-elim (nu-app-body eq cN)
  go (var _) () _
  go typ () _
  go (pi _ _ _) () _
  go (lam _ _ _) () _
  go nat () _
  go ze () _
  go (su _) () _
  go unit () _
  go one () _
  go empty () _
  go (dty _) () _
  go (ctor _ _) () _
  go (mData _ _ ars _) () _
  go (mNat _ _ _ _) () _
  go (mEmp _ _) () _
  go (mUnit _ _ _) () _
  go (idt _ _ _) () _
  go rfl () _
  go (rwt _ _ _) () _
  go (def _) () _
  go (ann _ _) () _
  go (prod _ _) () _
  go (pair _ _) () _
  go (letp _ _) () _
  go (unf _ _) () _
  go (ucons _) () _
  go i64 () _
  go f32ty () _
  go (tensor _ _) () _
  go (addi _ _) () _
  go (muli _ _) () _
  go (addt _ _) () _
  go (toi64 _) () _
  go (packi _ _) () _
  go (word _ _) () _
  go (f32 _ _) () _
  go ivl () _
  go i0 () _
  go i1 () _
  go (pathP _ _ _) () _
  go (plam _) () _
  go (papp _ _) () _
  go (coe _ _ _ _) () _
  go (hcom _ _ _ _ _ _ _) () _
  go (trunc _) () _
  go (tinc _) () _
  go (tsquash _ _ _) () _
  go (trec _ _ _ _ _) () _
  go (quot _ _) () _
  go (qcls _) () _
  go (qeq _ _ _ _) () _
  go (qsquash _ _ _) () _
  go (qind _ _ _ _ _ _ _) () _
  go (pdiscr _ _) () _

pres-ι-unf : ∀ {σ n} {Γ : Ctx n} {m q q′ A S Eh s h t T T′ G fam}
  → σ , Γ ⊨[ m ] s ∶ S
  → σ , Γ ⊨[ m ] lam q′ A (pair h t) ∶ pi q S (prod (wk Eh) (wk S))
  → σ ⊢[ spec ] nu (prod (wk Eh) (var zero)) ≈ T
  → σ ⊢[ spec ] T ≈ T′
  → unfStepOf T T′ ≡ ok (G , fam)
  → σ , Γ ⊨[ m ] pair (inst h s) (unf (inst t s) (lam q′ A (pair h t))) ∶ G
pres-ι-unf {m = m} {q′ = q′} Ds (conv (t-lam {q = q′} {A′ = A′} W cAnn rok ni Dbody) cpi) cU cT st
  with ≈-pi-inj cpi
... | refl , cA′ , cB with Dbody
... | conv (t-pair niH niT Dh Dt) cp with ≈-prod-inj (≈-trans cp cB)
... | cH , cTail =
  let Darg = ⊨-mode (≤ᵐ-modeFor q′ m) (conv-≈ Ds (≈-sym cA′))
      Dhead₀ = ⊨-inst ≤ᵐ-refl Dh Darg
      cHead = ≈-trans (≈-sub (instσ _) cH) (≈-≡ (inst-wk _ _))
      Dnext = conv-≈ (⊨-inst ≤ᵐ-refl Dt Darg)
                (≈-trans (≈-sub (instσ _) cTail) (≈-≡ (inst-wk _ _)))
      Dtail = conv (t-unf Dnext (conv (t-lam W cAnn rok ni Dbody) cpi)) ≈-refl
  in conv-≈ (conv (t-pair (inst-notIvl Darg niH) (λ ()) Dhead₀ Dtail) (≈-prod cHead ≈-refl))
       (stream-goal cU cT st)

pres-ι-unfG : ∀ {σ n} {Γ : Ctx n} {m q s S A h t T0 Eh G0 fam0 T T′ G fam}
  → σ , Γ ⊨[ m ] s ∶ S
  → σ ⊢[ spec ] A ≈ S
  → unfStepOf S T0 ≡ ok (G0 , fam0)
  → T0 ≡ nu (prod (wk Eh) (var zero))
  → σ , ext Γ q S ⊨[ m ] pair h t ∶ wk G0
  → σ ⊢[ spec ] T0 ≈ T
  → σ ⊢[ spec ] T ≈ T′
  → unfStepOf T T′ ≡ ok (G , fam)
  → σ , Γ ⊨[ m ] pair (inst h s) (unf (inst t s) (lam q A (pair h t))) ∶ G
pres-ι-unfG {m = m} {q = q} {S = S} {A = A} {Eh = Eh} Ds cA stG sh Dp cU cT st
  rewrite sh with stG | Dp
... | refl | conv (t-pair niH niT Dh Dt) cp =
  let Darg = ⊨-mode (≤ᵐ-modeFor q m) Ds
      Dhead₀ = ⊨-inst ≤ᵐ-refl Dh Darg
      cHead = ≈-trans (≈-sub (instσ _) (proj₁ (≈-prod-inj cp)))
                (≈-trans (≈-≡ (inst-wk (inst (wk Eh) S) _)) (≈-≡ (inst-wk Eh _)))
      Dnext = conv-≈ (⊨-inst ≤ᵐ-refl Dt Darg)
                (≈-trans (≈-sub (instσ _) (proj₂ (≈-prod-inj cp))) (≈-≡ (inst-wk S _)))
      Dtail = conv (t-unfG Dnext cA refl refl Dp) ≈-refl
  in conv-≈ (conv (t-pair (inst-notIvl Darg niH) (λ ()) Dhead₀ Dtail) (≈-prod cHead ≈-refl))
       (stream-goal cU cT st)

pres-ιp : ∀ {σ n} {Γ : Ctx n} {m s q A h t T T′ G fam}
  → WfSig σ
  → σ , Γ ⊨[ m ] unf s (lam q A (pair h t)) ∶ T
  → σ ⊢[ spec ] T ≈ T′
  → unfStepOf T T′ ≡ ok (G , fam)
  → σ , Γ ⊨[ m ] pair (inst h s) (unf (inst t s) (lam q A (pair h t))) ∶ G
pres-ιp wf (conv (t-unf Ds Df) cU) cT st = pres-ι-unf Ds Df cU cT st
pres-ιp wf (conv (t-unfG Ds cA stG sh Dp) cU) cT st = pres-ι-unfG Ds cA stG sh Dp cU cT st

-- Weakening is injective on conversion: instantiate the extra variable away.
≈-wk-inj : ∀ {σ m n} {A B : Tm n}
  → σ ⊢[ m ] wk A ≈ wk B → σ ⊢[ m ] A ≈ B
≈-wk-inj {A = A} {B = B} c =
  ≈-trans (≈-≡ (sym (inst-wk A ze)))
    (≈-trans (≈-sub (instσ ze) c) (≈-≡ (inst-wk B ze)))

≈-nu : ∀ {σ m n} {F F′ : Tm (suc n)}
  → σ ⊢[ m ] F ≈ F′ → σ ⊢[ m ] nu F ≈ nu F′
≈-nu (≈-step s) = ≈-step (⇛-nu s)
≈-nu ≈-refl = ≈-refl
≈-nu (≈-sym c) = ≈-sym (≈-nu c)
≈-nu (≈-trans c d) = ≈-trans (≈-nu c) (≈-nu d)

×2 : ∀ {A B : Set} {a c : A} {b d : B} → (a , b) ≡ (c , d) → (a ≡ c) × (b ≡ d)
×2 refl = refl , refl

false≢true : false ≡ true → ⊥
false≢true ()

-- applyFam instantiates a λ; appsFrom applies it. β makes them agree,
-- and on any other head they are the same recursion.
apps-apply : ∀ {σ m n} (t : Tm n) (is : List (Tm n))
  → σ ⊢[ m ] appsFrom t is ≈ applyFam t is
apps-apply t [] = ≈-refl
apps-apply (lam q A b) (i ∷ is) =
  ≈-trans (≈-appsFrom (≈-step (⇛-β (⇛-refl b) (⇛-refl i))) (≈L-refl is))
          (apps-apply (inst b i) is)
apps-apply (var x) (i ∷ is) = apps-apply (app (var x) i) is
apps-apply typ (i ∷ is) = apps-apply (app typ i) is
apps-apply (pi q A B) (i ∷ is) = apps-apply (app (pi q A B) i) is
apps-apply (app f a) (i ∷ is) = apps-apply (app (app f a) i) is
apps-apply nat (i ∷ is) = apps-apply (app nat i) is
apps-apply ze (i ∷ is) = apps-apply (app ze i) is
apps-apply (su t) (i ∷ is) = apps-apply (app (su t) i) is
apps-apply unit (i ∷ is) = apps-apply (app unit i) is
apps-apply one (i ∷ is) = apps-apply (app one i) is
apps-apply empty (i ∷ is) = apps-apply (app empty i) is
apps-apply (dty k) (i ∷ is) = apps-apply (app (dty k) i) is
apps-apply (ctor di ci) (i ∷ is) = apps-apply (app (ctor di ci) i) is
apps-apply (mData e P ars bs) (i ∷ is) = apps-apply (app (mData e P ars bs) i) is
apps-apply (mNat e P z s) (i ∷ is) = apps-apply (app (mNat e P z s) i) is
apps-apply (mEmp e P) (i ∷ is) = apps-apply (app (mEmp e P) i) is
apps-apply (mUnit e P u) (i ∷ is) = apps-apply (app (mUnit e P u) i) is
apps-apply (idt A a b) (i ∷ is) = apps-apply (app (idt A a b) i) is
apps-apply rfl (i ∷ is) = apps-apply (app rfl i) is
apps-apply (rwt e P t) (i ∷ is) = apps-apply (app (rwt e P t) i) is
apps-apply (def k) (i ∷ is) = apps-apply (app (def k) i) is
apps-apply (ann e A) (i ∷ is) = apps-apply (app (ann e A) i) is
apps-apply (prod A B) (i ∷ is) = apps-apply (app (prod A B) i) is
apps-apply (pair a b) (i ∷ is) = apps-apply (app (pair a b) i) is
apps-apply (letp e t) (i ∷ is) = apps-apply (app (letp e t) i) is
apps-apply (nu F) (i ∷ is) = apps-apply (app (nu F) i) is
apps-apply (unf s f) (i ∷ is) = apps-apply (app (unf s f) i) is
apps-apply (ucons s) (i ∷ is) = apps-apply (app (ucons s) i) is
apps-apply i64 (i ∷ is) = apps-apply (app i64 i) is
apps-apply f32ty (i ∷ is) = apps-apply (app f32ty i) is
apps-apply (tensor d s) (i ∷ is) = apps-apply (app (tensor d s) i) is
apps-apply (addi x y) (i ∷ is) = apps-apply (app (addi x y) i) is
apps-apply (muli x y) (i ∷ is) = apps-apply (app (muli x y) i) is
apps-apply (addt t u) (i ∷ is) = apps-apply (app (addt t u) i) is
apps-apply (toi64 t) (i ∷ is) = apps-apply (app (toi64 t) i) is
apps-apply (packi x y) (i ∷ is) = apps-apply (app (packi x y) i) is
apps-apply (word op ts) (i ∷ is) = apps-apply (app (word op ts) i) is
apps-apply (f32 op ts) (i ∷ is) = apps-apply (app (f32 op ts) i) is
apps-apply ivl (i ∷ is) = apps-apply (app ivl i) is
apps-apply i0 (i ∷ is) = apps-apply (app i0 i) is
apps-apply i1 (i ∷ is) = apps-apply (app i1 i) is
apps-apply (pathP A a b) (i ∷ is) = apps-apply (app (pathP A a b) i) is
apps-apply (plam t) (i ∷ is) = apps-apply (app (plam t) i) is
apps-apply (papp p r) (i ∷ is) = apps-apply (app (papp p r) i) is
apps-apply (coe r s A e) (i ∷ is) = apps-apply (app (coe r s A e) i) is
apps-apply (hcom r s A x u0 u1 c) (i ∷ is) = apps-apply (app (hcom r s A x u0 u1 c) i) is
apps-apply (trunc A) (i ∷ is) = apps-apply (app (trunc A) i) is
apps-apply (tinc a) (i ∷ is) = apps-apply (app (tinc a) i) is
apps-apply (tsquash x y r) (i ∷ is) = apps-apply (app (tsquash x y r) i) is
apps-apply (trec A B h f e) (i ∷ is) = apps-apply (app (trec A B h f e) i) is
apps-apply (quot A R) (i ∷ is) = apps-apply (app (quot A R) i) is
apps-apply (qcls a) (i ∷ is) = apps-apply (app (qcls a) i) is
apps-apply (qeq a b rel r) (i ∷ is) = apps-apply (app (qeq a b rel r) i) is
apps-apply (qsquash p q r) (i ∷ is) = apps-apply (app (qsquash p q r) i) is
apps-apply (qind A R B h f resp e) (i ∷ is) =
  apps-apply (app (qind A R B h f resp e) i) is
apps-apply (pdiscr b p) (i ∷ is) =
  apps-apply (app (pdiscr b p) i) is

head-nu : ∀ {n} {F : Tm (suc n)} → Head (nu F)
head-nu _ = refl

-- A ν-headed spine is not a λ, so β never fires on it.
spine-nu-one : ∀ {σ m n} {F : Tm (suc n)} {as e e′}
  → Spine (nu F) as e → σ ⊢[ m ] e ⇛ e′
  → ∃ λ F′ → ∃ λ as′
    → Spine (nu F′) as′ e′ × (σ ⊢[ m ] F ⇛ F′) × (σ ⊢[ m ] as ⇛L as′)
spine-nu-one sp-[] (⇛-nu d) = _ , [] , sp-[] , d , ⇛L-[]
spine-nu-one (sp-snoc ()) (⇛-β _ _)
spine-nu-one (sp-snoc sp) (⇛-app df da) with spine-nu-one sp df
... | F′ , as′ , sp′ , dF , das =
  F′ , as′ ++ (_ ∷ []) , sp-snoc sp′ , dF , ⇛L-++ das (⇛L-∷ da ⇛L-[])

spine-nu-star : ∀ {σ m n} {F : Tm (suc n)} {as e e′}
  → Spine (nu F) as e → σ ⊢[ m ] e ⇛* e′
  → ∃ λ F′ → ∃ λ as′
    → Spine (nu F′) as′ e′ × (σ ⊢[ m ] F ⇛* F′) × (σ ⊢[ m ] as ⇛L* as′)
spine-nu-star sp ⇛*-refl = _ , _ , sp , ⇛*-refl , ⇛L*-refl _
spine-nu-star sp (⇛*-step s r) with spine-nu-one sp s
... | F₁ , as₁ , sp₁ , dF , das with spine-nu-star sp₁ r
... | F′ , as′ , sp′ , rF , ras =
  F′ , as′ , sp′ , ⇛*-step dF rF , ⇛L-⇛L* das ras

-- unfStepOf on an application succeeds only for a ν of a λ applied to
-- at least one index, and the goal is that λ instantiated at the ν
-- and then at the indices. The seed is ignored.
fam-of : ∀ {n} {S f a G fam}
  → unfStepOf S (app f a) ≡ ok (G , fam)
  → ∃ λ (q : Qty) → ∃ λ (A : Tm (suc n)) → ∃ λ (b : Tm (suc (suc n))) →
     ∃ λ (is : List (Tm n)) →
     Spine (nu (lam q A b)) is (app f a)
     × (G ≡ applyFam (inst (lam q A b) (nu (lam q A b))) is)
fam-of {n = n} {S = S} {f = f} {a = a} {G = G} {fam = fam} eq = go f a [] refl eq
  where
  -- The index list is i ∷ is, so it is never empty: a bare ν is not an
  -- application, and unfFam only returns the family goal for a λ.
  go : ∀ h i is → app f a ≡ appsFrom h (i ∷ is)
    → unfSpine S (unspine-go h (i ∷ is)) ≡ ok (G , fam)
    → ∃ λ (q : Qty) → ∃ λ (A : Tm (suc n)) → ∃ λ (b : Tm (suc (suc n))) →
       ∃ λ (is′ : List (Tm n)) →
       Spine (nu (lam q A b)) is′ (app f a)
       × (G ≡ applyFam (inst (lam q A b) (nu (lam q A b))) is′)
  go (app f′ a′) i is eq eq′ = go f′ a′ (i ∷ is) eq eq′
  go (nu (lam q A b)) i is eq eq′ =
    let p = ×2 (ok-inj eq′) in
    q , A , b , (i ∷ is) ,
    subst (Spine (nu (lam q A b)) (i ∷ is)) (sym eq)
      (Spine-appsFrom (nu (lam q A b)) (i ∷ is)) ,
    sym (proj₁ p)
  go (nu (var _)) _ _ _ ()
  go (nu typ) _ _ _ ()
  go (nu (pi _ _ _)) _ _ _ ()
  go (nu (app _ _)) _ _ _ ()
  go (nu nat) _ _ _ ()
  go (nu ze) _ _ _ ()
  go (nu (su _)) _ _ _ ()
  go (nu unit) _ _ _ ()
  go (nu one) _ _ _ ()
  go (nu empty) _ _ _ ()
  go (nu (dty _)) _ _ _ ()
  go (nu (ctor _ _)) _ _ _ ()
  go (nu (mData _ _ ars _)) _ _ _ ()
  go (nu (mNat _ _ _ _)) _ _ _ ()
  go (nu (mEmp _ _)) _ _ _ ()
  go (nu (mUnit _ _ _)) _ _ _ ()
  go (nu (idt _ _ _)) _ _ _ ()
  go (nu rfl) _ _ _ ()
  go (nu (rwt _ _ _)) _ _ _ ()
  go (nu (def _)) _ _ _ ()
  go (nu (ann _ _)) _ _ _ ()
  go (nu (prod _ _)) _ _ _ ()
  go (nu (pair _ _)) _ _ _ ()
  go (nu (letp _ _)) _ _ _ ()
  go (nu (nu _)) _ _ _ ()
  go (nu (unf _ _)) _ _ _ ()
  go (nu (ucons _)) _ _ _ ()
  go (nu i64) _ _ _ ()
  go (nu f32ty) _ _ _ ()
  go (nu (tensor _ _)) _ _ _ ()
  go (nu (addi _ _)) _ _ _ ()
  go (nu (muli _ _)) _ _ _ ()
  go (nu (addt _ _)) _ _ _ ()
  go (nu (toi64 _)) _ _ _ ()
  go (nu (packi _ _)) _ _ _ ()
  go (nu (word _ _)) _ _ _ ()
  go (nu (f32 _ _)) _ _ _ ()
  go (nu ivl) _ _ _ ()
  go (nu i0) _ _ _ ()
  go (nu i1) _ _ _ ()
  go (nu (pathP _ _ _)) _ _ _ ()
  go (nu (plam _)) _ _ _ ()
  go (nu (papp _ _)) _ _ _ ()
  go (nu (coe _ _ _ _)) _ _ _ ()
  go (nu (hcom _ _ _ _ _ _ _)) _ _ _ ()
  go (nu (trunc _)) _ _ _ ()
  go (nu (tinc _)) _ _ _ ()
  go (nu (tsquash _ _ _)) _ _ _ ()
  go (nu (trec _ _ _ _ _)) _ _ _ ()
  go (nu (quot _ _)) _ _ _ ()
  go (nu (qcls _)) _ _ _ ()
  go (nu (qeq _ _ _ _)) _ _ _ ()
  go (nu (qsquash _ _ _)) _ _ _ ()
  go (nu (qind _ _ _ _ _ _ _)) _ _ _ ()
  go (nu (pdiscr _ _)) _ _ _ ()
  go (var _) _ _ _ ()
  go typ _ _ _ ()
  go (pi _ _ _) _ _ _ ()
  go (lam _ _ _) _ _ _ ()
  go nat _ _ _ ()
  go ze _ _ _ ()
  go (su _) _ _ _ ()
  go unit _ _ _ ()
  go one _ _ _ ()
  go empty _ _ _ ()
  go (dty _) _ _ _ ()
  go (ctor _ _) _ _ _ ()
  go (mData _ _ ars _) _ _ _ ()
  go (mNat _ _ _ _) _ _ _ ()
  go (mEmp _ _) _ _ _ ()
  go (mUnit _ _ _) _ _ _ ()
  go (idt _ _ _) _ _ _ ()
  go rfl _ _ _ ()
  go (rwt _ _ _) _ _ _ ()
  go (def _) _ _ _ ()
  go (ann _ _) _ _ _ ()
  go (prod _ _) _ _ _ ()
  go (pair _ _) _ _ _ ()
  go (letp _ _) _ _ _ ()
  go (unf _ _) _ _ _ ()
  go (ucons _) _ _ _ ()
  go i64 _ _ _ ()
  go f32ty _ _ _ ()
  go (tensor _ _) _ _ _ ()
  go (addi _ _) _ _ _ ()
  go (muli _ _) _ _ _ ()
  go (addt _ _) _ _ _ ()
  go (toi64 _) _ _ _ ()
  go (packi _ _) _ _ _ ()
  go (word _ _) _ _ _ ()
  go (f32 _ _) _ _ _ ()
  go ivl _ _ _ ()
  go i0 _ _ _ ()
  go i1 _ _ _ ()
  go (pathP _ _ _) _ _ _ ()
  go (plam _) _ _ _ ()
  go (papp _ _) _ _ _ ()
  go (coe _ _ _ _) _ _ _ ()
  go (hcom _ _ _ _ _ _ _) _ _ _ ()
  go (trunc _) _ _ _ ()
  go (tinc _) _ _ _ ()
  go (tsquash _ _ _) _ _ _ ()
  go (trec _ _ _ _ _) _ _ _ ()
  go (quot _ _) _ _ _ ()
  go (qcls _) _ _ _ ()
  go (qeq _ _ _ _) _ _ _ ()
  go (qsquash _ _ _) _ _ _ ()
  go (qind _ _ _ _ _ _ _) _ _ _ ()
  go (pdiscr _ _) _ _ _ ()

-- Two ν spines that join have the same instantiated family goal.
-- The λ lives under the ν binder: its domain is a term one level up.
fam-join : ∀ {σ n q q′} {A : Tm (suc n)} {b : Tm (suc (suc n))}
    {A′ : Tm (suc n)} {b′ : Tm (suc (suc n))}
    {is is′ : List (Tm n)} {f a f′ a′ : Tm n}
  → Spine (nu (lam q A b)) is (app f a)
  → Spine (nu (lam q′ A′ b′)) is′ (app f′ a′)
  → σ ⊢[ spec ] app f a ≈ app f′ a′
  → σ ⊢[ spec ]
      applyFam (inst (lam q A b) (nu (lam q A b))) is
    ≈ applyFam (inst (lam q′ A′ b′) (nu (lam q′ A′ b′))) is′
fam-join {σ = σ} {q = q} {q′ = q′} {A = A} {b = b} {A′ = A′} {b′ = b′}
    {is = is} {is′ = is′} {f = f} {a = a} {f′ = f′} {a′ = a′} sp sp′ c =
  go (≈→join c)
  where
  F  = lam q A b
  F0 = lam q′ A′ b′
  goal = σ ⊢[ spec ] applyFam (inst F (nu F)) is ≈ applyFam (inst F0 (nu F0)) is′
  go : (∃ λ v → (σ ⊢[ spec ] app f a ⇛* v) × (σ ⊢[ spec ] app f′ a′ ⇛* v)) → goal
  go (v , tv , uv) = close (spine-nu-star sp tv) (spine-nu-star sp′ uv)
    where
    close :
      (∃ λ G1 → ∃ λ i1 →
         Spine (nu G1) i1 v × (σ ⊢[ spec ] F ⇛* G1) × (σ ⊢[ spec ] is ⇛L* i1))
      → (∃ λ G2 → ∃ λ i2 →
         Spine (nu G2) i2 v × (σ ⊢[ spec ] F0 ⇛* G2) × (σ ⊢[ spec ] is′ ⇛L* i2))
      → goal
    close (_ , _ , spv , rF , ris) (_ , _ , spv′ , rF′ , ris′) =
      done (Spine-unique head-nu head-nu spv spv′) rF rF′ ris ris′
      where
      done : ∀ {G1 i1 G2 i2}
        → (nu G1 ≡ nu G2) × (i1 ≡ i2)
        → σ ⊢[ spec ] F ⇛* G1 → σ ⊢[ spec ] F0 ⇛* G2
        → σ ⊢[ spec ] is ⇛L* i1 → σ ⊢[ spec ] is′ ⇛L* i2
        → goal
      done (refl , refl) rF rF′ ris ris′ =
        ≈-trans (≈-sym (apps-apply (inst F (nu F)) is))
          (≈-trans
            (≈-appsFrom (≈-inst₂ (join→≈ rF rF′) (≈-nu (join→≈ rF rF′)))
                        (join→≈L ris ris′))
            (apps-apply (inst F0 (nu F0)) is′))

-- The two fam-of results are matched here, at a fixed context level,
-- and handed to fam-join.
fam-apps : ∀ {σ n S} {f a : Tm n} {G0 : Tm n} {T f′ a′ G fam}
  → unfStepOf S (app f a) ≡ ok (G0 , true)
  → σ ⊢[ spec ] app f a ≈ app f′ a′
  → unfStepOf T (app f′ a′) ≡ ok (G , fam)
  → σ ⊢[ spec ] G0 ≈ G
fam-apps {σ = σ} {n = n} st0 c st with fam-of st0
... | q , A , b , is , sp , refl with fam-of st
... | q′ , A′ , b′ , is′ , sp′ , refl =
  fam-join {σ = σ} {n = n} {q = q} {q′ = q′} {A = A} {b = b}
    {A′ = A′} {b′ = b′} {is = is} {is′ = is′} sp sp′ c

-- Two successful family steps at convertible types have convertible
-- goals. unfFam does not read the seed, and a ν spine reduces only in
-- its body and its indices.
fam-goal : ∀ {σ n} {S T0 G0 T T′ G fam}
  → unfStepOf S T0 ≡ ok (G0 , true)
  → σ ⊢[ spec ] T0 ≈ T
  → σ ⊢[ spec ] T ≈ T′
  → unfStepOf T T′ ≡ ok (G , fam)
  → σ ⊢[ spec ] G0 ≈ G
fam-goal {σ = σ} {n = n} {S = S} {T0 = app f a} {G0 = G0} {T = T}
    {T′ = app f′ a′} {G = G} {fam = fam} st0 cS c st =
  fam-apps {σ = σ} {n = n} {S = S} {f = f} {a = a} {G0 = G0} {T = T}
    {f′ = f′} {a′ = a′} {G = G} {fam = fam} st0 (≈-trans cS c) st
fam-goal {T0 = app _ _} {T′ = nu _} st0 cS c _ =
  ⊥-elim (nu-app-body st0 (≈-sym (≈-trans cS c)))
fam-goal {T0 = app _ _} {T′ = var _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = typ} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = pi _ _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = lam _ _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = nat} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = ze} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = su _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = unit} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = one} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = empty} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = dty _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = ctor _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = mData _ _ ars _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = mNat _ _ _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = mEmp _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = mUnit _ _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = idt _ _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = rfl} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = rwt _ _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = def _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = ann _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = prod _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = pair _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = letp _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = unf _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = ucons _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = i64} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = f32ty} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = tensor _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = addi _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = muli _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = addt _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = toi64 _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = packi _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = word _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = f32 _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = ivl} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = i0} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = i1} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = pathP _ _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = plam _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = papp _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = coe _ _ _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = hcom _ _ _ _ _ _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = trunc _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = tinc _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = tsquash _ _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = trec _ _ _ _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = quot _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = qcls _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = qeq _ _ _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = qsquash _ _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = qind _ _ _ _ _ _ _} _ _ _ ()
fam-goal {T0 = app _ _} {T′ = pdiscr _ _} _ _ _ ()
fam-goal {T0 = nu _} st0 _ _ _ = ⊥-elim (false≢true (proj₂ (×2 (ok-inj st0))))
fam-goal {T0 = var _} ()
fam-goal {T0 = typ} ()
fam-goal {T0 = pi _ _ _} ()
fam-goal {T0 = lam _ _ _} ()
fam-goal {T0 = nat} ()
fam-goal {T0 = ze} ()
fam-goal {T0 = su _} ()
fam-goal {T0 = unit} ()
fam-goal {T0 = one} ()
fam-goal {T0 = empty} ()
fam-goal {T0 = dty _} ()
fam-goal {T0 = ctor _ _} ()
fam-goal {T0 = mData _ _ ars _} ()
fam-goal {T0 = mNat _ _ _ _} ()
fam-goal {T0 = mEmp _ _} ()
fam-goal {T0 = mUnit _ _ _} ()
fam-goal {T0 = idt _ _ _} ()
fam-goal {T0 = rfl} ()
fam-goal {T0 = rwt _ _ _} ()
fam-goal {T0 = def _} ()
fam-goal {T0 = ann _ _} ()
fam-goal {T0 = prod _ _} ()
fam-goal {T0 = pair _ _} ()
fam-goal {T0 = letp _ _} ()
fam-goal {T0 = unf _ _} ()
fam-goal {T0 = ucons _} ()
fam-goal {T0 = i64} ()
fam-goal {T0 = f32ty} ()
fam-goal {T0 = tensor _ _} ()
fam-goal {T0 = addi _ _} ()
fam-goal {T0 = muli _ _} ()
fam-goal {T0 = addt _ _} ()
fam-goal {T0 = toi64 _} ()
fam-goal {T0 = packi _ _} ()
fam-goal {T0 = word _ _} ()
fam-goal {T0 = f32 _ _} ()
fam-goal {T0 = ivl} ()
fam-goal {T0 = i0} ()
fam-goal {T0 = i1} ()
fam-goal {T0 = pathP _ _ _} ()
fam-goal {T0 = plam _} ()
fam-goal {T0 = papp _ _} ()
fam-goal {T0 = coe _ _ _ _} ()
fam-goal {T0 = hcom _ _ _ _ _ _ _} ()
fam-goal {T0 = trunc _} ()
fam-goal {T0 = tinc _} ()
fam-goal {T0 = tsquash _ _ _} ()
fam-goal {T0 = trec _ _ _ _ _} ()
fam-goal {T0 = quot _ _} ()
fam-goal {T0 = qcls _} ()
fam-goal {T0 = qeq _ _ _ _} ()
fam-goal {T0 = qsquash _ _ _} ()
fam-goal {T0 = qind _ _ _ _ _ _ _} ()
fam-goal {T0 = pdiscr _ _} ()

-- uncons of a family unfold reads the pair. The components are already
-- the head obligation and the tail proof, so the reduct is that pair.
pres-ιr : ∀ {σ n} {Γ : Ctx n} {m q s S A h t T0 G0 T T′ G fam}
  → σ , Γ ⊨[ m ] s ∶ S
  → σ ⊢[ spec ] A ≈ S
  → unfStepOf S T0 ≡ ok (G0 , true)
  → σ , ext Γ q S ⊨[ m ] pair h t ∶ wk G0
  → σ ⊢[ spec ] T0 ≈ T
  → σ ⊢[ spec ] T ≈ T′
  → unfStepOf T T′ ≡ ok (G , fam)
  → σ , Γ ⊨[ m ] pair (inst h s) (inst t s) ∶ G
pres-ιr {m = m} {q = q} {G0 = G0} Ds _ stG Dp cS c st with Dp
... | conv (t-pair niH niT Dh Dt) cp =
  let Darg = ⊨-mode (≤ᵐ-modeFor q m) Ds
      Dread = conv-≈ (conv (t-pair (inst-notIvl Darg niH) (inst-notIvl Darg niT)
                             (⊨-inst ≤ᵐ-refl Dh Darg) (⊨-inst ≤ᵐ-refl Dt Darg)) ≈-refl)
                (≈-trans (≈-sub (instσ _) cp) (≈-≡ (inst-wk G0 _)))
  in conv-≈ Dread (fam-goal stG cS c st)

pres-ι0 : ∀ {σ n} {Γ : Ctx n} {m a b q A T T′ G fam}
  → WfSig σ
  → σ , Γ ⊨[ m ] unf (pair a b) (lam q A (var zero)) ∶ T
  → σ ⊢[ spec ] T ≈ T′
  → unfStepOf T T′ ≡ ok (G , fam)
  → σ , Γ ⊨[ m ] pair a (unf b (lam q A (var zero))) ∶ G
pres-ι0 {σ = σ} {m = m} {q = q} {G = G} wf (conv (t-unf {S = S} {A = Eh} Ds Df) cU) cT st =
  body Df Ds
  where
  body : σ , _ ⊨[ m ] lam q _ (var zero) ∶ pi _ S (prod (wk Eh) (wk S))
    → σ , _ ⊨[ m ] pair _ _ ∶ S
    → σ , _ ⊨[ m ] pair _ (unf _ (lam q _ (var zero))) ∶ G
  body (conv (t-lam _ _ _ _ (conv (t-var _) cB)) cpi) (conv (t-pair niA niB Da Db) cp)
    with ≈-pi-inj cpi
  ... | refl , cDom , cCod =
    let cS = ≈-wk-inj (≈-trans (≈-sym (≈-ren suc cDom)) (≈-trans cB cCod))
        cEh , cTail = ≈-prod-inj (≈-trans cp cS)
        Dseed = conv-≈ Db cTail
        Dtail = conv (t-unf Dseed Df) ≈-refl
    in conv-≈ (conv (t-pair niA (λ ()) Da Dtail) (≈-prod cEh ≈-refl)) (stream-goal cU cT st)

-- The step may be taken in any mode m′: δ is justified by the typing's
-- allowedDef, not the step's.
pres : ∀ {σ n} {Γ : Ctx n} {m m′ e e′ A}
  → WfSig σ
  → σ , Γ ⊨[ m ] e ∶ A → σ ⊢[ m′ ] e ⟶ e′ → σ , Γ ⊨[ m ] e′ ∶ A
pres⁰ : ∀ {σ n} {Γ : Ctx n} {m m′ e e′ A}
  → WfSig σ
  → σ , Γ ⊨⁰[ m ] e ∶ A → σ ⊢[ m′ ] e ⟶ e′ → σ , Γ ⊨[ m ] e′ ∶ A

pres wf (conv D c) s = conv-≈ (pres⁰ wf D s) c

-- A step is a conversion (in spec mode, where every def unfolds).
step-≈ : ∀ {σ m n} {e e′ : Tm n} → σ ⊢[ m ] e ⟶ e′ → σ ⊢[ spec ] e′ ≈ e
step-≈ s = ≈-sym (≈-mode ≤ᵐ-spec-top (⟶→≈ s))

-- δ
pres⁰ wf (t-def {d = d} lk al) (δ lk′ _) with ok-inj (trans (sym lk) lk′)
... | refl = ⊨-mode (allowedDef→≤ᵐ (Def.dmode d) _ al) (closed-⊨ (wf _ _ lk))
-- β
pres⁰ wf (t-app-aff (conv (t-lam W c rok _ Dt) cpi) Da) β with ≈-pi-inj cpi
... | refl , cA , cB =
  conv-≈ (⊨-inst ≤ᵐ-refl Dt (conv-≈ Da (≈-sym cA))) (≈-sub _ cB)
pres⁰ wf (t-app-era (conv (t-lam W c rok _ Dt) cpi) Da) β with ≈-pi-inj cpi
... | refl , cA , cB =
  conv-≈ (⊨-inst ≤ᵐ-refl Dt (conv-≈ Da (≈-sym cA))) (≈-sub _ cB)
pres⁰ wf (t-app-reuse (conv (t-lam W c rok _ Dt) cpi) isd Da) β with ≈-pi-inj cpi
... | refl , cA , cB =
  conv-≈ (⊨-inst ≤ᵐ-refl Dt (conv-≈ Da (≈-sym cA))) (≈-sub _ cB)
-- congruence in the function
pres⁰ wf (t-app-aff Df Da) (app-f s) = conv (t-app-aff (pres wf Df s) Da) ≈-refl
pres⁰ wf (t-app-era Df Da) (app-f s) = conv (t-app-era (pres wf Df s) Da) ≈-refl
pres⁰ wf (t-app-reuse Df isd Da) (app-f s) =
  conv (t-app-reuse (pres wf Df s) isd Da) ≈-refl
-- ι
pres⁰ wf (t-mNat De W Dz Ds) ιz = Dz
pres⁰ wf (t-mNat {m = m} {q = q} {P = P} (conv (t-su Du) _) W Dz Ds) (ιs {u = u}) =
  conv-≈ (⊨-inst ≤ᵐ-refl Ds (⊨-mode (≤ᵐ-modeFor q m) Du)) (≈-≡ (inst-motSuc P u))
pres⁰ wf (t-mNat {P = P} De W Dz Ds) (mNat-e s) =
  conv (t-mNat (pres wf De s) W Dz Ds) (≈-inst P (step-≈ s))
pres⁰ wf (t-mUnit De W Du) ιtt = Du
pres⁰ wf (t-mUnit {P = P} De W Du) (mUnit-e s) =
  conv (t-mUnit (pres wf De s) W Du) (≈-inst P (step-≈ s))
pres⁰ wf (t-mEmp {P = P} De W) (mEmp-e s) =
  conv (t-mEmp (pres wf De s) W) (≈-inst P (step-≈ s))
pres⁰ wf (t-rwt {P = P} (conv (t-rfl cab) cid) W Dt) ιrfl with ≈-idt-inj cid
... | _ , cal , cbr =
  conv-≈ Dt (≈-inst P (≈-trans (≈-sym cbr) (≈-trans (≈-sym cab) cal)))
pres⁰ wf (t-rwt Deq W Dt) (rwt-e s) =
  conv (t-rwt (pres wf Deq s) W Dt) ≈-refl
-- data
pres⁰ wf (t-ctor sp _) s = ⊥-elim (Spine-no-step dh-ctor sp s)
pres⁰ wf (t-mData De lk ars≡ lps lis M Bs) (ι-data sp lkb) = pres-ιdata sp lkb De lk lps Bs
pres⁰ wf (t-mData {is = is} {P = P} De lk ars≡ lps lis M Bs) (mData-e s) =
  conv (t-mData (pres wf De s) lk ars≡ lps lis M Bs) (≈-motApp P (≈L-refl is) (step-≈ s))
-- ann
pres⁰ wf (t-ann W D) ann-e = D
-- let (a, b) = (a₀, b₀) in t
pres⁰ {Γ = Γ} wf (t-letp {t = t} {A = A} {C = C} (conv (t-pair {a = a} {b} _ _ Da Db) cp) Dt) ι-letp
  with ≈-prod-inj cp
... | cA , cB =
  ⊨-≡ (inst-wk C a)
    (⊨-inst ≤ᵐ-refl
      (⊨-≡ (inst-wk (wk C) (wk b))
        (⊨-inst ≤ᵐ-refl Dt
          (⊨-ren (Ren-wk Γ affine A) (conv-≈ Db cB))))
      (conv-≈ Da cA))
pres⁰ wf (t-letp De Dt) (letp-e s) = conv (t-letp (pres wf De s) Dt) ≈-refl
-- rigid forms do not step
pres⁰ wf (t-var _) ()
pres⁰ wf t-ze ()
pres⁰ wf (t-su _) ()
pres⁰ wf t-one ()
pres⁰ wf t-nat ()
pres⁰ wf t-unit ()
pres⁰ wf t-empty ()
pres⁰ wf (t-pi _ _) ()
pres⁰ wf (t-lam _ _ _ _ _) ()
pres⁰ wf (t-idt _ _ _) ()
pres⁰ wf (t-rfl _) ()
pres⁰ wf (t-dty _) ()
pres⁰ wf (t-prod _ _) ()
pres⁰ wf (t-pair _ _ _ _) ()
pres⁰ wf (t-nu _) ()
pres⁰ wf t-f32ty ()
pres⁰ wf t-wbool ()
pres⁰ wf (t-f32 _) ()
pres⁰ wf t-i0 ()
pres⁰ wf t-i1 ()
pres⁰ wf (t-pathP _ _ _) ()
pres⁰ wf (t-plam _ _ _) ()
pres⁰ wf (t-papp (conv (t-plam Dt _ _) cp) Dr) pβ with ≈-pathP-inj cp
... | cA , _ , _ = conv-≈ (⊨-inst ≤ᵐ-refl Dt Dr) (≈-sub _ cA)
pres⁰ wf (t-papp Dp Dr) (papp-p s) = conv (t-papp (pres wf Dp s) Dr) ≈-refl
pres⁰ wf (t-coe _ _ _ _ De) ι-coe00 = De
pres⁰ wf (t-coe _ _ _ _ De) ι-coe11 = De
pres⁰ wf (t-coe _ _ _ _ De) (ι-coe-base _ cb-nat) = De
pres⁰ wf (t-coe _ _ _ _ De) (ι-coe-base _ cb-unit) = De
pres⁰ wf (t-coe _ _ _ _ De) (ι-coe-base _ cb-empty) = De
pres⁰ wf (t-coe _ _ _ _ De) (ι-coe-base _ cb-f32ty) = De
pres⁰ wf (t-coe _ _ _ _ De) (ι-coe-base _ cb-wbool) = De
pres⁰ wf (t-coe _ _ _ _ De) (ι-coe-base _ cb-dty) = De
pres⁰ wf (t-coe {A = A} kanA Dr Ds DA De) (coe-r st) =
  conv (t-coe kanA (pres wf Dr st) Ds DA (conv-≈ De (≈-sym (≈-inst A (step-≈ st))))) ≈-refl
pres⁰ wf (t-coe {A = A} kanA Dr Ds DA De) (coe-s0 st) =
  conv (t-coe kanA Dr (pres wf Ds st) DA De) (≈-inst A (step-≈ st))
pres⁰ wf (t-coe {A = A} kanA Dr Ds DA De) (coe-s1 st) =
  conv (t-coe kanA Dr (pres wf Ds st) DA De) (≈-inst A (step-≈ st))
pres⁰ {σ = σ} {Γ = Γ} wf (t-coe {m = m} {r = r} {s = s} (kan⊨-prod kB kC) Dr Ds DA De) (ι-coe-prod _) =
  pres-coe-prod kB kC Dr Ds DA De
  where
  prod-inv : ∀ {Δ B C T} → σ , Δ ⊨[ spec ] prod B C ∶ T
    → (σ , Δ ⊨[ spec ] B ∶ typ) × (σ , Δ ⊨[ spec ] C ∶ typ)
  prod-inv (conv (t-prod DB DC) _) = DB , DC
  prod-inv (conv (t-ctor () _) _)

  fst-⊨ : ∀ {X Y e₀} → σ , Γ ⊨[ m ] e₀ ∶ prod X Y → σ , Γ ⊨[ m ] fstTm e₀ ∶ X
  fst-⊨ {X} {Y} De₀ =
    conv (t-letp De₀ (conv (t-var (varOk-modeFor affine m)) ≈-refl)) ≈-refl

  snd-⊨ : ∀ {X Y e₀} → σ , Γ ⊨[ m ] e₀ ∶ prod X Y → σ , Γ ⊨[ m ] sndTm e₀ ∶ Y
  snd-⊨ {X} {Y} De₀ =
    conv (t-letp De₀ (conv (t-var (varOk-modeFor affine m)) ≈-refl)) ≈-refl

  pres-coe-prod : ∀ {B C} → σ , ext Γ reuse ivl ⊨[ m ] B kan → σ , ext Γ reuse ivl ⊨[ m ] C kan
    → σ , Γ ⊨[ m ] r ∶ ivl → σ , Γ ⊨[ m ] s ∶ ivl
    → σ , ext Γ reuse ivl ⊨[ spec ] prod B C ∶ typ
    → σ , Γ ⊨[ m ] _ ∶ prod (inst B r) (inst C r)
    → σ , Γ ⊨[ m ] pair (coe r s B (fstTm _)) (coe r s C (sndTm _)) ∶ prod (inst B s) (inst C s)
  pres-coe-prod {B} {C} kB′ kC′ Dr′ Ds′ DA′ De′ with prod-inv DA′
  ... | DB , DC =
    let Ds-sp = ⊨-mode ≤ᵐ-spec-top Ds′
        DBs   = ⊨-inst ≤ᵐ-spec-top DB Ds-sp
        DCs   = ⊨-inst ≤ᵐ-spec-top DC Ds-sp
        niB   = λ eq → no-⊨-ivl (subst (λ z → σ , Γ ⊨[ spec ] z ∶ typ) eq DBs)
        niC   = λ eq → no-⊨-ivl (subst (λ z → σ , Γ ⊨[ spec ] z ∶ typ) eq DCs)
        D1    = conv (t-coe kB′ Dr′ Ds′ DB (fst-⊨ De′)) ≈-refl
        D2    = conv (t-coe kC′ Dr′ Ds′ DC (snd-⊨ De′)) ≈-refl
    in conv (t-pair niB niC D1 D2) ≈-refl
pres⁰ {σ = σ} {Γ = Γ} wf (t-coe {m = m} {r = r} {s = s} (kan⊨-pi {q = q} ne rok kB kC) Dr Ds DA Df) (ι-coe-pi opp) =
  pres-coe-pi opp ne rok kB kC Dr Ds DA Df
  where
  pi-inv : ∀ {Δ q₀ B₀ C₀ T} → σ , Δ ⊨[ spec ] pi q₀ B₀ C₀ ∶ T
    → (σ , Δ ⊨ B₀ wf) × (σ , ext Δ q₀ B₀ ⊨[ spec ] C₀ ∶ typ)
  pi-inv (conv (t-pi WB DC) _) = WB , DC
  pi-inv (conv (t-ctor () _) _)

  Kan-wf→typ : ∀ {ℓ} {Δ : Ctx ℓ} {m₀} {T : Tm ℓ} → σ , Δ ⊨[ m₀ ] T kan → σ , Δ ⊨ T wf → σ , Δ ⊨[ spec ] T ∶ typ
  Kan-wf→typ (kan⊨-base cb) wf-typ with cb
  ... | ()
  Kan-wf→typ _ (wf-el D) = D
  Kan-wf→typ (kan⊨-pi _ _ _ k₂) (wf-pi W₁ W₂) = conv (t-pi W₁ (Kan-wf→typ k₂ W₂)) ≈-refl

  ≤ᵐ-field : ∀ q₀ m₀ → m₀ ≤ᵐ fieldMode q₀ m₀
  ≤ᵐ-field erased _ = ≤ᵐ-spec-top
  ≤ᵐ-field affine _ = ≤ᵐ-refl
  ≤ᵐ-field reuse  _ = ≤ᵐ-refl

  varOk-field : ∀ q₀ m₀ → VarOk (fieldMode q₀ m₀) q₀
  varOk-field erased _    = v-spec
  varOk-field affine run  = v-run (λ ())
  varOk-field affine evid = v-evid (λ ())
  varOk-field affine spec = v-spec
  varOk-field reuse  run  = v-run (λ ())
  varOk-field reuse  evid = v-evid (λ ())
  varOk-field reuse  spec = v-spec

  varOk-ne : ∀ q₀ m₀ → (q₀ ≡ erased → ⊥) → VarOk m₀ q₀
  varOk-ne _ spec _   = v-spec
  varOk-ne _ run  ne₀ = v-run ne₀
  varOk-ne _ evid ne₀ = v-evid ne₀

  sub-coeDom-wk : ∀ {ℓ} (xᵢ : Tm (suc (suc ℓ))) (B₀ : Tm (suc ℓ))
    → sub (coeDomσ xᵢ) (wk B₀) ≡ wk₁ B₀
  sub-coeDom-wk xᵢ B₀ =
    trans (sub-ren (coeDomσ xᵢ) suc B₀)
      (trans (sub-ext h B₀) (sym (ren-is-sub (lift suc) B₀)))
    where
      h : (λ z → coeDomσ xᵢ (suc z)) ≗ (λ z → var (lift suc z))
      h zero    = refl
      h (suc _) = refl

  sub-coeDom-wk₂ : ∀ {ℓ} (xᵢ : Tm (suc (suc ℓ))) (T : Tm ℓ)
    → sub (coeDomσ xᵢ) (wk (wk T)) ≡ wk (wk T)
  sub-coeDom-wk₂ xᵢ T =
    trans (sub-ren (coeDomσ xᵢ) suc (wk T))
      (trans (sub-ren (λ z → coeDomσ xᵢ (suc z)) suc T)
        (sym (trans (ren-ren suc suc T) (ren-is-sub (λ z → suc (suc z)) T))))

  coe-refl-step : ∀ {ℓ} {r₀ s₀ : Tm ℓ} → OppEnd r₀ s₀
    → ∀ {A₀ : Tm (suc (suc ℓ))} {v : Tm (suc ℓ)}
    → σ ⊢[ spec ] coe (wk s₀) (wk s₀) A₀ v ≈ v
  coe-refl-step opp-01 = ≈-step (⇛-coe11 (⇛-refl _))
  coe-refl-step opp-10 = ≈-step (⇛-coe00 (⇛-refl _))

  sDom-coe : ∀ (B : Tm (suc _))
    → σ , ext (ext Γ q (inst B s)) reuse ivl ⊨[ m ] coeFillDom s B ∶ wk₁ B
    → Subst σ m (coeDomσ (coeFillDom s B)) (ext (ext Γ reuse ivl) q B) (ext (ext Γ q (inst B s)) reuse ivl)
  sDom-coe B Dxᵢ zero =
    ⊨-mode (≤ᵐ-modeFor q m) (⊨-≡ (sym (sub-coeDom-wk (coeFillDom s B) B)) Dxᵢ)
  sDom-coe B _ (suc zero) = conv (t-var (varOk-modeFor reuse m)) ≈-refl
  sDom-coe B _ (suc (suc v))
    rewrite qty-ext-suc (ext Γ reuse ivl) q B (suc v)
          | typ-ext-suc (ext Γ reuse ivl) q B (suc v)
          | qty-ext-suc Γ reuse ivl v
          | typ-ext-suc Γ reuse ivl v
          | sub-coeDom-wk₂ (coeFillDom s B) (typOf Γ v) =
    conv
      (t-var
        (subst (VarOk (modeFor (qtyOf Γ v) m))
          (sym (trans (qty-ext-suc (ext Γ q (inst B s)) reuse ivl (suc v))
                      (qty-ext-suc Γ q (inst B s) v)))
          (varOk-modeFor (qtyOf Γ v) m)))
      (≈-≡ (trans (typ-ext-suc (ext Γ q (inst B s)) reuse ivl (suc v))
             (cong wk (typ-ext-suc Γ q (inst B s) v))))

  pres-coe-pi : ∀ {B C f} → OppEnd r s → (q ≡ erased → ⊥) → CopyOk σ q B
    → σ , ext Γ reuse ivl ⊨[ m ] B kan
    → σ , ext (ext Γ reuse ivl) q B ⊨[ m ] C kan
    → σ , Γ ⊨[ m ] r ∶ ivl → σ , Γ ⊨[ m ] s ∶ ivl
    → σ , ext Γ reuse ivl ⊨[ spec ] pi q B C ∶ typ
    → σ , Γ ⊨[ m ] f ∶ pi q (inst B r) (sub (lifts (instσ r)) C)
    → σ , Γ ⊨[ m ] coePi r s q B C f ∶ pi q (inst B s) (sub (lifts (instσ s)) C)
  pres-coe-pi {B} {C} {f} opp′ ne′ rok′ kB′ kC′ Dr′ Ds′ DA′ Df′ with pi-inv DA′
  ... | WB , DC =
    let Ds-sp  = ⊨-mode ≤ᵐ-spec-top Ds′
        WBs    = wf-sub (Subst-inst reuse ivl Ds-sp) WB
        DCs    = ⊨-sub ≤ᵐ-spec-top (Subst-lifts (Subst-inst reuse ivl Ds-sp) q B) DC
        niCs   = λ eq → no-⊨-ivl (subst (λ z → σ , _ ⊨[ spec ] z ∶ typ) eq DCs)
        DB     = Kan-wf→typ kB′ WB
        Γ₁     = ext Γ q (inst B s)
        rw₁    = Ren-wk Γ q (inst B s)
        rw₁L   = Ren-lift {Γ = Γ} {Δ = Γ₁} rw₁ reuse ivl
        Dr₁    = ⊨-ren rw₁ Dr′
        Ds₁    = ⊨-ren rw₁ Ds′
        DB₁    = ⊨-ren rw₁L DB
        Df₁    = ⊨-ren rw₁ Df′
        lmf    = ≤ᵐ-field q m
        Dx     = conv (t-var (varOk-field q m)) (≈-≡ (sym (inst-wk₁ B s)))
        Dx₀⁰   = t-coe (kan⊨-ren rw₁L (kan⊨-mode lmf kB′))
                   (⊨-mode lmf Ds₁) (⊨-mode lmf Dr₁) DB₁ Dx
        Dx₀    = ⊨-≡ (inst-wk₁ B r) (conv Dx₀⁰ ≈-refl)
        rok-r₁ = CopyOk-ren suc q (CopyOk-sub (instσ r) q rok′)
        Dapp   = app-q q Df₁ rok-r₁ Dx₀
        Dapp′  = ⊨-≡ (sym (inst-coeCod s r B C)) Dapp
        Γ₂     = ext Γ₁ reuse ivl
        rw₂    = Ren-wk Γ₁ reuse ivl
        rw₂L   = Ren-lift {Γ = Γ₁} {Δ = Γ₂} rw₂ reuse ivl
        DB₂    = ⊨-ren rw₂L DB₁
        Ds₂-m  = ⊨-ren rw₂ Ds₁
        Di₂-m  = conv (t-var (varOk-modeFor reuse m)) ≈-refl
        Dx₂-m  = conv (t-var (varOk-ne q m ne′))
                   (≈-≡ (sym (trans (inst-wk₁ (wk₁ B) (wk s)) (cong wk (inst-wk₁ B s)))))
        kB₂-m  = kan⊨-ren {Γ = Γ₂} {Δ = ext Γ₂ reuse ivl} rw₂L
                   (kan⊨-ren {Γ = ext Γ reuse ivl} {Δ = Γ₂} rw₁L kB′)
        Dxᵢ    = ⊨-≡ (inst-wk₁-var0 (wk₁ B))
                   (conv (t-coe kB₂-m Ds₂-m Di₂-m DB₂ Dx₂-m) ≈-refl)
        DCod   = ⊨-sub ≤ᵐ-spec-top (sDom-coe B Dxᵢ) DC
        kCod   = kan⊨-sub ≤ᵐ-refl (sDom-coe B Dxᵢ) kC′
        Dbody₀ = conv (t-coe kCod Dr₁ Ds₁ DCod Dapp′) ≈-refl
        cEnd   = ≈-trans (≈-≡ (inst-coeCod s s B C))
                   (≈-trans (≈-inst (wk₁ (sub (lifts (instσ s)) C)) (coe-refl-step opp′))
                            (≈-≡ (inst-wk₁-var0 (sub (lifts (instσ s)) C))))
        Dbody  = conv-≈ Dbody₀ cEnd
    in conv (t-lam WBs ≈-refl (CopyOk-sub (instσ s) q rok′) niCs Dbody) ≈-refl
pres⁰ {σ = σ} {Γ = Γ} wf (t-coe {m = m} {r = r} {s = s} (kan⊨-pathP kB Da0 Da1) Dr Ds DA Dp) (ι-coe-pathP _) =
  pres-coe-pathP kB Da0 Da1 Dr Ds DA Dp
  where
  pathP-inv : ∀ {Δ B₀ u₀ v₀ T} → σ , Δ ⊨[ spec ] pathP B₀ u₀ v₀ ∶ T
    → σ , ext Δ reuse ivl ⊨[ spec ] B₀ ∶ typ
  pathP-inv (conv (t-pathP DB _ _) _) = DB
  pathP-inv (conv (t-ctor () _) _)

  ren-swap-wk₂ : ∀ {ℓ} (T : Tm ℓ) → wk (wk (wk T)) ≡ ren coePathSwap (wk (wk T))
  ren-swap-wk₂ T =
    trans (ren-ren suc suc (wk T))
      (trans (ren-ren (λ x → suc (suc x)) suc T)
        (sym (trans (ren-ren coePathSwap suc (wk T))
                    (ren-ren (λ x → coePathSwap (suc x)) suc T))))

  renSwap : Ren coePathSwap
              (ext (ext Γ reuse ivl) reuse ivl)
              (ext (ext (ext Γ reuse ivl) reuse ivl) reuse ivl)
  renSwap zero          = refl , refl
  renSwap (suc zero)    = refl , refl
  renSwap (suc (suc v)) =
    let Γ₁ = ext Γ reuse ivl
        Γ₂ = ext Γ₁ reuse ivl
        eqT₂ : typOf Γ₂ (suc (suc v)) ≡ wk (wk (typOf Γ v))
        eqT₂ = trans (typ-ext-suc Γ₁ reuse ivl (suc v)) (cong wk (typ-ext-suc Γ reuse ivl v))
    in qty-ext-suc Γ₂ reuse ivl (suc (suc v)) ,
       trans (typ-ext-suc Γ₂ reuse ivl (suc (suc v)))
         (trans (cong wk eqT₂) (trans (ren-swap-wk₂ (typOf Γ v)) (cong (ren coePathSwap) (sym eqT₂))))

  inst-u-r : ∀ (T a : Tm (suc _))
    → inst (coe (var zero) (wk (wk s)) (wk₁ (wk₁ T)) (wk₁ a)) (wk r)
    ≡ coe (wk r) (wk s) (wk₁ T) (wk (inst a r))
  inst-u-r T a
    rewrite inst-wk (wk s) (wk r)
          | sub-wk₁-inst T (wk r)
          | inst-wk₁ a r = refl

  inst-c-i0 : ∀ (B₀ : Tm (suc (suc _))) (p₀ : Tm _)
    → inst (coe (wk (wk r)) (wk (wk s)) (ren coePathSwap B₀) (papp (wk (wk p₀)) (var zero))) i0
    ≡ coe (wk r) (wk s) (wk₁ (inst B₀ i0)) (papp (wk p₀) i0)
  inst-c-i0 B₀ p₀
    rewrite inst-wk (wk r) i0
          | inst-wk (wk s) i0
          | sub-coePathSwap-i0 B₀
          | inst-wk (wk p₀) i0 = refl

  inst-c-i1 : ∀ (B₀ : Tm (suc (suc _))) (p₀ : Tm _)
    → inst (coe (wk (wk r)) (wk (wk s)) (ren coePathSwap B₀) (papp (wk (wk p₀)) (var zero))) i1
    ≡ coe (wk r) (wk s) (wk₁ (inst B₀ i1)) (papp (wk p₀) i1)
  inst-c-i1 B₀ p₀
    rewrite inst-wk (wk r) i1
          | inst-wk (wk s) i1
          | sub-coePathSwap-i1 B₀
          | inst-wk (wk p₀) i1 = refl

  inst-u-end : ∀ (T a : Tm (suc _)) (e : Tm _)
    → inst (sub (lifts (instσ e)) (coe (var zero) (wk (wk s)) (wk₁ (wk₁ T)) (wk₁ a))) s
    ≡ coe s s T (inst a s)
  inst-u-end T a e
    rewrite sub-wk (instσ e) (wk s)
          | inst-wk s e
          | sub-lifts₂-inst-wk₁₂ T e
          | sub-lifts-inst-wk₁ a e
          | inst-wk s s
          | sub-lifts-inst-wk₁ T s = refl

  pres-coe-pathP : ∀ {B a0 a1 p}
    → σ , ext (ext Γ reuse ivl) reuse ivl ⊨[ m ] B kan
    → σ , ext Γ reuse ivl ⊨[ m ] a0 ∶ inst B i0
    → σ , ext Γ reuse ivl ⊨[ m ] a1 ∶ inst B i1
    → σ , Γ ⊨[ m ] r ∶ ivl → σ , Γ ⊨[ m ] s ∶ ivl
    → σ , ext Γ reuse ivl ⊨[ spec ] pathP B a0 a1 ∶ typ
    → σ , Γ ⊨[ m ] p ∶ pathP (sub (lifts (instσ r)) B) (inst a0 r) (inst a1 r)
    → σ , Γ ⊨[ m ] coePathP r s B a0 a1 p ∶ pathP (sub (lifts (instσ s)) B) (inst a0 s) (inst a1 s)
  pres-coe-pathP {B} {a0} {a1} {p} kB′ Da0′ Da1′ Dr′ Ds′ DA′ Dp′ =
    let DB     = pathP-inv DA′
        Ds-sp  = ⊨-mode ≤ᵐ-spec-top Ds′
        B_s    = sub (lifts (instσ s)) B
        B_r    = sub (lifts (instσ r)) B
        DB_s   = ⊨-sub ≤ᵐ-spec-top (Subst-lifts (Subst-inst reuse ivl Ds-sp) reuse ivl) DB
        Γ₁     = ext Γ reuse ivl
        rw₁    = Ren-wk Γ reuse ivl
        Γ₂     = ext Γ₁ reuse ivl
        rw₂    = Ren-wk Γ₁ reuse ivl
        rw₁L   = Ren-lift {Γ = Γ} {Δ = Γ₁} rw₁ reuse ivl
        rw₂L   = Ren-lift {Γ = Γ₁} {Δ = Γ₂} rw₂ reuse ivl
        Dr₁    = ⊨-ren rw₁ Dr′
        Ds₁    = ⊨-ren rw₁ Ds′
        DA_h   = ⊨-ren rw₁L DB_s
        Dj     = conv (t-var (varOk-modeFor reuse m)) ≈-refl
        Dk     = conv (t-var (varOk-modeFor reuse m)) ≈-refl
        Ds₂    = ⊨-ren rw₂ Ds₁
        Dr₂    = ⊨-ren rw₂ Dr₁
        B₀     = inst B i0
        B₁     = inst B i1
        kB_i0  = kan⊨-sub {Γ = Γ₂} {Δ = Γ₁} ≤ᵐ-refl (Subst-inst {Γ = Γ₁} reuse ivl (conv t-i0 ≈-refl)) kB′
        DB_i0  = ⊨-inst {Γ = Γ₁} ≤ᵐ-refl DB (conv t-i0 ≈-refl)
        kB_u0  = kan⊨-ren {Γ = Γ₂} {Δ = ext Γ₂ reuse ivl} rw₂L
                   (kan⊨-ren {Γ = Γ₁} {Δ = Γ₂} rw₁L kB_i0)
        DB_u0  = ⊨-ren {Γ = Γ₂} {Δ = ext Γ₂ reuse ivl} rw₂L
                   (⊨-ren {Γ = Γ₁} {Δ = Γ₂} rw₁L DB_i0)
        Da0₂   = ⊨-≡ (sym (inst-wk₁-var0 (wk₁ B₀))) (⊨-ren rw₁L Da0′)
        eqU0   = trans (inst-wk₁ (wk₁ B₀) (wk s))
                   (trans (cong wk (inst-wk₁ B₀ s))
                     (trans (cong (λ z → wk (wk z)) (sym (inst-sub-lifts-i0 B s)))
                            (cong wk (sym (inst-wk₁ B_s i0)))))
        Du0    = ⊨-≡ eqU0 (conv (t-coe kB_u0 Dk Ds₂ DB_u0 Da0₂) ≈-refl)
        kB_i1  = kan⊨-sub {Γ = Γ₂} {Δ = Γ₁} ≤ᵐ-refl (Subst-inst {Γ = Γ₁} reuse ivl (conv t-i1 ≈-refl)) kB′
        DB_i1  = ⊨-inst {Γ = Γ₁} ≤ᵐ-refl DB (conv t-i1 ≈-refl)
        kB_u1  = kan⊨-ren {Γ = Γ₂} {Δ = ext Γ₂ reuse ivl} rw₂L
                   (kan⊨-ren {Γ = Γ₁} {Δ = Γ₂} rw₁L kB_i1)
        DB_u1  = ⊨-ren {Γ = Γ₂} {Δ = ext Γ₂ reuse ivl} rw₂L
                   (⊨-ren {Γ = Γ₁} {Δ = Γ₂} rw₁L DB_i1)
        Da1₂   = ⊨-≡ (sym (inst-wk₁-var0 (wk₁ B₁))) (⊨-ren rw₁L Da1′)
        eqU1   = trans (inst-wk₁ (wk₁ B₁) (wk s))
                   (trans (cong wk (inst-wk₁ B₁ s))
                     (trans (cong (λ z → wk (wk z)) (sym (inst-sub-lifts-i1 B s)))
                            (cong wk (sym (inst-wk₁ B_s i1)))))
        Du1    = ⊨-≡ eqU1 (conv (t-coe kB_u1 Dk Ds₂ DB_u1 Da1₂) ≈-refl)
        Dp₁    = ⊨-ren rw₁ Dp′
        Dp₂    = ⊨-ren rw₂ Dp₁
        Dpapp  = ⊨-≡ (trans (inst-wk₁-var0 (wk₁ B_r)) (sym (inst-coePathSwap B r)))
                   (conv (t-papp Dp₂ Dk) ≈-refl)
        Dc     = ⊨-≡ (inst-coePathSwap B s)
                   (conv (t-coe (kan⊨-ren renSwap kB′) Dr₂ Ds₂ (⊨-ren renSwap DB) Dpapp) ≈-refl)
        u0-tm  = coe (var zero) (wk (wk s)) (wk₁ (wk₁ B₀)) (wk₁ a0)
        u1-tm  = coe (var zero) (wk (wk s)) (wk₁ (wk₁ B₁)) (wk₁ a1)
        c-tm   = coe (wk (wk r)) (wk (wk s)) (ren coePathSwap B) (papp (wk (wk p)) (var zero))
        Dp₁-sp = ⊨-mode ≤ᵐ-spec-top Dp₁
        b0-lhs = coe (wk r) (wk s) (wk₁ B₀) (wk (inst a0 r))
        b0-rhs = coe (wk r) (wk s) (wk₁ B₀) (papp (wk p) i0)
        b0-core : σ , Γ₁ ⊢ b0-lhs ≈ᵇ⊨ b0-rhs
        b0-core = ≈ᵇ⊨-coe (≈ᵇ⊨-conv ≈-refl) (≈ᵇ⊨-conv ≈-refl) (≈ᵇ⊨-conv ≈-refl)
                    (≈ᵇ⊨-sym (≈ᵇ⊨-p0 Dp₁-sp))
        b0     = subst (λ lhs → σ , Γ₁ ⊢ lhs ≈ᵇ⊨ inst c-tm i0) (sym (inst-u-r B₀ a0))
                   (subst (λ rhs → σ , Γ₁ ⊢ b0-lhs ≈ᵇ⊨ rhs) (sym (inst-c-i0 B p)) b0-core)
        b1-lhs = coe (wk r) (wk s) (wk₁ B₁) (wk (inst a1 r))
        b1-rhs = coe (wk r) (wk s) (wk₁ B₁) (papp (wk p) i1)
        b1-core : σ , Γ₁ ⊢ b1-lhs ≈ᵇ⊨ b1-rhs
        b1-core = ≈ᵇ⊨-coe (≈ᵇ⊨-conv ≈-refl) (≈ᵇ⊨-conv ≈-refl) (≈ᵇ⊨-conv ≈-refl)
                    (≈ᵇ⊨-sym (≈ᵇ⊨-p1 Dp₁-sp))
        b1     = subst (λ lhs → σ , Γ₁ ⊢ lhs ≈ᵇ⊨ inst c-tm i1) (sym (inst-u-r B₁ a1))
                   (subst (λ rhs → σ , Γ₁ ⊢ b1-lhs ≈ᵇ⊨ rhs) (sym (inst-c-i1 B p)) b1-core)
        Dhcom  = ⊨-≡ (inst-wk₁-var0 B_s)
                   (conv (t-hcom Dr₁ Ds₁ DA_h Dj Du0 Du1 Dc b0 b1) ≈-refl)
        h0-tm  = hcom r s (sub (lifts (instσ i0)) (wk₁ B_s)) i0
                   (sub (lifts (instσ i0)) u0-tm)
                   (sub (lifts (instσ i0)) u1-tm)
                   (sub (lifts (instσ i0)) c-tm)
        eqB0   = cong₂ (λ x y → hcom x y (sub (lifts (instσ i0)) (wk₁ B_s)) i0
                                  (sub (lifts (instσ i0)) u0-tm)
                                  (sub (lifts (instσ i0)) u1-tm)
                                  (sub (lifts (instσ i0)) c-tm))
                   (inst-wk r i0) (inst-wk s i0)
        p0-mid : σ , Γ ⊢ h0-tm ≈ᵇ⊨ coe s s B₀ (inst a0 s)
        p0-mid = subst (λ rhs → σ , Γ ⊢ h0-tm ≈ᵇ⊨ rhs) (inst-u-end B₀ a0 i0)
                   (≈ᵇ⊨-hcom0 {r = r} {s = s} {A = sub (lifts (instσ i0)) (wk₁ B_s)}
                     {u0 = sub (lifts (instσ i0)) u0-tm}
                     {u1 = sub (lifts (instσ i0)) u1-tm}
                     {c  = sub (lifts (instσ i0)) c-tm})
        p0     = subst (λ lhs → σ , Γ ⊢ lhs ≈ᵇ⊨ inst a0 s) (sym eqB0)
                   (≈ᵇ⊨-trans p0-mid ≈ᵇ⊨-coe-refl)
        h1-tm  = hcom r s (sub (lifts (instσ i1)) (wk₁ B_s)) i1
                   (sub (lifts (instσ i1)) u0-tm)
                   (sub (lifts (instσ i1)) u1-tm)
                   (sub (lifts (instσ i1)) c-tm)
        eqB1   = cong₂ (λ x y → hcom x y (sub (lifts (instσ i1)) (wk₁ B_s)) i1
                                  (sub (lifts (instσ i1)) u0-tm)
                                  (sub (lifts (instσ i1)) u1-tm)
                                  (sub (lifts (instσ i1)) c-tm))
                   (inst-wk r i1) (inst-wk s i1)
        p1-mid : σ , Γ ⊢ h1-tm ≈ᵇ⊨ coe s s B₁ (inst a1 s)
        p1-mid = subst (λ rhs → σ , Γ ⊢ h1-tm ≈ᵇ⊨ rhs) (inst-u-end B₁ a1 i1)
                   (≈ᵇ⊨-hcom1 {r = r} {s = s} {A = sub (lifts (instσ i1)) (wk₁ B_s)}
                     {u0 = sub (lifts (instσ i1)) u0-tm}
                     {u1 = sub (lifts (instσ i1)) u1-tm}
                     {c  = sub (lifts (instσ i1)) c-tm})
        p1     = subst (λ lhs → σ , Γ ⊢ lhs ≈ᵇ⊨ inst a1 s) (sym eqB1)
                   (≈ᵇ⊨-trans p1-mid ≈ᵇ⊨-coe-refl)
    in conv (t-plam Dhcom p0 p1) ≈-refl
pres⁰ {σ = σ} {Γ = Γ} wf (t-coe {m = m} {r = r} {s = s} (kan⊨-trunc kB) Dr Ds DA De) (ι-coe-trunc _) =
  pres-coe-trunc kB Dr Ds DA De
  where
  trunc-inv : ∀ {Δ B₀ T} → σ , Δ ⊨[ spec ] trunc B₀ ∶ T → σ , Δ ⊨[ spec ] B₀ ∶ typ
  trunc-inv (conv (t-trunc DB) _) = DB
  trunc-inv (conv (t-ctor () _) _)

  varOk-aff : ∀ m₀ → VarOk m₀ affine
  varOk-aff run  = v-run (λ ())
  varOk-aff evid = v-evid (λ ())
  varOk-aff spec = v-spec

  pres-coe-trunc : ∀ {B e}
    → σ , ext Γ reuse ivl ⊨[ m ] B kan
    → σ , Γ ⊨[ m ] r ∶ ivl → σ , Γ ⊨[ m ] s ∶ ivl
    → σ , ext Γ reuse ivl ⊨[ spec ] trunc B ∶ typ
    → σ , Γ ⊨[ m ] e ∶ trunc (inst B r)
    → σ , Γ ⊨[ m ] coeTrunc r s B e ∶ trunc (inst B s)
  pres-coe-trunc {B} kB′ Dr′ Ds′ DA′ De′ =
    let DB    = trunc-inv DA′
        Dr-sp = ⊨-mode ≤ᵐ-spec-top Dr′
        Ds-sp = ⊨-mode ≤ᵐ-spec-top Ds′
        DBr   = ⊨-inst ≤ᵐ-spec-top DB Dr-sp
        DBs   = ⊨-inst ≤ᵐ-spec-top DB Ds-sp
        Tr    = trunc (inst B s)
        DTs   = conv (t-trunc DBs) ≈-refl
        Γu    = ext Γ affine Tr
        Γv    = ext Γu affine (wk Tr)
        Γi    = ext Γv reuse ivl
        Du₃   = conv (t-var {Γ = Γi} {x = suc (suc zero)} (varOk-aff m)) ≈-refl
        Dv₃   = conv (t-var {Γ = Γi} {x = suc zero} (varOk-aff m)) ≈-refl
        Di₃   = conv (t-var {Γ = Γi} {x = zero} (varOk-modeFor reuse m)) ≈-refl
        Dsq   = conv (t-tsquash Du₃ Dv₃ Di₃) ≈-refl
        Dpl   = conv (t-plam Dsq
                  (≈ᵇ⊨-conv (≈-step (⇛-tsquash0 (⇛-refl _))))
                  (≈ᵇ⊨-conv (≈-step (⇛-tsquash1 (⇛-refl _))))) ≈-refl
        WTr   = wf-el DTs
        WTr₁  = wf-el (⊨-ren (Ren-wk Γ affine Tr) DTs)
        Dlv   = conv (t-lam WTr₁ ≈-refl tt (λ ()) Dpl) ≈-refl
        Dh    = conv (t-lam WTr ≈-refl tt (λ ()) Dlv) ≈-refl
        Γa    = ext Γ affine (inst B r)
        rwa   = Ren-wk Γ affine (inst B r)
        Dr₁   = ⊨-ren rwa Dr′
        Ds₁   = ⊨-ren rwa Ds′
        DB₁   = ⊨-ren (Ren-lift rwa reuse ivl) DB
        kB₁   = kan⊨-ren (Ren-lift rwa reuse ivl) kB′
        Da    = conv (t-var (varOk-aff m)) (≈-≡ (sym (inst-wk₁ B r)))
        Dcoe  = ⊨-≡ (inst-wk₁ B s) (conv (t-coe kB₁ Dr₁ Ds₁ DB₁ Da) ≈-refl)
        Dtinc = conv (t-tinc Dcoe) ≈-refl
        Df    = conv (t-lam (wf-el DBr) ≈-refl tt (λ ()) Dtinc) ≈-refl
    in conv (t-trec DBr DTs Dh Df De′) ≈-refl
pres⁰ wf (t-hcom _ _ _ Dx _ _ Dc _ _) ι-hcom00 = ⊨-inst ≤ᵐ-refl Dc Dx
pres⁰ wf (t-hcom _ _ _ Dx _ _ Dc _ _) ι-hcom11 = ⊨-inst ≤ᵐ-refl Dc Dx
pres⁰ wf (t-hcom _ Ds _ _ Du0 _ _ _ _) ι-hcom01-0 =
  ⊨-≡ (inst-wk _ i1) (⊨-inst ≤ᵐ-refl Du0 Ds)
pres⁰ wf (t-hcom _ Ds _ _ Du0 _ _ _ _) ι-hcom10-0 =
  ⊨-≡ (inst-wk _ i0) (⊨-inst ≤ᵐ-refl Du0 Ds)
pres⁰ wf (t-hcom _ Ds _ _ _ Du1 _ _ _) ι-hcom01-1 =
  ⊨-≡ (inst-wk _ i1) (⊨-inst ≤ᵐ-refl Du1 Ds)
pres⁰ wf (t-hcom _ Ds _ _ _ Du1 _ _ _) ι-hcom10-1 =
  ⊨-≡ (inst-wk _ i0) (⊨-inst ≤ᵐ-refl Du1 Ds)
pres⁰ {σ = σ} {Γ = Γ} wf (t-hcom {u0 = u0} {u1 = u1} Dr Ds DA Dx Du0 Du1 Dc b0 b1) (hcom-r st) =
  conv (t-hcom (pres wf Dr st) Ds DA Dx Du0 Du1 Dc
         (≈ᵇ⊨-trans (≈ᵇ⊨-conv (≈-inst u0 (step-≈ st))) b0)
         (≈ᵇ⊨-trans (≈ᵇ⊨-conv (≈-inst u1 (step-≈ st))) b1))
       ≈-refl
pres⁰ wf (t-hcom Dr Ds DA Dx Du0 Du1 Dc b0 b1) (hcom-s0 st) =
  conv (t-hcom Dr (pres wf Ds st) DA Dx Du0 Du1 Dc b0 b1) ≈-refl
pres⁰ wf (t-hcom Dr Ds DA Dx Du0 Du1 Dc b0 b1) (hcom-s1 st) =
  conv (t-hcom Dr (pres wf Ds st) DA Dx Du0 Du1 Dc b0 b1) ≈-refl
pres⁰ wf (t-hcom {A = A} Dr Ds DA Dx Du0 Du1 Dc b0 b1) (hcom-x _ st) =
  conv (t-hcom Dr Ds DA (pres wf Dx st) Du0 Du1 Dc b0 b1) (≈-inst A (step-≈ st))
pres⁰ wf (t-trunc _) ()
pres⁰ wf (t-tinc _) ()
pres⁰ wf (t-tsquash Dx _ _) ι-tsquash0 = Dx
pres⁰ wf (t-tsquash _ Dy _) ι-tsquash1 = Dy
pres⁰ wf (t-tsquash Dx Dy Dr) (tsquash-r st) = conv (t-tsquash Dx Dy (pres wf Dr st)) ≈-refl
pres⁰ wf (t-trec {B = B} _ _ _ Df (conv (t-tinc Da) c)) ι-trec =
  ⊨-≡ (inst-wk B _) (conv (t-app-aff Df (conv-≈ Da (≈-trunc-inj c))) ≈-refl)
pres⁰ wf (t-trec _ _ _ _ (conv (t-ctor () _) _)) ι-trec
pres⁰ wf (t-trec DA DB Dh Df De) (trec-e st) =
  conv (t-trec DA DB Dh Df (pres wf De st)) ≈-refl
pres⁰ wf (t-quot _ _) ()
pres⁰ wf (t-qcls _) ()
pres⁰ wf (t-qeq Da _ _ _) ι-qeq0 = conv (t-qcls Da) ≈-refl
pres⁰ wf (t-qeq _ Db _ _) ι-qeq1 = conv (t-qcls Db) ≈-refl
pres⁰ wf (t-qeq Da Db Drel Dr) (qeq-r st) =
  conv (t-qeq Da Db Drel (pres wf Dr st)) ≈-refl
pres⁰ wf (t-qsquash Dp _ _) ι-qsquash0 = Dp
pres⁰ wf (t-qsquash _ Dq _) ι-qsquash1 = Dq
pres⁰ wf (t-qsquash Dp Dq Dr) (qsquash-r st) =
  conv (t-qsquash Dp Dq (pres wf Dr st)) ≈-refl
pres⁰ wf (t-qind {B = B} _ _ _ _ Df _ (conv (t-qcls {a = a} Da) c)) ι-qind =
  ⊨-≡ (cong (λ fn → app fn (qcls a)) (inst-wk B a))
    (conv (t-app-aff Df (conv-≈ Da (proj₁ (≈-quot-inj c)))) ≈-refl)
pres⁰ wf (t-qind _ _ _ _ _ _ (conv (t-ctor () _) _)) ι-qind
pres⁰ wf (t-qind {B = B} DA DR DB Dh Df Dresp De) (qind-e st) =
  conv (t-qind DA DR DB Dh Df Dresp (pres wf De st)) (≈-appc ≈-refl (step-≈ st))
pres⁰ wf (t-pdiscr Db Dp) (pdiscr-p st) =
  conv (t-pdiscr Db (pres wf Dp st)) ≈-refl
pres⁰ wf (t-unf _ _) ()
pres⁰ wf (t-unfG _ _ _ _ _) ()
pres⁰ wf (t-unfR _ _ _ _ _) ()
pres⁰ wf (t-ucons Ds c st) (ucons-e s) =
  conv (t-ucons (pres wf Ds s) c st) ≈-refl
pres⁰ wf (t-ucons Ds c st) ι-ucons-p = pres-ιp wf Ds c st
pres⁰ wf (t-ucons Ds c st) ι-ucons-0 = pres-ι0 wf Ds c st
pres⁰ wf (t-ucons (conv (t-unf _ (conv (t-pair _ _ _ _) cp)) _) _ _) ι-ucons-r
  with ≈-shape h-prod h-pi cp
... | ()
pres⁰ wf (t-ucons (conv (t-unfR Ds cA stG refl Dp) cS) c st) ι-ucons-r =
  pres-ιr Ds cA stG Dp cS c st

pres* : ∀ {σ n} {Γ : Ctx n} {m m′ e e′ A}
  → WfSig σ
  → σ , Γ ⊨[ m ] e ∶ A → σ ⊢[ m′ ] e ⟶* e′ → σ , Γ ⊨[ m ] e′ ∶ A
pres* wf D ⟶*-refl = D
pres* wf D (⟶*-step s r) = pres* wf (pres wf D s) r
