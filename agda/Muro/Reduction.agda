------------------------------------------------------------------------
-- Parallel reduction σ ⊢[ m ] t ⇛ u (Tait / Martin-Löf / Takahashi):
-- contract any set of the redexes present in t at once. Redexes are
--   δ    def i             ⇛ closed body      (allowedDef permits m)
--   β    app (lam q A t) a ⇛ inst t′ a′
--   ι    mNat ze / mNat (su u) / mUnit one / rwt rfl /
--        letp (pair a b) t  ⇛ inst₂ t′ a′ b′
--   ann  ann e A           ⇛ e′
-- and ⇛ is a congruence for every constructor of Tm, so it is closed
-- under substitution (⇛-sub). Confluence is by the triangle property:
-- every u with t ⇛ u satisfies u ⇛ dev t, where dev t is the complete
-- development of t. Hence ⇛* is confluent, and the conversion that ⇛
-- generates (Muro.Convert) is joinability.
--
-- Nothing here is about typing. ν and unfold have congruence rules and
-- no redex of their own. uncons of an unfold contracts when instantiating
-- the λ-body at the seed is already a pair (the body is a pair, or it is
-- the variable and the seed is a pair). That is the step uncons reads.
-- Tensor, F32, and the inert numeric formers have congruence rules and
-- no redexes. A word redex fires only when wordStep accepts the developed
-- arguments; the contractum is the canonical residue.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.Reduction where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
import Data.Fin.Base as Fin
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Product.Base using (_×_; _,_; ∃; proj₂)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; cong; subst)

open import Muro.Base
open import Muro.Syntax
open import Muro.Tag using (tmTag; TmShape; shape; sh-i0; sh-i1; sh-nat; sh-unit; sh-empty; sh-dty; sh-f32ty; sh-word; sh-prod; sh-pi)
open import Muro.Subst
open import Muro.SubstLemmas
open import Muro.Word
open import Muro.Env
open import Muro.Spine

------------------------------------------------------------------------
-- Distinct concrete interval endpoints and base Kan types for coe.
------------------------------------------------------------------------

data OppEnd {n} : Tm n → Tm n → Set where
  opp-01 : OppEnd {n} i0 i1
  opp-10 : OppEnd {n} i1 i0

OppEnd-ren : ∀ {n k} (ρ : Fin n → Fin k) {r s : Tm n}
  → OppEnd r s → OppEnd (ren ρ r) (ren ρ s)
OppEnd-ren _ opp-01 = opp-01
OppEnd-ren _ opp-10 = opp-10

OppEnd-sub : ∀ {n k} (τ : Fin n → Tm k) {r s : Tm n}
  → OppEnd r s → OppEnd (sub τ r) (sub τ s)
OppEnd-sub _ opp-01 = opp-01
OppEnd-sub _ opp-10 = opp-10

data CoeBase {n} : Tm n → Set where
  cb-nat   : CoeBase {n} nat
  cb-unit  : CoeBase {n} unit
  cb-empty : CoeBase {n} empty
  cb-f32ty : CoeBase {n} f32ty
  cb-wbool : CoeBase {n} (word wbool [])
  cb-dty   : ∀ {i} → CoeBase {n} (dty i)

CoeBase-ren : ∀ {n k} (ρ : Fin n → Fin k) {A : Tm n}
  → CoeBase A → CoeBase (ren ρ A)
CoeBase-ren _ cb-nat   = cb-nat
CoeBase-ren _ cb-unit  = cb-unit
CoeBase-ren _ cb-empty = cb-empty
CoeBase-ren _ cb-f32ty = cb-f32ty
CoeBase-ren _ cb-wbool = cb-wbool
CoeBase-ren _ cb-dty   = cb-dty

CoeBase-sub : ∀ {n k} (τ : Fin n → Tm k) {A : Tm n}
  → CoeBase A → CoeBase (sub τ A)
CoeBase-sub _ cb-nat   = cb-nat
CoeBase-sub _ cb-unit  = cb-unit
CoeBase-sub _ cb-empty = cb-empty
CoeBase-sub _ cb-f32ty = cb-f32ty
CoeBase-sub _ cb-wbool = cb-wbool
CoeBase-sub _ cb-dty   = cb-dty

infix 3 _⊢[_]_⇛_ _⊢[_]_⇛L_ _⊢[_]_⇛*_

data _⊢[_]_⇛_ (σ : Sig) (m : Mode) {n} : Tm n → Tm n → Set
data _⊢[_]_⇛L_ (σ : Sig) (m : Mode) {n} : List (Tm n) → List (Tm n) → Set

data _⊢[_]_⇛_ σ m where
  -- redexes
  ⇛-δ : ∀ {i d}
    → lookupDef σ i ≡ ok d
    → allowedDef (Def.dmode d) m ≡ true
    → σ ⊢[ m ] def i ⇛ closed (Def.dbody d)
  ⇛-β : ∀ {q A t t′ a a′}
    → σ ⊢[ m ] t ⇛ t′ → σ ⊢[ m ] a ⇛ a′
    → σ ⊢[ m ] app (lam q A t) a ⇛ inst t′ a′
  ⇛-ιz : ∀ {P z z′ s}
    → σ ⊢[ m ] z ⇛ z′
    → σ ⊢[ m ] mNat ze P z s ⇛ z′
  ⇛-ιs : ∀ {u u′ P z s s′}
    → σ ⊢[ m ] u ⇛ u′ → σ ⊢[ m ] s ⇛ s′
    → σ ⊢[ m ] mNat (su u) P z s ⇛ inst s′ u′
  ⇛-ιtt : ∀ {P u u′}
    → σ ⊢[ m ] u ⇛ u′
    → σ ⊢[ m ] mUnit one P u ⇛ u′
  ⇛-ιrfl : ∀ {P t t′}
    → σ ⊢[ m ] t ⇛ t′
    → σ ⊢[ m ] rwt rfl P t ⇛ t′
  ⇛-ann : ∀ {e e′ A}
    → σ ⊢[ m ] e ⇛ e′
    → σ ⊢[ m ] ann e A ⇛ e′
  -- let (a, b) = (a₀, b₀) in t: both binders at once
  ⇛-ιletp : ∀ {a a′ b b′ t t′}
    → σ ⊢[ m ] a ⇛ a′ → σ ⊢[ m ] b ⇛ b′ → σ ⊢[ m ] t ⇛ t′
    → σ ⊢[ m ] letp (pair a b) t ⇛ inst₂ t′ a′ b′
  -- uncons (unfold s (λ _ → (h, t))): instantiation is already the pair.
  -- The tail keeps the reduced λ, the way β keeps the reduced body.
  ⇛-ιβp : ∀ {q A A′ h h′ t t′ s s′}
    → σ ⊢[ m ] h ⇛ h′ → σ ⊢[ m ] t ⇛ t′ → σ ⊢[ m ] s ⇛ s′ → σ ⊢[ m ] A ⇛ A′
    → σ ⊢[ m ] ucons (unf s (lam q A (pair h t)))
      ⇛ pair (inst h′ s′) (unf (inst t′ s′) (lam q A′ (pair h′ t′)))
  -- uncons (unfold (a, b) (λ s → s)): the seed is the pair.
  ⇛-ιβ0 : ∀ {q A A′ a a′ b b′}
    → σ ⊢[ m ] a ⇛ a′ → σ ⊢[ m ] b ⇛ b′ → σ ⊢[ m ] A ⇛ A′
    → σ ⊢[ m ] ucons (unf (pair a b) (lam q A (var zero)))
      ⇛ pair a′ (unf b′ (lam q A′ (var zero)))
  -- uncons (unfold s (h, t)): the pair is already the step. A declared
  -- family's tail is the proof at the next indices, not a new seed.
  ⇛-ιβr : ∀ {h h′ t t′ s s′}
    → σ ⊢[ m ] h ⇛ h′ → σ ⊢[ m ] t ⇛ t′ → σ ⊢[ m ] s ⇛ s′
    → σ ⊢[ m ] ucons (unf s (pair h t)) ⇛ pair h′ t′
  -- match on a constructor application: the j-th branch applied to the
  -- constructor's arguments (Check.dataWhnf)
  ⇛-ιdata : ∀ {i j as as′ e P ars bs b b′}
    → Spine (ctor i j) as e
    → lookupList bs j ≡ ok b
    → σ ⊢[ m ] as ⇛L as′ → σ ⊢[ m ] b ⇛ b′
    → σ ⊢[ m ] mData e P ars bs ⇛ appsFrom b′ as′
  -- congruence
  ⇛-var   : ∀ {x} → σ ⊢[ m ] var x ⇛ var x
  ⇛-typ   : σ ⊢[ m ] typ ⇛ typ
  ⇛-pi    : ∀ {q A A′ B B′} → σ ⊢[ m ] A ⇛ A′ → σ ⊢[ m ] B ⇛ B′
    → σ ⊢[ m ] pi q A B ⇛ pi q A′ B′
  ⇛-lam   : ∀ {q A A′ t t′} → σ ⊢[ m ] A ⇛ A′ → σ ⊢[ m ] t ⇛ t′
    → σ ⊢[ m ] lam q A t ⇛ lam q A′ t′
  ⇛-app   : ∀ {f f′ a a′} → σ ⊢[ m ] f ⇛ f′ → σ ⊢[ m ] a ⇛ a′
    → σ ⊢[ m ] app f a ⇛ app f′ a′
  ⇛-nat   : σ ⊢[ m ] nat ⇛ nat
  ⇛-ze    : σ ⊢[ m ] ze ⇛ ze
  ⇛-su    : ∀ {t t′} → σ ⊢[ m ] t ⇛ t′ → σ ⊢[ m ] su t ⇛ su t′
  ⇛-unit  : σ ⊢[ m ] unit ⇛ unit
  ⇛-one   : σ ⊢[ m ] one ⇛ one
  ⇛-empty : σ ⊢[ m ] empty ⇛ empty
  ⇛-dty   : ∀ {i} → σ ⊢[ m ] dty i ⇛ dty i
  ⇛-ctor  : ∀ {i j} → σ ⊢[ m ] ctor i j ⇛ ctor i j
  ⇛-mData : ∀ {e e′ P P′ ars bs bs′}
    → σ ⊢[ m ] e ⇛ e′ → σ ⊢[ m ] P ⇛ P′ → σ ⊢[ m ] bs ⇛L bs′
    → σ ⊢[ m ] mData e P ars bs ⇛ mData e′ P′ ars bs′
  ⇛-mNat  : ∀ {e e′ P P′ z z′ s s′}
    → σ ⊢[ m ] e ⇛ e′ → σ ⊢[ m ] P ⇛ P′ → σ ⊢[ m ] z ⇛ z′ → σ ⊢[ m ] s ⇛ s′
    → σ ⊢[ m ] mNat e P z s ⇛ mNat e′ P′ z′ s′
  ⇛-mEmp  : ∀ {e e′ P P′}
    → σ ⊢[ m ] e ⇛ e′ → σ ⊢[ m ] P ⇛ P′
    → σ ⊢[ m ] mEmp e P ⇛ mEmp e′ P′
  ⇛-mUnit : ∀ {e e′ P P′ u u′}
    → σ ⊢[ m ] e ⇛ e′ → σ ⊢[ m ] P ⇛ P′ → σ ⊢[ m ] u ⇛ u′
    → σ ⊢[ m ] mUnit e P u ⇛ mUnit e′ P′ u′
  ⇛-idt   : ∀ {A A′ a a′ b b′}
    → σ ⊢[ m ] A ⇛ A′ → σ ⊢[ m ] a ⇛ a′ → σ ⊢[ m ] b ⇛ b′
    → σ ⊢[ m ] idt A a b ⇛ idt A′ a′ b′
  ⇛-rfl   : σ ⊢[ m ] rfl ⇛ rfl
  ⇛-rwt   : ∀ {e e′ P P′ t t′}
    → σ ⊢[ m ] e ⇛ e′ → σ ⊢[ m ] P ⇛ P′ → σ ⊢[ m ] t ⇛ t′
    → σ ⊢[ m ] rwt e P t ⇛ rwt e′ P′ t′
  ⇛-def   : ∀ {i} → σ ⊢[ m ] def i ⇛ def i
  ⇛-annc  : ∀ {e e′ A A′} → σ ⊢[ m ] e ⇛ e′ → σ ⊢[ m ] A ⇛ A′
    → σ ⊢[ m ] ann e A ⇛ ann e′ A′
  ⇛-prod  : ∀ {A A′ B B′} → σ ⊢[ m ] A ⇛ A′ → σ ⊢[ m ] B ⇛ B′
    → σ ⊢[ m ] prod A B ⇛ prod A′ B′
  ⇛-pair  : ∀ {a a′ b b′} → σ ⊢[ m ] a ⇛ a′ → σ ⊢[ m ] b ⇛ b′
    → σ ⊢[ m ] pair a b ⇛ pair a′ b′
  ⇛-letp  : ∀ {e e′ t t′} → σ ⊢[ m ] e ⇛ e′ → σ ⊢[ m ] t ⇛ t′
    → σ ⊢[ m ] letp e t ⇛ letp e′ t′
  ⇛-nu    : ∀ {F F′} → σ ⊢[ m ] F ⇛ F′ → σ ⊢[ m ] nu F ⇛ nu F′
  ⇛-unf   : ∀ {s s′ f f′} → σ ⊢[ m ] s ⇛ s′ → σ ⊢[ m ] f ⇛ f′
    → σ ⊢[ m ] unf s f ⇛ unf s′ f′
  ⇛-ucons : ∀ {s s′} → σ ⊢[ m ] s ⇛ s′ → σ ⊢[ m ] ucons s ⇛ ucons s′
  ⇛-i64   : σ ⊢[ m ] i64 ⇛ i64
  ⇛-f32ty : σ ⊢[ m ] f32ty ⇛ f32ty
  ⇛-tensor : ∀ {d d′ s s′} → σ ⊢[ m ] d ⇛ d′ → σ ⊢[ m ] s ⇛ s′
    → σ ⊢[ m ] tensor d s ⇛ tensor d′ s′
  ⇛-addi  : ∀ {x x′ y y′} → σ ⊢[ m ] x ⇛ x′ → σ ⊢[ m ] y ⇛ y′
    → σ ⊢[ m ] addi x y ⇛ addi x′ y′
  ⇛-muli  : ∀ {x x′ y y′} → σ ⊢[ m ] x ⇛ x′ → σ ⊢[ m ] y ⇛ y′
    → σ ⊢[ m ] muli x y ⇛ muli x′ y′
  ⇛-addt  : ∀ {t t′ u u′} → σ ⊢[ m ] t ⇛ t′ → σ ⊢[ m ] u ⇛ u′
    → σ ⊢[ m ] addt t u ⇛ addt t′ u′
  ⇛-toi64 : ∀ {t t′} → σ ⊢[ m ] t ⇛ t′ → σ ⊢[ m ] toi64 t ⇛ toi64 t′
  ⇛-packi : ∀ {x x′ y y′} → σ ⊢[ m ] x ⇛ x′ → σ ⊢[ m ] y ⇛ y′
    → σ ⊢[ m ] packi x y ⇛ packi x′ y′
  ⇛-word : ∀ {op ts ts′} → σ ⊢[ m ] ts ⇛L ts′
    → σ ⊢[ m ] word op ts ⇛ word op ts′
  ⇛-wred : ∀ {op ts ts′ r} → σ ⊢[ m ] ts ⇛L ts′
    → wordStep op ts′ ≡ just r
    → σ ⊢[ m ] word op ts ⇛ r
  -- Argument congruence only. An F32 operator does not reduce.
  ⇛-f32 : ∀ {op ts ts′} → σ ⊢[ m ] ts ⇛L ts′
    → σ ⊢[ m ] f32 op ts ⇛ f32 op ts′
  -- Path β and interval/path congruence.
  ⇛-pβ  : ∀ {t t′ r r′}
    → σ ⊢[ m ] t ⇛ t′ → σ ⊢[ m ] r ⇛ r′
    → σ ⊢[ m ] papp (plam t) r ⇛ inst t′ r′
  ⇛-ivl   : σ ⊢[ m ] ivl ⇛ ivl
  ⇛-i0    : σ ⊢[ m ] i0 ⇛ i0
  ⇛-i1    : σ ⊢[ m ] i1 ⇛ i1
  ⇛-pathP : ∀ {A A′ a a′ b b′}
    → σ ⊢[ m ] A ⇛ A′ → σ ⊢[ m ] a ⇛ a′ → σ ⊢[ m ] b ⇛ b′
    → σ ⊢[ m ] pathP A a b ⇛ pathP A′ a′ b′
  ⇛-plam  : ∀ {t t′} → σ ⊢[ m ] t ⇛ t′ → σ ⊢[ m ] plam t ⇛ plam t′
  ⇛-papp  : ∀ {p p′ r r′} → σ ⊢[ m ] p ⇛ p′ → σ ⊢[ m ] r ⇛ r′
    → σ ⊢[ m ] papp p r ⇛ papp p′ r′
  -- Cartesian coercion redexes and congruence.
  ⇛-coe00 : ∀ {A e e′}
    → σ ⊢[ m ] e ⇛ e′
    → σ ⊢[ m ] coe i0 i0 A e ⇛ e′
  ⇛-coe11 : ∀ {A e e′}
    → σ ⊢[ m ] e ⇛ e′
    → σ ⊢[ m ] coe i1 i1 A e ⇛ e′
  ⇛-coe-base : ∀ {r s A e e′}
    → OppEnd r s → CoeBase A → σ ⊢[ m ] e ⇛ e′
    → σ ⊢[ m ] coe r s A e ⇛ e′
  ⇛-coe-prod : ∀ {r s B B′ C C′ e e′}
    → OppEnd r s → σ ⊢[ m ] B ⇛ B′ → σ ⊢[ m ] C ⇛ C′ → σ ⊢[ m ] e ⇛ e′
    → σ ⊢[ m ] coe r s (prod B C) e
      ⇛ pair (coe r s B′ (fstTm e′)) (coe r s C′ (sndTm e′))
  ⇛-coe-pi : ∀ {r s q B B′ C C′ f f′}
    → OppEnd r s → σ ⊢[ m ] B ⇛ B′ → σ ⊢[ m ] C ⇛ C′ → σ ⊢[ m ] f ⇛ f′
    → σ ⊢[ m ] coe r s (pi q B C) f ⇛ coePi r s q B′ C′ f′
  ⇛-coe-pathP : ∀ {r s B B′ a0 a0′ a1 a1′ p p′}
    → OppEnd r s
    → σ ⊢[ m ] B ⇛ B′ → σ ⊢[ m ] a0 ⇛ a0′ → σ ⊢[ m ] a1 ⇛ a1′ → σ ⊢[ m ] p ⇛ p′
    → σ ⊢[ m ] coe r s (pathP B a0 a1) p ⇛ coePathP r s B′ a0′ a1′ p′
  ⇛-coe-trunc : ∀ {r s B B′ e e′}
    → OppEnd r s → σ ⊢[ m ] B ⇛ B′ → σ ⊢[ m ] e ⇛ e′
    → σ ⊢[ m ] coe r s (trunc B) e ⇛ coeTrunc r s B′ e′
  ⇛-coe : ∀ {r r′ s s′ A A′ e e′}
    → σ ⊢[ m ] r ⇛ r′ → σ ⊢[ m ] s ⇛ s′ → σ ⊢[ m ] A ⇛ A′ → σ ⊢[ m ] e ⇛ e′
    → σ ⊢[ m ] coe r s A e ⇛ coe r′ s′ A′ e′
  -- Cartesian homogeneous composition redexes and congruence.
  ⇛-hcom00 : ∀ {A x x′ u0 u1 c c′}
    → σ ⊢[ m ] x ⇛ x′ → σ ⊢[ m ] c ⇛ c′
    → σ ⊢[ m ] hcom i0 i0 A x u0 u1 c ⇛ inst c′ x′
  ⇛-hcom11 : ∀ {A x x′ u0 u1 c c′}
    → σ ⊢[ m ] x ⇛ x′ → σ ⊢[ m ] c ⇛ c′
    → σ ⊢[ m ] hcom i1 i1 A x u0 u1 c ⇛ inst c′ x′
  ⇛-hcom01-0 : ∀ {A u0 u0′ u1 c}
    → σ ⊢[ m ] u0 ⇛ u0′
    → σ ⊢[ m ] hcom i0 i1 A i0 u0 u1 c ⇛ inst u0′ i1
  ⇛-hcom10-0 : ∀ {A u0 u0′ u1 c}
    → σ ⊢[ m ] u0 ⇛ u0′
    → σ ⊢[ m ] hcom i1 i0 A i0 u0 u1 c ⇛ inst u0′ i0
  ⇛-hcom01-1 : ∀ {A u0 u1 u1′ c}
    → σ ⊢[ m ] u1 ⇛ u1′
    → σ ⊢[ m ] hcom i0 i1 A i1 u0 u1 c ⇛ inst u1′ i1
  ⇛-hcom10-1 : ∀ {A u0 u1 u1′ c}
    → σ ⊢[ m ] u1 ⇛ u1′
    → σ ⊢[ m ] hcom i1 i0 A i1 u0 u1 c ⇛ inst u1′ i0
  ⇛-hcom : ∀ {r r′ s s′ A A′ x x′ u0 u0′ u1 u1′ c c′}
    → σ ⊢[ m ] r ⇛ r′ → σ ⊢[ m ] s ⇛ s′ → σ ⊢[ m ] A ⇛ A′ → σ ⊢[ m ] x ⇛ x′
    → σ ⊢[ m ] u0 ⇛ u0′ → σ ⊢[ m ] u1 ⇛ u1′ → σ ⊢[ m ] c ⇛ c′
    → σ ⊢[ m ] hcom r s A x u0 u1 c ⇛ hcom r′ s′ A′ x′ u0′ u1′ c′
  -- Propositional truncation redexes and congruence.
  ⇛-trunc : ∀ {A A′} → σ ⊢[ m ] A ⇛ A′ → σ ⊢[ m ] trunc A ⇛ trunc A′
  ⇛-tinc  : ∀ {a a′} → σ ⊢[ m ] a ⇛ a′ → σ ⊢[ m ] tinc a ⇛ tinc a′
  ⇛-tsquash0 : ∀ {x x′ y} → σ ⊢[ m ] x ⇛ x′ → σ ⊢[ m ] tsquash x y i0 ⇛ x′
  ⇛-tsquash1 : ∀ {x y y′} → σ ⊢[ m ] y ⇛ y′ → σ ⊢[ m ] tsquash x y i1 ⇛ y′
  ⇛-tsquash : ∀ {x x′ y y′ r r′}
    → σ ⊢[ m ] x ⇛ x′ → σ ⊢[ m ] y ⇛ y′ → σ ⊢[ m ] r ⇛ r′
    → σ ⊢[ m ] tsquash x y r ⇛ tsquash x′ y′ r′
  ⇛-ιtrec : ∀ {A B h f f′ a a′}
    → σ ⊢[ m ] f ⇛ f′ → σ ⊢[ m ] a ⇛ a′
    → σ ⊢[ m ] trec A B h f (tinc a) ⇛ app f′ a′
  ⇛-trec : ∀ {A A′ B B′ h h′ f f′ e e′}
    → σ ⊢[ m ] A ⇛ A′ → σ ⊢[ m ] B ⇛ B′ → σ ⊢[ m ] h ⇛ h′ → σ ⊢[ m ] f ⇛ f′ → σ ⊢[ m ] e ⇛ e′
    → σ ⊢[ m ] trec A B h f e ⇛ trec A′ B′ h′ f′ e′
  -- Set-quotient redexes and congruence.
  ⇛-quot : ∀ {A A′ R R′}
    → σ ⊢[ m ] A ⇛ A′ → σ ⊢[ m ] R ⇛ R′ → σ ⊢[ m ] quot A R ⇛ quot A′ R′
  ⇛-qcls : ∀ {a a′} → σ ⊢[ m ] a ⇛ a′ → σ ⊢[ m ] qcls a ⇛ qcls a′
  ⇛-qeq0 : ∀ {a a′ b rel} → σ ⊢[ m ] a ⇛ a′ → σ ⊢[ m ] qeq a b rel i0 ⇛ qcls a′
  ⇛-qeq1 : ∀ {a b b′ rel} → σ ⊢[ m ] b ⇛ b′ → σ ⊢[ m ] qeq a b rel i1 ⇛ qcls b′
  ⇛-qeq : ∀ {a a′ b b′ rel rel′ r r′}
    → σ ⊢[ m ] a ⇛ a′ → σ ⊢[ m ] b ⇛ b′ → σ ⊢[ m ] rel ⇛ rel′ → σ ⊢[ m ] r ⇛ r′
    → σ ⊢[ m ] qeq a b rel r ⇛ qeq a′ b′ rel′ r′
  ⇛-qsquash0 : ∀ {p p′ q} → σ ⊢[ m ] p ⇛ p′ → σ ⊢[ m ] qsquash p q i0 ⇛ p′
  ⇛-qsquash1 : ∀ {p q q′} → σ ⊢[ m ] q ⇛ q′ → σ ⊢[ m ] qsquash p q i1 ⇛ q′
  ⇛-qsquash : ∀ {p p′ q q′ r r′}
    → σ ⊢[ m ] p ⇛ p′ → σ ⊢[ m ] q ⇛ q′ → σ ⊢[ m ] r ⇛ r′
    → σ ⊢[ m ] qsquash p q r ⇛ qsquash p′ q′ r′
  ⇛-ιqind : ∀ {A R B h f f′ resp a a′}
    → σ ⊢[ m ] f ⇛ f′ → σ ⊢[ m ] a ⇛ a′
    → σ ⊢[ m ] qind A R B h f resp (qcls a) ⇛ app f′ a′
  ⇛-qind : ∀ {A A′ R R′ B B′ h h′ f f′ resp resp′ e e′}
    → σ ⊢[ m ] A ⇛ A′ → σ ⊢[ m ] R ⇛ R′ → σ ⊢[ m ] B ⇛ B′ → σ ⊢[ m ] h ⇛ h′
    → σ ⊢[ m ] f ⇛ f′ → σ ⊢[ m ] resp ⇛ resp′ → σ ⊢[ m ] e ⇛ e′
    → σ ⊢[ m ] qind A R B h f resp e ⇛ qind A′ R′ B′ h′ f′ resp′ e′
  ⇛-pdiscr : ∀ {b b′ p p′}
    → σ ⊢[ m ] b ⇛ b′ → σ ⊢[ m ] p ⇛ p′
    → σ ⊢[ m ] pdiscr b p ⇛ pdiscr b′ p′

data _⊢[_]_⇛L_ σ m where
  ⇛L-[] : σ ⊢[ m ] [] ⇛L []
  ⇛L-∷  : ∀ {t t′ ts ts′} → σ ⊢[ m ] t ⇛ t′ → σ ⊢[ m ] ts ⇛L ts′
    → σ ⊢[ m ] (t ∷ ts) ⇛L (t′ ∷ ts′)

------------------------------------------------------------------------
-- Reflexivity.
------------------------------------------------------------------------

mutual
  ⇛-refl : ∀ {σ m n} (t : Tm n) → σ ⊢[ m ] t ⇛ t
  ⇛-refl (var x) = ⇛-var
  ⇛-refl typ = ⇛-typ
  ⇛-refl (pi q A B) = ⇛-pi (⇛-refl A) (⇛-refl B)
  ⇛-refl (lam q A t) = ⇛-lam (⇛-refl A) (⇛-refl t)
  ⇛-refl (app f a) = ⇛-app (⇛-refl f) (⇛-refl a)
  ⇛-refl nat = ⇛-nat
  ⇛-refl ze = ⇛-ze
  ⇛-refl (su t) = ⇛-su (⇛-refl t)
  ⇛-refl unit = ⇛-unit
  ⇛-refl one = ⇛-one
  ⇛-refl empty = ⇛-empty
  ⇛-refl (dty i) = ⇛-dty
  ⇛-refl (ctor i j) = ⇛-ctor
  ⇛-refl (mData e P ars bs) = ⇛-mData (⇛-refl e) (⇛-refl P) (⇛L-refl bs)
  ⇛-refl (mNat e P z s) = ⇛-mNat (⇛-refl e) (⇛-refl P) (⇛-refl z) (⇛-refl s)
  ⇛-refl (mEmp e P) = ⇛-mEmp (⇛-refl e) (⇛-refl P)
  ⇛-refl (mUnit e P u) = ⇛-mUnit (⇛-refl e) (⇛-refl P) (⇛-refl u)
  ⇛-refl (idt A a b) = ⇛-idt (⇛-refl A) (⇛-refl a) (⇛-refl b)
  ⇛-refl rfl = ⇛-rfl
  ⇛-refl (rwt e P t) = ⇛-rwt (⇛-refl e) (⇛-refl P) (⇛-refl t)
  ⇛-refl (def i) = ⇛-def
  ⇛-refl (ann e A) = ⇛-annc (⇛-refl e) (⇛-refl A)
  ⇛-refl (prod A B) = ⇛-prod (⇛-refl A) (⇛-refl B)
  ⇛-refl (pair a b) = ⇛-pair (⇛-refl a) (⇛-refl b)
  ⇛-refl (letp e t) = ⇛-letp (⇛-refl e) (⇛-refl t)
  ⇛-refl (nu F) = ⇛-nu (⇛-refl F)
  ⇛-refl (unf s f) = ⇛-unf (⇛-refl s) (⇛-refl f)
  ⇛-refl (ucons s) = ⇛-ucons (⇛-refl s)
  ⇛-refl i64 = ⇛-i64
  ⇛-refl f32ty = ⇛-f32ty
  ⇛-refl (tensor d s) = ⇛-tensor (⇛-refl d) (⇛-refl s)
  ⇛-refl (addi x y) = ⇛-addi (⇛-refl x) (⇛-refl y)
  ⇛-refl (muli x y) = ⇛-muli (⇛-refl x) (⇛-refl y)
  ⇛-refl (addt t u) = ⇛-addt (⇛-refl t) (⇛-refl u)
  ⇛-refl (toi64 t) = ⇛-toi64 (⇛-refl t)
  ⇛-refl (packi x y) = ⇛-packi (⇛-refl x) (⇛-refl y)
  ⇛-refl (word op ts) = ⇛-word (⇛L-refl ts)
  ⇛-refl (f32 op ts) = ⇛-f32 (⇛L-refl ts)
  ⇛-refl ivl = ⇛-ivl
  ⇛-refl i0 = ⇛-i0
  ⇛-refl i1 = ⇛-i1
  ⇛-refl (pathP A a b) = ⇛-pathP (⇛-refl A) (⇛-refl a) (⇛-refl b)
  ⇛-refl (plam t) = ⇛-plam (⇛-refl t)
  ⇛-refl (papp p r) = ⇛-papp (⇛-refl p) (⇛-refl r)
  ⇛-refl (coe r s A e) = ⇛-coe (⇛-refl r) (⇛-refl s) (⇛-refl A) (⇛-refl e)
  ⇛-refl (hcom r s A x u0 u1 c) =
    ⇛-hcom (⇛-refl r) (⇛-refl s) (⇛-refl A) (⇛-refl x)
           (⇛-refl u0) (⇛-refl u1) (⇛-refl c)
  ⇛-refl (trunc A) = ⇛-trunc (⇛-refl A)
  ⇛-refl (tinc a) = ⇛-tinc (⇛-refl a)
  ⇛-refl (tsquash x y r) = ⇛-tsquash (⇛-refl x) (⇛-refl y) (⇛-refl r)
  ⇛-refl (trec A B h f e) = ⇛-trec (⇛-refl A) (⇛-refl B) (⇛-refl h) (⇛-refl f) (⇛-refl e)
  ⇛-refl (quot A R) = ⇛-quot (⇛-refl A) (⇛-refl R)
  ⇛-refl (qcls a) = ⇛-qcls (⇛-refl a)
  ⇛-refl (qeq a b rel r) = ⇛-qeq (⇛-refl a) (⇛-refl b) (⇛-refl rel) (⇛-refl r)
  ⇛-refl (qsquash p q r) = ⇛-qsquash (⇛-refl p) (⇛-refl q) (⇛-refl r)
  ⇛-refl (qind A R B h f resp e) =
    ⇛-qind (⇛-refl A) (⇛-refl R) (⇛-refl B) (⇛-refl h) (⇛-refl f) (⇛-refl resp) (⇛-refl e)
  ⇛-refl (pdiscr b p) = ⇛-pdiscr (⇛-refl b) (⇛-refl p)

  ⇛L-refl : ∀ {σ m n} (ts : List (Tm n)) → σ ⊢[ m ] ts ⇛L ts
  ⇛L-refl [] = ⇛L-[]
  ⇛L-refl (t ∷ ts) = ⇛L-∷ (⇛-refl t) (⇛L-refl ts)

------------------------------------------------------------------------
-- Mode monotonicity: only δ looks at the mode.
------------------------------------------------------------------------

mutual
  ⇛-mode : ∀ {σ m m′ n} {t u : Tm n} → m ≤ᵐ m′ → σ ⊢[ m ] t ⇛ u → σ ⊢[ m′ ] t ⇛ u
  ⇛-mode h (⇛-δ {d = d} lk al) = ⇛-δ lk (allowedDef-mono (Def.dmode d) h al)
  ⇛-mode h (⇛-β t a) = ⇛-β (⇛-mode h t) (⇛-mode h a)
  ⇛-mode h (⇛-ιz z) = ⇛-ιz (⇛-mode h z)
  ⇛-mode h (⇛-ιs u s) = ⇛-ιs (⇛-mode h u) (⇛-mode h s)
  ⇛-mode h (⇛-ιtt u) = ⇛-ιtt (⇛-mode h u)
  ⇛-mode h (⇛-ιrfl t) = ⇛-ιrfl (⇛-mode h t)
  ⇛-mode h (⇛-ann e) = ⇛-ann (⇛-mode h e)
  ⇛-mode h (⇛-ιletp a b t) = ⇛-ιletp (⇛-mode h a) (⇛-mode h b) (⇛-mode h t)
  ⇛-mode h (⇛-ιβp dh dt ds dA) =
    ⇛-ιβp (⇛-mode h dh) (⇛-mode h dt) (⇛-mode h ds) (⇛-mode h dA)
  ⇛-mode h (⇛-ιβ0 da db dA) = ⇛-ιβ0 (⇛-mode h da) (⇛-mode h db) (⇛-mode h dA)
  ⇛-mode h (⇛-ιβr dh dt ds) = ⇛-ιβr (⇛-mode h dh) (⇛-mode h dt) (⇛-mode h ds)
  ⇛-mode h (⇛-ιdata sp lk as b) = ⇛-ιdata sp lk (⇛L-mode h as) (⇛-mode h b)
  ⇛-mode h ⇛-var = ⇛-var
  ⇛-mode h ⇛-typ = ⇛-typ
  ⇛-mode h (⇛-pi A B) = ⇛-pi (⇛-mode h A) (⇛-mode h B)
  ⇛-mode h (⇛-lam A t) = ⇛-lam (⇛-mode h A) (⇛-mode h t)
  ⇛-mode h (⇛-app f a) = ⇛-app (⇛-mode h f) (⇛-mode h a)
  ⇛-mode h ⇛-nat = ⇛-nat
  ⇛-mode h ⇛-ze = ⇛-ze
  ⇛-mode h (⇛-su t) = ⇛-su (⇛-mode h t)
  ⇛-mode h ⇛-unit = ⇛-unit
  ⇛-mode h ⇛-one = ⇛-one
  ⇛-mode h ⇛-empty = ⇛-empty
  ⇛-mode h ⇛-dty = ⇛-dty
  ⇛-mode h ⇛-ctor = ⇛-ctor
  ⇛-mode h (⇛-mData e P bs) = ⇛-mData (⇛-mode h e) (⇛-mode h P) (⇛L-mode h bs)
  ⇛-mode h (⇛-mNat e P z s) =
    ⇛-mNat (⇛-mode h e) (⇛-mode h P) (⇛-mode h z) (⇛-mode h s)
  ⇛-mode h (⇛-mEmp e P) = ⇛-mEmp (⇛-mode h e) (⇛-mode h P)
  ⇛-mode h (⇛-mUnit e P u) = ⇛-mUnit (⇛-mode h e) (⇛-mode h P) (⇛-mode h u)
  ⇛-mode h (⇛-idt A a b) = ⇛-idt (⇛-mode h A) (⇛-mode h a) (⇛-mode h b)
  ⇛-mode h ⇛-rfl = ⇛-rfl
  ⇛-mode h (⇛-rwt e P t) = ⇛-rwt (⇛-mode h e) (⇛-mode h P) (⇛-mode h t)
  ⇛-mode h ⇛-def = ⇛-def
  ⇛-mode h (⇛-annc e A) = ⇛-annc (⇛-mode h e) (⇛-mode h A)
  ⇛-mode h (⇛-prod A B) = ⇛-prod (⇛-mode h A) (⇛-mode h B)
  ⇛-mode h (⇛-pair a b) = ⇛-pair (⇛-mode h a) (⇛-mode h b)
  ⇛-mode h (⇛-letp e t) = ⇛-letp (⇛-mode h e) (⇛-mode h t)
  ⇛-mode h (⇛-nu F) = ⇛-nu (⇛-mode h F)
  ⇛-mode h (⇛-unf s f) = ⇛-unf (⇛-mode h s) (⇛-mode h f)
  ⇛-mode h (⇛-ucons s) = ⇛-ucons (⇛-mode h s)
  ⇛-mode h ⇛-i64 = ⇛-i64
  ⇛-mode h ⇛-f32ty = ⇛-f32ty
  ⇛-mode h (⇛-tensor d s) = ⇛-tensor (⇛-mode h d) (⇛-mode h s)
  ⇛-mode h (⇛-addi x y) = ⇛-addi (⇛-mode h x) (⇛-mode h y)
  ⇛-mode h (⇛-muli x y) = ⇛-muli (⇛-mode h x) (⇛-mode h y)
  ⇛-mode h (⇛-addt t u) = ⇛-addt (⇛-mode h t) (⇛-mode h u)
  ⇛-mode h (⇛-toi64 t) = ⇛-toi64 (⇛-mode h t)
  ⇛-mode h (⇛-packi x y) = ⇛-packi (⇛-mode h x) (⇛-mode h y)
  ⇛-mode h (⇛-word ts) = ⇛-word (⇛L-mode h ts)
  ⇛-mode h (⇛-f32 ts) = ⇛-f32 (⇛L-mode h ts)
  ⇛-mode h (⇛-wred ts eq) = ⇛-wred (⇛L-mode h ts) eq
  ⇛-mode h (⇛-pβ t r) = ⇛-pβ (⇛-mode h t) (⇛-mode h r)
  ⇛-mode h ⇛-ivl = ⇛-ivl
  ⇛-mode h ⇛-i0 = ⇛-i0
  ⇛-mode h ⇛-i1 = ⇛-i1
  ⇛-mode h (⇛-pathP A a b) = ⇛-pathP (⇛-mode h A) (⇛-mode h a) (⇛-mode h b)
  ⇛-mode h (⇛-plam t) = ⇛-plam (⇛-mode h t)
  ⇛-mode h (⇛-papp p r) = ⇛-papp (⇛-mode h p) (⇛-mode h r)
  ⇛-mode h (⇛-coe00 e) = ⇛-coe00 (⇛-mode h e)
  ⇛-mode h (⇛-coe11 e) = ⇛-coe11 (⇛-mode h e)
  ⇛-mode h (⇛-coe-base opp cb e) = ⇛-coe-base opp cb (⇛-mode h e)
  ⇛-mode h (⇛-coe-prod opp B C e) = ⇛-coe-prod opp (⇛-mode h B) (⇛-mode h C) (⇛-mode h e)
  ⇛-mode h (⇛-coe-pi opp B C f) = ⇛-coe-pi opp (⇛-mode h B) (⇛-mode h C) (⇛-mode h f)
  ⇛-mode h (⇛-coe-pathP opp B a0 a1 p) =
    ⇛-coe-pathP opp (⇛-mode h B) (⇛-mode h a0) (⇛-mode h a1) (⇛-mode h p)
  ⇛-mode h (⇛-coe-trunc opp B e) = ⇛-coe-trunc opp (⇛-mode h B) (⇛-mode h e)
  ⇛-mode h (⇛-coe r s A e) = ⇛-coe (⇛-mode h r) (⇛-mode h s) (⇛-mode h A) (⇛-mode h e)
  ⇛-mode h (⇛-hcom00 x c) = ⇛-hcom00 (⇛-mode h x) (⇛-mode h c)
  ⇛-mode h (⇛-hcom11 x c) = ⇛-hcom11 (⇛-mode h x) (⇛-mode h c)
  ⇛-mode h (⇛-hcom01-0 u0) = ⇛-hcom01-0 (⇛-mode h u0)
  ⇛-mode h (⇛-hcom10-0 u0) = ⇛-hcom10-0 (⇛-mode h u0)
  ⇛-mode h (⇛-hcom01-1 u1) = ⇛-hcom01-1 (⇛-mode h u1)
  ⇛-mode h (⇛-hcom10-1 u1) = ⇛-hcom10-1 (⇛-mode h u1)
  ⇛-mode h (⇛-hcom r s A x u0 u1 c) =
    ⇛-hcom (⇛-mode h r) (⇛-mode h s) (⇛-mode h A) (⇛-mode h x)
           (⇛-mode h u0) (⇛-mode h u1) (⇛-mode h c)
  ⇛-mode h (⇛-trunc A) = ⇛-trunc (⇛-mode h A)
  ⇛-mode h (⇛-tinc a) = ⇛-tinc (⇛-mode h a)
  ⇛-mode h (⇛-tsquash0 x) = ⇛-tsquash0 (⇛-mode h x)
  ⇛-mode h (⇛-tsquash1 y) = ⇛-tsquash1 (⇛-mode h y)
  ⇛-mode h (⇛-tsquash x y r) = ⇛-tsquash (⇛-mode h x) (⇛-mode h y) (⇛-mode h r)
  ⇛-mode h (⇛-ιtrec f a) = ⇛-ιtrec (⇛-mode h f) (⇛-mode h a)
  ⇛-mode h (⇛-trec A B hp f e) =
    ⇛-trec (⇛-mode h A) (⇛-mode h B) (⇛-mode h hp) (⇛-mode h f) (⇛-mode h e)
  ⇛-mode h (⇛-quot A R) = ⇛-quot (⇛-mode h A) (⇛-mode h R)
  ⇛-mode h (⇛-qcls a) = ⇛-qcls (⇛-mode h a)
  ⇛-mode h (⇛-qeq0 a) = ⇛-qeq0 (⇛-mode h a)
  ⇛-mode h (⇛-qeq1 b) = ⇛-qeq1 (⇛-mode h b)
  ⇛-mode h (⇛-qeq a b rel r) =
    ⇛-qeq (⇛-mode h a) (⇛-mode h b) (⇛-mode h rel) (⇛-mode h r)
  ⇛-mode h (⇛-qsquash0 p) = ⇛-qsquash0 (⇛-mode h p)
  ⇛-mode h (⇛-qsquash1 q) = ⇛-qsquash1 (⇛-mode h q)
  ⇛-mode h (⇛-qsquash p q r) = ⇛-qsquash (⇛-mode h p) (⇛-mode h q) (⇛-mode h r)
  ⇛-mode h (⇛-ιqind f a) = ⇛-ιqind (⇛-mode h f) (⇛-mode h a)
  ⇛-mode h (⇛-qind A R B hp f resp e) =
    ⇛-qind (⇛-mode h A) (⇛-mode h R) (⇛-mode h B) (⇛-mode h hp)
           (⇛-mode h f) (⇛-mode h resp) (⇛-mode h e)
  ⇛-mode h (⇛-pdiscr b p) = ⇛-pdiscr (⇛-mode h b) (⇛-mode h p)

  ⇛L-mode : ∀ {σ m m′ n} {ts us : List (Tm n)} → m ≤ᵐ m′
    → σ ⊢[ m ] ts ⇛L us → σ ⊢[ m′ ] ts ⇛L us
  ⇛L-mode h ⇛L-[] = ⇛L-[]
  ⇛L-mode h (⇛L-∷ t ts) = ⇛L-∷ (⇛-mode h t) (⇛L-mode h ts)

------------------------------------------------------------------------
-- Renaming.
------------------------------------------------------------------------

mutual
  ⇛-ren : ∀ {σ m n k} (ρ : Fin n → Fin k) {t u : Tm n}
    → σ ⊢[ m ] t ⇛ u → σ ⊢[ m ] ren ρ t ⇛ ren ρ u
  ⇛-ren ρ (⇛-δ {d = d} lk al) rewrite closed-ren ρ (Def.dbody d) = ⇛-δ lk al
  ⇛-ren ρ (⇛-β {t′ = t′} {a′ = a′} t a) rewrite ren-inst ρ t′ a′ =
    ⇛-β (⇛-ren (lift ρ) t) (⇛-ren ρ a)
  ⇛-ren ρ (⇛-ιz z) = ⇛-ιz (⇛-ren ρ z)
  ⇛-ren ρ (⇛-ιs {u′ = u′} {s′ = s′} u s) rewrite ren-inst ρ s′ u′ =
    ⇛-ιs (⇛-ren ρ u) (⇛-ren (lift ρ) s)
  ⇛-ren ρ (⇛-ιtt u) = ⇛-ιtt (⇛-ren ρ u)
  ⇛-ren ρ (⇛-ιrfl t) = ⇛-ιrfl (⇛-ren ρ t)
  ⇛-ren ρ (⇛-ann e) = ⇛-ann (⇛-ren ρ e)
  ⇛-ren ρ (⇛-ιletp {a′ = a′} {b′ = b′} {t′ = t′} a b t) rewrite ren-inst₂ ρ t′ a′ b′ =
    ⇛-ιletp (⇛-ren ρ a) (⇛-ren ρ b) (⇛-ren (lift (lift ρ)) t)
  ⇛-ren ρ (⇛-ιβp {h′ = h′} {t′ = t′} {s′ = s′} dh dt ds dA)
    rewrite ren-inst ρ h′ s′ | ren-inst ρ t′ s′ =
    ⇛-ιβp (⇛-ren (lift ρ) dh) (⇛-ren (lift ρ) dt) (⇛-ren ρ ds) (⇛-ren ρ dA)
  ⇛-ren ρ (⇛-ιβ0 da db dA) = ⇛-ιβ0 (⇛-ren ρ da) (⇛-ren ρ db) (⇛-ren ρ dA)
  ⇛-ren ρ (⇛-ιβr dh dt ds) = ⇛-ιβr (⇛-ren ρ dh) (⇛-ren ρ dt) (⇛-ren ρ ds)
  ⇛-ren ρ (⇛-ιdata {as′ = as′} {bs = bs} {b′ = b′} sp lk as b)
    rewrite ren-appsFrom ρ b′ as′ =
    ⇛-ιdata (Spine-ren ρ sp) (lookupList-ren ρ bs _ lk) (⇛L-ren ρ as) (⇛-ren ρ b)
  ⇛-ren ρ ⇛-var = ⇛-var
  ⇛-ren ρ ⇛-typ = ⇛-typ
  ⇛-ren ρ (⇛-pi A B) = ⇛-pi (⇛-ren ρ A) (⇛-ren (lift ρ) B)
  ⇛-ren ρ (⇛-lam A t) = ⇛-lam (⇛-ren ρ A) (⇛-ren (lift ρ) t)
  ⇛-ren ρ (⇛-app f a) = ⇛-app (⇛-ren ρ f) (⇛-ren ρ a)
  ⇛-ren ρ ⇛-nat = ⇛-nat
  ⇛-ren ρ ⇛-ze = ⇛-ze
  ⇛-ren ρ (⇛-su t) = ⇛-su (⇛-ren ρ t)
  ⇛-ren ρ ⇛-unit = ⇛-unit
  ⇛-ren ρ ⇛-one = ⇛-one
  ⇛-ren ρ ⇛-empty = ⇛-empty
  ⇛-ren ρ ⇛-dty = ⇛-dty
  ⇛-ren ρ ⇛-ctor = ⇛-ctor
  ⇛-ren ρ (⇛-mData e P bs) =
    ⇛-mData (⇛-ren ρ e) (⇛-ren (lift ρ) P) (⇛L-ren ρ bs)
  ⇛-ren ρ (⇛-mNat e P z s) =
    ⇛-mNat (⇛-ren ρ e) (⇛-ren (lift ρ) P) (⇛-ren ρ z) (⇛-ren (lift ρ) s)
  ⇛-ren ρ (⇛-mEmp e P) = ⇛-mEmp (⇛-ren ρ e) (⇛-ren (lift ρ) P)
  ⇛-ren ρ (⇛-mUnit e P u) = ⇛-mUnit (⇛-ren ρ e) (⇛-ren (lift ρ) P) (⇛-ren ρ u)
  ⇛-ren ρ (⇛-idt A a b) = ⇛-idt (⇛-ren ρ A) (⇛-ren ρ a) (⇛-ren ρ b)
  ⇛-ren ρ ⇛-rfl = ⇛-rfl
  ⇛-ren ρ (⇛-rwt e P t) = ⇛-rwt (⇛-ren ρ e) (⇛-ren (lift ρ) P) (⇛-ren ρ t)
  ⇛-ren ρ ⇛-def = ⇛-def
  ⇛-ren ρ (⇛-annc e A) = ⇛-annc (⇛-ren ρ e) (⇛-ren ρ A)
  ⇛-ren ρ (⇛-prod A B) = ⇛-prod (⇛-ren ρ A) (⇛-ren ρ B)
  ⇛-ren ρ (⇛-pair a b) = ⇛-pair (⇛-ren ρ a) (⇛-ren ρ b)
  ⇛-ren ρ (⇛-letp e t) = ⇛-letp (⇛-ren ρ e) (⇛-ren (lift (lift ρ)) t)
  ⇛-ren ρ (⇛-nu F) = ⇛-nu (⇛-ren (lift ρ) F)
  ⇛-ren ρ (⇛-unf s f) = ⇛-unf (⇛-ren ρ s) (⇛-ren ρ f)
  ⇛-ren ρ (⇛-ucons s) = ⇛-ucons (⇛-ren ρ s)
  ⇛-ren ρ ⇛-i64 = ⇛-i64
  ⇛-ren ρ ⇛-f32ty = ⇛-f32ty
  ⇛-ren ρ (⇛-tensor d s) = ⇛-tensor (⇛-ren ρ d) (⇛-ren ρ s)
  ⇛-ren ρ (⇛-addi x y) = ⇛-addi (⇛-ren ρ x) (⇛-ren ρ y)
  ⇛-ren ρ (⇛-muli x y) = ⇛-muli (⇛-ren ρ x) (⇛-ren ρ y)
  ⇛-ren ρ (⇛-addt t u) = ⇛-addt (⇛-ren ρ t) (⇛-ren ρ u)
  ⇛-ren ρ (⇛-toi64 t) = ⇛-toi64 (⇛-ren ρ t)
  ⇛-ren ρ (⇛-packi x y) = ⇛-packi (⇛-ren ρ x) (⇛-ren ρ y)
  ⇛-ren ρ (⇛-word st) = ⇛-word (⇛L-ren ρ st)
  ⇛-ren ρ (⇛-f32 st) = ⇛-f32 (⇛L-ren ρ st)
  ⇛-ren ρ (⇛-wred {op = op} {ts′ = ts′} st eq) =
    ⇛-wred (⇛L-ren ρ st) (wordStep-ren ρ op ts′ eq)
  ⇛-ren ρ (⇛-pβ {t′ = t′} {r′ = r′} t r) rewrite ren-inst ρ t′ r′ =
    ⇛-pβ (⇛-ren (lift ρ) t) (⇛-ren ρ r)
  ⇛-ren ρ ⇛-ivl = ⇛-ivl
  ⇛-ren ρ ⇛-i0 = ⇛-i0
  ⇛-ren ρ ⇛-i1 = ⇛-i1
  ⇛-ren ρ (⇛-pathP A a b) = ⇛-pathP (⇛-ren (lift ρ) A) (⇛-ren ρ a) (⇛-ren ρ b)
  ⇛-ren ρ (⇛-plam t) = ⇛-plam (⇛-ren (lift ρ) t)
  ⇛-ren ρ (⇛-papp p r) = ⇛-papp (⇛-ren ρ p) (⇛-ren ρ r)
  ⇛-ren ρ (⇛-coe00 e) = ⇛-coe00 (⇛-ren ρ e)
  ⇛-ren ρ (⇛-coe11 e) = ⇛-coe11 (⇛-ren ρ e)
  ⇛-ren ρ (⇛-coe-base opp cb e) = ⇛-coe-base (OppEnd-ren ρ opp) (CoeBase-ren (lift ρ) cb) (⇛-ren ρ e)
  ⇛-ren ρ (⇛-coe-prod opp B C e) =
    ⇛-coe-prod (OppEnd-ren ρ opp) (⇛-ren (lift ρ) B) (⇛-ren (lift ρ) C) (⇛-ren ρ e)
  ⇛-ren ρ (⇛-coe-pi {r = r} {s = s} {q = q} {B′ = B′} {C′ = C′} {f′ = f′} opp B C f)
    rewrite ren-coePi ρ r s q B′ C′ f′ =
    ⇛-coe-pi (OppEnd-ren ρ opp) (⇛-ren (lift ρ) B) (⇛-ren (lift (lift ρ)) C) (⇛-ren ρ f)
  ⇛-ren ρ (⇛-coe-pathP {r = r} {s = s} {B′ = B′} {a0′ = a0′} {a1′ = a1′} {p′ = p′} opp B a0 a1 p)
    rewrite ren-coePathP ρ r s B′ a0′ a1′ p′ =
    ⇛-coe-pathP (OppEnd-ren ρ opp) (⇛-ren (lift (lift ρ)) B) (⇛-ren (lift ρ) a0) (⇛-ren (lift ρ) a1) (⇛-ren ρ p)
  ⇛-ren ρ (⇛-coe-trunc {r = r} {s = s} {B′ = B′} {e′ = e′} opp B e)
    rewrite ren-coeTrunc ρ r s B′ e′ =
    ⇛-coe-trunc (OppEnd-ren ρ opp) (⇛-ren (lift ρ) B) (⇛-ren ρ e)
  ⇛-ren ρ (⇛-coe r s A e) = ⇛-coe (⇛-ren ρ r) (⇛-ren ρ s) (⇛-ren (lift ρ) A) (⇛-ren ρ e)
  ⇛-ren ρ (⇛-hcom00 {x′ = x′} {c′ = c′} x c) rewrite ren-inst ρ c′ x′ =
    ⇛-hcom00 (⇛-ren ρ x) (⇛-ren (lift ρ) c)
  ⇛-ren ρ (⇛-hcom11 {x′ = x′} {c′ = c′} x c) rewrite ren-inst ρ c′ x′ =
    ⇛-hcom11 (⇛-ren ρ x) (⇛-ren (lift ρ) c)
  ⇛-ren ρ (⇛-hcom01-0 {u0′ = u0′} u0) rewrite ren-inst ρ u0′ i1 = ⇛-hcom01-0 (⇛-ren (lift ρ) u0)
  ⇛-ren ρ (⇛-hcom10-0 {u0′ = u0′} u0) rewrite ren-inst ρ u0′ i0 = ⇛-hcom10-0 (⇛-ren (lift ρ) u0)
  ⇛-ren ρ (⇛-hcom01-1 {u1′ = u1′} u1) rewrite ren-inst ρ u1′ i1 = ⇛-hcom01-1 (⇛-ren (lift ρ) u1)
  ⇛-ren ρ (⇛-hcom10-1 {u1′ = u1′} u1) rewrite ren-inst ρ u1′ i0 = ⇛-hcom10-1 (⇛-ren (lift ρ) u1)
  ⇛-ren ρ (⇛-hcom r s A x u0 u1 c) =
    ⇛-hcom (⇛-ren ρ r) (⇛-ren ρ s) (⇛-ren (lift ρ) A) (⇛-ren ρ x)
           (⇛-ren (lift ρ) u0) (⇛-ren (lift ρ) u1) (⇛-ren (lift ρ) c)
  ⇛-ren ρ (⇛-trunc A) = ⇛-trunc (⇛-ren ρ A)
  ⇛-ren ρ (⇛-tinc a) = ⇛-tinc (⇛-ren ρ a)
  ⇛-ren ρ (⇛-tsquash0 x) = ⇛-tsquash0 (⇛-ren ρ x)
  ⇛-ren ρ (⇛-tsquash1 y) = ⇛-tsquash1 (⇛-ren ρ y)
  ⇛-ren ρ (⇛-tsquash x y r) = ⇛-tsquash (⇛-ren ρ x) (⇛-ren ρ y) (⇛-ren ρ r)
  ⇛-ren ρ (⇛-ιtrec f a) = ⇛-ιtrec (⇛-ren ρ f) (⇛-ren ρ a)
  ⇛-ren ρ (⇛-trec A B h f e) =
    ⇛-trec (⇛-ren ρ A) (⇛-ren ρ B) (⇛-ren ρ h) (⇛-ren ρ f) (⇛-ren ρ e)
  ⇛-ren ρ (⇛-quot A R) = ⇛-quot (⇛-ren ρ A) (⇛-ren ρ R)
  ⇛-ren ρ (⇛-qcls a) = ⇛-qcls (⇛-ren ρ a)
  ⇛-ren ρ (⇛-qeq0 a) = ⇛-qeq0 (⇛-ren ρ a)
  ⇛-ren ρ (⇛-qeq1 b) = ⇛-qeq1 (⇛-ren ρ b)
  ⇛-ren ρ (⇛-qeq a b rel r) =
    ⇛-qeq (⇛-ren ρ a) (⇛-ren ρ b) (⇛-ren ρ rel) (⇛-ren ρ r)
  ⇛-ren ρ (⇛-qsquash0 p) = ⇛-qsquash0 (⇛-ren ρ p)
  ⇛-ren ρ (⇛-qsquash1 q) = ⇛-qsquash1 (⇛-ren ρ q)
  ⇛-ren ρ (⇛-qsquash p q r) = ⇛-qsquash (⇛-ren ρ p) (⇛-ren ρ q) (⇛-ren ρ r)
  ⇛-ren ρ (⇛-ιqind f a) = ⇛-ιqind (⇛-ren ρ f) (⇛-ren ρ a)
  ⇛-ren ρ (⇛-qind A R B h f resp e) =
    ⇛-qind (⇛-ren ρ A) (⇛-ren ρ R) (⇛-ren ρ B) (⇛-ren ρ h)
           (⇛-ren ρ f) (⇛-ren ρ resp) (⇛-ren ρ e)
  ⇛-ren ρ (⇛-pdiscr b p) = ⇛-pdiscr (⇛-ren ρ b) (⇛-ren ρ p)

  ⇛L-ren : ∀ {σ m n k} (ρ : Fin n → Fin k) {ts us : List (Tm n)}
    → σ ⊢[ m ] ts ⇛L us → σ ⊢[ m ] renList ρ ts ⇛L renList ρ us
  ⇛L-ren ρ ⇛L-[] = ⇛L-[]
  ⇛L-ren ρ (⇛L-∷ t ts) = ⇛L-∷ (⇛-ren ρ t) (⇛L-ren ρ ts)

------------------------------------------------------------------------
-- Substitution: both the term and the substitution may reduce.
------------------------------------------------------------------------

_⊢[_]_⇛σ_ : ∀ {n k} → Sig → Mode → (Fin n → Tm k) → (Fin n → Tm k) → Set
σ ⊢[ m ] τ ⇛σ τ′ = ∀ x → σ ⊢[ m ] τ x ⇛ τ′ x

⇛σ-lifts : ∀ {σ m n k} {τ τ′ : Fin n → Tm k}
  → σ ⊢[ m ] τ ⇛σ τ′ → σ ⊢[ m ] lifts τ ⇛σ lifts τ′
⇛σ-lifts h zero    = ⇛-var
⇛σ-lifts h (suc i) = ⇛-ren suc (h i)

mutual
  ⇛-sub : ∀ {σ m n k} {τ τ′ : Fin n → Tm k} {t u : Tm n}
    → σ ⊢[ m ] τ ⇛σ τ′ → σ ⊢[ m ] t ⇛ u → σ ⊢[ m ] sub τ t ⇛ sub τ′ u
  ⇛-sub {τ′ = τ′} h (⇛-δ {d = d} lk al) rewrite closed-sub τ′ (Def.dbody d) = ⇛-δ lk al
  ⇛-sub {τ′ = τ′} h (⇛-β {t′ = t′} {a′ = a′} t a) rewrite sub-inst τ′ t′ a′ =
    ⇛-β (⇛-sub (⇛σ-lifts h) t) (⇛-sub h a)
  ⇛-sub h (⇛-ιz z) = ⇛-ιz (⇛-sub h z)
  ⇛-sub {τ′ = τ′} h (⇛-ιs {u′ = u′} {s′ = s′} u s) rewrite sub-inst τ′ s′ u′ =
    ⇛-ιs (⇛-sub h u) (⇛-sub (⇛σ-lifts h) s)
  ⇛-sub h (⇛-ιtt u) = ⇛-ιtt (⇛-sub h u)
  ⇛-sub h (⇛-ιrfl t) = ⇛-ιrfl (⇛-sub h t)
  ⇛-sub h (⇛-ann e) = ⇛-ann (⇛-sub h e)
  ⇛-sub {τ′ = τ′} h (⇛-ιletp {a′ = a′} {b′ = b′} {t′ = t′} a b t) rewrite sub-inst₂ τ′ t′ a′ b′ =
    ⇛-ιletp (⇛-sub h a) (⇛-sub h b) (⇛-sub (⇛σ-lifts (⇛σ-lifts h)) t)
  ⇛-sub {τ′ = τ′} h (⇛-ιβp {h′ = h′} {t′ = t′} {s′ = s′} dh dt ds dA)
    rewrite sub-inst τ′ h′ s′ | sub-inst τ′ t′ s′ =
    ⇛-ιβp (⇛-sub (⇛σ-lifts h) dh) (⇛-sub (⇛σ-lifts h) dt) (⇛-sub h ds) (⇛-sub h dA)
  ⇛-sub h (⇛-ιβ0 da db dA) = ⇛-ιβ0 (⇛-sub h da) (⇛-sub h db) (⇛-sub h dA)
  ⇛-sub h (⇛-ιβr dh dt ds) = ⇛-ιβr (⇛-sub h dh) (⇛-sub h dt) (⇛-sub h ds)
  ⇛-sub {τ′ = τ′} h (⇛-ιdata {as′ = as′} {bs = bs} {b′ = b′} sp lk as b)
    rewrite sub-appsFrom τ′ b′ as′ =
    ⇛-ιdata (Spine-sub _ sp) (lookupList-sub _ bs _ lk) (⇛L-sub h as) (⇛-sub h b)
  ⇛-sub h (⇛-var {x}) = h x
  ⇛-sub h ⇛-typ = ⇛-typ
  ⇛-sub h (⇛-pi A B) = ⇛-pi (⇛-sub h A) (⇛-sub (⇛σ-lifts h) B)
  ⇛-sub h (⇛-lam A t) = ⇛-lam (⇛-sub h A) (⇛-sub (⇛σ-lifts h) t)
  ⇛-sub h (⇛-app f a) = ⇛-app (⇛-sub h f) (⇛-sub h a)
  ⇛-sub h ⇛-nat = ⇛-nat
  ⇛-sub h ⇛-ze = ⇛-ze
  ⇛-sub h (⇛-su t) = ⇛-su (⇛-sub h t)
  ⇛-sub h ⇛-unit = ⇛-unit
  ⇛-sub h ⇛-one = ⇛-one
  ⇛-sub h ⇛-empty = ⇛-empty
  ⇛-sub h ⇛-dty = ⇛-dty
  ⇛-sub h ⇛-ctor = ⇛-ctor
  ⇛-sub h (⇛-mData e P bs) =
    ⇛-mData (⇛-sub h e) (⇛-sub (⇛σ-lifts h) P) (⇛L-sub h bs)
  ⇛-sub h (⇛-mNat e P z s) =
    ⇛-mNat (⇛-sub h e) (⇛-sub (⇛σ-lifts h) P) (⇛-sub h z) (⇛-sub (⇛σ-lifts h) s)
  ⇛-sub h (⇛-mEmp e P) = ⇛-mEmp (⇛-sub h e) (⇛-sub (⇛σ-lifts h) P)
  ⇛-sub h (⇛-mUnit e P u) = ⇛-mUnit (⇛-sub h e) (⇛-sub (⇛σ-lifts h) P) (⇛-sub h u)
  ⇛-sub h (⇛-idt A a b) = ⇛-idt (⇛-sub h A) (⇛-sub h a) (⇛-sub h b)
  ⇛-sub h ⇛-rfl = ⇛-rfl
  ⇛-sub h (⇛-rwt e P t) = ⇛-rwt (⇛-sub h e) (⇛-sub (⇛σ-lifts h) P) (⇛-sub h t)
  ⇛-sub h ⇛-def = ⇛-def
  ⇛-sub h (⇛-annc e A) = ⇛-annc (⇛-sub h e) (⇛-sub h A)
  ⇛-sub h (⇛-prod A B) = ⇛-prod (⇛-sub h A) (⇛-sub h B)
  ⇛-sub h (⇛-pair a b) = ⇛-pair (⇛-sub h a) (⇛-sub h b)
  ⇛-sub h (⇛-letp e t) = ⇛-letp (⇛-sub h e) (⇛-sub (⇛σ-lifts (⇛σ-lifts h)) t)
  ⇛-sub h (⇛-nu F) = ⇛-nu (⇛-sub (⇛σ-lifts h) F)
  ⇛-sub h (⇛-unf s f) = ⇛-unf (⇛-sub h s) (⇛-sub h f)
  ⇛-sub h (⇛-ucons s) = ⇛-ucons (⇛-sub h s)
  ⇛-sub h ⇛-i64 = ⇛-i64
  ⇛-sub h ⇛-f32ty = ⇛-f32ty
  ⇛-sub h (⇛-tensor d s) = ⇛-tensor (⇛-sub h d) (⇛-sub h s)
  ⇛-sub h (⇛-addi x y) = ⇛-addi (⇛-sub h x) (⇛-sub h y)
  ⇛-sub h (⇛-muli x y) = ⇛-muli (⇛-sub h x) (⇛-sub h y)
  ⇛-sub h (⇛-addt t u) = ⇛-addt (⇛-sub h t) (⇛-sub h u)
  ⇛-sub h (⇛-toi64 t) = ⇛-toi64 (⇛-sub h t)
  ⇛-sub h (⇛-packi x y) = ⇛-packi (⇛-sub h x) (⇛-sub h y)
  ⇛-sub h (⇛-word st) = ⇛-word (⇛L-sub h st)
  ⇛-sub h (⇛-f32 st) = ⇛-f32 (⇛L-sub h st)
  ⇛-sub {τ′ = τ′} h (⇛-wred {op = op} {ts′ = ts′} st eq) =
    ⇛-wred (⇛L-sub h st) (wordStep-sub τ′ op ts′ eq)
  ⇛-sub {τ′ = τ′} h (⇛-pβ {t′ = t′} {r′ = r′} t r) rewrite sub-inst τ′ t′ r′ =
    ⇛-pβ (⇛-sub (⇛σ-lifts h) t) (⇛-sub h r)
  ⇛-sub h ⇛-ivl = ⇛-ivl
  ⇛-sub h ⇛-i0 = ⇛-i0
  ⇛-sub h ⇛-i1 = ⇛-i1
  ⇛-sub h (⇛-pathP A a b) = ⇛-pathP (⇛-sub (⇛σ-lifts h) A) (⇛-sub h a) (⇛-sub h b)
  ⇛-sub h (⇛-plam t) = ⇛-plam (⇛-sub (⇛σ-lifts h) t)
  ⇛-sub h (⇛-papp p r) = ⇛-papp (⇛-sub h p) (⇛-sub h r)
  ⇛-sub h (⇛-coe00 e) = ⇛-coe00 (⇛-sub h e)
  ⇛-sub h (⇛-coe11 e) = ⇛-coe11 (⇛-sub h e)
  ⇛-sub {τ = τ} {τ′ = τ′} h (⇛-coe-base {r = opp-r} opp cb e) with opp
  ... | opp-01 = ⇛-coe-base opp-01 (CoeBase-sub (lifts τ) cb) (⇛-sub h e)
  ... | opp-10 = ⇛-coe-base opp-10 (CoeBase-sub (lifts τ) cb) (⇛-sub h e)
  ⇛-sub h (⇛-coe-prod opp B C e) with opp
  ... | opp-01 = ⇛-coe-prod opp-01 (⇛-sub (⇛σ-lifts h) B) (⇛-sub (⇛σ-lifts h) C) (⇛-sub h e)
  ... | opp-10 = ⇛-coe-prod opp-10 (⇛-sub (⇛σ-lifts h) B) (⇛-sub (⇛σ-lifts h) C) (⇛-sub h e)
  ⇛-sub {τ′ = τ′} h (⇛-coe-pi {q = q} {B′ = B′} {C′ = C′} {f′ = f′} opp B C f) with opp
  ... | opp-01 rewrite sub-coePi τ′ i0 i1 q B′ C′ f′ =
    ⇛-coe-pi opp-01 (⇛-sub (⇛σ-lifts h) B) (⇛-sub (⇛σ-lifts (⇛σ-lifts h)) C) (⇛-sub h f)
  ... | opp-10 rewrite sub-coePi τ′ i1 i0 q B′ C′ f′ =
    ⇛-coe-pi opp-10 (⇛-sub (⇛σ-lifts h) B) (⇛-sub (⇛σ-lifts (⇛σ-lifts h)) C) (⇛-sub h f)
  ⇛-sub {τ′ = τ′} h (⇛-coe-pathP {B′ = B′} {a0′ = a0′} {a1′ = a1′} {p′ = p′} opp B a0 a1 p) with opp
  ... | opp-01 rewrite sub-coePathP τ′ i0 i1 B′ a0′ a1′ p′ =
    ⇛-coe-pathP opp-01 (⇛-sub (⇛σ-lifts (⇛σ-lifts h)) B) (⇛-sub (⇛σ-lifts h) a0) (⇛-sub (⇛σ-lifts h) a1) (⇛-sub h p)
  ... | opp-10 rewrite sub-coePathP τ′ i1 i0 B′ a0′ a1′ p′ =
    ⇛-coe-pathP opp-10 (⇛-sub (⇛σ-lifts (⇛σ-lifts h)) B) (⇛-sub (⇛σ-lifts h) a0) (⇛-sub (⇛σ-lifts h) a1) (⇛-sub h p)
  ⇛-sub {τ′ = τ′} h (⇛-coe-trunc {B′ = B′} {e′ = e′} opp B e) with opp
  ... | opp-01 rewrite sub-coeTrunc τ′ i0 i1 B′ e′ =
    ⇛-coe-trunc opp-01 (⇛-sub (⇛σ-lifts h) B) (⇛-sub h e)
  ... | opp-10 rewrite sub-coeTrunc τ′ i1 i0 B′ e′ =
    ⇛-coe-trunc opp-10 (⇛-sub (⇛σ-lifts h) B) (⇛-sub h e)
  ⇛-sub h (⇛-coe r s A e) = ⇛-coe (⇛-sub h r) (⇛-sub h s) (⇛-sub (⇛σ-lifts h) A) (⇛-sub h e)
  ⇛-sub {τ′ = τ′} h (⇛-hcom00 {x′ = x′} {c′ = c′} x c) rewrite sub-inst τ′ c′ x′ =
    ⇛-hcom00 (⇛-sub h x) (⇛-sub (⇛σ-lifts h) c)
  ⇛-sub {τ′ = τ′} h (⇛-hcom11 {x′ = x′} {c′ = c′} x c) rewrite sub-inst τ′ c′ x′ =
    ⇛-hcom11 (⇛-sub h x) (⇛-sub (⇛σ-lifts h) c)
  ⇛-sub {τ′ = τ′} h (⇛-hcom01-0 {u0′ = u0′} u0) rewrite sub-inst τ′ u0′ i1 =
    ⇛-hcom01-0 (⇛-sub (⇛σ-lifts h) u0)
  ⇛-sub {τ′ = τ′} h (⇛-hcom10-0 {u0′ = u0′} u0) rewrite sub-inst τ′ u0′ i0 =
    ⇛-hcom10-0 (⇛-sub (⇛σ-lifts h) u0)
  ⇛-sub {τ′ = τ′} h (⇛-hcom01-1 {u1′ = u1′} u1) rewrite sub-inst τ′ u1′ i1 =
    ⇛-hcom01-1 (⇛-sub (⇛σ-lifts h) u1)
  ⇛-sub {τ′ = τ′} h (⇛-hcom10-1 {u1′ = u1′} u1) rewrite sub-inst τ′ u1′ i0 =
    ⇛-hcom10-1 (⇛-sub (⇛σ-lifts h) u1)
  ⇛-sub h (⇛-hcom r s A x u0 u1 c) =
    ⇛-hcom (⇛-sub h r) (⇛-sub h s) (⇛-sub (⇛σ-lifts h) A) (⇛-sub h x)
           (⇛-sub (⇛σ-lifts h) u0) (⇛-sub (⇛σ-lifts h) u1) (⇛-sub (⇛σ-lifts h) c)
  ⇛-sub h (⇛-trunc A) = ⇛-trunc (⇛-sub h A)
  ⇛-sub h (⇛-tinc a) = ⇛-tinc (⇛-sub h a)
  ⇛-sub h (⇛-tsquash0 x) = ⇛-tsquash0 (⇛-sub h x)
  ⇛-sub h (⇛-tsquash1 y) = ⇛-tsquash1 (⇛-sub h y)
  ⇛-sub h (⇛-tsquash x y r) = ⇛-tsquash (⇛-sub h x) (⇛-sub h y) (⇛-sub h r)
  ⇛-sub h (⇛-ιtrec f a) = ⇛-ιtrec (⇛-sub h f) (⇛-sub h a)
  ⇛-sub h (⇛-trec A B hp f e) =
    ⇛-trec (⇛-sub h A) (⇛-sub h B) (⇛-sub h hp) (⇛-sub h f) (⇛-sub h e)
  ⇛-sub h (⇛-quot A R) = ⇛-quot (⇛-sub h A) (⇛-sub h R)
  ⇛-sub h (⇛-qcls a) = ⇛-qcls (⇛-sub h a)
  ⇛-sub h (⇛-qeq0 a) = ⇛-qeq0 (⇛-sub h a)
  ⇛-sub h (⇛-qeq1 b) = ⇛-qeq1 (⇛-sub h b)
  ⇛-sub h (⇛-qeq a b rel r) =
    ⇛-qeq (⇛-sub h a) (⇛-sub h b) (⇛-sub h rel) (⇛-sub h r)
  ⇛-sub h (⇛-qsquash0 p) = ⇛-qsquash0 (⇛-sub h p)
  ⇛-sub h (⇛-qsquash1 q) = ⇛-qsquash1 (⇛-sub h q)
  ⇛-sub h (⇛-qsquash p q r) = ⇛-qsquash (⇛-sub h p) (⇛-sub h q) (⇛-sub h r)
  ⇛-sub h (⇛-ιqind f a) = ⇛-ιqind (⇛-sub h f) (⇛-sub h a)
  ⇛-sub h (⇛-qind A R B hp f resp e) =
    ⇛-qind (⇛-sub h A) (⇛-sub h R) (⇛-sub h B) (⇛-sub h hp)
           (⇛-sub h f) (⇛-sub h resp) (⇛-sub h e)
  ⇛-sub h (⇛-pdiscr b p) = ⇛-pdiscr (⇛-sub h b) (⇛-sub h p)

  ⇛L-sub : ∀ {σ m n k} {τ τ′ : Fin n → Tm k} {ts us : List (Tm n)}
    → σ ⊢[ m ] τ ⇛σ τ′ → σ ⊢[ m ] ts ⇛L us → σ ⊢[ m ] subList τ ts ⇛L subList τ′ us
  ⇛L-sub h ⇛L-[] = ⇛L-[]
  ⇛L-sub h (⇛L-∷ t ts) = ⇛L-∷ (⇛-sub h t) (⇛L-sub h ts)

⇛σ-refl : ∀ {σ m n k} (τ : Fin n → Tm k) → σ ⊢[ m ] τ ⇛σ τ
⇛σ-refl τ x = ⇛-refl (τ x)

⇛σ-inst : ∀ {σ m n} {a a′ : Tm n}
  → σ ⊢[ m ] a ⇛ a′ → σ ⊢[ m ] instσ a ⇛σ instσ a′
⇛σ-inst d zero    = d
⇛σ-inst d (suc i) = ⇛-var

⇛-inst : ∀ {σ m n} {t t′ : Tm (suc n)} {a a′ : Tm n}
  → σ ⊢[ m ] t ⇛ t′ → σ ⊢[ m ] a ⇛ a′ → σ ⊢[ m ] inst t a ⇛ inst t′ a′
⇛-inst dt da = ⇛-sub (⇛σ-inst da) dt

⇛-inst₂ : ∀ {σ m n} {t t′ : Tm (suc (suc n))} {a a′ b b′ : Tm n}
  → σ ⊢[ m ] t ⇛ t′ → σ ⊢[ m ] a ⇛ a′ → σ ⊢[ m ] b ⇛ b′
  → σ ⊢[ m ] inst₂ t a b ⇛ inst₂ t′ a′ b′
⇛-inst₂ dt da db = ⇛-inst (⇛-inst dt (⇛-ren suc db)) da

-- Reduce only the substituted terms, or only the term.
⇛-sub-l : ∀ {σ m n k} {τ τ′ : Fin n → Tm k} (t : Tm n)
  → σ ⊢[ m ] τ ⇛σ τ′ → σ ⊢[ m ] sub τ t ⇛ sub τ′ t
⇛-sub-l t h = ⇛-sub h (⇛-refl t)

⇛-sub-r : ∀ {σ m n k} (τ : Fin n → Tm k) {t u : Tm n}
  → σ ⊢[ m ] t ⇛ u → σ ⊢[ m ] sub τ t ⇛ sub τ u
⇛-sub-r τ d = ⇛-sub (⇛σ-refl τ) d

------------------------------------------------------------------------
-- Complete development: contract every redex present in t.
------------------------------------------------------------------------

devDef′ : ∀ {n} → ℕ → Def → Bool → Tm n
devDef′ i d true  = closed (Def.dbody d)
devDef′ i d false = def i

devDef : ∀ {n} → Mode → ℕ → Result Def → Tm n
devDef m i (fail _) = def i
devDef m i (ok d)   = devDef′ i d (allowedDef (Def.dmode d) m)

-- mData: the redex is contracted iff the scrutinee is a constructor
-- application with a branch. The arguments of the developed scrutinee
-- are read back with unspine (dev-Spine: they are the developed
-- arguments), and the branch is read from the developed branch list.
devData′ : ∀ {n} → List (Tm n) → Result (Tm n) → Tm n → Tm (suc n) → List ℕ → List (Tm n) → Tm n
devData′ as′ (ok b′)   _  _  _ _   = appsFrom b′ as′
devData′ as′ (fail _)  e′ P′ ars bs′ = mData e′ P′ ars bs′

devData : ∀ {n} → Tm n × List (Tm n) → Tm n → Tm (suc n) → List ℕ → List (Tm n) → Tm n
devData (ctor i j , _) e′ P′ ars bs′ =
  devData′ (proj₂ (unspine e′)) (lookupList bs′ j) e′ P′ ars bs′
devData _ e′ P′ ars bs′ = mData e′ P′ ars bs′

devCoeWBool : ∀ {n} → Tm n → Tm n → List (Tm (suc n)) → Tm (suc n) → Tm n → Tm n
devCoeWBool _ _ []      _  e′ = e′
devCoeWBool r s (_ ∷ _) A′ e′ = coe r s A′ e′

devCoePiOf : ∀ {n} → Tm n → Tm n → Tm (suc n) → Tm (suc n) → Tm n → Tm n
devCoePiOf r s (pi q _ _) (pi _ B′ C′) f′ = coePi r s q B′ C′ f′
devCoePiOf r s _          A′           f′ = coe r s A′ f′

devCoeProdOf : ∀ {n} → Tm n → Tm n → Tm (suc n) → Tm (suc n) → Tm n → Tm n
devCoeProdOf r s (prod _ _) (prod B′ C′) e′ =
  pair (coe r s B′ (fstTm e′)) (coe r s C′ (sndTm e′))
devCoeProdOf r s _ A′ e′ = coe r s A′ e′

devCoePathPOf : ∀ {n} → Tm n → Tm n → Tm (suc n) → Tm (suc n) → Tm n → Tm n
devCoePathPOf r s (pathP _ _ _) (pathP B′ a0′ a1′) p′ = coePathP r s B′ a0′ a1′ p′
devCoePathPOf r s _             A′                 p′ = coe r s A′ p′

devCoeTruncOf : ∀ {n} → Tm n → Tm n → Tm (suc n) → Tm (suc n) → Tm n → Tm n
devCoeTruncOf r s (trunc _) (trunc B′) e′ = coeTrunc r s B′ e′
devCoeTruncOf r s _         A′         e′ = coe r s A′ e′

devCoeWordOf : ∀ {n} → Tm n → Tm n → Tm (suc n) → Tm (suc n) → Tm n → Tm n
devCoeWordOf r s (word op ts) A′ e′ =
  if wop≡ᵇ op wbool then devCoeWBool r s ts A′ e′
  else coe r s A′ e′
devCoeWordOf r s _ A′ e′ = coe r s A′ e′

devCoeOpp : ∀ {n} → Tm n → Tm n → Tm (suc n) → Tm (suc n) → Tm n → Tm n
devCoeOpp r s A A′ e′ =
  if (tmTag A ≡ᵇ 2) then devCoePiOf r s A A′ e′
  else if (tmTag A ≡ᵇ 22) then devCoeProdOf r s A A′ e′
  else if (tmTag A ≡ᵇ 43) then devCoePathPOf r s A A′ e′
  else if (tmTag A ≡ᵇ 48) then devCoeTruncOf r s A A′ e′
  else if (tmTag A ≡ᵇ 38) then devCoeWordOf r s A A′ e′
  else if (tmTag A ≡ᵇ 5) then e′
  else if (tmTag A ≡ᵇ 8) then e′
  else if (tmTag A ≡ᵇ 10) then e′
  else if (tmTag A ≡ᵇ 11) then e′
  else if (tmTag A ≡ᵇ 30) then e′
  else coe r s A′ e′

devCoe : ∀ {n} → Tm n → Tm n → Tm (suc n) → Tm n → Tm n → Tm (suc n) → Tm n → Tm n
devCoe r s A r′ s′ A′ e′ =
  if (tmTag r ≡ᵇ 41) then
    (if (tmTag s ≡ᵇ 41) then e′
     else if (tmTag s ≡ᵇ 42) then devCoeOpp i0 i1 A A′ e′
     else coe r′ s′ A′ e′)
  else if (tmTag r ≡ᵇ 42) then
    (if (tmTag s ≡ᵇ 42) then e′
     else if (tmTag s ≡ᵇ 41) then devCoeOpp i1 i0 A A′ e′
     else coe r′ s′ A′ e′)
  else coe r′ s′ A′ e′

devHcom : ∀ {n} → Tm n → Tm n → Tm n → Tm n → Tm n → Tm (suc n) → Tm n → Tm (suc n) → Tm (suc n) → Tm (suc n) → Tm n
devHcom r s x r′ s′ A′ x′ u0′ u1′ c′ =
  if (tmTag r ≡ᵇ 41) then
    (if (tmTag s ≡ᵇ 41) then inst c′ x′
     else if (tmTag s ≡ᵇ 42) then
       (if (tmTag x ≡ᵇ 41) then inst u0′ i1
        else if (tmTag x ≡ᵇ 42) then inst u1′ i1
        else hcom i0 i1 A′ x′ u0′ u1′ c′)
     else hcom r′ s′ A′ x′ u0′ u1′ c′)
  else if (tmTag r ≡ᵇ 42) then
    (if (tmTag s ≡ᵇ 42) then inst c′ x′
     else if (tmTag s ≡ᵇ 41) then
       (if (tmTag x ≡ᵇ 41) then inst u0′ i0
        else if (tmTag x ≡ᵇ 42) then inst u1′ i0
        else hcom i1 i0 A′ x′ u0′ u1′ c′)
     else hcom r′ s′ A′ x′ u0′ u1′ c′)
  else hcom r′ s′ A′ x′ u0′ u1′ c′

devTsquash : ∀ {n} → Tm n → Tm n → Tm n → Tm n → Tm n
devTsquash r x′ y′ r′ =
  if (tmTag r ≡ᵇ 41) then x′
  else if (tmTag r ≡ᵇ 42) then y′
  else tsquash x′ y′ r′

devTrecOf : ∀ {n} → Tm n → Tm n → Tm n → Tm n → Tm n → Tm n → Tm n
devTrecOf (tinc _) _  _  _  f′ (tinc a′) = app f′ a′
devTrecOf _        A′ B′ h′ f′ e′        = trec A′ B′ h′ f′ e′

devTrec : ∀ {n} → Tm n → Tm n → Tm n → Tm n → Tm n → Tm n → Tm n
devTrec e A′ B′ h′ f′ e′ =
  if (tmTag e ≡ᵇ 49) then devTrecOf e A′ B′ h′ f′ e′
  else trec A′ B′ h′ f′ e′

devQeq : ∀ {n} → Tm n → Tm n → Tm n → Tm n → Tm n → Tm n
devQeq r a′ b′ rel′ r′ =
  if (tmTag r ≡ᵇ 41) then qcls a′
  else if (tmTag r ≡ᵇ 42) then qcls b′
  else qeq a′ b′ rel′ r′

devQsquash : ∀ {n} → Tm n → Tm n → Tm n → Tm n → Tm n
devQsquash r p′ q′ r′ =
  if (tmTag r ≡ᵇ 41) then p′
  else if (tmTag r ≡ᵇ 42) then q′
  else qsquash p′ q′ r′

devQindOf : ∀ {n} → Tm n → Tm n → Tm n → Tm n → Tm n → Tm n → Tm n → Tm n → Tm n
devQindOf (qcls _) _  _  _  _  f′ _     (qcls a′) = app f′ a′
devQindOf _        A′ R′ B′ h′ f′ resp′ e′        = qind A′ R′ B′ h′ f′ resp′ e′

devQind : ∀ {n} → Tm n → Tm n → Tm n → Tm n → Tm n → Tm n → Tm n → Tm n → Tm n
devQind e A′ R′ B′ h′ f′ resp′ e′ =
  if (tmTag e ≡ᵇ 53) then devQindOf e A′ R′ B′ h′ f′ resp′ e′
  else qind A′ R′ B′ h′ f′ resp′ e′

mutual
  -- The λ-body is split before the index, and the index is split by
  -- `with`, so a `suc` index reduces. A nested `var zero` pattern next
  -- to a catch-all does not.
  dev-unf-var0 : ∀ {n} → Sig → Mode → Tm n → Qty → Tm n → Tm n
  dev-unf-var0 σ m (pair a b) q A =
    pair (dev σ m a) (unf (dev σ m b) (lam q (dev σ m A) (var zero)))
  dev-unf-var0 σ m s q A =
    ucons (unf (dev σ m s) (lam q (dev σ m A) (var zero)))

  dev-unf-var : ∀ {n} → Sig → Mode → Tm n → Qty → Tm n → Fin (suc n) → Tm n
  dev-unf-var σ m s q A Fin.zero = dev-unf-var0 σ m s q A
  dev-unf-var σ m s q A (Fin.suc j) =
    ucons (unf (dev σ m s) (lam q (dev σ m A) (var (Fin.suc j))))

  dev-unf-lam : ∀ {n} → Sig → Mode → Tm n → Qty → Tm n → Tm (suc n) → Tm n
  dev-unf-lam σ m s q A (pair h t) =
    pair (inst (dev σ m h) (dev σ m s))
         (unf (inst (dev σ m t) (dev σ m s))
              (lam q (dev σ m A) (pair (dev σ m h) (dev σ m t))))
  dev-unf-lam σ m s q A (var i) = dev-unf-var σ m s q A i
  dev-unf-lam σ m s q A b =
    ucons (unf (dev σ m s) (lam q (dev σ m A) (dev σ m b)))

  dev : ∀ {n} → Sig → Mode → Tm n → Tm n
  dev σ m (var x) = var x
  dev σ m typ = typ
  dev σ m (pi q A B) = pi q (dev σ m A) (dev σ m B)
  dev σ m (lam q A t) = lam q (dev σ m A) (dev σ m t)
  dev σ m (app (lam q A t) a) = inst (dev σ m t) (dev σ m a)
  dev σ m (app f a) = app (dev σ m f) (dev σ m a)
  dev σ m nat = nat
  dev σ m ze = ze
  dev σ m (su t) = su (dev σ m t)
  dev σ m unit = unit
  dev σ m one = one
  dev σ m empty = empty
  dev σ m (dty i) = dty i
  dev σ m (ctor i j) = ctor i j
  dev σ m (mData e P ars bs) = devData (unspine e) (dev σ m e) (dev σ m P) ars (devL σ m bs)
  dev σ m (mNat ze P z s) = dev σ m z
  dev σ m (mNat (su u) P z s) = inst (dev σ m s) (dev σ m u)
  dev σ m (mNat e P z s) = mNat (dev σ m e) (dev σ m P) (dev σ m z) (dev σ m s)
  dev σ m (mEmp e P) = mEmp (dev σ m e) (dev σ m P)
  dev σ m (mUnit one P u) = dev σ m u
  dev σ m (mUnit e P u) = mUnit (dev σ m e) (dev σ m P) (dev σ m u)
  dev σ m (idt A a b) = idt (dev σ m A) (dev σ m a) (dev σ m b)
  dev σ m rfl = rfl
  dev σ m (rwt rfl P t) = dev σ m t
  dev σ m (rwt e P t) = rwt (dev σ m e) (dev σ m P) (dev σ m t)
  dev σ m (def i) = devDef m i (lookupDef σ i)
  dev σ m (ann e A) = dev σ m e
  dev σ m (prod A B) = prod (dev σ m A) (dev σ m B)
  dev σ m (pair a b) = pair (dev σ m a) (dev σ m b)
  dev σ m (letp (pair a b) t) = inst₂ (dev σ m t) (dev σ m a) (dev σ m b)
  dev σ m (letp e t) = letp (dev σ m e) (dev σ m t)
  dev σ m (nu F) = nu (dev σ m F)
  dev σ m (unf s f) = unf (dev σ m s) (dev σ m f)
  dev σ m (ucons (unf s (pair h t))) = pair (dev σ m h) (dev σ m t)
  dev σ m (ucons (unf s (lam q A b))) = dev-unf-lam σ m s q A b
  dev σ m (ucons s) = ucons (dev σ m s)
  dev σ m i64 = i64
  dev σ m f32ty = f32ty
  dev σ m (tensor d s) = tensor (dev σ m d) (dev σ m s)
  dev σ m (addi x y) = addi (dev σ m x) (dev σ m y)
  dev σ m (muli x y) = muli (dev σ m x) (dev σ m y)
  dev σ m (addt t u) = addt (dev σ m t) (dev σ m u)
  dev σ m (toi64 t) = toi64 (dev σ m t)
  dev σ m (packi x y) = packi (dev σ m x) (dev σ m y)
  dev σ m (word op ts) with wordStep op (devL σ m ts)
  ... | just r  = r
  ... | nothing = word op (devL σ m ts)
  dev σ m (f32 op ts) = f32 op (devL σ m ts)
  dev σ m ivl = ivl
  dev σ m i0 = i0
  dev σ m i1 = i1
  dev σ m (pathP A a b) = pathP (dev σ m A) (dev σ m a) (dev σ m b)
  dev σ m (plam t) = plam (dev σ m t)
  dev σ m (papp (plam t) r) = inst (dev σ m t) (dev σ m r)
  dev σ m (papp p r) = papp (dev σ m p) (dev σ m r)
  dev σ m (coe r s A e) = devCoe r s A (dev σ m r) (dev σ m s) (dev σ m A) (dev σ m e)
  dev σ m (hcom r s A x u0 u1 c) =
    devHcom r s x (dev σ m r) (dev σ m s) (dev σ m A) (dev σ m x) (dev σ m u0) (dev σ m u1) (dev σ m c)
  dev σ m (trunc A) = trunc (dev σ m A)
  dev σ m (tinc a) = tinc (dev σ m a)
  dev σ m (tsquash x y r) = devTsquash r (dev σ m x) (dev σ m y) (dev σ m r)
  dev σ m (trec A B h f e) =
    devTrec e (dev σ m A) (dev σ m B) (dev σ m h) (dev σ m f) (dev σ m e)
  dev σ m (quot A R) = quot (dev σ m A) (dev σ m R)
  dev σ m (qcls a) = qcls (dev σ m a)
  dev σ m (qeq a b rel r) =
    devQeq r (dev σ m a) (dev σ m b) (dev σ m rel) (dev σ m r)
  dev σ m (qsquash p q r) = devQsquash r (dev σ m p) (dev σ m q) (dev σ m r)
  dev σ m (qind A R B h f resp e) =
    devQind e (dev σ m A) (dev σ m R) (dev σ m B) (dev σ m h)
            (dev σ m f) (dev σ m resp) (dev σ m e)
  dev σ m (pdiscr b p) = pdiscr (dev σ m b) (dev σ m p)

  devL : ∀ {n} → Sig → Mode → List (Tm n) → List (Tm n)
  devL σ m [] = []
  devL σ m (t ∷ ts) = dev σ m t ∷ devL σ m ts

-- A word redex's development is the contractum. The with matches dev's.
dev-word-just : ∀ {σ m n} op (ts : List (Tm n)) {r}
  → wordStep op (devL σ m ts) ≡ just r
  → dev σ m (word op ts) ≡ r
dev-word-just {σ} {m} op ts eq with wordStep op (devL σ m ts)
dev-word-just _ _ refl | just _ = refl
dev-word-just _ _ ()   | nothing

-- A canonical term has no redex, so a step from it is the term itself.
canon-⇛ : ∀ {σ m n} {t u : Tm n} → Canon t → σ ⊢[ m ] t ⇛ u → t ≡ u
canon-⇛ can-ze ⇛-ze = refl
canon-⇛ (can-su c) (⇛-su st) = cong su (canon-⇛ c st)
canon-⇛ can-lit (⇛-word ⇛L-[]) = refl
canon-⇛ can-lit (⇛-wred _ ())
canon-⇛ can-true (⇛-word ⇛L-[]) = refl
canon-⇛ can-true (⇛-wred _ ())
canon-⇛ can-false (⇛-word ⇛L-[]) = refl
canon-⇛ can-false (⇛-wred _ ())
canon-⇛ can-none (⇛-word ⇛L-[]) = refl
canon-⇛ can-none (⇛-wred _ ())
canon-⇛ can-some (⇛-word (⇛L-∷ st ⇛L-[])) rewrite canon-⇛ can-lit st = refl
canon-⇛ can-some (⇛-wred _ ())
canon-⇛ can-ty (⇛-word ⇛L-[]) = refl
canon-⇛ can-ty (⇛-wred _ ())
canon-⇛ can-bool (⇛-word ⇛L-[]) = refl
canon-⇛ can-bool (⇛-wred _ ())
canon-⇛ can-opt (⇛-word ⇛L-[]) = refl
canon-⇛ can-opt (⇛-wred _ ())
canon-⇛ can-i64 ⇛-i64 = refl

canonL-inv : ∀ {σ m n} {xs ys : List (Tm n)}
  → AllC xs → σ ⊢[ m ] xs ⇛L ys → ys ≡ xs
canonL-inv ac0 ⇛L-[] = refl
canonL-inv (c ac∷ cs) (⇛L-∷ st sts) rewrite canon-⇛ c st | canonL-inv cs sts = refl

-- def i reduces to its development.
dev-def : ∀ {σ m n} (i : ℕ) → σ ⊢[ m ] def {n} i ⇛ devDef m i (lookupDef σ i)
dev-def {σ} {m} i with lookupDef σ i in lk
... | fail _ = ⇛-def
... | ok d with allowedDef (Def.dmode d) m in al
...   | true  = ⇛-δ lk al
...   | false = ⇛-def

------------------------------------------------------------------------
-- Spines with a data head (ctor or dty). The head is not a λ, so a
-- spine reduces only to a spine with the same head and reduced
-- arguments; its development is the spine of developed arguments.
------------------------------------------------------------------------

data DHead {n} : Tm n → Set where
  dh-ctor : ∀ {i j} → DHead (ctor i j)
  dh-dty  : ∀ {i} → DHead (dty i)

DHead-Head : ∀ {n} {h : Tm n} → DHead h → Head h
DHead-Head dh-ctor = head-ctor
DHead-Head dh-dty = head-dty

Spine-lam : ∀ {n} {h : Tm n} {as q A t} → DHead h → Spine h as (lam q A t) → ⊥
Spine-lam () sp-[]

⇛L-++ : ∀ {σ m n} {as as′ bs bs′ : List (Tm n)}
  → σ ⊢[ m ] as ⇛L as′ → σ ⊢[ m ] bs ⇛L bs′ → σ ⊢[ m ] (as ++ bs) ⇛L (as′ ++ bs′)
⇛L-++ ⇛L-[] r = r
⇛L-++ (⇛L-∷ a as) r = ⇛L-∷ a (⇛L-++ as r)

⇛-appsFrom : ∀ {σ m n} {f f′ : Tm n} {as as′}
  → σ ⊢[ m ] f ⇛ f′ → σ ⊢[ m ] as ⇛L as′ → σ ⊢[ m ] appsFrom f as ⇛ appsFrom f′ as′
⇛-appsFrom f ⇛L-[] = f
⇛-appsFrom f (⇛L-∷ a as) = ⇛-appsFrom (⇛-app f a) as

⇛L-lookup : ∀ {σ m n} {bs bs′ : List (Tm n)} {j b}
  → σ ⊢[ m ] bs ⇛L bs′ → lookupList bs j ≡ ok b
  → ∃ λ b′ → (lookupList bs′ j ≡ ok b′) × (σ ⊢[ m ] b ⇛ b′)
⇛L-lookup {j = zero} (⇛L-∷ t ts) refl = _ , refl , t
⇛L-lookup {j = suc j} (⇛L-∷ t ts) eq = ⇛L-lookup ts eq
⇛L-lookup {j = zero} ⇛L-[] ()
⇛L-lookup {j = suc j} ⇛L-[] ()

⇛L-lookup⁻ : ∀ {σ m n} {bs cs : List (Tm n)} {j c}
  → σ ⊢[ m ] bs ⇛L cs → lookupList cs j ≡ ok c
  → ∃ λ b → (lookupList bs j ≡ ok b) × (σ ⊢[ m ] b ⇛ c)
⇛L-lookup⁻ {j = zero} (⇛L-∷ t ts) refl = _ , refl , t
⇛L-lookup⁻ {j = suc j} (⇛L-∷ t ts) eq = ⇛L-lookup⁻ ts eq
⇛L-lookup⁻ {j = zero} ⇛L-[] ()
⇛L-lookup⁻ {j = suc j} ⇛L-[] ()

Spine-⇛ : ∀ {σ m n} {h : Tm n} {as e e′} → DHead h → Spine h as e → σ ⊢[ m ] e ⇛ e′
  → ∃ λ as′ → Spine h as′ e′ × (σ ⊢[ m ] as ⇛L as′)
Spine-⇛ dh-ctor sp-[] ⇛-ctor = [] , sp-[] , ⇛L-[]
Spine-⇛ dh-dty sp-[] ⇛-dty = [] , sp-[] , ⇛L-[]
Spine-⇛ hd (sp-snoc sp) (⇛-β _ _) = ⊥-elim (Spine-lam hd sp)
Spine-⇛ hd (sp-snoc sp) (⇛-app f a) with Spine-⇛ hd sp f
... | as′ , sp′ , as⇛ = as′ ++ (_ ∷ []) , sp-snoc sp′ , ⇛L-++ as⇛ (⇛L-∷ a ⇛L-[])

devL-++ : ∀ {σ m n} (as bs : List (Tm n)) → devL σ m (as ++ bs) ≡ devL σ m as ++ devL σ m bs
devL-++ [] bs = refl
devL-++ (a ∷ as) bs = cong (_ ∷_) (devL-++ as bs)

dev-app-Spine : ∀ {σ m n} {h : Tm n} {as f} a → DHead h → Spine h as f
  → dev σ m (app f a) ≡ app (dev σ m f) (dev σ m a)
dev-app-Spine a dh-ctor sp-[] = refl
dev-app-Spine a dh-dty sp-[] = refl
dev-app-Spine a _ (sp-snoc _) = refl

dev-DHead : ∀ {σ m n} {h : Tm n} → DHead h → dev σ m h ≡ h
dev-DHead dh-ctor = refl
dev-DHead dh-dty = refl

dev-Spine : ∀ {σ m n} {h : Tm n} {as e} → DHead h → Spine h as e
  → Spine h (devL σ m as) (dev σ m e)
dev-Spine {σ} {m} hd sp-[] rewrite dev-DHead {σ} {m} hd = sp-[]
dev-Spine {σ} {m} hd (sp-snoc {as = as} {a = a} sp)
  rewrite devL-++ {σ} {m} as (a ∷ []) | dev-app-Spine {σ} {m} a hd sp =
  sp-snoc (dev-Spine hd sp)

lookupList-devL : ∀ {σ m n} (bs : List (Tm n)) j {b}
  → lookupList bs j ≡ ok b → lookupList (devL σ m bs) j ≡ ok (dev σ m b)
lookupList-devL (b ∷ bs) zero refl = refl
lookupList-devL (b ∷ bs) (suc j) eq = lookupList-devL bs j eq
lookupList-devL [] zero ()
lookupList-devL [] (suc j) ()

lookupList-devL-fail : ∀ {σ m n} (bs : List (Tm n)) j {s}
  → lookupList bs j ≡ fail s → lookupList (devL σ m bs) j ≡ fail s
lookupList-devL-fail [] zero refl = refl
lookupList-devL-fail [] (suc j) refl = refl
lookupList-devL-fail (b ∷ bs) zero ()
lookupList-devL-fail (b ∷ bs) (suc j) eq = lookupList-devL-fail bs j eq

-- `lam` repeats its quantity. Both fields are recovered while the
-- quantity is still a parameter, so the match is on a variable.
lam-inj : ∀ {n} (q r : Qty) (A B : Tm n) (t u : Tm (suc n)) →
  lam q A t ≡ lam r B u → (A ≡ B) × (t ≡ u)
lam-inj q r A B t u refl = refl , refl

-- `pair` has two fields. The match is on a variable.
pair-inj : ∀ {n} (a b c d : Tm n) →
  pair a b ≡ pair c d → (a ≡ c) × (b ≡ d)
pair-inj a b c d refl = refl , refl

-- The second step's target is `dev` of a `lam`, already a `lam` at the
-- same quantity. Match that step while the target is a variable.
app-lam-dev : ∀ {σ m n} (q : Qty) (A : Tm n) (t : Tm (suc n)) (a : Tm n)
  → ∀ {f′ a′}
  → σ ⊢[ m ] lam q A t ⇛ f′
  → σ ⊢[ m ] f′ ⇛ dev σ m (lam q A t)
  → σ ⊢[ m ] a′ ⇛ dev σ m a
  → σ ⊢[ m ] app f′ a′ ⇛ dev σ m (app (lam q A t) a)
app-lam-dev {σ} {m} q A t a f⇛ f* a* =
  lam-case (dev σ m (lam q A t)) refl f⇛ f* a*
  where
  lam-case : ∀ {f′ a′} (D : Tm _) →
    dev σ m (lam q A t) ≡ D →
    σ ⊢[ m ] lam q A t ⇛ f′ →
    σ ⊢[ m ] f′ ⇛ D →
    σ ⊢[ m ] a′ ⇛ dev σ m a →
    σ ⊢[ m ] app f′ a′ ⇛ dev σ m (app (lam q A t) a)
  lam-case D eq (⇛-lam {t′ = tB} _ _) (⇛-lam {A′ = A″} {t′ = t″} _ t*) a*
    with lam-inj q q (dev σ m A) A″ (dev σ m t) t″ eq
  ... | _ , eqt =
    ⇛-β (subst (λ u → σ ⊢[ m ] tB ⇛ u) (sym eqt) t*) a*

-- Same for the λ under `unf` that `uncons` contracts. The quantity stays
-- a parameter of `lam-inj`, and each field is moved along its equation.
ucons-lam-pair : ∀ {σ m n} (s : Tm n) (q : Qty) (A : Tm n) (h t : Tm (suc n))
  → ∀ {e′}
  → σ ⊢[ m ] unf s (lam q A (pair h t)) ⇛ e′
  → σ ⊢[ m ] e′ ⇛ dev σ m (unf s (lam q A (pair h t)))
  → σ ⊢[ m ] ucons e′ ⇛ dev σ m (ucons (unf s (lam q A (pair h t))))
ucons-lam-pair {σ} {m} s q A h t
    (⇛-unf {s′ = s′} _ (⇛-lam {A′ = A′} {t′ = pair h′ t′} _ (⇛-pair _ _))) e* =
  on-fun (dev σ m (lam q A (pair h t))) refl e*
  where
  on-fun : (F : Tm _) →
    dev σ m (lam q A (pair h t)) ≡ F →
    σ ⊢[ m ] unf s′ (lam q A′ (pair h′ t′)) ⇛ unf (dev σ m s) F →
    σ ⊢[ m ] ucons (unf s′ (lam q A′ (pair h′ t′)))
      ⇛ dev σ m (ucons (unf s (lam q A (pair h t))))
  on-fun F eq (⇛-unf s* (⇛-lam {A′ = A″} {t′ = body″} A* body*)) =
    on-body body″
      (lam-inj q q (dev σ m A) A″ (pair (dev σ m h) (dev σ m t)) body″ eq)
      A* body* s*
    where
    on-body : (b : Tm _) →
      (dev σ m A ≡ A″) × (pair (dev σ m h) (dev σ m t) ≡ b) →
      σ ⊢[ m ] A′ ⇛ A″ →
      σ ⊢[ m ] pair h′ t′ ⇛ b →
      σ ⊢[ m ] s′ ⇛ dev σ m s →
      σ ⊢[ m ] ucons (unf s′ (lam q A′ (pair h′ t′)))
        ⇛ dev σ m (ucons (unf s (lam q A (pair h t))))
    on-body _ (eqA , eqb) A* (⇛-pair {a′ = h″} {b′ = t″} h* t*) s*
      with pair-inj (dev σ m h) (dev σ m t) h″ t″ eqb
    ... | eqh , eqt =
      ⇛-ιβp (subst (λ u → σ ⊢[ m ] h′ ⇛ u) (sym eqh) h*)
            (subst (λ u → σ ⊢[ m ] t′ ⇛ u) (sym eqt) t*)
            s*
            (subst (λ B → σ ⊢[ m ] A′ ⇛ B) (sym eqA) A*)

ucons-lam-var0 : ∀ {σ m n} (a b : Tm n) (q : Qty) (A : Tm n)
  → ∀ {e′}
  → σ ⊢[ m ] unf (pair a b) (lam q A (var zero)) ⇛ e′
  → σ ⊢[ m ] e′ ⇛ dev σ m (unf (pair a b) (lam q A (var zero)))
  → σ ⊢[ m ] ucons e′ ⇛ dev σ m (ucons (unf (pair a b) (lam q A (var zero))))
ucons-lam-var0 {σ} {m} a b q A
    (⇛-unf {s′ = pair a′ b′} (⇛-pair _ _) (⇛-lam {A′ = A′} _ ⇛-var)) e* =
  on-fun (dev σ m (lam q A (var zero))) refl e*
  where
  on-fun : (F : Tm _) →
    dev σ m (lam q A (var zero)) ≡ F →
    σ ⊢[ m ] unf (pair a′ b′) (lam q A′ (var zero))
      ⇛ unf (dev σ m (pair a b)) F →
    σ ⊢[ m ] ucons (unf (pair a′ b′) (lam q A′ (var zero)))
      ⇛ dev σ m (ucons (unf (pair a b) (lam q A (var zero))))
  on-fun F eq (⇛-unf (⇛-pair a* b*) (⇛-lam {A′ = A″} {t′ = t″} A* _))
    with lam-inj q q (dev σ m A) A″ (var zero) t″ eq
  ... | eqA , _ =
    ⇛-ιβ0 a* b* (subst (λ B → σ ⊢[ m ] A′ ⇛ B) (sym eqA) A*)

------------------------------------------------------------------------
-- Triangle: every one-step reduct reduces to the development.
------------------------------------------------------------------------

mutual
  tri : ∀ {σ m n} {t u : Tm n} → σ ⊢[ m ] t ⇛ u → σ ⊢[ m ] u ⇛ dev σ m t
  tri (⇛-δ lk al) rewrite lk | al = ⇛-refl _
  tri (⇛-β t a) = ⇛-inst (tri t) (tri a)
  tri (⇛-ιz z) = tri z
  tri (⇛-ιs u s) = ⇛-inst (tri s) (tri u)
  tri (⇛-ιtt u) = tri u
  tri (⇛-ιrfl t) = tri t
  tri (⇛-ann e) = tri e
  tri (⇛-ιletp a b t) = ⇛-inst₂ (tri t) (tri a) (tri b)
  tri (⇛-ιβp dh dt ds dA) =
    ⇛-pair (⇛-inst (tri dh) (tri ds))
           (⇛-unf (⇛-inst (tri dt) (tri ds))
                  (⇛-lam (tri dA) (⇛-pair (tri dh) (tri dt))))
  tri (⇛-ιβ0 da db dA) =
    ⇛-pair (tri da) (⇛-unf (tri db) (⇛-lam (tri dA) ⇛-var))
  tri (⇛-ιβr dh dt _ds) = ⇛-pair (tri dh) (tri dt)
  tri (⇛-ιdata {P = P} sp lk as b) = tri-ιdata {P = P} sp lk (triL as) (tri b)
  tri ⇛-var = ⇛-var
  tri ⇛-typ = ⇛-typ
  tri (⇛-pi A B) = ⇛-pi (tri A) (tri B)
  tri (⇛-lam A t) = ⇛-lam (tri A) (tri t)
  tri (⇛-app f a) = tri-app f (tri f) (tri a)
  tri ⇛-nat = ⇛-nat
  tri ⇛-ze = ⇛-ze
  tri (⇛-su t) = ⇛-su (tri t)
  tri ⇛-unit = ⇛-unit
  tri ⇛-one = ⇛-one
  tri ⇛-empty = ⇛-empty
  tri ⇛-dty = ⇛-dty
  tri ⇛-ctor = ⇛-ctor
  tri (⇛-mData {P = P} e P⇛ bs) = tri-mData {P = P} e (tri e) (tri P⇛) (triL bs)
  tri (⇛-mNat e P z s) = tri-mNat e (tri e) (tri P) (tri z) (tri s)
  tri (⇛-mEmp e P) = ⇛-mEmp (tri e) (tri P)
  tri (⇛-mUnit e P u) = tri-mUnit e (tri e) (tri P) (tri u)
  tri (⇛-idt A a b) = ⇛-idt (tri A) (tri a) (tri b)
  tri ⇛-rfl = ⇛-rfl
  tri (⇛-rwt e P t) = tri-rwt e (tri e) (tri P) (tri t)
  tri (⇛-def {i}) = dev-def i
  tri (⇛-annc e A) = ⇛-ann (tri e)
  tri (⇛-prod A B) = ⇛-prod (tri A) (tri B)
  tri (⇛-pair a b) = ⇛-pair (tri a) (tri b)
  tri (⇛-letp e t) = tri-letp e (tri e) (tri t)
  tri (⇛-nu F) = ⇛-nu (tri F)
  tri (⇛-unf s f) = ⇛-unf (tri s) (tri f)
  tri (⇛-ucons s) = tri-ucons s (tri s)
  tri ⇛-i64 = ⇛-i64
  tri ⇛-f32ty = ⇛-f32ty
  tri (⇛-tensor d s) = ⇛-tensor (tri d) (tri s)
  tri (⇛-addi x y) = ⇛-addi (tri x) (tri y)
  tri (⇛-muli x y) = ⇛-muli (tri x) (tri y)
  tri (⇛-addt t u) = ⇛-addt (tri t) (tri u)
  tri (⇛-toi64 t) = ⇛-toi64 (tri t)
  tri (⇛-packi x y) = ⇛-packi (tri x) (tri y)
  tri {σ} {m} (⇛-word {op = op} {ts = ts} st) with wordStep op (devL σ m ts) in eq
  ... | just _  = ⇛-wred (triL st) eq
  ... | nothing = ⇛-word (triL st)
  tri (⇛-f32 st) = ⇛-f32 (triL st)
  tri {σ} {m} (⇛-wred {op = op} {ts = ts} {ts′ = ts′} {r = r} st eq)
    with canonL-inv (wordStep-args-canon op ts′ eq) (triL st)
  ... | refl =
    subst (λ z → σ ⊢[ m ] r ⇛ z) (sym (dev-word-just {σ} {m} op ts eq)) (⇛-refl r)
  tri (⇛-pβ t r) = ⇛-inst (tri t) (tri r)
  tri ⇛-ivl = ⇛-ivl
  tri ⇛-i0 = ⇛-i0
  tri ⇛-i1 = ⇛-i1
  tri (⇛-pathP A a b) = ⇛-pathP (tri A) (tri a) (tri b)
  tri (⇛-plam t) = ⇛-plam (tri t)
  tri (⇛-papp p r) = tri-papp p (tri p) (tri r)
  tri (⇛-coe00 e) = tri e
  tri (⇛-coe11 e) = tri e
  tri (⇛-coe-base opp-01 cb-nat e) = tri e
  tri (⇛-coe-base opp-01 cb-unit e) = tri e
  tri (⇛-coe-base opp-01 cb-empty e) = tri e
  tri (⇛-coe-base opp-01 cb-f32ty e) = tri e
  tri (⇛-coe-base opp-01 cb-wbool e) = tri e
  tri (⇛-coe-base opp-01 cb-dty e) = tri e
  tri (⇛-coe-base opp-10 cb-nat e) = tri e
  tri (⇛-coe-base opp-10 cb-unit e) = tri e
  tri (⇛-coe-base opp-10 cb-empty e) = tri e
  tri (⇛-coe-base opp-10 cb-f32ty e) = tri e
  tri (⇛-coe-base opp-10 cb-wbool e) = tri e
  tri (⇛-coe-base opp-10 cb-dty e) = tri e
  tri (⇛-coe-prod opp-01 B C e) =
    ⇛-pair (⇛-coe ⇛-i0 ⇛-i1 (tri B) (⇛-letp (tri e) ⇛-var))
           (⇛-coe ⇛-i0 ⇛-i1 (tri C) (⇛-letp (tri e) ⇛-var))
  tri (⇛-coe-prod opp-10 B C e) =
    ⇛-pair (⇛-coe ⇛-i1 ⇛-i0 (tri B) (⇛-letp (tri e) ⇛-var))
           (⇛-coe ⇛-i1 ⇛-i0 (tri C) (⇛-letp (tri e) ⇛-var))
  tri (⇛-coe-pi opp-01 B C f) = ⇛-coePi i0 i1 (tri B) (tri C) (tri f)
  tri (⇛-coe-pi opp-10 B C f) = ⇛-coePi i1 i0 (tri B) (tri C) (tri f)
  tri (⇛-coe-pathP opp-01 B a0 a1 p) = ⇛-coePathP i0 i1 (tri B) (tri a0) (tri a1) (tri p)
  tri (⇛-coe-pathP opp-10 B a0 a1 p) = ⇛-coePathP i1 i0 (tri B) (tri a0) (tri a1) (tri p)
  tri (⇛-coe-trunc opp-01 B e) = ⇛-coeTrunc i0 i1 (tri B) (tri e)
  tri (⇛-coe-trunc opp-10 B e) = ⇛-coeTrunc i1 i0 (tri B) (tri e)
  tri (⇛-coe {r = r₀} {s = s₀} {A = A₀} {e = e₀} r s A e) =
    tri-coe r₀ s₀ A₀ e₀ r s A (tri r) (tri s) (tri A) (tri e)
  tri (⇛-hcom00 x c) = ⇛-inst (tri c) (tri x)
  tri (⇛-hcom11 x c) = ⇛-inst (tri c) (tri x)
  tri (⇛-hcom01-0 u0) = ⇛-inst (tri u0) ⇛-i1
  tri (⇛-hcom10-0 u0) = ⇛-inst (tri u0) ⇛-i0
  tri (⇛-hcom01-1 u1) = ⇛-inst (tri u1) ⇛-i1
  tri (⇛-hcom10-1 u1) = ⇛-inst (tri u1) ⇛-i0
  tri (⇛-hcom {r = r₀} {s = s₀} {A = A₀} {x = x₀} {u0 = u0₀} {u1 = u1₀} {c = c₀} r s A x u0 u1 c) =
    tri-hcom r₀ s₀ A₀ x₀ u0₀ u1₀ c₀ r s x (tri r) (tri s) (tri A) (tri x) (tri u0) (tri u1) (tri c)
  tri (⇛-trunc A) = ⇛-trunc (tri A)
  tri (⇛-tinc a) = ⇛-tinc (tri a)
  tri (⇛-tsquash0 x) = tri x
  tri (⇛-tsquash1 y) = tri y
  tri (⇛-tsquash {x = x₀} {y = y₀} {r = r₀} x y r) =
    tri-tsquash x₀ y₀ r₀ r (tri x) (tri y) (tri r)
  tri (⇛-ιtrec f a) = ⇛-app (tri f) (tri a)
  tri (⇛-trec {A = A₀} {B = B₀} {h = h₀} {f = f₀} {e = e₀} A B h f e) =
    tri-trec A₀ B₀ h₀ f₀ e₀ e (tri A) (tri B) (tri h) (tri f) (tri e)
  tri (⇛-quot A R) = ⇛-quot (tri A) (tri R)
  tri (⇛-qcls a) = ⇛-qcls (tri a)
  tri (⇛-qeq0 a) = ⇛-qcls (tri a)
  tri (⇛-qeq1 b) = ⇛-qcls (tri b)
  tri (⇛-qeq {a = a₀} {b = b₀} {rel = rel₀} {r = r₀} a b rel r) =
    tri-qeq a₀ b₀ rel₀ r₀ r (tri a) (tri b) (tri rel) (tri r)
  tri (⇛-qsquash0 p) = tri p
  tri (⇛-qsquash1 q) = tri q
  tri (⇛-qsquash {p = p₀} {q = q₀} {r = r₀} p q r) =
    tri-qsquash p₀ q₀ r₀ r (tri p) (tri q) (tri r)
  tri (⇛-ιqind f a) = ⇛-app (tri f) (tri a)
  tri (⇛-qind {A = A₀} {R = R₀} {B = B₀} {h = h₀} {f = f₀} {resp = resp₀} {e = e₀} A R B h f resp e) =
    tri-qind A₀ R₀ B₀ h₀ f₀ resp₀ e₀ e (tri A) (tri R) (tri B) (tri h) (tri f) (tri resp) (tri e)
  tri (⇛-pdiscr b p) = ⇛-pdiscr (tri b) (tri p)

  triL : ∀ {σ m n} {ts us : List (Tm n)} → σ ⊢[ m ] ts ⇛L us → σ ⊢[ m ] us ⇛L devL σ m ts
  triL ⇛L-[] = ⇛L-[]
  triL (⇛L-∷ t ts) = ⇛L-∷ (tri t) (triL ts)

  -- mData: the development contracts the redex iff the scrutinee is a
  -- constructor application with a branch.
  tri-ιdata : ∀ {σ m n} {i j} {as as′ : List (Tm n)} {e : Tm n} {P : Tm (suc n)} {ars} {bs : List (Tm n)} {b b′}
    → Spine (ctor i j) as e → lookupList bs j ≡ ok b
    → σ ⊢[ m ] as′ ⇛L devL σ m as → σ ⊢[ m ] b′ ⇛ dev σ m b
    → σ ⊢[ m ] appsFrom b′ as′ ⇛ dev σ m (mData e P ars bs)
  tri-ιdata {σ} {m} {bs = bs} sp lk as* b*
    rewrite Spine→unspine head-ctor sp
          | Spine→unspine head-ctor (dev-Spine {σ} {m} dh-ctor sp)
          | lookupList-devL {σ} {m} bs _ lk = ⇛-appsFrom b* as*

  tri-mData-ctor : ∀ {σ m n} {i j} {as : List (Tm n)} {e e′ : Tm n} {P P′ : Tm (suc n)} {ars} {bs bs′ : List (Tm n)}
    → Spine (ctor i j) as e
    → σ ⊢[ m ] e ⇛ e′ → σ ⊢[ m ] e′ ⇛ dev σ m e → σ ⊢[ m ] P′ ⇛ dev σ m P
    → σ ⊢[ m ] bs′ ⇛L devL σ m bs
    → σ ⊢[ m ] mData e′ P′ ars bs′ ⇛
        devData′ (proj₂ (unspine (dev σ m e))) (lookupList (devL σ m bs) j)
          (dev σ m e) (dev σ m P) ars (devL σ m bs)
  tri-mData-ctor {σ} {m} {j = j} {bs = bs} sp e⇛ e* P* bs*
    rewrite Spine→unspine head-ctor (dev-Spine {σ} {m} dh-ctor sp)
    with lookupList bs j in lk
  ... | fail s rewrite lookupList-devL-fail {σ} {m} bs j lk = ⇛-mData e* P* bs*
  ... | ok b rewrite lookupList-devL {σ} {m} bs j lk
    with Spine-⇛ dh-ctor sp e⇛
  ...   | as′ , sp′ , _
    with Spine-⇛ dh-ctor sp′ e* | ⇛L-lookup⁻ bs* (lookupList-devL {σ} {m} bs j lk)
  ...     | as″ , sp″ , as′⇛ | b′ , lk′ , b′⇛
    with Spine-unique head-ctor head-ctor sp″ (dev-Spine {σ} {m} dh-ctor sp)
  ...       | _ , eqas =
      ⇛-ιdata sp′ lk′ (subst (λ zs → σ ⊢[ m ] as′ ⇛L zs) eqas as′⇛) b′⇛

  tri-mData : ∀ {σ m n} {e e′ : Tm n} {P P′ : Tm (suc n)} {ars} {bs bs′ : List (Tm n)}
    → σ ⊢[ m ] e ⇛ e′ → σ ⊢[ m ] e′ ⇛ dev σ m e → σ ⊢[ m ] P′ ⇛ dev σ m P
    → σ ⊢[ m ] bs′ ⇛L devL σ m bs
    → σ ⊢[ m ] mData e′ P′ ars bs′ ⇛ dev σ m (mData e P ars bs)
  tri-mData {e = e} {P = P} e⇛ e* P* bs* with unspine e in eq
  ... | (ctor i j , as) = tri-mData-ctor {P = P} (unspine→Spine′ eq) e⇛ e* P* bs*
  ... | (var _ , _) = ⇛-mData e* P* bs*
  ... | (typ , _) = ⇛-mData e* P* bs*
  ... | (pi _ _ _ , _) = ⇛-mData e* P* bs*
  ... | (lam _ _ _ , _) = ⇛-mData e* P* bs*
  ... | (app _ _ , _) = ⇛-mData e* P* bs*
  ... | (nat , _) = ⇛-mData e* P* bs*
  ... | (ze , _) = ⇛-mData e* P* bs*
  ... | (su _ , _) = ⇛-mData e* P* bs*
  ... | (unit , _) = ⇛-mData e* P* bs*
  ... | (one , _) = ⇛-mData e* P* bs*
  ... | (empty , _) = ⇛-mData e* P* bs*
  ... | (dty _ , _) = ⇛-mData e* P* bs*
  ... | (mData _ _ ars _ , _) = ⇛-mData e* P* bs*
  ... | (mNat _ _ _ _ , _) = ⇛-mData e* P* bs*
  ... | (mEmp _ _ , _) = ⇛-mData e* P* bs*
  ... | (mUnit _ _ _ , _) = ⇛-mData e* P* bs*
  ... | (idt _ _ _ , _) = ⇛-mData e* P* bs*
  ... | (rfl , _) = ⇛-mData e* P* bs*
  ... | (rwt _ _ _ , _) = ⇛-mData e* P* bs*
  ... | (def _ , _) = ⇛-mData e* P* bs*
  ... | (ann _ _ , _) = ⇛-mData e* P* bs*
  ... | (prod _ _ , _) = ⇛-mData e* P* bs*
  ... | (pair _ _ , _) = ⇛-mData e* P* bs*
  ... | (letp _ _ , _) = ⇛-mData e* P* bs*
  ... | (nu _ , _) = ⇛-mData e* P* bs*
  ... | (unf _ _ , _) = ⇛-mData e* P* bs*
  ... | (ucons _ , _) = ⇛-mData e* P* bs*
  ... | (i64 , _) = ⇛-mData e* P* bs*
  ... | (f32ty , _) = ⇛-mData e* P* bs*
  ... | (tensor _ _ , _) = ⇛-mData e* P* bs*
  ... | (addi _ _ , _) = ⇛-mData e* P* bs*
  ... | (muli _ _ , _) = ⇛-mData e* P* bs*
  ... | (addt _ _ , _) = ⇛-mData e* P* bs*
  ... | (toi64 _ , _) = ⇛-mData e* P* bs*
  ... | (packi _ _ , _) = ⇛-mData e* P* bs*
  ... | (word _ _ , _) = ⇛-mData e* P* bs*
  ... | (f32 _ _ , _) = ⇛-mData e* P* bs*
  ... | (ivl , _) = ⇛-mData e* P* bs*
  ... | (i0 , _) = ⇛-mData e* P* bs*
  ... | (i1 , _) = ⇛-mData e* P* bs*
  ... | (pathP _ _ _ , _) = ⇛-mData e* P* bs*
  ... | (plam _ , _) = ⇛-mData e* P* bs*
  ... | (papp _ _ , _) = ⇛-mData e* P* bs*
  ... | (coe _ _ _ _ , _) = ⇛-mData e* P* bs*
  ... | (hcom _ _ _ _ _ _ _ , _) = ⇛-mData e* P* bs*
  ... | (trunc _ , _) = ⇛-mData e* P* bs*
  ... | (tinc _ , _) = ⇛-mData e* P* bs*
  ... | (tsquash _ _ _ , _) = ⇛-mData e* P* bs*
  ... | (trec _ _ _ _ _ , _) = ⇛-mData e* P* bs*
  ... | (quot _ _ , _) = ⇛-mData e* P* bs*
  ... | (qcls _ , _) = ⇛-mData e* P* bs*
  ... | (qeq _ _ _ _ , _) = ⇛-mData e* P* bs*
  ... | (qsquash _ _ _ , _) = ⇛-mData e* P* bs*
  ... | (qind _ _ _ _ _ _ _ , _) = ⇛-mData e* P* bs*
  ... | (pdiscr _ _ , _) = ⇛-mData e* P* bs*

  -- app: the development contracts the redex iff the function is a λ.
  tri-app : ∀ {σ m n} {f f′ a a′ : Tm n}
    → σ ⊢[ m ] f ⇛ f′ → σ ⊢[ m ] f′ ⇛ dev σ m f → σ ⊢[ m ] a′ ⇛ dev σ m a
    → σ ⊢[ m ] app f′ a′ ⇛ dev σ m (app f a)
  tri-app {f = lam q A t} {a = a} f⇛ f* a* = app-lam-dev q A t a f⇛ f* a*
  tri-app {f = var x} _ f* a* = ⇛-app f* a*
  tri-app {f = typ} _ f* a* = ⇛-app f* a*
  tri-app {f = pi _ _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = app _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = nat} _ f* a* = ⇛-app f* a*
  tri-app {f = ze} _ f* a* = ⇛-app f* a*
  tri-app {f = su _} _ f* a* = ⇛-app f* a*
  tri-app {f = unit} _ f* a* = ⇛-app f* a*
  tri-app {f = one} _ f* a* = ⇛-app f* a*
  tri-app {f = empty} _ f* a* = ⇛-app f* a*
  tri-app {f = dty _} _ f* a* = ⇛-app f* a*
  tri-app {f = ctor _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = mData _ _ ars _} _ f* a* = ⇛-app f* a*
  tri-app {f = mNat _ _ _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = mEmp _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = mUnit _ _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = idt _ _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = rfl} _ f* a* = ⇛-app f* a*
  tri-app {f = rwt _ _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = def _} _ f* a* = ⇛-app f* a*
  tri-app {f = ann _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = prod _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = pair _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = letp _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = nu _} _ f* a* = ⇛-app f* a*
  tri-app {f = unf _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = ucons _} _ f* a* = ⇛-app f* a*
  tri-app {f = i64} _ f* a* = ⇛-app f* a*
  tri-app {f = f32ty} _ f* a* = ⇛-app f* a*
  tri-app {f = tensor _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = addi _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = muli _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = addt _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = toi64 _} _ f* a* = ⇛-app f* a*
  tri-app {f = packi _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = word _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = f32 _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = ivl} _ f* a* = ⇛-app f* a*
  tri-app {f = i0} _ f* a* = ⇛-app f* a*
  tri-app {f = i1} _ f* a* = ⇛-app f* a*
  tri-app {f = pathP _ _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = plam _} _ f* a* = ⇛-app f* a*
  tri-app {f = papp _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = coe _ _ _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = hcom _ _ _ _ _ _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = trunc _} _ f* a* = ⇛-app f* a*
  tri-app {f = tinc _} _ f* a* = ⇛-app f* a*
  tri-app {f = tsquash _ _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = trec _ _ _ _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = quot _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = qcls _} _ f* a* = ⇛-app f* a*
  tri-app {f = qeq _ _ _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = qsquash _ _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = qind _ _ _ _ _ _ _} _ f* a* = ⇛-app f* a*
  tri-app {f = pdiscr _ _} _ f* a* = ⇛-app f* a*

  tri-papp : ∀ {σ m n} {p p′ r r′ : Tm n}
    → σ ⊢[ m ] p ⇛ p′ → σ ⊢[ m ] p′ ⇛ dev σ m p → σ ⊢[ m ] r′ ⇛ dev σ m r
    → σ ⊢[ m ] papp p′ r′ ⇛ dev σ m (papp p r)
  tri-papp {p = plam t} (⇛-plam _) (⇛-plam t*) r* = ⇛-pβ t* r*
  tri-papp {p = var _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = typ} _ p* r* = ⇛-papp p* r*
  tri-papp {p = pi _ _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = lam _ _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = app _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = nat} _ p* r* = ⇛-papp p* r*
  tri-papp {p = ze} _ p* r* = ⇛-papp p* r*
  tri-papp {p = su _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = unit} _ p* r* = ⇛-papp p* r*
  tri-papp {p = one} _ p* r* = ⇛-papp p* r*
  tri-papp {p = empty} _ p* r* = ⇛-papp p* r*
  tri-papp {p = dty _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = ctor _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = mData _ _ _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = mNat _ _ _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = mEmp _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = mUnit _ _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = idt _ _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = rfl} _ p* r* = ⇛-papp p* r*
  tri-papp {p = rwt _ _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = def _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = ann _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = prod _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = pair _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = letp _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = nu _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = unf _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = ucons _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = i64} _ p* r* = ⇛-papp p* r*
  tri-papp {p = f32ty} _ p* r* = ⇛-papp p* r*
  tri-papp {p = tensor _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = addi _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = muli _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = addt _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = toi64 _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = packi _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = word _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = f32 _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = ivl} _ p* r* = ⇛-papp p* r*
  tri-papp {p = i0} _ p* r* = ⇛-papp p* r*
  tri-papp {p = i1} _ p* r* = ⇛-papp p* r*
  tri-papp {p = pathP _ _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = papp _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = coe _ _ _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = hcom _ _ _ _ _ _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = trunc _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = tinc _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = tsquash _ _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = trec _ _ _ _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = quot _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = qcls _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = qeq _ _ _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = qsquash _ _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = qind _ _ _ _ _ _ _} _ p* r* = ⇛-papp p* r*
  tri-papp {p = pdiscr _ _} _ p* r* = ⇛-papp p* r*

  ⇛σ-coeDom : ∀ {σ m n} {xᵢ xᵢ′ : Tm (suc (suc n))}
    → σ ⊢[ m ] xᵢ ⇛ xᵢ′ → σ ⊢[ m ] coeDomσ xᵢ ⇛σ coeDomσ xᵢ′
  ⇛σ-coeDom dx zero          = dx
  ⇛σ-coeDom dx (suc zero)    = ⇛-var
  ⇛σ-coeDom dx (suc (suc _)) = ⇛-var

  ⇛-coePi : ∀ {σ m n q} (r s : Tm n) {B B′ : Tm (suc n)} {C C′ : Tm (suc (suc n))} {f f′ : Tm n}
    → σ ⊢[ m ] B ⇛ B′ → σ ⊢[ m ] C ⇛ C′ → σ ⊢[ m ] f ⇛ f′
    → σ ⊢[ m ] coePi r s q B C f ⇛ coePi r s q B′ C′ f′
  ⇛-coePi r s {f = f} dB dC df =
    ⇛-lam (⇛-inst dB (⇛-refl s))
      (⇛-coe (⇛-refl (wk r)) (⇛-refl (wk s))
        (⇛-sub (⇛σ-coeDom
          (⇛-coe (⇛-refl (wk (wk s))) ⇛-var
            (⇛-ren (lift suc) (⇛-ren (lift suc) dB)) ⇛-var)) dC)
        (⇛-app (⇛-ren suc df)
          (⇛-coe (⇛-refl (wk s)) (⇛-refl (wk r))
            (⇛-ren (lift suc) dB) ⇛-var)))

  ⇛-coePathP : ∀ {σ m n} (r s : Tm n)
      {B B′ : Tm (suc (suc n))} {a0 a0′ a1 a1′ : Tm (suc n)} {p p′ : Tm n}
    → σ ⊢[ m ] B ⇛ B′ → σ ⊢[ m ] a0 ⇛ a0′ → σ ⊢[ m ] a1 ⇛ a1′ → σ ⊢[ m ] p ⇛ p′
    → σ ⊢[ m ] coePathP r s B a0 a1 p ⇛ coePathP r s B′ a0′ a1′ p′
  ⇛-coePathP r s dB da0 da1 dp =
    ⇛-plam
      (⇛-hcom (⇛-refl (wk r)) (⇛-refl (wk s))
        (⇛-ren (lift suc) (⇛-sub (⇛σ-lifts (⇛σ-inst (⇛-refl s))) dB))
        ⇛-var
        (⇛-coe ⇛-var (⇛-refl (wk (wk s)))
          (⇛-ren (lift suc) (⇛-ren (lift suc) (⇛-inst dB ⇛-i0)))
          (⇛-ren (lift suc) da0))
        (⇛-coe ⇛-var (⇛-refl (wk (wk s)))
          (⇛-ren (lift suc) (⇛-ren (lift suc) (⇛-inst dB ⇛-i1)))
          (⇛-ren (lift suc) da1))
        (⇛-coe (⇛-refl (wk (wk r))) (⇛-refl (wk (wk s)))
          (⇛-ren coePathSwap dB)
          (⇛-papp (⇛-ren suc (⇛-ren suc dp)) ⇛-var)))

  ⇛-truncPropTm : ∀ {σ m n} {T T′ : Tm n} → σ ⊢[ m ] T ⇛ T′ → σ ⊢[ m ] truncPropTm T ⇛ truncPropTm T′
  ⇛-truncPropTm dT =
    ⇛-lam (⇛-trunc dT)
      (⇛-lam (⇛-ren suc (⇛-trunc dT))
        (⇛-plam (⇛-tsquash ⇛-var ⇛-var ⇛-var)))

  ⇛-coeTrunc : ∀ {σ m n} (r s : Tm n) {B B′ : Tm (suc n)} {e e′ : Tm n}
    → σ ⊢[ m ] B ⇛ B′ → σ ⊢[ m ] e ⇛ e′
    → σ ⊢[ m ] coeTrunc r s B e ⇛ coeTrunc r s B′ e′
  ⇛-coeTrunc r s dB de =
    ⇛-trec (⇛-inst dB (⇛-refl r)) (⇛-trunc (⇛-inst dB (⇛-refl s)))
      (⇛-truncPropTm (⇛-inst dB (⇛-refl s)))
      (⇛-lam (⇛-inst dB (⇛-refl r))
        (⇛-tinc (⇛-coe (⇛-refl (wk r)) (⇛-refl (wk s)) (⇛-ren (lift suc) dB) ⇛-var)))
      de

  nat≡ᵇ-≡ : ∀ a b → (a ≡ᵇ b) ≡ true → a ≡ b
  nat≡ᵇ-≡ zero    zero    _  = refl
  nat≡ᵇ-≡ zero    (suc _) ()
  nat≡ᵇ-≡ (suc _) zero    ()
  nat≡ᵇ-≡ (suc a) (suc b) eq = cong suc (nat≡ᵇ-≡ a b eq)

  wop≡ᵇ-wbool : ∀ op → wop≡ᵇ op wbool ≡ true → op ≡ wbool
  wop≡ᵇ-wbool wbool _ = refl
  wop≡ᵇ-wbool (wty _) ()
  wop≡ᵇ-wbool (wlit _ _) ()
  wop≡ᵇ-wbool (wof _) ()
  wop≡ᵇ-wbool wton ()
  wop≡ᵇ-wbool wadd ()
  wop≡ᵇ-wbool wsub ()
  wop≡ᵇ-wbool wmul ()
  wop≡ᵇ-wbool wcadd ()
  wop≡ᵇ-wbool wcsub ()
  wop≡ᵇ-wbool wcmul ()
  wop≡ᵇ-wbool wdiv ()
  wop≡ᵇ-wbool wrem ()
  wop≡ᵇ-wbool weq ()
  wop≡ᵇ-wbool wlt ()
  wop≡ᵇ-wbool wle ()
  wop≡ᵇ-wbool wand ()
  wop≡ᵇ-wbool wor ()
  wop≡ᵇ-wbool wxor ()
  wop≡ᵇ-wbool wnot ()
  wop≡ᵇ-wbool wshl ()
  wop≡ᵇ-wbool wshr ()
  wop≡ᵇ-wbool (wcast _) ()
  wop≡ᵇ-wbool wtrue ()
  wop≡ᵇ-wbool wfalse ()
  wop≡ᵇ-wbool wopt ()
  wop≡ᵇ-wbool (woptk _) ()
  wop≡ᵇ-wbool wsome ()
  wop≡ᵇ-wbool wnone ()
  wop≡ᵇ-wbool wlink ()
  wop≡ᵇ-wbool wlaw ()

  pi-inj : ∀ {n} (q r : Qty) (A B : Tm n) (C D : Tm (suc n))
    → pi q A C ≡ pi r B D → (A ≡ B) × (C ≡ D)
  pi-inj _ _ _ _ _ _ refl = refl , refl

  prod-inj : ∀ {n} (A B C D : Tm n) → prod A B ≡ prod C D → (A ≡ C) × (B ≡ D)
  prod-inj _ _ _ _ refl = refl , refl

  pathP-inj : ∀ {n} (A B : Tm (suc n)) (a0 b0 a1 b1 : Tm n)
    → pathP A a0 a1 ≡ pathP B b0 b1 → (A ≡ B) × (a0 ≡ b0) × (a1 ≡ b1)
  pathP-inj _ _ _ _ _ _ refl = refl , refl , refl

  trunc-inj : ∀ {n} (A B : Tm n) → trunc A ≡ trunc B → A ≡ B
  trunc-inj _ _ refl = refl

  tri-coe-pi : ∀ {σ m n} {r s : Tm n} (opp : OppEnd r s)
      (q : Qty) (B : Tm (suc n)) (C : Tm (suc (suc n))) (f : Tm n)
      {A′ : Tm (suc n)} {f′ : Tm n}
    → σ ⊢[ m ] pi q B C ⇛ A′
    → σ ⊢[ m ] A′ ⇛ dev σ m (pi q B C)
    → σ ⊢[ m ] f′ ⇛ dev σ m f
    → σ ⊢[ m ] coe r s A′ f′ ⇛ coePi r s q (dev σ m B) (dev σ m C) (dev σ m f)
  tri-coe-pi {σ} {m} {r = r} {s = s} opp q B C f {A′ = A′} {f′ = f′} A⇛ A* f* =
    go (dev σ m (pi q B C)) refl A⇛ A*
    where
      go : ∀ D → dev σ m (pi q B C) ≡ D
        → σ ⊢[ m ] pi q B C ⇛ A′
        → σ ⊢[ m ] A′ ⇛ D
        → σ ⊢[ m ] coe r s A′ f′ ⇛ coePi r s q (dev σ m B) (dev σ m C) (dev σ m f)
      go _ eq (⇛-pi {A′ = B₁} {B′ = C₁} _ _) (⇛-pi {A′ = B₂} {B′ = C₂} B* C*)
        with pi-inj q q (dev σ m B) B₂ (dev σ m C) C₂ eq
      ... | eqB , eqC =
        ⇛-coe-pi opp
          (subst (λ z → σ ⊢[ m ] B₁ ⇛ z) (sym eqB) B*)
          (subst (λ z → σ ⊢[ m ] C₁ ⇛ z) (sym eqC) C*)
          f*

  tri-coe-prod : ∀ {σ m n} {r s : Tm n} (opp : OppEnd r s)
      (B C : Tm (suc n)) (e : Tm n)
      {A′ : Tm (suc n)} {e′ : Tm n}
    → σ ⊢[ m ] prod B C ⇛ A′
    → σ ⊢[ m ] A′ ⇛ dev σ m (prod B C)
    → σ ⊢[ m ] e′ ⇛ dev σ m e
    → σ ⊢[ m ] coe r s A′ e′
      ⇛ pair (coe r s (dev σ m B) (fstTm (dev σ m e)))
             (coe r s (dev σ m C) (sndTm (dev σ m e)))
  tri-coe-prod {σ} {m} {r = r} {s = s} opp B C e {A′ = A′} {e′ = e′} A⇛ A* e* =
    go (dev σ m (prod B C)) refl A⇛ A*
    where
      go : ∀ D → dev σ m (prod B C) ≡ D
        → σ ⊢[ m ] prod B C ⇛ A′
        → σ ⊢[ m ] A′ ⇛ D
        → σ ⊢[ m ] coe r s A′ e′
          ⇛ pair (coe r s (dev σ m B) (fstTm (dev σ m e)))
                 (coe r s (dev σ m C) (sndTm (dev σ m e)))
      go _ eq (⇛-prod {A′ = B₁} {B′ = C₁} _ _) (⇛-prod {A′ = B₂} {B′ = C₂} B* C*)
        with prod-inj (dev σ m B) (dev σ m C) B₂ C₂ eq
      ... | eqB , eqC =
        ⇛-coe-prod opp
          (subst (λ z → σ ⊢[ m ] B₁ ⇛ z) (sym eqB) B*)
          (subst (λ z → σ ⊢[ m ] C₁ ⇛ z) (sym eqC) C*)
          e*

  tri-coe-pathP : ∀ {σ m n} {r s : Tm n} (opp : OppEnd r s)
      (B : Tm (suc (suc n))) (a0 a1 : Tm (suc n)) (p : Tm n)
      {A′ : Tm (suc n)} {p′ : Tm n}
    → σ ⊢[ m ] pathP B a0 a1 ⇛ A′
    → σ ⊢[ m ] A′ ⇛ dev σ m (pathP B a0 a1)
    → σ ⊢[ m ] p′ ⇛ dev σ m p
    → σ ⊢[ m ] coe r s A′ p′
      ⇛ coePathP r s (dev σ m B) (dev σ m a0) (dev σ m a1) (dev σ m p)
  tri-coe-pathP {σ} {m} {r = r} {s = s} opp B a0 a1 p {A′ = A′} {p′ = p′} A⇛ A* p* =
    go (dev σ m (pathP B a0 a1)) refl A⇛ A*
    where
      go : ∀ D → dev σ m (pathP B a0 a1) ≡ D
        → σ ⊢[ m ] pathP B a0 a1 ⇛ A′
        → σ ⊢[ m ] A′ ⇛ D
        → σ ⊢[ m ] coe r s A′ p′
          ⇛ coePathP r s (dev σ m B) (dev σ m a0) (dev σ m a1) (dev σ m p)
      go _ eq (⇛-pathP {A′ = B₁} {a′ = a0₁} {b′ = a1₁} _ _ _)
              (⇛-pathP {A′ = B₂} {a′ = a0₂} {b′ = a1₂} B* a0* a1*)
        with pathP-inj (dev σ m B) B₂ (dev σ m a0) a0₂ (dev σ m a1) a1₂ eq
      ... | eqB , eq0 , eq1 =
        ⇛-coe-pathP opp
          (subst (λ z → σ ⊢[ m ] B₁ ⇛ z) (sym eqB) B*)
          (subst (λ z → σ ⊢[ m ] a0₁ ⇛ z) (sym eq0) a0*)
          (subst (λ z → σ ⊢[ m ] a1₁ ⇛ z) (sym eq1) a1*)
          p*

  tri-coe-trunc : ∀ {σ m n} {r s : Tm n} (opp : OppEnd r s)
      (B : Tm (suc n)) (e : Tm n)
      {A′ : Tm (suc n)} {e′ : Tm n}
    → σ ⊢[ m ] trunc B ⇛ A′
    → σ ⊢[ m ] A′ ⇛ dev σ m (trunc B)
    → σ ⊢[ m ] e′ ⇛ dev σ m e
    → σ ⊢[ m ] coe r s A′ e′ ⇛ coeTrunc r s (dev σ m B) (dev σ m e)
  tri-coe-trunc {σ} {m} {r = r} {s = s} opp B e {A′ = A′} {e′ = e′} A⇛ A* e* =
    go (dev σ m (trunc B)) refl A⇛ A*
    where
      go : ∀ D → dev σ m (trunc B) ≡ D
        → σ ⊢[ m ] trunc B ⇛ A′
        → σ ⊢[ m ] A′ ⇛ D
        → σ ⊢[ m ] coe r s A′ e′ ⇛ coeTrunc r s (dev σ m B) (dev σ m e)
      go _ eq (⇛-trunc {A′ = B₁} _) (⇛-trunc {A′ = B₂} B*)
        with trunc-inj (dev σ m B) B₂ eq
      ... | eqB =
        ⇛-coe-trunc opp
          (subst (λ z → σ ⊢[ m ] B₁ ⇛ z) (sym eqB) B*)
          e*

  data EndDevView {n} : Tm n → Set where
    edv-i0    : EndDevView i0
    edv-i1    : EndDevView i1
    edv-other : ∀ t → (tmTag t ≡ᵇ 41) ≡ false → (tmTag t ≡ᵇ 42) ≡ false → EndDevView t

  endDevView : ∀ {n} (t : Tm n) → EndDevView t
  endDevView i0           = edv-i0
  endDevView i1           = edv-i1
  endDevView (var _)      = edv-other _ refl refl
  endDevView typ          = edv-other _ refl refl
  endDevView (pi _ _ _)   = edv-other _ refl refl
  endDevView (lam _ _ _)  = edv-other _ refl refl
  endDevView (app _ _)    = edv-other _ refl refl
  endDevView nat          = edv-other _ refl refl
  endDevView ze           = edv-other _ refl refl
  endDevView (su _)       = edv-other _ refl refl
  endDevView unit         = edv-other _ refl refl
  endDevView one          = edv-other _ refl refl
  endDevView empty        = edv-other _ refl refl
  endDevView (dty _)      = edv-other _ refl refl
  endDevView (ctor _ _)   = edv-other _ refl refl
  endDevView (mData _ _ _ _) = edv-other _ refl refl
  endDevView (mNat _ _ _ _)  = edv-other _ refl refl
  endDevView (mEmp _ _)      = edv-other _ refl refl
  endDevView (mUnit _ _ _)   = edv-other _ refl refl
  endDevView (idt _ _ _)  = edv-other _ refl refl
  endDevView rfl          = edv-other _ refl refl
  endDevView (rwt _ _ _)  = edv-other _ refl refl
  endDevView (def _)      = edv-other _ refl refl
  endDevView (ann _ _)    = edv-other _ refl refl
  endDevView (prod _ _)   = edv-other _ refl refl
  endDevView (pair _ _)   = edv-other _ refl refl
  endDevView (letp _ _)   = edv-other _ refl refl
  endDevView (nu _)       = edv-other _ refl refl
  endDevView (unf _ _)    = edv-other _ refl refl
  endDevView (ucons _)    = edv-other _ refl refl
  endDevView i64          = edv-other _ refl refl
  endDevView f32ty        = edv-other _ refl refl
  endDevView (tensor _ _) = edv-other _ refl refl
  endDevView (addi _ _)   = edv-other _ refl refl
  endDevView (muli _ _)   = edv-other _ refl refl
  endDevView (addt _ _)   = edv-other _ refl refl
  endDevView (toi64 _)    = edv-other _ refl refl
  endDevView (packi _ _)  = edv-other _ refl refl
  endDevView (word _ _)   = edv-other _ refl refl
  endDevView (f32 _ _)    = edv-other _ refl refl
  endDevView ivl          = edv-other _ refl refl
  endDevView (pathP _ _ _) = edv-other _ refl refl
  endDevView (plam _)     = edv-other _ refl refl
  endDevView (papp _ _)   = edv-other _ refl refl
  endDevView (coe _ _ _ _) = edv-other _ refl refl
  endDevView (hcom _ _ _ _ _ _ _) = edv-other _ refl refl
  endDevView (trunc _)    = edv-other _ refl refl
  endDevView (tinc _)     = edv-other _ refl refl
  endDevView (tsquash _ _ _) = edv-other _ refl refl
  endDevView (trec _ _ _ _ _) = edv-other _ refl refl
  endDevView (quot _ _)   = edv-other _ refl refl
  endDevView (qcls _)     = edv-other _ refl refl
  endDevView (qeq _ _ _ _) = edv-other _ refl refl
  endDevView (qsquash _ _ _) = edv-other _ refl refl
  endDevView (qind _ _ _ _ _ _ _) = edv-other _ refl refl
  endDevView (pdiscr _ _) = edv-other _ refl refl

  data CoeDevView {n} : Tm (suc n) → Set where
    cdv-pi    : ∀ q B C → CoeDevView (pi q B C)
    cdv-prod  : ∀ B C → CoeDevView (prod B C)
    cdv-pathP : ∀ B a0 a1 → CoeDevView (pathP B a0 a1)
    cdv-trunc : ∀ B → CoeDevView (trunc B)
    cdv-wbool : CoeDevView (word wbool [])
    cdv-nat   : CoeDevView nat
    cdv-unit  : CoeDevView unit
    cdv-empty : CoeDevView empty
    cdv-dty   : ∀ i → CoeDevView (dty i)
    cdv-f32ty : CoeDevView f32ty
    cdv-other : ∀ T → (∀ (r s : Tm n) A′ e′ → devCoeOpp r s T A′ e′ ≡ coe r s A′ e′) → CoeDevView T

  coeDevWord : ∀ {n} (op : WOp) (ts : List (Tm (suc n))) → CoeDevView (word op ts)
  coeDevWord op ts with wop≡ᵇ op wbool in wb
  ... | false = cdv-other (word op ts) (λ r s A′ e′ → cong (λ b → if b then devCoeWBool r s ts A′ e′ else coe r s A′ e′) wb)
  ... | true with wop≡ᵇ-wbool op wb
  ...   | refl with ts
  ...     | []     = cdv-wbool
  ...     | _ ∷ _  = cdv-other _ (λ _ _ _ _ → refl)

  coeDevView : ∀ {n} (T : Tm (suc n)) → CoeDevView T
  coeDevView (pi q B C)   = cdv-pi q B C
  coeDevView (prod B C)   = cdv-prod B C
  coeDevView (word op ts) = coeDevWord op ts
  coeDevView nat          = cdv-nat
  coeDevView unit         = cdv-unit
  coeDevView empty        = cdv-empty
  coeDevView (dty i)      = cdv-dty i
  coeDevView f32ty        = cdv-f32ty
  coeDevView (var _)      = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView typ          = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (lam _ _ _)  = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (app _ _)    = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView ze           = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (su _)       = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView one          = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (ctor _ _)   = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (mData _ _ _ _) = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (mNat _ _ _ _)  = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (mEmp _ _)      = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (mUnit _ _ _)   = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (idt _ _ _)  = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView rfl          = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (rwt _ _ _)  = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (def _)      = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (ann _ _)    = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (pair _ _)   = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (letp _ _)   = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (nu _)       = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (unf _ _)    = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (ucons _)    = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView i64          = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (tensor _ _) = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (addi _ _)   = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (muli _ _)   = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (addt _ _)   = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (toi64 _)    = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (packi _ _)  = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (f32 _ _)    = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView ivl          = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView i0           = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView i1          = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (pathP B a0 a1) = cdv-pathP B a0 a1
  coeDevView (plam _)     = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (papp _ _)   = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (coe _ _ _ _) = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (hcom _ _ _ _ _ _ _) = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (trunc B)    = cdv-trunc B
  coeDevView (tinc _)     = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (tsquash _ _ _) = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (trec _ _ _ _ _) = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (quot _ _)   = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (qcls _)     = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (qeq _ _ _ _) = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (qsquash _ _ _) = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (qind _ _ _ _ _ _ _) = cdv-other _ (λ _ _ _ _ → refl)
  coeDevView (pdiscr _ _) = cdv-other _ (λ _ _ _ _ → refl)

  tri-coe-opp-go : ∀ {σ m n} {r s : Tm n} (opp : OppEnd r s)
      (T : Tm (suc n)) (e : Tm n) {T′ : Tm (suc n)} {e′ : Tm n}
    → σ ⊢[ m ] r ⇛ r → σ ⊢[ m ] s ⇛ s
    → σ ⊢[ m ] T ⇛ T′ → σ ⊢[ m ] T′ ⇛ dev σ m T
    → σ ⊢[ m ] e′ ⇛ dev σ m e
    → σ ⊢[ m ] coe r s T′ e′ ⇛ devCoeOpp r s T (dev σ m T) (dev σ m e)
  tri-coe-opp-go opp T e rr ss dT T* e* with coeDevView T
  ... | cdv-pi q B C = tri-coe-pi opp q B C e dT T* e*
  ... | cdv-prod B C = tri-coe-prod opp B C e dT T* e*
  ... | cdv-pathP B a0 a1 = tri-coe-pathP opp B a0 a1 e dT T* e*
  ... | cdv-trunc B = tri-coe-trunc opp B e dT T* e*
  ... | cdv-wbool with dT
  ...   | ⇛-word ⇛L-[] = ⇛-coe-base opp cb-wbool e*
  ...   | ⇛-wred ⇛L-[] ()
  tri-coe-opp-go opp .nat   _ _ _ ⇛-nat   _ e* | cdv-nat   = ⇛-coe-base opp cb-nat e*
  tri-coe-opp-go opp .unit  _ _ _ ⇛-unit  _ e* | cdv-unit  = ⇛-coe-base opp cb-unit e*
  tri-coe-opp-go opp .empty _ _ _ ⇛-empty _ e* | cdv-empty = ⇛-coe-base opp cb-empty e*
  tri-coe-opp-go opp .(dty _) _ _ _ ⇛-dty _ e* | cdv-dty _ = ⇛-coe-base opp cb-dty e*
  tri-coe-opp-go opp .f32ty _ _ _ ⇛-f32ty _ e* | cdv-f32ty = ⇛-coe-base opp cb-f32ty e*
  tri-coe-opp-go {σ} {m} {r = r} {s = s} opp _ e rr ss _ T* e* | cdv-other T eq
    rewrite eq r s (dev σ m T) (dev σ m e) = ⇛-coe rr ss T* e*

  tri-coe : ∀ {σ m n} (r s : Tm n) (A : Tm (suc n)) (e : Tm n) {r′ s′ : Tm n} {A′ : Tm (suc n)} {e′ : Tm n}
    → σ ⊢[ m ] r ⇛ r′ → σ ⊢[ m ] s ⇛ s′ → σ ⊢[ m ] A ⇛ A′
    → σ ⊢[ m ] r′ ⇛ dev σ m r → σ ⊢[ m ] s′ ⇛ dev σ m s
    → σ ⊢[ m ] A′ ⇛ dev σ m A → σ ⊢[ m ] e′ ⇛ dev σ m e
    → σ ⊢[ m ] coe r′ s′ A′ e′ ⇛ devCoe r s A (dev σ m r) (dev σ m s) (dev σ m A) (dev σ m e)
  tri-coe r s A e r⇛ s⇛ A⇛ r* s* A* e* with endDevView r | endDevView s
  ... | edv-i0 | edv-i0 with r⇛ | s⇛
  ...   | ⇛-i0 | ⇛-i0 = ⇛-coe00 e*
  tri-coe .i0 .i1 A e ⇛-i0 ⇛-i1 A⇛ _ _ A* e* | edv-i0 | edv-i1 =
    tri-coe-opp-go opp-01 A e ⇛-i0 ⇛-i1 A⇛ A* e*
  tri-coe .i0 _ A _ ⇛-i0 _ _ r* s* A* e* | edv-i0 | edv-other s eq41 eq42
    rewrite eq41 | eq42 = ⇛-coe r* s* A* e*
  tri-coe .i1 .i1 A _ ⇛-i1 ⇛-i1 _ _ _ _ e* | edv-i1 | edv-i1 = ⇛-coe11 e*
  tri-coe .i1 .i0 A e ⇛-i1 ⇛-i0 A⇛ _ _ A* e* | edv-i1 | edv-i0 =
    tri-coe-opp-go opp-10 A e ⇛-i1 ⇛-i0 A⇛ A* e*
  tri-coe .i1 _ A _ ⇛-i1 _ _ r* s* A* e* | edv-i1 | edv-other s eq41 eq42
    rewrite eq41 | eq42 = ⇛-coe r* s* A* e*
  tri-coe _ _ A _ _ _ _ r* s* A* e* | edv-other r eq41 eq42 | _
    rewrite eq41 | eq42 = ⇛-coe r* s* A* e*

  tri-hcom : ∀ {σ m n} (r s : Tm n) (A : Tm (suc n)) (x : Tm n) (u0 u1 c : Tm (suc n))
      {r′ s′ : Tm n} {A′ : Tm (suc n)} {x′ : Tm n} {u0′ u1′ c′ : Tm (suc n)}
    → σ ⊢[ m ] r ⇛ r′ → σ ⊢[ m ] s ⇛ s′ → σ ⊢[ m ] x ⇛ x′
    → σ ⊢[ m ] r′ ⇛ dev σ m r → σ ⊢[ m ] s′ ⇛ dev σ m s
    → σ ⊢[ m ] A′ ⇛ dev σ m A → σ ⊢[ m ] x′ ⇛ dev σ m x
    → σ ⊢[ m ] u0′ ⇛ dev σ m u0 → σ ⊢[ m ] u1′ ⇛ dev σ m u1 → σ ⊢[ m ] c′ ⇛ dev σ m c
    → σ ⊢[ m ] hcom r′ s′ A′ x′ u0′ u1′ c′ ⇛ devHcom r s x (dev σ m r) (dev σ m s) (dev σ m A) (dev σ m x) (dev σ m u0) (dev σ m u1) (dev σ m c)
  tri-hcom r s A x u0 u1 c r⇛ s⇛ x⇛ r* s* A* x* u0* u1* c* with endDevView r | endDevView s | endDevView x
  tri-hcom .i0 .i0 _ _ _ _ _ ⇛-i0 ⇛-i0 _ _ _ _ x* _ _ c* | edv-i0 | edv-i0 | _ = ⇛-hcom00 x* c*
  tri-hcom .i0 .i1 _ .i0 _ _ _ ⇛-i0 ⇛-i1 ⇛-i0 _ _ _ _ u0* _ _ | edv-i0 | edv-i1 | edv-i0 = ⇛-hcom01-0 u0*
  tri-hcom .i0 .i1 _ .i1 _ _ _ ⇛-i0 ⇛-i1 ⇛-i1 _ _ _ _ _ u1* _ | edv-i0 | edv-i1 | edv-i1 = ⇛-hcom01-1 u1*
  tri-hcom .i0 .i1 _ _ _ _ _ ⇛-i0 ⇛-i1 _ _ _ A* x* u0* u1* c* | edv-i0 | edv-i1 | edv-other _ x41 x42
    rewrite x41 | x42 = ⇛-hcom ⇛-i0 ⇛-i1 A* x* u0* u1* c*
  tri-hcom .i0 _ _ _ _ _ _ ⇛-i0 _ _ r* s* A* x* u0* u1* c* | edv-i0 | edv-other _ s41 s42 | _
    rewrite s41 | s42 = ⇛-hcom r* s* A* x* u0* u1* c*
  tri-hcom .i1 .i1 _ _ _ _ _ ⇛-i1 ⇛-i1 _ _ _ _ x* _ _ c* | edv-i1 | edv-i1 | _ = ⇛-hcom11 x* c*
  tri-hcom .i1 .i0 _ .i0 _ _ _ ⇛-i1 ⇛-i0 ⇛-i0 _ _ _ _ u0* _ _ | edv-i1 | edv-i0 | edv-i0 = ⇛-hcom10-0 u0*
  tri-hcom .i1 .i0 _ .i1 _ _ _ ⇛-i1 ⇛-i0 ⇛-i1 _ _ _ _ _ u1* _ | edv-i1 | edv-i0 | edv-i1 = ⇛-hcom10-1 u1*
  tri-hcom .i1 .i0 _ _ _ _ _ ⇛-i1 ⇛-i0 _ _ _ A* x* u0* u1* c* | edv-i1 | edv-i0 | edv-other _ x41 x42
    rewrite x41 | x42 = ⇛-hcom ⇛-i1 ⇛-i0 A* x* u0* u1* c*
  tri-hcom .i1 _ _ _ _ _ _ ⇛-i1 _ _ r* s* A* x* u0* u1* c* | edv-i1 | edv-other _ s41 s42 | _
    rewrite s41 | s42 = ⇛-hcom r* s* A* x* u0* u1* c*
  tri-hcom _ _ _ _ _ _ _ _ _ _ r* s* A* x* u0* u1* c* | edv-other _ r41 r42 | _ | _
    rewrite r41 | r42 = ⇛-hcom r* s* A* x* u0* u1* c*

  tri-tsquash : ∀ {σ m n} (x y r : Tm n) {x′ y′ r′ : Tm n}
    → σ ⊢[ m ] r ⇛ r′
    → σ ⊢[ m ] x′ ⇛ dev σ m x → σ ⊢[ m ] y′ ⇛ dev σ m y → σ ⊢[ m ] r′ ⇛ dev σ m r
    → σ ⊢[ m ] tsquash x′ y′ r′ ⇛ devTsquash r (dev σ m x) (dev σ m y) (dev σ m r)
  tri-tsquash x y r r⇛ x* y* r* with endDevView r
  tri-tsquash _ _ .i0 ⇛-i0 x* _ _ | edv-i0 = ⇛-tsquash0 x*
  tri-tsquash _ _ .i1 ⇛-i1 _ y* _ | edv-i1 = ⇛-tsquash1 y*
  tri-tsquash _ _ _ _ x* y* r* | edv-other _ r41 r42
    rewrite r41 | r42 = ⇛-tsquash x* y* r*

  data TincDevView {n} : Tm n → Set where
    tdv-tinc  : ∀ a → TincDevView (tinc a)
    tdv-other : ∀ t → (tmTag t ≡ᵇ 49) ≡ false → TincDevView t

  tincDevView : ∀ {n} (t : Tm n) → TincDevView t
  tincDevView (tinc a)         = tdv-tinc a
  tincDevView (var _)          = tdv-other _ refl
  tincDevView typ              = tdv-other _ refl
  tincDevView (pi _ _ _)       = tdv-other _ refl
  tincDevView (lam _ _ _)      = tdv-other _ refl
  tincDevView (app _ _)        = tdv-other _ refl
  tincDevView nat              = tdv-other _ refl
  tincDevView ze               = tdv-other _ refl
  tincDevView (su _)           = tdv-other _ refl
  tincDevView unit             = tdv-other _ refl
  tincDevView one              = tdv-other _ refl
  tincDevView empty            = tdv-other _ refl
  tincDevView (dty _)          = tdv-other _ refl
  tincDevView (ctor _ _)       = tdv-other _ refl
  tincDevView (mData _ _ _ _)  = tdv-other _ refl
  tincDevView (mNat _ _ _ _)   = tdv-other _ refl
  tincDevView (mEmp _ _)       = tdv-other _ refl
  tincDevView (mUnit _ _ _)    = tdv-other _ refl
  tincDevView (idt _ _ _)      = tdv-other _ refl
  tincDevView rfl              = tdv-other _ refl
  tincDevView (rwt _ _ _)      = tdv-other _ refl
  tincDevView (def _)          = tdv-other _ refl
  tincDevView (ann _ _)        = tdv-other _ refl
  tincDevView (prod _ _)       = tdv-other _ refl
  tincDevView (pair _ _)       = tdv-other _ refl
  tincDevView (letp _ _)       = tdv-other _ refl
  tincDevView (nu _)           = tdv-other _ refl
  tincDevView (unf _ _)        = tdv-other _ refl
  tincDevView (ucons _)        = tdv-other _ refl
  tincDevView i64              = tdv-other _ refl
  tincDevView f32ty            = tdv-other _ refl
  tincDevView (tensor _ _)     = tdv-other _ refl
  tincDevView (addi _ _)       = tdv-other _ refl
  tincDevView (muli _ _)       = tdv-other _ refl
  tincDevView (addt _ _)       = tdv-other _ refl
  tincDevView (toi64 _)        = tdv-other _ refl
  tincDevView (packi _ _)      = tdv-other _ refl
  tincDevView (word _ _)       = tdv-other _ refl
  tincDevView (f32 _ _)        = tdv-other _ refl
  tincDevView ivl              = tdv-other _ refl
  tincDevView i0               = tdv-other _ refl
  tincDevView i1               = tdv-other _ refl
  tincDevView (pathP _ _ _)    = tdv-other _ refl
  tincDevView (plam _)         = tdv-other _ refl
  tincDevView (papp _ _)       = tdv-other _ refl
  tincDevView (coe _ _ _ _)    = tdv-other _ refl
  tincDevView (hcom _ _ _ _ _ _ _) = tdv-other _ refl
  tincDevView (trunc _)        = tdv-other _ refl
  tincDevView (tsquash _ _ _)  = tdv-other _ refl
  tincDevView (trec _ _ _ _ _) = tdv-other _ refl
  tincDevView (quot _ _)       = tdv-other _ refl
  tincDevView (qcls _)         = tdv-other _ refl
  tincDevView (qeq _ _ _ _)    = tdv-other _ refl
  tincDevView (qsquash _ _ _)  = tdv-other _ refl
  tincDevView (qind _ _ _ _ _ _ _) = tdv-other _ refl
  tincDevView (pdiscr _ _) = tdv-other _ refl

  tri-trec : ∀ {σ m n} (A B h f e : Tm n) {A′ B′ h′ f′ e′ : Tm n}
    → σ ⊢[ m ] e ⇛ e′
    → σ ⊢[ m ] A′ ⇛ dev σ m A → σ ⊢[ m ] B′ ⇛ dev σ m B
    → σ ⊢[ m ] h′ ⇛ dev σ m h → σ ⊢[ m ] f′ ⇛ dev σ m f → σ ⊢[ m ] e′ ⇛ dev σ m e
    → σ ⊢[ m ] trec A′ B′ h′ f′ e′ ⇛ devTrec e (dev σ m A) (dev σ m B) (dev σ m h) (dev σ m f) (dev σ m e)
  tri-trec A B h f e e⇛ A* B* h* f* e* with tincDevView e
  tri-trec _ _ _ _ .(tinc _) (⇛-tinc _) _ _ _ f* (⇛-tinc a*) | tdv-tinc _ = ⇛-ιtrec f* a*
  tri-trec _ _ _ _ _ _ A* B* h* f* e* | tdv-other _ e49 rewrite e49 = ⇛-trec A* B* h* f* e*

  tri-qeq : ∀ {σ m n} (a b rel r : Tm n) {a′ b′ rel′ r′ : Tm n}
    → σ ⊢[ m ] r ⇛ r′
    → σ ⊢[ m ] a′ ⇛ dev σ m a → σ ⊢[ m ] b′ ⇛ dev σ m b
    → σ ⊢[ m ] rel′ ⇛ dev σ m rel → σ ⊢[ m ] r′ ⇛ dev σ m r
    → σ ⊢[ m ] qeq a′ b′ rel′ r′ ⇛ devQeq r (dev σ m a) (dev σ m b) (dev σ m rel) (dev σ m r)
  tri-qeq a b rel r r⇛ a* b* rel* r* with endDevView r
  tri-qeq _ _ _ .i0 ⇛-i0 a* _ _ _ | edv-i0 = ⇛-qeq0 a*
  tri-qeq _ _ _ .i1 ⇛-i1 _ b* _ _ | edv-i1 = ⇛-qeq1 b*
  tri-qeq _ _ _ _ _ a* b* rel* r* | edv-other _ r41 r42
    rewrite r41 | r42 = ⇛-qeq a* b* rel* r*

  tri-qsquash : ∀ {σ m n} (p q r : Tm n) {p′ q′ r′ : Tm n}
    → σ ⊢[ m ] r ⇛ r′
    → σ ⊢[ m ] p′ ⇛ dev σ m p → σ ⊢[ m ] q′ ⇛ dev σ m q → σ ⊢[ m ] r′ ⇛ dev σ m r
    → σ ⊢[ m ] qsquash p′ q′ r′ ⇛ devQsquash r (dev σ m p) (dev σ m q) (dev σ m r)
  tri-qsquash p q r r⇛ p* q* r* with endDevView r
  tri-qsquash _ _ .i0 ⇛-i0 p* _ _ | edv-i0 = ⇛-qsquash0 p*
  tri-qsquash _ _ .i1 ⇛-i1 _ q* _ | edv-i1 = ⇛-qsquash1 q*
  tri-qsquash _ _ _ _ p* q* r* | edv-other _ r41 r42
    rewrite r41 | r42 = ⇛-qsquash p* q* r*

  data QclsDevView {n} : Tm n → Set where
    qdv-qcls  : ∀ a → QclsDevView (qcls a)
    qdv-other : ∀ t → (tmTag t ≡ᵇ 53) ≡ false → QclsDevView t

  qclsDevView : ∀ {n} (t : Tm n) → QclsDevView t
  qclsDevView (qcls a)         = qdv-qcls a
  qclsDevView (var _)          = qdv-other _ refl
  qclsDevView typ              = qdv-other _ refl
  qclsDevView (pi _ _ _)       = qdv-other _ refl
  qclsDevView (lam _ _ _)      = qdv-other _ refl
  qclsDevView (app _ _)        = qdv-other _ refl
  qclsDevView nat              = qdv-other _ refl
  qclsDevView ze               = qdv-other _ refl
  qclsDevView (su _)           = qdv-other _ refl
  qclsDevView unit             = qdv-other _ refl
  qclsDevView one              = qdv-other _ refl
  qclsDevView empty            = qdv-other _ refl
  qclsDevView (dty _)          = qdv-other _ refl
  qclsDevView (ctor _ _)       = qdv-other _ refl
  qclsDevView (mData _ _ _ _)  = qdv-other _ refl
  qclsDevView (mNat _ _ _ _)   = qdv-other _ refl
  qclsDevView (mEmp _ _)       = qdv-other _ refl
  qclsDevView (mUnit _ _ _)    = qdv-other _ refl
  qclsDevView (idt _ _ _)      = qdv-other _ refl
  qclsDevView rfl              = qdv-other _ refl
  qclsDevView (rwt _ _ _)      = qdv-other _ refl
  qclsDevView (def _)          = qdv-other _ refl
  qclsDevView (ann _ _)        = qdv-other _ refl
  qclsDevView (prod _ _)       = qdv-other _ refl
  qclsDevView (pair _ _)       = qdv-other _ refl
  qclsDevView (letp _ _)       = qdv-other _ refl
  qclsDevView (nu _)           = qdv-other _ refl
  qclsDevView (unf _ _)        = qdv-other _ refl
  qclsDevView (ucons _)        = qdv-other _ refl
  qclsDevView i64              = qdv-other _ refl
  qclsDevView f32ty            = qdv-other _ refl
  qclsDevView (tensor _ _)     = qdv-other _ refl
  qclsDevView (addi _ _)       = qdv-other _ refl
  qclsDevView (muli _ _)       = qdv-other _ refl
  qclsDevView (addt _ _)       = qdv-other _ refl
  qclsDevView (toi64 _)        = qdv-other _ refl
  qclsDevView (packi _ _)      = qdv-other _ refl
  qclsDevView (word _ _)       = qdv-other _ refl
  qclsDevView (f32 _ _)        = qdv-other _ refl
  qclsDevView ivl              = qdv-other _ refl
  qclsDevView i0               = qdv-other _ refl
  qclsDevView i1               = qdv-other _ refl
  qclsDevView (pathP _ _ _)    = qdv-other _ refl
  qclsDevView (plam _)         = qdv-other _ refl
  qclsDevView (papp _ _)       = qdv-other _ refl
  qclsDevView (coe _ _ _ _)    = qdv-other _ refl
  qclsDevView (hcom _ _ _ _ _ _ _) = qdv-other _ refl
  qclsDevView (trunc _)        = qdv-other _ refl
  qclsDevView (tinc _)         = qdv-other _ refl
  qclsDevView (tsquash _ _ _)  = qdv-other _ refl
  qclsDevView (trec _ _ _ _ _) = qdv-other _ refl
  qclsDevView (quot _ _)       = qdv-other _ refl
  qclsDevView (qeq _ _ _ _)    = qdv-other _ refl
  qclsDevView (qsquash _ _ _)  = qdv-other _ refl
  qclsDevView (qind _ _ _ _ _ _ _) = qdv-other _ refl
  qclsDevView (pdiscr _ _) = qdv-other _ refl

  tri-qind : ∀ {σ m n} (A R B h f resp e : Tm n) {A′ R′ B′ h′ f′ resp′ e′ : Tm n}
    → σ ⊢[ m ] e ⇛ e′
    → σ ⊢[ m ] A′ ⇛ dev σ m A → σ ⊢[ m ] R′ ⇛ dev σ m R → σ ⊢[ m ] B′ ⇛ dev σ m B
    → σ ⊢[ m ] h′ ⇛ dev σ m h → σ ⊢[ m ] f′ ⇛ dev σ m f
    → σ ⊢[ m ] resp′ ⇛ dev σ m resp → σ ⊢[ m ] e′ ⇛ dev σ m e
    → σ ⊢[ m ] qind A′ R′ B′ h′ f′ resp′ e′
      ⇛ devQind e (dev σ m A) (dev σ m R) (dev σ m B) (dev σ m h) (dev σ m f) (dev σ m resp) (dev σ m e)
  tri-qind A R B h f resp e e⇛ A* R* B* h* f* resp* e* with qclsDevView e
  tri-qind _ _ _ _ _ _ .(qcls _) (⇛-qcls _) _ _ _ _ f* _ (⇛-qcls a*) | qdv-qcls _ = ⇛-ιqind f* a*
  tri-qind _ _ _ _ _ _ _ _ A* R* B* h* f* resp* e* | qdv-other _ e53
    rewrite e53 = ⇛-qind A* R* B* h* f* resp* e*

  -- mNat: the development contracts the redex iff the scrutinee is ze or su.
  tri-mNat : ∀ {σ m n} {e e′ : Tm n} {P P′ : Tm (suc n)} {z z′ : Tm n} {s s′ : Tm (suc n)}
    → σ ⊢[ m ] e ⇛ e′ → σ ⊢[ m ] e′ ⇛ dev σ m e → σ ⊢[ m ] P′ ⇛ dev σ m P
    → σ ⊢[ m ] z′ ⇛ dev σ m z → σ ⊢[ m ] s′ ⇛ dev σ m s
    → σ ⊢[ m ] mNat e′ P′ z′ s′ ⇛ dev σ m (mNat e P z s)
  tri-mNat {e = ze} ⇛-ze _ _ z* _ = ⇛-ιz z*
  tri-mNat {e = su u} (⇛-su _) (⇛-su u*) _ _ s* = ⇛-ιs u* s*
  tri-mNat {e = var _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = typ} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = pi _ _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = lam _ _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = app _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = nat} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = unit} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = one} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = empty} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = dty _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = ctor _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = mData _ _ ars _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = mNat _ _ _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = mEmp _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = mUnit _ _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = idt _ _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = rfl} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = rwt _ _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = def _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = ann _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = prod _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = pair _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = letp _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = nu _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = unf _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = ucons _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = i64} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = f32ty} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = tensor _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = addi _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = muli _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = addt _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = toi64 _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = packi _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = word _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = f32 _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = ivl} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = i0} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = i1} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = pathP _ _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = plam _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = papp _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = coe _ _ _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = hcom _ _ _ _ _ _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = trunc _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = tinc _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = tsquash _ _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = trec _ _ _ _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = quot _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = qcls _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = qeq _ _ _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = qsquash _ _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = qind _ _ _ _ _ _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*
  tri-mNat {e = pdiscr _ _} _ e* P* z* s* = ⇛-mNat e* P* z* s*

  -- mUnit: the development contracts the redex iff the scrutinee is one.
  tri-mUnit : ∀ {σ m n} {e e′ : Tm n} {P P′ : Tm (suc n)} {u u′ : Tm n}
    → σ ⊢[ m ] e ⇛ e′ → σ ⊢[ m ] e′ ⇛ dev σ m e → σ ⊢[ m ] P′ ⇛ dev σ m P
    → σ ⊢[ m ] u′ ⇛ dev σ m u
    → σ ⊢[ m ] mUnit e′ P′ u′ ⇛ dev σ m (mUnit e P u)
  tri-mUnit {e = one} ⇛-one _ _ u* = ⇛-ιtt u*
  tri-mUnit {e = var _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = typ} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = pi _ _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = lam _ _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = app _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = nat} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = ze} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = su _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = unit} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = empty} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = dty _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = ctor _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = mData _ _ ars _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = mNat _ _ _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = mEmp _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = mUnit _ _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = idt _ _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = rfl} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = rwt _ _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = def _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = ann _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = prod _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = pair _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = letp _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = nu _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = unf _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = ucons _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = i64} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = f32ty} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = tensor _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = addi _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = muli _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = addt _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = toi64 _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = packi _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = word _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = f32 _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = ivl} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = i0} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = i1} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = pathP _ _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = plam _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = papp _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = coe _ _ _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = hcom _ _ _ _ _ _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = trunc _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = tinc _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = tsquash _ _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = trec _ _ _ _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = quot _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = qcls _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = qeq _ _ _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = qsquash _ _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = qind _ _ _ _ _ _ _} _ e* P* u* = ⇛-mUnit e* P* u*
  tri-mUnit {e = pdiscr _ _} _ e* P* u* = ⇛-mUnit e* P* u*

  -- letp: the development contracts the redex iff the scrutinee is a pair.
  tri-letp : ∀ {σ m n} {e e′ : Tm n} {t t′ : Tm (suc (suc n))}
    → σ ⊢[ m ] e ⇛ e′ → σ ⊢[ m ] e′ ⇛ dev σ m e → σ ⊢[ m ] t′ ⇛ dev σ m t
    → σ ⊢[ m ] letp e′ t′ ⇛ dev σ m (letp e t)
  tri-letp {e = pair a b} (⇛-pair _ _) (⇛-pair a* b*) t* = ⇛-ιletp a* b* t*
  tri-letp {e = one} _ e* t* = ⇛-letp e* t*
  tri-letp {e = var _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = typ} _ e* t* = ⇛-letp e* t*
  tri-letp {e = pi _ _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = lam _ _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = app _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = nat} _ e* t* = ⇛-letp e* t*
  tri-letp {e = ze} _ e* t* = ⇛-letp e* t*
  tri-letp {e = su _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = unit} _ e* t* = ⇛-letp e* t*
  tri-letp {e = empty} _ e* t* = ⇛-letp e* t*
  tri-letp {e = dty _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = ctor _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = mData _ _ ars _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = mNat _ _ _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = mEmp _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = mUnit _ _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = idt _ _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = rfl} _ e* t* = ⇛-letp e* t*
  tri-letp {e = rwt _ _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = def _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = ann _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = prod _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = letp _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = nu _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = unf _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = ucons _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = i64} _ e* t* = ⇛-letp e* t*
  tri-letp {e = f32ty} _ e* t* = ⇛-letp e* t*
  tri-letp {e = tensor _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = addi _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = muli _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = addt _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = toi64 _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = packi _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = word _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = f32 _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = ivl} _ e* t* = ⇛-letp e* t*
  tri-letp {e = i0} _ e* t* = ⇛-letp e* t*
  tri-letp {e = i1} _ e* t* = ⇛-letp e* t*
  tri-letp {e = pathP _ _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = plam _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = papp _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = coe _ _ _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = hcom _ _ _ _ _ _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = trunc _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = tinc _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = tsquash _ _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = trec _ _ _ _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = quot _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = qcls _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = qeq _ _ _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = qsquash _ _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = qind _ _ _ _ _ _ _} _ e* t* = ⇛-letp e* t*
  tri-letp {e = pdiscr _ _} _ e* t* = ⇛-letp e* t*

  -- rwt: the development contracts the redex iff the equation is rfl.
  tri-rwt : ∀ {σ m n} {e e′ : Tm n} {P P′ : Tm (suc n)} {t t′ : Tm n}
    → σ ⊢[ m ] e ⇛ e′ → σ ⊢[ m ] e′ ⇛ dev σ m e → σ ⊢[ m ] P′ ⇛ dev σ m P
    → σ ⊢[ m ] t′ ⇛ dev σ m t
    → σ ⊢[ m ] rwt e′ P′ t′ ⇛ dev σ m (rwt e P t)
  tri-rwt {e = rfl} ⇛-rfl _ _ t* = ⇛-ιrfl t*
  tri-rwt {e = var _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = typ} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = pi _ _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = lam _ _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = app _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = nat} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = ze} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = su _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = unit} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = one} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = empty} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = dty _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = ctor _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = mData _ _ ars _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = mNat _ _ _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = mEmp _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = mUnit _ _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = idt _ _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = rwt _ _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = def _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = ann _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = prod _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = pair _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = letp _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = nu _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = unf _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = ucons _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = i64} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = f32ty} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = tensor _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = addi _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = muli _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = addt _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = toi64 _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = packi _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = word _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = f32 _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = ivl} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = i0} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = i1} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = pathP _ _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = plam _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = papp _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = coe _ _ _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = hcom _ _ _ _ _ _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = trunc _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = tinc _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = tsquash _ _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = trec _ _ _ _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = quot _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = qcls _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = qeq _ _ _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = qsquash _ _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = qind _ _ _ _ _ _ _} _ e* P* t* = ⇛-rwt e* P* t*
  tri-rwt {e = pdiscr _ _} _ e* P* t* = ⇛-rwt e* P* t*

  -- uncons contracts exactly when the scrutinee is one of the two
  -- syntactic redexes. A congruence reduct of a redex is still a redex,
  -- so it takes the same step; anything else stays under uncons.
  tri-ucons : ∀ {σ m n} {e e′ : Tm n}
    → σ ⊢[ m ] e ⇛ e′ → σ ⊢[ m ] e′ ⇛ dev σ m e
    → σ ⊢[ m ] ucons e′ ⇛ dev σ m (ucons e)
  tri-ucons {e = unf s (lam q A (pair h t))} e⇛ e* =
    ucons-lam-pair s q A h t e⇛ e*
  tri-ucons {e = unf (pair a b) (lam q A (var zero))} e⇛ e* =
    ucons-lam-var0 a b q A e⇛ e*
  tri-ucons {e = var _} _ e* = ⇛-ucons e*
  tri-ucons {e = typ} _ e* = ⇛-ucons e*
  tri-ucons {e = pi _ _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = lam _ _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = app _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = nat} _ e* = ⇛-ucons e*
  tri-ucons {e = ze} _ e* = ⇛-ucons e*
  tri-ucons {e = su _} _ e* = ⇛-ucons e*
  tri-ucons {e = unit} _ e* = ⇛-ucons e*
  tri-ucons {e = one} _ e* = ⇛-ucons e*
  tri-ucons {e = empty} _ e* = ⇛-ucons e*
  tri-ucons {e = dty _} _ e* = ⇛-ucons e*
  tri-ucons {e = ctor _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = mData _ _ ars _} _ e* = ⇛-ucons e*
  tri-ucons {e = mNat _ _ _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = mEmp _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = mUnit _ _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = idt _ _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = rfl} _ e* = ⇛-ucons e*
  tri-ucons {e = rwt _ _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = def _} _ e* = ⇛-ucons e*
  tri-ucons {e = ann _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = prod _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = pair _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = letp _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = nu _} _ e* = ⇛-ucons e*
  tri-ucons {e = ucons _} _ e* = ⇛-ucons e*
  tri-ucons {e = i64} _ e* = ⇛-ucons e*
  tri-ucons {e = f32ty} _ e* = ⇛-ucons e*
  tri-ucons {e = tensor _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = addi _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = muli _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = addt _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = toi64 _} _ e* = ⇛-ucons e*
  tri-ucons {e = packi _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = word _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = f32 _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = ivl} _ e* = ⇛-ucons e*
  tri-ucons {e = i0} _ e* = ⇛-ucons e*
  tri-ucons {e = i1} _ e* = ⇛-ucons e*
  tri-ucons {e = pathP _ _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = plam _} _ e* = ⇛-ucons e*
  tri-ucons {e = papp _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = coe _ _ _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = hcom _ _ _ _ _ _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = trunc _} _ e* = ⇛-ucons e*
  tri-ucons {e = tinc _} _ e* = ⇛-ucons e*
  tri-ucons {e = tsquash _ _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = trec _ _ _ _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = quot _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = qcls _} _ e* = ⇛-ucons e*
  tri-ucons {e = qeq _ _ _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = qsquash _ _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = qind _ _ _ _ _ _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = pdiscr _ _} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (var _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ typ} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (pi _ _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (app _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ nat} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ ze} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (su _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ unit} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ one} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ empty} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (dty _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (ctor _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (mData _ _ ars _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (mNat _ _ _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (mEmp _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (mUnit _ _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (idt _ _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ rfl} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (rwt _ _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (def _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (ann _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (prod _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (pair _ _)}
            (⇛-unf _ (⇛-pair _ _))
            (⇛-unf s* (⇛-pair h* t*)) =
    ⇛-ιβr h* t* s*
  tri-ucons {e = unf _ (letp _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (nu _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (unf _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (ucons _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ i64} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ f32ty} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (tensor _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (addi _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (muli _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (addt _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (toi64 _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (packi _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (word _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (f32 _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ ivl} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ i0} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ i1} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (pathP _ _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (plam _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (papp _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (coe _ _ _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (hcom _ _ _ _ _ _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (trunc _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (tinc _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (tsquash _ _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (trec _ _ _ _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (quot _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (qcls _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (qeq _ _ _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (qsquash _ _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (qind _ _ _ _ _ _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (pdiscr _ _)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (var (suc _)))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ typ)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (pi _ _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (lam _ _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (app _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ nat)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ ze)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (su _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ unit)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ one)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ empty)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (dty _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (ctor _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (mData _ _ ars _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (mNat _ _ _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (mEmp _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (mUnit _ _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (idt _ _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ rfl)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (rwt _ _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (def _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (ann _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (prod _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (letp _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (nu _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (unf _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (ucons _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ i64)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ f32ty)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (tensor _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (addi _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (muli _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (addt _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (toi64 _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (packi _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (word _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (f32 _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ ivl)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ i0)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ i1)} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (pathP _ _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (plam _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (papp _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (coe _ _ _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (hcom _ _ _ _ _ _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (trunc _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (tinc _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (tsquash _ _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (trec _ _ _ _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (quot _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (qcls _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (qeq _ _ _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (qsquash _ _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (qind _ _ _ _ _ _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf _ (lam _ _ (pdiscr _ _))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (var _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf typ (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (pi _ _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (lam _ _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (app _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf nat (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf ze (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (su _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf unit (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf one (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf empty (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (dty _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (ctor _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (mData _ _ ars _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (mNat _ _ _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (mEmp _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (mUnit _ _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (idt _ _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf rfl (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (rwt _ _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (def _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (ann _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (prod _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (letp _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (nu _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (unf _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (ucons _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf i64 (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf f32ty (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (tensor _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (addi _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (muli _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (addt _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (toi64 _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (packi _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (word _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (f32 _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf ivl (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf i0 (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf i1 (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (pathP _ _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (plam _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (papp _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (coe _ _ _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (hcom _ _ _ _ _ _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (trunc _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (tinc _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (tsquash _ _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (trec _ _ _ _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (quot _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (qcls _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (qeq _ _ _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (qsquash _ _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (qind _ _ _ _ _ _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*
  tri-ucons {e = unf (pdiscr _ _) (lam _ _ (var zero))} _ e* = ⇛-ucons e*

------------------------------------------------------------------------
-- Diamond, and confluence of the reflexive-transitive closure.
------------------------------------------------------------------------

diamond : ∀ {σ m n} {t u v : Tm n}
  → σ ⊢[ m ] t ⇛ u → σ ⊢[ m ] t ⇛ v
  → ∃ λ w → (σ ⊢[ m ] u ⇛ w) × (σ ⊢[ m ] v ⇛ w)
diamond {σ} {m} {t = t} d e = dev σ m t , tri d , tri e

data _⊢[_]_⇛*_ (σ : Sig) (m : Mode) {n} : Tm n → Tm n → Set where
  ⇛*-refl : ∀ {t} → σ ⊢[ m ] t ⇛* t
  ⇛*-step : ∀ {t u v} → σ ⊢[ m ] t ⇛ u → σ ⊢[ m ] u ⇛* v → σ ⊢[ m ] t ⇛* v

⇛*-one : ∀ {σ m n} {t u : Tm n} → σ ⊢[ m ] t ⇛ u → σ ⊢[ m ] t ⇛* u
⇛*-one d = ⇛*-step d ⇛*-refl

⇛*-trans : ∀ {σ m n} {t u v : Tm n}
  → σ ⊢[ m ] t ⇛* u → σ ⊢[ m ] u ⇛* v → σ ⊢[ m ] t ⇛* v
⇛*-trans ⇛*-refl r = r
⇛*-trans (⇛*-step d r) r′ = ⇛*-step d (⇛*-trans r r′)

-- Instantiation is a substitution, so it is a congruence of ⇛*.
⇛*-inst : ∀ {σ m n} (t : Tm (suc n)) {a a′ : Tm n}
  → σ ⊢[ m ] a ⇛* a′ → σ ⊢[ m ] inst t a ⇛* inst t a′
⇛*-inst t ⇛*-refl = ⇛*-refl
⇛*-inst t (⇛*-step d r) = ⇛*-step (⇛-sub-l t (⇛σ-inst d)) (⇛*-inst t r)

strip : ∀ {σ m n} {t u v : Tm n}
  → σ ⊢[ m ] t ⇛ u → σ ⊢[ m ] t ⇛* v
  → ∃ λ w → (σ ⊢[ m ] u ⇛* w) × (σ ⊢[ m ] v ⇛ w)
strip d ⇛*-refl = _ , ⇛*-refl , d
strip d (⇛*-step e r) with diamond d e
... | w , uw , vw with strip vw r
...   | w′ , ww′ , vw′ = w′ , ⇛*-step uw ww′ , vw′

confluence : ∀ {σ m n} {t u v : Tm n}
  → σ ⊢[ m ] t ⇛* u → σ ⊢[ m ] t ⇛* v
  → ∃ λ w → (σ ⊢[ m ] u ⇛* w) × (σ ⊢[ m ] v ⇛* w)
confluence ⇛*-refl r = _ , r , ⇛*-refl
confluence (⇛*-step d r) r′ with strip d r′
... | w , uw , vw with confluence r uw
...   | w′ , uw′ , ww′ = w′ , uw′ , ⇛*-step vw ww′

⇛*-mode : ∀ {σ m m′ n} {t u : Tm n} → m ≤ᵐ m′ → σ ⊢[ m ] t ⇛* u → σ ⊢[ m′ ] t ⇛* u
⇛*-mode h ⇛*-refl = ⇛*-refl
⇛*-mode h (⇛*-step d r) = ⇛*-step (⇛-mode h d) (⇛*-mode h r)

⇛*-sub-r : ∀ {σ m n k} (τ : Fin n → Tm k) {t u : Tm n}
  → σ ⊢[ m ] t ⇛* u → σ ⊢[ m ] sub τ t ⇛* sub τ u
⇛*-sub-r τ ⇛*-refl = ⇛*-refl
⇛*-sub-r τ (⇛*-step d r) = ⇛*-step (⇛-sub-r τ d) (⇛*-sub-r τ r)

⇛*-ren : ∀ {σ m n k} (ρ : Fin n → Fin k) {t u : Tm n}
  → σ ⊢[ m ] t ⇛* u → σ ⊢[ m ] ren ρ t ⇛* ren ρ u
⇛*-ren ρ ⇛*-refl = ⇛*-refl
⇛*-ren ρ (⇛*-step d r) = ⇛*-step (⇛-ren ρ d) (⇛*-ren ρ r)

------------------------------------------------------------------------
-- Rigid heads are preserved: a type former or a constructor only
-- reduces to the same former with reduced arguments.
------------------------------------------------------------------------

pi-⇛* : ∀ {σ m n q} {A : Tm n} {B u}
  → σ ⊢[ m ] pi q A B ⇛* u
  → ∃ λ A′ → ∃ λ B′ → (u ≡ pi q A′ B′) × (σ ⊢[ m ] A ⇛* A′) × (σ ⊢[ m ] B ⇛* B′)
pi-⇛* ⇛*-refl = _ , _ , refl , ⇛*-refl , ⇛*-refl
pi-⇛* (⇛*-step (⇛-pi a b) r) with pi-⇛* r
... | A′ , B′ , refl , ra , rb = A′ , B′ , refl , ⇛*-step a ra , ⇛*-step b rb

idt-⇛* : ∀ {σ m n} {A a b : Tm n} {u}
  → σ ⊢[ m ] idt A a b ⇛* u
  → ∃ λ A′ → ∃ λ a′ → ∃ λ b′ → (u ≡ idt A′ a′ b′)
      × (σ ⊢[ m ] A ⇛* A′) × (σ ⊢[ m ] a ⇛* a′) × (σ ⊢[ m ] b ⇛* b′)
idt-⇛* ⇛*-refl = _ , _ , _ , refl , ⇛*-refl , ⇛*-refl , ⇛*-refl
idt-⇛* (⇛*-step (⇛-idt x y z) r) with idt-⇛* r
... | A′ , a′ , b′ , refl , rA , ra , rb =
  A′ , a′ , b′ , refl , ⇛*-step x rA , ⇛*-step y ra , ⇛*-step z rb

lam-⇛* : ∀ {σ m n q} {A : Tm n} {t u}
  → σ ⊢[ m ] lam q A t ⇛* u
  → ∃ λ A′ → ∃ λ t′ → (u ≡ lam q A′ t′) × (σ ⊢[ m ] A ⇛* A′) × (σ ⊢[ m ] t ⇛* t′)
lam-⇛* ⇛*-refl = _ , _ , refl , ⇛*-refl , ⇛*-refl
lam-⇛* (⇛*-step (⇛-lam a b) r) with lam-⇛* r
... | A′ , t′ , refl , ra , rb = A′ , t′ , refl , ⇛*-step a ra , ⇛*-step b rb

prod-⇛* : ∀ {σ m n} {A B : Tm n} {u}
  → σ ⊢[ m ] prod A B ⇛* u
  → ∃ λ A′ → ∃ λ B′ → (u ≡ prod A′ B′) × (σ ⊢[ m ] A ⇛* A′) × (σ ⊢[ m ] B ⇛* B′)
prod-⇛* ⇛*-refl = _ , _ , refl , ⇛*-refl , ⇛*-refl
prod-⇛* (⇛*-step (⇛-prod a b) r) with prod-⇛* r
... | A′ , B′ , refl , ra , rb = A′ , B′ , refl , ⇛*-step a ra , ⇛*-step b rb

pair-⇛* : ∀ {σ m n} {a b : Tm n} {u}
  → σ ⊢[ m ] pair a b ⇛* u
  → ∃ λ a′ → ∃ λ b′ → (u ≡ pair a′ b′) × (σ ⊢[ m ] a ⇛* a′) × (σ ⊢[ m ] b ⇛* b′)
pair-⇛* ⇛*-refl = _ , _ , refl , ⇛*-refl , ⇛*-refl
pair-⇛* (⇛*-step (⇛-pair a b) r) with pair-⇛* r
... | a′ , b′ , refl , ra , rb = a′ , b′ , refl , ⇛*-step a ra , ⇛*-step b rb

nu-⇛* : ∀ {σ m n} {F : Tm (suc n)} {u}
  → σ ⊢[ m ] nu F ⇛* u
  → ∃ λ F′ → (u ≡ nu F′) × (σ ⊢[ m ] F ⇛* F′)
nu-⇛* ⇛*-refl = _ , refl , ⇛*-refl
nu-⇛* (⇛*-step (⇛-nu a) r) with nu-⇛* r
... | F′ , refl , rF = F′ , refl , ⇛*-step a rF

unf-⇛* : ∀ {σ m n} {s f : Tm n} {u}
  → σ ⊢[ m ] unf s f ⇛* u
  → ∃ λ s′ → ∃ λ f′ → (u ≡ unf s′ f′) × (σ ⊢[ m ] s ⇛* s′) × (σ ⊢[ m ] f ⇛* f′)
unf-⇛* ⇛*-refl = _ , _ , refl , ⇛*-refl , ⇛*-refl
unf-⇛* (⇛*-step (⇛-unf a b) r) with unf-⇛* r
... | s′ , f′ , refl , rs , rf = s′ , f′ , refl , ⇛*-step a rs , ⇛*-step b rf

su-⇛* : ∀ {σ m n} {t : Tm n} {u}
  → σ ⊢[ m ] su t ⇛* u → ∃ λ t′ → (u ≡ su t′) × (σ ⊢[ m ] t ⇛* t′)
su-⇛* ⇛*-refl = _ , refl , ⇛*-refl
su-⇛* (⇛*-step (⇛-su a) r) with su-⇛* r
... | t′ , refl , ra = t′ , refl , ⇛*-step a ra

typ-⇛* : ∀ {σ m n} {u : Tm n} → σ ⊢[ m ] typ ⇛* u → u ≡ typ
typ-⇛* ⇛*-refl = refl
typ-⇛* (⇛*-step ⇛-typ r) = typ-⇛* r

nat-⇛* : ∀ {σ m n} {u : Tm n} → σ ⊢[ m ] nat ⇛* u → u ≡ nat
nat-⇛* ⇛*-refl = refl
nat-⇛* (⇛*-step ⇛-nat r) = nat-⇛* r

unit-⇛* : ∀ {σ m n} {u : Tm n} → σ ⊢[ m ] unit ⇛* u → u ≡ unit
unit-⇛* ⇛*-refl = refl
unit-⇛* (⇛*-step ⇛-unit r) = unit-⇛* r

empty-⇛* : ∀ {σ m n} {u : Tm n} → σ ⊢[ m ] empty ⇛* u → u ≡ empty
empty-⇛* ⇛*-refl = refl
empty-⇛* (⇛*-step ⇛-empty r) = empty-⇛* r

ze-⇛* : ∀ {σ m n} {u : Tm n} → σ ⊢[ m ] ze ⇛* u → u ≡ ze
ze-⇛* ⇛*-refl = refl
ze-⇛* (⇛*-step ⇛-ze r) = ze-⇛* r

one-⇛* : ∀ {σ m n} {u : Tm n} → σ ⊢[ m ] one ⇛* u → u ≡ one
one-⇛* ⇛*-refl = refl
one-⇛* (⇛*-step ⇛-one r) = one-⇛* r

rfl-⇛* : ∀ {σ m n} {u : Tm n} → σ ⊢[ m ] rfl ⇛* u → u ≡ rfl
rfl-⇛* ⇛*-refl = refl
rfl-⇛* (⇛*-step ⇛-rfl r) = rfl-⇛* r

-- f32ty does not step. The only rule is the reflexive congruence.
f32ty-⇛* : ∀ {σ m n} {u : Tm n} → σ ⊢[ m ] f32ty ⇛* u → u ≡ f32ty
f32ty-⇛* ⇛*-refl = refl
f32ty-⇛* (⇛*-step ⇛-f32ty r) = f32ty-⇛* r

-- Nullary WBool does not step. wordStep refuses it, so the compute
-- rule does not apply, and the congruence stays on the same term.
wbool-⇛* : ∀ {σ m n} {u : Tm n}
  → σ ⊢[ m ] word wbool [] ⇛* u → u ≡ word wbool []
wbool-⇛* ⇛*-refl = refl
wbool-⇛* (⇛*-step (⇛-word ⇛L-[]) r) = wbool-⇛* r
wbool-⇛* (⇛*-step (⇛-wred ⇛L-[] ()) _)

ivl-⇛* : ∀ {σ m n} {u : Tm n} → σ ⊢[ m ] ivl ⇛* u → u ≡ ivl
ivl-⇛* ⇛*-refl = refl
ivl-⇛* (⇛*-step ⇛-ivl r) = ivl-⇛* r

i0-⇛* : ∀ {σ m n} {u : Tm n} → σ ⊢[ m ] i0 ⇛* u → u ≡ i0
i0-⇛* ⇛*-refl = refl
i0-⇛* (⇛*-step ⇛-i0 r) = i0-⇛* r

i1-⇛* : ∀ {σ m n} {u : Tm n} → σ ⊢[ m ] i1 ⇛* u → u ≡ i1
i1-⇛* ⇛*-refl = refl
i1-⇛* (⇛*-step ⇛-i1 r) = i1-⇛* r

pathP-⇛* : ∀ {σ m n} {A : Tm (suc n)} {a b : Tm n} {u}
  → σ ⊢[ m ] pathP A a b ⇛* u
  → ∃ λ A′ → ∃ λ a′ → ∃ λ b′ → (u ≡ pathP A′ a′ b′)
      × (σ ⊢[ m ] A ⇛* A′) × (σ ⊢[ m ] a ⇛* a′) × (σ ⊢[ m ] b ⇛* b′)
pathP-⇛* ⇛*-refl = _ , _ , _ , refl , ⇛*-refl , ⇛*-refl , ⇛*-refl
pathP-⇛* (⇛*-step (⇛-pathP x y z) r) with pathP-⇛* r
... | A′ , a′ , b′ , refl , rA , ra , rb =
  A′ , a′ , b′ , refl , ⇛*-step x rA , ⇛*-step y ra , ⇛*-step z rb

plam-⇛* : ∀ {σ m n} {t : Tm (suc n)} {u}
  → σ ⊢[ m ] plam t ⇛* u
  → ∃ λ t′ → (u ≡ plam t′) × (σ ⊢[ m ] t ⇛* t′)
plam-⇛* ⇛*-refl = _ , refl , ⇛*-refl
plam-⇛* (⇛*-step (⇛-plam a) r) with plam-⇛* r
... | t′ , refl , rt = t′ , refl , ⇛*-step a rt

trunc-⇛* : ∀ {σ m n} {A : Tm n} {u}
  → σ ⊢[ m ] trunc A ⇛* u
  → ∃ λ A′ → (u ≡ trunc A′) × (σ ⊢[ m ] A ⇛* A′)
trunc-⇛* ⇛*-refl = _ , refl , ⇛*-refl
trunc-⇛* (⇛*-step (⇛-trunc a) r) with trunc-⇛* r
... | A′ , refl , rA = A′ , refl , ⇛*-step a rA

tinc-⇛* : ∀ {σ m n} {a : Tm n} {u}
  → σ ⊢[ m ] tinc a ⇛* u
  → ∃ λ a′ → (u ≡ tinc a′) × (σ ⊢[ m ] a ⇛* a′)
tinc-⇛* ⇛*-refl = _ , refl , ⇛*-refl
tinc-⇛* (⇛*-step (⇛-tinc d) r) with tinc-⇛* r
... | a′ , refl , ra = a′ , refl , ⇛*-step d ra

quot-⇛* : ∀ {σ m n} {A R : Tm n} {u}
  → σ ⊢[ m ] quot A R ⇛* u
  → ∃ λ A′ → ∃ λ R′ → (u ≡ quot A′ R′) × (σ ⊢[ m ] A ⇛* A′) × (σ ⊢[ m ] R ⇛* R′)
quot-⇛* ⇛*-refl = _ , _ , refl , ⇛*-refl , ⇛*-refl
quot-⇛* (⇛*-step (⇛-quot a b) r) with quot-⇛* r
... | A′ , R′ , refl , rA , rR = A′ , R′ , refl , ⇛*-step a rA , ⇛*-step b rR

qcls-⇛* : ∀ {σ m n} {a : Tm n} {u}
  → σ ⊢[ m ] qcls a ⇛* u
  → ∃ λ a′ → (u ≡ qcls a′) × (σ ⊢[ m ] a ⇛* a′)
qcls-⇛* ⇛*-refl = _ , refl , ⇛*-refl
qcls-⇛* (⇛*-step (⇛-qcls d) r) with qcls-⇛* r
... | a′ , refl , ra = a′ , refl , ⇛*-step d ra

------------------------------------------------------------------------
-- Spines with a data head along ⇛*: the head stays, the arguments
-- reduce pointwise.
------------------------------------------------------------------------

infix 3 _⊢[_]_⇛L*_

data _⊢[_]_⇛L*_ (σ : Sig) (m : Mode) {n} : List (Tm n) → List (Tm n) → Set where
  ⇛L*-[] : σ ⊢[ m ] [] ⇛L* []
  ⇛L*-∷  : ∀ {a a′ as as′} → σ ⊢[ m ] a ⇛* a′ → σ ⊢[ m ] as ⇛L* as′
    → σ ⊢[ m ] (a ∷ as) ⇛L* (a′ ∷ as′)

⇛L*-refl : ∀ {σ m n} (as : List (Tm n)) → σ ⊢[ m ] as ⇛L* as
⇛L*-refl [] = ⇛L*-[]
⇛L*-refl (a ∷ as) = ⇛L*-∷ ⇛*-refl (⇛L*-refl as)

⇛L-⇛L* : ∀ {σ m n} {as as₁ as′ : List (Tm n)}
  → σ ⊢[ m ] as ⇛L as₁ → σ ⊢[ m ] as₁ ⇛L* as′ → σ ⊢[ m ] as ⇛L* as′
⇛L-⇛L* ⇛L-[] ⇛L*-[] = ⇛L*-[]
⇛L-⇛L* (⇛L-∷ a as) (⇛L*-∷ a′ as′) = ⇛L*-∷ (⇛*-step a a′) (⇛L-⇛L* as as′)

Spine-⇛* : ∀ {σ m n} {h : Tm n} {as e e′} → DHead h → Spine h as e → σ ⊢[ m ] e ⇛* e′
  → ∃ λ as′ → Spine h as′ e′ × (σ ⊢[ m ] as ⇛L* as′)
Spine-⇛* hd sp ⇛*-refl = _ , sp , ⇛L*-refl _
Spine-⇛* hd sp (⇛*-step d r) with Spine-⇛ hd sp d
... | as₁ , sp₁ , as⇛ with Spine-⇛* hd sp₁ r
...   | as′ , sp′ , r′ = as′ , sp′ , ⇛L-⇛L* as⇛ r′
