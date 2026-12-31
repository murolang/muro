------------------------------------------------------------------------
-- The wall as a refusal of the checker, on the fragment check-sound
-- covers.
--
-- That fragment is Muro.Frag: ν, unfold, and uncons are in it. I64
-- and Tensor are outside. F32 scalars are in it as uninterpreted
-- constants, and so is nullary WBool. Other words stay outside.
--
-- specShape-of reads a fragment term whose specHead is true as a
-- SpecShape. infer-shape and check-shape say that, in a mode other
-- than spec, infer′ and check′ return fail. infer-frag and
-- check-frag are those two facts for a fragment term. A new Frag
-- constructor needs a specShape-of clause, and a new spec head needs
-- an infer-shape clause and a check-shape clause.
--
-- sh-i64 and sh-tensor are not produced by specShape-of. infer-i64,
-- check-i64, infer-tensor, and check-tensor are the same refusal for
-- those two formers, which sit outside the fragment.
--
-- infer-def-wall is the allowedDef table on infer′: a definition
-- whose mode is not allowed in the conclusion mode is fail, in every
-- mode. infer-erased is the erased-variable refusal. infer-lam-shape,
-- infer-su-shape, and infer-pair-left are one step into a same-mode
-- position: a λ, a successor, or the left of a pair, whose immediate
-- subterm is a spec head. check-def-wall, check-erased, and
-- check-su-shape are the checking form of the same three, because
-- those formers take the catch-all check′ clause.
--
-- The composition of check-sound's inf and chk with no-spec-head is
-- the same fact for a derivation of the source term. inf′ and miss
-- are not derivations of that term, and this proof does not use them.
-- It also does not assume GoodSig: the refusal is the clause, before
-- a signature is consulted, except for a definition, which is refused
-- from allowedDef after a successful lookup.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.Wall.Frag where

open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (nothing)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong)

open import Muro.Base
open import Muro.Syntax
open import Muro.Check
open import Muro.Spine using (ctorSpine; unspine; unspine-go)
open import Muro.Wall using (specHead)
open import Muro.Frag using (Frag; f-var; f-typ; f-pi; f-lam; f-app; f-nat; f-ze; f-su
  ; f-unit; f-one; f-empty; f-dty; f-ctor; f-mData; f-mNat; f-mEmp; f-mUnit
  ; f-idt; f-rfl; f-rwt; f-def; f-ann; f-prod; f-pair; f-letp; f-nu; f-unf
  ; f-ucons; f-f32ty; f-wbool; f-f32
  ; f-ivl; f-i0; f-i1; f-pathP; f-plam; f-papp; f-coe; f-hcom
  ; f-trunc; f-tinc; f-tsquash; f-trec
  ; f-quot; f-qcls; f-qeq; f-qsquash; f-qind; f-pdiscr)

Fails : ∀ {A : Set} → Result A → Set
Fails r = ∃ λ msg → r ≡ fail msg

------------------------------------------------------------------------
-- A spec head, including application and annotation, plus the two
-- formers that are spec heads and are outside the fragment.
------------------------------------------------------------------------

data SpecShape {n} : Tm n → Set where
  sh-typ    : SpecShape typ
  sh-pi     : ∀ {q A B} → SpecShape (pi q A B)
  sh-nat    : SpecShape nat
  sh-unit   : SpecShape unit
  sh-empty  : SpecShape empty
  sh-dty    : ∀ {i} → SpecShape (dty i)
  sh-idt    : ∀ {A a b} → SpecShape (idt A a b)
  sh-prod   : ∀ {A B} → SpecShape (prod A B)
  sh-nu     : ∀ {F} → SpecShape (nu F)
  sh-f32    : SpecShape f32ty
  sh-wbool  : SpecShape (word wbool [])
  sh-ivl    : SpecShape ivl
  sh-pathP  : ∀ {A a0 a1} → SpecShape (pathP A a0 a1)
  sh-trunc  : ∀ {A} → SpecShape (trunc A)
  sh-quot   : ∀ {A R} → SpecShape (quot A R)
  sh-app    : ∀ {f a} → SpecShape f → SpecShape (app f a)
  sh-ann    : ∀ {e A} → SpecShape e → SpecShape (ann e A)
  sh-i64    : SpecShape i64
  sh-tensor : ∀ {D S} → SpecShape (tensor D S)

-- unspine stops at every head but app, and none of those heads is ctor.
-- An annotation is one of them: unspine does not enter it.
spec-unspine : ∀ {n} {e : Tm n} → SpecShape e →
  ∀ acc {i j as} → unspine-go e acc ≡ (ctor i j , as) → ⊥
spec-unspine sh-typ acc ()
spec-unspine sh-pi acc ()
spec-unspine sh-nat acc ()
spec-unspine sh-unit acc ()
spec-unspine sh-empty acc ()
spec-unspine sh-dty acc ()
spec-unspine sh-idt acc ()
spec-unspine sh-prod acc ()
spec-unspine sh-nu acc ()
spec-unspine sh-f32 acc ()
spec-unspine sh-wbool acc ()
spec-unspine sh-ivl acc ()
spec-unspine sh-pathP acc ()
spec-unspine sh-trunc acc ()
spec-unspine sh-quot acc ()
spec-unspine (sh-app {a = a} s) acc eq = spec-unspine s (a ∷ acc) eq
spec-unspine (sh-ann _) acc ()
spec-unspine sh-i64 acc ()
spec-unspine sh-tensor acc ()

ctorSpine-spec : ∀ {n} {e : Tm n} → SpecShape e → ctorSpine e ≡ nothing
ctorSpine-spec {e = e} s with unspine e in ueq
... | var _       , _ = refl
... | typ         , _ = refl
... | pi _ _ _    , _ = refl
... | lam _ _ _   , _ = refl
... | app _ _     , _ = refl
... | nat         , _ = refl
... | ze          , _ = refl
... | su _        , _ = refl
... | unit        , _ = refl
... | one         , _ = refl
... | empty       , _ = refl
... | dty _       , _ = refl
... | ctor _ _    , _ = ⊥-elim (spec-unspine s [] ueq)
... | mData _ _ _ _ , _ = refl
... | mNat _ _ _ _ , _ = refl
... | mEmp _ _    , _ = refl
... | mUnit _ _ _ , _ = refl
... | idt _ _ _   , _ = refl
... | rfl         , _ = refl
... | rwt _ _ _   , _ = refl
... | def _       , _ = refl
... | ann _ _     , _ = refl
... | prod _ _    , _ = refl
... | pair _ _    , _ = refl
... | letp _ _    , _ = refl
... | nu _        , _ = refl
... | unf _ _     , _ = refl
... | ucons _     , _ = refl
... | i64         , _ = refl
... | f32ty       , _ = refl
... | tensor _ _  , _ = refl
... | addi _ _    , _ = refl
... | muli _ _    , _ = refl
... | addt _ _    , _ = refl
... | toi64 _     , _ = refl
... | packi _ _   , _ = refl
... | word _ _    , _ = refl
... | f32 _ _     , _ = refl
... | ivl         , _ = refl
... | i0          , _ = refl
... | i1          , _ = refl
... | pathP _ _ _ , _ = refl
... | plam _      , _ = refl
... | papp _ _    , _ = refl
... | coe _ _ _ _ , _ = refl
... | hcom _ _ _ _ _ _ _ , _ = refl
... | trunc _     , _ = refl
... | tinc _      , _ = refl
... | tsquash _ _ _ , _ = refl
... | trec _ _ _ _ _ , _ = refl
... | quot _ _    , _ = refl
... | qcls _      , _ = refl
... | qeq _ _ _ _ , _ = refl
... | qsquash _ _ _ , _ = refl
... | qind _ _ _ _ _ _ _ , _ = refl
... | pdiscr _ _    , _ = refl

specShape-of : ∀ {n} {e : Tm n} → Frag e → specHead e ≡ true → SpecShape e
specShape-of f-var ()
specShape-of f-typ _ = sh-typ
specShape-of (f-pi _ _) _ = sh-pi
specShape-of (f-lam _ _) ()
specShape-of (f-app f _) h = sh-app (specShape-of f h)
specShape-of f-nat _ = sh-nat
specShape-of f-ze ()
specShape-of (f-su _) ()
specShape-of f-unit _ = sh-unit
specShape-of f-one ()
specShape-of f-empty _ = sh-empty
specShape-of f-dty _ = sh-dty
specShape-of f-ctor ()
specShape-of (f-mData _ _ _) ()
specShape-of (f-mNat _ _ _ _) ()
specShape-of (f-mEmp _ _) ()
specShape-of (f-mUnit _ _ _) ()
specShape-of (f-idt _ _ _) _ = sh-idt
specShape-of f-rfl ()
specShape-of (f-rwt _ _ _) ()
specShape-of f-def ()
specShape-of (f-ann e _) h = sh-ann (specShape-of e h)
specShape-of (f-prod _ _) _ = sh-prod
specShape-of (f-pair _ _) ()
specShape-of (f-letp _ _) ()
specShape-of (f-nu _) _ = sh-nu
specShape-of (f-unf _ _ _) ()
specShape-of (f-ucons _) ()
specShape-of f-f32ty _ = sh-f32
specShape-of f-wbool _ = sh-wbool
specShape-of (f-f32 _) ()
specShape-of f-ivl _ = sh-ivl
specShape-of f-i0 ()
specShape-of f-i1 ()
specShape-of (f-pathP _ _ _) _ = sh-pathP
specShape-of (f-plam _) ()
specShape-of (f-papp _ _) ()
specShape-of (f-coe _ _ _ _) ()
specShape-of (f-hcom _ _ _ _ _ _ _) ()
specShape-of (f-trunc _) _ = sh-trunc
specShape-of (f-tinc _) ()
specShape-of (f-tsquash _ _ _) ()
specShape-of (f-trec _ _ _ _ _) ()
specShape-of (f-quot _ _) _ = sh-quot
specShape-of (f-qcls _) ()
specShape-of (f-qeq _ _ _ _) ()
specShape-of (f-qsquash _ _ _) ()
specShape-of (f-qind _ _ _ _ _ _ _) ()
specShape-of (f-pdiscr _ _) ()

-- The function of an application is inferred as a head. If that fails,
-- the application fails, at either value of the head flag.
app-infer-fail : ∀ {n msg} k σ rs (Γ : Ctx n) m hd (f a : Tm n) →
  infer′ k σ rs Γ f m true ≡ fail msg →
  infer′ k σ rs Γ (app f a) m hd ≡ fail msg
app-infer-fail k σ rs Γ m hd f a eq rewrite eq = refl

-- An annotation infers by checking the ascribed type, then the body.
-- These two lemmas are the infer′ clause. check′ of an annotation is
-- the catch-all, so the checking proof transports the infer′ failure.
ann-from-ty : ∀ {n msg} k σ rs (Γ : Ctx n) m (e A : Tm n) →
  checkTy k σ rs Γ A ≡ fail msg →
  infer′ k σ rs Γ (ann e A) m false ≡ fail msg
ann-from-ty k σ rs Γ m e A eq rewrite eq = refl

ann-from-body : ∀ {n msg} k σ rs (Γ : Ctx n) m (e A : Tm n) →
  checkTy k σ rs Γ A ≡ ok tt →
  check′ k σ (clearNext rs) Γ m e A ≡ fail msg →
  infer′ k σ rs Γ (ann e A) m false ≡ fail msg
ann-from-body k σ rs Γ m e A teq ceq rewrite teq | ceq = refl

-- check′ of a former that is not a special checking form is the
-- catch-all: checkAgainst of viewData and ctorSpine. A spec head is
-- not a constructor spine. Once ctorSpine is nothing, both shapes of
-- viewData reduce to inferConv, so a failing infer′ is a failing check′.
-- The term is explicit: ctorSpine is a with-function, and a meta does
-- not unify with its reduced form.
catch-fail : ∀ {n msg} k σ rs (Γ : Ctx n) m (e A : Tm n) →
  ctorSpine e ≡ nothing →
  check′ k σ rs Γ m e A
    ≡ checkAgainst k σ rs Γ m e A (viewData k σ A) (ctorSpine e) →
  infer′ k σ rs Γ e m false ≡ fail msg →
  check′ k σ rs Γ m e A ≡ fail msg
catch-fail {n = n} {msg = msg} k σ rs Γ m e A ceq unfolded ieq =
  trans unfolded
    (trans (cong (λ sp → checkAgainst k σ rs Γ m e A (viewData k σ A) sp) ceq)
           (on-view (viewData k σ A) ieq))
  where
    on-view : (vd : Result (ℕ × List (Tm n) × List (Tm n))) →
      infer′ k σ rs Γ e m false ≡ fail msg →
      checkAgainst k σ rs Γ m e A vd nothing ≡ fail msg
    on-view (fail _) ieq′ rewrite ieq′ = refl
    on-view (ok (_ , _ , _)) ieq′ rewrite ieq′ = refl

infer-shape : ∀ {n} {e : Tm n} → SpecShape e →
  ∀ k σ rs (Γ : Ctx n) m hd → (m ≡ spec → ⊥) →
  Fails (infer′ k σ rs Γ e m hd)
check-shape : ∀ {n} {e : Tm n} → SpecShape e →
  ∀ k σ rs (Γ : Ctx n) m → (m ≡ spec → ⊥) → ∀ A →
  Fails (check′ k σ rs Γ m e A)

infer-shape sh-typ k σ rs Γ run _ _ = _ , refl
infer-shape sh-typ k σ rs Γ evid _ _ = _ , refl
infer-shape sh-typ k σ rs Γ spec _ ns = ⊥-elim (ns refl)
infer-shape sh-pi k σ rs Γ run _ _ = _ , refl
infer-shape sh-pi k σ rs Γ evid _ _ = _ , refl
infer-shape sh-pi k σ rs Γ spec _ ns = ⊥-elim (ns refl)
infer-shape sh-nat k σ rs Γ run _ _ = _ , refl
infer-shape sh-nat k σ rs Γ evid _ _ = _ , refl
infer-shape sh-nat k σ rs Γ spec _ ns = ⊥-elim (ns refl)
infer-shape sh-unit k σ rs Γ run _ _ = _ , refl
infer-shape sh-unit k σ rs Γ evid _ _ = _ , refl
infer-shape sh-unit k σ rs Γ spec _ ns = ⊥-elim (ns refl)
infer-shape sh-empty k σ rs Γ run _ _ = _ , refl
infer-shape sh-empty k σ rs Γ evid _ _ = _ , refl
infer-shape sh-empty k σ rs Γ spec _ ns = ⊥-elim (ns refl)
infer-shape sh-dty k σ rs Γ run _ _ = _ , refl
infer-shape sh-dty k σ rs Γ evid _ _ = _ , refl
infer-shape sh-dty k σ rs Γ spec _ ns = ⊥-elim (ns refl)
infer-shape sh-idt k σ rs Γ run _ _ = _ , refl
infer-shape sh-idt k σ rs Γ evid _ _ = _ , refl
infer-shape sh-idt k σ rs Γ spec _ ns = ⊥-elim (ns refl)
infer-shape sh-prod k σ rs Γ run _ _ = _ , refl
infer-shape sh-prod k σ rs Γ evid _ _ = _ , refl
infer-shape sh-prod k σ rs Γ spec _ ns = ⊥-elim (ns refl)
infer-shape sh-nu k σ rs Γ run _ _ = _ , refl
infer-shape sh-nu k σ rs Γ evid _ _ = _ , refl
infer-shape sh-nu k σ rs Γ spec _ ns = ⊥-elim (ns refl)
infer-shape sh-f32 k σ rs Γ run _ _ = _ , refl
infer-shape sh-f32 k σ rs Γ evid _ _ = _ , refl
infer-shape sh-f32 k σ rs Γ spec _ ns = ⊥-elim (ns refl)
infer-shape sh-wbool k σ rs Γ run _ _ = _ , refl
infer-shape sh-wbool k σ rs Γ evid _ _ = _ , refl
infer-shape sh-wbool k σ rs Γ spec _ ns = ⊥-elim (ns refl)
infer-shape sh-ivl k σ rs Γ run _ _ = _ , refl
infer-shape sh-ivl k σ rs Γ evid _ _ = _ , refl
infer-shape sh-ivl k σ rs Γ spec _ ns = ⊥-elim (ns refl)
infer-shape sh-pathP k σ rs Γ run _ _ = _ , refl
infer-shape sh-pathP k σ rs Γ evid _ _ = _ , refl
infer-shape sh-pathP k σ rs Γ spec _ ns = ⊥-elim (ns refl)
infer-shape sh-trunc k σ rs Γ run _ _ = _ , refl
infer-shape sh-trunc k σ rs Γ evid _ _ = _ , refl
infer-shape sh-trunc k σ rs Γ spec _ ns = ⊥-elim (ns refl)
infer-shape sh-quot k σ rs Γ run _ _ = _ , refl
infer-shape sh-quot k σ rs Γ evid _ _ = _ , refl
infer-shape sh-quot k σ rs Γ spec _ ns = ⊥-elim (ns refl)
infer-shape sh-i64 k σ rs Γ run _ _ = _ , refl
infer-shape sh-i64 k σ rs Γ evid _ _ = _ , refl
infer-shape sh-i64 k σ rs Γ spec _ ns = ⊥-elim (ns refl)
infer-shape sh-tensor k σ rs Γ run _ _ = _ , refl
infer-shape sh-tensor k σ rs Γ evid _ _ = _ , refl
infer-shape sh-tensor k σ rs Γ spec _ ns = ⊥-elim (ns refl)
infer-shape (sh-app {f} {a} s) k σ rs Γ m hd ns
  with infer-shape s k σ rs Γ m true ns
... | msg , eq = msg , app-infer-fail k σ rs Γ m hd f a eq
infer-shape (sh-ann {A = A} s) k σ rs Γ m hd ns with checkTy k σ rs Γ A
... | fail msg = msg , refl
... | ok tt with check-shape s k σ (clearNext rs) Γ m ns A
... | msg , eq rewrite eq = msg , refl

check-shape sh-typ k σ rs Γ run _ A =
  _ , catch-fail k σ rs Γ run typ A refl refl refl
check-shape sh-typ k σ rs Γ evid _ A =
  _ , catch-fail k σ rs Γ evid typ A refl refl refl
check-shape sh-typ k σ rs Γ spec ns A = ⊥-elim (ns refl)
check-shape (sh-pi {q} {A} {B}) k σ rs Γ run _ T =
  _ , catch-fail k σ rs Γ run (pi q A B) T refl refl refl
check-shape (sh-pi {q} {A} {B}) k σ rs Γ evid _ T =
  _ , catch-fail k σ rs Γ evid (pi q A B) T refl refl refl
check-shape sh-pi k σ rs Γ spec ns T = ⊥-elim (ns refl)
check-shape sh-nat k σ rs Γ run _ A =
  _ , catch-fail k σ rs Γ run nat A refl refl refl
check-shape sh-nat k σ rs Γ evid _ A =
  _ , catch-fail k σ rs Γ evid nat A refl refl refl
check-shape sh-nat k σ rs Γ spec ns A = ⊥-elim (ns refl)
check-shape sh-unit k σ rs Γ run _ A =
  _ , catch-fail k σ rs Γ run unit A refl refl refl
check-shape sh-unit k σ rs Γ evid _ A =
  _ , catch-fail k σ rs Γ evid unit A refl refl refl
check-shape sh-unit k σ rs Γ spec ns A = ⊥-elim (ns refl)
check-shape sh-empty k σ rs Γ run _ A =
  _ , catch-fail k σ rs Γ run empty A refl refl refl
check-shape sh-empty k σ rs Γ evid _ A =
  _ , catch-fail k σ rs Γ evid empty A refl refl refl
check-shape sh-empty k σ rs Γ spec ns A = ⊥-elim (ns refl)
check-shape (sh-dty {i}) k σ rs Γ run _ A =
  _ , catch-fail k σ rs Γ run (dty i) A refl refl refl
check-shape (sh-dty {i}) k σ rs Γ evid _ A =
  _ , catch-fail k σ rs Γ evid (dty i) A refl refl refl
check-shape sh-dty k σ rs Γ spec ns A = ⊥-elim (ns refl)
check-shape (sh-idt {A} {a} {b}) k σ rs Γ run _ T =
  _ , catch-fail k σ rs Γ run (idt A a b) T refl refl refl
check-shape (sh-idt {A} {a} {b}) k σ rs Γ evid _ T =
  _ , catch-fail k σ rs Γ evid (idt A a b) T refl refl refl
check-shape sh-idt k σ rs Γ spec ns T = ⊥-elim (ns refl)
check-shape (sh-prod {A} {B}) k σ rs Γ run _ T =
  _ , catch-fail k σ rs Γ run (prod A B) T refl refl refl
check-shape (sh-prod {A} {B}) k σ rs Γ evid _ T =
  _ , catch-fail k σ rs Γ evid (prod A B) T refl refl refl
check-shape sh-prod k σ rs Γ spec ns T = ⊥-elim (ns refl)
check-shape (sh-nu {F}) k σ rs Γ run _ T =
  _ , catch-fail k σ rs Γ run (nu F) T refl refl refl
check-shape (sh-nu {F}) k σ rs Γ evid _ T =
  _ , catch-fail k σ rs Γ evid (nu F) T refl refl refl
check-shape sh-nu k σ rs Γ spec ns T = ⊥-elim (ns refl)
check-shape sh-f32 k σ rs Γ run _ A =
  _ , catch-fail k σ rs Γ run f32ty A refl refl refl
check-shape sh-f32 k σ rs Γ evid _ A =
  _ , catch-fail k σ rs Γ evid f32ty A refl refl refl
check-shape sh-f32 k σ rs Γ spec ns A = ⊥-elim (ns refl)
check-shape sh-wbool k σ rs Γ run _ A =
  _ , catch-fail k σ rs Γ run (word wbool []) A refl refl refl
check-shape sh-wbool k σ rs Γ evid _ A =
  _ , catch-fail k σ rs Γ evid (word wbool []) A refl refl refl
check-shape sh-wbool k σ rs Γ spec ns A = ⊥-elim (ns refl)
check-shape sh-ivl k σ rs Γ run _ A =
  _ , catch-fail k σ rs Γ run ivl A refl refl refl
check-shape sh-ivl k σ rs Γ evid _ A =
  _ , catch-fail k σ rs Γ evid ivl A refl refl refl
check-shape sh-ivl k σ rs Γ spec ns A = ⊥-elim (ns refl)
check-shape (sh-pathP {A} {a0} {a1}) k σ rs Γ run _ T =
  _ , catch-fail k σ rs Γ run (pathP A a0 a1) T refl refl refl
check-shape (sh-pathP {A} {a0} {a1}) k σ rs Γ evid _ T =
  _ , catch-fail k σ rs Γ evid (pathP A a0 a1) T refl refl refl
check-shape sh-pathP k σ rs Γ spec ns T = ⊥-elim (ns refl)
check-shape (sh-trunc {A}) k σ rs Γ run _ T =
  _ , catch-fail k σ rs Γ run (trunc A) T refl refl refl
check-shape (sh-trunc {A}) k σ rs Γ evid _ T =
  _ , catch-fail k σ rs Γ evid (trunc A) T refl refl refl
check-shape sh-trunc k σ rs Γ spec ns T = ⊥-elim (ns refl)
check-shape (sh-quot {A} {R}) k σ rs Γ run _ T =
  _ , catch-fail k σ rs Γ run (quot A R) T refl refl refl
check-shape (sh-quot {A} {R}) k σ rs Γ evid _ T =
  _ , catch-fail k σ rs Γ evid (quot A R) T refl refl refl
check-shape sh-quot k σ rs Γ spec ns T = ⊥-elim (ns refl)
check-shape sh-i64 k σ rs Γ run _ A =
  _ , catch-fail k σ rs Γ run i64 A refl refl refl
check-shape sh-i64 k σ rs Γ evid _ A =
  _ , catch-fail k σ rs Γ evid i64 A refl refl refl
check-shape sh-i64 k σ rs Γ spec ns A = ⊥-elim (ns refl)
check-shape (sh-tensor {D} {S}) k σ rs Γ run _ A =
  _ , catch-fail k σ rs Γ run (tensor D S) A refl refl refl
check-shape (sh-tensor {D} {S}) k σ rs Γ evid _ A =
  _ , catch-fail k σ rs Γ evid (tensor D S) A refl refl refl
check-shape sh-tensor k σ rs Γ spec ns A = ⊥-elim (ns refl)
check-shape (sh-app {f} {a} s) k σ rs Γ m ns A
  with infer-shape s k σ rs Γ m true ns
... | msg , eq =
  msg , catch-fail k σ rs Γ m (app f a) A
          (ctorSpine-spec (sh-app s)) refl
          (app-infer-fail k σ rs Γ m false f a eq)
check-shape (sh-ann {e = e} {A = A} s) k σ rs Γ m ns T
  with checkTy k σ rs Γ A in teq
... | fail msg =
  msg , catch-fail k σ rs Γ m (ann e A) T refl refl
          (ann-from-ty k σ rs Γ m e A teq)
... | ok tt with check-shape s k σ (clearNext rs) Γ m ns A
... | msg , eq =
  msg , catch-fail k σ rs Γ m (ann e A) T refl refl
          (ann-from-body k σ rs Γ m e A teq eq)

infer-frag : ∀ {n} {e : Tm n} k σ rs (Γ : Ctx n) m hd →
  Frag e → specHead e ≡ true → (m ≡ spec → ⊥) →
  Fails (infer′ k σ rs Γ e m hd)
infer-frag k σ rs Γ m hd fr h ns = infer-shape (specShape-of fr h) k σ rs Γ m hd ns

check-frag : ∀ {n} {e : Tm n} k σ rs (Γ : Ctx n) m →
  Frag e → specHead e ≡ true → (m ≡ spec → ⊥) → ∀ A →
  Fails (check′ k σ rs Γ m e A)
check-frag k σ rs Γ m fr h ns A = check-shape (specShape-of fr h) k σ rs Γ m ns A

-- Outside the fragment. The checker refuses them by the same clauses.
infer-i64 : ∀ {n} k σ rs (Γ : Ctx n) m hd → (m ≡ spec → ⊥) →
  Fails (infer′ k σ rs Γ i64 m hd)
infer-i64 = infer-shape sh-i64

check-i64 : ∀ {n} k σ rs (Γ : Ctx n) m → (m ≡ spec → ⊥) → ∀ A →
  Fails (check′ k σ rs Γ m i64 A)
check-i64 = check-shape sh-i64

infer-tensor : ∀ {n D S} k σ rs (Γ : Ctx n) m hd → (m ≡ spec → ⊥) →
  Fails (infer′ k σ rs Γ (tensor D S) m hd)
infer-tensor = infer-shape sh-tensor

check-tensor : ∀ {n D S} k σ rs (Γ : Ctx n) m → (m ≡ spec → ⊥) → ∀ A →
  Fails (check′ k σ rs Γ m (tensor D S) A)
check-tensor = check-shape sh-tensor

------------------------------------------------------------------------
-- Definitions and erased variables, in any signature.
------------------------------------------------------------------------

infer-def-wall : ∀ {n} k σ rs (Γ : Ctx n) m hd i d →
  lookupDef σ i ≡ ok d →
  allowedDef (Def.dmode d) m ≡ false →
  Fails (infer′ k σ rs Γ (def i) m hd)
infer-def-wall k σ rs Γ m hd i d lk nal with selfApplied m hd rs i
... | fail msg = msg , refl
... | ok tt rewrite lk | nal = _ , refl

check-def-wall : ∀ {n} k σ rs (Γ : Ctx n) m i d A →
  lookupDef σ i ≡ ok d →
  allowedDef (Def.dmode d) m ≡ false →
  Fails (check′ k σ rs Γ m (def i) A)
check-def-wall k σ rs Γ m i d A lk nal
  with infer-def-wall k σ rs Γ m false i d lk nal
... | msg , eq = msg , catch-fail k σ rs Γ m (def i) A refl refl eq

infer-erased : ∀ {n} k σ rs (Γ : Ctx n) m hd x →
  qtyOf Γ x ≡ erased → (m ≡ spec → ⊥) →
  Fails (infer′ k σ rs Γ (var x) m hd)
infer-erased k σ rs Γ run hd x eq _ with qtyOf Γ x | eq
... | erased | refl = _ , refl
... | affine | ()
... | reuse | ()
infer-erased k σ rs Γ evid hd x eq _ with qtyOf Γ x | eq
... | erased | refl = _ , refl
... | affine | ()
... | reuse | ()
infer-erased k σ rs Γ spec hd x eq ns = ⊥-elim (ns refl)

check-erased : ∀ {n} k σ rs (Γ : Ctx n) m x A →
  qtyOf Γ x ≡ erased → (m ≡ spec → ⊥) →
  Fails (check′ k σ rs Γ m (var x) A)
check-erased k σ rs Γ m x A q ns with infer-erased k σ rs Γ m false x q ns
... | msg , eq = msg , catch-fail k σ rs Γ m (var x) A refl refl eq

------------------------------------------------------------------------
-- One step into a same-mode position.
------------------------------------------------------------------------

infer-lam-shape : ∀ {n q A t} k σ rs (Γ : Ctx n) m hd →
  SpecShape t → (m ≡ spec → ⊥) →
  Fails (infer′ k σ rs Γ (lam q A t) m hd)
infer-lam-shape {q = q} {A = A} k σ rs Γ m hd s ns with checkTy k σ rs Γ A
... | fail msg = msg , refl
... | ok tt with (if eqQty q reuse then isCopy k σ A >>= guard notCopy else ok tt)
... | fail msg = msg , refl
... | ok tt with infer-shape s k σ (extRec rs false false) (ext Γ q A) m false ns
... | msg , eq rewrite eq = msg , refl

infer-su-shape : ∀ {n t} k σ rs (Γ : Ctx n) m hd →
  SpecShape t → (m ≡ spec → ⊥) →
  Fails (infer′ k σ rs Γ (su t) m hd)
infer-su-shape k σ rs Γ m hd s ns with check-shape s k σ (clearNext rs) Γ m ns nat
... | msg , eq rewrite eq = msg , refl

check-su-shape : ∀ {n t} k σ rs (Γ : Ctx n) m A →
  SpecShape t → (m ≡ spec → ⊥) →
  Fails (check′ k σ rs Γ m (su t) A)
check-su-shape {t = t} k σ rs Γ m A s ns
  with infer-su-shape k σ rs Γ m false s ns
... | msg , eq = msg , catch-fail k σ rs Γ m (su t) A refl refl eq

infer-pair-left : ∀ {n a b} k σ rs (Γ : Ctx n) m hd →
  SpecShape a → (m ≡ spec → ⊥) →
  Fails (infer′ k σ rs Γ (pair a b) m hd)
infer-pair-left k σ rs Γ m hd s ns with infer-shape s k σ rs Γ m false ns
... | msg , eq rewrite eq = msg , refl
