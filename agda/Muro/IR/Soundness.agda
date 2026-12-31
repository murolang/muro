------------------------------------------------------------------------
-- Elaboration soundness for the closed-run image.
--
-- The fragment, in English. A `Core` term is built from:
--   ze, su, one (unit), pair, letp,
--   var,
--   app of a lam whose domain is nat (a let; the lam quantity may be
--   erased, affine, or reuse),
--   word, for an operation `stepW` implements,
--   mNat whose motive is var zero,
--   mUnit whose motive is var zero,
--   ctor, and the theorem fires when that constructor needs no fields.
--
-- Source evaluation `sev` is big-step on `Core`. It is not the parallel
-- reduction in `Muro.Reduction`. "Well-typed and value-producing" here
-- is: the term is a `Core`, `Rel` ties its environment to the IR
-- environment, and `sev` returns a value. This file does not replay ⊢
-- and does not import `Muro.Soundness`.
--
-- `ValRel` is `vrEq` (one shared value) or `vrDrop` (erased constructor
-- payloads forgotten). `Muro.IR.Soundness.Run` uses both.
--
-- `toIR-preserves` is the success direction. If `sev` returns v and
-- elaboration returns the IR term ir, then `ev` returns v. An extra
-- "elaboration succeeds" hypothesis is the `ok` premise. A gone
-- variable fails elaboration, so that premise is empty and the
-- implication holds.
--
-- Evidence erasure, quantified over terms and definition lists, not one
-- example:
--   `elabRuns-skips` filters every non-run definition out of the
--   traversal list and leaves the signature in place (`def` indices
--   still name `Sig.defs`).
--   `elab-erased-irr` : at one fuel, an erased λ drops its argument and
--   its domain. Two erased applications of one body elaborate equal.
--   `peel-pi-erased`, `peel-lam-erased`, `peelFields-erased`,
--   `zipLive-drop`, `zipLive-same`, `same-arm`.
--   `erased-arg-irr` lifts the erased-application equation to
--   `elaborate` when the body is `Core` (`coreFuel`).
--   A live `SameLive` slot may carry two size proofs. `zipLive` does
--   not read the proof.
--
-- Calls inside `Core`. `ev` implements `Call`: arguments are evaluated,
-- then one fuel is spent, then the body runs in the parameter
-- environment only. Lookup is last-wins. `ev-call` is that one step.
-- A source `def` is not a subterm of `Core`. Nullary `ctor` does not
-- insert a `Call`. `toIR-preserves` passes the empty program.
--
-- The larger fragment is `FTm` in `Muro.IR.Soundness.Run`.
-- `Muro.IR.Soundness.Preserve` proves `toIR-runs` for it: constructor
-- fields (live and erased), `mData` whose motive is `var zero` with
-- one tower arm per constructor, and a `def` of a `run` whose body is
-- in the fragment. `dropTo` drops leading parameters before the field
-- telescope. Erased fields are omitted from the value. A `spec` or
-- `evidence` definition does not elaborate to `Call`
-- (`finishDef-not-run`). The pure fragment above stays
-- `toIR-preserves`.
--
-- Out of both fragments, by constructor. Source: typ, pi (as a term,
-- not a telescope the elaborator walks), a lam that is not the
-- function of a let the pure fragment elaborates and not a tower arm
-- of an `mData` match, nat, unit, empty, dty, mEmp, idt, rfl, rwt,
-- ann, prod, nu, unf, ucons, i64, f32ty, tensor, addi, muli, addt,
-- toi64, packi. Word formers that are not
-- computations: wty, wbool, wopt, woptk, wlink, wlaw (`stepW` returns
-- nothing). IR: Uncons, Abort, and Stream evaluate to nothing. There
-- is no Lam or Appv in this image. The closures flag is a separate
-- image, `Muro.IR.Closures`, and its λ fragment is proved in
-- `Muro.IR.Soundness.Closures`. Not here, and not claimed: closures
-- in this module, loops, bfold, Share, Loop, ANF, Rep, session
-- and protocol IR, backend correctness, linear endpoint consumption,
-- body or sha256 stability, the checker soundness proof, meetings, and
-- temporal proofs.
--
-- Binder names. `fresh` is `ixName` of the context length, the decimal
-- digits from `charsInBase 10`. That rendering is injective, so two
-- context lengths are two names. A `mUnit` let binds `fresh` of the
-- same context the body was elaborated in; `Rel`'s skip says that name
-- is not a source variable.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.IR.Soundness where

open import Agda.Builtin.String.Properties using (primStringFromListInjective)
open import Data.Bool.Base as Bool using (Bool; true; false)
open import Data.Char.Base using (Char)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Base as F
open import Data.List.Base using (List; []; _∷_; _++_; length; drop)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-pred; ≤-refl; ≤-trans; m≤m+n; m≤n+m; <⇒≢; m≤n⇒m≤1+n)
open import Data.Nat.Show using (charsInBase)
open import Data.Nat.Show.Properties using (charsInBase-injective)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.String.Base using (String; fromList)
open import Data.String.Properties using (_≟_)
open import Data.Vec.Base using (Vec; lookup)
import Data.Vec.Base as V
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary.Decidable.Core using (yes; no)

open import Muro.Base
open import Muro.Syntax
open import Muro.Env
open import Muro.Word
open import Muro.IR

------------------------------------------------------------------------
-- Names.
------------------------------------------------------------------------

ixName : ℕ → String
ixName n = fromList ('b' ∷ charsInBase 10 n)

cons-tail : ∀ {x y : Char} {xs ys} → (x ∷ xs) ≡ (y ∷ ys) → xs ≡ ys
cons-tail refl = refl

ixName-inj : ∀ m n → ixName m ≡ ixName n → m ≡ n
ixName-inj m n eq =
  charsInBase-injective 10 m n
    (cons-tail (primStringFromListInjective _ _ eq))

ix-sep : ∀ m n → m ≢ n → ixName m ≢ ixName n
ix-sep m n ne eq = ne (ixName-inj m n eq)

fresh-ix : ∀ ctx → fresh ctx ≡ ixName (length ctx)
fresh-ix ctx = refl

≢-ix : ∀ {m n} → m < n → ixName n ≢ ixName m
≢-ix m<n eq = <⇒≢ m<n (sym (ixName-inj _ _ eq))

------------------------------------------------------------------------
-- Run filtering. The signature stays. Only the traversal list shrinks.
------------------------------------------------------------------------

onlyRuns : List Def → List Def
onlyRuns [] = []
onlyRuns (d ∷ ds) with Def.dmode d
... | run  = d ∷ onlyRuns ds
... | spec = onlyRuns ds
... | evid = onlyRuns ds

elabRuns-skips : ∀ σ k ds → elabRunList σ k ds ≡ elabRunList σ k (onlyRuns ds)
elabRuns-skips σ k [] = refl
elabRuns-skips σ k (d ∷ ds) with Def.dmode d in eqm
... | spec = elabRuns-skips σ k ds
... | evid = elabRuns-skips σ k ds
... | run rewrite eqm with elabFun σ k true (Def.dname d) [] (Def.dtype d) (Def.dbody d)
... | fail _ = refl
... | ok (f , ss , k′) rewrite elabRuns-skips σ k′ ds = refl

elabRuns-only : ∀ σ → elabRuns σ ≡ elabRunList σ 0 (onlyRuns (Sig.defs σ))
elabRuns-only σ rewrite elabRuns-skips σ 0 (Sig.defs σ) = refl

-- A spec or evidence head is skipped, for any tail and any signature.
elabRuns-spec : ∀ σ k d ds → Def.dmode d ≡ spec →
  elabRunList σ k (d ∷ ds) ≡ elabRunList σ k ds
elabRuns-spec σ k d ds refl = refl

elabRuns-evid : ∀ σ k d ds → Def.dmode d ≡ evid →
  elabRunList σ k (d ∷ ds) ≡ elabRunList σ k ds
elabRuns-evid σ k d ds refl = refl

------------------------------------------------------------------------
-- Erased arguments, erased fields, erased parameters.
------------------------------------------------------------------------

-- At one fuel the erased argument and the erased domain are not read.
elab-beta-erased : ∀ {ℓ} m σ k ctx (A : Tm ℓ) (body : Tm (suc ℓ)) (arg : Tm ℓ) →
  elab (suc m) σ k ctx (app (lam erased A body) arg)
  ≡ elab m σ k (gone ∷ ctx) body
elab-beta-erased _ _ _ _ _ _ _ = refl

elab-erased-irr : ∀ {ℓ} m σ k ctx (A₁ A₂ : Tm ℓ) (body : Tm (suc ℓ))
    (a₁ a₂ : Tm ℓ) →
  elab (suc m) σ k ctx (app (lam erased A₁ body) a₁)
  ≡ elab (suc m) σ k ctx (app (lam erased A₂ body) a₂)
elab-erased-irr m σ k ctx A₁ A₂ body a₁ a₂ =
  trans (elab-beta-erased m σ k ctx A₁ body a₁)
        (sym (elab-beta-erased m σ k ctx A₂ body a₂))

applyTo-erased : ∀ {n ℓ} (rec : Child) (σ : Sig) (A : Tm ℓ) (body : Tm (suc ℓ))
    (sp : size (lam erased A body) < n) (t : Tm ℓ) (spt : size t < n)
    (ctxa : ICtx) (rest : List (SArg n)) (ctx : ICtx) (k : ℕ) →
  applyTo {n} rec σ (lam erased A body) sp (sarg t spt ctxa ∷ rest) ctx k
  ≡ applyTo {n} rec σ body (under (size A) (size body) sp) rest (gone ∷ ctx) k
applyTo-erased _ _ _ _ _ _ _ _ _ _ _ = refl

peel-pi-erased : ∀ {ℓ} (σ : Sig) (ctx : ICtx) (names : List String)
    (acc : List (String × Layout × IRGrade)) (q′ : Qty) (A : Tm ℓ) (B : Tm (suc ℓ))
    (dom : Tm ℓ) (body : Tm (suc ℓ)) →
  peel σ ctx names acc (pi erased A B) (lam q′ dom body)
  ≡ peel σ (gone ∷ ctx) names acc B body
peel-pi-erased _ _ _ _ _ _ _ _ _ = refl

peel-lam-erased : ∀ {ℓ} (σ : Sig) (ctx : ICtx) (names : List String)
    (acc : List (String × Layout × IRGrade)) (A : Tm ℓ) (B : Tm (suc ℓ))
    (dom : Tm ℓ) (body : Tm (suc ℓ)) (q : Qty) →
  peel σ ctx names acc (pi q A B) (lam erased dom body)
  ≡ peel σ (gone ∷ ctx) names acc B body
peel-lam-erased σ ctx names acc A B dom body erased = refl
peel-lam-erased σ ctx names acc A B dom body affine = refl
peel-lam-erased σ ctx names acc A B dom body reuse  = refl

peelFields-erased : ∀ σ bound {nc nb} (A : Tm nc) B q (dom : Tm nb) body sp ctx ws →
  peelFields σ bound (pi erased A B) (lam q dom body) sp ctx ws
  ≡ peelFields σ bound B body (under (size dom) (size body) sp)
      (live (fresh ctx) opaqueL ∷ ctx) (ws ++ (wGone (fresh ctx) ∷ []))
peelFields-erased _ _ _ _ _ _ _ _ _ _ = refl

-- The size proof in an `Opened` is not read.
same-arm : ∀ {b ℓ} (rec : Child) (σ : Sig) (c : String) (ws : List Wrap) (body : Tm ℓ)
    (ctx : ICtx) (ps : List (Prep b)) (k : ℕ) (sp₁ sp₂ : size body < b) →
  elabPreps rec σ (mkPrep c (opened ws body sp₁ ctx) ∷ ps) k
  ≡ elabPreps rec σ (mkPrep c (opened ws body sp₂ ctx) ∷ ps) k
same-arm _ _ _ _ _ _ _ _ _ _ = refl

zipLive-drop : ∀ {n ℓ} (rec : Child) (σ : Sig) (A : Tm ℓ) (B : Tm (suc ℓ)) (t : Tm ℓ)
    (sp : size t < n) (ctxa : ICtx) (as : List (SArg n)) (k : ℕ) →
  zipLive {n} rec σ (pi erased A B) (sarg {bound = n} {ℓ = ℓ} t sp ctxa ∷ as) k
  ≡ zipLive {n} rec σ B as k
zipLive-drop _ _ _ _ _ _ _ _ _ = refl

-- A live slot is the same term in the same context. Its size proof may
-- differ: two outer spines that share that term still have different
-- bounds. An erased slot may differ in the term, the proof, and the
-- context.
data SameLive {b : ℕ} : ∀ {ℓ} → Tm ℓ → List (SArg b) → List (SArg b) → Set where
  sl[] : ∀ {ℓ} {ty : Tm ℓ} → SameLive ty [] []
  slDrop : ∀ {ℓ} {A : Tm ℓ} {B : Tm (suc ℓ)} {t₁ t₂ : Tm ℓ} {sp₁ sp₂} {c₁ c₂}
             {as bs : List (SArg b)} →
           SameLive B as bs →
           SameLive (pi erased A B) (sarg t₁ sp₁ c₁ ∷ as) (sarg t₂ sp₂ c₂ ∷ bs)
  slAff : ∀ {ℓ} {A : Tm ℓ} {B : Tm (suc ℓ)} {t : Tm ℓ} {sp₁ sp₂} {c}
            {as bs : List (SArg b)} →
          SameLive B as bs →
          SameLive (pi affine A B) (sarg t sp₁ c ∷ as) (sarg t sp₂ c ∷ bs)
  slReuse : ∀ {ℓ} {A : Tm ℓ} {B : Tm (suc ℓ)} {t : Tm ℓ} {sp₁ sp₂} {c}
              {as bs : List (SArg b)} →
            SameLive B as bs →
            SameLive (pi reuse A B) (sarg t sp₁ c ∷ as) (sarg t sp₂ c ∷ bs)

zipLive-same : ∀ {b ℓ} {ty : Tm ℓ} {as bs : List (SArg b)} (rec : Child) σ k →
  SameLive ty as bs →
  zipLive rec σ ty as k ≡ zipLive rec σ ty bs k
zipLive-same rec σ k sl[] = refl
zipLive-same rec σ k (slDrop p) = zipLive-same rec σ k p
zipLive-same rec σ k (slAff {t = t} {c = c} p) with rec t c k
... | fail _ = refl
... | ok (mkE _ _ _ , k₁) rewrite zipLive-same rec σ k₁ p = refl
zipLive-same rec σ k (slReuse {t = t} {c = c} p) with rec t c k
... | fail _ = refl
... | ok (mkE _ _ _ , k₁) rewrite zipLive-same rec σ k₁ p = refl

data Omits : List Wrap → Term → List String × Term → Set where
  om[] : ∀ tm → Omits [] tm ([] , tm)
  omL : ∀ x ws tm ns tm′ → Omits ws tm (ns , tm′) →
        Omits (wLive x ∷ ws) tm (x ∷ ns , tm′)
  omG : ∀ x ws tm ns tm′ → Omits ws tm (ns , tm′) →
        Omits (wGone x ∷ ws) tm (ns , Let x erasedL affineG Ze tm′)

wrap-spec : ∀ ws tm → Omits ws tm (wrapTerm ws tm)
wrap-spec [] tm = om[] tm
wrap-spec (wLive x ∷ ws) tm with wrapTerm ws tm | wrap-spec ws tm
... | ns , tm′ | om = omL x ws tm ns tm′ om
wrap-spec (wGone x ∷ ws) tm with wrapTerm ws tm | wrap-spec ws tm
... | ns , tm′ | om = omG x ws tm ns tm′ om

-- An empty spine never calls the child. A Π is refused. Anything else
-- is `layoutOf`, which does not read the child. The two sides share one
-- step counter, so the results are identical, not only the terms.
zipLive-nil : ∀ {ℓ n} (rec₁ rec₂ : Child) σ (ty : Tm ℓ) k →
  zipLive {n} rec₁ σ ty [] k ≡ zipLive {n} rec₂ σ ty [] k
zipLive-nil _ _ σ (var _) _ = refl
zipLive-nil _ _ σ typ _ = refl
zipLive-nil _ _ σ (pi _ _ _) _ = refl
zipLive-nil _ _ σ (lam _ _ _) _ = refl
zipLive-nil _ _ σ (app f a) k with layoutOf σ (app f a)
... | fail _ = refl
... | ok _ = refl
zipLive-nil _ _ σ nat _ = refl
zipLive-nil _ _ σ ze _ = refl
zipLive-nil _ _ σ (su _) _ = refl
zipLive-nil _ _ σ unit _ = refl
zipLive-nil _ _ σ one _ = refl
zipLive-nil _ _ σ empty _ = refl
zipLive-nil _ _ σ (dty i) k with hard (lookupData σ i)
... | fail _ = refl
... | ok _ = refl
zipLive-nil _ _ σ (ctor _ _) _ = refl
zipLive-nil _ _ σ (mData _ _ _ _) _ = refl
zipLive-nil _ _ σ (mNat _ _ _ _) _ = refl
zipLive-nil _ _ σ (mEmp _ _) _ = refl
zipLive-nil _ _ σ (mUnit _ _ _) _ = refl
zipLive-nil _ _ σ (idt _ _ _) _ = refl
zipLive-nil _ _ σ rfl _ = refl
zipLive-nil _ _ σ (rwt e P t) k with layoutOf σ (rwt e P t)
... | fail _ = refl
... | ok _ = refl
zipLive-nil _ _ σ (def _) _ = refl
zipLive-nil _ _ σ (ann e A) k with layoutOf σ (ann e A)
... | fail _ = refl
... | ok _ = refl
zipLive-nil _ _ σ (prod A B) k with layoutOf σ (prod A B)
... | fail _ = refl
... | ok _ = refl
zipLive-nil _ _ σ (pair _ _) _ = refl
zipLive-nil _ _ σ (letp _ _) _ = refl
zipLive-nil _ _ σ (nu t) k with layoutOf σ (nu t)
... | fail _ = refl
... | ok _ = refl
zipLive-nil _ _ σ (unf _ _) _ = refl
zipLive-nil _ _ σ (ucons _) _ = refl
zipLive-nil _ _ σ i64 _ = refl
zipLive-nil _ _ σ f32ty _ = refl
zipLive-nil _ _ σ (tensor _ _) _ = refl
zipLive-nil _ _ σ (addi _ _) _ = refl
zipLive-nil _ _ σ (muli _ _) _ = refl
zipLive-nil _ _ σ (addt _ _) _ = refl
zipLive-nil _ _ σ (toi64 _) _ = refl
zipLive-nil _ _ σ (packi _ _) _ = refl
zipLive-nil _ _ σ (word op ts) k with layoutOf σ (word op ts)
... | fail _ = refl
... | ok _ = refl
zipLive-nil _ _ σ (f32 _ _) _ = refl
zipLive-nil _ _ σ ivl _ = refl
zipLive-nil _ _ σ i0 _ = refl
zipLive-nil _ _ σ i1 _ = refl
zipLive-nil _ _ σ (pathP _ _ _) _ = refl
zipLive-nil _ _ σ (plam _) _ = refl
zipLive-nil _ _ σ (papp _ _) _ = refl
zipLive-nil _ _ σ (coe _ _ _ _) _ = refl
zipLive-nil _ _ σ (hcom _ _ _ _ _ _ _) _ = refl
zipLive-nil _ _ σ (trunc _) _ = refl
zipLive-nil _ _ σ (tinc _) _ = refl
zipLive-nil _ _ σ (tsquash _ _ _) _ = refl
zipLive-nil _ _ σ (trec _ _ _ _ _) _ = refl
zipLive-nil _ _ σ (quot _ _) _ = refl
zipLive-nil _ _ σ (qcls _) _ = refl
zipLive-nil _ _ σ (qeq _ _ _ _) _ = refl
zipLive-nil _ _ σ (qsquash _ _ _) _ = refl
zipLive-nil _ _ σ (qind _ _ _ _ _ _ _) _ = refl
zipLive-nil _ _ σ (pdiscr _ _) _ = refl

-- The continuation after `zipLive`. Same terms, same counter: the
-- constructor record does not read which child produced the (empty) spine.
afterZip : String → String → Result (List Term × List Fun × ℕ × Layout) → Result (E × ℕ)
afterZip _ _ (fail e) = fail e
afterZip dname cname (ok (ts , ss , k , _)) =
  ok (mkE (Con dname cname ts) (dataL dname) ss , k)

ctor-rec-irr : ∀ {n} (rec₁ rec₂ : Child) σ di ci k →
  finishCtor rec₁ σ di ci ([] {A = SArg n}) k
  ≡ finishCtor rec₂ σ di ci ([] {A = SArg n}) k
ctor-rec-irr {n} rec₁ rec₂ σ di ci k with hard (lookupData σ di)
... | fail _ = refl
... | ok d with hard (lookupCtor d ci)
... | fail _ = refl
... | ok c with dropTo (nparams d) (Ctor.ctype c)
... | fail _ = refl
... | ok (_ , rest) rewrite zipLive-nil {n = n} rec₁ rec₂ σ rest k = refl

------------------------------------------------------------------------
-- Values. One grammar for the source evaluator and the IR evaluator.
------------------------------------------------------------------------

data Val : Set where
  natV    : ℕ → Val
  ttV     : Val
  wordV   : WKind → ℕ → Val
  boolV   : Bool → Val
  someV   : Val → Val
  noneV   : Val
  pairV   : Val → Val → Val
  conV    : String → String → List Val → Val
  erasedV : Val

-- `vrEq` is one shared value. `vrDrop` forgets erased constructor
-- payloads: the preimage may still list `erasedV` where the elaborated
-- `Con` does not. Both evaluators store only the live fields, so a
-- preserved constructor value is `vrEq`. `vrDrop` is the correspondence
-- for a payload-carrying preimage.
data Drops : List Val → List Val → Set where
  dr[]   : Drops [] []
  drLive : (v : Val) (ps ls : List Val) → Drops ps ls → Drops (v ∷ ps) (v ∷ ls)
  drGone : (ps ls : List Val) → Drops ps ls → Drops (erasedV ∷ ps) ls

data ValRel : Val → Val → Set where
  vrEq   : ∀ {v} → ValRel v v
  vrDrop : (d c : String) (ps ls : List Val) → Drops ps ls →
           ValRel (conV d c ps) (conV d c ls)

valRel-refl : ∀ v → ValRel v v
valRel-refl _ = vrEq

≡→valRel : ∀ {v w} → v ≡ w → ValRel v w
≡→valRel refl = vrEq

Env : Set
Env = List (String × Val)

elook : Env → String → Maybe Val
elook [] _ = nothing
elook ((y , v) ∷ e) x with x ≟ y
... | yes _ = just v
... | no  _ = elook e x

elook-hit : ∀ {x v e} → elook ((x , v) ∷ e) x ≡ just v
elook-hit {x} with x ≟ x
... | yes _ = refl
... | no ¬eq = ⊥-elim (¬eq refl)

cong-elook : ∀ {y z v e x} → y ≡ z → elook ((y , v) ∷ e) x ≡ elook ((z , v) ∷ e) x
cong-elook refl = refl

-- The binder name stays a variable. Rewriting it to `fresh` makes
-- `x ≟ x` unfold the decimal digits and the check gets stuck.
hit-eq : ∀ {y x v e} → y ≡ x → elook ((y , v) ∷ e) x ≡ just v
hit-eq {y} {x} {v} {e} eq =
  trans (cong-elook {y = y} {z = x} {v = v} {e = e} {x = x} eq)
        (elook-hit {x = x} {v = v} {e = e})

elook-skip : ∀ {x y v e} → x ≢ y → elook ((y , v) ∷ e) x ≡ elook e x
elook-skip {x} {y} neq with x ≟ y
... | yes eq = ⊥-elim (neq eq)
... | no _   = refl

------------------------------------------------------------------------
-- Word step. The arithmetic is `Muro.Word`. Comparisons are booleans.
-- Checked operations, div, and rem are options. A type former returns
-- nothing: wty, wbool, wopt, woptk, wlink, wlaw.
------------------------------------------------------------------------

optWord : WKind → Maybe ℕ → Val
optWord _ nothing  = noneV
optWord k (just n) = someV (wordV k n)

binN : (WKind → ℕ → ℕ → ℕ) → WKind → ℕ → WKind → ℕ → Maybe Val
binN f ku8  x ku8  y = just (wordV ku8  (f ku8  x y))
binN f ku32 x ku32 y = just (wordV ku32 (f ku32 x y))
binN f ku64 x ku64 y = just (wordV ku64 (f ku64 x y))
binN f ki64 x ki64 y = just (wordV ki64 (f ki64 x y))
binN _ _    _ _    _ = nothing

binB : (WKind → ℕ → ℕ → Bool) → WKind → ℕ → WKind → ℕ → Maybe Val
binB f ku8  x ku8  y = just (boolV (f ku8  x y))
binB f ku32 x ku32 y = just (boolV (f ku32 x y))
binB f ku64 x ku64 y = just (boolV (f ku64 x y))
binB f ki64 x ki64 y = just (boolV (f ki64 x y))
binB _ _    _ _    _ = nothing

binM : (WKind → ℕ → ℕ → Maybe ℕ) → WKind → ℕ → WKind → ℕ → Maybe Val
binM f ku8  x ku8  y = just (optWord ku8  (f ku8  x y))
binM f ku32 x ku32 y = just (optWord ku32 (f ku32 x y))
binM f ku64 x ku64 y = just (optWord ku64 (f ku64 x y))
binM f ki64 x ki64 y = just (optWord ki64 (f ki64 x y))
binM _ _    _ _    _ = nothing

stepW : WOp → List Val → Maybe Val
stepW (wlit k n) []                         = just (wordV k (n %w k))
stepW (wof k)    (natV n ∷ [])              = just (wordV k (n %w k))
stepW wton       (wordV k n ∷ [])           = just (natV (n %w k))
stepW wadd       (wordV k x ∷ wordV j y ∷ []) = binN wrapAddN k x j y
stepW wsub       (wordV k x ∷ wordV j y ∷ []) = binN wrapSubN k x j y
stepW wmul       (wordV k x ∷ wordV j y ∷ []) = binN wrapMulN k x j y
stepW wand       (wordV k x ∷ wordV j y ∷ []) = binN andN k x j y
stepW wor        (wordV k x ∷ wordV j y ∷ []) = binN orN k x j y
stepW wxor       (wordV k x ∷ wordV j y ∷ []) = binN xorN k x j y
stepW wcadd      (wordV k x ∷ wordV j y ∷ []) = binM checkedAddN k x j y
stepW wcsub      (wordV k x ∷ wordV j y ∷ []) = binM checkedSubN k x j y
stepW wcmul      (wordV k x ∷ wordV j y ∷ []) = binM checkedMulN k x j y
stepW wdiv       (wordV k x ∷ wordV j y ∷ []) = binM divPayload k x j y
stepW wrem       (wordV k x ∷ wordV j y ∷ []) = binM remPayload k x j y
stepW weq        (wordV k x ∷ wordV j y ∷ []) = binB eqN k x j y
stepW wlt        (wordV k x ∷ wordV j y ∷ []) = binB ltN k x j y
stepW wle        (wordV k x ∷ wordV j y ∷ []) = binB leN k x j y
stepW wnot       (wordV k x ∷ [])             = just (wordV k (notN k x))
stepW wshl       (wordV k x ∷ natV n ∷ [])    = just (wordV k (shlN k x n))
stepW wshr       (wordV k x ∷ natV n ∷ [])    = just (wordV k (shrN k x n))
stepW (wcast k)  (wordV _ n ∷ [])             = just (wordV k (castN k n))
stepW wtrue      []                           = just (boolV true)
stepW wfalse     []                           = just (boolV false)
stepW wsome      (v ∷ [])                     = just (someV v)
stepW wnone      []                           = just noneV
stepW _          _                            = nothing

------------------------------------------------------------------------
-- IR evaluator. Fuel is spent on `Call` only, after the arguments.
-- An `erasedL` let binds `erasedV` and does not evaluate the bound
-- term. `Uncons`, `Abort`, and `Stream` are outside the fragment.
------------------------------------------------------------------------

shape : Val → Maybe (String × List Val)
shape (natV zero)    = just ("zero" , [])
shape (natV (suc n)) = just ("suc" , natV n ∷ [])
shape (conV _ c fs)  = just (c , fs)
shape (boolV true)   = just ("wtrue" , [])
shape (boolV false)  = just ("wfalse" , [])
shape (someV v)      = just ("wsome" , v ∷ [])
shape noneV          = just ("wnone" , [])
shape _              = nothing

resolve : List Fun → String → Maybe Fun
resolve [] _ = nothing
resolve (f ∷ fs) name with resolve fs name
... | just g = just g
... | nothing with name ≟ Fun.fname f
... | yes _ = just f
... | no  _ = nothing

bindParams : Env → List (String × Layout × IRGrade) → List Val → Maybe Env
bindParams e [] [] = just e
bindParams e ((x , _ , _) ∷ ps) (v ∷ vs) = bindParams ((x , v) ∷ e) ps vs
bindParams _ _ _ = nothing

bindNames : Env → List String → List Val → Maybe Env
bindNames e [] [] = just e
bindNames e (x ∷ xs) (v ∷ vs) = bindNames ((x , v) ∷ e) xs vs
bindNames _ _ _ = nothing

mutual
  ev : ℕ → List Fun → Env → Term → Maybe Val
  ev fuel prog env (Var x) = elook env x
  ev fuel prog env Ze = just (natV 0)
  ev fuel prog env Tt = just ttV
  ev fuel prog env (Su t) with ev fuel prog env t
  ... | just (natV n) = just (natV (suc n))
  ... | _ = nothing
  ev fuel prog env (Let x erasedL g v body) =
    ev fuel prog ((x , erasedV) ∷ env) body
  ev fuel prog env (Let x lay g v body) with ev fuel prog env v
  ... | nothing = nothing
  ... | just val = ev fuel prog ((x , val) ∷ env) body
  ev fuel prog env (Pair a b) with ev fuel prog env a
  ... | nothing = nothing
  ... | just va with ev fuel prog env b
  ... | nothing = nothing
  ... | just vb = just (pairV va vb)
  ev fuel prog env (Letp xa xb e body) with ev fuel prog env e
  ... | just (pairV va vb) = ev fuel prog ((xb , vb) ∷ (xa , va) ∷ env) body
  ... | _ = nothing
  ev fuel prog env (Con d c ts) with evList fuel prog env ts
  ... | nothing = nothing
  ... | just vs = just (conV d c vs)
  ev fuel prog env (Match s arms) with ev fuel prog env s
  ... | nothing = nothing
  ... | just v with shape v
  ... | nothing = nothing
  ... | just (tag , fs) = evArms fuel prog env arms tag fs
  ev fuel prog env (Wrd _ op ts) with evList fuel prog env ts
  ... | nothing = nothing
  ... | just vs = stepW op vs
  ev zero prog env (Call name ts) with evList zero prog env ts
  ... | _ = nothing
  ev (suc fuel) prog env (Call name ts) with evList (suc fuel) prog env ts
  ... | nothing = nothing
  ... | just vs = invoke fuel prog name vs
  ev _ _ _ (Uncons _) = nothing
  ev _ _ _ Abort = nothing
  ev _ _ _ (Stream _ _ _) = nothing

  evList : ℕ → List Fun → Env → List Term → Maybe (List Val)
  evList fuel prog env [] = just []
  evList fuel prog env (t ∷ ts) with ev fuel prog env t
  ... | nothing = nothing
  ... | just v with evList fuel prog env ts
  ... | nothing = nothing
  ... | just vs = just (v ∷ vs)

  evArms : ℕ → List Fun → Env → List Arm → String → List Val → Maybe Val
  evArms _ _ _ [] _ _ = nothing
  evArms fuel prog env (arm c names body ∷ as) tag fs with c ≟ tag
  ... | no _ = evArms fuel prog env as tag fs
  ... | yes _ with bindNames env names fs
  ... | nothing = nothing
  ... | just env′ = ev fuel prog env′ body

  invoke : ℕ → List Fun → String → List Val → Maybe Val
  invoke fuel prog name vs with resolve prog name
  ... | nothing = nothing
  ... | just f with bindParams [] (Fun.params f) vs
  ... | nothing = nothing
  ... | just penv = ev fuel prog penv (Fun.body f)

-- One call step. The body sees the parameters and not the caller's
-- environment. Fuel on the body is one less than fuel on the call.
ev-call : ∀ fuel prog env name ts vs f penv r →
  evList (suc fuel) prog env ts ≡ just vs →
  resolve prog name ≡ just f →
  bindParams [] (Fun.params f) vs ≡ just penv →
  ev fuel prog penv (Fun.body f) ≡ just r →
  ev (suc fuel) prog env (Call name ts) ≡ just r
ev-call fuel prog env name ts vs f penv r eqa eqf eqb eqr
  rewrite eqa | eqf | eqb | eqr = refl

------------------------------------------------------------------------
-- Core fragment and its embedding into source terms.
------------------------------------------------------------------------

data Core : ℕ → Set where
  cZe   : ∀ {n} → Core n
  cSu   : ∀ {n} → Core n → Core n
  cOne  : ∀ {n} → Core n
  cPair : ∀ {n} → Core n → Core n → Core n
  cLetp : ∀ {n} → Core n → Core (suc (suc n)) → Core n
  cVar  : ∀ {n} → Fin n → Core n
  cLet  : ∀ {n} → Qty → Core n → Core (suc n) → Core n
  cWord : ∀ {n} → WOp → List (Core n) → Core n
  cNatM : ∀ {n} → Core n → Core n → Core (suc n) → Core n
  cUnitM : ∀ {n} → Core n → Core n → Core n
  cCtor : ∀ {n} → ℕ → ℕ → Core n

mutual
  ⌈_⌉ : ∀ {n} → Core n → Tm n
  ⌈ cZe ⌉ = ze
  ⌈ cSu t ⌉ = su ⌈ t ⌉
  ⌈ cOne ⌉ = one
  ⌈ cPair a b ⌉ = pair ⌈ a ⌉ ⌈ b ⌉
  ⌈ cLetp e b ⌉ = letp ⌈ e ⌉ ⌈ b ⌉
  ⌈ cVar i ⌉ = var i
  ⌈ cLet q a b ⌉ = app (lam q nat ⌈ b ⌉) ⌈ a ⌉
  ⌈ cWord op ts ⌉ = word op (coresTm ts)
  ⌈ cNatM e z s ⌉ = mNat ⌈ e ⌉ (var F.zero) ⌈ z ⌉ ⌈ s ⌉
  ⌈ cUnitM e u ⌉ = mUnit ⌈ e ⌉ (var F.zero) ⌈ u ⌉
  ⌈ cCtor di ci ⌉ = ctor di ci

  coresTm : ∀ {n} → List (Core n) → List (Tm n)
  coresTm [] = []
  coresTm (t ∷ ts) = ⌈ t ⌉ ∷ coresTm ts

-- The child is not called when the spine is empty. The string is the
-- refusal `finishCtor` returns if the lookup fails; it is not evaluated.
noChild : Child
noChild _ _ _ = fail "c:fuel"

mutual
  sev : Sig → ∀ {n} → Vec Val n → Core n → Maybe Val
  sev _ vs cZe = just (natV 0)
  sev σ vs (cSu t) with sev σ vs t
  ... | just (natV n) = just (natV (suc n))
  ... | _ = nothing
  sev _ vs cOne = just ttV
  sev σ vs (cPair a b) with sev σ vs a
  ... | nothing = nothing
  ... | just va with sev σ vs b
  ... | nothing = nothing
  ... | just vb = just (pairV va vb)
  sev σ vs (cLetp e b) with sev σ vs e
  ... | just (pairV va vb) = sev σ (vb V.∷ va V.∷ vs) b
  ... | _ = nothing
  sev _ vs (cVar i) = just (lookup vs i)
  sev σ vs (cLet erased _ b) = sev σ (erasedV V.∷ vs) b
  sev σ vs (cLet affine a b) with sev σ vs a
  ... | nothing = nothing
  ... | just v = sev σ (v V.∷ vs) b
  sev σ vs (cLet reuse a b) with sev σ vs a
  ... | nothing = nothing
  ... | just v = sev σ (v V.∷ vs) b
  sev σ vs (cWord op ts) with sevAll σ vs ts
  ... | nothing = nothing
  ... | just ws = stepW op ws
  sev σ vs (cNatM e z s) with sev σ vs e
  ... | just (natV zero) = sev σ vs z
  ... | just (natV (suc n)) = sev σ (natV n V.∷ vs) s
  ... | _ = nothing
  sev σ vs (cUnitM e u) with sev σ vs e
  ... | nothing = nothing
  ... | just _ = sev σ vs u
  sev σ _ (cCtor di ci) with finishCtor noChild σ di ci ([] {A = SArg 1}) 0
  ... | ok (mkE (Con d c []) _ _ , _) = just (conV d c [])
  ... | _ = nothing

  sevAll : Sig → ∀ {n} → Vec Val n → List (Core n) → Maybe (List Val)
  sevAll _ _ [] = just []
  sevAll σ vs (t ∷ ts) with sev σ vs t
  ... | nothing = nothing
  ... | just v with sevAll σ vs ts
  ... | nothing = nothing
  ... | just ws = just (v ∷ ws)

------------------------------------------------------------------------
-- Fuel on the elaborator is a bound. A closed value does not read it.
------------------------------------------------------------------------

ze-fuel : ∀ {ℓ} f1 f2 (σ : Sig) k (ctx : ICtx) →
  elab (suc f1) σ k ctx (ze {n = ℓ}) ≡ elab (suc f2) σ k ctx (ze {n = ℓ})
ze-fuel _ _ _ _ _ = refl

one-fuel : ∀ {ℓ} f1 f2 (σ : Sig) k (ctx : ICtx) →
  elab (suc f1) σ k ctx (one {n = ℓ}) ≡ elab (suc f2) σ k ctx (one {n = ℓ})
one-fuel _ _ _ _ _ = refl

var-fuel : ∀ {ℓ} f1 f2 (σ : Sig) k (ctx : ICtx) (i : Fin ℓ) →
  elab (suc f1) σ k ctx (var i) ≡ elab (suc f2) σ k ctx (var i)
var-fuel f1 f2 σ k ctx i with lookupIx ctx (toℕ i)
... | ok (live _ _) = refl
... | ok gone = refl
... | fail _ = refl

su-fuel : ∀ {ℓ} f1 f2 (σ : Sig) k (ctx : ICtx) (t : Tm ℓ) →
  elab f1 σ k ctx t ≡ elab f2 σ k ctx t →
  elab (suc f1) σ k ctx (su t) ≡ elab (suc f2) σ k ctx (su t)
su-fuel _ _ _ _ _ _ eq = cong suR eq

letE-fuel : ∀ {ℓ} f1 f2 (σ : Sig) k (ctx : ICtx) (A : Tm ℓ) (body : Tm (suc ℓ)) (arg : Tm ℓ) →
  elab f1 σ k (gone ∷ ctx) body ≡ elab f2 σ k (gone ∷ ctx) body →
  elab (suc f1) σ k ctx (app (lam erased A body) arg)
  ≡ elab (suc f2) σ k ctx (app (lam erased A body) arg)
letE-fuel f1 f2 σ k ctx A body arg eq =
  trans (elab-beta-erased f1 σ k ctx A body arg)
        (trans eq (sym (elab-beta-erased f2 σ k ctx A body arg)))

-- A live let elaborates the argument, then the body one binder deeper.
-- `affine` and `reuse` are the quantities whose `eqQty _ erased` is false.
-- `eqQty q erased ≡ false` selects the live branch. The grade stored on
-- the let is `qtyGrade q`, the same number on both fuels.
letQ-fuel : ∀ {ℓ} (q : Qty) f1 f2 (σ : Sig) k (ctx : ICtx) (body : Tm (suc ℓ)) (arg : Tm ℓ) →
  eqQty q erased ≡ false →
  elab f1 σ k ctx arg ≡ elab f2 σ k ctx arg →
  (∀ k' → elab f1 σ k' (live (fresh ctx) natL ∷ ctx) body
        ≡ elab f2 σ k' (live (fresh ctx) natL ∷ ctx) body) →
  elab (suc f1) σ k ctx (app (lam q (nat {n = ℓ}) body) arg)
  ≡ elab (suc f2) σ k ctx (app (lam q (nat {n = ℓ}) body) arg)
letQ-fuel q f1 f2 σ k ctx body arg eqQ eqA eqB rewrite eqQ with elab f1 σ k ctx arg
... | r rewrite sym eqA with r
... | fail _ = refl
... | ok (mkE _ _ _ , k1) with elab f1 σ k1 (live (fresh ctx) natL ∷ ctx) body | eqB k1
... | rb | eqb rewrite sym eqb with rb
... | fail _ = refl
... | ok _ = refl

ev-zero : ∀ fuel prog env scr z s x r →
  ev fuel prog env scr ≡ just (natV 0) →
  ev fuel prog env z ≡ just r →
  ev fuel prog env (Match scr (arm "zero" [] z ∷ arm "suc" (x ∷ []) s ∷ [])) ≡ just r
ev-zero fuel prog env scr z s x r eqS eqZ with ev fuel prog env scr
ev-zero fuel prog env scr z s x r refl eqZ | just (natV zero) rewrite eqZ = refl
ev-zero fuel prog env scr z s x r () eqZ | just (natV (suc _))
ev-zero fuel prog env scr z s x r () eqZ | nothing
ev-zero fuel prog env scr z s x r () eqZ | just ttV
ev-zero fuel prog env scr z s x r () eqZ | just (wordV _ _)
ev-zero fuel prog env scr z s x r () eqZ | just (boolV _)
ev-zero fuel prog env scr z s x r () eqZ | just (someV _)
ev-zero fuel prog env scr z s x r () eqZ | just noneV
ev-zero fuel prog env scr z s x r () eqZ | just (pairV _ _)
ev-zero fuel prog env scr z s x r () eqZ | just (conV _ _ _)
ev-zero fuel prog env scr z s x r () eqZ | just erasedV

ev-suc : ∀ fuel prog env scr z s x n r →
  ev fuel prog env scr ≡ just (natV (suc n)) →
  ev fuel prog ((x , natV n) ∷ env) s ≡ just r →
  ev fuel prog env (Match scr (arm "zero" [] z ∷ arm "suc" (x ∷ []) s ∷ [])) ≡ just r
ev-suc fuel prog env scr z s x n r eqS eqB with ev fuel prog env scr
ev-suc fuel prog env scr z s x n r refl eqB | just (natV (suc .n)) rewrite eqB = refl
ev-suc fuel prog env scr z s x n r () eqB | just (natV zero)
ev-suc fuel prog env scr z s x n r () eqB | nothing
ev-suc fuel prog env scr z s x n r () eqB | just ttV
ev-suc fuel prog env scr z s x n r () eqB | just (wordV _ _)
ev-suc fuel prog env scr z s x n r () eqB | just (boolV _)
ev-suc fuel prog env scr z s x n r () eqB | just (someV _)
ev-suc fuel prog env scr z s x n r () eqB | just noneV
ev-suc fuel prog env scr z s x n r () eqB | just (pairV _ _)
ev-suc fuel prog env scr z s x n r () eqB | just (conV _ _ _)
ev-suc fuel prog env scr z s x n r () eqB | just erasedV

asTerm : String → String → Result (List Term × List Fun × ℕ × Layout) → Result Term
asTerm _ _ (fail e) = fail e
asTerm d c (ok (ts , _ , _ , _)) = ok (Con d c ts)

seeCtor : ∀ {n} → Child → Sig → ℕ → ℕ → ℕ → Result Term
seeCtor {n} rec σ di ci k with hard (lookupData σ di)
... | fail e = fail e
... | ok d with hard (lookupCtor d ci)
... | fail e = fail e
... | ok c with dropTo (nparams d) (Ctor.ctype c)
... | fail e = fail e
... | ok (_ , rest) = asTerm (DataDecl.dname d) (Ctor.cname c) (zipLive {n} rec σ rest [] k)

finish-term : ∀ {n} (rec : Child) (σ : Sig) di ci k →
  termOf (finishCtor rec σ di ci ([] {A = SArg n}) k) ≡ seeCtor {n} rec σ di ci k
finish-term {n} rec σ di ci k with hard (lookupData σ di)
... | fail _ = refl
... | ok d with hard (lookupCtor d ci)
... | fail _ = refl
... | ok c with dropTo (nparams d) (Ctor.ctype c)
... | fail _ = refl
... | ok (_ , rest) with zipLive {n} rec σ rest [] k
... | fail _ = refl
... | ok _ = refl

-- The elaborated constructor term does not read the child or the step
-- counter when the spine is empty. `asTerm` drops both.
nilTerm : ∀ {ℓ n} (rec₁ rec₂ : Child) (σ : Sig) (ty : Tm ℓ) k₁ k₂ d c →
  asTerm d c (zipLive {n} rec₁ σ ty [] k₁) ≡ asTerm d c (zipLive {n} rec₂ σ ty [] k₂)
nilTerm _ _ σ (var _) _ _ _ _ = refl
nilTerm _ _ σ typ _ _ _ _ = refl
nilTerm _ _ σ (pi _ _ _) _ _ _ _ = refl
nilTerm _ _ σ (lam _ _ _) _ _ _ _ = refl
nilTerm _ _ σ (app f a) k₁ k₂ d c with layoutOf σ (app f a)
... | fail _ = refl
... | ok _ = refl
nilTerm _ _ σ nat _ _ _ _ = refl
nilTerm _ _ σ ze _ _ _ _ = refl
nilTerm _ _ σ (su _) _ _ _ _ = refl
nilTerm _ _ σ unit _ _ _ _ = refl
nilTerm _ _ σ one _ _ _ _ = refl
nilTerm _ _ σ empty _ _ _ _ = refl
nilTerm _ _ σ (dty i) k₁ k₂ d c with hard (lookupData σ i)
... | fail _ = refl
... | ok _ = refl
nilTerm _ _ σ (ctor _ _) _ _ _ _ = refl
nilTerm _ _ σ (mData _ _ _ _) _ _ _ _ = refl
nilTerm _ _ σ (mNat _ _ _ _) _ _ _ _ = refl
nilTerm _ _ σ (mEmp _ _) _ _ _ _ = refl
nilTerm _ _ σ (mUnit _ _ _) _ _ _ _ = refl
nilTerm _ _ σ (idt _ _ _) _ _ _ _ = refl
nilTerm _ _ σ rfl _ _ _ _ = refl
nilTerm _ _ σ (rwt e P t) k₁ k₂ d c with layoutOf σ (rwt e P t)
... | fail _ = refl
... | ok _ = refl
nilTerm _ _ σ (def _) _ _ _ _ = refl
nilTerm _ _ σ (ann e A) k₁ k₂ d c with layoutOf σ (ann e A)
... | fail _ = refl
... | ok _ = refl
nilTerm _ _ σ (prod A B) k₁ k₂ d c with layoutOf σ (prod A B)
... | fail _ = refl
... | ok _ = refl
nilTerm _ _ σ (pair _ _) _ _ _ _ = refl
nilTerm _ _ σ (letp _ _) _ _ _ _ = refl
nilTerm _ _ σ (nu t) k₁ k₂ d c with layoutOf σ (nu t)
... | fail _ = refl
... | ok _ = refl
nilTerm _ _ σ (unf _ _) _ _ _ _ = refl
nilTerm _ _ σ (ucons _) _ _ _ _ = refl
nilTerm _ _ σ i64 _ _ _ _ = refl
nilTerm _ _ σ f32ty _ _ _ _ = refl
nilTerm _ _ σ (tensor _ _) _ _ _ _ = refl
nilTerm _ _ σ (addi _ _) _ _ _ _ = refl
nilTerm _ _ σ (muli _ _) _ _ _ _ = refl
nilTerm _ _ σ (addt _ _) _ _ _ _ = refl
nilTerm _ _ σ (toi64 _) _ _ _ _ = refl
nilTerm _ _ σ (packi _ _) _ _ _ _ = refl
nilTerm _ _ σ (word op ts) k₁ k₂ d c with layoutOf σ (word op ts)
... | fail _ = refl
... | ok _ = refl
nilTerm _ _ σ (f32 _ _) _ _ _ _ = refl
nilTerm _ _ σ ivl _ _ _ _ = refl
nilTerm _ _ σ i0 _ _ _ _ = refl
nilTerm _ _ σ i1 _ _ _ _ = refl
nilTerm _ _ σ (pathP _ _ _) _ _ _ _ = refl
nilTerm _ _ σ (plam _) _ _ _ _ = refl
nilTerm _ _ σ (papp _ _) _ _ _ _ = refl
nilTerm _ _ σ (coe _ _ _ _) _ _ _ _ = refl
nilTerm _ _ σ (hcom _ _ _ _ _ _ _) _ _ _ _ = refl
nilTerm _ _ σ (trunc _) _ _ _ _ = refl
nilTerm _ _ σ (tinc _) _ _ _ _ = refl
nilTerm _ _ σ (tsquash _ _ _) _ _ _ _ = refl
nilTerm _ _ σ (trec _ _ _ _ _) _ _ _ _ = refl
nilTerm _ _ σ (quot _ _) _ _ _ _ = refl
nilTerm _ _ σ (qcls _) _ _ _ _ = refl
nilTerm _ _ σ (qeq _ _ _ _) _ _ _ _ = refl
nilTerm _ _ σ (qsquash _ _ _) _ _ _ _ = refl
nilTerm _ _ σ (qind _ _ _ _ _ _ _) _ _ _ _ = refl
nilTerm _ _ σ (pdiscr _ _) _ _ _ _ = refl

see-irr : ∀ {n} (rec₁ rec₂ : Child) (σ : Sig) di ci k₁ k₂ →
  seeCtor {n} rec₁ σ di ci k₁ ≡ seeCtor {n} rec₂ σ di ci k₂
see-irr {n} rec₁ rec₂ σ di ci k₁ k₂ with hard (lookupData σ di)
... | fail _ = refl
... | ok d with hard (lookupCtor d ci)
... | fail _ = refl
... | ok c with dropTo (nparams d) (Ctor.ctype c)
... | fail _ = refl
... | ok (_ , rest) = nilTerm rec₁ rec₂ σ rest k₁ k₂ (DataDecl.dname d) (Ctor.cname c)

ctor-terms : ∀ {n} (rec₁ rec₂ : Child) (σ : Sig) di ci k₁ k₂ →
  termOf (finishCtor rec₁ σ di ci ([] {A = SArg n}) k₁)
  ≡ termOf (finishCtor rec₂ σ di ci ([] {A = SArg n}) k₂)
ctor-terms {n} rec₁ rec₂ σ di ci k₁ k₂ =
  trans (finish-term {n} rec₁ σ di ci k₁)
    (trans (see-irr {n} rec₁ rec₂ σ di ci k₁ k₂)
           (sym (finish-term {n} rec₂ σ di ci k₂)))

------------------------------------------------------------------------
-- Source values line up with IR names. de Bruijn 0 is the head.
-- `rLive` binds `fresh` of the context underneath. `rGone` is an erased
-- λ: the source env grows, the IR env does not. `rSkip` is a let the
-- source evaluator ignored (`mUnit`); its name is not a source index.
------------------------------------------------------------------------

data Rel : ∀ {n} → Vec Val n → ICtx → Env → Set where
  r[] : Rel V.[] [] []
  rLive : ∀ {n lay v} {vs : Vec Val n} {ctx env} →
          Rel vs ctx env →
          Rel (v V.∷ vs) (live (fresh ctx) lay ∷ ctx) ((fresh ctx , v) ∷ env)
  rGone : ∀ {n} {vs : Vec Val n} {ctx env} →
          Rel vs ctx env →
          Rel (erasedV V.∷ vs) (gone ∷ ctx) env
  rSkip : ∀ {n x v} {vs : Vec Val n} {ctx env} →
          (∀ k → k < length ctx → x ≢ ixName k) →
          Rel vs ctx env →
          Rel vs ctx ((x , v) ∷ env)

fresh-out : ∀ ctx k → k < length ctx → fresh ctx ≢ ixName k
fresh-out ctx k lt = ≢-ix lt

ok-live : ∀ {x y lay lay'} → ok (live x lay) ≡ ok (live y lay') → x ≡ y × lay ≡ lay'
ok-live refl = refl , refl

gone≢live : ∀ {x lay} → ok gone ≡ ok (live x lay) → ⊥
gone≢live ()

-- A live name in the context is `ixName` of an index strictly below the
-- context length. Binders are allocated by `fresh` at a shorter context.
live-ix : ∀ {n} {vs : Vec Val n} {ctx env} → Rel vs ctx env →
          (i : Fin n) → ∀ {x lay} →
          lookupIx ctx (toℕ i) ≡ ok (live x lay) →
          Σ ℕ (λ m → m < length ctx × x ≡ ixName m)
live-ix r[] ()
live-ix (rLive {ctx = ctx} rel) F.zero eq with ok-live eq
... | refl , refl = length ctx , ≤-refl , fresh-ix ctx
live-ix (rLive {ctx = ctx} rel) (F.suc i) eq with live-ix rel i eq
... | m , m< , eqx = m , m≤n⇒m≤1+n m< , eqx
live-ix (rGone rel) F.zero eq = ⊥-elim (gone≢live eq)
live-ix (rGone {ctx = ctx} rel) (F.suc i) eq with live-ix rel i eq
... | m , m< , eqx = m , m≤n⇒m≤1+n m< , eqx
live-ix (rSkip _ rel) i eq = live-ix rel i eq

skip-fresh : ∀ ctx {x} m → m < length ctx → x ≡ ixName m → x ≢ fresh ctx
skip-fresh ctx m m< eqx eq = ≢-ix m< (trans (sym (fresh-ix ctx)) (trans (sym eq) eqx))

rel-var : ∀ {n} {vs : Vec Val n} {ctx env} → Rel vs ctx env →
          (i : Fin n) → ∀ {x lay} →
          lookupIx ctx (toℕ i) ≡ ok (live x lay) →
          elook env x ≡ just (lookup vs i)
-- de Bruijn 0 under `rLive` is the name `fresh` just bound. The equality
-- `fresh ctx ≡ x` is propositional; `hit-eq` uses it without computing `≟`.
rel-live0 : ∀ {n lay v} {vs : Vec Val n} {ctx env x lay'} →
  Rel vs ctx env →
  lookupIx (live (fresh ctx) lay ∷ ctx) zero ≡ ok (live x lay') →
  elook ((fresh ctx , v) ∷ env) x ≡ just v
rel-live0 {lay = lay} {v = v} {ctx = ctx} {env = env} {x = x} {lay' = lay'} _ eq =
  hit-eq {y = fresh ctx} {x = x} {v = v} {e = env}
    (proj₁ (ok-live {x = fresh ctx} {y = x} {lay = lay} {lay' = lay'} eq))

rel-var r[] ()
rel-var (rLive rel) F.zero eq = rel-live0 rel eq
rel-var (rLive {ctx = ctx} rel) (F.suc i) eq
  with live-ix rel i eq
... | m , m< , eqx =
  trans (elook-skip (skip-fresh ctx m m< eqx)) (rel-var rel i eq)
rel-var (rGone rel) F.zero eq = ⊥-elim (gone≢live eq)
rel-var (rGone rel) (F.suc i) eq = rel-var rel i eq
rel-var (rSkip {x = y} ne rel) i eq with live-ix rel i eq
... | m , m< , eqx =
  trans (elook-skip (λ eq → ne m m< (trans (sym eq) eqx))) (rel-var rel i eq)

------------------------------------------------------------------------
-- Fuel irrelevance. `elaborate` starts at `size`. A larger fuel
-- elaborates the same image: each child is still given enough fuel.
------------------------------------------------------------------------

-- Every core term has size at least one, so fuel 0 is not a success case.
no0 : ∀ {n} (t : Core n) → size ⌈ t ⌉ ≤ zero → ⊥
no0 cZe ()
no0 (cSu _) ()
no0 cOne ()
no0 (cPair _ _) ()
no0 (cLetp _ _) ()
no0 (cVar _) ()
no0 (cLet _ _ _) ()
no0 (cWord _ _) ()
no0 (cNatM _ _ _) ()
no0 (cUnitM _ _) ()
no0 (cCtor _ _) ()

sumL : ∀ {a b f} → a + b ≤ f → a ≤ f
sumL {a} {b} le = ≤-trans (m≤m+n a b) le

sumR : ∀ {a b f} → a + b ≤ f → b ≤ f
sumR {a} {b} le = ≤-trans (m≤n+m b a) le

let-body : ∀ {b a f} → suc (suc b) + a ≤ f → b ≤ f
let-body {b} {a} le =
  ≤-trans (≤-trans (m≤n⇒m≤1+n (m≤n⇒m≤1+n ≤-refl)) (m≤m+n (suc (suc b)) a)) le

let-arg : ∀ {b a f} → suc (suc b) + a ≤ f → a ≤ f
let-arg {b} {a} le = ≤-trans (m≤n+m a (suc (suc b))) le

-- `((a + b) + c) + d`. Used by `mNat`, whose motive is not a core child.
e4 : ∀ {a b c d f} → ((a + b) + c) + d ≤ f → a ≤ f
e4 {a} {b} {c} {d} le =
  ≤-trans (≤-trans (≤-trans (m≤m+n a b) (m≤m+n (a + b) c)) (m≤m+n ((a + b) + c) d)) le

z4 : ∀ {a b c d f} → ((a + b) + c) + d ≤ f → c ≤ f
z4 {a} {b} {c} {d} le =
  ≤-trans (≤-trans (m≤n+m c (a + b)) (m≤m+n ((a + b) + c) d)) le

s4 : ∀ {a b c d f} → ((a + b) + c) + d ≤ f → d ≤ f
s4 {a} {b} {c} {d} le = ≤-trans (m≤n+m d ((a + b) + c)) le

a3 : ∀ {a b c f} → (a + b) + c ≤ f → a ≤ f
a3 {a} {b} {c} le = ≤-trans (≤-trans (m≤m+n a b) (m≤m+n (a + b) c)) le

c3 : ∀ {a b c f} → (a + b) + c ≤ f → c ≤ f
c3 {a} {b} {c} le = ≤-trans (m≤n+m c (a + b)) le

mutual
  coreFuel : ∀ {n} (t : Core n) f1 f2 (σ : Sig) k (ctx : ICtx) →
    size ⌈ t ⌉ ≤ f1 → size ⌈ t ⌉ ≤ f2 →
    elab f1 σ k ctx ⌈ t ⌉ ≡ elab f2 σ k ctx ⌈ t ⌉
  coreFuel t zero _ _ _ _ le _ = ⊥-elim (no0 t le)
  coreFuel t (suc _) zero _ _ _ _ le = ⊥-elim (no0 t le)
  coreFuel cZe (suc _) (suc _) _ _ _ _ _ = refl
  coreFuel cOne (suc _) (suc _) _ _ _ _ _ = refl
  coreFuel (cVar i) (suc f1) (suc f2) σ k ctx _ _ = var-fuel f1 f2 σ k ctx i
  coreFuel (cCtor di ci) (suc f1) (suc f2) σ k ctx _ _ =
    ctor-rec-irr {n = 1}
      (λ u c k' → elab f1 σ k' c u)
      (λ u c k' → elab f2 σ k' c u)
      σ di ci k
  coreFuel (cSu t) (suc f1) (suc f2) σ k ctx le1 le2 =
    su-fuel f1 f2 σ k ctx ⌈ t ⌉
      (coreFuel t f1 f2 σ k ctx (≤-pred le1) (≤-pred le2))
  coreFuel (cPair a b) (suc f1) (suc f2) σ k ctx le1 le2
      rewrite coreFuel a f1 f2 σ k ctx (sumL (≤-pred le1)) (sumL (≤-pred le2))
      with elab f2 σ k ctx ⌈ a ⌉
  ... | fail _ = refl
  ... | ok (mkE ta la sa , k1) =
      cong (pairR (ok (mkE ta la sa , k1)))
        (coreFuel b f1 f2 σ k1 ctx (sumR (≤-pred le1)) (sumR (≤-pred le2)))
  coreFuel (cLetp e b) (suc f1) (suc f2) σ k ctx le1 le2
      rewrite coreFuel e f1 f2 σ k ctx (sumL (≤-pred le1)) (sumL (≤-pred le2))
      with elab f2 σ k ctx ⌈ e ⌉
  ... | fail _ = refl
  ... | ok (mkE etm elay ess , k1) =
      let (la , lb) = pairHalves elay
          xa = fresh ctx
          xb = fresh (live xa la ∷ ctx)
      in cong (letpFinish xa xb etm ess)
           (coreFuel b f1 f2 σ k1 (live xb lb ∷ live xa la ∷ ctx)
             (sumR (≤-pred le1)) (sumR (≤-pred le2)))
  coreFuel (cLet erased a b) (suc f1) (suc f2) σ k ctx le1 le2 =
    letE-fuel f1 f2 σ k ctx nat ⌈ b ⌉ ⌈ a ⌉
      (coreFuel b f1 f2 σ k (gone ∷ ctx) (let-body (≤-pred le1)) (let-body (≤-pred le2)))
  coreFuel (cLet affine a b) (suc f1) (suc f2) σ k ctx le1 le2 =
    letQ-fuel affine f1 f2 σ k ctx ⌈ b ⌉ ⌈ a ⌉ refl
      (coreFuel a f1 f2 σ k ctx (let-arg (≤-pred le1)) (let-arg (≤-pred le2)))
      (λ k' → coreFuel b f1 f2 σ k' (live (fresh ctx) natL ∷ ctx)
                (let-body (≤-pred le1)) (let-body (≤-pred le2)))
  coreFuel (cLet reuse a b) (suc f1) (suc f2) σ k ctx le1 le2 =
    letQ-fuel reuse f1 f2 σ k ctx ⌈ b ⌉ ⌈ a ⌉ refl
      (coreFuel a f1 f2 σ k ctx (let-arg (≤-pred le1)) (let-arg (≤-pred le2)))
      (λ k' → coreFuel b f1 f2 σ k' (live (fresh ctx) natL ∷ ctx)
                (let-body (≤-pred le1)) (let-body (≤-pred le2)))
  coreFuel (cWord op ts) (suc f1) (suc f2) σ k ctx le1 le2 =
    cong (wordFrom op) (fuelArgs ts f1 f2 σ k ctx (≤-pred le1) (≤-pred le2))
  coreFuel (cNatM e z s) (suc f1) (suc f2) σ k ctx le1 le2
      rewrite coreFuel e f1 f2 σ k ctx
                (e4 {a = size ⌈ e ⌉} {b = 1} {c = size ⌈ z ⌉} {d = size ⌈ s ⌉} (≤-pred le1))
                (e4 {a = size ⌈ e ⌉} {b = 1} {c = size ⌈ z ⌉} {d = size ⌈ s ⌉} (≤-pred le2))
      with elab f2 σ k ctx ⌈ e ⌉
  ... | fail _ = refl
  ... | ok (_ , k1)
      rewrite coreFuel z f1 f2 σ k1 ctx
                (z4 {a = size ⌈ e ⌉} {b = 1} {c = size ⌈ z ⌉} {d = size ⌈ s ⌉} (≤-pred le1))
                (z4 {a = size ⌈ e ⌉} {b = 1} {c = size ⌈ z ⌉} {d = size ⌈ s ⌉} (≤-pred le2))
      with elab f2 σ k1 ctx ⌈ z ⌉
  ... | fail _ = refl
  ... | ok (_ , k2)
      rewrite coreFuel s f1 f2 σ k2 (live (fresh ctx) natL ∷ ctx)
                (s4 {a = size ⌈ e ⌉} {b = 1} {c = size ⌈ z ⌉} {d = size ⌈ s ⌉} (≤-pred le1))
                (s4 {a = size ⌈ e ⌉} {b = 1} {c = size ⌈ z ⌉} {d = size ⌈ s ⌉} (≤-pred le2))
      with elab f2 σ k2 (live (fresh ctx) natL ∷ ctx) ⌈ s ⌉
  ... | fail _ = refl
  ... | ok _ = refl
  coreFuel (cUnitM e u) (suc f1) (suc f2) σ k ctx le1 le2
      rewrite coreFuel e f1 f2 σ k ctx
                (a3 {a = size ⌈ e ⌉} {b = 1} {c = size ⌈ u ⌉} (≤-pred le1))
                (a3 {a = size ⌈ e ⌉} {b = 1} {c = size ⌈ u ⌉} (≤-pred le2))
      with elab f2 σ k ctx ⌈ e ⌉
  ... | fail _ = refl
  ... | ok (_ , k1)
      rewrite coreFuel u f1 f2 σ k1 ctx
                (c3 {a = size ⌈ e ⌉} {b = 1} {c = size ⌈ u ⌉} (≤-pred le1))
                (c3 {a = size ⌈ e ⌉} {b = 1} {c = size ⌈ u ⌉} (≤-pred le2))
      with elab f2 σ k1 ctx ⌈ u ⌉
  ... | fail _ = refl
  ... | ok _ = refl

  fuelArgs : ∀ {n} (ts : List (Core n)) f1 f2 (σ : Sig) k (ctx : ICtx) →
    sumSize (coresTm ts) ≤ f1 → sumSize (coresTm ts) ≤ f2 →
    wordArgs (λ u c k' → elab f1 σ k' c u) ctx (coresTm ts) k
    ≡ wordArgs (λ u c k' → elab f2 σ k' c u) ctx (coresTm ts) k
  fuelArgs [] _ _ _ _ _ _ _ = refl
  fuelArgs (t ∷ ts) f1 f2 σ k ctx le1 le2
      rewrite coreFuel t f1 f2 σ k ctx (sumL le1) (sumL le2)
      with elab f2 σ k ctx ⌈ t ⌉
  ... | fail _ = refl
  ... | ok (_ , k1)
      rewrite fuelArgs ts f1 f2 σ k1 ctx (sumR le1) (sumR le2)
      with wordArgs (λ u c k' → elab f2 σ k' c u) ctx (coresTm ts) k1
  ... | fail _ = refl
  ... | ok _ = refl

-- At `elaborate`, the fuel is the size of the application, which reads
-- the erased argument. The body is `Core`, so `coreFuel` forgets that.
erased-arg-irr : ∀ {n} (b : Core (suc n)) (A₁ A₂ : Tm n) (a₁ a₂ : Tm n)
    (σ : Sig) k (ctx : ICtx) →
  elaborate σ k ctx (app (lam erased A₁ ⌈ b ⌉) a₁)
  ≡ elaborate σ k ctx (app (lam erased A₂ ⌈ b ⌉) a₂)
erased-arg-irr b A₁ A₂ a₁ a₂ σ k ctx =
  trans (elab-beta-erased fuel1 σ k ctx A₁ ⌈ b ⌉ a₁)
    (trans (coreFuel b fuel1 fuel2 σ k (gone ∷ ctx) le1 le2)
      (sym (elab-beta-erased fuel2 σ k ctx A₂ ⌈ b ⌉ a₂)))
  where
  fuel1 = size (lam erased A₁ ⌈ b ⌉) + size a₁
  fuel2 = size (lam erased A₂ ⌈ b ⌉) + size a₂
  underB : ∀ {a b} → b ≤ suc (a + b)
  underB {a} {b} = m≤n⇒m≤1+n (m≤n+m b a)
  le1 : size ⌈ b ⌉ ≤ fuel1
  le1 = ≤-trans (underB {a = size A₁}) (m≤m+n (suc (size A₁ + size ⌈ b ⌉)) (size a₁))
  le2 : size ⌈ b ⌉ ≤ fuel2
  le2 = ≤-trans (underB {a = size A₂}) (m≤m+n (suc (size A₂ + size ⌈ b ⌉)) (size a₂))

------------------------------------------------------------------------
-- Evaluation lemmas. Concrete layouts so an `erasedL` let does not
-- swallow `natL` or `unitL`.
------------------------------------------------------------------------

ok-inj : ∀ {A : Set} {x y : A} → ok x ≡ ok y → x ≡ y
ok-inj refl = refl

-- `with` abstracts an `elab` in the goal, and a recursive call builds a
-- fresh copy. The equality from `in eq` still names the child term.
tmOf : ∀ {r tm lay ss k} → r ≡ ok (mkE tm lay ss , k) → termOf r ≡ ok tm
tmOf eq = trans (cong termOf eq) refl

ok× : ∀ {A B : Set} {p q : A × B} → ok p ≡ ok q → p ≡ q
ok× refl = refl

,proj₁ : ∀ {A B : Set} {a c : A} {b d : B} → (a , b) ≡ (c , d) → a ≡ c
,proj₁ refl = refl

just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
just-inj refl = refl

fail≢ok : ∀ {A : Set} {e} {x : A} → fail e ≡ ok x → ⊥
fail≢ok ()

nothing≢just : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
nothing≢just ()

ev-su : ∀ fuel prog env tm n →
  ev fuel prog env tm ≡ just (natV n) →
  ev fuel prog env (Su tm) ≡ just (natV (suc n))
ev-su fuel prog env tm n eq with ev fuel prog env tm
ev-su fuel prog env tm n refl | just (natV .n) = refl
ev-su fuel prog env tm n () | nothing
ev-su fuel prog env tm n () | just ttV
ev-su fuel prog env tm n () | just (wordV _ _)
ev-su fuel prog env tm n () | just (boolV _)
ev-su fuel prog env tm n () | just (someV _)
ev-su fuel prog env tm n () | just noneV
ev-su fuel prog env tm n () | just (pairV _ _)
ev-su fuel prog env tm n () | just (conV _ _ _)
ev-su fuel prog env tm n () | just erasedV

ev-pair : ∀ fuel prog env ta tb va vb →
  ev fuel prog env ta ≡ just va →
  ev fuel prog env tb ≡ just vb →
  ev fuel prog env (Pair ta tb) ≡ just (pairV va vb)
ev-pair fuel prog env ta tb va vb eqA eqB rewrite eqA | eqB = refl

ev-let-nat : ∀ fuel prog env x g arg body va r →
  ev fuel prog env arg ≡ just va →
  ev fuel prog ((x , va) ∷ env) body ≡ just r →
  ev fuel prog env (Let x natL g arg body) ≡ just r
ev-let-nat fuel prog env x g arg body va r eqA eqB rewrite eqA | eqB = refl

ev-let-unit : ∀ fuel prog env x g arg body va r →
  ev fuel prog env arg ≡ just va →
  ev fuel prog ((x , va) ∷ env) body ≡ just r →
  ev fuel prog env (Let x unitL g arg body) ≡ just r
ev-let-unit fuel prog env x g arg body va r eqA eqB rewrite eqA | eqB = refl

ev-letp : ∀ fuel prog env xa xb etm btm va vb r →
  ev fuel prog env etm ≡ just (pairV va vb) →
  ev fuel prog ((xb , vb) ∷ (xa , va) ∷ env) btm ≡ just r →
  ev fuel prog env (Letp xa xb etm btm) ≡ just r
ev-letp fuel prog env xa xb etm btm va vb r eqE eqB rewrite eqE | eqB = refl

ev-list-cons : ∀ fuel prog env tm tms v vs →
  ev fuel prog env tm ≡ just v →
  evList fuel prog env tms ≡ just vs →
  evList fuel prog env (tm ∷ tms) ≡ just (v ∷ vs)
ev-list-cons fuel prog env tm tms v vs eq eqR rewrite eq | eqR = refl

ev-wrd : ∀ fuel prog env lay op ts ws r →
  evList fuel prog env ts ≡ just ws →
  stepW op ws ≡ just r →
  ev fuel prog env (Wrd lay op ts) ≡ just r
ev-wrd fuel prog env lay op ts ws r eqL eqS rewrite eqL | eqS = refl

------------------------------------------------------------------------
-- A successful `wordImage` is a `Wrd` of the same operation and the
-- same argument terms. The result layout and the payload layout differ
-- (`wton` returns `natL` and stores `wordLay`). Type formers fail.
------------------------------------------------------------------------

bin-wrd : ∀ ret op ts ls tm lay →
  binW ret op ts ls ≡ ok (tm , lay) →
  Σ Layout (λ w → tm ≡ Wrd w op ts)
bin-wrd _ _ [] _ _ _ eq = ⊥-elim (fail≢ok eq)
bin-wrd _ _ (_ ∷ []) _ _ _ eq = ⊥-elim (fail≢ok eq)
bin-wrd _ _ (_ ∷ _ ∷ _ ∷ _) _ _ _ eq = ⊥-elim (fail≢ok eq)
bin-wrd _ _ (_ ∷ _ ∷ []) [] _ _ eq = ⊥-elim (fail≢ok eq)
bin-wrd _ _ (_ ∷ _ ∷ []) (_ ∷ []) _ _ eq = ⊥-elim (fail≢ok eq)
bin-wrd _ _ (_ ∷ _ ∷ []) (_ ∷ _ ∷ _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
bin-wrd _ op (x ∷ y ∷ []) (lx ∷ ly ∷ []) tm lay eq with sameKind lx ly
... | just k = wordLay k , sym (,proj₁ (ok× eq))
... | nothing = ⊥-elim (fail≢ok eq)

ton-wrd : ∀ t lay0 tm lay →
  wordImage wton (t ∷ []) (lay0 ∷ []) ≡ ok (tm , lay) →
  Σ Layout (λ w → tm ≡ Wrd w wton (t ∷ []))
ton-wrd t lay0 tm lay eq with layKind lay0
... | just k = wordLay k , sym (,proj₁ (ok× eq))
... | nothing = ⊥-elim (fail≢ok eq)

not-wrd : ∀ t lay0 tm lay →
  wordImage wnot (t ∷ []) (lay0 ∷ []) ≡ ok (tm , lay) →
  Σ Layout (λ w → tm ≡ Wrd w wnot (t ∷ []))
not-wrd t lay0 tm lay eq with layKind lay0
... | just k = wordLay k , sym (,proj₁ (ok× eq))
... | nothing = ⊥-elim (fail≢ok eq)

cast-wrd : ∀ k t lay0 tm lay →
  wordImage (wcast k) (t ∷ []) (lay0 ∷ []) ≡ ok (tm , lay) →
  Σ Layout (λ w → tm ≡ Wrd w (wcast k) (t ∷ []))
cast-wrd k t lay0 tm lay eq with layKind lay0
... | just _ = wordLay k , sym (,proj₁ (ok× eq))
... | nothing = ⊥-elim (fail≢ok eq)

ofNat-wrd : ∀ k t ls tm lay →
  wordImage (wof k) (t ∷ []) ls ≡ ok (tm , lay) →
  Σ Layout (λ w → tm ≡ Wrd w (wof k) (t ∷ []))
ofNat-wrd k t (natL ∷ []) tm lay eq = wordLay k , sym (,proj₁ (ok× eq))
ofNat-wrd _ _ (unitL ∷ []) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (opaqueL ∷ []) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (erasedL ∷ []) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (pairL _ _ ∷ []) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (streamL _ ∷ []) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (dataL _ ∷ []) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (u8L ∷ []) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (u32L ∷ []) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (u64L ∷ []) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (i64L ∷ []) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (wboolL ∷ []) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (optL _ ∷ []) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ [] _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (natL ∷ _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (unitL ∷ _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (opaqueL ∷ _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (erasedL ∷ _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (pairL _ _ ∷ _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (streamL _ ∷ _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (dataL _ ∷ _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (u8L ∷ _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (u32L ∷ _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (u64L ∷ _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (i64L ∷ _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (wboolL ∷ _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
ofNat-wrd _ _ (optL _ ∷ _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)

-- A shift stores `wordLay` of the value's kind. The shift amount is `natL`.
shl-wrd : ∀ x a lx rest tm lay →
  wordImage wshl (x ∷ a ∷ []) (lx ∷ rest) ≡ ok (tm , lay) →
  Σ Layout (λ w → tm ≡ Wrd w wshl (x ∷ a ∷ []))
shl-wrd x a lx (natL ∷ []) tm lay eq with layKind lx
... | just k = wordLay k , sym (,proj₁ (ok× eq))
... | nothing = ⊥-elim (fail≢ok eq)
shl-wrd _ _ _ [] _ _ eq = ⊥-elim (fail≢ok eq)
shl-wrd _ _ _ (unitL ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shl-wrd _ _ _ (opaqueL ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shl-wrd _ _ _ (erasedL ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shl-wrd _ _ _ (pairL _ _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shl-wrd _ _ _ (streamL _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shl-wrd _ _ _ (dataL _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shl-wrd _ _ _ (u8L ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shl-wrd _ _ _ (u32L ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shl-wrd _ _ _ (u64L ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shl-wrd _ _ _ (i64L ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shl-wrd _ _ _ (wboolL ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shl-wrd _ _ _ (optL _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shl-wrd _ _ _ (natL ∷ _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)

shr-wrd : ∀ x a lx rest tm lay →
  wordImage wshr (x ∷ a ∷ []) (lx ∷ rest) ≡ ok (tm , lay) →
  Σ Layout (λ w → tm ≡ Wrd w wshr (x ∷ a ∷ []))
shr-wrd x a lx (natL ∷ []) tm lay eq with layKind lx
... | just k = wordLay k , sym (,proj₁ (ok× eq))
... | nothing = ⊥-elim (fail≢ok eq)
shr-wrd _ _ _ [] _ _ eq = ⊥-elim (fail≢ok eq)
shr-wrd _ _ _ (unitL ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shr-wrd _ _ _ (opaqueL ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shr-wrd _ _ _ (erasedL ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shr-wrd _ _ _ (pairL _ _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shr-wrd _ _ _ (streamL _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shr-wrd _ _ _ (dataL _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shr-wrd _ _ _ (u8L ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shr-wrd _ _ _ (u32L ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shr-wrd _ _ _ (u64L ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shr-wrd _ _ _ (i64L ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shr-wrd _ _ _ (wboolL ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shr-wrd _ _ _ (optL _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
shr-wrd _ _ _ (natL ∷ _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)

wsome-wrd : ∀ t lay0 tm lay →
  wordImage wsome (t ∷ []) (lay0 ∷ []) ≡ ok (tm , lay) →
  Σ Layout (λ w → tm ≡ Wrd w wsome (t ∷ []))
wsome-wrd t lay0 tm lay eq with layKind lay0
... | just k = wordLay k , sym (,proj₁ (ok× eq))
... | nothing = somePayload t lay0 tm lay eq
  where
  somePayload : ∀ t' lay' tm' lay'r →
    wsomeData t' lay' ≡ ok (tm' , lay'r) →
    Σ Layout (λ w → tm' ≡ Wrd w wsome (t' ∷ []))
  somePayload _ (dataL name) _ _ eqd = dataL name , sym (,proj₁ (ok× eqd))
  somePayload _ natL _ _ eqd = ⊥-elim (fail≢ok eqd)
  somePayload _ unitL _ _ eqd = ⊥-elim (fail≢ok eqd)
  somePayload _ opaqueL _ _ eqd = ⊥-elim (fail≢ok eqd)
  somePayload _ erasedL _ _ eqd = ⊥-elim (fail≢ok eqd)
  somePayload _ (pairL _ _) _ _ eqd = ⊥-elim (fail≢ok eqd)
  somePayload _ (streamL _) _ _ eqd = ⊥-elim (fail≢ok eqd)
  somePayload _ u8L _ _ eqd = ⊥-elim (fail≢ok eqd)
  somePayload _ u32L _ _ eqd = ⊥-elim (fail≢ok eqd)
  somePayload _ u64L _ _ eqd = ⊥-elim (fail≢ok eqd)
  somePayload _ i64L _ _ eqd = ⊥-elim (fail≢ok eqd)
  somePayload _ wboolL _ _ eqd = ⊥-elim (fail≢ok eqd)
  somePayload _ (optL _) _ _ eqd = ⊥-elim (fail≢ok eqd)

image-wrd : ∀ op ts ls tm lay →
  wordImage op ts ls ≡ ok (tm , lay) →
  Σ Layout (λ w → tm ≡ Wrd w op ts)
image-wrd (wty _) _ _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd (wlit k n) [] [] tm lay eq = wordLay k , sym (,proj₁ (ok× eq))
image-wrd (wlit _ _) (_ ∷ _) _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd (wlit _ _) [] (_ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd (wof k) [] _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd (wof k) (_ ∷ _ ∷ _) _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd (wof k) (t ∷ []) ls tm lay eq = ofNat-wrd k t ls tm lay eq
image-wrd wton [] _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wton (_ ∷ _ ∷ _) _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wton (t ∷ []) [] _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wton (t ∷ []) (_ ∷ _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wton (t ∷ []) (lay0 ∷ []) tm lay eq = ton-wrd t lay0 tm lay eq
image-wrd wadd ts ls tm lay eq = bin-wrd wordLay wadd ts ls tm lay eq
image-wrd wsub ts ls tm lay eq = bin-wrd wordLay wsub ts ls tm lay eq
image-wrd wmul ts ls tm lay eq = bin-wrd wordLay wmul ts ls tm lay eq
image-wrd wcadd ts ls tm lay eq = bin-wrd (λ k → optL (wordLay k)) wcadd ts ls tm lay eq
image-wrd wcsub ts ls tm lay eq = bin-wrd (λ k → optL (wordLay k)) wcsub ts ls tm lay eq
image-wrd wcmul ts ls tm lay eq = bin-wrd (λ k → optL (wordLay k)) wcmul ts ls tm lay eq
image-wrd wdiv ts ls tm lay eq = bin-wrd (λ k → optL (wordLay k)) wdiv ts ls tm lay eq
image-wrd wrem ts ls tm lay eq = bin-wrd (λ k → optL (wordLay k)) wrem ts ls tm lay eq
image-wrd weq ts ls tm lay eq = bin-wrd (λ _ → wboolL) weq ts ls tm lay eq
image-wrd wlt ts ls tm lay eq = bin-wrd (λ _ → wboolL) wlt ts ls tm lay eq
image-wrd wle ts ls tm lay eq = bin-wrd (λ _ → wboolL) wle ts ls tm lay eq
image-wrd wand ts ls tm lay eq = bin-wrd wordLay wand ts ls tm lay eq
image-wrd wor ts ls tm lay eq = bin-wrd wordLay wor ts ls tm lay eq
image-wrd wxor ts ls tm lay eq = bin-wrd wordLay wxor ts ls tm lay eq
image-wrd wnot [] _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wnot (_ ∷ _ ∷ _) _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wnot (_ ∷ []) [] _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wnot (_ ∷ []) (_ ∷ _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wnot (t ∷ []) (lay0 ∷ []) tm lay eq = not-wrd t lay0 tm lay eq
image-wrd wshl [] _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wshl (_ ∷ []) _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wshl (_ ∷ _ ∷ _ ∷ _) _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wshl (_ ∷ _ ∷ []) [] _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wshl (x ∷ a ∷ []) (lx ∷ rest) tm lay eq = shl-wrd x a lx rest tm lay eq
image-wrd wshr [] _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wshr (_ ∷ []) _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wshr (_ ∷ _ ∷ _ ∷ _) _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wshr (_ ∷ _ ∷ []) [] _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wshr (x ∷ a ∷ []) (lx ∷ rest) tm lay eq = shr-wrd x a lx rest tm lay eq
image-wrd (wcast _) [] _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd (wcast _) (_ ∷ _ ∷ _) _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd (wcast _) (_ ∷ []) [] _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd (wcast _) (_ ∷ []) (_ ∷ _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd (wcast k) (t ∷ []) (lay0 ∷ []) tm lay eq = cast-wrd k t lay0 tm lay eq
image-wrd wbool _ _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wtrue [] [] tm lay eq = wordLay ku8 , sym (,proj₁ (ok× eq))
image-wrd wtrue (_ ∷ _) _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wtrue [] (_ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wfalse [] [] tm lay eq = wordLay ku8 , sym (,proj₁ (ok× eq))
image-wrd wfalse (_ ∷ _) _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wfalse [] (_ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wopt _ _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd (woptk _) _ _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wsome [] _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wsome (_ ∷ _ ∷ _) _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wsome (_ ∷ []) [] _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wsome (_ ∷ []) (_ ∷ _ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wsome (t ∷ []) (lay0 ∷ []) tm lay eq = wsome-wrd t lay0 tm lay eq
image-wrd wnone [] [] tm lay eq = wordLay ku8 , sym (,proj₁ (ok× eq))
image-wrd wnone (_ ∷ _) _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wnone [] (_ ∷ _) _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wlink _ _ _ _ eq = ⊥-elim (fail≢ok eq)
image-wrd wlaw _ _ _ _ eq = ⊥-elim (fail≢ok eq)

------------------------------------------------------------------------
-- Elaboration preserves values on the core fragment. `prog` is the
-- program `ev` consults on `Call`. A core term does not call, so
-- `toIR-preserves` passes `[]`. Fuel on `ev` is not spent.
-- `toIR-preserves` is this theorem at `elaborate`, whose fuel is `size`.
------------------------------------------------------------------------

mutual
  pres : ∀ {n} (σ : Sig) (vs : Vec Val n) (ctx : ICtx) (env : Env)
         (prog : List Fun)
         (t : Core n) (fuel k efuel : ℕ) (v : Val) (ir : Term) →
    size ⌈ t ⌉ ≤ fuel →
    Rel vs ctx env →
    sev σ vs t ≡ just v →
    termOf (elab fuel σ k ctx ⌈ t ⌉) ≡ ok ir →
    ev efuel prog env ir ≡ just v
  pres σ vs ctx env prog t zero k efuel v ir le _ _ _ = ⊥-elim (no0 t le)

  pres σ vs ctx env prog cZe (suc _) k efuel v ir _ _ eqv eqt
    rewrite sym (ok-inj eqt) | sym (just-inj eqv) = refl
  pres σ vs ctx env prog cOne (suc _) k efuel v ir _ _ eqv eqt
    rewrite sym (ok-inj eqt) | sym (just-inj eqv) = refl

  pres σ vs ctx env prog (cVar i) (suc _) k efuel v ir _ rel eqv eqt
      with lookupIx ctx (toℕ i) in eqL
  ... | fail _ = ⊥-elim (fail≢ok eqt)
  ... | ok gone = ⊥-elim (fail≢ok eqt)
  ... | ok (live x lay) rewrite sym (ok-inj eqt) | sym (just-inj eqv) =
      rel-var rel i eqL

  pres σ vs ctx env prog (cSu t) (suc fuel) k efuel v ir le rel eqv eqt
      with sev σ vs t in eqS
  pres σ vs ctx env prog (cSu t) (suc fuel) k efuel v ir le rel eqv eqt
      | nothing = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cSu t) (suc fuel) k efuel v ir le rel eqv eqt
      | just (natV n) with elab fuel σ k ctx ⌈ t ⌉ in eqE
  pres σ vs ctx env prog (cSu t) (suc fuel) k efuel v ir le rel eqv eqt
      | just (natV n) | fail _ = ⊥-elim (fail≢ok eqt)
  pres σ vs ctx env prog (cSu t) (suc fuel) k efuel v ir le rel eqv eqt
      | just (natV n) | ok (mkE tm _ _ , _)
      rewrite sym (ok-inj eqt) | sym (just-inj eqv) =
      ev-su efuel prog env tm n
        (pres σ vs ctx env prog t fuel k efuel (natV n) tm (≤-pred le) rel eqS (tmOf eqE))
  pres σ vs ctx env prog (cSu t) (suc fuel) k efuel v ir le rel eqv eqt
      | just ttV = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cSu t) (suc fuel) k efuel v ir le rel eqv eqt
      | just (wordV _ _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cSu t) (suc fuel) k efuel v ir le rel eqv eqt
      | just (boolV _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cSu t) (suc fuel) k efuel v ir le rel eqv eqt
      | just (someV _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cSu t) (suc fuel) k efuel v ir le rel eqv eqt
      | just noneV = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cSu t) (suc fuel) k efuel v ir le rel eqv eqt
      | just (pairV _ _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cSu t) (suc fuel) k efuel v ir le rel eqv eqt
      | just (conV _ _ _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cSu t) (suc fuel) k efuel v ir le rel eqv eqt
      | just erasedV = ⊥-elim (nothing≢just eqv)

  pres σ vs ctx env prog (cPair a b) (suc fuel) k efuel v ir le rel eqv eqt
      with sev σ vs a in eqA
  pres σ vs ctx env prog (cPair a b) (suc fuel) k efuel v ir le rel eqv eqt
      | nothing = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cPair a b) (suc fuel) k efuel v ir le rel eqv eqt
      | just va with sev σ vs b in eqB
  pres σ vs ctx env prog (cPair a b) (suc fuel) k efuel v ir le rel eqv eqt
      | just va | nothing = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cPair a b) (suc fuel) k efuel v ir le rel eqv eqt
      | just va | just vb with elab fuel σ k ctx ⌈ a ⌉ in eqEA
  pres σ vs ctx env prog (cPair a b) (suc fuel) k efuel v ir le rel eqv eqt
      | just va | just vb | fail _ = ⊥-elim (fail≢ok eqt)
  pres σ vs ctx env prog (cPair a b) (suc fuel) k efuel v ir le rel eqv eqt
      | just va | just vb | ok (mkE ta _ _ , k1)
      with elab fuel σ k1 ctx ⌈ b ⌉ in eqEB
  pres σ vs ctx env prog (cPair a b) (suc fuel) k efuel v ir le rel eqv eqt
      | just va | just vb | ok (mkE ta _ _ , k1) | fail _ = ⊥-elim (fail≢ok eqt)
  pres σ vs ctx env prog (cPair a b) (suc fuel) k efuel v ir le rel eqv eqt
      | just va | just vb | ok (mkE ta _ _ , k1) | ok (mkE tb _ _ , _)
      rewrite sym (ok-inj eqt) | sym (just-inj eqv) =
      ev-pair efuel prog env ta tb va vb
        (pres σ vs ctx env prog a fuel k efuel va ta (sumL (≤-pred le)) rel eqA (tmOf eqEA))
        (pres σ vs ctx env prog b fuel k1 efuel vb tb (sumR (≤-pred le)) rel eqB (tmOf eqEB))

  pres σ vs ctx env prog (cLet erased a b) (suc fuel) k efuel v ir le rel eqv eqt =
    pres σ (erasedV V.∷ vs) (gone ∷ ctx) env prog b fuel k efuel v ir
      (let-body (≤-pred le)) (rGone rel) eqv eqt

  pres σ vs ctx env prog (cLet affine a b) (suc fuel) k efuel v ir le rel eqv eqt
      with sev σ vs a in eqA
  pres σ vs ctx env prog (cLet affine a b) (suc fuel) k efuel v ir le rel eqv eqt
      | nothing = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cLet affine a b) (suc fuel) k efuel v ir le rel eqv eqt
      | just va with elab fuel σ k ctx ⌈ a ⌉ in eqEA
  pres σ vs ctx env prog (cLet affine a b) (suc fuel) k efuel v ir le rel eqv eqt
      | just va | fail _ = ⊥-elim (fail≢ok eqt)
  pres σ vs ctx env prog (cLet affine a b) (suc fuel) k efuel v ir le rel eqv eqt
      | just va | ok (mkE atm _ _ , k1)
      with elab fuel σ k1 (live (fresh ctx) natL ∷ ctx) ⌈ b ⌉ in eqEB
  pres σ vs ctx env prog (cLet affine a b) (suc fuel) k efuel v ir le rel eqv eqt
      | just va | ok (mkE atm _ _ , k1) | fail _ = ⊥-elim (fail≢ok eqt)
  pres σ vs ctx env prog (cLet affine a b) (suc fuel) k efuel v ir le rel eqv eqt
      | just va | ok (mkE atm _ _ , k1) | ok (mkE btm _ _ , _)
      rewrite sym (ok-inj eqt) =
      ev-let-nat efuel prog env (fresh ctx) affineG atm btm va v
        (pres σ vs ctx env prog a fuel k efuel va atm (let-arg (≤-pred le)) rel eqA (tmOf eqEA))
        (pres σ (va V.∷ vs) (live (fresh ctx) natL ∷ ctx) ((fresh ctx , va) ∷ env)
           prog b fuel k1 efuel v btm (let-body (≤-pred le)) (rLive rel) eqv (tmOf eqEB))

  pres σ vs ctx env prog (cLet reuse a b) (suc fuel) k efuel v ir le rel eqv eqt
      with sev σ vs a in eqA
  pres σ vs ctx env prog (cLet reuse a b) (suc fuel) k efuel v ir le rel eqv eqt
      | nothing = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cLet reuse a b) (suc fuel) k efuel v ir le rel eqv eqt
      | just va with elab fuel σ k ctx ⌈ a ⌉ in eqEA
  pres σ vs ctx env prog (cLet reuse a b) (suc fuel) k efuel v ir le rel eqv eqt
      | just va | fail _ = ⊥-elim (fail≢ok eqt)
  pres σ vs ctx env prog (cLet reuse a b) (suc fuel) k efuel v ir le rel eqv eqt
      | just va | ok (mkE atm _ _ , k1)
      with elab fuel σ k1 (live (fresh ctx) natL ∷ ctx) ⌈ b ⌉ in eqEB
  pres σ vs ctx env prog (cLet reuse a b) (suc fuel) k efuel v ir le rel eqv eqt
      | just va | ok (mkE atm _ _ , k1) | fail _ = ⊥-elim (fail≢ok eqt)
  pres σ vs ctx env prog (cLet reuse a b) (suc fuel) k efuel v ir le rel eqv eqt
      | just va | ok (mkE atm _ _ , k1) | ok (mkE btm _ _ , _)
      rewrite sym (ok-inj eqt) =
      ev-let-nat efuel prog env (fresh ctx) reuseG atm btm va v
        (pres σ vs ctx env prog a fuel k efuel va atm (let-arg (≤-pred le)) rel eqA (tmOf eqEA))
        (pres σ (va V.∷ vs) (live (fresh ctx) natL ∷ ctx) ((fresh ctx , va) ∷ env)
           prog b fuel k1 efuel v btm (let-body (≤-pred le)) (rLive rel) eqv (tmOf eqEB))

  pres σ vs ctx env prog (cLetp e b) (suc fuel) k efuel v ir le rel eqv eqt
      with sev σ vs e in eqE
  pres σ vs ctx env prog (cLetp e b) (suc fuel) k efuel v ir le rel eqv eqt
      | nothing = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cLetp e b) (suc fuel) k efuel v ir le rel eqv eqt
      | just (natV _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cLetp e b) (suc fuel) k efuel v ir le rel eqv eqt
      | just ttV = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cLetp e b) (suc fuel) k efuel v ir le rel eqv eqt
      | just (wordV _ _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cLetp e b) (suc fuel) k efuel v ir le rel eqv eqt
      | just (boolV _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cLetp e b) (suc fuel) k efuel v ir le rel eqv eqt
      | just (someV _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cLetp e b) (suc fuel) k efuel v ir le rel eqv eqt
      | just noneV = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cLetp e b) (suc fuel) k efuel v ir le rel eqv eqt
      | just (conV _ _ _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cLetp e b) (suc fuel) k efuel v ir le rel eqv eqt
      | just erasedV = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cLetp e b) (suc fuel) k efuel v ir le rel eqv eqt
      | just (pairV va vb) with elab fuel σ k ctx ⌈ e ⌉ in eqEA
  pres σ vs ctx env prog (cLetp e b) (suc fuel) k efuel v ir le rel eqv eqt
      | just (pairV va vb) | fail _ = ⊥-elim (fail≢ok eqt)
  pres σ vs ctx env prog (cLetp e b) (suc fuel) k efuel v ir le rel eqv eqt
      | just (pairV va vb) | ok (mkE etm elay _ , k1)
      with elab fuel σ k1
             (live (fresh (live (fresh ctx) (proj₁ (pairHalves elay)) ∷ ctx))
                   (proj₂ (pairHalves elay))
              ∷ live (fresh ctx) (proj₁ (pairHalves elay)) ∷ ctx)
             ⌈ b ⌉ in eqEB
  pres σ vs ctx env prog (cLetp e b) (suc fuel) k efuel v ir le rel eqv eqt
      | just (pairV va vb) | ok (mkE etm elay _ , k1) | fail _ =
      ⊥-elim (fail≢ok eqt)
  pres σ vs ctx env prog (cLetp e b) (suc fuel) k efuel v ir le rel eqv eqt
      | just (pairV va vb) | ok (mkE etm elay _ , k1) | ok (mkE btm _ _ , _)
      rewrite sym (ok-inj eqt) =
      ev-letp efuel prog env (fresh ctx)
        (fresh (live (fresh ctx) (proj₁ (pairHalves elay)) ∷ ctx))
        etm btm va vb v
        (pres σ vs ctx env prog e fuel k efuel (pairV va vb) etm (sumL (≤-pred le)) rel eqE (tmOf eqEA))
        (pres σ (vb V.∷ va V.∷ vs)
           (live (fresh (live (fresh ctx) (proj₁ (pairHalves elay)) ∷ ctx))
                 (proj₂ (pairHalves elay))
            ∷ live (fresh ctx) (proj₁ (pairHalves elay)) ∷ ctx)
           ((fresh (live (fresh ctx) (proj₁ (pairHalves elay)) ∷ ctx) , vb)
             ∷ (fresh ctx , va) ∷ env)
           prog b fuel k1 efuel v btm (sumR (≤-pred le))
           (rLive (rLive rel)) eqv (tmOf eqEB))

  pres σ vs ctx env prog (cNatM e z s) (suc fuel) k efuel v ir le rel eqv eqt
      with elab fuel σ k ctx ⌈ e ⌉ in eqEe
  pres σ vs ctx env prog (cNatM e z s) (suc fuel) k efuel v ir le rel eqv eqt
      | fail _ = ⊥-elim (fail≢ok eqt)
  pres σ vs ctx env prog (cNatM e z s) (suc fuel) k efuel v ir le rel eqv eqt
      | ok (mkE etm elay _ , k1) with elab fuel σ k1 ctx ⌈ z ⌉ in eqEz
  pres σ vs ctx env prog (cNatM e z s) (suc fuel) k efuel v ir le rel eqv eqt
      | ok (mkE etm elay _ , k1) | fail _ = ⊥-elim (fail≢ok eqt)
  pres σ vs ctx env prog (cNatM e z s) (suc fuel) k efuel v ir le rel eqv eqt
      | ok (mkE etm elay _ , k1) | ok (mkE ztm _ _ , k2)
      with elab fuel σ k2 (live (fresh ctx) natL ∷ ctx) ⌈ s ⌉ in eqEs
  pres σ vs ctx env prog (cNatM e z s) (suc fuel) k efuel v ir le rel eqv eqt
      | ok (mkE etm elay _ , k1) | ok (mkE ztm _ _ , k2) | fail _ =
      ⊥-elim (fail≢ok eqt)
  pres σ vs ctx env prog (cNatM e z s) (suc fuel) k efuel v ir le rel eqv eqt
      | ok (mkE etm elay _ , k1) | ok (mkE ztm _ _ , k2) | ok (mkE stm _ _ , _)
      rewrite sym (ok-inj eqt)
      with sev σ vs e in eqS
  pres σ vs ctx env prog (cNatM e z s) (suc fuel) k efuel v ir le rel eqv eqt
      | ok (mkE etm elay _ , k1) | ok (mkE ztm _ _ , k2) | ok (mkE stm _ _ , _)
      | nothing = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cNatM e z s) (suc fuel) k efuel v ir le rel eqv eqt
      | ok (mkE etm elay _ , k1) | ok (mkE ztm _ _ , k2) | ok (mkE stm _ _ , _)
      | just (natV zero) =
      ev-zero efuel prog env etm ztm stm (fresh ctx) v
        (pres σ vs ctx env prog e fuel k efuel (natV 0) etm
           (e4 {a = size ⌈ e ⌉} {b = 1} {c = size ⌈ z ⌉} {d = size ⌈ s ⌉} (≤-pred le))
           rel eqS (tmOf eqEe))
        (pres σ vs ctx env prog z fuel k1 efuel v ztm
           (z4 {a = size ⌈ e ⌉} {b = 1} {c = size ⌈ z ⌉} {d = size ⌈ s ⌉} (≤-pred le))
           rel eqv (tmOf eqEz))
  pres σ vs ctx env prog (cNatM e z s) (suc fuel) k efuel v ir le rel eqv eqt
      | ok (mkE etm elay _ , k1) | ok (mkE ztm _ _ , k2) | ok (mkE stm _ _ , _)
      | just (natV (suc n)) =
      ev-suc efuel prog env etm ztm stm (fresh ctx) n v
        (pres σ vs ctx env prog e fuel k efuel (natV (suc n)) etm
           (e4 {a = size ⌈ e ⌉} {b = 1} {c = size ⌈ z ⌉} {d = size ⌈ s ⌉} (≤-pred le))
           rel eqS (tmOf eqEe))
        (pres σ (natV n V.∷ vs) (live (fresh ctx) natL ∷ ctx)
           ((fresh ctx , natV n) ∷ env) prog s fuel k2 efuel v stm
           (s4 {a = size ⌈ e ⌉} {b = 1} {c = size ⌈ z ⌉} {d = size ⌈ s ⌉} (≤-pred le))
           (rLive rel) eqv (tmOf eqEs))
  pres σ vs ctx env prog (cNatM e z s) (suc fuel) k efuel v ir le rel eqv eqt
      | ok (mkE etm elay _ , k1) | ok (mkE ztm _ _ , k2) | ok (mkE stm _ _ , _)
      | just ttV = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cNatM e z s) (suc fuel) k efuel v ir le rel eqv eqt
      | ok (mkE etm elay _ , k1) | ok (mkE ztm _ _ , k2) | ok (mkE stm _ _ , _)
      | just (wordV _ _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cNatM e z s) (suc fuel) k efuel v ir le rel eqv eqt
      | ok (mkE etm elay _ , k1) | ok (mkE ztm _ _ , k2) | ok (mkE stm _ _ , _)
      | just (boolV _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cNatM e z s) (suc fuel) k efuel v ir le rel eqv eqt
      | ok (mkE etm elay _ , k1) | ok (mkE ztm _ _ , k2) | ok (mkE stm _ _ , _)
      | just (someV _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cNatM e z s) (suc fuel) k efuel v ir le rel eqv eqt
      | ok (mkE etm elay _ , k1) | ok (mkE ztm _ _ , k2) | ok (mkE stm _ _ , _)
      | just noneV = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cNatM e z s) (suc fuel) k efuel v ir le rel eqv eqt
      | ok (mkE etm elay _ , k1) | ok (mkE ztm _ _ , k2) | ok (mkE stm _ _ , _)
      | just (pairV _ _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cNatM e z s) (suc fuel) k efuel v ir le rel eqv eqt
      | ok (mkE etm elay _ , k1) | ok (mkE ztm _ _ , k2) | ok (mkE stm _ _ , _)
      | just (conV _ _ _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cNatM e z s) (suc fuel) k efuel v ir le rel eqv eqt
      | ok (mkE etm elay _ , k1) | ok (mkE ztm _ _ , k2) | ok (mkE stm _ _ , _)
      | just erasedV = ⊥-elim (nothing≢just eqv)

  pres σ vs ctx env prog (cUnitM e u) (suc fuel) k efuel v ir le rel eqv eqt
      with elab fuel σ k ctx ⌈ e ⌉ in eqEe
  pres σ vs ctx env prog (cUnitM e u) (suc fuel) k efuel v ir le rel eqv eqt
      | fail _ = ⊥-elim (fail≢ok eqt)
  pres σ vs ctx env prog (cUnitM e u) (suc fuel) k efuel v ir le rel eqv eqt
      | ok (mkE etm _ _ , k1) with elab fuel σ k1 ctx ⌈ u ⌉ in eqEu
  pres σ vs ctx env prog (cUnitM e u) (suc fuel) k efuel v ir le rel eqv eqt
      | ok (mkE etm _ _ , k1) | fail _ = ⊥-elim (fail≢ok eqt)
  pres σ vs ctx env prog (cUnitM e u) (suc fuel) k efuel v ir le rel eqv eqt
      | ok (mkE etm _ _ , k1) | ok (mkE utm _ _ , _)
      rewrite sym (ok-inj eqt) with sev σ vs e in eqS
  pres σ vs ctx env prog (cUnitM e u) (suc fuel) k efuel v ir le rel eqv eqt
      | ok (mkE etm _ _ , k1) | ok (mkE utm _ _ , _) | nothing =
      ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cUnitM e u) (suc fuel) k efuel v ir le rel eqv eqt
      | ok (mkE etm _ _ , k1) | ok (mkE utm _ _ , _) | just val =
      ev-let-unit efuel prog env (fresh ctx) affineG etm utm val v
        (pres σ vs ctx env prog e fuel k efuel val etm
           (a3 {a = size ⌈ e ⌉} {b = 1} {c = size ⌈ u ⌉} (≤-pred le)) rel eqS (tmOf eqEe))
        (pres σ vs ctx ((fresh ctx , val) ∷ env) prog u fuel k1 efuel v utm
           (c3 {a = size ⌈ e ⌉} {b = 1} {c = size ⌈ u ⌉} (≤-pred le))
           (rSkip (fresh-out ctx) rel) eqv (tmOf eqEu))

  pres σ vs ctx env prog (cCtor di ci) (suc fuel) k efuel v ir _ rel eqv eqt
      with finishCtor noChild σ di ci ([] {A = SArg 1}) 0 in eqF
  pres σ vs ctx env prog (cCtor di ci) (suc fuel) k efuel v ir _ rel eqv eqt
      | fail _ = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cCtor di ci) (suc fuel) k efuel v ir _ rel eqv eqt
      | ok (mkE (Con d c []) _ _ , _)
      rewrite sym (ok-inj (trans (sym (tmOf eqF))
             (trans (sym (ctor-terms {n = 1}
                (λ u c' k' → elab fuel σ k' c' u) noChild σ di ci k 0)) eqt)))
        | sym (just-inj eqv) = refl
  pres σ vs ctx env prog (cCtor di ci) (suc fuel) k efuel v ir _ rel eqv eqt
      | ok (mkE (Con _ _ (_ ∷ _)) _ _ , _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cCtor di ci) (suc fuel) k efuel v ir _ rel eqv eqt
      | ok (mkE (Var _) _ _ , _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cCtor di ci) (suc fuel) k efuel v ir _ rel eqv eqt
      | ok (mkE (Let _ _ _ _ _) _ _ , _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cCtor di ci) (suc fuel) k efuel v ir _ rel eqv eqt
      | ok (mkE (Call _ _) _ _ , _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cCtor di ci) (suc fuel) k efuel v ir _ rel eqv eqt
      | ok (mkE (Match _ _) _ _ , _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cCtor di ci) (suc fuel) k efuel v ir _ rel eqv eqt
      | ok (mkE Ze _ _ , _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cCtor di ci) (suc fuel) k efuel v ir _ rel eqv eqt
      | ok (mkE (Su _) _ _ , _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cCtor di ci) (suc fuel) k efuel v ir _ rel eqv eqt
      | ok (mkE Tt _ _ , _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cCtor di ci) (suc fuel) k efuel v ir _ rel eqv eqt
      | ok (mkE (Pair _ _) _ _ , _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cCtor di ci) (suc fuel) k efuel v ir _ rel eqv eqt
      | ok (mkE (Letp _ _ _ _) _ _ , _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cCtor di ci) (suc fuel) k efuel v ir _ rel eqv eqt
      | ok (mkE (Uncons _) _ _ , _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cCtor di ci) (suc fuel) k efuel v ir _ rel eqv eqt
      | ok (mkE Abort _ _ , _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cCtor di ci) (suc fuel) k efuel v ir _ rel eqv eqt
      | ok (mkE (Stream _ _ _) _ _ , _) = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cCtor di ci) (suc fuel) k efuel v ir _ rel eqv eqt
      | ok (mkE (Wrd _ _ _) _ _ , _) = ⊥-elim (nothing≢just eqv)

  pres σ vs ctx env prog (cWord op ts) (suc fuel) k efuel v ir le rel eqv eqt
      with sevAll σ vs ts in eqS
  pres σ vs ctx env prog (cWord op ts) (suc fuel) k efuel v ir le rel eqv eqt
      | nothing = ⊥-elim (nothing≢just eqv)
  pres σ vs ctx env prog (cWord op ts) (suc fuel) k efuel v ir le rel eqv eqt
      | just ws
      with wordArgs (λ u c' k' → elab fuel σ k' c' u) ctx (coresTm ts) k in eqW
  pres σ vs ctx env prog (cWord op ts) (suc fuel) k efuel v ir le rel eqv eqt
      | just ws | fail _ = ⊥-elim (fail≢ok eqt)
  pres σ vs ctx env prog (cWord op ts) (suc fuel) k efuel v ir le rel eqv eqt
      | just ws | ok (tms , lays , ss , k1) with wordImage op tms lays in eqI
  pres σ vs ctx env prog (cWord op ts) (suc fuel) k efuel v ir le rel eqv eqt
      | just ws | ok (tms , lays , ss , k1) | fail _ = ⊥-elim (fail≢ok eqt)
  pres σ vs ctx env prog (cWord op ts) (suc fuel) k efuel v ir le rel eqv eqt
      | just ws | ok (tms , lays , ss , k1) | ok (tm , lay)
      with image-wrd op tms lays tm lay eqI
  pres σ vs ctx env prog (cWord op ts) (suc fuel) k efuel v ir le rel eqv eqt
      | just ws | ok (tms , lays , ss , k1) | ok (tm , lay) | w , eqtm
      rewrite eqtm | sym (ok-inj eqt) =
      ev-wrd efuel prog env w op tms ws v
        (presArgs σ vs ctx env prog ts fuel k efuel ws tms lays ss k1 (≤-pred le) rel eqS eqW)
        eqv

  presArgs : ∀ {n} (σ : Sig) (vs : Vec Val n) (ctx : ICtx) (env : Env)
             (prog : List Fun)
             (ts : List (Core n)) (fuel k efuel : ℕ) (ws : List Val)
             (tms : List Term) (lays : List Layout) (ss : List Fun) (k1 : ℕ) →
    sumSize (coresTm ts) ≤ fuel →
    Rel vs ctx env →
    sevAll σ vs ts ≡ just ws →
    wordArgs (λ u c k' → elab fuel σ k' c u) ctx (coresTm ts) k
      ≡ ok (tms , lays , ss , k1) →
    evList efuel prog env tms ≡ just ws
  presArgs σ vs ctx env prog [] fuel k efuel ws tms lays ss k1 _ rel eqS eqW
    rewrite sym (,proj₁ (ok-inj eqW)) | sym (just-inj eqS) = refl
  presArgs σ vs ctx env prog (t ∷ ts) fuel k efuel ws tms lays ss k1 le rel eqS eqW
      with sev σ vs t in eqT
  presArgs σ vs ctx env prog (t ∷ ts) fuel k efuel ws tms lays ss k1 le rel eqS eqW
      | nothing = ⊥-elim (nothing≢just eqS)
  presArgs σ vs ctx env prog (t ∷ ts) fuel k efuel ws tms lays ss k1 le rel eqS eqW
      | just v with sevAll σ vs ts in eqR
  presArgs σ vs ctx env prog (t ∷ ts) fuel k efuel ws tms lays ss k1 le rel eqS eqW
      | just v | nothing = ⊥-elim (nothing≢just eqS)
  presArgs σ vs ctx env prog (t ∷ ts) fuel k efuel ws tms lays ss k1 le rel eqS eqW
      | just v | just ws' with elab fuel σ k ctx ⌈ t ⌉ in eqE
  presArgs σ vs ctx env prog (t ∷ ts) fuel k efuel ws tms lays ss k1 le rel eqS eqW
      | just v | just ws' | fail _ = ⊥-elim (fail≢ok eqW)
  presArgs σ vs ctx env prog (t ∷ ts) fuel k efuel ws tms lays ss k1 le rel eqS eqW
      | just v | just ws' | ok (mkE tm _ _ , k')
      with wordArgs (λ u c k'' → elab fuel σ k'' c u) ctx (coresTm ts) k' in eqTail
  presArgs σ vs ctx env prog (t ∷ ts) fuel k efuel ws tms lays ss k1 le rel eqS eqW
      | just v | just ws' | ok (mkE tm _ _ , k') | fail _ = ⊥-elim (fail≢ok eqW)
  presArgs σ vs ctx env prog (t ∷ ts) fuel k efuel ws tms lays ss k1 le rel eqS eqW
      | just v | just ws' | ok (mkE tm _ _ , k')
      | ok (tms' , lays' , ss' , k2)
      rewrite sym (,proj₁ (ok-inj eqW)) | sym (just-inj eqS) =
      ev-list-cons efuel prog env tm tms' v ws'
        (pres σ vs ctx env prog t fuel k efuel v tm (sumL le) rel eqT (tmOf eqE))
        (presArgs σ vs ctx env prog ts fuel k' efuel ws' tms' lays' ss' k2
           (sumR le) rel eqR eqTail)

toIR-preserves : ∀ {n} (σ : Sig) (vs : Vec Val n) (ctx : ICtx) (env : Env)
                 (t : Core n) (k efuel : ℕ) (v : Val) (ir : Term) →
  Rel vs ctx env →
  sev σ vs t ≡ just v →
  termOf (elaborate σ k ctx ⌈ t ⌉) ≡ ok ir →
  ev efuel [] env ir ≡ just v
toIR-preserves σ vs ctx env t k efuel v ir rel eqv eqt =
  pres σ vs ctx env [] t (size ⌈ t ⌉) k efuel v ir ≤-refl rel eqv eqt

-- Closed terms are the empty environment.
toIR-closed : ∀ (σ : Sig) (t : Core 0) (k efuel : ℕ) (v : Val) (ir : Term) →
  sev σ V.[] t ≡ just v →
  termOf (elaborate σ k [] ⌈ t ⌉) ≡ ok ir →
  ev efuel [] [] ir ≡ just v
toIR-closed σ t k efuel v ir = toIR-preserves σ V.[] [] [] t k efuel v ir r[]
