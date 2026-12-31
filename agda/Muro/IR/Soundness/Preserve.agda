------------------------------------------------------------------------
-- Elaboration soundness for constructor fields, data matches, and
-- run calls.
--
-- `FTm` is the fragment in `Muro.IR.Soundness.Run`. This file proves
-- that evaluating it and evaluating its elaboration agree.
--
-- `Sev` is the big-step derivation. It covers a `Core` term, a `ctor`
-- applied to live fields and erased fields, an `mData` match whose
-- motive is `var zero` (`svMatch`), and a `def` of a `run` applied to
-- live arguments and erased arguments whose body is again in the
-- fragment. A `spec` or `evidence` definition is not a call target:
-- `svCall` asks `Def.dmode ≡ run`. Elaboration of a non-run is the
-- refusal `finishDef-not-run`.
--
-- `toIR-runs` : if `Sev` returns v, elaboration returns `ok ir`, and
-- the derivation's call depth is at most the fuel of `ev`, then `ev`
-- returns v. Fuel is spent only by `ev` on `Call`, after the
-- arguments. A call derivation has depth at least one. The callee
-- body's elaboration is a hypothesis of `svCall`.
--
-- A constructor value stored by either evaluator lists only the live
-- fields, so the result is `≡ just v`. `ctor-payload` is the preimage
-- that keeps `erasedV` in the erased slots. An erased field is
-- `Let x erasedL affineG Ze`.
--
-- `envs-agree` : the environment `Rel` builds (last field at the head)
-- and the environment the evaluator builds (live names first, then
-- erased `Let`s outside-in) agree on lookup when the field names are
-- unique.
--
-- Closed examples, each an instance of `toIR-runs-closed`. `opt-pres`
-- : `Opt.some` carries a live field and an erased field, and the match
-- returns `natV 0`. `w-pres` : indexed `W`, erased field first, and
-- the match returns `natV 1`. `use-pres` : `use` drops an erased
-- argument and calls `id`. `ev` at fuel 2 returns `natV 0`.
--
-- Out of this fragment, by constructor. The source exclusions of
-- `Muro.IR.Soundness` still apply, except `def` of a `run` whose body
-- is an `FTm`, `ctor` with fields, and `mData` whose motive is
-- `var zero` with one tower arm per constructor. Also out: a motive
-- other than `var zero`, a `lam` that is not a let the pure fragment
-- elaborates and not a tower arm, streams, `Uncons`, `Abort` as a
-- result, loops, `bfold`, Share, Loop, ANF, Rep, closures (`Lam`,
-- `Appv`), session and protocol IR, backends, linear endpoint
-- consumption, body or sha256 stability, the checker proof, meetings,
-- and temporal proofs. This file does not claim verified compilation.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.IR.Soundness.Preserve where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.List.Base using (List; []; _∷_; _++_; reverse; length)
open import Data.List.Properties using (++-assoc; ++-identityʳ; reverse-involutive; unfold-reverse; ∷-injectiveˡ)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; _⊔_; _≡ᵇ_; s≤s; z≤n)
open import Data.Nat.Properties
  using (≤-refl; ≤-trans; <-trans; <-≤-trans; m≤m+n; m≤n+m; m≤n⇒m≤1+n; m≤m⊔n; m≤n⊔m)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.String.Base using (String; toList)
open import Agda.Builtin.Char using (Char)
open import Data.String.Properties using (_≟_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec)
import Data.Vec.Base as V
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import Muro.Base
open import Muro.Syntax
open import Muro.Env
open import Muro.IR
open import Muro.IR.Soundness
open import Muro.IR.Soundness.Run
open import Muro.IR.Soundness.Match

------------------------------------------------------------------------
-- Two environments that bind the same distinct names agree on lookup.
-- A match builds one order (last field at the head). The evaluator
-- builds the other (live names first, then erased `Let`s outside-in).
-- A lemma about `≟` returns a propositional equality. The caller is
-- not left inside a `with` on that test.
------------------------------------------------------------------------

occS : String → List String → Set
occS _ [] = ⊥
occS x (y ∷ ys) = x ≡ y ⊎ occS x ys

data AllDiff : List String → Set where
  ad[] : AllDiff []
  ad∷  : ∀ {x xs} → (occS x xs → ⊥) → AllDiff xs → AllDiff (x ∷ xs)

namesF : List Fld → List String
namesF [] = []
namesF ((x , _ , _ , _) ∷ fs) = x ∷ namesF fs

look : List (String × Val) → String → Maybe Val
look [] _ = nothing
look ((y , v) ∷ ys) x with x ≟ y
... | yes _ = just v
... | no  _ = look ys x

look-hit : ∀ y v ys x → x ≡ y → look ((y , v) ∷ ys) x ≡ just v
look-hit y v ys x eq with x ≟ y
... | yes _ = refl
... | no ¬eq = ⊥-elim (¬eq eq)

look-skip : ∀ y v ys x → x ≢ y → look ((y , v) ∷ ys) x ≡ look ys x
look-skip y v ys x ¬eq with x ≟ y
... | yes eq = ⊥-elim (¬eq eq)
... | no _ = refl

orM : Maybe Val → Maybe Val → Maybe Val
orM (just v) _ = just v
orM nothing m = m

look-env : List (String × Val) → Env → String → Maybe Val
look-env bs e x = orM (look bs x) (elook e x)

push : List (String × Val) → Env → Env
push [] e = e
push ((y , v) ∷ ys) e = (y , v) ∷ push ys e

elook-push : ∀ bs e x → elook (push bs e) x ≡ look-env bs e x
elook-push [] e x = refl
elook-push ((y , v) ∷ bs) e x = go (x ≟ y)
  where
  go : Dec (x ≡ y) → elook ((y , v) ∷ push bs e) x ≡ orM (look ((y , v) ∷ bs) x) (elook e x)
  go (yes eq) =
    trans (hit-eq {y = y} {x = x} {v = v} {e = push bs e} (sym eq))
          (sym (cong (λ w → orM w (elook e x)) (look-hit y v bs x eq)))
  go (no ¬eq) =
    trans (elook-skip {x = x} {y = y} {v = v} {e = push bs e} ¬eq)
      (trans (elook-push bs e x)
             (sym (cong (λ w → orM w (elook e x)) (look-skip y v bs x ¬eq))))

look-swap : ∀ x vx y vy bs z → x ≢ y →
  look ((x , vx) ∷ (y , vy) ∷ bs) z ≡ look ((y , vy) ∷ (x , vx) ∷ bs) z
look-swap x vx y vy bs z neq = go (z ≟ x) (z ≟ y)
  where
  go : Dec (z ≡ x) → Dec (z ≡ y) →
       look ((x , vx) ∷ (y , vy) ∷ bs) z ≡ look ((y , vy) ∷ (x , vx) ∷ bs) z
  go (yes zx) (yes zy) = ⊥-elim (neq (trans (sym zx) zy))
  go (yes zx) (no ¬zy) =
    trans (look-hit x vx ((y , vy) ∷ bs) z zx)
      (trans (sym (look-hit x vx bs z zx))
             (sym (look-skip y vy ((x , vx) ∷ bs) z ¬zy)))
  go (no ¬zx) (yes zy) =
    trans (look-skip x vx ((y , vy) ∷ bs) z ¬zx)
      (trans (look-hit y vy bs z zy)
             (sym (look-hit y vy ((x , vx) ∷ bs) z zy)))
  go (no ¬zx) (no ¬zy) =
    trans (look-skip x vx ((y , vy) ∷ bs) z ¬zx)
      (trans (look-skip y vy bs z ¬zy)
        (trans (sym (look-skip x vx bs z ¬zx))
               (sym (look-skip y vy ((x , vx) ∷ bs) z ¬zy))))

occP : String → List (String × Val) → Set
occP x [] = ⊥
occP x ((y , _) ∷ ys) = x ≡ y ⊎ occP x ys

look-bump : ∀ y v pre post z → (occP y pre → ⊥) →
  look (pre ++ (y , v) ∷ post) z ≡ look ((y , v) ∷ pre ++ post) z
look-bump y v [] post z fr = refl
look-bump y v ((x , vx) ∷ pre) post z fr = go (z ≟ x) (z ≟ y)
  where
  ih = look-bump y v pre post z (λ o → fr (inj₂ o))
  neq : x ≢ y
  neq eq = fr (inj₁ (sym eq))
  go : Dec (z ≡ x) → Dec (z ≡ y) →
       look ((x , vx) ∷ pre ++ (y , v) ∷ post) z
         ≡ look ((y , v) ∷ (x , vx) ∷ pre ++ post) z
  go (yes zx) (yes zy) = ⊥-elim (neq (trans (sym zx) zy))
  go (yes zx) (no ¬zy) =
    trans (look-hit x vx (pre ++ (y , v) ∷ post) z zx)
      (trans (sym (look-hit x vx (pre ++ post) z zx))
             (sym (look-skip y v ((x , vx) ∷ pre ++ post) z ¬zy)))
  go (no ¬zx) (yes zy) =
    trans (look-skip x vx (pre ++ (y , v) ∷ post) z ¬zx)
      (trans ih
        (trans (look-hit y v (pre ++ post) z zy)
               (sym (look-hit y v ((x , vx) ∷ pre ++ post) z zy))))
  go (no ¬zx) (no ¬zy) =
    trans (look-skip x vx (pre ++ (y , v) ∷ post) z ¬zx)
      (trans ih
        (trans (look-skip y v (pre ++ post) z ¬zy)
          (trans (sym (look-skip x vx (pre ++ post) z ¬zx))
                 (sym (look-skip y v ((x , vx) ∷ pre ++ post) z ¬zy)))))

look-cons-eq : ∀ x v as bs z → look as z ≡ look bs z →
  look ((x , v) ∷ as) z ≡ look ((x , v) ∷ bs) z
look-cons-eq x v as bs z eq = go (z ≟ x)
  where
  go : Dec (z ≡ x) → look ((x , v) ∷ as) z ≡ look ((x , v) ∷ bs) z
  go (yes zx) =
    trans (look-hit x v as z zx) (sym (look-hit x v bs z zx))
  go (no ¬zx) =
    trans (look-skip x v as z ¬zx)
      (trans eq (sym (look-skip x v bs z ¬zx)))

look-end : ∀ bs x v z → (occP x bs → ⊥) →
  look (bs ++ ((x , v) ∷ [])) z ≡ look ((x , v) ∷ bs) z
look-end bs x v z fr =
  trans (look-bump x v bs [] z fr)
        (cong (λ ys → look ((x , v) ∷ ys) z) (++-identityʳ bs))

goneBs : List Fld → List (String × Val)
goneBs [] = []
goneBs ((x , v , _ , goneK) ∷ fs) = goneBs fs ++ ((x , v) ∷ [])
goneBs ((_ , _ , _ , liveK) ∷ fs) = goneBs fs

liveBs : List Fld → List (String × Val)
liveBs [] = []
liveBs ((x , v , _ , liveK) ∷ fs) = liveBs fs ++ ((x , v) ∷ [])
liveBs ((_ , _ , _ , goneK) ∷ fs) = liveBs fs

actBs : List Fld → List (String × Val)
actBs fs = goneBs fs ++ liveBs fs

stdBs : List Fld → List (String × Val)
stdBs [] = []
stdBs ((x , v , _ , _) ∷ fs) = stdBs fs ++ ((x , v) ∷ [])

occ-++ : ∀ x as bs → occP x (as ++ bs) → occP x as ⊎ occP x bs
occ-++ x [] bs o = inj₂ o
occ-++ x ((y , v) ∷ as) bs (inj₁ eq) = inj₁ (inj₁ eq)
occ-++ x ((y , v) ∷ as) bs (inj₂ o) with occ-++ x as bs o
... | inj₁ p = inj₁ (inj₂ p)
... | inj₂ p = inj₂ p

occ-++ˡ : ∀ x as bs → occP x as → occP x (as ++ bs)
occ-++ˡ _ [] _ ()
occ-++ˡ x ((y , _) ∷ as) bs (inj₁ eq) = inj₁ eq
occ-++ˡ x ((y , _) ∷ as) bs (inj₂ o) = inj₂ (occ-++ˡ x as bs o)

gone-occ : ∀ fs x → occP x (goneBs fs) → occS x (namesF fs)
gone-occ [] _ ()
gone-occ ((y , _ , _ , goneK) ∷ fs) x o with occ-++ x (goneBs fs) ((y , _) ∷ []) o
... | inj₁ p = inj₂ (gone-occ fs x p)
... | inj₂ (inj₁ eq) = inj₁ eq
... | inj₂ (inj₂ ())
gone-occ ((_ , _ , _ , liveK) ∷ fs) x o = inj₂ (gone-occ fs x o)

live-occ : ∀ fs x → occP x (liveBs fs) → occS x (namesF fs)
live-occ [] _ ()
live-occ ((y , _ , _ , liveK) ∷ fs) x o with occ-++ x (liveBs fs) ((y , _) ∷ []) o
... | inj₁ p = inj₂ (live-occ fs x p)
... | inj₂ (inj₁ eq) = inj₁ eq
... | inj₂ (inj₂ ())
live-occ ((_ , _ , _ , goneK) ∷ fs) x o = inj₂ (live-occ fs x o)

std-occ : ∀ fs x → occP x (stdBs fs) → occS x (namesF fs)
std-occ [] _ ()
std-occ ((y , _ , _ , _) ∷ fs) x o with occ-++ x (stdBs fs) ((y , _) ∷ []) o
... | inj₁ p = inj₂ (std-occ fs x p)
... | inj₂ (inj₁ eq) = inj₁ eq
... | inj₂ (inj₂ ())

not-gone : ∀ {fs x} → (occS x (namesF fs) → ⊥) → occP x (goneBs fs) → ⊥
not-gone fr o = fr (gone-occ _ _ o)

not-live : ∀ {fs x} → (occS x (namesF fs) → ⊥) → occP x (liveBs fs) → ⊥
not-live fr o = fr (live-occ _ _ o)

not-std : ∀ {fs x} → (occS x (namesF fs) → ⊥) → occP x (stdBs fs) → ⊥
not-std fr o = fr (std-occ _ _ o)

not-act : ∀ {fs x} → (occS x (namesF fs) → ⊥) → occP x (actBs fs) → ⊥
not-act {fs} fr o with occ-++ _ (goneBs fs) (liveBs fs) o
... | inj₁ p = fr (gone-occ fs _ p)
... | inj₂ p = fr (live-occ fs _ p)

look-snoc : ∀ as bs x v z →
  look as z ≡ look bs z →
  (occP x as → ⊥) → (occP x bs → ⊥) →
  look (as ++ ((x , v) ∷ [])) z ≡ look (bs ++ ((x , v) ∷ [])) z
look-snoc as bs x v z eq fa fb
  rewrite look-end as x v z fa | look-end bs x v z fb =
  look-cons-eq x v as bs z eq

binds-agree : ∀ fs z → AllDiff (namesF fs) →
  look (actBs fs) z ≡ look (stdBs fs) z
binds-agree [] z ad[] = refl
binds-agree ((x , v , _ , goneK) ∷ fs) z (ad∷ fr ad)
  rewrite ++-assoc (goneBs fs) ((x , v) ∷ []) (liveBs fs)
  | look-bump x v (goneBs fs) (liveBs fs) z (not-gone fr)
  | look-cons-eq x v (goneBs fs ++ liveBs fs) (stdBs fs) z (binds-agree fs z ad)
  | sym (look-end (stdBs fs) x v z (not-std fr)) = refl
binds-agree ((x , v , _ , liveK) ∷ fs) z (ad∷ fr ad)
  rewrite sym (++-assoc (goneBs fs) (liveBs fs) ((x , v) ∷ [])) =
  look-snoc (actBs fs) (stdBs fs) x v z (binds-agree fs z ad) (not-act fr) (not-std fr)

envs-agree : ∀ fs e → AllDiff (namesF fs) →
  Agree (push (actBs fs) e) (push (stdBs fs) e)
envs-agree fs e ad x
  rewrite elook-push (actBs fs) e x | elook-push (stdBs fs) e x =
  cong (λ w → orM w (elook e x)) (binds-agree fs x ad)

------------------------------------------------------------------------
-- Field order. `ixName` of 0, 1, 2, … are distinct. A `Fill` names
-- fields that way, so the two environments agree on lookup.
-- `bindLive` binds the live names. `wrapBody` then binds each erased
-- name with `Let x erasedL`, which is `erasedV`.
------------------------------------------------------------------------

data IxN : ℕ → List Fld → Set where
  ix[] : ∀ {k} → IxN k []
  ix∷  : ∀ {k v lay kd fs} → IxN (suc k) fs →
         IxN k ((ixName k , v , lay , kd) ∷ fs)

<-s≤s : ∀ {m n} → m < n → m < suc n
<-s≤s {n = n} m<n = ≤-trans m<n (m≤n⇒m≤1+n {m = n} ≤-refl)

ix-bad : ∀ {k m fs x} → IxN k fs → occS x (namesF fs) → m < k → x ≡ ixName m → ⊥
ix-bad ix[] () _ _
ix-bad (ix∷ {k} ix) (inj₁ eq) m< eqx = ≢-ix m< (trans (sym eq) eqx)
ix-bad (ix∷ ix) (inj₂ o) m< eqx = ix-bad ix o (<-s≤s m<) eqx

ix-ad : ∀ {k fs} → IxN k fs → AllDiff (namesF fs)
ix-ad ix[] = ad[]
ix-ad (ix∷ {k} ix) = ad∷ (λ o → ix-bad ix o ≤-refl refl) (ix-ad ix)

fill-ix : ∀ {σ : Sig} {ctx : ICtx} {ℓ n k m : ℕ} {ty : Tm ℓ} {tw : Tower n k}
    {ws : List Wrap} {ctxB : ICtx} {bt : FTm m} {lives : List Val} {fs : List Fld}
    {w : Walk σ ctx ty tw ws ctxB bt} →
    Fill w lives fs → IxN (length ctx) fs
fill-ix fTop = ix[]
fill-ix (fGone fl) = ix∷ (fill-ix fl)
fill-ix (fLive fl) = ix∷ (fill-ix fl)

names-diff : ∀ {σ : Sig} {ctx : ICtx} {ℓ n k m : ℕ} {ty : Tm ℓ} {tw : Tower n k}
    {ws : List Wrap} {ctxB : ICtx} {bt : FTm m} {lives : List Val} {fs : List Fld}
    {w : Walk σ ctx ty tw ws ctxB bt} →
    Fill w lives fs → AllDiff (namesF fs)
names-diff fl = ix-ad (fill-ix fl)

data GoneV : List Fld → Set where
  gv[] : GoneV []
  gvL  : ∀ {x v lay fs} → GoneV fs → GoneV ((x , v , lay , liveK) ∷ fs)
  gvG  : ∀ {x lay fs} → GoneV fs → GoneV ((x , erasedV , lay , goneK) ∷ fs)

fill-gv : ∀ {σ : Sig} {ctx : ICtx} {ℓ n k m : ℕ} {ty : Tm ℓ} {tw : Tower n k}
    {ws : List Wrap} {ctxB : ICtx} {bt : FTm m} {lives : List Val} {fs : List Fld}
    {w : Walk σ ctx ty tw ws ctxB bt} →
    Fill w lives fs → GoneV fs
fill-gv fTop = gv[]
fill-gv (fGone fl) = gvG (fill-gv fl)
fill-gv (fLive fl) = gvL (fill-gv fl)

push-snoc : ∀ bs x v e →
  push (bs ++ ((x , v) ∷ [])) e ≡ push bs ((x , v) ∷ e)
push-snoc [] x v e = refl
push-snoc ((y , vy) ∷ bs) x v e = cong ((y , vy) ∷_) (push-snoc bs x v e)

push-++ : ∀ as bs e → push (as ++ bs) e ≡ push as (push bs e)
push-++ [] bs e = refl
push-++ ((y , vy) ∷ as) bs e = cong ((y , vy) ∷_) (push-++ as bs e)

bindLive : Env → List Fld → Env
bindLive e [] = e
bindLive e ((x , v , _ , liveK) ∷ fs) = bindLive ((x , v) ∷ e) fs
bindLive e ((_ , _ , _ , goneK) ∷ fs) = bindLive e fs

bind-live : ∀ e fs → bindLive e fs ≡ push (liveBs fs) e
bind-live e [] = refl
bind-live e ((x , v , _ , liveK) ∷ fs) =
  trans (bind-live ((x , v) ∷ e) fs) (sym (push-snoc (liveBs fs) x v e))
bind-live e ((_ , _ , _ , goneK) ∷ fs) = bind-live e fs

wrapsOf : List Fld → List Wrap
wrapsOf [] = []
wrapsOf ((x , _ , _ , liveK) ∷ fs) = wLive x ∷ wrapsOf fs
wrapsOf ((x , _ , _ , goneK) ∷ fs) = wGone x ∷ wrapsOf fs

wrapBody : List Wrap → Term → Term
wrapBody [] tm = tm
wrapBody (wLive _ ∷ ws) tm = wrapBody ws tm
wrapBody (wGone x ∷ ws) tm = Let x erasedL affineG Ze (wrapBody ws tm)

wrapNames : List Wrap → List String
wrapNames [] = []
wrapNames (wLive x ∷ ws) = x ∷ wrapNames ws
wrapNames (wGone _ ∷ ws) = wrapNames ws

wrap-eq : ∀ ws tm → wrapTerm ws tm ≡ (wrapNames ws , wrapBody ws tm)
wrap-eq [] tm = refl
wrap-eq (wLive x ∷ ws) tm rewrite wrap-eq ws tm = refl
wrap-eq (wGone x ∷ ws) tm rewrite wrap-eq ws tm = refl

wraps-of : ∀ {σ : Sig} {ctx : ICtx} {ℓ n k m : ℕ} {ty : Tm ℓ} {tw : Tower n k}
    {ws : List Wrap} {ctxB : ICtx} {bt : FTm m} {lives : List Val} {fs : List Fld}
    {w : Walk σ ctx ty tw ws ctxB bt} →
    Fill w lives fs → ws ≡ wrapsOf fs
wraps-of fTop = refl
wraps-of (fGone {ctx = ctx} fl) = cong (wGone (fresh ctx) ∷_) (wraps-of fl)
wraps-of (fLive {ctx = ctx} fl) = cong (wLive (fresh ctx) ∷_) (wraps-of fl)

lets-ev : ∀ fuel prog e tm fs → GoneV fs →
  ev fuel prog e (wrapBody (wrapsOf fs) tm) ≡
  ev fuel prog (push (goneBs fs) e) tm
lets-ev fuel prog e tm [] gv[] = refl
lets-ev fuel prog e tm ((x , _ , _ , liveK) ∷ fs) (gvL g) =
  lets-ev fuel prog e tm fs g
lets-ev fuel prog e tm ((x , _ , _ , goneK) ∷ fs) (gvG g) =
  trans (lets-ev fuel prog ((x , erasedV) ∷ e) tm fs g)
        (sym (cong (λ env → ev fuel prog env tm)
               (push-snoc (goneBs fs) x erasedV e)))

wrap-ev : ∀ fuel prog e tm fs → GoneV fs →
  ev fuel prog (bindLive e fs) (wrapBody (wrapsOf fs) tm) ≡
  ev fuel prog (push (actBs fs) e) tm
wrap-ev fuel prog e tm fs g =
  trans (cong (λ env → ev fuel prog env (wrapBody (wrapsOf fs) tm)) (bind-live e fs))
    (trans (lets-ev fuel prog (push (liveBs fs) e) tm fs g)
           (cong (λ env → ev fuel prog env tm)
             (sym (push-++ (goneBs fs) (liveBs fs) e))))

liveVals : List Fld → List Val
liveVals [] = []
liveVals ((_ , v , _ , liveK) ∷ fs) = v ∷ liveVals fs
liveVals ((_ , _ , _ , goneK) ∷ fs) = liveVals fs

liveNames : List Fld → List String
liveNames [] = []
liveNames ((x , _ , _ , liveK) ∷ fs) = x ∷ liveNames fs
liveNames ((_ , _ , _ , goneK) ∷ fs) = liveNames fs

bind-just : ∀ e fs →
  bindNames e (liveNames fs) (liveVals fs) ≡ just (bindLive e fs)
bind-just e [] = refl
bind-just e ((x , v , _ , liveK) ∷ fs) = bind-just ((x , v) ∷ e) fs
bind-just e ((_ , _ , _ , goneK) ∷ fs) = bind-just e fs

bodyVs : ∀ {σ : Sig} {ctx : ICtx} {ℓ n k m : ℕ} {ty : Tm ℓ} {tw : Tower n k}
    {ws : List Wrap} {ctxB : ICtx} {bt : FTm m} {lives : List Val} {fs : List Fld}
    {w : Walk σ ctx ty tw ws ctxB bt} →
    Fill w lives fs → Vec Val n → Vec Val m
bodyVs fTop vs = vs
bodyVs (fGone fl) vs = bodyVs fl (erasedV V.∷ vs)
bodyVs (fLive {v = v} fl) vs = bodyVs fl (v V.∷ vs)

bodyEnv : ∀ {σ : Sig} {ctx : ICtx} {ℓ n k m : ℕ} {ty : Tm ℓ} {tw : Tower n k}
    {ws : List Wrap} {ctxB : ICtx} {bt : FTm m} {lives : List Val} {fs : List Fld}
    {w : Walk σ ctx ty tw ws ctxB bt} →
    Env → Fill w lives fs → Env
bodyEnv e fTop = e
bodyEnv e (fGone {ctx = ctx} fl) = bodyEnv ((fresh ctx , erasedV) ∷ e) fl
bodyEnv e (fLive {ctx = ctx} {v = v} fl) = bodyEnv ((fresh ctx , v) ∷ e) fl

supRel : ∀ {σ : Sig} {ctx : ICtx} {ℓ n k m : ℕ} {ty : Tm ℓ} {tw : Tower n k}
    {ws : List Wrap} {ctxB : ICtx} {bt : FTm m} {lives : List Val} {fs : List Fld}
    {vs : Vec Val n} {e : Env} {w : Walk σ ctx ty tw ws ctxB bt} →
    Rel vs ctx e →
    (fl : Fill w lives fs) →
    Rel (bodyVs fl vs) ctxB (bodyEnv e fl)
supRel rel fTop = rel
supRel rel (fGone fl) = supRel (rLive {lay = opaqueL} {v = erasedV} rel) fl
supRel rel (fLive {lay = lay} {v = v} fl) =
  supRel (rLive {lay = lay} {v = v} rel) fl

-- The elaborated arm lists the live names. `wrapTerm` drops the erased ones.
names-of : ∀ fs → liveNames fs ≡ wrapNames (wrapsOf fs)
names-of [] = refl
names-of ((x , _ , _ , liveK) ∷ fs) = cong (x ∷_) (names-of fs)
names-of ((_ , _ , _ , goneK) ∷ fs) = names-of fs

-- `bodyEnv` pushes every field, last at the head. That is `push` of `stdBs`.
body-push : ∀ {σ : Sig} {ctx : ICtx} {ℓ n k m : ℕ} {ty : Tm ℓ} {tw : Tower n k}
    {ws : List Wrap} {ctxB : ICtx} {bt : FTm m} {lives : List Val} {fs : List Fld}
    {w : Walk σ ctx ty tw ws ctxB bt} →
    (fl : Fill w lives fs) (e : Env) →
    bodyEnv e fl ≡ push (stdBs fs) e
body-push fTop e = refl
body-push (fGone {ctx = ctx} {fs = fs} fl) e =
  trans (body-push fl ((fresh ctx , erasedV) ∷ e))
        (sym (push-snoc (stdBs fs) (fresh ctx) erasedV e))
body-push (fLive {ctx = ctx} {fs = fs} {v = v} fl) e =
  trans (body-push fl ((fresh ctx , v) ∷ e))
        (sym (push-snoc (stdBs fs) (fresh ctx) v e))

aw-len : ∀ {σ np ctx n} {cs : List Ctor} {as : List (ArmF n)} →
  ArmsW σ np ctx cs as → length cs ≡ length (armBodies as)
aw-len aw[] = refl
aw-len (aw∷ _ _ more) = cong suc (aw-len more)

len-transport : ∀ {A : Set} {xs ys : List A} {n} →
  xs ≡ ys → (length ys ≡ᵇ n) ≡ true → (length xs ≡ᵇ n) ≡ true
len-transport refl eq = eq

------------------------------------------------------------------------
-- Arithmetic, and the shape of a successful elaboration.
------------------------------------------------------------------------

≤-⊔ˡ : ∀ {a b c} → a ⊔ b ≤ c → a ≤ c
≤-⊔ˡ {a} {b} le = ≤-trans (m≤m⊔n a b) le

≤-⊔ʳ : ∀ {a b c} → a ⊔ b ≤ c → b ≤ c
≤-⊔ʳ {a} {b} le = ≤-trans (m≤n⊔m a b) le

open-suc : ∀ {d n} → suc d ≤ n → Σ ℕ (λ m → n ≡ suc m × d ≤ m)
open-suc {d} {suc m} (s≤s le) = m , refl , le
open-suc {d} {zero} ()

ir-of : ∀ {r ir tm lay ss k} →
  r ≡ ok (mkE tm lay ss , k) →
  termOf r ≡ ok ir →
  ir ≡ tm
ir-of eqR eqT rewrite eqR | sym (ok-inj eqT) = refl

ev-finish : ∀ fuel prog env ir tm v →
  ir ≡ tm →
  ev fuel prog env tm ≡ just v →
  ev fuel prog env ir ≡ just v
ev-finish fuel prog env ir tm v refl eq = eq

ev-con-just : ∀ fuel prog env d c ts vs →
  evList fuel prog env ts ≡ just vs →
  ev fuel prog env (Con d c ts) ≡ just (conV d c vs)
ev-con-just fuel prog env d c ts vs eq rewrite eq = refl

acc-grow : ∀ {n} (acc : Tm n) (ss : List (Slot n)) →
  size acc ≤ size (embAcc acc ss)
acc-grow acc [] = ≤-refl
acc-grow acc (s ∷ ss) =
  ≤-trans (m≤n⇒m≤1+n (m≤m+n (size acc) (size (embSlot s))))
          (acc-grow (app acc (embSlot s)) ss)

arg-under : ∀ {n} (acc : Tm n) (s : Slot n) (ss : List (Slot n)) →
  size (embSlot s) < size (embAcc acc (s ∷ ss))
arg-under acc s ss =
  <-≤-trans (b<+ (size acc) (size (embSlot s)))
            (acc-grow (app acc (embSlot s)) ss)

------------------------------------------------------------------------
-- One step of `zipLive`. The equality is unprojected: the caller
-- cases on the child result as an argument.
------------------------------------------------------------------------

zipJoin : Term → List Fun → ℕ →
  Result (List Term × List Fun × ℕ × Layout) →
  Result (List Term × List Fun × ℕ × Layout)
zipJoin tm ss k₁ (fail e) = fail e
zipJoin tm ss k₁ (ok (ts , ss₂ , k₂ , lay)) = ok (tm ∷ ts , ss ++ ss₂ , k₂ , lay)

zipNext : ∀ {b ℓ} (rec : Child) (σ : Sig) (B : Tm ℓ) (as : List (SArg b)) →
  Result (E × ℕ) → Result (List Term × List Fun × ℕ × Layout)
zipNext rec σ B as (fail e) = fail e
zipNext rec σ B as (ok (mkE tm _ ss , k₁)) = zipJoin tm ss k₁ (zipLive rec σ B as k₁)

zip-step : ∀ {b ℓ ℓt} (rec : Child) (σ : Sig) (q : Qty) (A : Tm ℓ) (B : Tm (suc ℓ))
    (t : Tm ℓt) (sp : size t < b) (ctxa : ICtx) (as : List (SArg b)) (k : ℕ) →
  eqQty q erased ≡ false →
  zipLive rec σ (pi q A B) (sarg t sp ctxa ∷ as) k
  ≡ zipNext rec σ B as (rec t ctxa k)
zip-step rec σ q A B t sp ctxa as k eqQ rewrite eqQ with rec t ctxa k
... | fail _ = refl
... | ok (mkE tm lay ss , k₁) with zipLive rec σ B as k₁
... | fail _ = refl
... | ok _ = refl

zip-drop : ∀ {b ℓ ℓt} (rec : Child) (σ : Sig) (A : Tm ℓ) (B : Tm (suc ℓ))
    (t : Tm ℓt) (sp : size t < b) (ctxa : ICtx) (as : List (SArg b)) (k : ℕ) →
  zipLive rec σ (pi erased A B) (sarg t sp ctxa ∷ as) k
  ≡ zipLive rec σ B as k
zip-drop _ _ _ _ _ _ _ _ _ = refl

open4 : ∀ {A B C D : Set} {a a' : A} {b b' : B} {c c' : C} {d d' : D} →
  (a , b , c , d) ≡ (a' , b' , c' , d') →
  a ≡ a' × b ≡ b' × c ≡ c' × d ≡ d'
open4 refl = refl , refl , refl , refl

nil-pack : ∀ {k : ℕ} {ts : List Term} {ss : List Fun} {k₂ : ℕ} {lay lay0 : Layout} →
  ([] , [] , k , lay0) ≡ (ts , ss , k₂ , lay) →
  ts ≡ [] × ss ≡ [] × k₂ ≡ k × lay0 ≡ lay
nil-pack p =
  let q = open4 p
      a = proj₁ q
      r = proj₂ q
      b = proj₁ r
      s = proj₂ r
      c = proj₁ s
      d = proj₂ s
  in sym a , sym b , sym c , d

-- The fourth component is `ok lay0 ≡ ok lay`. In the caller, `layoutOf`
-- has already reduced to `ok lay0`, so this is the goal.
nil-goal : ∀ {k : ℕ} {ts : List Term} {ss : List Fun} {k₂ : ℕ} {lay lay0 : Layout} →
  ([] , [] , k , lay0) ≡ (ts , ss , k₂ , lay) →
  ts ≡ [] × ss ≡ [] × k₂ ≡ k × ok lay0 ≡ ok lay
nil-goal p =
  let q = nil-pack p
      a = proj₁ q
      r = proj₂ q
      b = proj₁ r
      s = proj₂ r
      c = proj₁ s
      d = proj₂ s
  in a , b , c , cong ok d

nil-inv : ∀ {ℓ b} {ty : Tm ℓ} {k ts ss k₂ lay} (rec : Child) (σ : Sig) →
  zipLive {b} rec σ ty [] k ≡ ok (ts , ss , k₂ , lay) →
  ts ≡ [] × ss ≡ [] × k₂ ≡ k × layoutOf σ ty ≡ ok lay
nil-inv {ty = ty@(var _)} rec σ eq = nil-goal (ok-inj eq)
nil-inv {ty = ty@typ} rec σ eq = nil-goal (ok-inj eq)
nil-inv {ty = pi _ _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = lam _ _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = ty@(app f a)} rec σ eq with layoutOf σ f
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok _ = nil-goal (ok-inj eq)
nil-inv {ty = ty@nat} rec σ eq = nil-goal (ok-inj eq)
nil-inv {ty = ze} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = su _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = ty@unit} rec σ eq = nil-goal (ok-inj eq)
nil-inv {ty = one} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = ty@empty} rec σ eq = nil-goal (ok-inj eq)
nil-inv {ty = ty@(dty i)} rec σ eq with hard (lookupData σ i)
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok _ = nil-goal (ok-inj eq)
nil-inv {ty = ctor _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = mData _ _ _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = mNat _ _ _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = mEmp _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = mUnit _ _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = ty@(idt _ _ _)} rec σ eq = nil-goal (ok-inj eq)
nil-inv {ty = rfl} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = ty@(rwt e P t)} rec σ eq with layoutOf σ t
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok _ = nil-goal (ok-inj eq)
nil-inv {ty = ty@(def _)} rec σ eq = nil-goal (ok-inj eq)
nil-inv {ty = ty@(ann e A)} rec σ eq with layoutOf σ e
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok _ = nil-goal (ok-inj eq)
nil-inv {ty = ty@(prod A B)} rec σ eq with layoutOf σ ty
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok _ = nil-goal (ok-inj eq)
nil-inv {ty = pair _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = letp _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = ty@(nu t)} rec σ eq with layoutOf σ ty
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok _ = nil-goal (ok-inj eq)
nil-inv {ty = unf _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = ucons _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = ty@i64} rec σ eq = nil-goal (ok-inj eq)
nil-inv {ty = f32ty} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = tensor _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = addi _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = muli _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = addt _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = toi64 _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = packi _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = ty@(word op ts)} rec σ eq with layoutOf σ ty
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok _ = nil-goal (ok-inj eq)
nil-inv {ty = f32 _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = ivl} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = i0} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = i1} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = ty@(pathP _ _ _)} rec σ eq = nil-goal (ok-inj eq)
nil-inv {ty = plam _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = papp _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = coe _ _ _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = hcom _ _ _ _ _ _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = ty@(trunc _)} rec σ eq = nil-goal (ok-inj eq)
nil-inv {ty = tinc _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = tsquash _ _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = trec _ _ _ _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = ty@(quot _ _)} rec σ eq = nil-goal (ok-inj eq)
nil-inv {ty = qcls _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = qeq _ _ _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = qsquash _ _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = qind _ _ _ _ _ _ _} rec σ eq = ⊥-elim (fail≢ok eq)
nil-inv {ty = pdiscr _ _} rec σ eq = ⊥-elim (fail≢ok eq)

------------------------------------------------------------------------
-- Spines. `collect` puts the first source argument at the head.
-- Size proofs are not read by `zipLive`; `IsArgs` ignores them.
------------------------------------------------------------------------

data IsArgs {n b} (ctx : ICtx) : List (Slot n) → List (SArg b) → Set where
  ia[] : IsArgs ctx [] []
  ia∷  : ∀ {s ss as sp} →
         IsArgs ctx ss as →
         IsArgs ctx (s ∷ ss) (sarg (embSlot s) sp ctx ∷ as)

ia-snoc : ∀ {n b} {ctx : ICtx} {ss : List (Slot n)} {as : List (SArg b)}
    {s : Slot n} {sp : size (embSlot s) < b} →
  IsArgs ctx ss as →
  IsArgs ctx (ss ++ s ∷ []) (as ++ (sarg (embSlot s) sp ctx ∷ []))
ia-snoc ia[] = ia∷ ia[]
ia-snoc (ia∷ p) = ia∷ (ia-snoc p)

snoc-ind : ∀ {A : Set} (P : List A → Set) →
  P [] →
  (∀ xs x → P xs → P (xs ++ x ∷ [])) →
  ∀ xs → P xs
snoc-ind P Pn Pc xs = subst P (reverse-involutive xs) (loop (reverse xs))
  where
  loop : ∀ rn → P (reverse rn)
  loop [] = Pn
  loop (y ∷ rn) rewrite unfold-reverse y rn = Pc (reverse rn) y (loop rn)

initLast : ∀ {A : Set} (x : A) (xs : List A) →
  Σ (List A) (λ ys → Σ A (λ y → x ∷ xs ≡ ys ++ y ∷ []))
initLast x [] = [] , x , refl
initLast x (y ∷ ys) with initLast y ys
... | zs , w , eq = (x ∷ zs) , w , cong (x ∷_) eq

emb-snoc : ∀ {n} (acc : Tm n) (ss : List (Slot n)) (s : Slot n) →
  embAcc acc (ss ++ s ∷ []) ≡ app (embAcc acc ss) (embSlot s)
emb-snoc acc [] s = refl
emb-snoc acc (s' ∷ ss) s = emb-snoc (app acc (embSlot s')) ss s

spineGo : ∀ {n} → CSpine n → List (Slot n) → CSpine n
spineGo s [] = s
spineGo s (sl ∷ ss) = spineGo (csArg s (embSlot sl)) ss

emb-go : ∀ {n} (s : CSpine n) (ss : List (Slot n)) →
  embC (spineGo s ss) ≡ embAcc (embC s) ss
emb-go s [] = refl
emb-go s (sl ∷ ss) = emb-go (csArg s (embSlot sl)) ss

go-snoc : ∀ {n} (base : CSpine n) (ss : List (Slot n)) (s : Slot n) →
  spineGo base (ss ++ s ∷ []) ≡ csArg (spineGo base ss) (embSlot s)
go-snoc base [] s = refl
go-snoc base (s' ∷ ss) s = go-snoc (csArg base (embSlot s')) ss s

diOf-go : ∀ {n} (s : CSpine n) (ss : List (Slot n)) →
  diOf (spineGo s ss) ≡ diOf s
diOf-go s [] = refl
diOf-go s (sl ∷ ss) = diOf-go (csArg s (embSlot sl)) ss

ciOf-go : ∀ {n} (s : CSpine n) (ss : List (Slot n)) →
  ciOf (spineGo s ss) ≡ ciOf s
ciOf-go s [] = refl
ciOf-go s (sl ∷ ss) = ciOf-go (csArg s (embSlot sl)) ss

-- `collect` in Run is stated at level 0. A field of an open term is `Tm n`.
collectN : ∀ {n b} (ctx : ICtx) (s : CSpine n) →
  size (embC s) < b → List (SArg b) → List (SArg b)
collectN ctx (csHead _ _) sp acc = acc
collectN ctx (csArg s a) sp acc =
  collectN ctx s (<-trans (a<+ (size (embC s)) (size a)) sp)
    (sarg a (<-trans (b<+ (size (embC s)) (size a)) sp) ctx ∷ acc)

collect-++ : ∀ {n b} (ctx : ICtx) (s : CSpine n)
    (sp : size (embC s) < b) (acc : List (SArg b)) →
  collectN ctx s sp acc ≡ collectN ctx s sp [] ++ acc
collect-++ ctx (csHead _ _) sp acc = refl
collect-++ ctx (csArg s a) sp acc =
  let sp₁ = <-trans (a<+ (size (embC s)) (size a)) sp
      p   = <-trans (b<+ (size (embC s)) (size a)) sp
      xs  = collectN ctx s sp₁ []
      y   = sarg a p ctx
  in trans (collect-++ ctx s sp₁ (y ∷ acc))
     (trans (sym (++-assoc xs (y ∷ []) acc))
            (cong (_++ acc) (sym (collect-++ ctx s sp₁ (y ∷ [])))))

transport-collectN : ∀ {n b} (ctx : ICtx) {s₁ s₂ : CSpine n} →
  (eq : s₁ ≡ s₂) (sp : size (embC s₁) < b) →
  collectN ctx s₁ sp [] ≡ collectN ctx s₂ (subst (λ z → size (embC z) < b) eq sp) []
transport-collectN ctx refl sp = refl

apply-spine-n : ∀ {n b} (rec : Child) (σ : Sig) (k : ℕ) (ctx : ICtx) (s : CSpine n)
    (sp : size (embC s) < b) (x : SArg b) (acc : List (SArg b)) →
  applyTo rec σ (embC s) sp (x ∷ acc) ctx k
  ≡ finishCtor rec σ (diOf s) (ciOf s) (collectN ctx s sp (x ∷ acc)) k
apply-spine-n rec σ k ctx (csHead _ _) sp x acc = refl
apply-spine-n rec σ k ctx (csArg s a) sp x acc =
  apply-spine-n rec σ k ctx s
    (<-trans (a<+ (size (embC s)) (size a)) sp)
    (sarg a (<-trans (b<+ (size (embC s)) (size a)) sp) ctx)
    (x ∷ acc)

elab-spine-n : ∀ {n} f (σ : Sig) k (ctx : ICtx) (s : CSpine n) (a : Tm n) →
  elab (suc f) σ k ctx (app (embC s) a)
  ≡ finishCtor (λ u c k' → elab f σ k' c u) σ (diOf s) (ciOf s)
      (collectN ctx s (a<+ (size (embC s)) (size a))
        (sarg a (b<+ (size (embC s)) (size a)) ctx ∷ []))
      k
elab-spine-n f σ k ctx s a =
  apply-spine-n (λ u c k' → elab f σ k' c u) σ k ctx s
    (a<+ (size (embC s)) (size a))
    (sarg a (b<+ (size (embC s)) (size a)) ctx)
    []

elab-cast : ∀ {ℓ} f (σ : Sig) k (ctx : ICtx) {t₁ t₂ : Tm ℓ} →
  t₁ ≡ t₂ → elab f σ k ctx t₁ ≡ elab f σ k ctx t₂
elab-cast f σ k ctx eq = cong (elab f σ k ctx) eq

is-all : ∀ {n} (ctx : ICtx) (di ci : ℕ) (ss : List (Slot n)) {b} →
  (sp : size (embC (spineGo (csHead di ci) ss)) < b) →
  IsArgs ctx ss (collectN ctx (spineGo (csHead di ci) ss) sp [])
is-all {n} ctx di ci = snoc-ind P (λ {_} _ → ia[]) step
  where
  P : List (Slot n) → Set
  P ss = ∀ {b} (sp : size (embC (spineGo (csHead di ci) ss)) < b) →
           IsArgs ctx ss (collectN ctx (spineGo (csHead di ci) ss) sp [])
  step : ∀ ss s → P ss → P (ss ++ s ∷ [])
  step ss s ih {b} sp =
    let a = embSlot s
        base = spineGo (csHead di ci) ss
        eqG = go-snoc (csHead di ci) ss s
        spApp = subst (λ z → size (embC z) < b) eqG sp
        sp₁ = <-trans (a<+ (size (embC base)) (size a)) spApp
        p = <-trans (b<+ (size (embC base)) (size a)) spApp
        y = sarg a p ctx
        eqList =
          trans (transport-collectN ctx eqG sp)
          (trans (refl {x = collectN ctx (csArg base a) spApp []})
                 (collect-++ ctx base sp₁ (y ∷ [])))
    in subst (IsArgs ctx (ss ++ s ∷ [])) (sym eqList) (ia-snoc (ih sp₁))

is-elab : ∀ {n} (ctx : ICtx) (di ci : ℕ) (ys : List (Slot n)) (w : Slot n) →
  let funSp = spineGo (csHead di ci) ys
      a = embSlot w
  in IsArgs ctx (ys ++ w ∷ [])
       (collectN ctx funSp (a<+ (size (embC funSp)) (size a))
         (sarg a (b<+ (size (embC funSp)) (size a)) ctx ∷ []))
is-elab ctx di ci ys w =
  let funSp = spineGo (csHead di ci) ys
      a = embSlot w
      sp = a<+ (size (embC funSp)) (size a)
      p = b<+ (size (embC funSp)) (size a)
      eq = collect-++ ctx funSp sp (sarg a p ctx ∷ [])
  in subst (IsArgs ctx (ys ++ w ∷ [])) (sym eq) (ia-snoc (is-all ctx di ci ys sp))

record ConPack {n} (f : ℕ) (σ : Sig) (k : ℕ) (ctx : ICtx) (di ci : ℕ)
    (ss : List (Slot n)) : Set where
  constructor mkPack
  field
    {b} : ℕ
    args : List (SArg b)
    eqElab : elab (suc f) σ k ctx (embAcc (ctor {n} di ci) ss)
           ≡ finishCtor (λ u c' k' → elab f σ k' c' u) σ di ci args k
    okArgs : IsArgs ctx ss args

con-pack : ∀ {n} f (σ : Sig) k (ctx : ICtx) di ci (ss : List (Slot n)) →
  ConPack f σ k ctx di ci ss
con-pack {n} f σ k ctx di ci [] =
  mkPack ([] {A = SArg 1}) (elab-ctor-nil {n} f σ k ctx di ci) ia[]
con-pack {n} f σ k ctx di ci (s ∷ ss) with initLast s ss
... | ys , w , eqS =
  let a = embSlot w
      funSp = spineGo (csHead di ci) ys
      col = collectN ctx funSp (a<+ (size (embC funSp)) (size a))
              (sarg a (b<+ (size (embC funSp)) (size a)) ctx ∷ [])
      eqEmb =
        trans (cong (embAcc (ctor {n} di ci)) eqS)
        (trans (emb-snoc (ctor {n} di ci) ys w)
               (cong (λ t → app t a) (sym (emb-go (csHead di ci) ys))))
      eqE₀ = trans (elab-cast (suc f) σ k ctx eqEmb) (elab-spine-n f σ k ctx funSp a)
      eqE₁ =
        trans eqE₀
        (shift-ci (λ u c' k' → elab f σ k' c' u) (λ u c' k' → elab f σ k' c' u)
          σ (diOf funSp) di (ciOf funSp) ci k col col
          (ciOf-go (csHead di ci) ys)
          (shift-di (λ u c' k' → elab f σ k' c' u) (λ u c' k' → elab f σ k' c' u)
            σ (diOf funSp) di (ciOf funSp) k col col
            (diOf-go (csHead di ci) ys) refl))
      okS = subst (λ zs → IsArgs ctx zs col) (sym eqS) (is-elab ctx di ci ys w)
  in mkPack col eqE₁ okS

------------------------------------------------------------------------
-- The same shape for a `def` spine.
------------------------------------------------------------------------

defGo : ∀ {n} → DSpine n → List (Slot n) → DSpine n
defGo s [] = s
defGo s (sl ∷ ss) = defGo (dsArg s (embSlot sl)) ss

emb-go-d : ∀ {n} (s : DSpine n) (ss : List (Slot n)) →
  embD (defGo s ss) ≡ embAcc (embD s) ss
emb-go-d s [] = refl
emb-go-d s (sl ∷ ss) = emb-go-d (dsArg s (embSlot sl)) ss

go-snoc-d : ∀ {n} (base : DSpine n) (ss : List (Slot n)) (s : Slot n) →
  defGo base (ss ++ s ∷ []) ≡ dsArg (defGo base ss) (embSlot s)
go-snoc-d base [] s = refl
go-snoc-d base (s' ∷ ss) s = go-snoc-d (dsArg base (embSlot s')) ss s

iOf-go : ∀ {n} (s : DSpine n) (ss : List (Slot n)) → iOf (defGo s ss) ≡ iOf s
iOf-go s [] = refl
iOf-go s (sl ∷ ss) = iOf-go (dsArg s (embSlot sl)) ss

collectDN : ∀ {n b} (ctx : ICtx) (s : DSpine n) →
  size (embD s) < b → List (SArg b) → List (SArg b)
collectDN ctx (dsHead _) sp acc = acc
collectDN ctx (dsArg s a) sp acc =
  collectDN ctx s (<-trans (a<+ (size (embD s)) (size a)) sp)
    (sarg a (<-trans (b<+ (size (embD s)) (size a)) sp) ctx ∷ acc)

collectD-++ : ∀ {n b} (ctx : ICtx) (s : DSpine n)
    (sp : size (embD s) < b) (acc : List (SArg b)) →
  collectDN ctx s sp acc ≡ collectDN ctx s sp [] ++ acc
collectD-++ ctx (dsHead _) sp acc = refl
collectD-++ ctx (dsArg s a) sp acc =
  let sp₁ = <-trans (a<+ (size (embD s)) (size a)) sp
      p   = <-trans (b<+ (size (embD s)) (size a)) sp
      xs  = collectDN ctx s sp₁ []
      y   = sarg a p ctx
  in trans (collectD-++ ctx s sp₁ (y ∷ acc))
     (trans (sym (++-assoc xs (y ∷ []) acc))
            (cong (_++ acc) (sym (collectD-++ ctx s sp₁ (y ∷ [])))))

transport-collectDN : ∀ {n b} (ctx : ICtx) {s₁ s₂ : DSpine n} →
  (eq : s₁ ≡ s₂) (sp : size (embD s₁) < b) →
  collectDN ctx s₁ sp [] ≡ collectDN ctx s₂ (subst (λ z → size (embD z) < b) eq sp) []
transport-collectDN ctx refl sp = refl

apply-def-n : ∀ {n b} (rec : Child) (σ : Sig) (k : ℕ) (ctx : ICtx) (s : DSpine n)
    (sp : size (embD s) < b) (x : SArg b) (acc : List (SArg b)) →
  applyTo rec σ (embD s) sp (x ∷ acc) ctx k
  ≡ finishDef rec σ (iOf s) (collectDN ctx s sp (x ∷ acc)) k
apply-def-n rec σ k ctx (dsHead _) sp x acc = refl
apply-def-n rec σ k ctx (dsArg s a) sp x acc =
  apply-def-n rec σ k ctx s
    (<-trans (a<+ (size (embD s)) (size a)) sp)
    (sarg a (<-trans (b<+ (size (embD s)) (size a)) sp) ctx)
    (x ∷ acc)

elab-def-spine-n : ∀ {n} f (σ : Sig) k (ctx : ICtx) (s : DSpine n) (a : Tm n) →
  elab (suc f) σ k ctx (app (embD s) a)
  ≡ finishDef (λ u c k' → elab f σ k' c u) σ (iOf s)
      (collectDN ctx s (a<+ (size (embD s)) (size a))
        (sarg a (b<+ (size (embD s)) (size a)) ctx ∷ []))
      k
elab-def-spine-n f σ k ctx s a =
  apply-def-n (λ u c k' → elab f σ k' c u) σ k ctx s
    (a<+ (size (embD s)) (size a))
    (sarg a (b<+ (size (embD s)) (size a)) ctx)
    []

elab-def-nil : ∀ {n} f (σ : Sig) k (ctx : ICtx) (i : ℕ) →
  elab (suc f) σ k ctx (def {n} i)
  ≡ finishDef (λ u c k' → elab f σ k' c u) σ i ([] {A = SArg 1}) k
elab-def-nil _ _ _ _ _ = refl

is-all-d : ∀ {n} (ctx : ICtx) (i : ℕ) (ss : List (Slot n)) {b} →
  (sp : size (embD (defGo (dsHead i) ss)) < b) →
  IsArgs ctx ss (collectDN ctx (defGo (dsHead i) ss) sp [])
is-all-d {n} ctx i = snoc-ind P (λ {_} _ → ia[]) step
  where
  P : List (Slot n) → Set
  P ss = ∀ {b} (sp : size (embD (defGo (dsHead i) ss)) < b) →
           IsArgs ctx ss (collectDN ctx (defGo (dsHead i) ss) sp [])
  step : ∀ ss s → P ss → P (ss ++ s ∷ [])
  step ss s ih {b} sp =
    let a = embSlot s
        base = defGo (dsHead i) ss
        eqG = go-snoc-d (dsHead i) ss s
        spApp = subst (λ z → size (embD z) < b) eqG sp
        sp₁ = <-trans (a<+ (size (embD base)) (size a)) spApp
        p = <-trans (b<+ (size (embD base)) (size a)) spApp
        y = sarg a p ctx
        eqList =
          trans (transport-collectDN ctx eqG sp)
          (trans (refl {x = collectDN ctx (dsArg base a) spApp []})
                 (collectD-++ ctx base sp₁ (y ∷ [])))
    in subst (IsArgs ctx (ss ++ s ∷ [])) (sym eqList) (ia-snoc (ih sp₁))

is-elab-d : ∀ {n} (ctx : ICtx) (i : ℕ) (ys : List (Slot n)) (w : Slot n) →
  let funSp = defGo (dsHead i) ys
      a = embSlot w
  in IsArgs ctx (ys ++ w ∷ [])
       (collectDN ctx funSp (a<+ (size (embD funSp)) (size a))
         (sarg a (b<+ (size (embD funSp)) (size a)) ctx ∷ []))
is-elab-d ctx i ys w =
  let funSp = defGo (dsHead i) ys
      a = embSlot w
      sp = a<+ (size (embD funSp)) (size a)
      p = b<+ (size (embD funSp)) (size a)
      eq = collectD-++ ctx funSp sp (sarg a p ctx ∷ [])
  in subst (IsArgs ctx (ys ++ w ∷ [])) (sym eq) (ia-snoc (is-all-d ctx i ys sp))

record DefPack {n} (f : ℕ) (σ : Sig) (k : ℕ) (ctx : ICtx) (i : ℕ)
    (ss : List (Slot n)) : Set where
  constructor mkPack
  field
    {b} : ℕ
    args : List (SArg b)
    eqElab : elab (suc f) σ k ctx (embAcc (def {n} i) ss)
           ≡ finishDef (λ u c' k' → elab f σ k' c' u) σ i args k
    okArgs : IsArgs ctx ss args

def-pack : ∀ {n} f (σ : Sig) k (ctx : ICtx) (i : ℕ) (ss : List (Slot n)) →
  DefPack f σ k ctx i ss
def-pack {n} f σ k ctx i [] =
  mkPack ([] {A = SArg 1}) (elab-def-nil {n} f σ k ctx i) ia[]
def-pack {n} f σ k ctx i (s ∷ ss) with initLast s ss
... | ys , w , eqS =
  let a = embSlot w
      funSp = defGo (dsHead i) ys
      col = collectDN ctx funSp (a<+ (size (embD funSp)) (size a))
              (sarg a (b<+ (size (embD funSp)) (size a)) ctx ∷ [])
      eqEmb =
        trans (cong (embAcc (def {n} i)) eqS)
        (trans (emb-snoc (def {n} i) ys w)
               (cong (λ t → app t a) (sym (emb-go-d (dsHead i) ys))))
      eqE₀ = trans (elab-cast (suc f) σ k ctx eqEmb) (elab-def-spine-n f σ k ctx funSp a)
      eqE₁ =
        trans eqE₀
        (shift-i (λ u c' k' → elab f σ k' c' u) σ (iOf funSp) i k col col
          (iOf-go (dsHead i) ys) refl)
      okS = subst (λ zs → IsArgs ctx zs col) (sym eqS) (is-elab-d ctx i ys w)
  in mkPack col eqE₁ okS

------------------------------------------------------------------------
-- `finishCtor` and `finishDef`, written so the `zipLive` result is an
-- argument of a pattern match rather than a `with` in the caller.
------------------------------------------------------------------------

mkCon : String → String → Result (List Term × List Fun × ℕ × Layout) → Result (E × ℕ)
mkCon d c (fail e) = fail e
mkCon d c (ok (ts , ss , k' , _)) =
  ok (mkE (Con d c ts) (dataL d) ss , k')

zipCon : ∀ {b ℓ} (rec : Child) (σ : Sig) (d : DataDecl) (c : Ctor) (rest : Tm ℓ)
    (as : List (SArg b)) (k : ℕ) → Result (E × ℕ)
zipCon rec σ d c rest as k =
  mkCon (DataDecl.dname d) (Ctor.cname c) (zipLive rec σ rest as k)

finish-zip : ∀ {b ℓ} (rec : Child) (σ : Sig) di ci k (d : DataDecl) (c : Ctor)
    (rest : Tm ℓ) (as : List (SArg b)) →
  lookupData σ di ≡ ok d →
  lookupCtor d ci ≡ ok c →
  dropTo (nparams d) (Ctor.ctype c) ≡ ok (ℓ , rest) →
  finishCtor rec σ di ci as k ≡ zipCon rec σ d c rest as k
finish-zip rec σ di ci k d c rest as eqD eqC eqR rewrite eqD | eqC | eqR
  with zipLive rec σ rest as k
... | fail _ = refl
... | ok _ = refl

mkCall : String → Result (List Term × List Fun × ℕ × Layout) → Result (E × ℕ)
mkCall name (fail e) = fail e
mkCall name (ok (ts , ss , k' , lay)) = ok (mkE (Call name ts) lay ss , k')

zipCall : ∀ {b} (rec : Child) (σ : Sig) (d : Def) (as : List (SArg b)) (k : ℕ) →
  Result (E × ℕ)
zipCall rec σ d as k = mkCall (Def.dname d) (zipLive rec σ (Def.dtype d) as k)

finish-call : ∀ {b} (rec : Child) (σ : Sig) i k (d : Def) (as : List (SArg b)) →
  lookupDef σ i ≡ ok d →
  Def.dmode d ≡ run →
  finishDef rec σ i as k ≡ zipCall rec σ d as k
finish-call rec σ i k d as eqD eqM rewrite eqD | eqM with zipLive rec σ (Def.dtype d) as k
... | fail _ = refl
... | ok _ = refl

record Taken (rec : Child) (σ : Sig) {ℓ} (rest : Tm ℓ) {b} (as : List (SArg b))
    (k : ℕ) (dname cname : String) (ir : Term) : Set where
  constructor taken
  field
    ts : List Term
    ss : List Fun
    k' : ℕ
    lay : Layout
    eqZ : zipLive rec σ rest as k ≡ ok (ts , ss , k' , lay)
    eqI : ir ≡ Con dname cname ts

takeZip : ∀ {b ℓ} (rec : Child) (σ : Sig) (d : DataDecl) (c : Ctor) (rest : Tm ℓ)
    (as : List (SArg b)) (k : ℕ) (r : Result (E × ℕ)) (ir : Term) →
  r ≡ zipCon rec σ d c rest as k →
  termOf r ≡ ok ir →
  Taken rec σ rest as k (DataDecl.dname d) (Ctor.cname c) ir
takeZip rec σ d c rest as k r ir eqC eqT = go (zipLive rec σ rest as k) refl
  where
  nm = DataDecl.dname d
  cn = Ctor.cname c
  go : (z : Result (List Term × List Fun × ℕ × Layout)) →
       z ≡ zipLive rec σ rest as k →
       Taken rec σ rest as k nm cn ir
  go (fail _) eqZ =
    ⊥-elim (fail≢ok
      (trans (sym (cong termOf (trans eqC (cong (mkCon nm cn) (sym eqZ))))) eqT))
  go (ok (ts , ss , k' , lay)) eqZ =
    taken ts ss k' lay (sym eqZ)
      (ir-of (trans eqC (cong (mkCon nm cn) (sym eqZ))) eqT)

record TakenC (rec : Child) (σ : Sig) (d : Def) {b} (as : List (SArg b))
    (k : ℕ) (ir : Term) : Set where
  constructor takenC
  field
    ts : List Term
    ss : List Fun
    k' : ℕ
    lay : Layout
    eqZ : zipLive rec σ (Def.dtype d) as k ≡ ok (ts , ss , k' , lay)
    eqI : ir ≡ Call (Def.dname d) ts

takeCall : ∀ {b} (rec : Child) (σ : Sig) (d : Def) (as : List (SArg b)) (k : ℕ)
    (r : Result (E × ℕ)) (ir : Term) →
  r ≡ zipCall rec σ d as k →
  termOf r ≡ ok ir →
  TakenC rec σ d as k ir
takeCall rec σ d as k r ir eqC eqT = go (zipLive rec σ (Def.dtype d) as k) refl
  where
  go : (z : Result (List Term × List Fun × ℕ × Layout)) →
       z ≡ zipLive rec σ (Def.dtype d) as k →
       TakenC rec σ d as k ir
  go (fail _) eqZ =
    ⊥-elim (fail≢ok
      (trans (sym (cong termOf
               (trans eqC (cong (mkCall (Def.dname d)) (sym eqZ))))) eqT))
  go (ok (ts , ss , k' , lay)) eqZ =
    takenC ts ss k' lay (sym eqZ)
      (ir-of (trans eqC (cong (mkCall (Def.dname d)) (sym eqZ))) eqT)

------------------------------------------------------------------------
-- A data match that elaborates is `Match` of the scrutinee's term and the
-- prepared arms. Each hypothesis is the elaborator's next test.
chase : ∀ f σ k ctx {n} (e : Tm n) (mot : Tm (suc n)) (ar : List ℕ)
    (bs : List (Tm n)) (ir : Term) (d : DataDecl) (c : Ctor) (cs : List Ctor)
    (ps : List (Prep (suc (size e + size mot + sumSize bs)))) →
  (∀ {etm elay ess k1} →
     elab f σ k ctx e ≡ ok (mkE etm elay ess , k1) →
     dataKey elay ≡ ok (DataDecl.dname d)) →
  findData σ (DataDecl.dname d) ≡ ok d →
  DataDecl.ctors d ≡ c ∷ cs →
  prepAll σ (suc (size e + size mot + sumSize bs)) (nparams d) (c ∷ cs) bs
    (abc-c (size e) (size mot) (sumSize bs)) ctx ≡ ok ps →
  (∀ lay → motiveLay σ mot lay ≡ ok lay) →
  termOf (elab (suc f) σ k ctx (mData e mot ar bs)) ≡ ok ir →
  Σ Term (λ etm → Σ (List Arm) (λ arms →
    ir ≡ Match etm arms
    × termOf (elab f σ k ctx e) ≡ ok etm
    × Σ ℕ (λ k1 → Σ (List Fun) (λ ss → Σ ℕ (λ k2 →
        elabPreps (λ u c' k' → elab f σ k' c' u) σ ps k1 ≡ ok (arms , ss , k2))))))
chase f σ k ctx e mot ar bs ir d c cs ps layOk eqF eqCs eqP eqMot eq
    with elab f σ k ctx e
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (mkE etm elay ess , k1)
    rewrite layOk {etm = etm} {elay = elay} {ess = ess} {k1 = k1} refl | eqF
    with length (DataDecl.ctors d) ≡ᵇ 0
... | true = ⊥-elim (fail≢ok eq)
... | false with length (DataDecl.ctors d) ≡ᵇ length bs
... | false = ⊥-elim (fail≢ok eq)
... | true rewrite eqCs | eqP
    with elabPreps (λ u c' k' → elab f σ k' c' u) σ ps k1 in eqPre
... | fail _ = ⊥-elim (fail≢ok eq)
... | ok (arms , ss , k2) rewrite eqMot elay =
    etm , arms , sym (ok-inj eq) , refl , k1 , ss , k2 , eqPre

-- The first prepared arm elaborates its opened body, then `wrapTerm`.
openHead : ∀ {b} (rec : Child) σ (cname : String) (ws : List Wrap)
    {ℓ} (body : Tm ℓ) (sp : size body < b) (ctxB : ICtx)
    (ps : List (Prep b)) (k : ℕ) (arms : List Arm) (ss : List Fun) (k2 : ℕ) →
  elabPreps rec σ (mkPrep cname (opened ws body sp ctxB) ∷ ps) k
    ≡ ok (arms , ss , k2) →
  Σ Term (λ tm → Σ (List Arm) (λ rest →
    Σ Layout (λ lay → Σ (List Fun) (λ ssB → Σ ℕ (λ kB →
      rec body ctxB k ≡ ok (mkE tm lay ssB , kB)
      × arms ≡ arm cname (wrapNames ws) (wrapBody ws tm) ∷ rest
      × Σ (List Fun) (λ ss2 → Σ ℕ (λ kR →
          elabPreps rec σ ps kB ≡ ok (rest , ss2 , kR))))))))
openHead rec σ cname ws body sp ctxB ps k arms ss k2 eq =
  go (rec body ctxB k) refl eq
  where
  go : (r : Result (E × ℕ)) → r ≡ rec body ctxB k →
       elabPreps rec σ (mkPrep cname (opened ws body sp ctxB) ∷ ps) k
         ≡ ok (arms , ss , k2) →
       Σ Term (λ tm → Σ (List Arm) (λ rest →
         Σ Layout (λ lay → Σ (List Fun) (λ ssB → Σ ℕ (λ kB →
           rec body ctxB k ≡ ok (mkE tm lay ssB , kB)
           × arms ≡ arm cname (wrapNames ws) (wrapBody ws tm) ∷ rest
           × Σ (List Fun) (λ ss2 → Σ ℕ (λ kR →
               elabPreps rec σ ps kB ≡ ok (rest , ss2 , kR))))))))
  go (fail _) eqR eq rewrite sym eqR = ⊥-elim (fail≢ok eq)
  go (ok (mkE tm lay ssB , kB)) eqR eq rewrite sym eqR
      with elabPreps rec σ ps kB in eqT
  ... | fail _ = ⊥-elim (fail≢ok eq)
  ... | ok (rest , ss2 , kR) rewrite wrap-eq ws tm =
      tm , rest , lay , ssB , kB , refl , sym (cong proj₁ (ok-inj eq)) , ss2 , kR , eqT

-- One arm of `prepAll`, split into the opened body and the remaining arms.
prep-cons : ∀ {n ℓ k m} σ bound np (ctx : ICtx) (c : Ctor) (cs : List Ctor)
    (tw : Tower n k) (ws : List Wrap) (ctxB : ICtx) (bt : FTm m)
    (as : List (ArmF n)) (rest : Tm ℓ) →
  dropTo np (Ctor.ctype c) ≡ ok (ℓ , rest) →
  Walk σ ctx rest tw ws ctxB bt →
  ArmsW σ np ctx cs as →
  (sp : sumSize (embTower tw ∷ armBodies as) < bound) →
  Σ (size (emb bt) < bound) (λ spB →
    Σ (List (Prep bound)) (λ tail →
      prepAll σ bound np (c ∷ cs) (embTower tw ∷ armBodies as) sp ctx
      ≡ ok (mkPrep (Ctor.cname c) (opened ws (emb bt) spB ctxB) ∷ tail)
      × prepAll σ bound np cs (armBodies as)
          (rest< (embTower tw) (armBodies as) sp) ctx ≡ ok tail))
prep-cons σ bound np ctx c cs tw ws ctxB bt as rest eqD w more sp =
  go (peel-walk σ bound w (here< (embTower tw) (armBodies as) sp) [])
     (prep-arms σ bound np ctx cs as more (rest< (embTower tw) (armBodies as) sp))
  where
  go : Σ (size (emb bt) < bound) (λ spB →
         peelFields σ bound rest (embTower tw)
           (here< (embTower tw) (armBodies as) sp) ctx []
         ≡ ok (opened ws (emb bt) spB ctxB)) →
       Σ (List (Prep bound)) (λ tail →
         prepAll σ bound np cs (armBodies as)
           (rest< (embTower tw) (armBodies as) sp) ctx ≡ ok tail
         × Shape bound tail) →
       Σ (size (emb bt) < bound) (λ spB →
         Σ (List (Prep bound)) (λ tail →
           prepAll σ bound np (c ∷ cs) (embTower tw ∷ armBodies as) sp ctx
           ≡ ok (mkPrep (Ctor.cname c) (opened ws (emb bt) spB ctxB) ∷ tail)
           × prepAll σ bound np cs (armBodies as)
               (rest< (embTower tw) (armBodies as) sp) ctx ≡ ok tail))
  go (spB , eqP) (tail , eqT , _) rewrite eqD | eqP | eqT = spB , tail , refl , refl

ev-match : ∀ fuel prog env s arms v tag fs r →
  ev fuel prog env s ≡ just v →
  shape v ≡ just (tag , fs) →
  evArms fuel prog env arms tag fs ≡ just r →
  ev fuel prog env (Match s arms) ≡ just r
ev-match fuel prog env s arms v tag fs r eqS eqH eqA
  rewrite eqS | eqH | eqA = refl

-- The taken arm, evaluated at the caller's environment, is the body
-- evaluated at `bodyEnv`.
hit-ev : ∀ {σ : Sig} {ctx : ICtx} {ℓ n k m : ℕ} {ty : Tm ℓ} {tw : Tower n k}
    {ws : List Wrap} {ctxB : ICtx} {bt : FTm m} {lives : List Val} {fs : List Fld}
    {w : Walk σ ctx ty tw ws ctxB bt} →
    (fl : Fill w lives fs) →
    ∀ fuel prog env (cname : String) (tm : Term) (rest : List Arm)
      (tag : String) (payload : List Val) (v : Val) →
    cname ≡ tag →
    liveVals fs ≡ payload →
    ws ≡ wrapsOf fs →
    ev fuel prog (bodyEnv env fl) tm ≡ just v →
    evArms fuel prog env
      (arm cname (wrapNames ws) (wrapBody ws tm) ∷ rest) tag payload
      ≡ just v
hit-ev {ws = ws} {fs = fs} fl fuel prog env cname tm rest tag payload v
    eqC eqPay eqW eqV =
  trans (arm-hit fuel prog env cname (wrapNames ws) (wrapBody ws tm) rest tag payload eqC)
    (trans (cong (armGo fuel prog (wrapBody ws tm)) bindEq)
      (trans (cong (λ w → ev fuel prog (bindLive env fs) (wrapBody w tm)) eqW)
        (trans (wrap-ev fuel prog env tm fs (fill-gv fl))
          (trans (ev-agree fuel prog (push (actBs fs) env) (push (stdBs fs) env) tm
                   (envs-agree fs env (names-diff fl)))
            (trans (cong (λ e → ev fuel prog e tm) (sym (body-push fl env))) eqV)))))
  where
  bindEq : bindNames env (wrapNames ws) payload ≡ just (bindLive env fs)
  bindEq =
    trans (cong (λ ns → bindNames env ns payload)
            (trans (cong wrapNames eqW) (sym (names-of fs))))
      (trans (cong (λ vs → bindNames env (liveNames fs) vs) (sym eqPay))
             (bind-just env fs))

-- Which constructor the scrutinee's tag hits. The hit arm's walk and
-- fill stay parameters, so a skipped arm does not change them.
data Pick (σ : Sig) (np : ℕ) (ctx : ICtx) {n} (tag : String) (payload : List Val)
    {ℓ k m : ℕ} {rest : Tm ℓ} {tw : Tower n k} {ws : List Wrap} {ctxB : ICtx}
    {bt : FTm m} {lives : List Val} {fs : List Fld}
    (w : Walk σ ctx rest tw ws ctxB bt) (fl : Fill w lives fs)
    : List Ctor → List (ArmF n) → Set where
  pkHead : ∀ {c : Ctor} {cs : List Ctor} {as : List (ArmF n)} →
    dropTo np (Ctor.ctype c) ≡ ok (ℓ , rest) →
    Ctor.cname c ≡ tag →
    liveVals fs ≡ payload →
    ArmsW σ np ctx cs as →
    Pick σ np ctx tag payload w fl (c ∷ cs) (mkArm (Ctor.cname c) tw ∷ as)
  pkTail : ∀ {ℓ2 k2 m2 : ℕ} {rest2 : Tm ℓ2} {c : Ctor} {cs : List Ctor}
             {tw2 : Tower n k2} {ws2 : List Wrap} {ctx2 : ICtx} {bt2 : FTm m2}
             {as : List (ArmF n)} →
    dropTo np (Ctor.ctype c) ≡ ok (ℓ2 , rest2) →
    Walk σ ctx rest2 tw2 ws2 ctx2 bt2 →
    Ctor.cname c ≢ tag →
    Pick σ np ctx tag payload w fl cs as →
    Pick σ np ctx tag payload w fl (c ∷ cs) (mkArm (Ctor.cname c) tw2 ∷ as)

-- One successful `prepAll` step. The tail is the remaining constructors.
prep-open : ∀ {ℓ n} σ bound np (ctx : ICtx) (c : Ctor) (cs : List Ctor)
    (b : Tm n) (bs : List (Tm n)) {rest : Tm ℓ}
    (ps : List (Prep bound)) (sp : sumSize (b ∷ bs) < bound) (op : Opened bound) →
  dropTo np (Ctor.ctype c) ≡ ok (ℓ , rest) →
  peelFields σ bound rest b (here< b bs sp) ctx [] ≡ ok op →
  prepAll σ bound np (c ∷ cs) (b ∷ bs) sp ctx ≡ ok ps →
  Σ (List (Prep bound)) (λ tail →
    ps ≡ mkPrep (Ctor.cname c) op ∷ tail
    × prepAll σ bound np cs bs (rest< b bs sp) ctx ≡ ok tail)
prep-open σ bound np ctx c cs b bs ps sp op eqD eqPeel eqAll =
  go (prepAll σ bound np cs bs (rest< b bs sp) ctx) refl
  where
  go : (r : Result (List (Prep bound))) →
       r ≡ prepAll σ bound np cs bs (rest< b bs sp) ctx →
       Σ (List (Prep bound)) (λ tail →
         ps ≡ mkPrep (Ctor.cname c) op ∷ tail
         × prepAll σ bound np cs bs (rest< b bs sp) ctx ≡ ok tail)
  go (fail _) eqR rewrite eqD | eqPeel | sym eqR = ⊥-elim (fail≢ok eqAll)
  go (ok tail) eqR rewrite eqD | eqPeel | sym eqR =
    tail , sym (ok-inj eqAll) , refl

-- The hit arm's elaborated body, and the step from that body's value
-- to `evArms` of the whole arm list. Skipped arms use `arm-miss`.
drive : ∀ {n ℓ k m} (σ : Sig) (bound np : ℕ) (ctx : ICtx) (rec : Child)
    {rest : Tm ℓ} {tw : Tower n k} {ws : List Wrap} {ctxB : ICtx} {bt : FTm m}
    {lives : List Val} {fs : List Fld}
    (w : Walk σ ctx rest tw ws ctxB bt) (fl : Fill w lives fs)
    (cs : List Ctor) (as : List (ArmF n))
    (ps : List (Prep bound)) (k1 : ℕ)
    (irArms : List Arm) (ss : List Fun) (k2 : ℕ)
    (tag : String) (payload : List Val)
    (sp : sumSize (armBodies as) < bound) →
  prepAll σ bound np cs (armBodies as) sp ctx ≡ ok ps →
  elabPreps rec σ ps k1 ≡ ok (irArms , ss , k2) →
  Pick σ np ctx tag payload w fl cs as →
  Σ Term (λ tm → Σ ℕ (λ kHit →
    size (emb bt) < bound
    × termOf (rec (emb bt) ctxB kHit) ≡ ok tm
    × ∀ (fuel : ℕ) (prog : List Fun) (env : Env) (v : Val) →
        ev fuel prog (bodyEnv env fl) tm ≡ just v →
        evArms fuel prog env irArms tag payload ≡ just v))
drive σ bound np ctx rec {tw = tw} {ws = ws} {ctxB = ctxB} {bt = bt} w fl ._ ._
    ps k1 irArms ss k2 tag payload sp eqP eqE
    (pkHead {c = c} {cs = cs} {as = as} eqD eqC eqPay _)
    with peel-walk σ bound w (here< (embTower tw) (armBodies as) sp) []
... | spB , eqPeel
    with prep-open σ bound np ctx c cs (embTower tw) (armBodies as) ps sp
           (opened ws (emb bt) spB ctxB) eqD eqPeel eqP
... | tail , eqPs , _
    with openHead rec σ (Ctor.cname c) ws (emb bt) spB ctxB tail k1 irArms ss k2
           (subst (λ zs → elabPreps rec σ zs k1 ≡ ok (irArms , ss , k2)) eqPs eqE)
... | tm , restA , _ , _ , _ , eqR , eqArms , _ , _ , _ =
    tm , k1 , spB , tmOf eqR , λ fuel prog env v eqV →
      trans (cong (λ zs → evArms fuel prog env zs tag payload) eqArms)
        (hit-ev fl fuel prog env (Ctor.cname c) tm restA tag payload v
           eqC eqPay (wraps-of fl) eqV)
drive σ bound np ctx rec w fl ._ ._ ps k1 irArms ss k2 tag payload sp eqP eqE
    (pkTail {rest2 = rest2} {c = c} {cs = cs} {tw2 = tw2} {ws2 = ws2}
       {ctx2 = ctx2} {bt2 = bt2} {as = as} eqD w2 ¬eq pk)
    with peel-walk σ bound w2 (here< (embTower tw2) (armBodies as) sp) []
... | spB , eqPeel
    with prep-open σ bound np ctx c cs (embTower tw2) (armBodies as) ps sp
           (opened ws2 (emb bt2) spB ctx2) eqD eqPeel eqP
... | tail , eqPs , eqTail
    with openHead rec σ (Ctor.cname c) ws2 (emb bt2) spB ctx2 tail k1 irArms ss k2
           (subst (λ zs → elabPreps rec σ zs k1 ≡ ok (irArms , ss , k2)) eqPs eqE)
... | tmS , restA , _ , _ , kB , _ , eqArms , ss2 , kR , eqTE
    with drive σ bound np ctx rec w fl cs as tail kB restA ss2 kR tag payload
           (rest< (embTower tw2) (armBodies as) sp) eqTail eqTE pk
... | tm , kHit , spB , eqTm , step =
    tm , kHit , spB , eqTm , λ fuel prog env v eqV →
      trans (cong (λ zs → evArms fuel prog env zs tag payload) eqArms)
        (trans (arm-miss fuel prog env (Ctor.cname c) (wrapNames ws2)
                  (wrapBody ws2 tmS) restA tag payload ¬eq)
               (step fuel prog env v eqV))

-- The derivation. `Fit` walks the telescope. An erased slot is dropped.
-- A live slot is a `Sev` in the same source environment.
------------------------------------------------------------------------

mutual
  data Fit (σ : Sig) (prog : List Fun) {n} (vs : Vec Val n) (ctx : ICtx)
      : ∀ {ℓ b} → Tm ℓ → List (Slot n) → List (SArg b) → List Val → Set
  data Sev (σ : Sig) (prog : List Fun) (ctx : ICtx)
      : ∀ {n} → Vec Val n → FTm n → Val → Set

  data Fit σ prog {n} vs ctx where
    fit[] : ∀ {ℓ b} {ty : Tm ℓ} → Fit σ prog vs ctx {ℓ} {b} ty [] [] []
    fitGone : ∀ {ℓ b} {A : Tm ℓ} {B : Tm (suc ℓ)} {t : Tm n} {sp c}
                {ss : List (Slot n)} {as : List (SArg b)} {lives} →
              Fit σ prog vs ctx B ss as lives →
              Fit σ prog vs ctx (pi erased A B) (sGone t ∷ ss) (sarg t sp c ∷ as) lives
    fitAff : ∀ {ℓ b} {A : Tm ℓ} {B : Tm (suc ℓ)} {t : FTm n} {sp v}
               {ss : List (Slot n)} {as : List (SArg b)} {lives} →
             Sev σ prog ctx vs t v →
             Fit σ prog vs ctx B ss as lives →
             Fit σ prog vs ctx (pi affine A B) (sLive t ∷ ss)
               (sarg (emb t) sp ctx ∷ as) (v ∷ lives)
    fitReuse : ∀ {ℓ b} {A : Tm ℓ} {B : Tm (suc ℓ)} {t : FTm n} {sp v}
                 {ss : List (Slot n)} {as : List (SArg b)} {lives} →
               Sev σ prog ctx vs t v →
               Fit σ prog vs ctx B ss as lives →
               Fit σ prog vs ctx (pi reuse A B) (sLive t ∷ ss)
                 (sarg (emb t) sp ctx ∷ as) (v ∷ lives)

  data Sev σ prog ctx where
    svCore : ∀ {n} {vs : Vec Val n} {t : Core n} {v} →
             sev σ vs t ≡ just v →
             Sev σ prog ctx vs (fCore t) v
    svCon : ∀ {n b ℓ} {vs : Vec Val n} {di ci} {slots : List (Slot n)}
              {as : List (SArg b)} {lives} {d : DataDecl} {c : Ctor}
              {rest : Tm ℓ} {v} →
            lookupData σ di ≡ ok d →
            lookupCtor d ci ≡ ok c →
            dropTo (nparams d) (Ctor.ctype c) ≡ ok (ℓ , rest) →
            Fit σ prog vs ctx rest slots as lives →
            v ≡ conV (DataDecl.dname d) (Ctor.cname c) lives →
            Sev σ prog ctx vs (fCon di ci slots) v
    svCall : ∀ {n m b} {vs : Vec Val n} {vsB : Vec Val m} {i}
               {slots : List (Slot n)} {as : List (SArg b)} {lives}
               {d : Def} {fun : Fun} {ctxB : ICtx} {penv : Env}
               {body : FTm m} {fuelB kB : ℕ} {v} →
             lookupDef σ i ≡ ok d →
             Def.dmode d ≡ run →
             resolve prog (Def.dname d) ≡ just fun →
             Fit σ prog vs ctx (Def.dtype d) slots as lives →
             bindParams [] (Fun.params fun) lives ≡ just penv →
             Rel vsB ctxB penv →
             Sev σ prog ctxB vsB body v →
             size (emb body) ≤ fuelB →
             termOf (elab fuelB σ kB ctxB (emb body)) ≡ ok (Fun.body fun) →
             Sev σ prog ctx vs (fCall i slots) v
    -- The scrutinee's layout is a declared data type. One arm is the
    -- tag. Its body is a `Sev` in the field environment.
    svMatch : ∀ {n m : ℕ} {vs : Vec Val n} {scr : FTm n} {arms : List (ArmF n)}
                {vScr v : Val} {tag : String} {payload : List Val}
                {d : DataDecl} {c : Ctor} {cs : List Ctor}
                {ℓ kd : ℕ} {rest : Tm ℓ} {tw : Tower n kd} {ws : List Wrap}
                {ctxB : ICtx} {bt : FTm m} {lives : List Val} {fs : List Fld}
                {w : Walk σ ctx rest tw ws ctxB bt} {fl : Fill w lives fs} →
              Sev σ prog ctx vs scr vScr →
              shape vScr ≡ just (tag , payload) →
              (∀ {fuel k etm elay ess k1} →
                 elab fuel σ k ctx (emb scr) ≡ ok (mkE etm elay ess , k1) →
                 dataKey elay ≡ ok (DataDecl.dname d)) →
              findData σ (DataDecl.dname d) ≡ ok d →
              DataDecl.ctors d ≡ c ∷ cs →
              ArmsW σ (nparams d) ctx (c ∷ cs) arms →
              Pick σ (nparams d) ctx tag payload w fl (c ∷ cs) arms →
              Sev σ prog ctxB (bodyVs fl vs) bt v →
              Sev σ prog ctx vs (fMatch scr arms) v

mutual
  depth : ∀ {σ prog ctx n} {vs : Vec Val n} {t : FTm n} {v : Val} →
          Sev σ prog ctx vs t v → ℕ
  depth (svCore _) = zero
  depth (svCon _ _ _ ft _) = depthFit ft
  depth (svCall _ _ _ ft _ _ sv _ _) = suc (depthFit ft ⊔ depth sv)
  depth (svMatch svS _ _ _ _ _ _ svB) = depth svS ⊔ depth svB

  depthFit : ∀ {σ prog n} {vs : Vec Val n} {ctx : ICtx} {ℓ b} {ty : Tm ℓ}
      {ss : List (Slot n)} {as : List (SArg b)} {lives : List Val} →
    Fit σ prog {n} vs ctx {ℓ} {b} ty ss as lives → ℕ
  depthFit fit[] = zero
  depthFit (fitGone ft) = depthFit ft
  depthFit (fitAff sv ft) = depth sv ⊔ depthFit ft
  depthFit (fitReuse sv ft) = depth sv ⊔ depthFit ft

args-same : ∀ {σ prog n} {vs : Vec Val n} {ctx : ICtx} {ℓ b₁ b₂}
    {ty : Tm ℓ} {slots : List (Slot n)} {lives : List Val}
    {col : List (SArg b₁)} {as : List (SArg b₂)} →
  Fit σ prog {n} vs ctx {ℓ} {b₂} ty slots as lives →
  IsArgs ctx slots col →
  SameArgs ty col as
args-same fit[] ia[] = sa[]
args-same (fitGone ft) (ia∷ ia) = saDrop (args-same ft ia)
args-same (fitAff sv ft) (ia∷ ia) = saAff (args-same ft ia)
args-same (fitReuse sv ft) (ia∷ ia) = saReuse (args-same ft ia)

------------------------------------------------------------------------
-- Preservation. Induction is on `Sev`. The elaborator fuel is a bound
-- on the embedded term. The evaluator fuel is a bound on call depth.
------------------------------------------------------------------------

mutual
  runs : ∀ {n} (σ : Sig) (vs : Vec Val n) (ctx : ICtx) (env : Env)
      (prog : List Fun) (t : FTm n) (fuel k efuel : ℕ) (v : Val) (ir : Term)
      (sv : Sev σ prog ctx vs t v) →
    Rel vs ctx env →
    size (emb t) ≤ fuel →
    depth sv ≤ efuel →
    termOf (elab fuel σ k ctx (emb t)) ≡ ok ir →
    ev efuel prog env ir ≡ just v
  runs σ vs ctx env prog t zero k efuel v ir sv rel le dle eqT =
    ⊥-elim (fail≢ok eqT)
  runs σ vs ctx env prog .(fCore core) (suc f) k efuel v ir
      (svCore {t = core} eqS) rel le _ eqT =
    pres σ vs ctx env prog core (suc f) k efuel v ir le rel eqS eqT
  runs {n} σ vs ctx env prog .(fCon di ci slots) (suc f) k efuel v ir
      (svCon {di = di} {ci = ci} {slots = slots} {as = as} {lives = lives}
         {d = d} {c = c} {rest = rest} eqD eqC eqR ft eqV)
      rel le dle eqT = packCon (con-pack f σ k ctx di ci slots)
    where
    packCon : ConPack f σ k ctx di ci slots → ev efuel prog env ir ≡ just v
    packCon (mkPack args eqElab okArgs) =
      let rec : Child
          rec u c' k' = elab f σ k' c' u
          eqAll =
            trans (trans eqElab
              (finishCtor-args rec σ di ci k d c rest args as eqD eqC eqR
                (args-same ft okArgs)))
              (finish-zip rec σ di ci k d c rest as eqD eqC eqR)
          got = takeZip rec σ d c rest as k
                  (elab (suc f) σ k ctx (embAcc (ctor {n} di ci) slots)) ir
                  eqAll eqT
      in ev-finish efuel prog env ir
           (Con (DataDecl.dname d) (Ctor.cname c) (Taken.ts got)) v
           (Taken.eqI got)
           (trans (ev-con-just efuel prog env (DataDecl.dname d) (Ctor.cname c)
                    (Taken.ts got) lives
                    (zip-eval σ vs ctx env prog (ctor {n} di ci) f k efuel ft rel le dle
                      (Taken.eqZ got)))
                  (cong just (sym eqV)))
  runs {n} σ vs ctx env prog .(fCall i slots) (suc f) k efuel v ir
      (svCall {_} {_} {_} {_} {vsB = vsB} {i = i} {slots = slots} {as = as}
         {lives = lives} {d = d} {fun = fun} {ctxB = ctxB} {penv = penv}
         {body = body} {fuelB = fuelB} {kB = kB} {_}
         eqD eqM eqR ft eqB relB svB leB eqBody)
      rel le dle eqT = packCall (def-pack f σ k ctx i slots) (open-suc dle)
    where
    packCall : DefPack f σ k ctx i slots →
             Σ ℕ (λ m → efuel ≡ suc m × (depthFit ft ⊔ depth svB) ≤ m) →
             ev efuel prog env ir ≡ just v
    packCall (mkPack args eqElab okArgs) (m , refl , leMax) =
      let rec : Child
          rec u c' k' = elab f σ k' c' u
          eqAll =
            trans (trans eqElab
              (finishDef-args rec σ i k d args as eqD eqM
                (args-same ft okArgs)))
              (finish-call rec σ i k d as eqD eqM)
          got = takeCall rec σ d as k
                  (elab (suc f) σ k ctx (embAcc (def {n} i) slots)) ir
                  eqAll eqT
          evArgs =
            zip-eval σ vs ctx env prog (def {n} i) f k (suc m) ft rel le
              (m≤n⇒m≤1+n (≤-⊔ˡ leMax)) (TakenC.eqZ got)
          evBody =
            runs σ vsB ctxB penv prog body fuelB kB m v (Fun.body fun) svB
              relB leB (≤-⊔ʳ leMax) eqBody
      in ev-finish (suc m) prog env ir (Call (Def.dname d) (TakenC.ts got)) v
           (TakenC.eqI got)
           (ev-call m prog env (Def.dname d) (TakenC.ts got) lives fun penv v
             evArgs eqR eqB evBody)
  runs {n} σ vs ctx env prog .(fMatch scr arms) (suc f) k efuel v ir
      (svMatch {scr = scr} {arms = arms} {vScr = vScr} {tag = tag}
         {payload = payload} {d = d} {c = c} {cs = cs}
         {ctxB = ctxB} {bt = bt} {w = w} {fl = fl}
         svS eqSh layOk eqF eqCs aw pk svB)
      rel le dle eqT =
    use (prep-arms σ bound (nparams d) ctx (c ∷ cs) arms aw sp)
    where
    e = emb scr
    mot = var (F.zero {n})
    bs = armBodies arms
    bound = suc (size e + size mot + sumSize bs)
    sp = abc-c (size e) (size mot) (sumSize bs)
    use : Σ (List (Prep bound)) (λ ps →
            prepAll σ bound (nparams d) (c ∷ cs) bs sp ctx ≡ ok ps
            × Shape bound ps) →
          ev efuel prog env ir ≡ just v
    use (ps , eqP , _) =
      useChase (chase f σ k ctx e mot (armDepths arms) bs ir d c cs ps
                  (layOk {fuel = f} {k = k}) eqF eqCs eqP (motive-zero {n} σ) eqT)
      where
      useChase : Σ Term (λ etm → Σ (List Arm) (λ irArms →
                   ir ≡ Match etm irArms
                   × termOf (elab f σ k ctx e) ≡ ok etm
                   × Σ ℕ (λ k1 → Σ (List Fun) (λ ss → Σ ℕ (λ k2 →
                       elabPreps (λ u c' k' → elab f σ k' c' u) σ ps k1
                         ≡ ok (irArms , ss , k2)))))) →
                 ev efuel prog env ir ≡ just v
      useChase (etm , irArms , eqIr , eqScr , k1 , ssF , k2 , eqPre) =
        useDrive (drive σ bound (nparams d) ctx (λ u c' k' → elab f σ k' c' u)
                    w fl (c ∷ cs) arms ps k1 irArms ssF k2 tag payload sp
                    eqP eqPre pk)
        where
        useDrive : Σ Term (λ tm → Σ ℕ (λ kHit →
                     size (emb bt) < bound
                     × termOf (elab f σ kHit ctxB (emb bt)) ≡ ok tm
                     × ∀ (fuel : ℕ) (prog : List Fun) (env : Env) (v : Val) →
                         ev fuel prog (bodyEnv env fl) tm ≡ just v →
                         evArms fuel prog env irArms tag payload ≡ just v)) →
                   ev efuel prog env ir ≡ just v
        useDrive (tm , kHit , spB , eqBody , step) =
          ev-finish efuel prog env ir (Match etm irArms) v eqIr
            (ev-match efuel prog env etm irArms vScr tag payload v
              (runs σ vs ctx env prog scr f k efuel vScr etm svS rel
                 (smaller-fuel (abc-a (size e) (size mot) (sumSize bs)) le)
                 (≤-⊔ˡ dle) eqScr)
              eqSh
              (step efuel prog env v
                (runs σ (bodyVs fl vs) ctxB (bodyEnv env fl) prog bt f kHit
                   efuel v tm svB (supRel rel fl) (smaller-fuel spB le)
                   (≤-⊔ʳ dle) eqBody)))

  zip-eval : ∀ {n ℓ b}
      {ty : Tm ℓ} {slots : List (Slot n)} {as : List (SArg b)} {lives : List Val}
      {ts : List Term} {ssF : List Fun} {k₂ : ℕ} {lay : Layout}
      (σ : Sig) (vs : Vec Val n) (ctx : ICtx) (env : Env) (prog : List Fun)
      (acc : Tm n) (f k efuel : ℕ)
      (ft : Fit σ prog vs ctx ty slots as lives) →
    Rel vs ctx env →
    size (embAcc acc slots) ≤ suc f →
    depthFit ft ≤ efuel →
    zipLive (λ u c' k' → elab f σ k' c' u) σ ty as k ≡ ok (ts , ssF , k₂ , lay) →
    evList efuel prog env ts ≡ just lives
  zip-eval {ty = ty} σ vs ctx env prog acc f k efuel fit[] rel le dle eqZ =
    let rec : Child
        rec u c' k' = elab f σ k' c' u
    in subst (λ zs → evList efuel prog env zs ≡ just [])
         (sym (proj₁ (nil-inv {ty = ty} rec σ eqZ))) refl
  zip-eval σ vs ctx env prog acc f k efuel (fitGone {A = A} {B = B} {t = t} {sp = sp} {c = c} ft)
      rel le dle eqZ =
    zip-eval σ vs ctx env prog (app acc t) f k efuel ft rel le dle
      (trans (sym (zip-drop (λ u c' k' → elab f σ k' c' u) σ A B t sp c _ k)) eqZ)
  zip-eval σ vs ctx env prog acc f k efuel (fitAff {A = A} {B = B} {t = t} {sp = sp} sv ft)
      rel le dle eqZ =
    openLive σ vs ctx env prog acc f k efuel affine A B t sp sv ft refl rel le
      (≤-⊔ˡ dle) (≤-⊔ʳ dle) eqZ
  zip-eval σ vs ctx env prog acc f k efuel (fitReuse {A = A} {B = B} {t = t} {sp = sp} sv ft)
      rel le dle eqZ =
    openLive σ vs ctx env prog acc f k efuel reuse A B t sp sv ft refl rel le
      (≤-⊔ˡ dle) (≤-⊔ʳ dle) eqZ

  openLive : ∀ {n ℓ b}
      {v : Val} {ss : List (Slot n)} {as : List (SArg b)} {lives : List Val}
      {ts : List Term} {ssF : List Fun} {k₂ : ℕ} {lay : Layout}
      (σ : Sig) (vs : Vec Val n) (ctx : ICtx) (env : Env) (prog : List Fun)
      (acc : Tm n) (f k efuel : ℕ) (q : Qty) (A : Tm ℓ) (B : Tm (suc ℓ))
      (t : FTm n) (sp : size (emb t) < b)
      (sv : Sev σ prog ctx vs t v)
      (ft : Fit σ prog vs ctx B ss as lives) →
    eqQty q erased ≡ false →
    Rel vs ctx env →
    size (embAcc acc (sLive t ∷ ss)) ≤ suc f →
    depth sv ≤ efuel →
    depthFit ft ≤ efuel →
    zipLive (λ u c' k' → elab f σ k' c' u) σ (pi q A B)
      (sarg (emb t) sp ctx ∷ as) k ≡ ok (ts , ssF , k₂ , lay) →
    evList efuel prog env ts ≡ just (v ∷ lives)
  openLive {v = v} {ss = ss} {as = as} {lives = lives}
      {ts = ts} {ssF = ssF} {k₂ = k₂} {lay = lay}
      σ vs ctx env prog acc f k efuel q A B t sp sv ft eqQ rel le dle dft eqZ =
    go (elab f σ k ctx (emb t)) refl
      (trans (sym (zip-step (λ u c' k' → elab f σ k' c' u) σ q A B (emb t) sp ctx as k eqQ)) eqZ)
    where
    go : ∀ r → r ≡ elab f σ k ctx (emb t) →
         zipNext (λ u c' k' → elab f σ k' c' u) σ B as r ≡ ok (ts , ssF , k₂ , lay) →
         evList efuel prog env ts ≡ just (v ∷ lives)
    go (fail _) eqR eq = ⊥-elim (fail≢ok eq)
    go (ok (mkE tm clay ss₁ , k₁)) eqR eq =
      liveTail (zipLive (λ u c' k' → elab f σ k' c' u) σ B as k₁) refl
      where
      liveTail : (w : Result (List Term × List Fun × ℕ × Layout)) →
                 w ≡ zipLive (λ u c' k' → elab f σ k' c' u) σ B as k₁ →
                 evList efuel prog env ts ≡ just (v ∷ lives)
      liveTail (fail _) eqW =
        ⊥-elim (fail≢ok (trans (sym (cong (zipJoin tm ss₁ k₁) (sym eqW))) eq))
      liveTail (ok (ts' , _ , _ , _)) eqW =
        let eqJ = trans (cong (zipJoin tm ss₁ k₁) eqW) eq
            eqTs = proj₁ (open4 (ok-inj eqJ))
        in subst (λ zs → evList efuel prog env zs ≡ just (v ∷ lives)) eqTs
             (ev-list-cons efuel prog env tm ts' v lives
               (runs σ vs ctx env prog t f k efuel v tm sv rel
                 (smaller-fuel (arg-under acc (sLive t) ss) le) dle
                 (tmOf (sym eqR)))
               (zip-eval σ vs ctx env prog (app acc (emb t)) f k₁ efuel ft rel le dft
                 (sym eqW)))

toIR-runs : ∀ {n} (σ : Sig) (vs : Vec Val n) (ctx : ICtx) (env : Env)
    (prog : List Fun) (t : FTm n) (k efuel : ℕ) (v : Val) (ir : Term)
    (sv : Sev σ prog ctx vs t v) →
  Rel vs ctx env →
  depth sv ≤ efuel →
  termOf (elaborate σ k ctx (emb t)) ≡ ok ir →
  ev efuel prog env ir ≡ just v
toIR-runs σ vs ctx env prog t k efuel v ir sv rel dle eq =
  runs σ vs ctx env prog t (size (emb t)) k efuel v ir sv rel ≤-refl dle eq

toIR-runs-closed : ∀ (σ : Sig) (prog : List Fun) (t : FTm 0) (k efuel : ℕ)
    (v : Val) (ir : Term) (sv : Sev σ prog [] V.[] t v) →
  depth sv ≤ efuel →
  termOf (elaborate σ k [] (emb t)) ≡ ok ir →
  ev efuel prog [] ir ≡ just v
toIR-runs-closed σ prog t k efuel v ir sv =
  toIR-runs σ V.[] [] [] prog t k efuel v ir sv r[]

-- A successful constructor elaboration has layout `dataL` of the data name.
lay-proj : ∀ {a b : E × ℕ} → a ≡ b → E.elay (proj₁ a) ≡ E.elay (proj₁ b)
lay-proj refl = refl

con-lay-step : ∀ {n} (f : ℕ) (σ : Sig) (k : ℕ) (ctx : ICtx) (di ci : ℕ)
    (slots : List (Slot n)) (nm cn : String) {b}
    (args : List (SArg b)) (z : Result (List Term × List Fun × ℕ × Layout))
    {etm : Term} {elay : Layout} {ess : List Fun} {k1 : ℕ} →
  elab (suc f) σ k ctx (emb (fCon di ci slots)) ≡ mkCon nm cn z →
  elab (suc f) σ k ctx (emb (fCon di ci slots)) ≡ ok (mkE etm elay ess , k1) →
  dataKey elay ≡ ok nm
con-lay-step f σ k ctx di ci slots nm cn args z {elay = elay} eqM eqE = go z refl eqM
  where
  go : (r : Result (List Term × List Fun × ℕ × Layout)) → r ≡ z →
       elab (suc f) σ k ctx (emb (fCon di ci slots)) ≡ mkCon nm cn r →
       dataKey elay ≡ ok nm
  go (fail _) eqR eq rewrite sym eqR = ⊥-elim (fail≢ok (trans (sym eq) eqE))
  go (ok (ts , ss , k' , lay)) eqR eq rewrite sym eqR =
    cong dataKey (lay-proj (ok-inj (trans (sym eqE) eq)))

con-lay : ∀ {n} (f : ℕ) (σ : Sig) (k : ℕ) (ctx : ICtx) (di ci : ℕ)
    (slots : List (Slot n)) (d : DataDecl) (c : Ctor) {ℓ} {rest : Tm ℓ}
    {etm : Term} {elay : Layout} {ess : List Fun} {k1 : ℕ} →
  lookupData σ di ≡ ok d →
  lookupCtor d ci ≡ ok c →
  dropTo (nparams d) (Ctor.ctype c) ≡ ok (ℓ , rest) →
  elab (suc f) σ k ctx (emb (fCon di ci slots)) ≡ ok (mkE etm elay ess , k1) →
  dataKey elay ≡ ok (DataDecl.dname d)
con-lay f σ k ctx di ci slots d c {rest = rest} eqD eqC eqR eqE
    with con-pack f σ k ctx di ci slots
... | mkPack args eqElab _ =
  con-lay-step f σ k ctx di ci slots (DataDecl.dname d) (Ctor.cname c) args
    (zipLive (λ u c' k' → elab f σ k' c' u) σ rest args k)
    (trans eqElab
      (finish-zip (λ u c' k' → elab f σ k' c' u) σ di ci k d c rest args eqD eqC eqR))
    eqE

-- Closed matches. `Opt` hits the second constructor. `W` is one arm
-- whose first field is erased. Both values come from `toIR-runs`.
none≢some : "none" ≢ "some"
none≢some eq = bad (∷-injectiveˡ (cong toList eq))
  where
  bad : 'n' ≡ 's' → ⊥
  bad ()

someF : FTm 0
someF = fCon 0 1 (sLive (fCore cZe) ∷ sGone (su ze) ∷ [])

ze<3 : size (ze {0}) < 3
ze<3 = s≤s {m = 1} {n = 2} (s≤s {m = 0} {n = 1} (z≤n {n = 1}))

su<3 : size (su {0} (ze {0})) < 3
su<3 = s≤s {m = 2} {n = 2}
         (s≤s {m = 1} {n = 1} (s≤s {m = 0} {n = 0} (z≤n {n = 0})))

someTy : Tm 0
someTy = pi affine nat (pi erased nat (dty 0))

someFt : Fit optSig [] {n = 0} V.[] [] {ℓ = 0} {b = 3} someTy
           (sLive (fCore cZe) ∷ sGone (su ze) ∷ [])
           (sarg (ze {0}) ze<3 [] ∷ sarg (su {0} (ze {0})) su<3 [] ∷ [])
           (natV 0 ∷ [])
someFt = fitAff {sp = ze<3} (svCore refl) (fitGone {sp = su<3} fit[])

someSv : Sev optSig [] [] V.[] someF (conV "Opt" "some" (natV 0 ∷ []))
someSv = svCon refl refl refl someFt refl

opt-key : ∀ {fuel k etm elay ess k1} →
  elab fuel optSig k [] (emb someF) ≡ ok (mkE etm elay ess , k1) →
  dataKey elay ≡ ok "Opt"
opt-key {fuel} {k} {etm = etm} {elay = elay} {ess = ess} {k1 = k1} eq = go fuel eq
  where
  go : (f : ℕ) →
       elab f optSig k [] (emb someF) ≡ ok (mkE etm elay ess , k1) →
       dataKey elay ≡ ok "Opt"
  go zero p = ⊥-elim (fail≢ok p)
  go (suc f) p =
    con-lay f optSig k [] 0 1 (sLive (fCore cZe) ∷ sGone (su {0} (ze {0})) ∷ [])
      optDecl (mkCtor "some" someTy) refl refl refl p

someBody : FTm 2
someBody = fCore (cVar (F.suc (F.zero {0})))

b0 : String
b0 = fresh []

b1 : String
b1 = fresh (live b0 natL ∷ [])

someCtx : ICtx
someCtx = live b1 opaqueL ∷ live b0 natL ∷ []

someWs : List Wrap
someWs = wLive b0 ∷ wGone b1 ∷ []

someW : Walk optSig [] {0} someTy {0} {2}
          (below (below (top someBody))) someWs someCtx someBody
someW = wLive refl refl (wGone (wTop eDty))

someFs : List Fld
someFs = (b0 , natV 0 , natL , liveK) ∷ (b1 , erasedV , opaqueL , goneK) ∷ []

someFl : Fill someW (natV 0 ∷ []) someFs
someFl = fLive {v = natV 0} (fGone fTop)

noneW : Walk optSig [] {0} (dty {0} 0) {0} {0} (top (fCore cZe)) [] [] {0}
        (fCore cZe)
noneW = wTop eDty

noneArm : ArmF 0
noneArm = mkArm "none" (top (fCore cZe))

someArm : ArmF 0
someArm = mkArm "some" (below (below (top someBody)))

optArms : ArmsW optSig 0 [] (DataDecl.ctors optDecl) (noneArm ∷ someArm ∷ [])
optArms = aw∷ refl noneW (aw∷ refl someW aw[])

optPick : Pick optSig 0 [] "some" (natV 0 ∷ []) someW someFl
            (DataDecl.ctors optDecl) (noneArm ∷ someArm ∷ [])
optPick = pkTail refl noneW none≢some (pkHead refl refl refl aw[])

optBody : Sev optSig [] someCtx (erasedV V.∷ natV 0 V.∷ V.[]) someBody (natV 0)
optBody = svCore refl

optF : FTm 0
optF = fMatch someF (noneArm ∷ someArm ∷ [])

optSv : Sev optSig [] [] V.[] optF (natV 0)
optSv = svMatch someSv refl
  (λ {fuel} {k} {etm = etm} {elay = elay} {ess = ess} {k1 = k1} eq →
     opt-key {fuel} {k} {etm = etm} {elay = elay} {ess = ess} {k1 = k1} eq)
  refl refl optArms optPick optBody

optIr : Term
optIr = Match (Con "Opt" "some" (Ze ∷ []))
          ( arm "none" [] Ze
          ∷ arm "some" ("b0" ∷ []) (Let "b1" erasedL affineG Ze (Var "b0"))
          ∷ [])

opt-ir : termOf (elaborate optSig 0 [] (emb optF)) ≡ ok optIr
opt-ir = refl

opt-pres : ev 0 [] [] optIr ≡ just (natV 0)
opt-pres = toIR-runs-closed optSig [] optF 0 0 (natV 0) optIr optSv ≤-refl opt-ir

wF : FTm 0
wF = fCon 0 0 (sGone ze ∷ sLive (fCore (cSu cZe)) ∷ [])

wTy : Tm 0
wTy = pi erased nat
        (pi affine nat (app (dty 0) (var (F.suc {1} (F.zero {0})))))

wFt : Fit wSig [] {n = 0} V.[] [] {ℓ = 0} {b = 3} wTy
        (sGone ze ∷ sLive (fCore (cSu cZe)) ∷ [])
        (sarg (ze {0}) ze<3 [] ∷ sarg (su {0} (ze {0})) su<3 [] ∷ [])
        (natV 1 ∷ [])
wFt = fitGone {sp = ze<3} (fitAff {sp = su<3} (svCore refl) fit[])

wSv : Sev wSig [] [] V.[] wF (conV "W" "wk" (natV 1 ∷ []))
wSv = svCon refl refl refl wFt refl

w-key : ∀ {fuel k etm elay ess k1} →
  elab fuel wSig k [] (emb wF) ≡ ok (mkE etm elay ess , k1) →
  dataKey elay ≡ ok "W"
w-key {fuel} {k} {etm = etm} {elay = elay} {ess = ess} {k1 = k1} eq = go fuel eq
  where
  go : (f : ℕ) →
       elab f wSig k [] (emb wF) ≡ ok (mkE etm elay ess , k1) →
       dataKey elay ≡ ok "W"
  go zero p = ⊥-elim (fail≢ok p)
  go (suc f) p =
    con-lay f wSig k [] 0 0
      (sGone (ze {0}) ∷ sLive (fCore (cSu cZe)) ∷ [])
      wDecl (mkCtor "wk" wTy) refl refl refl p

wBody : FTm 2
wBody = fCore (cVar (F.zero {1}))

wb0 : String
wb0 = fresh []

wb1 : String
wb1 = fresh (live wb0 opaqueL ∷ [])

wCtx : ICtx
wCtx = live wb1 natL ∷ live wb0 opaqueL ∷ []

wWs : List Wrap
wWs = wGone wb0 ∷ wLive wb1 ∷ []

wW : Walk wSig [] {0} wTy {0} {2} (below (below (top wBody))) wWs wCtx wBody
wW = wGone (wLive refl refl (wTop eApp))

wFs : List Fld
wFs = (wb0 , erasedV , opaqueL , goneK) ∷ (wb1 , natV 1 , natL , liveK) ∷ []

wFl : Fill wW (natV 1 ∷ []) wFs
wFl = fGone (fLive {v = natV 1} fTop)

wArm : ArmF 0
wArm = mkArm "wk" (below (below (top wBody)))

wArms : ArmsW wSig 0 [] (DataDecl.ctors wDecl) (wArm ∷ [])
wArms = aw∷ refl wW aw[]

wPick : Pick wSig 0 [] "wk" (natV 1 ∷ []) wW wFl
          (DataDecl.ctors wDecl) (wArm ∷ [])
wPick = pkHead refl refl refl aw[]

wBodySv : Sev wSig [] wCtx (natV 1 V.∷ erasedV V.∷ V.[]) wBody (natV 1)
wBodySv = svCore refl

wMatchF : FTm 0
wMatchF = fMatch wF (wArm ∷ [])

wMatchSv : Sev wSig [] [] V.[] wMatchF (natV 1)
wMatchSv = svMatch wSv refl
  (λ {fuel} {k} {etm = etm} {elay = elay} {ess = ess} {k1 = k1} eq →
     w-key {fuel} {k} {etm = etm} {elay = elay} {ess = ess} {k1 = k1} eq)
  refl refl wArms wPick wBodySv

wIr : Term
wIr = Match (Con "W" "wk" (Su Ze ∷ []))
        (arm "wk" ("b1" ∷ []) (Let "b0" erasedL affineG Ze (Var "b1")) ∷ [])

w-ir : termOf (elaborate wSig 0 [] (emb wMatchF)) ≡ ok wIr
w-ir = refl

w-pres : ev 0 [] [] wIr ≡ just (natV 1)
w-pres = toIR-runs-closed wSig [] wMatchF 0 0 (natV 1) wIr wMatchSv ≤-refl w-ir

-- A run calling a run. `use` drops its erased argument and calls `id`
-- on the live one. The evaluator spends one fuel unit on each `Call`.
runProg : List Fun
runProg = idFun ∷ useFun ∷ []

idCtx : ICtx
idCtx = live (fresh []) natL ∷ []

idVs : Vec Val 1
idVs = natV 0 V.∷ V.[]

idRel : Rel idVs idCtx ((fresh [] , natV 0) ∷ [])
idRel = rLive {lay = natL} {v = natV 0} r[]

idBodyF : FTm 1
idBodyF = fCore (cVar (F.zero {0}))

idBodySv : Sev runSig runProg idCtx idVs idBodyF (natV 0)
idBodySv = svCore refl

idLe : size (emb idBodyF) ≤ 1
idLe = ≤-refl {x = 1}

idBodyEq : termOf (elab 1 runSig 0 idCtx (emb idBodyF)) ≡ ok (Var "b0")
idBodyEq = refl

var<2 : size (var (F.zero {1})) < 2
var<2 = s≤s {m = 1} {n = 1} (s≤s {m = 0} {n = 0} (z≤n {n = 0}))

useCtx : ICtx
useCtx = live (fresh (gone ∷ [])) natL ∷ gone ∷ []

useVs : Vec Val 2
useVs = natV 0 V.∷ erasedV V.∷ V.[]

useRel : Rel useVs useCtx ((fresh (gone ∷ []) , natV 0) ∷ [])
useRel = rLive {lay = natL} {v = natV 0} (rGone r[])

useBodyF : FTm 2
useBodyF = fCall 0 (sLive (fCore (cVar (F.zero {1}))) ∷ [])

idArgFt : Fit runSig runProg {n = 2} useVs useCtx {ℓ = 0} {b = 2} idTy
            (sLive (fCore (cVar (F.zero {1}))) ∷ [])
            (sarg (var (F.zero {1})) var<2 useCtx ∷ [])
            (natV 0 ∷ [])
idArgFt = fitAff {sp = var<2} (svCore refl) fit[]

useBodySv : Sev runSig runProg useCtx useVs useBodyF (natV 0)
useBodySv = svCall {d = mkDef "id" run idTy idBody} {fun = idFun}
  {ctxB = idCtx} {penv = (fresh [] , natV 0) ∷ []} {body = idBodyF}
  {fuelB = 1} {kB = 0}
  refl refl refl idArgFt refl idRel idBodySv idLe idBodyEq

useLe : size (emb useBodyF) ≤ 3
useLe = ≤-refl {x = 3}

useBodyEq : termOf (elab 3 runSig 0 useCtx (emb useBodyF)) ≡ ok (Call "id" (Var "b1" ∷ []))
useBodyEq = refl

useF : FTm 0
useF = fCall 1 (sGone (su {0} (ze {0})) ∷ sLive (fCore cZe) ∷ [])

useFt : Fit runSig runProg {n = 0} V.[] [] {ℓ = 0} {b = 3} useTy
          (sGone (su {0} (ze {0})) ∷ sLive (fCore cZe) ∷ [])
          (sarg (su {0} (ze {0})) su<3 [] ∷ sarg (ze {0}) ze<3 [] ∷ [])
          (natV 0 ∷ [])
useFt = fitGone {sp = su<3} (fitAff {sp = ze<3} (svCore refl) fit[])

useSv : Sev runSig runProg [] V.[] useF (natV 0)
useSv = svCall {d = mkDef "use" run useTy useBody} {fun = useFun}
  {ctxB = useCtx} {penv = (fresh (gone ∷ []) , natV 0) ∷ []}
  {body = useBodyF} {fuelB = 3} {kB = 0}
  refl refl refl useFt refl useRel useBodySv useLe useBodyEq

useIr : Term
useIr = Call "use" (Ze ∷ [])

use-ir : termOf (elaborate runSig 0 [] (emb useF)) ≡ ok useIr
use-ir = refl

use-pres : ev 2 runProg [] useIr ≡ just (natV 0)
use-pres = toIR-runs-closed runSig runProg useF 0 2 (natV 0) useIr useSv ≤-refl use-ir

