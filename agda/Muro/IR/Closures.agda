------------------------------------------------------------------------
-- The closure image: the `closures: true` path of `Muro.IR.elaborate`
-- and the closure rules of `Muro.IR.Eval`, for the λ fragment.
--
-- `Muro.IR` is the default image (`closures: false`): a value λ is
-- c:lambda there and nothing in its `Term` is a closure. This module
-- is the other image. It has its own term and layout types, so the
-- default image and its proofs are unchanged.
--
--   `CLay`   `:nat`, `:unit`, `:opaque`, and `{:fn, arg, ret}`.
--   `CTerm`  `{:var, x}`, `{:let, x, lay, grade, v, b}`, `:ze`,
--            `{:su, t}`, `:tt`, `{:lam, x, lay, grade, body}`, and
--            `{:appv, fun, arg}`.
--   `CVal`   `{:nat, n}`, `:tt`, and `{:clo, env, x, body}`.
--
-- Elaboration mirrors `apply/5`, `apply_name/5`, `apply_value/5`,
-- `elab_form/4` (`:ze`, `{:su, _}`, `:one`, `{:lam, ...}`),
-- `bind_layout/2`, `bad_head/1`, and the `closures: true` clause of
-- `layout_of/2` for Π:
--
--   * A spine argument keeps the context it was written in.
--   * A λ at the head of a spine consumes one argument. An erased λ
--     drops the argument and its domain and elaborates the body with
--     the binder `cGone`. A live λ is a `Let` of the argument.
--   * A λ with no argument is a value. An erased value λ is its body
--     with the binder `cGone`. A live value λ is `Lam`, at layout
--     `fnL dom body`.
--   * A live variable applied to arguments is `Appv` once per
--     argument, while the layout is `fnL` or `opaqueL`. Any other
--     layout is c:lambda. A `cGone` variable is c:erased.
--   * Any other head with arguments is elaborated as a value and then
--     applied the same way. A machine or stream head is refused first.
--   * A Π layout skips an erased Π and is `fnL` of the two halves
--     otherwise.
--
-- Binder names are `cfresh`: "b" and the decimal length of the
-- context, as `Muro.IR.fresh`. Elixir keeps the source names; both
-- are fresh for the context they bind in.
--
-- Not mirrored here, and refused with "c:unsupported": `def`, `ctor`,
-- and every other source former (pairs, matches, words, streams,
-- `finish_closure`, `consume`, `wrap_inner`, data layouts). No form in
-- this fragment generates a step function, so the step list and the
-- step counter are not carried.
--
-- Evaluation mirrors `Muro.IR.Eval`: call by value, `Lam` closes over
-- the whole environment, and `Appv` evaluates the function, then the
-- argument, then spends one unit of fuel and runs the body in the
-- closure environment extended with the argument. Fuel is spent on
-- `Appv` only. Lookup is last-wins.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.IR.Closures where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Base as F
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Nat.Show using (charsInBase)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String; fromList)
open import Data.String.Properties using (_≟_)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Muro.Base
open import Muro.Syntax
open import Muro.IR using (IRGrade; linearG; affineG; reuseG; qtyGrade; badHead; size)

------------------------------------------------------------------------
-- Image.
------------------------------------------------------------------------

data CLay : Set where
  natL unitL opaqueL : CLay
  fnL : CLay → CLay → CLay

data CTerm : Set where
  Var  : String → CTerm
  Let  : String → CLay → IRGrade → CTerm → CTerm → CTerm
  Ze   : CTerm
  Su   : CTerm → CTerm
  Tt   : CTerm
  Lam  : String → CLay → IRGrade → CTerm → CTerm
  Appv : CTerm → CTerm → CTerm

------------------------------------------------------------------------
-- Contexts. de Bruijn 0 is the head of the list.
------------------------------------------------------------------------

data CEntry : Set where
  cLive : String → CLay → CEntry
  cGone : CEntry

CCtx : Set
CCtx = List CEntry

clookup : CCtx → ℕ → Result CEntry
clookup []       _       = fail "c:unsupported"
clookup (e ∷ _)  zero    = ok e
clookup (_ ∷ es) (suc i) = clookup es i

cfresh : CCtx → String
cfresh ctx = fromList ('b' ∷ charsInBase 10 (length ctx))

------------------------------------------------------------------------
-- Layouts. `closures: true` reads a live Π as a function layout and
-- skips an erased Π. A type variable is opaque.
------------------------------------------------------------------------

layPi : Bool → Result CLay → Result CLay → Result CLay
layPi true  _  lb = lb
layPi false la lb = la >>= λ x → lb >>= λ y → ok (fnL x y)

layC : ∀ {n} → Tm n → Result CLay
layC nat = ok natL
layC unit = ok unitL
layC typ = ok opaqueL
layC empty = ok opaqueL
layC (idt _ _ _) = ok opaqueL
layC (var _) = ok opaqueL
layC (pi q A B) = layPi (eqQty q erased) (layC A) (layC B)
layC (ann e _) = layC e
layC (app f _) = layC f
layC (rwt _ _ t) = layC t
layC _ = fail "c:unsupported"

-- `bind_layout/2`: an opaque domain takes the argument's layout.
bindLay : CLay → CLay → CLay
bindLay opaqueL l = l
bindLay lay     _ = lay

------------------------------------------------------------------------
-- Elaboration.
------------------------------------------------------------------------

-- A recursive call at the predecessor fuel.
CChild : Set
CChild = ∀ {ℓ} → Tm ℓ → CCtx → Result (CTerm × CLay)

-- A spine argument and the context it was written in.
data CArg : Set where
  carg : ∀ {ℓ} → Tm ℓ → CCtx → CArg

-- `apply_value/5`.
applyValueC : CChild → CTerm → CLay → List CArg → Result (CTerm × CLay)
applyValueC rec fun lay [] = ok (fun , lay)
applyValueC rec fun (fnL _ ret) (carg a actx ∷ rest) =
  rec a actx >>= λ ae → applyValueC rec (Appv fun (proj₁ ae)) ret rest
applyValueC rec fun opaqueL (carg a actx ∷ rest) =
  rec a actx >>= λ ae → applyValueC rec (Appv fun (proj₁ ae)) opaqueL rest
applyValueC _ _ _ (_ ∷ _) = fail "c:lambda"

-- `apply_name/5` on a de Bruijn variable. A miss is c:unsupported, the
-- refusal `global/4` gives a name that is neither a definition nor a
-- constructor.
nameC : CChild → Result CEntry → List CArg → Result (CTerm × CLay)
nameC rec (ok (cLive x lay)) args = applyValueC rec (Var x) lay args
nameC _   (ok cGone) _ = fail "c:erased"
nameC _   (fail e) _ = fail e

letBody : String → CLay → IRGrade → CTerm → Result (CTerm × CLay) → Result (CTerm × CLay)
letBody x l g atm r = r >>= λ be → ok (Let x l g atm (proj₁ be) , proj₂ be)

-- `elab_form/4` on a value λ under `closures: true`.
lamForm : CChild → Bool → ∀ {ℓ} → Qty → Tm ℓ → Tm (suc ℓ) → CCtx → Result (CTerm × CLay)
lamForm rec true  q A b ctx = rec b (cGone ∷ ctx)
lamForm rec false q A b ctx =
  layC A >>= λ lay →
  rec b (cLive (cfresh ctx) lay ∷ ctx) >>= λ be →
  ok (Lam (cfresh ctx) lay (qtyGrade q) (proj₁ be) , fnL lay (proj₂ be))

-- `elab_form/4`, the forms of this fragment.
formC : CChild → ∀ {ℓ} → Tm ℓ → CCtx → Result (CTerm × CLay)
formC rec ze ctx = ok (Ze , natL)
formC rec (su u) ctx = rec u ctx >>= λ ue → ok (Su (proj₁ ue) , natL)
formC rec one ctx = ok (Tt , unitL)
formC rec (lam q A b) ctx = lamForm rec (eqQty q erased) q A b ctx
formC rec (var i) ctx = nameC rec (clookup ctx (toℕ i)) []
formC _ _ _ = fail "c:unsupported"

headC : Maybe String → Result (CTerm × CLay) → CChild → List CArg → Result (CTerm × CLay)
headC (just e) _ _ _ = fail e
headC nothing r rec args = r >>= λ e → applyValueC rec (proj₁ e) (proj₂ e) args

mutual
  -- `apply/5` under `closures: true`.
  applyC : CChild → ∀ {ℓ} → Tm ℓ → List CArg → CCtx → Result (CTerm × CLay)
  applyC rec (app f a) args ctx = applyC rec f (carg a ctx ∷ args) ctx
  applyC rec (ann e _) args ctx = applyC rec e args ctx
  applyC rec (rwt _ _ t) args ctx = applyC rec t args ctx
  applyC rec (lam q A b) (carg a actx ∷ rest) ctx =
    lamArg rec (eqQty q erased) q A b a actx rest ctx
  applyC rec (var i) args ctx = nameC rec (clookup ctx (toℕ i)) args
  applyC _ (def _) _ _ = fail "c:unsupported"
  applyC _ (ctor _ _) _ _ = fail "c:unsupported"
  applyC rec t [] ctx = formC rec t ctx
  applyC rec t (s ∷ rest) ctx = headC (badHead t) (formC rec t ctx) rec (s ∷ rest)

  -- A λ consumes one spine argument. Erased: the argument and the domain
  -- are not read. Live: the argument is a `Let` at the domain layout.
  lamArg : CChild → Bool → ∀ {ℓ m} → Qty → Tm ℓ → Tm (suc ℓ) → Tm m → CCtx
         → List CArg → CCtx → Result (CTerm × CLay)
  lamArg rec true q A b a actx rest ctx = applyC rec b rest (cGone ∷ ctx)
  lamArg rec false q A b a actx rest ctx =
    layC A >>= λ lay →
    rec a actx >>= λ ae →
    letBody (cfresh ctx) (bindLay lay (proj₂ ae)) (qtyGrade q) (proj₁ ae)
      (applyC rec b rest (cLive (cfresh ctx) (bindLay lay (proj₂ ae)) ∷ ctx))

mutual
  rc : ℕ → CChild
  rc n u c = elabC n c u

  -- `elabC (suc n)` elaborates every child at `n`.
  elabC : ℕ → CCtx → ∀ {ℓ} → Tm ℓ → Result (CTerm × CLay)
  elabC zero _ _ = fail "c:fuel"
  elabC (suc n) ctx t = applyC (rc n) t [] ctx

elaborateC : CCtx → ∀ {ℓ} → Tm ℓ → Result (CTerm × CLay)
elaborateC ctx t = elabC (size t) ctx t

------------------------------------------------------------------------
-- Evaluation.
------------------------------------------------------------------------

data CVal : Set where
  natC : ℕ → CVal
  ttC  : CVal
  cloC : List (String × CVal) → String → CTerm → CVal

CEnv : Set
CEnv = List (String × CVal)

clook : CEnv → String → Maybe CVal
clook [] _ = nothing
clook ((y , v) ∷ e) x with x ≟ y
... | yes _ = just v
... | no  _ = clook e x

sucC : Maybe CVal → Maybe CVal
sucC (just (natC n)) = just (natC (suc n))
sucC _ = nothing

mutual
  evC : ℕ → CEnv → CTerm → Maybe CVal
  evC f e (Var x) = clook e x
  evC f e Ze = just (natC 0)
  evC f e (Su t) = sucC (evC f e t)
  evC f e Tt = just ttC
  evC f e (Let x _ _ v b) = letC f e x b (evC f e v)
  evC f e (Lam x _ _ b) = just (cloC e x b)
  evC f e (Appv g a) = appvC f (evC f e g) (evC f e a)

  letC : ℕ → CEnv → String → CTerm → Maybe CVal → Maybe CVal
  letC f e x b nothing  = nothing
  letC f e x b (just v) = evC f ((x , v) ∷ e) b

  -- `appv/4`: one unit of fuel, then the body in the closure environment.
  appvC : ℕ → Maybe CVal → Maybe CVal → Maybe CVal
  appvC zero _ _ = nothing
  appvC (suc f) (just (cloC ce x b)) (just a) = evC f ((x , a) ∷ ce) b
  appvC (suc f) _ _ = nothing

runC : ℕ → Result (CTerm × CLay) → Maybe CVal
runC f (ok (tm , _)) = evC f [] tm
runC _ (fail _) = nothing

------------------------------------------------------------------------
-- Erasure. The erased argument and the erased domain are not read, at
-- the head of a spine, under a value λ, and in a Π layout. Each is
-- `refl`: the elaborator never looks at them.
------------------------------------------------------------------------

applyC-erased-irr : ∀ (rec : CChild) {ℓ m₁ m₂} (A₁ A₂ : Tm ℓ) (b : Tm (suc ℓ))
  (a₁ : Tm m₁) (a₂ : Tm m₂) (c₁ c₂ : CCtx) (rest : List CArg) (ctx : CCtx) →
  applyC rec (lam erased A₁ b) (carg a₁ c₁ ∷ rest) ctx
  ≡ applyC rec (lam erased A₂ b) (carg a₂ c₂ ∷ rest) ctx
applyC-erased-irr _ _ _ _ _ _ _ _ _ _ = refl

-- A direct erased application, alone or as the head of a longer spine.
elabC-erased-irr : ∀ m ctx {ℓ} (A₁ A₂ : Tm ℓ) (b : Tm (suc ℓ)) (a₁ a₂ : Tm ℓ) →
  elabC (suc m) ctx (app (lam erased A₁ b) a₁)
  ≡ elabC (suc m) ctx (app (lam erased A₂ b) a₂)
elabC-erased-irr _ _ _ _ _ _ _ = refl

elabC-erased-spine-irr : ∀ m ctx {ℓ} (A₁ A₂ : Tm ℓ) (b : Tm (suc ℓ)) (a₁ a₂ x : Tm ℓ) →
  elabC (suc m) ctx (app (app (lam erased A₁ b) a₁) x)
  ≡ elabC (suc m) ctx (app (app (lam erased A₂ b) a₂) x)
elabC-erased-spine-irr _ _ _ _ _ _ _ _ = refl

-- Inside a closure body. The value λ is `Lam` (or, if it is itself
-- erased, its body), and the erased application in its body drops the
-- argument at every fuel.
lam-erased-irr : ∀ m ctx q {ℓ} (A : Tm ℓ) (D₁ D₂ : Tm (suc ℓ)) (b : Tm (suc (suc ℓ)))
  (a₁ a₂ : Tm (suc ℓ)) →
  elabC m ctx (lam q A (app (lam erased D₁ b) a₁))
  ≡ elabC m ctx (lam q A (app (lam erased D₂ b) a₂))
lam-erased-irr zero _ _ _ _ _ _ _ _ = refl
lam-erased-irr (suc zero) _ affine _ _ _ _ _ _ = refl
lam-erased-irr (suc zero) _ reuse  _ _ _ _ _ _ = refl
lam-erased-irr (suc zero) _ erased _ _ _ _ _ _ = refl
lam-erased-irr (suc (suc _)) _ affine _ _ _ _ _ _ = refl
lam-erased-irr (suc (suc _)) _ reuse  _ _ _ _ _ _ = refl
lam-erased-irr (suc (suc _)) _ erased _ _ _ _ _ _ = refl

-- An erased Π contributes nothing to a function layout.
layC-erased-irr : ∀ {n} (A₁ A₂ : Tm n) (B : Tm (suc n)) →
  layC (pi erased A₁ B) ≡ layC (pi erased A₂ B)
layC-erased-irr _ _ _ = refl
