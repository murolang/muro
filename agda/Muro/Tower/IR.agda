------------------------------------------------------------------------
-- A-normal form lowering on `Muro.IR.Term` and its composition with
-- `Core 0` elaboration in `Muro.Tower`.
--
-- 1. Formalizes an A-normal form pass (`anfTerm`, `anfFun`, `anfProg`)
--    over all 14 constructors of `Muro.IR.Term`:
--      - Every operand of `Su`, `Pair`, `Con`, `Wrd`, `Call`, `Uncons`,
--        `Stream`, and every scrutinee of `Match` and `Letp` is lowered
--        to an atom (`Var`, `Ze`, `Tt`, nullary `Con`, nullary `Wrd`).
--      - Nested `Let` and `Letp` bindings in the right-hand side of a
--        live `Let` are flattened (`flatLet`).
--      - Differences from the Elixir pass `lib/muro/ir/anf.ex` (all
--        invisible to `Muro.IR.Soundness.ev`):
--          * Agda renames every binder monotonically to `%0`, `%1`, …
--            (`aName`, including positional `%0`, `%1`, … capture keys
--            on `Stream` to match `anfFun`'s renamed step parameters)
--            and maps unbound names to `"u"` (`renVar`, so `anfTerm`
--            targets closed terms), whereas `anf.ex` keeps non-clashing
--            source and parameter names, preserves free names, and
--            generates `a%n` / `x%n`.
--          * Fresh temporaries always receive `opaqueL` and `affineG`;
--            `Muro.IR.Check` layout and grade preservation are not
--            modelled here.
--          * Non-atomic operands are bound even when their normal form
--            is atomic, and an erased `Let`'s RHS is replaced by `Ze`.
--
-- 2. Proves structural normalization (`anf-inTail`, `anfFun-inTail`,
--    `anfProg-inTail`) and unconditional same-fuel big-step `ev`
--    equivalence across all 14 `Term` constructors and function calls
--    (`ev-anf`, `anf-ev-closed`). For `Stream`, `Uncons`, and `Abort`,
--    `ev` returns `nothing` on both sides, so `ev-anf` is vacuous on
--    those three constructors while `anf-inTail` still covers their
--    ANF syntax.
--
-- 3. Packages `Core 0` elaboration (`elabSpan`, over terminating,
--    elaboratable `Core 0` terms via `Muro.IR.Soundness.toIR-closed`)
--    and ANF (`anfSpan`) as single-step big-step `Muro.Tower.Span`s
--    and composes them vertically (`coreToAnfSpan = anfSpan ∘ₛ elabSpan`,
--    `coreToAnf-forwardSim`, `coreToAnf-complete`). Note that
--    `coreToAnfSpan` instantiates `prog = []` (where `toIR-closed`
--    holds at any `efuel`, including 0) and restates the two directions
--    of `trans (anf-ev-closed …) (toIR-closed …)` in Tower vocabulary;
--    multi-function calls are covered by `ev-anf`, `anf-ev-closed`, and
--    `anfSpan efuel prog`. Neither `elabSpan` nor `anfSpan` satisfies
--    `ReflectsReach` or `Observable` in general (elaboration and
--    alpha-renaming are many-to-one, and non-`%k` terms sit outside
--    the image of `anfTerm`).
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Muro.Tower.IR where

open import Agda.Builtin.String.Properties using (primStringFromListInjective)
open import Data.Char.Base using (Char)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.All using (All) renaming ([] to all[]; _∷_ to _∷ₐ_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; <⇒≢; m≤n⇒m≤1+n; n<1+n)
open import Data.Nat.Show using (charsInBase)
open import Data.Nat.Show.Properties using (charsInBase-injective)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String; fromList)
open import Data.String.Properties using (_≟_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.Vec.Base as V
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import Muro.Base using (ok)
open import Muro.Env using (Sig)
open import Muro.IR
  using ( Layout; natL; unitL; opaqueL; erasedL; pairL; streamL; dataL
        ; u8L; u32L; u64L; i64L; wboolL; optL
        ; IRGrade; affineG
        ; Term; Var; Let; Call; Con; Match; Ze; Su; Tt; Pair; Letp
        ; Uncons; Abort; Stream; Wrd
        ; Arm; arm; Fun; fn; elaborate; termOf )
open import Muro.IR.Soundness
  using ( Val; natV; ttV; pairV; conV; erasedV; wordV; boolV; someV; noneV
        ; Env; elook; elook-hit; elook-skip
        ; stepW; shape; resolve; bindParams; bindNames
        ; ev; evList; evArms; invoke
        ; Core; ⌈_⌉; sev; toIR-closed )
open import Muro.Tower
  using ( Sys; mkSys; oneStep
        ; Mor; mkMor; Span; mkSpan
        ; ForwardSim; Complete
        ; _∘ₛ_; forwardSim-comp; complete-comp )

------------------------------------------------------------------------
-- ANF fresh names (`%0`, `%1`, …) and unmapped sentinel (`"u"`).
------------------------------------------------------------------------

private
  cons-head : ∀ {x y : Char} {xs ys} → (x ∷ xs) ≡ (y ∷ ys) → x ≡ y
  cons-head refl = refl

  cons-tail : ∀ {x y : Char} {xs ys} → (x ∷ xs) ≡ (y ∷ ys) → xs ≡ ys
  cons-tail refl = refl

  nothing≢just : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
  nothing≢just ()

  just≢nothing : ∀ {A : Set} {x : A} → just x ≡ nothing → ⊥
  just≢nothing ()

abstract
  aName : ℕ → String
  aName n = fromList ('%' ∷ charsInBase 10 n)

  unboundSym : String
  unboundSym = fromList ('u' ∷ [])

  aName-inj : ∀ {m n} → aName m ≡ aName n → m ≡ n
  aName-inj {m} {n} eq =
    charsInBase-injective 10 m n (cons-tail (primStringFromListInjective _ _ eq))

  unbound≢aName : ∀ {n} → unboundSym ≢ aName n
  unbound≢aName {n} eq with cons-head (primStringFromListInjective ('u' ∷ []) ('%' ∷ charsInBase 10 n) eq)
  ... | ()

aName-sep : ∀ {m n} → m < n → aName m ≢ aName n
aName-sep m<n eq = <⇒≢ m<n (aName-inj eq)

------------------------------------------------------------------------
-- Layout helpers and `ev` unfolding lemmas.
------------------------------------------------------------------------

isErasedLay : (lay : Layout) → Dec (lay ≡ erasedL)
isErasedLay erasedL     = yes refl
isErasedLay natL        = no (λ ())
isErasedLay unitL       = no (λ ())
isErasedLay opaqueL     = no (λ ())
isErasedLay (pairL _ _) = no (λ ())
isErasedLay (streamL _) = no (λ ())
isErasedLay (dataL _)   = no (λ ())
isErasedLay u8L         = no (λ ())
isErasedLay u32L        = no (λ ())
isErasedLay u64L        = no (λ ())
isErasedLay i64L        = no (λ ())
isErasedLay wboolL      = no (λ ())
isErasedLay (optL _)    = no (λ ())

>>=-nothing : ∀ {A B : Set} (m : Maybe A) → (m >>= λ _ → nothing {A = B}) ≡ nothing
>>=-nothing nothing  = refl
>>=-nothing (just _) = refl

ev-let-live : ∀ fuel prog env x lay g v body →
              lay ≢ erasedL →
              ev fuel prog env (Let x lay g v body)
              ≡ (ev fuel prog env v >>= λ val → ev fuel prog ((x , val) ∷ env) body)
ev-let-live _ _ _ _ erasedL     _ _ _ neq = ⊥-elim (neq refl)
ev-let-live fuel prog env x natL        g v body _ with ev fuel prog env v
... | nothing = refl
... | just _  = refl
ev-let-live fuel prog env x unitL       g v body _ with ev fuel prog env v
... | nothing = refl
... | just _  = refl
ev-let-live fuel prog env x opaqueL     g v body _ with ev fuel prog env v
... | nothing = refl
... | just _  = refl
ev-let-live fuel prog env x (pairL _ _) g v body _ with ev fuel prog env v
... | nothing = refl
... | just _  = refl
ev-let-live fuel prog env x (streamL _) g v body _ with ev fuel prog env v
... | nothing = refl
... | just _  = refl
ev-let-live fuel prog env x (dataL _)   g v body _ with ev fuel prog env v
... | nothing = refl
... | just _  = refl
ev-let-live fuel prog env x u8L         g v body _ with ev fuel prog env v
... | nothing = refl
... | just _  = refl
ev-let-live fuel prog env x u32L        g v body _ with ev fuel prog env v
... | nothing = refl
... | just _  = refl
ev-let-live fuel prog env x u64L        g v body _ with ev fuel prog env v
... | nothing = refl
... | just _  = refl
ev-let-live fuel prog env x i64L        g v body _ with ev fuel prog env v
... | nothing = refl
... | just _  = refl
ev-let-live fuel prog env x wboolL      g v body _ with ev fuel prog env v
... | nothing = refl
... | just _  = refl
ev-let-live fuel prog env x (optL _)    g v body _ with ev fuel prog env v
... | nothing = refl
... | just _  = refl

letpK : ℕ → List Fun → Env → String → String → Term → Val → Maybe Val
letpK fuel prog env xa xb body (pairV va vb) = ev fuel prog ((xb , vb) ∷ (xa , va) ∷ env) body
letpK _    _    _   _  _  _    _             = nothing

ev-letp-unfold : ∀ fuel prog env xa xb e body →
                 ev fuel prog env (Letp xa xb e body)
                 ≡ (ev fuel prog env e >>= letpK fuel prog env xa xb body)
ev-letp-unfold fuel prog env xa xb e body with ev fuel prog env e
... | nothing            = refl
... | just (pairV _ _)   = refl
... | just (natV _)      = refl
... | just ttV           = refl
... | just (conV _ _ _)  = refl
... | just erasedV       = refl
... | just (wordV _ _)   = refl
... | just (boolV _)     = refl
... | just (someV _)     = refl
... | just noneV         = refl

suK : Val → Maybe Val
suK (natV m) = just (natV (suc m))
suK _        = nothing

ev-su-unfold : ∀ fuel prog env t →
               ev fuel prog env (Su t) ≡ (ev fuel prog env t >>= suK)
ev-su-unfold fuel prog env t with ev fuel prog env t
... | nothing            = refl
... | just (natV _)      = refl
... | just ttV           = refl
... | just (pairV _ _)   = refl
... | just (conV _ _ _)  = refl
... | just erasedV       = refl
... | just (wordV _ _)   = refl
... | just (boolV _)     = refl
... | just (someV _)     = refl
... | just noneV         = refl

------------------------------------------------------------------------
-- Structural A-normal form grammar (`IsAtom`, `InComp`, `InTail`).
------------------------------------------------------------------------

data IsAtom : Term → Set where
  atVar : ∀ {x} → IsAtom (Var x)
  atZe  : IsAtom Ze
  atTt  : IsAtom Tt
  atCon : ∀ {d c} → IsAtom (Con d c [])
  atWrd : ∀ {lay op} → IsAtom (Wrd lay op [])

data AllAtom : List Term → Set where
  aa[] : AllAtom []
  aa∷  : ∀ {t ts} → IsAtom t → AllAtom ts → AllAtom (t ∷ ts)

data AllCapAtom : List (String × Term) → Set where
  ac[] : AllCapAtom []
  ac∷  : ∀ {x t cs} → IsAtom t → AllCapAtom cs → AllCapAtom ((x , t) ∷ cs)

mutual
  data InComp : Term → Set where
    icAtom   : ∀ {t} → IsAtom t → InComp t
    icAbort  : InComp Abort
    icSu     : ∀ {a} → IsAtom a → InComp (Su a)
    icPair   : ∀ {a b} → IsAtom a → IsAtom b → InComp (Pair a b)
    icCon    : ∀ {d c ts} → AllAtom ts → InComp (Con d c ts)
    icWrd    : ∀ {lay op ts} → AllAtom ts → InComp (Wrd lay op ts)
    icCall   : ∀ {f ts} → AllAtom ts → InComp (Call f ts)
    icUncons : ∀ {a} → IsAtom a → InComp (Uncons a)
    icStream : ∀ {s cs st} → IsAtom s → AllCapAtom cs → InComp (Stream s cs st)
    icMatch  : ∀ {s arms} → IsAtom s → AllArmTail arms → InComp (Match s arms)

  data InTail : Term → Set where
    itComp   : ∀ {c} → InComp c → InTail c
    itErased : ∀ {x g b} → InTail b → InTail (Let x erasedL g Ze b)
    itLet    : ∀ {x lay g c b} → lay ≢ erasedL → InComp c → InTail b → InTail (Let x lay g c b)
    itLetp   : ∀ {xa xb e b} → IsAtom e → InTail b → InTail (Letp xa xb e b)

  data AllArmTail : List Arm → Set where
    aat[] : AllArmTail []
    aat∷  : ∀ {c ns b as} → InTail b → AllArmTail as → AllArmTail (arm c ns b ∷ as)

------------------------------------------------------------------------
-- Flattening `Let` over an already-normalized `InTail` RHS, factored
-- via `flatLet-live` and `flatLet-base`.
------------------------------------------------------------------------

flatLet : String → Layout → IRGrade → Term → Term → Term
flatLet x lay g (Let y erasedL gy _ v2) body =
  Let y erasedL gy Ze (flatLet x lay g v2 body)
flatLet x lay g (Let y ly gy vy v2) body =
  Let y ly gy vy (flatLet x lay g v2 body)
flatLet x lay g (Letp ya yb e v2) body =
  Letp ya yb e (flatLet x lay g v2 body)
flatLet x lay g comp body =
  Let x lay g comp body

NotLet : Term → Set
NotLet c =
  (∀ {x l g v b} → c ≡ Let x l g v b → ⊥) ×
  (∀ {a b e bd} → c ≡ Letp a b e bd → ⊥)

inComp-notLet : ∀ {c} → InComp c → NotLet c
inComp-notLet (icAtom atVar)  = (λ ()) , (λ ())
inComp-notLet (icAtom atZe)   = (λ ()) , (λ ())
inComp-notLet (icAtom atTt)   = (λ ()) , (λ ())
inComp-notLet (icAtom atCon)  = (λ ()) , (λ ())
inComp-notLet (icAtom atWrd)  = (λ ()) , (λ ())
inComp-notLet icAbort         = (λ ()) , (λ ())
inComp-notLet (icSu _)        = (λ ()) , (λ ())
inComp-notLet (icPair _ _)    = (λ ()) , (λ ())
inComp-notLet (icCon _)       = (λ ()) , (λ ())
inComp-notLet (icWrd _)       = (λ ()) , (λ ())
inComp-notLet (icCall _)      = (λ ()) , (λ ())
inComp-notLet (icUncons _)    = (λ ()) , (λ ())
inComp-notLet (icStream _ _)  = (λ ()) , (λ ())
inComp-notLet (icMatch _ _)   = (λ ()) , (λ ())

flatLet-live : ∀ x lay g y {ly} gy vy v2 body →
               ly ≢ erasedL →
               flatLet x lay g (Let y ly gy vy v2) body
               ≡ Let y ly gy vy (flatLet x lay g v2 body)
flatLet-live _ _ _ _ {erasedL}     _ _ _ _ neq = ⊥-elim (neq refl)
flatLet-live _ _ _ _ {natL}        _ _ _ _ _   = refl
flatLet-live _ _ _ _ {unitL}       _ _ _ _ _   = refl
flatLet-live _ _ _ _ {opaqueL}     _ _ _ _ _   = refl
flatLet-live _ _ _ _ {pairL _ _}   _ _ _ _ _   = refl
flatLet-live _ _ _ _ {streamL _}   _ _ _ _ _   = refl
flatLet-live _ _ _ _ {dataL _}     _ _ _ _ _   = refl
flatLet-live _ _ _ _ {u8L}         _ _ _ _ _   = refl
flatLet-live _ _ _ _ {u32L}        _ _ _ _ _   = refl
flatLet-live _ _ _ _ {u64L}        _ _ _ _ _   = refl
flatLet-live _ _ _ _ {i64L}        _ _ _ _ _   = refl
flatLet-live _ _ _ _ {wboolL}      _ _ _ _ _   = refl
flatLet-live _ _ _ _ {optL _}      _ _ _ _ _   = refl

flatLet-base : ∀ x lay g {c} body →
               NotLet c →
               flatLet x lay g c body ≡ Let x lay g c body
flatLet-base _ _ _ {Let _ _ _ _ _} _ (nl , _)  = ⊥-elim (nl refl)
flatLet-base _ _ _ {Letp _ _ _ _}  _ (_ , nlp) = ⊥-elim (nlp refl)
flatLet-base _ _ _ {Var _}         _ _         = refl
flatLet-base _ _ _ {Ze}            _ _         = refl
flatLet-base _ _ _ {Tt}            _ _         = refl
flatLet-base _ _ _ {Abort}         _ _         = refl
flatLet-base _ _ _ {Su _}          _ _         = refl
flatLet-base _ _ _ {Pair _ _}      _ _         = refl
flatLet-base _ _ _ {Con _ _ _}     _ _         = refl
flatLet-base _ _ _ {Wrd _ _ _}     _ _         = refl
flatLet-base _ _ _ {Call _ _}      _ _         = refl
flatLet-base _ _ _ {Uncons _}      _ _         = refl
flatLet-base _ _ _ {Stream _ _ _}  _ _         = refl
flatLet-base _ _ _ {Match _ _}     _ _         = refl

flatLet-inTail : ∀ {x lay g rhs body} →
                 lay ≢ erasedL → InTail rhs → InTail body →
                 InTail (flatLet x lay g rhs body)
flatLet-inTail {x} {lay} {g} {body = body} lay≢ (itComp ic) ib
  rewrite flatLet-base x lay g body (inComp-notLet ic) =
  itLet lay≢ ic ib
flatLet-inTail lay≢ (itErased ir2) ib =
  itErased (flatLet-inTail lay≢ ir2 ib)
flatLet-inTail {x} {lay} {g} {body = body} lay≢ (itLet {x = y} {g = gy} {c = vy} {b = v2} ly≢ ic ir2) ib
  rewrite flatLet-live x lay g y gy vy v2 body ly≢ =
  itLet ly≢ ic (flatLet-inTail lay≢ ir2 ib)
flatLet-inTail lay≢ (itLetp ia ir2) ib =
  itLetp ia (flatLet-inTail lay≢ ir2 ib)

------------------------------------------------------------------------
-- Lexical renaming table and the ANF transformation.
------------------------------------------------------------------------

Ren : Set
Ren = List (String × ℕ)

renVar : Ren → String → String
renVar []            _ = unboundSym
renVar ((y , k) ∷ r) x with x ≟ y
... | yes _ = aName k
... | no  _ = renVar r x

bindRenList : Ren → ℕ → List String → Ren × List String × ℕ
bindRenList ren n []       = ren , [] , n
bindRenList ren n (x ∷ xs) =
  let ren′ , xs′ , n′ = bindRenList ((x , n) ∷ ren) (suc n) xs
  in ren′ , (aName n ∷ xs′) , n′

data OpItem : Set where
  opReady : (a : Term) → OpItem
  opBind  : (rhs : Term) → (k : ℕ) → OpItem

wrapOps : List OpItem → Term → Term
wrapOps []                    body = body
wrapOps (opReady _    ∷ ops) body = wrapOps ops body
wrapOps (opBind rhs k ∷ ops) body = flatLet (aName k) opaqueL affineG rhs (wrapOps ops body)

-- Source atoms normalize directly to target atoms without allocating a
-- fresh `%k` temporary; non-atomic operands allocate `%n₁`.
mutual
  anf : Ren → ℕ → Term → Term × ℕ
  anf ren n (Var x) = Var (renVar ren x) , n
  anf _   n Ze      = Ze , n
  anf _   n Tt      = Tt , n
  anf _   n Abort   = Abort , n
  anf ren n (Let x lay g v body) with isErasedLay lay
  ... | yes _ =
    let body′ , n′ = anf ((x , n) ∷ ren) (suc n) body
    in Let (aName n) erasedL g Ze body′ , n′
  ... | no _ =
    let v′    , n₁ = anf ren n v
        body′ , n₂ = anf ((x , n₁) ∷ ren) (suc n₁) body
    in flatLet (aName n₁) lay g v′ body′ , n₂
  anf ren n (Letp xa xb e body) =
    let item , ae , n₁ = anfOne ren n e
        body′ , n₂     = anf ((xb , suc n₁) ∷ (xa , n₁) ∷ ren) (suc (suc n₁)) body
    in wrapOps (item ∷ []) (Letp (aName n₁) (aName (suc n₁)) ae body′) , n₂
  anf ren n (Su t) =
    let item , at , n₁ = anfOne ren n t
    in wrapOps (item ∷ []) (Su at) , n₁
  anf ren n (Pair a b) =
    let item₁ , aa , n₁ = anfOne ren n a
        item₂ , ab , n₂ = anfOne ren n₁ b
    in wrapOps (item₁ ∷ item₂ ∷ []) (Pair aa ab) , n₂
  anf ren n (Con d c ts) =
    let items , ats , n₁ = anfList ren n ts
    in wrapOps items (Con d c ats) , n₁
  anf ren n (Wrd lay op ts) =
    let items , ats , n₁ = anfList ren n ts
    in wrapOps items (Wrd lay op ats) , n₁
  anf ren n (Call fname ts) =
    let items , ats , n₁ = anfList ren n ts
    in wrapOps items (Call fname ats) , n₁
  anf ren n (Uncons t) =
    let item , at , n₁ = anfOne ren n t
    in wrapOps (item ∷ []) (Uncons at) , n₁
  anf ren n (Stream seed caps step) =
    let items , acaps , n₁ = anfCaps ren 0 n caps
        itemS , aseed , n₂ = anfOne ren n₁ seed
    in wrapOps (items ++ (itemS ∷ [])) (Stream aseed acaps step) , n₂
  anf ren n (Match s arms) =
    let item  , as    , n₁ = anfOne ren n s
        arms′ , n₂         = anfArms ren n₁ arms
    in wrapOps (item ∷ []) (Match as arms′) , n₂

  anfOne : Ren → ℕ → Term → OpItem × Term × ℕ
  anfOne ren n (Var x)      = opReady (Var (renVar ren x)) , Var (renVar ren x) , n
  anfOne _   n Ze           = opReady Ze , Ze , n
  anfOne _   n Tt           = opReady Tt , Tt , n
  anfOne _   n (Con d c []) = opReady (Con d c []) , Con d c [] , n
  anfOne _   n (Wrd l o []) = opReady (Wrd l o []) , Wrd l o [] , n
  anfOne ren n t =
    let t′ , n₁ = anf ren n t
    in opBind t′ n₁ , Var (aName n₁) , suc n₁

  anfList : Ren → ℕ → List Term → List OpItem × List Term × ℕ
  anfList _   n []       = [] , [] , n
  anfList ren n (t ∷ ts) =
    let item  , at  , n₁ = anfOne ren n t
        items , ats , n₂ = anfList ren n₁ ts
    in (item ∷ items) , (at ∷ ats) , n₂

  anfCaps : Ren → ℕ → ℕ → List (String × Term) → List OpItem × List (String × Term) × ℕ
  anfCaps _   _  n []            = [] , [] , n
  anfCaps ren ix n ((_ , t) ∷ cs) =
    let item  , at  , n₁ = anfOne ren n t
        items , acs , n₂ = anfCaps ren (suc ix) n₁ cs
    in (item ∷ items) , ((aName ix , at) ∷ acs) , n₂

  anfArms : Ren → ℕ → List Arm → List Arm × ℕ
  anfArms _   n [] = [] , n
  anfArms ren n (arm c names body ∷ as) =
    let ren′  , names′ , n₁ = bindRenList ren n names
        body′ , n₂          = anf ren′ n₁ body
        as′   , n₃          = anfArms ren n₂ as
    in (arm c names′ body′ ∷ as′) , n₃

anfTerm : Term → Term
anfTerm t = proj₁ (anf [] 0 t)

anfParams : Ren → ℕ → List (String × Layout × IRGrade) →
            Ren × List (String × Layout × IRGrade) × ℕ
anfParams ren n [] = ren , [] , n
anfParams ren n ((x , lay , g) ∷ ps) =
  let ren′ , ps′ , n′ = anfParams ((x , n) ∷ ren) (suc n) ps
  in ren′ , ((aName n , lay , g) ∷ ps′) , n′

anfFun : Fun → Fun
anfFun (fn name exp ps ret body) =
  let ren , ps′ , n₀ = anfParams [] 0 ps
  in fn name exp ps′ ret (proj₁ (anf ren n₀ body))

anfProg : List Fun → List Fun
anfProg = map anfFun

------------------------------------------------------------------------
-- Single-point view of `anfOne`: ready source atom vs. bound operand.
------------------------------------------------------------------------

data RenBelow (bound : ℕ) : Ren → Set where
  rb[] : RenBelow bound []
  rb∷  : ∀ {x k r} → k < bound → RenBelow bound r → RenBelow bound ((x , k) ∷ r)

data AtomBounded (lim : ℕ) : Term → Set where
  abUnbound : AtomBounded lim (Var unboundSym)
  abAnf     : ∀ {k} → k < lim → AtomBounded lim (Var (aName k))
  abZe      : AtomBounded lim Ze
  abTt      : AtomBounded lim Tt
  abCon     : ∀ {d c} → AtomBounded lim (Con d c [])
  abWrd     : ∀ {lay op} → AtomBounded lim (Wrd lay op [])

renVar-bounded : ∀ {n ren} → RenBelow n ren → ∀ x → AtomBounded n (Var (renVar ren x))
renVar-bounded rb[]         _ = abUnbound
renVar-bounded (rb∷ {x = y} k<n rb) x with x ≟ y
... | yes _ = abAnf k<n
... | no  _ = renVar-bounded rb x

data AnfOneView (ren : Ren) (n : ℕ) (t : Term) : Set where
  aovReady : ∀ {at} →
             IsAtom at →
             at ≡ proj₁ (anf ren n t) →
             (RenBelow n ren → AtomBounded n at) →
             anfOne ren n t ≡ (opReady at , at , n) →
             AnfOneView ren n t
  aovBind  : let t′ , n₁ = anf ren n t
             in anfOne ren n t ≡ (opBind t′ n₁ , Var (aName n₁) , suc n₁) →
             AnfOneView ren n t

viewAnfOne : ∀ ren n t → AnfOneView ren n t
viewAnfOne ren n (Var x)            = aovReady atVar refl (λ rb → renVar-bounded rb x) refl
viewAnfOne _   _ Ze                 = aovReady atZe  refl (λ _ → abZe)  refl
viewAnfOne _   _ Tt                 = aovReady atTt  refl (λ _ → abTt)  refl
viewAnfOne _   _ (Con _ _ [])       = aovReady atCon refl (λ _ → abCon) refl
viewAnfOne _   _ (Wrd _ _ [])       = aovReady atWrd refl (λ _ → abWrd) refl
viewAnfOne _   _ (Con _ _ (_ ∷ _))  = aovBind refl
viewAnfOne _   _ (Wrd _ _ (_ ∷ _))  = aovBind refl
viewAnfOne _   _ (Let _ _ _ _ _)    = aovBind refl
viewAnfOne _   _ (Letp _ _ _ _)     = aovBind refl
viewAnfOne _   _ (Su _)             = aovBind refl
viewAnfOne _   _ (Pair _ _)         = aovBind refl
viewAnfOne _   _ (Call _ _)         = aovBind refl
viewAnfOne _   _ (Uncons _)         = aovBind refl
viewAnfOne _   _ Abort              = aovBind refl
viewAnfOne _   _ (Stream _ _ _)     = aovBind refl
viewAnfOne _   _ (Match _ _)        = aovBind refl

------------------------------------------------------------------------
-- Structural postcondition: `anf` always produces `InTail` terms
-- (`anf-inTail`, `anfFun-inTail`, `anfProg-inTail`).
------------------------------------------------------------------------

data ValidOps : List OpItem → Set where
  vo[]    : ValidOps []
  voReady : ∀ {a ops} → ValidOps ops → ValidOps (opReady a ∷ ops)
  voBind  : ∀ {rhs k ops} → InTail rhs → ValidOps ops → ValidOps (opBind rhs k ∷ ops)

validOps-++ : ∀ {xs ys} → ValidOps xs → ValidOps ys → ValidOps (xs ++ ys)
validOps-++ vo[]           vy = vy
validOps-++ (voReady vx)   vy = voReady (validOps-++ vx vy)
validOps-++ (voBind ir vx) vy = voBind ir (validOps-++ vx vy)

wrapOps-inTail : ∀ {ops body} → ValidOps ops → InTail body → InTail (wrapOps ops body)
wrapOps-inTail vo[]           ib = ib
wrapOps-inTail (voReady vo)   ib = wrapOps-inTail vo ib
wrapOps-inTail (voBind ir vo) ib = flatLet-inTail (λ ()) ir (wrapOps-inTail vo ib)

mutual
  anf-wf : ∀ ren n t → InTail (proj₁ (anf ren n t))
  anf-wf ren n (Var x) = itComp (icAtom atVar)
  anf-wf _   n Ze      = itComp (icAtom atZe)
  anf-wf _   n Tt      = itComp (icAtom atTt)
  anf-wf _   n Abort   = itComp icAbort
  anf-wf ren n (Let x lay g v body) with isErasedLay lay
  ... | yes _ = itErased (anf-wf ((x , n) ∷ ren) (suc n) body)
  ... | no lay≢ =
    let n₁ = proj₂ (anf ren n v)
    in flatLet-inTail lay≢ (anf-wf ren n v) (anf-wf ((x , n₁) ∷ ren) (suc n₁) body)
  anf-wf ren n (Letp xa xb e body) =
    let vo , ia = anfOne-wf ren n e
        n₁ = proj₂ (proj₂ (anfOne ren n e))
    in wrapOps-inTail vo (itLetp ia (anf-wf ((xb , suc n₁) ∷ (xa , n₁) ∷ ren) (suc (suc n₁)) body))
  anf-wf ren n (Su t) =
    let vo , ia = anfOne-wf ren n t
    in wrapOps-inTail vo (itComp (icSu ia))
  anf-wf ren n (Pair a b) =
    let vo₁ , ia = anfOne-wf ren n a
        n₁ = proj₂ (proj₂ (anfOne ren n a))
        vo₂ , ib = anfOne-wf ren n₁ b
    in wrapOps-inTail (validOps-++ vo₁ vo₂) (itComp (icPair ia ib))
  anf-wf ren n (Con d c ts) =
    let vo , aas = anfList-wf ren n ts
    in wrapOps-inTail vo (itComp (icCon aas))
  anf-wf ren n (Wrd lay op ts) =
    let vo , aas = anfList-wf ren n ts
    in wrapOps-inTail vo (itComp (icWrd aas))
  anf-wf ren n (Call fname ts) =
    let vo , aas = anfList-wf ren n ts
    in wrapOps-inTail vo (itComp (icCall aas))
  anf-wf ren n (Uncons t) =
    let vo , ia = anfOne-wf ren n t
    in wrapOps-inTail vo (itComp (icUncons ia))
  anf-wf ren n (Stream seed caps step) =
    let voc , acs = anfCaps-wf ren 0 n caps
        n₁ = proj₂ (proj₂ (anfCaps ren 0 n caps))
        vos , ias = anfOne-wf ren n₁ seed
    in wrapOps-inTail (validOps-++ voc vos) (itComp (icStream ias acs))
  anf-wf ren n (Match s arms) =
    let vo , ias = anfOne-wf ren n s
        n₁ = proj₂ (proj₂ (anfOne ren n s))
        aas = anfArms-wf ren n₁ arms
    in wrapOps-inTail vo (itComp (icMatch ias aas))

  anfOne-wf : ∀ ren n t →
              let item , at , _ = anfOne ren n t
              in ValidOps (item ∷ []) × IsAtom at
  anfOne-wf ren n t with viewAnfOne ren n t
  ... | aovReady ia _ _ eq rewrite eq = voReady vo[] , ia
  ... | aovBind eq         rewrite eq = voBind (anf-wf ren n t) vo[] , atVar

  anfList-wf : ∀ ren n ts →
               let items , ats , _ = anfList ren n ts
               in ValidOps items × AllAtom ats
  anfList-wf _   _ []       = vo[] , aa[]
  anfList-wf ren n (t ∷ ts) =
    let vo₁ , ia  = anfOne-wf ren n t
        n₁ = proj₂ (proj₂ (anfOne ren n t))
        vo₂ , aas = anfList-wf ren n₁ ts
    in validOps-++ vo₁ vo₂ , aa∷ ia aas

  anfCaps-wf : ∀ ren ix n cs →
               let items , acs , _ = anfCaps ren ix n cs
               in ValidOps items × AllCapAtom acs
  anfCaps-wf _   _  _ []            = vo[] , ac[]
  anfCaps-wf ren ix n ((_ , t) ∷ cs) =
    let vo₁ , ia  = anfOne-wf ren n t
        n₁ = proj₂ (proj₂ (anfOne ren n t))
        vo₂ , acs = anfCaps-wf ren (suc ix) n₁ cs
    in validOps-++ vo₁ vo₂ , ac∷ ia acs

  anfArms-wf : ∀ ren n arms → AllArmTail (proj₁ (anfArms ren n arms))
  anfArms-wf _   _ [] = aat[]
  anfArms-wf ren n (arm c names body ∷ as) =
    let ren′ , _ , n₁ = bindRenList ren n names
        n₂ = proj₂ (anf ren′ n₁ body)
    in aat∷ (anf-wf ren′ n₁ body) (anfArms-wf ren n₂ as)

anf-inTail : ∀ t → InTail (anfTerm t)
anf-inTail t = anf-wf [] 0 t

anfFun-inTail : ∀ f → InTail (Fun.body (anfFun f))
anfFun-inTail (fn _ _ ps _ body) =
  let ren , _ , n₀ = anfParams [] 0 ps
  in anf-wf ren n₀ body

anfProg-inTail : ∀ prog → All (λ f → InTail (Fun.body f)) (anfProg prog)
anfProg-inTail []       = all[]
anfProg-inTail (f ∷ fs) = anfFun-inTail f ∷ₐ anfProg-inTail fs

------------------------------------------------------------------------
-- Counter monotonicity and spine binder bounds (`SpineRange`).
------------------------------------------------------------------------

data SpineRange (lo hi : ℕ) : Term → Set where
  srErased : ∀ {j g v2} → lo ≤ j → j < hi →
             SpineRange lo hi v2 →
             SpineRange lo hi (Let (aName j) erasedL g Ze v2)
  srLet    : ∀ {j ly gy vy v2} → ly ≢ erasedL → lo ≤ j → j < hi →
             SpineRange lo hi v2 →
             SpineRange lo hi (Let (aName j) ly gy vy v2)
  srLetp   : ∀ {ja jb e v2} → lo ≤ ja → ja < hi → lo ≤ jb → jb < hi →
             SpineRange lo hi v2 →
             SpineRange lo hi (Letp (aName ja) (aName jb) e v2)
  srBase   : ∀ {c} → NotLet c → SpineRange lo hi c

spineRange-weaken : ∀ {lo₁ hi₁ lo₂ hi₂ t} →
                    lo₂ ≤ lo₁ → hi₁ ≤ hi₂ →
                    SpineRange lo₁ hi₁ t → SpineRange lo₂ hi₂ t
spineRange-weaken wlo whi (srErased lo≤j j<hi sr) =
  srErased (≤-trans wlo lo≤j) (≤-trans j<hi whi) (spineRange-weaken wlo whi sr)
spineRange-weaken wlo whi (srLet ly≢ lo≤j j<hi sr) =
  srLet ly≢ (≤-trans wlo lo≤j) (≤-trans j<hi whi) (spineRange-weaken wlo whi sr)
spineRange-weaken wlo whi (srLetp lo≤a a<hi lo≤b b<hi sr) =
  srLetp (≤-trans wlo lo≤a) (≤-trans a<hi whi) (≤-trans wlo lo≤b) (≤-trans b<hi whi)
         (spineRange-weaken wlo whi sr)
spineRange-weaken _ _ (srBase nl) = srBase nl

flatLet-range : ∀ {j lo hi lay g rhs body} →
                lay ≢ erasedL →
                lo ≤ j → j < hi →
                SpineRange lo hi rhs →
                SpineRange lo hi body →
                SpineRange lo hi (flatLet (aName j) lay g rhs body)
flatLet-range lay≢ lo≤j j<hi (srErased lo≤k k<hi srR) srB =
  srErased lo≤k k<hi (flatLet-range lay≢ lo≤j j<hi srR srB)
flatLet-range {j} {lay = lay} {g = g} {body = body} lay≢ lo≤j j<hi
              (srLet {k} {gy = gy} {vy} {v2} ly≢ lo≤k k<hi srR) srB
  rewrite flatLet-live (aName j) lay g (aName k) gy vy v2 body ly≢ =
  srLet ly≢ lo≤k k<hi (flatLet-range lay≢ lo≤j j<hi srR srB)
flatLet-range lay≢ lo≤j j<hi (srLetp lo≤a a<hi lo≤b b<hi srR) srB =
  srLetp lo≤a a<hi lo≤b b<hi (flatLet-range lay≢ lo≤j j<hi srR srB)
flatLet-range {j} {lay = lay} {g = g} {body = body} lay≢ lo≤j j<hi (srBase nl) srB
  rewrite flatLet-base (aName j) lay g body nl =
  srLet lay≢ lo≤j j<hi srB

data OpsRange (lo hi : ℕ) : List OpItem → Set where
  or[]    : OpsRange lo hi []
  orReady : ∀ {a ops} → OpsRange lo hi ops → OpsRange lo hi (opReady a ∷ ops)
  orBind  : ∀ {rhs k ops} → lo ≤ k → k < hi →
            SpineRange lo k rhs → OpsRange (suc k) hi ops →
            OpsRange lo hi (opBind rhs k ∷ ops)

opsRange-weaken : ∀ {lo₁ hi₁ lo₂ hi₂ ops} →
                  lo₂ ≤ lo₁ → hi₁ ≤ hi₂ →
                  OpsRange lo₁ hi₁ ops → OpsRange lo₂ hi₂ ops
opsRange-weaken _   _   or[] = or[]
opsRange-weaken wlo whi (orReady r) = orReady (opsRange-weaken wlo whi r)
opsRange-weaken wlo whi (orBind lo≤k k<hi sr r) =
  orBind (≤-trans wlo lo≤k) (≤-trans k<hi whi)
         (spineRange-weaken wlo ≤-refl sr) (opsRange-weaken ≤-refl whi r)

opsRange-++ : ∀ {lo mid hi xs ys} →
              lo ≤ mid → mid ≤ hi →
              OpsRange lo mid xs → OpsRange mid hi ys → OpsRange lo hi (xs ++ ys)
opsRange-++ lo≤mid _      or[]                     ry = opsRange-weaken lo≤mid ≤-refl ry
opsRange-++ lo≤mid mid≤hi (orReady rx)             ry = orReady (opsRange-++ lo≤mid mid≤hi rx ry)
opsRange-++ _      mid≤hi (orBind lo≤k k<mid sr rx) ry =
  orBind lo≤k (≤-trans k<mid mid≤hi) sr (opsRange-++ k<mid mid≤hi rx ry)

wrapOps-range : ∀ {lo hi ops body} →
                OpsRange lo hi ops → SpineRange lo hi body →
                SpineRange lo hi (wrapOps ops body)
wrapOps-range or[]                     sb = sb
wrapOps-range (orReady ro)             sb = wrapOps-range ro sb
wrapOps-range {hi = hi} (orBind {k = k} lo≤k k<hi sr ro) sb =
  flatLet-range (λ ()) lo≤k k<hi
    (spineRange-weaken ≤-refl (≤-trans (m≤n⇒m≤1+n ≤-refl) k<hi) sr)
    (wrapOps-range (opsRange-weaken (≤-trans lo≤k (m≤n⇒m≤1+n ≤-refl)) ≤-refl ro) sb)

bindRenList-≤ : ∀ ren n names → n ≤ proj₂ (proj₂ (bindRenList ren n names))
bindRenList-≤ _   _ []       = ≤-refl
bindRenList-≤ ren n (x ∷ xs) =
  ≤-trans (m≤n⇒m≤1+n ≤-refl) (bindRenList-≤ ((x , n) ∷ ren) (suc n) xs)

mutual
  anf-range : ∀ ren n t →
              let t′ , n′ = anf ren n t
              in n ≤ n′ × SpineRange n n′ t′
  anf-range _   _ (Var _) = ≤-refl , srBase ((λ ()) , (λ ()))
  anf-range _   _ Ze      = ≤-refl , srBase ((λ ()) , (λ ()))
  anf-range _   _ Tt      = ≤-refl , srBase ((λ ()) , (λ ()))
  anf-range _   _ Abort   = ≤-refl , srBase ((λ ()) , (λ ()))
  anf-range ren n (Let x lay g v body) with isErasedLay lay
  ... | yes _ =
    let n+1≤n′ , srB = anf-range ((x , n) ∷ ren) (suc n) body
    in ≤-trans (m≤n⇒m≤1+n ≤-refl) n+1≤n′
     , srErased ≤-refl n+1≤n′ (spineRange-weaken (m≤n⇒m≤1+n ≤-refl) ≤-refl srB)
  ... | no lay≢ =
    let n≤n₁   , srV = anf-range ren n v
        n₁ = proj₂ (anf ren n v)
        n₁+1≤n₂ , srB = anf-range ((x , n₁) ∷ ren) (suc n₁) body
        n₁≤n₂ = ≤-trans (m≤n⇒m≤1+n ≤-refl) n₁+1≤n₂
    in ≤-trans n≤n₁ n₁≤n₂
     , flatLet-range lay≢ n≤n₁ n₁+1≤n₂
         (spineRange-weaken ≤-refl n₁≤n₂ srV)
         (spineRange-weaken (≤-trans n≤n₁ (m≤n⇒m≤1+n ≤-refl)) ≤-refl srB)
  anf-range ren n (Letp xa xb e body) =
    let n≤n₁ , orE = anfOne-range ren n e
        n₁ = proj₂ (proj₂ (anfOne ren n e))
        n₁+2≤n₂ , srB = anf-range ((xb , suc n₁) ∷ (xa , n₁) ∷ ren) (suc (suc n₁)) body
        n₁+1≤n₂ = ≤-trans (m≤n⇒m≤1+n ≤-refl) n₁+2≤n₂
        n₁≤n₂   = ≤-trans (m≤n⇒m≤1+n ≤-refl) n₁+1≤n₂
    in ≤-trans n≤n₁ n₁≤n₂
     , wrapOps-range (opsRange-weaken ≤-refl n₁≤n₂ orE)
         (srLetp n≤n₁ n₁+1≤n₂
                 (≤-trans n≤n₁ (m≤n⇒m≤1+n ≤-refl)) n₁+2≤n₂
                 (spineRange-weaken (≤-trans n≤n₁ (m≤n⇒m≤1+n (m≤n⇒m≤1+n ≤-refl))) ≤-refl srB))
  anf-range ren n (Su t) =
    let n≤n₁ , orT = anfOne-range ren n t
    in n≤n₁ , wrapOps-range orT (srBase ((λ ()) , (λ ())))
  anf-range ren n (Pair a b) =
    let n≤n₁  , orA = anfOne-range ren n a
        n₁ = proj₂ (proj₂ (anfOne ren n a))
        n₁≤n₂ , orB = anfOne-range ren n₁ b
    in ≤-trans n≤n₁ n₁≤n₂
     , wrapOps-range (opsRange-++ n≤n₁ n₁≤n₂ orA orB) (srBase ((λ ()) , (λ ())))
  anf-range ren n (Con d c ts) =
    let n≤n₁ , orTs = anfList-range ren n ts
    in n≤n₁ , wrapOps-range orTs (srBase ((λ ()) , (λ ())))
  anf-range ren n (Wrd lay op ts) =
    let n≤n₁ , orTs = anfList-range ren n ts
    in n≤n₁ , wrapOps-range orTs (srBase ((λ ()) , (λ ())))
  anf-range ren n (Call fname ts) =
    let n≤n₁ , orTs = anfList-range ren n ts
    in n≤n₁ , wrapOps-range orTs (srBase ((λ ()) , (λ ())))
  anf-range ren n (Uncons t) =
    let n≤n₁ , orT = anfOne-range ren n t
    in n≤n₁ , wrapOps-range orT (srBase ((λ ()) , (λ ())))
  anf-range ren n (Stream seed caps step) =
    let n≤n₁  , orC = anfCaps-range ren 0 n caps
        n₁ = proj₂ (proj₂ (anfCaps ren 0 n caps))
        n₁≤n₂ , orS = anfOne-range ren n₁ seed
    in ≤-trans n≤n₁ n₁≤n₂
     , wrapOps-range (opsRange-++ n≤n₁ n₁≤n₂ orC orS) (srBase ((λ ()) , (λ ())))
  anf-range ren n (Match s arms) =
    let n≤n₁  , orS = anfOne-range ren n s
        n₁ = proj₂ (proj₂ (anfOne ren n s))
        n₁≤n₂       = anfArms-≤ ren n₁ arms
    in ≤-trans n≤n₁ n₁≤n₂
     , wrapOps-range (opsRange-weaken ≤-refl n₁≤n₂ orS) (srBase ((λ ()) , (λ ())))

  anfOne-range : ∀ ren n t →
                 let item , _ , n′ = anfOne ren n t
                 in n ≤ n′ × OpsRange n n′ (item ∷ [])
  anfOne-range ren n t with viewAnfOne ren n t
  ... | aovReady _ _ _ eq rewrite eq = ≤-refl , orReady or[]
  ... | aovBind eq        rewrite eq =
    let n≤n₁ , sr = anf-range ren n t
    in ≤-trans n≤n₁ (m≤n⇒m≤1+n ≤-refl) , orBind n≤n₁ (n<1+n _) sr or[]

  anfList-range : ∀ ren n ts →
                  let items , _ , n′ = anfList ren n ts
                  in n ≤ n′ × OpsRange n n′ items
  anfList-range _   _ []       = ≤-refl , or[]
  anfList-range ren n (t ∷ ts) =
    let n≤n₁  , or₁ = anfOne-range ren n t
        n₁ = proj₂ (proj₂ (anfOne ren n t))
        n₁≤n₂ , or₂ = anfList-range ren n₁ ts
    in ≤-trans n≤n₁ n₁≤n₂ , opsRange-++ n≤n₁ n₁≤n₂ or₁ or₂

  anfCaps-range : ∀ ren ix n cs →
                  let items , _ , n′ = anfCaps ren ix n cs
                  in n ≤ n′ × OpsRange n n′ items
  anfCaps-range _   _  _ []            = ≤-refl , or[]
  anfCaps-range ren ix n ((_ , t) ∷ cs) =
    let n≤n₁  , or₁ = anfOne-range ren n t
        n₁ = proj₂ (proj₂ (anfOne ren n t))
        n₁≤n₂ , or₂ = anfCaps-range ren (suc ix) n₁ cs
    in ≤-trans n≤n₁ n₁≤n₂ , opsRange-++ n≤n₁ n₁≤n₂ or₁ or₂

  anfArms-≤ : ∀ ren n arms → n ≤ proj₂ (anfArms ren n arms)
  anfArms-≤ _   _ [] = ≤-refl
  anfArms-≤ ren n (arm c names body ∷ as) =
    let ren′ , _ , n₁ = bindRenList ren n names
        n₁≤n₂ = proj₁ (anf-range ren′ n₁ body)
        n₂ = proj₂ (anf ren′ n₁ body)
        n₂≤n₃ = anfArms-≤ ren n₂ as
    in ≤-trans (bindRenList-≤ ren n names) (≤-trans n₁≤n₂ n₂≤n₃)

------------------------------------------------------------------------
-- Environment invariants (`OnlyAnf`, `PreservesBelow`, `EnvRel`,
-- `AtomBounded`) and evaluator equivalence (`ev-anf`).
------------------------------------------------------------------------

data OnlyAnf : Env → Set where
  oa[] : OnlyAnf []
  oa∷  : ∀ {k v e} → OnlyAnf e → OnlyAnf ((aName k , v) ∷ e)

elook-unbound : ∀ {e} → OnlyAnf e → elook e unboundSym ≡ nothing
elook-unbound oa[] = refl
elook-unbound (oa∷ {k = k} {v = v} {e = e} oa) =
  trans (elook-skip {x = unboundSym} {y = aName k} {v = v} {e = e} (unbound≢aName {n = k}))
        (elook-unbound oa)

record PreservesBelow (lim : ℕ) (e₁ e₂ : Env) : Set where
  constructor mkPres
  field
    oa1  : OnlyAnf e₁
    oa2  : OnlyAnf e₂
    keep : ∀ {k} → k < lim → elook e₂ (aName k) ≡ elook e₁ (aName k)

pres-refl : ∀ {lim e} → OnlyAnf e → PreservesBelow lim e e
pres-refl oa = mkPres oa oa (λ _ → refl)

pres-trans : ∀ {lim e₁ e₂ e₃} →
             PreservesBelow lim e₁ e₂ → PreservesBelow lim e₂ e₃ →
             PreservesBelow lim e₁ e₃
pres-trans p₁ p₂ = mkPres
  (PreservesBelow.oa1 p₁)
  (PreservesBelow.oa2 p₂)
  (λ k<lim → trans (PreservesBelow.keep p₂ k<lim) (PreservesBelow.keep p₁ k<lim))

pres-mono : ∀ {m lim e₁ e₂} → m ≤ lim → PreservesBelow lim e₁ e₂ → PreservesBelow m e₁ e₂
pres-mono m≤lim p = mkPres
  (PreservesBelow.oa1 p)
  (PreservesBelow.oa2 p)
  (λ k<m → PreservesBelow.keep p (≤-trans k<m m≤lim))

pres-push : ∀ {lim j v e} → lim ≤ j → OnlyAnf e →
            PreservesBelow lim e ((aName j , v) ∷ e)
pres-push {j = j} {v = v} {e = e} lim≤j oa = mkPres oa (oa∷ {k = j} oa)
  (λ {k} k<lim → elook-skip {x = aName k} {y = aName j} {v = v} {e = e} (aName-sep {m = k} {n = j} (≤-trans k<lim lim≤j)))

renBelow-weaken : ∀ {b₁ b₂ r} → b₁ ≤ b₂ → RenBelow b₁ r → RenBelow b₂ r
renBelow-weaken _ rb[]         = rb[]
renBelow-weaken w (rb∷ k<b rb) = rb∷ (≤-trans k<b w) (renBelow-weaken w rb)

record EnvRel (bound : ℕ) (ren : Ren) (srcEnv anfEnv : Env) : Set where
  constructor mkEnvRel
  field
    oaAnf  : OnlyAnf anfEnv
    rbRen  : RenBelow bound ren
    agrees : ∀ s → elook anfEnv (renVar ren s) ≡ elook srcEnv s

private
  renVar-pres : ∀ {bound ren e₁ e₂} →
                RenBelow bound ren → PreservesBelow bound e₁ e₂ →
                ∀ s → elook e₂ (renVar ren s) ≡ elook e₁ (renVar ren s)
  renVar-pres rb[] p _ =
    trans (elook-unbound (PreservesBelow.oa2 p))
          (sym (elook-unbound (PreservesBelow.oa1 p)))
  renVar-pres (rb∷ {x = y} k<b rb) p s with s ≟ y
  ... | yes _ = PreservesBelow.keep p k<b
  ... | no  _ = renVar-pres rb p s

envRel-pres : ∀ {bound ren src e₁ e₂} →
              EnvRel bound ren src e₁ → PreservesBelow bound e₁ e₂ →
              EnvRel bound ren src e₂
envRel-pres (mkEnvRel _ rb agr) p = mkEnvRel
  (PreservesBelow.oa2 p)
  rb
  (λ s → trans (renVar-pres rb p s) (agr s))

envRel-weaken : ∀ {b₁ b₂ ren src anfE} →
                b₁ ≤ b₂ → EnvRel b₁ ren src anfE → EnvRel b₂ ren src anfE
envRel-weaken w (mkEnvRel oa rb agr) = mkEnvRel oa (renBelow-weaken w rb) agr

private
  renVar-lt-neq : ∀ {bound j ren} → bound ≤ j → RenBelow bound ren →
                  ∀ s → renVar ren s ≢ aName j
  renVar-lt-neq {j = j} _   rb[]               _ = unbound≢aName {n = j}
  renVar-lt-neq {j = j} b≤j (rb∷ {x = y} {k = k} k<b rb) s with s ≟ y
  ... | yes _ = aName-sep {m = k} {n = j} (≤-trans k<b b≤j)
  ... | no  _ = renVar-lt-neq b≤j rb s

envRel-bind : ∀ {bound j ren src anfE} (x : String) (v : Val) →
              bound ≤ j →
              EnvRel bound ren src anfE →
              EnvRel (suc j) ((x , j) ∷ ren) ((x , v) ∷ src) ((aName j , v) ∷ anfE)
envRel-bind {bound} {j} {ren} {src} {anfE} x v b≤j (mkEnvRel oa rb agr) = mkEnvRel
  (oa∷ {k = j} oa)
  (rb∷ (n<1+n _) (renBelow-weaken (≤-trans b≤j (m≤n⇒m≤1+n ≤-refl)) rb))
  check
  where
  check : ∀ s → elook ((aName j , v) ∷ anfE) (renVar ((x , j) ∷ ren) s) ≡ elook ((x , v) ∷ src) s
  check s with s ≟ x
  ... | yes _ = elook-hit {x = aName j} {v = v} {e = anfE}
  ... | no  _ = trans (elook-skip {x = renVar ren s} {y = aName j} {v = v} {e = anfE} (renVar-lt-neq b≤j rb s)) (agr s)

atomBounded-weaken : ∀ {m lim at} → m ≤ lim → AtomBounded m at → AtomBounded lim at
atomBounded-weaken _ abUnbound   = abUnbound
atomBounded-weaken w (abAnf k<m) = abAnf (≤-trans k<m w)
atomBounded-weaken _ abZe        = abZe
atomBounded-weaken _ abTt        = abTt
atomBounded-weaken _ abCon       = abCon
atomBounded-weaken _ abWrd       = abWrd

anfOne-bounded : ∀ {n ren} (t : Term) → RenBelow n ren →
                 let _ , at , n₁ = anfOne ren n t
                 in AtomBounded n₁ at
anfOne-bounded {n} {ren} t rb with viewAnfOne ren n t
... | aovReady _ _ bnd eq rewrite eq = bnd rb
... | aovBind eq          rewrite eq = abAnf (n<1+n _)

ev-atomBounded-pres : ∀ {lim at e₁ e₂} (fuel : ℕ) (prog : List Fun) →
                      AtomBounded lim at →
                      PreservesBelow lim e₁ e₂ →
                      ev fuel prog e₂ at ≡ ev fuel prog e₁ at
ev-atomBounded-pres _ _ abUnbound p =
  trans (elook-unbound (PreservesBelow.oa2 p))
        (sym (elook-unbound (PreservesBelow.oa1 p)))
ev-atomBounded-pres _ _ (abAnf k<lim) p = PreservesBelow.keep p k<lim
ev-atomBounded-pres _ _ abZe          _ = refl
ev-atomBounded-pres _ _ abTt          _ = refl
ev-atomBounded-pres _ _ abCon         _ = refl
ev-atomBounded-pres _ _ abWrd         _ = refl

-- Key lemma: evaluating `flatLet (aName k) lay g rhs body` steps through
-- `rhs` preserving all bindings `< lo`, then binds `(aName k , val)` and
-- enters `body`.
ev-flatLet : ∀ {lo hi k lay g rhs body} (fuel : ℕ) (prog : List Fun) (e₀ : Env)
             (K : Val → Maybe Val) →
             lay ≢ erasedL →
             lo ≤ k →
             SpineRange lo hi rhs →
             OnlyAnf e₀ →
             (∀ val e₁ → PreservesBelow lo e₀ e₁ →
              ev fuel prog ((aName k , val) ∷ e₁) body ≡ K val) →
             ev fuel prog e₀ (flatLet (aName k) lay g rhs body)
             ≡ (ev fuel prog e₀ rhs >>= K)
ev-flatLet fuel prog e₀ K lay≢ lo≤k (srErased {j} lo≤j _ srR) oa₀ cont =
  ev-flatLet fuel prog (_ ∷ e₀) K lay≢ lo≤k srR (oa∷ {k = j} oa₀)
    (λ val e₁ p → cont val e₁ (pres-trans (pres-push {j = j} lo≤j oa₀) p))
ev-flatLet {lo} {k = k} {lay = lay} {g = g} {body = body} fuel prog e₀ K lay≢ lo≤k
           (srLet {j} {ly} {gy} {vy} {v2} ly≢ lo≤j _ srR) oa₀ cont
  rewrite flatLet-live (aName k) lay g (aName j) gy vy v2 body ly≢
        | ev-let-live fuel prog e₀ (aName j) ly gy vy (flatLet (aName k) lay g v2 body) ly≢
        | ev-let-live fuel prog e₀ (aName j) ly gy vy v2 ly≢
  with ev fuel prog e₀ vy
... | nothing = refl
... | just vyVal =
  ev-flatLet fuel prog ((aName j , vyVal) ∷ e₀) K lay≢ lo≤k srR (oa∷ {k = j} oa₀)
    (λ val e₁ p → cont val e₁ (pres-trans (pres-push {j = j} lo≤j oa₀) p))
ev-flatLet {lo} {k = k} {lay = lay} {g = g} {body = body} fuel prog e₀ K lay≢ lo≤k
           (srLetp {ja} {jb} {e} {v2} lo≤a _ lo≤b _ srR) oa₀ cont
  rewrite ev-letp-unfold fuel prog e₀ (aName ja) (aName jb) e (flatLet (aName k) lay g v2 body)
        | ev-letp-unfold fuel prog e₀ (aName ja) (aName jb) e v2
  with ev fuel prog e₀ e
... | nothing = refl
... | just val = step val
  where
  step : ∀ v →
         letpK fuel prog e₀ (aName ja) (aName jb) (flatLet (aName k) lay g v2 body) v
         ≡ (letpK fuel prog e₀ (aName ja) (aName jb) v2 v >>= K)
  step (pairV va vb) =
    let p₁ = pres-push {j = ja} {v = va} lo≤a oa₀
        p₂ = pres-push {j = jb} {v = vb} lo≤b (oa∷ {k = ja} oa₀)
    in ev-flatLet fuel prog ((aName jb , vb) ∷ (aName ja , va) ∷ e₀) K lay≢ lo≤k srR
         (oa∷ {k = jb} (oa∷ {k = ja} oa₀))
         (λ val′ e₁ p → cont val′ e₁ (pres-trans (pres-trans p₁ p₂) p))
  step (natV _)     = refl
  step ttV          = refl
  step (conV _ _ _) = refl
  step erasedV      = refl
  step (wordV _ _)  = refl
  step (boolV _)    = refl
  step (someV _)    = refl
  step noneV        = refl
ev-flatLet {k = k} {lay = lay} {g = g} {body = body} fuel prog e₀ K lay≢ _ (srBase {c} nl) oa₀ cont
  rewrite flatLet-base (aName k) lay g body nl
        | ev-let-live fuel prog e₀ (aName k) lay g c body lay≢
  with ev fuel prog e₀ c
... | nothing  = refl
... | just val = cont val e₀ (pres-refl oa₀)

-- Any `wrapOps` wrapping a body that evaluates to `nothing` in every
-- `PreservesBelow lo` extension also evaluates to `nothing`.
ev-wrapOps-nothing : ∀ {lo hi ops body} (fuel : ℕ) (prog : List Fun) (e₀ : Env) →
                     OpsRange lo hi ops →
                     OnlyAnf e₀ →
                     (∀ e₁ → PreservesBelow lo e₀ e₁ → ev fuel prog e₁ body ≡ nothing) →
                     ev fuel prog e₀ (wrapOps ops body) ≡ nothing
ev-wrapOps-nothing _ _ e₀ or[] oa₀ failB = failB e₀ (pres-refl oa₀)
ev-wrapOps-nothing fuel prog e₀ (orReady ro) oa₀ failB =
  ev-wrapOps-nothing fuel prog e₀ ro oa₀ failB
ev-wrapOps-nothing {lo} fuel prog e₀ (orBind {rhs} {k} {ops} lo≤k _ sr ro) oa₀ failB =
  trans
    (ev-flatLet {lo = lo} {hi = k} {k = k} fuel prog e₀ (λ _ → nothing) (λ ()) lo≤k sr oa₀
       (λ val e₁ p₁ →
         let oa₁ = PreservesBelow.oa2 p₁
             pPush = pres-push {lim = lo} {j = k} {v = val} lo≤k oa₁
         in ev-wrapOps-nothing fuel prog ((aName k , val) ∷ e₁) ro (oa∷ {k = k} oa₁)
              (λ e₂ p₂ →
                failB e₂ (pres-trans p₁ (pres-trans pPush (pres-mono (≤-trans lo≤k (m≤n⇒m≤1+n ≤-refl)) p₂))))))
    (>>=-nothing (ev fuel prog e₀ rhs))

resolve-anf : ∀ prog name →
              resolve (anfProg prog) name ≡ (resolve prog name >>= λ f → just (anfFun f))
resolve-anf []       _    = refl
resolve-anf (f ∷ fs) name with resolve fs name | resolve-anf fs name
... | just _  | eq rewrite eq = refl
... | nothing | eq rewrite eq with name ≟ Fun.fname f
...   | yes _ = refl
...   | no  _ = refl

bindParams-anf : ∀ ren n src anfE ps vs →
                 EnvRel n ren src anfE →
                 let ren′ , ps′ , n′ = anfParams ren n ps
                 in (bindParams src ps vs ≡ nothing × bindParams anfE ps′ vs ≡ nothing)
                  ⊎ Σ Env (λ src′ → Σ Env (λ anfE′ →
                      bindParams src ps vs ≡ just src′ ×
                      bindParams anfE ps′ vs ≡ just anfE′ ×
                      EnvRel n′ ren′ src′ anfE′))
bindParams-anf _   _ src anfE [] [] rel = inj₂ (src , anfE , refl , refl , rel)
bindParams-anf _   _ _   _    [] (_ ∷ _) _ = inj₁ (refl , refl)
bindParams-anf _   _ _   _    (_ ∷ _) [] _ = inj₁ (refl , refl)
bindParams-anf ren n src anfE ((x , _ , _) ∷ ps) (v ∷ vs) rel =
  bindParams-anf ((x , n) ∷ ren) (suc n) ((x , v) ∷ src) ((aName n , v) ∷ anfE) ps vs
    (envRel-bind x v ≤-refl rel)

bindNames-anf : ∀ ren n src anfE names vs →
                EnvRel n ren src anfE →
                let ren′ , names′ , n′ = bindRenList ren n names
                in (bindNames src names vs ≡ nothing × bindNames anfE names′ vs ≡ nothing)
                 ⊎ Σ Env (λ src′ → Σ Env (λ anfE′ →
                     bindNames src names vs ≡ just src′ ×
                     bindNames anfE names′ vs ≡ just anfE′ ×
                     EnvRel n′ ren′ src′ anfE′))
bindNames-anf _   _ src anfE [] [] rel = inj₂ (src , anfE , refl , refl , rel)
bindNames-anf _   _ _   _    [] (_ ∷ _) _ = inj₁ (refl , refl)
bindNames-anf _   _ _   _    (_ ∷ _) [] _ = inj₁ (refl , refl)
bindNames-anf ren n src anfE (x ∷ xs) (v ∷ vs) rel =
  bindNames-anf ((x , n) ∷ ren) (suc n) ((x , v) ∷ src) ((aName n , v) ∷ anfE) xs vs
    (envRel-bind x v ≤-refl rel)

-- Stepping one `anfOne` operand item around any continuation `body`.
ev-anfOne : ∀ {ren n src} (t : Term) (fuel : ℕ) (prog : List Fun) (e₀ : Env) (body : Term)
            (K : Val → Maybe Val) →
            EnvRel n ren src e₀ →
            (∀ e₁ → EnvRel n ren src e₁ →
             ev fuel (anfProg prog) e₁ (proj₁ (anf ren n t)) ≡ ev fuel prog src t) →
            (let _ , at , _ = anfOne ren n t in
             ∀ val e₁ → PreservesBelow n e₀ e₁ →
             ev fuel (anfProg prog) e₁ at ≡ just val →
             ev fuel (anfProg prog) e₁ body ≡ K val) →
            (let _ , at , _ = anfOne ren n t in
             ∀ e₁ → PreservesBelow n e₀ e₁ →
             ev fuel (anfProg prog) e₁ at ≡ nothing →
             ev fuel (anfProg prog) e₁ body ≡ nothing) →
            let item , _ , _ = anfOne ren n t
            in ev fuel (anfProg prog) e₀ (wrapOps (item ∷ []) body)
               ≡ (ev fuel prog src t >>= K)
ev-anfOne {ren} {n} {src} t fuel prog e₀ body K rel ihT contOk contFail with viewAnfOne ren n t
... | aovReady _ eqAt _ eq rewrite eq with ev fuel prog src t
...   | nothing =
        contFail e₀ (pres-refl (EnvRel.oaAnf rel))
          (trans (cong (ev fuel (anfProg prog) e₀) eqAt) (ihT e₀ rel))
...   | just val =
        contOk val e₀ (pres-refl (EnvRel.oaAnf rel))
          (trans (cong (ev fuel (anfProg prog) e₀) eqAt) (ihT e₀ rel))
ev-anfOne {ren} {n} {src} t fuel prog e₀ body K rel ihT contOk _ | aovBind eq rewrite eq =
  let n≤n₁ , srT = anf-range ren n t
      n₁ = proj₂ (anf ren n t)
  in trans
       (ev-flatLet {lo = n} {hi = n₁} {k = n₁} fuel (anfProg prog) e₀ K (λ ()) n≤n₁ srT
          (EnvRel.oaAnf rel)
          (λ val e₁ p →
            contOk val ((aName n₁ , val) ∷ e₁)
              (pres-trans p (pres-push {j = n₁} n≤n₁ (PreservesBelow.oa2 p)))
              (elook-hit {x = aName n₁} {v = val} {e = e₁})))
       (cong (λ m → m >>= K) (ihT e₀ rel))

-- Stepping an entire operand list `anfList` around `body`.
data AllAnfIH (fuel : ℕ) (prog : List Fun) (src : Env) : List Term → Set where
  aih[] : AllAnfIH fuel prog src []
  aih∷  : ∀ {t ts} →
          (∀ ren n e₁ → EnvRel n ren src e₁ →
           ev fuel (anfProg prog) e₁ (proj₁ (anf ren n t)) ≡ ev fuel prog src t) →
          AllAnfIH fuel prog src ts →
          AllAnfIH fuel prog src (t ∷ ts)

ev-anfList : ∀ {ren n src} (ts : List Term) (fuel : ℕ) (prog : List Fun)
             (e₀ : Env) (body : Term) (K : List Val → Maybe Val) →
             EnvRel n ren src e₀ →
             AllAnfIH fuel prog src ts →
             (let _ , ats , _ = anfList ren n ts in
              ∀ vs e₁ → PreservesBelow n e₀ e₁ →
              evList fuel (anfProg prog) e₁ ats ≡ just vs →
              ev fuel (anfProg prog) e₁ body ≡ K vs) →
             (let _ , ats , _ = anfList ren n ts in
              ∀ e₁ → PreservesBelow n e₀ e₁ →
              evList fuel (anfProg prog) e₁ ats ≡ nothing →
              ev fuel (anfProg prog) e₁ body ≡ nothing) →
             let items , _ , _ = anfList ren n ts
             in ev fuel (anfProg prog) e₀ (wrapOps items body)
                ≡ (evList fuel prog src ts >>= K)
ev-anfList [] fuel prog e₀ body K rel aih[] contOk _ =
  contOk [] e₀ (pres-refl (EnvRel.oaAnf rel)) refl
ev-anfList {ren} {n} {src} (t ∷ ts) fuel prog e₀ body K rel (aih∷ ihT ihTs) contOk contFail =
  let item  , at  , n₁ = anfOne ren n t
      n≤n₁  , _        = anfOne-range ren n t
      abAt             = anfOne-bounded {n = n} {ren = ren} t (EnvRel.rbRen rel)
      items , ats , _  = anfList ren n₁ ts
      _     , orRest   = anfList-range ren n₁ ts
  in trans
       (cong (ev fuel (anfProg prog) e₀) (wrapOps-cons item items body))
       (trans
         (ev-anfOne t fuel prog e₀ (wrapOps items body)
          (λ v → evList fuel prog src ts >>= λ vs → K (v ∷ vs))
          rel
          (ihT ren n)
          (λ v e₁ p₁ eqAt →
            ev-anfList ts fuel prog e₁ body (λ vs → K (v ∷ vs))
              (envRel-weaken n≤n₁ (envRel-pres rel p₁))
              ihTs
              (λ vs e₂ p₂ eqAts →
                let eqAt₂ = trans (ev-atomBounded-pres fuel (anfProg prog) abAt p₂) eqAt
                    p₀₂   = pres-trans p₁ (pres-mono n≤n₁ p₂)
                in contOk (v ∷ vs) e₂ p₀₂ (consEvOk fuel (anfProg prog) e₂ at ats v vs eqAt₂ eqAts))
              (λ e₂ p₂ eqFailAts →
                let eqAt₂ = trans (ev-atomBounded-pres fuel (anfProg prog) abAt p₂) eqAt
                    p₀₂   = pres-trans p₁ (pres-mono n≤n₁ p₂)
                in contFail e₂ p₀₂ (consEvFailR fuel (anfProg prog) e₂ at ats v eqAt₂ eqFailAts)))
          (λ e₁ p₁ eqFailAt →
            ev-wrapOps-nothing fuel (anfProg prog) e₁ orRest
              (PreservesBelow.oa2 p₁)
              (λ e₂ p₂ →
                let eqAt₂ = trans (ev-atomBounded-pres fuel (anfProg prog) abAt p₂) eqFailAt
                    p₀₂   = pres-trans p₁ (pres-mono n≤n₁ p₂)
                in contFail e₂ p₀₂ (consEvFailL fuel (anfProg prog) e₂ at ats eqAt₂))))
         (sym (evListUnfold fuel prog src t ts K)))
  where
  wrapOps-cons : ∀ it its bd → wrapOps (it ∷ its) bd ≡ wrapOps (it ∷ []) (wrapOps its bd)
  wrapOps-cons (opReady _)  _ _ = refl
  wrapOps-cons (opBind _ _) _ _ = refl

  consEvOk : ∀ f pr env x xs v vs →
             ev f pr env x ≡ just v → evList f pr env xs ≡ just vs →
             evList f pr env (x ∷ xs) ≡ just (v ∷ vs)
  consEvOk f pr env x xs v vs eq₁ eq₂ rewrite eq₁ | eq₂ = refl

  consEvFailR : ∀ f pr env x xs v →
                ev f pr env x ≡ just v → evList f pr env xs ≡ nothing →
                evList f pr env (x ∷ xs) ≡ nothing
  consEvFailR f pr env x xs v eq₁ eq₂ rewrite eq₁ | eq₂ = refl

  consEvFailL : ∀ f pr env x xs →
                ev f pr env x ≡ nothing →
                evList f pr env (x ∷ xs) ≡ nothing
  consEvFailL f pr env x xs eq₁ rewrite eq₁ = refl

  evListUnfold : ∀ f pr env x xs (fnK : List Val → Maybe Val) →
                 (evList f pr env (x ∷ xs) >>= fnK)
                 ≡ (ev f pr env x >>= λ v → evList f pr env xs >>= λ vs → fnK (v ∷ vs))
  evListUnfold f pr env x xs fnK with ev f pr env x
  ... | nothing = refl
  ... | just _ with evList f pr env xs
  ...   | nothing = refl
  ...   | just _  = refl

private
  ev-abort-nothing : ∀ fuel pr env → ev fuel pr env Abort ≡ nothing
  ev-abort-nothing zero    _ _ = refl
  ev-abort-nothing (suc _) _ _ = refl

  ev-uncons-nothing : ∀ fuel pr env u → ev fuel pr env (Uncons u) ≡ nothing
  ev-uncons-nothing zero    _ _ _ = refl
  ev-uncons-nothing (suc _) _ _ _ = refl

  ev-stream-nothing : ∀ fuel pr env s cs st → ev fuel pr env (Stream s cs st) ≡ nothing
  ev-stream-nothing zero    _ _ _ _ _ = refl
  ev-stream-nothing (suc _) _ _ _ _ _ = refl

  ev-call-zero : ∀ pr env fnm xs → ev zero pr env (Call fnm xs) ≡ nothing
  ev-call-zero pr env fnm xs with evList zero pr env xs
  ... | nothing = refl
  ... | just _  = refl

-- Non-mutual call step helper so `ev-anf` stays strictly structural on `(fuel , t)`
-- without `rewrite` inside the `mutual` block.
private
  ev-invoke-step : ∀ (fuel : ℕ) (prog : List Fun) (fname : String) (vs : List Val) →
                   (∀ ren n src anfE body →
                    EnvRel n ren src anfE →
                    ev fuel (anfProg prog) anfE (proj₁ (anf ren n body)) ≡ ev fuel prog src body) →
                   invoke fuel (anfProg prog) fname vs ≡ invoke fuel prog fname vs
  ev-invoke-step fuel prog fname vs ihBody rewrite resolve-anf prog fname with resolve prog fname
  ... | nothing = refl
  ... | just (fn _ _ ps _ body)
        with bindParams-anf [] 0 [] [] ps vs (mkEnvRel oa[] rb[] (λ _ → refl))
  ...   | inj₁ (eqS , eqA) rewrite eqS | eqA = refl
  ...   | inj₂ (src′ , anfE′ , eqS , eqA , rel′) rewrite eqS | eqA =
          let ren , _ , n₀ = anfParams [] 0 ps
          in ihBody ren n₀ src′ anfE′ body rel′

------------------------------------------------------------------------
-- Main evaluator equivalence across all 14 `Term` constructors and
-- function calls, structural on `(fuel , t)`.
------------------------------------------------------------------------

mutual
  ev-anf : ∀ (fuel : ℕ) (prog : List Fun) (ren : Ren) (n : ℕ)
           (src anfE : Env) (t : Term) →
           EnvRel n ren src anfE →
           ev fuel (anfProg prog) anfE (proj₁ (anf ren n t)) ≡ ev fuel prog src t
  ev-anf _ _ ren _ _ anfE (Var s) rel = EnvRel.agrees rel s
  ev-anf _ _ _   _ _ _    Ze      _   = refl
  ev-anf _ _ _   _ _ _    Tt      _   = refl
  ev-anf fuel prog _ _ src anfE Abort _ =
    trans (ev-abort-nothing fuel (anfProg prog) anfE)
          (sym (ev-abort-nothing fuel prog src))

  ev-anf fuel prog ren n src anfE (Let x lay g v body) rel with isErasedLay lay
  ... | yes refl =
    ev-anf fuel prog ((x , n) ∷ ren) (suc n) ((x , erasedV) ∷ src) ((aName n , erasedV) ∷ anfE)
      body (envRel-bind x erasedV ≤-refl rel)
  ... | no lay≢ =
    let n₁ = proj₂ (anf ren n v)
        n≤n₁ , srV = anf-range ren n v
        K = λ val → ev fuel prog ((x , val) ∷ src) body
    in trans
         (ev-flatLet {lo = n} {hi = n₁} {k = n₁} fuel (anfProg prog) anfE K lay≢ n≤n₁ srV
            (EnvRel.oaAnf rel)
            (λ val e₁ p →
              ev-anf fuel prog ((x , n₁) ∷ ren) (suc n₁)
                ((x , val) ∷ src) ((aName n₁ , val) ∷ e₁) body
                (envRel-bind x val n≤n₁ (envRel-pres rel p))))
         (trans
            (cong (λ m → m >>= K) (ev-anf fuel prog ren n src anfE v rel))
            (sym (ev-let-live fuel prog src x lay g v body lay≢)))

  ev-anf fuel prog ren n src anfE (Letp xa xb e body) rel =
    let _ , ae , n₁ = anfOne ren n e
        n≤n₁ = proj₁ (anfOne-range ren n e)
        body′ = proj₁ (anf ((xb , suc n₁) ∷ (xa , n₁) ∷ ren) (suc (suc n₁)) body)
    in trans
         (ev-anfOne e fuel prog anfE (Letp (aName n₁) (aName (suc n₁)) ae body′)
            (letpK fuel prog src xa xb body) rel
            (λ e₁ r₁ → ev-anf fuel prog ren n src e₁ e r₁)
            (λ val e₁ p₁ eqAt → stepLetp ae n₁ n≤n₁ val e₁ p₁ eqAt)
            (λ e₁ _ eqFail → failLetp ae n₁ body′ e₁ eqFail))
         (sym (ev-letp-unfold fuel prog src xa xb e body))
    where
    stepLetp : ∀ ae n₁ → n ≤ n₁ → ∀ val e₁ → PreservesBelow n anfE e₁ →
               ev fuel (anfProg prog) e₁ ae ≡ just val →
               ev fuel (anfProg prog) e₁
                 (Letp (aName n₁) (aName (suc n₁)) ae
                   (proj₁ (anf ((xb , suc n₁) ∷ (xa , n₁) ∷ ren) (suc (suc n₁)) body)))
               ≡ letpK fuel prog src xa xb body val
    stepLetp ae n₁ n≤n₁ val e₁ p₁ eqAt
      rewrite ev-letp-unfold fuel (anfProg prog) e₁ (aName n₁) (aName (suc n₁)) ae
                (proj₁ (anf ((xb , suc n₁) ∷ (xa , n₁) ∷ ren) (suc (suc n₁)) body))
            | eqAt = step val
      where
      step : ∀ v →
             letpK fuel (anfProg prog) e₁ (aName n₁) (aName (suc n₁))
               (proj₁ (anf ((xb , suc n₁) ∷ (xa , n₁) ∷ ren) (suc (suc n₁)) body)) v
             ≡ letpK fuel prog src xa xb body v
      step (pairV va vb) =
        ev-anf fuel prog ((xb , suc n₁) ∷ (xa , n₁) ∷ ren) (suc (suc n₁))
          ((xb , vb) ∷ (xa , va) ∷ src)
          ((aName (suc n₁) , vb) ∷ (aName n₁ , va) ∷ e₁)
          body
          (envRel-bind xb vb ≤-refl
             (envRel-bind xa va ≤-refl
                (envRel-weaken n≤n₁ (envRel-pres rel p₁))))
      step (natV _)     = refl
      step ttV          = refl
      step (conV _ _ _) = refl
      step erasedV      = refl
      step (wordV _ _)  = refl
      step (boolV _)    = refl
      step (someV _)    = refl
      step noneV        = refl

    failLetp : ∀ ae n₁ body′ e₁ → ev fuel (anfProg prog) e₁ ae ≡ nothing →
               ev fuel (anfProg prog) e₁ (Letp (aName n₁) (aName (suc n₁)) ae body′) ≡ nothing
    failLetp ae n₁ body′ e₁ eqFail
      rewrite ev-letp-unfold fuel (anfProg prog) e₁ (aName n₁) (aName (suc n₁)) ae body′
            | eqFail = refl

  ev-anf fuel prog ren n src anfE (Su t) rel =
    let _ , at , _ = anfOne ren n t
    in trans
         (ev-anfOne t fuel prog anfE (Su at) suK rel
            (λ e₁ r₁ → ev-anf fuel prog ren n src e₁ t r₁)
            (λ val e₁ _ eqAt → stepSu at val e₁ eqAt)
            (λ e₁ _ eqFail → failSu at e₁ eqFail))
         (sym (ev-su-unfold fuel prog src t))
    where
    stepSu : ∀ at val e₁ → ev fuel (anfProg prog) e₁ at ≡ just val →
             ev fuel (anfProg prog) e₁ (Su at) ≡ suK val
    stepSu at val e₁ eqAt rewrite ev-su-unfold fuel (anfProg prog) e₁ at | eqAt = refl

    failSu : ∀ at e₁ → ev fuel (anfProg prog) e₁ at ≡ nothing → ev fuel (anfProg prog) e₁ (Su at) ≡ nothing
    failSu at e₁ eqFail rewrite ev-su-unfold fuel (anfProg prog) e₁ at | eqFail = refl

  ev-anf fuel prog ren n src anfE (Pair a b) rel =
    let _ , aa , n₁ = anfOne ren n a
        _ , ab , _  = anfOne ren n₁ b
    in trans
         (ev-anfList (a ∷ b ∷ []) fuel prog anfE (Pair aa ab) K rel
            (aih∷ (λ r m e₁ r₁ → ev-anf fuel prog r m src e₁ a r₁)
                  (aih∷ (λ r m e₁ r₁ → ev-anf fuel prog r m src e₁ b r₁) aih[]))
            (λ vs e₁ _ eqAts → stepPair aa ab vs e₁ eqAts)
            (λ e₁ _ eqFail → failPair aa ab e₁ eqFail))
         (sym unfoldPair)
    where
    K : List Val → Maybe Val
    K (va ∷ vb ∷ []) = just (pairV va vb)
    K _              = nothing

    stepPair : ∀ aa ab vs e₁ → evList fuel (anfProg prog) e₁ (aa ∷ ab ∷ []) ≡ just vs →
               ev fuel (anfProg prog) e₁ (Pair aa ab) ≡ K vs
    stepPair aa ab vs e₁ eq with ev fuel (anfProg prog) e₁ aa
    ... | nothing = ⊥-elim (nothing≢just eq)
    ... | just va with ev fuel (anfProg prog) e₁ ab
    ...   | nothing = ⊥-elim (nothing≢just eq)
    ...   | just vb rewrite sym (just-injective eq) = refl

    failPair : ∀ aa ab e₁ → evList fuel (anfProg prog) e₁ (aa ∷ ab ∷ []) ≡ nothing →
               ev fuel (anfProg prog) e₁ (Pair aa ab) ≡ nothing
    failPair aa ab e₁ eq with ev fuel (anfProg prog) e₁ aa
    ... | nothing = refl
    ... | just _ with ev fuel (anfProg prog) e₁ ab
    ...   | nothing = refl
    ...   | just _  = ⊥-elim (just≢nothing eq)

    unfoldPair : ev fuel prog src (Pair a b) ≡ (evList fuel prog src (a ∷ b ∷ []) >>= K)
    unfoldPair with ev fuel prog src a
    ... | nothing = refl
    ... | just _ with ev fuel prog src b
    ...   | nothing = refl
    ...   | just _  = refl

  ev-anf fuel prog ren n src anfE (Con d c ts) rel =
    let _ , ats , _ = anfList ren n ts
        K = λ vs → just (conV d c vs)
    in trans
         (ev-anfList ts fuel prog anfE (Con d c ats) K rel
            (ev-anfAll fuel prog src ts)
            (λ vs e₁ _ eqAts → stepCon ats vs e₁ eqAts)
            (λ e₁ _ eqFail → failCon ats e₁ eqFail))
         (sym (unfoldCon fuel prog src ts))
    where
    stepCon : ∀ ats vs e₁ → evList fuel (anfProg prog) e₁ ats ≡ just vs →
              ev fuel (anfProg prog) e₁ (Con d c ats) ≡ just (conV d c vs)
    stepCon _ _ _ eq rewrite eq = refl

    failCon : ∀ ats e₁ → evList fuel (anfProg prog) e₁ ats ≡ nothing →
              ev fuel (anfProg prog) e₁ (Con d c ats) ≡ nothing
    failCon _ _ eq rewrite eq = refl

    unfoldCon : ∀ f pr env xs → ev f pr env (Con d c xs) ≡ (evList f pr env xs >>= λ vs → just (conV d c vs))
    unfoldCon f pr env xs with evList f pr env xs
    ... | nothing = refl
    ... | just _  = refl

  ev-anf fuel prog ren n src anfE (Wrd lay op ts) rel =
    let _ , ats , _ = anfList ren n ts
        K = stepW op
    in trans
         (ev-anfList ts fuel prog anfE (Wrd lay op ats) K rel
            (ev-anfAll fuel prog src ts)
            (λ vs e₁ _ eqAts → stepWrd ats vs e₁ eqAts)
            (λ e₁ _ eqFail → failWrd ats e₁ eqFail))
         (sym (unfoldWrd fuel prog src ts))
    where
    stepWrd : ∀ ats vs e₁ → evList fuel (anfProg prog) e₁ ats ≡ just vs →
              ev fuel (anfProg prog) e₁ (Wrd lay op ats) ≡ stepW op vs
    stepWrd _ _ _ eq rewrite eq = refl

    failWrd : ∀ ats e₁ → evList fuel (anfProg prog) e₁ ats ≡ nothing →
              ev fuel (anfProg prog) e₁ (Wrd lay op ats) ≡ nothing
    failWrd _ _ eq rewrite eq = refl

    unfoldWrd : ∀ f pr env xs → ev f pr env (Wrd lay op xs) ≡ (evList f pr env xs >>= stepW op)
    unfoldWrd f pr env xs with evList f pr env xs
    ... | nothing = refl
    ... | just _  = refl

  ev-anf zero prog ren n src anfE (Call fname ts) rel =
    let _ , ats , _ = anfList ren n ts
        _ , orTs    = anfList-range ren n ts
    in trans
         (ev-wrapOps-nothing zero (anfProg prog) anfE orTs (EnvRel.oaAnf rel)
            (λ e₁ _ → ev-call-zero (anfProg prog) e₁ fname ats))
         (sym (ev-call-zero prog src fname ts))

  ev-anf (suc fuel) prog ren n src anfE (Call fname ts) rel =
    let _ , ats , _ = anfList ren n ts
        K = invoke fuel prog fname
    in trans
         (ev-anfList ts (suc fuel) prog anfE (Call fname ats) K rel
            (ev-anfAll (suc fuel) prog src ts)
            (λ vs e₁ _ eqAts →
              trans (stepCall ats vs e₁ eqAts)
                    (ev-invoke-step fuel prog fname vs (ev-anf fuel prog)))
            (λ e₁ _ eqFail → failCall ats e₁ eqFail))
         (sym (unfoldCall fuel prog src ts))
    where
    stepCall : ∀ ats vs e₁ → evList (suc fuel) (anfProg prog) e₁ ats ≡ just vs →
               ev (suc fuel) (anfProg prog) e₁ (Call fname ats) ≡ invoke fuel (anfProg prog) fname vs
    stepCall _ _ _ eq rewrite eq = refl

    failCall : ∀ ats e₁ → evList (suc fuel) (anfProg prog) e₁ ats ≡ nothing →
               ev (suc fuel) (anfProg prog) e₁ (Call fname ats) ≡ nothing
    failCall _ _ eq rewrite eq = refl

    unfoldCall : ∀ f pr env xs → ev (suc f) pr env (Call fname xs) ≡ (evList (suc f) pr env xs >>= invoke f pr fname)
    unfoldCall f pr env xs with evList (suc f) pr env xs
    ... | nothing = refl
    ... | just _  = refl

  ev-anf fuel prog ren n src anfE (Uncons t) rel =
    let _ , at , _ = anfOne ren n t
        _ , orT    = anfOne-range ren n t
    in trans
         (ev-wrapOps-nothing fuel (anfProg prog) anfE orT (EnvRel.oaAnf rel)
            (λ e₁ _ → ev-uncons-nothing fuel (anfProg prog) e₁ at))
         (sym (ev-uncons-nothing fuel prog src t))

  ev-anf fuel prog ren n src anfE (Stream seed caps step) rel =
    let _ , acs , n₁ = anfCaps ren 0 n caps
        n≤n₁ , orC   = anfCaps-range ren 0 n caps
        _ , asd , _  = anfOne ren n₁ seed
        n₁≤n₂ , orS  = anfOne-range ren n₁ seed
    in trans
         (ev-wrapOps-nothing fuel (anfProg prog) anfE (opsRange-++ n≤n₁ n₁≤n₂ orC orS)
            (EnvRel.oaAnf rel)
            (λ e₁ _ → ev-stream-nothing fuel (anfProg prog) e₁ asd acs step))
         (sym (ev-stream-nothing fuel prog src seed caps step))

  ev-anf fuel prog ren n src anfE (Match s arms) rel =
    let _     , as    , n₁ = anfOne ren n s
        n≤n₁  , _          = anfOne-range ren n s
        arms′ , _          = anfArms ren n₁ arms
        K : Val → Maybe Val
        K v = shape v >>= λ tf → evArms fuel prog src arms (proj₁ tf) (proj₂ tf)
    in trans
         (ev-anfOne s fuel prog anfE (Match as arms′) K rel
            (λ e₁ r₁ → ev-anf fuel prog ren n src e₁ s r₁)
            (λ v e₁ p₁ eqAs → stepMatch as n₁ n≤n₁ v e₁ p₁ eqAs)
            (λ e₁ _ eqFail → failMatch as arms′ e₁ eqFail))
         (sym (unfoldMatch fuel prog src s arms))
    where
    stepMatch : ∀ as n₁ → n ≤ n₁ → ∀ v e₁ → PreservesBelow n anfE e₁ →
                ev fuel (anfProg prog) e₁ as ≡ just v →
                ev fuel (anfProg prog) e₁ (Match as (proj₁ (anfArms ren n₁ arms)))
                ≡ (shape v >>= λ tf → evArms fuel prog src arms (proj₁ tf) (proj₂ tf))
    stepMatch _ n₁ n≤n₁ v e₁ p₁ eqAs rewrite eqAs with shape v
    ... | nothing          = refl
    ... | just (tag , fs)  =
      ev-anfArms fuel prog ren n₁ src e₁ arms tag fs
        (envRel-weaken n≤n₁ (envRel-pres rel p₁))

    failMatch : ∀ as arms′ e₁ → ev fuel (anfProg prog) e₁ as ≡ nothing →
                ev fuel (anfProg prog) e₁ (Match as arms′) ≡ nothing
    failMatch _ _ e₁ eqFail rewrite eqFail = refl

    unfoldMatch : ∀ f pr env tm ars →
                  ev f pr env (Match tm ars)
                  ≡ (ev f pr env tm >>= λ v → shape v >>= λ tf → evArms f pr env ars (proj₁ tf) (proj₂ tf))
    unfoldMatch f pr env tm ars with ev f pr env tm
    ... | nothing = refl
    ... | just v with shape v
    ...   | nothing = refl
    ...   | just _  = refl

  ev-anfArms : ∀ (fuel : ℕ) (prog : List Fun) (ren : Ren) (n : ℕ)
               (src anfE : Env) (arms : List Arm) (tag : String) (fs : List Val) →
               EnvRel n ren src anfE →
               evArms fuel (anfProg prog) anfE (proj₁ (anfArms ren n arms)) tag fs
               ≡ evArms fuel prog src arms tag fs
  ev-anfArms _ _ _ _ _ _ [] _ _ _ = refl
  ev-anfArms fuel prog ren n src anfE (arm c names body ∷ as) tag fs rel with c ≟ tag
  ... | no  _ =
    let ren′ , _ , n₁ = bindRenList ren n names
        n₁≤n₂ = proj₁ (anf-range ren′ n₁ body)
        n₂    = proj₂ (anf ren′ n₁ body)
        n≤n₂  = ≤-trans (bindRenList-≤ ren n names) n₁≤n₂
    in ev-anfArms fuel prog ren n₂ src anfE as tag fs (envRel-weaken n≤n₂ rel)
  ... | yes _ with bindNames-anf ren n src anfE names fs rel
  ...   | inj₁ (eqS , eqA) rewrite eqS | eqA = refl
  ...   | inj₂ (src′ , anfE′ , eqS , eqA , rel′) rewrite eqS | eqA =
          let ren′ , _ , n₁ = bindRenList ren n names
          in ev-anf fuel prog ren′ n₁ src′ anfE′ body rel′

  ev-anfAll : ∀ (fuel : ℕ) (prog : List Fun) (src : Env) (xs : List Term) →
              AllAnfIH fuel prog src xs
  ev-anfAll _    _    _   []       = aih[]
  ev-anfAll fuel prog src (x ∷ xs) =
    aih∷ (λ r m e₁ r₁ → ev-anf fuel prog r m src e₁ x r₁)
         (ev-anfAll fuel prog src xs)

-- Closed IR evaluation theorem for `anfTerm` / `anfProg`.
anf-ev-closed : ∀ (fuel : ℕ) (prog : List Fun) (t : Term) →
                ev fuel (anfProg prog) [] (anfTerm t) ≡ ev fuel prog [] t
anf-ev-closed fuel prog t =
  ev-anf fuel prog [] 0 [] [] t (mkEnvRel oa[] rb[] (λ _ → refl))

------------------------------------------------------------------------
-- Single-step big-step Tower packaging:
--   `Core 0`  ←(elabSpan)─  `Muro.IR`  ←(anfSpan)─  `Muro.IR (InTail)`
--
-- Each system takes one step (`term → value`). `coreToAnfSpan`
-- instantiates `prog = []` (where `toIR-closed` holds even at
-- `efuel = 0`) and packages the two directions of
-- `trans (anf-ev-closed efuel [] ir) (toIR-closed …)` over terminating,
-- elaboratable `Core 0` terms.
------------------------------------------------------------------------

CoreState : Set
CoreState = Core 0 ⊎ Val

data CoreStep (σ : Sig) : CoreState → CoreState → Set where
  coreEval : ∀ {t v} → sev σ V.[] t ≡ just v → CoreStep σ (inj₁ t) (inj₂ v)

CoreSys : Sig → Sys
CoreSys σ = mkSys CoreState (CoreStep σ)

IRState : Set
IRState = Term ⊎ Val

data IRStep (efuel : ℕ) (prog : List Fun) : IRState → IRState → Set where
  irEval : ∀ {ir v} → ev efuel prog [] ir ≡ just v → IRStep efuel prog (inj₁ ir) (inj₂ v)

IRSys : ℕ → List Fun → Sys
IRSys efuel prog = mkSys IRState (IRStep efuel prog)

AnfTerm : Set
AnfTerm = Σ Term InTail

AnfProg : Set
AnfProg = Σ (List Fun) (All (λ f → InTail (Fun.body f)))

anfLowerProg : List Fun → AnfProg
anfLowerProg prog = anfProg prog , anfProg-inTail prog

AnfState : Set
AnfState = AnfTerm ⊎ Val

data AnfStep (efuel : ℕ) (aprog : AnfProg) : AnfState → AnfState → Set where
  anfEval : ∀ {ir pf v} →
            ev efuel (proj₁ aprog) [] ir ≡ just v →
            AnfStep efuel aprog (inj₁ (ir , pf)) (inj₂ v)

AnfIRSys : ℕ → AnfProg → Sys
AnfIRSys efuel aprog = mkSys AnfState (AnfStep efuel aprog)

-- Layer 1: Elaboration span `IRSys efuel [] ⇀ CoreSys σ` over
-- terminating, elaboratable `Core 0` terms and values.
data ElabObs (σ : Sig) (k : ℕ) : Set where
  eoTerm : (t : Core 0) (ir : Term) →
           termOf (elaborate σ k [] ⌈ t ⌉) ≡ ok ir →
           Σ Val (λ v → sev σ V.[] t ≡ just v) →
           ElabObs σ k
  eoVal  : Val → ElabObs σ k

data ElabObsStep {σ : Sig} {k : ℕ} (efuel : ℕ) : ElabObs σ k → ElabObs σ k → Set where
  eoStep : ∀ {t ir okE termP v} →
           sev σ V.[] t ≡ just v →
           ev efuel [] [] ir ≡ just v →
           ElabObsStep efuel (eoTerm t ir okE termP) (eoVal v)

elabSpan : (σ : Sig) (k efuel : ℕ) → Span (IRSys efuel []) (CoreSys σ)
elabSpan σ k efuel = mkSpan
  (mkSys (ElabObs σ k) (ElabObsStep efuel))
  (mkMor (λ { (eoTerm _ ir _ _) → inj₁ ir ; (eoVal v) → inj₂ v })
         (λ { (eoStep _ eqIR) → oneStep (irEval eqIR) }))
  (mkMor (λ { (eoTerm t _ _ _) → inj₁ t ; (eoVal v) → inj₂ v })
         (λ { (eoStep eqS _) → oneStep (coreEval eqS) }))

elabSpan-forwardSim : ∀ {σ k efuel} → ForwardSim (elabSpan σ k efuel)
elabSpan-forwardSim {σ} {k} {efuel} {o₁ = eoTerm t ir okE (v , eqS)} (irEval {v = v₂} eqIR) =
  let eqIR₀ = toIR-closed σ t k efuel v ir eqS okE
      v≡v₂  = just-injective (trans (sym eqIR₀) eqIR)
  in eoVal v₂ , oneStep (eoStep (trans eqS (cong just v≡v₂)) eqIR) , refl

elabSpan-complete : ∀ {σ k efuel} → Complete (elabSpan σ k efuel)
elabSpan-complete {σ} {k} {efuel} {o₁ = eoTerm t ir okE _} (coreEval {v = v} eqS) =
  let eqIR = toIR-closed σ t k efuel v ir eqS okE
  in eoVal v , oneStep (eoStep eqS eqIR) , refl

-- Layer 2: ANF pass span `AnfIRSys efuel (anfLowerProg prog) ⇀ IRSys efuel prog`.
-- Neither `ReflectsReach` nor `Observable` holds in general here:
-- alpha-renaming is many-to-one, and terms not using `%k` names are not
-- in the image of `anfTerm`.
data AnfObs : Set where
  aoTerm : (ir : Term) → AnfObs
  aoVal  : Val → AnfObs

data AnfObsStep (efuel : ℕ) (prog : List Fun) : AnfObs → AnfObs → Set where
  aoStep : ∀ {ir v} →
           ev efuel prog [] ir ≡ just v →
           AnfObsStep efuel prog (aoTerm ir) (aoVal v)

anfSpan : (efuel : ℕ) (prog : List Fun) → Span (AnfIRSys efuel (anfLowerProg prog)) (IRSys efuel prog)
anfSpan efuel prog = mkSpan
  (mkSys AnfObs (AnfObsStep efuel prog))
  (mkMor (λ { (aoTerm ir) → inj₁ (anfTerm ir , anf-inTail ir) ; (aoVal v) → inj₂ v })
         (λ { (aoStep {ir} eqIR) → oneStep (anfEval (trans (anf-ev-closed efuel prog ir) eqIR)) }))
  (mkMor (λ { (aoTerm ir) → inj₁ ir ; (aoVal v) → inj₂ v })
         (λ { (aoStep eqIR) → oneStep (irEval eqIR) }))

anfSpan-forwardSim : ∀ {efuel prog} → ForwardSim (anfSpan efuel prog)
anfSpan-forwardSim {efuel} {prog} {o₁ = aoTerm ir} (anfEval {v = v} eqAnf) =
  aoVal v , oneStep (aoStep (trans (sym (anf-ev-closed efuel prog ir)) eqAnf)) , refl

anfSpan-complete : ∀ {efuel prog} → Complete (anfSpan efuel prog)
anfSpan-complete {o₁ = aoTerm ir} (irEval {v = v} eqIR) =
  aoVal v , oneStep (aoStep eqIR) , refl

-- Composed 2-pass span (`Core 0 ⇀ Muro.IR ⇀ Muro.IR (ANF)` at `prog = []`).
coreToAnfSpan : (σ : Sig) (k efuel : ℕ) → Span (AnfIRSys efuel (anfLowerProg [])) (CoreSys σ)
coreToAnfSpan σ k efuel = anfSpan efuel [] ∘ₛ elabSpan σ k efuel

coreToAnf-forwardSim : ∀ {σ k efuel} → ForwardSim (coreToAnfSpan σ k efuel)
coreToAnf-forwardSim = forwardSim-comp anfSpan-forwardSim elabSpan-forwardSim

coreToAnf-complete : ∀ {σ k efuel} → Complete (coreToAnfSpan σ k efuel)
coreToAnf-complete = complete-comp anfSpan-complete elabSpan-complete
