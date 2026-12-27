------------------------------------------------------------------------
-- Muro.Tower.IR.Check — layout- and grade-preserving A-normal form
-- (`anfTypedTerm`, `anfTypedFun`, `anfTypedProg`) and `Muro.IR.Check`
-- preservation across ANF.
--
-- Extends `Muro.Tower.IR` (`anfTerm`, `anfFun`, `anfProg`, where fresh
-- temporaries always carry `opaqueL` and `affineG`) to mirror the
-- layout and grade assignment of `lib/muro/ir/anf.ex`:
--
--   1. `SameExec` / `SameExecProg`: two `Muro.IR` terms or programs
--      whose structure, names, literals, and `erasedL` markers match,
--      differing only in non-erased `Layout` and `IRGrade` annotations
--      on live `Let` bindings and `Fun` signatures, have identical
--      `InTail` normalization (`sameExec-inTail`) and identical
--      same-fuel big-step evaluation (`ev-sameExec`).
--   2. `anfT` / `anfTypedTerm` / `anfTypedFun` / `anfTypedProg`:
--      assigns each fresh `:scrut` temporary (`Match`, `Letp`) grade
--      `affineG` (preserving `predGrade` on non-variable scrutinees)
--      and each fresh `:op` temporary grade `reuseG` when its tail
--      computation mentions no free restricted (`linearG`/`affineG`)
--      variables and `linearG` otherwise, with layout `nonErased
--      (inferLay …)`. Proves `anfTyped-inTail`, `anfTypedProg-inTail`,
--      and `anfTyped-ev-closed` via `SameExec` and `Muro.Tower.IR`.
--   3. `Muro.IR.Check` preservation (`inferLay-anfT`, `checkProg-anfTyped`,
--      `checkProg-anfTyped-dataReuse`):
--        * `inferLay` is preserved up to propositional equality (`≡`).
--        * `checkProg book prog ≡ true` and `anfReuseSafeProg book prog
--          ≡ true` imply `checkProg book (anfTypedProg book prog) ≡ true`.
--        * On any program whose `reuseG` sites all have `Data` layouts
--          (`allReuseDataProg book prog ≡ true`, which covers every
--          first-order `+` binder from `CopyOk`), `anfReuseSafeProg`
--          holds automatically (`allReuseData⇒anfReuseSafe`).
--        * Two closed counterexamples (`ex-anfTyped-floated-let-in-nondata-reuse`
--          and `ex-anfTyped-floated-scrut-in-nondata-reuse`) show that
--          `noFloatedRestricted` (which rejects local `linearG`/`affineG`
--          `Let`, `Letp`, and non-atomic `Match` scrutinees) is necessary
--          when a non-`Data` `reuseG` binding wraps a local restricted
--          `Let` or a non-atomic `Match` scrutinee.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Muro.Tower.IR.Check where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; _∨_; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
open import Data.List.Properties using (++-assoc; map-++)
open import Data.List.Relation.Unary.All using (All) renaming ([] to all[]; _∷_ to _∷ₐ_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; _≤ᵇ_; _≡ᵇ_; z≤n; s≤s)
open import Data.Nat.Properties
  using ( ≤-refl; ≤-trans; <-irrefl; m≤n⇒m≤1+n; n<1+n
        ; +-assoc; +-comm; +-identityʳ; +-mono-≤ )
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Data.String.Properties using (_≟_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; _≢_; refl; sym; trans; subst; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (yes; no)

open import Muro.Syntax using
  ( wty; wlit; wof; wton; wadd; wsub; wmul; wcadd; wcsub; wcmul
  ; wdiv; wrem; weq; wlt; wle; wand; wor; wxor; wnot; wshl; wshr
  ; wcast; wbool; wtrue; wfalse; wopt; woptk; wsome; wnone; wlink; wlaw
  )
open import Muro.IR using
  ( IRGrade; linearG; affineG; reuseG
  ; Layout; natL; unitL; opaqueL; erasedL; pairL; streamL; dataL
  ; u8L; u32L; u64L; i64L; wboolL; optL
  ; Term; Var; Let; Call; Con; Match; Ze; Su; Tt; Pair; Letp
  ; Uncons; Abort; Stream; Wrd
  ; Arm; arm; Fun; fn
  )
open import Muro.IR.Soundness using
  ( natV; ttV; pairV; conV; erasedV; wordV; boolV; someV; noneV
  ; Env; shape; resolve; bindParams; bindNames
  ; ev; evList; evArms; invoke
  )
open import Muro.IR.Check using
  ( allBool; nullBool; memStr; noDupStrings
  ; IRCtor; IRData; DataBook; lookupIRData; lookupIRCtor
  ; CheckCtx; mkCtx; CheckEnv; lookupEnv; pushParams; paramsToEnv
  ; liveLayOk; bookWf; dataLay?; layoutAgree; layoutAgree-refl
  ; wrdResultLay; pairLayouts; unconsLayout; padOpaque; ctorFields
  ; armFieldLays; bindLayEnv; inferLay
  ; PathKind; liveP; deadP; UseMap; Path
  ; u0; u1; addUses; dropUse; dropBinder; seqOne; seqPaths
  ; pathGradeOk1; pathGradeOk; pathUnused1; pathUnused
  ; varRestricted; restrictedFree; restrictedFreeList
  ; restrictedFreeCaps; restrictedFreeArms; reuseCaptureOk; predGrade
  ; armFieldGrades; knownFieldCount; armArityOk; expectedTags; armTag; exhaustOk
  ; zipCallArgsOk; zipCtorArgsOk; ctorArgsOk; streamCapsOk
  ; isZe?; peelLay; pushArmEnv; callTargetOk; streamTargetOk
  ; checkTm; checkSeq; checkCaps; checkArmsTop; checkArmsNE
  ; checkOneArm; checkArmBinders
  ; paramsWf; paramsGradeOk; checkFun; checkProg
  )
open import Muro.Tower.IR using
  ( aName; aName-inj; unboundSym; unbound≢aName
  ; isErasedLay; ev-let-live
  ; IsAtom; atVar; atZe; atTt; atCon; atWrd
  ; AllAtom; aa[]; aa∷; AllCapAtom; ac[]; ac∷
  ; InComp; icAtom; icAbort; icSu; icPair; icCon; icWrd; icCall
  ; icUncons; icStream; icMatch
  ; InTail; itComp; itErased; itLet; itLetp
  ; AllArmTail; aat[]; aat∷
  ; flatLet; NotLet; flatLet-live; flatLet-base
  ; Ren; renVar; bindRenList; bindRenList-≤
  ; OpItem; opReady; opBind; wrapOps
  ; anf; anfOne; anfList; anfCaps; anfArms; anfParams
  ; anfFun; anfProg
  ; AtomBounded; abUnbound; abAnf; abZe; abTt; abCon; abWrd
  ; anf-wf; SpineRange; srErased; srLet; srLetp; srBase
  ; anf-range; anf-ev-closed
  )

------------------------------------------------------------------------
-- Boolean conjunction / disjunction helpers.
------------------------------------------------------------------------

∧-intro : ∀ {a b} → a ≡ true → b ≡ true → (a ∧ b) ≡ true
∧-intro refl refl = refl

∧-elim1 : ∀ a b → (a ∧ b) ≡ true → a ≡ true
∧-elim1 true _ _ = refl

∧-elim2 : ∀ a b → (a ∧ b) ≡ true → b ≡ true
∧-elim2 true _ eq = eq

∨-intro1 : ∀ {a} b → a ≡ true → (a ∨ b) ≡ true
∨-intro1 _ refl = refl

∨-intro2 : ∀ a {b} → b ≡ true → (a ∨ b) ≡ true
∨-intro2 true  _    = refl
∨-intro2 false refl = refl

∨-elim : ∀ a b → (a ∨ b) ≡ true → (a ≡ true) ⊎ (b ≡ true)
∨-elim true  _ _  = inj₁ refl
∨-elim false b eq = inj₂ eq

nullBool-++ : ∀ {A : Set} (xs ys : List A) →
              nullBool (xs ++ ys) ≡ (nullBool xs ∧ nullBool ys)
nullBool-++ []       _ = refl
nullBool-++ (_ ∷ _)  _ = refl

allBool-++ : ∀ {A : Set} (p : A → Bool) (xs ys : List A) →
             allBool p (xs ++ ys) ≡ (allBool p xs ∧ allBool p ys)
allBool-++ _ []       _  = refl
allBool-++ p (x ∷ xs) ys with p x
... | false = refl
... | true  = allBool-++ p xs ys

------------------------------------------------------------------------
-- 1. `SameExec`: syntax agreement modulo live `Layout` / `IRGrade` tags.
------------------------------------------------------------------------

mutual
  data SameExec : Term → Term → Set where
    seVar    : ∀ {x} → SameExec (Var x) (Var x)
    seZe     : SameExec Ze Ze
    seTt     : SameExec Tt Tt
    seAbort  : SameExec Abort Abort
    seErased : ∀ {x g₁ g₂ v₁ v₂ b₁ b₂} →
               SameExec v₁ v₂ → SameExec b₁ b₂ →
               SameExec (Let x erasedL g₁ v₁ b₁) (Let x erasedL g₂ v₂ b₂)
    seLet    : ∀ {x l₁ l₂ g₁ g₂ v₁ v₂ b₁ b₂} →
               l₁ ≢ erasedL → l₂ ≢ erasedL →
               SameExec v₁ v₂ → SameExec b₁ b₂ →
               SameExec (Let x l₁ g₁ v₁ b₁) (Let x l₂ g₂ v₂ b₂)
    seLetp   : ∀ {a b e₁ e₂ bd₁ bd₂} →
               SameExec e₁ e₂ → SameExec bd₁ bd₂ →
               SameExec (Letp a b e₁ bd₁) (Letp a b e₂ bd₂)
    seSu     : ∀ {u₁ u₂} → SameExec u₁ u₂ → SameExec (Su u₁) (Su u₂)
    seUncons : ∀ {u₁ u₂} → SameExec u₁ u₂ → SameExec (Uncons u₁) (Uncons u₂)
    sePair   : ∀ {a₁ a₂ b₁ b₂} →
               SameExec a₁ a₂ → SameExec b₁ b₂ →
               SameExec (Pair a₁ b₁) (Pair a₂ b₂)
    seCall   : ∀ {f ts₁ ts₂} →
               SameExecList ts₁ ts₂ → SameExec (Call f ts₁) (Call f ts₂)
    seCon    : ∀ {d c ts₁ ts₂} →
               SameExecList ts₁ ts₂ → SameExec (Con d c ts₁) (Con d c ts₂)
    seWrd    : ∀ {l op ts₁ ts₂} →
               SameExecList ts₁ ts₂ → SameExec (Wrd l op ts₁) (Wrd l op ts₂)
    seStream : ∀ {s₁ s₂ cs₁ cs₂ st} →
               SameExec s₁ s₂ → SameExecCaps cs₁ cs₂ →
               SameExec (Stream s₁ cs₁ st) (Stream s₂ cs₂ st)
    seMatch  : ∀ {s₁ s₂ as₁ as₂} →
               SameExec s₁ s₂ → SameExecArms as₁ as₂ →
               SameExec (Match s₁ as₁) (Match s₂ as₂)

  data SameExecList : List Term → List Term → Set where
    sel[] : SameExecList [] []
    sel∷  : ∀ {t₁ t₂ ts₁ ts₂} →
            SameExec t₁ t₂ → SameExecList ts₁ ts₂ →
            SameExecList (t₁ ∷ ts₁) (t₂ ∷ ts₂)

  data SameExecCaps : List (String × Term) → List (String × Term) → Set where
    sec[] : SameExecCaps [] []
    sec∷  : ∀ {x t₁ t₂ cs₁ cs₂} →
            SameExec t₁ t₂ → SameExecCaps cs₁ cs₂ →
            SameExecCaps ((x , t₁) ∷ cs₁) ((x , t₂) ∷ cs₂)

  data SameExecArms : List Arm → List Arm → Set where
    sea[] : SameExecArms [] []
    sea∷  : ∀ {c ns b₁ b₂ as₁ as₂} →
            SameExec b₁ b₂ → SameExecArms as₁ as₂ →
            SameExecArms (arm c ns b₁ ∷ as₁) (arm c ns b₂ ∷ as₂)

mutual
  sameExec-refl : ∀ t → SameExec t t
  sameExec-refl (Var _)   = seVar
  sameExec-refl Ze        = seZe
  sameExec-refl Tt        = seTt
  sameExec-refl Abort     = seAbort
  sameExec-refl (Let _ lay _ v b) with isErasedLay lay
  ... | yes refl = seErased (sameExec-refl v) (sameExec-refl b)
  ... | no  l≢   = seLet l≢ l≢ (sameExec-refl v) (sameExec-refl b)
  sameExec-refl (Letp _ _ e bd) = seLetp (sameExec-refl e) (sameExec-refl bd)
  sameExec-refl (Su u)          = seSu (sameExec-refl u)
  sameExec-refl (Uncons u)      = seUncons (sameExec-refl u)
  sameExec-refl (Pair a b)      = sePair (sameExec-refl a) (sameExec-refl b)
  sameExec-refl (Call _ ts)     = seCall (sameExecList-refl ts)
  sameExec-refl (Con _ _ ts)    = seCon (sameExecList-refl ts)
  sameExec-refl (Wrd _ _ ts)    = seWrd (sameExecList-refl ts)
  sameExec-refl (Stream s cs _) = seStream (sameExec-refl s) (sameExecCaps-refl cs)
  sameExec-refl (Match s as)    = seMatch (sameExec-refl s) (sameExecArms-refl as)

  sameExecList-refl : ∀ ts → SameExecList ts ts
  sameExecList-refl []       = sel[]
  sameExecList-refl (t ∷ ts) = sel∷ (sameExec-refl t) (sameExecList-refl ts)

  sameExecCaps-refl : ∀ cs → SameExecCaps cs cs
  sameExecCaps-refl []            = sec[]
  sameExecCaps-refl ((_ , t) ∷ cs) = sec∷ (sameExec-refl t) (sameExecCaps-refl cs)

  sameExecArms-refl : ∀ as → SameExecArms as as
  sameExecArms-refl []               = sea[]
  sameExecArms-refl (arm _ _ b ∷ as) = sea∷ (sameExec-refl b) (sameExecArms-refl as)

mutual
  sameExec-sym : ∀ {t₁ t₂} → SameExec t₁ t₂ → SameExec t₂ t₁
  sameExec-sym seVar                    = seVar
  sameExec-sym seZe                     = seZe
  sameExec-sym seTt                     = seTt
  sameExec-sym seAbort                  = seAbort
  sameExec-sym (seErased sv sb)         = seErased (sameExec-sym sv) (sameExec-sym sb)
  sameExec-sym (seLet l₁ l₂ sv sb)      = seLet l₂ l₁ (sameExec-sym sv) (sameExec-sym sb)
  sameExec-sym (seLetp se sbd)          = seLetp (sameExec-sym se) (sameExec-sym sbd)
  sameExec-sym (seSu su)                = seSu (sameExec-sym su)
  sameExec-sym (seUncons su)            = seUncons (sameExec-sym su)
  sameExec-sym (sePair sa sb)           = sePair (sameExec-sym sa) (sameExec-sym sb)
  sameExec-sym (seCall sts)             = seCall (sameExecList-sym sts)
  sameExec-sym (seCon sts)              = seCon (sameExecList-sym sts)
  sameExec-sym (seWrd sts)              = seWrd (sameExecList-sym sts)
  sameExec-sym (seStream ss scs)        = seStream (sameExec-sym ss) (sameExecCaps-sym scs)
  sameExec-sym (seMatch ss sas)         = seMatch (sameExec-sym ss) (sameExecArms-sym sas)

  sameExecList-sym : ∀ {ts₁ ts₂} → SameExecList ts₁ ts₂ → SameExecList ts₂ ts₁
  sameExecList-sym sel[]         = sel[]
  sameExecList-sym (sel∷ st sts) = sel∷ (sameExec-sym st) (sameExecList-sym sts)

  sameExecCaps-sym : ∀ {cs₁ cs₂} → SameExecCaps cs₁ cs₂ → SameExecCaps cs₂ cs₁
  sameExecCaps-sym sec[]         = sec[]
  sameExecCaps-sym (sec∷ st scs) = sec∷ (sameExec-sym st) (sameExecCaps-sym scs)

  sameExecArms-sym : ∀ {as₁ as₂} → SameExecArms as₁ as₂ → SameExecArms as₂ as₁
  sameExecArms-sym sea[]         = sea[]
  sameExecArms-sym (sea∷ sb sas) = sea∷ (sameExec-sym sb) (sameExecArms-sym sas)

sameExec-notLet : ∀ {c₁ c₂} → SameExec c₁ c₂ → NotLet c₁ → NotLet c₂
sameExec-notLet seVar            _        = (λ ()) , (λ ())
sameExec-notLet seZe             _        = (λ ()) , (λ ())
sameExec-notLet seTt             _        = (λ ()) , (λ ())
sameExec-notLet seAbort          _        = (λ ()) , (λ ())
sameExec-notLet (seErased _ _)   (nl , _) = ⊥-elim (nl refl)
sameExec-notLet (seLet _ _ _ _)  (nl , _) = ⊥-elim (nl refl)
sameExec-notLet (seLetp _ _)     (_ , np) = ⊥-elim (np refl)
sameExec-notLet (seSu _)         _        = (λ ()) , (λ ())
sameExec-notLet (seUncons _)     _        = (λ ()) , (λ ())
sameExec-notLet (sePair _ _)     _        = (λ ()) , (λ ())
sameExec-notLet (seCall _)       _        = (λ ()) , (λ ())
sameExec-notLet (seCon _)        _        = (λ ()) , (λ ())
sameExec-notLet (seWrd _)        _        = (λ ()) , (λ ())
sameExec-notLet (seStream _ _)   _        = (λ ()) , (λ ())
sameExec-notLet (seMatch _ _)    _        = (λ ()) , (λ ())

sameExec-flatLet : ∀ {x l₁ l₂ g₁ g₂ r₁ r₂ b₁ b₂} →
                   l₁ ≢ erasedL → l₂ ≢ erasedL →
                   SameExec r₁ r₂ → SameExec b₁ b₂ →
                   SameExec (flatLet x l₁ g₁ r₁ b₁) (flatLet x l₂ g₂ r₂ b₂)
sameExec-flatLet l₁≢ l₂≢ (seErased _ sr) sb =
  seErased seZe (sameExec-flatLet l₁≢ l₂≢ sr sb)
sameExec-flatLet {x} {l₁} {l₂} {g₁} {g₂} {b₁ = b₁} {b₂ = b₂} l₁≢ l₂≢
                 (seLet {x = y} {g₁ = gy₁} {g₂ = gy₂} {v₁} {v₂} {b₁ = r₁} {b₂ = r₂} ly₁≢ ly₂≢ sv sr) sb
  rewrite flatLet-live x l₁ g₁ y gy₁ v₁ r₁ b₁ ly₁≢
        | flatLet-live x l₂ g₂ y gy₂ v₂ r₂ b₂ ly₂≢ =
  seLet ly₁≢ ly₂≢ sv (sameExec-flatLet l₁≢ l₂≢ sr sb)
sameExec-flatLet l₁≢ l₂≢ (seLetp se sr) sb =
  seLetp se (sameExec-flatLet l₁≢ l₂≢ sr sb)
sameExec-flatLet l₁≢ l₂≢ seVar sb = seLet l₁≢ l₂≢ seVar sb
sameExec-flatLet l₁≢ l₂≢ seZe sb = seLet l₁≢ l₂≢ seZe sb
sameExec-flatLet l₁≢ l₂≢ seTt sb = seLet l₁≢ l₂≢ seTt sb
sameExec-flatLet l₁≢ l₂≢ seAbort sb = seLet l₁≢ l₂≢ seAbort sb
sameExec-flatLet l₁≢ l₂≢ (seSu su) sb = seLet l₁≢ l₂≢ (seSu su) sb
sameExec-flatLet l₁≢ l₂≢ (seUncons su) sb = seLet l₁≢ l₂≢ (seUncons su) sb
sameExec-flatLet l₁≢ l₂≢ (sePair sa sbb) sb = seLet l₁≢ l₂≢ (sePair sa sbb) sb
sameExec-flatLet l₁≢ l₂≢ (seCall sts) sb = seLet l₁≢ l₂≢ (seCall sts) sb
sameExec-flatLet l₁≢ l₂≢ (seCon sts) sb = seLet l₁≢ l₂≢ (seCon sts) sb
sameExec-flatLet l₁≢ l₂≢ (seWrd sts) sb = seLet l₁≢ l₂≢ (seWrd sts) sb
sameExec-flatLet l₁≢ l₂≢ (seStream ss scs) sb = seLet l₁≢ l₂≢ (seStream ss scs) sb
sameExec-flatLet l₁≢ l₂≢ (seMatch ss sas) sb = seLet l₁≢ l₂≢ (seMatch ss sas) sb

sameExec-atom : ∀ {t₁ t₂} → SameExec t₁ t₂ → IsAtom t₂ → IsAtom t₁
sameExec-atom seVar         atVar = atVar
sameExec-atom seZe          atZe  = atZe
sameExec-atom seTt          atTt  = atTt
sameExec-atom (seCon sel[]) atCon = atCon
sameExec-atom (seWrd sel[]) atWrd = atWrd

sameExec-allAtom : ∀ {ts₁ ts₂} → SameExecList ts₁ ts₂ → AllAtom ts₂ → AllAtom ts₁
sameExec-allAtom sel[]         aa[]       = aa[]
sameExec-allAtom (sel∷ st sts) (aa∷ a as) =
  aa∷ (sameExec-atom st a) (sameExec-allAtom sts as)

sameExec-allCapAtom : ∀ {cs₁ cs₂} → SameExecCaps cs₁ cs₂ → AllCapAtom cs₂ → AllCapAtom cs₁
sameExec-allCapAtom sec[]         ac[]       = ac[]
sameExec-allCapAtom (sec∷ st scs) (ac∷ a as) =
  ac∷ (sameExec-atom st a) (sameExec-allCapAtom scs as)

mutual
  sameExec-inComp : ∀ {t₁ t₂} → SameExec t₁ t₂ → InComp t₂ → InComp t₁
  sameExec-inComp st               (icAtom a)      = icAtom (sameExec-atom st a)
  sameExec-inComp seAbort          icAbort         = icAbort
  sameExec-inComp (seSu su)        (icSu a)        = icSu (sameExec-atom su a)
  sameExec-inComp (sePair sa sb)   (icPair aa ab)  = icPair (sameExec-atom sa aa) (sameExec-atom sb ab)
  sameExec-inComp (seCon sts)      (icCon as)      = icCon (sameExec-allAtom sts as)
  sameExec-inComp (seWrd sts)      (icWrd as)      = icWrd (sameExec-allAtom sts as)
  sameExec-inComp (seCall sts)     (icCall as)     = icCall (sameExec-allAtom sts as)
  sameExec-inComp (seUncons su)    (icUncons a)    = icUncons (sameExec-atom su a)
  sameExec-inComp (seStream ss cs) (icStream a ac) =
    icStream (sameExec-atom ss a) (sameExec-allCapAtom cs ac)
  sameExec-inComp (seMatch ss sas) (icMatch a aas) =
    icMatch (sameExec-atom ss a) (sameExec-armTail sas aas)

  sameExec-inTail : ∀ {t₁ t₂} → SameExec t₁ t₂ → InTail t₂ → InTail t₁
  sameExec-inTail st                    (itComp ic)       = itComp (sameExec-inComp st ic)
  sameExec-inTail (seErased seZe sb)    (itErased ib)     = itErased (sameExec-inTail sb ib)
  sameExec-inTail (seErased _ _)        (itLet l₂≢ _ _)   = ⊥-elim (l₂≢ refl)
  sameExec-inTail (seLet l₁≢ _ sv sb)   (itLet _ ic ib)   =
    itLet l₁≢ (sameExec-inComp sv ic) (sameExec-inTail sb ib)
  sameExec-inTail (seLet _ l₂≢ _ _)     (itErased _)      = ⊥-elim (l₂≢ refl)
  sameExec-inTail (seLetp se sb)        (itLetp a ib)     =
    itLetp (sameExec-atom se a) (sameExec-inTail sb ib)

  sameExec-armTail : ∀ {as₁ as₂} → SameExecArms as₁ as₂ → AllArmTail as₂ → AllArmTail as₁
  sameExec-armTail sea[]         aat[]       = aat[]
  sameExec-armTail (sea∷ sb sas) (aat∷ ib r) =
    aat∷ (sameExec-inTail sb ib) (sameExec-armTail sas r)

sameExec-spineRange : ∀ {lo hi t₁ t₂} → SameExec t₁ t₂ → SpineRange lo hi t₂ → SpineRange lo hi t₁
sameExec-spineRange (seErased seZe sb) (srErased lo≤j j<hi sr) =
  srErased lo≤j j<hi (sameExec-spineRange sb sr)
sameExec-spineRange (seErased _ _)     (srLet l≢ _ _ _) = ⊥-elim (l≢ refl)
sameExec-spineRange (seLet _ l₂≢ _ _)  (srErased _ _ _) = ⊥-elim (l₂≢ refl)
sameExec-spineRange (seLet l₁≢ _ _ sb) (srLet _ lo≤j j<hi sr) =
  srLet l₁≢ lo≤j j<hi (sameExec-spineRange sb sr)
sameExec-spineRange (seLetp _ sb)      (srLetp lo≤a a<hi lo≤b b<hi sr) =
  srLetp lo≤a a<hi lo≤b b<hi (sameExec-spineRange sb sr)
sameExec-spineRange st                 (srBase nl) =
  srBase (sameExec-notLet (sameExec-sym st) nl)

data SameExecFun : Fun → Fun → Set where
  sef : ∀ {name exp ps₁ ps₂ ret₁ ret₂ b₁ b₂} →
        map proj₁ ps₁ ≡ map proj₁ ps₂ →
        SameExec b₁ b₂ →
        SameExecFun (fn name exp ps₁ ret₁ b₁) (fn name exp ps₂ ret₂ b₂)

data SameExecProg : List Fun → List Fun → Set where
  sep[] : SameExecProg [] []
  sep∷  : ∀ {f₁ f₂ fs₁ fs₂} →
          SameExecFun f₁ f₂ → SameExecProg fs₁ fs₂ →
          SameExecProg (f₁ ∷ fs₁) (f₂ ∷ fs₂)

private
  resolve-sameExec : ∀ {p₁ p₂} → SameExecProg p₁ p₂ → ∀ name →
                     (resolve p₁ name ≡ nothing × resolve p₂ name ≡ nothing)
                     ⊎ Σ Fun (λ f₁ → Σ Fun (λ f₂ →
                         resolve p₁ name ≡ just f₁ ×
                         resolve p₂ name ≡ just f₂ ×
                         SameExecFun f₁ f₂))
  resolve-sameExec sep[] _ = inj₁ (refl , refl)
  resolve-sameExec (sep∷ {f₁ = f₁} {f₂ = f₂} sf@(sef {name = fnm} _ _) sfs) name
    with resolve-sameExec sfs name
  ... | inj₂ (g₁ , g₂ , eq₁ , eq₂ , sg) rewrite eq₁ | eq₂ =
    inj₂ (g₁ , g₂ , refl , refl , sg)
  ... | inj₁ (eq₁ , eq₂) rewrite eq₁ | eq₂ with name ≟ fnm
  ...   | yes _ = inj₂ (f₁ , f₂ , refl , refl , sf)
  ...   | no  _ = inj₁ (refl , refl)

  bindParams-sameNames : ∀ {ps₁ ps₂} e vs →
                         map proj₁ ps₁ ≡ map proj₁ ps₂ →
                         bindParams e ps₁ vs ≡ bindParams e ps₂ vs
  bindParams-sameNames {[]}     {[]}     _ []       _  = refl
  bindParams-sameNames {[]}     {[]}     _ (_ ∷ _)  _  = refl
  bindParams-sameNames {[]}     {_ ∷ _}  _ _        ()
  bindParams-sameNames {_ ∷ _}  {[]}     _ _        ()
  bindParams-sameNames {_ ∷ _}  {_ ∷ _}  _ []       _  = refl
  bindParams-sameNames {(x₁ , _ , _) ∷ ps₁} {(x₂ , _ , _) ∷ ps₂} e (v ∷ vs) eq
    with headEq eq | tailEq eq
    where
    headEq : ∀ {A : Set} {a b : A} {as bs} → (a ∷ as) ≡ (b ∷ bs) → a ≡ b
    headEq refl = refl
    tailEq : ∀ {A : Set} {a b : A} {as bs} → (a ∷ as) ≡ (b ∷ bs) → as ≡ bs
    tailEq refl = refl
  ... | refl | eqTail = bindParams-sameNames ((x₁ , v) ∷ e) vs eqTail

  ev-call-zero′ : ∀ pr env fnm xs → ev zero pr env (Call fnm xs) ≡ nothing
  ev-call-zero′ pr env fnm xs with evList zero pr env xs
  ... | nothing = refl
  ... | just _  = refl

  ev-abort-z : ∀ fuel pr env → ev fuel pr env Abort ≡ nothing
  ev-abort-z zero    _ _ = refl
  ev-abort-z (suc _) _ _ = refl

  ev-uncons-z : ∀ fuel pr env u → ev fuel pr env (Uncons u) ≡ nothing
  ev-uncons-z zero    _ _ _ = refl
  ev-uncons-z (suc _) _ _ _ = refl

  ev-stream-z : ∀ fuel pr env s cs st → ev fuel pr env (Stream s cs st) ≡ nothing
  ev-stream-z zero    _ _ _ _ _ = refl
  ev-stream-z (suc _) _ _ _ _ _ = refl

  invoke-sameExec : ∀ {p₁ p₂} (fuel : ℕ) → SameExecProg p₁ p₂ →
                    (∀ env t₁ t₂ → SameExec t₁ t₂ → ev fuel p₁ env t₁ ≡ ev fuel p₂ env t₂) →
                    ∀ fname vs → invoke fuel p₁ fname vs ≡ invoke fuel p₂ fname vs
  invoke-sameExec fuel sp ih fname vs with resolve-sameExec sp fname
  ... | inj₁ (eq₁ , eq₂) rewrite eq₁ | eq₂ = refl
  ... | inj₂ (fn _ _ ps₁ _ b₁ , fn _ _ ps₂ _ b₂ , eq₁ , eq₂ , sef eqNames sb)
        rewrite eq₁ | eq₂ | bindParams-sameNames [] vs eqNames
        with bindParams [] ps₂ vs
  ...   | nothing   = refl
  ...   | just penv = ih penv b₁ b₂ sb

mutual
  ev-sameExec : ∀ {p₁ p₂} → SameExecProg p₁ p₂ →
                ∀ fuel env {t₁ t₂} → SameExec t₁ t₂ →
                ev fuel p₁ env t₁ ≡ ev fuel p₂ env t₂
  ev-sameExec _  _    _   seVar   = refl
  ev-sameExec _  _    _   seZe    = refl
  ev-sameExec _  _    _   seTt    = refl
  ev-sameExec {p₁} {p₂} _  fuel env seAbort =
    trans (ev-abort-z fuel p₁ env) (sym (ev-abort-z fuel p₂ env))
  ev-sameExec sp fuel env (seErased _ sb) =
    ev-sameExec sp fuel ((_ , erasedV) ∷ env) sb
  ev-sameExec {p₁} {p₂} sp fuel env
              (seLet {x} {l₁} {l₂} {g₁} {g₂} {v₁} {v₂} {b₁} {b₂} l₁≢ l₂≢ sv sb) =
    trans (ev-let-live fuel p₁ env x l₁ g₁ v₁ b₁ l₁≢)
          (trans (stepBind (ev-sameExec sp fuel env sv))
                 (sym (ev-let-live fuel p₂ env x l₂ g₂ v₂ b₂ l₂≢)))
    where
    stepBind : ev fuel p₁ env v₁ ≡ ev fuel p₂ env v₂ →
               (ev fuel p₁ env v₁ >>= λ val → ev fuel p₁ ((x , val) ∷ env) b₁)
               ≡ (ev fuel p₂ env v₂ >>= λ val → ev fuel p₂ ((x , val) ∷ env) b₂)
    stepBind eqV rewrite eqV with ev fuel p₂ env v₂
    ... | nothing  = refl
    ... | just val = ev-sameExec sp fuel ((x , val) ∷ env) sb
  ev-sameExec {p₁} {p₂} sp fuel env (seLetp {e₁ = e₁} {e₂ = e₂} se sbd)
    with ev fuel p₁ env e₁ | ev fuel p₂ env e₂ | ev-sameExec sp fuel env se
  ... | ._ | nothing         | refl = refl
  ... | ._ | just (pairV va vb) | refl =
    ev-sameExec sp fuel ((_ , vb) ∷ (_ , va) ∷ env) sbd
  ... | ._ | just (natV _)     | refl = refl
  ... | ._ | just ttV          | refl = refl
  ... | ._ | just (conV _ _ _) | refl = refl
  ... | ._ | just erasedV      | refl = refl
  ... | ._ | just (wordV _ _)  | refl = refl
  ... | ._ | just (boolV _)    | refl = refl
  ... | ._ | just (someV _)    | refl = refl
  ... | ._ | just noneV        | refl = refl
  ev-sameExec {p₁} {p₂} sp fuel env (seSu {u₁} {u₂} su)
    with ev fuel p₁ env u₁ | ev fuel p₂ env u₂ | ev-sameExec sp fuel env su
  ... | ._ | nothing            | refl = refl
  ... | ._ | just (natV _)      | refl = refl
  ... | ._ | just ttV           | refl = refl
  ... | ._ | just (pairV _ _)   | refl = refl
  ... | ._ | just (conV _ _ _)  | refl = refl
  ... | ._ | just erasedV       | refl = refl
  ... | ._ | just (wordV _ _)   | refl = refl
  ... | ._ | just (boolV _)     | refl = refl
  ... | ._ | just (someV _)     | refl = refl
  ... | ._ | just noneV         | refl = refl
  ev-sameExec {p₁} {p₂} _  fuel env (seUncons {u₁} {u₂} _) =
    trans (ev-uncons-z fuel p₁ env u₁) (sym (ev-uncons-z fuel p₂ env u₂))
  ev-sameExec {p₁} {p₂} sp fuel env (sePair {a₁} {a₂} {b₁} {b₂} sa sb)
    with ev fuel p₁ env a₁ | ev fuel p₂ env a₂ | ev-sameExec sp fuel env sa
  ... | ._ | nothing | refl = refl
  ... | ._ | just _  | refl
        with ev fuel p₁ env b₁ | ev fuel p₂ env b₂ | ev-sameExec sp fuel env sb
  ...   | ._ | nothing | refl = refl
  ...   | ._ | just _  | refl = refl
  ev-sameExec {p₁} {p₂} _  zero       env (seCall {f} {ts₁} {ts₂} _) =
    trans (ev-call-zero′ p₁ env f ts₁) (sym (ev-call-zero′ p₂ env f ts₂))
  ev-sameExec {p₁} {p₂} sp (suc fuel) env (seCall {f} {ts₁} {ts₂} sts)
    with evList (suc fuel) p₁ env ts₁ | evList (suc fuel) p₂ env ts₂
       | evList-sameExec sp (suc fuel) env sts
  ... | ._ | nothing | refl = refl
  ... | ._ | just vs | refl =
    invoke-sameExec fuel sp (λ e _ _ s → ev-sameExec sp fuel e s) f vs
  ev-sameExec {p₁} {p₂} sp fuel env (seCon {ts₁ = ts₁} {ts₂ = ts₂} sts)
    with evList fuel p₁ env ts₁ | evList fuel p₂ env ts₂
       | evList-sameExec sp fuel env sts
  ... | ._ | nothing | refl = refl
  ... | ._ | just _  | refl = refl
  ev-sameExec {p₁} {p₂} sp fuel env (seWrd {ts₁ = ts₁} {ts₂ = ts₂} sts)
    with evList fuel p₁ env ts₁ | evList fuel p₂ env ts₂
       | evList-sameExec sp fuel env sts
  ... | ._ | nothing | refl = refl
  ... | ._ | just _  | refl = refl
  ev-sameExec {p₁} {p₂} _  fuel env (seStream {s₁} {s₂} {cs₁} {cs₂} {st} _ _) =
    trans (ev-stream-z fuel p₁ env s₁ cs₁ st) (sym (ev-stream-z fuel p₂ env s₂ cs₂ st))
  ev-sameExec {p₁} {p₂} sp fuel env (seMatch {s₁} {s₂} ss sas)
    with ev fuel p₁ env s₁ | ev fuel p₂ env s₂ | ev-sameExec sp fuel env ss
  ... | ._ | nothing | refl = refl
  ... | ._ | just v  | refl with shape v
  ...   | nothing          = refl
  ...   | just (tag , fs)  = evArms-sameExec sp fuel env sas tag fs

  evList-sameExec : ∀ {p₁ p₂} → SameExecProg p₁ p₂ →
                    ∀ fuel env {ts₁ ts₂} → SameExecList ts₁ ts₂ →
                    evList fuel p₁ env ts₁ ≡ evList fuel p₂ env ts₂
  evList-sameExec _  _    _   sel[] = refl
  evList-sameExec {p₁} {p₂} sp fuel env (sel∷ {t₁} {t₂} {ts₁} {ts₂} st sts)
    with ev fuel p₁ env t₁ | ev fuel p₂ env t₂ | ev-sameExec sp fuel env st
  ... | ._ | nothing | refl = refl
  ... | ._ | just _  | refl
        with evList fuel p₁ env ts₁ | evList fuel p₂ env ts₂ | evList-sameExec sp fuel env sts
  ...   | ._ | nothing | refl = refl
  ...   | ._ | just _  | refl = refl

  evArms-sameExec : ∀ {p₁ p₂} → SameExecProg p₁ p₂ →
                    ∀ fuel env {as₁ as₂} → SameExecArms as₁ as₂ →
                    ∀ tag fs → evArms fuel p₁ env as₁ tag fs ≡ evArms fuel p₂ env as₂ tag fs
  evArms-sameExec _  _    _   sea[] _ _ = refl
  evArms-sameExec sp fuel env (sea∷ {c} {ns} sb sas) tag fs with c ≟ tag
  ... | no  _ = evArms-sameExec sp fuel env sas tag fs
  ... | yes _ with bindNames env ns fs
  ...   | nothing   = refl
  ...   | just env′ = ev-sameExec sp fuel env′ sb

------------------------------------------------------------------------
-- 2. Layout- and grade-aware ANF (`anfT`, `anfTypedProg`).
------------------------------------------------------------------------

nonErased : Layout → Layout
nonErased erasedL = opaqueL
nonErased l       = l

nonErased≢ : ∀ l → nonErased l ≢ erasedL
nonErased≢ natL        ()
nonErased≢ unitL       ()
nonErased≢ opaqueL     ()
nonErased≢ erasedL     ()
nonErased≢ (pairL _ _) ()
nonErased≢ (streamL _) ()
nonErased≢ (dataL _)   ()
nonErased≢ u8L         ()
nonErased≢ u32L        ()
nonErased≢ u64L        ()
nonErased≢ i64L        ()
nonErased≢ wboolL      ()
nonErased≢ (optL _)    ()

liveLayOk-nonErased : ∀ {l} → liveLayOk l ≡ true → nonErased l ≡ l
liveLayOk-nonErased {natL}        _  = refl
liveLayOk-nonErased {unitL}       _  = refl
liveLayOk-nonErased {opaqueL}     _  = refl
liveLayOk-nonErased {erasedL}     ()
liveLayOk-nonErased {pairL _ _}   _  = refl
liveLayOk-nonErased {streamL _}   _  = refl
liveLayOk-nonErased {dataL _}     _  = refl
liveLayOk-nonErased {u8L}         _  = refl
liveLayOk-nonErased {u32L}        _  = refl
liveLayOk-nonErased {u64L}        _  = refl
liveLayOk-nonErased {i64L}        _  = refl
liveLayOk-nonErased {wboolL}      _  = refl
liveLayOk-nonErased {optL _}      _  = refl

liveLayOk≢erased : ∀ {l} → liveLayOk l ≡ true → l ≢ erasedL
liveLayOk≢erased {erasedL} () refl

liveLayOk-nonErased-true : ∀ {l} → liveLayOk l ≡ true → liveLayOk (nonErased l) ≡ true
liveLayOk-nonErased-true {l} eq = trans (cong liveLayOk (liveLayOk-nonErased {l} eq)) eq

data OpKind : Set where
  scrutK opK : OpKind

opGrade : OpKind → CheckEnv → Term → IRGrade
opGrade scrutK _    _    = affineG
opGrade opK    cenv comp =
  if nullBool (restrictedFree cenv [] comp) then reuseG else linearG

-- Walks the outer `Let`/`Letp` spine of an normalized `InTail` term,
-- extending `cenv` identically to `checkTm`, and returns `(cenv′ , comp)`.
tailComp : CheckCtx → CheckEnv → Term → CheckEnv × Term
tailComp ctx cenv (Let y erasedL gy _ b) =
  tailComp ctx ((y , erasedL , gy) ∷ cenv) b
tailComp ctx cenv (Let y ly gy _ b) =
  tailComp ctx ((y , ly , gy) ∷ cenv) b
tailComp ctx cenv (Letp a b e body) =
  let la , lb = pairLayouts (inferLay ctx cenv e)
  in tailComp ctx ((b , lb , affineG) ∷ (a , la , affineG) ∷ cenv) body
tailComp _   cenv comp = cenv , comp

data TOpItem : Set where
  topReady : (a : Term) → TOpItem
  topBind  : (rhs : Term) → (k : ℕ) → (lay : Layout) → (g : IRGrade) → TOpItem

wrapTOps : List TOpItem → Term → Term
wrapTOps []                          body = body
wrapTOps (topReady _          ∷ ops) body = wrapTOps ops body
wrapTOps (topBind rhs k lay g ∷ ops) body =
  flatLet (aName k) (nonErased lay) g rhs (wrapTOps ops body)

mutual
  anfT : CheckCtx → CheckEnv → Ren → ℕ → Term → Term × ℕ
  anfT _   _    ren n (Var x) = Var (renVar ren x) , n
  anfT _   _    _   n Ze      = Ze , n
  anfT _   _    _   n Tt      = Tt , n
  anfT _   _    _   n Abort   = Abort , n
  anfT ctx cenv ren n (Let x lay g v body) with isErasedLay lay
  ... | yes _ =
    let body′ , n′ = anfT ctx ((aName n , erasedL , g) ∷ cenv) ((x , n) ∷ ren) (suc n) body
    in Let (aName n) erasedL g Ze body′ , n′
  ... | no _ =
    let v′    , n₁  = anfT ctx cenv ren n v
        cenv₁ , _   = tailComp ctx cenv v′
        body′ , n₂  = anfT ctx ((aName n₁ , lay , g) ∷ cenv₁) ((x , n₁) ∷ ren) (suc n₁) body
    in flatLet (aName n₁) lay g v′ body′ , n₂
  anfT ctx cenv ren n (Letp xa xb e body) =
    let item , ae , cenv₁ , n₁ = anfTOne scrutK ctx cenv ren n e
        la   , lb              = pairLayouts (inferLay ctx cenv₁ ae)
        cenv₂                  = (aName (suc n₁) , lb , affineG) ∷ (aName n₁ , la , affineG) ∷ cenv₁
        body′ , n₂             = anfT ctx cenv₂ ((xb , suc n₁) ∷ (xa , n₁) ∷ ren) (suc (suc n₁)) body
    in wrapTOps (item ∷ []) (Letp (aName n₁) (aName (suc n₁)) ae body′) , n₂
  anfT ctx cenv ren n (Su t) =
    let item , at , _ , n₁ = anfTOne opK ctx cenv ren n t
    in wrapTOps (item ∷ []) (Su at) , n₁
  anfT ctx cenv ren n (Pair a b) =
    let item₁ , aa , cenv₁ , n₁ = anfTOne opK ctx cenv ren n a
        item₂ , ab , _     , n₂ = anfTOne opK ctx cenv₁ ren n₁ b
    in wrapTOps (item₁ ∷ item₂ ∷ []) (Pair aa ab) , n₂
  anfT ctx cenv ren n (Con d c ts) =
    let items , ats , _ , n₁ = anfTList ctx cenv ren n ts
    in wrapTOps items (Con d c ats) , n₁
  anfT ctx cenv ren n (Wrd lay op ts) =
    let items , ats , _ , n₁ = anfTList ctx cenv ren n ts
    in wrapTOps items (Wrd lay op ats) , n₁
  anfT ctx cenv ren n (Call fname ts) =
    let items , ats , _ , n₁ = anfTList ctx cenv ren n ts
    in wrapTOps items (Call fname ats) , n₁
  anfT ctx cenv ren n (Uncons t) =
    let item , at , _ , n₁ = anfTOne opK ctx cenv ren n t
    in wrapTOps (item ∷ []) (Uncons at) , n₁
  anfT ctx cenv ren n (Stream seed caps step) =
    let items , acaps , cenv₁ , n₁ = anfTCaps ctx cenv ren 0 n caps
        itemS , aseed , _     , n₂ = anfTOne opK ctx cenv₁ ren n₁ seed
    in wrapTOps (items ++ (itemS ∷ [])) (Stream aseed acaps step) , n₂
  anfT ctx cenv ren n (Match s arms) =
    let item  , as , cenv₁ , n₁ = anfTOne scrutK ctx cenv ren n s
        slay                    = inferLay ctx cenv₁ as
        arms′ , n₂              = anfTArms ctx cenv₁ as slay ren n₁ arms
    in wrapTOps (item ∷ []) (Match as arms′) , n₂

  anfTOne : OpKind → CheckCtx → CheckEnv → Ren → ℕ → Term →
            TOpItem × Term × CheckEnv × ℕ
  anfTOne _    _   cenv ren n (Var x)      = topReady (Var (renVar ren x)) , Var (renVar ren x) , cenv , n
  anfTOne _    _   cenv _   n Ze           = topReady Ze , Ze , cenv , n
  anfTOne _    _   cenv _   n Tt           = topReady Tt , Tt , cenv , n
  anfTOne _    _   cenv _   n (Con d c []) = topReady (Con d c []) , Con d c [] , cenv , n
  anfTOne _    _   cenv _   n (Wrd l o []) = topReady (Wrd l o []) , Wrd l o [] , cenv , n
  anfTOne kind ctx cenv ren n t =
    let t′    , n₁   = anfT ctx cenv ren n t
        cenv₁ , comp = tailComp ctx cenv t′
        lay          = nonErased (inferLay ctx cenv₁ comp)
        g            = opGrade kind cenv₁ comp
    in topBind t′ n₁ lay g , Var (aName n₁) , ((aName n₁ , lay , g) ∷ cenv₁) , suc n₁

  anfTList : CheckCtx → CheckEnv → Ren → ℕ → List Term →
             List TOpItem × List Term × CheckEnv × ℕ
  anfTList _   cenv _   n []       = [] , [] , cenv , n
  anfTList ctx cenv ren n (t ∷ ts) =
    let item  , at  , cenv₁ , n₁ = anfTOne opK ctx cenv ren n t
        items , ats , cenv₂ , n₂ = anfTList ctx cenv₁ ren n₁ ts
    in (item ∷ items) , (at ∷ ats) , cenv₂ , n₂

  anfTCaps : CheckCtx → CheckEnv → Ren → ℕ → ℕ → List (String × Term) →
             List TOpItem × List (String × Term) × CheckEnv × ℕ
  anfTCaps _   cenv _   _  n []            = [] , [] , cenv , n
  anfTCaps ctx cenv ren ix n ((_ , t) ∷ cs) =
    let item  , at  , cenv₁ , n₁ = anfTOne opK ctx cenv ren n t
        items , acs , cenv₂ , n₂ = anfTCaps ctx cenv₁ ren (suc ix) n₁ cs
    in (item ∷ items) , ((aName ix , at) ∷ acs) , cenv₂ , n₂

  anfTArms : CheckCtx → CheckEnv → Term → Layout → Ren → ℕ → List Arm →
             List Arm × ℕ
  anfTArms _   _    _     _    _   n [] = [] , n
  anfTArms ctx cenv scrut slay ren n (arm c names body ∷ as) =
    let ren′  , names′ , n₁ = bindRenList ren n names
        lays                = armFieldLays (CheckCtx.book ctx) slay c names′
        mgs                 = armFieldGrades (CheckCtx.book ctx) cenv scrut slay c
        cenv′               = pushArmEnv cenv names′ lays mgs
        body′ , n₂          = anfT ctx cenv′ ren′ n₁ body
        as′   , n₃          = anfTArms ctx cenv scrut slay ren n₂ as
    in (arm c names′ body′ ∷ as′) , n₃

anfTypedTerm : CheckCtx → Term → Term
anfTypedTerm ctx t = proj₁ (anfT ctx [] [] 0 t)

anfTypedFun : CheckCtx → Fun → Fun
anfTypedFun ctx (fn name exp ps ret body) =
  let ren , ps′ , n₀ = anfParams [] 0 ps
      cenv₀          = paramsToEnv ps′
  in fn name exp ps′ ret (proj₁ (anfT ctx cenv₀ ren n₀ body))

anfTypedProg : Maybe DataBook → List Fun → List Fun
anfTypedProg book prog =
  let ctx = mkCtx prog book
  in map (anfTypedFun ctx) prog

------------------------------------------------------------------------
-- `anfT` agrees with `anf` up to `SameExec`, immediately transferring
-- `InTail`, `SpineRange`, and same-fuel big-step `ev` equivalence.
------------------------------------------------------------------------

data SameOpItem : TOpItem → OpItem → Set where
  soiReady : ∀ {a} → SameOpItem (topReady a) (opReady a)
  soiBind  : ∀ {r₁ r₂ k lay g} → SameExec r₁ r₂ → SameOpItem (topBind r₁ k lay g) (opBind r₂ k)

data SameOps : List TOpItem → List OpItem → Set where
  so[] : SameOps [] []
  so∷  : ∀ {i₁ i₂ tops ops} → SameOpItem i₁ i₂ → SameOps tops ops → SameOps (i₁ ∷ tops) (i₂ ∷ ops)

sameOps-++ : ∀ {xs₁ xs₂ ys₁ ys₂} →
             SameOps xs₁ xs₂ → SameOps ys₁ ys₂ →
             SameOps (xs₁ ++ ys₁) (xs₂ ++ ys₂)
sameOps-++ so[]         sy = sy
sameOps-++ (so∷ si sx)  sy = so∷ si (sameOps-++ sx sy)

wrapTOps-sameExec : ∀ {tops ops b₁ b₂} →
                    SameOps tops ops → SameExec b₁ b₂ →
                    SameExec (wrapTOps tops b₁) (wrapOps ops b₂)
wrapTOps-sameExec so[]                       sb = sb
wrapTOps-sameExec (so∷ soiReady so)          sb = wrapTOps-sameExec so sb
wrapTOps-sameExec (so∷ (soiBind {lay = lay} sr) so) sb =
  sameExec-flatLet (nonErased≢ lay) (λ ()) sr (wrapTOps-sameExec so sb)

data AnfTOneView (kind : OpKind) (ctx : CheckCtx) (cenv : CheckEnv)
                 (ren : Ren) (n : ℕ) (t : Term) : Set where
  atovReady : ∀ {at} →
              IsAtom at →
              at ≡ proj₁ (anfT ctx cenv ren n t) →
              anfTOne kind ctx cenv ren n t ≡ (topReady at , at , cenv , n) →
              anfOne ren n t ≡ (opReady at , at , n) →
              AnfTOneView kind ctx cenv ren n t
  atovBind  : let t′ , n₁ = anfT ctx cenv ren n t
                  cenv₁ , comp = tailComp ctx cenv t′
                  lay = nonErased (inferLay ctx cenv₁ comp)
                  g   = opGrade kind cenv₁ comp
                  u′ , m₁ = anf ren n t
              in anfTOne kind ctx cenv ren n t ≡
                   (topBind t′ n₁ lay g , Var (aName n₁) , ((aName n₁ , lay , g) ∷ cenv₁) , suc n₁) →
                 anfOne ren n t ≡ (opBind u′ m₁ , Var (aName m₁) , suc m₁) →
                 AnfTOneView kind ctx cenv ren n t

viewAnfTOne : ∀ kind ctx cenv ren n t → AnfTOneView kind ctx cenv ren n t
viewAnfTOne _ _ _ _ _ (Var _)           = atovReady atVar refl refl refl
viewAnfTOne _ _ _ _ _ Ze                = atovReady atZe  refl refl refl
viewAnfTOne _ _ _ _ _ Tt                = atovReady atTt  refl refl refl
viewAnfTOne _ _ _ _ _ (Con _ _ [])      = atovReady atCon refl refl refl
viewAnfTOne _ _ _ _ _ (Wrd _ _ [])      = atovReady atWrd refl refl refl
viewAnfTOne _ _ _ _ _ (Con _ _ (_ ∷ _)) = atovBind refl refl
viewAnfTOne _ _ _ _ _ (Wrd _ _ (_ ∷ _)) = atovBind refl refl
viewAnfTOne _ _ _ _ _ (Let _ _ _ _ _)   = atovBind refl refl
viewAnfTOne _ _ _ _ _ (Letp _ _ _ _)    = atovBind refl refl
viewAnfTOne _ _ _ _ _ (Su _)            = atovBind refl refl
viewAnfTOne _ _ _ _ _ (Pair _ _)        = atovBind refl refl
viewAnfTOne _ _ _ _ _ (Call _ _)        = atovBind refl refl
viewAnfTOne _ _ _ _ _ (Uncons _)        = atovBind refl refl
viewAnfTOne _ _ _ _ _ Abort             = atovBind refl refl
viewAnfTOne _ _ _ _ _ (Stream _ _ _)    = atovBind refl refl
viewAnfTOne _ _ _ _ _ (Match _ _)       = atovBind refl refl

mutual
  anfT-sameExec : ∀ ctx cenv ren n t →
                  proj₂ (anfT ctx cenv ren n t) ≡ proj₂ (anf ren n t) ×
                  SameExec (proj₁ (anfT ctx cenv ren n t)) (proj₁ (anf ren n t))
  anfT-sameExec _   _    _   _ (Var _) = refl , seVar
  anfT-sameExec _   _    _   _ Ze      = refl , seZe
  anfT-sameExec _   _    _   _ Tt      = refl , seTt
  anfT-sameExec _   _    _   _ Abort   = refl , seAbort
  anfT-sameExec ctx cenv ren n (Let x lay g v body) with isErasedLay lay
  ... | yes _ =
    let eqN , seB = anfT-sameExec ctx ((aName n , erasedL , g) ∷ cenv) ((x , n) ∷ ren) (suc n) body
    in eqN , seErased seZe seB
  ... | no lay≢ =
    let eqN₁ , seV = anfT-sameExec ctx cenv ren n v
        v′  , n₁   = anfT ctx cenv ren n v
        cenv₁ , _  = tailComp ctx cenv v′
    in stepLive eqN₁ seV
    where
    stepLive : proj₂ (anfT ctx cenv ren n v) ≡ proj₂ (anf ren n v) →
               SameExec (proj₁ (anfT ctx cenv ren n v)) (proj₁ (anf ren n v)) →
               let v′  , n₁  = anfT ctx cenv ren n v
                   cenv₁ , _ = tailComp ctx cenv v′
                   b′  , n₂  = anfT ctx ((aName n₁ , lay , g) ∷ cenv₁) ((x , n₁) ∷ ren) (suc n₁) body
                   u′  , m₁  = anf ren n v
                   ub′ , m₂  = anf ((x , m₁) ∷ ren) (suc m₁) body
               in n₂ ≡ m₂ × SameExec (flatLet (aName n₁) lay g v′ b′) (flatLet (aName m₁) lay g u′ ub′)
    stepLive eqN₁ seV rewrite eqN₁ =
      let m₁ = proj₂ (anf ren n v)
          cenv₁ = proj₁ (tailComp ctx cenv (proj₁ (anfT ctx cenv ren n v)))
          eqN₂ , seB = anfT-sameExec ctx ((aName m₁ , lay , g) ∷ cenv₁) ((x , m₁) ∷ ren) (suc m₁) body
      in eqN₂ , sameExec-flatLet lay≢ lay≢ seV seB
  anfT-sameExec ctx cenv ren n (Letp xa xb e body) =
    let eqN₁ , eqAe , soE = anfTOne-sameExec scrutK ctx cenv ren n e
    in stepLetp eqN₁ eqAe soE
    where
    stepLetp : let it₁ , ae₁ , ce₁ , n₁ = anfTOne scrutK ctx cenv ren n e
                   it₂ , ae₂ , m₁       = anfOne ren n e
               in n₁ ≡ m₁ → ae₁ ≡ ae₂ → SameOpItem it₁ it₂ →
                  proj₂ (anfT ctx cenv ren n (Letp xa xb e body)) ≡ proj₂ (anf ren n (Letp xa xb e body)) ×
                  SameExec (proj₁ (anfT ctx cenv ren n (Letp xa xb e body))) (proj₁ (anf ren n (Letp xa xb e body)))
    stepLetp eqN₁ eqAe soE rewrite eqN₁ | eqAe =
      let _ , ae₂ , m₁ = anfOne ren n e
          ce₁ = proj₁ (proj₂ (proj₂ (anfTOne scrutK ctx cenv ren n e)))
          la , lb = pairLayouts (inferLay ctx ce₁ ae₂)
          ce₂ = (aName (suc m₁) , lb , affineG) ∷ (aName m₁ , la , affineG) ∷ ce₁
          eqN₂ , seB = anfT-sameExec ctx ce₂ ((xb , suc m₁) ∷ (xa , m₁) ∷ ren) (suc (suc m₁)) body
      in eqN₂ , wrapTOps-sameExec (so∷ soE so[]) (seLetp (sameExec-refl ae₂) seB)
  anfT-sameExec ctx cenv ren n (Su t) =
    let eqN₁ , eqAt , soT = anfTOne-sameExec opK ctx cenv ren n t
    in eqN₁ , wrapTOps-sameExec (so∷ soT so[]) (cong-seSu eqAt)
    where
    cong-seSu : ∀ {a₁ a₂} → a₁ ≡ a₂ → SameExec (Su a₁) (Su a₂)
    cong-seSu refl = seSu (sameExec-refl _)
  anfT-sameExec ctx cenv ren n (Pair a b) =
    let eqN₁ , eqAa , soA = anfTOne-sameExec opK ctx cenv ren n a
    in stepPair eqN₁ eqAa soA
    where
    stepPair : let it₁ , aa₁ , ce₁ , n₁ = anfTOne opK ctx cenv ren n a
                   it₂ , aa₂ , m₁       = anfOne ren n a
               in n₁ ≡ m₁ → aa₁ ≡ aa₂ → SameOpItem it₁ it₂ →
                  proj₂ (anfT ctx cenv ren n (Pair a b)) ≡ proj₂ (anf ren n (Pair a b)) ×
                  SameExec (proj₁ (anfT ctx cenv ren n (Pair a b))) (proj₁ (anf ren n (Pair a b)))
    stepPair eqN₁ eqAa soA rewrite eqN₁ | eqAa =
      let ce₁ = proj₁ (proj₂ (proj₂ (anfTOne opK ctx cenv ren n a)))
          m₁  = proj₂ (proj₂ (anfOne ren n a))
          eqN₂ , eqAb , soB = anfTOne-sameExec opK ctx ce₁ ren m₁ b
      in eqN₂ , wrapTOps-sameExec (so∷ soA (so∷ soB so[])) (cong-sePair eqAb)
      where
      cong-sePair : ∀ {x b₁ b₂} → b₁ ≡ b₂ → SameExec (Pair x b₁) (Pair x b₂)
      cong-sePair refl = sePair (sameExec-refl _) (sameExec-refl _)
  anfT-sameExec ctx cenv ren n (Con d c ts) =
    let eqN₁ , eqAts , soTs = anfTList-sameExec ctx cenv ren n ts
    in eqN₁ , wrapTOps-sameExec soTs (cong-seCon eqAts)
    where
    cong-seCon : ∀ {as₁ as₂} → as₁ ≡ as₂ → SameExec (Con d c as₁) (Con d c as₂)
    cong-seCon refl = seCon (sameExecList-refl _)
  anfT-sameExec ctx cenv ren n (Wrd lay op ts) =
    let eqN₁ , eqAts , soTs = anfTList-sameExec ctx cenv ren n ts
    in eqN₁ , wrapTOps-sameExec soTs (cong-seWrd eqAts)
    where
    cong-seWrd : ∀ {as₁ as₂} → as₁ ≡ as₂ → SameExec (Wrd lay op as₁) (Wrd lay op as₂)
    cong-seWrd refl = seWrd (sameExecList-refl _)
  anfT-sameExec ctx cenv ren n (Call fname ts) =
    let eqN₁ , eqAts , soTs = anfTList-sameExec ctx cenv ren n ts
    in eqN₁ , wrapTOps-sameExec soTs (cong-seCall eqAts)
    where
    cong-seCall : ∀ {as₁ as₂} → as₁ ≡ as₂ → SameExec (Call fname as₁) (Call fname as₂)
    cong-seCall refl = seCall (sameExecList-refl _)
  anfT-sameExec ctx cenv ren n (Uncons t) =
    let eqN₁ , eqAt , soT = anfTOne-sameExec opK ctx cenv ren n t
    in eqN₁ , wrapTOps-sameExec (so∷ soT so[]) (cong-seUnc eqAt)
    where
    cong-seUnc : ∀ {a₁ a₂} → a₁ ≡ a₂ → SameExec (Uncons a₁) (Uncons a₂)
    cong-seUnc refl = seUncons (sameExec-refl _)
  anfT-sameExec ctx cenv ren n (Stream seed caps step) =
    let eqN₁ , eqAcs , soC = anfTCaps-sameExec ctx cenv ren 0 n caps
    in stepStr eqN₁ eqAcs soC
    where
    stepStr : let its₁ , cs₁ , ce₁ , n₁ = anfTCaps ctx cenv ren 0 n caps
                  its₂ , cs₂ , m₁       = anfCaps ren 0 n caps
              in n₁ ≡ m₁ → cs₁ ≡ cs₂ → SameOps its₁ its₂ →
                 proj₂ (anfT ctx cenv ren n (Stream seed caps step)) ≡ proj₂ (anf ren n (Stream seed caps step)) ×
                 SameExec (proj₁ (anfT ctx cenv ren n (Stream seed caps step))) (proj₁ (anf ren n (Stream seed caps step)))
    stepStr eqN₁ eqAcs soC rewrite eqN₁ | eqAcs =
      let ce₁ = proj₁ (proj₂ (proj₂ (anfTCaps ctx cenv ren 0 n caps)))
          m₁  = proj₂ (proj₂ (anfCaps ren 0 n caps))
          eqN₂ , eqAs , soS = anfTOne-sameExec opK ctx ce₁ ren m₁ seed
      in eqN₂ , wrapTOps-sameExec (sameOps-++ soC (so∷ soS so[])) (cong-seStr eqAs)
      where
      cong-seStr : ∀ {cs s₁ s₂} → s₁ ≡ s₂ → SameExec (Stream s₁ cs step) (Stream s₂ cs step)
      cong-seStr refl = seStream (sameExec-refl _) (sameExecCaps-refl _)
  anfT-sameExec ctx cenv ren n (Match s arms) =
    let eqN₁ , eqAs , soS = anfTOne-sameExec scrutK ctx cenv ren n s
    in stepMat eqN₁ eqAs soS
    where
    stepMat : let it₁ , as₁ , ce₁ , n₁ = anfTOne scrutK ctx cenv ren n s
                  it₂ , as₂ , m₁       = anfOne ren n s
              in n₁ ≡ m₁ → as₁ ≡ as₂ → SameOpItem it₁ it₂ →
                 proj₂ (anfT ctx cenv ren n (Match s arms)) ≡ proj₂ (anf ren n (Match s arms)) ×
                 SameExec (proj₁ (anfT ctx cenv ren n (Match s arms))) (proj₁ (anf ren n (Match s arms)))
    stepMat eqN₁ eqAs soS rewrite eqN₁ | eqAs =
      let _ , as₂ , m₁ = anfOne ren n s
          ce₁  = proj₁ (proj₂ (proj₂ (anfTOne scrutK ctx cenv ren n s)))
          slay = inferLay ctx ce₁ as₂
          eqN₂ , seArms = anfTArms-sameExec ctx ce₁ as₂ slay ren m₁ arms
      in eqN₂ , wrapTOps-sameExec (so∷ soS so[]) (seMatch (sameExec-refl as₂) seArms)

  anfTOne-sameExec : ∀ kind ctx cenv ren n t →
                     let it₁ , at₁ , _ , n₁ = anfTOne kind ctx cenv ren n t
                         it₂ , at₂ , m₁     = anfOne ren n t
                     in n₁ ≡ m₁ × at₁ ≡ at₂ × SameOpItem it₁ it₂
  anfTOne-sameExec kind ctx cenv ren n t with viewAnfTOne kind ctx cenv ren n t
  ... | atovReady _ _ eq₁ eq₂ rewrite eq₁ | eq₂ = refl , refl , soiReady
  ... | atovBind eq₁ eq₂      rewrite eq₁ | eq₂ =
    let eqN , seT = anfT-sameExec ctx cenv ren n t
    in cong suc eqN , cong (λ k → Var (aName k)) eqN , stepBind eqN seT
    where
    stepBind : ∀ {r₁ r₂ k₁ k₂ lay g} → k₁ ≡ k₂ → SameExec r₁ r₂ →
               SameOpItem (topBind r₁ k₁ lay g) (opBind r₂ k₂)
    stepBind refl sr = soiBind sr

  anfTList-sameExec : ∀ ctx cenv ren n ts →
                      let its₁ , ats₁ , _ , n₁ = anfTList ctx cenv ren n ts
                          its₂ , ats₂ , m₁     = anfList ren n ts
                      in n₁ ≡ m₁ × ats₁ ≡ ats₂ × SameOps its₁ its₂
  anfTList-sameExec _   _    _   _ []       = refl , refl , so[]
  anfTList-sameExec ctx cenv ren n (t ∷ ts) =
    let eqN₁ , eqAt , so₁ = anfTOne-sameExec opK ctx cenv ren n t
    in step eqN₁ eqAt so₁
    where
    step : let it₁ , at₁ , ce₁ , n₁ = anfTOne opK ctx cenv ren n t
               it₂ , at₂ , m₁       = anfOne ren n t
           in n₁ ≡ m₁ → at₁ ≡ at₂ → SameOpItem it₁ it₂ →
              let its₁ , ats₁ , _ , n₂ = anfTList ctx cenv ren n (t ∷ ts)
                  its₂ , ats₂ , m₂     = anfList ren n (t ∷ ts)
              in n₂ ≡ m₂ × ats₁ ≡ ats₂ × SameOps its₁ its₂
    step eqN₁ eqAt so₁ rewrite eqN₁ | eqAt =
      let _ , at₂ , m₁ = anfOne ren n t
          ce₁ = proj₁ (proj₂ (proj₂ (anfTOne opK ctx cenv ren n t)))
          eqN₂ , eqAts , so₂ = anfTList-sameExec ctx ce₁ ren m₁ ts
      in eqN₂ , cong (at₂ ∷_) eqAts , so∷ so₁ so₂

  anfTCaps-sameExec : ∀ ctx cenv ren ix n cs →
                      let its₁ , acs₁ , _ , n₁ = anfTCaps ctx cenv ren ix n cs
                          its₂ , acs₂ , m₁     = anfCaps ren ix n cs
                      in n₁ ≡ m₁ × acs₁ ≡ acs₂ × SameOps its₁ its₂
  anfTCaps-sameExec _   _    _   _  _ []            = refl , refl , so[]
  anfTCaps-sameExec ctx cenv ren ix n ((cname , t) ∷ cs) =
    let eqN₁ , eqAt , so₁ = anfTOne-sameExec opK ctx cenv ren n t
    in step eqN₁ eqAt so₁
    where
    step : let it₁ , at₁ , ce₁ , n₁ = anfTOne opK ctx cenv ren n t
               it₂ , at₂ , m₁       = anfOne ren n t
           in n₁ ≡ m₁ → at₁ ≡ at₂ → SameOpItem it₁ it₂ →
              let its₁ , acs₁ , _ , n₂ = anfTCaps ctx cenv ren ix n ((cname , t) ∷ cs)
                  its₂ , acs₂ , m₂     = anfCaps ren ix n ((cname , t) ∷ cs)
              in n₂ ≡ m₂ × acs₁ ≡ acs₂ × SameOps its₁ its₂
    step eqN₁ eqAt so₁ rewrite eqN₁ | eqAt =
      let _ , at₂ , m₁ = anfOne ren n t
          ce₁ = proj₁ (proj₂ (proj₂ (anfTOne opK ctx cenv ren n t)))
          eqN₂ , eqAcs , so₂ = anfTCaps-sameExec ctx ce₁ ren (suc ix) m₁ cs
      in eqN₂ , cong ((aName ix , at₂) ∷_) eqAcs , so∷ so₁ so₂

  anfTArms-sameExec : ∀ ctx cenv scrut slay ren n arms →
                      proj₂ (anfTArms ctx cenv scrut slay ren n arms) ≡ proj₂ (anfArms ren n arms) ×
                      SameExecArms (proj₁ (anfTArms ctx cenv scrut slay ren n arms))
                                   (proj₁ (anfArms ren n arms))
  anfTArms-sameExec _   _    _     _    _   _ [] = refl , sea[]
  anfTArms-sameExec ctx cenv scrut slay ren n (arm c names body ∷ as) =
    let ren′ , names′ , n₁ = bindRenList ren n names
        lays               = armFieldLays (CheckCtx.book ctx) slay c names′
        mgs                = armFieldGrades (CheckCtx.book ctx) cenv scrut slay c
        cenv′              = pushArmEnv cenv names′ lays mgs
        eqN₂ , seB         = anfT-sameExec ctx cenv′ ren′ n₁ body
    in step eqN₂ seB
    where
    step : let ren′ , names′ , n₁ = bindRenList ren n names
               lays               = armFieldLays (CheckCtx.book ctx) slay c names′
               mgs                = armFieldGrades (CheckCtx.book ctx) cenv scrut slay c
               cenv′              = pushArmEnv cenv names′ lays mgs
           in proj₂ (anfT ctx cenv′ ren′ n₁ body) ≡ proj₂ (anf ren′ n₁ body) →
              SameExec (proj₁ (anfT ctx cenv′ ren′ n₁ body)) (proj₁ (anf ren′ n₁ body)) →
              proj₂ (anfTArms ctx cenv scrut slay ren n (arm c names body ∷ as))
                ≡ proj₂ (anfArms ren n (arm c names body ∷ as)) ×
              SameExecArms (proj₁ (anfTArms ctx cenv scrut slay ren n (arm c names body ∷ as)))
                           (proj₁ (anfArms ren n (arm c names body ∷ as)))
    step eqN₂ seB rewrite eqN₂ =
      let ren′ , _ , n₁ = bindRenList ren n names
          m₂ = proj₂ (anf ren′ n₁ body)
          eqN₃ , seAs = anfTArms-sameExec ctx cenv scrut slay ren m₂ as
      in eqN₃ , sea∷ seB seAs

anfTypedFun-sameExec : ∀ ctx f → SameExecFun (anfTypedFun ctx f) (anfFun f)
anfTypedFun-sameExec ctx (fn _ _ ps _ body) =
  let ren , ps′ , n₀ = anfParams [] 0 ps
  in sef refl (proj₂ (anfT-sameExec ctx (paramsToEnv ps′) ren n₀ body))

anfTypedProg-sameExec : ∀ book prog → SameExecProg (anfTypedProg book prog) (anfProg prog)
anfTypedProg-sameExec book prog = go prog
  where
  ctx : CheckCtx
  ctx = mkCtx prog book

  go : ∀ fs → SameExecProg (map (anfTypedFun ctx) fs) (anfProg fs)
  go []       = sep[]
  go (f ∷ fs) = sep∷ (anfTypedFun-sameExec ctx f) (go fs)

anfT-wf : ∀ ctx cenv ren n t → InTail (proj₁ (anfT ctx cenv ren n t))
anfT-wf ctx cenv ren n t =
  sameExec-inTail (proj₂ (anfT-sameExec ctx cenv ren n t)) (anf-wf ren n t)

anfTyped-inTail : ∀ ctx t → InTail (anfTypedTerm ctx t)
anfTyped-inTail ctx t = anfT-wf ctx [] [] 0 t

anfTypedFun-inTail : ∀ ctx f → InTail (Fun.body (anfTypedFun ctx f))
anfTypedFun-inTail ctx (fn _ _ ps _ body) =
  let ren , ps′ , n₀ = anfParams [] 0 ps
  in anfT-wf ctx (paramsToEnv ps′) ren n₀ body

anfTypedProg-inTail : ∀ book prog → All (λ f → InTail (Fun.body f)) (anfTypedProg book prog)
anfTypedProg-inTail book prog = go prog
  where
  ctx : CheckCtx
  ctx = mkCtx prog book

  go : ∀ fs → All (λ f → InTail (Fun.body f)) (map (anfTypedFun ctx) fs)
  go []       = all[]
  go (f ∷ fs) = anfTypedFun-inTail ctx f ∷ₐ go fs

anfT-range : ∀ ctx cenv ren n t →
             let t′ , n′ = anfT ctx cenv ren n t
             in n ≤ n′ × SpineRange n n′ t′
anfT-range ctx cenv ren n t =
  let eqN  , seT = anfT-sameExec ctx cenv ren n t
      n≤m′ , sr  = anf-range ren n t
  in step eqN seT n≤m′ sr
  where
  step : ∀ {t₁ t₂ n₁ n₂} → n₁ ≡ n₂ → SameExec t₁ t₂ →
         n ≤ n₂ → SpineRange n n₂ t₂ →
         n ≤ n₁ × SpineRange n n₁ t₁
  step refl se le sr = le , sameExec-spineRange se sr

-- Unconditional same-fuel big-step `ev` equivalence for typed ANF.
anfTyped-ev-closed : ∀ (book : Maybe DataBook) (fuel : ℕ) (prog : List Fun) (t : Term) →
                     ev fuel (anfTypedProg book prog) [] (anfTypedTerm (mkCtx prog book) t)
                     ≡ ev fuel prog [] t
anfTyped-ev-closed book fuel prog t =
  trans (ev-sameExec (anfTypedProg-sameExec book prog) fuel []
           (proj₂ (anfT-sameExec (mkCtx prog book) [] [] 0 t)))
        (anf-ev-closed fuel prog t)

------------------------------------------------------------------------
-- 3a. Path algebra (`PathsEq`, `PathsRel`, `freshUsedOnce`, `hasVar`)
--     and the general `flatLet` checking lemma (`checkTm-flatLet`).
------------------------------------------------------------------------

eq1⇒le1 : ∀ n → (n ≡ᵇ 1) ≡ true → (n ≤ᵇ 1) ≡ true
eq1⇒le1 zero          ()
eq1⇒le1 (suc zero)    _  = refl
eq1⇒le1 (suc (suc _)) ()

eq0-to-≡ : ∀ {n} → (n ≡ᵇ 0) ≡ true → n ≡ 0
eq0-to-≡ {zero}  _  = refl
eq0-to-≡ {suc _} ()

eq0-from-≡ : ∀ {n} → n ≡ 0 → (n ≡ᵇ 0) ≡ true
eq0-from-≡ refl = refl

eq1-to-≡ : ∀ {n} → (n ≡ᵇ 1) ≡ true → n ≡ 1
eq1-to-≡ {zero}        ()
eq1-to-≡ {suc zero}    _  = refl
eq1-to-≡ {suc (suc _)} ()

le1-add0ˡ : ∀ n → (n ≤ᵇ 1) ≡ true → ((0 + n) ≤ᵇ 1) ≡ true
le1-add0ˡ _ eq = eq

le1-add0ʳ : ∀ m → (m ≤ᵇ 1) ≡ true → ((m + 0) ≤ᵇ 1) ≡ true
le1-add0ʳ m eq rewrite +-identityʳ m = eq

freshUsedOnce1 : String → Path → Bool
freshUsedOnce1 x p = pathGradeOk1 linearG x p

freshUsedOnce : String → List Path → Bool
freshUsedOnce x ps = pathGradeOk linearG x ps

freshUsedOnce1⇒grade : ∀ g x p → freshUsedOnce1 x p ≡ true → pathGradeOk1 g x p ≡ true
freshUsedOnce1⇒grade reuseG  _ _            _  = refl
freshUsedOnce1⇒grade linearG _ _            eq = eq
freshUsedOnce1⇒grade affineG _ (liveP , u)  eq = eq1⇒le1 (u _) eq
freshUsedOnce1⇒grade affineG _ (deadP , _)  eq = eq

freshUsedOnce⇒grade : ∀ g x ps → freshUsedOnce x ps ≡ true → pathGradeOk g x ps ≡ true
freshUsedOnce⇒grade _ _ []       _  = refl
freshUsedOnce⇒grade g x (p ∷ ps) eq =
  ∧-intro (freshUsedOnce1⇒grade g x p (∧-elim1 (freshUsedOnce1 x p) (freshUsedOnce x ps) eq))
          (freshUsedOnce⇒grade g x ps (∧-elim2 (freshUsedOnce1 x p) (freshUsedOnce x ps) eq))

pathUnused1-seqOne : ∀ x p q → pathUnused1 x p ≡ true → pathUnused1 x q ≡ true →
                     pathUnused1 x (seqOne p q) ≡ true
pathUnused1-seqOne _ (deadP , _) _           ep _  = ep
pathUnused1-seqOne x (liveP , u) (deadP , v) ep eq
  rewrite eq0-to-≡ {u x} ep | eq0-to-≡ {v x} eq = refl
pathUnused1-seqOne x (liveP , u) (liveP , v) ep eq
  rewrite eq0-to-≡ {u x} ep | eq0-to-≡ {v x} eq = refl

pathUnused-++ : ∀ x ps qs → pathUnused x ps ≡ true → pathUnused x qs ≡ true →
                pathUnused x (ps ++ qs) ≡ true
pathUnused-++ x ps qs ep eq rewrite allBool-++ (pathUnused1 x) ps qs = ∧-intro ep eq

pathUnused-map-seqOne : ∀ x p qs → pathUnused1 x p ≡ true → pathUnused x qs ≡ true →
                        pathUnused x (map (seqOne p) qs) ≡ true
pathUnused-map-seqOne _ _ []       _  _  = refl
pathUnused-map-seqOne x p (q ∷ qs) ep eq =
  ∧-intro (pathUnused1-seqOne x p q ep (∧-elim1 (pathUnused1 x q) (pathUnused x qs) eq))
          (pathUnused-map-seqOne x p qs ep (∧-elim2 (pathUnused1 x q) (pathUnused x qs) eq))

pathUnused-seq : ∀ x ps qs → pathUnused x ps ≡ true → pathUnused x qs ≡ true →
                 pathUnused x (seqPaths ps qs) ≡ true
pathUnused-seq _ []       _  _  _  = refl
pathUnused-seq x (p ∷ ps) qs ep eq =
  pathUnused-++ x (map (seqOne p) qs) (seqPaths ps qs)
    (pathUnused-map-seqOne x p qs (∧-elim1 (pathUnused1 x p) (pathUnused x ps) ep) eq)
    (pathUnused-seq x ps qs (∧-elim2 (pathUnused1 x p) (pathUnused x ps) ep) eq)

pathUnused1-drop : ∀ x y p → pathUnused1 x p ≡ true → pathUnused1 x (dropBinder y p) ≡ true
pathUnused1-drop x y (_ , u) ep with x ≟ y
... | yes _ = refl
... | no  _ = ep

pathUnused-drop : ∀ x y ps → pathUnused x ps ≡ true → pathUnused x (map (dropBinder y) ps) ≡ true
pathUnused-drop _ _ []       _  = refl
pathUnused-drop x y (p ∷ ps) ep =
  ∧-intro (pathUnused1-drop x y p (∧-elim1 (pathUnused1 x p) (pathUnused x ps) ep))
          (pathUnused-drop x y ps (∧-elim2 (pathUnused1 x p) (pathUnused x ps) ep))

pathUnused-dropSelf : ∀ x ps → pathUnused x (map (dropBinder x) ps) ≡ true
pathUnused-dropSelf _ []           = refl
pathUnused-dropSelf x ((_ , u) ∷ ps) with x ≟ x
... | yes _ = pathUnused-dropSelf x ps
... | no ¬p = ⊥-elim (¬p refl)

pathGradeOk1-seqOne-unused : ∀ g x p q →
                             pathGradeOk1 g x p ≡ true → pathUnused1 x q ≡ true →
                             pathGradeOk1 g x (seqOne p q) ≡ true
pathGradeOk1-seqOne-unused reuseG  _ _           _           _  _  = refl
pathGradeOk1-seqOne-unused affineG _ (deadP , _) _           ep _  = ep
pathGradeOk1-seqOne-unused affineG x (liveP , u) (deadP , v) ep eq
  rewrite eq0-to-≡ {v x} eq = le1-add0ʳ (u x) ep
pathGradeOk1-seqOne-unused affineG x (liveP , u) (liveP , v) ep eq
  rewrite eq0-to-≡ {v x} eq = le1-add0ʳ (u x) ep
pathGradeOk1-seqOne-unused linearG _ (deadP , _) _           ep _  = ep
pathGradeOk1-seqOne-unused linearG x (liveP , u) (deadP , v) ep eq
  rewrite eq0-to-≡ {v x} eq | +-identityʳ (u x) = eq1⇒le1 (u x) ep
pathGradeOk1-seqOne-unused linearG x (liveP , u) (liveP , v) ep eq
  rewrite eq0-to-≡ {v x} eq | +-identityʳ (u x) = ep

pathGradeOk-++ : ∀ g x ps qs → pathGradeOk g x ps ≡ true → pathGradeOk g x qs ≡ true →
                 pathGradeOk g x (ps ++ qs) ≡ true
pathGradeOk-++ g x ps qs ep eq rewrite allBool-++ (pathGradeOk1 g x) ps qs = ∧-intro ep eq

pathGradeOk-map-seqOne-unused : ∀ g x p qs →
                                pathGradeOk1 g x p ≡ true → pathUnused x qs ≡ true →
                                pathGradeOk g x (map (seqOne p) qs) ≡ true
pathGradeOk-map-seqOne-unused _ _ _ []       _  _  = refl
pathGradeOk-map-seqOne-unused g x p (q ∷ qs) ep eq =
  ∧-intro (pathGradeOk1-seqOne-unused g x p q ep (∧-elim1 (pathUnused1 x q) (pathUnused x qs) eq))
          (pathGradeOk-map-seqOne-unused g x p qs ep (∧-elim2 (pathUnused1 x q) (pathUnused x qs) eq))

pathGradeOk-seq-unused : ∀ g x ps qs →
                         pathGradeOk g x ps ≡ true → pathUnused x qs ≡ true →
                         pathGradeOk g x (seqPaths ps qs) ≡ true
pathGradeOk-seq-unused _ _ []       _  _  _  = refl
pathGradeOk-seq-unused g x (p ∷ ps) qs ep eq =
  pathGradeOk-++ g x (map (seqOne p) qs) (seqPaths ps qs)
    (pathGradeOk-map-seqOne-unused g x p qs (∧-elim1 (pathGradeOk1 g x p) (pathGradeOk g x ps) ep) eq)
    (pathGradeOk-seq-unused g x ps qs (∧-elim2 (pathGradeOk1 g x p) (pathGradeOk g x ps) ep) eq)

freshUsedOnce1-unused-seqOne : ∀ x p q →
                               pathUnused1 x p ≡ true → freshUsedOnce1 x q ≡ true →
                               freshUsedOnce1 x (seqOne p q) ≡ true
freshUsedOnce1-unused-seqOne x (deadP , u) _           ep _
  rewrite eq0-to-≡ {u x} ep = refl
freshUsedOnce1-unused-seqOne x (liveP , u) (deadP , v) ep eq
  rewrite eq0-to-≡ {u x} ep = le1-add0ˡ (v x) eq
freshUsedOnce1-unused-seqOne x (liveP , u) (liveP , v) ep eq
  rewrite eq0-to-≡ {u x} ep = eq

freshUsedOnce-map-unused-seqOne : ∀ x p qs →
                                  pathUnused1 x p ≡ true → freshUsedOnce x qs ≡ true →
                                  freshUsedOnce x (map (seqOne p) qs) ≡ true
freshUsedOnce-map-unused-seqOne _ _ []       _  _  = refl
freshUsedOnce-map-unused-seqOne x p (q ∷ qs) ep eq =
  ∧-intro (freshUsedOnce1-unused-seqOne x p q ep (∧-elim1 (freshUsedOnce1 x q) (freshUsedOnce x qs) eq))
          (freshUsedOnce-map-unused-seqOne x p qs ep (∧-elim2 (freshUsedOnce1 x q) (freshUsedOnce x qs) eq))

freshUsedOnce-unused-seq : ∀ x ps qs →
                           pathUnused x ps ≡ true → freshUsedOnce x qs ≡ true →
                           freshUsedOnce x (seqPaths ps qs) ≡ true
freshUsedOnce-unused-seq _ []       _  _  _  = refl
freshUsedOnce-unused-seq x (p ∷ ps) qs ep eq =
  pathGradeOk-++ linearG x (map (seqOne p) qs) (seqPaths ps qs)
    (freshUsedOnce-map-unused-seqOne x p qs (∧-elim1 (pathUnused1 x p) (pathUnused x ps) ep) eq)
    (freshUsedOnce-unused-seq x ps qs (∧-elim2 (pathUnused1 x p) (pathUnused x ps) ep) eq)

freshUsedOnce-drop-other : ∀ x y ps → x ≢ y → freshUsedOnce x ps ≡ true →
                           freshUsedOnce x (map (dropBinder y) ps) ≡ true
freshUsedOnce-drop-other _ _ []               _   _  = refl
freshUsedOnce-drop-other x y ((liveP , u) ∷ ps) x≢y eq with x ≟ y
... | yes x≡y = ⊥-elim (x≢y x≡y)
... | no  _   =
  ∧-intro (∧-elim1 (u x ≡ᵇ 1) (freshUsedOnce x ps) eq)
          (freshUsedOnce-drop-other x y ps x≢y (∧-elim2 (u x ≡ᵇ 1) (freshUsedOnce x ps) eq))
freshUsedOnce-drop-other x y ((deadP , u) ∷ ps) x≢y eq with x ≟ y
... | yes x≡y = ⊥-elim (x≢y x≡y)
... | no  _   =
  ∧-intro (∧-elim1 (u x ≤ᵇ 1) (freshUsedOnce x ps) eq)
          (freshUsedOnce-drop-other x y ps x≢y (∧-elim2 (u x ≤ᵇ 1) (freshUsedOnce x ps) eq))

pathGradeOk-drop-other : ∀ g x y ps → x ≢ y →
                         pathGradeOk g x (map (dropBinder y) ps) ≡ pathGradeOk g x ps
pathGradeOk-drop-other _ _ _ []               _   = refl
pathGradeOk-drop-other reuseG  x y (_ ∷ ps)   x≢y = pathGradeOk-drop-other reuseG x y ps x≢y
pathGradeOk-drop-other affineG x y ((_ , u) ∷ ps) x≢y with x ≟ y
... | yes x≡y = ⊥-elim (x≢y x≡y)
... | no  _   = cong ((u x ≤ᵇ 1) ∧_) (pathGradeOk-drop-other affineG x y ps x≢y)
pathGradeOk-drop-other linearG x y ((liveP , u) ∷ ps) x≢y with x ≟ y
... | yes x≡y = ⊥-elim (x≢y x≡y)
... | no  _   = cong ((u x ≡ᵇ 1) ∧_) (pathGradeOk-drop-other linearG x y ps x≢y)
pathGradeOk-drop-other linearG x y ((deadP , u) ∷ ps) x≢y with x ≟ y
... | yes x≡y = ⊥-elim (x≢y x≡y)
... | no  _   = cong ((u x ≤ᵇ 1) ∧_) (pathGradeOk-drop-other linearG x y ps x≢y)

------------------------------------------------------------------------
-- Pointwise path equality (`PathEq`, `PathsEq`) without `funext`.
------------------------------------------------------------------------

PathEq : Path → Path → Set
PathEq (k₁ , u₁) (k₂ , u₂) = (k₁ ≡ k₂) × (∀ s → u₁ s ≡ u₂ s)

data PathsEq : List Path → List Path → Set where
  pe[] : PathsEq [] []
  pe∷  : ∀ {p q ps qs} → PathEq p q → PathsEq ps qs → PathsEq (p ∷ ps) (q ∷ qs)

pathEq-refl : ∀ p → PathEq p p
pathEq-refl (_ , _) = refl , (λ _ → refl)

pathsEq-refl : ∀ ps → PathsEq ps ps
pathsEq-refl []       = pe[]
pathsEq-refl (p ∷ ps) = pe∷ (pathEq-refl p) (pathsEq-refl ps)

pathEq-sym : ∀ {p q} → PathEq p q → PathEq q p
pathEq-sym (ek , eu) = sym ek , (λ s → sym (eu s))

pathsEq-sym : ∀ {ps qs} → PathsEq ps qs → PathsEq qs ps
pathsEq-sym pe[]        = pe[]
pathsEq-sym (pe∷ ep es) = pe∷ (pathEq-sym ep) (pathsEq-sym es)

pathEq-trans : ∀ {p q r} → PathEq p q → PathEq q r → PathEq p r
pathEq-trans (ek₁ , eu₁) (ek₂ , eu₂) = trans ek₁ ek₂ , (λ s → trans (eu₁ s) (eu₂ s))

pathsEq-trans : ∀ {ps qs rs} → PathsEq ps qs → PathsEq qs rs → PathsEq ps rs
pathsEq-trans pe[]          pe[]          = pe[]
pathsEq-trans (pe∷ ep₁ es₁) (pe∷ ep₂ es₂) =
  pe∷ (pathEq-trans ep₁ ep₂) (pathsEq-trans es₁ es₂)

pathsEq-++ : ∀ {ps₁ qs₁ ps₂ qs₂} →
             PathsEq ps₁ qs₁ → PathsEq ps₂ qs₂ →
             PathsEq (ps₁ ++ ps₂) (qs₁ ++ qs₂)
pathsEq-++ pe[]        eq₂ = eq₂
pathsEq-++ (pe∷ ep eq) eq₂ = pe∷ ep (pathsEq-++ eq eq₂)

pathEq-drop : ∀ x {p q} → PathEq p q → PathEq (dropBinder x p) (dropBinder x q)
pathEq-drop x (ek , eu) = ek , step
  where
  step : ∀ s → dropUse x _ s ≡ dropUse x _ s
  step s with s ≟ x
  ... | yes _ = refl
  ... | no  _ = eu s

pathsEq-drop : ∀ x {ps qs} → PathsEq ps qs → PathsEq (map (dropBinder x) ps) (map (dropBinder x) qs)
pathsEq-drop _ pe[]        = pe[]
pathsEq-drop x (pe∷ ep es) = pe∷ (pathEq-drop x ep) (pathsEq-drop x es)

pathEq-seqOne : ∀ {p₁ p₂ q₁ q₂} → PathEq p₁ p₂ → PathEq q₁ q₂ →
                PathEq (seqOne p₁ q₁) (seqOne p₂ q₂)
pathEq-seqOne {deadP , _} {deadP , _} (_ , eu₁) _ = refl , eu₁
pathEq-seqOne {deadP , _} {liveP , _} (() , _)  _
pathEq-seqOne {liveP , _} {deadP , _} (() , _)  _
pathEq-seqOne {liveP , _} {liveP , _} {deadP , _} {deadP , _} (_ , eu₁) (_ , eu₂) =
  refl , (λ s → cong₂ _+_ (eu₁ s) (eu₂ s))
pathEq-seqOne {liveP , _} {liveP , _} {deadP , _} {liveP , _} _ (() , _)
pathEq-seqOne {liveP , _} {liveP , _} {liveP , _} {deadP , _} _ (() , _)
pathEq-seqOne {liveP , _} {liveP , _} {liveP , _} {liveP , _} (_ , eu₁) (_ , eu₂) =
  refl , (λ s → cong₂ _+_ (eu₁ s) (eu₂ s))

pathsEq-map-seqOne : ∀ {p₁ p₂ qs₁ qs₂} → PathEq p₁ p₂ → PathsEq qs₁ qs₂ →
                     PathsEq (map (seqOne p₁) qs₁) (map (seqOne p₂) qs₂)
pathsEq-map-seqOne _  pe[]        = pe[]
pathsEq-map-seqOne ep (pe∷ eq es) =
  pe∷ (pathEq-seqOne ep eq) (pathsEq-map-seqOne ep es)

pathsEq-seq : ∀ {ps₁ ps₂ qs₁ qs₂} → PathsEq ps₁ ps₂ → PathsEq qs₁ qs₂ →
              PathsEq (seqPaths ps₁ qs₁) (seqPaths ps₂ qs₂)
pathsEq-seq pe[]        _  = pe[]
pathsEq-seq (pe∷ ep es) eq =
  pathsEq-++ (pathsEq-map-seqOne ep eq) (pathsEq-seq es eq)

seqOne-assoc : ∀ p q r → PathEq (seqOne (seqOne p q) r) (seqOne p (seqOne q r))
seqOne-assoc (deadP , _) _           _           = refl , (λ _ → refl)
seqOne-assoc (liveP , _) (deadP , _) _           = refl , (λ _ → refl)
seqOne-assoc (liveP , u) (liveP , v) (deadP , w) = refl , (λ s → +-assoc (u s) (v s) (w s))
seqOne-assoc (liveP , u) (liveP , v) (liveP , w) = refl , (λ s → +-assoc (u s) (v s) (w s))

private
  seqPaths-++ˡ : ∀ xs ys zs → seqPaths (xs ++ ys) zs ≡ (seqPaths xs zs ++ seqPaths ys zs)
  seqPaths-++ˡ []       _  _  = refl
  seqPaths-++ˡ (x ∷ xs) ys zs =
    trans (cong (map (seqOne x) zs ++_) (seqPaths-++ˡ xs ys zs))
          (sym (++-assoc (map (seqOne x) zs) (seqPaths xs zs) (seqPaths ys zs)))

  pathsEq-seq-one : ∀ p qs rs →
                    PathsEq (seqPaths (map (seqOne p) qs) rs) (map (seqOne p) (seqPaths qs rs))
  pathsEq-seq-one _ []       _  = pe[]
  pathsEq-seq-one p (q ∷ qs) rs =
    let headEq : PathsEq (map (seqOne (seqOne p q)) rs) (map (seqOne p) (map (seqOne q) rs))
        headEq = go rs
        tailEq = pathsEq-seq-one p qs rs
    in stepMapAppend p (map (seqOne q) rs) (seqPaths qs rs)
         (pathsEq-++ headEq tailEq)
    where
    go : ∀ ws → PathsEq (map (seqOne (seqOne p q)) ws) (map (seqOne p) (map (seqOne q) ws))
    go []       = pe[]
    go (w ∷ ws) = pe∷ (seqOne-assoc p q w) (go ws)

    stepMapAppend : ∀ p₀ as bs {lhs} →
                    PathsEq lhs (map (seqOne p₀) as ++ map (seqOne p₀) bs) →
                    PathsEq lhs (map (seqOne p₀) (as ++ bs))
    stepMapAppend p₀ as bs pe rewrite map-++ (seqOne p₀) as bs = pe

pathsEq-seq-assoc : ∀ ps qs rs →
                    PathsEq (seqPaths (seqPaths ps qs) rs) (seqPaths ps (seqPaths qs rs))
pathsEq-seq-assoc []       _  _  = pe[]
pathsEq-seq-assoc (p ∷ ps) qs rs
  rewrite seqPaths-++ˡ (map (seqOne p) qs) (seqPaths ps qs) rs =
  pathsEq-++ (pathsEq-seq-one p qs rs) (pathsEq-seq-assoc ps qs rs)

pathEq-drop-seqOne-unused : ∀ x p q → pathUnused1 x q ≡ true →
                            PathEq (dropBinder x (seqOne p q)) (seqOne (dropBinder x p) q)
pathEq-drop-seqOne-unused _ (deadP , _) _           _  = refl , (λ _ → refl)
pathEq-drop-seqOne-unused x (liveP , u) (deadP , v) eq = refl , step
  where
  step : ∀ s → dropUse x (addUses u v) s ≡ addUses (dropUse x u) v s
  step s with s ≟ x
  ... | yes refl = sym (eq0-to-≡ {v s} eq)
  ... | no  _    = refl
pathEq-drop-seqOne-unused x (liveP , u) (liveP , v) eq = refl , step
  where
  step : ∀ s → dropUse x (addUses u v) s ≡ addUses (dropUse x u) v s
  step s with s ≟ x
  ... | yes refl = sym (eq0-to-≡ {v s} eq)
  ... | no  _    = refl

pathsEq-drop-seq-unused : ∀ x ps qs → pathUnused x qs ≡ true →
                          PathsEq (map (dropBinder x) (seqPaths ps qs))
                                  (seqPaths (map (dropBinder x) ps) qs)
pathsEq-drop-seq-unused _ []       _  _  = pe[]
pathsEq-drop-seq-unused x (p ∷ ps) qs eq
  rewrite map-++ (dropBinder x) (map (seqOne p) qs) (seqPaths ps qs) =
  pathsEq-++ (go p qs eq) (pathsEq-drop-seq-unused x ps qs eq)
  where
  go : ∀ p₀ ws → pathUnused x ws ≡ true →
       PathsEq (map (dropBinder x) (map (seqOne p₀) ws)) (map (seqOne (dropBinder x p₀)) ws)
  go _  []       _  = pe[]
  go p₀ (w ∷ ws) ew =
    pe∷ (pathEq-drop-seqOne-unused x p₀ w (∧-elim1 (pathUnused1 x w) (pathUnused x ws) ew))
        (go p₀ ws (∧-elim2 (pathUnused1 x w) (pathUnused x ws) ew))

pathEq-grade1 : ∀ g x {p q} → PathEq p q → pathGradeOk1 g x p ≡ pathGradeOk1 g x q
pathEq-grade1 reuseG  _ _          = refl
pathEq-grade1 affineG x (_ , eu)   = cong (_≤ᵇ 1) (eu x)
pathEq-grade1 linearG x {liveP , _} {liveP , _} (_ , eu) = cong (_≡ᵇ 1) (eu x)
pathEq-grade1 linearG _ {liveP , _} {deadP , _} (() , _)
pathEq-grade1 linearG _ {deadP , _} {liveP , _} (() , _)
pathEq-grade1 linearG x {deadP , _} {deadP , _} (_ , eu) = cong (_≤ᵇ 1) (eu x)

pathsEq-grade : ∀ g x {ps qs} → PathsEq ps qs → pathGradeOk g x ps ≡ pathGradeOk g x qs
pathsEq-grade _ _ pe[]        = refl
pathsEq-grade g x (pe∷ ep es) = cong₂ _∧_ (pathEq-grade1 g x ep) (pathsEq-grade g x es)

pathsEq-unused : ∀ x {ps qs} → PathsEq ps qs → pathUnused x ps ≡ pathUnused x qs
pathsEq-unused _ pe[]              = refl
pathsEq-unused x (pe∷ (_ , eu) es) = cong₂ _∧_ (cong (_≡ᵇ 0) (eu x)) (pathsEq-unused x es)

------------------------------------------------------------------------
-- Syntactic variable occurrence (`hasVar`) and `checkTm-noVar`.
------------------------------------------------------------------------

mutual
  hasVar : String → Term → Bool
  hasVar s (Var x) with s ≟ x
  ... | yes _ = true
  ... | no  _ = false
  hasVar _ Ze                   = false
  hasVar _ Tt                   = false
  hasVar _ Abort                = false
  hasVar s (Let _ _ _ v b)      = hasVar s v ∨ hasVar s b
  hasVar s (Letp _ _ e body)    = hasVar s e ∨ hasVar s body
  hasVar s (Su u)               = hasVar s u
  hasVar s (Uncons u)           = hasVar s u
  hasVar s (Pair a b)           = hasVar s a ∨ hasVar s b
  hasVar s (Call _ ts)          = hasVarList s ts
  hasVar s (Con _ _ ts)         = hasVarList s ts
  hasVar s (Wrd _ _ ts)         = hasVarList s ts
  hasVar s (Stream seed caps _) = hasVarCaps s caps ∨ hasVar s seed
  hasVar s (Match sc arms)      = hasVar s sc ∨ hasVarArms s arms

  hasVarList : String → List Term → Bool
  hasVarList _ []       = false
  hasVarList s (t ∷ ts) = hasVar s t ∨ hasVarList s ts

  hasVarCaps : String → List (String × Term) → Bool
  hasVarCaps _ []            = false
  hasVarCaps s ((_ , t) ∷ cs) = hasVar s t ∨ hasVarCaps s cs

  hasVarArms : String → List Arm → Bool
  hasVarArms _ []                = false
  hasVarArms s (arm _ _ tm ∷ as) = hasVar s tm ∨ hasVarArms s as

∨-falseˡ : ∀ a b → (a ∨ b) ≡ false → a ≡ false
∨-falseˡ false _ _ = refl

∨-falseʳ : ∀ a b → (a ∨ b) ≡ false → b ≡ false
∨-falseʳ false _ eq = eq

hasVar-flatLet : ∀ s x lay g rhs body →
                 hasVar s rhs ≡ false → hasVar s body ≡ false →
                 hasVar s (flatLet x lay g rhs body) ≡ false
hasVar-flatLet s x lay g (Let y erasedL gy vy v2) body er eb =
  hasVar-flatLet s x lay g v2 body (∨-falseʳ (hasVar s vy) (hasVar s v2) er) eb
hasVar-flatLet s x lay g (Let y ly gy vy v2) body er eb with isErasedLay ly
... | yes refl =
  hasVar-flatLet s x lay g v2 body (∨-falseʳ (hasVar s vy) (hasVar s v2) er) eb
... | no ly≢ rewrite flatLet-live x lay g y gy vy v2 body ly≢
                    | ∨-falseˡ (hasVar s vy) (hasVar s v2) er =
  hasVar-flatLet s x lay g v2 body (∨-falseʳ (hasVar s vy) (hasVar s v2) er) eb
hasVar-flatLet s x lay g (Letp ya yb e v2) body er eb
  rewrite ∨-falseˡ (hasVar s e) (hasVar s v2) er =
  hasVar-flatLet s x lay g v2 body (∨-falseʳ (hasVar s e) (hasVar s v2) er) eb
hasVar-flatLet s _ _ _ (Var y) body er eb with s ≟ y
... | no  _ = eb
hasVar-flatLet _ _ _ _ Ze               _ _  eb = eb
hasVar-flatLet _ _ _ _ Tt               _ _  eb = eb
hasVar-flatLet _ _ _ _ Abort            _ _  eb = eb
hasVar-flatLet s _ _ _ (Su u)           _ er eb rewrite er = eb
hasVar-flatLet s _ _ _ (Uncons u)       _ er eb rewrite er = eb
hasVar-flatLet s _ _ _ (Pair a b)       _ er eb rewrite er = eb
hasVar-flatLet s _ _ _ (Call _ ts)      _ er eb rewrite er = eb
hasVar-flatLet s _ _ _ (Con _ _ ts)     _ er eb rewrite er = eb
hasVar-flatLet s _ _ _ (Wrd _ _ ts)     _ er eb rewrite er = eb
hasVar-flatLet s _ _ _ (Stream sd cs _) _ er eb rewrite er = eb
hasVar-flatLet s _ _ _ (Match sc as)    _ er eb rewrite er = eb

mutual
  checkTm-noVar : ∀ ctx env s t → hasVar s t ≡ false →
                  pathUnused s (proj₁ (checkTm ctx env t)) ≡ true
  checkTm-noVar _ env s (Var x) eq with lookupEnv env x
  ... | nothing            = refl
  ... | just (erasedL , _) = refl
  ... | just (natL    , _) = varNo s x eq
  ... | just (unitL      , _) = varNo s x eq
  ... | just (opaqueL    , _) = varNo s x eq
  ... | just (pairL _ _  , _) = varNo s x eq
  ... | just (streamL _  , _) = varNo s x eq
  ... | just (dataL _    , _) = varNo s x eq
  ... | just (u8L        , _) = varNo s x eq
  ... | just (u32L       , _) = varNo s x eq
  ... | just (u64L       , _) = varNo s x eq
  ... | just (i64L       , _) = varNo s x eq
  ... | just (wboolL     , _) = varNo s x eq
  ... | just (optL _     , _) = varNo s x eq
  checkTm-noVar _ _ _ Ze    _ = refl
  checkTm-noVar _ _ _ Tt    _ = refl
  checkTm-noVar _ _ _ Abort _ = refl
  checkTm-noVar ctx env s (Let x lay g val body) eq = stepLay lay
    where
    vp = proj₁ (checkTm ctx env val)
    bp : Layout → List Path
    bp ly = map (dropBinder x) (proj₁ (checkTm ctx ((x , ly , g) ∷ env) body))
    evL = checkTm-noVar ctx env s val (∨-falseˡ (hasVar s val) (hasVar s body) eq)
    evB : ∀ ly → pathUnused s (bp ly) ≡ true
    evB ly = pathUnused-drop s x (proj₁ (checkTm ctx ((x , ly , g) ∷ env) body))
               (checkTm-noVar ctx ((x , ly , g) ∷ env) s body (∨-falseʳ (hasVar s val) (hasVar s body) eq))

    stepLay : ∀ ly → pathUnused s (proj₁ (checkTm ctx env (Let x ly g val body))) ≡ true
    stepLay erasedL     = evB erasedL
    stepLay natL        = pathUnused-seq s vp (bp natL) evL (evB natL)
    stepLay unitL       = pathUnused-seq s vp (bp unitL) evL (evB unitL)
    stepLay opaqueL     = pathUnused-seq s vp (bp opaqueL) evL (evB opaqueL)
    stepLay (pairL a b) = pathUnused-seq s vp (bp (pairL a b)) evL (evB (pairL a b))
    stepLay (streamL a) = pathUnused-seq s vp (bp (streamL a)) evL (evB (streamL a))
    stepLay (dataL d)   = pathUnused-seq s vp (bp (dataL d)) evL (evB (dataL d))
    stepLay u8L         = pathUnused-seq s vp (bp u8L) evL (evB u8L)
    stepLay u32L        = pathUnused-seq s vp (bp u32L) evL (evB u32L)
    stepLay u64L        = pathUnused-seq s vp (bp u64L) evL (evB u64L)
    stepLay i64L        = pathUnused-seq s vp (bp i64L) evL (evB i64L)
    stepLay wboolL      = pathUnused-seq s vp (bp wboolL) evL (evB wboolL)
    stepLay (optL a)    = pathUnused-seq s vp (bp (optL a)) evL (evB (optL a))
  checkTm-noVar ctx env s (Letp a b e body) eq =
    let la , lb = pairLayouts (inferLay ctx env e)
        env′    = (b , lb , affineG) ∷ (a , la , affineG) ∷ env
        ep      = proj₁ (checkTm ctx env e)
        bp      = proj₁ (checkTm ctx env′ body)
    in pathUnused-seq s ep (map (dropBinder a) (map (dropBinder b) bp))
         (checkTm-noVar ctx env s e (∨-falseˡ (hasVar s e) (hasVar s body) eq))
         (pathUnused-drop s a (map (dropBinder b) bp)
           (pathUnused-drop s b bp
             (checkTm-noVar ctx env′ s body (∨-falseʳ (hasVar s e) (hasVar s body) eq))))
  checkTm-noVar ctx env s (Su u)     eq = checkTm-noVar ctx env s u eq
  checkTm-noVar ctx env s (Uncons u) eq = checkTm-noVar ctx env s u eq
  checkTm-noVar ctx env s (Pair a b) eq =
    pathUnused-seq s (proj₁ (checkTm ctx env a)) (proj₁ (checkTm ctx env b))
      (checkTm-noVar ctx env s a (∨-falseˡ (hasVar s a) (hasVar s b) eq))
      (checkTm-noVar ctx env s b (∨-falseʳ (hasVar s a) (hasVar s b) eq))
  checkTm-noVar ctx env s (Wrd _ _ ts) eq = checkSeq-noVar ctx env s ts eq
  checkTm-noVar ctx env s (Call _ ts)  eq = checkSeq-noVar ctx env s ts eq
  checkTm-noVar ctx env s (Con _ _ ts) eq = checkSeq-noVar ctx env s ts eq
  checkTm-noVar ctx env s (Stream seed caps _) eq =
    pathUnused-seq s (proj₁ (checkCaps ctx env caps)) (proj₁ (checkTm ctx env seed))
      (checkCaps-noVar ctx env s caps (∨-falseˡ (hasVarCaps s caps) (hasVar s seed) eq))
      (checkTm-noVar ctx env s seed (∨-falseʳ (hasVarCaps s caps) (hasVar s seed) eq))
  checkTm-noVar ctx env s (Match sc arms) eq =
    let sl = inferLay ctx env sc
    in pathUnused-seq s (proj₁ (checkTm ctx env sc)) (proj₁ (checkArmsTop ctx env sc sl arms))
         (checkTm-noVar ctx env s sc (∨-falseˡ (hasVar s sc) (hasVarArms s arms) eq))
         (checkArmsTop-noVar ctx env s sc sl arms (∨-falseʳ (hasVar s sc) (hasVarArms s arms) eq))

  varNo : ∀ s x → hasVar s (Var x) ≡ false → ((u1 x s ≡ᵇ 0) ∧ true) ≡ true
  varNo s x h with s ≟ x
  ... | yes _ = ⊥-elim (tf h)
    where
    tf : true ≡ false → ⊥
    tf ()
  ... | no  _ = refl

  checkSeq-noVar : ∀ ctx env s ts → hasVarList s ts ≡ false →
                   pathUnused s (proj₁ (checkSeq ctx env ts)) ≡ true
  checkSeq-noVar _   _   _ []       _  = refl
  checkSeq-noVar ctx env s (t ∷ ts) eq =
    pathUnused-seq s (proj₁ (checkTm ctx env t)) (proj₁ (checkSeq ctx env ts))
      (checkTm-noVar ctx env s t (∨-falseˡ (hasVar s t) (hasVarList s ts) eq))
      (checkSeq-noVar ctx env s ts (∨-falseʳ (hasVar s t) (hasVarList s ts) eq))

  checkCaps-noVar : ∀ ctx env s cs → hasVarCaps s cs ≡ false →
                    pathUnused s (proj₁ (checkCaps ctx env cs)) ≡ true
  checkCaps-noVar _   _   _ []            _  = refl
  checkCaps-noVar ctx env s ((_ , t) ∷ cs) eq =
    pathUnused-seq s (proj₁ (checkTm ctx env t)) (proj₁ (checkCaps ctx env cs))
      (checkTm-noVar ctx env s t (∨-falseˡ (hasVar s t) (hasVarCaps s cs) eq))
      (checkCaps-noVar ctx env s cs (∨-falseʳ (hasVar s t) (hasVarCaps s cs) eq))

  checkArmsTop-noVar : ∀ ctx env s sc sl arms → hasVarArms s arms ≡ false →
                       pathUnused s (proj₁ (checkArmsTop ctx env sc sl arms)) ≡ true
  checkArmsTop-noVar _   _   _ _  _  []       _  = refl
  checkArmsTop-noVar ctx env s sc sl (a ∷ as) eq =
    checkArmsNE-noVar ctx env s sc sl (a ∷ as) eq

  checkArmsNE-noVar : ∀ ctx env s sc sl arms → hasVarArms s arms ≡ false →
                      pathUnused s (proj₁ (checkArmsNE ctx env sc sl arms)) ≡ true
  checkArmsNE-noVar _   _   _ _  _  []                  _  = refl
  checkArmsNE-noVar ctx env s sc sl (arm tg ns tm ∷ as) eq =
    let lays = armFieldLays (CheckCtx.book ctx) sl tg ns
        mgs  = armFieldGrades (CheckCtx.book ctx) env sc sl tg
    in pathUnused-++ s (proj₁ (checkArmBinders ctx env ns lays mgs tm))
                       (proj₁ (checkArmsNE ctx env sc sl as))
         (checkArmBinders-noVar ctx env s ns lays mgs tm (∨-falseˡ (hasVar s tm) (hasVarArms s as) eq))
         (checkArmsNE-noVar ctx env s sc sl as (∨-falseʳ (hasVar s tm) (hasVarArms s as) eq))

  checkArmBinders-noVar : ∀ ctx env s ns lays mgs tm → hasVar s tm ≡ false →
                          pathUnused s (proj₁ (checkArmBinders ctx env ns lays mgs tm)) ≡ true
  checkArmBinders-noVar ctx env s []       _    _            tm eq =
    checkTm-noVar ctx env s tm eq
  checkArmBinders-noVar ctx env s (n ∷ ns) lays nothing      tm eq =
    let l , ls = peelLay lays
    in pathUnused-drop s n (proj₁ (checkArmBinders ctx ((n , l , reuseG) ∷ env) ns ls nothing tm))
         (checkArmBinders-noVar ctx ((n , l , reuseG) ∷ env) s ns ls nothing tm eq)
  checkArmBinders-noVar ctx env s (n ∷ ns) lays (just [])    tm eq =
    let l , ls = peelLay lays
    in pathUnused-drop s n (proj₁ (checkArmBinders ctx ((n , l , reuseG) ∷ env) ns ls (just []) tm))
         (checkArmBinders-noVar ctx ((n , l , reuseG) ∷ env) s ns ls (just []) tm eq)
  checkArmBinders-noVar ctx env s (n ∷ ns) lays (just (g ∷ gs)) tm eq =
    let l , ls = peelLay lays
    in pathUnused-drop s n (proj₁ (checkArmBinders ctx ((n , l , g) ∷ env) ns ls (just gs) tm))
         (checkArmBinders-noVar ctx ((n , l , g) ∷ env) s ns ls (just gs) tm eq)

------------------------------------------------------------------------
-- Layout invariance across `tailComp` and `flatLet`, and `checkTm-flatLet`.
------------------------------------------------------------------------

record SameEnvLays (e₁ e₂ : CheckEnv) : Set where
  constructor mkSel
  field
    selLook : ∀ x → (lookupEnv e₁ x >>= λ p → just (proj₁ p))
                  ≡ (lookupEnv e₂ x >>= λ p → just (proj₁ p))

sameEnvLays-refl : ∀ e → SameEnvLays e e
sameEnvLays-refl _ = mkSel (λ _ → refl)

sameEnvLays-push : ∀ x l g₁ g₂ {e₁ e₂} → SameEnvLays e₁ e₂ →
                   SameEnvLays ((x , l , g₁) ∷ e₁) ((x , l , g₂) ∷ e₂)
sameEnvLays-push x _ _ _ (mkSel sel) = mkSel step
  where
  step : _
  step z with z ≟ x
  ... | yes _ = refl
  ... | no  _ = sel z

sameEnvLays-bindLay : ∀ ns ls {e₁ e₂} → SameEnvLays e₁ e₂ →
                      SameEnvLays (bindLayEnv ns ls e₁) (bindLayEnv ns ls e₂)
sameEnvLays-bindLay []       _        sel = sel
sameEnvLays-bindLay (n ∷ ns) []       sel =
  sameEnvLays-bindLay ns [] (sameEnvLays-push n opaqueL reuseG reuseG sel)
sameEnvLays-bindLay (n ∷ ns) (l ∷ ls) sel =
  sameEnvLays-bindLay ns ls (sameEnvLays-push n l reuseG reuseG sel)

sameEnvLays-bindVsPush : ∀ ns ls mgs {e₁ e₂} → SameEnvLays e₁ e₂ →
                         SameEnvLays (bindLayEnv ns ls e₁) (pushArmEnv e₂ ns ls mgs)
sameEnvLays-bindVsPush []       _        _         sel = sel
sameEnvLays-bindVsPush (n ∷ ns) []       nothing   sel =
  sameEnvLays-bindVsPush ns [] nothing (sameEnvLays-push n opaqueL reuseG reuseG sel)
sameEnvLays-bindVsPush (n ∷ ns) (l ∷ ls) nothing   sel =
  sameEnvLays-bindVsPush ns ls nothing (sameEnvLays-push n l reuseG reuseG sel)
sameEnvLays-bindVsPush (n ∷ ns) []       (just []) sel =
  sameEnvLays-bindVsPush ns [] (just []) (sameEnvLays-push n opaqueL reuseG reuseG sel)
sameEnvLays-bindVsPush (n ∷ ns) (l ∷ ls) (just []) sel =
  sameEnvLays-bindVsPush ns ls (just []) (sameEnvLays-push n l reuseG reuseG sel)
sameEnvLays-bindVsPush (n ∷ ns) []       (just (g ∷ gs)) sel =
  sameEnvLays-bindVsPush ns [] (just gs) (sameEnvLays-push n opaqueL reuseG g sel)
sameEnvLays-bindVsPush (n ∷ ns) (l ∷ ls) (just (g ∷ gs)) sel =
  sameEnvLays-bindVsPush ns ls (just gs) (sameEnvLays-push n l reuseG g sel)

inferLay-sameLays : ∀ ctx {e₁ e₂} t → SameEnvLays e₁ e₂ →
                    inferLay ctx e₁ t ≡ inferLay ctx e₂ t
inferLay-sameLays _ {e₁} {e₂} (Var x) (mkSel sel) with lookupEnv e₁ x | lookupEnv e₂ x | sel x
... | just (_ , _) | just (_ , _) | eq = just-injective eq
... | just (_ , _) | nothing      | ()
... | nothing      | just (_ , _) | ()
... | nothing      | nothing      | _  = refl
inferLay-sameLays _   Ze                _   = refl
inferLay-sameLays _   (Su _)            _   = refl
inferLay-sameLays _   Tt                _   = refl
inferLay-sameLays _   Abort             _   = refl
inferLay-sameLays ctx (Pair a b)        sel =
  cong₂ pairL (inferLay-sameLays ctx a sel) (inferLay-sameLays ctx b sel)
inferLay-sameLays _   (Call _ _)        _   = refl
inferLay-sameLays _   (Con _ _ _)       _   = refl
inferLay-sameLays _   (Wrd _ _ _)       _   = refl
inferLay-sameLays ctx (Let x lay _ _ b) sel =
  inferLay-sameLays ctx b (sameEnvLays-push x lay reuseG reuseG sel)
inferLay-sameLays ctx {e₁} {e₂} (Letp a b e body) sel
  rewrite inferLay-sameLays ctx {e₁} {e₂} e sel =
  let la , lb = pairLayouts (inferLay ctx e₂ e)
  in inferLay-sameLays ctx body
       (sameEnvLays-push b lb reuseG reuseG (sameEnvLays-push a la reuseG reuseG sel))
inferLay-sameLays ctx (Uncons e)        sel = cong unconsLayout (inferLay-sameLays ctx e sel)
inferLay-sameLays ctx (Stream seed _ _) sel = cong streamL (inferLay-sameLays ctx seed sel)
inferLay-sameLays _   (Match _ [])      _   = refl
inferLay-sameLays ctx {e₁} {e₂} (Match s (arm tag names tm ∷ _)) sel
  rewrite inferLay-sameLays ctx {e₁} {e₂} s sel =
  let sl   = inferLay ctx e₂ s
      lays = armFieldLays (CheckCtx.book ctx) sl tag names
  in inferLay-sameLays ctx tm (sameEnvLays-bindLay names lays sel)

tailComp-base : ∀ ctx cenv {c} → NotLet c → tailComp ctx cenv c ≡ (cenv , c)
tailComp-base _ _ {Let _ _ _ _ _} (nl , _) = ⊥-elim (nl refl)
tailComp-base _ _ {Letp _ _ _ _}  (_ , np) = ⊥-elim (np refl)
tailComp-base _ _ {Var _}         _        = refl
tailComp-base _ _ {Ze}            _        = refl
tailComp-base _ _ {Tt}            _        = refl
tailComp-base _ _ {Abort}         _        = refl
tailComp-base _ _ {Su _}          _        = refl
tailComp-base _ _ {Pair _ _}      _        = refl
tailComp-base _ _ {Con _ _ _}     _        = refl
tailComp-base _ _ {Wrd _ _ _}     _        = refl
tailComp-base _ _ {Call _ _}      _        = refl
tailComp-base _ _ {Uncons _}      _        = refl
tailComp-base _ _ {Stream _ _ _}  _        = refl
tailComp-base _ _ {Match _ _}     _        = refl

tailComp-live : ∀ ctx cenv y {ly} gy vy b → ly ≢ erasedL →
                tailComp ctx cenv (Let y ly gy vy b) ≡ tailComp ctx ((y , ly , gy) ∷ cenv) b
tailComp-live _ _ _ {erasedL}   _ _ _ neq = ⊥-elim (neq refl)
tailComp-live _ _ _ {natL}      _ _ _ _   = refl
tailComp-live _ _ _ {unitL}     _ _ _ _   = refl
tailComp-live _ _ _ {opaqueL}   _ _ _ _   = refl
tailComp-live _ _ _ {pairL _ _} _ _ _ _   = refl
tailComp-live _ _ _ {streamL _} _ _ _ _   = refl
tailComp-live _ _ _ {dataL _}   _ _ _ _   = refl
tailComp-live _ _ _ {u8L}       _ _ _ _   = refl
tailComp-live _ _ _ {u32L}      _ _ _ _   = refl
tailComp-live _ _ _ {u64L}      _ _ _ _   = refl
tailComp-live _ _ _ {i64L}      _ _ _ _   = refl
tailComp-live _ _ _ {wboolL}    _ _ _ _   = refl
tailComp-live _ _ _ {optL _}    _ _ _ _   = refl

tailComp-flatLet : ∀ {lo hi} ctx cenv x lay g rhs body →
                   lay ≢ erasedL → SpineRange lo hi rhs →
                   tailComp ctx cenv (flatLet x lay g rhs body)
                   ≡ tailComp ctx ((x , lay , g) ∷ proj₁ (tailComp ctx cenv rhs)) body
tailComp-flatLet ctx cenv x lay g _ body lay≢ (srErased _ _ srR) =
  tailComp-flatLet ctx (_ ∷ cenv) x lay g _ body lay≢ srR
tailComp-flatLet ctx cenv x lay g _ body lay≢
                 (srLet {j} {ly} {gy} {vy} {v2} ly≢ _ _ srR)
  rewrite flatLet-live x lay g (aName j) gy vy v2 body ly≢
        | tailComp-live ctx cenv (aName j) gy vy (flatLet x lay g v2 body) ly≢
        | tailComp-live ctx cenv (aName j) gy vy v2 ly≢ =
  tailComp-flatLet ctx ((aName j , ly , gy) ∷ cenv) x lay g v2 body lay≢ srR
tailComp-flatLet ctx cenv x lay g _ body lay≢ (srLetp _ _ _ _ srR) =
  tailComp-flatLet ctx (_ ∷ _ ∷ cenv) x lay g _ body lay≢ srR
tailComp-flatLet ctx cenv x lay g _ body lay≢ (srBase {c} nl)
  rewrite flatLet-base x lay g body nl
        | tailComp-base ctx cenv nl
        | tailComp-live ctx cenv x g c body lay≢ = refl

tailComp-inferLay : ∀ {lo hi} ctx {e₁ e₂} rhs →
                    SpineRange lo hi rhs → SameEnvLays e₁ e₂ →
                    inferLay ctx (proj₁ (tailComp ctx e₁ rhs)) (proj₂ (tailComp ctx e₁ rhs))
                    ≡ inferLay ctx e₂ rhs
tailComp-inferLay ctx {e₁} {e₂} _ (srErased {j} {g} {v2} _ _ srR) sel =
  tailComp-inferLay ctx v2 srR (sameEnvLays-push (aName j) erasedL g reuseG sel)
tailComp-inferLay ctx {e₁} {e₂} _ (srLet {j} {ly} {gy} {vy} {v2} ly≢ _ _ srR) sel
  rewrite tailComp-live ctx e₁ (aName j) gy vy v2 ly≢ =
  tailComp-inferLay ctx v2 srR (sameEnvLays-push (aName j) ly gy reuseG sel)
tailComp-inferLay ctx {e₁} {e₂} _ (srLetp {ja} {jb} {e} {v2} _ _ _ _ srR) sel
  rewrite inferLay-sameLays ctx {e₁} {e₂} e sel =
  let la , lb = pairLayouts (inferLay ctx e₂ e)
  in tailComp-inferLay ctx v2 srR
       (sameEnvLays-push (aName jb) lb affineG reuseG
          (sameEnvLays-push (aName ja) la affineG reuseG sel))
tailComp-inferLay ctx {e₁} _ (srBase {c} nl) sel
  rewrite tailComp-base ctx e₁ nl = inferLay-sameLays ctx c sel

inferLay-flatLet : ∀ {lo hi} ctx {e₁ e₂} x lay g rhs body →
                   SpineRange lo hi rhs → SameEnvLays e₁ e₂ →
                   inferLay ctx e₂ (flatLet x lay g rhs body)
                   ≡ inferLay ctx ((x , lay , g) ∷ proj₁ (tailComp ctx e₁ rhs)) body
inferLay-flatLet ctx x lay g _ body (srErased {j} {gy} {v2} _ _ srR) sel =
  sym (sym (inferLay-flatLet ctx x lay g v2 body srR (sameEnvLays-push (aName j) erasedL gy reuseG sel)))
inferLay-flatLet ctx {e₁} x lay g _ body (srLet {j} {ly} {gy} {vy} {v2} ly≢ _ _ srR) sel
  rewrite flatLet-live x lay g (aName j) gy vy v2 body ly≢
        | tailComp-live ctx e₁ (aName j) gy vy v2 ly≢ =
  inferLay-flatLet ctx x lay g v2 body srR (sameEnvLays-push (aName j) ly gy reuseG sel)
inferLay-flatLet ctx {e₁} {e₂} x lay g _ body (srLetp {ja} {jb} {e} {v2} _ _ _ _ srR) sel
  rewrite inferLay-sameLays ctx {e₁} {e₂} e sel =
  let la , lb = pairLayouts (inferLay ctx e₂ e)
  in inferLay-flatLet ctx x lay g v2 body srR
       (sameEnvLays-push (aName jb) lb affineG reuseG
          (sameEnvLays-push (aName ja) la affineG reuseG sel))
inferLay-flatLet ctx {e₁} x lay g _ body (srBase {c} nl) sel
  rewrite flatLet-base x lay g body nl
        | tailComp-base ctx e₁ nl =
  sym (inferLay-sameLays ctx body (sameEnvLays-push x lay g reuseG sel))

checkTm-live-unfold : ∀ ctx env x lay g val body → lay ≢ erasedL →
                      checkTm ctx env (Let x lay g val body)
                      ≡ (let vpaths , vok = checkTm ctx env val
                             liveOk       = liveLayOk lay
                             layOk        = layoutAgree (inferLay ctx env val) lay
                             capOk        = reuseCaptureOk g val env lay
                             bpaths , bok = checkTm ctx ((x , lay , g) ∷ env) body
                             gOk          = pathGradeOk g x bpaths
                         in seqPaths vpaths (map (dropBinder x) bpaths) ,
                            (liveOk ∧ vok ∧ layOk ∧ capOk ∧ bok ∧ gOk))
checkTm-live-unfold _ _ _ erasedL     _ _ _ neq = ⊥-elim (neq refl)
checkTm-live-unfold _ _ _ natL        _ _ _ _   = refl
checkTm-live-unfold _ _ _ unitL       _ _ _ _   = refl
checkTm-live-unfold _ _ _ opaqueL     _ _ _ _   = refl
checkTm-live-unfold _ _ _ (pairL _ _) _ _ _ _   = refl
checkTm-live-unfold _ _ _ (streamL _) _ _ _ _   = refl
checkTm-live-unfold _ _ _ (dataL _)   _ _ _ _   = refl
checkTm-live-unfold _ _ _ u8L         _ _ _ _   = refl
checkTm-live-unfold _ _ _ u32L        _ _ _ _   = refl
checkTm-live-unfold _ _ _ u64L        _ _ _ _   = refl
checkTm-live-unfold _ _ _ i64L        _ _ _ _   = refl
checkTm-live-unfold _ _ _ wboolL      _ _ _ _   = refl
checkTm-live-unfold _ _ _ (optL _)    _ _ _ _   = refl

-- General `checkTm` preservation across `flatLet (aName k) lay g rhs body`.
checkTm-flatLet : ∀ {lo k rhs body} (ctx : CheckCtx) (cenv : CheckEnv)
                  (lay : Layout) (g : IRGrade) →
                  lay ≢ erasedL →
                  liveLayOk lay ≡ true →
                  SpineRange lo k rhs →
                  (∀ {j} → lo ≤ j → j < k → hasVar (aName j) body ≡ false) →
                  proj₂ (checkTm ctx cenv rhs) ≡ true →
                  let cenv₁ , comp = tailComp ctx cenv rhs
                      bpaths , bok = checkTm ctx ((aName k , lay , g) ∷ cenv₁) body
                  in layoutAgree (inferLay ctx cenv₁ comp) lay ≡ true →
                     reuseCaptureOk g comp cenv₁ lay ≡ true →
                     bok ≡ true →
                     pathGradeOk g (aName k) bpaths ≡ true →
                     proj₂ (checkTm ctx cenv (flatLet (aName k) lay g rhs body)) ≡ true ×
                     PathsEq (proj₁ (checkTm ctx cenv (flatLet (aName k) lay g rhs body)))
                             (seqPaths (proj₁ (checkTm ctx cenv rhs))
                                       (map (dropBinder (aName k)) bpaths))
checkTm-flatLet {k = k} {body = body} ctx cenv lay g lay≢ liveOk
                (srBase {c} nl) _ okRhs layOk capOk bok gOk
  rewrite flatLet-base (aName k) lay g body nl
        | tailComp-base ctx cenv nl
        | checkTm-live-unfold ctx cenv (aName k) lay g c body lay≢ =
  ∧-intro liveOk (∧-intro okRhs (∧-intro layOk (∧-intro capOk (∧-intro bok gOk))))
  , pathsEq-refl _
checkTm-flatLet {k = k} {body = body} ctx cenv lay g lay≢ liveOk
                (srErased {j} {gy} {v2} lo≤j j<k srR) noVarB okRhs layOk capOk bok gOk =
  let cenv₀ = (aName j , erasedL , gy) ∷ cenv
      v2paths , okV2 = checkTm ctx cenv₀ v2
      okV2≡ = ∧-elim1 okV2 (pathUnused (aName j) v2paths) okRhs
      unV2  = ∧-elim2 okV2 (pathUnused (aName j) v2paths) okRhs
      ihOk , ihPe = checkTm-flatLet ctx cenv₀ lay g lay≢ liveOk srR noVarB okV2≡ layOk capOk bok gOk
      cenv₁ , _ = tailComp ctx cenv₀ v2
      bpaths = proj₁ (checkTm ctx ((aName k , lay , g) ∷ cenv₁) body)
      unB = pathUnused-drop (aName j) (aName k) bpaths
              (checkTm-noVar ctx ((aName k , lay , g) ∷ cenv₁) (aName j) body (noVarB lo≤j j<k))
      unFlat = trans (pathsEq-unused (aName j) ihPe)
                     (pathUnused-seq (aName j) v2paths (map (dropBinder (aName k)) bpaths) unV2 unB)
  in ∧-intro ihOk unFlat
   , pathsEq-trans (pathsEq-drop (aName j) ihPe)
                   (pathsEq-drop-seq-unused (aName j) v2paths (map (dropBinder (aName k)) bpaths) unB)
checkTm-flatLet {k = k} {body = body} ctx cenv lay g lay≢ liveOk
                (srLet {j} {ly} {gy} {vy} {v2} ly≢ lo≤j j<k srR) noVarB okRhs layOk capOk bok gOk
  rewrite flatLet-live (aName k) lay g (aName j) gy vy v2 body ly≢
        | tailComp-live ctx cenv (aName j) gy vy v2 ly≢
        | checkTm-live-unfold ctx cenv (aName j) ly gy vy (flatLet (aName k) lay g v2 body) ly≢
        | checkTm-live-unfold ctx cenv (aName j) ly gy vy v2 ly≢ =
  let cenv₀ = (aName j , ly , gy) ∷ cenv
      vypaths , okVy = checkTm ctx cenv vy
      v2paths , okV2 = checkTm ctx cenv₀ v2
      lyLive = ∧-elim1 (liveLayOk ly) _ okRhs
      r1     = ∧-elim2 (liveLayOk ly) _ okRhs
      okVy≡  = ∧-elim1 okVy _ r1
      r2     = ∧-elim2 okVy _ r1
      lyAg   = ∧-elim1 (layoutAgree (inferLay ctx cenv vy) ly) _ r2
      r3     = ∧-elim2 (layoutAgree (inferLay ctx cenv vy) ly) _ r2
      lyCap  = ∧-elim1 (reuseCaptureOk gy vy cenv ly) _ r3
      r4     = ∧-elim2 (reuseCaptureOk gy vy cenv ly) _ r3
      okV2≡  = ∧-elim1 okV2 (pathGradeOk gy (aName j) v2paths) r4
      gyOk   = ∧-elim2 okV2 (pathGradeOk gy (aName j) v2paths) r4
      ihOk , ihPe = checkTm-flatLet ctx cenv₀ lay g lay≢ liveOk srR noVarB okV2≡ layOk capOk bok gOk
      cenv₁ , _ = tailComp ctx cenv₀ v2
      bpaths = proj₁ (checkTm ctx ((aName k , lay , g) ∷ cenv₁) body)
      qpaths = map (dropBinder (aName k)) bpaths
      unB = pathUnused-drop (aName j) (aName k) bpaths
              (checkTm-noVar ctx ((aName k , lay , g) ∷ cenv₁) (aName j) body (noVarB lo≤j j<k))
      gyFlat = trans (pathsEq-grade gy (aName j) ihPe)
                     (pathGradeOk-seq-unused gy (aName j) v2paths qpaths gyOk unB)
      pe₁ = pathsEq-seq (pathsEq-refl vypaths)
              (pathsEq-trans (pathsEq-drop (aName j) ihPe)
                             (pathsEq-drop-seq-unused (aName j) v2paths qpaths unB))
      pe₂ = pathsEq-sym (pathsEq-seq-assoc vypaths (map (dropBinder (aName j)) v2paths) qpaths)
  in ∧-intro lyLive (∧-intro okVy≡ (∧-intro lyAg (∧-intro lyCap (∧-intro ihOk gyFlat))))
   , pathsEq-trans pe₁ pe₂
checkTm-flatLet {k = k} {body = body} ctx cenv lay g lay≢ liveOk
                (srLetp {ja} {jb} {e} {v2} lo≤a a<k lo≤b b<k srR) noVarB okRhs layOk capOk bok gOk =
  let epaths , okE = checkTm ctx cenv e
      la , lb      = pairLayouts (inferLay ctx cenv e)
      cenv₀        = (aName jb , lb , affineG) ∷ (aName ja , la , affineG) ∷ cenv
      v2paths , okV2 = checkTm ctx cenv₀ v2
      v2paths₁     = map (dropBinder (aName jb)) v2paths
      v2paths₂     = map (dropBinder (aName ja)) v2paths₁
      okE≡         = ∧-elim1 okE _ okRhs
      r1           = ∧-elim2 okE _ okRhs
      okV2≡        = ∧-elim1 okV2 _ r1
      r2           = ∧-elim2 okV2 _ r1
      gbOk         = ∧-elim1 (pathGradeOk affineG (aName jb) v2paths) _ r2
      gaOk         = ∧-elim2 (pathGradeOk affineG (aName jb) v2paths) _ r2
      ihOk , ihPe  = checkTm-flatLet ctx cenv₀ lay g lay≢ liveOk srR noVarB okV2≡ layOk capOk bok gOk
      cenv₁ , _    = tailComp ctx cenv₀ v2
      bpaths       = proj₁ (checkTm ctx ((aName k , lay , g) ∷ cenv₁) body)
      qpaths       = map (dropBinder (aName k)) bpaths
      unJb         = pathUnused-drop (aName jb) (aName k) bpaths
                       (checkTm-noVar ctx ((aName k , lay , g) ∷ cenv₁) (aName jb) body (noVarB lo≤b b<k))
      unJa         = pathUnused-drop (aName ja) (aName k) bpaths
                       (checkTm-noVar ctx ((aName k , lay , g) ∷ cenv₁) (aName ja) body (noVarB lo≤a a<k))
      gbFlat       = trans (pathsEq-grade affineG (aName jb) ihPe)
                           (pathGradeOk-seq-unused affineG (aName jb) v2paths qpaths gbOk unJb)
      peDropB      = pathsEq-trans (pathsEq-drop (aName jb) ihPe)
                                   (pathsEq-drop-seq-unused (aName jb) v2paths qpaths unJb)
      gaFlat       = trans (pathsEq-grade affineG (aName ja) peDropB)
                           (pathGradeOk-seq-unused affineG (aName ja) v2paths₁ qpaths gaOk unJa)
      peDropAB     = pathsEq-trans (pathsEq-drop (aName ja) peDropB)
                                   (pathsEq-drop-seq-unused (aName ja) v2paths₁ qpaths unJa)
      pe₁          = pathsEq-seq (pathsEq-refl epaths) peDropAB
      pe₂          = pathsEq-sym (pathsEq-seq-assoc epaths v2paths₂ qpaths)
  in ∧-intro okE≡ (∧-intro ihOk (∧-intro gbFlat gaFlat))
   , pathsEq-trans pe₁ pe₂

------------------------------------------------------------------------
-- 3b.1. `anfReuseSafeProg`, `allReuseData⇒anfReuseSafe`, target-context
--       invariance, `inferLay-live`, `CEnvRel`, `hasVar-anfT-out`, and
--       `inferLay-anfT`.
------------------------------------------------------------------------

isAnfAtom : Term → Bool
isAnfAtom (Var _)      = true
isAnfAtom Ze           = true
isAnfAtom Tt           = true
isAnfAtom (Con _ _ []) = true
isAnfAtom (Wrd _ _ []) = true
isAnfAtom _            = false

mutual
  noFloatedRestricted : Term → Bool
  noFloatedRestricted (Var _)               = true
  noFloatedRestricted Ze                    = true
  noFloatedRestricted Tt                    = true
  noFloatedRestricted Abort                 = true
  noFloatedRestricted (Let _ erasedL _ _ b) = noFloatedRestricted b
  noFloatedRestricted (Let _ _ reuseG v b)  = noFloatedRestricted v ∧ noFloatedRestricted b
  noFloatedRestricted (Let _ _ linearG _ _) = false
  noFloatedRestricted (Let _ _ affineG _ _) = false
  noFloatedRestricted (Letp _ _ _ _)        = false
  noFloatedRestricted (Su u)                = noFloatedRestricted u
  noFloatedRestricted (Uncons u)            = noFloatedRestricted u
  noFloatedRestricted (Pair a b)            = noFloatedRestricted a ∧ noFloatedRestricted b
  noFloatedRestricted (Call _ ts)           = noFloatedRestrictedList ts
  noFloatedRestricted (Con _ _ ts)          = noFloatedRestrictedList ts
  noFloatedRestricted (Wrd _ _ ts)          = noFloatedRestrictedList ts
  noFloatedRestricted (Stream seed caps _)  = noFloatedRestrictedCaps caps ∧ noFloatedRestricted seed
  noFloatedRestricted (Match s _)           = isAnfAtom s

  noFloatedRestrictedList : List Term → Bool
  noFloatedRestrictedList []       = true
  noFloatedRestrictedList (t ∷ ts) = noFloatedRestricted t ∧ noFloatedRestrictedList ts

  noFloatedRestrictedCaps : List (String × Term) → Bool
  noFloatedRestrictedCaps []            = true
  noFloatedRestrictedCaps ((_ , t) ∷ cs) = noFloatedRestricted t ∧ noFloatedRestrictedCaps cs

siteReuseSafe : IRGrade → Layout → Term → Bool
siteReuseSafe reuseG  lay tm = dataLay? lay ∨ noFloatedRestricted tm
siteReuseSafe linearG _   _  = true
siteReuseSafe affineG _   _  = true

zipCallReuseSafe : List Term → List (String × Layout × IRGrade) → Bool
zipCallReuseSafe []       _                  = true
zipCallReuseSafe (_ ∷ _)  []                 = true
zipCallReuseSafe (a ∷ as) ((_ , pl , pg) ∷ ps) =
  siteReuseSafe pg pl a ∧ zipCallReuseSafe as ps

callReuseSafe : CheckCtx → String → List Term → Bool
callReuseSafe ctx fname args with resolve (CheckCtx.funs ctx) fname
... | nothing     = true
... | just callee = zipCallReuseSafe args (Fun.params callee)

zipCtorReuseSafe : List Term → List (Layout × IRGrade) → Bool
zipCtorReuseSafe []       _              = true
zipCtorReuseSafe (_ ∷ _)  []             = true
zipCtorReuseSafe (a ∷ as) ((fl , fg) ∷ fs) =
  siteReuseSafe fg fl a ∧ zipCtorReuseSafe as fs

ctorReuseSafe : CheckCtx → String → String → List Term → Bool
ctorReuseSafe ctx d c args with CheckCtx.book ctx
... | nothing = true
... | just db with ctorFields (just db) d c
...   | just fs = zipCtorReuseSafe args fs
...   | nothing = true

capsReuseSafe : List (String × Term) → List (String × Layout × IRGrade) → Bool
capsReuseSafe []            _                    = true
capsReuseSafe (_ ∷ _)       []                   = true
capsReuseSafe ((_ , t) ∷ cs) ((_ , pl , pg) ∷ ps) =
  siteReuseSafe pg pl t ∧ capsReuseSafe cs ps

streamReuseSafe : CheckCtx → List (String × Term) → String → Bool
streamReuseSafe ctx caps step with resolve (CheckCtx.funs ctx) step
... | nothing     = true
... | just callee = capsReuseSafe caps (Fun.params callee)

mutual
  anfReuseSafeTm : CheckCtx → Term → Bool
  anfReuseSafeTm _   (Var _)               = true
  anfReuseSafeTm _   Ze                    = true
  anfReuseSafeTm _   Tt                    = true
  anfReuseSafeTm _   Abort                 = true
  anfReuseSafeTm ctx (Let _ erasedL _ _ b) = anfReuseSafeTm ctx b
  anfReuseSafeTm ctx (Let _ lay g v b)     =
    siteReuseSafe g lay v ∧ anfReuseSafeTm ctx v ∧ anfReuseSafeTm ctx b
  anfReuseSafeTm ctx (Letp _ _ e body)     = anfReuseSafeTm ctx e ∧ anfReuseSafeTm ctx body
  anfReuseSafeTm ctx (Su u)                = anfReuseSafeTm ctx u
  anfReuseSafeTm ctx (Uncons u)            = anfReuseSafeTm ctx u
  anfReuseSafeTm ctx (Pair a b)            = anfReuseSafeTm ctx a ∧ anfReuseSafeTm ctx b
  anfReuseSafeTm ctx (Call fnm ts)         = callReuseSafe ctx fnm ts ∧ anfReuseSafeList ctx ts
  anfReuseSafeTm ctx (Con d c ts)          = ctorReuseSafe ctx d c ts ∧ anfReuseSafeList ctx ts
  anfReuseSafeTm ctx (Wrd _ _ ts)          = anfReuseSafeList ctx ts
  anfReuseSafeTm ctx (Stream seed caps st) =
    streamReuseSafe ctx caps st ∧ anfReuseSafeCaps ctx caps ∧ anfReuseSafeTm ctx seed
  anfReuseSafeTm ctx (Match s arms)        = anfReuseSafeTm ctx s ∧ anfReuseSafeArms ctx arms

  anfReuseSafeList : CheckCtx → List Term → Bool
  anfReuseSafeList _   []       = true
  anfReuseSafeList ctx (t ∷ ts) = anfReuseSafeTm ctx t ∧ anfReuseSafeList ctx ts

  anfReuseSafeCaps : CheckCtx → List (String × Term) → Bool
  anfReuseSafeCaps _   []            = true
  anfReuseSafeCaps ctx ((_ , t) ∷ cs) = anfReuseSafeTm ctx t ∧ anfReuseSafeCaps ctx cs

  anfReuseSafeArms : CheckCtx → List Arm → Bool
  anfReuseSafeArms _   []                = true
  anfReuseSafeArms ctx (arm _ _ tm ∷ as) = anfReuseSafeTm ctx tm ∧ anfReuseSafeArms ctx as

anfReuseSafeFun : CheckCtx → Fun → Bool
anfReuseSafeFun ctx f = anfReuseSafeTm ctx (Fun.body f)

anfReuseSafeProg : Maybe DataBook → List Fun → Bool
anfReuseSafeProg book prog = allBool (anfReuseSafeFun (mkCtx prog book)) prog

-- Sufficient `Data`-only `reuseG` condition (`allReuseDataProg`),
-- satisfied automatically by every first-order `+` (`CopyOk`) binder.
siteReuseData : IRGrade → Layout → Bool
siteReuseData reuseG  lay = dataLay? lay
siteReuseData linearG _   = true
siteReuseData affineG _   = true

private
  siteReuseData⇒Safe : ∀ g lay tm → siteReuseData g lay ≡ true → siteReuseSafe g lay tm ≡ true
  siteReuseData⇒Safe reuseG  lay tm eq = ∨-intro1 (noFloatedRestricted tm) eq
  siteReuseData⇒Safe linearG _   _  _  = refl
  siteReuseData⇒Safe affineG _   _  _  = refl

zipCallReuseData : List Term → List (String × Layout × IRGrade) → Bool
zipCallReuseData []       _                  = true
zipCallReuseData (_ ∷ _)  []                 = true
zipCallReuseData (_ ∷ as) ((_ , pl , pg) ∷ ps) =
  siteReuseData pg pl ∧ zipCallReuseData as ps

callReuseData : CheckCtx → String → List Term → Bool
callReuseData ctx fname args with resolve (CheckCtx.funs ctx) fname
... | nothing     = true
... | just callee = zipCallReuseData args (Fun.params callee)

zipCtorReuseData : List Term → List (Layout × IRGrade) → Bool
zipCtorReuseData []       _              = true
zipCtorReuseData (_ ∷ _)  []             = true
zipCtorReuseData (_ ∷ as) ((fl , fg) ∷ fs) =
  siteReuseData fg fl ∧ zipCtorReuseData as fs

ctorReuseData : CheckCtx → String → String → List Term → Bool
ctorReuseData ctx d c args with CheckCtx.book ctx
... | nothing = true
... | just db with ctorFields (just db) d c
...   | just fs = zipCtorReuseData args fs
...   | nothing = true

capsReuseData : List (String × Term) → List (String × Layout × IRGrade) → Bool
capsReuseData []       _                    = true
capsReuseData (_ ∷ _)  []                   = true
capsReuseData (_ ∷ cs) ((_ , pl , pg) ∷ ps) =
  siteReuseData pg pl ∧ capsReuseData cs ps

streamReuseData : CheckCtx → List (String × Term) → String → Bool
streamReuseData ctx caps step with resolve (CheckCtx.funs ctx) step
... | nothing     = true
... | just callee = capsReuseData caps (Fun.params callee)

mutual
  allReuseDataTm : CheckCtx → Term → Bool
  allReuseDataTm _   (Var _)               = true
  allReuseDataTm _   Ze                    = true
  allReuseDataTm _   Tt                    = true
  allReuseDataTm _   Abort                 = true
  allReuseDataTm ctx (Let _ erasedL _ _ b) = allReuseDataTm ctx b
  allReuseDataTm ctx (Let _ lay g v b)     =
    siteReuseData g lay ∧ allReuseDataTm ctx v ∧ allReuseDataTm ctx b
  allReuseDataTm ctx (Letp _ _ e body)     = allReuseDataTm ctx e ∧ allReuseDataTm ctx body
  allReuseDataTm ctx (Su u)                = allReuseDataTm ctx u
  allReuseDataTm ctx (Uncons u)            = allReuseDataTm ctx u
  allReuseDataTm ctx (Pair a b)            = allReuseDataTm ctx a ∧ allReuseDataTm ctx b
  allReuseDataTm ctx (Call fnm ts)         = callReuseData ctx fnm ts ∧ allReuseDataList ctx ts
  allReuseDataTm ctx (Con d c ts)          = ctorReuseData ctx d c ts ∧ allReuseDataList ctx ts
  allReuseDataTm ctx (Wrd _ _ ts)          = allReuseDataList ctx ts
  allReuseDataTm ctx (Stream seed caps st) =
    streamReuseData ctx caps st ∧ allReuseDataCaps ctx caps ∧ allReuseDataTm ctx seed
  allReuseDataTm ctx (Match s arms)        = allReuseDataTm ctx s ∧ allReuseDataArms ctx arms

  allReuseDataList : CheckCtx → List Term → Bool
  allReuseDataList _   []       = true
  allReuseDataList ctx (t ∷ ts) = allReuseDataTm ctx t ∧ allReuseDataList ctx ts

  allReuseDataCaps : CheckCtx → List (String × Term) → Bool
  allReuseDataCaps _   []            = true
  allReuseDataCaps ctx ((_ , t) ∷ cs) = allReuseDataTm ctx t ∧ allReuseDataCaps ctx cs

  allReuseDataArms : CheckCtx → List Arm → Bool
  allReuseDataArms _   []                = true
  allReuseDataArms ctx (arm _ _ tm ∷ as) = allReuseDataTm ctx tm ∧ allReuseDataArms ctx as

allReuseDataFun : CheckCtx → Fun → Bool
allReuseDataFun ctx f = allReuseDataTm ctx (Fun.body f)

allReuseDataProg : Maybe DataBook → List Fun → Bool
allReuseDataProg book prog = allBool (allReuseDataFun (mkCtx prog book)) prog

private
  zipCallData⇒Safe : ∀ args ps → zipCallReuseData args ps ≡ true → zipCallReuseSafe args ps ≡ true
  zipCallData⇒Safe []       _                  _  = refl
  zipCallData⇒Safe (_ ∷ _)  []                 _  = refl
  zipCallData⇒Safe (a ∷ as) ((_ , pl , pg) ∷ ps) eq =
    ∧-intro (siteReuseData⇒Safe pg pl a (∧-elim1 (siteReuseData pg pl) _ eq))
            (zipCallData⇒Safe as ps (∧-elim2 (siteReuseData pg pl) _ eq))

  callData⇒Safe : ∀ ctx fnm args → callReuseData ctx fnm args ≡ true → callReuseSafe ctx fnm args ≡ true
  callData⇒Safe ctx fnm args eq with resolve (CheckCtx.funs ctx) fnm
  ... | nothing     = refl
  ... | just callee = zipCallData⇒Safe args (Fun.params callee) eq

  zipCtorData⇒Safe : ∀ args fs → zipCtorReuseData args fs ≡ true → zipCtorReuseSafe args fs ≡ true
  zipCtorData⇒Safe []       _              _  = refl
  zipCtorData⇒Safe (_ ∷ _)  []             _  = refl
  zipCtorData⇒Safe (a ∷ as) ((fl , fg) ∷ fs) eq =
    ∧-intro (siteReuseData⇒Safe fg fl a (∧-elim1 (siteReuseData fg fl) _ eq))
            (zipCtorData⇒Safe as fs (∧-elim2 (siteReuseData fg fl) _ eq))

  ctorData⇒Safe : ∀ ctx d c args → ctorReuseData ctx d c args ≡ true → ctorReuseSafe ctx d c args ≡ true
  ctorData⇒Safe ctx d c args eq with CheckCtx.book ctx
  ... | nothing = refl
  ... | just db with ctorFields (just db) d c
  ...   | just fs = zipCtorData⇒Safe args fs eq
  ...   | nothing = refl

  capsData⇒Safe : ∀ caps ps → capsReuseData caps ps ≡ true → capsReuseSafe caps ps ≡ true
  capsData⇒Safe []            _                    _  = refl
  capsData⇒Safe (_ ∷ _)       []                   _  = refl
  capsData⇒Safe ((_ , t) ∷ cs) ((_ , pl , pg) ∷ ps) eq =
    ∧-intro (siteReuseData⇒Safe pg pl t (∧-elim1 (siteReuseData pg pl) _ eq))
            (capsData⇒Safe cs ps (∧-elim2 (siteReuseData pg pl) _ eq))

  streamData⇒Safe : ∀ ctx caps st → streamReuseData ctx caps st ≡ true → streamReuseSafe ctx caps st ≡ true
  streamData⇒Safe ctx caps st eq with resolve (CheckCtx.funs ctx) st
  ... | nothing     = refl
  ... | just callee = capsData⇒Safe caps (Fun.params callee) eq

  mutual
    allReuseDataTm⇒Safe : ∀ ctx t → allReuseDataTm ctx t ≡ true → anfReuseSafeTm ctx t ≡ true
    allReuseDataTm⇒Safe _   (Var _) _ = refl
    allReuseDataTm⇒Safe _   Ze      _ = refl
    allReuseDataTm⇒Safe _   Tt      _ = refl
    allReuseDataTm⇒Safe _   Abort   _ = refl
    allReuseDataTm⇒Safe ctx (Let x lay g v b) eq with isErasedLay lay
    ... | yes refl = allReuseDataTm⇒Safe ctx b eq
    ... | no lay≢ = stepLive lay lay≢ eq
      where
      stepHelper : ∀ ly →
                   (siteReuseData g ly ∧ allReuseDataTm ctx v ∧ allReuseDataTm ctx b) ≡ true →
                   (siteReuseSafe g ly v ∧ anfReuseSafeTm ctx v ∧ anfReuseSafeTm ctx b) ≡ true
      stepHelper ly e₀ =
        let r1 = ∧-elim2 (siteReuseData g ly) _ e₀
        in ∧-intro (siteReuseData⇒Safe g ly v (∧-elim1 (siteReuseData g ly) _ e₀))
                   (∧-intro (allReuseDataTm⇒Safe ctx v (∧-elim1 (allReuseDataTm ctx v) _ r1))
                            (allReuseDataTm⇒Safe ctx b (∧-elim2 (allReuseDataTm ctx v) _ r1)))

      stepLive : ∀ ly → ly ≢ erasedL →
                 allReuseDataTm ctx (Let x ly g v b) ≡ true →
                 anfReuseSafeTm ctx (Let x ly g v b) ≡ true
      stepLive erasedL     neq _  = ⊥-elim (neq refl)
      stepLive natL        _   e₀ = stepHelper natL e₀
      stepLive unitL       _   e₀ = stepHelper unitL e₀
      stepLive opaqueL     _   e₀ = stepHelper opaqueL e₀
      stepLive (pairL p q) _   e₀ = stepHelper (pairL p q) e₀
      stepLive (streamL p) _   e₀ = stepHelper (streamL p) e₀
      stepLive (dataL d)   _   e₀ = stepHelper (dataL d) e₀
      stepLive u8L         _   e₀ = stepHelper u8L e₀
      stepLive u32L        _   e₀ = stepHelper u32L e₀
      stepLive u64L        _   e₀ = stepHelper u64L e₀
      stepLive i64L        _   e₀ = stepHelper i64L e₀
      stepLive wboolL      _   e₀ = stepHelper wboolL e₀
      stepLive (optL p)    _   e₀ = stepHelper (optL p) e₀
    allReuseDataTm⇒Safe ctx (Letp _ _ e bd) eq =
      ∧-intro (allReuseDataTm⇒Safe ctx e (∧-elim1 _ _ eq))
              (allReuseDataTm⇒Safe ctx bd (∧-elim2 _ _ eq))
    allReuseDataTm⇒Safe ctx (Su u)     eq = allReuseDataTm⇒Safe ctx u eq
    allReuseDataTm⇒Safe ctx (Uncons u) eq = allReuseDataTm⇒Safe ctx u eq
    allReuseDataTm⇒Safe ctx (Pair a b) eq =
      ∧-intro (allReuseDataTm⇒Safe ctx a (∧-elim1 _ _ eq))
              (allReuseDataTm⇒Safe ctx b (∧-elim2 _ _ eq))
    allReuseDataTm⇒Safe ctx (Call fnm ts) eq =
      ∧-intro (callData⇒Safe ctx fnm ts (∧-elim1 _ _ eq))
              (allReuseDataList⇒Safe ctx ts (∧-elim2 _ _ eq))
    allReuseDataTm⇒Safe ctx (Con d c ts) eq =
      ∧-intro (ctorData⇒Safe ctx d c ts (∧-elim1 _ _ eq))
              (allReuseDataList⇒Safe ctx ts (∧-elim2 _ _ eq))
    allReuseDataTm⇒Safe ctx (Wrd _ _ ts) eq = allReuseDataList⇒Safe ctx ts eq
    allReuseDataTm⇒Safe ctx (Stream seed caps st) eq =
      let r1 = ∧-elim2 (streamReuseData ctx caps st) _ eq
      in ∧-intro (streamData⇒Safe ctx caps st (∧-elim1 _ _ eq))
                 (∧-intro (allReuseDataCaps⇒Safe ctx caps (∧-elim1 _ _ r1))
                          (allReuseDataTm⇒Safe ctx seed (∧-elim2 _ _ r1)))
    allReuseDataTm⇒Safe ctx (Match s arms) eq =
      ∧-intro (allReuseDataTm⇒Safe ctx s (∧-elim1 _ _ eq))
              (allReuseDataArms⇒Safe ctx arms (∧-elim2 _ _ eq))

    allReuseDataList⇒Safe : ∀ ctx ts → allReuseDataList ctx ts ≡ true → anfReuseSafeList ctx ts ≡ true
    allReuseDataList⇒Safe _   []       _  = refl
    allReuseDataList⇒Safe ctx (t ∷ ts) eq =
      ∧-intro (allReuseDataTm⇒Safe ctx t (∧-elim1 _ _ eq))
              (allReuseDataList⇒Safe ctx ts (∧-elim2 _ _ eq))

    allReuseDataCaps⇒Safe : ∀ ctx cs → allReuseDataCaps ctx cs ≡ true → anfReuseSafeCaps ctx cs ≡ true
    allReuseDataCaps⇒Safe _   []            _  = refl
    allReuseDataCaps⇒Safe ctx ((_ , t) ∷ cs) eq =
      ∧-intro (allReuseDataTm⇒Safe ctx t (∧-elim1 _ _ eq))
              (allReuseDataCaps⇒Safe ctx cs (∧-elim2 _ _ eq))

    allReuseDataArms⇒Safe : ∀ ctx as → allReuseDataArms ctx as ≡ true → anfReuseSafeArms ctx as ≡ true
    allReuseDataArms⇒Safe _   []                _  = refl
    allReuseDataArms⇒Safe ctx (arm _ _ tm ∷ as) eq =
      ∧-intro (allReuseDataTm⇒Safe ctx tm (∧-elim1 _ _ eq))
              (allReuseDataArms⇒Safe ctx as (∧-elim2 _ _ eq))

allReuseData⇒anfReuseSafe : ∀ book prog →
                            allReuseDataProg book prog ≡ true →
                            anfReuseSafeProg book prog ≡ true
allReuseData⇒anfReuseSafe book prog = go prog
  where
  ctx = mkCtx prog book

  go : ∀ fs → allBool (allReuseDataFun ctx) fs ≡ true → allBool (anfReuseSafeFun ctx) fs ≡ true
  go []       _  = refl
  go (f ∷ fs) eq =
    ∧-intro (allReuseDataTm⇒Safe ctx (Fun.body f) (∧-elim1 (allReuseDataFun ctx f) _ eq))
            (go fs (∧-elim2 (allReuseDataFun ctx f) _ eq))

------------------------------------------------------------------------
-- Target `CheckCtx` invariance (`inferLay-anfCtx`, `checkTm-anfCtx`).
------------------------------------------------------------------------

private
  resolve-anfTypedProg : ∀ ctx fs nm →
                         resolve (map (anfTypedFun ctx) fs) nm ≡
                         (resolve fs nm >>= λ f → just (anfTypedFun ctx f))
  resolve-anfTypedProg _   []       _  = refl
  resolve-anfTypedProg ctx (f ∷ fs) nm with resolve fs nm | resolve-anfTypedProg ctx fs nm
  ... | just _  | eq rewrite eq = refl
  ... | nothing | eq rewrite eq with nm ≟ Fun.fname f
  ...   | yes _ = refl
  ...   | no  _ = refl

  anfParams-length : ∀ ren n ps → length (proj₁ (proj₂ (anfParams ren n ps))) ≡ length ps
  anfParams-length _   _ []                 = refl
  anfParams-length ren n ((x , l , g) ∷ ps) =
    cong suc (anfParams-length ((x , n) ∷ ren) (suc n) ps)

  zipCallArgsOk-anfParams : ∀ ctx₁ ctx₂ env args ren n ps →
                            (∀ a → inferLay ctx₁ env a ≡ inferLay ctx₂ env a) →
                            zipCallArgsOk ctx₁ env args (proj₁ (proj₂ (anfParams ren n ps)))
                            ≡ zipCallArgsOk ctx₂ env args ps
  zipCallArgsOk-anfParams _    _    _   []       _   _ []                 _   = refl
  zipCallArgsOk-anfParams _    _    _   []       _   _ (_ ∷ _)            _   = refl
  zipCallArgsOk-anfParams _    _    _   (_ ∷ _)  _   _ []                 _   = refl
  zipCallArgsOk-anfParams ctx₁ ctx₂ env (a ∷ as) ren n ((x , pl , pg) ∷ ps) eqI
    rewrite eqI a =
    cong (λ rest → layoutAgree (inferLay ctx₂ env a) pl ∧ reuseCaptureOk pg a env pl ∧ rest)
         (zipCallArgsOk-anfParams ctx₁ ctx₂ env as ((x , n) ∷ ren) (suc n) ps eqI)

  streamCapsOk-anfParams : ∀ env caps ren n ps →
                           streamCapsOk env caps (proj₁ (proj₂ (anfParams ren n ps)))
                           ≡ streamCapsOk env caps ps
  streamCapsOk-anfParams _   []            _   _ []                 = refl
  streamCapsOk-anfParams _   []            _   _ (_ ∷ _)            = refl
  streamCapsOk-anfParams _   (_ ∷ _)       _   _ []                 = refl
  streamCapsOk-anfParams env ((_ , t) ∷ cs) ren n ((x , pl , pg) ∷ ps) =
    cong (reuseCaptureOk pg t env pl ∧_)
         (streamCapsOk-anfParams env cs ((x , n) ∷ ren) (suc n) ps)

  inferLay-anfCtx : ∀ book prog env t →
                    inferLay (mkCtx (anfTypedProg book prog) book) env t
                    ≡ inferLay (mkCtx prog book) env t
  inferLay-anfCtx _    _    _   (Var _)         = refl
  inferLay-anfCtx _    _    _   Ze              = refl
  inferLay-anfCtx _    _    _   (Su _)          = refl
  inferLay-anfCtx _    _    _   Tt              = refl
  inferLay-anfCtx _    _    _   Abort           = refl
  inferLay-anfCtx book prog env (Pair a b)      =
    cong₂ pairL (inferLay-anfCtx book prog env a) (inferLay-anfCtx book prog env b)
  inferLay-anfCtx book prog _   (Call nm _)
    rewrite resolve-anfTypedProg (mkCtx prog book) prog nm with resolve prog nm
  ... | nothing             = refl
  ... | just (fn _ _ _ _ _) = refl
  inferLay-anfCtx _    _    _   (Con _ _ _)     = refl
  inferLay-anfCtx _    _    _   (Wrd _ _ _)     = refl
  inferLay-anfCtx book prog env (Let x l _ _ b) =
    inferLay-anfCtx book prog ((x , l , reuseG) ∷ env) b
  inferLay-anfCtx book prog env (Letp a b e bd)
    rewrite inferLay-anfCtx book prog env e =
    let la , lb = pairLayouts (inferLay (mkCtx prog book) env e)
    in inferLay-anfCtx book prog ((b , lb , reuseG) ∷ (a , la , reuseG) ∷ env) bd
  inferLay-anfCtx book prog env (Uncons e)      =
    cong unconsLayout (inferLay-anfCtx book prog env e)
  inferLay-anfCtx book prog env (Stream s _ _)  =
    cong streamL (inferLay-anfCtx book prog env s)
  inferLay-anfCtx _    _    _   (Match _ [])    = refl
  inferLay-anfCtx book prog env (Match s (arm tg ns tm ∷ _))
    rewrite inferLay-anfCtx book prog env s =
    let sl   = inferLay (mkCtx prog book) env s
        lays = armFieldLays book sl tg ns
    in inferLay-anfCtx book prog (bindLayEnv ns lays env) tm

  zipCtorArgsOk-anfCtx : ∀ book prog env args fs →
                         zipCtorArgsOk (mkCtx (anfTypedProg book prog) book) env args fs
                         ≡ zipCtorArgsOk (mkCtx prog book) env args fs
  zipCtorArgsOk-anfCtx _    _    _   []       _              = refl
  zipCtorArgsOk-anfCtx _    _    _   (_ ∷ _)  []             = refl
  zipCtorArgsOk-anfCtx book prog env (a ∷ as) ((fl , fg) ∷ fs)
    rewrite inferLay-anfCtx book prog env a =
    cong (λ rest → layoutAgree (inferLay (mkCtx prog book) env a) fl ∧ reuseCaptureOk fg a env fl ∧ rest)
         (zipCtorArgsOk-anfCtx book prog env as fs)

  ctorArgsOk-anfCtx : ∀ book prog env d c args →
                      ctorArgsOk (mkCtx (anfTypedProg book prog) book) env d c args
                      ≡ ctorArgsOk (mkCtx prog book) env d c args
  ctorArgsOk-anfCtx nothing   _    _   _ _ _    = refl
  ctorArgsOk-anfCtx (just db) prog env d c args with ctorFields (just db) d c
  ... | just fs = cong ((length args ≡ᵇ length fs) ∧_) (zipCtorArgsOk-anfCtx (just db) prog env args fs)
  ... | nothing = refl

  callTargetOk-anfCtx : ∀ book prog env nm args →
                        callTargetOk (mkCtx (anfTypedProg book prog) book) env args
                          (resolve (anfTypedProg book prog) nm)
                        ≡ callTargetOk (mkCtx prog book) env args (resolve prog nm)
  callTargetOk-anfCtx book prog env nm args
    rewrite resolve-anfTypedProg (mkCtx prog book) prog nm with resolve prog nm
  ... | nothing = refl
  ... | just (fn _ _ ps _ _)
        rewrite anfParams-length [] 0 ps
              | zipCallArgsOk-anfParams
                  (mkCtx (anfTypedProg book prog) book) (mkCtx prog book)
                  env args [] 0 ps (inferLay-anfCtx book prog env) = refl

  streamTargetOk-anfCtx : ∀ book prog env caps st →
                          streamTargetOk env caps (resolve (anfTypedProg book prog) st)
                          ≡ streamTargetOk env caps (resolve prog st)
  streamTargetOk-anfCtx book prog env caps st
    rewrite resolve-anfTypedProg (mkCtx prog book) prog st with resolve prog st
  ... | nothing              = refl
  ... | just (fn _ _ ps _ _) = streamCapsOk-anfParams env caps [] 0 ps

  mutual
    checkTm-anfCtx : ∀ book prog env t →
                     checkTm (mkCtx (anfTypedProg book prog) book) env t
                     ≡ checkTm (mkCtx prog book) env t
    checkTm-anfCtx _    _    _   (Var _) = refl
    checkTm-anfCtx _    _    _   Ze      = refl
    checkTm-anfCtx _    _    _   Tt      = refl
    checkTm-anfCtx _    _    _   Abort   = refl
    checkTm-anfCtx book prog env (Let x lay g val body) with isErasedLay lay
    ... | yes refl rewrite checkTm-anfCtx book prog ((x , erasedL , g) ∷ env) body = refl
    ... | no lay≢
          rewrite checkTm-live-unfold (mkCtx (anfTypedProg book prog) book) env x lay g val body lay≢
                | checkTm-live-unfold (mkCtx prog book) env x lay g val body lay≢
                | checkTm-anfCtx book prog env val
                | inferLay-anfCtx book prog env val
                | checkTm-anfCtx book prog ((x , lay , g) ∷ env) body = refl
    checkTm-anfCtx book prog env (Letp a b e body)
      rewrite checkTm-anfCtx book prog env e
            | inferLay-anfCtx book prog env e =
      let la , lb = pairLayouts (inferLay (mkCtx prog book) env e)
      in step (checkTm-anfCtx book prog ((b , lb , affineG) ∷ (a , la , affineG) ∷ env) body)
      where
      la = proj₁ (pairLayouts (inferLay (mkCtx prog book) env e))
      lb = proj₂ (pairLayouts (inferLay (mkCtx prog book) env e))
      c₁ = mkCtx (anfTypedProg book prog) book
      c₂ = mkCtx prog book
      e′ = (b , lb , affineG) ∷ (a , la , affineG) ∷ env

      step : checkTm c₁ e′ body ≡ checkTm c₂ e′ body →
             (let ep , eo = checkTm c₂ env e
                  bp , bo = checkTm c₁ e′ body
                  bp₁     = map (dropBinder b) bp
              in seqPaths ep (map (dropBinder a) bp₁) ,
                 (eo ∧ bo ∧ pathGradeOk affineG b bp ∧ pathGradeOk affineG a bp₁))
             ≡
             (let ep , eo = checkTm c₂ env e
                  bp , bo = checkTm c₂ e′ body
                  bp₁     = map (dropBinder b) bp
              in seqPaths ep (map (dropBinder a) bp₁) ,
                 (eo ∧ bo ∧ pathGradeOk affineG b bp ∧ pathGradeOk affineG a bp₁))
      step eqB rewrite eqB = refl
    checkTm-anfCtx book prog env (Su u)     = checkTm-anfCtx book prog env u
    checkTm-anfCtx book prog env (Uncons u) = checkTm-anfCtx book prog env u
    checkTm-anfCtx book prog env (Pair a b)
      rewrite checkTm-anfCtx book prog env a
            | checkTm-anfCtx book prog env b = refl
    checkTm-anfCtx book prog env (Wrd _ _ ts)
      rewrite checkSeq-anfCtx book prog env ts = refl
    checkTm-anfCtx book prog env (Call nm ts)
      rewrite checkSeq-anfCtx book prog env ts
            | callTargetOk-anfCtx book prog env nm ts = refl
    checkTm-anfCtx book prog env (Con d c ts)
      rewrite checkSeq-anfCtx book prog env ts
            | ctorArgsOk-anfCtx book prog env d c ts = refl
    checkTm-anfCtx book prog env (Stream seed caps st)
      rewrite checkCaps-anfCtx book prog env caps
            | checkTm-anfCtx book prog env seed
            | streamTargetOk-anfCtx book prog env caps st = refl
    checkTm-anfCtx book prog env (Match s arms)
      rewrite checkTm-anfCtx book prog env s
            | inferLay-anfCtx book prog env s
            | checkArmsTop-anfCtx book prog env s (inferLay (mkCtx prog book) env s) arms = refl

    checkSeq-anfCtx : ∀ book prog env ts →
                      checkSeq (mkCtx (anfTypedProg book prog) book) env ts
                      ≡ checkSeq (mkCtx prog book) env ts
    checkSeq-anfCtx _    _    _   []       = refl
    checkSeq-anfCtx book prog env (t ∷ ts)
      rewrite checkTm-anfCtx book prog env t
            | checkSeq-anfCtx book prog env ts = refl

    checkCaps-anfCtx : ∀ book prog env cs →
                       checkCaps (mkCtx (anfTypedProg book prog) book) env cs
                       ≡ checkCaps (mkCtx prog book) env cs
    checkCaps-anfCtx _    _    _   []            = refl
    checkCaps-anfCtx book prog env ((_ , t) ∷ cs)
      rewrite checkTm-anfCtx book prog env t
            | checkCaps-anfCtx book prog env cs = refl

    checkArmsTop-anfCtx : ∀ book prog env s sl arms →
                          checkArmsTop (mkCtx (anfTypedProg book prog) book) env s sl arms
                          ≡ checkArmsTop (mkCtx prog book) env s sl arms
    checkArmsTop-anfCtx _    _    _   _ _  []       = refl
    checkArmsTop-anfCtx book prog env s sl (a ∷ as) =
      checkArmsNE-anfCtx book prog env s sl (a ∷ as)

    checkArmsNE-anfCtx : ∀ book prog env s sl arms →
                         checkArmsNE (mkCtx (anfTypedProg book prog) book) env s sl arms
                         ≡ checkArmsNE (mkCtx prog book) env s sl arms
    checkArmsNE-anfCtx _    _    _   _ _  []                  = refl
    checkArmsNE-anfCtx book prog env s sl (arm tg ns tm ∷ as)
      rewrite checkArmBinders-anfCtx book prog env ns
                (armFieldLays book sl tg ns) (armFieldGrades book env s sl tg) tm
            | checkArmsNE-anfCtx book prog env s sl as = refl

    checkArmBinders-anfCtx : ∀ book prog env ns lays mgs tm →
                             checkArmBinders (mkCtx (anfTypedProg book prog) book) env ns lays mgs tm
                             ≡ checkArmBinders (mkCtx prog book) env ns lays mgs tm
    checkArmBinders-anfCtx book prog env []       _    _   tm = checkTm-anfCtx book prog env tm
    checkArmBinders-anfCtx book prog env (n ∷ ns) lays nothing tm
      rewrite checkArmBinders-anfCtx book prog ((n , proj₁ (peelLay lays) , reuseG) ∷ env)
                ns (proj₂ (peelLay lays)) nothing tm = refl
    checkArmBinders-anfCtx book prog env (n ∷ ns) lays (just []) tm
      rewrite checkArmBinders-anfCtx book prog ((n , proj₁ (peelLay lays) , reuseG) ∷ env)
                ns (proj₂ (peelLay lays)) (just []) tm = refl
    checkArmBinders-anfCtx book prog env (n ∷ ns) lays (just (g ∷ gs)) tm
      rewrite checkArmBinders-anfCtx book prog ((n , proj₁ (peelLay lays) , g) ∷ env)
                ns (proj₂ (peelLay lays)) (just gs) tm = refl

------------------------------------------------------------------------
-- `CtxWf`, `EnvLayWf`, and `inferLay-live`.
------------------------------------------------------------------------

EnvLayWf : CheckEnv → Set
EnvLayWf = All (λ (_ , l , _) → (l ≡ erasedL) ⊎ (liveLayOk l ≡ true))

record CtxWf (ctx : CheckCtx) : Set where
  constructor mkCtxWf
  field
    cwBook : bookWf (CheckCtx.book ctx) ≡ true
    cwFuns : All (λ f → liveLayOk (Fun.ret f) ≡ true) (CheckCtx.funs ctx)

private
  checkProg⇒ctxWf : ∀ book prog → checkProg book prog ≡ true → CtxWf (mkCtx prog book)
  checkProg⇒ctxWf book prog okP =
    mkCtxWf (∧-elim1 (bookWf book) _ okP) (go prog (∧-elim2 (bookWf book) _ okP))
    where
    go : ∀ fs → allBool (checkFun (mkCtx prog book)) fs ≡ true →
         All (λ f → liveLayOk (Fun.ret f) ≡ true) fs
    go []       _  = all[]
    go (f ∷ fs) eq =
      let okF = ∧-elim1 (checkFun (mkCtx prog book) f) _ eq
          r1  = ∧-elim2 (paramsWf (Fun.params f)) _ okF
      in ∧-elim1 (liveLayOk (Fun.ret f)) _ r1 ∷ₐ
         go fs (∧-elim2 (checkFun (mkCtx prog book) f) _ eq)

  resolve-retLive : ∀ fs nm {callee} →
                    All (λ f → liveLayOk (Fun.ret f) ≡ true) fs →
                    resolve fs nm ≡ just callee →
                    liveLayOk (Fun.ret callee) ≡ true
  resolve-retLive (f ∷ fs) nm (okF ∷ₐ rest) eq with resolve fs nm in eqR
  ... | just _  = resolve-retLive fs nm rest (trans eqR eq)
  ... | nothing with nm ≟ Fun.fname f | eq
  ...   | yes _ | refl = okF
  ...   | no  _ | ()

  lookupEnv-wf : ∀ {env x l g} → EnvLayWf env →
                 lookupEnv env x ≡ just (l , g) →
                 (l ≡ erasedL) ⊎ (liveLayOk l ≡ true)
  lookupEnv-wf {env = (y , _ , _) ∷ _} {x = x} (wf₁ ∷ₐ rest) eq with x ≟ y
  ... | yes _ = subst (λ lg → (proj₁ lg ≡ erasedL) ⊎ (liveLayOk (proj₁ lg) ≡ true))
                      (just-injective eq) wf₁
  ... | no  _ = lookupEnv-wf rest eq

  wrdResultLay-live : ∀ lay op → liveLayOk lay ≡ true → liveLayOk (wrdResultLay lay op) ≡ true
  wrdResultLay-live lay (wty _)    eq = eq
  wrdResultLay-live lay (wlit _ _) eq = eq
  wrdResultLay-live lay (wof _)    eq = eq
  wrdResultLay-live _   wton       _  = refl
  wrdResultLay-live lay wadd       eq = eq
  wrdResultLay-live lay wsub       eq = eq
  wrdResultLay-live lay wmul       eq = eq
  wrdResultLay-live lay wcadd      eq = eq
  wrdResultLay-live lay wcsub      eq = eq
  wrdResultLay-live lay wcmul      eq = eq
  wrdResultLay-live lay wdiv       eq = eq
  wrdResultLay-live lay wrem       eq = eq
  wrdResultLay-live _   weq        _  = refl
  wrdResultLay-live _   wlt        _  = refl
  wrdResultLay-live _   wle        _  = refl
  wrdResultLay-live lay wand       eq = eq
  wrdResultLay-live lay wor        eq = eq
  wrdResultLay-live lay wxor       eq = eq
  wrdResultLay-live lay wnot       eq = eq
  wrdResultLay-live lay wshl       eq = eq
  wrdResultLay-live lay wshr       eq = eq
  wrdResultLay-live lay (wcast _)  eq = eq
  wrdResultLay-live lay wbool      eq = eq
  wrdResultLay-live _   wtrue      _  = refl
  wrdResultLay-live _   wfalse     _  = refl
  wrdResultLay-live lay wopt       eq = eq
  wrdResultLay-live lay (woptk _)  eq = eq
  wrdResultLay-live lay wsome      eq = eq
  wrdResultLay-live _   wnone      _  = refl
  wrdResultLay-live lay wlink      eq = eq
  wrdResultLay-live lay wlaw       eq = eq

  pairLayouts-live : ∀ l → liveLayOk l ≡ true →
                     liveLayOk (proj₁ (pairLayouts l)) ≡ true ×
                     liveLayOk (proj₂ (pairLayouts l)) ≡ true
  pairLayouts-live (pairL a b) eq = ∧-elim1 (liveLayOk a) _ eq , ∧-elim2 (liveLayOk a) _ eq
  pairLayouts-live natL        _  = refl , refl
  pairLayouts-live unitL       _  = refl , refl
  pairLayouts-live opaqueL     _  = refl , refl
  pairLayouts-live erasedL     ()
  pairLayouts-live (streamL _) _  = refl , refl
  pairLayouts-live (dataL _)   _  = refl , refl
  pairLayouts-live u8L         _  = refl , refl
  pairLayouts-live u32L        _  = refl , refl
  pairLayouts-live u64L        _  = refl , refl
  pairLayouts-live i64L        _  = refl , refl
  pairLayouts-live wboolL      _  = refl , refl
  pairLayouts-live (optL _)    _  = refl , refl

  unconsLayout-live : ∀ l → liveLayOk l ≡ true → liveLayOk (unconsLayout l) ≡ true
  unconsLayout-live (streamL a) eq = ∧-intro eq eq
  unconsLayout-live natL        _  = refl
  unconsLayout-live unitL       _  = refl
  unconsLayout-live opaqueL     _  = refl
  unconsLayout-live erasedL     ()
  unconsLayout-live (pairL _ _) _  = refl
  unconsLayout-live (dataL _)   _  = refl
  unconsLayout-live u8L         _  = refl
  unconsLayout-live u32L        _  = refl
  unconsLayout-live u64L        _  = refl
  unconsLayout-live i64L        _  = refl
  unconsLayout-live wboolL      _  = refl
  unconsLayout-live (optL _)    _  = refl

  padOpaque-live : ∀ ls ns → All (λ l → liveLayOk l ≡ true) ls →
                   All (λ l → liveLayOk l ≡ true) (padOpaque ls ns)
  padOpaque-live _        []       _             = all[]
  padOpaque-live []       (_ ∷ ns) _             = refl ∷ₐ padOpaque-live [] ns all[]
  padOpaque-live (_ ∷ ls) (_ ∷ ns) (ok₁ ∷ₐ rest) = ok₁ ∷ₐ padOpaque-live ls ns rest

  mapOpaque-live : ∀ (ns : List String) → All (λ l → liveLayOk l ≡ true) (map (λ _ → opaqueL) ns)
  mapOpaque-live []       = all[]
  mapOpaque-live (_ ∷ ns) = refl ∷ₐ mapOpaque-live ns

  ctorWf′ : IRCtor → Bool
  ctorWf′ c = allBool (λ f → liveLayOk (proj₁ f)) (IRCtor.fields c)

  dataWf′ : IRData → Bool
  dataWf′ d = allBool ctorWf′ (IRData.ctors d)

  lookupIRData-wf : ∀ db d {decl} →
                    allBool dataWf′ db ≡ true →
                    lookupIRData db d ≡ just decl →
                    dataWf′ decl ≡ true
  lookupIRData-wf (d₁ ∷ rest) d eqWf eqLk with IRData.dname d₁ ≟ d | eqLk
  ... | yes _ | refl = ∧-elim1 (dataWf′ d₁) _ eqWf
  ... | no  _ | eq′  = lookupIRData-wf rest d (∧-elim2 (dataWf′ d₁) _ eqWf) eq′

  lookupIRCtor-wf : ∀ cs c {ctor} →
                    allBool ctorWf′ cs ≡ true →
                    lookupIRCtor cs c ≡ just ctor →
                    ctorWf′ ctor ≡ true
  lookupIRCtor-wf (c₁ ∷ rest) c eqWf eqLk with IRCtor.cname c₁ ≟ c | eqLk
  ... | yes _ | refl = ∧-elim1 (ctorWf′ c₁) _ eqWf
  ... | no  _ | eq′  = lookupIRCtor-wf rest c (∧-elim2 (ctorWf′ c₁) _ eqWf) eq′

  ctorFields-live : ∀ db d tag {fs} →
                    allBool dataWf′ db ≡ true →
                    ctorFields (just db) d tag ≡ just fs →
                    All (λ l → liveLayOk l ≡ true) (map proj₁ fs)
  ctorFields-live db d tag eqB eqCf with lookupIRData db d in eqD | eqCf
  ... | nothing   | ()
  ... | just decl | eqCf₁ with lookupIRCtor (IRData.ctors decl) tag in eqC | eqCf₁
  ...   | nothing   | ()
  ...   | just ctor | refl =
    go (IRCtor.fields ctor)
       (lookupIRCtor-wf (IRData.ctors decl) tag (lookupIRData-wf db d eqB eqD) eqC)
    where
    go : ∀ flds → allBool (λ fg → liveLayOk (proj₁ fg)) flds ≡ true →
         All (λ l → liveLayOk l ≡ true) (map proj₁ flds)
    go []              _  = all[]
    go ((fl , _) ∷ rs) eq = ∧-elim1 (liveLayOk fl) _ eq ∷ₐ go rs (∧-elim2 (liveLayOk fl) _ eq)

  armFieldLays-live : ∀ book sl tag ns → bookWf book ≡ true → liveLayOk sl ≡ true →
                      All (λ l → liveLayOk l ≡ true) (armFieldLays book sl tag ns)
  armFieldLays-live _ natL tag ns _ _ with tag ≟ "suc"
  ... | yes _ = padOpaque-live (natL ∷ []) ns (refl ∷ₐ all[])
  ... | no  _ = mapOpaque-live ns
  armFieldLays-live _ (optL pay) tag ns _ eqPay with tag ≟ "wsome"
  ... | yes _ = padOpaque-live (pay ∷ []) ns (eqPay ∷ₐ all[])
  ... | no  _ = mapOpaque-live ns
  armFieldLays-live nothing (dataL _) _ ns _ _ = mapOpaque-live ns
  armFieldLays-live (just db) (dataL d) tag ns eqB _ with ctorFields (just db) d tag in eqCf
  ... | just fs = padOpaque-live (map proj₁ fs) ns (ctorFields-live db d tag eqB eqCf)
  ... | nothing = mapOpaque-live ns
  armFieldLays-live _ unitL       _ ns _ _  = mapOpaque-live ns
  armFieldLays-live _ opaqueL     _ ns _ _  = mapOpaque-live ns
  armFieldLays-live _ erasedL     _ _  _ ()
  armFieldLays-live _ (pairL _ _) _ ns _ _  = mapOpaque-live ns
  armFieldLays-live _ (streamL _) _ ns _ _  = mapOpaque-live ns
  armFieldLays-live _ u8L         _ ns _ _  = mapOpaque-live ns
  armFieldLays-live _ u32L        _ ns _ _  = mapOpaque-live ns
  armFieldLays-live _ u64L        _ ns _ _  = mapOpaque-live ns
  armFieldLays-live _ i64L        _ ns _ _  = mapOpaque-live ns
  armFieldLays-live _ wboolL      _ ns _ _  = mapOpaque-live ns

  pushArmEnv-wf : ∀ env ns lays mgs →
                  EnvLayWf env → All (λ l → liveLayOk l ≡ true) lays →
                  EnvLayWf (pushArmEnv env ns lays mgs)
  pushArmEnv-wf env []       _        _   wf _              = wf
  pushArmEnv-wf env (n ∷ ns) []       nothing wf _          =
    pushArmEnv-wf ((n , opaqueL , reuseG) ∷ env) ns [] nothing (inj₂ refl ∷ₐ wf) all[]
  pushArmEnv-wf env (n ∷ ns) (l ∷ ls) nothing wf (ok ∷ₐ rs) =
    pushArmEnv-wf ((n , l , reuseG) ∷ env) ns ls nothing (inj₂ ok ∷ₐ wf) rs
  pushArmEnv-wf env (n ∷ ns) []       (just []) wf _          =
    pushArmEnv-wf ((n , opaqueL , reuseG) ∷ env) ns [] (just []) (inj₂ refl ∷ₐ wf) all[]
  pushArmEnv-wf env (n ∷ ns) (l ∷ ls) (just []) wf (ok ∷ₐ rs) =
    pushArmEnv-wf ((n , l , reuseG) ∷ env) ns ls (just []) (inj₂ ok ∷ₐ wf) rs
  pushArmEnv-wf env (n ∷ ns) []       (just (g ∷ gs)) wf _          =
    pushArmEnv-wf ((n , opaqueL , g) ∷ env) ns [] (just gs) (inj₂ refl ∷ₐ wf) all[]
  pushArmEnv-wf env (n ∷ ns) (l ∷ ls) (just (g ∷ gs)) wf (ok ∷ₐ rs) =
    pushArmEnv-wf ((n , l , g) ∷ env) ns ls (just gs) (inj₂ ok ∷ₐ wf) rs

  sameEnvLays-bind-push : ∀ {e₁ e₂} ns lays mgs → SameEnvLays e₁ e₂ →
                          SameEnvLays (bindLayEnv ns lays e₁) (pushArmEnv e₂ ns lays mgs)
  sameEnvLays-bind-push []       _        _               sel = sel
  sameEnvLays-bind-push (n ∷ ns) []       nothing         sel =
    sameEnvLays-bind-push ns [] nothing (sameEnvLays-push n opaqueL reuseG reuseG sel)
  sameEnvLays-bind-push (n ∷ ns) (l ∷ ls) nothing         sel =
    sameEnvLays-bind-push ns ls nothing (sameEnvLays-push n l reuseG reuseG sel)
  sameEnvLays-bind-push (n ∷ ns) []       (just [])       sel =
    sameEnvLays-bind-push ns [] (just []) (sameEnvLays-push n opaqueL reuseG reuseG sel)
  sameEnvLays-bind-push (n ∷ ns) (l ∷ ls) (just [])       sel =
    sameEnvLays-bind-push ns ls (just []) (sameEnvLays-push n l reuseG reuseG sel)
  sameEnvLays-bind-push (n ∷ ns) []       (just (g ∷ gs)) sel =
    sameEnvLays-bind-push ns [] (just gs) (sameEnvLays-push n opaqueL reuseG g sel)
  sameEnvLays-bind-push (n ∷ ns) (l ∷ ls) (just (g ∷ gs)) sel =
    sameEnvLays-bind-push ns ls (just gs) (sameEnvLays-push n l reuseG g sel)

  checkArmBinders⇒tmOk : ∀ ctx env ns lays mgs tm →
                         proj₂ (checkArmBinders ctx env ns lays mgs tm) ≡ true →
                         proj₂ (checkTm ctx (pushArmEnv env ns lays mgs) tm) ≡ true
  checkArmBinders⇒tmOk _   _   []       _    _               _  ok = ok
  checkArmBinders⇒tmOk ctx env (n ∷ ns) lays nothing         tm ok =
    checkArmBinders⇒tmOk ctx ((n , proj₁ (peelLay lays) , reuseG) ∷ env) ns (proj₂ (peelLay lays)) nothing tm ok
  checkArmBinders⇒tmOk ctx env (n ∷ ns) lays (just [])       tm ok =
    checkArmBinders⇒tmOk ctx ((n , proj₁ (peelLay lays) , reuseG) ∷ env) ns (proj₂ (peelLay lays)) (just []) tm ok
  checkArmBinders⇒tmOk ctx env (n ∷ ns) lays (just (g ∷ gs)) tm ok =
    let l , ls = peelLay lays
    in checkArmBinders⇒tmOk ctx ((n , l , g) ∷ env) ns ls (just gs) tm
         (∧-elim1 (proj₂ (checkArmBinders ctx ((n , l , g) ∷ env) ns ls (just gs) tm)) _ ok)

  liveFromWf : ∀ l → l ≢ erasedL → (l ≡ erasedL) ⊎ (liveLayOk l ≡ true) → liveLayOk l ≡ true
  liveFromWf _ neq (inj₁ eq)  = ⊥-elim (neq eq)
  liveFromWf _ _   (inj₂ okL) = okL

  inferLay-live : ∀ ctx env t → CtxWf ctx → EnvLayWf env →
                  proj₂ (checkTm ctx env t) ≡ true →
                  liveLayOk (inferLay ctx env t) ≡ true
  inferLay-live _ env (Var x) _ wf ok with lookupEnv env x in eqL | ok
  ... | nothing            | ()
  ... | just (erasedL , _) | ()
  ... | just (natL       , _) | _ = refl
  ... | just (unitL      , _) | _ = refl
  ... | just (opaqueL    , _) | _ = refl
  ... | just (pairL a b  , _) | _ = liveFromWf (pairL a b) (λ ()) (lookupEnv-wf wf eqL)
  ... | just (streamL a  , _) | _ = liveFromWf (streamL a) (λ ()) (lookupEnv-wf wf eqL)
  ... | just (dataL _    , _) | _ = refl
  ... | just (u8L        , _) | _ = refl
  ... | just (u32L       , _) | _ = refl
  ... | just (u64L       , _) | _ = refl
  ... | just (i64L       , _) | _ = refl
  ... | just (wboolL     , _) | _ = refl
  ... | just (optL a     , _) | _ = liveFromWf (optL a) (λ ()) (lookupEnv-wf wf eqL)
  inferLay-live _   _   Ze      _   _  _  = refl
  inferLay-live _   _   (Su _)  _   _  _  = refl
  inferLay-live _   _   Tt      _   _  _  = refl
  inferLay-live _   _   Abort   _   _  _  = refl
  inferLay-live ctx env (Pair a b) cwf wf ok =
    ∧-intro (inferLay-live ctx env a cwf wf (∧-elim1 (proj₂ (checkTm ctx env a)) _ ok))
            (inferLay-live ctx env b cwf wf (∧-elim2 (proj₂ (checkTm ctx env a)) _ ok))
  inferLay-live ctx env (Call nm args) (mkCtxWf _ funsWf) _ ok =
    let tgOk = ∧-elim2 (proj₂ (checkSeq ctx env args)) _ ok
    in step (resolve (CheckCtx.funs ctx) nm) refl tgOk
    where
    step : ∀ mf → resolve (CheckCtx.funs ctx) nm ≡ mf →
           callTargetOk ctx env args mf ≡ true →
           liveLayOk (inferLay ctx env (Call nm args)) ≡ true
    step nothing       _    ()
    step (just callee) eqR  _  rewrite eqR = resolve-retLive (CheckCtx.funs ctx) nm funsWf eqR
  inferLay-live _   _   (Con _ _ _) _   _  _  = refl
  inferLay-live _   env (Wrd lay op ts) _ _ ok =
    wrdResultLay-live lay op (∧-elim1 (liveLayOk lay) _ ok)
  inferLay-live ctx env (Let x lay g val body) cwf wf ok with isErasedLay lay
  ... | yes refl =
    let r1  = ∧-elim2 (isZe? val) _ ok
        bok = ∧-elim1 (proj₂ (checkTm ctx ((x , erasedL , g) ∷ env) body)) _ r1
        sel = sameEnvLays-push x erasedL reuseG g (sameEnvLays-refl env)
    in subst (λ l → liveLayOk l ≡ true) (sym (inferLay-sameLays ctx body sel))
             (inferLay-live ctx ((x , erasedL , g) ∷ env) body cwf (inj₁ refl ∷ₐ wf) bok)
  ... | no lay≢
        rewrite checkTm-live-unfold ctx env x lay g val body lay≢ =
    let liveL = ∧-elim1 (liveLayOk lay) _ ok
        r1    = ∧-elim2 (liveLayOk lay) _ ok
        r2    = ∧-elim2 (proj₂ (checkTm ctx env val)) _ r1
        r3    = ∧-elim2 (layoutAgree (inferLay ctx env val) lay) _ r2
        r4    = ∧-elim2 (reuseCaptureOk g val env lay) _ r3
        bok   = ∧-elim1 (proj₂ (checkTm ctx ((x , lay , g) ∷ env) body)) _ r4
        sel   = sameEnvLays-push x lay reuseG g (sameEnvLays-refl env)
    in subst (λ l → liveLayOk l ≡ true) (sym (inferLay-sameLays ctx body sel))
             (inferLay-live ctx ((x , lay , g) ∷ env) body cwf (inj₂ liveL ∷ₐ wf) bok)
  inferLay-live ctx env (Letp a b e body) cwf wf ok =
    let eok     = ∧-elim1 (proj₂ (checkTm ctx env e)) _ ok
        r1      = ∧-elim2 (proj₂ (checkTm ctx env e)) _ ok
        la , lb = pairLayouts (inferLay ctx env e)
        env′    = (b , lb , affineG) ∷ (a , la , affineG) ∷ env
        bok     = ∧-elim1 (proj₂ (checkTm ctx env′ body)) _ r1
        laOk , lbOk = pairLayouts-live (inferLay ctx env e) (inferLay-live ctx env e cwf wf eok)
        sel     = sameEnvLays-push b lb reuseG affineG
                    (sameEnvLays-push a la reuseG affineG (sameEnvLays-refl env))
    in subst (λ l → liveLayOk l ≡ true) (sym (inferLay-sameLays ctx body sel))
             (inferLay-live ctx env′ body cwf (inj₂ lbOk ∷ₐ inj₂ laOk ∷ₐ wf) bok)
  inferLay-live ctx env (Uncons e) cwf wf ok =
    unconsLayout-live (inferLay ctx env e) (inferLay-live ctx env e cwf wf ok)
  inferLay-live ctx env (Stream seed caps _) cwf wf ok =
    let r1  = ∧-elim2 (proj₂ (checkCaps ctx env caps)) _ ok
        sok = ∧-elim1 (proj₂ (checkTm ctx env seed)) _ r1
    in inferLay-live ctx env seed cwf wf sok
  inferLay-live _   _   (Match _ []) _ _ _ = refl
  inferLay-live ctx env (Match s (arm tg ns tm ∷ as)) cwf@(mkCtxWf bWf _) wf ok =
    let sok  = ∧-elim1 (proj₂ (checkTm ctx env s)) _ ok
        r1   = ∧-elim2 (proj₂ (checkTm ctx env s)) _ ok
        sl   = inferLay ctx env s
        aok  = ∧-elim1 (proj₂ (checkArmsTop ctx env s sl (arm tg ns tm ∷ as))) _ r1
        o1   = ∧-elim1 (proj₂ (checkOneArm ctx env s sl (arm tg ns tm))) _ aok
        bdOk = ∧-elim2 (armArityOk (CheckCtx.book ctx) sl tg ns) _ o1
        lays = armFieldLays (CheckCtx.book ctx) sl tg ns
        mgs  = armFieldGrades (CheckCtx.book ctx) env s sl tg
        slOk = inferLay-live ctx env s cwf wf sok
        lsOk = armFieldLays-live (CheckCtx.book ctx) sl tg ns bWf slOk
        tmOk = checkArmBinders⇒tmOk ctx env ns lays mgs tm bdOk
        sel  = sameEnvLays-bind-push ns lays mgs (sameEnvLays-refl env)
    in subst (λ l → liveLayOk l ≡ true) (sym (inferLay-sameLays ctx tm sel))
             (inferLay-live ctx (pushArmEnv env ns lays mgs) tm cwf
                (pushArmEnv-wf env ns lays mgs wf lsOk) tmOk)

------------------------------------------------------------------------
-- 3b.2. `RenWf`, `CEnvRel`, `hasVar-anfT-out`, `inferLay-anfT`, and
--       `noFloatedRestricted` / `reuseCaptureOk` preservation.
------------------------------------------------------------------------

record RenWf (n : ℕ) (ren : Ren) : Set where
  constructor mkRenWf
  field
    rwBelow : ∀ y → (renVar ren y ≡ unboundSym) ⊎ Σ ℕ (λ j → (j < n) × (renVar ren y ≡ aName j))
    rwInj   : ∀ y₁ y₂ j → renVar ren y₁ ≡ aName j → renVar ren y₂ ≡ aName j → y₁ ≡ y₂

record CEnvRel (n : ℕ) (cenv : CheckEnv) (ren : Ren) (cenv′ : CheckEnv) : Set where
  constructor mkCer
  field
    cerRen  : RenWf n ren
    cerUnb  : lookupEnv cenv′ unboundSym ≡ nothing
    cerLook : ∀ x →
              (lookupEnv cenv x ≡ nothing × renVar ren x ≡ unboundSym) ⊎
              Σ (Layout × IRGrade) (λ lg →
                Σ ℕ (λ j →
                  (j < n) ×
                  (lookupEnv cenv x ≡ just lg) ×
                  (renVar ren x ≡ aName j) ×
                  (lookupEnv cenv′ (aName j) ≡ just lg)))

private
  <⇒≢ : ∀ {a b} → a < b → a ≢ b
  <⇒≢ a<b refl = <-irrefl refl a<b

  lookupEnv-hit′ : ∀ x l g env → lookupEnv ((x , l , g) ∷ env) x ≡ just (l , g)
  lookupEnv-hit′ x _ _ _ with x ≟ x
  ... | yes _ = refl
  ... | no ¬p = ⊥-elim (¬p refl)

  lookupEnv-skip′ : ∀ x y l g env → x ≢ y → lookupEnv ((y , l , g) ∷ env) x ≡ lookupEnv env x
  lookupEnv-skip′ x y _ _ _ neq with x ≟ y
  ... | yes eq = ⊥-elim (neq eq)
  ... | no  _  = refl

  renWf-empty : ∀ n → RenWf n []
  renWf-empty _ = mkRenWf
    (λ _ → inj₁ refl)
    (λ _ _ j eq₁ _ → ⊥-elim (unbound≢aName {j} eq₁))

  renWf-weaken : ∀ {n₁ n₂ ren} → n₁ ≤ n₂ → RenWf n₁ ren → RenWf n₂ ren
  renWf-weaken {n₁} {n₂} {ren} le (mkRenWf bw inj) = mkRenWf
    (λ y → step (bw y))
    inj
    where
    step : ∀ {y} → (renVar ren y ≡ unboundSym) ⊎ Σ ℕ (λ j → (j < n₁) × (renVar ren y ≡ aName j)) →
           (renVar ren y ≡ unboundSym) ⊎ Σ ℕ (λ j → (j < n₂) × (renVar ren y ≡ aName j))
    step (inj₁ eq)            = inj₁ eq
    step (inj₂ (j , j<n , e)) = inj₂ (j , ≤-trans j<n le , e)

  renWf-notAt : ∀ {n ren m} → RenWf n ren → n ≤ m → ∀ y → renVar ren y ≢ aName m
  renWf-notAt {m = m} (mkRenWf bw _) n≤m y eq with bw y
  ... | inj₁ eqU = unbound≢aName {m} (trans (sym eqU) eq)
  ... | inj₂ (j , j<n , eqJ) =
    <-irrefl (aName-inj (trans (sym eqJ) eq)) (≤-trans j<n n≤m)

  renWf-push : ∀ {n ren} x → RenWf n ren → RenWf (suc n) ((x , n) ∷ ren)
  renWf-push {n} {ren} x rw@(mkRenWf bw inj) = mkRenWf stepBw stepInj
    where
    stepBw : ∀ y → (renVar ((x , n) ∷ ren) y ≡ unboundSym) ⊎
                   Σ ℕ (λ j → (j < suc n) × (renVar ((x , n) ∷ ren) y ≡ aName j))
    stepBw y with y ≟ x
    ... | yes _ = inj₂ (n , n<1+n n , refl)
    ... | no  _ with bw y
    ...   | inj₁ eqU            = inj₁ eqU
    ...   | inj₂ (j , j<n , ej) = inj₂ (j , m≤n⇒m≤1+n j<n , ej)

    stepInj : ∀ y₁ y₂ j →
              renVar ((x , n) ∷ ren) y₁ ≡ aName j →
              renVar ((x , n) ∷ ren) y₂ ≡ aName j →
              y₁ ≡ y₂
    stepInj y₁ y₂ j eq₁ eq₂ with y₁ ≟ x | y₂ ≟ x
    ... | yes p₁ | yes p₂ = trans p₁ (sym p₂)
    ... | yes _  | no  _  =
      let n≡j = aName-inj {n} {j} eq₁
      in ⊥-elim (renWf-notAt rw ≤-refl y₂ (trans eq₂ (cong aName (sym n≡j))))
    ... | no  _  | yes _  =
      let n≡j = aName-inj {n} {j} eq₂
      in ⊥-elim (renWf-notAt rw ≤-refl y₁ (trans eq₁ (cong aName (sym n≡j))))
    ... | no  _  | no  _  = inj y₁ y₂ j eq₁ eq₂

  cenvRel-empty : CEnvRel 0 [] [] []
  cenvRel-empty = mkCer (renWf-empty 0) refl (λ _ → inj₁ (refl , refl))

  cenvRel-weaken : ∀ {n₁ n₂ cenv ren cenv′} → n₁ ≤ n₂ →
                   CEnvRel n₁ cenv ren cenv′ → CEnvRel n₂ cenv ren cenv′
  cenvRel-weaken {n₁} {n₂} {cenv} {ren} {cenv′} le (mkCer rw unb lk) = mkCer
    (renWf-weaken le rw)
    unb
    step
    where
    step : ∀ x →
           (lookupEnv cenv x ≡ nothing × renVar ren x ≡ unboundSym) ⊎
           Σ (Layout × IRGrade) (λ lg → Σ ℕ (λ j → (j < n₂) ×
             (lookupEnv cenv x ≡ just lg) × (renVar ren x ≡ aName j) × (lookupEnv cenv′ (aName j) ≡ just lg)))
    step x with lk x
    ... | inj₁ p = inj₁ p
    ... | inj₂ (lg , j , j<n₁ , e₁ , e₂ , e₃) =
      inj₂ (lg , j , ≤-trans j<n₁ le , e₁ , e₂ , e₃)

  -- Target-only push `(aName k , l , g)` where `n ≤ k` (keeping `n` unchanged).
  cenvRel-pushTarget : ∀ {n k cenv ren cenv′} l g →
                       n ≤ k →
                       CEnvRel n cenv ren cenv′ →
                       CEnvRel n cenv ren ((aName k , l , g) ∷ cenv′)
  cenvRel-pushTarget {n} {k} {cenv} {ren} {cenv′} l g n≤k (mkCer rw unb lk) = mkCer
    rw
    (trans (lookupEnv-skip′ unboundSym (aName k) l g cenv′ (unbound≢aName {k})) unb)
    stepLk
    where
    stepLk : ∀ x →
             (lookupEnv cenv x ≡ nothing × renVar ren x ≡ unboundSym) ⊎
             Σ (Layout × IRGrade) (λ lg → Σ ℕ (λ j → (j < n) ×
               (lookupEnv cenv x ≡ just lg) × (renVar ren x ≡ aName j) × (lookupEnv ((aName k , l , g) ∷ cenv′) (aName j) ≡ just lg)))
    stepLk x with lk x
    ... | inj₁ p = inj₁ p
    ... | inj₂ (lg , j , j<n , e₁ , e₂ , e₃) =
      let j<k = ≤-trans j<n n≤k
          j≢k = λ eq → <⇒≢ j<k (aName-inj eq)
      in inj₂ (lg , j , j<n , e₁ , e₂ ,
               trans (lookupEnv-skip′ (aName j) (aName k) l g cenv′ j≢k) e₃)

  -- Source + target push `(x , l , g)` / `(x , n)` / `(aName n , l , g)`.
  cenvRel-pushBoth : ∀ {n cenv ren cenv′} x l g →
                     CEnvRel n cenv ren cenv′ →
                     CEnvRel (suc n) ((x , l , g) ∷ cenv) ((x , n) ∷ ren) ((aName n , l , g) ∷ cenv′)
  cenvRel-pushBoth {n} {cenv} {ren} {cenv′} x l g (mkCer rw unb lk) = mkCer
    (renWf-push x rw)
    (trans (lookupEnv-skip′ unboundSym (aName n) l g cenv′ (unbound≢aName {n})) unb)
    stepLk
    where
    stepLk : ∀ y →
             (lookupEnv ((x , l , g) ∷ cenv) y ≡ nothing × renVar ((x , n) ∷ ren) y ≡ unboundSym) ⊎
             Σ (Layout × IRGrade) (λ lg → Σ ℕ (λ j → (j < suc n) ×
               (lookupEnv ((x , l , g) ∷ cenv) y ≡ just lg) ×
               (renVar ((x , n) ∷ ren) y ≡ aName j) ×
               (lookupEnv ((aName n , l , g) ∷ cenv′) (aName j) ≡ just lg)))
    stepLk y with y ≟ x
    ... | yes _ =
      inj₂ ((l , g) , n , n<1+n n , refl , refl , lookupEnv-hit′ (aName n) l g cenv′)
    ... | no _ with lk y
    ...   | inj₁ (eC , eR) = inj₁ (eC , eR)
    ...   | inj₂ (lg , j , j<n , eC , eR , eC′) =
      let j≢n = λ eq → <⇒≢ j<n (aName-inj eq)
      in inj₂ (lg , j , m≤n⇒m≤1+n j<n , eC , eR ,
               trans (lookupEnv-skip′ (aName j) (aName n) l g cenv′ j≢n) eC′)

  -- Target-only spine extension along `tailComp`.
  cenvRel-tailComp : ∀ {lo hi cenv ren cenv′ rhs} ctx →
                     lo ≤ hi →
                     SpineRange lo hi rhs →
                     CEnvRel lo cenv ren cenv′ →
                     CEnvRel hi cenv ren (proj₁ (tailComp ctx cenv′ rhs))
  cenvRel-tailComp {cenv′ = cenv′} ctx lo≤hi (srBase nl) cer
    rewrite tailComp-base ctx cenv′ nl = cenvRel-weaken lo≤hi cer
  cenvRel-tailComp ctx lo≤hi (srErased {j} {g} lo≤j _ srR) cer =
    cenvRel-tailComp ctx lo≤hi srR (cenvRel-pushTarget erasedL g lo≤j cer)
  cenvRel-tailComp {cenv′ = cenv′} ctx lo≤hi (srLet {j} {ly} {gy} {vy} {v2} ly≢ lo≤j _ srR) cer
    rewrite tailComp-live ctx cenv′ (aName j) gy vy v2 ly≢ =
    cenvRel-tailComp ctx lo≤hi srR (cenvRel-pushTarget ly gy lo≤j cer)
  cenvRel-tailComp {cenv′ = cenv′} ctx lo≤hi (srLetp {ja} {jb} {e} lo≤a _ lo≤b _ srR) cer =
    let la , lb = pairLayouts (inferLay ctx cenv′ e)
    in cenvRel-tailComp ctx lo≤hi srR
         (cenvRel-pushTarget lb affineG lo≤b (cenvRel-pushTarget la affineG lo≤a cer))

  cenvRel-anfParams : ∀ {n cenv ren cenv′} ps →
                      CEnvRel n cenv ren cenv′ →
                      let ren′ , ps′ , n′ = anfParams ren n ps
                      in CEnvRel n′ (pushParams cenv ps) ren′ (pushParams cenv′ ps′)
  cenvRel-anfParams []               cer = cer
  cenvRel-anfParams ((x , l , g) ∷ ps) cer =
    cenvRel-anfParams ps (cenvRel-pushBoth x l g cer)

  cenvRel-pushArm : ∀ {n cenv ren cenv′} ns lays mgs →
                    CEnvRel n cenv ren cenv′ →
                    let ren′ , ns′ , n₁ = bindRenList ren n ns
                    in CEnvRel n₁ (pushArmEnv cenv ns lays mgs) ren′ (pushArmEnv cenv′ ns′ lays mgs)
  cenvRel-pushArm []       _    _               cer = cer
  cenvRel-pushArm (x ∷ ns) lays nothing         cer =
    cenvRel-pushArm ns (proj₂ (peelLay lays)) nothing
      (cenvRel-pushBoth x (proj₁ (peelLay lays)) reuseG cer)
  cenvRel-pushArm (x ∷ ns) lays (just [])       cer =
    cenvRel-pushArm ns (proj₂ (peelLay lays)) (just [])
      (cenvRel-pushBoth x (proj₁ (peelLay lays)) reuseG cer)
  cenvRel-pushArm (x ∷ ns) lays (just (g ∷ gs)) cer =
    cenvRel-pushArm ns (proj₂ (peelLay lays)) (just gs)
      (cenvRel-pushBoth x (proj₁ (peelLay lays)) g cer)

  tailComp-envWf : ∀ {lo hi rhs} ctx {cenv′} →
                   CtxWf ctx → EnvLayWf cenv′ →
                   SpineRange lo hi rhs →
                   proj₂ (checkTm ctx cenv′ rhs) ≡ true →
                   EnvLayWf (proj₁ (tailComp ctx cenv′ rhs)) ×
                   (proj₂ (checkTm ctx (proj₁ (tailComp ctx cenv′ rhs))
                             (proj₂ (tailComp ctx cenv′ rhs))) ≡ true)
  tailComp-envWf ctx {cenv′} _ wf (srBase nl) ok
    rewrite tailComp-base ctx cenv′ nl = wf , ok
  tailComp-envWf ctx {cenv′} cwf wf (srErased {j} {g} {v2} _ _ srR) ok =
    let r1   = ∧-elim2 true _ ok
        v2Ok = ∧-elim1 (proj₂ (checkTm ctx ((aName j , erasedL , g) ∷ cenv′) v2)) _ r1
    in tailComp-envWf ctx cwf (inj₁ refl ∷ₐ wf) srR v2Ok
  tailComp-envWf ctx {cenv′} cwf wf (srLet {j} {ly} {gy} {vy} {v2} ly≢ _ _ srR) ok
    rewrite tailComp-live ctx cenv′ (aName j) gy vy v2 ly≢
          | checkTm-live-unfold ctx cenv′ (aName j) ly gy vy v2 ly≢ =
    let lyOk = ∧-elim1 (liveLayOk ly) _ ok
        r1   = ∧-elim2 (liveLayOk ly) _ ok
        r2   = ∧-elim2 (proj₂ (checkTm ctx cenv′ vy)) _ r1
        r3   = ∧-elim2 (layoutAgree (inferLay ctx cenv′ vy) ly) _ r2
        r4   = ∧-elim2 (reuseCaptureOk gy vy cenv′ ly) _ r3
        v2Ok = ∧-elim1 (proj₂ (checkTm ctx ((aName j , ly , gy) ∷ cenv′) v2)) _ r4
    in tailComp-envWf ctx cwf (inj₂ lyOk ∷ₐ wf) srR v2Ok
  tailComp-envWf ctx {cenv′} cwf wf (srLetp {ja} {jb} {e} {v2} _ _ _ _ srR) ok =
    let eOk      = ∧-elim1 (proj₂ (checkTm ctx cenv′ e)) _ ok
        r1       = ∧-elim2 (proj₂ (checkTm ctx cenv′ e)) _ ok
        la , lb  = pairLayouts (inferLay ctx cenv′ e)
        cenv₀    = (aName jb , lb , affineG) ∷ (aName ja , la , affineG) ∷ cenv′
        v2Ok     = ∧-elim1 (proj₂ (checkTm ctx cenv₀ v2)) _ r1
        laOk , lbOk = pairLayouts-live (inferLay ctx cenv′ e) (inferLay-live ctx cenv′ e cwf wf eOk)
    in tailComp-envWf ctx cwf (inj₂ lbOk ∷ₐ inj₂ laOk ∷ₐ wf) srR v2Ok

  ----------------------------------------------------------------------
  -- Freshness of `aName j` outside `ren` and `< n` (`hasVar-anfT-out`).
  ----------------------------------------------------------------------

  notInRen-push : ∀ {j} x n (ren : Ren) →
                  j < n → (∀ y → renVar ren y ≢ aName j) →
                  (∀ y → renVar ((x , n) ∷ ren) y ≢ aName j)
  notInRen-push {j} x n ren j<n out y with y ≟ x
  ... | yes _ = λ eq → <⇒≢ j<n (sym (aName-inj eq))
  ... | no  _ = out y

  notInRen-bindRenList : ∀ {j} ns n (ren : Ren) →
                         j < n → (∀ y → renVar ren y ≢ aName j) →
                         let ren′ , _ , n₁ = bindRenList ren n ns
                         in (j < n₁) × (∀ y → renVar ren′ y ≢ aName j)
  notInRen-bindRenList []       _ _   j<n out = j<n , out
  notInRen-bindRenList (x ∷ ns) n ren j<n out =
    notInRen-bindRenList ns (suc n) ((x , n) ∷ ren)
      (m≤n⇒m≤1+n j<n) (notInRen-push x n ren j<n out)

  TopNoVar : String → TOpItem → Set
  TopNoVar s (topReady _)        = s ≡ s
  TopNoVar s (topBind rhs _ _ _) = hasVar s rhs ≡ false

  hasVar-wrapTOps : ∀ s tops body →
                    All (TopNoVar s) tops →
                    hasVar s body ≡ false →
                    hasVar s (wrapTOps tops body) ≡ false
  hasVar-wrapTOps _ []                        _    all[]       eb = eb
  hasVar-wrapTOps s (topReady _       ∷ tops) body (_   ∷ₐ rs) eb =
    hasVar-wrapTOps s tops body rs eb
  hasVar-wrapTOps s (topBind rhs k l g ∷ tops) body (er ∷ₐ rs) eb =
    hasVar-flatLet s (aName k) (nonErased l) g rhs (wrapTOps tops body)
      er (hasVar-wrapTOps s tops body rs eb)

  allTops-++ : ∀ {P : TOpItem → Set} {xs ys} → All P xs → All P ys → All P (xs ++ ys)
  allTops-++ all[]       ay = ay
  allTops-++ (px ∷ₐ ax)  ay = px ∷ₐ allTops-++ ax ay

  ∨-intro-false : ∀ {a b} → a ≡ false → b ≡ false → (a ∨ b) ≡ false
  ∨-intro-false refl eb = eb

  hasVar-var-neq : ∀ {a s} → s ≢ a → hasVar a (Var s) ≡ false
  hasVar-var-neq {a} {s} neq with a ≟ s
  ... | yes eq = ⊥-elim (neq (sym eq))
  ... | no  _  = refl

  mutual
    hasVar-anfT-out : ∀ {j} ctx cenv′ ren n t →
                      j < n → (∀ y → renVar ren y ≢ aName j) →
                      hasVar (aName j) (proj₁ (anfT ctx cenv′ ren n t)) ≡ false
    hasVar-anfT-out _ _ ren _ (Var x) _ out = hasVar-var-neq (out x)
    hasVar-anfT-out _ _ _   _ Ze      _ _   = refl
    hasVar-anfT-out _ _ _   _ Tt      _ _   = refl
    hasVar-anfT-out _ _ _   _ Abort   _ _   = refl
    hasVar-anfT-out {j} ctx cenv′ ren n (Let x lay g v body) j<n out with isErasedLay lay
    ... | yes _ =
      hasVar-anfT-out ctx ((aName n , erasedL , g) ∷ cenv′) ((x , n) ∷ ren) (suc n) body
        (m≤n⇒m≤1+n j<n) (notInRen-push x n ren j<n out)
    ... | no _ =
      let v′ , n₁   = anfT ctx cenv′ ren n v
          cenv₁ , _ = tailComp ctx cenv′ v′
          n≤n₁      = proj₁ (anfT-range ctx cenv′ ren n v)
          j<n₁      = ≤-trans j<n n≤n₁
      in hasVar-flatLet (aName j) (aName n₁) lay g v′
           (proj₁ (anfT ctx ((aName n₁ , lay , g) ∷ cenv₁) ((x , n₁) ∷ ren) (suc n₁) body))
           (hasVar-anfT-out ctx cenv′ ren n v j<n out)
           (hasVar-anfT-out ctx ((aName n₁ , lay , g) ∷ cenv₁) ((x , n₁) ∷ ren) (suc n₁) body
              (m≤n⇒m≤1+n j<n₁) (notInRen-push x n₁ ren j<n₁ out))
    hasVar-anfT-out {j} ctx cenv′ ren n (Letp xa xb e body) j<n out =
      let item , ae , cenv₁ , n₁ = anfTOne scrutK ctx cenv′ ren n e
          la , lb = pairLayouts (inferLay ctx cenv₁ ae)
          cenv₂   = (aName (suc n₁) , lb , affineG) ∷ (aName n₁ , la , affineG) ∷ cenv₁
          j<n₁ , okIt , okAe = hasVar-anfTOne-out scrutK ctx cenv′ ren n e j<n out
          out₁    = notInRen-push xa n₁ ren j<n₁ out
          j<sn₁   = m≤n⇒m≤1+n j<n₁
          out₂    = notInRen-push xb (suc n₁) ((xa , n₁) ∷ ren) j<sn₁ out₁
          okBody  = hasVar-anfT-out ctx cenv₂ ((xb , suc n₁) ∷ (xa , n₁) ∷ ren) (suc (suc n₁)) body
                      (m≤n⇒m≤1+n j<sn₁) out₂
      in hasVar-wrapTOps (aName j) (item ∷ []) (Letp (aName n₁) (aName (suc n₁)) ae _)
           (okIt ∷ₐ all[]) (∨-intro-false okAe okBody)
    hasVar-anfT-out {j} ctx cenv′ ren n (Su t) j<n out =
      let _ , okIt , okAt = hasVar-anfTOne-out opK ctx cenv′ ren n t j<n out
      in hasVar-wrapTOps (aName j) _ _ (okIt ∷ₐ all[]) okAt
    hasVar-anfT-out {j} ctx cenv′ ren n (Uncons t) j<n out =
      let _ , okIt , okAt = hasVar-anfTOne-out opK ctx cenv′ ren n t j<n out
      in hasVar-wrapTOps (aName j) _ _ (okIt ∷ₐ all[]) okAt
    hasVar-anfT-out {j} ctx cenv′ ren n (Pair a b) j<n out =
      let _ , _ , cenv₁ , n₁ = anfTOne opK ctx cenv′ ren n a
          j<n₁ , okIt₁ , okAa = hasVar-anfTOne-out opK ctx cenv′ ren n a j<n out
          _    , okIt₂ , okAb = hasVar-anfTOne-out opK ctx cenv₁ ren n₁ b j<n₁ out
      in hasVar-wrapTOps (aName j) _ _ (okIt₁ ∷ₐ okIt₂ ∷ₐ all[]) (∨-intro-false okAa okAb)
    hasVar-anfT-out {j} ctx cenv′ ren n (Con _ _ ts) j<n out =
      let _ , okIts , okAts = hasVar-anfTList-out ctx cenv′ ren n ts j<n out
      in hasVar-wrapTOps (aName j) _ _ okIts okAts
    hasVar-anfT-out {j} ctx cenv′ ren n (Wrd _ _ ts) j<n out =
      let _ , okIts , okAts = hasVar-anfTList-out ctx cenv′ ren n ts j<n out
      in hasVar-wrapTOps (aName j) _ _ okIts okAts
    hasVar-anfT-out {j} ctx cenv′ ren n (Call _ ts) j<n out =
      let _ , okIts , okAts = hasVar-anfTList-out ctx cenv′ ren n ts j<n out
      in hasVar-wrapTOps (aName j) _ _ okIts okAts
    hasVar-anfT-out {j} ctx cenv′ ren n (Stream seed caps _) j<n out =
      let _ , _ , cenv₁ , n₁  = anfTCaps ctx cenv′ ren 0 n caps
          j<n₁ , okIts , okCs = hasVar-anfTCaps-out ctx cenv′ ren 0 n caps j<n out
          _    , okItS , okSd = hasVar-anfTOne-out opK ctx cenv₁ ren n₁ seed j<n₁ out
      in hasVar-wrapTOps (aName j) _ _ (allTops-++ okIts (okItS ∷ₐ all[]))
           (∨-intro-false okCs okSd)
    hasVar-anfT-out {j} ctx cenv′ ren n (Match s arms) j<n out =
      let _ , as , cenv₁ , n₁ = anfTOne scrutK ctx cenv′ ren n s
          slay                = inferLay ctx cenv₁ as
          j<n₁ , okIt , okAs  = hasVar-anfTOne-out scrutK ctx cenv′ ren n s j<n out
          _    , okArms       = hasVar-anfTArms-out ctx cenv₁ as slay ren n₁ arms j<n₁ out
      in hasVar-wrapTOps (aName j) _ _ (okIt ∷ₐ all[]) (∨-intro-false okAs okArms)

    hasVar-anfTOne-out : ∀ {j} kind ctx cenv′ ren n t →
                         j < n → (∀ y → renVar ren y ≢ aName j) →
                         let item , at , _ , n₁ = anfTOne kind ctx cenv′ ren n t
                         in (j < n₁) ×
                            TopNoVar (aName j) item ×
                            (hasVar (aName j) at ≡ false)
    hasVar-anfTOne-out kind ctx cenv′ ren n t j<n out with viewAnfTOne kind ctx cenv′ ren n t
    ... | atovReady _ eqAt eq₁ _ rewrite eq₁ | eqAt =
      j<n , refl , hasVar-anfT-out ctx cenv′ ren n t j<n out
    ... | atovBind eq₁ _ rewrite eq₁ =
      let n≤n₁ = proj₁ (anfT-range ctx cenv′ ren n t)
          j<n₁ = ≤-trans j<n n≤n₁
      in m≤n⇒m≤1+n j<n₁
       , hasVar-anfT-out ctx cenv′ ren n t j<n out
       , hasVar-var-neq (λ eq → <⇒≢ j<n₁ (sym (aName-inj eq)))

    hasVar-anfTList-out : ∀ {j} ctx cenv′ ren n ts →
                          j < n → (∀ y → renVar ren y ≢ aName j) →
                          let items , ats , _ , n₁ = anfTList ctx cenv′ ren n ts
                          in (j < n₁) ×
                             All (TopNoVar (aName j)) items ×
                             (hasVarList (aName j) ats ≡ false)
    hasVar-anfTList-out _   _     _   _ []       j<n _   = j<n , all[] , refl
    hasVar-anfTList-out ctx cenv′ ren n (t ∷ ts) j<n out =
      let _ , _ , cenv₁ , n₁ = anfTOne opK ctx cenv′ ren n t
          j<n₁ , okIt  , okAt  = hasVar-anfTOne-out opK ctx cenv′ ren n t j<n out
          j<n₂ , okIts , okAts = hasVar-anfTList-out ctx cenv₁ ren n₁ ts j<n₁ out
      in j<n₂ , (okIt ∷ₐ okIts) , ∨-intro-false okAt okAts

    hasVar-anfTCaps-out : ∀ {j} ctx cenv′ ren ix n cs →
                          j < n → (∀ y → renVar ren y ≢ aName j) →
                          let items , acs , _ , n₁ = anfTCaps ctx cenv′ ren ix n cs
                          in (j < n₁) ×
                             All (TopNoVar (aName j)) items ×
                             (hasVarCaps (aName j) acs ≡ false)
    hasVar-anfTCaps-out _   _     _   _  _ []            j<n _   = j<n , all[] , refl
    hasVar-anfTCaps-out ctx cenv′ ren ix n ((_ , t) ∷ cs) j<n out =
      let _ , _ , cenv₁ , n₁ = anfTOne opK ctx cenv′ ren n t
          j<n₁ , okIt  , okAt  = hasVar-anfTOne-out opK ctx cenv′ ren n t j<n out
          j<n₂ , okIts , okAcs = hasVar-anfTCaps-out ctx cenv₁ ren (suc ix) n₁ cs j<n₁ out
      in j<n₂ , (okIt ∷ₐ okIts) , ∨-intro-false okAt okAcs

    hasVar-anfTArms-out : ∀ {j} ctx cenv′ scrut slay ren n arms →
                          j < n → (∀ y → renVar ren y ≢ aName j) →
                          let arms′ , n₁ = anfTArms ctx cenv′ scrut slay ren n arms
                          in (j < n₁) × (hasVarArms (aName j) arms′ ≡ false)
    hasVar-anfTArms-out _   _     _     _    _   _ [] j<n _ = j<n , refl
    hasVar-anfTArms-out ctx cenv′ scrut slay ren n (arm c names body ∷ as) j<n out =
      let ren′ , names′ , n₁ = bindRenList ren n names
          lays               = armFieldLays (CheckCtx.book ctx) slay c names′
          mgs                = armFieldGrades (CheckCtx.book ctx) cenv′ scrut slay c
          cenv₂              = pushArmEnv cenv′ names′ lays mgs
          _     , n₂         = anfT ctx cenv₂ ren′ n₁ body
          j<n₁  , out′       = notInRen-bindRenList names n ren j<n out
          okB                = hasVar-anfT-out ctx cenv₂ ren′ n₁ body j<n₁ out′
          n₁≤n₂              = proj₁ (anfT-range ctx cenv₂ ren′ n₁ body)
          j<n₃  , okAs       = hasVar-anfTArms-out ctx cenv′ scrut slay ren n₂ as (≤-trans j<n₁ n₁≤n₂) out
      in j<n₃ , ∨-intro-false okB okAs

  ----------------------------------------------------------------------
  -- `inferLay` preservation across `anfT` (`inferLay-anfT`).
  ----------------------------------------------------------------------

  nonErased-idem : ∀ l → nonErased (nonErased l) ≡ nonErased l
  nonErased-idem natL        = refl
  nonErased-idem unitL       = refl
  nonErased-idem opaqueL     = refl
  nonErased-idem erasedL     = refl
  nonErased-idem (pairL _ _) = refl
  nonErased-idem (streamL _) = refl
  nonErased-idem (dataL _)   = refl
  nonErased-idem u8L         = refl
  nonErased-idem u32L        = refl
  nonErased-idem u64L        = refl
  nonErased-idem i64L        = refl
  nonErased-idem wboolL      = refl
  nonErased-idem (optL _)    = refl

  bindRenList-length : ∀ ren n ns → length (proj₁ (proj₂ (bindRenList ren n ns))) ≡ length ns
  bindRenList-length _   _ []       = refl
  bindRenList-length ren n (x ∷ ns) = cong suc (bindRenList-length ((x , n) ∷ ren) (suc n) ns)

  padOpaque-sameLen : ∀ ls ns₁ ns₂ → length ns₁ ≡ length ns₂ → padOpaque ls ns₁ ≡ padOpaque ls ns₂
  padOpaque-sameLen _        []       []       _  = refl
  padOpaque-sameLen _        []       (_ ∷ _)  ()
  padOpaque-sameLen _        (_ ∷ _)  []       ()
  padOpaque-sameLen []       (_ ∷ s₁) (_ ∷ s₂) eq =
    cong (opaqueL ∷_) (padOpaque-sameLen [] s₁ s₂ (just-injective (cong just (pred-inj eq))))
    where
    pred-inj : ∀ {a b} → suc a ≡ suc b → a ≡ b
    pred-inj refl = refl
  padOpaque-sameLen (l ∷ ls) (_ ∷ s₁) (_ ∷ s₂) eq =
    cong (l ∷_) (padOpaque-sameLen ls s₁ s₂ (pred-inj eq))
    where
    pred-inj : ∀ {a b} → suc a ≡ suc b → a ≡ b
    pred-inj refl = refl

  mapOpaque-sameLen : ∀ (ns₁ ns₂ : List String) → length ns₁ ≡ length ns₂ →
                      map (λ _ → opaqueL) ns₁ ≡ map (λ _ → opaqueL) ns₂
  mapOpaque-sameLen []       []       _  = refl
  mapOpaque-sameLen []       (_ ∷ _)  ()
  mapOpaque-sameLen (_ ∷ _)  []       ()
  mapOpaque-sameLen (_ ∷ s₁) (_ ∷ s₂) eq =
    cong (opaqueL ∷_) (mapOpaque-sameLen s₁ s₂ (pred-inj eq))
    where
    pred-inj : ∀ {a b} → suc a ≡ suc b → a ≡ b
    pred-inj refl = refl

  armFieldLays-sameLen : ∀ book sl tag ns₁ ns₂ → length ns₁ ≡ length ns₂ →
                         armFieldLays book sl tag ns₁ ≡ armFieldLays book sl tag ns₂
  armFieldLays-sameLen _ natL tag ns₁ ns₂ eq with tag ≟ "suc"
  ... | yes _ = padOpaque-sameLen (natL ∷ []) ns₁ ns₂ eq
  ... | no  _ = mapOpaque-sameLen ns₁ ns₂ eq
  armFieldLays-sameLen _ (optL pay) tag ns₁ ns₂ eq with tag ≟ "wsome"
  ... | yes _ = padOpaque-sameLen (pay ∷ []) ns₁ ns₂ eq
  ... | no  _ = mapOpaque-sameLen ns₁ ns₂ eq
  armFieldLays-sameLen book (dataL d) tag ns₁ ns₂ eq with ctorFields book d tag
  ... | just fs = padOpaque-sameLen (map proj₁ fs) ns₁ ns₂ eq
  ... | nothing = mapOpaque-sameLen ns₁ ns₂ eq
  armFieldLays-sameLen _ unitL       _ ns₁ ns₂ eq = mapOpaque-sameLen ns₁ ns₂ eq
  armFieldLays-sameLen _ opaqueL     _ ns₁ ns₂ eq = mapOpaque-sameLen ns₁ ns₂ eq
  armFieldLays-sameLen _ erasedL     _ ns₁ ns₂ eq = mapOpaque-sameLen ns₁ ns₂ eq
  armFieldLays-sameLen _ (pairL _ _) _ ns₁ ns₂ eq = mapOpaque-sameLen ns₁ ns₂ eq
  armFieldLays-sameLen _ (streamL _) _ ns₁ ns₂ eq = mapOpaque-sameLen ns₁ ns₂ eq
  armFieldLays-sameLen _ u8L         _ ns₁ ns₂ eq = mapOpaque-sameLen ns₁ ns₂ eq
  armFieldLays-sameLen _ u32L        _ ns₁ ns₂ eq = mapOpaque-sameLen ns₁ ns₂ eq
  armFieldLays-sameLen _ u64L        _ ns₁ ns₂ eq = mapOpaque-sameLen ns₁ ns₂ eq
  armFieldLays-sameLen _ i64L        _ ns₁ ns₂ eq = mapOpaque-sameLen ns₁ ns₂ eq
  armFieldLays-sameLen _ wboolL      _ ns₁ ns₂ eq = mapOpaque-sameLen ns₁ ns₂ eq

  atomBounded-weaken : ∀ {n₁ n₂ at} → n₁ ≤ n₂ → AtomBounded n₁ at → AtomBounded n₂ at
  atomBounded-weaken _  abUnbound    = abUnbound
  atomBounded-weaken le (abAnf k<n₁) = abAnf (≤-trans k<n₁ le)
  atomBounded-weaken _  abZe         = abZe
  atomBounded-weaken _  abTt         = abTt
  atomBounded-weaken _  abCon        = abCon
  atomBounded-weaken _  abWrd        = abWrd

  renWf-atomBounded : ∀ {n ren} → RenWf n ren → ∀ x → AtomBounded n (Var (renVar ren x))
  renWf-atomBounded (mkRenWf bw _) x with bw x
  ... | inj₁ eqU            rewrite eqU = abUnbound
  ... | inj₂ (_ , j<n , ej) rewrite ej  = abAnf j<n

  inferLay-var-skip : ∀ ctx x y l g env → x ≢ y →
                      inferLay ctx ((y , l , g) ∷ env) (Var x) ≡ inferLay ctx env (Var x)
  inferLay-var-skip _ x y l g env neq rewrite lookupEnv-skip′ x y l g env neq = refl

  inferLay-atomBounded-push : ∀ {n m at} ctx l g env →
                              n ≤ m → AtomBounded n at →
                              inferLay ctx ((aName m , l , g) ∷ env) at ≡ inferLay ctx env at
  inferLay-atomBounded-push {m = m} ctx l g env _ abUnbound =
    inferLay-var-skip ctx unboundSym (aName m) l g env (unbound≢aName {m})
  inferLay-atomBounded-push {m = m} ctx l g env n≤m (abAnf {k} k<n) =
    inferLay-var-skip ctx (aName k) (aName m) l g env
      (λ eq → <⇒≢ (≤-trans k<n n≤m) (aName-inj eq))
  inferLay-atomBounded-push _ _ _ _ _ abZe  = refl
  inferLay-atomBounded-push _ _ _ _ _ abTt  = refl
  inferLay-atomBounded-push _ _ _ _ _ abCon = refl
  inferLay-atomBounded-push _ _ _ _ _ abWrd = refl

  inferLay-atomBounded-tailComp : ∀ {lo hi at rhs} ctx env →
                                  SpineRange lo hi rhs → AtomBounded lo at →
                                  inferLay ctx (proj₁ (tailComp ctx env rhs)) at ≡ inferLay ctx env at
  inferLay-atomBounded-tailComp ctx env (srBase nl) _
    rewrite tailComp-base ctx env nl = refl
  inferLay-atomBounded-tailComp ctx env (srErased {j} {g} lo≤j _ srR) ab =
    trans (inferLay-atomBounded-tailComp ctx ((aName j , erasedL , g) ∷ env) srR ab)
          (inferLay-atomBounded-push ctx erasedL g env lo≤j ab)
  inferLay-atomBounded-tailComp ctx env (srLet {j} {ly} {gy} {vy} {v2} ly≢ lo≤j _ srR) ab
    rewrite tailComp-live ctx env (aName j) gy vy v2 ly≢ =
    trans (inferLay-atomBounded-tailComp ctx ((aName j , ly , gy) ∷ env) srR ab)
          (inferLay-atomBounded-push ctx ly gy env lo≤j ab)
  inferLay-atomBounded-tailComp ctx env (srLetp {ja} {jb} {e} lo≤a _ lo≤b _ srR) ab =
    let la , lb = pairLayouts (inferLay ctx env e)
    in trans (inferLay-atomBounded-tailComp ctx ((aName jb , lb , affineG) ∷ (aName ja , la , affineG) ∷ env) srR ab)
             (trans (inferLay-atomBounded-push ctx lb affineG ((aName ja , la , affineG) ∷ env) lo≤b ab)
                    (inferLay-atomBounded-push ctx la affineG env lo≤a ab))

  predGrade-bind : ∀ env x l → predGrade ((x , l , affineG) ∷ env) (Var x) ≡ affineG
  predGrade-bind _ x _ with x ≟ x
  ... | yes _ = refl
  ... | no ¬p = ⊥-elim (¬p refl)

  predGrade-anfTOne : ∀ {n cenv ren cenv′} ctx s →
                      CEnvRel n cenv ren cenv′ →
                      proj₂ (checkTm ctx cenv s) ≡ true →
                      let _ , as , cenv₁ , _ = anfTOne scrutK ctx cenv′ ren n s
                      in predGrade cenv₁ as ≡ predGrade cenv s
  predGrade-anfTOne {cenv = cenv} _ (Var x) (mkCer _ _ lk) okS with lk x
  ... | inj₁ (eqN , _) rewrite eqN = ⊥-elim (false≢true okS)
    where
    false≢true : false ≡ true → ⊥
    false≢true ()
  ... | inj₂ (_ , _ , _ , eqC , eqR , eqC′) rewrite eqC | eqR | eqC′ = refl
  predGrade-anfTOne _   Ze                _ _ = refl
  predGrade-anfTOne _   Tt                _ _ = refl
  predGrade-anfTOne _   (Con _ _ [])      _ _ = refl
  predGrade-anfTOne _   (Wrd _ _ [])      _ _ = refl
  predGrade-anfTOne {n} {ren = ren} {cenv′ = cenv′} ctx (Con d c (a ∷ r)) _ _ =
    let t′ , k = anfT ctx cenv′ ren n (Con d c (a ∷ r))
        e₁ , cp = tailComp ctx cenv′ t′
    in predGrade-bind e₁ (aName k) (nonErased (inferLay ctx e₁ cp))
  predGrade-anfTOne {n} {ren = ren} {cenv′ = cenv′} ctx (Wrd l o (a ∷ r)) _ _ =
    let t′ , k = anfT ctx cenv′ ren n (Wrd l o (a ∷ r))
        e₁ , cp = tailComp ctx cenv′ t′
    in predGrade-bind e₁ (aName k) (nonErased (inferLay ctx e₁ cp))
  predGrade-anfTOne {n} {ren = ren} {cenv′ = cenv′} ctx (Let x₁ x₂ x₃ x₄ x₅) _ _ =
    let t′ , k = anfT ctx cenv′ ren n (Let x₁ x₂ x₃ x₄ x₅)
        e₁ , cp = tailComp ctx cenv′ t′
    in predGrade-bind e₁ (aName k) (nonErased (inferLay ctx e₁ cp))
  predGrade-anfTOne {n} {ren = ren} {cenv′ = cenv′} ctx (Letp x₁ x₂ x₃ x₄) _ _ =
    let t′ , k = anfT ctx cenv′ ren n (Letp x₁ x₂ x₃ x₄)
        e₁ , cp = tailComp ctx cenv′ t′
    in predGrade-bind e₁ (aName k) (nonErased (inferLay ctx e₁ cp))
  predGrade-anfTOne {n} {ren = ren} {cenv′ = cenv′} ctx (Su u) _ _ =
    let t′ , k = anfT ctx cenv′ ren n (Su u)
        e₁ , cp = tailComp ctx cenv′ t′
    in predGrade-bind e₁ (aName k) (nonErased (inferLay ctx e₁ cp))
  predGrade-anfTOne {n} {ren = ren} {cenv′ = cenv′} ctx (Pair a b) _ _ =
    let t′ , k = anfT ctx cenv′ ren n (Pair a b)
        e₁ , cp = tailComp ctx cenv′ t′
    in predGrade-bind e₁ (aName k) (nonErased (inferLay ctx e₁ cp))
  predGrade-anfTOne {n} {ren = ren} {cenv′ = cenv′} ctx (Call f ts) _ _ =
    let t′ , k = anfT ctx cenv′ ren n (Call f ts)
        e₁ , cp = tailComp ctx cenv′ t′
    in predGrade-bind e₁ (aName k) (nonErased (inferLay ctx e₁ cp))
  predGrade-anfTOne {n} {ren = ren} {cenv′ = cenv′} ctx (Uncons u) _ _ =
    let t′ , k = anfT ctx cenv′ ren n (Uncons u)
        e₁ , cp = tailComp ctx cenv′ t′
    in predGrade-bind e₁ (aName k) (nonErased (inferLay ctx e₁ cp))
  predGrade-anfTOne {n} {ren = ren} {cenv′ = cenv′} ctx Abort _ _ =
    let t′ , k = anfT ctx cenv′ ren n Abort
        e₁ , cp = tailComp ctx cenv′ t′
    in predGrade-bind e₁ (aName k) (nonErased (inferLay ctx e₁ cp))
  predGrade-anfTOne {n} {ren = ren} {cenv′ = cenv′} ctx (Stream s c st) _ _ =
    let t′ , k = anfT ctx cenv′ ren n (Stream s c st)
        e₁ , cp = tailComp ctx cenv′ t′
    in predGrade-bind e₁ (aName k) (nonErased (inferLay ctx e₁ cp))
  predGrade-anfTOne {n} {ren = ren} {cenv′ = cenv′} ctx (Match s as) _ _ =
    let t′ , k = anfT ctx cenv′ ren n (Match s as)
        e₁ , cp = tailComp ctx cenv′ t′
    in predGrade-bind e₁ (aName k) (nonErased (inferLay ctx e₁ cp))

  wrapTOps-++ : ∀ xs ys body → wrapTOps (xs ++ ys) body ≡ wrapTOps xs (wrapTOps ys body)
  wrapTOps-++ []                        _  _    = refl
  wrapTOps-++ (topReady _         ∷ xs) ys body = wrapTOps-++ xs ys body
  wrapTOps-++ (topBind r k lay g  ∷ xs) ys body =
    cong (flatLet (aName k) (nonErased lay) g r) (wrapTOps-++ xs ys body)

  wrapTOps-cons : ∀ it its body → wrapTOps (it ∷ its) body ≡ wrapTOps (it ∷ []) (wrapTOps its body)
  wrapTOps-cons (topReady _)       _ _ = refl
  wrapTOps-cons (topBind _ _ _ _)  _ _ = refl

  anfTOne-atomBounded : ∀ {n cenv′ ren} kind ctx t →
                        RenWf n ren →
                        let _ , at , _ , n₁ = anfTOne kind ctx cenv′ ren n t
                        in AtomBounded n₁ at
  anfTOne-atomBounded _ _ (Var x)           rw = renWf-atomBounded rw x
  anfTOne-atomBounded _ _ Ze                _  = abZe
  anfTOne-atomBounded _ _ Tt                _  = abTt
  anfTOne-atomBounded _ _ (Con _ _ [])      _  = abCon
  anfTOne-atomBounded _ _ (Wrd _ _ [])      _  = abWrd
  anfTOne-atomBounded _ _ (Con _ _ (_ ∷ _)) _  = abAnf (n<1+n _)
  anfTOne-atomBounded _ _ (Wrd _ _ (_ ∷ _)) _  = abAnf (n<1+n _)
  anfTOne-atomBounded _ _ (Let _ _ _ _ _)   _  = abAnf (n<1+n _)
  anfTOne-atomBounded _ _ (Letp _ _ _ _)    _  = abAnf (n<1+n _)
  anfTOne-atomBounded _ _ (Su _)            _  = abAnf (n<1+n _)
  anfTOne-atomBounded _ _ (Pair _ _)        _  = abAnf (n<1+n _)
  anfTOne-atomBounded _ _ (Call _ _)        _  = abAnf (n<1+n _)
  anfTOne-atomBounded _ _ (Uncons _)        _  = abAnf (n<1+n _)
  anfTOne-atomBounded _ _ Abort             _  = abAnf (n<1+n _)
  anfTOne-atomBounded _ _ (Stream _ _ _)    _  = abAnf (n<1+n _)
  anfTOne-atomBounded _ _ (Match _ _)       _  = abAnf (n<1+n _)

  inferLay-anfTOne-ext : ∀ {at} kind ctx cenv₁ ren n₁ b →
                         AtomBounded n₁ at →
                         let _ , _ , cenv₂ , _ = anfTOne kind ctx cenv₁ ren n₁ b
                         in inferLay ctx cenv₂ at ≡ inferLay ctx cenv₁ at
  inferLay-anfTOne-ext kind ctx cenv₁ ren n₁ b ab with viewAnfTOne kind ctx cenv₁ ren n₁ b
  ... | atovReady _ _ eq₁ _ rewrite eq₁ = refl
  ... | atovBind eq₁ _      rewrite eq₁ =
    let n₁≤n₂ , sr = anfT-range ctx cenv₁ ren n₁ b
    in trans (inferLay-atomBounded-push ctx _ _ _ ≤-refl (atomBounded-weaken n₁≤n₂ ab))
             (inferLay-atomBounded-tailComp ctx cenv₁ sr ab)

  mutual
    inferLay-anfT : ∀ {n cenv ren cenv′} ctx t →
                    CtxWf ctx → EnvLayWf cenv →
                    CEnvRel n cenv ren cenv′ →
                    proj₂ (checkTm ctx cenv t) ≡ true →
                    inferLay ctx cenv′ (proj₁ (anfT ctx cenv′ ren n t)) ≡ inferLay ctx cenv t
    inferLay-anfT {cenv = cenv} _ (Var x) _ _ (mkCer _ unb lk) _ with lk x
    ... | inj₁ (eqN , eqU) rewrite eqN | eqU | unb = refl
    ... | inj₂ (_ , _ , _ , eqC , eqR , eqC′) rewrite eqC | eqR | eqC′ = refl
    inferLay-anfT _   Ze      _ _ _ _ = refl
    inferLay-anfT _   Tt      _ _ _ _ = refl
    inferLay-anfT _   Abort   _ _ _ _ = refl
    inferLay-anfT {n} {cenv} {ren} {cenv′} ctx (Let x lay g v body) cwf wf cer ok with isErasedLay lay
    ... | yes refl =
      let r1   = ∧-elim2 (isZe? v) _ ok
          bok  = ∧-elim1 (proj₂ (checkTm ctx ((x , erasedL , g) ∷ cenv) body)) _ r1
          cer₁ = cenvRel-pushBoth x erasedL g cer
          b′   = proj₁ (anfT ctx ((aName n , erasedL , g) ∷ cenv′) ((x , n) ∷ ren) (suc n) body)
          sel₁ = sameEnvLays-push (aName n) erasedL reuseG g (sameEnvLays-refl cenv′)
          sel₂ = sameEnvLays-push x erasedL g reuseG (sameEnvLays-refl cenv)
      in trans (inferLay-sameLays ctx b′ sel₁)
               (trans (inferLay-anfT ctx body cwf (inj₁ refl ∷ₐ wf) cer₁ bok)
                      (inferLay-sameLays ctx body sel₂))
    ... | no lay≢
          rewrite checkTm-live-unfold ctx cenv x lay g v body lay≢ =
      let liveL = ∧-elim1 (liveLayOk lay) _ ok
          r1    = ∧-elim2 (liveLayOk lay) _ ok
          r2    = ∧-elim2 (proj₂ (checkTm ctx cenv v)) _ r1
          r3    = ∧-elim2 (layoutAgree (inferLay ctx cenv v) lay) _ r2
          r4    = ∧-elim2 (reuseCaptureOk g v cenv lay) _ r3
          bok   = ∧-elim1 (proj₂ (checkTm ctx ((x , lay , g) ∷ cenv) body)) _ r4
          v′ , n₁   = anfT ctx cenv′ ren n v
          n≤n₁ , sr = anfT-range ctx cenv′ ren n v
          cer₁      = cenvRel-tailComp ctx n≤n₁ sr cer
          cer₂      = cenvRel-pushBoth x lay g cer₁
          sel₂      = sameEnvLays-push x lay g reuseG (sameEnvLays-refl cenv)
      in trans (inferLay-flatLet ctx (aName n₁) lay g v′ _ sr (sameEnvLays-refl cenv′))
               (trans (inferLay-anfT ctx body cwf (inj₂ liveL ∷ₐ wf) cer₂ bok)
                      (inferLay-sameLays ctx body sel₂))
    inferLay-anfT {n} {cenv} {ren} {cenv′} ctx (Letp xa xb e body) cwf wf cer ok =
      let eok     = ∧-elim1 (proj₂ (checkTm ctx cenv e)) _ ok
          r1      = ∧-elim2 (proj₂ (checkTm ctx cenv e)) _ ok
          la , lb = pairLayouts (inferLay ctx cenv e)
          cenvB   = (xb , lb , affineG) ∷ (xa , la , affineG) ∷ cenv
          bok     = ∧-elim1 (proj₂ (checkTm ctx cenvB body)) _ r1
          laOk , lbOk = pairLayouts-live (inferLay ctx cenv e) (inferLay-live ctx cenv e cwf wf eok)
          _ , cer₁ , eqAe , eqWrap = inferLay-anfTOne scrutK ctx e cwf wf cer eok
          cer₂ = cenvRel-pushBoth xb lb affineG (cenvRel-pushBoth xa la affineG cer₁)
          sel₂ = sameEnvLays-push xb lb affineG reuseG
                   (sameEnvLays-push xa la affineG reuseG (sameEnvLays-refl cenv))
      in trans (eqWrap _) (stepLetp eqAe cer₂ bok laOk lbOk sel₂)
      where
      ae    = proj₁ (proj₂ (anfTOne scrutK ctx cenv′ ren n e))
      cenv₁ = proj₁ (proj₂ (proj₂ (anfTOne scrutK ctx cenv′ ren n e)))
      n₁    = proj₂ (proj₂ (proj₂ (anfTOne scrutK ctx cenv′ ren n e)))
      la = proj₁ (pairLayouts (inferLay ctx cenv e))
      lb = proj₂ (pairLayouts (inferLay ctx cenv e))

      stepLetp : inferLay ctx cenv₁ ae ≡ inferLay ctx cenv e →
                 CEnvRel (suc (suc n₁)) ((xb , lb , affineG) ∷ (xa , la , affineG) ∷ cenv)
                   ((xb , suc n₁) ∷ (xa , n₁) ∷ ren)
                   ((aName (suc n₁) , lb , affineG) ∷ (aName n₁ , la , affineG) ∷ cenv₁) →
                 proj₂ (checkTm ctx ((xb , lb , affineG) ∷ (xa , la , affineG) ∷ cenv) body) ≡ true →
                 liveLayOk la ≡ true → liveLayOk lb ≡ true →
                 SameEnvLays ((xb , lb , affineG) ∷ (xa , la , affineG) ∷ cenv)
                             ((xb , lb , reuseG) ∷ (xa , la , reuseG) ∷ cenv) →
                 inferLay ctx cenv₁
                   (Letp (aName n₁) (aName (suc n₁)) ae
                     (proj₁ (anfT ctx
                       ((aName (suc n₁) , proj₂ (pairLayouts (inferLay ctx cenv₁ ae)) , affineG) ∷
                        (aName n₁ , proj₁ (pairLayouts (inferLay ctx cenv₁ ae)) , affineG) ∷ cenv₁)
                       ((xb , suc n₁) ∷ (xa , n₁) ∷ ren) (suc (suc n₁)) body)))
                 ≡ inferLay ctx ((xb , lb , reuseG) ∷ (xa , la , reuseG) ∷ cenv) body
      stepLetp eqAe cer₂ bok laOk lbOk sel₂ rewrite eqAe =
        let cenv₂ = (aName (suc n₁) , lb , affineG) ∷ (aName n₁ , la , affineG) ∷ cenv₁
            body′ = proj₁ (anfT ctx cenv₂ ((xb , suc n₁) ∷ (xa , n₁) ∷ ren) (suc (suc n₁)) body)
            sel₁  = sameEnvLays-push (aName (suc n₁)) lb reuseG affineG
                      (sameEnvLays-push (aName n₁) la reuseG affineG (sameEnvLays-refl cenv₁))
        in trans (inferLay-sameLays ctx body′ sel₁)
                 (trans (inferLay-anfT ctx body cwf (inj₂ lbOk ∷ₐ inj₂ laOk ∷ₐ wf) cer₂ bok)
                        (inferLay-sameLays ctx body sel₂))
    inferLay-anfT ctx (Su u) cwf wf cer ok =
      let _ , _ , _ , eqWrap = inferLay-anfTOne opK ctx u cwf wf cer ok
      in eqWrap (Su _)
    inferLay-anfT ctx (Uncons u) cwf wf cer ok =
      let _ , _ , eqAt , eqWrap = inferLay-anfTOne opK ctx u cwf wf cer ok
      in trans (eqWrap (Uncons _)) (cong unconsLayout eqAt)
    inferLay-anfT {n} {cenv} {ren} {cenv′} ctx (Pair a b) cwf wf cer ok =
      let oa = ∧-elim1 (proj₂ (checkTm ctx cenv a)) _ ok
          ob = ∧-elim2 (proj₂ (checkTm ctx cenv a)) _ ok
          item₁ , aa , cenv₁ , n₁ = anfTOne opK ctx cenv′ ren n a
          item₂ , ab , _     , _  = anfTOne opK ctx cenv₁ ren n₁ b
          abA , cer₁ , eqAa , eqW₁ = inferLay-anfTOne opK ctx a cwf wf cer oa
          _   , _    , eqAb , eqW₂ = inferLay-anfTOne opK ctx b cwf wf cer₁ ob
          eqAa₂ = inferLay-anfTOne-ext opK ctx cenv₁ ren n₁ b abA
      in trans (cong (inferLay ctx cenv′) (wrapTOps-cons item₁ (item₂ ∷ []) (Pair aa ab)))
               (trans (eqW₁ (wrapTOps (item₂ ∷ []) (Pair aa ab)))
                      (trans (eqW₂ (Pair aa ab))
                             (cong₂ pairL (trans eqAa₂ eqAa) eqAb)))
    inferLay-anfT {cenv = cenv} ctx (Con d c ts) cwf wf cer ok =
      let esOk = ∧-elim1 (proj₂ (checkSeq ctx cenv ts)) _ ok
          _ , eqWrap = inferLay-anfTList ctx ts cwf wf cer esOk
      in eqWrap (Con d c _)
    inferLay-anfT ctx (Wrd lay op ts) cwf wf cer ok =
      let esOk = ∧-elim2 (liveLayOk lay) _ ok
          _ , eqWrap = inferLay-anfTList ctx ts cwf wf cer esOk
      in eqWrap (Wrd lay op _)
    inferLay-anfT {cenv = cenv} ctx (Call nm ts) cwf wf cer ok =
      let esOk = ∧-elim1 (proj₂ (checkSeq ctx cenv ts)) _ ok
          _ , eqWrap = inferLay-anfTList ctx ts cwf wf cer esOk
      in eqWrap (Call nm _)
    inferLay-anfT {n} {cenv} {ren} {cenv′} ctx (Stream seed caps step) cwf wf cer ok =
      let ecOk = ∧-elim1 (proj₂ (checkCaps ctx cenv caps)) _ ok
          r1   = ∧-elim2 (proj₂ (checkCaps ctx cenv caps)) _ ok
          esOk = ∧-elim1 (proj₂ (checkTm ctx cenv seed)) _ r1
          items , acaps , cenv₁ , n₁ = anfTCaps ctx cenv′ ren 0 n caps
          itemS , aseed , _     , _  = anfTOne opK ctx cenv₁ ren n₁ seed
          cer₁ , eqWC = inferLay-anfTCaps ctx 0 caps cwf wf cer ecOk
          _ , _ , eqSd , eqWS = inferLay-anfTOne opK ctx seed cwf wf cer₁ esOk
      in trans (cong (inferLay ctx cenv′) (wrapTOps-++ items (itemS ∷ []) (Stream aseed acaps step)))
               (trans (eqWC (wrapTOps (itemS ∷ []) (Stream aseed acaps step)))
                      (trans (eqWS (Stream aseed acaps step))
                             (cong streamL eqSd)))
    inferLay-anfT {cenv = cenv} ctx (Match s []) cwf wf cer ok =
      let sok = ∧-elim1 (proj₂ (checkTm ctx cenv s)) _ ok
          _ , _ , _ , eqWrap = inferLay-anfTOne scrutK ctx s cwf wf cer sok
      in eqWrap (Match _ [])
    inferLay-anfT {n} {cenv} {ren} {cenv′} ctx (Match s (arm tg ns tm ∷ as)) cwf@(mkCtxWf bWf _) wf cer ok =
      let sok  = ∧-elim1 (proj₂ (checkTm ctx cenv s)) _ ok
          r1   = ∧-elim2 (proj₂ (checkTm ctx cenv s)) _ ok
          sl   = inferLay ctx cenv s
          aok  = ∧-elim1 (proj₂ (checkArmsTop ctx cenv s sl (arm tg ns tm ∷ as))) _ r1
          o1   = ∧-elim1 (proj₂ (checkOneArm ctx cenv s sl (arm tg ns tm))) _ aok
          bdOk = ∧-elim2 (armArityOk (CheckCtx.book ctx) sl tg ns) _ o1
          lays = armFieldLays (CheckCtx.book ctx) sl tg ns
          mgs  = armFieldGrades (CheckCtx.book ctx) cenv s sl tg
          slOk = inferLay-live ctx cenv s cwf wf sok
          lsOk = armFieldLays-live (CheckCtx.book ctx) sl tg ns bWf slOk
          tmOk = checkArmBinders⇒tmOk ctx cenv ns lays mgs tm bdOk
          _ , cer₁ , eqAs , eqWrap = inferLay-anfTOne scrutK ctx s cwf wf cer sok
          eqPg = predGrade-anfTOne ctx s cer sok
      in trans (eqWrap _) (stepMat eqAs eqPg cer₁ lsOk tmOk)
      where
      as′   = proj₁ (proj₂ (anfTOne scrutK ctx cenv′ ren n s))
      cenv₁ = proj₁ (proj₂ (proj₂ (anfTOne scrutK ctx cenv′ ren n s)))
      n₁    = proj₂ (proj₂ (proj₂ (anfTOne scrutK ctx cenv′ ren n s)))
      sl    = inferLay ctx cenv s
      lays  = armFieldLays (CheckCtx.book ctx) sl tg ns
      mgs   = armFieldGrades (CheckCtx.book ctx) cenv s sl tg

      armFieldGrades-eq : ∀ book e₁ s₁ e₂ s₂ l tag →
                          predGrade e₁ s₁ ≡ predGrade e₂ s₂ →
                          armFieldGrades book e₁ s₁ l tag ≡ armFieldGrades book e₂ s₂ l tag
      armFieldGrades-eq _ e₁ s₁ e₂ s₂ natL tag eqP with tag ≟ "suc"
      ... | yes _ = cong (λ g → just (g ∷ [])) eqP
      ... | no  _ = refl
      armFieldGrades-eq _ e₁ s₁ e₂ s₂ (optL _) tag eqP with tag ≟ "wsome"
      ... | yes _ = cong (λ g → just (g ∷ [])) eqP
      ... | no  _ = refl
      armFieldGrades-eq _ _ _ _ _ unitL       _ _ = refl
      armFieldGrades-eq _ _ _ _ _ opaqueL     _ _ = refl
      armFieldGrades-eq _ _ _ _ _ erasedL     _ _ = refl
      armFieldGrades-eq _ _ _ _ _ (pairL _ _) _ _ = refl
      armFieldGrades-eq _ _ _ _ _ (streamL _) _ _ = refl
      armFieldGrades-eq _ _ _ _ _ (dataL _)   _ _ = refl
      armFieldGrades-eq _ _ _ _ _ u8L         _ _ = refl
      armFieldGrades-eq _ _ _ _ _ u32L        _ _ = refl
      armFieldGrades-eq _ _ _ _ _ u64L        _ _ = refl
      armFieldGrades-eq _ _ _ _ _ i64L        _ _ = refl
      armFieldGrades-eq _ _ _ _ _ wboolL      _ _ = refl

      stepMat : inferLay ctx cenv₁ as′ ≡ sl →
                predGrade cenv₁ as′ ≡ predGrade cenv s →
                CEnvRel n₁ cenv ren cenv₁ →
                All (λ l → liveLayOk l ≡ true) lays →
                proj₂ (checkTm ctx (pushArmEnv cenv ns lays mgs) tm) ≡ true →
                inferLay ctx cenv₁
                  (Match as′ (proj₁ (anfTArms ctx cenv₁ as′ (inferLay ctx cenv₁ as′) ren n₁ (arm tg ns tm ∷ as))))
                ≡ inferLay ctx (bindLayEnv ns lays cenv) tm
      stepMat eqAs eqPg cer₁ lsOk tmOk
        rewrite eqAs
              | armFieldLays-sameLen (CheckCtx.book ctx) sl tg
                  (proj₁ (proj₂ (bindRenList ren n₁ ns))) ns (bindRenList-length ren n₁ ns)
              | armFieldGrades-eq (CheckCtx.book ctx) cenv₁ as′ cenv s sl tg eqPg =
        let ren′ , ns′ , n₂ = bindRenList ren n₁ ns
            tm′    = proj₁ (anfT ctx (pushArmEnv cenv₁ ns′ lays mgs) ren′ n₂ tm)
            cerArm = cenvRel-pushArm ns lays mgs cer₁
            wfArm  = pushArmEnv-wf cenv ns lays mgs wf lsOk
            sel₁   = sameEnvLays-bind-push ns′ lays mgs (sameEnvLays-refl cenv₁)
            sel₂   = sameEnvLays-bind-push ns lays mgs (sameEnvLays-refl cenv)
        in trans (inferLay-sameLays ctx tm′ sel₁)
                 (trans (inferLay-anfT ctx tm cwf wfArm cerArm tmOk)
                        (sym (inferLay-sameLays ctx tm sel₂)))

    inferLay-anfTOne : ∀ {n cenv ren cenv′} kind ctx t →
                       CtxWf ctx → EnvLayWf cenv →
                       CEnvRel n cenv ren cenv′ →
                       proj₂ (checkTm ctx cenv t) ≡ true →
                       let item , at , cenv₁ , n₁ = anfTOne kind ctx cenv′ ren n t
                       in AtomBounded n₁ at ×
                          CEnvRel n₁ cenv ren cenv₁ ×
                          (inferLay ctx cenv₁ at ≡ inferLay ctx cenv t) ×
                          (∀ body → inferLay ctx cenv′ (wrapTOps (item ∷ []) body) ≡ inferLay ctx cenv₁ body)
    inferLay-anfTOne {n} {cenv} {ren} {cenv′} kind ctx t cwf wf cer ok =
      let ab = anfTOne-atomBounded {n} {cenv′} {ren} kind ctx t (CEnvRel.cerRen cer)
      in go (viewAnfTOne kind ctx cenv′ ren n t) ab
      where
      go : AnfTOneView kind ctx cenv′ ren n t →
           AtomBounded (proj₂ (proj₂ (proj₂ (anfTOne kind ctx cenv′ ren n t))))
                       (proj₁ (proj₂ (anfTOne kind ctx cenv′ ren n t))) →
           let item , at , cenv₁ , n₁ = anfTOne kind ctx cenv′ ren n t
           in AtomBounded n₁ at ×
              CEnvRel n₁ cenv ren cenv₁ ×
              (inferLay ctx cenv₁ at ≡ inferLay ctx cenv t) ×
              (∀ body → inferLay ctx cenv′ (wrapTOps (item ∷ []) body) ≡ inferLay ctx cenv₁ body)
      go (atovReady _ eqAt eq₁ _) ab rewrite eq₁ =
        ab , cer , trans (cong (inferLay ctx cenv′) eqAt) (inferLay-anfT ctx t cwf wf cer ok) , (λ _ → refl)
      go (atovBind eq₁ _) ab rewrite eq₁ =
        let t′ , k      = anfT ctx cenv′ ren n t
            cenv_t , cp = tailComp ctx cenv′ t′
            lay         = nonErased (inferLay ctx cenv_t cp)
            g           = opGrade kind cenv_t cp
            n≤k , sr    = anfT-range ctx cenv′ ren n t
            cer_t       = cenvRel-tailComp ctx n≤k sr cer
            cer₁        = cenvRel-weaken (m≤n⇒m≤1+n ≤-refl) (cenvRel-pushTarget lay g ≤-refl cer_t)
            eqCp        = trans (tailComp-inferLay ctx t′ sr (sameEnvLays-refl cenv′))
                                (inferLay-anfT ctx t cwf wf cer ok)
            liveT       = inferLay-live ctx cenv t cwf wf ok
            eqLay       = trans (cong nonErased eqCp) (liveLayOk-nonErased liveT)
            eqAt        = trans (lookupVarHit (aName k) lay g cenv_t) eqLay
        in ab , cer₁ , eqAt , stepW sr
        where
        t′     = proj₁ (anfT ctx cenv′ ren n t)
        k      = proj₂ (anfT ctx cenv′ ren n t)
        cenv_t = proj₁ (tailComp ctx cenv′ t′)
        cp     = proj₂ (tailComp ctx cenv′ t′)
        lay    = nonErased (inferLay ctx cenv_t cp)
        g      = opGrade kind cenv_t cp

        lookupVarHit : ∀ x l gr e → inferLay ctx ((x , l , gr) ∷ e) (Var x) ≡ l
        lookupVarHit x _ _ _ with x ≟ x
        ... | yes _ = refl
        ... | no ¬p = ⊥-elim (¬p refl)

        stepW : SpineRange n k t′ → ∀ body →
                inferLay ctx cenv′ (flatLet (aName k) (nonErased lay) g t′ body)
                ≡ inferLay ctx ((aName k , lay , g) ∷ cenv_t) body
        stepW sr body rewrite nonErased-idem (inferLay ctx cenv_t cp) =
          inferLay-flatLet ctx (aName k) lay g t′ body sr (sameEnvLays-refl cenv′)

    inferLay-anfTList : ∀ {n cenv ren cenv′} ctx ts →
                        CtxWf ctx → EnvLayWf cenv →
                        CEnvRel n cenv ren cenv′ →
                        proj₂ (checkSeq ctx cenv ts) ≡ true →
                        let items , _ , cenv₁ , n₁ = anfTList ctx cenv′ ren n ts
                        in CEnvRel n₁ cenv ren cenv₁ ×
                           (∀ body → inferLay ctx cenv′ (wrapTOps items body) ≡ inferLay ctx cenv₁ body)
    inferLay-anfTList _   []       _   _  cer _  = cer , (λ _ → refl)
    inferLay-anfTList {n} {ren = ren} {cenv′ = cenv′} ctx (t ∷ ts) cwf wf cer ok =
      let o₁ = ∧-elim1 (proj₂ (checkTm ctx _ t)) _ ok
          o₂ = ∧-elim2 (proj₂ (checkTm ctx _ t)) _ ok
          item , _ , _ , _    = anfTOne opK ctx cenv′ ren n t
          _ , cer₁ , _ , eqW₁ = inferLay-anfTOne opK ctx t cwf wf cer o₁
          cer₂ , eqW₂         = inferLay-anfTList ctx ts cwf wf cer₁ o₂
      in cer₂ , (λ body → trans (cong (inferLay ctx cenv′) (wrapTOps-cons item _ body))
                                (trans (eqW₁ _) (eqW₂ body)))

    inferLay-anfTCaps : ∀ {n cenv ren cenv′} ctx ix cs →
                        CtxWf ctx → EnvLayWf cenv →
                        CEnvRel n cenv ren cenv′ →
                        proj₂ (checkCaps ctx cenv cs) ≡ true →
                        let items , _ , cenv₁ , n₁ = anfTCaps ctx cenv′ ren ix n cs
                        in CEnvRel n₁ cenv ren cenv₁ ×
                           (∀ body → inferLay ctx cenv′ (wrapTOps items body) ≡ inferLay ctx cenv₁ body)
    inferLay-anfTCaps _   _  []            _   _  cer _  = cer , (λ _ → refl)
    inferLay-anfTCaps {n} {ren = ren} {cenv′ = cenv′} ctx ix ((_ , t) ∷ cs) cwf wf cer ok =
      let o₁ = ∧-elim1 (proj₂ (checkTm ctx _ t)) _ ok
          o₂ = ∧-elim2 (proj₂ (checkTm ctx _ t)) _ ok
          item , _ , _ , _    = anfTOne opK ctx cenv′ ren n t
          _ , cer₁ , _ , eqW₁ = inferLay-anfTOne opK ctx t cwf wf cer o₁
          cer₂ , eqW₂         = inferLay-anfTCaps ctx (suc ix) cs cwf wf cer₁ o₂
      in cer₂ , (λ body → trans (cong (inferLay ctx cenv′) (wrapTOps-cons item _ body))
                                (trans (eqW₁ _) (eqW₂ body)))

  ----------------------------------------------------------------------
  -- `RfSafe`, `restrictedFree-anfT`, and `noFloatedRestricted` spine
  -- preservation (`siteReuseSafe-anf`).
  ----------------------------------------------------------------------

  record RfSafe (cenv : CheckEnv) (bound : List String)
                (ren : Ren) (cenv′ : CheckEnv) (bound′ : List String) : Set where
    constructor mkRfSafe
    field
      rfsVar : ∀ x →
               nullBool (if memStr x bound then [] else varRestricted x (lookupEnv cenv x)) ≡ true →
               nullBool (if memStr (renVar ren x) bound′ then []
                         else varRestricted (renVar ren x) (lookupEnv cenv′ (renVar ren x))) ≡ true

  varRestr-same : ∀ x y lg → nullBool (varRestricted x lg) ≡ true → nullBool (varRestricted y lg) ≡ true
  varRestr-same _ _ nothing              _  = refl
  varRestr-same _ _ (just (_ , reuseG))  _  = refl
  varRestr-same _ _ (just (_ , linearG)) ()
  varRestr-same _ _ (just (_ , affineG)) ()

  cenvRel⇒rfSafe : ∀ {n cenv ren cenv′} → CEnvRel n cenv ren cenv′ →
                   RfSafe cenv [] ren cenv′ []
  cenvRel⇒rfSafe (mkCer _ unb lk) = mkRfSafe step
    where
    step : _
    step x eq with lk x
    ... | inj₁ (_ , eqU) rewrite eqU | unb = refl
    ... | inj₂ (lg , j , _ , eqC , eqR , eqC′) rewrite eqC | eqR | eqC′ =
      varRestr-same x (aName j) (just lg) eq

  -- Pushing a `reuseG` target-only binder onto `cenv′` preserves `RfSafe`.
  rfSafe-pushReuse : ∀ {cenv bound ren cenv′ bound′} y l →
                     RfSafe cenv bound ren cenv′ bound′ →
                     RfSafe cenv bound ren ((y , l , reuseG) ∷ cenv′) bound′
  rfSafe-pushReuse {ren = ren} {bound′ = bound′} y _ (mkRfSafe rf) = mkRfSafe step
    where
    step : _
    step x eq with renVar ren x ≟ y
    ... | no  _ = rf x eq
    ... | yes _ with memStr (renVar ren x) bound′
    ...   | true  = refl
    ...   | false = refl

  -- Pushing a fresh target-only binder `(aName k , l , g)` outside `ren`
  -- (`lo ≤ k` under `RenWf lo ren`) preserves `RfSafe` for any `l` and `g`.
  rfSafe-pushFresh : ∀ {lo k cenv bound ren cenv′ bound′} l g →
                     RenWf lo ren → lo ≤ k →
                     RfSafe cenv bound ren cenv′ bound′ →
                     RfSafe cenv bound ren ((aName k , l , g) ∷ cenv′) bound′
  rfSafe-pushFresh {k = k} {ren = ren} _ _ rw lo≤k (mkRfSafe rf) = mkRfSafe step
    where
    step : _
    step x eq with renVar ren x ≟ aName k
    ... | yes eqK = ⊥-elim (renWf-notAt rw lo≤k x eqK)
    ... | no  _   = rf x eq

  -- Pushing ANY target-only binder onto BOTH `cenv′` and `bound′`
  -- preserves `RfSafe` (regardless of grade).
  rfSafe-pushTargetBound : ∀ {cenv bound ren cenv′ bound′} y l g →
                           RfSafe cenv bound ren cenv′ bound′ →
                           RfSafe cenv bound ren ((y , l , g) ∷ cenv′) (y ∷ bound′)
  rfSafe-pushTargetBound {ren = ren} y _ _ (mkRfSafe rf) = mkRfSafe step
    where
    step : _
    step x eq with renVar ren x ≟ y
    ... | yes _ = refl
    ... | no  _ = rf x eq

  -- Pushing a source + target bound binder `(x , k)` under `RenWf k ren`
  -- preserves `RfSafe` for any layout and grade.
  rfSafe-pushBothBound : ∀ {k cenv bound ren cenv′ bound′} x l g →
                         RenWf k ren →
                         RfSafe cenv bound ren cenv′ bound′ →
                         RfSafe ((x , l , g) ∷ cenv) (x ∷ bound) ((x , k) ∷ ren)
                                ((aName k , l , g) ∷ cenv′) (aName k ∷ bound′)
  rfSafe-pushBothBound {k} {ren = ren} {bound′ = bound′} x _ _ rw (mkRfSafe rf) = mkRfSafe step
    where
    hitMem : ∀ {b} → memStr (aName k) (aName k ∷ b) ≡ true
    hitMem with aName k ≟ aName k
    ... | yes _ = refl
    ... | no ¬p = ⊥-elim (¬p refl)

    step : _
    step z eq with z ≟ x
    ... | yes _ rewrite hitMem {bound′} = refl
    ... | no  _ with renVar ren z ≟ aName k
    ...   | yes eqK = ⊥-elim (renWf-notAt rw ≤-refl z eqK)
    ...   | no  _   = rf z eq

  restrictedFree-boundExtMid : ∀ env y l g pre bound t →
                               restrictedFree ((y , l , g) ∷ env) (pre ++ y ∷ bound) t
                               ≡ restrictedFree env (pre ++ y ∷ bound) t
  restrictedFree-boundExtMid env y l g pre bound = go pre
    where
    hit : ∀ bs → memStr y (bs ++ y ∷ bound) ≡ true
    hit [] with y ≟ y
    ... | yes _ = refl
    ... | no ¬p = ⊥-elim (¬p refl)
    hit (w ∷ ws) with y ≟ w
    ... | yes _ = refl
    ... | no  _ = hit ws

    varStep : ∀ b x →
              (if memStr x (b ++ y ∷ bound) then [] else varRestricted x (lookupEnv ((y , l , g) ∷ env) x))
              ≡ (if memStr x (b ++ y ∷ bound) then [] else varRestricted x (lookupEnv env x))
    varStep b x with x ≟ y
    ... | no  _   = refl
    ... | yes x≡y rewrite x≡y | hit b = refl

    mutual
      go : ∀ b t →
           restrictedFree ((y , l , g) ∷ env) (b ++ y ∷ bound) t
           ≡ restrictedFree env (b ++ y ∷ bound) t
      go b (Var x)            = varStep b x
      go _ Ze                 = refl
      go _ Tt                 = refl
      go _ Abort              = refl
      go b (Su u)             = go b u
      go b (Uncons u)         = go b u
      go b (Pair t₁ t₂)       = cong₂ _++_ (go b t₁) (go b t₂)
      go b (Let x _ _ v bd)   = cong₂ _++_ (go b v) (go (x ∷ b) bd)
      go b (Letp x₁ x₂ e bd)  = cong₂ _++_ (go b e) (go (x₂ ∷ x₁ ∷ b) bd)
      go b (Call _ ts)        = goL b ts
      go b (Con _ _ ts)       = goL b ts
      go b (Wrd _ _ ts)       = goL b ts
      go b (Stream sd cs _)   = cong₂ _++_ (goC b cs) (go b sd)
      go b (Match s arms)     = cong₂ _++_ (go b s) (goA b arms)

      goL : ∀ b ts →
            restrictedFreeList ((y , l , g) ∷ env) (b ++ y ∷ bound) ts
            ≡ restrictedFreeList env (b ++ y ∷ bound) ts
      goL _ []       = refl
      goL b (t ∷ ts) = cong₂ _++_ (go b t) (goL b ts)

      goC : ∀ b cs →
            restrictedFreeCaps ((y , l , g) ∷ env) (b ++ y ∷ bound) cs
            ≡ restrictedFreeCaps env (b ++ y ∷ bound) cs
      goC _ []            = refl
      goC b ((_ , t) ∷ cs) = cong₂ _++_ (go b t) (goC b cs)

      goA : ∀ b arms →
            restrictedFreeArms ((y , l , g) ∷ env) (b ++ y ∷ bound) arms
            ≡ restrictedFreeArms env (b ++ y ∷ bound) arms
      goA _ [] = refl
      goA b (arm _ ns tm ∷ as)
        rewrite sym (++-assoc ns b (y ∷ bound)) =
        cong₂ _++_ (go (ns ++ b) tm) (goA b as)

  restrictedFree-boundExt : ∀ env y l g bound t →
                            restrictedFree ((y , l , g) ∷ env) (y ∷ bound) t
                            ≡ restrictedFree env (y ∷ bound) t
  restrictedFree-boundExt env y l g = restrictedFree-boundExtMid env y l g []

  data SpineBound : CheckEnv → List String → CheckEnv → List String → Set where
    sbBase : ∀ {e b} → SpineBound e b e b
    sbPush : ∀ {e₀ b₀ e₁ b₁} y l g →
             SpineBound e₀ b₀ e₁ b₁ →
             SpineBound e₀ b₀ ((y , l , g) ∷ e₁) (y ∷ b₁)

  rfSafe-spineBound : ∀ {cenv bound ren e₀ b₀ e₁ b₁} →
                      SpineBound e₀ b₀ e₁ b₁ →
                      RfSafe cenv bound ren e₀ b₀ →
                      RfSafe cenv bound ren e₁ b₁
  rfSafe-spineBound sbBase           rfs = rfs
  rfSafe-spineBound (sbPush y l g s) rfs =
    rfSafe-pushTargetBound y l g (rfSafe-spineBound s rfs)

  tailBounds : List String → Term → List String
  tailBounds b (Let y erasedL _ _ body) = tailBounds (y ∷ b) body
  tailBounds b (Let y _       _ _ body) = tailBounds (y ∷ b) body
  tailBounds b (Letp x₁ x₂ _ body)      = tailBounds (x₂ ∷ x₁ ∷ b) body
  tailBounds b _                        = b

  tailBounds-live : ∀ b y gy vy v2 → ∀ {ly} → ly ≢ erasedL →
                    tailBounds b (Let y ly gy vy v2) ≡ tailBounds (y ∷ b) v2
  tailBounds-live _ _ _ _ _ {erasedL}     neq = ⊥-elim (neq refl)
  tailBounds-live b y _ _ v2 {natL}       _   = refl
  tailBounds-live b y _ _ v2 {unitL}      _   = refl
  tailBounds-live b y _ _ v2 {opaqueL}    _   = refl
  tailBounds-live b y _ _ v2 {pairL _ _}  _   = refl
  tailBounds-live b y _ _ v2 {streamL _}  _   = refl
  tailBounds-live b y _ _ v2 {dataL _}    _   = refl
  tailBounds-live b y _ _ v2 {u8L}        _   = refl
  tailBounds-live b y _ _ v2 {u32L}       _   = refl
  tailBounds-live b y _ _ v2 {u64L}       _   = refl
  tailBounds-live b y _ _ v2 {i64L}       _   = refl
  tailBounds-live b y _ _ v2 {wboolL}     _   = refl
  tailBounds-live b y _ _ v2 {optL _}     _   = refl

  tailBounds-base : ∀ {c} b → NotLet c → tailBounds b c ≡ b
  tailBounds-base {Let _ _ _ _ _}  _ (nl , _) = ⊥-elim (nl refl)
  tailBounds-base {Letp _ _ _ _}   _ (_ , np) = ⊥-elim (np refl)
  tailBounds-base {Var _}          _ _        = refl
  tailBounds-base {Ze}             _ _        = refl
  tailBounds-base {Tt}             _ _        = refl
  tailBounds-base {Abort}          _ _        = refl
  tailBounds-base {Su _}           _ _        = refl
  tailBounds-base {Uncons _}       _ _        = refl
  tailBounds-base {Pair _ _}       _ _        = refl
  tailBounds-base {Con _ _ _}      _ _        = refl
  tailBounds-base {Wrd _ _ _}      _ _        = refl
  tailBounds-base {Call _ _}       _ _        = refl
  tailBounds-base {Stream _ _ _}   _ _        = refl
  tailBounds-base {Match _ _}      _ _        = refl

  tailComp-spineBound′ : ∀ {lo hi rhs} ctx e₀ b₀ →
                         SpineRange lo hi rhs →
                         SpineBound e₀ b₀ (proj₁ (tailComp ctx e₀ rhs)) (tailBounds b₀ rhs) ×
                         (∀ x lay g body →
                          nullBool (restrictedFree e₀ b₀ rhs) ≡ true →
                          nullBool (restrictedFree ((x , lay , g) ∷ proj₁ (tailComp ctx e₀ rhs))
                                     (x ∷ tailBounds b₀ rhs) body) ≡ true →
                          nullBool (restrictedFree e₀ b₀ (flatLet x lay g rhs body)) ≡ true)
  tailComp-spineBound′ ctx e₀ b₀ (srBase {c} nl)
    rewrite tailComp-base ctx e₀ nl
          | tailBounds-base b₀ nl =
    sbBase , step
    where
    step : ∀ x lay g body →
           nullBool (restrictedFree e₀ b₀ c) ≡ true →
           nullBool (restrictedFree ((x , lay , g) ∷ e₀) (x ∷ b₀) body) ≡ true →
           nullBool (restrictedFree e₀ b₀ (flatLet x lay g c body)) ≡ true
    step x lay g body okC okB rewrite flatLet-base x lay g body nl =
      let okB₀ = trans (cong nullBool (sym (restrictedFree-boundExt e₀ x lay g b₀ body))) okB
      in trans (nullBool-++ (restrictedFree e₀ b₀ c) (restrictedFree e₀ (x ∷ b₀) body))
               (∧-intro okC okB₀)
  tailComp-spineBound′ ctx e₀ b₀ (srErased {j} {gy} {v2} _ _ srR) =
    let e₁ = (aName j , erasedL , gy) ∷ e₀
        b₁ = aName j ∷ b₀
        sb , stepR = tailComp-spineBound′ ctx e₁ b₁ srR
    in sbPushVec sb , step stepR
    where
    e₁ = (aName j , erasedL , gy) ∷ e₀
    b₁ = aName j ∷ b₀
    sbPushVec : ∀ {ef bf} → SpineBound e₁ b₁ ef bf → SpineBound e₀ b₀ ef bf
    sbPushVec sbBase             = sbPush (aName j) erasedL gy sbBase
    sbPushVec (sbPush y l g sb′) = sbPush y l g (sbPushVec sb′)

    step : _ → _
    step stepR x lay g body okRhs okB =
      let okV2₁   = trans (cong nullBool (restrictedFree-boundExt e₀ (aName j) erasedL gy b₀ v2)) okRhs
          okFlat₁ = stepR x lay g body okV2₁ okB
      in trans (cong nullBool (sym (restrictedFree-boundExt e₀ (aName j) erasedL gy b₀ (flatLet x lay g v2 body)))) okFlat₁
  tailComp-spineBound′ ctx e₀ b₀ (srLet {j} {ly} {gy} {vy} {v2} ly≢ _ _ srR)
    rewrite tailComp-live ctx e₀ (aName j) gy vy v2 ly≢
          | tailBounds-live b₀ (aName j) gy vy v2 ly≢ =
    let e₁ = (aName j , ly , gy) ∷ e₀
        b₁ = aName j ∷ b₀
        sb , stepR = tailComp-spineBound′ ctx e₁ b₁ srR
    in sbPushVec sb , step stepR
    where
    e₁ = (aName j , ly , gy) ∷ e₀
    b₁ = aName j ∷ b₀
    sbPushVec : ∀ {ef bf} → SpineBound e₁ b₁ ef bf → SpineBound e₀ b₀ ef bf
    sbPushVec sbBase             = sbPush (aName j) ly gy sbBase
    sbPushVec (sbPush y l g sb′) = sbPush y l g (sbPushVec sb′)

    step : _ → _
    step stepR x lay g body okRhs okB
      rewrite flatLet-live x lay g (aName j) gy vy v2 body ly≢ =
      let eqSplit = trans (sym (nullBool-++ (restrictedFree e₀ b₀ vy) (restrictedFree e₀ b₁ v2))) okRhs
          okVy    = ∧-elim1 (nullBool (restrictedFree e₀ b₀ vy)) _ eqSplit
          okV2₀   = ∧-elim2 (nullBool (restrictedFree e₀ b₀ vy)) _ eqSplit
          okV2₁   = trans (cong nullBool (restrictedFree-boundExt e₀ (aName j) ly gy b₀ v2)) okV2₀
          okFlat₁ = stepR x lay g body okV2₁ okB
          okFlat₀ = trans (cong nullBool (sym (restrictedFree-boundExt e₀ (aName j) ly gy b₀ (flatLet x lay g v2 body)))) okFlat₁
      in trans (nullBool-++ (restrictedFree e₀ b₀ vy) (restrictedFree e₀ b₁ (flatLet x lay g v2 body)))
               (∧-intro okVy okFlat₀)
  tailComp-spineBound′ ctx e₀ b₀ (srLetp {ja} {jb} {e} {v2} _ _ _ _ srR) =
    let la , lb = pairLayouts (inferLay ctx e₀ e)
        e₁a     = (aName ja , la , affineG) ∷ e₀
        e₁      = (aName jb , lb , affineG) ∷ e₁a
        b₁      = aName jb ∷ aName ja ∷ b₀
        sb , stepR = tailComp-spineBound′ ctx e₁ b₁ srR
    in sbPushVec sb , step stepR
    where
    la  = proj₁ (pairLayouts (inferLay ctx e₀ e))
    lb  = proj₂ (pairLayouts (inferLay ctx e₀ e))
    e₁a = (aName ja , la , affineG) ∷ e₀
    e₁  = (aName jb , lb , affineG) ∷ e₁a
    b₁  = aName jb ∷ aName ja ∷ b₀
    sbPushVec : ∀ {ef bf} → SpineBound e₁ b₁ ef bf → SpineBound e₀ b₀ ef bf
    sbPushVec sbBase             = sbPush (aName jb) lb affineG (sbPush (aName ja) la affineG sbBase)
    sbPushVec (sbPush y l g sb′) = sbPush y l g (sbPushVec sb′)

    ext2 : ∀ tm → restrictedFree e₁ b₁ tm ≡ restrictedFree e₀ b₁ tm
    ext2 tm =
      trans (restrictedFree-boundExt e₁a (aName jb) lb affineG (aName ja ∷ b₀) tm)
            (restrictedFree-boundExtMid e₀ (aName ja) la affineG (aName jb ∷ []) b₀ tm)

    step : _ → _
    step stepR x lay g body okRhs okB =
      let eqSplit = trans (sym (nullBool-++ (restrictedFree e₀ b₀ e) (restrictedFree e₀ b₁ v2))) okRhs
          okE     = ∧-elim1 (nullBool (restrictedFree e₀ b₀ e)) _ eqSplit
          okV2₀   = ∧-elim2 (nullBool (restrictedFree e₀ b₀ e)) _ eqSplit
          okV2₁   = trans (cong nullBool (ext2 v2)) okV2₀
          okFlat₁ = stepR x lay g body okV2₁ okB
          okFlat₀ = trans (cong nullBool (sym (ext2 (flatLet x lay g v2 body)))) okFlat₁
      in trans (nullBool-++ (restrictedFree e₀ b₀ e) (restrictedFree e₀ b₁ (flatLet x lay g v2 body)))
               (∧-intro okE okFlat₀)

  anfTOneBounds : OpKind → CheckCtx → CheckEnv → List String → Ren → ℕ → Term → List String
  anfTOneBounds _ _ _ b _ _ (Var _)      = b
  anfTOneBounds _ _ _ b _ _ Ze           = b
  anfTOneBounds _ _ _ b _ _ Tt           = b
  anfTOneBounds _ _ _ b _ _ (Con _ _ []) = b
  anfTOneBounds _ _ _ b _ _ (Wrd _ _ []) = b
  anfTOneBounds _ ctx cenv′ b ren n t    =
    let t′ , k = anfT ctx cenv′ ren n t
    in aName k ∷ tailBounds b t′

  anfTListBounds : CheckCtx → CheckEnv → List String → Ren → ℕ → List Term → List String
  anfTListBounds _   _     b _   _ []       = b
  anfTListBounds ctx cenv′ b ren n (t ∷ ts) =
    let _ , _ , cenv₁ , n₁ = anfTOne opK ctx cenv′ ren n t
    in anfTListBounds ctx cenv₁ (anfTOneBounds opK ctx cenv′ b ren n t) ren n₁ ts

  anfTCapsBounds : CheckCtx → CheckEnv → List String → Ren → ℕ → ℕ → List (String × Term) → List String
  anfTCapsBounds _   _     b _   _  _ []            = b
  anfTCapsBounds ctx cenv′ b ren ix n ((_ , t) ∷ cs) =
    let _ , _ , cenv₁ , n₁ = anfTOne opK ctx cenv′ ren n t
    in anfTCapsBounds ctx cenv₁ (anfTOneBounds opK ctx cenv′ b ren n t) ren (suc ix) n₁ cs

  rfAtomBounded-push : ∀ {lo m at} l g env b →
                       lo ≤ m → AtomBounded lo at →
                       restrictedFree ((aName m , l , g) ∷ env) (aName m ∷ b) at
                       ≡ restrictedFree env b at
  rfAtomBounded-push {m = m} _ _ _ _ _ abUnbound with unboundSym ≟ aName m
  ... | yes eq = ⊥-elim (unbound≢aName {m} eq)
  ... | no  _  = refl
  rfAtomBounded-push {m = m} _ _ _ _ lo≤m (abAnf {k} k<lo) with aName k ≟ aName m
  ... | yes eq = ⊥-elim (<⇒≢ (≤-trans k<lo lo≤m) (aName-inj eq))
  ... | no  _  = refl
  rfAtomBounded-push _ _ _ _ _ abZe  = refl
  rfAtomBounded-push _ _ _ _ _ abTt  = refl
  rfAtomBounded-push _ _ _ _ _ abCon = refl
  rfAtomBounded-push _ _ _ _ _ abWrd = refl

  rfAtomBounded-spine : ∀ {lo hi at rhs} ctx env b →
                        SpineRange lo hi rhs → AtomBounded lo at →
                        restrictedFree (proj₁ (tailComp ctx env rhs)) (tailBounds b rhs) at
                        ≡ restrictedFree env b at
  rfAtomBounded-spine ctx env b (srBase nl) _
    rewrite tailComp-base ctx env nl | tailBounds-base b nl = refl
  rfAtomBounded-spine ctx env b (srErased {j} {gy} lo≤j _ srR) ab =
    trans (rfAtomBounded-spine ctx ((aName j , erasedL , gy) ∷ env) (aName j ∷ b) srR ab)
          (rfAtomBounded-push erasedL gy env b lo≤j ab)
  rfAtomBounded-spine ctx env b (srLet {j} {ly} {gy} {vy} {v2} ly≢ lo≤j _ srR) ab
    rewrite tailComp-live ctx env (aName j) gy vy v2 ly≢
          | tailBounds-live b (aName j) gy vy v2 ly≢ =
    trans (rfAtomBounded-spine ctx ((aName j , ly , gy) ∷ env) (aName j ∷ b) srR ab)
          (rfAtomBounded-push ly gy env b lo≤j ab)
  rfAtomBounded-spine ctx env b (srLetp {ja} {jb} {e} lo≤a _ lo≤b _ srR) ab =
    let la , lb = pairLayouts (inferLay ctx env e)
    in trans (rfAtomBounded-spine ctx ((aName jb , lb , affineG) ∷ (aName ja , la , affineG) ∷ env)
                (aName jb ∷ aName ja ∷ b) srR ab)
             (trans (rfAtomBounded-push lb affineG ((aName ja , la , affineG) ∷ env) (aName ja ∷ b) lo≤b ab)
                    (rfAtomBounded-push la affineG env b lo≤a ab))

  rfAtomBounded-anfTOne : ∀ {n cenv₁ ren at} kind ctx b₁ t →
                          AtomBounded n at →
                          let _ , _ , cenv₂ , _ = anfTOne kind ctx cenv₁ ren n t
                              b₂ = anfTOneBounds kind ctx cenv₁ b₁ ren n t
                          in restrictedFree cenv₂ b₂ at ≡ restrictedFree cenv₁ b₁ at
  rfAtomBounded-anfTOne _ _ _ (Var _)           _  = refl
  rfAtomBounded-anfTOne _ _ _ Ze                _  = refl
  rfAtomBounded-anfTOne _ _ _ Tt                _  = refl
  rfAtomBounded-anfTOne _ _ _ (Con _ _ [])      _  = refl
  rfAtomBounded-anfTOne _ _ _ (Wrd _ _ [])      _  = refl
  rfAtomBounded-anfTOne {n} {cenv₁} {ren} kind ctx b₁ (Con d c (a ∷ r)) ab =
    let n≤k , sr = anfT-range ctx cenv₁ ren n (Con d c (a ∷ r))
    in trans (rfAtomBounded-push _ _ _ _ n≤k ab) (rfAtomBounded-spine ctx cenv₁ b₁ sr ab)
  rfAtomBounded-anfTOne {n} {cenv₁} {ren} kind ctx b₁ (Wrd l o (a ∷ r)) ab =
    let n≤k , sr = anfT-range ctx cenv₁ ren n (Wrd l o (a ∷ r))
    in trans (rfAtomBounded-push _ _ _ _ n≤k ab) (rfAtomBounded-spine ctx cenv₁ b₁ sr ab)
  rfAtomBounded-anfTOne {n} {cenv₁} {ren} kind ctx b₁ (Let x l g v bd) ab =
    let n≤k , sr = anfT-range ctx cenv₁ ren n (Let x l g v bd)
    in trans (rfAtomBounded-push _ _ _ _ n≤k ab) (rfAtomBounded-spine ctx cenv₁ b₁ sr ab)
  rfAtomBounded-anfTOne {n} {cenv₁} {ren} kind ctx b₁ (Letp x y e bd) ab =
    let n≤k , sr = anfT-range ctx cenv₁ ren n (Letp x y e bd)
    in trans (rfAtomBounded-push _ _ _ _ n≤k ab) (rfAtomBounded-spine ctx cenv₁ b₁ sr ab)
  rfAtomBounded-anfTOne {n} {cenv₁} {ren} kind ctx b₁ (Su u) ab =
    let n≤k , sr = anfT-range ctx cenv₁ ren n (Su u)
    in trans (rfAtomBounded-push _ _ _ _ n≤k ab) (rfAtomBounded-spine ctx cenv₁ b₁ sr ab)
  rfAtomBounded-anfTOne {n} {cenv₁} {ren} kind ctx b₁ (Pair a b) ab =
    let n≤k , sr = anfT-range ctx cenv₁ ren n (Pair a b)
    in trans (rfAtomBounded-push _ _ _ _ n≤k ab) (rfAtomBounded-spine ctx cenv₁ b₁ sr ab)
  rfAtomBounded-anfTOne {n} {cenv₁} {ren} kind ctx b₁ (Call f ts) ab =
    let n≤k , sr = anfT-range ctx cenv₁ ren n (Call f ts)
    in trans (rfAtomBounded-push _ _ _ _ n≤k ab) (rfAtomBounded-spine ctx cenv₁ b₁ sr ab)
  rfAtomBounded-anfTOne {n} {cenv₁} {ren} kind ctx b₁ (Uncons u) ab =
    let n≤k , sr = anfT-range ctx cenv₁ ren n (Uncons u)
    in trans (rfAtomBounded-push _ _ _ _ n≤k ab) (rfAtomBounded-spine ctx cenv₁ b₁ sr ab)
  rfAtomBounded-anfTOne {n} {cenv₁} {ren} kind ctx b₁ Abort ab =
    let n≤k , sr = anfT-range ctx cenv₁ ren n Abort
    in trans (rfAtomBounded-push _ _ _ _ n≤k ab) (rfAtomBounded-spine ctx cenv₁ b₁ sr ab)
  rfAtomBounded-anfTOne {n} {cenv₁} {ren} kind ctx b₁ (Stream s c st) ab =
    let n≤k , sr = anfT-range ctx cenv₁ ren n (Stream s c st)
    in trans (rfAtomBounded-push _ _ _ _ n≤k ab) (rfAtomBounded-spine ctx cenv₁ b₁ sr ab)
  rfAtomBounded-anfTOne {n} {cenv₁} {ren} kind ctx b₁ (Match s as) ab =
    let n≤k , sr = anfT-range ctx cenv₁ ren n (Match s as)
    in trans (rfAtomBounded-push _ _ _ _ n≤k ab) (rfAtomBounded-spine ctx cenv₁ b₁ sr ab)

  rfAtomBounded-anfTList : ∀ {n at} ctx cenv₁ b₁ ren ts →
                           AtomBounded n at →
                           let _ , _ , cenv₂ , _ = anfTList ctx cenv₁ ren n ts
                               b₂ = anfTListBounds ctx cenv₁ b₁ ren n ts
                           in restrictedFree cenv₂ b₂ at ≡ restrictedFree cenv₁ b₁ at
  rfAtomBounded-anfTList _   _     _  _   []       _  = refl
  rfAtomBounded-anfTList {n} ctx cenv₁ b₁ ren (t ∷ ts) ab =
    let _ , _ , cenv_t , n_t = anfTOne opK ctx cenv₁ ren n t
        b_t = anfTOneBounds opK ctx cenv₁ b₁ ren n t
        n≤n_t = anfTOne-≤ opK ctx cenv₁ ren n t
    in trans (rfAtomBounded-anfTList ctx cenv_t b_t ren ts (atomBounded-weaken n≤n_t ab))
             (rfAtomBounded-anfTOne opK ctx b₁ t ab)
    where
    anfTOne-≤ : ∀ knd ct ce rn m u → m ≤ proj₂ (proj₂ (proj₂ (anfTOne knd ct ce rn m u)))
    anfTOne-≤ knd ct ce rn m u with viewAnfTOne knd ct ce rn m u
    ... | atovReady _ _ eq₁ _ rewrite eq₁ = ≤-refl
    ... | atovBind eq₁ _      rewrite eq₁ = m≤n⇒m≤1+n (proj₁ (anfT-range ct ce rn m u))

  rfAtomBounded-anfTCaps : ∀ {n at} ctx cenv₁ b₁ ren ix cs →
                           AtomBounded n at →
                           let _ , _ , cenv₂ , _ = anfTCaps ctx cenv₁ ren ix n cs
                               b₂ = anfTCapsBounds ctx cenv₁ b₁ ren ix n cs
                           in restrictedFree cenv₂ b₂ at ≡ restrictedFree cenv₁ b₁ at
  rfAtomBounded-anfTCaps _   _     _  _   _  []            _  = refl
  rfAtomBounded-anfTCaps {n} ctx cenv₁ b₁ ren ix ((_ , t) ∷ cs) ab =
    let _ , _ , cenv_t , n_t = anfTOne opK ctx cenv₁ ren n t
        b_t = anfTOneBounds opK ctx cenv₁ b₁ ren n t
        n≤n_t = anfTOne-≤ opK ctx cenv₁ ren n t
    in trans (rfAtomBounded-anfTCaps ctx cenv_t b_t ren (suc ix) cs (atomBounded-weaken n≤n_t ab))
             (rfAtomBounded-anfTOne opK ctx b₁ t ab)
    where
    anfTOne-≤ : ∀ knd ct ce rn m u → m ≤ proj₂ (proj₂ (proj₂ (anfTOne knd ct ce rn m u)))
    anfTOne-≤ knd ct ce rn m u with viewAnfTOne knd ct ce rn m u
    ... | atovReady _ _ eq₁ _ rewrite eq₁ = ≤-refl
    ... | atovBind eq₁ _      rewrite eq₁ = m≤n⇒m≤1+n (proj₁ (anfT-range ct ce rn m u))

  rfCapsBounded-anfTOne : ∀ {n cenv₁ ren acs} kind ctx b₁ t →
                          All (λ (_ , at) → AtomBounded n at) acs →
                          let _ , _ , cenv₂ , _ = anfTOne kind ctx cenv₁ ren n t
                              b₂ = anfTOneBounds kind ctx cenv₁ b₁ ren n t
                          in restrictedFreeCaps cenv₂ b₂ acs ≡ restrictedFreeCaps cenv₁ b₁ acs
  rfCapsBounded-anfTOne _    _   _  _ all[]            = refl
  rfCapsBounded-anfTOne kind ctx b₁ t (ab ∷ₐ rest) =
    cong₂ _++_ (rfAtomBounded-anfTOne kind ctx b₁ t ab)
               (rfCapsBounded-anfTOne kind ctx b₁ t rest)

  memStr-++′ : ∀ z xs ys → memStr z (xs ++ ys) ≡ (memStr z xs ∨ memStr z ys)
  memStr-++′ _ []       _  = refl
  memStr-++′ z (y ∷ xs) ys with z ≟ y
  ... | yes _ = refl
  ... | no  _ = memStr-++′ z xs ys

  ∨-trueʳ′ : ∀ b → (b ∨ true) ≡ true
  ∨-trueʳ′ false = refl
  ∨-trueʳ′ true  = refl

  memStr-swapMid′ : ∀ ns x b z → memStr z (ns ++ x ∷ b) ≡ memStr z (x ∷ ns ++ b)
  memStr-swapMid′ ns x b z rewrite memStr-++′ z ns (x ∷ b) with z ≟ x
  ... | yes _ = ∨-trueʳ′ (memStr z ns)
  ... | no  _ = sym (memStr-++′ z ns b)

  rfSafe-swapBounds : ∀ {cenv ren cenv′} pre b pre′ b′ x k →
                      RfSafe cenv (pre ++ x ∷ b) ren cenv′ (pre′ ++ aName k ∷ b′) →
                      RfSafe cenv (x ∷ pre ++ b) ren cenv′ (aName k ∷ pre′ ++ b′)
  rfSafe-swapBounds {ren = ren} pre b pre′ b′ x k (mkRfSafe rf) = mkRfSafe step
    where
    step : _
    step z eq
      rewrite sym (memStr-swapMid′ pre′ (aName k) b′ (renVar ren z)) =
      rf z (subst (λ m → nullBool (if m then [] else _) ≡ true) (sym (memStr-swapMid′ pre x b z)) eq)

  rfSafe-pushArmEnv : ∀ {n cenv bound ren cenv′ bound′} ns lays mgs →
                      RenWf n ren →
                      RfSafe cenv bound ren cenv′ bound′ →
                      let ren′ , ns′ , _ = bindRenList ren n ns
                      in RfSafe (pushArmEnv cenv ns lays mgs) (ns ++ bound)
                                ren′ (pushArmEnv cenv′ ns′ lays mgs) (ns′ ++ bound′)
  rfSafe-pushArmEnv []       _    _               _  rfs = rfs
  rfSafe-pushArmEnv {n} {bound = bound} {ren = ren} {bound′ = bound′} (x ∷ ns) lays nothing rw rfs =
    let l , ls = peelLay lays
    in rfSafe-swapBounds ns bound (proj₁ (proj₂ (bindRenList ((x , n) ∷ ren) (suc n) ns))) bound′ x n
         (rfSafe-pushArmEnv ns ls nothing (renWf-push x rw) (rfSafe-pushBothBound x l reuseG rw rfs))
  rfSafe-pushArmEnv {n} {bound = bound} {ren = ren} {bound′ = bound′} (x ∷ ns) lays (just []) rw rfs =
    let l , ls = peelLay lays
    in rfSafe-swapBounds ns bound (proj₁ (proj₂ (bindRenList ((x , n) ∷ ren) (suc n) ns))) bound′ x n
         (rfSafe-pushArmEnv ns ls (just []) (renWf-push x rw) (rfSafe-pushBothBound x l reuseG rw rfs))
  rfSafe-pushArmEnv {n} {bound = bound} {ren = ren} {bound′ = bound′} (x ∷ ns) lays (just (g ∷ gs)) rw rfs =
    let l , ls = peelLay lays
    in rfSafe-swapBounds ns bound (proj₁ (proj₂ (bindRenList ((x , n) ∷ ren) (suc n) ns))) bound′ x n
         (rfSafe-pushArmEnv ns ls (just gs) (renWf-push x rw) (rfSafe-pushBothBound x l g rw rfs))

  restrictedFree-sameMem : ∀ env {b₁ b₂} tm →
                           (∀ z → memStr z b₁ ≡ memStr z b₂) →
                           restrictedFree env b₁ tm ≡ restrictedFree env b₂ tm
  restrictedFree-sameMem env = go
    where
    stepB : ∀ y {d₁ d₂} → (∀ z → memStr z d₁ ≡ memStr z d₂) →
            (∀ z → memStr z (y ∷ d₁) ≡ memStr z (y ∷ d₂))
    stepB y eq z with z ≟ y
    ... | yes _ = refl
    ... | no  _ = eq z

    stepBs : ∀ ns {d₁ d₂} → (∀ z → memStr z d₁ ≡ memStr z d₂) →
             (∀ z → memStr z (ns ++ d₁) ≡ memStr z (ns ++ d₂))
    stepBs []       eq = eq
    stepBs (y ∷ ns) eq = stepB y (stepBs ns eq)

    mutual
      go : ∀ {d₁ d₂} tm → (∀ z → memStr z d₁ ≡ memStr z d₂) →
           restrictedFree env d₁ tm ≡ restrictedFree env d₂ tm
      go (Var x) eq rewrite eq x = refl
      go Ze      _  = refl
      go Tt      _  = refl
      go Abort   _  = refl
      go (Su u)     eq = go u eq
      go (Uncons u) eq = go u eq
      go (Pair a b) eq = cong₂ _++_ (go a eq) (go b eq)
      go (Let x _ _ v bd) eq = cong₂ _++_ (go v eq) (go bd (stepB x eq))
      go (Letp a b e bd) eq = cong₂ _++_ (go e eq) (go bd (stepB b (stepB a eq)))
      go (Call _ ts) eq = goL ts eq
      go (Con _ _ ts) eq = goL ts eq
      go (Wrd _ _ ts) eq = goL ts eq
      go (Stream sd cs _) eq = cong₂ _++_ (goC cs eq) (go sd eq)
      go (Match s arms) eq = cong₂ _++_ (go s eq) (goA arms eq)

      goL : ∀ {d₁ d₂} ts → (∀ z → memStr z d₁ ≡ memStr z d₂) →
            restrictedFreeList env d₁ ts ≡ restrictedFreeList env d₂ ts
      goL []       _  = refl
      goL (t ∷ ts) eq = cong₂ _++_ (go t eq) (goL ts eq)

      goC : ∀ {d₁ d₂} cs → (∀ z → memStr z d₁ ≡ memStr z d₂) →
            restrictedFreeCaps env d₁ cs ≡ restrictedFreeCaps env d₂ cs
      goC []            _  = refl
      goC ((_ , t) ∷ cs) eq = cong₂ _++_ (go t eq) (goC cs eq)

      goA : ∀ {d₁ d₂} as → (∀ z → memStr z d₁ ≡ memStr z d₂) →
            restrictedFreeArms env d₁ as ≡ restrictedFreeArms env d₂ as
      goA []                _  = refl
      goA (arm _ ns tm ∷ as) eq = cong₂ _++_ (go tm (stepBs ns eq)) (goA as eq)

  restrictedFree-pushArmIgnore : ∀ env ns lays mgs bound tm →
                                 restrictedFree (pushArmEnv env ns lays mgs) (ns ++ bound) tm
                                 ≡ restrictedFree env (ns ++ bound) tm
  restrictedFree-pushArmIgnore _   []       _    _               _     _  = refl
  restrictedFree-pushArmIgnore env (x ∷ ns) lays nothing         bound tm =
    let l , ls = peelLay lays
        e₁     = (x , l , reuseG) ∷ env
    in trans (restrictedFree-sameMem (pushArmEnv e₁ ns ls nothing) tm (λ z → sym (memStr-swapMid′ ns x bound z)))
             (trans (restrictedFree-pushArmIgnore e₁ ns ls nothing (x ∷ bound) tm)
                    (trans (restrictedFree-sameMem e₁ tm (memStr-swapMid′ ns x bound))
                           (restrictedFree-boundExt env x l reuseG (ns ++ bound) tm)))
  restrictedFree-pushArmIgnore env (x ∷ ns) lays (just [])       bound tm =
    let l , ls = peelLay lays
        e₁     = (x , l , reuseG) ∷ env
    in trans (restrictedFree-sameMem (pushArmEnv e₁ ns ls (just [])) tm (λ z → sym (memStr-swapMid′ ns x bound z)))
             (trans (restrictedFree-pushArmIgnore e₁ ns ls (just []) (x ∷ bound) tm)
                    (trans (restrictedFree-sameMem e₁ tm (memStr-swapMid′ ns x bound))
                           (restrictedFree-boundExt env x l reuseG (ns ++ bound) tm)))
  restrictedFree-pushArmIgnore env (x ∷ ns) lays (just (g ∷ gs)) bound tm =
    let l , ls = peelLay lays
        e₁     = (x , l , g) ∷ env
    in trans (restrictedFree-sameMem (pushArmEnv e₁ ns ls (just gs)) tm (λ z → sym (memStr-swapMid′ ns x bound z)))
             (trans (restrictedFree-pushArmIgnore e₁ ns ls (just gs) (x ∷ bound) tm)
                    (trans (restrictedFree-sameMem e₁ tm (memStr-swapMid′ ns x bound))
                           (restrictedFree-boundExt env x l g (ns ++ bound) tm)))

  -- Unconditional `nullBool (restrictedFree ...)` preservation on the
  -- whole normalized term `proj₁ (anfT ...)`.
  mutual
    restrictedFree-anfT : ∀ {n cenv bound ren cenv′ bound′} ctx t →
                          RenWf n ren →
                          RfSafe cenv bound ren cenv′ bound′ →
                          nullBool (restrictedFree cenv bound t) ≡ true →
                          nullBool (restrictedFree cenv′ bound′ (proj₁ (anfT ctx cenv′ ren n t))) ≡ true
    restrictedFree-anfT _ (Var x) _ (mkRfSafe rf) eq = rf x eq
    restrictedFree-anfT _ Ze      _ _             _  = refl
    restrictedFree-anfT _ Tt      _ _             _  = refl
    restrictedFree-anfT _ Abort   _ _             _  = refl
    restrictedFree-anfT {n} {cenv} {bound} {ren} {cenv′} {bound′} ctx (Let x lay g v body) rw rfs eq
      with isErasedLay lay
    ... | yes _ =
      let eqSplit = trans (sym (nullBool-++ (restrictedFree cenv bound v) (restrictedFree cenv (x ∷ bound) body))) eq
          okB₀    = ∧-elim2 (nullBool (restrictedFree cenv bound v)) _ eqSplit
          okB₁    = trans (cong nullBool (restrictedFree-boundExt cenv x erasedL g bound body)) okB₀
          rfs₁    = rfSafe-pushBothBound x erasedL g rw rfs
          okB₂    = restrictedFree-anfT ctx body (renWf-push x rw) rfs₁ okB₁
          b′      = proj₁ (anfT ctx ((aName n , erasedL , g) ∷ cenv′) ((x , n) ∷ ren) (suc n) body)
      in trans (cong nullBool (sym (restrictedFree-boundExt cenv′ (aName n) erasedL g bound′ b′))) okB₂
    ... | no _ =
      let eqSplit      = trans (sym (nullBool-++ (restrictedFree cenv bound v) (restrictedFree cenv (x ∷ bound) body))) eq
          okV          = ∧-elim1 (nullBool (restrictedFree cenv bound v)) _ eqSplit
          okB₀         = ∧-elim2 (nullBool (restrictedFree cenv bound v)) _ eqSplit
          okB₁         = trans (cong nullBool (restrictedFree-boundExt cenv x lay g bound body)) okB₀
          v′ , n₁      = anfT ctx cenv′ ren n v
          n≤n₁ , sr    = anfT-range ctx cenv′ ren n v
          okV′         = restrictedFree-anfT ctx v rw rfs okV
          sb , stepFl  = tailComp-spineBound′ ctx cenv′ bound′ sr
          rfs_v        = rfSafe-spineBound sb rfs
          rw₁          = renWf-weaken n≤n₁ rw
          rfs₂         = rfSafe-pushBothBound x lay g rw₁ rfs_v
          okB′         = restrictedFree-anfT ctx body (renWf-push x rw₁) rfs₂ okB₁
      in stepFl (aName n₁) lay g _ okV′ okB′
    restrictedFree-anfT {n} {cenv} {bound} {ren} {cenv′} {bound′} ctx (Letp xa xb e body) rw rfs eq =
      let eqSplit   = trans (sym (nullBool-++ (restrictedFree cenv bound e) (restrictedFree cenv (xb ∷ xa ∷ bound) body))) eq
          okE       = ∧-elim1 (nullBool (restrictedFree cenv bound e)) _ eqSplit
          okB₀      = ∧-elim2 (nullBool (restrictedFree cenv bound e)) _ eqSplit
          ae        = proj₁ (proj₂ (anfTOne scrutK ctx cenv′ ren n e))
          cenv₁     = proj₁ (proj₂ (proj₂ (anfTOne scrutK ctx cenv′ ren n e)))
          n₁        = proj₂ (proj₂ (proj₂ (anfTOne scrutK ctx cenv′ ren n e)))
          b₁        = anfTOneBounds scrutK ctx cenv′ bound′ ren n e
          la , lb   = pairLayouts (inferLay ctx cenv₁ ae)
          extSrc    = trans (restrictedFree-boundExt ((xa , la , affineG) ∷ cenv) xb lb affineG (xa ∷ bound) body)
                            (restrictedFree-boundExtMid cenv xa la affineG (xb ∷ []) bound body)
          okB₁      = trans (cong nullBool extSrc) okB₀
          rw₁ , rfs₁ , okAe , wrapE = restrictedFree-anfTOne scrutK ctx e rw rfs okE
          rfs₂      = rfSafe-pushBothBound xb lb affineG (renWf-push xa rw₁)
                        (rfSafe-pushBothBound xa la affineG rw₁ rfs₁)
          cenv₂     = (aName (suc n₁) , lb , affineG) ∷ (aName n₁ , la , affineG) ∷ cenv₁
          body′     = proj₁ (anfT ctx cenv₂ ((xb , suc n₁) ∷ (xa , n₁) ∷ ren) (suc (suc n₁)) body)
          okB′      = restrictedFree-anfT ctx body (renWf-push xb (renWf-push xa rw₁)) rfs₂ okB₁
          extTgt    = trans (restrictedFree-boundExt ((aName n₁ , la , affineG) ∷ cenv₁) (aName (suc n₁)) lb affineG (aName n₁ ∷ b₁) body′)
                            (restrictedFree-boundExtMid cenv₁ (aName n₁) la affineG (aName (suc n₁) ∷ []) b₁ body′)
          okB″      = trans (cong nullBool (sym extTgt)) okB′
          okLetp    = trans (nullBool-++ (restrictedFree cenv₁ b₁ ae)
                                         (restrictedFree cenv₁ (aName (suc n₁) ∷ aName n₁ ∷ b₁) body′))
                            (∧-intro okAe okB″)
      in wrapE (Letp (aName n₁) (aName (suc n₁)) ae body′) okLetp
    restrictedFree-anfT ctx (Su u) rw rfs eq =
      let _ , _ , okAt , wrapU = restrictedFree-anfTOne opK ctx u rw rfs eq
      in wrapU (Su _) okAt
    restrictedFree-anfT ctx (Uncons u) rw rfs eq =
      let _ , _ , okAt , wrapU = restrictedFree-anfTOne opK ctx u rw rfs eq
      in wrapU (Uncons _) okAt
    restrictedFree-anfT {n} {cenv} {bound} {ren} {cenv′} {bound′} ctx (Pair a b) rw rfs eq =
      let eqSplit = trans (sym (nullBool-++ (restrictedFree cenv bound a) (restrictedFree cenv bound b))) eq
          okA     = ∧-elim1 (nullBool (restrictedFree cenv bound a)) _ eqSplit
          okB     = ∧-elim2 (nullBool (restrictedFree cenv bound a)) _ eqSplit
          item₁ , aa , cenv₁ , n₁ = anfTOne opK ctx cenv′ ren n a
          item₂ , ab , cenv₂ , _  = anfTOne opK ctx cenv₁ ren n₁ b
          abA     = anfTOne-atomBounded {n} {cenv′} {ren} opK ctx a rw
          b₁      = anfTOneBounds opK ctx cenv′ bound′ ren n a
          b₂      = anfTOneBounds opK ctx cenv₁ b₁ ren n₁ b
          rw₁ , rfs₁ , okAa₁ , wrapA = restrictedFree-anfTOne opK ctx a rw rfs okA
          _   , _    , okAb₂ , wrapB = restrictedFree-anfTOne opK ctx b rw₁ rfs₁ okB
          okAa₂   = trans (cong nullBool (rfAtomBounded-anfTOne opK ctx b₁ b abA)) okAa₁
      in subst (λ tm → nullBool (restrictedFree cenv′ bound′ tm) ≡ true)
               (sym (wrapTOps-cons item₁ (item₂ ∷ []) (Pair aa ab)))
               (wrapA (wrapTOps (item₂ ∷ []) (Pair aa ab))
                      (wrapB (Pair aa ab)
                             (trans (nullBool-++ (restrictedFree cenv₂ b₂ aa) (restrictedFree cenv₂ b₂ ab))
                                    (∧-intro okAa₂ okAb₂))))
    restrictedFree-anfT ctx (Con d c ts) rw rfs eq =
      let okAts , wrapL = restrictedFree-anfTList ctx ts rw rfs eq
      in wrapL (Con d c _) okAts
    restrictedFree-anfT ctx (Wrd lay op ts) rw rfs eq =
      let okAts , wrapL = restrictedFree-anfTList ctx ts rw rfs eq
      in wrapL (Wrd lay op _) okAts
    restrictedFree-anfT ctx (Call nm ts) rw rfs eq =
      let okAts , wrapL = restrictedFree-anfTList ctx ts rw rfs eq
      in wrapL (Call nm _) okAts
    restrictedFree-anfT {n} {cenv} {bound} {ren} {cenv′} {bound′} ctx (Stream seed caps step) rw rfs eq =
      let eqSplit = trans (sym (nullBool-++ (restrictedFreeCaps cenv bound caps) (restrictedFree cenv bound seed))) eq
          okC     = ∧-elim1 (nullBool (restrictedFreeCaps cenv bound caps)) _ eqSplit
          okS     = ∧-elim2 (nullBool (restrictedFreeCaps cenv bound caps)) _ eqSplit
          items , acaps , cenv₁ , n₁ = anfTCaps ctx cenv′ ren 0 n caps
          itemS , aseed , cenv₂ , _  = anfTOne opK ctx cenv₁ ren n₁ seed
          b₁      = anfTCapsBounds ctx cenv′ bound′ ren 0 n caps
          b₂      = anfTOneBounds opK ctx cenv₁ b₁ ren n₁ seed
          rw₁ , rfs₁ , absC , okAcs₁ , wrapC = restrictedFree-anfTCaps ctx 0 caps rw rfs okC
          _   , _    , okAsd₂ , wrapS        = restrictedFree-anfTOne opK ctx seed rw₁ rfs₁ okS
          okAcs₂  = trans (cong nullBool (rfCapsBounded-anfTOne opK ctx b₁ seed absC)) okAcs₁
          okCore  = trans (nullBool-++ (restrictedFreeCaps cenv₂ b₂ acaps) (restrictedFree cenv₂ b₂ aseed))
                          (∧-intro okAcs₂ okAsd₂)
      in subst (λ tm → nullBool (restrictedFree cenv′ bound′ tm) ≡ true)
               (sym (wrapTOps-++ items (itemS ∷ []) (Stream aseed acaps step)))
               (wrapC (wrapTOps (itemS ∷ []) (Stream aseed acaps step))
                      (wrapS (Stream aseed acaps step) okCore))
    restrictedFree-anfT {n} {cenv} {bound} {ren} {cenv′} {bound′} ctx (Match s arms) rw rfs eq =
      let eqSplit = trans (sym (nullBool-++ (restrictedFree cenv bound s) (restrictedFreeArms cenv bound arms))) eq
          okS     = ∧-elim1 (nullBool (restrictedFree cenv bound s)) _ eqSplit
          okA     = ∧-elim2 (nullBool (restrictedFree cenv bound s)) _ eqSplit
          as′     = proj₁ (proj₂ (anfTOne scrutK ctx cenv′ ren n s))
          cenv₁   = proj₁ (proj₂ (proj₂ (anfTOne scrutK ctx cenv′ ren n s)))
          b₁      = anfTOneBounds scrutK ctx cenv′ bound′ ren n s
          slay₁   = inferLay ctx cenv₁ as′
          rw₁ , rfs₁ , okAs , wrapS = restrictedFree-anfTOne scrutK ctx s rw rfs okS
          okArms′ = restrictedFree-anfTArms ctx as′ slay₁ arms rw₁ rfs₁ okA
      in wrapS _ (trans (nullBool-++ (restrictedFree cenv₁ b₁ as′) _) (∧-intro okAs okArms′))

    restrictedFree-anfTOne : ∀ {n cenv bound ren cenv′ bound′} kind ctx t →
                             RenWf n ren →
                             RfSafe cenv bound ren cenv′ bound′ →
                             nullBool (restrictedFree cenv bound t) ≡ true →
                             let item , at , cenv₁ , n₁ = anfTOne kind ctx cenv′ ren n t
                                 b₁ = anfTOneBounds kind ctx cenv′ bound′ ren n t
                             in RenWf n₁ ren ×
                                RfSafe cenv bound ren cenv₁ b₁ ×
                                (nullBool (restrictedFree cenv₁ b₁ at) ≡ true) ×
                                (∀ body → nullBool (restrictedFree cenv₁ b₁ body) ≡ true →
                                          nullBool (restrictedFree cenv′ bound′ (wrapTOps (item ∷ []) body)) ≡ true)
    restrictedFree-anfTOne {cenv′ = cenv′} {bound′ = bound′} _ ctx (Var x) rw rfs ok =
      rw , rfs , restrictedFree-anfT ctx (Var x) rw rfs ok , (λ _ okB → okB)
    restrictedFree-anfTOne _ ctx Ze rw rfs _ =
      rw , rfs , refl , (λ _ okB → okB)
    restrictedFree-anfTOne _ ctx Tt rw rfs _ =
      rw , rfs , refl , (λ _ okB → okB)
    restrictedFree-anfTOne _ ctx (Con _ _ []) rw rfs _ =
      rw , rfs , refl , (λ _ okB → okB)
    restrictedFree-anfTOne _ ctx (Wrd _ _ []) rw rfs _ =
      rw , rfs , refl , (λ _ okB → okB)
    restrictedFree-anfTOne {n} {ren = ren} {cenv′ = cenv′} {bound′ = bound′} kind ctx (Con d c (a ∷ r)) rw rfs ok =
      bindCase kind ctx (Con d c (a ∷ r)) rw rfs ok
    restrictedFree-anfTOne {n} {ren = ren} {cenv′ = cenv′} {bound′ = bound′} kind ctx (Wrd l o (a ∷ r)) rw rfs ok =
      bindCase kind ctx (Wrd l o (a ∷ r)) rw rfs ok
    restrictedFree-anfTOne {n} {ren = ren} {cenv′ = cenv′} {bound′ = bound′} kind ctx (Let x l g v bd) rw rfs ok =
      bindCase kind ctx (Let x l g v bd) rw rfs ok
    restrictedFree-anfTOne {n} {ren = ren} {cenv′ = cenv′} {bound′ = bound′} kind ctx (Letp x y e bd) rw rfs ok =
      bindCase kind ctx (Letp x y e bd) rw rfs ok
    restrictedFree-anfTOne {n} {ren = ren} {cenv′ = cenv′} {bound′ = bound′} kind ctx (Su u) rw rfs ok =
      bindCase kind ctx (Su u) rw rfs ok
    restrictedFree-anfTOne {n} {ren = ren} {cenv′ = cenv′} {bound′ = bound′} kind ctx (Pair a b) rw rfs ok =
      bindCase kind ctx (Pair a b) rw rfs ok
    restrictedFree-anfTOne {n} {ren = ren} {cenv′ = cenv′} {bound′ = bound′} kind ctx (Call f ts) rw rfs ok =
      bindCase kind ctx (Call f ts) rw rfs ok
    restrictedFree-anfTOne {n} {ren = ren} {cenv′ = cenv′} {bound′ = bound′} kind ctx (Uncons u) rw rfs ok =
      bindCase kind ctx (Uncons u) rw rfs ok
    restrictedFree-anfTOne {n} {ren = ren} {cenv′ = cenv′} {bound′ = bound′} kind ctx Abort rw rfs ok =
      bindCase kind ctx Abort rw rfs ok
    restrictedFree-anfTOne {n} {ren = ren} {cenv′ = cenv′} {bound′ = bound′} kind ctx (Stream s c st) rw rfs ok =
      bindCase kind ctx (Stream s c st) rw rfs ok
    restrictedFree-anfTOne {n} {ren = ren} {cenv′ = cenv′} {bound′ = bound′} kind ctx (Match s as) rw rfs ok =
      bindCase kind ctx (Match s as) rw rfs ok

    bindCase : ∀ {n cenv bound ren cenv′ bound′} kind ctx t →
               RenWf n ren →
               RfSafe cenv bound ren cenv′ bound′ →
               nullBool (restrictedFree cenv bound t) ≡ true →
               let t′ , k      = anfT ctx cenv′ ren n t
                   cenv_t , cp = tailComp ctx cenv′ t′
                   lay         = nonErased (inferLay ctx cenv_t cp)
                   g           = opGrade kind cenv_t cp
                   b_t         = tailBounds bound′ t′
               in RenWf (suc k) ren ×
                  RfSafe cenv bound ren ((aName k , lay , g) ∷ cenv_t) (aName k ∷ b_t) ×
                  (nullBool (restrictedFree ((aName k , lay , g) ∷ cenv_t) (aName k ∷ b_t) (Var (aName k))) ≡ true) ×
                  (∀ body →
                   nullBool (restrictedFree ((aName k , lay , g) ∷ cenv_t) (aName k ∷ b_t) body) ≡ true →
                   nullBool (restrictedFree cenv′ bound′ (flatLet (aName k) (nonErased lay) g t′ body)) ≡ true)
    bindCase {n} {ren = ren} {cenv′ = cenv′} {bound′ = bound′} kind ctx t rw rfs ok =
      let t′ , k      = anfT ctx cenv′ ren n t
          cenv_t , cp = tailComp ctx cenv′ t′
          lay         = nonErased (inferLay ctx cenv_t cp)
          g           = opGrade kind cenv_t cp
          n≤k , sr    = anfT-range ctx cenv′ ren n t
          okT′        = restrictedFree-anfT ctx t rw rfs ok
          sb , stepFl = tailComp-spineBound′ ctx cenv′ bound′ sr
          rfs_t       = rfSafe-spineBound sb rfs
          rfs₁        = rfSafe-pushTargetBound (aName k) lay g rfs_t
          rw₁         = renWf-weaken (m≤n⇒m≤1+n n≤k) rw
      in rw₁ , rfs₁ , hitAt k , stepWrap stepFl okT′
      where
      t′     = proj₁ (anfT ctx cenv′ ren n t)
      k      = proj₂ (anfT ctx cenv′ ren n t)
      cenv_t = proj₁ (tailComp ctx cenv′ t′)
      cp     = proj₂ (tailComp ctx cenv′ t′)
      lay    = nonErased (inferLay ctx cenv_t cp)
      g      = opGrade kind cenv_t cp
      b_t    = tailBounds bound′ t′

      hitAt : ∀ m → nullBool (restrictedFree ((aName m , lay , g) ∷ cenv_t) (aName m ∷ b_t) (Var (aName m))) ≡ true
      hitAt m with aName m ≟ aName m
      ... | yes _ = refl
      ... | no ¬p = ⊥-elim (¬p refl)

      stepWrap : (∀ x ly gy body →
                  nullBool (restrictedFree cenv′ bound′ t′) ≡ true →
                  nullBool (restrictedFree ((x , ly , gy) ∷ cenv_t) (x ∷ b_t) body) ≡ true →
                  nullBool (restrictedFree cenv′ bound′ (flatLet x ly gy t′ body)) ≡ true) →
                 nullBool (restrictedFree cenv′ bound′ t′) ≡ true →
                 ∀ body →
                 nullBool (restrictedFree ((aName k , lay , g) ∷ cenv_t) (aName k ∷ b_t) body) ≡ true →
                 nullBool (restrictedFree cenv′ bound′ (flatLet (aName k) (nonErased lay) g t′ body)) ≡ true
      stepWrap stepF okT body okB rewrite nonErased-idem (inferLay ctx cenv_t cp) =
        stepF (aName k) lay g body okT okB

    restrictedFree-anfTList : ∀ {n cenv bound ren cenv′ bound′} ctx ts →
                              RenWf n ren →
                              RfSafe cenv bound ren cenv′ bound′ →
                              nullBool (restrictedFreeList cenv bound ts) ≡ true →
                              let items , ats , cenv₁ , _ = anfTList ctx cenv′ ren n ts
                                  b₁ = anfTListBounds ctx cenv′ bound′ ren n ts
                              in (nullBool (restrictedFreeList cenv₁ b₁ ats) ≡ true) ×
                                 (∀ body → nullBool (restrictedFree cenv₁ b₁ body) ≡ true →
                                           nullBool (restrictedFree cenv′ bound′ (wrapTOps items body)) ≡ true)
    restrictedFree-anfTList _ [] _ _ _ = refl , (λ _ okB → okB)
    restrictedFree-anfTList {n} {cenv} {bound} {ren} {cenv′} {bound′} ctx (t ∷ ts) rw rfs eq =
      let eqSplit = trans (sym (nullBool-++ (restrictedFree cenv bound t) (restrictedFreeList cenv bound ts))) eq
          okT     = ∧-elim1 (nullBool (restrictedFree cenv bound t)) _ eqSplit
          okTs    = ∧-elim2 (nullBool (restrictedFree cenv bound t)) _ eqSplit
          item , at , cenv₁ , n₁ = anfTOne opK ctx cenv′ ren n t
          items , ats , cenv₂ , _ = anfTList ctx cenv₁ ren n₁ ts
          b₁      = anfTOneBounds opK ctx cenv′ bound′ ren n t
          b₂      = anfTListBounds ctx cenv₁ b₁ ren n₁ ts
          abT     = anfTOne-atomBounded {n} {cenv′} {ren} opK ctx t rw
          rw₁ , rfs₁ , okAt₁ , wrapT = restrictedFree-anfTOne opK ctx t rw rfs okT
          okAts₂ , wrapTs            = restrictedFree-anfTList ctx ts rw₁ rfs₁ okTs
          okAt₂   = trans (cong nullBool (rfAtomBounded-anfTList ctx cenv₁ b₁ ren ts abT)) okAt₁
      in trans (nullBool-++ (restrictedFree cenv₂ b₂ at) (restrictedFreeList cenv₂ b₂ ats))
               (∧-intro okAt₂ okAts₂)
       , (λ body okB →
            subst (λ tm → nullBool (restrictedFree cenv′ bound′ tm) ≡ true)
                  (sym (wrapTOps-cons item items body))
                  (wrapT (wrapTOps items body) (wrapTs body okB)))

    restrictedFree-anfTCaps : ∀ {n cenv bound ren cenv′ bound′} ctx ix cs →
                              RenWf n ren →
                              RfSafe cenv bound ren cenv′ bound′ →
                              nullBool (restrictedFreeCaps cenv bound cs) ≡ true →
                              let items , acs , cenv₁ , n₁ = anfTCaps ctx cenv′ ren ix n cs
                                  b₁ = anfTCapsBounds ctx cenv′ bound′ ren ix n cs
                              in RenWf n₁ ren ×
                                 RfSafe cenv bound ren cenv₁ b₁ ×
                                 All (λ (_ , at) → AtomBounded n₁ at) acs ×
                                 (nullBool (restrictedFreeCaps cenv₁ b₁ acs) ≡ true) ×
                                 (∀ body → nullBool (restrictedFree cenv₁ b₁ body) ≡ true →
                                           nullBool (restrictedFree cenv′ bound′ (wrapTOps items body)) ≡ true)
    restrictedFree-anfTCaps _ _ [] rw rfs _ =
      rw , rfs , all[] , refl , (λ _ okB → okB)
    restrictedFree-anfTCaps {n} {cenv} {bound} {ren} {cenv′} {bound′} ctx ix ((_ , t) ∷ cs) rw rfs eq =
      let eqSplit = trans (sym (nullBool-++ (restrictedFree cenv bound t) (restrictedFreeCaps cenv bound cs))) eq
          okT     = ∧-elim1 (nullBool (restrictedFree cenv bound t)) _ eqSplit
          okCs    = ∧-elim2 (nullBool (restrictedFree cenv bound t)) _ eqSplit
          item , at , cenv₁ , n₁    = anfTOne opK ctx cenv′ ren n t
          items , acs , cenv₂ , _   = anfTCaps ctx cenv₁ ren (suc ix) n₁ cs
          b₁      = anfTOneBounds opK ctx cenv′ bound′ ren n t
          b₂      = anfTCapsBounds ctx cenv₁ b₁ ren (suc ix) n₁ cs
          abT     = anfTOne-atomBounded {n} {cenv′} {ren} opK ctx t rw
          rw₁ , rfs₁ , okAt₁ , wrapT       = restrictedFree-anfTOne opK ctx t rw rfs okT
          rw₂ , rfs₂ , absCs , okAcs₂ , wrapCs = restrictedFree-anfTCaps ctx (suc ix) cs rw₁ rfs₁ okCs
          n₁≤n₂   = anfTCaps-≤ ctx cenv₁ ren (suc ix) n₁ cs
          okAt₂   = trans (cong nullBool (rfAtomBounded-anfTCaps ctx cenv₁ b₁ ren (suc ix) cs abT)) okAt₁
      in rw₂ , rfs₂ , (atomBounded-weaken n₁≤n₂ abT ∷ₐ absCs)
       , trans (nullBool-++ (restrictedFree cenv₂ b₂ at) (restrictedFreeCaps cenv₂ b₂ acs))
               (∧-intro okAt₂ okAcs₂)
       , (λ body okB →
            subst (λ tm → nullBool (restrictedFree cenv′ bound′ tm) ≡ true)
                  (sym (wrapTOps-cons item items body))
                  (wrapT (wrapTOps items body) (wrapCs body okB)))
      where
      anfTOne-≤′ : ∀ knd ct ce rn m u → m ≤ proj₂ (proj₂ (proj₂ (anfTOne knd ct ce rn m u)))
      anfTOne-≤′ knd ct ce rn m u with viewAnfTOne knd ct ce rn m u
      ... | atovReady _ _ eq₁ _ rewrite eq₁ = ≤-refl
      ... | atovBind eq₁ _      rewrite eq₁ = m≤n⇒m≤1+n (proj₁ (anfT-range ct ce rn m u))

      anfTCaps-≤ : ∀ ct ce rn i m xs → m ≤ proj₂ (proj₂ (proj₂ (anfTCaps ct ce rn i m xs)))
      anfTCaps-≤ _  _  _  _ _ []           = ≤-refl
      anfTCaps-≤ ct ce rn i m ((_ , u) ∷ xs) =
        ≤-trans (anfTOne-≤′ opK ct ce rn m u)
                (anfTCaps-≤ ct _ rn (suc i) _ xs)

    restrictedFree-anfTArms : ∀ {n cenv bound ren cenv′ bound′} ctx scrut slay arms →
                              RenWf n ren →
                              RfSafe cenv bound ren cenv′ bound′ →
                              nullBool (restrictedFreeArms cenv bound arms) ≡ true →
                              nullBool (restrictedFreeArms cenv′ bound′
                                         (proj₁ (anfTArms ctx cenv′ scrut slay ren n arms))) ≡ true
    restrictedFree-anfTArms _ _ _ [] _ _ _ = refl
    restrictedFree-anfTArms {n} {cenv} {bound} {ren} {cenv′} {bound′} ctx scrut slay (arm c ns tm ∷ as) rw rfs eq =
      let eqSplit       = trans (sym (nullBool-++ (restrictedFree cenv (ns ++ bound) tm) (restrictedFreeArms cenv bound as))) eq
          okTm₀         = ∧-elim1 (nullBool (restrictedFree cenv (ns ++ bound) tm)) _ eqSplit
          okAs          = ∧-elim2 (nullBool (restrictedFree cenv (ns ++ bound) tm)) _ eqSplit
          ren′ , ns′ , n₁ = bindRenList ren n ns
          lays          = armFieldLays (CheckCtx.book ctx) slay c ns′
          mgs           = armFieldGrades (CheckCtx.book ctx) cenv′ scrut slay c
          cenvArm′      = pushArmEnv cenv′ ns′ lays mgs
          cenvArm       = pushArmEnv cenv ns lays mgs
          okTm₁         = trans (cong nullBool (restrictedFree-pushArmIgnore cenv ns lays mgs bound tm)) okTm₀
          rfsArm        = rfSafe-pushArmEnv ns lays mgs rw rfs
          rwArm         = renWf-bindRenList ns rw
          tm′ , n₂      = anfT ctx cenvArm′ ren′ n₁ tm
          as′ , _       = anfTArms ctx cenv′ scrut slay ren n₂ as
          okTm₂         = restrictedFree-anfT ctx tm rwArm rfsArm okTm₁
          okTm₃         = trans (cong nullBool (sym (restrictedFree-pushArmIgnore cenv′ ns′ lays mgs bound′ tm′))) okTm₂
          okAs′         = restrictedFree-anfTArms ctx scrut slay as (renWf-weaken (proj₁ (anfT-range ctx cenvArm′ ren′ n₁ tm)) (renWf-weaken (bindRenList-≤ ren n ns) rw)) rfs okAs
      in trans (nullBool-++ (restrictedFree cenv′ (ns′ ++ bound′) tm′)
                            (restrictedFreeArms cenv′ bound′ as′))
               (∧-intro okTm₃ okAs′)
      where
      renWf-bindRenList : ∀ {m rn} xs → RenWf m rn →
                          let rn′ , _ , m₁ = bindRenList rn m xs
                          in RenWf m₁ rn′
      renWf-bindRenList []       rw₀ = rw₀
      renWf-bindRenList (x ∷ xs) rw₀ = renWf-bindRenList xs (renWf-push x rw₀)

  -- When `noFloatedRestricted t ≡ true`, `proj₂ (checkTm ctx cenv t) ≡ true`,
  -- and `nullBool (restrictedFree cenv [] t) ≡ true`, the outer floated
  -- spine of `proj₁ (anfT ctx cenv′ ren n t)` pushes ONLY `reuseG`
  -- binders and fresh `erasedL` binders `(aName k)` with `n ≤ k`, so
  -- `(cenv₁ , comp) = tailComp ctx cenv′ t′` satisfies BOTH
  -- `UnresSpine n cenv′ cenv₁` and `nullBool (restrictedFree cenv₁ [] comp) ≡ true`.
  data UnresSpine (lo : ℕ) : CheckEnv → CheckEnv → Set where
    usBase   : ∀ {e} → UnresSpine lo e e
    usReuse  : ∀ {e₀ e₁} y l → UnresSpine lo e₀ e₁ → UnresSpine lo e₀ ((y , l , reuseG) ∷ e₁)
    usErased : ∀ {e₀ e₁ k} l g → lo ≤ k → UnresSpine lo e₀ e₁ → UnresSpine lo e₀ ((aName k , l , g) ∷ e₁)

  usWeaken : ∀ {n₀ n₁ e₀ e₁} → n₀ ≤ n₁ → UnresSpine n₁ e₀ e₁ → UnresSpine n₀ e₀ e₁
  usWeaken _  usBase              = usBase
  usWeaken le (usReuse y l s)     = usReuse y l (usWeaken le s)
  usWeaken le (usErased l g k≥ s) = usErased l g (≤-trans le k≥) (usWeaken le s)

  usTrans : ∀ {lo e₀ e₁ e₂} → UnresSpine lo e₀ e₁ → UnresSpine lo e₁ e₂ → UnresSpine lo e₀ e₂
  usTrans s₁ usBase              = s₁
  usTrans s₁ (usReuse y l s₂)    = usReuse y l (usTrans s₁ s₂)
  usTrans s₁ (usErased l g k≥ s₂) = usErased l g k≥ (usTrans s₁ s₂)

  rfSafe-unresSpine : ∀ {lo cenv bound ren e₀ b₀ e₁} →
                      RenWf lo ren →
                      UnresSpine lo e₀ e₁ →
                      RfSafe cenv bound ren e₀ b₀ →
                      RfSafe cenv bound ren e₁ b₀
  rfSafe-unresSpine _  usBase              rfs = rfs
  rfSafe-unresSpine rw (usReuse y l s)     rfs =
    rfSafe-pushReuse y l (rfSafe-unresSpine rw s rfs)
  rfSafe-unresSpine rw (usErased l g k≥ s) rfs =
    rfSafe-pushFresh l g rw k≥ (rfSafe-unresSpine rw s rfs)

  rfAtomBounded-unres : ∀ {lo e₀ e₁ at} →
                        AtomBounded lo at →
                        UnresSpine lo e₀ e₁ →
                        nullBool (restrictedFree e₀ [] at) ≡ true →
                        nullBool (restrictedFree e₁ [] at) ≡ true
  rfAtomBounded-unres _  usBase              ok = ok
  rfAtomBounded-unres ab (usReuse y _ rest)  ok =
    stepReuse ab (rfAtomBounded-unres ab rest ok)
    where
    stepReuse : ∀ {e₂ a} → AtomBounded _ a →
                nullBool (restrictedFree e₂ [] a) ≡ true →
                nullBool (restrictedFree ((y , _ , reuseG) ∷ e₂) [] a) ≡ true
    stepReuse abUnbound eq with unboundSym ≟ y
    ... | yes _ = refl
    ... | no  _ = eq
    stepReuse (abAnf {i} _) eq with aName i ≟ y
    ... | yes _ = refl
    ... | no  _ = eq
    stepReuse abZe  _ = refl
    stepReuse abTt  _ = refl
    stepReuse abCon _ = refl
    stepReuse abWrd _ = refl
  rfAtomBounded-unres ab (usErased {k = k} l g k≥ rest) ok =
    stepFresh ab (rfAtomBounded-unres ab rest ok)
    where
    stepFresh : ∀ {e₂ a} → AtomBounded _ a →
                nullBool (restrictedFree e₂ [] a) ≡ true →
                nullBool (restrictedFree ((aName k , l , g) ∷ e₂) [] a) ≡ true
    stepFresh abUnbound eq with unboundSym ≟ aName k
    ... | yes eqK = ⊥-elim (unbound≢aName {k} eqK)
    ... | no  _   = eq
    stepFresh (abAnf {i} i<lo) eq with aName i ≟ aName k
    ... | yes eqK = ⊥-elim (<⇒≢ (≤-trans i<lo k≥) (aName-inj eqK))
    ... | no  _   = eq
    stepFresh abZe  _ = refl
    stepFresh abTt  _ = refl
    stepFresh abCon _ = refl
    stepFresh abWrd _ = refl

  tailComp-flatLet-unres : ∀ {lo hi rhs} ctx {e₀} x lay g body →
                           lay ≢ erasedL →
                           SpineRange lo hi rhs →
                           UnresSpine lo e₀ (proj₁ (tailComp ctx e₀ rhs)) →
                           g ≡ reuseG →
                           UnresSpine lo ((x , lay , g) ∷ proj₁ (tailComp ctx e₀ rhs))
                                      (proj₁ (tailComp ctx ((x , lay , g) ∷ proj₁ (tailComp ctx e₀ rhs)) body)) →
                           tailComp ctx e₀ (flatLet x lay g rhs body)
                           ≡ tailComp ctx ((x , lay , g) ∷ proj₁ (tailComp ctx e₀ rhs)) body ×
                           UnresSpine lo e₀ (proj₁ (tailComp ctx e₀ (flatLet x lay g rhs body)))
  tailComp-flatLet-unres {lo} {rhs = rhs} ctx {e₀} x lay g body lay≢ sr us₁ eqG us₂ =
    let eqTc = tailComp-flatLet ctx e₀ x lay g rhs body lay≢ sr
        usP  = subst (λ gr → UnresSpine lo e₀ ((x , lay , gr) ∷ proj₁ (tailComp ctx e₀ rhs)))
                     (sym eqG) (usReuse x lay us₁)
    in eqTc
     , subst (UnresSpine lo e₀) (sym (cong proj₁ eqTc))
             (usTrans usP us₂)

  isZe?-rf : ∀ env bound v → isZe? v ≡ true → restrictedFree env bound v ≡ []
  isZe?-rf _ _ Ze              _  = refl
  isZe?-rf _ _ (Var _)         ()
  isZe?-rf _ _ Tt              ()
  isZe?-rf _ _ Abort           ()
  isZe?-rf _ _ (Su _)          ()
  isZe?-rf _ _ (Uncons _)      ()
  isZe?-rf _ _ (Pair _ _)      ()
  isZe?-rf _ _ (Let _ _ _ _ _) ()
  isZe?-rf _ _ (Letp _ _ _ _)  ()
  isZe?-rf _ _ (Call _ _)      ()
  isZe?-rf _ _ (Con _ _ _)     ()
  isZe?-rf _ _ (Wrd _ _ _)     ()
  isZe?-rf _ _ (Stream _ _ _)  ()
  isZe?-rf _ _ (Match _ _)     ()

  record ErasedHyp (env : CheckEnv) (x : String) (g : IRGrade) (bound : List String) : Set where
    constructor mkEh
    field
      ehDisj : (memStr x bound ≡ true) ⊎ (lookupEnv env x ≡ just (erasedL , g))

  -- Any variable bound to `erasedL` in `env` cannot appear free in a
  -- term `tm` accepted by `checkTm`, so removing `x` from `bound` does
  -- not change `restrictedFree env bound tm`.
  erasedUnused-restrictedFree : ∀ ctx env x g bound tm →
                                ErasedHyp env x g bound →
                                proj₂ (checkTm ctx env tm) ≡ true →
                                restrictedFree env bound tm ≡ restrictedFree env (x ∷ bound) tm
  erasedUnused-restrictedFree ctx = go
    where
    pushHyp : ∀ {env x g bound} y l gy →
              ErasedHyp env x g bound →
              ErasedHyp ((y , l , gy) ∷ env) x g (y ∷ bound)
    pushHyp {env} {x} {g} {bound} y l gy (mkEh hyp) = mkEh step
      where
      step : (memStr x (y ∷ bound) ≡ true) ⊎
             (lookupEnv ((y , l , gy) ∷ env) x ≡ just (erasedL , g))
      step with x ≟ y
      ... | yes _ = inj₁ refl
      ... | no  _ = hyp

    swapHyp : ∀ {e x g} ns y bound →
              ErasedHyp e x g (ns ++ y ∷ bound) →
              ErasedHyp e x g (y ∷ ns ++ bound)
    swapHyp {x = x} ns y bound (mkEh (inj₁ m))  = mkEh (inj₁ (trans (sym (memStr-swapMid′ ns y bound x)) m))
    swapHyp _       _  _       (mkEh (inj₂ lk)) = mkEh (inj₂ lk)

    pushHypList : ∀ {env x g bound} ns lays mgs →
                  ErasedHyp env x g bound →
                  ErasedHyp (pushArmEnv env ns lays mgs) x g (ns ++ bound)
    pushHypList [] _ _ hyp = hyp
    pushHypList {bound = bound} (y ∷ ns) lays nothing hyp =
      swapHyp ns y bound (pushHypList ns (proj₂ (peelLay lays)) nothing (pushHyp y (proj₁ (peelLay lays)) reuseG hyp))
    pushHypList {bound = bound} (y ∷ ns) lays (just []) hyp =
      swapHyp ns y bound (pushHypList ns (proj₂ (peelLay lays)) (just []) (pushHyp y (proj₁ (peelLay lays)) reuseG hyp))
    pushHypList {bound = bound} (y ∷ ns) lays (just (gy ∷ gs)) hyp =
      swapHyp ns y bound (pushHypList ns (proj₂ (peelLay lays)) (just gs) (pushHyp y (proj₁ (peelLay lays)) gy hyp))

    swap2 : ∀ y x bound z → memStr z (y ∷ x ∷ bound) ≡ memStr z (x ∷ y ∷ bound)
    swap2 y x bound z = memStr-swapMid′ (y ∷ []) x bound z

    swap3 : ∀ yb ya x bound z → memStr z (yb ∷ ya ∷ x ∷ bound) ≡ memStr z (x ∷ yb ∷ ya ∷ bound)
    swap3 yb ya x bound z = memStr-swapMid′ (yb ∷ ya ∷ []) x bound z

    mutual
      go : ∀ env x g bound tm →
           ErasedHyp env x g bound →
           proj₂ (checkTm ctx env tm) ≡ true →
           restrictedFree env bound tm ≡ restrictedFree env (x ∷ bound) tm
      go env x _ bound (Var w) (mkEh hyp) ok with w ≟ x
      ... | no  _   = refl
      ... | yes w≡x rewrite w≡x with hyp
      ...   | inj₁ memT rewrite memT = refl
      ...   | inj₂ lkEr rewrite lkEr = ⊥-elim (false≢true ok)
        where
        false≢true : false ≡ true → ⊥
        false≢true ()
      go _   _ _ _     Ze              _   _  = refl
      go _   _ _ _     Tt              _   _  = refl
      go _   _ _ _     Abort           _   _  = refl
      go env x g bound (Su u)          hyp ok = go env x g bound u hyp ok
      go env x g bound (Uncons u)      hyp ok = go env x g bound u hyp ok
      go env x g bound (Pair a b)      hyp ok =
        cong₂ _++_ (go env x g bound a hyp (∧-elim1 (proj₂ (checkTm ctx env a)) _ ok))
                   (go env x g bound b hyp (∧-elim2 (proj₂ (checkTm ctx env a)) _ ok))
      go env x g bound (Let y lay gy vy by) hyp ok with isErasedLay lay
      ... | yes refl =
        let zOk  = ∧-elim1 (isZe? vy) _ ok
            r1   = ∧-elim2 (isZe? vy) _ ok
            byOk = ∧-elim1 (proj₂ (checkTm ctx ((y , erasedL , gy) ∷ env) by)) _ r1
            e₁   = (y , erasedL , gy) ∷ env
            eqV  = trans (isZe?-rf env bound vy zOk) (sym (isZe?-rf env (x ∷ bound) vy zOk))
            eqB  = trans (sym (restrictedFree-boundExt env y erasedL gy bound by))
                         (trans (go e₁ x g (y ∷ bound) by (pushHyp y erasedL gy hyp) byOk)
                                (trans (restrictedFree-sameMem e₁ by (λ z → sym (swap2 y x bound z)))
                                       (restrictedFree-boundExt env y erasedL gy (x ∷ bound) by)))
        in cong₂ _++_ eqV eqB
      ... | no lay≢ rewrite checkTm-live-unfold ctx env y lay gy vy by lay≢ =
        let r1   = ∧-elim2 (liveLayOk lay) _ ok
            vyOk = ∧-elim1 (proj₂ (checkTm ctx env vy)) _ r1
            r2   = ∧-elim2 (proj₂ (checkTm ctx env vy)) _ r1
            r3   = ∧-elim2 (layoutAgree (inferLay ctx env vy) lay) _ r2
            r4   = ∧-elim2 (reuseCaptureOk gy vy env lay) _ r3
            byOk = ∧-elim1 (proj₂ (checkTm ctx ((y , lay , gy) ∷ env) by)) _ r4
            e₁   = (y , lay , gy) ∷ env
            eqB  = trans (sym (restrictedFree-boundExt env y lay gy bound by))
                         (trans (go e₁ x g (y ∷ bound) by (pushHyp y lay gy hyp) byOk)
                                (trans (restrictedFree-sameMem e₁ by (λ z → sym (swap2 y x bound z)))
                                       (restrictedFree-boundExt env y lay gy (x ∷ bound) by)))
        in cong₂ _++_ (go env x g bound vy hyp vyOk) eqB
      go env x g bound (Letp ya yb e by) hyp ok =
        let eOk     = ∧-elim1 (proj₂ (checkTm ctx env e)) _ ok
            r1      = ∧-elim2 (proj₂ (checkTm ctx env e)) _ ok
            la , lb = pairLayouts (inferLay ctx env e)
            e₁a     = (ya , la , affineG) ∷ env
            e₂      = (yb , lb , affineG) ∷ e₁a
            byOk    = ∧-elim1 (proj₂ (checkTm ctx e₂ by)) _ r1
            extL    = trans (restrictedFree-boundExt e₁a yb lb affineG (ya ∷ bound) by)
                            (restrictedFree-boundExtMid env ya la affineG (yb ∷ []) bound by)
            extR    = trans (restrictedFree-boundExt e₁a yb lb affineG (ya ∷ x ∷ bound) by)
                            (restrictedFree-boundExtMid env ya la affineG (yb ∷ []) (x ∷ bound) by)
            eqB     = trans (sym extL)
                            (trans (go e₂ x g (yb ∷ ya ∷ bound) by
                                      (pushHyp yb lb affineG (pushHyp ya la affineG hyp)) byOk)
                                   (trans (restrictedFree-sameMem e₂ by (λ z → sym (swap3 yb ya x bound z)))
                                          extR))
        in cong₂ _++_ (go env x g bound e hyp eOk) eqB
      go env x g bound (Call _ ts) hyp ok =
        goL env x g bound ts hyp (∧-elim1 (proj₂ (checkSeq ctx env ts)) _ ok)
      go env x g bound (Con _ _ ts) hyp ok =
        goL env x g bound ts hyp (∧-elim1 (proj₂ (checkSeq ctx env ts)) _ ok)
      go env x g bound (Wrd lay _ ts) hyp ok =
        goL env x g bound ts hyp (∧-elim2 (liveLayOk lay) _ ok)
      go env x g bound (Stream sd cs _) hyp ok =
        let ecOk = ∧-elim1 (proj₂ (checkCaps ctx env cs)) _ ok
            r1   = ∧-elim2 (proj₂ (checkCaps ctx env cs)) _ ok
            esOk = ∧-elim1 (proj₂ (checkTm ctx env sd)) _ r1
        in cong₂ _++_ (goC env x g bound cs hyp ecOk)
                      (go env x g bound sd hyp esOk)
      go env x g bound (Match sc []) hyp ok =
        let sok = ∧-elim1 (proj₂ (checkTm ctx env sc)) _ ok
        in cong (_++ []) (go env x g bound sc hyp sok)
      go env x g bound (Match sc (a₀ ∷ as₀)) hyp ok =
        let sok = ∧-elim1 (proj₂ (checkTm ctx env sc)) _ ok
            r1  = ∧-elim2 (proj₂ (checkTm ctx env sc)) _ ok
            sl  = inferLay ctx env sc
            aok = ∧-elim1 (proj₂ (checkArmsTop ctx env sc sl (a₀ ∷ as₀))) _ r1
        in cong₂ _++_ (go env x g bound sc hyp sok)
                      (goA env sc sl x g bound (a₀ ∷ as₀) hyp aok)

      goL : ∀ env x g bound ts →
            ErasedHyp env x g bound →
            proj₂ (checkSeq ctx env ts) ≡ true →
            restrictedFreeList env bound ts ≡ restrictedFreeList env (x ∷ bound) ts
      goL _   _ _ _     []       _   _  = refl
      goL env x g bound (u ∷ ts) hyp ok =
        cong₂ _++_ (go env x g bound u hyp (∧-elim1 (proj₂ (checkTm ctx env u)) _ ok))
                   (goL env x g bound ts hyp (∧-elim2 (proj₂ (checkTm ctx env u)) _ ok))

      goC : ∀ env x g bound cs →
            ErasedHyp env x g bound →
            proj₂ (checkCaps ctx env cs) ≡ true →
            restrictedFreeCaps env bound cs ≡ restrictedFreeCaps env (x ∷ bound) cs
      goC _   _ _ _     []            _   _  = refl
      goC env x g bound ((_ , u) ∷ cs) hyp ok =
        cong₂ _++_ (go env x g bound u hyp (∧-elim1 (proj₂ (checkTm ctx env u)) _ ok))
                   (goC env x g bound cs hyp (∧-elim2 (proj₂ (checkTm ctx env u)) _ ok))

      goA : ∀ env sc sl x g bound arms →
            ErasedHyp env x g bound →
            proj₂ (checkArmsNE ctx env sc sl arms) ≡ true →
            restrictedFreeArms env bound arms ≡ restrictedFreeArms env (x ∷ bound) arms
      goA _   _  _  _ _ _     []                  _   _  = refl
      goA env sc sl x g bound (arm tg ns tm ∷ as) hyp ok =
        let o₁   = ∧-elim1 (proj₂ (checkOneArm ctx env sc sl (arm tg ns tm))) _ ok
            oAs  = ∧-elim2 (proj₂ (checkOneArm ctx env sc sl (arm tg ns tm))) _ ok
            bdOk = ∧-elim2 (armArityOk (CheckCtx.book ctx) sl tg ns) _ o₁
            lays = armFieldLays (CheckCtx.book ctx) sl tg ns
            mgs  = armFieldGrades (CheckCtx.book ctx) env sc sl tg
            eArm = pushArmEnv env ns lays mgs
            tmOk = checkArmBinders⇒tmOk ctx env ns lays mgs tm bdOk
            eqTm = trans (sym (restrictedFree-pushArmIgnore env ns lays mgs bound tm))
                         (trans (go eArm x g (ns ++ bound) tm (pushHypList ns lays mgs hyp) tmOk)
                                (trans (restrictedFree-sameMem eArm tm (λ z → sym (memStr-swapMid′ ns x bound z)))
                                       (restrictedFree-pushArmIgnore env ns lays mgs (x ∷ bound) tm)))
        in cong₂ _++_ eqTm (goA env sc sl x g bound as hyp oAs)

  mutual
    noFloatedRestricted-tailComp : ∀ {n cenv ren cenv′} ctx t →
                                   RenWf n ren →
                                   RfSafe cenv [] ren cenv′ [] →
                                   proj₂ (checkTm ctx cenv t) ≡ true →
                                   noFloatedRestricted t ≡ true →
                                   nullBool (restrictedFree cenv [] t) ≡ true →
                                   let t′ , _      = anfT ctx cenv′ ren n t
                                       cenv₁ , cp  = tailComp ctx cenv′ t′
                                   in UnresSpine n cenv′ cenv₁ ×
                                      (nullBool (restrictedFree cenv₁ [] cp) ≡ true)
    noFloatedRestricted-tailComp _ (Var x) _ (mkRfSafe rf) _ _ ok = usBase , rf x ok
    noFloatedRestricted-tailComp _ Ze      _ _             _ _ _  = usBase , refl
    noFloatedRestricted-tailComp _ Tt      _ _             _ _ _  = usBase , refl
    noFloatedRestricted-tailComp _ Abort   _ _             _ _ _  = usBase , refl
    noFloatedRestricted-tailComp {n} {cenv} {ren} {cenv′} ctx (Let x lay g v body) rw rfs chkOk nfr ok
      with isErasedLay lay
    ... | yes refl =
      let r1    = ∧-elim2 (isZe? v) _ chkOk
          bok   = ∧-elim1 (proj₂ (checkTm ctx ((x , erasedL , g) ∷ cenv) body)) _ r1
          sp    = trans (sym (nullBool-++ (restrictedFree cenv [] v) (restrictedFree cenv (x ∷ []) body))) ok
          okB₀  = ∧-elim2 (nullBool (restrictedFree cenv [] v)) _ sp
          cenv₁ = (x , erasedL , g) ∷ cenv
          eqEr  = trans (erasedUnused-restrictedFree ctx cenv₁ x g [] body
                           (mkEh (inj₂ (lookupEnv-hit′ x erasedL g cenv))) bok)
                        (restrictedFree-boundExt cenv x erasedL g [] body)
          okB₁  = trans (cong nullBool eqEr) okB₀
          rfs₁  = rfSafe-unres-bothErased x g rw rfs
          usB , okCp = noFloatedRestricted-tailComp ctx body (renWf-push x rw) rfs₁ bok nfr okB₁
      in usTrans (usErased erasedL g ≤-refl usBase) (usWeaken (m≤n⇒m≤1+n ≤-refl) usB) , okCp
      where
      rfSafe-unres-bothErased : ∀ z gr → RenWf n ren →
                                RfSafe cenv [] ren cenv′ [] →
                                RfSafe ((z , erasedL , gr) ∷ cenv) [] ((z , n) ∷ ren)
                                       ((aName n , erasedL , gr) ∷ cenv′) []
      rfSafe-unres-bothErased z gr rw₀ (mkRfSafe rf) = mkRfSafe step
        where
        step : _
        step w eq with w ≟ z
        ... | yes _ with aName n ≟ aName n
        ...   | yes _ = varRestr-same w (aName n) (just (erasedL , gr)) eq
        ...   | no ¬p = ⊥-elim (¬p refl)
        step w eq | no _ with renVar ren w ≟ aName n
        ...   | yes eqK = ⊥-elim (renWf-notAt rw₀ ≤-refl w eqK)
        ...   | no  _   = rf w eq
    ... | no lay≢ = stepLiveG g lay lay≢ chkOk nfr ok
      where
      okB-reuse : ∀ z ly ce bd →
                  nullBool (restrictedFree ce (z ∷ []) bd) ≡ true →
                  nullBool (restrictedFree ((z , ly , reuseG) ∷ ce) [] bd) ≡ true
      okB-reuse z ly ce bd eq₀ = subst (λ xs → nullBool xs ≡ true) (go [] bd) eq₀
        where
        vStep : ∀ d w →
                (if memStr w (d ++ z ∷ []) then [] else varRestricted w (lookupEnv ce w))
                ≡ (if memStr w d then [] else varRestricted w (lookupEnv ((z , ly , reuseG) ∷ ce) w))
        vStep d w rewrite memStr-++′ w d (z ∷ []) with memStr w d
        ... | true  = refl
        ... | false with w ≟ z
        ...   | yes _ = refl
        ...   | no  _ = refl

        mutual
          go : ∀ d tm → restrictedFree ce (d ++ z ∷ []) tm ≡ restrictedFree ((z , ly , reuseG) ∷ ce) d tm
          go d (Var w)          = vStep d w
          go _ Ze               = refl
          go _ Tt               = refl
          go _ Abort            = refl
          go d (Su u)           = go d u
          go d (Uncons u)       = go d u
          go d (Pair a b)       = cong₂ _++_ (go d a) (go d b)
          go d (Let y _ _ u b)  = cong₂ _++_ (go d u) (go (y ∷ d) b)
          go d (Letp a b e bd′) = cong₂ _++_ (go d e) (go (b ∷ a ∷ d) bd′)
          go d (Call _ ts)      = goL d ts
          go d (Con _ _ ts)     = goL d ts
          go d (Wrd _ _ ts)     = goL d ts
          go d (Stream s c _)   = cong₂ _++_ (goC d c) (go d s)
          go d (Match s as)     = cong₂ _++_ (go d s) (goA d as)

          goL : ∀ d ts → restrictedFreeList ce (d ++ z ∷ []) ts ≡ restrictedFreeList ((z , ly , reuseG) ∷ ce) d ts
          goL _ []       = refl
          goL d (u ∷ ts) = cong₂ _++_ (go d u) (goL d ts)

          goC : ∀ d cs → restrictedFreeCaps ce (d ++ z ∷ []) cs ≡ restrictedFreeCaps ((z , ly , reuseG) ∷ ce) d cs
          goC _ []            = refl
          goC d ((_ , u) ∷ cs) = cong₂ _++_ (go d u) (goC d cs)

          goA : ∀ d as → restrictedFreeArms ce (d ++ z ∷ []) as ≡ restrictedFreeArms ((z , ly , reuseG) ∷ ce) d as
          goA _ [] = refl
          goA d (arm _ ns tm ∷ as) rewrite sym (++-assoc ns d (z ∷ [])) =
            cong₂ _++_ (go (ns ++ d) tm) (goA d as)

      rfSafe-bothReuse : ∀ {m e′} z ly → RenWf m ren →
                         RfSafe cenv [] ren e′ [] →
                         RfSafe ((z , ly , reuseG) ∷ cenv) [] ((z , m) ∷ ren)
                                ((aName m , ly , reuseG) ∷ e′) []
      rfSafe-bothReuse {m} z _ rw₀ (mkRfSafe rf) = mkRfSafe step
        where
        step : _
        step w eq with w ≟ z
        ... | yes _ with aName m ≟ aName m
        ...   | yes _ = refl
        ...   | no ¬p = ⊥-elim (¬p refl)
        step w eq | no _ with renVar ren w ≟ aName m
        ...   | yes eqK = ⊥-elim (renWf-notAt rw₀ ≤-refl w eqK)
        ...   | no  _   = rf w eq

      nfrSplit : ∀ gr ly → ly ≢ erasedL → noFloatedRestricted (Let x ly gr v body) ≡ true →
                 (gr ≡ reuseG) × (noFloatedRestricted v ≡ true) × (noFloatedRestricted body ≡ true)
      nfrSplit _       erasedL     neq _  = ⊥-elim (neq refl)
      nfrSplit linearG natL        _   ()
      nfrSplit linearG unitL       _   ()
      nfrSplit linearG opaqueL     _   ()
      nfrSplit linearG (pairL _ _) _   ()
      nfrSplit linearG (streamL _) _   ()
      nfrSplit linearG (dataL _)   _   ()
      nfrSplit linearG u8L         _   ()
      nfrSplit linearG u32L        _   ()
      nfrSplit linearG u64L        _   ()
      nfrSplit linearG i64L        _   ()
      nfrSplit linearG wboolL      _   ()
      nfrSplit linearG (optL _)    _   ()
      nfrSplit affineG natL        _   ()
      nfrSplit affineG unitL       _   ()
      nfrSplit affineG opaqueL     _   ()
      nfrSplit affineG (pairL _ _) _   ()
      nfrSplit affineG (streamL _) _   ()
      nfrSplit affineG (dataL _)   _   ()
      nfrSplit affineG u8L         _   ()
      nfrSplit affineG u32L        _   ()
      nfrSplit affineG u64L        _   ()
      nfrSplit affineG i64L        _   ()
      nfrSplit affineG wboolL      _   ()
      nfrSplit affineG (optL _)    _   ()
      nfrSplit reuseG  natL        _   e₀ = refl , ∧-elim1 (noFloatedRestricted v) _ e₀ , ∧-elim2 (noFloatedRestricted v) _ e₀
      nfrSplit reuseG  unitL       _   e₀ = refl , ∧-elim1 (noFloatedRestricted v) _ e₀ , ∧-elim2 (noFloatedRestricted v) _ e₀
      nfrSplit reuseG  opaqueL     _   e₀ = refl , ∧-elim1 (noFloatedRestricted v) _ e₀ , ∧-elim2 (noFloatedRestricted v) _ e₀
      nfrSplit reuseG  (pairL _ _) _   e₀ = refl , ∧-elim1 (noFloatedRestricted v) _ e₀ , ∧-elim2 (noFloatedRestricted v) _ e₀
      nfrSplit reuseG  (streamL _) _   e₀ = refl , ∧-elim1 (noFloatedRestricted v) _ e₀ , ∧-elim2 (noFloatedRestricted v) _ e₀
      nfrSplit reuseG  (dataL _)   _   e₀ = refl , ∧-elim1 (noFloatedRestricted v) _ e₀ , ∧-elim2 (noFloatedRestricted v) _ e₀
      nfrSplit reuseG  u8L         _   e₀ = refl , ∧-elim1 (noFloatedRestricted v) _ e₀ , ∧-elim2 (noFloatedRestricted v) _ e₀
      nfrSplit reuseG  u32L        _   e₀ = refl , ∧-elim1 (noFloatedRestricted v) _ e₀ , ∧-elim2 (noFloatedRestricted v) _ e₀
      nfrSplit reuseG  u64L        _   e₀ = refl , ∧-elim1 (noFloatedRestricted v) _ e₀ , ∧-elim2 (noFloatedRestricted v) _ e₀
      nfrSplit reuseG  i64L        _   e₀ = refl , ∧-elim1 (noFloatedRestricted v) _ e₀ , ∧-elim2 (noFloatedRestricted v) _ e₀
      nfrSplit reuseG  wboolL      _   e₀ = refl , ∧-elim1 (noFloatedRestricted v) _ e₀ , ∧-elim2 (noFloatedRestricted v) _ e₀
      nfrSplit reuseG  (optL _)    _   e₀ = refl , ∧-elim1 (noFloatedRestricted v) _ e₀ , ∧-elim2 (noFloatedRestricted v) _ e₀

      stepLiveG : ∀ gr ly → (ly≢ : ly ≢ erasedL) →
                  proj₂ (checkTm ctx cenv (Let x ly gr v body)) ≡ true →
                  noFloatedRestricted (Let x ly gr v body) ≡ true →
                  nullBool (restrictedFree cenv [] (Let x ly gr v body)) ≡ true →
                  let v′ , n₁   = anfT ctx cenv′ ren n v
                      cenv₁ , _ = tailComp ctx cenv′ v′
                      body′ , _ = anfT ctx ((aName n₁ , ly , gr) ∷ cenv₁) ((x , n₁) ∷ ren) (suc n₁) body
                      ceF , cpF = tailComp ctx cenv′ (flatLet (aName n₁) ly gr v′ body′)
                  in UnresSpine n cenv′ ceF × (nullBool (restrictedFree ceF [] cpF) ≡ true)
      stepLiveG gr ly ly≢ chk₀ nfr₀ ok₀
        rewrite checkTm-live-unfold ctx cenv x ly gr v body ly≢
        with nfrSplit gr ly ly≢ nfr₀
      ... | refl , nfrV , nfrB =
        let r1        = ∧-elim2 (liveLayOk ly) _ chk₀
            chkV      = ∧-elim1 (proj₂ (checkTm ctx cenv v)) _ r1
            r2        = ∧-elim2 (proj₂ (checkTm ctx cenv v)) _ r1
            r3        = ∧-elim2 (layoutAgree (inferLay ctx cenv v) ly) _ r2
            r4        = ∧-elim2 (reuseCaptureOk reuseG v cenv ly) _ r3
            chkB      = ∧-elim1 (proj₂ (checkTm ctx ((x , ly , reuseG) ∷ cenv) body)) _ r4
            sp        = trans (sym (nullBool-++ (restrictedFree cenv [] v) (restrictedFree cenv (x ∷ []) body))) ok₀
            okV       = ∧-elim1 (nullBool (restrictedFree cenv [] v)) _ sp
            okB₀      = ∧-elim2 (nullBool (restrictedFree cenv [] v)) _ sp
            okB₁      = okB-reuse x ly cenv body okB₀
            v′ , n₁   = anfT ctx cenv′ ren n v
            n≤n₁ , sr = anfT-range ctx cenv′ ren n v
            usV , _   = noFloatedRestricted-tailComp ctx v rw rfs chkV nfrV okV
            rfs₁      = rfSafe-unresSpine rw usV rfs
            rw₁       = renWf-weaken n≤n₁ rw
            rfs₂      = rfSafe-bothReuse x ly rw₁ rfs₁
            usB , okCp = noFloatedRestricted-tailComp ctx body (renWf-push x rw₁) rfs₂ chkB nfrB okB₁
            eqTc , usF = tailComp-flatLet-unres ctx (aName n₁) ly reuseG _ ly≢ sr usV refl
                           (usWeaken (m≤n⇒m≤1+n n≤n₁) usB)
        in usF , subst (λ ec → nullBool (restrictedFree (proj₁ ec) [] (proj₂ ec)) ≡ true) (sym eqTc) okCp
    noFloatedRestricted-tailComp _ (Letp _ _ _ _) _ _ _ () _
    noFloatedRestricted-tailComp ctx (Su u) rw rfs chkOk nfr ok =
      let _ , _ , okAt , stepW = noFloatedRestricted-anfTOne ctx u rw rfs chkOk nfr ok
      in stepW (Su _) usBase okAt
    noFloatedRestricted-tailComp ctx (Uncons u) rw rfs chkOk nfr ok =
      let _ , _ , okAt , stepW = noFloatedRestricted-anfTOne ctx u rw rfs chkOk nfr ok
      in stepW (Uncons _) usBase okAt
    noFloatedRestricted-tailComp {n} {cenv} {ren} {cenv′} ctx (Pair a b) rw rfs chkOk nfr ok =
      let chkA = ∧-elim1 (proj₂ (checkTm ctx cenv a)) _ chkOk
          chkB = ∧-elim2 (proj₂ (checkTm ctx cenv a)) _ chkOk
          sp   = trans (sym (nullBool-++ (restrictedFree cenv [] a) (restrictedFree cenv [] b))) ok
          okA  = ∧-elim1 (nullBool (restrictedFree cenv [] a)) _ sp
          okB  = ∧-elim2 (nullBool (restrictedFree cenv [] a)) _ sp
          item₁ , aa , cenv₁ , n₁ = anfTOne opK ctx cenv′ ren n a
          item₂ , ab , cenv₂ , _  = anfTOne opK ctx cenv₁ ren n₁ b
          abA  = anfTOne-atomBounded {n} {cenv′} {ren} opK ctx a rw
          rw₁ , us₁ , okAa₁ , stepW₁ = noFloatedRestricted-anfTOne ctx a rw rfs chkA (∧-elim1 (noFloatedRestricted a) _ nfr) okA
          rfs₁ = rfSafe-unresSpine rw us₁ rfs
          _   , us₂ , okAb₂ , stepW₂ = noFloatedRestricted-anfTOne ctx b rw₁ rfs₁ chkB (∧-elim2 (noFloatedRestricted a) _ nfr) okB
          okAa₂  = rfAtomBounded-unres abA us₂ okAa₁
          okCore = trans (nullBool-++ (restrictedFree cenv₂ [] aa) (restrictedFree cenv₂ [] ab))
                         (∧-intro okAa₂ okAb₂)
          usB , okCpB   = stepW₂ (Pair aa ab) usBase okCore
          usAll , okAll = stepW₁ (wrapTOps (item₂ ∷ []) (Pair aa ab)) usB okCpB
          eqWrap = wrapTOps-cons item₁ (item₂ ∷ []) (Pair aa ab)
      in subst (λ tm → UnresSpine n cenv′ (proj₁ (tailComp ctx cenv′ tm))) (sym eqWrap) usAll
       , subst (λ tm → nullBool (restrictedFree (proj₁ (tailComp ctx cenv′ tm)) [] (proj₂ (tailComp ctx cenv′ tm))) ≡ true) (sym eqWrap) okAll
    noFloatedRestricted-tailComp {cenv = cenv} ctx (Con d c ts) rw rfs chkOk nfr ok =
      let esOk = ∧-elim1 (proj₂ (checkSeq ctx cenv ts)) _ chkOk
          _ , _ , okAts , stepWL = noFloatedRestricted-anfTList ctx ts rw rfs esOk nfr ok
      in stepWL (Con d c _) usBase okAts
    noFloatedRestricted-tailComp ctx (Wrd lay op ts) rw rfs chkOk nfr ok =
      let esOk = ∧-elim2 (liveLayOk lay) _ chkOk
          _ , _ , okAts , stepWL = noFloatedRestricted-anfTList ctx ts rw rfs esOk nfr ok
      in stepWL (Wrd lay op _) usBase okAts
    noFloatedRestricted-tailComp {cenv = cenv} ctx (Call nm ts) rw rfs chkOk nfr ok =
      let esOk = ∧-elim1 (proj₂ (checkSeq ctx cenv ts)) _ chkOk
          _ , _ , okAts , stepWL = noFloatedRestricted-anfTList ctx ts rw rfs esOk nfr ok
      in stepWL (Call nm _) usBase okAts
    noFloatedRestricted-tailComp {n} {cenv} {ren} {cenv′} ctx (Stream seed caps step) rw rfs chkOk nfr ok =
      let ecOk = ∧-elim1 (proj₂ (checkCaps ctx cenv caps)) _ chkOk
          r1   = ∧-elim2 (proj₂ (checkCaps ctx cenv caps)) _ chkOk
          esOk = ∧-elim1 (proj₂ (checkTm ctx cenv seed)) _ r1
          sp   = trans (sym (nullBool-++ (restrictedFreeCaps cenv [] caps) (restrictedFree cenv [] seed))) ok
          okC  = ∧-elim1 (nullBool (restrictedFreeCaps cenv [] caps)) _ sp
          okS  = ∧-elim2 (nullBool (restrictedFreeCaps cenv [] caps)) _ sp
          items , acaps , cenv₁ , n₁ = anfTCaps ctx cenv′ ren 0 n caps
          itemS , aseed , cenv₂ , _  = anfTOne opK ctx cenv₁ ren n₁ seed
          rw₁ , us₁ , absC , okAcs₁ , stepWC = noFloatedRestricted-anfTCaps ctx 0 caps rw rfs ecOk (∧-elim1 (noFloatedRestrictedCaps caps) _ nfr) okC
          rfs₁ = rfSafe-unresSpine rw us₁ rfs
          _   , us₂ , okAsd₂ , stepWS = noFloatedRestricted-anfTOne ctx seed rw₁ rfs₁ esOk (∧-elim2 (noFloatedRestrictedCaps caps) _ nfr) okS
          okAcs₂ = rfCaps-unres acaps absC us₂ okAcs₁
          okCore = trans (nullBool-++ (restrictedFreeCaps cenv₂ [] acaps) (restrictedFree cenv₂ [] aseed))
                         (∧-intro okAcs₂ okAsd₂)
          usS , okCpS   = stepWS (Stream aseed acaps step) usBase okCore
          usAll , okAll = stepWC (wrapTOps (itemS ∷ []) (Stream aseed acaps step)) usS okCpS
          eqWrap = wrapTOps-++ items (itemS ∷ []) (Stream aseed acaps step)
      in subst (λ tm → UnresSpine n cenv′ (proj₁ (tailComp ctx cenv′ tm))) (sym eqWrap) usAll
       , subst (λ tm → nullBool (restrictedFree (proj₁ (tailComp ctx cenv′ tm)) [] (proj₂ (tailComp ctx cenv′ tm))) ≡ true) (sym eqWrap) okAll
      where
      rfCaps-unres : ∀ {m e₁ e₂} cs →
                     All (λ (_ , at) → AtomBounded m at) cs →
                     UnresSpine m e₁ e₂ →
                     nullBool (restrictedFreeCaps e₁ [] cs) ≡ true →
                     nullBool (restrictedFreeCaps e₂ [] cs) ≡ true
      rfCaps-unres []            all[]         _  _   = refl
      rfCaps-unres {e₁ = e₁} {e₂ = e₂} ((_ , u) ∷ cs) (ab ∷ₐ abs) us eq₀ =
        let sp₀ = trans (sym (nullBool-++ (restrictedFree e₁ [] u) (restrictedFreeCaps e₁ [] cs))) eq₀
        in trans (nullBool-++ (restrictedFree e₂ [] u) (restrictedFreeCaps e₂ [] cs))
                 (∧-intro (rfAtomBounded-unres ab us (∧-elim1 (nullBool (restrictedFree e₁ [] u)) _ sp₀))
                          (rfCaps-unres cs abs us (∧-elim2 (nullBool (restrictedFree e₁ [] u)) _ sp₀)))
    noFloatedRestricted-tailComp ctx (Match s arms) rw rfs _ nfr ok
      with s | nfr
    ... | Var x      | _ = usBase , restrictedFree-anfT ctx (Match (Var x) arms) rw rfs ok
    ... | Ze         | _ = usBase , restrictedFree-anfT ctx (Match Ze arms) rw rfs ok
    ... | Tt         | _ = usBase , restrictedFree-anfT ctx (Match Tt arms) rw rfs ok
    ... | Con d c [] | _ = usBase , restrictedFree-anfT ctx (Match (Con d c []) arms) rw rfs ok
    ... | Wrd l o [] | _ = usBase , restrictedFree-anfT ctx (Match (Wrd l o []) arms) rw rfs ok

    noFloatedRestricted-anfTOne : ∀ {n cenv ren cenv′} ctx t →
                                  RenWf n ren →
                                  RfSafe cenv [] ren cenv′ [] →
                                  proj₂ (checkTm ctx cenv t) ≡ true →
                                  noFloatedRestricted t ≡ true →
                                  nullBool (restrictedFree cenv [] t) ≡ true →
                                  let item , at , cenv₁ , n₁ = anfTOne opK ctx cenv′ ren n t
                                  in RenWf n₁ ren ×
                                     UnresSpine n cenv′ cenv₁ ×
                                     (nullBool (restrictedFree cenv₁ [] at) ≡ true) ×
                                     (∀ body →
                                      UnresSpine n₁ cenv₁ (proj₁ (tailComp ctx cenv₁ body)) →
                                      nullBool (restrictedFree (proj₁ (tailComp ctx cenv₁ body)) []
                                                  (proj₂ (tailComp ctx cenv₁ body))) ≡ true →
                                      let ceW , cpW = tailComp ctx cenv′ (wrapTOps (item ∷ []) body)
                                      in UnresSpine n cenv′ ceW × (nullBool (restrictedFree ceW [] cpW) ≡ true))
    noFloatedRestricted-anfTOne {n} {ren = ren} {cenv′ = cenv′} ctx t rw rfs chkOk nfr ok
      with viewAnfTOne opK ctx cenv′ ren n t
    ... | atovReady _ eqAt eq₁ _ rewrite eq₁ =
      rw , usBase
      , subst (λ tm → nullBool (restrictedFree cenv′ [] tm) ≡ true) (sym eqAt)
              (restrictedFree-anfT ctx t rw rfs ok)
      , (λ _ usB okB → usB , okB)
    ... | atovBind eq₁ _ rewrite eq₁ =
      let t′ , k        = anfT ctx cenv′ ren n t
          cenv_t , cp   = tailComp ctx cenv′ t′
          lay           = nonErased (inferLay ctx cenv_t cp)
          g             = opGrade opK cenv_t cp
          n≤k , sr      = anfT-range ctx cenv′ ren n t
          usT , okCpT   = noFloatedRestricted-tailComp ctx t rw rfs chkOk nfr ok
          g≡r           = cong (λ b → if b then reuseG else linearG) okCpT
          us₁           = subst (λ gr → UnresSpine n cenv′ ((aName k , lay , gr) ∷ cenv_t))
                                (sym g≡r) (usReuse (aName k) lay usT)
          rw₁           = renWf-weaken (m≤n⇒m≤1+n n≤k) rw
      in rw₁ , us₁ , hitAt k g≡r , stepW n≤k sr usT g≡r
      where
      t′     = proj₁ (anfT ctx cenv′ ren n t)
      k      = proj₂ (anfT ctx cenv′ ren n t)
      cenv_t = proj₁ (tailComp ctx cenv′ t′)
      cp     = proj₂ (tailComp ctx cenv′ t′)
      lay    = nonErased (inferLay ctx cenv_t cp)
      g      = opGrade opK cenv_t cp

      hitAt : ∀ m → g ≡ reuseG →
              nullBool (restrictedFree ((aName m , lay , g) ∷ cenv_t) [] (Var (aName m))) ≡ true
      hitAt m eqG rewrite eqG with aName m ≟ aName m
      ... | no ¬p = ⊥-elim (¬p refl)
      ... | yes _ = refl

      stepW : n ≤ k → SpineRange n k t′ → UnresSpine n cenv′ cenv_t → g ≡ reuseG →
              ∀ body →
              UnresSpine (suc k) ((aName k , lay , g) ∷ cenv_t)
                         (proj₁ (tailComp ctx ((aName k , lay , g) ∷ cenv_t) body)) →
              nullBool (restrictedFree (proj₁ (tailComp ctx ((aName k , lay , g) ∷ cenv_t) body)) []
                          (proj₂ (tailComp ctx ((aName k , lay , g) ∷ cenv_t) body))) ≡ true →
              let ceW , cpW = tailComp ctx cenv′ (flatLet (aName k) (nonErased lay) g t′ body)
              in UnresSpine n cenv′ ceW × (nullBool (restrictedFree ceW [] cpW) ≡ true)
      stepW n≤k sr usT eqG body usB okB
        rewrite nonErased-idem (inferLay ctx cenv_t cp) =
        let eqTc , usF = tailComp-flatLet-unres ctx (aName k) lay g body
                           (nonErased≢ (inferLay ctx cenv_t cp)) sr usT eqG
                           (usWeaken (m≤n⇒m≤1+n n≤k) usB)
        in usF , subst (λ ec → nullBool (restrictedFree (proj₁ ec) [] (proj₂ ec)) ≡ true) (sym eqTc) okB

    noFloatedRestricted-anfTList : ∀ {n cenv ren cenv′} ctx ts →
                                   RenWf n ren →
                                   RfSafe cenv [] ren cenv′ [] →
                                   proj₂ (checkSeq ctx cenv ts) ≡ true →
                                   noFloatedRestrictedList ts ≡ true →
                                   nullBool (restrictedFreeList cenv [] ts) ≡ true →
                                   let items , ats , cenv₁ , n₁ = anfTList ctx cenv′ ren n ts
                                   in RenWf n₁ ren ×
                                      UnresSpine n cenv′ cenv₁ ×
                                      (nullBool (restrictedFreeList cenv₁ [] ats) ≡ true) ×
                                      (∀ body →
                                       UnresSpine n₁ cenv₁ (proj₁ (tailComp ctx cenv₁ body)) →
                                       nullBool (restrictedFree (proj₁ (tailComp ctx cenv₁ body)) []
                                                   (proj₂ (tailComp ctx cenv₁ body))) ≡ true →
                                       let ceW , cpW = tailComp ctx cenv′ (wrapTOps items body)
                                       in UnresSpine n cenv′ ceW × (nullBool (restrictedFree ceW [] cpW) ≡ true))
    noFloatedRestricted-anfTList _ [] rw _ _ _ _ =
      rw , usBase , refl , (λ _ usB okB → usB , okB)
    noFloatedRestricted-anfTList {n} {cenv} {ren} {cenv′} ctx (t ∷ ts) rw rfs esOk nfr ok =
      let chkT  = ∧-elim1 (proj₂ (checkTm ctx cenv t)) _ esOk
          chkTs = ∧-elim2 (proj₂ (checkTm ctx cenv t)) _ esOk
          sp    = trans (sym (nullBool-++ (restrictedFree cenv [] t) (restrictedFreeList cenv [] ts))) ok
          okT   = ∧-elim1 (nullBool (restrictedFree cenv [] t)) _ sp
          okTs  = ∧-elim2 (nullBool (restrictedFree cenv [] t)) _ sp
          item , at , cenv₁ , n₁  = anfTOne opK ctx cenv′ ren n t
          items , ats , cenv₂ , _ = anfTList ctx cenv₁ ren n₁ ts
          n≤n₁  = anfTOne-≤ opK ctx cenv′ ren n t
          abT   = anfTOne-atomBounded {n} {cenv′} {ren} opK ctx t rw
          rw₁ , us₁ , okAt₁ , stepW₁  = noFloatedRestricted-anfTOne ctx t rw rfs chkT (∧-elim1 (noFloatedRestricted t) _ nfr) okT
          rfs₁ = rfSafe-unresSpine rw us₁ rfs
          rw₂ , us₂ , okAts₂ , stepWL = noFloatedRestricted-anfTList ctx ts rw₁ rfs₁ chkTs (∧-elim2 (noFloatedRestricted t) _ nfr) okTs
          okAt₂ = rfAtomBounded-unres abT us₂ okAt₁
      in rw₂ , usTrans us₁ (usWeaken n≤n₁ us₂)
       , trans (nullBool-++ (restrictedFree cenv₂ [] at) (restrictedFreeList cenv₂ [] ats))
               (∧-intro okAt₂ okAts₂)
       , (λ body usB okB →
            let usL , okL   = stepWL body usB okB
                usA , okA   = stepW₁ (wrapTOps items body) usL okL
                eqW         = wrapTOps-cons item items body
            in subst (λ tm → UnresSpine n cenv′ (proj₁ (tailComp ctx cenv′ tm))) (sym eqW) usA
             , subst (λ tm → nullBool (restrictedFree (proj₁ (tailComp ctx cenv′ tm)) [] (proj₂ (tailComp ctx cenv′ tm))) ≡ true) (sym eqW) okA)
      where
      anfTOne-≤ : ∀ knd ct ce rn m u → m ≤ proj₂ (proj₂ (proj₂ (anfTOne knd ct ce rn m u)))
      anfTOne-≤ knd ct ce rn m u with viewAnfTOne knd ct ce rn m u
      ... | atovReady _ _ eq₁ _ rewrite eq₁ = ≤-refl
      ... | atovBind eq₁ _      rewrite eq₁ = m≤n⇒m≤1+n (proj₁ (anfT-range ct ce rn m u))

    noFloatedRestricted-anfTCaps : ∀ {n cenv ren cenv′} ctx ix cs →
                                   RenWf n ren →
                                   RfSafe cenv [] ren cenv′ [] →
                                   proj₂ (checkCaps ctx cenv cs) ≡ true →
                                   noFloatedRestrictedCaps cs ≡ true →
                                   nullBool (restrictedFreeCaps cenv [] cs) ≡ true →
                                   let items , acs , cenv₁ , n₁ = anfTCaps ctx cenv′ ren ix n cs
                                   in RenWf n₁ ren ×
                                      UnresSpine n cenv′ cenv₁ ×
                                      All (λ (_ , at) → AtomBounded n₁ at) acs ×
                                      (nullBool (restrictedFreeCaps cenv₁ [] acs) ≡ true) ×
                                      (∀ body →
                                       UnresSpine n₁ cenv₁ (proj₁ (tailComp ctx cenv₁ body)) →
                                       nullBool (restrictedFree (proj₁ (tailComp ctx cenv₁ body)) []
                                                   (proj₂ (tailComp ctx cenv₁ body))) ≡ true →
                                       let ceW , cpW = tailComp ctx cenv′ (wrapTOps items body)
                                       in UnresSpine n cenv′ ceW × (nullBool (restrictedFree ceW [] cpW) ≡ true))
    noFloatedRestricted-anfTCaps _ _ [] rw _ _ _ _ =
      rw , usBase , all[] , refl , (λ _ usB okB → usB , okB)
    noFloatedRestricted-anfTCaps {n} {cenv} {ren} {cenv′} ctx ix ((_ , t) ∷ cs) rw rfs ecOk nfr ok =
      let chkT  = ∧-elim1 (proj₂ (checkTm ctx cenv t)) _ ecOk
          chkCs = ∧-elim2 (proj₂ (checkTm ctx cenv t)) _ ecOk
          sp    = trans (sym (nullBool-++ (restrictedFree cenv [] t) (restrictedFreeCaps cenv [] cs))) ok
          okT   = ∧-elim1 (nullBool (restrictedFree cenv [] t)) _ sp
          okCs  = ∧-elim2 (nullBool (restrictedFree cenv [] t)) _ sp
          item , at , cenv₁ , n₁   = anfTOne opK ctx cenv′ ren n t
          items , acs , cenv₂ , _  = anfTCaps ctx cenv₁ ren (suc ix) n₁ cs
          n≤n₁  = anfTOne-≤ opK ctx cenv′ ren n t
          n₁≤n₂ = anfTCaps-≤ ctx cenv₁ ren (suc ix) n₁ cs
          abT   = anfTOne-atomBounded {n} {cenv′} {ren} opK ctx t rw
          rw₁ , us₁ , okAt₁ , stepW₁  = noFloatedRestricted-anfTOne ctx t rw rfs chkT (∧-elim1 (noFloatedRestricted t) _ nfr) okT
          rfs₁ = rfSafe-unresSpine rw us₁ rfs
          rw₂ , us₂ , absCs , okAcs₂ , stepWC = noFloatedRestricted-anfTCaps ctx (suc ix) cs rw₁ rfs₁ chkCs (∧-elim2 (noFloatedRestricted t) _ nfr) okCs
          okAt₂ = rfAtomBounded-unres abT us₂ okAt₁
      in rw₂ , usTrans us₁ (usWeaken n≤n₁ us₂)
       , (atomBounded-weaken n₁≤n₂ abT ∷ₐ absCs)
       , trans (nullBool-++ (restrictedFree cenv₂ [] at) (restrictedFreeCaps cenv₂ [] acs))
               (∧-intro okAt₂ okAcs₂)
       , (λ body usB okB →
            let usL , okL   = stepWC body usB okB
                usA , okA   = stepW₁ (wrapTOps items body) usL okL
                eqW         = wrapTOps-cons item items body
            in subst (λ tm → UnresSpine n cenv′ (proj₁ (tailComp ctx cenv′ tm))) (sym eqW) usA
             , subst (λ tm → nullBool (restrictedFree (proj₁ (tailComp ctx cenv′ tm)) [] (proj₂ (tailComp ctx cenv′ tm))) ≡ true) (sym eqW) okA)
      where
      anfTOne-≤ : ∀ knd ct ce rn m u → m ≤ proj₂ (proj₂ (proj₂ (anfTOne knd ct ce rn m u)))
      anfTOne-≤ knd ct ce rn m u with viewAnfTOne knd ct ce rn m u
      ... | atovReady _ _ eq₁ _ rewrite eq₁ = ≤-refl
      ... | atovBind eq₁ _      rewrite eq₁ = m≤n⇒m≤1+n (proj₁ (anfT-range ct ce rn m u))

      anfTCaps-≤ : ∀ ct ce rn i m xs → m ≤ proj₂ (proj₂ (proj₂ (anfTCaps ct ce rn i m xs)))
      anfTCaps-≤ _  _  _  _ _ []            = ≤-refl
      anfTCaps-≤ ct ce rn i m ((_ , u) ∷ xs) =
        ≤-trans (anfTOne-≤ opK ct ce rn m u) (anfTCaps-≤ ct _ rn (suc i) _ xs)

  -- Master `reuseCaptureOk` preservation lemma for both `Let` and `anfTOne` operands!
  siteReuseSafe-tailComp : ∀ {n cenv ren cenv′} ctx g lay tm →
                           CEnvRel n cenv ren cenv′ →
                           proj₂ (checkTm ctx cenv tm) ≡ true →
                           siteReuseSafe g lay tm ≡ true →
                           reuseCaptureOk g tm cenv lay ≡ true →
                           let tm′ , _     = anfT ctx cenv′ ren n tm
                               cenv₁ , cp  = tailComp ctx cenv′ tm′
                           in reuseCaptureOk g cp cenv₁ lay ≡ true
  siteReuseSafe-tailComp _   linearG _   _  _   _     _   _   = refl
  siteReuseSafe-tailComp _   affineG _   _  _   _     _   _   = refl
  siteReuseSafe-tailComp ctx reuseG  lay tm cer chkOk sOk cOk
    with ∨-elim (dataLay? lay) (noFloatedRestricted tm) sOk
  ... | inj₁ dOk  = ∨-intro1 _ dOk
  ... | inj₂ nfrOk with ∨-elim (dataLay? lay) (nullBool (restrictedFree _ [] tm)) cOk
  ...   | inj₁ dOk  = ∨-intro1 _ dOk
  ...   | inj₂ rfOk =
    ∨-intro2 (dataLay? lay)
      (proj₂ (noFloatedRestricted-tailComp ctx tm (CEnvRel.cerRen cer) (cenvRel⇒rfSafe cer) chkOk nfrOk rfOk))

  siteReuseSafe-anfTOne : ∀ {n cenv ren cenv′} ctx g lay tm →
                          CEnvRel n cenv ren cenv′ →
                          proj₂ (checkTm ctx cenv tm) ≡ true →
                          siteReuseSafe g lay tm ≡ true →
                          reuseCaptureOk g tm cenv lay ≡ true →
                          let _ , at , cenv₁ , _ = anfTOne opK ctx cenv′ ren n tm
                          in reuseCaptureOk g at cenv₁ lay ≡ true
  siteReuseSafe-anfTOne _   linearG _   _  _   _     _   _   = refl
  siteReuseSafe-anfTOne _   affineG _   _  _   _     _   _   = refl
  siteReuseSafe-anfTOne ctx reuseG  lay tm cer chkOk sOk cOk
    with ∨-elim (dataLay? lay) (noFloatedRestricted tm) sOk
  ... | inj₁ dOk   = ∨-intro1 _ dOk
  ... | inj₂ nfrOk with ∨-elim (dataLay? lay) (nullBool (restrictedFree _ [] tm)) cOk
  ...   | inj₁ dOk  = ∨-intro1 _ dOk
  ...   | inj₂ rfOk =
    let _ , _ , okAt , _ = noFloatedRestricted-anfTOne ctx tm (CEnvRel.cerRen cer) (cenvRel⇒rfSafe cer) chkOk nfrOk rfOk
    in ∨-intro2 (dataLay? lay) okAt

------------------------------------------------------------------------
-- 3b.3. `PathRel`, `PathsRel`, `checkTm-anfT`, `checkFun-anfTyped`,
--       `checkProg-anfTyped`, `checkProg-anfTyped-dataReuse`, and
--       sharpness counterexamples on non-`Data` `reuseG` sites.
------------------------------------------------------------------------

-- On `liveP` paths, ANF preserves variable use counts with exact
-- equality; on `deadP` (aborting) paths, hoisting an aborting later
-- operand past an already-atomic earlier operand can drop that atom's
-- uses (`u′ ≤ u`), and every `Muro.IR.Check` obligation on `deadP`
-- (`reuseG`, `affineG`, `linearG` on `deadP`, and `pathUnused`) is
-- downward-closed.
PathUseRel : PathKind → ℕ → ℕ → Set
PathUseRel liveP a b = a ≡ b
PathUseRel deadP a b = a ≤ b

record PathRel (ren : Ren) (p′ p : Path) : Set where
  constructor mkPr
  field
    prKind    : proj₁ p′ ≡ proj₁ p
    prUse     : ∀ y → PathUseRel (proj₁ p) (proj₂ p′ (renVar ren y)) (proj₂ p y)
    prUnbound : proj₂ p′ unboundSym ≡ 0
    prOut     : ∀ j → (∀ y → renVar ren y ≢ aName j) → proj₂ p′ (aName j) ≡ 0

data PathsRel (ren : Ren) : List Path → List Path → Set where
  pr[] : PathsRel ren [] []
  pr∷  : ∀ {p′ p ps′ ps} → PathRel ren p′ p → PathsRel ren ps′ ps → PathsRel ren (p′ ∷ ps′) (p ∷ ps)

private
  ++-[]ʳ : ∀ {A : Set} (xs : List A) → xs ++ [] ≡ xs
  ++-[]ʳ []       = refl
  ++-[]ʳ (x ∷ xs) = cong (x ∷_) (++-[]ʳ xs)

  ≤-≤ᵇ1 : ∀ {a b} → a ≤ b → (b ≤ᵇ 1) ≡ true → (a ≤ᵇ 1) ≡ true
  ≤-≤ᵇ1 z≤n           _  = refl
  ≤-≤ᵇ1 (s≤s z≤n)     _  = refl
  ≤-≤ᵇ1 (s≤s (s≤s _)) ()

  ≤-≡ᵇ0 : ∀ {a b} → a ≤ b → (b ≡ᵇ 0) ≡ true → (a ≡ᵇ 0) ≡ true
  ≤-≡ᵇ0 z≤n       _  = refl
  ≤-≡ᵇ0 (s≤s _)   ()

  pathUseRel-refl0 : ∀ k → PathUseRel k 0 0
  pathUseRel-refl0 liveP = refl
  pathUseRel-refl0 deadP = z≤n

  pathRel-u0 : ∀ ren k → PathRel ren (k , u0) (k , u0)
  pathRel-u0 _ k = mkPr refl (λ _ → pathUseRel-refl0 k) refl (λ _ _ → refl)

  pathRel-var : ∀ {n ren} x j → RenWf n ren → renVar ren x ≡ aName j →
                PathRel ren (liveP , u1 (aName j)) (liveP , u1 x)
  pathRel-var {ren = ren} x j (mkRenWf _ inj) eqR =
    mkPr refl stepUse stepUnb stepOut
    where
    stepUse : ∀ y → u1 (aName j) (renVar ren y) ≡ u1 x y
    stepUse y with y ≟ x
    ... | yes y≡x rewrite y≡x | eqR with aName j ≟ aName j
    ...   | yes _ = refl
    ...   | no ¬p = ⊥-elim (¬p refl)
    stepUse y | no y≢x with renVar ren y ≟ aName j
    ...   | yes eqY = ⊥-elim (y≢x (inj y x j eqY eqR))
    ...   | no  _   = refl

    stepUnb : u1 (aName j) unboundSym ≡ 0
    stepUnb with unboundSym ≟ aName j
    ... | yes eq = ⊥-elim (unbound≢aName {j} eq)
    ... | no  _  = refl

    stepOut : ∀ m → (∀ y → renVar ren y ≢ aName m) → u1 (aName j) (aName m) ≡ 0
    stepOut m out with aName m ≟ aName j
    ... | yes eq = ⊥-elim (out x (trans eqR (sym eq)))
    ... | no  _  = refl

  pathRel-eqˡ : ∀ {ren q′ p′ p} → PathEq q′ p′ → PathRel ren p′ p → PathRel ren q′ p
  pathRel-eqˡ {ren} {q′ = (_ , uq)} {p′ = (_ , up)} {p = (kp , vp)} (ek , eu) (mkPr pk pu punb pout) =
    mkPr (trans ek pk)
         (λ y → subst (λ c → PathUseRel kp c (vp y)) (sym (eu (renVar ren y))) (pu y))
         (trans (eu unboundSym) punb)
         (λ j out → trans (eu (aName j)) (pout j out))

  pathsRel-eqˡ : ∀ {ren qs′ ps′ ps} → PathsEq qs′ ps′ → PathsRel ren ps′ ps → PathsRel ren qs′ ps
  pathsRel-eqˡ pe[]        pr[]          = pr[]
  pathsRel-eqˡ (pe∷ eq es) (pr∷ pr₁ prs) = pr∷ (pathRel-eqˡ eq pr₁) (pathsRel-eqˡ es prs)

  pathRel-eqʳ : ∀ {ren p′ q p} → PathRel ren p′ q → PathEq q p → PathRel ren p′ p
  pathRel-eqʳ {ren} {p′ = (_ , up′)} {q = (kq , vq)} {p = (kp , vp)} (mkPr pk pu punb pout) (ek , eu) =
    step ek pk pu
    where
    step : ∀ (ek₀ : kq ≡ kp) → _ ≡ kq →
           (∀ y → PathUseRel kq (up′ (renVar ren y)) (vq y)) →
           PathRel ren (_ , up′) (kp , vp)
    step refl pk₀ pu₀ =
      mkPr pk₀
           (λ y → subst (PathUseRel kq (up′ (renVar ren y))) (eu y) (pu₀ y))
           punb
           pout

  pathsRel-eqʳ : ∀ {ren ps′ qs ps} → PathsRel ren ps′ qs → PathsEq qs ps → PathsRel ren ps′ ps
  pathsRel-eqʳ pr[]          pe[]        = pr[]
  pathsRel-eqʳ (pr∷ pr₁ prs) (pe∷ eq es) = pr∷ (pathRel-eqʳ pr₁ eq) (pathsRel-eqʳ prs es)

  pathsRel-++ : ∀ {ren ps₁′ ps₁ ps₂′ ps₂} →
                PathsRel ren ps₁′ ps₁ → PathsRel ren ps₂′ ps₂ →
                PathsRel ren (ps₁′ ++ ps₂′) (ps₁ ++ ps₂)
  pathsRel-++ pr[]          pr₂ = pr₂
  pathsRel-++ (pr∷ pr₁ prs) pr₂ = pr∷ pr₁ (pathsRel-++ prs pr₂)

  pathRel-seqOne : ∀ {ren p₁′ p₁ p₂′ p₂} →
                   PathRel ren p₁′ p₁ → PathRel ren p₂′ p₂ →
                   PathRel ren (seqOne p₁′ p₂′) (seqOne p₁ p₂)
  pathRel-seqOne {p₁′ = deadP , _}  {p₁ = deadP , _}  pr₁ _   = pr₁
  pathRel-seqOne {p₁′ = deadP , _}  {p₁ = liveP , _}  (mkPr () _ _ _) _
  pathRel-seqOne {p₁′ = liveP , _}  {p₁ = deadP , _}  (mkPr () _ _ _) _
  pathRel-seqOne {p₁′ = liveP , u₁′} {p₁ = liveP , u₁} {p₂′ = liveP , u₂′} {p₂ = liveP , u₂}
                 (mkPr _ pu₁ punb₁ pout₁) (mkPr _ pu₂ punb₂ pout₂) =
    mkPr refl
         (λ y → cong₂ _+_ (pu₁ y) (pu₂ y))
         (cong₂ _+_ punb₁ punb₂)
         (λ j out → cong₂ _+_ (pout₁ j out) (pout₂ j out))
  pathRel-seqOne {p₁′ = liveP , _}  {p₁ = liveP , _}  {p₂′ = liveP , _}  {p₂ = deadP , _}
                 _ (mkPr () _ _ _)
  pathRel-seqOne {p₁′ = liveP , _}  {p₁ = liveP , _}  {p₂′ = deadP , _}  {p₂ = liveP , _}
                 _ (mkPr () _ _ _)
  pathRel-seqOne {p₁′ = liveP , u₁′} {p₁ = liveP , u₁} {p₂′ = deadP , u₂′} {p₂ = deadP , u₂}
                 (mkPr _ pu₁ punb₁ pout₁) (mkPr _ pu₂ punb₂ pout₂) =
    mkPr refl
         (λ y → +-mono-≤ (subst (_≤ u₁ y) (sym (pu₁ y)) ≤-refl) (pu₂ y))
         (cong₂ _+_ punb₁ punb₂)
         (λ j out → cong₂ _+_ (pout₁ j out) (pout₂ j out))

  pathsRel-map-seqOne : ∀ {ren p′ p qs′ qs} →
                        PathRel ren p′ p → PathsRel ren qs′ qs →
                        PathsRel ren (map (seqOne p′) qs′) (map (seqOne p) qs)
  pathsRel-map-seqOne _   pr[]          = pr[]
  pathsRel-map-seqOne pr₁ (pr∷ pr₂ prs) =
    pr∷ (pathRel-seqOne pr₁ pr₂) (pathsRel-map-seqOne pr₁ prs)

  pathsRel-seq : ∀ {ren ps′ ps qs′ qs} →
                 PathsRel ren ps′ ps → PathsRel ren qs′ qs →
                 PathsRel ren (seqPaths ps′ qs′) (seqPaths ps qs)
  pathsRel-seq pr[]          _   = pr[]
  pathsRel-seq (pr∷ pr₁ prs) prQ =
    pathsRel-++ (pathsRel-map-seqOne pr₁ prQ) (pathsRel-seq prs prQ)

  -- Commuting an already-atomic live operand `u_a` past a later
  -- computation `ps_r`: exact equality on `liveP` (via `+-comm`) and
  -- `u_r′ ≤ u_a + u_r` on `deadP` (via `+-mono-≤ z≤n`).
  pathRel-commLive : ∀ {ren u_a′ u_a p′ p} →
                     PathRel ren (liveP , u_a′) (liveP , u_a) →
                     PathRel ren p′ p →
                     PathRel ren (seqOne p′ (liveP , u_a′)) (seqOne (liveP , u_a) p)
  pathRel-commLive {p′ = liveP , u_r′} {p = liveP , u_r}
                   (mkPr _ puA punbA poutA) (mkPr _ puR punbR poutR) =
    mkPr refl
         (λ y → trans (cong₂ _+_ (puR y) (puA y)) (+-comm (u_r y) _))
         (cong₂ _+_ punbR punbA)
         (λ j out → cong₂ _+_ (poutR j out) (poutA j out))
  pathRel-commLive {p′ = liveP , _} {p = deadP , _} _ (mkPr () _ _ _)
  pathRel-commLive {p′ = deadP , _} {p = liveP , _} _ (mkPr () _ _ _)
  pathRel-commLive {p′ = deadP , _} {p = deadP , _}
                   _ (mkPr _ puR punbR poutR) =
    mkPr refl
         (λ y → +-mono-≤ z≤n (puR y))
         punbR
         poutR

  pathsRel-commLive : ∀ {ren u_a′ u_a ps′ ps} →
                      PathRel ren (liveP , u_a′) (liveP , u_a) →
                      PathsRel ren ps′ ps →
                      PathsRel ren (seqPaths ps′ ((liveP , u_a′) ∷ []))
                                   (seqPaths ((liveP , u_a) ∷ []) ps)
  pathsRel-commLive {ren} {u_a′} {u_a} {ps′} {ps} prA prs =
    subst (PathsRel ren (seqPaths ps′ ((liveP , u_a′) ∷ [])))
          (sym (++-[]ʳ (map (seqOne (liveP , u_a)) ps)))
          (go prs)
    where
    go : ∀ {qs′ qs} → PathsRel ren qs′ qs →
         PathsRel ren (seqPaths qs′ ((liveP , u_a′) ∷ []))
                      (map (seqOne (liveP , u_a)) qs)
    go pr[]          = pr[]
    go (pr∷ pr₁ rest) = pr∷ (pathRel-commLive prA pr₁) (go rest)

  pathRel-grade1 : ∀ g x {ren s′ p′ p} →
                   renVar ren x ≡ s′ →
                   PathRel ren p′ p →
                   pathGradeOk1 g x p ≡ true →
                   pathGradeOk1 g s′ p′ ≡ true
  pathRel-grade1 reuseG  _ _   _ _  = refl
  pathRel-grade1 affineG x {p′ = _ , _} {p = liveP , _} eqR (mkPr _ pu _ _) ok
    rewrite sym eqR | pu x = ok
  pathRel-grade1 affineG x {p′ = _ , _} {p = deadP , _} eqR (mkPr _ pu _ _) ok
    rewrite sym eqR = ≤-≤ᵇ1 (pu x) ok
  pathRel-grade1 linearG x {p′ = liveP , _} {p = liveP , _} eqR (mkPr _ pu _ _) ok
    rewrite sym eqR | pu x = ok
  pathRel-grade1 linearG _ {p′ = liveP , _} {p = deadP , _} _ (mkPr () _ _ _) _
  pathRel-grade1 linearG _ {p′ = deadP , _} {p = liveP , _} _ (mkPr () _ _ _) _
  pathRel-grade1 linearG x {p′ = deadP , _} {p = deadP , _} eqR (mkPr _ pu _ _) ok
    rewrite sym eqR = ≤-≤ᵇ1 (pu x) ok

  pathsRel-grade : ∀ g x {ren s′ ps′ ps} →
                   renVar ren x ≡ s′ →
                   PathsRel ren ps′ ps →
                   pathGradeOk g x ps ≡ true →
                   pathGradeOk g s′ ps′ ≡ true
  pathsRel-grade _ _ _   pr[]          _  = refl
  pathsRel-grade g x {ps = p ∷ _} eqR (pr∷ pr₁ prs) ok =
    ∧-intro (pathRel-grade1 g x eqR pr₁ (∧-elim1 (pathGradeOk1 g x p) _ ok))
            (pathsRel-grade g x eqR prs (∧-elim2 (pathGradeOk1 g x p) _ ok))

  pathRel-unused1 : ∀ x {ren s′ p′ p} →
                    renVar ren x ≡ s′ →
                    PathRel ren p′ p →
                    pathUnused1 x p ≡ true →
                    pathUnused1 s′ p′ ≡ true
  pathRel-unused1 x {p = liveP , _} eqR (mkPr _ pu _ _) ok
    rewrite sym eqR | pu x = ok
  pathRel-unused1 x {p = deadP , _} eqR (mkPr _ pu _ _) ok
    rewrite sym eqR = ≤-≡ᵇ0 (pu x) ok

  pathsRel-unused : ∀ x {ren s′ ps′ ps} →
                    renVar ren x ≡ s′ →
                    PathsRel ren ps′ ps →
                    pathUnused x ps ≡ true →
                    pathUnused s′ ps′ ≡ true
  pathsRel-unused _ _   pr[]          _  = refl
  pathsRel-unused x {ps = p ∷ _} eqR (pr∷ pr₁ prs) ok =
    ∧-intro (pathRel-unused1 x eqR pr₁ (∧-elim1 (pathUnused1 x p) _ ok))
            (pathsRel-unused x eqR prs (∧-elim2 (pathUnused1 x p) _ ok))

  pathsRel-outUnused : ∀ {n k ren ps′ ps} →
                       RenWf n ren → n ≤ k →
                       PathsRel ren ps′ ps →
                       pathUnused (aName k) ps′ ≡ true
  pathsRel-outUnused _  _   pr[]          = refl
  pathsRel-outUnused {k = k} rw n≤k (pr∷ (mkPr _ _ _ pout) prs) =
    ∧-intro (eq0-from-≡ (pout k (renWf-notAt rw n≤k)))
            (pathsRel-outUnused rw n≤k prs)

  pathRel-dropBoth : ∀ {n ren p′ p} x →
                     RenWf n ren →
                     PathRel ((x , n) ∷ ren) p′ p →
                     PathRel ren (dropBinder (aName n) p′) (dropBinder x p)
  pathRel-dropBoth {n} {ren} {p′ = k′ , u′} {p = k , u} x rw@(mkRenWf bw inj) (mkPr pk pu punb pout) =
    mkPr pk stepUse stepUnb stepOut
    where
    shadowedZero : ∀ y → y ≡ x → dropUse (aName n) u′ (renVar ren y) ≡ 0
    shadowedZero y y≡x with renVar ren y ≟ aName n
    ... | yes _ = refl
    ... | no  _ = oldZero (bw y)
      where
      notIn₁ : ∀ j → renVar ren y ≡ aName j → ∀ z → renVar ((x , n) ∷ ren) z ≢ aName j
      notIn₁ j eqJ z with z ≟ x
      ... | yes _   = λ eq → renWf-notAt rw ≤-refl y (trans eqJ (sym eq))
      ... | no  z≢x = λ eq → z≢x (trans (inj z y j eq eqJ) y≡x)

      oldZero : (renVar ren y ≡ unboundSym) ⊎ Σ ℕ (λ j → (j < n) × (renVar ren y ≡ aName j)) →
                u′ (renVar ren y) ≡ 0
      oldZero (inj₁ eqU)           rewrite eqU = punb
      oldZero (inj₂ (j , _ , eqJ)) rewrite eqJ = pout j (notIn₁ j eqJ)

    otherUse : ∀ y → y ≢ x → PathUseRel k (dropUse (aName n) u′ (renVar ren y)) (u y)
    otherUse y y≢x with renVar ren y ≟ aName n
    ... | yes eqN = ⊥-elim (renWf-notAt rw ≤-refl y eqN)
    ... | no  _   = subst (λ c → PathUseRel k (u′ c) (u y)) eqRen (pu y)
      where
      eqRen : renVar ((x , n) ∷ ren) y ≡ renVar ren y
      eqRen with y ≟ x
      ... | yes y≡x = ⊥-elim (y≢x y≡x)
      ... | no  _   = refl

    stepUse : ∀ y → PathUseRel k (dropUse (aName n) u′ (renVar ren y)) (dropUse x u y)
    stepUse y with y ≟ x
    ... | yes y≡x rewrite shadowedZero y y≡x = pathUseRel-refl0 k
    ... | no  y≢x = otherUse y y≢x

    stepUnb : dropUse (aName n) u′ unboundSym ≡ 0
    stepUnb with unboundSym ≟ aName n
    ... | yes eq = ⊥-elim (unbound≢aName {n} eq)
    ... | no  _  = punb

    stepOut : ∀ j → (∀ y → renVar ren y ≢ aName j) → dropUse (aName n) u′ (aName j) ≡ 0
    stepOut j out with aName j ≟ aName n
    ... | yes _   = refl
    ... | no  j≢n = pout j notIn₁
      where
      notIn₁ : ∀ z → renVar ((x , n) ∷ ren) z ≢ aName j
      notIn₁ z with z ≟ x
      ... | yes _ = λ eq → j≢n (sym eq)
      ... | no  _ = out z

  pathsRel-dropBoth : ∀ {n ren ps′ ps} x →
                      RenWf n ren →
                      PathsRel ((x , n) ∷ ren) ps′ ps →
                      PathsRel ren (map (dropBinder (aName n)) ps′) (map (dropBinder x) ps)
  pathsRel-dropBoth _ _  pr[]          = pr[]
  pathsRel-dropBoth x rw (pr∷ pr₁ prs) =
    pr∷ (pathRel-dropBoth x rw pr₁) (pathsRel-dropBoth x rw prs)

  ----------------------------------------------------------------------
  -- Path identities for singleton `u0`, front temporaries, and
  -- back-accumulator temporaries.
  ----------------------------------------------------------------------

  seqPaths-u0ʳ : ∀ ps → PathsEq (seqPaths ps ((liveP , u0) ∷ [])) ps
  seqPaths-u0ʳ []               = pe[]
  seqPaths-u0ʳ ((liveP , u) ∷ ps) =
    pe∷ (refl , (λ s → +-identityʳ (u s))) (seqPaths-u0ʳ ps)
  seqPaths-u0ʳ ((deadP , _) ∷ ps) =
    pe∷ (refl , (λ _ → refl)) (seqPaths-u0ʳ ps)

  seqPaths-u0ˡ : ∀ ps → PathsEq (seqPaths ((liveP , u0) ∷ []) ps) ps
  seqPaths-u0ˡ ps rewrite ++-[]ʳ (map (seqOne (liveP , u0)) ps) = go ps
    where
    goOne : ∀ p → PathEq (seqOne (liveP , u0) p) p
    goOne (liveP , _) = refl , (λ _ → refl)
    goOne (deadP , _) = refl , (λ _ → refl)

    go : ∀ qs → PathsEq (map (seqOne (liveP , u0)) qs) qs
    go []       = pe[]
    go (q ∷ qs) = pe∷ (goOne q) (go qs)

  u1-self : ∀ x → u1 x x ≡ 1
  u1-self x with x ≟ x
  ... | yes _ = refl
  ... | no ¬p = ⊥-elim (¬p refl)

  u1-other : ∀ x s → s ≢ x → u1 x s ≡ 0
  u1-other x s neq with s ≟ x
  ... | yes eq = ⊥-elim (neq eq)
  ... | no  _  = refl

  freshFront-ok : ∀ x qs → pathUnused x qs ≡ true →
                  freshUsedOnce x (seqPaths ((liveP , u1 x) ∷ []) qs) ≡ true
  freshFront-ok x qs ok rewrite ++-[]ʳ (map (seqOne (liveP , u1 x)) qs) = go qs ok
    where
    one : ∀ q → pathUnused1 x q ≡ true → freshUsedOnce1 x (seqOne (liveP , u1 x) q) ≡ true
    one (liveP , u) u0x rewrite u1-self x | eq0-to-≡ {u x} u0x = refl
    one (deadP , u) u0x rewrite u1-self x | eq0-to-≡ {u x} u0x = refl

    go : ∀ rs → pathUnused x rs ≡ true → freshUsedOnce x (map (seqOne (liveP , u1 x)) rs) ≡ true
    go []       _   = refl
    go (r ∷ rs) okR =
      ∧-intro (one r (∧-elim1 (pathUnused1 x r) _ okR))
              (go rs (∧-elim2 (pathUnused1 x r) _ okR))

  dropFront-eq : ∀ x qs → pathUnused x qs ≡ true →
                 PathsEq (map (dropBinder x) (seqPaths ((liveP , u1 x) ∷ []) qs)) qs
  dropFront-eq x qs ok rewrite ++-[]ʳ (map (seqOne (liveP , u1 x)) qs) = go qs ok
    where
    stepUse : ∀ u → pathUnused1 x (liveP , u) ≡ true →
              ∀ s → dropUse x (addUses (u1 x) u) s ≡ u s
    stepUse u ok0 s with s ≟ x
    ... | yes refl = sym (eq0-to-≡ {u s} ok0)
    ... | no  s≢x  rewrite u1-other x s s≢x = refl

    one : ∀ q → pathUnused1 x q ≡ true → PathEq (dropBinder x (seqOne (liveP , u1 x) q)) q
    one (liveP , u) ok0 = refl , stepUse u ok0
    one (deadP , u) ok0 = refl , stepUse u ok0

    go : ∀ rs → pathUnused x rs ≡ true →
         PathsEq (map (dropBinder x) (map (seqOne (liveP , u1 x)) rs)) rs
    go []       _   = pe[]
    go (r ∷ rs) okR =
      pe∷ (one r (∧-elim1 (pathUnused1 x r) _ okR))
          (go rs (∧-elim2 (pathUnused1 x r) _ okR))

  freshBackAcc-ok : ∀ x u_pre ps →
                    u_pre x ≡ 0 →
                    pathUnused x ps ≡ true →
                    freshUsedOnce x (seqPaths ps ((liveP , addUses u_pre (u1 x)) ∷ [])) ≡ true
  freshBackAcc-ok _ _     []       _   _  = refl
  freshBackAcc-ok x u_pre (p ∷ ps) eqP ok =
    ∧-intro (one p (∧-elim1 (pathUnused1 x p) _ ok))
            (freshBackAcc-ok x u_pre ps eqP (∧-elim2 (pathUnused1 x p) _ ok))
    where
    one : ∀ q → pathUnused1 x q ≡ true →
          freshUsedOnce1 x (seqOne q (liveP , addUses u_pre (u1 x))) ≡ true
    one (liveP , u) ok0 rewrite eq0-to-≡ {u x} ok0 | eqP | u1-self x = refl
    one (deadP , u) ok0 rewrite eq0-to-≡ {u x} ok0 = refl

  dropBackAcc-eq : ∀ x u_pre ps →
                   u_pre x ≡ 0 →
                   pathUnused x ps ≡ true →
                   PathsEq (map (dropBinder x) (seqPaths ps ((liveP , addUses u_pre (u1 x)) ∷ [])))
                           (seqPaths ps ((liveP , u_pre) ∷ []))
  dropBackAcc-eq _ _     []       _   _  = pe[]
  dropBackAcc-eq x u_pre (p ∷ ps) eqP ok =
    pe∷ (one p (∧-elim1 (pathUnused1 x p) _ ok))
        (dropBackAcc-eq x u_pre ps eqP (∧-elim2 (pathUnused1 x p) _ ok))
    where
    stepLive : ∀ u → (u x ≡ᵇ 0) ≡ true →
               ∀ s → dropUse x (addUses u (addUses u_pre (u1 x))) s ≡ addUses u u_pre s
    stepLive u ok0 s with s ≟ x
    ... | yes refl rewrite eq0-to-≡ {u s} ok0 | eqP = refl
    ... | no  s≢x  rewrite u1-other x s s≢x | +-identityʳ (u_pre s) = refl

    stepDead : ∀ u → (u x ≡ᵇ 0) ≡ true →
               ∀ s → dropUse x u s ≡ u s
    stepDead u ok0 s with s ≟ x
    ... | yes refl = sym (eq0-to-≡ {u s} ok0)
    ... | no  _    = refl

    one : ∀ q → pathUnused1 x q ≡ true →
          PathEq (dropBinder x (seqOne q (liveP , addUses u_pre (u1 x))))
                 (seqOne q (liveP , u_pre))
    one (liveP , u) ok0 = refl , stepLive u ok0
    one (deadP , u) ok0 = refl , stepDead u ok0

  ----------------------------------------------------------------------
  -- Checked atoms (`AtomChecked`) and environment-extension invariance.
  ----------------------------------------------------------------------

  opGrade-reuseCaptureOk : ∀ kind env cp lay →
                           reuseCaptureOk (opGrade kind env cp) cp env lay ≡ true
  opGrade-reuseCaptureOk scrutK _   _  _   = refl
  opGrade-reuseCaptureOk opK    env cp lay with nullBool (restrictedFree env [] cp) in eqRf
  ... | false = refl
  ... | true  =
    trans (cong (dataLay? lay ∨_) eqRf) (∨-trueʳ′ (dataLay? lay))

  ctorArgsOk-nil : ∀ ctx e₁ e₂ d c → ctorArgsOk ctx e₁ d c [] ≡ ctorArgsOk ctx e₂ d c []
  ctorArgsOk-nil ctx _ _ d c with CheckCtx.book ctx
  ... | nothing = refl
  ... | just db with ctorFields (just db) d c
  ...   | nothing = refl
  ...   | just []      = refl
  ...   | just (_ ∷ _) = refl

  record AtomChecked (ctx : CheckCtx) (cenv : CheckEnv) (n : ℕ) (at : Term) : Set where
    constructor mkAc
    field
      acBound : AtomBounded n at
      acUse   : UseMap
      acCheck : checkTm ctx cenv at ≡ (((liveP , acUse) ∷ []) , true)
      acOut   : ∀ j → n ≤ j → acUse (aName j) ≡ 0

  atomChecked-weaken : ∀ {ctx cenv n₁ n₂ at} → n₁ ≤ n₂ →
                       AtomChecked ctx cenv n₁ at →
                       AtomChecked ctx cenv n₂ at
  atomChecked-weaken le (mkAc ab u chk out) =
    mkAc (atomBounded-weaken le ab) u chk (λ j n₂≤j → out j (≤-trans le n₂≤j))

  checkTm-var-skip : ∀ ctx x y l g env → x ≢ y →
                     checkTm ctx ((y , l , g) ∷ env) (Var x) ≡ checkTm ctx env (Var x)
  checkTm-var-skip _ x y l g env neq rewrite lookupEnv-skip′ x y l g env neq = refl

  atomChecked-push : ∀ {ctx cenv n m at} l g →
                     n ≤ m →
                     AtomChecked ctx cenv n at →
                     AtomChecked ctx ((aName m , l , g) ∷ cenv) n at
  atomChecked-push {ctx} {cenv} {m = m} l g _ (mkAc abUnbound u chk out) =
    mkAc abUnbound u
         (trans (checkTm-var-skip ctx unboundSym (aName m) l g cenv (unbound≢aName {m})) chk)
         out
  atomChecked-push {ctx} {cenv} {m = m} l g n≤m (mkAc (abAnf {i} i<n) u chk out) =
    mkAc (abAnf i<n) u
         (trans (checkTm-var-skip ctx (aName i) (aName m) l g cenv
                  (λ eq → <⇒≢ (≤-trans i<n n≤m) (aName-inj eq)))
                chk)
         out
  atomChecked-push _ _ _ (mkAc abZe u chk out)  = mkAc abZe u chk out
  atomChecked-push _ _ _ (mkAc abTt u chk out)  = mkAc abTt u chk out
  atomChecked-push {ctx} {cenv} {m = m} {at = Con d c []} l g _ (mkAc abCon u chk out) =
    mkAc abCon u
         (trans (cong (λ b → (((liveP , u0) ∷ []) , b))
                      (ctorArgsOk-nil ctx ((aName m , l , g) ∷ cenv) cenv d c))
                chk)
         out
  atomChecked-push _ _ _ (mkAc abWrd u chk out) = mkAc abWrd u chk out

  atomChecked-tailComp : ∀ {lo hi ctx env n at rhs} →
                         n ≤ lo →
                         SpineRange lo hi rhs →
                         AtomChecked ctx env n at →
                         AtomChecked ctx (proj₁ (tailComp ctx env rhs)) n at
  atomChecked-tailComp {ctx = ctx} {env = env} _ (srBase nl) ac
    rewrite tailComp-base ctx env nl = ac
  atomChecked-tailComp n≤lo (srErased {j} {g} lo≤j _ srR) ac =
    atomChecked-tailComp n≤lo srR (atomChecked-push erasedL g (≤-trans n≤lo lo≤j) ac)
  atomChecked-tailComp {ctx = ctx} {env = env} n≤lo (srLet {j} {ly} {gy} {vy} {v2} ly≢ lo≤j _ srR) ac
    rewrite tailComp-live ctx env (aName j) gy vy v2 ly≢ =
    atomChecked-tailComp n≤lo srR (atomChecked-push ly gy (≤-trans n≤lo lo≤j) ac)
  atomChecked-tailComp {ctx = ctx} {env = env} n≤lo (srLetp {ja} {jb} {e} lo≤a _ lo≤b _ srR) ac =
    let la , lb = pairLayouts (inferLay ctx env e)
    in atomChecked-tailComp n≤lo srR
         (atomChecked-push lb affineG (≤-trans n≤lo lo≤b)
            (atomChecked-push la affineG (≤-trans n≤lo lo≤a) ac))

  anfTOne-≤₀ : ∀ kind ctx cenv ren n t → n ≤ proj₂ (proj₂ (proj₂ (anfTOne kind ctx cenv ren n t)))
  anfTOne-≤₀ kind ctx cenv ren n t with viewAnfTOne kind ctx cenv ren n t
  ... | atovReady _ _ eq₁ _ rewrite eq₁ = ≤-refl
  ... | atovBind eq₁ _      rewrite eq₁ = m≤n⇒m≤1+n (proj₁ (anfT-range ctx cenv ren n t))

  atomChecked-anfTOne : ∀ {at} kind ctx cenv₁ ren n₁ b →
                        (ac : AtomChecked ctx cenv₁ n₁ at) →
                        let _ , _ , cenv₂ , n₂ = anfTOne kind ctx cenv₁ ren n₁ b
                        in Σ (AtomChecked ctx cenv₂ n₂ at)
                             (λ ac′ → AtomChecked.acUse ac′ ≡ AtomChecked.acUse ac)
  atomChecked-anfTOne {at} kind ctx cenv₁ ren n₁ b ac =
    mkAc (atomBounded-weaken n₁≤n₂ (AtomChecked.acBound ac))
         (AtomChecked.acUse ac)
         (go (viewAnfTOne kind ctx cenv₁ ren n₁ b))
         (λ j n₂≤j → AtomChecked.acOut ac j (≤-trans n₁≤n₂ n₂≤j))
    , refl
    where
    n₁≤n₂ = anfTOne-≤₀ kind ctx cenv₁ ren n₁ b

    chkEq : ∀ {cenv₀ m₀} (ac₀ : AtomChecked ctx cenv₀ m₀ at) →
            AtomChecked.acUse ac₀ ≡ AtomChecked.acUse ac →
            checkTm ctx cenv₀ at ≡ (((liveP , AtomChecked.acUse ac) ∷ []) , true)
    chkEq ac₀ eqU rewrite sym eqU = AtomChecked.acCheck ac₀

    pushEq : ∀ {at₀ cenv₀ m₀ m} l g (le : m₀ ≤ m) (ac₀ : AtomChecked ctx cenv₀ m₀ at₀) →
             AtomChecked.acUse (atomChecked-push l g le ac₀) ≡ AtomChecked.acUse ac₀
    pushEq _ _ _ (mkAc abUnbound _ _ _) = refl
    pushEq _ _ _ (mkAc (abAnf _) _ _ _) = refl
    pushEq _ _ _ (mkAc abZe      _ _ _) = refl
    pushEq _ _ _ (mkAc abTt      _ _ _) = refl
    pushEq _ _ _ (mkAc abCon     _ _ _) = refl
    pushEq _ _ _ (mkAc abWrd     _ _ _) = refl

    tcEq : ∀ {at₀ lo hi env₀ m₀ rhs} (le : m₀ ≤ lo) (sr : SpineRange lo hi rhs)
           (ac₀ : AtomChecked ctx env₀ m₀ at₀) →
           AtomChecked.acUse (atomChecked-tailComp le sr ac₀) ≡ AtomChecked.acUse ac₀
    tcEq {env₀ = env₀} _ (srBase nl) _ rewrite tailComp-base ctx env₀ nl = refl
    tcEq le (srErased {g = gy} lo≤j _ srR) ac₀ =
      trans (tcEq le srR (atomChecked-push erasedL gy (≤-trans le lo≤j) ac₀))
            (pushEq erasedL gy (≤-trans le lo≤j) ac₀)
    tcEq {env₀ = env₀} le (srLet {j} {ly} {gy} {vy} {v2} ly≢ lo≤j _ srR) ac₀
      rewrite tailComp-live ctx env₀ (aName j) gy vy v2 ly≢ =
      trans (tcEq le srR (atomChecked-push ly gy (≤-trans le lo≤j) ac₀))
            (pushEq ly gy (≤-trans le lo≤j) ac₀)
    tcEq {env₀ = env₀} le (srLetp {e = e} lo≤a _ lo≤b _ srR) ac₀ =
      let la , lb = pairLayouts (inferLay ctx env₀ e)
          ac₁     = atomChecked-push la affineG (≤-trans le lo≤a) ac₀
          ac₂     = atomChecked-push lb affineG (≤-trans le lo≤b) ac₁
      in trans (tcEq le srR ac₂)
               (trans (pushEq lb affineG (≤-trans le lo≤b) ac₁)
                      (pushEq la affineG (≤-trans le lo≤a) ac₀))

    go : AnfTOneView kind ctx cenv₁ ren n₁ b →
         let _ , _ , cenv₂ , _ = anfTOne kind ctx cenv₁ ren n₁ b
         in checkTm ctx cenv₂ at ≡ (((liveP , AtomChecked.acUse ac) ∷ []) , true)
    go (atovReady _ _ eq₁ _) rewrite eq₁ = AtomChecked.acCheck ac
    go (atovBind eq₁ _) rewrite eq₁ =
      let n₁≤k , sr = anfT-range ctx cenv₁ ren n₁ b
          ac_t      = atomChecked-tailComp ≤-refl sr ac
          ac_p      = atomChecked-push _ _ n₁≤k ac_t
      in chkEq ac_p (trans (pushEq _ _ n₁≤k ac_t) (tcEq ≤-refl sr ac))

  atomChecked-hasNoVar : ∀ {ctx cenv n at j} →
                         AtomChecked ctx cenv n at → n ≤ j →
                         hasVar (aName j) at ≡ false
  atomChecked-hasNoVar {j = j} (mkAc abUnbound _ _ _) _ =
    hasVar-var-neq (λ eq → unbound≢aName {j} eq)
  atomChecked-hasNoVar (mkAc (abAnf {i} i<n) _ _ _) n≤j =
    hasVar-var-neq (λ eq → <⇒≢ (≤-trans i<n n≤j) (aName-inj eq))
  atomChecked-hasNoVar (mkAc abZe  _ _ _) _ = refl
  atomChecked-hasNoVar (mkAc abTt  _ _ _) _ = refl
  atomChecked-hasNoVar (mkAc abCon _ _ _) _ = refl
  atomChecked-hasNoVar (mkAc abWrd _ _ _) _ = refl

  ----------------------------------------------------------------------
  -- `inferLay` and `restrictedFree _ []` invariance on `AtomBounded`
  -- atoms across `anfTList` and `anfTCaps`.
  ----------------------------------------------------------------------

  inferLay-anfTList-ext : ∀ {at} ctx cenv₁ ren n₁ ts →
                          AtomBounded n₁ at →
                          let _ , _ , cenv₂ , _ = anfTList ctx cenv₁ ren n₁ ts
                          in inferLay ctx cenv₂ at ≡ inferLay ctx cenv₁ at
  inferLay-anfTList-ext _   _     _   _  []       _  = refl
  inferLay-anfTList-ext ctx cenv₁ ren n₁ (t ∷ ts) ab =
    let _ , _ , cenv_t , n_t = anfTOne opK ctx cenv₁ ren n₁ t
    in trans (inferLay-anfTList-ext ctx cenv_t ren n_t ts
                (atomBounded-weaken (anfTOne-≤₀ opK ctx cenv₁ ren n₁ t) ab))
             (inferLay-anfTOne-ext opK ctx cenv₁ ren n₁ t ab)

  rfEmpty-atomBounded-push : ∀ {n m at} l g env →
                             n ≤ m → AtomBounded n at →
                             restrictedFree ((aName m , l , g) ∷ env) [] at
                             ≡ restrictedFree env [] at
  rfEmpty-atomBounded-push {m = m} _ _ _ _ abUnbound with unboundSym ≟ aName m
  ... | yes eq = ⊥-elim (unbound≢aName {m} eq)
  ... | no  _  = refl
  rfEmpty-atomBounded-push {m = m} _ _ _ n≤m (abAnf {i} i<n) with aName i ≟ aName m
  ... | yes eq = ⊥-elim (<⇒≢ (≤-trans i<n n≤m) (aName-inj eq))
  ... | no  _  = refl
  rfEmpty-atomBounded-push _ _ _ _ abZe  = refl
  rfEmpty-atomBounded-push _ _ _ _ abTt  = refl
  rfEmpty-atomBounded-push _ _ _ _ abCon = refl
  rfEmpty-atomBounded-push _ _ _ _ abWrd = refl

  rfEmpty-atomBounded-tailComp : ∀ {lo hi at rhs} ctx env →
                                 SpineRange lo hi rhs → AtomBounded lo at →
                                 restrictedFree (proj₁ (tailComp ctx env rhs)) [] at
                                 ≡ restrictedFree env [] at
  rfEmpty-atomBounded-tailComp ctx env (srBase nl) _
    rewrite tailComp-base ctx env nl = refl
  rfEmpty-atomBounded-tailComp ctx env (srErased {j} {g} lo≤j _ srR) ab =
    trans (rfEmpty-atomBounded-tailComp ctx ((aName j , erasedL , g) ∷ env) srR ab)
          (rfEmpty-atomBounded-push erasedL g env lo≤j ab)
  rfEmpty-atomBounded-tailComp ctx env (srLet {j} {ly} {gy} {vy} {v2} ly≢ lo≤j _ srR) ab
    rewrite tailComp-live ctx env (aName j) gy vy v2 ly≢ =
    trans (rfEmpty-atomBounded-tailComp ctx ((aName j , ly , gy) ∷ env) srR ab)
          (rfEmpty-atomBounded-push ly gy env lo≤j ab)
  rfEmpty-atomBounded-tailComp ctx env (srLetp {ja} {jb} {e} lo≤a _ lo≤b _ srR) ab =
    let la , lb = pairLayouts (inferLay ctx env e)
    in trans (rfEmpty-atomBounded-tailComp ctx ((aName jb , lb , affineG) ∷ (aName ja , la , affineG) ∷ env) srR ab)
             (trans (rfEmpty-atomBounded-push lb affineG ((aName ja , la , affineG) ∷ env) lo≤b ab)
                    (rfEmpty-atomBounded-push la affineG env lo≤a ab))

  rfEmpty-anfTOne-ext : ∀ {at} kind ctx cenv₁ ren n₁ b →
                        AtomBounded n₁ at →
                        let _ , _ , cenv₂ , _ = anfTOne kind ctx cenv₁ ren n₁ b
                        in restrictedFree cenv₂ [] at ≡ restrictedFree cenv₁ [] at
  rfEmpty-anfTOne-ext kind ctx cenv₁ ren n₁ b ab with viewAnfTOne kind ctx cenv₁ ren n₁ b
  ... | atovReady _ _ eq₁ _ rewrite eq₁ = refl
  ... | atovBind eq₁ _      rewrite eq₁ =
    let n₁≤k , sr = anfT-range ctx cenv₁ ren n₁ b
    in trans (rfEmpty-atomBounded-push _ _ _ ≤-refl (atomBounded-weaken n₁≤k ab))
             (rfEmpty-atomBounded-tailComp ctx cenv₁ sr ab)

  rfEmpty-anfTList-ext : ∀ {at} ctx cenv₁ ren n₁ ts →
                         AtomBounded n₁ at →
                         let _ , _ , cenv₂ , _ = anfTList ctx cenv₁ ren n₁ ts
                         in restrictedFree cenv₂ [] at ≡ restrictedFree cenv₁ [] at
  rfEmpty-anfTList-ext _   _     _   _  []       _  = refl
  rfEmpty-anfTList-ext ctx cenv₁ ren n₁ (t ∷ ts) ab =
    let _ , _ , cenv_t , n_t = anfTOne opK ctx cenv₁ ren n₁ t
    in trans (rfEmpty-anfTList-ext ctx cenv_t ren n_t ts
                (atomBounded-weaken (anfTOne-≤₀ opK ctx cenv₁ ren n₁ t) ab))
             (rfEmpty-anfTOne-ext opK ctx cenv₁ ren n₁ t ab)

  rfEmpty-anfTCaps-ext : ∀ {at} ctx cenv₁ ren ix n₁ cs →
                         AtomBounded n₁ at →
                         let _ , _ , cenv₂ , _ = anfTCaps ctx cenv₁ ren ix n₁ cs
                         in restrictedFree cenv₂ [] at ≡ restrictedFree cenv₁ [] at
  rfEmpty-anfTCaps-ext _   _     _   _  _  []            _  = refl
  rfEmpty-anfTCaps-ext ctx cenv₁ ren ix n₁ ((_ , t) ∷ cs) ab =
    let _ , _ , cenv_t , n_t = anfTOne opK ctx cenv₁ ren n₁ t
    in trans (rfEmpty-anfTCaps-ext ctx cenv_t ren (suc ix) n_t cs
                (atomBounded-weaken (anfTOne-≤₀ opK ctx cenv₁ ren n₁ t) ab))
             (rfEmpty-anfTOne-ext opK ctx cenv₁ ren n₁ t ab)

  reuseCaptureOk-sameRf : ∀ g tm e₁ e₂ lay →
                          restrictedFree e₁ [] tm ≡ restrictedFree e₂ [] tm →
                          reuseCaptureOk g tm e₁ lay ≡ reuseCaptureOk g tm e₂ lay
  reuseCaptureOk-sameRf linearG _  _  _  _   _  = refl
  reuseCaptureOk-sameRf affineG _  _  _  _   _  = refl
  reuseCaptureOk-sameRf reuseG  tm e₁ e₂ lay eq =
    cong (λ xs → dataLay? lay ∨ nullBool xs) eq

  ----------------------------------------------------------------------
  -- Side-condition preservation for `Call`, `Con`, `Stream`, and `Match`.
  ----------------------------------------------------------------------

  anfTList-length : ∀ ctx cenv ren n ts →
                    length (proj₁ (proj₂ (anfTList ctx cenv ren n ts))) ≡ length ts
  anfTList-length _   _    _   _ []       = refl
  anfTList-length ctx cenv ren n (t ∷ ts) =
    let _ , _ , cenv₁ , n₁ = anfTOne opK ctx cenv ren n t
    in cong suc (anfTList-length ctx cenv₁ ren n₁ ts)

  anfTCaps-length : ∀ ctx cenv ren ix n cs →
                    length (proj₁ (proj₂ (anfTCaps ctx cenv ren ix n cs))) ≡ length cs
  anfTCaps-length _   _    _   _  _ []            = refl
  anfTCaps-length ctx cenv ren ix n ((_ , t) ∷ cs) =
    let _ , _ , cenv₁ , n₁ = anfTOne opK ctx cenv ren n t
    in cong suc (anfTCaps-length ctx cenv₁ ren (suc ix) n₁ cs)

  zipCallArgsOk-anfTList : ∀ {n cenv ren cenv′} ctx ts fparams →
                           CtxWf ctx → EnvLayWf cenv →
                           CEnvRel n cenv ren cenv′ →
                           proj₂ (checkSeq ctx cenv ts) ≡ true →
                           zipCallReuseSafe ts fparams ≡ true →
                           zipCallArgsOk ctx cenv ts fparams ≡ true →
                           let _ , ats , cenv_end , _ = anfTList ctx cenv′ ren n ts
                           in zipCallArgsOk ctx cenv_end ats fparams ≡ true
  zipCallArgsOk-anfTList _   []       _                  _   _  _   _     _     _    = refl
  zipCallArgsOk-anfTList _   (_ ∷ _)  []                 _   _  _   _     _     _    = refl
  zipCallArgsOk-anfTList {n} {cenv} {ren} {cenv′} ctx (t ∷ ts) ((_ , pl , pg) ∷ ps) cwf wf cer esOk sOk zOk =
    let okT   = ∧-elim1 (proj₂ (checkTm ctx cenv t)) _ esOk
        okTs  = ∧-elim2 (proj₂ (checkTm ctx cenv t)) _ esOk
        s₁    = ∧-elim1 (siteReuseSafe pg pl t) _ sOk
        sRest = ∧-elim2 (siteReuseSafe pg pl t) _ sOk
        lOk   = ∧-elim1 (layoutAgree (inferLay ctx cenv t) pl) _ zOk
        z1    = ∧-elim2 (layoutAgree (inferLay ctx cenv t) pl) _ zOk
        cOk   = ∧-elim1 (reuseCaptureOk pg t cenv pl) _ z1
        zRest = ∧-elim2 (reuseCaptureOk pg t cenv pl) _ z1
        _ , at , cenv₁ , n₁  = anfTOne opK ctx cenv′ ren n t
        _ , _  , cenv_e , _  = anfTList ctx cenv₁ ren n₁ ts
        ab , cer₁ , eqAt , _ = inferLay-anfTOne opK ctx t cwf wf cer okT
        eqLay  = trans (inferLay-anfTList-ext ctx cenv₁ ren n₁ ts ab) eqAt
        lOk′   = subst (λ l → layoutAgree l pl ≡ true) (sym eqLay) lOk
        cOk₁   = siteReuseSafe-anfTOne ctx pg pl t cer okT s₁ cOk
        eqRf   = rfEmpty-anfTList-ext ctx cenv₁ ren n₁ ts ab
        cOk′   = trans (reuseCaptureOk-sameRf pg at cenv_e cenv₁ pl eqRf) cOk₁
        rest′  = zipCallArgsOk-anfTList ctx ts ps cwf wf cer₁ okTs sRest zRest
    in ∧-intro lOk′ (∧-intro cOk′ rest′)

  callTargetOk-anfTList : ∀ {n cenv ren cenv′} ctx nm ts →
                          CtxWf ctx → EnvLayWf cenv →
                          CEnvRel n cenv ren cenv′ →
                          proj₂ (checkSeq ctx cenv ts) ≡ true →
                          callReuseSafe ctx nm ts ≡ true →
                          callTargetOk ctx cenv ts (resolve (CheckCtx.funs ctx) nm) ≡ true →
                          let _ , ats , cenv_end , _ = anfTList ctx cenv′ ren n ts
                          in callTargetOk ctx cenv_end ats (resolve (CheckCtx.funs ctx) nm) ≡ true
  callTargetOk-anfTList {n} {cenv} {ren} {cenv′} ctx nm ts cwf wf cer esOk sOk tOk
    with resolve (CheckCtx.funs ctx) nm
  ... | nothing     = tOk
  ... | just callee =
    let lenOk  = ∧-elim1 (length ts ≡ᵇ length (Fun.params callee)) _ tOk
        zOk    = ∧-elim2 (length ts ≡ᵇ length (Fun.params callee)) _ tOk
        lenOk′ = subst (λ m → (m ≡ᵇ length (Fun.params callee)) ≡ true)
                       (sym (anfTList-length ctx cenv′ ren n ts)) lenOk
    in ∧-intro lenOk′
               (zipCallArgsOk-anfTList ctx ts (Fun.params callee) cwf wf cer esOk sOk zOk)

  zipCtorArgsOk-anfTList : ∀ {n cenv ren cenv′} ctx ts fs →
                           CtxWf ctx → EnvLayWf cenv →
                           CEnvRel n cenv ren cenv′ →
                           proj₂ (checkSeq ctx cenv ts) ≡ true →
                           zipCtorReuseSafe ts fs ≡ true →
                           zipCtorArgsOk ctx cenv ts fs ≡ true →
                           let _ , ats , cenv_end , _ = anfTList ctx cenv′ ren n ts
                           in zipCtorArgsOk ctx cenv_end ats fs ≡ true
  zipCtorArgsOk-anfTList _   []       _              _   _  _   _    _   _   = refl
  zipCtorArgsOk-anfTList _   (_ ∷ _)  []             _   _  _   _    _   _   = refl
  zipCtorArgsOk-anfTList {n} {cenv} {ren} {cenv′} ctx (t ∷ ts) ((fl , fg) ∷ fs) cwf wf cer esOk sOk zOk =
    let okT   = ∧-elim1 (proj₂ (checkTm ctx cenv t)) _ esOk
        okTs  = ∧-elim2 (proj₂ (checkTm ctx cenv t)) _ esOk
        s₁    = ∧-elim1 (siteReuseSafe fg fl t) _ sOk
        sRest = ∧-elim2 (siteReuseSafe fg fl t) _ sOk
        lOk   = ∧-elim1 (layoutAgree (inferLay ctx cenv t) fl) _ zOk
        z1    = ∧-elim2 (layoutAgree (inferLay ctx cenv t) fl) _ zOk
        cOk   = ∧-elim1 (reuseCaptureOk fg t cenv fl) _ z1
        zRest = ∧-elim2 (reuseCaptureOk fg t cenv fl) _ z1
        _ , at , cenv₁ , n₁  = anfTOne opK ctx cenv′ ren n t
        _ , _  , cenv_e , _  = anfTList ctx cenv₁ ren n₁ ts
        ab , cer₁ , eqAt , _ = inferLay-anfTOne opK ctx t cwf wf cer okT
        eqLay  = trans (inferLay-anfTList-ext ctx cenv₁ ren n₁ ts ab) eqAt
        lOk′   = subst (λ l → layoutAgree l fl ≡ true) (sym eqLay) lOk
        cOk₁   = siteReuseSafe-anfTOne ctx fg fl t cer okT s₁ cOk
        eqRf   = rfEmpty-anfTList-ext ctx cenv₁ ren n₁ ts ab
        cOk′   = trans (reuseCaptureOk-sameRf fg at cenv_e cenv₁ fl eqRf) cOk₁
        rest′  = zipCtorArgsOk-anfTList ctx ts fs cwf wf cer₁ okTs sRest zRest
    in ∧-intro lOk′ (∧-intro cOk′ rest′)

  ctorArgsOk-anfTList : ∀ {n cenv ren cenv′} ctx d c ts →
                        CtxWf ctx → EnvLayWf cenv →
                        CEnvRel n cenv ren cenv′ →
                        proj₂ (checkSeq ctx cenv ts) ≡ true →
                        ctorReuseSafe ctx d c ts ≡ true →
                        ctorArgsOk ctx cenv d c ts ≡ true →
                        let _ , ats , cenv_end , _ = anfTList ctx cenv′ ren n ts
                        in ctorArgsOk ctx cenv_end d c ats ≡ true
  ctorArgsOk-anfTList {n} {ren = ren} {cenv′ = cenv′} ctx d c ts cwf wf cer esOk sOk cOk
    with CheckCtx.book ctx
  ... | nothing = refl
  ... | just db with ctorFields (just db) d c
  ...   | just fs =
    let lenOk  = ∧-elim1 (length ts ≡ᵇ length fs) _ cOk
        zOk    = ∧-elim2 (length ts ≡ᵇ length fs) _ cOk
        lenOk′ = subst (λ m → (m ≡ᵇ length fs) ≡ true)
                       (sym (anfTList-length ctx cenv′ ren n ts)) lenOk
    in ∧-intro lenOk′ (zipCtorArgsOk-anfTList ctx ts fs cwf wf cer esOk sOk zOk)
  ...   | nothing with d ≟ "Atom"
  ...     | yes _ = subst (λ m → (m ≡ᵇ 0) ≡ true)
                          (sym (anfTList-length ctx cenv′ ren n ts)) cOk
  ...     | no  _ = cOk

  streamCapsOk-anfTCaps : ∀ {n cenv ren cenv′} ctx ix cs seed fparams →
                          CtxWf ctx → EnvLayWf cenv →
                          CEnvRel n cenv ren cenv′ →
                          proj₂ (checkCaps ctx cenv cs) ≡ true →
                          capsReuseSafe cs fparams ≡ true →
                          streamCapsOk cenv cs fparams ≡ true →
                          let _ , acs , cenv₁ , n₁ = anfTCaps ctx cenv′ ren ix n cs
                              _ , _   , cenv₂ , _  = anfTOne opK ctx cenv₁ ren n₁ seed
                          in streamCapsOk cenv₂ acs fparams ≡ true
  streamCapsOk-anfTCaps _   _  []            _    []                 _   _  _   _    _   _   = refl
  streamCapsOk-anfTCaps _   _  []            _    (_ ∷ _)            _   _  _   _    _   cOk = cOk
  streamCapsOk-anfTCaps _   _  (_ ∷ _)       _    []                 _   _  _   _    _   cOk = cOk
  streamCapsOk-anfTCaps {n} {cenv} {ren} {cenv′} ctx ix ((_ , t) ∷ cs) seed ((_ , pl , pg) ∷ ps)
                        cwf wf cer ecOk sOk cOk =
    let okT   = ∧-elim1 (proj₂ (checkTm ctx cenv t)) _ ecOk
        okCs  = ∧-elim2 (proj₂ (checkTm ctx cenv t)) _ ecOk
        s₁    = ∧-elim1 (siteReuseSafe pg pl t) _ sOk
        sRest = ∧-elim2 (siteReuseSafe pg pl t) _ sOk
        c₁    = ∧-elim1 (reuseCaptureOk pg t cenv pl) _ cOk
        cRest = ∧-elim2 (reuseCaptureOk pg t cenv pl) _ cOk
        _ , at , cenv_t , n_t = anfTOne opK ctx cenv′ ren n t
        _ , _  , cenv₁  , n₁  = anfTCaps ctx cenv_t ren (suc ix) n_t cs
        _ , _  , cenv₂  , _   = anfTOne opK ctx cenv₁ ren n₁ seed
        ab , cer_t , _ , _    = inferLay-anfTOne opK ctx t cwf wf cer okT
        cOk₁  = siteReuseSafe-anfTOne ctx pg pl t cer okT s₁ c₁
        n_t≤n₁ = anfTCaps-≤₀ ctx cenv_t ren (suc ix) n_t cs
        eqRf₁ = rfEmpty-anfTCaps-ext ctx cenv_t ren (suc ix) n_t cs ab
        eqRf₂ = rfEmpty-anfTOne-ext opK ctx cenv₁ ren n₁ seed (atomBounded-weaken n_t≤n₁ ab)
        cOk′  = trans (reuseCaptureOk-sameRf pg at cenv₂ cenv_t pl (trans eqRf₂ eqRf₁)) cOk₁
        rest′ = streamCapsOk-anfTCaps ctx (suc ix) cs seed ps cwf wf cer_t okCs sRest cRest
    in ∧-intro cOk′ rest′
    where
    anfTCaps-≤₀ : ∀ ct ce rn i m xs → m ≤ proj₂ (proj₂ (proj₂ (anfTCaps ct ce rn i m xs)))
    anfTCaps-≤₀ _  _  _  _ _ []            = ≤-refl
    anfTCaps-≤₀ ct ce rn i m ((_ , u) ∷ xs) =
      ≤-trans (anfTOne-≤₀ opK ct ce rn m u)
              (anfTCaps-≤₀ ct _ rn (suc i) _ xs)

  streamTargetOk-anfTCaps : ∀ {n cenv ren cenv′} ctx cs seed st →
                            CtxWf ctx → EnvLayWf cenv →
                            CEnvRel n cenv ren cenv′ →
                            proj₂ (checkCaps ctx cenv cs) ≡ true →
                            streamReuseSafe ctx cs st ≡ true →
                            streamTargetOk cenv cs (resolve (CheckCtx.funs ctx) st) ≡ true →
                            let _ , acs , cenv₁ , n₁ = anfTCaps ctx cenv′ ren 0 n cs
                                _ , _   , cenv₂ , _  = anfTOne opK ctx cenv₁ ren n₁ seed
                            in streamTargetOk cenv₂ acs (resolve (CheckCtx.funs ctx) st) ≡ true
  streamTargetOk-anfTCaps ctx cs seed st cwf wf cer ecOk sOk tOk
    with resolve (CheckCtx.funs ctx) st
  ... | nothing     = tOk
  ... | just callee = streamCapsOk-anfTCaps ctx 0 cs seed (Fun.params callee) cwf wf cer ecOk sOk tOk

  map-armTag-anfTArms : ∀ ctx cenv scrut slay ren n arms →
                        map armTag (proj₁ (anfTArms ctx cenv scrut slay ren n arms))
                        ≡ map armTag arms
  map-armTag-anfTArms _   _    _     _    _   _ [] = refl
  map-armTag-anfTArms ctx cenv scrut slay ren n (arm c ns tm ∷ as) =
    let ren′ , ns′ , n₁ = bindRenList ren n ns
        lays            = armFieldLays (CheckCtx.book ctx) slay c ns′
        mgs             = armFieldGrades (CheckCtx.book ctx) cenv scrut slay c
        _    , n₂       = anfT ctx (pushArmEnv cenv ns′ lays mgs) ren′ n₁ tm
    in cong (c ∷_) (map-armTag-anfTArms ctx cenv scrut slay ren n₂ as)

  exhaustOk-anfTArms : ∀ ctx cenv scrut slay ren n arms →
                       exhaustOk (CheckCtx.book ctx) slay (proj₁ (anfTArms ctx cenv scrut slay ren n arms))
                       ≡ exhaustOk (CheckCtx.book ctx) slay arms
  exhaustOk-anfTArms ctx cenv scrut slay ren n arms with expectedTags (CheckCtx.book ctx) slay
  ... | nothing       = refl
  ... | just expected rewrite map-armTag-anfTArms ctx cenv scrut slay ren n arms = refl

  armArityOk-sameLen : ∀ book sl tag ns₁ ns₂ → length ns₁ ≡ length ns₂ →
                       armArityOk book sl tag ns₁ ≡ armArityOk book sl tag ns₂
  armArityOk-sameLen book sl tag ns₁ ns₂ eq with knownFieldCount book sl tag
  ... | nothing = refl
  ... | just m  = cong (_≡ᵇ m) eq

  armFieldGrades-eq₀ : ∀ book e₁ s₁ e₂ s₂ l tag →
                       predGrade e₁ s₁ ≡ predGrade e₂ s₂ →
                       armFieldGrades book e₁ s₁ l tag ≡ armFieldGrades book e₂ s₂ l tag
  armFieldGrades-eq₀ _ e₁ s₁ e₂ s₂ natL tag eqP with tag ≟ "suc"
  ... | yes _ = cong (λ g → just (g ∷ [])) eqP
  ... | no  _ = refl
  armFieldGrades-eq₀ _ e₁ s₁ e₂ s₂ (optL _) tag eqP with tag ≟ "wsome"
  ... | yes _ = cong (λ g → just (g ∷ [])) eqP
  ... | no  _ = refl
  armFieldGrades-eq₀ _ _ _ _ _ unitL       _ _ = refl
  armFieldGrades-eq₀ _ _ _ _ _ opaqueL     _ _ = refl
  armFieldGrades-eq₀ _ _ _ _ _ erasedL     _ _ = refl
  armFieldGrades-eq₀ _ _ _ _ _ (pairL _ _) _ _ = refl
  armFieldGrades-eq₀ _ _ _ _ _ (streamL _) _ _ = refl
  armFieldGrades-eq₀ _ _ _ _ _ (dataL _)   _ _ = refl
  armFieldGrades-eq₀ _ _ _ _ _ u8L         _ _ = refl
  armFieldGrades-eq₀ _ _ _ _ _ u32L        _ _ = refl
  armFieldGrades-eq₀ _ _ _ _ _ u64L        _ _ = refl
  armFieldGrades-eq₀ _ _ _ _ _ i64L        _ _ = refl
  armFieldGrades-eq₀ _ _ _ _ _ wboolL      _ _ = refl

  renHit : ∀ x m (ren : Ren) → renVar ((x , m) ∷ ren) x ≡ aName m
  renHit x _ _ with x ≟ x
  ... | yes _ = refl
  ... | no ¬p = ⊥-elim (¬p refl)

  ----------------------------------------------------------------------
  -- Main mutual theorem: `checkTm-anfT`.
  ----------------------------------------------------------------------

  checkTm-var-ok : ∀ {n cenv ren cenv′} ctx x →
                   CEnvRel n cenv ren cenv′ →
                   proj₂ (checkTm ctx cenv (Var x)) ≡ true →
                   Σ ℕ (λ j →
                     (j < n) ×
                     (renVar ren x ≡ aName j) ×
                     (checkTm ctx cenv (Var x) ≡ (((liveP , u1 x) ∷ []) , true)) ×
                     (checkTm ctx cenv′ (Var (renVar ren x)) ≡ (((liveP , u1 (aName j)) ∷ []) , true)))
  checkTm-var-ok {n} {cenv} {ren} {cenv′} ctx x (mkCer _ _ lk) ok with lk x
  ... | inj₁ (eqN , _) rewrite eqN = ⊥-elim (false≢true ok)
    where
    false≢true : false ≡ true → ⊥
    false≢true ()
  ... | inj₂ ((l , g) , j , j<n , eqC , eqR , eqC′) = stepLay l eqC eqR eqC′ ok
    where
    stepLay : ∀ ly →
              lookupEnv cenv x ≡ just (ly , g) →
              renVar ren x ≡ aName j →
              lookupEnv cenv′ (aName j) ≡ just (ly , g) →
              proj₂ (checkTm ctx cenv (Var x)) ≡ true →
              Σ ℕ (λ m →
                (m < n) ×
                (renVar ren x ≡ aName m) ×
                (checkTm ctx cenv (Var x) ≡ (((liveP , u1 x) ∷ []) , true)) ×
                (checkTm ctx cenv′ (Var (renVar ren x)) ≡ (((liveP , u1 (aName m)) ∷ []) , true)))
    stepLay erasedL     eC _  _   ok₀ rewrite eC = ⊥-elim (false≢true ok₀)
      where
      false≢true : false ≡ true → ⊥
      false≢true ()
    stepLay natL        eC eR eC′ _ rewrite eC | eR | eC′ = j , j<n , refl , refl , refl
    stepLay unitL       eC eR eC′ _ rewrite eC | eR | eC′ = j , j<n , refl , refl , refl
    stepLay opaqueL     eC eR eC′ _ rewrite eC | eR | eC′ = j , j<n , refl , refl , refl
    stepLay (pairL _ _) eC eR eC′ _ rewrite eC | eR | eC′ = j , j<n , refl , refl , refl
    stepLay (streamL _) eC eR eC′ _ rewrite eC | eR | eC′ = j , j<n , refl , refl , refl
    stepLay (dataL _)   eC eR eC′ _ rewrite eC | eR | eC′ = j , j<n , refl , refl , refl
    stepLay u8L         eC eR eC′ _ rewrite eC | eR | eC′ = j , j<n , refl , refl , refl
    stepLay u32L        eC eR eC′ _ rewrite eC | eR | eC′ = j , j<n , refl , refl , refl
    stepLay u64L        eC eR eC′ _ rewrite eC | eR | eC′ = j , j<n , refl , refl , refl
    stepLay i64L        eC eR eC′ _ rewrite eC | eR | eC′ = j , j<n , refl , refl , refl
    stepLay wboolL      eC eR eC′ _ rewrite eC | eR | eC′ = j , j<n , refl , refl , refl
    stepLay (optL _)    eC eR eC′ _ rewrite eC | eR | eC′ = j , j<n , refl , refl , refl

  checkTm-readyAtom : ∀ {n cenv ren cenv′} ctx t →
                      CEnvRel n cenv ren cenv′ →
                      IsAtom (proj₁ (anfT ctx cenv′ ren n t)) →
                      (anfTOne opK ctx cenv′ ren n t ≡ (topReady (proj₁ (anfT ctx cenv′ ren n t)) , proj₁ (anfT ctx cenv′ ren n t) , cenv′ , n) ⊎
                       anfTOne scrutK ctx cenv′ ren n t ≡ (topReady (proj₁ (anfT ctx cenv′ ren n t)) , proj₁ (anfT ctx cenv′ ren n t) , cenv′ , n)) →
                      proj₂ (checkTm ctx cenv t) ≡ true →
                      let at = proj₁ (anfT ctx cenv′ ren n t)
                      in Σ (AtomChecked ctx cenv′ n at) (λ ac →
                           Σ UseMap (λ u_t →
                             (checkTm ctx cenv t ≡ (((liveP , u_t) ∷ []) , true)) ×
                             PathRel ren (liveP , AtomChecked.acUse ac) (liveP , u_t)))
  checkTm-readyAtom {n} {ren = ren} ctx (Var x) cer _ _ ok =
    let j , j<n , eqR , chkSrc , chkTgt = checkTm-var-ok ctx x cer ok
        outJ : ∀ m → n ≤ m → u1 (aName j) (aName m) ≡ 0
        outJ m n≤m = u1-other (aName j) (aName m) (λ eq → <⇒≢ (≤-trans j<n n≤m) (sym (aName-inj eq)))
    in mkAc (renWf-atomBounded (CEnvRel.cerRen cer) x) (u1 (aName j)) chkTgt outJ
     , u1 x , chkSrc , pathRel-var x j (CEnvRel.cerRen cer) eqR
  checkTm-readyAtom {ren = ren} _ Ze _ _ _ _ =
    mkAc abZe u0 refl (λ _ _ → refl) , u0 , refl , pathRel-u0 ren liveP
  checkTm-readyAtom {ren = ren} _ Tt _ _ _ _ =
    mkAc abTt u0 refl (λ _ _ → refl) , u0 , refl , pathRel-u0 ren liveP
  checkTm-readyAtom {cenv = cenv} {ren = ren} {cenv′ = cenv′} ctx (Con d c []) _ _ _ ok =
    let cOk  = ∧-elim2 true _ ok
        cOk′ = trans (ctorArgsOk-nil ctx cenv′ cenv d c) cOk
    in mkAc abCon u0 (cong (λ b → (((liveP , u0) ∷ []) , b)) cOk′) (λ _ _ → refl)
     , u0 , cong (λ b → (((liveP , u0) ∷ []) , b)) cOk , pathRel-u0 ren liveP
  checkTm-readyAtom {ren = ren} _ (Wrd lay _ []) _ _ _ ok =
    let lOk = ∧-elim1 (liveLayOk lay) _ ok
    in mkAc abWrd u0 (cong (λ b → (((liveP , u0) ∷ []) , (b ∧ true))) lOk) (λ _ _ → refl)
     , u0 , cong (λ b → (((liveP , u0) ∷ []) , (b ∧ true))) lOk , pathRel-u0 ren liveP
  checkTm-readyAtom _ (Con _ _ (_ ∷ _)) _ _ (inj₁ ()) _
  checkTm-readyAtom _ (Con _ _ (_ ∷ _)) _ _ (inj₂ ()) _
  checkTm-readyAtom _ (Wrd _ _ (_ ∷ _)) _ _ (inj₁ ()) _
  checkTm-readyAtom _ (Wrd _ _ (_ ∷ _)) _ _ (inj₂ ()) _
  checkTm-readyAtom _ (Let _ _ _ _ _)   _ _ (inj₁ ()) _
  checkTm-readyAtom _ (Let _ _ _ _ _)   _ _ (inj₂ ()) _
  checkTm-readyAtom _ (Letp _ _ _ _)    _ _ (inj₁ ()) _
  checkTm-readyAtom _ (Letp _ _ _ _)    _ _ (inj₂ ()) _
  checkTm-readyAtom _ (Su _)            _ _ (inj₁ ()) _
  checkTm-readyAtom _ (Su _)            _ _ (inj₂ ()) _
  checkTm-readyAtom _ (Pair _ _)        _ _ (inj₁ ()) _
  checkTm-readyAtom _ (Pair _ _)        _ _ (inj₂ ()) _
  checkTm-readyAtom _ (Call _ _)        _ _ (inj₁ ()) _
  checkTm-readyAtom _ (Call _ _)        _ _ (inj₂ ()) _
  checkTm-readyAtom _ (Uncons _)        _ _ (inj₁ ()) _
  checkTm-readyAtom _ (Uncons _)        _ _ (inj₂ ()) _
  checkTm-readyAtom _ Abort             _ _ (inj₁ ()) _
  checkTm-readyAtom _ Abort             _ _ (inj₂ ()) _
  checkTm-readyAtom _ (Stream _ _ _)    _ _ (inj₁ ()) _
  checkTm-readyAtom _ (Stream _ _ _)    _ _ (inj₂ ()) _
  checkTm-readyAtom _ (Match _ _)       _ _ (inj₁ ()) _
  checkTm-readyAtom _ (Match _ _)       _ _ (inj₂ ()) _

  pred-<-suc : ∀ {a b} → suc a < suc b → a < b
  pred-<-suc (s≤s le) = le

  letpAtom-check : ∀ ctx env xa xb ae body {u_e} →
                   checkTm ctx env ae ≡ (((liveP , u_e) ∷ []) , true) →
                   let la , lb      = pairLayouts (inferLay ctx env ae)
                       bpaths , bok = checkTm ctx ((xb , lb , affineG) ∷ (xa , la , affineG) ∷ env) body
                   in bok ≡ true →
                      pathGradeOk affineG xb bpaths ≡ true →
                      pathGradeOk affineG xa (map (dropBinder xb) bpaths) ≡ true →
                      (proj₂ (checkTm ctx env (Letp xa xb ae body)) ≡ true) ×
                      PathsEq (proj₁ (checkTm ctx env (Letp xa xb ae body)))
                              (seqPaths ((liveP , u_e) ∷ []) (map (dropBinder xa) (map (dropBinder xb) bpaths)))
  letpAtom-check _ _ _ _ _ _ chkAe okB gbOk gaOk rewrite chkAe =
    ∧-intro okB (∧-intro gbOk gaOk) , pathsEq-refl _

  pairAtoms-check : ∀ ctx env aa ab {u₁′ u₁ u₂} →
                    checkTm ctx env aa ≡ (((liveP , u₁′) ∷ []) , true) →
                    checkTm ctx env ab ≡ (((liveP , u₂) ∷ []) , true) →
                    u₁′ ≡ u₁ →
                    (proj₂ (checkTm ctx env (Pair aa ab)) ≡ true) ×
                    PathsEq (proj₁ (checkTm ctx env (Pair aa ab)))
                            (seqPaths ((liveP , u0) ∷ []) ((liveP , addUses u₁ u₂) ∷ []))
  pairAtoms-check _ _ _ _ chkA chkB eqU rewrite chkA | chkB | eqU =
    refl , pe∷ (refl , (λ _ → refl)) pe[]

  streamAtom-check : ∀ ctx env aseed acaps step {u_cs u_sd} →
                     checkTm ctx env aseed ≡ (((liveP , u_sd) ∷ []) , true) →
                     proj₂ (checkCaps ctx env acaps) ≡ true →
                     PathsEq (proj₁ (checkCaps ctx env acaps)) ((liveP , u_cs) ∷ []) →
                     streamTargetOk env acaps (resolve (CheckCtx.funs ctx) step) ≡ true →
                     (proj₂ (checkTm ctx env (Stream aseed acaps step)) ≡ true) ×
                     PathsEq (proj₁ (checkTm ctx env (Stream aseed acaps step)))
                             (seqPaths ((liveP , u0) ∷ []) ((liveP , addUses u_cs u_sd) ∷ []))
  streamAtom-check _ _ _ _ _ chkSd okC peC tOk rewrite chkSd =
    ∧-intro okC (∧-intro refl tOk)
    , pathsEq-trans (pathsEq-seq peC (pathsEq-refl _)) (pe∷ (refl , (λ _ → refl)) pe[])

  matchNilAtom-check : ∀ ctx env as′ {u_s} →
                       checkTm ctx env as′ ≡ (((liveP , u_s) ∷ []) , true) →
                       exhaustOk (CheckCtx.book ctx) (inferLay ctx env as′) [] ≡ true →
                       (proj₂ (checkTm ctx env (Match as′ [])) ≡ true) ×
                       PathsEq (proj₁ (checkTm ctx env (Match as′ [])))
                               (seqPaths ((liveP , u_s) ∷ []) ((deadP , u0) ∷ []))
  matchNilAtom-check _ _ _ chkAs exOk rewrite chkAs = exOk , pathsEq-refl _

  matchNEAtom-check : ∀ ctx env as′ arms′ {u_s b₀ bs₀} →
                      checkTm ctx env as′ ≡ (((liveP , u_s) ∷ []) , true) →
                      arms′ ≡ (b₀ ∷ bs₀) →
                      proj₂ (checkArmsNE ctx env as′ (inferLay ctx env as′) arms′) ≡ true →
                      exhaustOk (CheckCtx.book ctx) (inferLay ctx env as′) arms′ ≡ true →
                      (proj₂ (checkTm ctx env (Match as′ arms′)) ≡ true) ×
                      PathsEq (proj₁ (checkTm ctx env (Match as′ arms′)))
                              (seqPaths ((liveP , u_s) ∷ [])
                                        (proj₁ (checkArmsNE ctx env as′ (inferLay ctx env as′) arms′)))
  matchNEAtom-check _ _ _ _ chkAs eqNe aok exOk rewrite chkAs | eqNe =
    ∧-intro aok exOk , pathsEq-refl _

  seqAtom-check : ∀ ctx env at ats {u_t′ u_t u_ts} →
                  checkTm ctx env at ≡ (((liveP , u_t′) ∷ []) , true) →
                  u_t′ ≡ u_t →
                  proj₂ (checkSeq ctx env ats) ≡ true →
                  PathsEq (proj₁ (checkSeq ctx env ats)) ((liveP , u_ts) ∷ []) →
                  (proj₂ (checkSeq ctx env (at ∷ ats)) ≡ true) ×
                  PathsEq (proj₁ (checkSeq ctx env (at ∷ ats))) ((liveP , addUses u_t u_ts) ∷ [])
  seqAtom-check _ _ _ _ {u_t = u_t} chkAt eqU okS peS rewrite chkAt | eqU =
    okS , pathsEq-seq (pathsEq-refl ((liveP , u_t) ∷ [])) peS

  capsAtom-check : ∀ ctx env nm at acs {u_t′ u_t u_cs} →
                   checkTm ctx env at ≡ (((liveP , u_t′) ∷ []) , true) →
                   u_t′ ≡ u_t →
                   proj₂ (checkCaps ctx env acs) ≡ true →
                   PathsEq (proj₁ (checkCaps ctx env acs)) ((liveP , u_cs) ∷ []) →
                   (proj₂ (checkCaps ctx env ((nm , at) ∷ acs)) ≡ true) ×
                   PathsEq (proj₁ (checkCaps ctx env ((nm , at) ∷ acs))) ((liveP , addUses u_t u_cs) ∷ [])
  capsAtom-check _ _ _ _ _ {u_t = u_t} chkAt eqU okC peC rewrite chkAt | eqU =
    okC , pathsEq-seq (pathsEq-refl ((liveP , u_t) ∷ [])) peC

  mutual
    checkTm-anfT : ∀ {n cenv ren cenv′} ctx t →
                   CtxWf ctx → EnvLayWf cenv →
                   CEnvRel n cenv ren cenv′ →
                   anfReuseSafeTm ctx t ≡ true →
                   proj₂ (checkTm ctx cenv t) ≡ true →
                   let t′ = proj₁ (anfT ctx cenv′ ren n t)
                   in (proj₂ (checkTm ctx cenv′ t′) ≡ true) ×
                      PathsRel ren (proj₁ (checkTm ctx cenv′ t′)) (proj₁ (checkTm ctx cenv t))
    checkTm-anfT {ren = ren} {cenv′ = cenv′} ctx (Var x) _ _ cer _ ok =
      let j , _ , eqR , chkSrc , chkTgt = checkTm-var-ok ctx x cer ok
      in cong proj₂ chkTgt
       , subst (λ ps → PathsRel ren (proj₁ (checkTm ctx cenv′ (Var (renVar ren x)))) ps)
               (sym (cong proj₁ chkSrc))
               (subst (λ ps′ → PathsRel ren ps′ ((liveP , u1 x) ∷ []))
                      (sym (cong proj₁ chkTgt))
                      (pr∷ (pathRel-var x j (CEnvRel.cerRen cer) eqR) pr[]))
    checkTm-anfT {ren = ren} _ Ze    _ _ _ _ _ = refl , pr∷ (pathRel-u0 ren liveP) pr[]
    checkTm-anfT {ren = ren} _ Tt    _ _ _ _ _ = refl , pr∷ (pathRel-u0 ren liveP) pr[]
    checkTm-anfT {ren = ren} _ Abort _ _ _ _ _ = refl , pr∷ (pathRel-u0 ren deadP) pr[]
    checkTm-anfT {n} {cenv} {ren} {cenv′} ctx (Let x lay g v body) cwf wf cer safe ok
      with isErasedLay lay
    ... | yes refl =
      let r1        = ∧-elim2 (isZe? v) _ ok
          okB       = ∧-elim1 (proj₂ (checkTm ctx ((x , erasedL , g) ∷ cenv) body)) _ r1
          unB       = ∧-elim2 (proj₂ (checkTm ctx ((x , erasedL , g) ∷ cenv) body)) _ r1
          cer₁      = cenvRel-pushBoth x erasedL g cer
          okB′ , prB = checkTm-anfT ctx body cwf (inj₁ refl ∷ₐ wf) cer₁ safe okB
          unB′      = pathsRel-unused x (renHit x n ren) prB unB
      in ∧-intro okB′ unB′
       , pathsRel-dropBoth x (CEnvRel.cerRen cer) prB
    ... | no lay≢ =
      let eqUnf     = checkTm-live-unfold ctx cenv x lay g v body lay≢
          okU       = trans (sym (cong proj₂ eqUnf)) ok
          sSite     = siteOk lay lay≢ safe
          safeV     = valSafe lay lay≢ safe
          safeB     = bodySafe lay lay≢ safe
          liveL     = ∧-elim1 (liveLayOk lay) _ okU
          r1        = ∧-elim2 (liveLayOk lay) _ okU
          okV       = ∧-elim1 (proj₂ (checkTm ctx cenv v)) _ r1
          r2        = ∧-elim2 (proj₂ (checkTm ctx cenv v)) _ r1
          layOk     = ∧-elim1 (layoutAgree (inferLay ctx cenv v) lay) _ r2
          r3        = ∧-elim2 (layoutAgree (inferLay ctx cenv v) lay) _ r2
          capOk     = ∧-elim1 (reuseCaptureOk g v cenv lay) _ r3
          r4        = ∧-elim2 (reuseCaptureOk g v cenv lay) _ r3
          okB       = ∧-elim1 (proj₂ (checkTm ctx ((x , lay , g) ∷ cenv) body)) _ r4
          gOk       = ∧-elim2 (proj₂ (checkTm ctx ((x , lay , g) ∷ cenv) body)) _ r4
          v′ , n₁   = anfT ctx cenv′ ren n v
          cenv₁ , cp = tailComp ctx cenv′ v′
          b′        = proj₁ (anfT ctx ((aName n₁ , lay , g) ∷ cenv₁) ((x , n₁) ∷ ren) (suc n₁) body)
          n≤n₁ , sr = anfT-range ctx cenv′ ren n v
          cer₁      = cenvRel-tailComp ctx n≤n₁ sr cer
          cer₂      = cenvRel-pushBoth x lay g cer₁
          okV′ , prV = checkTm-anfT ctx v cwf wf cer safeV okV
          okB′ , prB = checkTm-anfT ctx body cwf (inj₂ liveL ∷ₐ wf) cer₂ safeB okB
          eqCp      = trans (tailComp-inferLay ctx v′ sr (sameEnvLays-refl cenv′))
                            (inferLay-anfT ctx v cwf wf cer okV)
          layOk′    = subst (λ l → layoutAgree l lay ≡ true) (sym eqCp) layOk
          capOk′    = siteReuseSafe-tailComp ctx g lay v cer okV sSite capOk
          gOk′      = pathsRel-grade g x (renHit x n₁ ren) prB gOk
          noVarB : ∀ {j} → n ≤ j → j < n₁ → hasVar (aName j) b′ ≡ false
          noVarB n≤j j<n₁ =
            hasVar-anfT-out ctx ((aName n₁ , lay , g) ∷ cenv₁) ((x , n₁) ∷ ren) (suc n₁) body
              (m≤n⇒m≤1+n j<n₁)
              (notInRen-push x n₁ ren j<n₁ (renWf-notAt (CEnvRel.cerRen cer) n≤j))
          okFl , peFl = checkTm-flatLet ctx cenv′ lay g lay≢ liveL sr noVarB okV′ layOk′ capOk′ okB′ gOk′
      in okFl
       , subst (PathsRel ren (proj₁ (checkTm ctx cenv′ (flatLet (aName n₁) lay g v′ b′))))
               (sym (cong proj₁ eqUnf))
               (pathsRel-eqˡ peFl
                 (pathsRel-seq prV (pathsRel-dropBoth x (CEnvRel.cerRen cer₁) prB)))
      where
      splitSafe : ∀ ly → ly ≢ erasedL →
                  anfReuseSafeTm ctx (Let x ly g v body) ≡ true →
                  (siteReuseSafe g ly v ≡ true) × (anfReuseSafeTm ctx v ≡ true) × (anfReuseSafeTm ctx body ≡ true)
      splitSafe erasedL     neq _  = ⊥-elim (neq refl)
      splitSafe natL        _   e₀ = let r = ∧-elim2 (siteReuseSafe g natL v) _ e₀ in ∧-elim1 (siteReuseSafe g natL v) _ e₀ , ∧-elim1 (anfReuseSafeTm ctx v) _ r , ∧-elim2 (anfReuseSafeTm ctx v) _ r
      splitSafe unitL       _   e₀ = let r = ∧-elim2 (siteReuseSafe g unitL v) _ e₀ in ∧-elim1 (siteReuseSafe g unitL v) _ e₀ , ∧-elim1 (anfReuseSafeTm ctx v) _ r , ∧-elim2 (anfReuseSafeTm ctx v) _ r
      splitSafe opaqueL     _   e₀ = let r = ∧-elim2 (siteReuseSafe g opaqueL v) _ e₀ in ∧-elim1 (siteReuseSafe g opaqueL v) _ e₀ , ∧-elim1 (anfReuseSafeTm ctx v) _ r , ∧-elim2 (anfReuseSafeTm ctx v) _ r
      splitSafe (pairL a b) _   e₀ = let r = ∧-elim2 (siteReuseSafe g (pairL a b) v) _ e₀ in ∧-elim1 (siteReuseSafe g (pairL a b) v) _ e₀ , ∧-elim1 (anfReuseSafeTm ctx v) _ r , ∧-elim2 (anfReuseSafeTm ctx v) _ r
      splitSafe (streamL a) _   e₀ = let r = ∧-elim2 (siteReuseSafe g (streamL a) v) _ e₀ in ∧-elim1 (siteReuseSafe g (streamL a) v) _ e₀ , ∧-elim1 (anfReuseSafeTm ctx v) _ r , ∧-elim2 (anfReuseSafeTm ctx v) _ r
      splitSafe (dataL d)   _   e₀ = let r = ∧-elim2 (siteReuseSafe g (dataL d) v) _ e₀ in ∧-elim1 (siteReuseSafe g (dataL d) v) _ e₀ , ∧-elim1 (anfReuseSafeTm ctx v) _ r , ∧-elim2 (anfReuseSafeTm ctx v) _ r
      splitSafe u8L         _   e₀ = let r = ∧-elim2 (siteReuseSafe g u8L v) _ e₀ in ∧-elim1 (siteReuseSafe g u8L v) _ e₀ , ∧-elim1 (anfReuseSafeTm ctx v) _ r , ∧-elim2 (anfReuseSafeTm ctx v) _ r
      splitSafe u32L        _   e₀ = let r = ∧-elim2 (siteReuseSafe g u32L v) _ e₀ in ∧-elim1 (siteReuseSafe g u32L v) _ e₀ , ∧-elim1 (anfReuseSafeTm ctx v) _ r , ∧-elim2 (anfReuseSafeTm ctx v) _ r
      splitSafe u64L        _   e₀ = let r = ∧-elim2 (siteReuseSafe g u64L v) _ e₀ in ∧-elim1 (siteReuseSafe g u64L v) _ e₀ , ∧-elim1 (anfReuseSafeTm ctx v) _ r , ∧-elim2 (anfReuseSafeTm ctx v) _ r
      splitSafe i64L        _   e₀ = let r = ∧-elim2 (siteReuseSafe g i64L v) _ e₀ in ∧-elim1 (siteReuseSafe g i64L v) _ e₀ , ∧-elim1 (anfReuseSafeTm ctx v) _ r , ∧-elim2 (anfReuseSafeTm ctx v) _ r
      splitSafe wboolL      _   e₀ = let r = ∧-elim2 (siteReuseSafe g wboolL v) _ e₀ in ∧-elim1 (siteReuseSafe g wboolL v) _ e₀ , ∧-elim1 (anfReuseSafeTm ctx v) _ r , ∧-elim2 (anfReuseSafeTm ctx v) _ r
      splitSafe (optL a)    _   e₀ = let r = ∧-elim2 (siteReuseSafe g (optL a) v) _ e₀ in ∧-elim1 (siteReuseSafe g (optL a) v) _ e₀ , ∧-elim1 (anfReuseSafeTm ctx v) _ r , ∧-elim2 (anfReuseSafeTm ctx v) _ r

      siteOk : ∀ ly → ly ≢ erasedL → anfReuseSafeTm ctx (Let x ly g v body) ≡ true → siteReuseSafe g ly v ≡ true
      siteOk ly ne e₀ = proj₁ (splitSafe ly ne e₀)

      valSafe : ∀ ly → ly ≢ erasedL → anfReuseSafeTm ctx (Let x ly g v body) ≡ true → anfReuseSafeTm ctx v ≡ true
      valSafe ly ne e₀ = proj₁ (proj₂ (splitSafe ly ne e₀))

      bodySafe : ∀ ly → ly ≢ erasedL → anfReuseSafeTm ctx (Let x ly g v body) ≡ true → anfReuseSafeTm ctx body ≡ true
      bodySafe ly ne e₀ = proj₂ (proj₂ (splitSafe ly ne e₀))
    checkTm-anfT {n} {cenv} {ren} {cenv′} ctx (Letp xa xb e body) cwf wf cer safe ok =
      let safeE   = ∧-elim1 (anfReuseSafeTm ctx e) _ safe
          safeB   = ∧-elim2 (anfReuseSafeTm ctx e) _ safe
          okE     = ∧-elim1 (proj₂ (checkTm ctx cenv e)) _ ok
          r1      = ∧-elim2 (proj₂ (checkTm ctx cenv e)) _ ok
          la , lb = pairLayouts (inferLay ctx cenv e)
          cenvB   = (xb , lb , affineG) ∷ (xa , la , affineG) ∷ cenv
          bpaths  = proj₁ (checkTm ctx cenvB body)
          okB     = ∧-elim1 (proj₂ (checkTm ctx cenvB body)) _ r1
          r2      = ∧-elim2 (proj₂ (checkTm ctx cenvB body)) _ r1
          gbOk    = ∧-elim1 (pathGradeOk affineG xb bpaths) _ r2
          gaOk    = ∧-elim2 (pathGradeOk affineG xb bpaths) _ r2
          laOk , lbOk = pairLayouts-live (inferLay ctx cenv e) (inferLay-live ctx cenv e cwf wf okE)
          _ , ae , cenv₁ , n₁ = anfTOne scrutK ctx cenv′ ren n e
          ac , cer₁ , eqAe , wrapF = checkAnfTOne-front scrutK ctx e cwf wf cer safeE okE
          la₁ , lb₁ = pairLayouts (inferLay ctx cenv₁ ae)
          eqLa      = cong (λ l → proj₁ (pairLayouts l)) eqAe
          eqLb      = cong (λ l → proj₂ (pairLayouts l)) eqAe
          la₁Ok     = subst (λ l → liveLayOk l ≡ true) (sym eqLa) laOk
          lb₁Ok     = subst (λ l → liveLayOk l ≡ true) (sym eqLb) lbOk
          okB₁ , gbOk₁ , gaOk₁ , eqBp = substLetpSrc okB gbOk gaOk eqLa eqLb
          cenv₂     = (aName (suc n₁) , lb₁ , affineG) ∷ (aName n₁ , la₁ , affineG) ∷ cenv₁
          ren₂      = (xb , suc n₁) ∷ (xa , n₁) ∷ ren
          body′     = proj₁ (anfT ctx cenv₂ ren₂ (suc (suc n₁)) body)
          cer₂      = cenvRel-pushBoth xb lb₁ affineG (cenvRel-pushBoth xa la₁ affineG cer₁)
          okB′ , prB = checkTm-anfT ctx body cwf (inj₂ lb₁Ok ∷ₐ inj₂ la₁Ok ∷ₐ wf) cer₂ safeB okB₁
          gbOk′     = pathsRel-grade affineG xb (renHit xb (suc n₁) ((xa , n₁) ∷ ren)) prB gbOk₁
          prB₁      = pathsRel-dropBoth xb (renWf-push xa (CEnvRel.cerRen cer₁)) prB
          gaOk′     = pathsRel-grade affineG xa (renHit xa n₁ ren) prB₁ gaOk₁
          prB₂      = pathsRel-dropBoth xa (CEnvRel.cerRen cer₁) prB₁
          prB₂′     = subst (λ bps → PathsRel ren (map (dropBinder (aName n₁)) (map (dropBinder (aName (suc n₁))) (proj₁ (checkTm ctx cenv₂ body′))))
                                                  (map (dropBinder xa) (map (dropBinder xb) bps)))
                            eqBp prB₂
          letpTm    = Letp (aName n₁) (aName (suc n₁)) ae body′
          letpOk , letpPe =
            letpAtom-check ctx cenv₁ (aName n₁) (aName (suc n₁)) ae body′
              (AtomChecked.acCheck ac) okB′ gbOk′ gaOk′
          noVarLetp : ∀ {j} → n ≤ j → suc j < n₁ → hasVar (aName j) ae ≡ false → hasVar (aName j) letpTm ≡ false
          noVarLetp n≤j sj<n₁ eqAt =
            let j<n₁  = ≤-trans (m≤n⇒m≤1+n ≤-refl) sj<n₁
                out₀  = renWf-notAt (CEnvRel.cerRen cer) n≤j
                out₁  = notInRen-push xa n₁ ren j<n₁ out₀
                j<sn₁ = m≤n⇒m≤1+n j<n₁
                out₂  = notInRen-push xb (suc n₁) ((xa , n₁) ∷ ren) j<sn₁ out₁
            in ∨-intro-false eqAt
                 (hasVar-anfT-out ctx cenv₂ ren₂ (suc (suc n₁)) body (m≤n⇒m≤1+n j<sn₁) out₂)
      in wrapF letpTm noVarLetp letpOk letpPe prB₂′
      where
      la     = proj₁ (pairLayouts (inferLay ctx cenv e))
      lb     = proj₂ (pairLayouts (inferLay ctx cenv e))
      cenvB  = (xb , lb , affineG) ∷ (xa , la , affineG) ∷ cenv
      bpaths = proj₁ (checkTm ctx cenvB body)

      substLetpSrc : proj₂ (checkTm ctx cenvB body) ≡ true →
                     pathGradeOk affineG xb bpaths ≡ true →
                     pathGradeOk affineG xa (map (dropBinder xb) bpaths) ≡ true →
                     ∀ {l₁ l₂} → l₁ ≡ la → l₂ ≡ lb →
                     let bp₁ = proj₁ (checkTm ctx ((xb , l₂ , affineG) ∷ (xa , l₁ , affineG) ∷ cenv) body)
                     in (proj₂ (checkTm ctx ((xb , l₂ , affineG) ∷ (xa , l₁ , affineG) ∷ cenv) body) ≡ true) ×
                        (pathGradeOk affineG xb bp₁ ≡ true) ×
                        (pathGradeOk affineG xa (map (dropBinder xb) bp₁) ≡ true) ×
                        (bp₁ ≡ bpaths)
      substLetpSrc oB gB gA refl refl = oB , gB , gA , refl
    checkTm-anfT {ren = ren} {cenv′ = cenv′} ctx (Su u) cwf wf cer safe ok =
      let ac , _ , _ , wrapF = checkAnfTOne-front opK ctx u cwf wf cer safe ok
          chkAt = AtomChecked.acCheck ac
          okSu  = cong proj₂ chkAt
          peSu  = subst (λ ps → PathsEq ps (seqPaths ((liveP , AtomChecked.acUse ac) ∷ []) ((liveP , u0) ∷ [])))
                        (sym (cong proj₁ chkAt))
                        (pathsEq-sym (seqPaths-u0ʳ ((liveP , AtomChecked.acUse ac) ∷ [])))
          okW , prW = wrapF (Su _) (λ _ _ eqAt → eqAt) okSu peSu (pr∷ (pathRel-u0 ren liveP) pr[])
      in okW , pathsRel-eqʳ prW (seqPaths-u0ʳ _)
    checkTm-anfT {ren = ren} {cenv′ = cenv′} ctx (Uncons u) cwf wf cer safe ok =
      let ac , _ , _ , wrapF = checkAnfTOne-front opK ctx u cwf wf cer safe ok
          chkAt = AtomChecked.acCheck ac
          okUn  = cong proj₂ chkAt
          peUn  = subst (λ ps → PathsEq ps (seqPaths ((liveP , AtomChecked.acUse ac) ∷ []) ((liveP , u0) ∷ [])))
                        (sym (cong proj₁ chkAt))
                        (pathsEq-sym (seqPaths-u0ʳ ((liveP , AtomChecked.acUse ac) ∷ [])))
          okW , prW = wrapF (Uncons _) (λ _ _ eqAt → eqAt) okUn peUn (pr∷ (pathRel-u0 ren liveP) pr[])
      in okW , pathsRel-eqʳ prW (seqPaths-u0ʳ _)
    checkTm-anfT {n} {cenv} {ren} {cenv′} ctx (Pair a b) cwf wf cer safe ok =
      let safeA = ∧-elim1 (anfReuseSafeTm ctx a) _ safe
          safeB = ∧-elim2 (anfReuseSafeTm ctx a) _ safe
          okA   = ∧-elim1 (proj₂ (checkTm ctx cenv a)) _ ok
          okB   = ∧-elim2 (proj₂ (checkTm ctx cenv a)) _ ok
          item₁ , aa , cenv₁ , n₁ = anfTOne opK ctx cenv′ ren n a
          item₂ , ab , cenv₂ , n₂ = anfTOne opK ctx cenv₁ ren n₁ b
          ac₁ , cer₁ , wrap₁ = checkAnfTOne-acc ctx a cwf wf cer safeA okA
          ac₂ , cer₂ , wrap₂ = checkAnfTOne-acc ctx b cwf wf cer₁ safeB okB
          ac₁′ , eqU₁        = atomChecked-anfTOne opK ctx cenv₁ ren n₁ b ac₁
          pairOk , pairPe    = pairAtoms-check ctx cenv₂ aa ab
                                 (AtomChecked.acCheck ac₁′) (AtomChecked.acCheck ac₂) eqU₁
          noVar₂ : ∀ {j} → n₁ ≤ j → suc j < n₂ → hasVar (aName j) ab ≡ false → hasVar (aName j) (Pair aa ab) ≡ false
          noVar₂ n₁≤j _ eqAb = ∨-intro-false (atomChecked-hasNoVar ac₁ n₁≤j) eqAb
          okW₂ , ps_b′ , prB₀ , peW₂ =
            wrap₂ (Pair aa ab) (AtomChecked.acOut ac₁) noVar₂ pairOk pairPe
                  (pr∷ (pathRel-u0 ren liveP) pr[])
          prB  = pathsRel-eqʳ prB₀ (seqPaths-u0ʳ _)
          noVar₁ : ∀ {j} → n ≤ j → suc j < n₁ → hasVar (aName j) aa ≡ false →
                   hasVar (aName j) (wrapTOps (item₂ ∷ []) (Pair aa ab)) ≡ false
          noVar₁ {j} n≤j sj<n₁ eqAa =
            let j<n₁ = ≤-trans (m≤n⇒m≤1+n ≤-refl) sj<n₁
                _ , okIt₂ , eqAb = hasVar-anfTOne-out opK ctx cenv₁ ren n₁ b j<n₁
                                     (renWf-notAt (CEnvRel.cerRen cer) n≤j)
            in hasVar-wrapTOps (aName j) (item₂ ∷ []) (Pair aa ab)
                 (okIt₂ ∷ₐ all[]) (∨-intro-false eqAa eqAb)
          okW₁ , ps_ab′ , prAB , peW₁ =
            wrap₁ (wrapTOps (item₂ ∷ []) (Pair aa ab)) (λ _ _ → refl) noVar₁ okW₂ peW₂ prB
          eqCons = wrapTOps-cons item₁ (item₂ ∷ []) (Pair aa ab)
      in subst (λ tm → proj₂ (checkTm ctx cenv′ tm) ≡ true) (sym eqCons) okW₁
       , subst (λ tm → PathsRel ren (proj₁ (checkTm ctx cenv′ tm)) _) (sym eqCons)
               (pathsRel-eqˡ (pathsEq-trans peW₁ (seqPaths-u0ʳ ps_ab′)) prAB)
    checkTm-anfT {n} {cenv} {ren} {cenv′} ctx (Con d c ts) cwf wf cer safe ok =
      let sCtor = ∧-elim1 (ctorReuseSafe ctx d c ts) _ safe
          sList = ∧-elim2 (ctorReuseSafe ctx d c ts) _ safe
          esOk  = ∧-elim1 (proj₂ (checkSeq ctx cenv ts)) _ ok
          cOk   = ∧-elim2 (proj₂ (checkSeq ctx cenv ts)) _ ok
          items , ats , cenv_e , n_e = anfTList ctx cenv′ ren n ts
          u_ats , _ , okSeq , peSeq , wrapL = checkAnfTList-acc ctx ts cwf wf cer sList esOk
          cOk′   = ctorArgsOk-anfTList ctx d c ts cwf wf cer esOk sCtor cOk
          coreOk = ∧-intro okSeq cOk′
          okW , ps_ts′ , prTs , peW =
            wrapL (Con d c ats) (λ _ _ → refl) (λ _ _ eq → eq) coreOk peSeq
      in okW , pathsRel-eqˡ (pathsEq-trans peW (seqPaths-u0ʳ ps_ts′)) prTs
    checkTm-anfT {n} {cenv} {ren} {cenv′} ctx (Wrd lay op ts) cwf wf cer safe ok =
      let lOk   = ∧-elim1 (liveLayOk lay) _ ok
          esOk  = ∧-elim2 (liveLayOk lay) _ ok
          items , ats , cenv_e , n_e = anfTList ctx cenv′ ren n ts
          u_ats , _ , okSeq , peSeq , wrapL = checkAnfTList-acc ctx ts cwf wf cer safe esOk
          coreOk = ∧-intro lOk okSeq
          okW , ps_ts′ , prTs , peW =
            wrapL (Wrd lay op ats) (λ _ _ → refl) (λ _ _ eq → eq) coreOk peSeq
      in okW , pathsRel-eqˡ (pathsEq-trans peW (seqPaths-u0ʳ ps_ts′)) prTs
    checkTm-anfT {n} {cenv} {ren} {cenv′} ctx (Call nm ts) cwf wf cer safe ok =
      let sCall = ∧-elim1 (callReuseSafe ctx nm ts) _ safe
          sList = ∧-elim2 (callReuseSafe ctx nm ts) _ safe
          esOk  = ∧-elim1 (proj₂ (checkSeq ctx cenv ts)) _ ok
          tOk   = ∧-elim2 (proj₂ (checkSeq ctx cenv ts)) _ ok
          items , ats , cenv_e , n_e = anfTList ctx cenv′ ren n ts
          u_ats , _ , okSeq , peSeq , wrapL = checkAnfTList-acc ctx ts cwf wf cer sList esOk
          tOk′   = callTargetOk-anfTList ctx nm ts cwf wf cer esOk sCall tOk
          coreOk = ∧-intro okSeq tOk′
          okW , ps_ts′ , prTs , peW =
            wrapL (Call nm ats) (λ _ _ → refl) (λ _ _ eq → eq) coreOk peSeq
      in okW , pathsRel-eqˡ (pathsEq-trans peW (seqPaths-u0ʳ ps_ts′)) prTs
    checkTm-anfT {n} {cenv} {ren} {cenv′} ctx (Stream seed caps step) cwf wf cer safe ok =
      let sStr  = ∧-elim1 (streamReuseSafe ctx caps step) _ safe
          s1    = ∧-elim2 (streamReuseSafe ctx caps step) _ safe
          sCaps = ∧-elim1 (anfReuseSafeCaps ctx caps) _ s1
          sSeed = ∧-elim2 (anfReuseSafeCaps ctx caps) _ s1
          ecOk  = ∧-elim1 (proj₂ (checkCaps ctx cenv caps)) _ ok
          r1    = ∧-elim2 (proj₂ (checkCaps ctx cenv caps)) _ ok
          esOk  = ∧-elim1 (proj₂ (checkTm ctx cenv seed)) _ r1
          tOk   = ∧-elim2 (proj₂ (checkTm ctx cenv seed)) _ r1
          items , acaps , cenv₁ , n₁ = anfTCaps ctx cenv′ ren 0 n caps
          itemS , aseed , cenv₂ , n₂ = anfTOne opK ctx cenv₁ ren n₁ seed
          u_cs , outCs , cer₁ , okCaps₂ , peCaps₂ , noVarCs , wrapC =
            checkAnfTCaps-acc ctx 0 caps seed cwf wf cer sCaps ecOk
          acS , _ , wrapS = checkAnfTOne-acc ctx seed cwf wf cer₁ sSeed esOk
          tOk′  = streamTargetOk-anfTCaps ctx caps seed step cwf wf cer ecOk sStr tOk
          coreOk , corePe = streamAtom-check ctx cenv₂ aseed acaps step
                              (AtomChecked.acCheck acS) okCaps₂ peCaps₂ tOk′
          noVarS : ∀ {j} → n₁ ≤ j → suc j < n₂ → hasVar (aName j) aseed ≡ false →
                   hasVar (aName j) (Stream aseed acaps step) ≡ false
          noVarS n₁≤j _ eqSd = ∨-intro-false (noVarCs n₁≤j) eqSd
          okWS , ps_sd′ , prSd₀ , peWS =
            wrapS (Stream aseed acaps step) outCs noVarS coreOk corePe
                  (pr∷ (pathRel-u0 ren liveP) pr[])
          prSd = pathsRel-eqʳ prSd₀ (seqPaths-u0ʳ _)
          noVarBody₁ : ∀ {j} → n ≤ j → j < n₁ → hasVarCaps (aName j) acaps ≡ false →
                       hasVar (aName j) (wrapTOps (itemS ∷ []) (Stream aseed acaps step)) ≡ false
          noVarBody₁ {j} n≤j j<n₁ eqAcs =
            let _ , okItS , eqSd = hasVar-anfTOne-out opK ctx cenv₁ ren n₁ seed j<n₁
                                     (renWf-notAt (CEnvRel.cerRen cer) n≤j)
            in hasVar-wrapTOps (aName j) (itemS ∷ []) (Stream aseed acaps step)
                 (okItS ∷ₐ all[]) (∨-intro-false eqAcs eqSd)
          okWC , ps_all′ , prAll , peWC =
            wrapC (wrapTOps (itemS ∷ []) (Stream aseed acaps step))
                  (λ _ _ → refl) noVarBody₁ okWS peWS prSd
          eqPP = wrapTOps-++ items (itemS ∷ []) (Stream aseed acaps step)
      in subst (λ tm → proj₂ (checkTm ctx cenv′ tm) ≡ true) (sym eqPP) okWC
       , subst (λ tm → PathsRel ren (proj₁ (checkTm ctx cenv′ tm)) _) (sym eqPP)
               (pathsRel-eqˡ (pathsEq-trans peWC (seqPaths-u0ʳ ps_all′)) prAll)
    checkTm-anfT {n} {cenv} {ren} {cenv′} ctx (Match s []) cwf wf cer safe ok =
      let safeS = ∧-elim1 (anfReuseSafeTm ctx s) _ safe
          okS   = ∧-elim1 (proj₂ (checkTm ctx cenv s)) _ ok
          r1    = ∧-elim2 (proj₂ (checkTm ctx cenv s)) _ ok
          exOk  = ∧-elim2 true _ r1
          _ , as′ , cenv₁ , _ = anfTOne scrutK ctx cenv′ ren n s
          ac , _ , eqAs , wrapF = checkAnfTOne-front scrutK ctx s cwf wf cer safeS okS
          exOk′ = subst (λ l → exhaustOk (CheckCtx.book ctx) l [] ≡ true) (sym eqAs) exOk
          mOk , mPe = matchNilAtom-check ctx cenv₁ as′ (AtomChecked.acCheck ac) exOk′
      in wrapF (Match as′ []) (λ _ _ eqAt → ∨-intro-false eqAt refl)
               mOk mPe (pr∷ (pathRel-u0 ren deadP) pr[])
    checkTm-anfT {n} {cenv} {ren} {cenv′} ctx (Match s (a₀ ∷ as₀)) cwf wf cer safe ok =
      let safeS    = ∧-elim1 (anfReuseSafeTm ctx s) _ safe
          safeArms = ∧-elim2 (anfReuseSafeTm ctx s) _ safe
          okS      = ∧-elim1 (proj₂ (checkTm ctx cenv s)) _ ok
          r1       = ∧-elim2 (proj₂ (checkTm ctx cenv s)) _ ok
          sl       = inferLay ctx cenv s
          aok      = ∧-elim1 (proj₂ (checkArmsTop ctx cenv s sl (a₀ ∷ as₀))) _ r1
          exOk     = ∧-elim2 (proj₂ (checkArmsTop ctx cenv s sl (a₀ ∷ as₀))) _ r1
          slOk     = inferLay-live ctx cenv s cwf wf okS
          _ , as′ , cenv₁ , n₁ = anfTOne scrutK ctx cenv′ ren n s
          ac , cer₁ , eqAs , wrapF = checkAnfTOne-front scrutK ctx s cwf wf cer safeS okS
          eqPg     = predGrade-anfTOne ctx s cer okS
          sl₁      = inferLay ctx cenv₁ as′
          arms′    = proj₁ (anfTArms ctx cenv₁ as′ sl₁ ren n₁ (a₀ ∷ as₀))
          b₀ , bs₀ , eqNe = neArmsShape cenv₁ as′ sl₁ ren n₁ a₀
          aok₀ , prArms₀ = checkAnfTArmsNE ctx as′ s sl n₁ (a₀ ∷ as₀)
                             cwf wf cer₁ eqPg slOk safeArms aok
          aok′ , prArms =
            subst (λ l → let al = proj₁ (anfTArms ctx cenv₁ as′ l ren n₁ (a₀ ∷ as₀))
                         in (proj₂ (checkArmsNE ctx cenv₁ as′ l al) ≡ true) ×
                            PathsRel ren (proj₁ (checkArmsNE ctx cenv₁ as′ l al))
                                         (proj₁ (checkArmsNE ctx cenv s sl (a₀ ∷ as₀))))
                  (sym eqAs)
                  (aok₀ , prArms₀)
          exOk′    = trans (exhaustOk-anfTArms ctx cenv₁ as′ sl₁ ren n₁ (a₀ ∷ as₀))
                           (subst (λ l → exhaustOk (CheckCtx.book ctx) l (a₀ ∷ as₀) ≡ true)
                                  (sym eqAs) exOk)
          mOk , mPe = matchNEAtom-check ctx cenv₁ as′ arms′
                        (AtomChecked.acCheck ac) eqNe aok′ exOk′
          noVarM : ∀ {j} → n ≤ j → suc j < n₁ → hasVar (aName j) as′ ≡ false →
                   hasVar (aName j) (Match as′ arms′) ≡ false
          noVarM n≤j sj<n₁ eqAt =
            let j<n₁ = ≤-trans (m≤n⇒m≤1+n ≤-refl) sj<n₁
            in ∨-intro-false eqAt
                 (proj₂ (hasVar-anfTArms-out ctx cenv₁ as′ sl₁ ren n₁ (a₀ ∷ as₀)
                           j<n₁ (renWf-notAt (CEnvRel.cerRen cer) n≤j)))
      in wrapF (Match as′ arms′) noVarM mOk mPe prArms
      where
      neArmsShape : ∀ ce sc sl₁ rn m a →
                    Σ Arm (λ b₀ → Σ (List Arm) (λ bs₀ →
                      proj₁ (anfTArms ctx ce sc sl₁ rn m (a ∷ as₀)) ≡ (b₀ ∷ bs₀)))
      neArmsShape _ _ _ _ _ (arm _ _ _) = _ , _ , refl

    checkAnfTOne-front : ∀ {n cenv ren cenv′} kind ctx t →
                         CtxWf ctx → EnvLayWf cenv →
                         CEnvRel n cenv ren cenv′ →
                         anfReuseSafeTm ctx t ≡ true →
                         proj₂ (checkTm ctx cenv t) ≡ true →
                         let item , at , cenv₁ , n₁ = anfTOne kind ctx cenv′ ren n t
                         in Σ (AtomChecked ctx cenv₁ n₁ at) (λ ac →
                              CEnvRel n₁ cenv ren cenv₁ ×
                              (inferLay ctx cenv₁ at ≡ inferLay ctx cenv t) ×
                              (∀ {qs′ qs} body →
                               (∀ {j} → n ≤ j → suc j < n₁ → hasVar (aName j) at ≡ false → hasVar (aName j) body ≡ false) →
                               proj₂ (checkTm ctx cenv₁ body) ≡ true →
                               PathsEq (proj₁ (checkTm ctx cenv₁ body))
                                       (seqPaths ((liveP , AtomChecked.acUse ac) ∷ []) qs′) →
                               PathsRel ren qs′ qs →
                               (proj₂ (checkTm ctx cenv′ (wrapTOps (item ∷ []) body)) ≡ true) ×
                               PathsRel ren (proj₁ (checkTm ctx cenv′ (wrapTOps (item ∷ []) body)))
                                            (seqPaths (proj₁ (checkTm ctx cenv t)) qs)))
    checkAnfTOne-front {n} {cenv} {ren} {cenv′} kind ctx t cwf wf cer safe ok =
      let _ , cer₁ , eqAt , _ = inferLay-anfTOne kind ctx t cwf wf cer ok
      in go (viewAnfTOne kind ctx cenv′ ren n t) cer₁ eqAt
      where
      tagInj : ∀ k₀ {at} → anfTOne k₀ ctx cenv′ ren n t ≡ (topReady at , at , cenv′ , n) →
               (anfTOne opK ctx cenv′ ren n t ≡ (topReady at , at , cenv′ , n)) ⊎
               (anfTOne scrutK ctx cenv′ ren n t ≡ (topReady at , at , cenv′ , n))
      tagInj opK    eq = inj₁ eq
      tagInj scrutK eq = inj₂ eq

      go : AnfTOneView kind ctx cenv′ ren n t →
           let item , at , cenv₁ , n₁ = anfTOne kind ctx cenv′ ren n t
           in CEnvRel n₁ cenv ren cenv₁ →
              inferLay ctx cenv₁ at ≡ inferLay ctx cenv t →
              Σ (AtomChecked ctx cenv₁ n₁ at) (λ ac →
                CEnvRel n₁ cenv ren cenv₁ ×
                (inferLay ctx cenv₁ at ≡ inferLay ctx cenv t) ×
                (∀ {qs′ qs} body →
                 (∀ {j} → n ≤ j → suc j < n₁ → hasVar (aName j) at ≡ false → hasVar (aName j) body ≡ false) →
                 proj₂ (checkTm ctx cenv₁ body) ≡ true →
                 PathsEq (proj₁ (checkTm ctx cenv₁ body))
                         (seqPaths ((liveP , AtomChecked.acUse ac) ∷ []) qs′) →
                 PathsRel ren qs′ qs →
                 (proj₂ (checkTm ctx cenv′ (wrapTOps (item ∷ []) body)) ≡ true) ×
                 PathsRel ren (proj₁ (checkTm ctx cenv′ (wrapTOps (item ∷ []) body)))
                              (seqPaths (proj₁ (checkTm ctx cenv t)) qs)))
      go (atovReady isAt eqAt₀ eq₁ _) cer₁ eqLay rewrite eq₁ =
        let ac₀ , u_t , chkSrc , prAt =
              checkTm-readyAtom ctx t cer
                (subst IsAtom eqAt₀ isAt)
                (tagInj kind (trans eq₁ (cong (λ a → (topReady a , a , cenv′ , n)) eqAt₀)))
                ok
        in stepReady eqAt₀ ac₀ u_t chkSrc prAt cer₁ eqLay
        where
        stepReady : ∀ {at₀} (eqA : at₀ ≡ proj₁ (anfT ctx cenv′ ren n t))
                    (ac₀ : AtomChecked ctx cenv′ n (proj₁ (anfT ctx cenv′ ren n t)))
                    (u_t : UseMap) →
                    checkTm ctx cenv t ≡ (((liveP , u_t) ∷ []) , true) →
                    PathRel ren (liveP , AtomChecked.acUse ac₀) (liveP , u_t) →
                    CEnvRel n cenv ren cenv′ →
                    inferLay ctx cenv′ at₀ ≡ inferLay ctx cenv t →
                    Σ (AtomChecked ctx cenv′ n at₀) (λ ac →
                      CEnvRel n cenv ren cenv′ ×
                      (inferLay ctx cenv′ at₀ ≡ inferLay ctx cenv t) ×
                      (∀ {qs′ qs} body →
                       (∀ {j} → n ≤ j → suc j < n → hasVar (aName j) at₀ ≡ false → hasVar (aName j) body ≡ false) →
                       proj₂ (checkTm ctx cenv′ body) ≡ true →
                       PathsEq (proj₁ (checkTm ctx cenv′ body))
                               (seqPaths ((liveP , AtomChecked.acUse ac) ∷ []) qs′) →
                       PathsRel ren qs′ qs →
                       (proj₂ (checkTm ctx cenv′ body) ≡ true) ×
                       PathsRel ren (proj₁ (checkTm ctx cenv′ body))
                                    (seqPaths (proj₁ (checkTm ctx cenv t)) qs)))
        stepReady refl ac₀ u_t chkSrc prAt cer₁′ eqLay′ =
          ac₀ , cer₁′ , eqLay′
          , (λ _ _ bok peB prQ →
               bok
               , subst (λ ps → PathsRel ren _ (seqPaths ps _))
                       (sym (cong proj₁ chkSrc))
                       (pathsRel-eqˡ peB (pathsRel-seq (pr∷ prAt pr[]) prQ)))
      go (atovBind eq₁ _) cer₁ eqLay rewrite eq₁ =
        let t′ , k      = anfT ctx cenv′ ren n t
            cenv_t , cp = tailComp ctx cenv′ t′
            lay         = nonErased (inferLay ctx cenv_t cp)
            g           = opGrade kind cenv_t cp
            n≤k , sr    = anfT-range ctx cenv′ ren n t
            okT′ , prT  = checkTm-anfT ctx t cwf wf cer safe ok
            liveT       = inferLay-live ctx cenv t cwf wf ok
            eqCp        = trans (tailComp-inferLay ctx t′ sr (sameEnvLays-refl cenv′))
                                (inferLay-anfT ctx t cwf wf cer ok)
            eqLay≡      = trans (cong nonErased eqCp) (liveLayOk-nonErased liveT)
            liveLay     = subst (λ l → liveLayOk l ≡ true) (sym eqLay≡) liveT
            layAg       = subst (λ l → layoutAgree (inferLay ctx cenv_t cp) l ≡ true)
                                (trans eqCp (sym eqLay≡))
                                (layoutAgree-refl (inferLay ctx cenv_t cp))
            capOk       = opGrade-reuseCaptureOk kind cenv_t cp lay
            acK         = mkAcK k lay g cenv_t liveLay
        in acK , cer₁ , eqLay , stepBind sr okT′ prT liveLay layAg capOk
        where
        t′     = proj₁ (anfT ctx cenv′ ren n t)
        k      = proj₂ (anfT ctx cenv′ ren n t)
        cenv_t = proj₁ (tailComp ctx cenv′ t′)
        cp     = proj₂ (tailComp ctx cenv′ t′)
        lay    = nonErased (inferLay ctx cenv_t cp)
        g      = opGrade kind cenv_t cp
        cenv₁  = (aName k , lay , g) ∷ cenv_t

        chkHit : ∀ m ly gr env → liveLayOk ly ≡ true →
                 checkTm ctx ((aName m , ly , gr) ∷ env) (Var (aName m)) ≡ (((liveP , u1 (aName m)) ∷ []) , true)
        chkHit m erasedL     _  _   ()
        chkHit m natL        gr env _ rewrite lookupEnv-hit′ (aName m) natL gr env        = refl
        chkHit m unitL       gr env _ rewrite lookupEnv-hit′ (aName m) unitL gr env       = refl
        chkHit m opaqueL     gr env _ rewrite lookupEnv-hit′ (aName m) opaqueL gr env     = refl
        chkHit m (pairL a b) gr env _ rewrite lookupEnv-hit′ (aName m) (pairL a b) gr env = refl
        chkHit m (streamL a) gr env _ rewrite lookupEnv-hit′ (aName m) (streamL a) gr env = refl
        chkHit m (dataL d)   gr env _ rewrite lookupEnv-hit′ (aName m) (dataL d) gr env   = refl
        chkHit m u8L         gr env _ rewrite lookupEnv-hit′ (aName m) u8L gr env         = refl
        chkHit m u32L        gr env _ rewrite lookupEnv-hit′ (aName m) u32L gr env        = refl
        chkHit m u64L        gr env _ rewrite lookupEnv-hit′ (aName m) u64L gr env        = refl
        chkHit m i64L        gr env _ rewrite lookupEnv-hit′ (aName m) i64L gr env        = refl
        chkHit m wboolL      gr env _ rewrite lookupEnv-hit′ (aName m) wboolL gr env      = refl
        chkHit m (optL a)    gr env _ rewrite lookupEnv-hit′ (aName m) (optL a) gr env    = refl

        mkAcK : ∀ m ly gr env → liveLayOk ly ≡ true → AtomChecked ctx ((aName m , ly , gr) ∷ env) (suc m) (Var (aName m))
        mkAcK m ly gr env lOk =
          mkAc (abAnf (n<1+n m))
               (u1 (aName m))
               (chkHit m ly gr env lOk)
               (λ j sm≤j → u1-other (aName m) (aName j) (λ eq → <⇒≢ sm≤j (sym (aName-inj eq))))

        stepBind : SpineRange n k t′ →
                   proj₂ (checkTm ctx cenv′ t′) ≡ true →
                   PathsRel ren (proj₁ (checkTm ctx cenv′ t′)) (proj₁ (checkTm ctx cenv t)) →
                   liveLayOk lay ≡ true →
                   layoutAgree (inferLay ctx cenv_t cp) lay ≡ true →
                   reuseCaptureOk g cp cenv_t lay ≡ true →
                   ∀ {qs′ qs} body →
                   (∀ {j} → n ≤ j → suc j < suc k → hasVar (aName j) (Var (aName k)) ≡ false → hasVar (aName j) body ≡ false) →
                   proj₂ (checkTm ctx cenv₁ body) ≡ true →
                   PathsEq (proj₁ (checkTm ctx cenv₁ body))
                           (seqPaths ((liveP , u1 (aName k)) ∷ []) qs′) →
                   PathsRel ren qs′ qs →
                   (proj₂ (checkTm ctx cenv′ (flatLet (aName k) (nonErased lay) g t′ body)) ≡ true) ×
                   PathsRel ren (proj₁ (checkTm ctx cenv′ (flatLet (aName k) (nonErased lay) g t′ body)))
                                (seqPaths (proj₁ (checkTm ctx cenv t)) qs)
        stepBind sr okT′ prT liveL layAg capOk {qs′} body noVar bok peB prQ
          rewrite nonErased-idem (inferLay ctx cenv_t cp) =
          let n≤k   = proj₁ (anfT-range ctx cenv′ ren n t)
              unQ   = pathsRel-outUnused (CEnvRel.cerRen cer) n≤k prQ
              fOk   = trans (pathsEq-grade linearG (aName k) peB)
                            (freshFront-ok (aName k) qs′ unQ)
              gOk   = freshUsedOnce⇒grade g (aName k) (proj₁ (checkTm ctx cenv₁ body)) fOk
              noVB  : ∀ {j} → n ≤ j → j < k → hasVar (aName j) body ≡ false
              noVB n≤j j<k =
                noVar n≤j (s≤s j<k)
                      (hasVar-var-neq (λ eq → <⇒≢ j<k (sym (aName-inj eq))))
              okFl , peFl =
                checkTm-flatLet ctx cenv′ lay g (nonErased≢ (inferLay ctx cenv_t cp))
                  liveL sr noVB okT′ layAg capOk bok gOk
              peDrop = pathsEq-trans (pathsEq-drop (aName k) peB)
                                     (dropFront-eq (aName k) qs′ unQ)
          in okFl
           , pathsRel-eqˡ (pathsEq-trans peFl (pathsEq-seq (pathsEq-refl (proj₁ (checkTm ctx cenv′ t′))) peDrop))
                          (pathsRel-seq prT prQ)

    checkAnfTOne-acc : ∀ {n cenv ren cenv′} ctx t →
                       CtxWf ctx → EnvLayWf cenv →
                       CEnvRel n cenv ren cenv′ →
                       anfReuseSafeTm ctx t ≡ true →
                       proj₂ (checkTm ctx cenv t) ≡ true →
                       let item , at , cenv₁ , n₁ = anfTOne opK ctx cenv′ ren n t
                       in Σ (AtomChecked ctx cenv₁ n₁ at) (λ ac →
                            CEnvRel n₁ cenv ren cenv₁ ×
                            (∀ {u_pre ps_rest′ ps_rest} body →
                             (∀ j → n ≤ j → u_pre (aName j) ≡ 0) →
                             (∀ {j} → n ≤ j → suc j < n₁ → hasVar (aName j) at ≡ false → hasVar (aName j) body ≡ false) →
                             proj₂ (checkTm ctx cenv₁ body) ≡ true →
                             PathsEq (proj₁ (checkTm ctx cenv₁ body))
                                     (seqPaths ps_rest′ ((liveP , addUses u_pre (AtomChecked.acUse ac)) ∷ [])) →
                             PathsRel ren ps_rest′ ps_rest →
                             (proj₂ (checkTm ctx cenv′ (wrapTOps (item ∷ []) body)) ≡ true) ×
                             Σ (List Path) (λ ps_all′ →
                               PathsRel ren ps_all′ (seqPaths (proj₁ (checkTm ctx cenv t)) ps_rest) ×
                               PathsEq (proj₁ (checkTm ctx cenv′ (wrapTOps (item ∷ []) body)))
                                       (seqPaths ps_all′ ((liveP , u_pre) ∷ [])))))
    checkAnfTOne-acc {n} {cenv} {ren} {cenv′} ctx t cwf wf cer safe ok =
      let _ , cer₁ , _ , _ = inferLay-anfTOne opK ctx t cwf wf cer ok
      in go (viewAnfTOne opK ctx cenv′ ren n t) cer₁
      where
      go : AnfTOneView opK ctx cenv′ ren n t →
           let item , at , cenv₁ , n₁ = anfTOne opK ctx cenv′ ren n t
           in CEnvRel n₁ cenv ren cenv₁ →
              Σ (AtomChecked ctx cenv₁ n₁ at) (λ ac →
                CEnvRel n₁ cenv ren cenv₁ ×
                (∀ {u_pre ps_rest′ ps_rest} body →
                 (∀ j → n ≤ j → u_pre (aName j) ≡ 0) →
                 (∀ {j} → n ≤ j → suc j < n₁ → hasVar (aName j) at ≡ false → hasVar (aName j) body ≡ false) →
                 proj₂ (checkTm ctx cenv₁ body) ≡ true →
                 PathsEq (proj₁ (checkTm ctx cenv₁ body))
                         (seqPaths ps_rest′ ((liveP , addUses u_pre (AtomChecked.acUse ac)) ∷ [])) →
                 PathsRel ren ps_rest′ ps_rest →
                 (proj₂ (checkTm ctx cenv′ (wrapTOps (item ∷ []) body)) ≡ true) ×
                 Σ (List Path) (λ ps_all′ →
                   PathsRel ren ps_all′ (seqPaths (proj₁ (checkTm ctx cenv t)) ps_rest) ×
                   PathsEq (proj₁ (checkTm ctx cenv′ (wrapTOps (item ∷ []) body)))
                           (seqPaths ps_all′ ((liveP , u_pre) ∷ [])))))
      go (atovReady isAt eqAt₀ eq₁ _) cer₁ rewrite eq₁ =
        let ac₀ , u_t , chkSrc , prAt =
              checkTm-readyAtom ctx t cer
                (subst IsAtom eqAt₀ isAt)
                (inj₁ (trans eq₁ (cong (λ a → (topReady a , a , cenv′ , n)) eqAt₀)))
                ok
        in stepReady eqAt₀ ac₀ u_t chkSrc prAt cer₁
        where
        commAdd : ∀ u₁ u₂ → PathsEq ((liveP , addUses u₁ u₂) ∷ [])
                                    (seqPaths ((liveP , u₂) ∷ []) ((liveP , u₁) ∷ []))
        commAdd u₁ u₂ = pe∷ (refl , (λ s → +-comm (u₁ s) (u₂ s))) pe[]

        stepReady : ∀ {at₀} (eqA : at₀ ≡ proj₁ (anfT ctx cenv′ ren n t))
                    (ac₀ : AtomChecked ctx cenv′ n (proj₁ (anfT ctx cenv′ ren n t)))
                    (u_t : UseMap) →
                    checkTm ctx cenv t ≡ (((liveP , u_t) ∷ []) , true) →
                    PathRel ren (liveP , AtomChecked.acUse ac₀) (liveP , u_t) →
                    CEnvRel n cenv ren cenv′ →
                    Σ (AtomChecked ctx cenv′ n at₀) (λ ac →
                      CEnvRel n cenv ren cenv′ ×
                      (∀ {u_pre ps_rest′ ps_rest} body →
                       (∀ j → n ≤ j → u_pre (aName j) ≡ 0) →
                       (∀ {j} → n ≤ j → suc j < n → hasVar (aName j) at₀ ≡ false → hasVar (aName j) body ≡ false) →
                       proj₂ (checkTm ctx cenv′ body) ≡ true →
                       PathsEq (proj₁ (checkTm ctx cenv′ body))
                               (seqPaths ps_rest′ ((liveP , addUses u_pre (AtomChecked.acUse ac)) ∷ [])) →
                       PathsRel ren ps_rest′ ps_rest →
                       (proj₂ (checkTm ctx cenv′ body) ≡ true) ×
                       Σ (List Path) (λ ps_all′ →
                         PathsRel ren ps_all′ (seqPaths (proj₁ (checkTm ctx cenv t)) ps_rest) ×
                         PathsEq (proj₁ (checkTm ctx cenv′ body))
                                 (seqPaths ps_all′ ((liveP , u_pre) ∷ [])))))
        stepReady refl ac₀ u_t chkSrc prAt cer₁′ =
          ac₀ , cer₁′
          , (λ {u_pre} {ps_rest′} {ps_rest} _ _ _ bok peB prR →
               let u_at = AtomChecked.acUse ac₀
                   pe₁  = pathsEq-seq (pathsEq-refl ps_rest′) (commAdd u_pre u_at)
                   pe₂  = pathsEq-sym (pathsEq-seq-assoc ps_rest′ ((liveP , u_at) ∷ []) ((liveP , u_pre) ∷ []))
                   prAll = subst (λ ps → PathsRel ren (seqPaths ps_rest′ ((liveP , u_at) ∷ [])) (seqPaths ps ps_rest))
                                 (sym (cong proj₁ chkSrc))
                                 (pathsRel-commLive prAt prR)
               in bok , seqPaths ps_rest′ ((liveP , u_at) ∷ []) , prAll , pathsEq-trans peB (pathsEq-trans pe₁ pe₂))
      go (atovBind eq₁ _) cer₁ rewrite eq₁ =
        let t′ , k      = anfT ctx cenv′ ren n t
            cenv_t , cp = tailComp ctx cenv′ t′
            lay         = nonErased (inferLay ctx cenv_t cp)
            g           = opGrade opK cenv_t cp
            n≤k , sr    = anfT-range ctx cenv′ ren n t
            okT′ , prT  = checkTm-anfT ctx t cwf wf cer safe ok
            liveT       = inferLay-live ctx cenv t cwf wf ok
            eqCp        = trans (tailComp-inferLay ctx t′ sr (sameEnvLays-refl cenv′))
                                (inferLay-anfT ctx t cwf wf cer ok)
            eqLay≡      = trans (cong nonErased eqCp) (liveLayOk-nonErased liveT)
            liveLay     = subst (λ l → liveLayOk l ≡ true) (sym eqLay≡) liveT
            layAg       = subst (λ l → layoutAgree (inferLay ctx cenv_t cp) l ≡ true)
                                (trans eqCp (sym eqLay≡))
                                (layoutAgree-refl (inferLay ctx cenv_t cp))
            capOk       = opGrade-reuseCaptureOk opK cenv_t cp lay
            acK         = mkAcK k lay g cenv_t liveLay
        in acK , cer₁ , stepBind n≤k sr okT′ prT liveLay layAg capOk
        where
        t′     = proj₁ (anfT ctx cenv′ ren n t)
        k      = proj₂ (anfT ctx cenv′ ren n t)
        cenv_t = proj₁ (tailComp ctx cenv′ t′)
        cp     = proj₂ (tailComp ctx cenv′ t′)
        lay    = nonErased (inferLay ctx cenv_t cp)
        g      = opGrade opK cenv_t cp
        cenv₁  = (aName k , lay , g) ∷ cenv_t

        chkHit : ∀ m ly gr env → liveLayOk ly ≡ true →
                 checkTm ctx ((aName m , ly , gr) ∷ env) (Var (aName m)) ≡ (((liveP , u1 (aName m)) ∷ []) , true)
        chkHit m erasedL     _  _   ()
        chkHit m natL        gr env _ rewrite lookupEnv-hit′ (aName m) natL gr env        = refl
        chkHit m unitL       gr env _ rewrite lookupEnv-hit′ (aName m) unitL gr env       = refl
        chkHit m opaqueL     gr env _ rewrite lookupEnv-hit′ (aName m) opaqueL gr env     = refl
        chkHit m (pairL a b) gr env _ rewrite lookupEnv-hit′ (aName m) (pairL a b) gr env = refl
        chkHit m (streamL a) gr env _ rewrite lookupEnv-hit′ (aName m) (streamL a) gr env = refl
        chkHit m (dataL d)   gr env _ rewrite lookupEnv-hit′ (aName m) (dataL d) gr env   = refl
        chkHit m u8L         gr env _ rewrite lookupEnv-hit′ (aName m) u8L gr env         = refl
        chkHit m u32L        gr env _ rewrite lookupEnv-hit′ (aName m) u32L gr env        = refl
        chkHit m u64L        gr env _ rewrite lookupEnv-hit′ (aName m) u64L gr env        = refl
        chkHit m i64L        gr env _ rewrite lookupEnv-hit′ (aName m) i64L gr env        = refl
        chkHit m wboolL      gr env _ rewrite lookupEnv-hit′ (aName m) wboolL gr env      = refl
        chkHit m (optL a)    gr env _ rewrite lookupEnv-hit′ (aName m) (optL a) gr env    = refl

        mkAcK : ∀ m ly gr env → liveLayOk ly ≡ true → AtomChecked ctx ((aName m , ly , gr) ∷ env) (suc m) (Var (aName m))
        mkAcK m ly gr env lOk =
          mkAc (abAnf (n<1+n m))
               (u1 (aName m))
               (chkHit m ly gr env lOk)
               (λ j sm≤j → u1-other (aName m) (aName j) (λ eq → <⇒≢ sm≤j (sym (aName-inj eq))))

        stepBind : n ≤ k → SpineRange n k t′ →
                   proj₂ (checkTm ctx cenv′ t′) ≡ true →
                   PathsRel ren (proj₁ (checkTm ctx cenv′ t′)) (proj₁ (checkTm ctx cenv t)) →
                   liveLayOk lay ≡ true →
                   layoutAgree (inferLay ctx cenv_t cp) lay ≡ true →
                   reuseCaptureOk g cp cenv_t lay ≡ true →
                   ∀ {u_pre ps_rest′ ps_rest} body →
                   (∀ j → n ≤ j → u_pre (aName j) ≡ 0) →
                   (∀ {j} → n ≤ j → suc j < suc k → hasVar (aName j) (Var (aName k)) ≡ false → hasVar (aName j) body ≡ false) →
                   proj₂ (checkTm ctx cenv₁ body) ≡ true →
                   PathsEq (proj₁ (checkTm ctx cenv₁ body))
                           (seqPaths ps_rest′ ((liveP , addUses u_pre (u1 (aName k))) ∷ [])) →
                   PathsRel ren ps_rest′ ps_rest →
                   (proj₂ (checkTm ctx cenv′ (flatLet (aName k) (nonErased lay) g t′ body)) ≡ true) ×
                   Σ (List Path) (λ ps_all′ →
                     PathsRel ren ps_all′ (seqPaths (proj₁ (checkTm ctx cenv t)) ps_rest) ×
                     PathsEq (proj₁ (checkTm ctx cenv′ (flatLet (aName k) (nonErased lay) g t′ body)))
                             (seqPaths ps_all′ ((liveP , u_pre) ∷ [])))
        stepBind n≤k sr okT′ prT liveL layAg capOk {u_pre} {ps_rest′} body outPre noVar bok peB prR
          rewrite nonErased-idem (inferLay ctx cenv_t cp) =
          let unR   = pathsRel-outUnused (CEnvRel.cerRen cer) n≤k prR
              eqPre = outPre k n≤k
              fOk   = trans (pathsEq-grade linearG (aName k) peB)
                            (freshBackAcc-ok (aName k) u_pre ps_rest′ eqPre unR)
              gOk   = freshUsedOnce⇒grade g (aName k) (proj₁ (checkTm ctx cenv₁ body)) fOk
              noVB  : ∀ {j} → n ≤ j → j < k → hasVar (aName j) body ≡ false
              noVB n≤j j<k =
                noVar n≤j (s≤s j<k)
                      (hasVar-var-neq (λ eq → <⇒≢ j<k (sym (aName-inj eq))))
              okFl , peFl =
                checkTm-flatLet ctx cenv′ lay g (nonErased≢ (inferLay ctx cenv_t cp))
                  liveL sr noVB okT′ layAg capOk bok gOk
              peDrop = pathsEq-trans (pathsEq-drop (aName k) peB)
                                     (dropBackAcc-eq (aName k) u_pre ps_rest′ eqPre unR)
              ps_t′  = proj₁ (checkTm ctx cenv′ t′)
              peOut  = pathsEq-trans peFl
                         (pathsEq-trans (pathsEq-seq (pathsEq-refl ps_t′) peDrop)
                                        (pathsEq-sym (pathsEq-seq-assoc ps_t′ ps_rest′ ((liveP , u_pre) ∷ []))))
          in okFl , seqPaths ps_t′ ps_rest′ , pathsRel-seq prT prR , peOut

    checkAnfTList-acc : ∀ {n cenv ren cenv′} ctx ts →
                        CtxWf ctx → EnvLayWf cenv →
                        CEnvRel n cenv ren cenv′ →
                        anfReuseSafeList ctx ts ≡ true →
                        proj₂ (checkSeq ctx cenv ts) ≡ true →
                        let items , ats , cenv_e , n_e = anfTList ctx cenv′ ren n ts
                        in Σ UseMap (λ u_ats →
                             (∀ j → n_e ≤ j → u_ats (aName j) ≡ 0) ×
                             (proj₂ (checkSeq ctx cenv_e ats) ≡ true) ×
                             PathsEq (proj₁ (checkSeq ctx cenv_e ats)) ((liveP , u_ats) ∷ []) ×
                             (∀ {u_pre} body →
                              (∀ j → n ≤ j → u_pre (aName j) ≡ 0) →
                              (∀ {j} → n ≤ j → j < n_e → hasVarList (aName j) ats ≡ false → hasVar (aName j) body ≡ false) →
                              proj₂ (checkTm ctx cenv_e body) ≡ true →
                              PathsEq (proj₁ (checkTm ctx cenv_e body))
                                      ((liveP , addUses u_pre u_ats) ∷ []) →
                              (proj₂ (checkTm ctx cenv′ (wrapTOps items body)) ≡ true) ×
                              Σ (List Path) (λ ps_ts′ →
                                PathsRel ren ps_ts′ (proj₁ (checkSeq ctx cenv ts)) ×
                                PathsEq (proj₁ (checkTm ctx cenv′ (wrapTOps items body)))
                                        (seqPaths ps_ts′ ((liveP , u_pre) ∷ [])))))
    checkAnfTList-acc {ren = ren} _ [] _ _ _ _ _ =
      u0 , (λ _ _ → refl) , refl , pathsEq-refl _
      , (λ {u_pre} _ _ _ bok peB →
           bok , ((liveP , u0) ∷ [])
           , pr∷ (pathRel-u0 ren liveP) pr[]
           , pathsEq-trans peB (pe∷ (refl , (λ s → +-identityʳ (u_pre s))) pe[]))
    checkAnfTList-acc {n} {cenv} {ren} {cenv′} ctx (t ∷ ts) cwf wf cer safe ok =
      let safeT  = ∧-elim1 (anfReuseSafeTm ctx t) _ safe
          safeTs = ∧-elim2 (anfReuseSafeTm ctx t) _ safe
          okT    = ∧-elim1 (proj₂ (checkTm ctx cenv t)) _ ok
          okTs   = ∧-elim2 (proj₂ (checkTm ctx cenv t)) _ ok
          item  , at  , cenv₁ , n₁ = anfTOne opK ctx cenv′ ren n t
          items , ats , cenv₂ , n₂ = anfTList ctx cenv₁ ren n₁ ts
          ac₁ , cer₁ , wrap₁       = checkAnfTOne-acc ctx t cwf wf cer safeT okT
          u_ts , outTs , okSeq₂ , peSeq₂ , wrapTs =
            checkAnfTList-acc ctx ts cwf wf cer₁ safeTs okTs
          ac₁′ , eqU₁              = atomChecked-anfTList ctx cenv₁ ren n₁ ts ac₁
          n₁≤n₂                    = anfTList-≤₀ ctx cenv₁ ren n₁ ts
          u_t                      = AtomChecked.acUse ac₁
          outAll : ∀ j → n₂ ≤ j → addUses u_t u_ts (aName j) ≡ 0
          outAll j n₂≤j = cong₂ _+_ (AtomChecked.acOut ac₁ j (≤-trans n₁≤n₂ n₂≤j)) (outTs j n₂≤j)
          seqOk , seqPe            = seqAtom-check ctx cenv₂ at ats
                                       (AtomChecked.acCheck ac₁′) eqU₁ okSeq₂ peSeq₂
      in addUses u_t u_ts , outAll , seqOk , seqPe
       , stepWrap item at cenv₁ n₁ items ats cenv₂ n₂ ac₁ wrap₁ u_ts wrapTs refl refl
      where
      anfTList-≤₀ : ∀ ct ce rn m xs → m ≤ proj₂ (proj₂ (proj₂ (anfTList ct ce rn m xs)))
      anfTList-≤₀ _  _  _  _ []       = ≤-refl
      anfTList-≤₀ ct ce rn m (u ∷ xs) =
        ≤-trans (anfTOne-≤₀ opK ct ce rn m u) (anfTList-≤₀ ct _ rn _ xs)

      atomChecked-anfTList : ∀ {at₀} ct ce₁ rn m₁ xs →
                             (ac₀ : AtomChecked ct ce₁ m₁ at₀) →
                             let _ , _ , ce₂ , m₂ = anfTList ct ce₁ rn m₁ xs
                             in Σ (AtomChecked ct ce₂ m₂ at₀)
                                  (λ ac′ → AtomChecked.acUse ac′ ≡ AtomChecked.acUse ac₀)
      atomChecked-anfTList _  _   _  _  []       ac₀ = ac₀ , refl
      atomChecked-anfTList ct ce₁ rn m₁ (u ∷ xs) ac₀ =
        let ac₁′ , eq₁ = atomChecked-anfTOne opK ct ce₁ rn m₁ u ac₀
            ac₂′ , eq₂ = atomChecked-anfTList ct _ rn _ xs ac₁′
        in ac₂′ , trans eq₂ eq₁

      stepWrap : ∀ item at cenv₁ n₁ items ats cenv₂ n₂
                 (ac₁ : AtomChecked ctx cenv₁ n₁ at) →
                 (∀ {u_pre ps_rest′ ps_rest} bd →
                  (∀ j → n ≤ j → u_pre (aName j) ≡ 0) →
                  (∀ {j} → n ≤ j → suc j < n₁ → hasVar (aName j) at ≡ false → hasVar (aName j) bd ≡ false) →
                  proj₂ (checkTm ctx cenv₁ bd) ≡ true →
                  PathsEq (proj₁ (checkTm ctx cenv₁ bd))
                          (seqPaths ps_rest′ ((liveP , addUses u_pre (AtomChecked.acUse ac₁)) ∷ [])) →
                  PathsRel ren ps_rest′ ps_rest →
                  (proj₂ (checkTm ctx cenv′ (wrapTOps (item ∷ []) bd)) ≡ true) ×
                  Σ (List Path) (λ ps_all′ →
                    PathsRel ren ps_all′ (seqPaths (proj₁ (checkTm ctx cenv t)) ps_rest) ×
                    PathsEq (proj₁ (checkTm ctx cenv′ (wrapTOps (item ∷ []) bd)))
                            (seqPaths ps_all′ ((liveP , u_pre) ∷ [])))) →
                 ∀ u_ts →
                 (∀ {u_pre} bd →
                  (∀ j → n₁ ≤ j → u_pre (aName j) ≡ 0) →
                  (∀ {j} → n₁ ≤ j → j < n₂ → hasVarList (aName j) ats ≡ false → hasVar (aName j) bd ≡ false) →
                  proj₂ (checkTm ctx cenv₂ bd) ≡ true →
                  PathsEq (proj₁ (checkTm ctx cenv₂ bd))
                          ((liveP , addUses u_pre u_ts) ∷ []) →
                  (proj₂ (checkTm ctx cenv₁ (wrapTOps items bd)) ≡ true) ×
                  Σ (List Path) (λ ps_ts′ →
                    PathsRel ren ps_ts′ (proj₁ (checkSeq ctx cenv ts)) ×
                    PathsEq (proj₁ (checkTm ctx cenv₁ (wrapTOps items bd)))
                            (seqPaths ps_ts′ ((liveP , u_pre) ∷ [])))) →
                 anfTOne opK ctx cenv′ ren n t ≡ (item , at , cenv₁ , n₁) →
                 anfTList ctx cenv₁ ren n₁ ts ≡ (items , ats , cenv₂ , n₂) →
                 ∀ {u_pre} body →
                 (∀ j → n ≤ j → u_pre (aName j) ≡ 0) →
                 (∀ {j} → n ≤ j → j < n₂ → hasVarList (aName j) (at ∷ ats) ≡ false → hasVar (aName j) body ≡ false) →
                 proj₂ (checkTm ctx cenv₂ body) ≡ true →
                 PathsEq (proj₁ (checkTm ctx cenv₂ body))
                         ((liveP , addUses u_pre (addUses (AtomChecked.acUse ac₁) u_ts)) ∷ []) →
                 (proj₂ (checkTm ctx cenv′ (wrapTOps (item ∷ items) body)) ≡ true) ×
                 Σ (List Path) (λ ps_all′ →
                   PathsRel ren ps_all′ (proj₁ (checkSeq ctx cenv (t ∷ ts))) ×
                   PathsEq (proj₁ (checkTm ctx cenv′ (wrapTOps (item ∷ items) body)))
                           (seqPaths ps_all′ ((liveP , u_pre) ∷ [])))
      stepWrap item at cenv₁ n₁ items ats cenv₂ n₂ ac₁ wrap₁ u_ts wrapTs eqO eqL {u_pre} body outPre noVarB bok peB =
        let n≤n₁   = subst (n ≤_) (cong (λ r → proj₂ (proj₂ (proj₂ r))) eqO) (anfTOne-≤₀ opK ctx cenv′ ren n t)
            n₁≤n₂  = subst (n₁ ≤_) (cong (λ r → proj₂ (proj₂ (proj₂ r))) eqL) (anfTList-≤₀ ctx cenv₁ ren n₁ ts)
            u_t    = AtomChecked.acUse ac₁
            outPre₁ : ∀ j → n₁ ≤ j → addUses u_pre u_t (aName j) ≡ 0
            outPre₁ j n₁≤j = cong₂ _+_ (outPre j (≤-trans n≤n₁ n₁≤j)) (AtomChecked.acOut ac₁ j n₁≤j)
            noVar₂ : ∀ {j} → n₁ ≤ j → j < n₂ → hasVarList (aName j) ats ≡ false → hasVar (aName j) body ≡ false
            noVar₂ n₁≤j j<n₂ eqAts =
              noVarB (≤-trans n≤n₁ n₁≤j) j<n₂ (∨-intro-false (atomChecked-hasNoVar ac₁ n₁≤j) eqAts)
            peB₁   = pathsEq-trans peB (pe∷ (refl , (λ s → sym (+-assoc (u_pre s) (u_t s) (u_ts s)))) pe[])
            okW₂ , ps_ts′ , prTs , peW₂ = wrapTs body outPre₁ noVar₂ bok peB₁
            noVar₁ : ∀ {j} → n ≤ j → suc j < n₁ → hasVar (aName j) at ≡ false →
                     hasVar (aName j) (wrapTOps items body) ≡ false
            noVar₁ {j} n≤j sj<n₁ eqAt =
              let j<n₁ = ≤-trans (m≤n⇒m≤1+n ≤-refl) sj<n₁
                  hvL  = hasVar-anfTList-out ctx cenv₁ ren n₁ ts j<n₁
                           (renWf-notAt (CEnvRel.cerRen cer) n≤j)
                  okIts = subst (All (TopNoVar (aName j))) (cong proj₁ eqL) (proj₁ (proj₂ hvL))
                  eqAts = subst (λ xs → hasVarList (aName j) xs ≡ false) (cong (λ r → proj₁ (proj₂ r)) eqL) (proj₂ (proj₂ hvL))
              in hasVar-wrapTOps (aName j) items body okIts
                   (noVarB n≤j (≤-trans j<n₁ n₁≤n₂) (∨-intro-false eqAt eqAts))
            okW₁ , ps_all′ , prAll , peW₁ =
              wrap₁ (wrapTOps items body) outPre noVar₁ okW₂ peW₂ prTs
            eqCons = wrapTOps-cons item items body
        in subst (λ tm → proj₂ (checkTm ctx cenv′ tm) ≡ true) (sym eqCons) okW₁
         , ps_all′ , prAll
         , subst (λ tm → PathsEq (proj₁ (checkTm ctx cenv′ tm)) (seqPaths ps_all′ ((liveP , u_pre) ∷ []))) (sym eqCons) peW₁

    checkAnfTCaps-acc : ∀ {n cenv ren cenv′} ctx ix cs seed →
                        CtxWf ctx → EnvLayWf cenv →
                        CEnvRel n cenv ren cenv′ →
                        anfReuseSafeCaps ctx cs ≡ true →
                        proj₂ (checkCaps ctx cenv cs) ≡ true →
                        let items , acs , cenv₁ , n₁ = anfTCaps ctx cenv′ ren ix n cs
                            _     , _   , cenv₂ , _  = anfTOne opK ctx cenv₁ ren n₁ seed
                        in Σ UseMap (λ u_cs →
                             (∀ j → n₁ ≤ j → u_cs (aName j) ≡ 0) ×
                             CEnvRel n₁ cenv ren cenv₁ ×
                             (proj₂ (checkCaps ctx cenv₂ acs) ≡ true) ×
                             PathsEq (proj₁ (checkCaps ctx cenv₂ acs)) ((liveP , u_cs) ∷ []) ×
                             (∀ {j} → n₁ ≤ j → hasVarCaps (aName j) acs ≡ false) ×
                             (∀ {u_pre ps_sd′ ps_sd} body →
                              (∀ j → n ≤ j → u_pre (aName j) ≡ 0) →
                              (∀ {j} → n ≤ j → j < n₁ → hasVarCaps (aName j) acs ≡ false → hasVar (aName j) body ≡ false) →
                              proj₂ (checkTm ctx cenv₁ body) ≡ true →
                              PathsEq (proj₁ (checkTm ctx cenv₁ body))
                                      (seqPaths ps_sd′ ((liveP , addUses u_pre u_cs) ∷ [])) →
                              PathsRel ren ps_sd′ ps_sd →
                              (proj₂ (checkTm ctx cenv′ (wrapTOps items body)) ≡ true) ×
                              Σ (List Path) (λ ps_all′ →
                                PathsRel ren ps_all′ (seqPaths (proj₁ (checkCaps ctx cenv cs)) ps_sd) ×
                                PathsEq (proj₁ (checkTm ctx cenv′ (wrapTOps items body)))
                                        (seqPaths ps_all′ ((liveP , u_pre) ∷ [])))))
    checkAnfTCaps-acc {ren = ren} _ _ [] _ _ _ cer _ _ =
      u0 , (λ _ _ → refl) , cer , refl , pathsEq-refl _ , (λ _ → refl)
      , (λ {u_pre} {ps_sd′} {ps_sd} _ _ _ bok peB prSd →
           let peU = pe∷ (refl , (λ s → +-identityʳ (u_pre s))) pe[]
           in bok , ps_sd′
            , pathsRel-eqʳ prSd (pathsEq-sym (seqPaths-u0ˡ ps_sd))
            , pathsEq-trans peB (pathsEq-seq (pathsEq-refl ps_sd′) peU))
    checkAnfTCaps-acc {n} {cenv} {ren} {cenv′} ctx ix ((_ , t) ∷ cs) seed cwf wf cer safe ok =
      let safeT  = ∧-elim1 (anfReuseSafeTm ctx t) _ safe
          safeCs = ∧-elim2 (anfReuseSafeTm ctx t) _ safe
          okT    = ∧-elim1 (proj₂ (checkTm ctx cenv t)) _ ok
          okCs   = ∧-elim2 (proj₂ (checkTm ctx cenv t)) _ ok
          item  , at  , cenv_t , n_t = anfTOne opK ctx cenv′ ren n t
          items , acs , cenv₁  , n₁  = anfTCaps ctx cenv_t ren (suc ix) n_t cs
          _     , _   , cenv₂  , _   = anfTOne opK ctx cenv₁ ren n₁ seed
          ac_t , cer_t , wrap_t      = checkAnfTOne-acc ctx t cwf wf cer safeT okT
          u_cs , outCs , cer₁ , okCs₂ , peCs₂ , noVarAcs , wrapCs =
            checkAnfTCaps-acc ctx (suc ix) cs seed cwf wf cer_t safeCs okCs
          ac_t₁ , eqUt₁              = atomChecked-anfTCaps ctx cenv_t ren (suc ix) n_t cs ac_t
          ac_t₂ , eqUt₂              = atomChecked-anfTOne opK ctx cenv₁ ren n₁ seed ac_t₁
          n_t≤n₁                     = anfTCaps-≤₀ ctx cenv_t ren (suc ix) n_t cs
          u_t                        = AtomChecked.acUse ac_t
          outAll : ∀ j → n₁ ≤ j → addUses u_t u_cs (aName j) ≡ 0
          outAll j n₁≤j = cong₂ _+_ (AtomChecked.acOut ac_t j (≤-trans n_t≤n₁ n₁≤j)) (outCs j n₁≤j)
          capsOk , capsPe            = capsAtom-check ctx cenv₂ (aName ix) at acs
                                         (AtomChecked.acCheck ac_t₂) (trans eqUt₂ eqUt₁) okCs₂ peCs₂
          noVarAll : ∀ {j} → n₁ ≤ j → hasVarCaps (aName j) ((aName ix , at) ∷ acs) ≡ false
          noVarAll n₁≤j =
            ∨-intro-false (atomChecked-hasNoVar ac_t (≤-trans n_t≤n₁ n₁≤j)) (noVarAcs n₁≤j)
      in addUses u_t u_cs , outAll , cer₁ , capsOk , capsPe , noVarAll
       , stepWrap item at cenv_t n_t items acs cenv₁ n₁ ac_t wrap_t u_cs wrapCs refl refl
      where
      anfTCaps-≤₀ : ∀ ct ce rn i m xs → m ≤ proj₂ (proj₂ (proj₂ (anfTCaps ct ce rn i m xs)))
      anfTCaps-≤₀ _  _  _  _ _ []            = ≤-refl
      anfTCaps-≤₀ ct ce rn i m ((_ , u) ∷ xs) =
        ≤-trans (anfTOne-≤₀ opK ct ce rn m u) (anfTCaps-≤₀ ct _ rn (suc i) _ xs)

      atomChecked-anfTCaps : ∀ {at₀} ct ce₁ rn i m₁ xs →
                             (ac₀ : AtomChecked ct ce₁ m₁ at₀) →
                             let _ , _ , ce₂ , m₂ = anfTCaps ct ce₁ rn i m₁ xs
                             in Σ (AtomChecked ct ce₂ m₂ at₀)
                                  (λ ac′ → AtomChecked.acUse ac′ ≡ AtomChecked.acUse ac₀)
      atomChecked-anfTCaps _  _   _  _ _  []            ac₀ = ac₀ , refl
      atomChecked-anfTCaps ct ce₁ rn i m₁ ((_ , u) ∷ xs) ac₀ =
        let ac₁′ , eq₁ = atomChecked-anfTOne opK ct ce₁ rn m₁ u ac₀
            ac₂′ , eq₂ = atomChecked-anfTCaps ct _ rn (suc i) _ xs ac₁′
        in ac₂′ , trans eq₂ eq₁

      stepWrap : ∀ item at cenv_t n_t items acs cenv₁ n₁
                 (ac_t : AtomChecked ctx cenv_t n_t at) →
                 (∀ {u_pre ps_rest′ ps_rest} bd →
                  (∀ j → n ≤ j → u_pre (aName j) ≡ 0) →
                  (∀ {j} → n ≤ j → suc j < n_t → hasVar (aName j) at ≡ false → hasVar (aName j) bd ≡ false) →
                  proj₂ (checkTm ctx cenv_t bd) ≡ true →
                  PathsEq (proj₁ (checkTm ctx cenv_t bd))
                          (seqPaths ps_rest′ ((liveP , addUses u_pre (AtomChecked.acUse ac_t)) ∷ [])) →
                  PathsRel ren ps_rest′ ps_rest →
                  (proj₂ (checkTm ctx cenv′ (wrapTOps (item ∷ []) bd)) ≡ true) ×
                  Σ (List Path) (λ ps_all′ →
                    PathsRel ren ps_all′ (seqPaths (proj₁ (checkTm ctx cenv t)) ps_rest) ×
                    PathsEq (proj₁ (checkTm ctx cenv′ (wrapTOps (item ∷ []) bd)))
                            (seqPaths ps_all′ ((liveP , u_pre) ∷ [])))) →
                 ∀ u_cs →
                 (∀ {u_pre ps_sd′ ps_sd} bd →
                  (∀ j → n_t ≤ j → u_pre (aName j) ≡ 0) →
                  (∀ {j} → n_t ≤ j → j < n₁ → hasVarCaps (aName j) acs ≡ false → hasVar (aName j) bd ≡ false) →
                  proj₂ (checkTm ctx cenv₁ bd) ≡ true →
                  PathsEq (proj₁ (checkTm ctx cenv₁ bd))
                          (seqPaths ps_sd′ ((liveP , addUses u_pre u_cs) ∷ [])) →
                  PathsRel ren ps_sd′ ps_sd →
                  (proj₂ (checkTm ctx cenv_t (wrapTOps items bd)) ≡ true) ×
                  Σ (List Path) (λ ps_cs′ →
                    PathsRel ren ps_cs′ (seqPaths (proj₁ (checkCaps ctx cenv cs)) ps_sd) ×
                    PathsEq (proj₁ (checkTm ctx cenv_t (wrapTOps items bd)))
                            (seqPaths ps_cs′ ((liveP , u_pre) ∷ [])))) →
                 anfTOne opK ctx cenv′ ren n t ≡ (item , at , cenv_t , n_t) →
                 anfTCaps ctx cenv_t ren (suc ix) n_t cs ≡ (items , acs , cenv₁ , n₁) →
                 ∀ {u_pre ps_sd′ ps_sd} body →
                 (∀ j → n ≤ j → u_pre (aName j) ≡ 0) →
                 (∀ {j} → n ≤ j → j < n₁ → hasVarCaps (aName j) ((aName ix , at) ∷ acs) ≡ false → hasVar (aName j) body ≡ false) →
                 proj₂ (checkTm ctx cenv₁ body) ≡ true →
                 PathsEq (proj₁ (checkTm ctx cenv₁ body))
                         (seqPaths ps_sd′ ((liveP , addUses u_pre (addUses (AtomChecked.acUse ac_t) u_cs)) ∷ [])) →
                 PathsRel ren ps_sd′ ps_sd →
                 (proj₂ (checkTm ctx cenv′ (wrapTOps (item ∷ items) body)) ≡ true) ×
                 Σ (List Path) (λ ps_all′ →
                   PathsRel ren ps_all′ (seqPaths (proj₁ (checkCaps ctx cenv ((aName ix , t) ∷ cs))) ps_sd) ×
                   PathsEq (proj₁ (checkTm ctx cenv′ (wrapTOps (item ∷ items) body)))
                           (seqPaths ps_all′ ((liveP , u_pre) ∷ [])))
      stepWrap item at cenv_t n_t items acs cenv₁ n₁ ac_t wrap_t u_cs wrapCs eqO eqC {u_pre} {ps_sd′} {ps_sd} body outPre noVarB bok peB prSd =
        let n≤n_t  = subst (n ≤_) (cong (λ r → proj₂ (proj₂ (proj₂ r))) eqO) (anfTOne-≤₀ opK ctx cenv′ ren n t)
            n_t≤n₁ = subst (n_t ≤_) (cong (λ r → proj₂ (proj₂ (proj₂ r))) eqC) (anfTCaps-≤₀ ctx cenv_t ren (suc ix) n_t cs)
            u_t    = AtomChecked.acUse ac_t
            outPre₁ : ∀ j → n_t ≤ j → addUses u_pre u_t (aName j) ≡ 0
            outPre₁ j n_t≤j = cong₂ _+_ (outPre j (≤-trans n≤n_t n_t≤j)) (AtomChecked.acOut ac_t j n_t≤j)
            noVar₂ : ∀ {j} → n_t ≤ j → j < n₁ → hasVarCaps (aName j) acs ≡ false → hasVar (aName j) body ≡ false
            noVar₂ n_t≤j j<n₁ eqAcs =
              noVarB (≤-trans n≤n_t n_t≤j) j<n₁ (∨-intro-false (atomChecked-hasNoVar ac_t n_t≤j) eqAcs)
            peAssoc = pathsEq-seq (pathsEq-refl ps_sd′)
                                  (pe∷ (refl , (λ s → sym (+-assoc (u_pre s) (u_t s) (u_cs s)))) pe[])
            okW₂ , ps_cs′ , prCs , peW₂ = wrapCs body outPre₁ noVar₂ bok (pathsEq-trans peB peAssoc) prSd
            noVar₁ : ∀ {j} → n ≤ j → suc j < n_t → hasVar (aName j) at ≡ false →
                     hasVar (aName j) (wrapTOps items body) ≡ false
            noVar₁ {j} n≤j sj<n_t eqAt =
              let j<n_t = ≤-trans (m≤n⇒m≤1+n ≤-refl) sj<n_t
                  hvC   = hasVar-anfTCaps-out ctx cenv_t ren (suc ix) n_t cs j<n_t
                            (renWf-notAt (CEnvRel.cerRen cer) n≤j)
                  okIts = subst (All (TopNoVar (aName j))) (cong proj₁ eqC) (proj₁ (proj₂ hvC))
                  eqAcs = subst (λ xs → hasVarCaps (aName j) xs ≡ false) (cong (λ r → proj₁ (proj₂ r)) eqC) (proj₂ (proj₂ hvC))
              in hasVar-wrapTOps (aName j) items body okIts
                   (noVarB n≤j (≤-trans j<n_t n_t≤n₁) (∨-intro-false eqAt eqAcs))
            okW₁ , ps_all′ , prAll₀ , peW₁ =
              wrap_t (wrapTOps items body) outPre noVar₁ okW₂ peW₂ prCs
            prAll = pathsRel-eqʳ prAll₀
                      (pathsEq-sym (pathsEq-seq-assoc (proj₁ (checkTm ctx cenv t))
                                                      (proj₁ (checkCaps ctx cenv cs))
                                                      ps_sd))
            eqCons = wrapTOps-cons item items body
        in subst (λ tm → proj₂ (checkTm ctx cenv′ tm) ≡ true) (sym eqCons) okW₁
         , ps_all′ , prAll
         , subst (λ tm → PathsEq (proj₁ (checkTm ctx cenv′ tm)) (seqPaths ps_all′ ((liveP , u_pre) ∷ []))) (sym eqCons) peW₁

    checkAnfTArmsNE : ∀ {cenv ren cenv₁} ctx as′ s sl n₁ arms →
                      CtxWf ctx → EnvLayWf cenv →
                      CEnvRel n₁ cenv ren cenv₁ →
                      predGrade cenv₁ as′ ≡ predGrade cenv s →
                      liveLayOk sl ≡ true →
                      anfReuseSafeArms ctx arms ≡ true →
                      proj₂ (checkArmsNE ctx cenv s sl arms) ≡ true →
                      let arms′ = proj₁ (anfTArms ctx cenv₁ as′ sl ren n₁ arms)
                      in (proj₂ (checkArmsNE ctx cenv₁ as′ sl arms′) ≡ true) ×
                         PathsRel ren (proj₁ (checkArmsNE ctx cenv₁ as′ sl arms′))
                                      (proj₁ (checkArmsNE ctx cenv s sl arms))
    checkAnfTArmsNE _ _ _ _ _ [] _ _ _ _ _ _ _ = refl , pr[]
    checkAnfTArmsNE {cenv} {ren} {cenv₁} ctx as′ s sl n₁ (arm tg ns tm ∷ rest)
                    cwf@(mkCtxWf bWf _) wf cer₁ eqPg slOk safe ok =
      let safeTm      = ∧-elim1 (anfReuseSafeTm ctx tm) _ safe
          safeRest    = ∧-elim2 (anfReuseSafeTm ctx tm) _ safe
          okOne       = ∧-elim1 (proj₂ (checkOneArm ctx cenv s sl (arm tg ns tm))) _ ok
          okRest      = ∧-elim2 (proj₂ (checkOneArm ctx cenv s sl (arm tg ns tm))) _ ok
          arOk        = ∧-elim1 (armArityOk (CheckCtx.book ctx) sl tg ns) _ okOne
          bdOk        = ∧-elim2 (armArityOk (CheckCtx.book ctx) sl tg ns) _ okOne
          ren′ , ns′ , n₂ = bindRenList ren n₁ ns
          lays        = armFieldLays (CheckCtx.book ctx) sl tg ns
          lays′       = armFieldLays (CheckCtx.book ctx) sl tg ns′
          mgs         = armFieldGrades (CheckCtx.book ctx) cenv s sl tg
          mgs′        = armFieldGrades (CheckCtx.book ctx) cenv₁ as′ sl tg
          eqLays      = armFieldLays-sameLen (CheckCtx.book ctx) sl tg ns′ ns (bindRenList-length ren n₁ ns)
          eqMgs       = armFieldGrades-eq₀ (CheckCtx.book ctx) cenv₁ as′ cenv s sl tg eqPg
          arOk′       = trans (armArityOk-sameLen (CheckCtx.book ctx) sl tg ns′ ns (bindRenList-length ren n₁ ns)) arOk
          lsOk        = armFieldLays-live (CheckCtx.book ctx) sl tg ns bWf slOk
          _ , n₃      = anfT ctx (pushArmEnv cenv₁ ns′ lays′ mgs′) ren′ n₂ tm
          n₁≤n₃       = ≤-trans (bindRenList-≤ ren n₁ ns)
                                (proj₁ (anfT-range ctx (pushArmEnv cenv₁ ns′ lays′ mgs′) ren′ n₂ tm))
          bd₀         = checkAnfArmBinders ctx n₁ ns lays mgs tm cwf wf cer₁ lsOk safeTm bdOk
          bd₁         = subst (λ ls₀ → let tm₀ = proj₁ (anfT ctx (pushArmEnv cenv₁ ns′ ls₀ mgs) ren′ n₂ tm)
                                       in (proj₂ (checkArmBinders ctx cenv₁ ns′ ls₀ mgs tm₀) ≡ true) ×
                                          PathsRel ren (proj₁ (checkArmBinders ctx cenv₁ ns′ ls₀ mgs tm₀))
                                                       (proj₁ (checkArmBinders ctx cenv ns lays mgs tm)))
                              (sym eqLays) bd₀
          bdOk′ , prBd = subst (λ mg₀ → let tm₀ = proj₁ (anfT ctx (pushArmEnv cenv₁ ns′ lays′ mg₀) ren′ n₂ tm)
                                        in (proj₂ (checkArmBinders ctx cenv₁ ns′ lays′ mg₀ tm₀) ≡ true) ×
                                           PathsRel ren (proj₁ (checkArmBinders ctx cenv₁ ns′ lays′ mg₀ tm₀))
                                                        (proj₁ (checkArmBinders ctx cenv ns lays mgs tm)))
                               (sym eqMgs) bd₁
          okRest′ , prRest =
            checkAnfTArmsNE ctx as′ s sl n₃ rest cwf wf (cenvRel-weaken n₁≤n₃ cer₁)
              eqPg slOk safeRest okRest
      in ∧-intro (∧-intro arOk′ bdOk′) okRest′
       , pathsRel-++ prBd prRest

    checkAnfArmBinders : ∀ {cenv ren cenv₁} ctx n₁ ns lays mgs tm →
                         CtxWf ctx → EnvLayWf cenv →
                         CEnvRel n₁ cenv ren cenv₁ →
                         All (λ l → liveLayOk l ≡ true) lays →
                         anfReuseSafeTm ctx tm ≡ true →
                         proj₂ (checkArmBinders ctx cenv ns lays mgs tm) ≡ true →
                         let ren′ , ns′ , n₂ = bindRenList ren n₁ ns
                             tm′ = proj₁ (anfT ctx (pushArmEnv cenv₁ ns′ lays mgs) ren′ n₂ tm)
                         in (proj₂ (checkArmBinders ctx cenv₁ ns′ lays mgs tm′) ≡ true) ×
                            PathsRel ren (proj₁ (checkArmBinders ctx cenv₁ ns′ lays mgs tm′))
                                         (proj₁ (checkArmBinders ctx cenv ns lays mgs tm))
    checkAnfArmBinders ctx _ [] _ _ tm cwf wf cer _ sTm ok =
      checkTm-anfT ctx tm cwf wf cer sTm ok
    checkAnfArmBinders {ren = ren} ctx n₁ (x ∷ ns) [] nothing tm cwf wf cer _ sTm ok =
      let ok′ , pr = checkAnfArmBinders ctx (suc n₁) ns [] nothing tm
                       cwf (inj₂ refl ∷ₐ wf) (cenvRel-pushBoth x opaqueL reuseG cer) all[] sTm ok
      in ok′ , pathsRel-dropBoth x (CEnvRel.cerRen cer) pr
    checkAnfArmBinders {ren = ren} ctx n₁ (x ∷ ns) (l ∷ ls) nothing tm cwf wf cer (lOk ∷ₐ lsOk) sTm ok =
      let ok′ , pr = checkAnfArmBinders ctx (suc n₁) ns ls nothing tm
                       cwf (inj₂ lOk ∷ₐ wf) (cenvRel-pushBoth x l reuseG cer) lsOk sTm ok
      in ok′ , pathsRel-dropBoth x (CEnvRel.cerRen cer) pr
    checkAnfArmBinders {ren = ren} ctx n₁ (x ∷ ns) [] (just []) tm cwf wf cer _ sTm ok =
      let ok′ , pr = checkAnfArmBinders ctx (suc n₁) ns [] (just []) tm
                       cwf (inj₂ refl ∷ₐ wf) (cenvRel-pushBoth x opaqueL reuseG cer) all[] sTm ok
      in ok′ , pathsRel-dropBoth x (CEnvRel.cerRen cer) pr
    checkAnfArmBinders {ren = ren} ctx n₁ (x ∷ ns) (l ∷ ls) (just []) tm cwf wf cer (lOk ∷ₐ lsOk) sTm ok =
      let ok′ , pr = checkAnfArmBinders ctx (suc n₁) ns ls (just []) tm
                       cwf (inj₂ lOk ∷ₐ wf) (cenvRel-pushBoth x l reuseG cer) lsOk sTm ok
      in ok′ , pathsRel-dropBoth x (CEnvRel.cerRen cer) pr
    checkAnfArmBinders {cenv = cenv} {ren = ren} ctx n₁ (x ∷ ns) [] (just (g ∷ gs)) tm cwf wf cer _ sTm ok =
      let subOk = ∧-elim1 (proj₂ (checkArmBinders ctx ((x , opaqueL , g) ∷ cenv) ns [] (just gs) tm)) _ ok
          gOk   = ∧-elim2 (proj₂ (checkArmBinders ctx ((x , opaqueL , g) ∷ cenv) ns [] (just gs) tm)) _ ok
          ok′ , pr = checkAnfArmBinders ctx (suc n₁) ns [] (just gs) tm
                       cwf (inj₂ refl ∷ₐ wf) (cenvRel-pushBoth x opaqueL g cer) all[] sTm subOk
          gOk′  = pathsRel-grade g x (renHit x n₁ ren) pr gOk
      in ∧-intro ok′ gOk′ , pathsRel-dropBoth x (CEnvRel.cerRen cer) pr
    checkAnfArmBinders {cenv = cenv} {ren = ren} ctx n₁ (x ∷ ns) (l ∷ ls) (just (g ∷ gs)) tm cwf wf cer (lOk ∷ₐ lsOk) sTm ok =
      let subOk = ∧-elim1 (proj₂ (checkArmBinders ctx ((x , l , g) ∷ cenv) ns ls (just gs) tm)) _ ok
          gOk   = ∧-elim2 (proj₂ (checkArmBinders ctx ((x , l , g) ∷ cenv) ns ls (just gs) tm)) _ ok
          ok′ , pr = checkAnfArmBinders ctx (suc n₁) ns ls (just gs) tm
                       cwf (inj₂ lOk ∷ₐ wf) (cenvRel-pushBoth x l g cer) lsOk sTm subOk
          gOk′  = pathsRel-grade g x (renHit x n₁ ren) pr gOk
      in ∧-intro ok′ gOk′ , pathsRel-dropBoth x (CEnvRel.cerRen cer) pr

  ----------------------------------------------------------------------
  -- Function-level and program-level `Muro.IR.Check` preservation.
  ----------------------------------------------------------------------

  pushParams-wf : ∀ env ps → EnvLayWf env →
                  allBool (λ p → liveLayOk (proj₁ (proj₂ p))) ps ≡ true →
                  EnvLayWf (pushParams env ps)
  pushParams-wf _   []               wf _  = wf
  pushParams-wf env ((x , l , g) ∷ ps) wf ok =
    pushParams-wf ((x , l , g) ∷ env) ps
      (inj₂ (∧-elim1 (liveLayOk l) _ ok) ∷ₐ wf)
      (∧-elim2 (liveLayOk l) _ ok)

  paramsLive-anfParams : ∀ ren n ps →
                         allBool (λ p → liveLayOk (proj₁ (proj₂ p)))
                                 (proj₁ (proj₂ (anfParams ren n ps)))
                         ≡ allBool (λ p → liveLayOk (proj₁ (proj₂ p))) ps
  paramsLive-anfParams _   _ []                 = refl
  paramsLive-anfParams ren n ((x , l , g) ∷ ps) =
    cong (liveLayOk l ∧_) (paramsLive-anfParams ((x , n) ∷ ren) (suc n) ps)

  memStr-anfParams-above : ∀ {k n} ren ps →
                           k < n →
                           memStr (aName k) (map proj₁ (proj₁ (proj₂ (anfParams ren n ps)))) ≡ false
  memStr-anfParams-above _   []                 _   = refl
  memStr-anfParams-above {k} {n} ren ((x , _ , _) ∷ ps) k<n with aName k ≟ aName n
  ... | yes eq = ⊥-elim (<⇒≢ k<n (aName-inj eq))
  ... | no  _  = memStr-anfParams-above ((x , n) ∷ ren) ps (m≤n⇒m≤1+n k<n)

  noDup-anfParams : ∀ ren n ps →
                    noDupStrings (map proj₁ (proj₁ (proj₂ (anfParams ren n ps)))) ≡ true
  noDup-anfParams _   _ []                 = refl
  noDup-anfParams ren n ((x , _ , _) ∷ ps) =
    let eqMem = memStr-anfParams-above ((x , n) ∷ ren) ps (n<1+n n)
    in ∧-intro (cong not eqMem) (noDup-anfParams ((x , n) ∷ ren) (suc n) ps)

  paramsWf-anfParams : ∀ ren n ps → paramsWf ps ≡ true →
                       paramsWf (proj₁ (proj₂ (anfParams ren n ps))) ≡ true
  paramsWf-anfParams ren n ps ok =
    let liveOk = ∧-elim1 (allBool (λ p → liveLayOk (proj₁ (proj₂ p))) ps) _ ok
    in ∧-intro (trans (paramsLive-anfParams ren n ps) liveOk)
               (noDup-anfParams ren n ps)

  not-true⇒false : ∀ b → not b ≡ true → b ≡ false
  not-true⇒false false _  = refl
  not-true⇒false true  ()

  anfParams-renOther : ∀ x ren n ps →
                       memStr x (map proj₁ ps) ≡ false →
                       renVar (proj₁ (anfParams ren n ps)) x ≡ renVar ren x
  anfParams-renOther _ _   _ []                 _  = refl
  anfParams-renOther x ren n ((y , _ , _) ∷ ps) eq with x ≟ y | eq
  ... | yes _  | ()
  ... | no x≢y | eqRest =
    trans (anfParams-renOther x ((y , n) ∷ ren) (suc n) ps eqRest)
          (skip x y x≢y)
    where
    skip : ∀ a b → a ≢ b → renVar ((b , n) ∷ ren) a ≡ renVar ren a
    skip a b neq with a ≟ b
    ... | yes a≡b = ⊥-elim (neq a≡b)
    ... | no  _   = refl

  paramsGradeOk-anfParams : ∀ {paths′ paths} ren n ps →
                            noDupStrings (map proj₁ ps) ≡ true →
                            PathsRel (proj₁ (anfParams ren n ps)) paths′ paths →
                            paramsGradeOk ps paths ≡ true →
                            paramsGradeOk (proj₁ (proj₂ (anfParams ren n ps))) paths′ ≡ true
  paramsGradeOk-anfParams = go
    where
    go : ∀ {p′ p} rn m xs →
         noDupStrings (map proj₁ xs) ≡ true →
         PathsRel (proj₁ (anfParams rn m xs)) p′ p →
         paramsGradeOk xs p ≡ true →
         paramsGradeOk (proj₁ (proj₂ (anfParams rn m xs))) p′ ≡ true
    go _  _ []                 _  _  _  = refl
    go {p′} {p} rn m ((x , _ , g) ∷ xs) nd pr pg =
      let nmOk  = not-true⇒false (memStr x (map proj₁ xs)) (∧-elim1 (not (memStr x (map proj₁ xs))) _ nd)
          ndXs  = ∧-elim2 (not (memStr x (map proj₁ xs))) _ nd
          g₁    = ∧-elim1 (pathGradeOk g x p) _ pg
          gRest = ∧-elim2 (pathGradeOk g x p) _ pg
          eqRen = trans (anfParams-renOther x ((x , m) ∷ rn) (suc m) xs nmOk)
                        (renHit x m rn)
          g₁′   = pathsRel-grade g x eqRen pr g₁
      in ∧-intro g₁′ (go ((x , m) ∷ rn) (suc m) xs ndXs pr gRest)

  checkFun-anfTyped : ∀ book prog f →
                      CtxWf (mkCtx prog book) →
                      anfReuseSafeFun (mkCtx prog book) f ≡ true →
                      checkFun (mkCtx prog book) f ≡ true →
                      checkFun (mkCtx (anfTypedProg book prog) book)
                               (anfTypedFun (mkCtx prog book) f) ≡ true
  checkFun-anfTyped book prog (fn name exp ps ret body) cwf safe ok =
    let ctx            = mkCtx prog book
        ctx′           = mkCtx (anfTypedProg book prog) book
        env₀           = paramsToEnv ps
        paths , bok    = checkTm ctx env₀ body
        pWf            = ∧-elim1 (paramsWf ps) _ ok
        r1             = ∧-elim2 (paramsWf ps) _ ok
        retLive        = ∧-elim1 (liveLayOk ret) _ r1
        r2             = ∧-elim2 (liveLayOk ret) _ r1
        bok≡           = ∧-elim1 bok _ r2
        r3             = ∧-elim2 bok _ r2
        pgOk           = ∧-elim1 (paramsGradeOk ps paths) _ r3
        retAg          = ∧-elim2 (paramsGradeOk ps paths) _ r3
        ren , ps′ , n₀ = anfParams [] 0 ps
        env₀′          = paramsToEnv ps′
        body′          = proj₁ (anfT ctx env₀′ ren n₀ body)
        livePs         = ∧-elim1 (allBool (λ p → liveLayOk (proj₁ (proj₂ p))) ps) _ pWf
        ndPs           = ∧-elim2 (allBool (λ p → liveLayOk (proj₁ (proj₂ p))) ps) _ pWf
        wf₀            = pushParams-wf [] ps all[] livePs
        cer₀           = cenvRel-anfParams ps cenvRel-empty
        bok₁ , prB     = checkTm-anfT ctx body cwf wf₀ cer₀ safe bok≡
        eqChkCtx       = checkTm-anfCtx book prog env₀′ body′
        bok′           = trans (cong proj₂ eqChkCtx) bok₁
        prB′           = subst (λ ps₀ → PathsRel ren ps₀ paths) (sym (cong proj₁ eqChkCtx)) prB
        pWf′           = paramsWf-anfParams [] 0 ps pWf
        pgOk′          = paramsGradeOk-anfParams [] 0 ps ndPs prB′ pgOk
        eqLay          = trans (inferLay-anfCtx book prog env₀′ body′)
                               (inferLay-anfT ctx body cwf wf₀ cer₀ bok≡)
        retAg′         = subst (λ l → layoutAgree l ret ≡ true) (sym eqLay) retAg
    in ∧-intro pWf′ (∧-intro retLive (∧-intro bok′ (∧-intro pgOk′ retAg′)))

-- Program-level `Muro.IR.Check` preservation across layout- and
-- grade-aware ANF (`anfTypedProg`).
checkProg-anfTyped : ∀ (book : Maybe DataBook) (prog : List Fun) →
                     checkProg book prog ≡ true →
                     anfReuseSafeProg book prog ≡ true →
                     checkProg book (anfTypedProg book prog) ≡ true
checkProg-anfTyped book prog okP safeP =
  let cwf   = checkProg⇒ctxWf book prog okP
      bWf   = ∧-elim1 (bookWf book) _ okP
      fsOk  = ∧-elim2 (bookWf book) _ okP
  in ∧-intro bWf (go prog fsOk safeP cwf)
  where
  ctx  = mkCtx prog book
  ctx′ = mkCtx (anfTypedProg book prog) book

  go : ∀ fs →
       allBool (checkFun ctx) fs ≡ true →
       allBool (anfReuseSafeFun ctx) fs ≡ true →
       CtxWf ctx →
       allBool (checkFun ctx′) (map (anfTypedFun ctx) fs) ≡ true
  go []       _    _     _   = refl
  go (f ∷ fs) okFs safeF cwf =
    ∧-intro (checkFun-anfTyped book prog f cwf
               (∧-elim1 (anfReuseSafeFun ctx f) _ safeF)
               (∧-elim1 (checkFun ctx f) _ okFs))
            (go fs
               (∧-elim2 (checkFun ctx f) _ okFs)
               (∧-elim2 (anfReuseSafeFun ctx f) _ safeF)
               cwf)

-- Corollary: every program whose `reuseG` sites all carry `Data`
-- layouts (`allReuseDataProg book prog ≡ true`) preserves `checkProg`
-- across `anfTypedProg` without inspecting inner Let/Match structure.
checkProg-anfTyped-dataReuse : ∀ (book : Maybe DataBook) (prog : List Fun) →
                               checkProg book prog ≡ true →
                               allReuseDataProg book prog ≡ true →
                               checkProg book (anfTypedProg book prog) ≡ true
checkProg-anfTyped-dataReuse book prog okP okD =
  checkProg-anfTyped book prog okP (allReuseData⇒anfReuseSafe book prog okD)

------------------------------------------------------------------------
-- Closed sharpness counterexamples showing that `noFloatedRestricted`
-- (which rejects local `linearG`/`affineG` `Let`, `Letp`, and
-- non-atomic `Match` scrutinees) is necessary on non-`Data` `reuseG`
-- sites for local restricted `Let` and non-atomic `Match`.
------------------------------------------------------------------------

-- 1. Floating a local restricted (`affineG`) `Let` binder out of the
--    RHS of a non-`Data` (`opaqueL`) `reuseG` binding turns a bound
--    local variable into a free restricted variable captured by the
--    `reuseG` binding, so `checkProg` flips from `true` to `false`.
ex-floated-let-nondata-prog : List Fun
ex-floated-let-nondata-prog =
  fn "f" true [] opaqueL
    (Let "r" opaqueL reuseG
      (Let "y" natL affineG Ze (Var "y"))
      (Var "r"))
  ∷ []

ex-anfTyped-floated-let-in-nondata-reuse :
  (checkProg nothing ex-floated-let-nondata-prog ≡ true) ×
  (anfReuseSafeProg nothing ex-floated-let-nondata-prog ≡ false) ×
  (checkProg nothing (anfTypedProg nothing ex-floated-let-nondata-prog) ≡ false)
ex-anfTyped-floated-let-in-nondata-reuse = refl , refl , refl

-- 2. Floating a non-atomic `Match` scrutinee (`Su Ze`) out of the RHS
--    of a non-`Data` (`opaqueL`) `reuseG` binding introduces a fresh
--    `affineG` scrutinee temporary (`%0`) above the `reuseG` binding,
--    which is then free inside `Match (Var "%0") …`, flipping
--    `checkProg` from `true` to `false`.
ex-floated-scrut-nondata-prog : List Fun
ex-floated-scrut-nondata-prog =
  fn "g" true [] opaqueL
    (Let "r" opaqueL reuseG
      (Match (Su Ze)
        ( arm "zero" []         Ze
        ∷ arm "suc"  ("k" ∷ []) (Var "k")
        ∷ [] ))
      (Var "r"))
  ∷ []

ex-anfTyped-floated-scrut-in-nondata-reuse :
  (checkProg nothing ex-floated-scrut-nondata-prog ≡ true) ×
  (anfReuseSafeProg nothing ex-floated-scrut-nondata-prog ≡ false) ×
  (checkProg nothing (anfTypedProg nothing ex-floated-scrut-nondata-prog) ≡ false)
ex-anfTyped-floated-scrut-in-nondata-reuse = refl , refl , refl


