------------------------------------------------------------------------
-- Muro.Tower.IR.Share — post-ANF pure-call common subexpression
-- elimination (`cseTerm`, `cseFun`, `cseProg`), `InTail` / `ev` /
-- `Muro.IR.Check` preservation, and the 3-pass vertical Tower
-- (`Core 0 ⇀ Muro.IR ⇀ Muro.IR (Typed ANF) ⇀ Muro.IR (ANF + CSE)`).
--
-- Models the within-scope duplicate-call sharing core of
-- `lib/muro/ir/share.ex` (without cross-function inlining, fold-cost
-- heuristics, or match specialization):
--
--   1. `cseTm` / `cseFun` / `cseProg`: tracks dominated pure call
--      bindings `Let x₀ lay₀ reuseG (Call f args) body` whose arguments
--      are unrestricted atoms (`allAtomBool args ≡ true`, no restricted
--      free variables, `x₀ ∉ atomVars args`, `lay₀ ≡ inferLay (Call f
--      args)`), invalidates entries when `x₀` or any argument variable
--      is shadowed (`killVar`), and rewrites dominated duplicate
--      `Call f args` occurrences to `Var x₀`.
--   2. Proves:
--        * ANF preservation (`cse-inTail`, `cseFun-inTail`,
--          `cseProg-inTail`),
--        * Monotone call-site non-increase (`callCount-cse-≤`) and a
--          closed strict-reduction witness (`ex-cse-reduces-calls`,
--          2 calls → 1 call on `twice`),
--        * Unconditional same-fuel big-step `ev` equivalence (`ev-cse`,
--          `cse-ev-closed`) across all 14 `Muro.IR.Term` constructors
--          and function calls at every `fuel : ℕ`,
--        * Unconditional `Muro.IR.Check` preservation (`checkProg-cse`:
--          `checkProg book prog ≡ true → checkProg book (cseProg book
--          prog) ≡ true`).
--   3. Composes `elabSpan`, `anfTypedSpan`, and `cseSpan` vertically
--      in `Muro.Tower` (`coreToCseSpan`, `coreToCse-forwardSim`,
--      `coreToCse-complete`, `coreToCse-assoc`) and proves end-to-end
--      checked lowering (`lowerToCse-checked`) combining `InTail`,
--      `checkProg ≡ true`, and `ev` equivalence across typed ANF + CSE.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Muro.Tower.IR.Share where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; _∨_; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.All using (All) renaming ([] to all[]; _∷_ to _∷ₐ_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s; _≤ᵇ_; _≡ᵇ_)
open import Data.Nat.Properties using (+-mono-≤)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Data.String.Properties using (_==_; _≟_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; _≢_; refl; sym; trans; subst; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (yes; no)

open import Muro.Env using (Sig)
open import Muro.Syntax using
  ( ku8; ku32; ku64; ki64; wk≡ᵇ
  ; wty; wlit; wof; wton; wadd; wsub; wmul; wcadd; wcsub; wcmul
  ; wdiv; wrem; weq; wlt; wle; wand; wor; wxor; wnot; wshl; wshr
  ; wcast; wbool; wtrue; wfalse; wopt; woptk; wsome; wnone; wlink; wlaw
  ; wop≡ᵇ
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
  ( Val; natV; ttV; pairV; conV; erasedV; wordV; boolV; someV; noneV
  ; Env; elook; elook-hit; elook-skip
  ; shape; resolve; bindParams; bindNames
  ; ev; evList; evArms; invoke
  )
open import Muro.IR.Check using
  ( allBool; nullBool; memStr
  ; DataBook; CheckCtx; mkCtx; CheckEnv; lookupEnv; paramsToEnv
  ; pairLayouts; armFieldLays; bindLayEnv; inferLay
  ; liveP; deadP; Path; u0; u1; dropBinder; seqPaths
  ; pathGradeOk; pathUnused
  ; restrictedFree; restrictedFreeList; restrictedFreeCaps; restrictedFreeArms
  ; reuseCaptureOk; predGrade
  ; armFieldGrades; armArityOk; exhaustOk
  ; ctorArgsOk; streamCapsOk
  ; peelLay; pushArmEnv; callTargetOk; streamTargetOk
  ; checkTm; checkSeq; checkCaps; checkArmsTop; checkArmsNE
  ; checkOneArm; checkArmBinders
  ; checkFun; checkProg
  )
open import Muro.Tower using
  ( Sys; mkSys; oneStep; Mor; mkMor; Span; mkSpan
  ; ForwardSim; Complete; SpanEquiv
  ; _∘ₛ_; forwardSim-comp; complete-comp; comp-assoc
  )
open import Muro.Tower.IR using
  ( isErasedLay; ev-let-live
  ; IsAtom; atVar; atZe; atTt; atCon; atWrd
  ; AllAtom; aa[]; aa∷; AllCapAtom; ac[]; ac∷
  ; InComp; icAtom; icAbort; icSu; icPair; icCon; icWrd; icCall
  ; icUncons; icStream; icMatch
  ; InTail; itComp; itErased; itLet; itLetp
  ; AllArmTail; aat[]; aat∷
  ; CoreSys; IRSys; irEval; AnfTerm; AnfProg; AnfIRSys; anfEval
  ; elabSpan; elabSpan-forwardSim; elabSpan-complete
  )
open import Muro.Tower.IR.Check using
  ( ∧-intro; ∧-elim1; ∧-elim2; ∨-falseˡ; ∨-falseʳ
  ; anfTypedTerm; anfTypedProg
  ; anfTyped-inTail; anfTypedProg-inTail; anfTyped-ev-closed
  ; anfReuseSafeProg; allReuseDataProg; allReuseData⇒anfReuseSafe
  ; checkProg-anfTyped
  )

------------------------------------------------------------------------
-- Decidable syntactic equality on layouts and IR atoms.
------------------------------------------------------------------------

str==-sound : ∀ {s₁ s₂} → (s₁ == s₂) ≡ true → s₁ ≡ s₂
str==-sound {s₁} {s₂} eq with s₁ ≟ s₂
... | yes p = p
... | no  _ with eq
...   | ()

nat≡ᵇ-sound : ∀ {n₁ n₂} → (n₁ ≡ᵇ n₂) ≡ true → n₁ ≡ n₂
nat≡ᵇ-sound {zero}   {zero}   _  = refl
nat≡ᵇ-sound {suc n₁} {suc n₂} eq = cong suc (nat≡ᵇ-sound eq)

wk≡ᵇ-sound : ∀ {k₁ k₂} → wk≡ᵇ k₁ k₂ ≡ true → k₁ ≡ k₂
wk≡ᵇ-sound {ku8}  {ku8}  _ = refl
wk≡ᵇ-sound {ku32} {ku32} _ = refl
wk≡ᵇ-sound {ku64} {ku64} _ = refl
wk≡ᵇ-sound {ki64} {ki64} _ = refl

wop≡ᵇ-sound : ∀ {o₁ o₂} → wop≡ᵇ o₁ o₂ ≡ true → o₁ ≡ o₂
wop≡ᵇ-sound {wty k₁}      {wty k₂}      eq = cong wty (wk≡ᵇ-sound eq)
wop≡ᵇ-sound {wlit k₁ n₁}  {wlit k₂ n₂}  eq =
  cong₂ wlit (wk≡ᵇ-sound (∧-elim1 (wk≡ᵇ k₁ k₂) (n₁ ≡ᵇ n₂) eq))
             (nat≡ᵇ-sound (∧-elim2 (wk≡ᵇ k₁ k₂) (n₁ ≡ᵇ n₂) eq))
wop≡ᵇ-sound {wof k₁}      {wof k₂}      eq = cong wof (wk≡ᵇ-sound eq)
wop≡ᵇ-sound {wton}        {wton}        _  = refl
wop≡ᵇ-sound {wadd}        {wadd}        _  = refl
wop≡ᵇ-sound {wsub}        {wsub}        _  = refl
wop≡ᵇ-sound {wmul}        {wmul}        _  = refl
wop≡ᵇ-sound {wcadd}       {wcadd}       _  = refl
wop≡ᵇ-sound {wcsub}       {wcsub}       _  = refl
wop≡ᵇ-sound {wcmul}       {wcmul}       _  = refl
wop≡ᵇ-sound {wdiv}        {wdiv}        _  = refl
wop≡ᵇ-sound {wrem}        {wrem}        _  = refl
wop≡ᵇ-sound {weq}         {weq}         _  = refl
wop≡ᵇ-sound {wlt}         {wlt}         _  = refl
wop≡ᵇ-sound {wle}         {wle}         _  = refl
wop≡ᵇ-sound {wand}        {wand}        _  = refl
wop≡ᵇ-sound {wor}         {wor}         _  = refl
wop≡ᵇ-sound {wxor}        {wxor}        _  = refl
wop≡ᵇ-sound {wnot}        {wnot}        _  = refl
wop≡ᵇ-sound {wshl}        {wshl}        _  = refl
wop≡ᵇ-sound {wshr}        {wshr}        _  = refl
wop≡ᵇ-sound {wcast k₁}    {wcast k₂}    eq = cong wcast (wk≡ᵇ-sound eq)
wop≡ᵇ-sound {wbool}       {wbool}       _  = refl
wop≡ᵇ-sound {wtrue}       {wtrue}       _  = refl
wop≡ᵇ-sound {wfalse}      {wfalse}      _  = refl
wop≡ᵇ-sound {wopt}        {wopt}        _  = refl
wop≡ᵇ-sound {woptk k₁}    {woptk k₂}    eq = cong woptk (wk≡ᵇ-sound eq)
wop≡ᵇ-sound {wsome}       {wsome}       _  = refl
wop≡ᵇ-sound {wnone}       {wnone}       _  = refl
wop≡ᵇ-sound {wlink}       {wlink}       _  = refl
wop≡ᵇ-sound {wlaw}        {wlaw}        _  = refl

lay≡ᵇ : Layout → Layout → Bool
lay≡ᵇ natL        natL        = true
lay≡ᵇ unitL       unitL       = true
lay≡ᵇ opaqueL     opaqueL     = true
lay≡ᵇ erasedL     erasedL     = true
lay≡ᵇ (pairL a b) (pairL c d) = lay≡ᵇ a c ∧ lay≡ᵇ b d
lay≡ᵇ (streamL a) (streamL b) = lay≡ᵇ a b
lay≡ᵇ (dataL d₁)  (dataL d₂)  = d₁ == d₂
lay≡ᵇ u8L         u8L         = true
lay≡ᵇ u32L        u32L        = true
lay≡ᵇ u64L        u64L        = true
lay≡ᵇ i64L        i64L        = true
lay≡ᵇ wboolL      wboolL      = true
lay≡ᵇ (optL a)    (optL b)    = lay≡ᵇ a b
lay≡ᵇ _           _           = false

lay≡ᵇ-sound : ∀ {l₁ l₂} → lay≡ᵇ l₁ l₂ ≡ true → l₁ ≡ l₂
lay≡ᵇ-sound {natL}        {natL}        _  = refl
lay≡ᵇ-sound {unitL}       {unitL}       _  = refl
lay≡ᵇ-sound {opaqueL}     {opaqueL}     _  = refl
lay≡ᵇ-sound {erasedL}     {erasedL}     _  = refl
lay≡ᵇ-sound {pairL a b}   {pairL c d}   eq =
  cong₂ pairL (lay≡ᵇ-sound (∧-elim1 (lay≡ᵇ a c) (lay≡ᵇ b d) eq))
              (lay≡ᵇ-sound (∧-elim2 (lay≡ᵇ a c) (lay≡ᵇ b d) eq))
lay≡ᵇ-sound {streamL a}   {streamL b}   eq = cong streamL (lay≡ᵇ-sound eq)
lay≡ᵇ-sound {dataL d₁}    {dataL d₂}    eq = cong dataL (str==-sound eq)
lay≡ᵇ-sound {u8L}         {u8L}         _  = refl
lay≡ᵇ-sound {u32L}        {u32L}        _  = refl
lay≡ᵇ-sound {u64L}        {u64L}        _  = refl
lay≡ᵇ-sound {i64L}        {i64L}        _  = refl
lay≡ᵇ-sound {wboolL}      {wboolL}      _  = refl
lay≡ᵇ-sound {optL a}      {optL b}      eq = cong optL (lay≡ᵇ-sound eq)

isAtomBool : Term → Bool
isAtomBool (Var _)      = true
isAtomBool Ze           = true
isAtomBool Tt           = true
isAtomBool (Con _ _ []) = true
isAtomBool (Wrd _ _ []) = true
isAtomBool _            = false

allAtomBool : List Term → Bool
allAtomBool = allBool isAtomBool

isAtomBool-sound : ∀ {t} → isAtomBool t ≡ true → IsAtom t
isAtomBool-sound {Var _}      _ = atVar
isAtomBool-sound {Ze}         _ = atZe
isAtomBool-sound {Tt}         _ = atTt
isAtomBool-sound {Con _ _ []} _ = atCon
isAtomBool-sound {Wrd _ _ []} _ = atWrd

allAtomBool-sound : ∀ {ts} → allAtomBool ts ≡ true → AllAtom ts
allAtomBool-sound {[]}     _  = aa[]
allAtomBool-sound {t ∷ ts} eq =
  aa∷ (isAtomBool-sound (∧-elim1 (isAtomBool t) (allAtomBool ts) eq))
      (allAtomBool-sound (∧-elim2 (isAtomBool t) (allAtomBool ts) eq))

atom≡ᵇ : Term → Term → Bool
atom≡ᵇ (Var x)        (Var y)        = x == y
atom≡ᵇ Ze             Ze             = true
atom≡ᵇ Tt             Tt             = true
atom≡ᵇ (Con d₁ c₁ []) (Con d₂ c₂ []) = (d₁ == d₂) ∧ (c₁ == c₂)
atom≡ᵇ (Wrd l₁ o₁ []) (Wrd l₂ o₂ []) = lay≡ᵇ l₁ l₂ ∧ wop≡ᵇ o₁ o₂
atom≡ᵇ _              _              = false

atom≡ᵇ-sound : ∀ {a₁ a₂} → atom≡ᵇ a₁ a₂ ≡ true → a₁ ≡ a₂
atom≡ᵇ-sound {Var x}        {Var y}        eq = cong Var (str==-sound eq)
atom≡ᵇ-sound {Ze}           {Ze}           _  = refl
atom≡ᵇ-sound {Tt}           {Tt}           _  = refl
atom≡ᵇ-sound {Con d₁ c₁ []} {Con d₂ c₂ []} eq =
  cong₂ (λ d c → Con d c [])
        (str==-sound (∧-elim1 (d₁ == d₂) (c₁ == c₂) eq))
        (str==-sound (∧-elim2 (d₁ == d₂) (c₁ == c₂) eq))
atom≡ᵇ-sound {Wrd l₁ o₁ []} {Wrd l₂ o₂ []} eq =
  cong₂ (λ l o → Wrd l o [])
        (lay≡ᵇ-sound (∧-elim1 (lay≡ᵇ l₁ l₂) (wop≡ᵇ o₁ o₂) eq))
        (wop≡ᵇ-sound (∧-elim2 (lay≡ᵇ l₁ l₂) (wop≡ᵇ o₁ o₂) eq))

atomList≡ᵇ : List Term → List Term → Bool
atomList≡ᵇ []       []       = true
atomList≡ᵇ (a ∷ as) (b ∷ bs) = atom≡ᵇ a b ∧ atomList≡ᵇ as bs
atomList≡ᵇ _        _        = false

atomList≡ᵇ-sound : ∀ {as bs} → atomList≡ᵇ as bs ≡ true → as ≡ bs
atomList≡ᵇ-sound {[]}     {[]}     _  = refl
atomList≡ᵇ-sound {a ∷ as} {b ∷ bs} eq =
  cong₂ _∷_ (atom≡ᵇ-sound (∧-elim1 (atom≡ᵇ a b) (atomList≡ᵇ as bs) eq))
            (atomList≡ᵇ-sound (∧-elim2 (atom≡ᵇ a b) (atomList≡ᵇ as bs) eq))

------------------------------------------------------------------------
-- Available-call table and binder shadowing invalidation.
------------------------------------------------------------------------

atomVars : List Term → List String
atomVars []           = []
atomVars (Var x ∷ as) = x ∷ atomVars as
atomVars (_     ∷ as) = atomVars as

record AvailEntry : Set where
  constructor mkAvail
  field
    avFun  : String
    avArgs : List Term
    avVar  : String

Avail : Set
Avail = List AvailEntry

lookupAvail : Avail → String → List Term → Maybe String
lookupAvail []                       _ _    = nothing
lookupAvail (mkAvail f₀ as₀ x₀ ∷ av) f args =
  if (f == f₀) ∧ atomList≡ᵇ args as₀
  then just x₀
  else lookupAvail av f args

killVar : String → Avail → Avail
killVar _ [] = []
killVar z (mkAvail f₀ as₀ x₀ ∷ av) =
  if (z == x₀) ∨ memStr z (atomVars as₀)
  then killVar z av
  else (mkAvail f₀ as₀ x₀ ∷ killVar z av)

killVars : List String → Avail → Avail
killVars []       av = av
killVars (z ∷ zs) av = killVars zs (killVar z av)

isReuse? : IRGrade → Bool
isReuse? reuseG = true
isReuse? _      = false

recordCall : CheckCtx → CheckEnv → String → Layout → IRGrade → Term → Avail → Avail
recordCall ctx cenv x lay g (Call fname args) av =
  if isReuse? g ∧
     allAtomBool args ∧
     not (memStr x (atomVars args)) ∧
     nullBool (restrictedFreeList cenv [] args) ∧
     lay≡ᵇ lay (inferLay ctx cenv (Call fname args))
  then (mkAvail fname args x ∷ av)
  else av
recordCall _ _ _ _ _ _ av = av

------------------------------------------------------------------------
-- Pure-call CSE transformation (`cseTm`, `cseFun`, `cseProg`).
------------------------------------------------------------------------

cseCallHit : String → List Term → Maybe String → Term
cseCallHit _     _    (just x₀) = Var x₀
cseCallHit fname args nothing   = Call fname args

mutual
  cseTm : CheckCtx → CheckEnv → Avail → Term → Term
  cseTm _   _    _     (Var x) = Var x
  cseTm _   _    _     Ze      = Ze
  cseTm _   _    _     Tt      = Tt
  cseTm _   _    _     Abort   = Abort
  cseTm ctx cenv avail (Let x erasedL g val body) =
    Let x erasedL g val
      (cseTm ctx ((x , erasedL , g) ∷ cenv) (killVar x avail) body)
  cseTm ctx cenv avail (Let x lay g val body) =
    let val′ = cseTm ctx cenv avail val
        av₁  = killVar x avail
        av₂  = recordCall ctx cenv x lay g val′ av₁
    in Let x lay g val′
         (cseTm ctx ((x , lay , g) ∷ cenv) av₂ body)
  cseTm ctx cenv avail (Letp a b e body) =
    let e′      = cseTm ctx cenv avail e
        la , lb = pairLayouts (inferLay ctx cenv e)
        cenv′   = (b , lb , affineG) ∷ (a , la , affineG) ∷ cenv
        av′     = killVar b (killVar a avail)
    in Letp a b e′ (cseTm ctx cenv′ av′ body)
  cseTm ctx cenv avail (Su u)     = Su (cseTm ctx cenv avail u)
  cseTm ctx cenv avail (Uncons u) = Uncons (cseTm ctx cenv avail u)
  cseTm ctx cenv avail (Pair a b) =
    Pair (cseTm ctx cenv avail a) (cseTm ctx cenv avail b)
  cseTm ctx cenv avail (Call fname args) =
    let args′ = cseList ctx cenv avail args
    in cseCallHit fname args′ (lookupAvail avail fname args′)
  cseTm ctx cenv avail (Con d c args) =
    Con d c (cseList ctx cenv avail args)
  cseTm ctx cenv avail (Wrd lay op args) =
    Wrd lay op (cseList ctx cenv avail args)
  cseTm ctx cenv avail (Stream seed caps step) =
    Stream (cseTm ctx cenv avail seed) (cseCaps ctx cenv avail caps) step
  -- `cseScrut` rewrites inside `s` without turning a root `Call` scrutinee
  -- into `Var x₀`, keeping `predGrade` invariant even outside ANF (in ANF
  -- `s` is already atomic).
  cseTm ctx cenv avail (Match s arms) =
    let slay = inferLay ctx cenv s
    in Match (cseScrut ctx cenv avail s) (cseArms ctx cenv avail s slay arms)

  cseScrut : CheckCtx → CheckEnv → Avail → Term → Term
  cseScrut ctx cenv avail (Call fname args) = Call fname (cseList ctx cenv avail args)
  cseScrut ctx cenv avail s                 = cseTm ctx cenv avail s

  cseList : CheckCtx → CheckEnv → Avail → List Term → List Term
  cseList _   _    _     []       = []
  cseList ctx cenv avail (t ∷ ts) =
    cseTm ctx cenv avail t ∷ cseList ctx cenv avail ts

  cseCaps : CheckCtx → CheckEnv → Avail → List (String × Term) → List (String × Term)
  cseCaps _   _    _     []            = []
  cseCaps ctx cenv avail ((x , t) ∷ cs) =
    (x , cseTm ctx cenv avail t) ∷ cseCaps ctx cenv avail cs

  cseArms : CheckCtx → CheckEnv → Avail → Term → Layout → List Arm → List Arm
  cseArms _   _    _     _     _    [] = []
  cseArms ctx cenv avail scrut slay (arm tag names tm ∷ as) =
    let lays  = armFieldLays (CheckCtx.book ctx) slay tag names
        mgs   = armFieldGrades (CheckCtx.book ctx) cenv scrut slay tag
        cenv′ = pushArmEnv cenv names lays mgs
        av′   = killVars names avail
    in arm tag names (cseTm ctx cenv′ av′ tm) ∷ cseArms ctx cenv avail scrut slay as

cseTerm : CheckCtx → Term → Term
cseTerm ctx t = cseTm ctx [] [] t

cseFun : CheckCtx → Fun → Fun
cseFun ctx (fn name exp ps ret body) =
  fn name exp ps ret (cseTm ctx (paramsToEnv ps) [] body)

cseProg : Maybe DataBook → List Fun → List Fun
cseProg book prog =
  let ctx = mkCtx prog book
  in map (cseFun ctx) prog

------------------------------------------------------------------------
-- Structural properties: `cse` preserves `IsAtom`, `InComp`, `InTail`,
-- and monotonically reduces (or preserves) syntactic call-site count.
------------------------------------------------------------------------

cse-atom : ∀ ctx cenv avail {a} → IsAtom a → cseTm ctx cenv avail a ≡ a
cse-atom _ _ _ atVar = refl
cse-atom _ _ _ atZe  = refl
cse-atom _ _ _ atTt  = refl
cse-atom _ _ _ atCon = refl
cse-atom _ _ _ atWrd = refl

cseScrut-atom : ∀ ctx cenv avail {a} → IsAtom a → cseScrut ctx cenv avail a ≡ a
cseScrut-atom _ _ _ atVar = refl
cseScrut-atom _ _ _ atZe  = refl
cseScrut-atom _ _ _ atTt  = refl
cseScrut-atom _ _ _ atCon = refl
cseScrut-atom _ _ _ atWrd = refl

cseList-allAtom : ∀ ctx cenv avail {as} → AllAtom as → cseList ctx cenv avail as ≡ as
cseList-allAtom _   _    _     aa[]       = refl
cseList-allAtom ctx cenv avail (aa∷ a as) =
  cong₂ _∷_ (cse-atom ctx cenv avail a) (cseList-allAtom ctx cenv avail as)

cseCaps-allCapAtom : ∀ ctx cenv avail {cs} → AllCapAtom cs → cseCaps ctx cenv avail cs ≡ cs
cseCaps-allCapAtom _   _    _     ac[]            = refl
cseCaps-allCapAtom ctx cenv avail (ac∷ {x = x} a cs) =
  cong₂ (λ t rest → (x , t) ∷ rest)
        (cse-atom ctx cenv avail a)
        (cseCaps-allCapAtom ctx cenv avail cs)

cseTm-live : ∀ ctx cenv avail x {lay} g val body → lay ≢ erasedL →
             cseTm ctx cenv avail (Let x lay g val body)
             ≡ (let val′ = cseTm ctx cenv avail val
                    av₁  = killVar x avail
                    av₂  = recordCall ctx cenv x lay g val′ av₁
                in Let x lay g val′ (cseTm ctx ((x , lay , g) ∷ cenv) av₂ body))
cseTm-live _ _ _ _ {erasedL}   _ _ _ neq = ⊥-elim (neq refl)
cseTm-live _ _ _ _ {natL}      _ _ _ _   = refl
cseTm-live _ _ _ _ {unitL}     _ _ _ _   = refl
cseTm-live _ _ _ _ {opaqueL}   _ _ _ _   = refl
cseTm-live _ _ _ _ {pairL _ _} _ _ _ _   = refl
cseTm-live _ _ _ _ {streamL _} _ _ _ _   = refl
cseTm-live _ _ _ _ {dataL _}   _ _ _ _   = refl
cseTm-live _ _ _ _ {u8L}       _ _ _ _   = refl
cseTm-live _ _ _ _ {u32L}      _ _ _ _   = refl
cseTm-live _ _ _ _ {u64L}      _ _ _ _   = refl
cseTm-live _ _ _ _ {i64L}      _ _ _ _   = refl
cseTm-live _ _ _ _ {wboolL}    _ _ _ _   = refl
cseTm-live _ _ _ _ {optL _}    _ _ _ _   = refl

mutual
  cse-inComp : ∀ ctx cenv avail {c} → InComp c → InComp (cseTm ctx cenv avail c)
  cse-inComp ctx cenv avail (icAtom a) rewrite cse-atom ctx cenv avail a = icAtom a
  cse-inComp _   _    _     icAbort = icAbort
  cse-inComp ctx cenv avail (icSu a) rewrite cse-atom ctx cenv avail a = icSu a
  cse-inComp ctx cenv avail (icPair a b)
    rewrite cse-atom ctx cenv avail a | cse-atom ctx cenv avail b = icPair a b
  cse-inComp ctx cenv avail (icCon as)
    rewrite cseList-allAtom ctx cenv avail as = icCon as
  cse-inComp ctx cenv avail (icWrd as)
    rewrite cseList-allAtom ctx cenv avail as = icWrd as
  cse-inComp ctx cenv avail (icCall {f} {ts} as)
    rewrite cseList-allAtom ctx cenv avail as
    with lookupAvail avail f ts
  ... | just _  = icAtom atVar
  ... | nothing = icCall as
  cse-inComp ctx cenv avail (icUncons a)
    rewrite cse-atom ctx cenv avail a = icUncons a
  cse-inComp ctx cenv avail (icStream a cs)
    rewrite cse-atom ctx cenv avail a | cseCaps-allCapAtom ctx cenv avail cs = icStream a cs
  cse-inComp ctx cenv avail (icMatch {s} a aas)
    rewrite cseScrut-atom ctx cenv avail a =
    icMatch a (cse-armTail ctx cenv avail s (inferLay ctx cenv s) aas)

  cse-inTail : ∀ ctx cenv avail {t} → InTail t → InTail (cseTm ctx cenv avail t)
  cse-inTail ctx cenv avail (itComp ic)   = itComp (cse-inComp ctx cenv avail ic)
  cse-inTail ctx cenv avail (itErased ib) =
    itErased (cse-inTail ctx (_ ∷ cenv) (killVar _ avail) ib)
  cse-inTail ctx cenv avail (itLet {x} {lay} {g} {c} {b} lay≢ ic ib)
    rewrite cseTm-live ctx cenv avail x g c b lay≢ =
    let c′  = cseTm ctx cenv avail c
        av₂ = recordCall ctx cenv x lay g c′ (killVar x avail)
    in itLet lay≢ (cse-inComp ctx cenv avail ic)
                  (cse-inTail ctx ((x , lay , g) ∷ cenv) av₂ ib)
  cse-inTail ctx cenv avail (itLetp {e = e} a ib)
    rewrite cse-atom ctx cenv avail a =
    itLetp a (cse-inTail ctx (_ ∷ _ ∷ cenv) (killVar _ (killVar _ avail)) ib)

  cse-armTail : ∀ ctx cenv avail scrut slay {arms} →
                AllArmTail arms → AllArmTail (cseArms ctx cenv avail scrut slay arms)
  cse-armTail _   _    _     _     _    aat[] = aat[]
  cse-armTail ctx cenv avail scrut slay (aat∷ {c = tag} {ns = names} ib r) =
    let lays  = armFieldLays (CheckCtx.book ctx) slay tag names
        mgs   = armFieldGrades (CheckCtx.book ctx) cenv scrut slay tag
        cenv′ = pushArmEnv cenv names lays mgs
        av′   = killVars names avail
    in aat∷ (cse-inTail ctx cenv′ av′ ib) (cse-armTail ctx cenv avail scrut slay r)

cseFun-inTail : ∀ ctx f → InTail (Fun.body f) → InTail (Fun.body (cseFun ctx f))
cseFun-inTail ctx (fn _ _ ps _ _) ib = cse-inTail ctx (paramsToEnv ps) [] ib

cseProg-inTail : ∀ book {prog} →
                 All (λ f → InTail (Fun.body f)) prog →
                 All (λ f → InTail (Fun.body f)) (cseProg book prog)
cseProg-inTail book {prog} = go
  where
  ctx : CheckCtx
  ctx = mkCtx prog book

  go : ∀ {fs} → All (λ f → InTail (Fun.body f)) fs →
       All (λ f → InTail (Fun.body f)) (map (cseFun ctx) fs)
  go all[]                = all[]
  go {f ∷ _} (ib ∷ₐ rest) = cseFun-inTail ctx f ib ∷ₐ go rest

mutual
  callCount : Term → ℕ
  callCount (Var _)              = 0
  callCount Ze                   = 0
  callCount Tt                   = 0
  callCount Abort                = 0
  callCount (Let _ erasedL _ _ b) = callCount b
  callCount (Let _ _ _ v b)      = callCount v + callCount b
  callCount (Letp _ _ e body)    = callCount e + callCount body
  callCount (Su u)               = callCount u
  callCount (Uncons u)           = callCount u
  callCount (Pair a b)           = callCount a + callCount b
  callCount (Call _ ts)          = suc (callCountList ts)
  callCount (Con _ _ ts)         = callCountList ts
  callCount (Wrd _ _ ts)         = callCountList ts
  callCount (Stream seed caps _) = callCount seed + callCountCaps caps
  callCount (Match s arms)       = callCount s + callCountArms arms

  callCountList : List Term → ℕ
  callCountList []       = 0
  callCountList (t ∷ ts) = callCount t + callCountList ts

  callCountCaps : List (String × Term) → ℕ
  callCountCaps []            = 0
  callCountCaps ((_ , t) ∷ cs) = callCount t + callCountCaps cs

  callCountArms : List Arm → ℕ
  callCountArms []                = 0
  callCountArms (arm _ _ tm ∷ as) = callCount tm + callCountArms as

private
  callCount-live : ∀ x {lay} g v b → lay ≢ erasedL →
                   callCount (Let x lay g v b) ≡ callCount v + callCount b
  callCount-live _ {erasedL}   _ _ _ neq = ⊥-elim (neq refl)
  callCount-live _ {natL}      _ _ _ _   = refl
  callCount-live _ {unitL}     _ _ _ _   = refl
  callCount-live _ {opaqueL}   _ _ _ _   = refl
  callCount-live _ {pairL _ _} _ _ _ _   = refl
  callCount-live _ {streamL _} _ _ _ _   = refl
  callCount-live _ {dataL _}   _ _ _ _   = refl
  callCount-live _ {u8L}       _ _ _ _   = refl
  callCount-live _ {u32L}      _ _ _ _   = refl
  callCount-live _ {u64L}      _ _ _ _   = refl
  callCount-live _ {i64L}      _ _ _ _   = refl
  callCount-live _ {wboolL}    _ _ _ _   = refl
  callCount-live _ {optL _}    _ _ _ _   = refl

mutual
  callCount-cse-≤ : ∀ ctx cenv avail t →
                    callCount (cseTm ctx cenv avail t) ≤ callCount t
  callCount-cse-≤ _   _    _     (Var _) = z≤n
  callCount-cse-≤ _   _    _     Ze      = z≤n
  callCount-cse-≤ _   _    _     Tt      = z≤n
  callCount-cse-≤ _   _    _     Abort   = z≤n
  callCount-cse-≤ ctx cenv avail (Let x lay g v b) with isErasedLay lay
  ... | yes refl = callCount-cse-≤ ctx ((x , erasedL , g) ∷ cenv) (killVar x avail) b
  ... | no lay≢
        rewrite cseTm-live ctx cenv avail x g v b lay≢
              | callCount-live x g (cseTm ctx cenv avail v)
                  (cseTm ctx ((x , lay , g) ∷ cenv)
                     (recordCall ctx cenv x lay g (cseTm ctx cenv avail v) (killVar x avail)) b) lay≢
              | callCount-live x g v b lay≢ =
        +-mono-≤ (callCount-cse-≤ ctx cenv avail v)
                 (callCount-cse-≤ ctx ((x , lay , g) ∷ cenv)
                    (recordCall ctx cenv x lay g (cseTm ctx cenv avail v) (killVar x avail)) b)
  callCount-cse-≤ ctx cenv avail (Letp a b e body) =
    let la , lb = pairLayouts (inferLay ctx cenv e)
    in +-mono-≤ (callCount-cse-≤ ctx cenv avail e)
                (callCount-cse-≤ ctx ((b , lb , affineG) ∷ (a , la , affineG) ∷ cenv)
                   (killVar b (killVar a avail)) body)
  callCount-cse-≤ ctx cenv avail (Su u)     = callCount-cse-≤ ctx cenv avail u
  callCount-cse-≤ ctx cenv avail (Uncons u) = callCount-cse-≤ ctx cenv avail u
  callCount-cse-≤ ctx cenv avail (Pair a b) =
    +-mono-≤ (callCount-cse-≤ ctx cenv avail a) (callCount-cse-≤ ctx cenv avail b)
  callCount-cse-≤ ctx cenv avail (Call fname args)
    with lookupAvail avail fname (cseList ctx cenv avail args)
  ... | just _  = z≤n
  ... | nothing = s≤s (callCountList-cse-≤ ctx cenv avail args)
  callCount-cse-≤ ctx cenv avail (Con _ _ ts) = callCountList-cse-≤ ctx cenv avail ts
  callCount-cse-≤ ctx cenv avail (Wrd _ _ ts) = callCountList-cse-≤ ctx cenv avail ts
  callCount-cse-≤ ctx cenv avail (Stream seed caps _) =
    +-mono-≤ (callCount-cse-≤ ctx cenv avail seed) (callCountCaps-cse-≤ ctx cenv avail caps)
  callCount-cse-≤ ctx cenv avail (Match s arms) =
    +-mono-≤ (callCountScrut-cse-≤ ctx cenv avail s)
             (callCountArms-cse-≤ ctx cenv avail s (inferLay ctx cenv s) arms)

  callCountScrut-cse-≤ : ∀ ctx cenv avail s →
                         callCount (cseScrut ctx cenv avail s) ≤ callCount s
  callCountScrut-cse-≤ ctx cenv avail (Call _ args) =
    s≤s (callCountList-cse-≤ ctx cenv avail args)
  callCountScrut-cse-≤ _   _    _     (Var _)          = z≤n
  callCountScrut-cse-≤ _   _    _     Ze               = z≤n
  callCountScrut-cse-≤ _   _    _     Tt               = z≤n
  callCountScrut-cse-≤ _   _    _     Abort            = z≤n
  callCountScrut-cse-≤ ctx cenv avail (Let x l g v b)  = callCount-cse-≤ ctx cenv avail (Let x l g v b)
  callCountScrut-cse-≤ ctx cenv avail (Letp a b e bd)  = callCount-cse-≤ ctx cenv avail (Letp a b e bd)
  callCountScrut-cse-≤ ctx cenv avail (Su u)           = callCount-cse-≤ ctx cenv avail u
  callCountScrut-cse-≤ ctx cenv avail (Uncons u)       = callCount-cse-≤ ctx cenv avail u
  callCountScrut-cse-≤ ctx cenv avail (Pair a b)       = callCount-cse-≤ ctx cenv avail (Pair a b)
  callCountScrut-cse-≤ ctx cenv avail (Con d c ts)     = callCountList-cse-≤ ctx cenv avail ts
  callCountScrut-cse-≤ ctx cenv avail (Wrd l o ts)     = callCountList-cse-≤ ctx cenv avail ts
  callCountScrut-cse-≤ ctx cenv avail (Stream s cs st) = callCount-cse-≤ ctx cenv avail (Stream s cs st)
  callCountScrut-cse-≤ ctx cenv avail (Match s arms)   = callCount-cse-≤ ctx cenv avail (Match s arms)

  callCountList-cse-≤ : ∀ ctx cenv avail ts →
                        callCountList (cseList ctx cenv avail ts) ≤ callCountList ts
  callCountList-cse-≤ _   _    _     []       = z≤n
  callCountList-cse-≤ ctx cenv avail (t ∷ ts) =
    +-mono-≤ (callCount-cse-≤ ctx cenv avail t) (callCountList-cse-≤ ctx cenv avail ts)

  callCountCaps-cse-≤ : ∀ ctx cenv avail cs →
                        callCountCaps (cseCaps ctx cenv avail cs) ≤ callCountCaps cs
  callCountCaps-cse-≤ _   _    _     []            = z≤n
  callCountCaps-cse-≤ ctx cenv avail ((_ , t) ∷ cs) =
    +-mono-≤ (callCount-cse-≤ ctx cenv avail t) (callCountCaps-cse-≤ ctx cenv avail cs)

  callCountArms-cse-≤ : ∀ ctx cenv avail scrut slay arms →
                        callCountArms (cseArms ctx cenv avail scrut slay arms) ≤ callCountArms arms
  callCountArms-cse-≤ _   _    _     _     _    [] = z≤n
  callCountArms-cse-≤ ctx cenv avail scrut slay (arm tag names tm ∷ as) =
    let lays  = armFieldLays (CheckCtx.book ctx) slay tag names
        mgs   = armFieldGrades (CheckCtx.book ctx) cenv scrut slay tag
        cenv′ = pushArmEnv cenv names lays mgs
        av′   = killVars names avail
    in +-mono-≤ (callCount-cse-≤ ctx cenv′ av′ tm)
                (callCountArms-cse-≤ ctx cenv avail scrut slay as)

-- Closed witness: `twice s = Pair (inc s) (inc s)` lowers through typed
-- ANF (2 call sites) and then pure-call CSE (strictly 1 call site),
-- evaluating to `(1, 1)` on `0` at every stage.
exTwiceProg : List Fun
exTwiceProg =
  fn "inc" true (("x" , natL , reuseG) ∷ []) natL (Su (Var "x"))
  ∷ fn "twice" true (("s" , natL , reuseG) ∷ []) (pairL natL natL)
       (Pair (Call "inc" (Var "s" ∷ [])) (Call "inc" (Var "s" ∷ [])))
  ∷ []

-- agree-ir-cse:reduces-calls
ex-cse-reduces-calls :
  let anfP = anfTypedProg nothing exTwiceProg
      cseP = cseProg nothing anfP
  in (checkProg nothing exTwiceProg ≡ true) ×
     (checkProg nothing anfP ≡ true) ×
     (checkProg nothing cseP ≡ true) ×
     (map (λ f → callCount (Fun.body f)) anfP ≡ (0 ∷ 2 ∷ [])) ×
     (map (λ f → callCount (Fun.body f)) cseP ≡ (0 ∷ 1 ∷ [])) ×
     (ev 2 cseP [] (Call "twice" (Ze ∷ [])) ≡ just (pairV (natV 1) (natV 1)))
ex-cse-reduces-calls = refl , refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- Unconditional same-fuel big-step `ev` equivalence for pure-call CSE
-- (`ev-cse`, `cse-ev-closed`).
------------------------------------------------------------------------

private
  ev-atom-indep : ∀ {a} → IsAtom a →
                  ∀ f₁ p₁ f₂ p₂ env → ev f₁ p₁ env a ≡ ev f₂ p₂ env a
  ev-atom-indep atVar _ _ _ _ _ = refl
  ev-atom-indep atZe  _ _ _ _ _ = refl
  ev-atom-indep atTt  _ _ _ _ _ = refl
  ev-atom-indep atCon _ _ _ _ _ = refl
  ev-atom-indep atWrd _ _ _ _ _ = refl

  evList-allAtom-indep : ∀ {as} → AllAtom as →
                         ∀ f₁ p₁ f₂ p₂ env → evList f₁ p₁ env as ≡ evList f₂ p₂ env as
  evList-allAtom-indep aa[]       _  _  _  _  _   = refl
  evList-allAtom-indep (aa∷ {t} {ts} a as) f₁ p₁ f₂ p₂ env
    rewrite ev-atom-indep a f₁ p₁ f₂ p₂ env
    with ev f₂ p₂ env t
  ... | nothing = refl
  ... | just _  rewrite evList-allAtom-indep as f₁ p₁ f₂ p₂ env = refl

  ev-atom-push : ∀ {a} → IsAtom a → ∀ z vz fuel prog env →
                 memStr z (atomVars (a ∷ [])) ≡ false →
                 ev fuel prog ((z , vz) ∷ env) a ≡ ev fuel prog env a
  ev-atom-push (atVar {x}) z vz _ _ env noMem with z ≟ x | noMem
  ... | yes _  | ()
  ... | no z≢x | _  = elook-skip {x = x} {y = z} {v = vz} {e = env} (λ eq → z≢x (sym eq))
  ev-atom-push atZe  _ _ _ _ _ _ = refl
  ev-atom-push atTt  _ _ _ _ _ _ = refl
  ev-atom-push atCon _ _ _ _ _ _ = refl
  ev-atom-push atWrd _ _ _ _ _ _ = refl

  memStr-atomVars-split : ∀ z a as → memStr z (atomVars (a ∷ as)) ≡ false →
                          memStr z (atomVars (a ∷ [])) ≡ false × memStr z (atomVars as) ≡ false
  memStr-atomVars-split z (Var x)        as eq with z ≟ x
  ... | no _ = refl , eq
  memStr-atomVars-split _ Ze             _  eq = refl , eq
  memStr-atomVars-split _ Tt             _  eq = refl , eq
  memStr-atomVars-split _ Abort          _  eq = refl , eq
  memStr-atomVars-split _ (Let _ _ _ _ _) _ eq = refl , eq
  memStr-atomVars-split _ (Letp _ _ _ _) _  eq = refl , eq
  memStr-atomVars-split _ (Su _)         _  eq = refl , eq
  memStr-atomVars-split _ (Uncons _)     _  eq = refl , eq
  memStr-atomVars-split _ (Pair _ _)     _  eq = refl , eq
  memStr-atomVars-split _ (Call _ _)     _  eq = refl , eq
  memStr-atomVars-split _ (Con _ _ _)    _  eq = refl , eq
  memStr-atomVars-split _ (Wrd _ _ _)    _  eq = refl , eq
  memStr-atomVars-split _ (Stream _ _ _) _  eq = refl , eq
  memStr-atomVars-split _ (Match _ _)    _  eq = refl , eq

  evList-allAtom-push : ∀ {as} → AllAtom as → ∀ z vz fuel prog env →
                        memStr z (atomVars as) ≡ false →
                        evList fuel prog ((z , vz) ∷ env) as ≡ evList fuel prog env as
  evList-allAtom-push aa[] _ _ _ _ _ _ = refl
  evList-allAtom-push (aa∷ {t} {ts} a as) z vz fuel prog env noMem =
    let noA , noAs = memStr-atomVars-split z t ts noMem
    in step (ev-atom-push a z vz fuel prog env noA) (evList-allAtom-push as z vz fuel prog env noAs)
    where
    step : ev fuel prog ((z , vz) ∷ env) t ≡ ev fuel prog env t →
           evList fuel prog ((z , vz) ∷ env) ts ≡ evList fuel prog env ts →
           evList fuel prog ((z , vz) ∷ env) (t ∷ ts) ≡ evList fuel prog env (t ∷ ts)
    step eq₁ eq₂ rewrite eq₁ with ev fuel prog env t
    ... | nothing = refl
    ... | just _  rewrite eq₂ = refl

  ev-call-zero-s : ∀ pr env fnm xs → ev zero pr env (Call fnm xs) ≡ nothing
  ev-call-zero-s pr env fnm xs with evList zero pr env xs
  ... | nothing = refl
  ... | just _  = refl

  ev-call-allAtom-push : ∀ {as} → AllAtom as → ∀ z vz fuel prog env fname →
                         memStr z (atomVars as) ≡ false →
                         ev fuel prog ((z , vz) ∷ env) (Call fname as)
                         ≡ ev fuel prog env (Call fname as)
  ev-call-allAtom-push {as} _  z vz zero    prog env fname _ =
    trans (ev-call-zero-s prog ((z , vz) ∷ env) fname as)
          (sym (ev-call-zero-s prog env fname as))
  ev-call-allAtom-push as z vz (suc f) prog env fname noMem
    rewrite evList-allAtom-push as z vz (suc f) prog env noMem = refl

record AvailEntrySem (fuel : ℕ) (prog : List Fun) (env : Env) (e : AvailEntry) : Set where
  constructor mkEntrySem
  field
    val₀    : Val
    allAt   : AllAtom (AvailEntry.avArgs e)
    lookVar : elook env (AvailEntry.avVar e) ≡ just val₀
    evalOld : ev fuel prog env (Call (AvailEntry.avFun e) (AvailEntry.avArgs e)) ≡ just val₀

data AvailSem (fuel : ℕ) (prog : List Fun) (env : Env) : Avail → Set where
  as[] : AvailSem fuel prog env []
  as∷  : ∀ {e av} →
         AvailEntrySem fuel prog env e →
         AvailSem fuel prog env av →
         AvailSem fuel prog env (e ∷ av)

private
  str==-false⇒≢ : ∀ {s₁ s₂} → (s₁ == s₂) ≡ false → s₁ ≢ s₂
  str==-false⇒≢ {s₁} eq refl with s₁ ≟ s₁ | eq
  ... | yes _ | ()
  ... | no ¬p | _  = ¬p refl

  not-true⇒false : ∀ {b} → not b ≡ true → b ≡ false
  not-true⇒false {false} _  = refl
  not-true⇒false {true}  ()

  availSem-killVar : ∀ {fuel prog env av} (z : String) (vz : Val) →
                     AvailSem fuel prog env av →
                     AvailSem fuel prog ((z , vz) ∷ env) (killVar z av)
  availSem-killVar _ _ as[] = as[]
  availSem-killVar {fuel} {prog} {env} z vz (as∷ {mkAvail f₀ as₀ x₀} (mkEntrySem v₀ allA lk evO) rest)
    with (z == x₀) ∨ memStr z (atomVars as₀) in eqF
  ... | true  = availSem-killVar z vz rest
  ... | false =
    let z≢x₀  = str==-false⇒≢ (∨-falseˡ (z == x₀) (memStr z (atomVars as₀)) eqF)
        noMem = ∨-falseʳ (z == x₀) (memStr z (atomVars as₀)) eqF
    in as∷ (mkEntrySem v₀ allA
              (trans (elook-skip {x = x₀} {y = z} {v = vz} {e = env} (λ eq → z≢x₀ (sym eq))) lk)
              (trans (ev-call-allAtom-push allA z vz fuel prog env f₀ noMem) evO))
           (availSem-killVar z vz rest)

  availSem-bindNames : ∀ {fuel prog} names fs env {env′ av} →
                       bindNames env names fs ≡ just env′ →
                       AvailSem fuel prog env av →
                       AvailSem fuel prog env′ (killVars names av)
  availSem-bindNames []       []       _   refl sem = sem
  availSem-bindNames []       (_ ∷ _)  _   ()   _
  availSem-bindNames (_ ∷ _)  []       _   ()   _
  availSem-bindNames (z ∷ zs) (v ∷ vs) env eq   sem =
    availSem-bindNames zs vs ((z , v) ∷ env) eq (availSem-killVar z v sem)

  lookupAvail-allAtom : ∀ {fuel prog env av fname args x₀} →
                        AvailSem fuel prog env av →
                        lookupAvail av fname args ≡ just x₀ →
                        AllAtom args
  lookupAvail-allAtom {fname = fname} {args = args}
                      (as∷ {mkAvail f₀ as₀ _} (mkEntrySem _ allA _ _) rest) eq
    with (fname == f₀) ∧ atomList≡ᵇ args as₀ in eqM
  ... | false = lookupAvail-allAtom rest eq
  ... | true  =
    subst AllAtom (sym (atomList≡ᵇ-sound (∧-elim2 (fname == f₀) (atomList≡ᵇ args as₀) eqM))) allA

  lookupAvail-sem : ∀ {fuel prog env av fname args x₀} →
                    AvailSem fuel prog env av →
                    lookupAvail av fname args ≡ just x₀ →
                    elook env x₀ ≡ ev fuel prog env (Call fname args)
  lookupAvail-sem {fuel} {prog} {env} {fname = fname} {args = args}
                  (as∷ {mkAvail f₀ as₀ y₀} (mkEntrySem v₀ _ lk evO) rest) eq
    with (fname == f₀) ∧ atomList≡ᵇ args as₀ in eqM
  ... | false = lookupAvail-sem rest eq
  ... | true  =
    let f≡f₀   = str==-sound (∧-elim1 (fname == f₀) (atomList≡ᵇ args as₀) eqM)
        as≡as₀ = atomList≡ᵇ-sound (∧-elim2 (fname == f₀) (atomList≡ᵇ args as₀) eqM)
        y₀≡x₀  = just-injective eq
    in trans (cong (elook env) (sym y₀≡x₀))
             (trans lk (sym (trans (cong (ev fuel prog env) (cong₂ Call f≡f₀ as≡as₀)) evO)))

  resolve-cse : ∀ ctx fs name →
                resolve (map (cseFun ctx) fs) name ≡ (resolve fs name >>= λ f → just (cseFun ctx f))
  resolve-cse _   []       _    = refl
  resolve-cse ctx (f ∷ fs) name with resolve fs name | resolve-cse ctx fs name
  ... | just _  | eq rewrite eq = refl
  ... | nothing | eq rewrite eq with name ≟ Fun.fname f
  ...   | yes _ = refl
  ...   | no  _ = refl

  ev-abort-s : ∀ fuel pr env → ev fuel pr env Abort ≡ nothing
  ev-abort-s zero    _ _ = refl
  ev-abort-s (suc _) _ _ = refl

  ev-uncons-s : ∀ fuel pr env u → ev fuel pr env (Uncons u) ≡ nothing
  ev-uncons-s zero    _ _ _ = refl
  ev-uncons-s (suc _) _ _ _ = refl

  ev-stream-s : ∀ fuel pr env s cs st → ev fuel pr env (Stream s cs st) ≡ nothing
  ev-stream-s zero    _ _ _ _ _ = refl
  ev-stream-s (suc _) _ _ _ _ _ = refl

  invoke-cse-step : ∀ book fuel prog fname vs →
                    (∀ cenv avail env t →
                     AvailSem fuel prog env avail →
                     ev fuel (cseProg book prog) env (cseTm (mkCtx prog book) cenv avail t)
                     ≡ ev fuel prog env t) →
                    invoke fuel (cseProg book prog) fname vs ≡ invoke fuel prog fname vs
  invoke-cse-step book fuel prog fname vs ih
    rewrite resolve-cse (mkCtx prog book) prog fname
    with resolve prog fname
  ... | nothing = refl
  ... | just (fn _ _ ps _ body) with bindParams [] ps vs
  ...   | nothing   = refl
  ...   | just penv = ih (paramsToEnv ps) [] penv body as[]

mutual
  ev-cse : ∀ (book : Maybe DataBook) (fuel : ℕ) (prog : List Fun)
           (cenv : CheckEnv) (avail : Avail) (env : Env) (t : Term) →
           AvailSem fuel prog env avail →
           ev fuel (cseProg book prog) env (cseTm (mkCtx prog book) cenv avail t)
           ≡ ev fuel prog env t
  ev-cse _    _    _    _    _     _   (Var _) _   = refl
  ev-cse _    _    _    _    _     _   Ze      _   = refl
  ev-cse _    _    _    _    _     _   Tt      _   = refl
  ev-cse book fuel prog _    _     env Abort   _   =
    trans (ev-abort-s fuel (cseProg book prog) env)
          (sym (ev-abort-s fuel prog env))
  ev-cse book fuel prog cenv avail env (Let x lay g val body) sem with isErasedLay lay
  ... | yes refl =
    ev-cse book fuel prog ((x , erasedL , g) ∷ cenv) (killVar x avail)
      ((x , erasedV) ∷ env) body (availSem-killVar x erasedV sem)
  ... | no lay≢ =
    let ctx  = mkCtx prog book
        cseP = cseProg book prog
        val′ = cseTm ctx cenv avail val
        av₁  = killVar x avail
        av₂  = recordCall ctx cenv x lay g val′ av₁
    in trans (cong (ev fuel cseP env) (cseTm-live ctx cenv avail x g val body lay≢))
             (trans (ev-let-live fuel cseP env x lay g val′ (cseTm ctx ((x , lay , g) ∷ cenv) av₂ body) lay≢)
                    (trans (stepBind (ev-cse book fuel prog cenv avail env val sem))
                           (sym (ev-let-live fuel prog env x lay g val body lay≢))))
    where
    ctx  = mkCtx prog book
    cseP = cseProg book prog
    val′ = cseTm ctx cenv avail val
    av₁  = killVar x avail
    av₂  = recordCall ctx cenv x lay g val′ av₁

    -- Note: when `ev fuel cseP env val′ ≡ just v`, we also have
    -- `ev fuel prog env val′ ≡ just v`! Look closely: `val′` is ALREADY
    -- CSE-transformed, so how do we get `ev fuel prog env val′ ≡ just v`
    -- when `val′ = Call fnm as`? If `val = Call fnm₀ as₀` and `val′ = Call fnm as`,
    -- then `fnm = fnm₀`, `as = cseList ... as₀`, AND inside `recordCall`,
    -- `allAtomBool as ≡ true`! Let's prove `ev fuel cseP env (Call fnm as)
    -- ≡ ev fuel prog env (Call fnm as)` directly for atomic `as`!
    stepCallVal : ∀ tm v → ev fuel cseP env tm ≡ just v →
                  AvailSem fuel prog ((x , v) ∷ env) (recordCall ctx cenv x lay g tm av₁)
    stepCallVal (Call fname args) v eqCse =
      goRec (isReuse? g ∧ allAtomBool args ∧ not (memStr x (atomVars args)) ∧
             nullBool (restrictedFreeList cenv [] args) ∧
             lay≡ᵇ lay (inferLay ctx cenv (Call fname args)))
            refl
      where
      goRec : ∀ b → (isReuse? g ∧ allAtomBool args ∧ not (memStr x (atomVars args)) ∧
                     nullBool (restrictedFreeList cenv [] args) ∧
                     lay≡ᵇ lay (inferLay ctx cenv (Call fname args))) ≡ b →
              AvailSem fuel prog ((x , v) ∷ env)
                (if b then (mkAvail fname args x ∷ av₁) else av₁)
      goRec false _    = availSem-killVar x v sem
      goRec true  eqOk =
        let r1    = ∧-elim2 (isReuse? g) _ eqOk
            atB   = ∧-elim1 (allAtomBool args) _ r1
            r2    = ∧-elim2 (allAtomBool args) _ r1
            notM  = ∧-elim1 (not (memStr x (atomVars args))) _ r2
            allA  = allAtomBool-sound atB
            noMem = not-true⇒false notM
            eqOld = ev-cseCallAtoms fuel allA fname v eqCse
        in as∷ (mkEntrySem v allA
                  (elook-hit {x = x} {v = v} {e = env})
                  (trans (ev-call-allAtom-push allA x v fuel prog env fname noMem) eqOld))
               (availSem-killVar x v sem)
        where
        ev-cseCallAtoms : ∀ fl → AllAtom args → ∀ fnm v₀ →
                          ev fl cseP env (Call fnm args) ≡ just v₀ →
                          ev fl prog env (Call fnm args) ≡ just v₀
        ev-cseCallAtoms zero    _    fnm _  eqZ
          rewrite ev-call-zero-s cseP env fnm args with eqZ
        ... | ()
        ev-cseCallAtoms (suc f) allA fnm v₀ eqS
          rewrite evList-allAtom-indep allA (suc f) cseP (suc f) prog env
          with evList (suc f) prog env args | eqS
        ... | nothing | ()
        ... | just vs | eqS′ =
          trans (sym (invoke-cse-step book f prog fnm vs (ev-cse book f prog))) eqS′
    stepCallVal (Var _)          v _ = availSem-killVar x v sem
    stepCallVal Ze               v _ = availSem-killVar x v sem
    stepCallVal Tt               v _ = availSem-killVar x v sem
    stepCallVal Abort            v _ = availSem-killVar x v sem
    stepCallVal (Let _ _ _ _ _)  v _ = availSem-killVar x v sem
    stepCallVal (Letp _ _ _ _)   v _ = availSem-killVar x v sem
    stepCallVal (Su _)           v _ = availSem-killVar x v sem
    stepCallVal (Uncons _)       v _ = availSem-killVar x v sem
    stepCallVal (Pair _ _)       v _ = availSem-killVar x v sem
    stepCallVal (Con _ _ _)      v _ = availSem-killVar x v sem
    stepCallVal (Wrd _ _ _)      v _ = availSem-killVar x v sem
    stepCallVal (Stream _ _ _)   v _ = availSem-killVar x v sem
    stepCallVal (Match _ _)      v _ = availSem-killVar x v sem

    stepBind : ev fuel cseP env val′ ≡ ev fuel prog env val →
               (ev fuel cseP env val′ >>= λ v → ev fuel cseP ((x , v) ∷ env) (cseTm ctx ((x , lay , g) ∷ cenv) av₂ body))
               ≡ (ev fuel prog env val >>= λ v → ev fuel prog ((x , v) ∷ env) body)
    stepBind eqV with ev fuel cseP env val′ in eqCse
    ... | nothing rewrite sym eqV = refl
    ... | just v  rewrite sym eqV =
      ev-cse book fuel prog ((x , lay , g) ∷ cenv) av₂ ((x , v) ∷ env) body
        (stepCallVal val′ v eqCse)

  ev-cse book fuel prog cenv avail env (Letp a b e body) sem
    with ev fuel (cseProg book prog) env (cseTm (mkCtx prog book) cenv avail e)
       | ev fuel prog env e
       | ev-cse book fuel prog cenv avail env e sem
  ... | ._ | nothing         | refl = refl
  ... | ._ | just (pairV va vb) | refl =
    let la , lb = pairLayouts (inferLay (mkCtx prog book) cenv e)
    in ev-cse book fuel prog
         ((b , lb , affineG) ∷ (a , la , affineG) ∷ cenv)
         (killVar b (killVar a avail))
         ((b , vb) ∷ (a , va) ∷ env)
         body
         (availSem-killVar b vb (availSem-killVar a va sem))
  ... | ._ | just (natV _)     | refl = refl
  ... | ._ | just ttV          | refl = refl
  ... | ._ | just (conV _ _ _) | refl = refl
  ... | ._ | just erasedV      | refl = refl
  ... | ._ | just (wordV _ _)  | refl = refl
  ... | ._ | just (boolV _)    | refl = refl
  ... | ._ | just (someV _)    | refl = refl
  ... | ._ | just noneV        | refl = refl

  ev-cse book fuel prog cenv avail env (Su u) sem
    with ev fuel (cseProg book prog) env (cseTm (mkCtx prog book) cenv avail u)
       | ev fuel prog env u
       | ev-cse book fuel prog cenv avail env u sem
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

  ev-cse book fuel prog cenv avail env (Uncons u) _ =
    trans (ev-uncons-s fuel (cseProg book prog) env (cseTm (mkCtx prog book) cenv avail u))
          (sym (ev-uncons-s fuel prog env u))

  ev-cse book fuel prog cenv avail env (Pair a b) sem
    with ev fuel (cseProg book prog) env (cseTm (mkCtx prog book) cenv avail a)
       | ev fuel prog env a
       | ev-cse book fuel prog cenv avail env a sem
  ... | ._ | nothing | refl = refl
  ... | ._ | just _  | refl
        with ev fuel (cseProg book prog) env (cseTm (mkCtx prog book) cenv avail b)
           | ev fuel prog env b
           | ev-cse book fuel prog cenv avail env b sem
  ...   | ._ | nothing | refl = refl
  ...   | ._ | just _  | refl = refl

  ev-cse book fuel prog cenv avail env (Call fname args) sem =
    let ctx   = mkCtx prog book
        args′ = cseList ctx cenv avail args
    in stepHit (lookupAvail avail fname args′) refl
    where
    ctx   = mkCtx prog book
    cseP  = cseProg book prog
    args′ = cseList ctx cenv avail args

    ev-call-direct : ∀ fl → AvailSem fl prog env avail →
                     ev fl cseP env (Call fname args′) ≡ ev fl prog env (Call fname args)
    ev-call-direct zero _ =
      trans (ev-call-zero-s cseP env fname args′)
            (sym (ev-call-zero-s prog env fname args))
    ev-call-direct (suc f) sem′
      with evList (suc f) cseP env args′
         | evList (suc f) prog env args
         | evList-cse book (suc f) prog cenv avail env args sem′
    ... | ._ | nothing | refl = refl
    ... | ._ | just vs | refl = invoke-cse-step book f prog fname vs (ev-cse book f prog)

    stepHit : ∀ m → lookupAvail avail fname args′ ≡ m →
              ev fuel cseP env (cseCallHit fname args′ m)
              ≡ ev fuel prog env (Call fname args)
    stepHit nothing   _  = ev-call-direct fuel sem
    stepHit (just x₀) eq =
      trans (lookupAvail-sem sem eq) (hitArgs fuel sem eq)
      where
      hitArgs : ∀ fl → AvailSem fl prog env avail → lookupAvail avail fname args′ ≡ just x₀ →
                ev fl prog env (Call fname args′) ≡ ev fl prog env (Call fname args)
      hitArgs zero _ _ =
        trans (ev-call-zero-s prog env fname args′)
              (sym (ev-call-zero-s prog env fname args))
      hitArgs (suc f) sem′ eqL =
        let allA = lookupAvail-allAtom sem′ eqL
            eqL₁ = evList-allAtom-indep allA (suc f) prog (suc f) cseP env
            eqL₂ = evList-cse book (suc f) prog cenv avail env args sem′
        in congList (trans eqL₁ eqL₂)
        where
        congList : evList (suc f) prog env args′ ≡ evList (suc f) prog env args →
                   ev (suc f) prog env (Call fname args′) ≡ ev (suc f) prog env (Call fname args)
        congList eqEv rewrite eqEv = refl

  ev-cse book fuel prog cenv avail env (Con _ _ ts) sem
    with evList fuel (cseProg book prog) env (cseList (mkCtx prog book) cenv avail ts)
       | evList fuel prog env ts
       | evList-cse book fuel prog cenv avail env ts sem
  ... | ._ | nothing | refl = refl
  ... | ._ | just _  | refl = refl

  ev-cse book fuel prog cenv avail env (Wrd _ _ ts) sem
    with evList fuel (cseProg book prog) env (cseList (mkCtx prog book) cenv avail ts)
       | evList fuel prog env ts
       | evList-cse book fuel prog cenv avail env ts sem
  ... | ._ | nothing | refl = refl
  ... | ._ | just _  | refl = refl

  ev-cse book fuel prog cenv avail env (Stream seed caps step) _ =
    trans (ev-stream-s fuel (cseProg book prog) env
             (cseTm (mkCtx prog book) cenv avail seed)
             (cseCaps (mkCtx prog book) cenv avail caps) step)
          (sym (ev-stream-s fuel prog env seed caps step))

  ev-cse book fuel prog cenv avail env (Match s arms) sem
    with ev fuel (cseProg book prog) env (cseScrut (mkCtx prog book) cenv avail s)
       | ev fuel prog env s
       | evScrut-cse book fuel prog cenv avail env s sem
  ... | ._ | nothing | refl = refl
  ... | ._ | just v  | refl with shape v
  ...   | nothing         = refl
  ...   | just (tag , fs) =
    evArms-cse book fuel prog cenv avail env s (inferLay (mkCtx prog book) cenv s) arms tag fs sem

  evScrut-cse : ∀ book fuel prog cenv avail env s →
                AvailSem fuel prog env avail →
                ev fuel (cseProg book prog) env (cseScrut (mkCtx prog book) cenv avail s)
                ≡ ev fuel prog env s
  evScrut-cse book zero prog cenv avail env (Call fname args) _ =
    trans (ev-call-zero-s (cseProg book prog) env fname (cseList (mkCtx prog book) cenv avail args))
          (sym (ev-call-zero-s prog env fname args))
  evScrut-cse book (suc f) prog cenv avail env (Call fname args) sem
    with evList (suc f) (cseProg book prog) env (cseList (mkCtx prog book) cenv avail args)
       | evList (suc f) prog env args
       | evList-cse book (suc f) prog cenv avail env args sem
  ... | ._ | nothing | refl = refl
  ... | ._ | just vs | refl = invoke-cse-step book f prog fname vs (ev-cse book f prog)
  evScrut-cse _    _    _    _    _     _   (Var _)         _   = refl
  evScrut-cse _    _    _    _    _     _   Ze              _   = refl
  evScrut-cse _    _    _    _    _     _   Tt              _   = refl
  evScrut-cse book fuel prog cenv avail env Abort           sem = ev-cse book fuel prog cenv avail env Abort sem
  evScrut-cse book fuel prog cenv avail env (Let x l g v b) sem = ev-cse book fuel prog cenv avail env (Let x l g v b) sem
  evScrut-cse book fuel prog cenv avail env (Letp a b e bd) sem = ev-cse book fuel prog cenv avail env (Letp a b e bd) sem
  evScrut-cse book fuel prog cenv avail env (Su u)          sem = ev-cse book fuel prog cenv avail env (Su u) sem
  evScrut-cse book fuel prog cenv avail env (Uncons u)      sem = ev-cse book fuel prog cenv avail env (Uncons u) sem
  evScrut-cse book fuel prog cenv avail env (Pair a b)      sem = ev-cse book fuel prog cenv avail env (Pair a b) sem
  evScrut-cse book fuel prog cenv avail env (Con d c ts)    sem = ev-cse book fuel prog cenv avail env (Con d c ts) sem
  evScrut-cse book fuel prog cenv avail env (Wrd l o ts)    sem = ev-cse book fuel prog cenv avail env (Wrd l o ts) sem
  evScrut-cse book fuel prog cenv avail env (Stream s c st) sem = ev-cse book fuel prog cenv avail env (Stream s c st) sem
  evScrut-cse book fuel prog cenv avail env (Match s arms)  sem = ev-cse book fuel prog cenv avail env (Match s arms) sem

  evList-cse : ∀ book fuel prog cenv avail env ts →
               AvailSem fuel prog env avail →
               evList fuel (cseProg book prog) env (cseList (mkCtx prog book) cenv avail ts)
               ≡ evList fuel prog env ts
  evList-cse _    _    _    _    _     _   []       _   = refl
  evList-cse book fuel prog cenv avail env (t ∷ ts) sem
    with ev fuel (cseProg book prog) env (cseTm (mkCtx prog book) cenv avail t)
       | ev fuel prog env t
       | ev-cse book fuel prog cenv avail env t sem
  ... | ._ | nothing | refl = refl
  ... | ._ | just _  | refl
        with evList fuel (cseProg book prog) env (cseList (mkCtx prog book) cenv avail ts)
           | evList fuel prog env ts
           | evList-cse book fuel prog cenv avail env ts sem
  ...   | ._ | nothing | refl = refl
  ...   | ._ | just _  | refl = refl

  evArms-cse : ∀ book fuel prog cenv avail env scrut slay arms tag fs →
               AvailSem fuel prog env avail →
               evArms fuel (cseProg book prog) env
                 (cseArms (mkCtx prog book) cenv avail scrut slay arms) tag fs
               ≡ evArms fuel prog env arms tag fs
  evArms-cse _    _    _    _    _     _   _     _    [] _ _ _ = refl
  evArms-cse book fuel prog cenv avail env scrut slay (arm c names tm ∷ as) tag fs sem
    with c ≟ tag
  ... | no  _ = evArms-cse book fuel prog cenv avail env scrut slay as tag fs sem
  ... | yes _ with bindNames env names fs in eqBn
  ...   | nothing   = refl
  ...   | just env′ =
    let ctx   = mkCtx prog book
        lays  = armFieldLays book slay c names
        mgs   = armFieldGrades book cenv scrut slay c
        cenv′ = pushArmEnv cenv names lays mgs
        av′   = killVars names avail
    in ev-cse book fuel prog cenv′ av′ env′ tm (availSem-bindNames names fs env eqBn sem)

-- Closed IR evaluation theorem for pure-call CSE.
cse-ev-closed : ∀ (book : Maybe DataBook) (fuel : ℕ) (prog : List Fun) (t : Term) →
                ev fuel (cseProg book prog) [] (cseTerm (mkCtx prog book) t)
                ≡ ev fuel prog [] t
cse-ev-closed book fuel prog t = ev-cse book fuel prog [] [] [] t as[]

------------------------------------------------------------------------
-- Unconditional `Muro.IR.Check` preservation across pure-call CSE
-- (`checkProg-cse`).
------------------------------------------------------------------------

private
  liveLayOk-not-erased : ∀ {l} → Muro.IR.Check.liveLayOk l ≡ true → l ≢ erasedL
  liveLayOk-not-erased {erasedL} () refl

  ctxFuns-inferLay : ∀ book p₁ p₂ env t →
                     (∀ nm → (resolve p₁ nm >>= λ f → just (Fun.ret f))
                           ≡ (resolve p₂ nm >>= λ f → just (Fun.ret f))) →
                     inferLay (mkCtx p₁ book) env t ≡ inferLay (mkCtx p₂ book) env t
  ctxFuns-inferLay _    _  _  _   (Var _)         _   = refl
  ctxFuns-inferLay _    _  _  _   Ze              _   = refl
  ctxFuns-inferLay _    _  _  _   (Su _)          _   = refl
  ctxFuns-inferLay _    _  _  _   Tt              _   = refl
  ctxFuns-inferLay _    _  _  _   Abort           _   = refl
  ctxFuns-inferLay book p₁ p₂ env (Pair a b)      eqR =
    cong₂ pairL (ctxFuns-inferLay book p₁ p₂ env a eqR)
                (ctxFuns-inferLay book p₁ p₂ env b eqR)
  ctxFuns-inferLay _    p₁ p₂ _   (Call name _)   eqR with resolve p₁ name | resolve p₂ name | eqR name
  ... | just _  | just _  | eq = just-injective eq
  ... | just _  | nothing | ()
  ... | nothing | just _  | ()
  ... | nothing | nothing | _  = refl
  ctxFuns-inferLay _    _  _  _   (Con _ _ _)     _   = refl
  ctxFuns-inferLay _    _  _  _   (Wrd _ _ _)     _   = refl
  ctxFuns-inferLay book p₁ p₂ env (Let x l _ _ b) eqR =
    ctxFuns-inferLay book p₁ p₂ ((x , l , reuseG) ∷ env) b eqR
  ctxFuns-inferLay book p₁ p₂ env (Letp a b e bd) eqR
    rewrite ctxFuns-inferLay book p₁ p₂ env e eqR =
    let la , lb = pairLayouts (inferLay (mkCtx p₂ book) env e)
    in ctxFuns-inferLay book p₁ p₂ ((b , lb , reuseG) ∷ (a , la , reuseG) ∷ env) bd eqR
  ctxFuns-inferLay book p₁ p₂ env (Uncons e)      eqR =
    cong Muro.IR.Check.unconsLayout (ctxFuns-inferLay book p₁ p₂ env e eqR)
  ctxFuns-inferLay book p₁ p₂ env (Stream s _ _)  eqR =
    cong streamL (ctxFuns-inferLay book p₁ p₂ env s eqR)
  ctxFuns-inferLay _    _  _  _   (Match _ [])    _   = refl
  ctxFuns-inferLay book p₁ p₂ env (Match s (arm tg ns tm ∷ _)) eqR
    rewrite ctxFuns-inferLay book p₁ p₂ env s eqR =
    let sl   = inferLay (mkCtx p₂ book) env s
        lays = armFieldLays book sl tg ns
    in ctxFuns-inferLay book p₁ p₂ (bindLayEnv ns lays env) tm eqR

  resolve-cse-ret : ∀ ctx fs nm →
                    (resolve (map (cseFun ctx) fs) nm >>= λ f → just (Fun.ret f))
                    ≡ (resolve fs nm >>= λ f → just (Fun.ret f))
  resolve-cse-ret ctx fs nm rewrite resolve-cse ctx fs nm with resolve fs nm
  ... | nothing             = refl
  ... | just (fn _ _ _ _ _) = refl

  inferLay-cseCtx : ∀ book prog env t →
                    inferLay (mkCtx (cseProg book prog) book) env t
                    ≡ inferLay (mkCtx prog book) env t
  inferLay-cseCtx book prog env t =
    ctxFuns-inferLay book (cseProg book prog) prog env t
      (resolve-cse-ret (mkCtx prog book) prog)

  zipCallArgsOk-cseCtx : ∀ book prog env args ps →
                         Muro.IR.Check.zipCallArgsOk (mkCtx (cseProg book prog) book) env args ps
                         ≡ Muro.IR.Check.zipCallArgsOk (mkCtx prog book) env args ps
  zipCallArgsOk-cseCtx _    _    _   []       _                  = refl
  zipCallArgsOk-cseCtx _    _    _   (_ ∷ _)  []                 = refl
  zipCallArgsOk-cseCtx book prog env (a ∷ as) ((_ , pl , pg) ∷ ps)
    rewrite inferLay-cseCtx book prog env a
          | zipCallArgsOk-cseCtx book prog env as ps = refl

  zipCtorArgsOk-cseCtx : ∀ book prog env args fs →
                         Muro.IR.Check.zipCtorArgsOk (mkCtx (cseProg book prog) book) env args fs
                         ≡ Muro.IR.Check.zipCtorArgsOk (mkCtx prog book) env args fs
  zipCtorArgsOk-cseCtx _    _    _   []       _              = refl
  zipCtorArgsOk-cseCtx _    _    _   (_ ∷ _)  []             = refl
  zipCtorArgsOk-cseCtx book prog env (a ∷ as) ((fl , fg) ∷ fs)
    rewrite inferLay-cseCtx book prog env a
          | zipCtorArgsOk-cseCtx book prog env as fs = refl

  ctorArgsOk-cseCtx : ∀ book prog env d c args →
                      ctorArgsOk (mkCtx (cseProg book prog) book) env d c args
                      ≡ ctorArgsOk (mkCtx prog book) env d c args
  ctorArgsOk-cseCtx nothing   _    _   _ _ _    = refl
  ctorArgsOk-cseCtx (just db) prog env d c args with Muro.IR.Check.ctorFields (just db) d c
  ... | just fs rewrite zipCtorArgsOk-cseCtx (just db) prog env args fs = refl
  ... | nothing = refl

  mutual
    checkTm-cseCtx : ∀ book prog env t →
                     checkTm (mkCtx (cseProg book prog) book) env t
                     ≡ checkTm (mkCtx prog book) env t
    checkTm-cseCtx _    _    _   (Var _) = refl
    checkTm-cseCtx _    _    _   Ze      = refl
    checkTm-cseCtx _    _    _   Tt      = refl
    checkTm-cseCtx _    _    _   Abort   = refl
    checkTm-cseCtx book prog env (Let x lay g val body) = stepLay lay
      where
      stepLay : ∀ ly → checkTm (mkCtx (cseProg book prog) book) env (Let x ly g val body)
                     ≡ checkTm (mkCtx prog book) env (Let x ly g val body)
      stepLay erasedL rewrite checkTm-cseCtx book prog ((x , erasedL , g) ∷ env) body = refl
      stepLay natL rewrite checkTm-cseCtx book prog env val | inferLay-cseCtx book prog env val | checkTm-cseCtx book prog ((x , natL , g) ∷ env) body = refl
      stepLay unitL rewrite checkTm-cseCtx book prog env val | inferLay-cseCtx book prog env val | checkTm-cseCtx book prog ((x , unitL , g) ∷ env) body = refl
      stepLay opaqueL rewrite checkTm-cseCtx book prog env val | inferLay-cseCtx book prog env val | checkTm-cseCtx book prog ((x , opaqueL , g) ∷ env) body = refl
      stepLay (pairL a b) rewrite checkTm-cseCtx book prog env val | inferLay-cseCtx book prog env val | checkTm-cseCtx book prog ((x , pairL a b , g) ∷ env) body = refl
      stepLay (streamL a) rewrite checkTm-cseCtx book prog env val | inferLay-cseCtx book prog env val | checkTm-cseCtx book prog ((x , streamL a , g) ∷ env) body = refl
      stepLay (dataL d) rewrite checkTm-cseCtx book prog env val | inferLay-cseCtx book prog env val | checkTm-cseCtx book prog ((x , dataL d , g) ∷ env) body = refl
      stepLay u8L rewrite checkTm-cseCtx book prog env val | inferLay-cseCtx book prog env val | checkTm-cseCtx book prog ((x , u8L , g) ∷ env) body = refl
      stepLay u32L rewrite checkTm-cseCtx book prog env val | inferLay-cseCtx book prog env val | checkTm-cseCtx book prog ((x , u32L , g) ∷ env) body = refl
      stepLay u64L rewrite checkTm-cseCtx book prog env val | inferLay-cseCtx book prog env val | checkTm-cseCtx book prog ((x , u64L , g) ∷ env) body = refl
      stepLay i64L rewrite checkTm-cseCtx book prog env val | inferLay-cseCtx book prog env val | checkTm-cseCtx book prog ((x , i64L , g) ∷ env) body = refl
      stepLay wboolL rewrite checkTm-cseCtx book prog env val | inferLay-cseCtx book prog env val | checkTm-cseCtx book prog ((x , wboolL , g) ∷ env) body = refl
      stepLay (optL a) rewrite checkTm-cseCtx book prog env val | inferLay-cseCtx book prog env val | checkTm-cseCtx book prog ((x , optL a , g) ∷ env) body = refl
    checkTm-cseCtx book prog env (Letp a b e body)
      rewrite checkTm-cseCtx book prog env e
            | inferLay-cseCtx book prog env e
            | checkTm-cseCtx book prog
                ((b , proj₂ (pairLayouts (inferLay (mkCtx prog book) env e)) , affineG) ∷
                 (a , proj₁ (pairLayouts (inferLay (mkCtx prog book) env e)) , affineG) ∷ env)
                body = refl
    checkTm-cseCtx book prog env (Su u)     = checkTm-cseCtx book prog env u
    checkTm-cseCtx book prog env (Uncons u) = checkTm-cseCtx book prog env u
    checkTm-cseCtx book prog env (Pair a b)
      rewrite checkTm-cseCtx book prog env a | checkTm-cseCtx book prog env b = refl
    checkTm-cseCtx book prog env (Wrd _ _ ts)
      rewrite checkSeq-cseCtx book prog env ts = refl
    checkTm-cseCtx book prog env (Call name args)
      rewrite checkSeq-cseCtx book prog env args
            | resolve-cse (mkCtx prog book) prog name
      with resolve prog name
    ... | nothing = refl
    ... | just (fn _ _ ps _ _) rewrite zipCallArgsOk-cseCtx book prog env args ps = refl
    checkTm-cseCtx book prog env (Con d c args)
      rewrite checkSeq-cseCtx book prog env args
            | ctorArgsOk-cseCtx book prog env d c args = refl
    checkTm-cseCtx book prog env (Stream seed caps step)
      rewrite checkCaps-cseCtx book prog env caps
            | checkTm-cseCtx book prog env seed
            | resolve-cse (mkCtx prog book) prog step
      with resolve prog step
    ... | nothing              = refl
    ... | just (fn _ _ _ _ _)  = refl
    checkTm-cseCtx book prog env (Match s arms)
      rewrite checkTm-cseCtx book prog env s
            | inferLay-cseCtx book prog env s
            | checkArmsTop-cseCtx book prog env s (inferLay (mkCtx prog book) env s) arms = refl

    checkSeq-cseCtx : ∀ book prog env ts →
                      checkSeq (mkCtx (cseProg book prog) book) env ts
                      ≡ checkSeq (mkCtx prog book) env ts
    checkSeq-cseCtx _    _    _   []       = refl
    checkSeq-cseCtx book prog env (t ∷ ts)
      rewrite checkTm-cseCtx book prog env t | checkSeq-cseCtx book prog env ts = refl

    checkCaps-cseCtx : ∀ book prog env cs →
                       checkCaps (mkCtx (cseProg book prog) book) env cs
                       ≡ checkCaps (mkCtx prog book) env cs
    checkCaps-cseCtx _    _    _   []            = refl
    checkCaps-cseCtx book prog env ((_ , t) ∷ cs)
      rewrite checkTm-cseCtx book prog env t | checkCaps-cseCtx book prog env cs = refl

    checkArmsTop-cseCtx : ∀ book prog env s sl arms →
                          checkArmsTop (mkCtx (cseProg book prog) book) env s sl arms
                          ≡ checkArmsTop (mkCtx prog book) env s sl arms
    checkArmsTop-cseCtx _    _    _   _ _  []       = refl
    checkArmsTop-cseCtx book prog env s sl (a ∷ as) =
      checkArmsNE-cseCtx book prog env s sl (a ∷ as)

    checkArmsNE-cseCtx : ∀ book prog env s sl arms →
                         checkArmsNE (mkCtx (cseProg book prog) book) env s sl arms
                         ≡ checkArmsNE (mkCtx prog book) env s sl arms
    checkArmsNE-cseCtx _    _    _   _ _  []                  = refl
    checkArmsNE-cseCtx book prog env s sl (arm tg ns tm ∷ as)
      rewrite checkArmBinders-cseCtx book prog env ns
                (armFieldLays book sl tg ns)
                (armFieldGrades book env s sl tg) tm
            | checkArmsNE-cseCtx book prog env s sl as = refl

    checkArmBinders-cseCtx : ∀ book prog env ns lays mgs tm →
                             checkArmBinders (mkCtx (cseProg book prog) book) env ns lays mgs tm
                             ≡ checkArmBinders (mkCtx prog book) env ns lays mgs tm
    checkArmBinders-cseCtx book prog env []       _    _            tm =
      checkTm-cseCtx book prog env tm
    checkArmBinders-cseCtx book prog env (n ∷ ns) lays nothing      tm
      rewrite checkArmBinders-cseCtx book prog ((n , proj₁ (peelLay lays) , reuseG) ∷ env) ns (proj₂ (peelLay lays)) nothing tm = refl
    checkArmBinders-cseCtx book prog env (n ∷ ns) lays (just [])    tm
      rewrite checkArmBinders-cseCtx book prog ((n , proj₁ (peelLay lays) , reuseG) ∷ env) ns (proj₂ (peelLay lays)) (just []) tm = refl
    checkArmBinders-cseCtx book prog env (n ∷ ns) lays (just (g ∷ gs)) tm
      rewrite checkArmBinders-cseCtx book prog ((n , proj₁ (peelLay lays) , g) ∷ env) ns (proj₂ (peelLay lays)) (just gs) tm = refl

record AvailEntryChk (ctx : CheckCtx) (cenv : CheckEnv) (e : AvailEntry) : Set where
  constructor mkEntryChk
  field
    allAt   : AllAtom (AvailEntry.avArgs e)
    unres   : nullBool (restrictedFreeList cenv [] (AvailEntry.avArgs e)) ≡ true
    lookX   : lookupEnv cenv (AvailEntry.avVar e)
              ≡ just (inferLay ctx cenv (Call (AvailEntry.avFun e) (AvailEntry.avArgs e)) , reuseG)
    notEr   : inferLay ctx cenv (Call (AvailEntry.avFun e) (AvailEntry.avArgs e)) ≢ erasedL

data AvailChk (ctx : CheckCtx) (cenv : CheckEnv) : Avail → Set where
  ac[] : AvailChk ctx cenv []
  ac∷  : ∀ {e av} → AvailEntryChk ctx cenv e → AvailChk ctx cenv av → AvailChk ctx cenv (e ∷ av)

private
  restrictedFree-atom-push : ∀ {a} → IsAtom a → ∀ z lz gz cenv →
                             memStr z (atomVars (a ∷ [])) ≡ false →
                             restrictedFree ((z , lz , gz) ∷ cenv) [] a
                             ≡ restrictedFree cenv [] a
  restrictedFree-atom-push (atVar {x}) z _ _ _ noMem with x ≟ z | z ≟ x | noMem
  ... | yes _   | yes _  | ()
  ... | yes x≡z | no z≢x | _  = ⊥-elim (z≢x (sym x≡z))
  ... | no  _   | _      | _  = refl
  restrictedFree-atom-push atZe  _ _ _ _ _ = refl
  restrictedFree-atom-push atTt  _ _ _ _ _ = refl
  restrictedFree-atom-push atCon _ _ _ _ _ = refl
  restrictedFree-atom-push atWrd _ _ _ _ _ = refl

  restrictedFreeList-allAtom-push : ∀ {as} → AllAtom as → ∀ z lz gz cenv →
                                    memStr z (atomVars as) ≡ false →
                                    restrictedFreeList ((z , lz , gz) ∷ cenv) [] as
                                    ≡ restrictedFreeList cenv [] as
  restrictedFreeList-allAtom-push aa[] _ _ _ _ _ = refl
  restrictedFreeList-allAtom-push (aa∷ {t} {ts} a as) z lz gz cenv noMem =
    let noA , noAs = memStr-atomVars-split z t ts noMem
    in cong₂ _++_ (restrictedFree-atom-push a z lz gz cenv noA)
                  (restrictedFreeList-allAtom-push as z lz gz cenv noAs)

  lookupEnv-hit : ∀ x l g env → lookupEnv ((x , l , g) ∷ env) x ≡ just (l , g)
  lookupEnv-hit x _ _ _ with x ≟ x
  ... | yes _ = refl
  ... | no ¬p = ⊥-elim (¬p refl)

  lookupEnv-skip : ∀ x y l g env → x ≢ y → lookupEnv ((y , l , g) ∷ env) x ≡ lookupEnv env x
  lookupEnv-skip x y _ _ _ x≢y with x ≟ y
  ... | yes x≡y = ⊥-elim (x≢y x≡y)
  ... | no  _   = refl

  availChk-killVar : ∀ {ctx cenv av} z lz gz →
                     AvailChk ctx cenv av →
                     AvailChk ctx ((z , lz , gz) ∷ cenv) (killVar z av)
  availChk-killVar _ _ _ ac[] = ac[]
  availChk-killVar {cenv = cenv} z lz gz (ac∷ {mkAvail f₀ as₀ x₀} (mkEntryChk allA unr lk ne) rest)
    with (z == x₀) ∨ memStr z (atomVars as₀) in eqF
  ... | true  = availChk-killVar z lz gz rest
  ... | false =
    let z≢x₀  = str==-false⇒≢ (∨-falseˡ (z == x₀) (memStr z (atomVars as₀)) eqF)
        noMem = ∨-falseʳ (z == x₀) (memStr z (atomVars as₀)) eqF
        lk′   = trans (lookupEnv-skip x₀ z lz gz cenv (λ eq → z≢x₀ (sym eq))) lk
        unr′  = trans (cong nullBool (restrictedFreeList-allAtom-push allA z lz gz cenv noMem)) unr
    in ac∷ (mkEntryChk allA unr′ lk′ ne) (availChk-killVar z lz gz rest)

  availChk-pushArm : ∀ {ctx} cenv names lays mgs {av} →
                     AvailChk ctx cenv av →
                     AvailChk ctx (pushArmEnv cenv names lays mgs) (killVars names av)
  availChk-pushArm _    []       _    _            chk = chk
  availChk-pushArm cenv (n ∷ ns) lays nothing      chk =
    availChk-pushArm ((n , proj₁ (peelLay lays) , reuseG) ∷ cenv) ns (proj₂ (peelLay lays)) nothing
      (availChk-killVar n (proj₁ (peelLay lays)) reuseG chk)
  availChk-pushArm cenv (n ∷ ns) lays (just [])    chk =
    availChk-pushArm ((n , proj₁ (peelLay lays) , reuseG) ∷ cenv) ns (proj₂ (peelLay lays)) (just [])
      (availChk-killVar n (proj₁ (peelLay lays)) reuseG chk)
  availChk-pushArm cenv (n ∷ ns) lays (just (g ∷ gs)) chk =
    availChk-pushArm ((n , proj₁ (peelLay lays) , g) ∷ cenv) ns (proj₂ (peelLay lays)) (just gs)
      (availChk-killVar n (proj₁ (peelLay lays)) g chk)

  isReuse-sound : ∀ {g} → isReuse? g ≡ true → g ≡ reuseG
  isReuse-sound {reuseG} _ = refl

  availChk-recordCall : ∀ {ctx cenv av} x lay g tm →
                        lay ≢ erasedL →
                        AvailChk ctx ((x , lay , g) ∷ cenv) av →
                        AvailChk ctx ((x , lay , g) ∷ cenv) (recordCall ctx cenv x lay g tm av)
  availChk-recordCall {ctx} {cenv} x lay g (Call fname args) lay≢ chk
    with isReuse? g ∧ allAtomBool args ∧ not (memStr x (atomVars args)) ∧
         nullBool (restrictedFreeList cenv [] args) ∧
         lay≡ᵇ lay (inferLay ctx cenv (Call fname args)) in eqOk
  ... | false = chk
  ... | true  =
    let isR   = ∧-elim1 (isReuse? g) _ eqOk
        r1    = ∧-elim2 (isReuse? g) _ eqOk
        atB   = ∧-elim1 (allAtomBool args) _ r1
        r2    = ∧-elim2 (allAtomBool args) _ r1
        notM  = ∧-elim1 (not (memStr x (atomVars args))) _ r2
        r3    = ∧-elim2 (not (memStr x (atomVars args))) _ r2
        unr   = ∧-elim1 (nullBool (restrictedFreeList cenv [] args)) _ r3
        layE  = ∧-elim2 (nullBool (restrictedFreeList cenv [] args)) _ r3
        g≡r   = isReuse-sound isR
        allA  = allAtomBool-sound atB
        noMem = not-true⇒false notM
        l≡inf = lay≡ᵇ-sound layE
        unr′  = trans (cong nullBool (restrictedFreeList-allAtom-push allA x lay g cenv noMem)) unr
        lkX   = trans (lookupEnv-hit x lay g cenv) (cong₂ (λ l gr → just (l , gr)) l≡inf g≡r)
        ne′   = λ eq → lay≢ (trans l≡inf eq)
    in ac∷ (mkEntryChk allA unr′ lkX ne′) chk
  availChk-recordCall _ _ _ (Var _)          _ chk = chk
  availChk-recordCall _ _ _ Ze               _ chk = chk
  availChk-recordCall _ _ _ Tt               _ chk = chk
  availChk-recordCall _ _ _ Abort            _ chk = chk
  availChk-recordCall _ _ _ (Let _ _ _ _ _)  _ chk = chk
  availChk-recordCall _ _ _ (Letp _ _ _ _)   _ chk = chk
  availChk-recordCall _ _ _ (Su _)           _ chk = chk
  availChk-recordCall _ _ _ (Uncons _)       _ chk = chk
  availChk-recordCall _ _ _ (Pair _ _)       _ chk = chk
  availChk-recordCall _ _ _ (Con _ _ _)      _ chk = chk
  availChk-recordCall _ _ _ (Wrd _ _ _)      _ chk = chk
  availChk-recordCall _ _ _ (Stream _ _ _)   _ chk = chk
  availChk-recordCall _ _ _ (Match _ _)      _ chk = chk

  lookupAvail-chk : ∀ {ctx cenv av fname args x₀} →
                    AvailChk ctx cenv av →
                    lookupAvail av fname args ≡ just x₀ →
                    AllAtom args ×
                    (nullBool (restrictedFreeList cenv [] args) ≡ true) ×
                    (lookupEnv cenv x₀ ≡ just (inferLay ctx cenv (Call fname args) , reuseG)) ×
                    (inferLay ctx cenv (Call fname args) ≢ erasedL)
  lookupAvail-chk {ctx} {cenv} {fname = fname} {args = args}
                  (ac∷ {mkAvail f₀ as₀ y₀} (mkEntryChk allA unr lk ne) rest) eq
    with (fname == f₀) ∧ atomList≡ᵇ args as₀ in eqM
  ... | false = lookupAvail-chk rest eq
  ... | true  =
    let f≡f₀   = str==-sound (∧-elim1 (fname == f₀) (atomList≡ᵇ args as₀) eqM)
        as≡as₀ = atomList≡ᵇ-sound (∧-elim2 (fname == f₀) (atomList≡ᵇ args as₀) eqM)
        y₀≡x₀  = just-injective eq
        c≡c₀   = cong₂ Call f≡f₀ as≡as₀
        inf≡   = cong (inferLay ctx cenv) c≡c₀
    in subst AllAtom (sym as≡as₀) allA
     , trans (cong (λ xs → nullBool (restrictedFreeList cenv [] xs)) as≡as₀) unr
     , trans (cong (lookupEnv cenv) (sym y₀≡x₀))
             (trans lk (cong (λ l → just (l , reuseG)) (sym inf≡)))
     , (λ eqEr → ne (trans (sym inf≡) eqEr))

  predGrade-cseScrut : ∀ ctx cenv avail s →
                       predGrade cenv (cseScrut ctx cenv avail s) ≡ predGrade cenv s
  predGrade-cseScrut _ _ _ (Var _)                  = refl
  predGrade-cseScrut _ _ _ Ze                       = refl
  predGrade-cseScrut _ _ _ Tt                       = refl
  predGrade-cseScrut _ _ _ Abort                    = refl
  predGrade-cseScrut _ _ _ (Let _ erasedL _ _ _)    = refl
  predGrade-cseScrut _ _ _ (Let _ natL _ _ _)       = refl
  predGrade-cseScrut _ _ _ (Let _ unitL _ _ _)      = refl
  predGrade-cseScrut _ _ _ (Let _ opaqueL _ _ _)    = refl
  predGrade-cseScrut _ _ _ (Let _ (pairL _ _) _ _ _) = refl
  predGrade-cseScrut _ _ _ (Let _ (streamL _) _ _ _) = refl
  predGrade-cseScrut _ _ _ (Let _ (dataL _) _ _ _)  = refl
  predGrade-cseScrut _ _ _ (Let _ u8L _ _ _)        = refl
  predGrade-cseScrut _ _ _ (Let _ u32L _ _ _)       = refl
  predGrade-cseScrut _ _ _ (Let _ u64L _ _ _)       = refl
  predGrade-cseScrut _ _ _ (Let _ i64L _ _ _)       = refl
  predGrade-cseScrut _ _ _ (Let _ wboolL _ _ _)     = refl
  predGrade-cseScrut _ _ _ (Let _ (optL _) _ _ _)   = refl
  predGrade-cseScrut _ _ _ (Letp _ _ _ _)           = refl
  predGrade-cseScrut _ _ _ (Su _)                   = refl
  predGrade-cseScrut _ _ _ (Uncons _)               = refl
  predGrade-cseScrut _ _ _ (Pair _ _)               = refl
  predGrade-cseScrut _ _ _ (Call _ _)               = refl
  predGrade-cseScrut _ _ _ (Con _ _ _)              = refl
  predGrade-cseScrut _ _ _ (Wrd _ _ _)              = refl
  predGrade-cseScrut _ _ _ (Stream _ _ _)           = refl
  predGrade-cseScrut _ _ _ (Match _ _)              = refl

  armFieldGrades-sameScrut : ∀ book cenv s₁ s₂ sl tag →
                             predGrade cenv s₁ ≡ predGrade cenv s₂ →
                             armFieldGrades book cenv s₁ sl tag ≡ armFieldGrades book cenv s₂ sl tag
  armFieldGrades-sameScrut _ cenv s₁ s₂ natL tag eq with tag ≟ "suc"
  ... | yes _ = cong (λ g → just (g ∷ [])) eq
  ... | no  _ = refl
  armFieldGrades-sameScrut _ cenv s₁ s₂ (optL _) tag eq with tag ≟ "wsome"
  ... | yes _ = cong (λ g → just (g ∷ [])) eq
  ... | no  _ = refl
  armFieldGrades-sameScrut _ _ _ _ unitL        _ _ = refl
  armFieldGrades-sameScrut _ _ _ _ opaqueL      _ _ = refl
  armFieldGrades-sameScrut _ _ _ _ erasedL      _ _ = refl
  armFieldGrades-sameScrut _ _ _ _ (pairL _ _)  _ _ = refl
  armFieldGrades-sameScrut _ _ _ _ (streamL _)  _ _ = refl
  armFieldGrades-sameScrut _ _ _ _ (dataL _)    _ _ = refl
  armFieldGrades-sameScrut _ _ _ _ u8L          _ _ = refl
  armFieldGrades-sameScrut _ _ _ _ u32L         _ _ = refl
  armFieldGrades-sameScrut _ _ _ _ u64L         _ _ = refl
  armFieldGrades-sameScrut _ _ _ _ i64L         _ _ = refl
  armFieldGrades-sameScrut _ _ _ _ wboolL       _ _ = refl

  mutual
    inferLay-cse : ∀ ctx cenv avail t → AvailChk ctx cenv avail →
                   inferLay ctx cenv (cseTm ctx cenv avail t) ≡ inferLay ctx cenv t
    inferLay-cse _   _    _     (Var _) _   = refl
    inferLay-cse _   _    _     Ze      _   = refl
    inferLay-cse _   _    _     (Su _)  _   = refl
    inferLay-cse _   _    _     Tt      _   = refl
    inferLay-cse _   _    _     Abort   _   = refl
    inferLay-cse ctx cenv avail (Pair a b) chk =
      cong₂ pairL (inferLay-cse ctx cenv avail a chk)
                  (inferLay-cse ctx cenv avail b chk)
    inferLay-cse ctx cenv avail (Call fname args) chk
      with lookupAvail avail fname (cseList ctx cenv avail args) in eq
    ... | nothing = refl
    ... | just x₀ with lookupAvail-chk chk eq
    ...   | _ , _ , lk , _ with lookupEnv cenv x₀
    ...     | just (_ , _) = cong proj₁ (just-injective lk)
    ...     | nothing with lk
    ...       | ()
    inferLay-cse _   _    _     (Con _ _ _) _ = refl
    inferLay-cse _   _    _     (Wrd _ _ _) _ = refl
    inferLay-cse ctx cenv avail (Let x lay g val body) chk with isErasedLay lay
    ... | yes refl =
      trans (Muro.Tower.IR.Check.inferLay-sameLays ctx
               (cseTm ctx ((x , erasedL , g) ∷ cenv) (killVar x avail) body)
               (Muro.Tower.IR.Check.sameEnvLays-push x erasedL reuseG g (Muro.Tower.IR.Check.sameEnvLays-refl cenv)))
            (trans (inferLay-cse ctx ((x , erasedL , g) ∷ cenv) (killVar x avail) body
                      (availChk-killVar x erasedL g chk))
                   (Muro.Tower.IR.Check.inferLay-sameLays ctx body
                      (Muro.Tower.IR.Check.sameEnvLays-push x erasedL g reuseG (Muro.Tower.IR.Check.sameEnvLays-refl cenv))))
    ... | no lay≢
          rewrite cseTm-live ctx cenv avail x g val body lay≢ =
      let val′  = cseTm ctx cenv avail val
          av₁   = killVar x avail
          av₂   = recordCall ctx cenv x lay g val′ av₁
          chk₂  = availChk-recordCall x lay g val′ lay≢ (availChk-killVar x lay g chk)
      in trans (Muro.Tower.IR.Check.inferLay-sameLays ctx
                  (cseTm ctx ((x , lay , g) ∷ cenv) av₂ body)
                  (Muro.Tower.IR.Check.sameEnvLays-push x lay reuseG g (Muro.Tower.IR.Check.sameEnvLays-refl cenv)))
               (trans (inferLay-cse ctx ((x , lay , g) ∷ cenv) av₂ body chk₂)
                      (Muro.Tower.IR.Check.inferLay-sameLays ctx body
                         (Muro.Tower.IR.Check.sameEnvLays-push x lay g reuseG (Muro.Tower.IR.Check.sameEnvLays-refl cenv))))
    inferLay-cse ctx cenv avail (Letp a b e body) chk
      rewrite inferLay-cse ctx cenv avail e chk =
      let la , lb = pairLayouts (inferLay ctx cenv e)
          cenv′   = (b , lb , affineG) ∷ (a , la , affineG) ∷ cenv
          cenvL   = (b , lb , reuseG)  ∷ (a , la , reuseG)  ∷ cenv
          av′     = killVar b (killVar a avail)
          chk′    = availChk-killVar b lb affineG (availChk-killVar a la affineG chk)
          sel1    = Muro.Tower.IR.Check.sameEnvLays-push b lb reuseG affineG
                      (Muro.Tower.IR.Check.sameEnvLays-push a la reuseG affineG (Muro.Tower.IR.Check.sameEnvLays-refl cenv))
          sel2    = Muro.Tower.IR.Check.sameEnvLays-push b lb affineG reuseG
                      (Muro.Tower.IR.Check.sameEnvLays-push a la affineG reuseG (Muro.Tower.IR.Check.sameEnvLays-refl cenv))
      in trans (Muro.Tower.IR.Check.inferLay-sameLays ctx (cseTm ctx cenv′ av′ body) sel1)
               (trans (inferLay-cse ctx cenv′ av′ body chk′)
                      (Muro.Tower.IR.Check.inferLay-sameLays ctx body sel2))
    inferLay-cse ctx cenv avail (Uncons e) chk =
      cong Muro.IR.Check.unconsLayout (inferLay-cse ctx cenv avail e chk)
    inferLay-cse ctx cenv avail (Stream seed _ _) chk =
      cong streamL (inferLay-cse ctx cenv avail seed chk)
    inferLay-cse _   _    _     (Match _ []) _ = refl
    inferLay-cse ctx cenv avail (Match s (arm tag names tm ∷ _)) chk
      rewrite inferLayScrut-cse ctx cenv avail s chk =
      let slay  = inferLay ctx cenv s
          lays  = armFieldLays (CheckCtx.book ctx) slay tag names
          mgs   = armFieldGrades (CheckCtx.book ctx) cenv s slay tag
          cenv′ = pushArmEnv cenv names lays mgs
          av′   = killVars names avail
          chk′  = availChk-pushArm cenv names lays mgs chk
          sel1  = Muro.Tower.IR.Check.sameEnvLays-bindVsPush names lays mgs (Muro.Tower.IR.Check.sameEnvLays-refl cenv)
      in trans (Muro.Tower.IR.Check.inferLay-sameLays ctx (cseTm ctx cenv′ av′ tm) sel1)
               (trans (inferLay-cse ctx cenv′ av′ tm chk′)
                      (sym (Muro.Tower.IR.Check.inferLay-sameLays ctx tm sel1)))

    inferLayScrut-cse : ∀ ctx cenv avail s → AvailChk ctx cenv avail →
                        inferLay ctx cenv (cseScrut ctx cenv avail s) ≡ inferLay ctx cenv s
    inferLayScrut-cse _ _ _ (Call _ _)          _   = refl
    inferLayScrut-cse _ _ _ (Var _)             _   = refl
    inferLayScrut-cse _ _ _ Ze                  _   = refl
    inferLayScrut-cse _ _ _ Tt                  _   = refl
    inferLayScrut-cse _ _ _ Abort               _   = refl
    inferLayScrut-cse ctx cenv avail (Let x l g v b) chk = inferLay-cse ctx cenv avail (Let x l g v b) chk
    inferLayScrut-cse ctx cenv avail (Letp a b e bd) chk = inferLay-cse ctx cenv avail (Letp a b e bd) chk
    inferLayScrut-cse _ _ _ (Su _)              _   = refl
    inferLayScrut-cse ctx cenv avail (Uncons u)      chk = inferLay-cse ctx cenv avail (Uncons u) chk
    inferLayScrut-cse ctx cenv avail (Pair a b)      chk = inferLay-cse ctx cenv avail (Pair a b) chk
    inferLayScrut-cse _ _ _ (Con _ _ _)         _   = refl
    inferLayScrut-cse _ _ _ (Wrd _ _ _)         _   = refl
    inferLayScrut-cse ctx cenv avail (Stream s c st) chk = inferLay-cse ctx cenv avail (Stream s c st) chk
    inferLayScrut-cse ctx cenv avail (Match s arms)  chk = inferLay-cse ctx cenv avail (Match s arms) chk

  record RfEnvEq (e₁ : CheckEnv) (b₁ : List String) (e₂ : CheckEnv) (b₂ : List String) : Set where
    constructor mkRf
    field
      rfAt : ∀ z → (if memStr z b₁ then [] else Muro.IR.Check.varRestricted z (lookupEnv e₁ z))
                 ≡ (if memStr z b₂ then [] else Muro.IR.Check.varRestricted z (lookupEnv e₂ z))

  rfEnvEq-refl : ∀ e b → RfEnvEq e b e b
  rfEnvEq-refl _ _ = mkRf (λ _ → refl)

  rfEnvEq-bound : ∀ y {e₁ b₁ e₂ b₂} → RfEnvEq e₁ b₁ e₂ b₂ → RfEnvEq e₁ (y ∷ b₁) e₂ (y ∷ b₂)
  rfEnvEq-bound y (mkRf rf) = mkRf step
    where
    step : _
    step z with z ≟ y
    ... | yes _ = refl
    ... | no  _ = rf z

  rfEnvEq-bounds : ∀ ns {e₁ b₁ e₂ b₂} → RfEnvEq e₁ b₁ e₂ b₂ → RfEnvEq e₁ (ns ++ b₁) e₂ (ns ++ b₂)
  rfEnvEq-bounds []       rf = rf
  rfEnvEq-bounds (n ∷ ns) rf = rfEnvEq-bound n (rfEnvEq-bounds ns rf)

  rfEnvEq-pushL : ∀ x lx gx {e₁ b₁ e₂ b₂} → RfEnvEq e₁ b₁ e₂ b₂ →
                  RfEnvEq ((x , lx , gx) ∷ e₁) (x ∷ b₁) e₂ (x ∷ b₂)
  rfEnvEq-pushL x _ _ (mkRf rf) = mkRf step
    where
    step : _
    step z with z ≟ x
    ... | yes _ = refl
    ... | no  _ = rf z

  ∨-trueʳ : ∀ b → (b ∨ true) ≡ true
  ∨-trueʳ false = refl
  ∨-trueʳ true  = refl

  memStr-++ : ∀ z xs ys → memStr z (xs ++ ys) ≡ (memStr z xs ∨ memStr z ys)
  memStr-++ _ []       _  = refl
  memStr-++ z (y ∷ xs) ys with z ≟ y
  ... | yes _ = refl
  ... | no  _ = memStr-++ z xs ys

  memStr-swapMid : ∀ ns n b z → memStr z (ns ++ n ∷ b) ≡ memStr z (n ∷ ns ++ b)
  memStr-swapMid ns n b z rewrite memStr-++ z ns (n ∷ b) with z ≟ n
  ... | yes _ = ∨-trueʳ (memStr z ns)
  ... | no  _ = sym (memStr-++ z ns b)

  rfEnvEq-swapL : ∀ ns n {e₁ b₁ e₂ b₂} →
                  RfEnvEq e₁ (ns ++ n ∷ b₁) e₂ b₂ →
                  RfEnvEq e₁ (n ∷ ns ++ b₁) e₂ b₂
  rfEnvEq-swapL ns n {b₁ = b₁} (mkRf rf) = mkRf step
    where
    step : _
    step z rewrite sym (memStr-swapMid ns n b₁ z) = rf z

  rfEnvEq-pushArmL : ∀ ns lays mgs {e₁ b₁ e₂ b₂} →
                     RfEnvEq e₁ b₁ e₂ b₂ →
                     RfEnvEq (pushArmEnv e₁ ns lays mgs) (ns ++ b₁) e₂ (ns ++ b₂)
  rfEnvEq-pushArmL []       _    _                        rf = rf
  rfEnvEq-pushArmL (n ∷ ns) lays nothing   {e₂ = e₂} {b₂} rf =
    let l , ls = peelLay lays
    in rfEnvEq-swapL ns n
         (mkRf (λ z → trans (RfEnvEq.rfAt (rfEnvEq-pushArmL ns ls nothing (rfEnvEq-pushL n l reuseG rf)) z)
                            (cong (λ m → if m then [] else Muro.IR.Check.varRestricted z (lookupEnv e₂ z))
                                  (memStr-swapMid ns n b₂ z))))
  rfEnvEq-pushArmL (n ∷ ns) lays (just []) {e₂ = e₂} {b₂} rf =
    let l , ls = peelLay lays
    in rfEnvEq-swapL ns n
         (mkRf (λ z → trans (RfEnvEq.rfAt (rfEnvEq-pushArmL ns ls (just []) (rfEnvEq-pushL n l reuseG rf)) z)
                            (cong (λ m → if m then [] else Muro.IR.Check.varRestricted z (lookupEnv e₂ z))
                                  (memStr-swapMid ns n b₂ z))))
  rfEnvEq-pushArmL (n ∷ ns) lays (just (g ∷ gs)) {e₂ = e₂} {b₂} rf =
    let l , ls = peelLay lays
    in rfEnvEq-swapL ns n
         (mkRf (λ z → trans (RfEnvEq.rfAt (rfEnvEq-pushArmL ns ls (just gs) (rfEnvEq-pushL n l g rf)) z)
                            (cong (λ m → if m then [] else Muro.IR.Check.varRestricted z (lookupEnv e₂ z))
                                  (memStr-swapMid ns n b₂ z))))

  mutual
    restrictedFree-rfEq : ∀ {e₁ b₁ e₂ b₂} t → RfEnvEq e₁ b₁ e₂ b₂ →
                          restrictedFree e₁ b₁ t ≡ restrictedFree e₂ b₂ t
    restrictedFree-rfEq (Var x) (mkRf rf) = rf x
    restrictedFree-rfEq Ze      _  = refl
    restrictedFree-rfEq Tt      _  = refl
    restrictedFree-rfEq Abort   _  = refl
    restrictedFree-rfEq (Su u)     rf = restrictedFree-rfEq u rf
    restrictedFree-rfEq (Uncons u) rf = restrictedFree-rfEq u rf
    restrictedFree-rfEq (Pair a b) rf =
      cong₂ _++_ (restrictedFree-rfEq a rf) (restrictedFree-rfEq b rf)
    restrictedFree-rfEq (Let x _ _ v b) rf =
      cong₂ _++_ (restrictedFree-rfEq v rf) (restrictedFree-rfEq b (rfEnvEq-bound x rf))
    restrictedFree-rfEq (Letp a b e body) rf =
      cong₂ _++_ (restrictedFree-rfEq e rf) (restrictedFree-rfEq body (rfEnvEq-bound b (rfEnvEq-bound a rf)))
    restrictedFree-rfEq (Call _ ts) rf = restrictedFreeList-rfEq ts rf
    restrictedFree-rfEq (Con _ _ ts) rf = restrictedFreeList-rfEq ts rf
    restrictedFree-rfEq (Wrd _ _ ts) rf = restrictedFreeList-rfEq ts rf
    restrictedFree-rfEq (Stream seed caps _) rf =
      cong₂ _++_ (restrictedFreeCaps-rfEq caps rf) (restrictedFree-rfEq seed rf)
    restrictedFree-rfEq (Match s arms) rf =
      cong₂ _++_ (restrictedFree-rfEq s rf) (restrictedFreeArms-rfEq arms rf)

    restrictedFreeList-rfEq : ∀ {e₁ b₁ e₂ b₂} ts → RfEnvEq e₁ b₁ e₂ b₂ →
                              restrictedFreeList e₁ b₁ ts ≡ restrictedFreeList e₂ b₂ ts
    restrictedFreeList-rfEq []       _  = refl
    restrictedFreeList-rfEq (t ∷ ts) rf =
      cong₂ _++_ (restrictedFree-rfEq t rf) (restrictedFreeList-rfEq ts rf)

    restrictedFreeCaps-rfEq : ∀ {e₁ b₁ e₂ b₂} cs → RfEnvEq e₁ b₁ e₂ b₂ →
                              restrictedFreeCaps e₁ b₁ cs ≡ restrictedFreeCaps e₂ b₂ cs
    restrictedFreeCaps-rfEq []            _  = refl
    restrictedFreeCaps-rfEq ((_ , t) ∷ cs) rf =
      cong₂ _++_ (restrictedFree-rfEq t rf) (restrictedFreeCaps-rfEq cs rf)

    restrictedFreeArms-rfEq : ∀ {e₁ b₁ e₂ b₂} arms → RfEnvEq e₁ b₁ e₂ b₂ →
                              restrictedFreeArms e₁ b₁ arms ≡ restrictedFreeArms e₂ b₂ arms
    restrictedFreeArms-rfEq []                _  = refl
    restrictedFreeArms-rfEq (arm _ ns tm ∷ as) rf =
      cong₂ _++_ (restrictedFree-rfEq tm (rfEnvEq-bounds ns rf))
                 (restrictedFreeArms-rfEq as rf)

  mutual
    restrictedFree-cse-ok : ∀ ctx cenv avail bound t → AvailChk ctx cenv avail →
                            nullBool (restrictedFree cenv bound t) ≡ true →
                            nullBool (restrictedFree cenv bound (cseTm ctx cenv avail t)) ≡ true
    restrictedFree-cse-ok _ _ _ _ (Var _) _ eq = eq
    restrictedFree-cse-ok _ _ _ _ Ze      _ _  = refl
    restrictedFree-cse-ok _ _ _ _ Tt      _ _  = refl
    restrictedFree-cse-ok _ _ _ _ Abort   _ _  = refl
    restrictedFree-cse-ok ctx cenv avail bound (Su u) chk eq =
      restrictedFree-cse-ok ctx cenv avail bound u chk eq
    restrictedFree-cse-ok ctx cenv avail bound (Uncons u) chk eq =
      restrictedFree-cse-ok ctx cenv avail bound u chk eq
    restrictedFree-cse-ok ctx cenv avail bound (Pair a b) chk eq =
      let eqSplit = trans (sym (Muro.Tower.IR.Check.nullBool-++ (restrictedFree cenv bound a) (restrictedFree cenv bound b))) eq
          eqA = ∧-elim1 (nullBool (restrictedFree cenv bound a)) _ eqSplit
          eqB = ∧-elim2 (nullBool (restrictedFree cenv bound a)) _ eqSplit
      in trans (Muro.Tower.IR.Check.nullBool-++ (restrictedFree cenv bound (cseTm ctx cenv avail a))
                                                (restrictedFree cenv bound (cseTm ctx cenv avail b)))
               (∧-intro (restrictedFree-cse-ok ctx cenv avail bound a chk eqA)
                        (restrictedFree-cse-ok ctx cenv avail bound b chk eqB))
    restrictedFree-cse-ok ctx cenv avail bound (Let x lay g val body) chk eq with isErasedLay lay
    ... | yes refl =
      let eqSplit = trans (sym (Muro.Tower.IR.Check.nullBool-++ (restrictedFree cenv bound val) (restrictedFree cenv (x ∷ bound) body))) eq
          eqV  = ∧-elim1 (nullBool (restrictedFree cenv bound val)) _ eqSplit
          eqB₀ = ∧-elim2 (nullBool (restrictedFree cenv bound val)) _ eqSplit
          rfE  = rfEnvEq-pushL x erasedL g (rfEnvEq-refl cenv bound)
          eqB₁ = trans (cong nullBool (restrictedFree-rfEq body rfE)) eqB₀
          eqB₂ = restrictedFree-cse-ok ctx ((x , erasedL , g) ∷ cenv) (killVar x avail) (x ∷ bound) body
                   (availChk-killVar x erasedL g chk) eqB₁
          eqB₃ = trans (cong nullBool (sym (restrictedFree-rfEq (cseTm ctx ((x , erasedL , g) ∷ cenv) (killVar x avail) body) rfE))) eqB₂
      in trans (Muro.Tower.IR.Check.nullBool-++ (restrictedFree cenv bound val)
                                                (restrictedFree cenv (x ∷ bound) (cseTm ctx ((x , erasedL , g) ∷ cenv) (killVar x avail) body)))
               (∧-intro eqV eqB₃)
    ... | no lay≢ rewrite cseTm-live ctx cenv avail x g val body lay≢ =
      let eqSplit = trans (sym (Muro.Tower.IR.Check.nullBool-++ (restrictedFree cenv bound val) (restrictedFree cenv (x ∷ bound) body))) eq
          eqV  = ∧-elim1 (nullBool (restrictedFree cenv bound val)) _ eqSplit
          eqB₀ = ∧-elim2 (nullBool (restrictedFree cenv bound val)) _ eqSplit
          val′ = cseTm ctx cenv avail val
          av₂  = recordCall ctx cenv x lay g val′ (killVar x avail)
          chk₂ = availChk-recordCall x lay g val′ lay≢ (availChk-killVar x lay g chk)
          rfE  = rfEnvEq-pushL x lay g (rfEnvEq-refl cenv bound)
          eqB₁ = trans (cong nullBool (restrictedFree-rfEq body rfE)) eqB₀
          eqB₂ = restrictedFree-cse-ok ctx ((x , lay , g) ∷ cenv) av₂ (x ∷ bound) body chk₂ eqB₁
          eqB₃ = trans (cong nullBool (sym (restrictedFree-rfEq (cseTm ctx ((x , lay , g) ∷ cenv) av₂ body) rfE))) eqB₂
      in trans (Muro.Tower.IR.Check.nullBool-++ (restrictedFree cenv bound val′)
                                                (restrictedFree cenv (x ∷ bound) (cseTm ctx ((x , lay , g) ∷ cenv) av₂ body)))
               (∧-intro (restrictedFree-cse-ok ctx cenv avail bound val chk eqV) eqB₃)
    restrictedFree-cse-ok ctx cenv avail bound (Letp a b e body) chk eq =
      let eqSplit = trans (sym (Muro.Tower.IR.Check.nullBool-++ (restrictedFree cenv bound e) (restrictedFree cenv (b ∷ a ∷ bound) body))) eq
          eqE  = ∧-elim1 (nullBool (restrictedFree cenv bound e)) _ eqSplit
          eqB₀ = ∧-elim2 (nullBool (restrictedFree cenv bound e)) _ eqSplit
          la , lb = pairLayouts (inferLay ctx cenv e)
          cenv′ = (b , lb , affineG) ∷ (a , la , affineG) ∷ cenv
          av′   = killVar b (killVar a avail)
          chk′  = availChk-killVar b lb affineG (availChk-killVar a la affineG chk)
          rfE   = rfEnvEq-pushL b lb affineG (rfEnvEq-pushL a la affineG (rfEnvEq-refl cenv bound))
          eqB₁  = trans (cong nullBool (restrictedFree-rfEq body rfE)) eqB₀
          eqB₂  = restrictedFree-cse-ok ctx cenv′ av′ (b ∷ a ∷ bound) body chk′ eqB₁
          eqB₃  = trans (cong nullBool (sym (restrictedFree-rfEq (cseTm ctx cenv′ av′ body) rfE))) eqB₂
      in trans (Muro.Tower.IR.Check.nullBool-++ (restrictedFree cenv bound (cseTm ctx cenv avail e))
                                                (restrictedFree cenv (b ∷ a ∷ bound) (cseTm ctx cenv′ av′ body)))
               (∧-intro (restrictedFree-cse-ok ctx cenv avail bound e chk eqE) eqB₃)
    restrictedFree-cse-ok ctx cenv avail bound (Call fname args) chk eq
      with lookupAvail avail fname (cseList ctx cenv avail args) in eqL
    ... | nothing = restrictedFreeList-cse-ok ctx cenv avail bound args chk eq
    ... | just x₀ with lookupAvail-chk chk eqL
    ...   | _ , _ , lk , _ with memStr x₀ bound
    ...     | true  = refl
    ...     | false rewrite lk = refl
    restrictedFree-cse-ok ctx cenv avail bound (Con _ _ ts) chk eq =
      restrictedFreeList-cse-ok ctx cenv avail bound ts chk eq
    restrictedFree-cse-ok ctx cenv avail bound (Wrd _ _ ts) chk eq =
      restrictedFreeList-cse-ok ctx cenv avail bound ts chk eq
    restrictedFree-cse-ok ctx cenv avail bound (Stream seed caps _) chk eq =
      let eqSplit = trans (sym (Muro.Tower.IR.Check.nullBool-++ (restrictedFreeCaps cenv bound caps) (restrictedFree cenv bound seed))) eq
          eqC = ∧-elim1 (nullBool (restrictedFreeCaps cenv bound caps)) _ eqSplit
          eqS = ∧-elim2 (nullBool (restrictedFreeCaps cenv bound caps)) _ eqSplit
      in trans (Muro.Tower.IR.Check.nullBool-++ (restrictedFreeCaps cenv bound (cseCaps ctx cenv avail caps))
                                                (restrictedFree cenv bound (cseTm ctx cenv avail seed)))
               (∧-intro (restrictedFreeCaps-cse-ok ctx cenv avail bound caps chk eqC)
                        (restrictedFree-cse-ok ctx cenv avail bound seed chk eqS))
    restrictedFree-cse-ok ctx cenv avail bound (Match s arms) chk eq =
      let eqSplit = trans (sym (Muro.Tower.IR.Check.nullBool-++ (restrictedFree cenv bound s) (restrictedFreeArms cenv bound arms))) eq
          eqS = ∧-elim1 (nullBool (restrictedFree cenv bound s)) _ eqSplit
          eqA = ∧-elim2 (nullBool (restrictedFree cenv bound s)) _ eqSplit
          sl  = inferLay ctx cenv s
      in trans (Muro.Tower.IR.Check.nullBool-++ (restrictedFree cenv bound (cseScrut ctx cenv avail s))
                                                (restrictedFreeArms cenv bound (cseArms ctx cenv avail s sl arms)))
               (∧-intro (restrictedFreeScrut-cse-ok ctx cenv avail bound s chk eqS)
                        (restrictedFreeArms-cse-ok ctx cenv avail bound s sl arms chk eqA))

    restrictedFreeScrut-cse-ok : ∀ ctx cenv avail bound s → AvailChk ctx cenv avail →
                                 nullBool (restrictedFree cenv bound s) ≡ true →
                                 nullBool (restrictedFree cenv bound (cseScrut ctx cenv avail s)) ≡ true
    restrictedFreeScrut-cse-ok ctx cenv avail bound (Call _ args) chk eq =
      restrictedFreeList-cse-ok ctx cenv avail bound args chk eq
    restrictedFreeScrut-cse-ok _ _ _ _ (Var _) _ eq = eq
    restrictedFreeScrut-cse-ok _ _ _ _ Ze      _ _  = refl
    restrictedFreeScrut-cse-ok _ _ _ _ Tt      _ _  = refl
    restrictedFreeScrut-cse-ok _ _ _ _ Abort   _ _  = refl
    restrictedFreeScrut-cse-ok ctx cenv avail bound (Let x l g v b) chk eq =
      restrictedFree-cse-ok ctx cenv avail bound (Let x l g v b) chk eq
    restrictedFreeScrut-cse-ok ctx cenv avail bound (Letp a b e bd) chk eq =
      restrictedFree-cse-ok ctx cenv avail bound (Letp a b e bd) chk eq
    restrictedFreeScrut-cse-ok ctx cenv avail bound (Su u) chk eq =
      restrictedFree-cse-ok ctx cenv avail bound u chk eq
    restrictedFreeScrut-cse-ok ctx cenv avail bound (Uncons u) chk eq =
      restrictedFree-cse-ok ctx cenv avail bound u chk eq
    restrictedFreeScrut-cse-ok ctx cenv avail bound (Pair a b) chk eq =
      restrictedFree-cse-ok ctx cenv avail bound (Pair a b) chk eq
    restrictedFreeScrut-cse-ok ctx cenv avail bound (Con _ _ ts) chk eq =
      restrictedFreeList-cse-ok ctx cenv avail bound ts chk eq
    restrictedFreeScrut-cse-ok ctx cenv avail bound (Wrd _ _ ts) chk eq =
      restrictedFreeList-cse-ok ctx cenv avail bound ts chk eq
    restrictedFreeScrut-cse-ok ctx cenv avail bound (Stream s c st) chk eq =
      restrictedFree-cse-ok ctx cenv avail bound (Stream s c st) chk eq
    restrictedFreeScrut-cse-ok ctx cenv avail bound (Match s arms) chk eq =
      restrictedFree-cse-ok ctx cenv avail bound (Match s arms) chk eq

    restrictedFreeList-cse-ok : ∀ ctx cenv avail bound ts → AvailChk ctx cenv avail →
                                nullBool (restrictedFreeList cenv bound ts) ≡ true →
                                nullBool (restrictedFreeList cenv bound (cseList ctx cenv avail ts)) ≡ true
    restrictedFreeList-cse-ok _   _    _     _     []       _   _  = refl
    restrictedFreeList-cse-ok ctx cenv avail bound (t ∷ ts) chk eq =
      let eqSplit = trans (sym (Muro.Tower.IR.Check.nullBool-++ (restrictedFree cenv bound t) (restrictedFreeList cenv bound ts))) eq
          eqT  = ∧-elim1 (nullBool (restrictedFree cenv bound t)) _ eqSplit
          eqTs = ∧-elim2 (nullBool (restrictedFree cenv bound t)) _ eqSplit
      in trans (Muro.Tower.IR.Check.nullBool-++ (restrictedFree cenv bound (cseTm ctx cenv avail t))
                                                (restrictedFreeList cenv bound (cseList ctx cenv avail ts)))
               (∧-intro (restrictedFree-cse-ok ctx cenv avail bound t chk eqT)
                        (restrictedFreeList-cse-ok ctx cenv avail bound ts chk eqTs))

    restrictedFreeCaps-cse-ok : ∀ ctx cenv avail bound cs → AvailChk ctx cenv avail →
                                nullBool (restrictedFreeCaps cenv bound cs) ≡ true →
                                nullBool (restrictedFreeCaps cenv bound (cseCaps ctx cenv avail cs)) ≡ true
    restrictedFreeCaps-cse-ok _   _    _     _     []            _   _  = refl
    restrictedFreeCaps-cse-ok ctx cenv avail bound ((_ , t) ∷ cs) chk eq =
      let eqSplit = trans (sym (Muro.Tower.IR.Check.nullBool-++ (restrictedFree cenv bound t) (restrictedFreeCaps cenv bound cs))) eq
          eqT  = ∧-elim1 (nullBool (restrictedFree cenv bound t)) _ eqSplit
          eqCs = ∧-elim2 (nullBool (restrictedFree cenv bound t)) _ eqSplit
      in trans (Muro.Tower.IR.Check.nullBool-++ (restrictedFree cenv bound (cseTm ctx cenv avail t))
                                                (restrictedFreeCaps cenv bound (cseCaps ctx cenv avail cs)))
               (∧-intro (restrictedFree-cse-ok ctx cenv avail bound t chk eqT)
                        (restrictedFreeCaps-cse-ok ctx cenv avail bound cs chk eqCs))

    restrictedFreeArms-cse-ok : ∀ ctx cenv avail bound scrut slay arms → AvailChk ctx cenv avail →
                                nullBool (restrictedFreeArms cenv bound arms) ≡ true →
                                nullBool (restrictedFreeArms cenv bound (cseArms ctx cenv avail scrut slay arms)) ≡ true
    restrictedFreeArms-cse-ok _   _    _     _     _     _    [] _ _ = refl
    restrictedFreeArms-cse-ok ctx cenv avail bound scrut slay (arm tag ns tm ∷ as) chk eq =
      let eqSplit = trans (sym (Muro.Tower.IR.Check.nullBool-++ (restrictedFree cenv (ns ++ bound) tm) (restrictedFreeArms cenv bound as))) eq
          eqTm₀ = ∧-elim1 (nullBool (restrictedFree cenv (ns ++ bound) tm)) _ eqSplit
          eqAs  = ∧-elim2 (nullBool (restrictedFree cenv (ns ++ bound) tm)) _ eqSplit
          lays  = armFieldLays (CheckCtx.book ctx) slay tag ns
          mgs   = armFieldGrades (CheckCtx.book ctx) cenv scrut slay tag
          cenv′ = pushArmEnv cenv ns lays mgs
          av′   = killVars ns avail
          chk′  = availChk-pushArm cenv ns lays mgs chk
          rfE   = rfEnvEq-pushArmL ns lays mgs (rfEnvEq-refl cenv bound)
          eqTm₁ = trans (cong nullBool (restrictedFree-rfEq tm rfE)) eqTm₀
          eqTm₂ = restrictedFree-cse-ok ctx cenv′ av′ (ns ++ bound) tm chk′ eqTm₁
          eqTm₃ = trans (cong nullBool (sym (restrictedFree-rfEq (cseTm ctx cenv′ av′ tm) rfE))) eqTm₂
      in trans (Muro.Tower.IR.Check.nullBool-++ (restrictedFree cenv (ns ++ bound) (cseTm ctx cenv′ av′ tm))
                                                (restrictedFreeArms cenv bound (cseArms ctx cenv avail scrut slay as)))
               (∧-intro eqTm₃ (restrictedFreeArms-cse-ok ctx cenv avail bound scrut slay as chk eqAs))

  reuseCaptureOk-cse : ∀ ctx cenv avail g tm lay → AvailChk ctx cenv avail →
                       reuseCaptureOk g tm cenv lay ≡ true →
                       reuseCaptureOk g (cseTm ctx cenv avail tm) cenv lay ≡ true
  reuseCaptureOk-cse _   _    _     linearG _  _   _   _  = refl
  reuseCaptureOk-cse _   _    _     affineG _  _   _   _  = refl
  reuseCaptureOk-cse ctx cenv avail reuseG  tm lay chk eq
    with Muro.Tower.IR.Check.∨-elim (Muro.IR.Check.dataLay? lay) (nullBool (restrictedFree cenv [] tm)) eq
  ... | inj₁ dOk = Muro.Tower.IR.Check.∨-intro1 _ dOk
  ... | inj₂ nOk = Muro.Tower.IR.Check.∨-intro2 (Muro.IR.Check.dataLay? lay)
                     (restrictedFree-cse-ok ctx cenv avail [] tm chk nOk)

  -- Non-`reuseG` path correspondence across CSE.
  NonReuseIn : CheckEnv → String → Set
  NonReuseIn cenv w = ∀ l → lookupEnv cenv w ≡ just (l , reuseG) → l ≡ erasedL

  record CsePathRel (cenv : CheckEnv) (p q : Path) : Set where
    constructor mkCpr
    field
      cprKind : proj₁ q ≡ proj₁ p
      cprUse  : ∀ w → NonReuseIn cenv w → proj₂ q w ≡ proj₂ p w

  data CsePathsRel (cenv : CheckEnv) : List Path → List Path → Set where
    cpr[] : CsePathsRel cenv [] []
    cpr∷  : ∀ {p p′ ps ps′} →
            CsePathRel cenv p p′ → CsePathsRel cenv ps ps′ →
            CsePathsRel cenv (p ∷ ps) (p′ ∷ ps′)

  csePathRel-refl : ∀ cenv p → CsePathRel cenv p p
  csePathRel-refl _ (_ , _) = mkCpr refl (λ _ _ → refl)

  csePathsRel-refl : ∀ cenv ps → CsePathsRel cenv ps ps
  csePathsRel-refl _    []       = cpr[]
  csePathsRel-refl cenv (p ∷ ps) = cpr∷ (csePathRel-refl cenv p) (csePathsRel-refl cenv ps)

  csePathRel-trans : ∀ {cenv p q r} → CsePathRel cenv p q → CsePathRel cenv q r → CsePathRel cenv p r
  csePathRel-trans (mkCpr ek₁ eu₁) (mkCpr ek₂ eu₂) =
    mkCpr (trans ek₂ ek₁) (λ w nr → trans (eu₂ w nr) (eu₁ w nr))

  csePathsRel-trans : ∀ {cenv ps qs rs} →
                      CsePathsRel cenv ps qs → CsePathsRel cenv qs rs → CsePathsRel cenv ps rs
  csePathsRel-trans cpr[]            cpr[]            = cpr[]
  csePathsRel-trans (cpr∷ ep₁ es₁)   (cpr∷ ep₂ es₂)   =
    cpr∷ (csePathRel-trans ep₁ ep₂) (csePathsRel-trans es₁ es₂)

  csePathsRel-++ : ∀ {cenv ps₁ qs₁ ps₂ qs₂} →
                   CsePathsRel cenv ps₁ qs₁ → CsePathsRel cenv ps₂ qs₂ →
                   CsePathsRel cenv (ps₁ ++ ps₂) (qs₁ ++ qs₂)
  csePathsRel-++ cpr[]        r₂ = r₂
  csePathsRel-++ (cpr∷ ep r₁) r₂ = cpr∷ ep (csePathsRel-++ r₁ r₂)

  csePathRel-seqOne : ∀ {cenv p₁ p₂ q₁ q₂} →
                      CsePathRel cenv p₁ p₂ → CsePathRel cenv q₁ q₂ →
                      CsePathRel cenv (Muro.IR.Check.seqOne p₁ q₁) (Muro.IR.Check.seqOne p₂ q₂)
  csePathRel-seqOne {p₁ = deadP , _} {p₂ = deadP , _} (mkCpr _ eu₁) _ = mkCpr refl eu₁
  csePathRel-seqOne {p₁ = deadP , _} {p₂ = liveP , _} (mkCpr () _)  _
  csePathRel-seqOne {p₁ = liveP , _} {p₂ = deadP , _} (mkCpr () _)  _
  csePathRel-seqOne {p₁ = liveP , _} {p₂ = liveP , _} {q₁ = deadP , _} {q₂ = deadP , _} (mkCpr _ eu₁) (mkCpr _ eu₂) =
    mkCpr refl (λ w nr → cong₂ _+_ (eu₁ w nr) (eu₂ w nr))
  csePathRel-seqOne {p₁ = liveP , _} {p₂ = liveP , _} {q₁ = deadP , _} {q₂ = liveP , _} _ (mkCpr () _)
  csePathRel-seqOne {p₁ = liveP , _} {p₂ = liveP , _} {q₁ = liveP , _} {q₂ = deadP , _} _ (mkCpr () _)
  csePathRel-seqOne {p₁ = liveP , _} {p₂ = liveP , _} {q₁ = liveP , _} {q₂ = liveP , _} (mkCpr _ eu₁) (mkCpr _ eu₂) =
    mkCpr refl (λ w nr → cong₂ _+_ (eu₁ w nr) (eu₂ w nr))

  csePathsRel-map-seqOne : ∀ {cenv p₁ p₂ qs₁ qs₂} →
                           CsePathRel cenv p₁ p₂ → CsePathsRel cenv qs₁ qs₂ →
                           CsePathsRel cenv (map (Muro.IR.Check.seqOne p₁) qs₁) (map (Muro.IR.Check.seqOne p₂) qs₂)
  csePathsRel-map-seqOne _  cpr[]        = cpr[]
  csePathsRel-map-seqOne ep (cpr∷ eq es) =
    cpr∷ (csePathRel-seqOne ep eq) (csePathsRel-map-seqOne ep es)

  csePathsRel-seq : ∀ {cenv ps₁ ps₂ qs₁ qs₂} →
                    CsePathsRel cenv ps₁ ps₂ → CsePathsRel cenv qs₁ qs₂ →
                    CsePathsRel cenv (seqPaths ps₁ qs₁) (seqPaths ps₂ qs₂)
  csePathsRel-seq cpr[]        _  = cpr[]
  csePathsRel-seq (cpr∷ ep es) eq =
    csePathsRel-++ (csePathsRel-map-seqOne ep eq) (csePathsRel-seq es eq)

  csePathRel-drop : ∀ {cenv} z lz gz {p q} →
                    CsePathRel ((z , lz , gz) ∷ cenv) p q →
                    CsePathRel cenv (dropBinder z p) (dropBinder z q)
  csePathRel-drop {cenv} z lz gz {p = _ , up} {q = _ , uq} (mkCpr ek eu) = mkCpr ek step
    where
    step : ∀ w → NonReuseIn cenv w → Muro.IR.Check.dropUse z uq w ≡ Muro.IR.Check.dropUse z up w
    step w nr with w ≟ z
    ... | yes _  = refl
    ... | no w≢z = eu w nr′
      where
      nr′ : NonReuseIn ((z , lz , gz) ∷ cenv) w
      nr′ l eq with w ≟ z
      ... | yes w≡z = ⊥-elim (w≢z w≡z)
      ... | no  _   = nr l eq

  csePathsRel-drop : ∀ {cenv} z lz gz {ps qs} →
                     CsePathsRel ((z , lz , gz) ∷ cenv) ps qs →
                     CsePathsRel cenv (map (dropBinder z) ps) (map (dropBinder z) qs)
  csePathsRel-drop _ _  _  cpr[]        = cpr[]
  csePathsRel-drop z lz gz (cpr∷ ep es) =
    cpr∷ (csePathRel-drop z lz gz ep) (csePathsRel-drop z lz gz es)

  nonReuse-head-erased : ∀ x g cenv → NonReuseIn ((x , erasedL , g) ∷ cenv) x
  nonReuse-head-erased x _ _ _ eq with x ≟ x
  ... | yes _ = sym (cong proj₁ (just-injective eq))
  ... | no ¬p = ⊥-elim (¬p refl)

  nonReuse-head-linear : ∀ x l cenv → NonReuseIn ((x , l , linearG) ∷ cenv) x
  nonReuse-head-linear x _ _ _ eq with x ≟ x | eq
  ... | yes _ | ()
  ... | no ¬p | _  = ⊥-elim (¬p refl)

  nonReuse-head-affine : ∀ x l cenv → NonReuseIn ((x , l , affineG) ∷ cenv) x
  nonReuse-head-affine x _ _ _ eq with x ≟ x | eq
  ... | yes _ | ()
  ... | no ¬p | _  = ⊥-elim (¬p refl)

  csePathsRel-unused : ∀ {cenv x ps qs} → NonReuseIn cenv x →
                       CsePathsRel cenv ps qs →
                       pathUnused x ps ≡ true → pathUnused x qs ≡ true
  csePathsRel-unused _  cpr[]              _  = refl
  csePathsRel-unused nr (cpr∷ {p = _ , _} {p′ = _ , _} (mkCpr _ eu) es) eq =
    ∧-intro (trans (cong (_≡ᵇ 0) (eu _ nr)) (∧-elim1 _ _ eq))
            (csePathsRel-unused nr es (∧-elim2 _ _ eq))

  csePathRel-grade1 : ∀ g {cenv x p q} →
                      (g ≢ reuseG → NonReuseIn cenv x) →
                      CsePathRel cenv p q →
                      Muro.IR.Check.pathGradeOk1 g x p ≡ true →
                      Muro.IR.Check.pathGradeOk1 g x q ≡ true
  csePathRel-grade1 reuseG  _   _                _  = refl
  csePathRel-grade1 affineG {p = _ , _} {q = _ , _} nrF (mkCpr _ eu) eq =
    trans (cong (_≤ᵇ 1) (eu _ (nrF (λ ())))) eq
  csePathRel-grade1 linearG {p = liveP , _} {q = liveP , _} nrF (mkCpr _ eu) eq =
    trans (cong (_≡ᵇ 1) (eu _ (nrF (λ ())))) eq
  csePathRel-grade1 linearG {p = liveP , _} {q = deadP , _} _   (mkCpr () _) _
  csePathRel-grade1 linearG {p = deadP , _} {q = liveP , _} _   (mkCpr () _) _
  csePathRel-grade1 linearG {p = deadP , _} {q = deadP , _} nrF (mkCpr _ eu) eq =
    trans (cong (_≤ᵇ 1) (eu _ (nrF (λ ())))) eq

  csePathsRel-grade : ∀ g {cenv x ps qs} →
                      (g ≢ reuseG → NonReuseIn cenv x) →
                      CsePathsRel cenv ps qs →
                      pathGradeOk g x ps ≡ true →
                      pathGradeOk g x qs ≡ true
  csePathsRel-grade _ _   cpr[]        _  = refl
  csePathsRel-grade g nrF (cpr∷ ep es) eq =
    ∧-intro (csePathRel-grade1 g nrF ep (∧-elim1 _ _ eq))
            (csePathsRel-grade g nrF es (∧-elim2 _ _ eq))

  nonReuse-head-grade : ∀ x l g cenv → g ≢ reuseG → NonReuseIn ((x , l , g) ∷ cenv) x
  nonReuse-head-grade _ _ reuseG  _    neq = ⊥-elim (neq refl)
  nonReuse-head-grade x l linearG cenv _   = nonReuse-head-linear x l cenv
  nonReuse-head-grade x l affineG cenv _   = nonReuse-head-affine x l cenv

  varCase : ∀ {cenv x} (l : Layout) → l ≢ erasedL → ∀ g →
            lookupEnv cenv x ≡ just (l , g) →
            nullBool (if Muro.IR.Check.isRestrictedGrade g then x ∷ [] else []) ≡ true →
            CsePathsRel cenv ((liveP , u1 x) ∷ []) ((liveP , u0) ∷ [])
  varCase {cenv} {x} l l≢ g lk eqUnr = cpr∷ (mkCpr refl step) cpr[]
    where
    g≡r : g ≡ reuseG
    g≡r = checkG g eqUnr
      where
      checkG : ∀ gr →
               nullBool (if Muro.IR.Check.isRestrictedGrade gr then x ∷ [] else []) ≡ true →
               gr ≡ reuseG
      checkG reuseG  _  = refl
      checkG linearG ()
      checkG affineG ()

    step : ∀ w → NonReuseIn cenv w → 0 ≡ u1 x w
    step w nr with w ≟ x
    ... | no  _   = refl
    ... | yes w≡x rewrite w≡x =
      ⊥-elim (l≢ (nr l (trans lk (cong (λ gr → just (l , gr)) g≡r))))

  -- A checked list of unrestricted atoms produces a single `liveP` path
  -- with 0 uses on every `NonReuseIn cenv` variable.
  checkAtom-unres : ∀ ctx cenv {a} → IsAtom a →
                    proj₂ (checkTm ctx cenv a) ≡ true →
                    nullBool (restrictedFree cenv [] a) ≡ true →
                    CsePathsRel cenv (proj₁ (checkTm ctx cenv a)) ((liveP , u0) ∷ [])
  checkAtom-unres _ cenv (atVar {x}) okTm unr with lookupEnv cenv x in eqL | okTm
  ... | nothing            | ()
  ... | just (erasedL , _) | ()
  ... | just (natL       , g) | _ = varCase natL       (λ ()) g eqL unr
  ... | just (unitL      , g) | _ = varCase unitL      (λ ()) g eqL unr
  ... | just (opaqueL    , g) | _ = varCase opaqueL    (λ ()) g eqL unr
  ... | just (pairL a b  , g) | _ = varCase (pairL a b) (λ ()) g eqL unr
  ... | just (streamL a  , g) | _ = varCase (streamL a) (λ ()) g eqL unr
  ... | just (dataL d    , g) | _ = varCase (dataL d)  (λ ()) g eqL unr
  ... | just (u8L        , g) | _ = varCase u8L        (λ ()) g eqL unr
  ... | just (u32L       , g) | _ = varCase u32L       (λ ()) g eqL unr
  ... | just (u64L       , g) | _ = varCase u64L       (λ ()) g eqL unr
  ... | just (i64L       , g) | _ = varCase i64L       (λ ()) g eqL unr
  ... | just (wboolL     , g) | _ = varCase wboolL     (λ ()) g eqL unr
  ... | just (optL a     , g) | _ = varCase (optL a)   (λ ()) g eqL unr
  checkAtom-unres _ cenv atZe  _ _ = csePathsRel-refl cenv _
  checkAtom-unres _ cenv atTt  _ _ = csePathsRel-refl cenv _
  checkAtom-unres _ cenv atCon _ _ = csePathsRel-refl cenv _
  checkAtom-unres _ cenv atWrd _ _ = csePathsRel-refl cenv _

  checkSeq-allAtom-unres : ∀ ctx cenv {as} → AllAtom as →
                           proj₂ (checkSeq ctx cenv as) ≡ true →
                           nullBool (restrictedFreeList cenv [] as) ≡ true →
                           CsePathsRel cenv (proj₁ (checkSeq ctx cenv as)) ((liveP , u0) ∷ [])
  checkSeq-allAtom-unres _   cenv aa[] _ _ = csePathsRel-refl cenv _
  checkSeq-allAtom-unres ctx cenv (aa∷ {t} {ts} a as) okSeq unr =
    let okT  = ∧-elim1 (proj₂ (checkTm ctx cenv t)) _ okSeq
        okTs = ∧-elim2 (proj₂ (checkTm ctx cenv t)) _ okSeq
        eqSp = trans (sym (Muro.Tower.IR.Check.nullBool-++ (restrictedFree cenv [] t) (restrictedFreeList cenv [] ts))) unr
        unrT  = ∧-elim1 (nullBool (restrictedFree cenv [] t)) _ eqSp
        unrTs = ∧-elim2 (nullBool (restrictedFree cenv [] t)) _ eqSp
        r₁   = checkAtom-unres ctx cenv a okT unrT
        r₂   = checkSeq-allAtom-unres ctx cenv as okTs unrTs
        rSeq = csePathsRel-seq r₁ r₂
    in csePathsRel-trans rSeq (cpr∷ (mkCpr refl (λ _ _ → refl)) cpr[])

  u0-to-reuseVar : ∀ {cenv x₀ l₀} →
                   l₀ ≢ erasedL →
                   lookupEnv cenv x₀ ≡ just (l₀ , reuseG) →
                   CsePathsRel cenv ((liveP , u0) ∷ []) ((liveP , u1 x₀) ∷ [])
  u0-to-reuseVar {cenv} {x₀} {l₀} l₀≢ lk = cpr∷ (mkCpr refl step) cpr[]
    where
    step : ∀ w → NonReuseIn cenv w → u1 x₀ w ≡ 0
    step w nr with w ≟ x₀
    ... | no  _    = refl
    ... | yes w≡x₀ rewrite w≡x₀ = ⊥-elim (l₀≢ (nr l₀ lk))

  zipCallArgsOk-cse : ∀ ctx cenv avail args ps → AvailChk ctx cenv avail →
                      Muro.IR.Check.zipCallArgsOk ctx cenv args ps ≡ true →
                      Muro.IR.Check.zipCallArgsOk ctx cenv (cseList ctx cenv avail args) ps ≡ true
  zipCallArgsOk-cse _   _    _     []       _                  _   _  = refl
  zipCallArgsOk-cse _   _    _     (_ ∷ _)  []                 _   _  = refl
  zipCallArgsOk-cse ctx cenv avail (a ∷ as) ((_ , pl , pg) ∷ ps) chk eq
    rewrite inferLay-cse ctx cenv avail a chk =
    let agOk  = ∧-elim1 (Muro.IR.Check.layoutAgree (inferLay ctx cenv a) pl) _ eq
        r1    = ∧-elim2 (Muro.IR.Check.layoutAgree (inferLay ctx cenv a) pl) _ eq
        capOk = ∧-elim1 (reuseCaptureOk pg a cenv pl) _ r1
        rest  = ∧-elim2 (reuseCaptureOk pg a cenv pl) _ r1
    in ∧-intro agOk
         (∧-intro (reuseCaptureOk-cse ctx cenv avail pg a pl chk capOk)
                  (zipCallArgsOk-cse ctx cenv avail as ps chk rest))

  length-cseList : ∀ ctx cenv avail args →
                   Data.List.Base.length (cseList ctx cenv avail args) ≡ Data.List.Base.length args
  length-cseList _   _    _     []       = refl
  length-cseList ctx cenv avail (_ ∷ as) = cong suc (length-cseList ctx cenv avail as)

  callTargetOk-cse : ∀ ctx cenv avail args mf → AvailChk ctx cenv avail →
                     callTargetOk ctx cenv args mf ≡ true →
                     callTargetOk ctx cenv (cseList ctx cenv avail args) mf ≡ true
  callTargetOk-cse _   _    _     _    nothing       _   ()
  callTargetOk-cse ctx cenv avail args (just callee) chk eq
    rewrite length-cseList ctx cenv avail args =
    ∧-intro (∧-elim1 _ _ eq)
            (zipCallArgsOk-cse ctx cenv avail args (Fun.params callee) chk (∧-elim2 _ _ eq))

  zipCtorArgsOk-cse : ∀ ctx cenv avail args fs → AvailChk ctx cenv avail →
                      Muro.IR.Check.zipCtorArgsOk ctx cenv args fs ≡ true →
                      Muro.IR.Check.zipCtorArgsOk ctx cenv (cseList ctx cenv avail args) fs ≡ true
  zipCtorArgsOk-cse _   _    _     []       _              _   _  = refl
  zipCtorArgsOk-cse _   _    _     (_ ∷ _)  []             _   _  = refl
  zipCtorArgsOk-cse ctx cenv avail (a ∷ as) ((fl , fg) ∷ fs) chk eq
    rewrite inferLay-cse ctx cenv avail a chk =
    let agOk  = ∧-elim1 (Muro.IR.Check.layoutAgree (inferLay ctx cenv a) fl) _ eq
        r1    = ∧-elim2 (Muro.IR.Check.layoutAgree (inferLay ctx cenv a) fl) _ eq
        capOk = ∧-elim1 (reuseCaptureOk fg a cenv fl) _ r1
        rest  = ∧-elim2 (reuseCaptureOk fg a cenv fl) _ r1
    in ∧-intro agOk
         (∧-intro (reuseCaptureOk-cse ctx cenv avail fg a fl chk capOk)
                  (zipCtorArgsOk-cse ctx cenv avail as fs chk rest))

  ctorArgsOk-cse : ∀ ctx cenv avail d c args → AvailChk ctx cenv avail →
                   ctorArgsOk ctx cenv d c args ≡ true →
                   ctorArgsOk ctx cenv d c (cseList ctx cenv avail args) ≡ true
  ctorArgsOk-cse ctx cenv avail d c args chk eq with CheckCtx.book ctx
  ... | nothing = refl
  ... | just db with Muro.IR.Check.ctorFields (just db) d c
  ...   | just fs rewrite length-cseList ctx cenv avail args =
          ∧-intro (∧-elim1 _ _ eq)
                  (zipCtorArgsOk-cse ctx cenv avail args fs chk (∧-elim2 _ _ eq))
  ...   | nothing with d ≟ "Atom"
  ...     | yes _ rewrite length-cseList ctx cenv avail args = eq
  ...     | no  _ = eq

  streamCapsOk-cse : ∀ ctx cenv avail caps ps → AvailChk ctx cenv avail →
                     streamCapsOk cenv caps ps ≡ true →
                     streamCapsOk cenv (cseCaps ctx cenv avail caps) ps ≡ true
  streamCapsOk-cse _   _    _     []            _                    _   _  = refl
  streamCapsOk-cse _   _    _     (_ ∷ _)       []                   _   _  = refl
  streamCapsOk-cse ctx cenv avail ((_ , t) ∷ cs) ((_ , pl , pg) ∷ ps) chk eq =
    ∧-intro (reuseCaptureOk-cse ctx cenv avail pg t pl chk (∧-elim1 _ _ eq))
            (streamCapsOk-cse ctx cenv avail cs ps chk (∧-elim2 _ _ eq))

  streamTargetOk-cse : ∀ ctx cenv avail caps mf → AvailChk ctx cenv avail →
                       streamTargetOk cenv caps mf ≡ true →
                       streamTargetOk cenv (cseCaps ctx cenv avail caps) mf ≡ true
  streamTargetOk-cse _   _    _     _    nothing       _   ()
  streamTargetOk-cse ctx cenv avail caps (just callee) chk eq =
    streamCapsOk-cse ctx cenv avail caps (Fun.params callee) chk eq

  mapArmTag-cse : ∀ ctx cenv avail s sl as →
                  map Muro.IR.Check.armTag (cseArms ctx cenv avail s sl as) ≡ map Muro.IR.Check.armTag as
  mapArmTag-cse _   _    _     _ _  []                  = refl
  mapArmTag-cse ctx cenv avail s sl (arm tg _ _ ∷ rest) = cong (tg ∷_) (mapArmTag-cse ctx cenv avail s sl rest)

  exhaustOk-cseArms : ∀ book sl arms ctx cenv avail s →
                      exhaustOk book sl (cseArms ctx cenv avail s sl arms) ≡ exhaustOk book sl arms
  exhaustOk-cseArms book sl arms ctx cenv avail s
    with Muro.IR.Check.expectedTags book sl
  ... | nothing = refl
  ... | just _  rewrite mapArmTag-cse ctx cenv avail s sl arms = refl

  checkTm-var-live : ∀ ctx cenv x {l g} → l ≢ erasedL →
                     lookupEnv cenv x ≡ just (l , g) →
                     checkTm ctx cenv (Var x) ≡ (((liveP , u1 x) ∷ []) , true)
  checkTm-var-live _ cenv x {erasedL}     neq _  = ⊥-elim (neq refl)
  checkTm-var-live _ cenv x {natL}        _   lk rewrite lk = refl
  checkTm-var-live _ cenv x {unitL}       _   lk rewrite lk = refl
  checkTm-var-live _ cenv x {opaqueL}     _   lk rewrite lk = refl
  checkTm-var-live _ cenv x {pairL _ _}   _   lk rewrite lk = refl
  checkTm-var-live _ cenv x {streamL _}   _   lk rewrite lk = refl
  checkTm-var-live _ cenv x {dataL _}     _   lk rewrite lk = refl
  checkTm-var-live _ cenv x {u8L}         _   lk rewrite lk = refl
  checkTm-var-live _ cenv x {u32L}        _   lk rewrite lk = refl
  checkTm-var-live _ cenv x {u64L}        _   lk rewrite lk = refl
  checkTm-var-live _ cenv x {i64L}        _   lk rewrite lk = refl
  checkTm-var-live _ cenv x {wboolL}      _   lk rewrite lk = refl
  checkTm-var-live _ cenv x {optL _}      _   lk rewrite lk = refl

  mutual
    checkTm-cse : ∀ ctx cenv avail t → AvailChk ctx cenv avail →
                  proj₂ (checkTm ctx cenv t) ≡ true →
                  proj₂ (checkTm ctx cenv (cseTm ctx cenv avail t)) ≡ true ×
                  CsePathsRel cenv (proj₁ (checkTm ctx cenv t))
                                   (proj₁ (checkTm ctx cenv (cseTm ctx cenv avail t)))
    checkTm-cse ctx cenv _ (Var x) _ okTm = okTm , csePathsRel-refl cenv (proj₁ (checkTm ctx cenv (Var x)))
    checkTm-cse _   cenv _ Ze      _ _    = refl , csePathsRel-refl cenv _
    checkTm-cse _   cenv _ Tt      _ _    = refl , csePathsRel-refl cenv _
    checkTm-cse _   cenv _ Abort   _ _    = refl , csePathsRel-refl cenv _
    checkTm-cse ctx cenv avail (Let x lay g val body) chk okTm with isErasedLay lay
    ... | yes refl =
      let valOk        = ∧-elim1 (Muro.IR.Check.isZe? val) _ okTm
          r1           = ∧-elim2 (Muro.IR.Check.isZe? val) _ okTm
          cenv₁        = (x , erasedL , g) ∷ cenv
          bpaths , bok = checkTm ctx cenv₁ body
          bok≡         = ∧-elim1 bok _ r1
          unOk         = ∧-elim2 bok _ r1
          bok′ , relB  = checkTm-cse ctx cenv₁ (killVar x avail) body
                           (availChk-killVar x erasedL g chk) bok≡
          unOk′        = csePathsRel-unused (nonReuse-head-erased x g cenv) relB unOk
      in ∧-intro valOk (∧-intro bok′ unOk′)
       , csePathsRel-drop x erasedL g relB
    ... | no lay≢
          rewrite cseTm-live ctx cenv avail x g val body lay≢
                | Muro.Tower.IR.Check.checkTm-live-unfold ctx cenv x lay g
                    (cseTm ctx cenv avail val)
                    (cseTm ctx ((x , lay , g) ∷ cenv)
                       (recordCall ctx cenv x lay g (cseTm ctx cenv avail val) (killVar x avail)) body)
                    lay≢
                | Muro.Tower.IR.Check.checkTm-live-unfold ctx cenv x lay g val body lay≢ =
      let vpaths , vok = checkTm ctx cenv val
          cenv₁        = (x , lay , g) ∷ cenv
          bpaths , bok = checkTm ctx cenv₁ body
          liveOk       = ∧-elim1 (Muro.IR.Check.liveLayOk lay) _ okTm
          r1           = ∧-elim2 (Muro.IR.Check.liveLayOk lay) _ okTm
          vok≡         = ∧-elim1 vok _ r1
          r2           = ∧-elim2 vok _ r1
          layOk        = ∧-elim1 (Muro.IR.Check.layoutAgree (inferLay ctx cenv val) lay) _ r2
          r3           = ∧-elim2 (Muro.IR.Check.layoutAgree (inferLay ctx cenv val) lay) _ r2
          capOk        = ∧-elim1 (reuseCaptureOk g val cenv lay) _ r3
          r4           = ∧-elim2 (reuseCaptureOk g val cenv lay) _ r3
          bok≡         = ∧-elim1 bok _ r4
          gOk          = ∧-elim2 bok _ r4
          vok′ , relV  = checkTm-cse ctx cenv avail val chk vok≡
          val′         = cseTm ctx cenv avail val
          layOk′       = trans (cong (λ l → Muro.IR.Check.layoutAgree l lay)
                                     (inferLay-cse ctx cenv avail val chk)) layOk
          capOk′       = reuseCaptureOk-cse ctx cenv avail g val lay chk capOk
          av₂          = recordCall ctx cenv x lay g val′ (killVar x avail)
          chk₂         = availChk-recordCall x lay g val′ lay≢ (availChk-killVar x lay g chk)
          bok′ , relB  = checkTm-cse ctx cenv₁ av₂ body chk₂ bok≡
          gOk′         = csePathsRel-grade g (nonReuse-head-grade x lay g cenv) relB gOk
      in ∧-intro liveOk (∧-intro vok′ (∧-intro layOk′ (∧-intro capOk′ (∧-intro bok′ gOk′))))
       , csePathsRel-seq relV (csePathsRel-drop x lay g relB)
    checkTm-cse ctx cenv avail (Letp a b e body) chk okTm
      rewrite inferLay-cse ctx cenv avail e chk =
      let epaths , eok = checkTm ctx cenv e
          la , lb      = pairLayouts (inferLay ctx cenv e)
          cenv′        = (b , lb , affineG) ∷ (a , la , affineG) ∷ cenv
          bpaths , bok = checkTm ctx cenv′ body
          eok≡         = ∧-elim1 eok _ okTm
          r1           = ∧-elim2 eok _ okTm
          bok≡         = ∧-elim1 bok _ r1
          r2           = ∧-elim2 bok _ r1
          gbOk         = ∧-elim1 (pathGradeOk affineG b bpaths) _ r2
          gaOk         = ∧-elim2 (pathGradeOk affineG b bpaths) _ r2
          eok′ , relE  = checkTm-cse ctx cenv avail e chk eok≡
          chk′         = availChk-killVar b lb affineG (availChk-killVar a la affineG chk)
          bok′ , relB  = checkTm-cse ctx cenv′ (killVar b (killVar a avail)) body chk′ bok≡
          gbOk′        = csePathsRel-grade affineG (nonReuse-head-grade b lb affineG _) relB gbOk
          relB₁        = csePathsRel-drop b lb affineG relB
          gaOk′        = csePathsRel-grade affineG (nonReuse-head-grade a la affineG _) relB₁ gaOk
          relB₂        = csePathsRel-drop a la affineG relB₁
      in ∧-intro eok′ (∧-intro bok′ (∧-intro gbOk′ gaOk′))
       , csePathsRel-seq relE relB₂
    checkTm-cse ctx cenv avail (Su u)     chk okTm = checkTm-cse ctx cenv avail u chk okTm
    checkTm-cse ctx cenv avail (Uncons u) chk okTm = checkTm-cse ctx cenv avail u chk okTm
    checkTm-cse ctx cenv avail (Pair a b) chk okTm =
      let oa = ∧-elim1 (proj₂ (checkTm ctx cenv a)) _ okTm
          ob = ∧-elim2 (proj₂ (checkTm ctx cenv a)) _ okTm
          oa′ , relA = checkTm-cse ctx cenv avail a chk oa
          ob′ , relB = checkTm-cse ctx cenv avail b chk ob
      in ∧-intro oa′ ob′ , csePathsRel-seq relA relB
    checkTm-cse ctx cenv avail (Wrd lay _ ts) chk okTm =
      let lOk = ∧-elim1 (Muro.IR.Check.liveLayOk lay) _ okTm
          sOk = ∧-elim2 (Muro.IR.Check.liveLayOk lay) _ okTm
          sOk′ , relS = checkSeq-cse ctx cenv avail ts chk sOk
      in ∧-intro lOk sOk′ , relS
    checkTm-cse ctx cenv avail (Call fname args) chk okTm =
      let esOk  = ∧-elim1 (proj₂ (checkSeq ctx cenv args)) _ okTm
          tgOk  = ∧-elim2 (proj₂ (checkSeq ctx cenv args)) _ okTm
          esOk′ , relArgs = checkSeq-cse ctx cenv avail args chk esOk
          args′ = cseList ctx cenv avail args
      in stepHit (lookupAvail avail fname args′) refl esOk′ relArgs tgOk
      where
      args′ = cseList ctx cenv avail args

      stepHit : ∀ m → lookupAvail avail fname args′ ≡ m →
                proj₂ (checkSeq ctx cenv args′) ≡ true →
                CsePathsRel cenv (proj₁ (checkSeq ctx cenv args)) (proj₁ (checkSeq ctx cenv args′)) →
                callTargetOk ctx cenv args (resolve (CheckCtx.funs ctx) fname) ≡ true →
                proj₂ (checkTm ctx cenv (cseCallHit fname args′ m)) ≡ true ×
                CsePathsRel cenv (proj₁ (checkSeq ctx cenv args))
                  (proj₁ (checkTm ctx cenv (cseCallHit fname args′ m)))
      stepHit nothing   _   esOk′ relArgs tgOk =
        ∧-intro esOk′ (callTargetOk-cse ctx cenv avail args (resolve (CheckCtx.funs ctx) fname) chk tgOk)
        , relArgs
      stepHit (just x₀) eqL esOk′ relArgs _ =
        let allA , unr , lk , ne = lookupAvail-chk chk eqL
            relToU0 = checkSeq-allAtom-unres ctx cenv allA esOk′ unr
            relToX₀ = u0-to-reuseVar ne lk
        in stepVar x₀ ne lk (csePathsRel-trans relArgs (csePathsRel-trans relToU0 relToX₀))
        where
        stepVar : ∀ x {l} → l ≢ erasedL →
                  lookupEnv cenv x ≡ just (l , reuseG) →
                  CsePathsRel cenv (proj₁ (checkSeq ctx cenv args)) ((liveP , u1 x) ∷ []) →
                  proj₂ (checkTm ctx cenv (Var x)) ≡ true ×
                  CsePathsRel cenv (proj₁ (checkSeq ctx cenv args)) (proj₁ (checkTm ctx cenv (Var x)))
        stepVar x ne lk rel rewrite checkTm-var-live ctx cenv x ne lk = refl , rel
    checkTm-cse ctx cenv avail (Con d c args) chk okTm =
      let esOk  = ∧-elim1 (proj₂ (checkSeq ctx cenv args)) _ okTm
          ctOk  = ∧-elim2 (proj₂ (checkSeq ctx cenv args)) _ okTm
          esOk′ , relS = checkSeq-cse ctx cenv avail args chk esOk
      in ∧-intro esOk′ (ctorArgsOk-cse ctx cenv avail d c args chk ctOk) , relS
    checkTm-cse ctx cenv avail (Stream seed caps step) chk okTm =
      let ecOk  = ∧-elim1 (proj₂ (checkCaps ctx cenv caps)) _ okTm
          r1    = ∧-elim2 (proj₂ (checkCaps ctx cenv caps)) _ okTm
          esOk  = ∧-elim1 (proj₂ (checkTm ctx cenv seed)) _ r1
          stOk  = ∧-elim2 (proj₂ (checkTm ctx cenv seed)) _ r1
          ecOk′ , relC = checkCaps-cse ctx cenv avail caps chk ecOk
          esOk′ , relS = checkTm-cse ctx cenv avail seed chk esOk
      in ∧-intro ecOk′ (∧-intro esOk′ (streamTargetOk-cse ctx cenv avail caps (resolve (CheckCtx.funs ctx) step) chk stOk))
       , csePathsRel-seq relC relS
    checkTm-cse ctx cenv avail (Match s arms) chk okTm
      rewrite inferLayScrut-cse ctx cenv avail s chk =
      let sl    = inferLay ctx cenv s
          sok   = ∧-elim1 (proj₂ (checkTm ctx cenv s)) _ okTm
          r1    = ∧-elim2 (proj₂ (checkTm ctx cenv s)) _ okTm
          aok   = ∧-elim1 (proj₂ (checkArmsTop ctx cenv s sl arms)) _ r1
          exOk  = ∧-elim2 (proj₂ (checkArmsTop ctx cenv s sl arms)) _ r1
          sok′ , relS = checkScrut-cse ctx cenv avail s chk sok
          aok′ , relA = checkArmsTop-cse ctx cenv avail s sl arms chk aok
          exOk′ = trans (exhaustOk-cseArms (CheckCtx.book ctx) sl arms ctx cenv avail s) exOk
      in ∧-intro sok′ (∧-intro aok′ exOk′) , csePathsRel-seq relS relA

    checkScrut-cse : ∀ ctx cenv avail s → AvailChk ctx cenv avail →
                     proj₂ (checkTm ctx cenv s) ≡ true →
                     proj₂ (checkTm ctx cenv (cseScrut ctx cenv avail s)) ≡ true ×
                     CsePathsRel cenv (proj₁ (checkTm ctx cenv s))
                                      (proj₁ (checkTm ctx cenv (cseScrut ctx cenv avail s)))
    checkScrut-cse ctx cenv avail (Call fname args) chk okTm =
      let esOk = ∧-elim1 (proj₂ (checkSeq ctx cenv args)) _ okTm
          tgOk = ∧-elim2 (proj₂ (checkSeq ctx cenv args)) _ okTm
          esOk′ , relS = checkSeq-cse ctx cenv avail args chk esOk
      in ∧-intro esOk′ (callTargetOk-cse ctx cenv avail args (resolve (CheckCtx.funs ctx) fname) chk tgOk)
       , relS
    checkScrut-cse ctx cenv _     (Var x)         _   okTm = okTm , csePathsRel-refl cenv (proj₁ (checkTm ctx cenv (Var x)))
    checkScrut-cse _   cenv _     Ze              _   _    = refl , csePathsRel-refl cenv _
    checkScrut-cse _   cenv _     Tt              _   _    = refl , csePathsRel-refl cenv _
    checkScrut-cse _   cenv _     Abort           _   _    = refl , csePathsRel-refl cenv _
    checkScrut-cse ctx cenv avail (Let x l g v b) chk okTm = checkTm-cse ctx cenv avail (Let x l g v b) chk okTm
    checkScrut-cse ctx cenv avail (Letp a b e bd) chk okTm = checkTm-cse ctx cenv avail (Letp a b e bd) chk okTm
    checkScrut-cse ctx cenv avail (Su u)          chk okTm = checkTm-cse ctx cenv avail u chk okTm
    checkScrut-cse ctx cenv avail (Uncons u)      chk okTm = checkTm-cse ctx cenv avail u chk okTm
    checkScrut-cse ctx cenv avail (Pair a b)      chk okTm = checkTm-cse ctx cenv avail (Pair a b) chk okTm
    checkScrut-cse ctx cenv avail (Con d c ts)    chk okTm = checkTm-cse ctx cenv avail (Con d c ts) chk okTm
    checkScrut-cse ctx cenv avail (Wrd l o ts)    chk okTm = checkTm-cse ctx cenv avail (Wrd l o ts) chk okTm
    checkScrut-cse ctx cenv avail (Stream s c st) chk okTm = checkTm-cse ctx cenv avail (Stream s c st) chk okTm
    checkScrut-cse ctx cenv avail (Match s arms)  chk okTm = checkTm-cse ctx cenv avail (Match s arms) chk okTm

    checkSeq-cse : ∀ ctx cenv avail ts → AvailChk ctx cenv avail →
                   proj₂ (checkSeq ctx cenv ts) ≡ true →
                   proj₂ (checkSeq ctx cenv (cseList ctx cenv avail ts)) ≡ true ×
                   CsePathsRel cenv (proj₁ (checkSeq ctx cenv ts))
                                    (proj₁ (checkSeq ctx cenv (cseList ctx cenv avail ts)))
    checkSeq-cse _   cenv _     []       _   _  = refl , csePathsRel-refl cenv _
    checkSeq-cse ctx cenv avail (t ∷ ts) chk ok =
      let o₁ = ∧-elim1 (proj₂ (checkTm ctx cenv t)) _ ok
          o₂ = ∧-elim2 (proj₂ (checkTm ctx cenv t)) _ ok
          o₁′ , r₁ = checkTm-cse ctx cenv avail t chk o₁
          o₂′ , r₂ = checkSeq-cse ctx cenv avail ts chk o₂
      in ∧-intro o₁′ o₂′ , csePathsRel-seq r₁ r₂

    checkCaps-cse : ∀ ctx cenv avail cs → AvailChk ctx cenv avail →
                    proj₂ (checkCaps ctx cenv cs) ≡ true →
                    proj₂ (checkCaps ctx cenv (cseCaps ctx cenv avail cs)) ≡ true ×
                    CsePathsRel cenv (proj₁ (checkCaps ctx cenv cs))
                                     (proj₁ (checkCaps ctx cenv (cseCaps ctx cenv avail cs)))
    checkCaps-cse _   cenv _     []            _   _  = refl , csePathsRel-refl cenv _
    checkCaps-cse ctx cenv avail ((_ , t) ∷ cs) chk ok =
      let o₁ = ∧-elim1 (proj₂ (checkTm ctx cenv t)) _ ok
          o₂ = ∧-elim2 (proj₂ (checkTm ctx cenv t)) _ ok
          o₁′ , r₁ = checkTm-cse ctx cenv avail t chk o₁
          o₂′ , r₂ = checkCaps-cse ctx cenv avail cs chk o₂
      in ∧-intro o₁′ o₂′ , csePathsRel-seq r₁ r₂

    checkArmsTop-cse : ∀ ctx cenv avail s sl arms → AvailChk ctx cenv avail →
                       proj₂ (checkArmsTop ctx cenv s sl arms) ≡ true →
                       proj₂ (checkArmsTop ctx cenv (cseScrut ctx cenv avail s) sl (cseArms ctx cenv avail s sl arms)) ≡ true ×
                       CsePathsRel cenv (proj₁ (checkArmsTop ctx cenv s sl arms))
                                        (proj₁ (checkArmsTop ctx cenv (cseScrut ctx cenv avail s) sl (cseArms ctx cenv avail s sl arms)))
    checkArmsTop-cse _   cenv _     _ _  []                  _   _  = refl , csePathsRel-refl cenv _
    checkArmsTop-cse ctx cenv avail s sl (arm tg ns tm ∷ as) chk ok =
      checkArmsNE-cse ctx cenv avail s sl (arm tg ns tm ∷ as) chk ok

    checkArmsNE-cse : ∀ ctx cenv avail s sl arms → AvailChk ctx cenv avail →
                      proj₂ (checkArmsNE ctx cenv s sl arms) ≡ true →
                      proj₂ (checkArmsNE ctx cenv (cseScrut ctx cenv avail s) sl (cseArms ctx cenv avail s sl arms)) ≡ true ×
                      CsePathsRel cenv (proj₁ (checkArmsNE ctx cenv s sl arms))
                                       (proj₁ (checkArmsNE ctx cenv (cseScrut ctx cenv avail s) sl (cseArms ctx cenv avail s sl arms)))
    checkArmsNE-cse _   cenv _     _ _  []                  _   _  = refl , cpr[]
    checkArmsNE-cse ctx cenv avail s sl (arm tg ns tm ∷ as) chk ok =
      let o₁   = ∧-elim1 (proj₂ (checkOneArm ctx cenv s sl (arm tg ns tm))) _ ok
          o₂   = ∧-elim2 (proj₂ (checkOneArm ctx cenv s sl (arm tg ns tm))) _ ok
          arOk = ∧-elim1 (armArityOk (CheckCtx.book ctx) sl tg ns) _ o₁
          bdOk = ∧-elim2 (armArityOk (CheckCtx.book ctx) sl tg ns) _ o₁
          lays = armFieldLays (CheckCtx.book ctx) sl tg ns
          mgs  = armFieldGrades (CheckCtx.book ctx) cenv s sl tg
          eqMg = armFieldGrades-sameScrut (CheckCtx.book ctx) cenv (cseScrut ctx cenv avail s) s sl tg
                   (predGrade-cseScrut ctx cenv avail s)
          bdOk′ , relArm = stepArm eqMg bdOk
          o₂′   , relAs  = checkArmsNE-cse ctx cenv avail s sl as chk o₂
      in ∧-intro (∧-intro arOk bdOk′) o₂′ , csePathsRel-++ relArm relAs
      where
      lays = armFieldLays (CheckCtx.book ctx) sl tg ns
      mgs  = armFieldGrades (CheckCtx.book ctx) cenv s sl tg
      mgs′ = armFieldGrades (CheckCtx.book ctx) cenv (cseScrut ctx cenv avail s) sl tg

      stepArm : mgs′ ≡ mgs →
                proj₂ (checkArmBinders ctx cenv ns lays mgs tm) ≡ true →
                proj₂ (checkArmBinders ctx cenv ns lays mgs′
                         (cseTm ctx (pushArmEnv cenv ns lays mgs) (killVars ns avail) tm)) ≡ true ×
                CsePathsRel cenv (proj₁ (checkArmBinders ctx cenv ns lays mgs tm))
                  (proj₁ (checkArmBinders ctx cenv ns lays mgs′
                            (cseTm ctx (pushArmEnv cenv ns lays mgs) (killVars ns avail) tm)))
      stepArm eqMg bdOk rewrite eqMg =
        checkArmBinders-cse ctx cenv avail ns lays mgs tm chk bdOk

    checkArmBinders-cse : ∀ ctx cenv avail ns lays mgs tm → AvailChk ctx cenv avail →
                          proj₂ (checkArmBinders ctx cenv ns lays mgs tm) ≡ true →
                          proj₂ (checkArmBinders ctx cenv ns lays mgs
                                   (cseTm ctx (pushArmEnv cenv ns lays mgs) (killVars ns avail) tm)) ≡ true ×
                          CsePathsRel cenv (proj₁ (checkArmBinders ctx cenv ns lays mgs tm))
                            (proj₁ (checkArmBinders ctx cenv ns lays mgs
                                      (cseTm ctx (pushArmEnv cenv ns lays mgs) (killVars ns avail) tm)))
    checkArmBinders-cse ctx cenv avail [] _ _ tm chk ok =
      checkTm-cse ctx cenv avail tm chk ok
    checkArmBinders-cse ctx cenv avail (n ∷ ns) lays nothing tm chk ok =
      let l , ls = peelLay lays
          ok′ , rel = checkArmBinders-cse ctx ((n , l , reuseG) ∷ cenv) (killVar n avail) ns ls nothing tm
                        (availChk-killVar n l reuseG chk) ok
      in ok′ , csePathsRel-drop n l reuseG rel
    checkArmBinders-cse ctx cenv avail (n ∷ ns) lays (just []) tm chk ok =
      let l , ls = peelLay lays
          ok′ , rel = checkArmBinders-cse ctx ((n , l , reuseG) ∷ cenv) (killVar n avail) ns ls (just []) tm
                        (availChk-killVar n l reuseG chk) ok
      in ok′ , csePathsRel-drop n l reuseG rel
    checkArmBinders-cse ctx cenv avail (n ∷ ns) lays (just (g ∷ gs)) tm chk ok =
      let l , ls   = peelLay lays
          cenv₁    = (n , l , g) ∷ cenv
          ps , bOk = checkArmBinders ctx cenv₁ ns ls (just gs) tm
          bOk≡     = ∧-elim1 bOk _ ok
          gOk      = ∧-elim2 bOk _ ok
          bOk′ , rel = checkArmBinders-cse ctx cenv₁ (killVar n avail) ns ls (just gs) tm
                         (availChk-killVar n l g chk) bOk≡
          gOk′     = csePathsRel-grade g (nonReuse-head-grade n l g cenv) rel gOk
      in ∧-intro bOk′ gOk′ , csePathsRel-drop n l g rel

  pushParams-skip : ∀ env ps n → memStr n (map proj₁ ps) ≡ false →
                    lookupEnv (Muro.IR.Check.pushParams env ps) n ≡ lookupEnv env n
  pushParams-skip _   []                 _ _  = refl
  pushParams-skip env ((x , l , g) ∷ ps) n eq with n ≟ x | eq
  ... | yes _  | ()
  ... | no n≢x | eq′ =
    trans (pushParams-skip ((x , l , g) ∷ env) ps n eq′)
          (lookupEnv-skip n x l g env n≢x)

  paramsGradeOk-cse : ∀ env ps {qs₁ qs₂} →
                      Muro.IR.Check.noDupStrings (map proj₁ ps) ≡ true →
                      CsePathsRel (Muro.IR.Check.pushParams env ps) qs₁ qs₂ →
                      Muro.IR.Check.paramsGradeOk ps qs₁ ≡ true →
                      Muro.IR.Check.paramsGradeOk ps qs₂ ≡ true
  paramsGradeOk-cse _   []                 _    _   _  = refl
  paramsGradeOk-cse env ((n , l , g) ∷ ps) {qs₁} ndOk rel eq =
    let notIn  = not-true⇒false (∧-elim1 (not (memStr n (map proj₁ ps))) _ ndOk)
        ndRest = ∧-elim2 (not (memStr n (map proj₁ ps))) _ ndOk
        g₁     = ∧-elim1 (pathGradeOk g n qs₁) _ eq
        gRest  = ∧-elim2 (pathGradeOk g n qs₁) _ eq
        lkN    = trans (pushParams-skip ((n , l , g) ∷ env) ps n notIn)
                       (lookupEnv-hit n l g env)
    in ∧-intro (csePathsRel-grade g (nrFromLk (Muro.IR.Check.pushParams ((n , l , g) ∷ env) ps) lkN) rel g₁)
               (paramsGradeOk-cse ((n , l , g) ∷ env) ps ndRest rel gRest)
    where
    nrFromLk : ∀ ce → lookupEnv ce n ≡ just (l , g) → g ≢ reuseG → NonReuseIn ce n
    nrFromLk _ lk g≢ _ eqR = ⊥-elim (g≢ (cong proj₂ (just-injective (trans (sym lk) eqR))))

checkFun-cse : ∀ book prog f →
               checkFun (mkCtx prog book) f ≡ true →
               checkFun (mkCtx (cseProg book prog) book) (cseFun (mkCtx prog book) f) ≡ true
checkFun-cse book prog (fn name exp ps ret body) okF =
  let ctx   = mkCtx prog book
      ctx′  = mkCtx (cseProg book prog) book
      env₀  = paramsToEnv ps
      pWf   = ∧-elim1 (Muro.IR.Check.paramsWf ps) _ okF
      r1    = ∧-elim2 (Muro.IR.Check.paramsWf ps) _ okF
      rLive = ∧-elim1 (Muro.IR.Check.liveLayOk ret) _ r1
      r2    = ∧-elim2 (Muro.IR.Check.liveLayOk ret) _ r1
      bok   = ∧-elim1 (proj₂ (checkTm ctx env₀ body)) _ r2
      r3    = ∧-elim2 (proj₂ (checkTm ctx env₀ body)) _ r2
      pgOk  = ∧-elim1 (Muro.IR.Check.paramsGradeOk ps (proj₁ (checkTm ctx env₀ body))) _ r3
      retOk = ∧-elim2 (Muro.IR.Check.paramsGradeOk ps (proj₁ (checkTm ctx env₀ body))) _ r3
      ndOk  = ∧-elim2 (allBool (λ p → Muro.IR.Check.liveLayOk (proj₁ (proj₂ p))) ps) _ pWf
      body′ = cseTm ctx env₀ [] body
      bok₁ , rel = checkTm-cse ctx env₀ [] body ac[] bok
      pgOk₁ = paramsGradeOk-cse [] ps ndOk rel pgOk
      retOk₁ = trans (cong (λ l → Muro.IR.Check.layoutAgree l ret)
                           (trans (inferLay-cseCtx book prog env₀ body′)
                                  (inferLay-cse ctx env₀ [] body ac[])))
                     retOk
  in stepCtx (checkTm-cseCtx book prog env₀ body′) bok₁ pgOk₁ retOk₁
  where
  ctx   = mkCtx prog book
  ctx′  = mkCtx (cseProg book prog) book
  env₀  = paramsToEnv ps
  body′ = cseTm ctx env₀ [] body
  pWf   = ∧-elim1 (Muro.IR.Check.paramsWf ps) _ okF
  rLive = ∧-elim1 (Muro.IR.Check.liveLayOk ret) _ (∧-elim2 (Muro.IR.Check.paramsWf ps) _ okF)

  stepCtx : checkTm ctx′ env₀ body′ ≡ checkTm ctx env₀ body′ →
            proj₂ (checkTm ctx env₀ body′) ≡ true →
            Muro.IR.Check.paramsGradeOk ps (proj₁ (checkTm ctx env₀ body′)) ≡ true →
            Muro.IR.Check.layoutAgree (inferLay ctx′ env₀ body′) ret ≡ true →
            checkFun ctx′ (fn name exp ps ret body′) ≡ true
  stepCtx eqTm b₁ pg₁ r₁ rewrite eqTm =
    ∧-intro pWf (∧-intro rLive (∧-intro b₁ (∧-intro pg₁ r₁)))

-- Unconditional `Muro.IR.Check` preservation across `cseProg`.
checkProg-cse : ∀ (book : Maybe DataBook) (prog : List Fun) →
                checkProg book prog ≡ true →
                checkProg book (cseProg book prog) ≡ true
checkProg-cse book prog okP =
  let bOk  = ∧-elim1 (Muro.IR.Check.bookWf book) _ okP
      fsOk = ∧-elim2 (Muro.IR.Check.bookWf book) _ okP
  in ∧-intro bOk (go prog fsOk)
  where
  go : ∀ fs → allBool (checkFun (mkCtx prog book)) fs ≡ true →
       allBool (checkFun (mkCtx (cseProg book prog) book)) (map (cseFun (mkCtx prog book)) fs) ≡ true
  go []       _  = refl
  go (f ∷ fs) eq =
    ∧-intro (checkFun-cse book prog f (∧-elim1 (checkFun (mkCtx prog book) f) _ eq))
            (go fs (∧-elim2 (checkFun (mkCtx prog book) f) _ eq))

------------------------------------------------------------------------
-- 3-Layer Vertical `Muro.Tower` Composition:
--   `Core 0`  ←(elabSpan)─  `Muro.IR`  ←(anfTypedSpan)─  `Muro.IR (Typed ANF)`
--                                      ←(cseSpan)─       `Muro.IR (ANF + CSE)`
------------------------------------------------------------------------

anfTypedLowerProg : Maybe DataBook → List Fun → AnfProg
anfTypedLowerProg book prog =
  anfTypedProg book prog , anfTypedProg-inTail book prog

cseLowerProg : Maybe DataBook → AnfProg → AnfProg
cseLowerProg book (prog , pf) =
  cseProg book prog , cseProg-inTail book pf

-- Layer 2 (typed): Typed ANF pass span `AnfIRSys efuel (anfTypedLowerProg book prog) ⇀ IRSys efuel prog`.
data AnfTypedObs : Set where
  atoTerm : (ir : Term) → AnfTypedObs
  atoVal  : Val → AnfTypedObs

data AnfTypedObsStep (book : Maybe DataBook) (efuel : ℕ) (prog : List Fun) :
                     AnfTypedObs → AnfTypedObs → Set where
  atoStep : ∀ {ir v} →
            ev efuel prog [] ir ≡ just v →
            AnfTypedObsStep book efuel prog (atoTerm ir) (atoVal v)

anfTypedSpan : (book : Maybe DataBook) (efuel : ℕ) (prog : List Fun) →
               Span (AnfIRSys efuel (anfTypedLowerProg book prog)) (IRSys efuel prog)
anfTypedSpan book efuel prog = mkSpan
  (mkSys AnfTypedObs (AnfTypedObsStep book efuel prog))
  (mkMor (λ { (atoTerm ir) →
                let ctx = mkCtx prog book
                in inj₁ (anfTypedTerm ctx ir , anfTyped-inTail ctx ir)
            ; (atoVal v) → inj₂ v })
         (λ { (atoStep {ir} eqIR) →
                oneStep (anfEval (trans (anfTyped-ev-closed book efuel prog ir) eqIR)) }))
  (mkMor (λ { (atoTerm ir) → inj₁ ir ; (atoVal v) → inj₂ v })
         (λ { (atoStep eqIR) → oneStep (irEval eqIR) }))

anfTypedSpan-forwardSim : ∀ {book efuel prog} → ForwardSim (anfTypedSpan book efuel prog)
anfTypedSpan-forwardSim {book} {efuel} {prog} {o₁ = atoTerm ir} (anfEval eqAnf) =
  atoVal _ , oneStep (atoStep (trans (sym (anfTyped-ev-closed book efuel prog ir)) eqAnf)) , refl

anfTypedSpan-complete : ∀ {book efuel prog} → Complete (anfTypedSpan book efuel prog)
anfTypedSpan-complete {o₁ = atoTerm _} (irEval eqIR) =
  atoVal _ , oneStep (atoStep eqIR) , refl

-- Layer 3: Post-ANF pure-call CSE span `AnfIRSys efuel (cseLowerProg book aprog) ⇀ AnfIRSys efuel aprog`.
data CseObs : Set where
  coTerm : (at : AnfTerm) → CseObs
  coVal  : Val → CseObs

data CseObsStep (efuel : ℕ) (aprog : AnfProg) : CseObs → CseObs → Set where
  coStep : ∀ {at v} →
           ev efuel (proj₁ aprog) [] (proj₁ at) ≡ just v →
           CseObsStep efuel aprog (coTerm at) (coVal v)

cseSpan : (book : Maybe DataBook) (efuel : ℕ) (aprog : AnfProg) →
          Span (AnfIRSys efuel (cseLowerProg book aprog)) (AnfIRSys efuel aprog)
cseSpan book efuel aprog@(prog , _) = mkSpan
  (mkSys CseObs (CseObsStep efuel aprog))
  (mkMor (λ { (coTerm (ir , pf)) →
                let ctx = mkCtx prog book
                in inj₁ (cseTerm ctx ir , cse-inTail ctx [] [] pf)
            ; (coVal v) → inj₂ v })
         (λ { (coStep {ir , _} eqAnf) →
                oneStep (anfEval (trans (cse-ev-closed book efuel prog ir) eqAnf)) }))
  (mkMor (λ { (coTerm at) → inj₁ at ; (coVal v) → inj₂ v })
         (λ { (coStep eqAnf) → oneStep (anfEval eqAnf) }))

cseSpan-forwardSim : ∀ {book efuel aprog} → ForwardSim (cseSpan book efuel aprog)
cseSpan-forwardSim {book} {efuel} {prog , _} {o₁ = coTerm (ir , _)} (anfEval eqCse) =
  coVal _ , oneStep (coStep (trans (sym (cse-ev-closed book efuel prog ir)) eqCse)) , refl

cseSpan-complete : ∀ {book efuel aprog} → Complete (cseSpan book efuel aprog)
cseSpan-complete {o₁ = coTerm _} (anfEval eqAnf) =
  coVal _ , oneStep (coStep eqAnf) , refl

-- Composed 2-pass IR pass pipeline (`Muro.IR ⇀ Typed ANF ⇀ ANF + CSE`)
-- for ANY multi-function `prog : List Fun`.
anfToCseSpan : (book : Maybe DataBook) (efuel : ℕ) (prog : List Fun) →
               Span (AnfIRSys efuel (cseLowerProg book (anfTypedLowerProg book prog)))
                    (IRSys efuel prog)
anfToCseSpan book efuel prog =
  cseSpan book efuel (anfTypedLowerProg book prog) ∘ₛ anfTypedSpan book efuel prog

anfToCse-forwardSim : ∀ {book efuel prog} → ForwardSim (anfToCseSpan book efuel prog)
anfToCse-forwardSim {book} {efuel} {prog} =
  forwardSim-comp
    (cseSpan-forwardSim {book} {efuel} {anfTypedLowerProg book prog})
    (anfTypedSpan-forwardSim {book} {efuel} {prog})

anfToCse-complete : ∀ {book efuel prog} → Complete (anfToCseSpan book efuel prog)
anfToCse-complete {book} {efuel} {prog} =
  complete-comp
    (cseSpan-complete {book} {efuel} {anfTypedLowerProg book prog})
    (anfTypedSpan-complete {book} {efuel} {prog})

-- Composed 3-pass vertical tower (`Core 0 ⇀ Muro.IR ⇀ Typed ANF ⇀ ANF + CSE`
-- at `prog = []`, with associativity witness `coreToCse-assoc`).
coreToCseSpan : (book : Maybe DataBook) (σ : Sig) (k efuel : ℕ) →
                Span (AnfIRSys efuel (cseLowerProg book (anfTypedLowerProg book [])))
                     (CoreSys σ)
coreToCseSpan book σ k efuel =
  anfToCseSpan book efuel [] ∘ₛ elabSpan σ k efuel

coreToCse-forwardSim : ∀ {book σ k efuel} → ForwardSim (coreToCseSpan book σ k efuel)
coreToCse-forwardSim {book} {σ} {k} {efuel} =
  forwardSim-comp
    (anfToCse-forwardSim {book} {efuel} {[]})
    (elabSpan-forwardSim {σ} {k} {efuel})

coreToCse-complete : ∀ {book σ k efuel} → Complete (coreToCseSpan book σ k efuel)
coreToCse-complete {book} {σ} {k} {efuel} =
  complete-comp
    (anfToCse-complete {book} {efuel} {[]})
    (elabSpan-complete {σ} {k} {efuel})

coreToCse-assoc : ∀ (book : Maybe DataBook) (σ : Sig) (k efuel : ℕ) →
                  SpanEquiv
                    (coreToCseSpan book σ k efuel)
                    (cseSpan book efuel (anfTypedLowerProg book []) ∘ₛ
                      (anfTypedSpan book efuel [] ∘ₛ elabSpan σ k efuel))
coreToCse-assoc book σ k efuel =
  comp-assoc
    (cseSpan book efuel (anfTypedLowerProg book []))
    (anfTypedSpan book efuel [])
    (elabSpan σ k efuel)

-- End-to-end checked 2-pass IR lowering (`Typed ANF` then `CSE`):
-- preserves `InTail`, `checkProg ≡ true`, and same-fuel big-step `ev`
-- on every closed entry term `t` for any `prog : List Fun`.
lowerToCse-checked :
  ∀ (book : Maybe DataBook) (prog : List Fun) →
  checkProg book prog ≡ true →
  anfReuseSafeProg book prog ≡ true →
  let prog₁ = anfTypedProg book prog
      prog₂ = cseProg book prog₁
  in All (λ f → InTail (Fun.body f)) prog₂ ×
     (checkProg book prog₂ ≡ true) ×
     (∀ fuel t →
        ev fuel prog₂ []
           (cseTerm (mkCtx prog₁ book) (anfTypedTerm (mkCtx prog book) t))
        ≡ ev fuel prog [] t)
lowerToCse-checked book prog okP safeP =
  let prog₁ = anfTypedProg book prog
  in cseProg-inTail book (anfTypedProg-inTail book prog)
   , checkProg-cse book prog₁ (checkProg-anfTyped book prog okP safeP)
   , (λ fuel t →
        trans (cse-ev-closed book fuel prog₁ (anfTypedTerm (mkCtx prog book) t))
              (anfTyped-ev-closed book fuel prog t))

lowerToCse-checked-dataReuse :
  ∀ (book : Maybe DataBook) (prog : List Fun) →
  checkProg book prog ≡ true →
  allReuseDataProg book prog ≡ true →
  let prog₁ = anfTypedProg book prog
      prog₂ = cseProg book prog₁
  in All (λ f → InTail (Fun.body f)) prog₂ ×
     (checkProg book prog₂ ≡ true) ×
     (∀ fuel t →
        ev fuel prog₂ []
           (cseTerm (mkCtx prog₁ book) (anfTypedTerm (mkCtx prog book) t))
        ≡ ev fuel prog [] t)
lowerToCse-checked-dataReuse book prog okP okD =
  lowerToCse-checked book prog okP (allReuseData⇒anfReuseSafe book prog okD)



