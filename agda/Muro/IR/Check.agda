------------------------------------------------------------------------
-- Muro.IR.Check — layout, arity, exhaustiveness, reuse-capture, and
-- path-based grade validation on the closed-run `Muro.IR` image.
--
-- Mirrors `lib/muro/ir/check.ex` on the 14-constructor first-order
-- `Muro.IR.Term` / `Fun` language (`closures: false`, before loop
-- fusion):
--
--   * Well-scopedness, distinct non-erased parameters, and absence of
--     erased survivors in live positions (`Let x erasedL g Ze body`
--     must bind `Ze` and leave `x` unused on every path).
--   * Layout inference (`inferLay`, including `wrdResultLay` for
--     checked arithmetic, comparisons, `wton`, `wsome`, and `wnone`)
--     and structural layout agreement (`layoutAgree`, where `opaqueL`
--     is the wildcard/unknown layout at any position).
--   * Path-based grade accounting (`linearG` used once on every
--     `liveP` path, `affineG` used at most once on any path, `reuseG`
--     unrestricted; `Abort` and empty `Match` produce `deadP`, which
--     does not require leftover `linearG` uses after aborting while
--     still bounding uses that already happened to `≤ 1`).
--   * Predecessor grade inheritance (`predGrade`) on `Nat` `"suc"`
--     and `Opt` `"wsome"` arms, `Letp` halves at `affineG`, and
--     innermost-first arm binder checking and dropping so duplicate
--     arm binders cannot share a single `linearG` use.
--   * Reuse-capture checking (`reuseCaptureOk`): a `reuseG` binding,
--     call argument, constructor field, or stream capture whose target
--     layout is not `Data` (`dataLay? lay ≡ false`) may not mention
--     free `linearG` or `affineG` variables.
--   * Optional data book (`Maybe DataBook`) for constructor arity,
--     field layouts and grades, and `Match` exhaustiveness.
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Muro.IR.Check where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; _∨_; not)
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤ᵇ_; _≡ᵇ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Data.String.Properties using (_==_; _≟_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import Muro.Syntax using
  ( ku64; WOp; wlit; wadd; wcadd; wcsub; wcmul; wdiv; wrem; wsome; weq; wlt; wle
  ; wtrue; wfalse; wton; wnone
  )
open import Muro.IR using
  ( IRGrade; linearG; affineG; reuseG
  ; Layout; natL; unitL; opaqueL; erasedL; pairL; streamL; dataL
  ; u8L; u32L; u64L; i64L; wboolL; optL
  ; Term; Var; Let; Call; Con; Match; Ze; Su; Tt; Pair; Letp
  ; Uncons; Abort; Stream; Wrd
  ; Arm; arm; Fun; fn
  )
open import Muro.IR.Soundness using (resolve)

------------------------------------------------------------------------
-- Boolean list helpers.
------------------------------------------------------------------------

allBool : ∀ {A : Set} → (A → Bool) → List A → Bool
allBool _ []       = true
allBool p (x ∷ xs) = p x ∧ allBool p xs

nullBool : ∀ {A : Set} → List A → Bool
nullBool []      = true
nullBool (_ ∷ _) = false

memStr : String → List String → Bool
memStr _ []       = false
memStr x (y ∷ ys) with x ≟ y
... | yes _ = true
... | no  _ = memStr x ys

noDupStrings : List String → Bool
noDupStrings []       = true
noDupStrings (x ∷ xs) = not (memStr x xs) ∧ noDupStrings xs

uniqStrings : List String → List String
uniqStrings []       = []
uniqStrings (x ∷ xs) =
  if memStr x xs then uniqStrings xs else (x ∷ uniqStrings xs)

subsetStrings : List String → List String → Bool
subsetStrings xs ys = allBool (λ x → memStr x ys) xs

------------------------------------------------------------------------
-- Optional data book and checking context.
------------------------------------------------------------------------

record IRCtor : Set where
  constructor irCtor
  field
    cname  : String
    fields : List (Layout × IRGrade)

record IRData : Set where
  constructor irData
  field
    dname : String
    ctors : List IRCtor

DataBook : Set
DataBook = List IRData

lookupIRData : DataBook → String → Maybe IRData
lookupIRData []       _    = nothing
lookupIRData (d ∷ ds) name with IRData.dname d ≟ name
... | yes _ = just d
... | no  _ = lookupIRData ds name

lookupIRCtor : List IRCtor → String → Maybe IRCtor
lookupIRCtor []       _    = nothing
lookupIRCtor (c ∷ cs) name with IRCtor.cname c ≟ name
... | yes _ = just c
... | no  _ = lookupIRCtor cs name

record CheckCtx : Set where
  constructor mkCtx
  field
    funs : List Fun
    book : Maybe DataBook

------------------------------------------------------------------------
-- Binder environments (head is innermost binder).
------------------------------------------------------------------------

CheckEnv : Set
CheckEnv = List (String × Layout × IRGrade)

lookupEnv : CheckEnv → String → Maybe (Layout × IRGrade)
lookupEnv []              _ = nothing
lookupEnv ((y , l , g) ∷ e) x with x ≟ y
... | yes _ = just (l , g)
... | no  _ = lookupEnv e x

pushParams : CheckEnv → List (String × Layout × IRGrade) → CheckEnv
pushParams env []               = env
pushParams env ((x , l , g) ∷ ps) = pushParams ((x , l , g) ∷ env) ps

paramsToEnv : List (String × Layout × IRGrade) → CheckEnv
paramsToEnv = pushParams []

------------------------------------------------------------------------
-- Data layouts, structural layout agreement, and layout inference.
------------------------------------------------------------------------

-- True when `erasedL` occurs nowhere in `lay`. Live parameters, return
-- layouts, non-dummy `Let` bindings, `Wrd` tags, and `DataBook` fields
-- must satisfy `liveLayOk`.
liveLayOk : Layout → Bool
liveLayOk natL        = true
liveLayOk unitL       = true
liveLayOk opaqueL     = true
liveLayOk erasedL     = false
liveLayOk (pairL a b) = liveLayOk a ∧ liveLayOk b
liveLayOk (streamL a) = liveLayOk a
liveLayOk (dataL _)   = true
liveLayOk u8L         = true
liveLayOk u32L        = true
liveLayOk u64L        = true
liveLayOk i64L        = true
liveLayOk wboolL      = true
liveLayOk (optL a)    = liveLayOk a

bookWf : Maybe DataBook → Bool
bookWf nothing   = true
bookWf (just db) =
  allBool (λ d → allBool (λ c → allBool (λ f → liveLayOk (proj₁ f)) (IRCtor.fields c))
                         (IRData.ctors d)) db

_≟Lay_ : (l₁ l₂ : Layout) → Dec (l₁ ≡ l₂)
natL        ≟Lay natL        = yes refl
unitL       ≟Lay unitL       = yes refl
opaqueL     ≟Lay opaqueL     = yes refl
erasedL     ≟Lay erasedL     = yes refl
(pairL a b) ≟Lay (pairL c d) with a ≟Lay c | b ≟Lay d
... | yes p | yes q = yes (cong₂ pairL p q)
... | yes _ | no ¬q = no (λ { refl → ¬q refl })
... | no ¬p | _     = no (λ { refl → ¬p refl })
(streamL a) ≟Lay (streamL b) with a ≟Lay b
... | yes p = yes (cong streamL p)
... | no ¬p = no (λ { refl → ¬p refl })
(dataL d₁)  ≟Lay (dataL d₂) with d₁ ≟ d₂
... | yes p = yes (cong dataL p)
... | no ¬p = no (λ { refl → ¬p refl })
u8L         ≟Lay u8L         = yes refl
u32L        ≟Lay u32L        = yes refl
u64L        ≟Lay u64L        = yes refl
i64L        ≟Lay i64L        = yes refl
wboolL      ≟Lay wboolL      = yes refl
(optL a)    ≟Lay (optL b) with a ≟Lay b
... | yes p = yes (cong optL p)
... | no ¬p = no (λ { refl → ¬p refl })
natL        ≟Lay unitL       = no (λ ())
natL        ≟Lay opaqueL     = no (λ ())
natL        ≟Lay erasedL     = no (λ ())
natL        ≟Lay (pairL _ _) = no (λ ())
natL        ≟Lay (streamL _) = no (λ ())
natL        ≟Lay (dataL _)   = no (λ ())
natL        ≟Lay u8L         = no (λ ())
natL        ≟Lay u32L        = no (λ ())
natL        ≟Lay u64L        = no (λ ())
natL        ≟Lay i64L        = no (λ ())
natL        ≟Lay wboolL      = no (λ ())
natL        ≟Lay (optL _)    = no (λ ())
unitL       ≟Lay natL        = no (λ ())
unitL       ≟Lay opaqueL     = no (λ ())
unitL       ≟Lay erasedL     = no (λ ())
unitL       ≟Lay (pairL _ _) = no (λ ())
unitL       ≟Lay (streamL _) = no (λ ())
unitL       ≟Lay (dataL _)   = no (λ ())
unitL       ≟Lay u8L         = no (λ ())
unitL       ≟Lay u32L        = no (λ ())
unitL       ≟Lay u64L        = no (λ ())
unitL       ≟Lay i64L        = no (λ ())
unitL       ≟Lay wboolL      = no (λ ())
unitL       ≟Lay (optL _)    = no (λ ())
opaqueL     ≟Lay natL        = no (λ ())
opaqueL     ≟Lay unitL       = no (λ ())
opaqueL     ≟Lay erasedL     = no (λ ())
opaqueL     ≟Lay (pairL _ _) = no (λ ())
opaqueL     ≟Lay (streamL _) = no (λ ())
opaqueL     ≟Lay (dataL _)   = no (λ ())
opaqueL     ≟Lay u8L         = no (λ ())
opaqueL     ≟Lay u32L        = no (λ ())
opaqueL     ≟Lay u64L        = no (λ ())
opaqueL     ≟Lay i64L        = no (λ ())
opaqueL     ≟Lay wboolL      = no (λ ())
opaqueL     ≟Lay (optL _)    = no (λ ())
erasedL     ≟Lay natL        = no (λ ())
erasedL     ≟Lay unitL       = no (λ ())
erasedL     ≟Lay opaqueL     = no (λ ())
erasedL     ≟Lay (pairL _ _) = no (λ ())
erasedL     ≟Lay (streamL _) = no (λ ())
erasedL     ≟Lay (dataL _)   = no (λ ())
erasedL     ≟Lay u8L         = no (λ ())
erasedL     ≟Lay u32L        = no (λ ())
erasedL     ≟Lay u64L        = no (λ ())
erasedL     ≟Lay i64L        = no (λ ())
erasedL     ≟Lay wboolL      = no (λ ())
erasedL     ≟Lay (optL _)    = no (λ ())
(pairL _ _) ≟Lay natL        = no (λ ())
(pairL _ _) ≟Lay unitL       = no (λ ())
(pairL _ _) ≟Lay opaqueL     = no (λ ())
(pairL _ _) ≟Lay erasedL     = no (λ ())
(pairL _ _) ≟Lay (streamL _) = no (λ ())
(pairL _ _) ≟Lay (dataL _)   = no (λ ())
(pairL _ _) ≟Lay u8L         = no (λ ())
(pairL _ _) ≟Lay u32L        = no (λ ())
(pairL _ _) ≟Lay u64L        = no (λ ())
(pairL _ _) ≟Lay i64L        = no (λ ())
(pairL _ _) ≟Lay wboolL      = no (λ ())
(pairL _ _) ≟Lay (optL _)    = no (λ ())
(streamL _) ≟Lay natL        = no (λ ())
(streamL _) ≟Lay unitL       = no (λ ())
(streamL _) ≟Lay opaqueL     = no (λ ())
(streamL _) ≟Lay erasedL     = no (λ ())
(streamL _) ≟Lay (pairL _ _) = no (λ ())
(streamL _) ≟Lay (dataL _)   = no (λ ())
(streamL _) ≟Lay u8L         = no (λ ())
(streamL _) ≟Lay u32L        = no (λ ())
(streamL _) ≟Lay u64L        = no (λ ())
(streamL _) ≟Lay i64L        = no (λ ())
(streamL _) ≟Lay wboolL      = no (λ ())
(streamL _) ≟Lay (optL _)    = no (λ ())
(dataL _)   ≟Lay natL        = no (λ ())
(dataL _)   ≟Lay unitL       = no (λ ())
(dataL _)   ≟Lay opaqueL     = no (λ ())
(dataL _)   ≟Lay erasedL     = no (λ ())
(dataL _)   ≟Lay (pairL _ _) = no (λ ())
(dataL _)   ≟Lay (streamL _) = no (λ ())
(dataL _)   ≟Lay u8L         = no (λ ())
(dataL _)   ≟Lay u32L        = no (λ ())
(dataL _)   ≟Lay u64L        = no (λ ())
(dataL _)   ≟Lay i64L        = no (λ ())
(dataL _)   ≟Lay wboolL      = no (λ ())
(dataL _)   ≟Lay (optL _)    = no (λ ())
u8L         ≟Lay natL        = no (λ ())
u8L         ≟Lay unitL       = no (λ ())
u8L         ≟Lay opaqueL     = no (λ ())
u8L         ≟Lay erasedL     = no (λ ())
u8L         ≟Lay (pairL _ _) = no (λ ())
u8L         ≟Lay (streamL _) = no (λ ())
u8L         ≟Lay (dataL _)   = no (λ ())
u8L         ≟Lay u32L        = no (λ ())
u8L         ≟Lay u64L        = no (λ ())
u8L         ≟Lay i64L        = no (λ ())
u8L         ≟Lay wboolL      = no (λ ())
u8L         ≟Lay (optL _)    = no (λ ())
u32L        ≟Lay natL        = no (λ ())
u32L        ≟Lay unitL       = no (λ ())
u32L        ≟Lay opaqueL     = no (λ ())
u32L        ≟Lay erasedL     = no (λ ())
u32L        ≟Lay (pairL _ _) = no (λ ())
u32L        ≟Lay (streamL _) = no (λ ())
u32L        ≟Lay (dataL _)   = no (λ ())
u32L        ≟Lay u8L         = no (λ ())
u32L        ≟Lay u64L        = no (λ ())
u32L        ≟Lay i64L        = no (λ ())
u32L        ≟Lay wboolL      = no (λ ())
u32L        ≟Lay (optL _)    = no (λ ())
u64L        ≟Lay natL        = no (λ ())
u64L        ≟Lay unitL       = no (λ ())
u64L        ≟Lay opaqueL     = no (λ ())
u64L        ≟Lay erasedL     = no (λ ())
u64L        ≟Lay (pairL _ _) = no (λ ())
u64L        ≟Lay (streamL _) = no (λ ())
u64L        ≟Lay (dataL _)   = no (λ ())
u64L        ≟Lay u8L         = no (λ ())
u64L        ≟Lay u32L        = no (λ ())
u64L        ≟Lay i64L        = no (λ ())
u64L        ≟Lay wboolL      = no (λ ())
u64L        ≟Lay (optL _)    = no (λ ())
i64L        ≟Lay natL        = no (λ ())
i64L        ≟Lay unitL       = no (λ ())
i64L        ≟Lay opaqueL     = no (λ ())
i64L        ≟Lay erasedL     = no (λ ())
i64L        ≟Lay (pairL _ _) = no (λ ())
i64L        ≟Lay (streamL _) = no (λ ())
i64L        ≟Lay (dataL _)   = no (λ ())
i64L        ≟Lay u8L         = no (λ ())
i64L        ≟Lay u32L        = no (λ ())
i64L        ≟Lay u64L        = no (λ ())
i64L        ≟Lay wboolL      = no (λ ())
i64L        ≟Lay (optL _)    = no (λ ())
wboolL      ≟Lay natL        = no (λ ())
wboolL      ≟Lay unitL       = no (λ ())
wboolL      ≟Lay opaqueL     = no (λ ())
wboolL      ≟Lay erasedL     = no (λ ())
wboolL      ≟Lay (pairL _ _) = no (λ ())
wboolL      ≟Lay (streamL _) = no (λ ())
wboolL      ≟Lay (dataL _)   = no (λ ())
wboolL      ≟Lay u8L         = no (λ ())
wboolL      ≟Lay u32L        = no (λ ())
wboolL      ≟Lay u64L        = no (λ ())
wboolL      ≟Lay i64L        = no (λ ())
wboolL      ≟Lay (optL _)    = no (λ ())
(optL _)    ≟Lay natL        = no (λ ())
(optL _)    ≟Lay unitL       = no (λ ())
(optL _)    ≟Lay opaqueL     = no (λ ())
(optL _)    ≟Lay erasedL     = no (λ ())
(optL _)    ≟Lay (pairL _ _) = no (λ ())
(optL _)    ≟Lay (streamL _) = no (λ ())
(optL _)    ≟Lay (dataL _)   = no (λ ())
(optL _)    ≟Lay u8L         = no (λ ())
(optL _)    ≟Lay u32L        = no (λ ())
(optL _)    ≟Lay u64L        = no (λ ())
(optL _)    ≟Lay i64L        = no (λ ())
(optL _)    ≟Lay wboolL      = no (λ ())

-- Mirrors `Muro.IR.Check.data_lay?/1`: a `+` (`reuseG`) value of a
-- `Data` layout copies by value, so moving a linear or affine variable
-- into it once does not duplicate captured closures or streams.
dataLay? : Layout → Bool
dataLay? natL        = true
dataLay? unitL       = true
dataLay? opaqueL     = false
dataLay? erasedL     = false
dataLay? (pairL a b) = dataLay? a ∧ dataLay? b
dataLay? (streamL _) = false
dataLay? (dataL _)   = true
dataLay? u8L         = true
dataLay? u32L        = true
dataLay? u64L        = true
dataLay? i64L        = true
dataLay? wboolL      = true
dataLay? (optL a)    = dataLay? a

-- Structural layout agreement. `opaqueL` represents both polymorphic /
-- opaque layouts and unknown layouts (`:opaque` and `:unknown` in
-- Elixir's `Muro.IR.Check`).
layoutAgree : Layout → Layout → Bool
layoutAgree opaqueL     _           = true
layoutAgree _           opaqueL     = true
layoutAgree natL        natL        = true
layoutAgree unitL       unitL       = true
layoutAgree erasedL     erasedL     = true
layoutAgree (pairL a b) (pairL c d) = layoutAgree a c ∧ layoutAgree b d
layoutAgree (streamL a) (streamL b) = layoutAgree a b
layoutAgree (dataL d₁)  (dataL d₂)  = d₁ == d₂
layoutAgree u8L         u8L         = true
layoutAgree u32L        u32L        = true
layoutAgree u64L        u64L        = true
layoutAgree i64L        i64L        = true
layoutAgree wboolL      wboolL      = true
layoutAgree (optL a)    (optL b)    = layoutAgree a b
layoutAgree _           _           = false

str==-refl : ∀ s → (s == s) ≡ true
str==-refl s with s ≟ s
... | yes _ = refl
... | no ¬p = ⊥-elim (¬p refl)

layoutAgree-refl : ∀ l → layoutAgree l l ≡ true
layoutAgree-refl natL        = refl
layoutAgree-refl unitL       = refl
layoutAgree-refl opaqueL     = refl
layoutAgree-refl erasedL     = refl
layoutAgree-refl (pairL a b) rewrite layoutAgree-refl a | layoutAgree-refl b = refl
layoutAgree-refl (streamL a) = layoutAgree-refl a
layoutAgree-refl (dataL d)   = str==-refl d
layoutAgree-refl u8L         = refl
layoutAgree-refl u32L        = refl
layoutAgree-refl u64L        = refl
layoutAgree-refl i64L        = refl
layoutAgree-refl wboolL      = refl
layoutAgree-refl (optL a)    = layoutAgree-refl a

-- Mirrors `Muro.IR.Check.infer/3` on `{:wrd, k, op, args}`.
wrdResultLay : Layout → WOp → Layout
wrdResultLay k wcadd  = optL k
wrdResultLay k wcsub  = optL k
wrdResultLay k wcmul  = optL k
wrdResultLay k wdiv   = optL k
wrdResultLay k wrem   = optL k
wrdResultLay k wsome  = optL k
wrdResultLay _ weq    = wboolL
wrdResultLay _ wlt    = wboolL
wrdResultLay _ wle    = wboolL
wrdResultLay _ wtrue  = wboolL
wrdResultLay _ wfalse = wboolL
wrdResultLay _ wton   = natL
wrdResultLay _ wnone  = optL opaqueL
wrdResultLay k _      = k

pairLayouts : Layout → Layout × Layout
pairLayouts (pairL a b) = a , b
pairLayouts _           = opaqueL , opaqueL

unconsLayout : Layout → Layout
unconsLayout (streamL a) = pairL a (streamL a)
unconsLayout _           = opaqueL

padOpaque : List Layout → List String → List Layout
padOpaque _        []       = []
padOpaque []       (_ ∷ ns) = opaqueL ∷ padOpaque [] ns
padOpaque (l ∷ ls) (_ ∷ ns) = l ∷ padOpaque ls ns

ctorFields : Maybe DataBook → String → String → Maybe (List (Layout × IRGrade))
ctorFields nothing   _ _ = nothing
ctorFields (just db) d c with lookupIRData db d
... | nothing = nothing
... | just decl with lookupIRCtor (IRData.ctors decl) c
... | nothing   = nothing
... | just ctor = just (IRCtor.fields ctor)

armFieldLays : Maybe DataBook → Layout → String → List String → List Layout
armFieldLays _    natL      tag names with tag ≟ "suc"
... | yes _ = padOpaque (natL ∷ []) names
... | no  _ = map (λ _ → opaqueL) names
armFieldLays _    (optL pay) tag names with tag ≟ "wsome"
... | yes _ = padOpaque (pay ∷ []) names
... | no  _ = map (λ _ → opaqueL) names
armFieldLays book (dataL d) tag names with ctorFields book d tag
... | just fs = padOpaque (map proj₁ fs) names
... | nothing = map (λ _ → opaqueL) names
armFieldLays _    _         _   names = map (λ _ → opaqueL) names

bindLayEnv : List String → List Layout → CheckEnv → CheckEnv
bindLayEnv []       _        env = env
bindLayEnv (n ∷ ns) []       env = bindLayEnv ns [] ((n , opaqueL , reuseG) ∷ env)
bindLayEnv (n ∷ ns) (l ∷ ls) env = bindLayEnv ns ls ((n , l , reuseG) ∷ env)

inferLay : CheckCtx → CheckEnv → Term → Layout
inferLay _   env (Var x) with lookupEnv env x
... | just (lay , _) = lay
... | nothing        = opaqueL
inferLay _   _   Ze                 = natL
inferLay _   _   (Su _)             = natL
inferLay _   _   Tt                 = unitL
inferLay _   _   Abort              = opaqueL
inferLay ctx env (Pair a b)         = pairL (inferLay ctx env a) (inferLay ctx env b)
inferLay ctx _   (Call name _) with resolve (CheckCtx.funs ctx) name
... | just f  = Fun.ret f
... | nothing = opaqueL
inferLay _   _   (Con d _ _)        = dataL d
inferLay _   _   (Wrd lay op _)     = wrdResultLay lay op
inferLay ctx env (Let x lay _ _ b)  = inferLay ctx ((x , lay , reuseG) ∷ env) b
inferLay ctx env (Letp a b e body)  =
  let la , lb = pairLayouts (inferLay ctx env e)
  in inferLay ctx ((b , lb , reuseG) ∷ (a , la , reuseG) ∷ env) body
inferLay ctx env (Uncons e)         = unconsLayout (inferLay ctx env e)
inferLay ctx env (Stream seed _ _)  = streamL (inferLay ctx env seed)
inferLay _   _   (Match _ [])       = opaqueL
inferLay ctx env (Match s (arm tag names tm ∷ _)) =
  let sl   = inferLay ctx env s
      lays = armFieldLays (CheckCtx.book ctx) sl tag names
  in inferLay ctx (bindLayEnv names lays env) tm

------------------------------------------------------------------------
-- Execution paths and grade accounting.
------------------------------------------------------------------------

data PathKind : Set where
  liveP deadP : PathKind

UseMap : Set
UseMap = String → ℕ

Path : Set
Path = PathKind × UseMap

u0 : UseMap
u0 _ = zero

u1 : String → UseMap
u1 x y with y ≟ x
... | yes _ = 1
... | no  _ = 0

addUses : UseMap → UseMap → UseMap
addUses u v z = u z + v z

dropUse : String → UseMap → UseMap
dropUse x u z with z ≟ x
... | yes _ = zero
... | no  _ = u z

dropBinder : String → Path → Path
dropBinder x (k , u) = k , dropUse x u

dropBinders : List String → Path → Path
dropBinders []       p = p
dropBinders (x ∷ xs) p = dropBinders xs (dropBinder x p)

seqOne : Path → Path → Path
seqOne (deadP , u) _           = deadP , u
seqOne (liveP , u) (deadP , v) = deadP , addUses u v
seqOne (liveP , u) (liveP , v) = liveP , addUses u v

seqPaths : List Path → List Path → List Path
seqPaths []       _  = []
seqPaths (p ∷ ps) qs = map (seqOne p) qs ++ seqPaths ps qs

pathGradeOk1 : IRGrade → String → Path → Bool
pathGradeOk1 reuseG  _ _           = true
pathGradeOk1 affineG x (_ , u)     = u x ≤ᵇ 1
pathGradeOk1 linearG x (liveP , u) = u x ≡ᵇ 1
pathGradeOk1 linearG x (deadP , u) = u x ≤ᵇ 1

pathGradeOk : IRGrade → String → List Path → Bool
pathGradeOk g x ps = allBool (pathGradeOk1 g x) ps

pathUnused1 : String → Path → Bool
pathUnused1 x (_ , u) = u x ≡ᵇ 0

pathUnused : String → List Path → Bool
pathUnused x ps = allBool (pathUnused1 x) ps

------------------------------------------------------------------------
-- Reuse-capture and predecessor grade rules.
------------------------------------------------------------------------

isRestrictedGrade : IRGrade → Bool
isRestrictedGrade linearG = true
isRestrictedGrade affineG = true
isRestrictedGrade reuseG  = false

varRestricted : String → Maybe (Layout × IRGrade) → List String
varRestricted x (just (_ , g)) = if isRestrictedGrade g then (x ∷ []) else []
varRestricted _ nothing        = []

mutual
  restrictedFree : CheckEnv → List String → Term → List String
  restrictedFree env bound (Var x) =
    if memStr x bound then [] else varRestricted x (lookupEnv env x)
  restrictedFree _   _     Ze      = []
  restrictedFree _   _     Tt      = []
  restrictedFree _   _     Abort   = []
  restrictedFree env bound (Su u)  = restrictedFree env bound u
  restrictedFree env bound (Uncons u) = restrictedFree env bound u
  restrictedFree env bound (Pair a b) =
    restrictedFree env bound a ++ restrictedFree env bound b
  restrictedFree env bound (Let x _ _ v b) =
    restrictedFree env bound v ++ restrictedFree env (x ∷ bound) b
  restrictedFree env bound (Letp a b e body) =
    restrictedFree env bound e ++ restrictedFree env (b ∷ a ∷ bound) body
  restrictedFree env bound (Call _ ts) = restrictedFreeList env bound ts
  restrictedFree env bound (Con _ _ ts) = restrictedFreeList env bound ts
  restrictedFree env bound (Wrd _ _ ts) = restrictedFreeList env bound ts
  restrictedFree env bound (Stream seed caps _) =
    restrictedFreeCaps env bound caps ++ restrictedFree env bound seed
  restrictedFree env bound (Match s arms) =
    restrictedFree env bound s ++ restrictedFreeArms env bound arms

  restrictedFreeList : CheckEnv → List String → List Term → List String
  restrictedFreeList _   _     []       = []
  restrictedFreeList env bound (t ∷ ts) =
    restrictedFree env bound t ++ restrictedFreeList env bound ts

  restrictedFreeCaps : CheckEnv → List String → List (String × Term) → List String
  restrictedFreeCaps _   _     []            = []
  restrictedFreeCaps env bound ((_ , t) ∷ cs) =
    restrictedFree env bound t ++ restrictedFreeCaps env bound cs

  restrictedFreeArms : CheckEnv → List String → List Arm → List String
  restrictedFreeArms _   _     [] = []
  restrictedFreeArms env bound (arm _ names tm ∷ as) =
    restrictedFree env (names ++ bound) tm ++ restrictedFreeArms env bound as

reuseCaptureOk : IRGrade → Term → CheckEnv → Layout → Bool
reuseCaptureOk reuseG  tm env lay = dataLay? lay ∨ nullBool (restrictedFree env [] tm)
reuseCaptureOk linearG _  _   _   = true
reuseCaptureOk affineG _  _   _   = true

predGrade : CheckEnv → Term → IRGrade
predGrade env (Var x) with lookupEnv env x
... | just (_ , reuseG)  = reuseG
... | just (_ , linearG) = linearG
... | _                  = affineG
predGrade _   _          = affineG

------------------------------------------------------------------------
-- Arm field grades, arities, and exhaustiveness.
------------------------------------------------------------------------

armFieldGrades : Maybe DataBook → CheckEnv → Term → Layout → String → Maybe (List IRGrade)
armFieldGrades _    env scrut natL       tag with tag ≟ "suc"
... | yes _ = just (predGrade env scrut ∷ [])
... | no  _ with tag ≟ "zero"
...   | yes _ = just []
...   | no  _ = nothing
armFieldGrades _    env scrut (optL _)   tag with tag ≟ "wsome"
... | yes _ = just (predGrade env scrut ∷ [])
... | no  _ with tag ≟ "wnone"
...   | yes _ = just []
...   | no  _ = nothing
armFieldGrades book _   _     (dataL d)  tag with ctorFields book d tag
... | just fs = just (map proj₂ fs)
... | nothing = nothing
armFieldGrades _    _   _     _          _   = nothing

knownFieldCount : Maybe DataBook → Layout → String → Maybe ℕ
knownFieldCount _    natL     tag with tag ≟ "suc"
... | yes _ = just 1
... | no  _ with tag ≟ "zero"
...   | yes _ = just 0
...   | no  _ = nothing
knownFieldCount _    (optL _) tag with tag ≟ "wsome"
... | yes _ = just 1
... | no  _ with tag ≟ "wnone"
...   | yes _ = just 0
...   | no  _ = nothing
knownFieldCount book (dataL d) tag with ctorFields book d tag
... | just fs = just (length fs)
... | nothing = nothing
knownFieldCount _    _        _   = nothing

armArityOk : Maybe DataBook → Layout → String → List String → Bool
armArityOk book slay tag names with knownFieldCount book slay tag
... | nothing = true
... | just n  = length names ≡ᵇ n

expectedTags : Maybe DataBook → Layout → Maybe (List String)
expectedTags nothing   _          = nothing
expectedTags (just _)  natL       = just ("zero" ∷ "suc" ∷ [])
expectedTags (just _)  wboolL     = just ("wtrue" ∷ "wfalse" ∷ [])
expectedTags (just _)  (optL _)   = just ("wsome" ∷ "wnone" ∷ [])
expectedTags (just db) (dataL d) with d ≟ "Atom"
... | yes _ with lookupIRData db "Atom"
...   | nothing   = nothing
...   | just decl with IRData.ctors decl
...     | []      = nothing
...     | c ∷ cs  = just (map IRCtor.cname (c ∷ cs))
expectedTags (just db) (dataL d) | no _ with lookupIRData db d
... | nothing   = nothing
... | just decl = just (map IRCtor.cname (IRData.ctors decl))
expectedTags (just _)  _          = nothing

armTag : Arm → String
armTag (arm tag _ _) = tag

exhaustOk : Maybe DataBook → Layout → List Arm → Bool
exhaustOk book slay arms with expectedTags book slay
... | nothing       = true
... | just expected =
  let have = uniqStrings (map armTag arms)
  in subsetStrings expected have ∧ subsetStrings have expected

------------------------------------------------------------------------
-- Call, constructor, and stream-capture side conditions.
------------------------------------------------------------------------

zipCallArgsOk : CheckCtx → CheckEnv → List Term → List (String × Layout × IRGrade) → Bool
zipCallArgsOk _   _   []       _                  = true
zipCallArgsOk _   _   (_ ∷ _)  []                 = true
zipCallArgsOk ctx env (a ∷ as) ((_ , pl , pg) ∷ ps) =
  layoutAgree (inferLay ctx env a) pl ∧
  reuseCaptureOk pg a env pl ∧
  zipCallArgsOk ctx env as ps

callArgsOk : CheckCtx → CheckEnv → List Term → List (String × Layout × IRGrade) → Bool
callArgsOk ctx env args params =
  (length args ≡ᵇ length params) ∧ zipCallArgsOk ctx env args params

zipCtorArgsOk : CheckCtx → CheckEnv → List Term → List (Layout × IRGrade) → Bool
zipCtorArgsOk _   _   []       _              = true
zipCtorArgsOk _   _   (_ ∷ _)  []             = true
zipCtorArgsOk ctx env (a ∷ as) ((fl , fg) ∷ fs) =
  layoutAgree (inferLay ctx env a) fl ∧
  reuseCaptureOk fg a env fl ∧
  zipCtorArgsOk ctx env as fs

ctorArgsOk : CheckCtx → CheckEnv → String → String → List Term → Bool
ctorArgsOk ctx env d c args with CheckCtx.book ctx
... | nothing = true
... | just db with ctorFields (just db) d c
...   | just fs = (length args ≡ᵇ length fs) ∧ zipCtorArgsOk ctx env args fs
...   | nothing with d ≟ "Atom"
...     | yes _ = length args ≡ᵇ 0
...     | no  _ = false

streamCapsOk : CheckEnv → List (String × Term) → List (String × Layout × IRGrade) → Bool
streamCapsOk _   []            _                    = true
streamCapsOk _   (_ ∷ _)       []                   = true
streamCapsOk env ((_ , t) ∷ cs) ((_ , pl , pg) ∷ ps) =
  reuseCaptureOk pg t env pl ∧ streamCapsOk env cs ps

------------------------------------------------------------------------
-- Term, function, and program checker.
------------------------------------------------------------------------

isZe? : Term → Bool
isZe? Ze = true
isZe? _  = false

peelLay : List Layout → Layout × List Layout
peelLay []       = opaqueL , []
peelLay (x ∷ xs) = x , xs

pushArmEnv : CheckEnv → List String → List Layout → Maybe (List IRGrade) → CheckEnv
pushArmEnv env []       _    _         = env
pushArmEnv env (n ∷ ns) lays nothing   =
  let l , ls = peelLay lays
  in pushArmEnv ((n , l , reuseG) ∷ env) ns ls nothing
pushArmEnv env (n ∷ ns) lays (just []) =
  let l , ls = peelLay lays
  in pushArmEnv ((n , l , reuseG) ∷ env) ns ls (just [])
pushArmEnv env (n ∷ ns) lays (just (g ∷ gs)) =
  let l , ls = peelLay lays
  in pushArmEnv ((n , l , g) ∷ env) ns ls (just gs)

callTargetOk : CheckCtx → CheckEnv → List Term → Maybe Fun → Bool
callTargetOk _   _   _    nothing       = false
callTargetOk ctx env args (just callee) = callArgsOk ctx env args (Fun.params callee)

streamTargetOk : CheckEnv → List (String × Term) → Maybe Fun → Bool
streamTargetOk _   _    nothing       = false
streamTargetOk env caps (just callee) = streamCapsOk env caps (Fun.params callee)

mutual
  checkTm : CheckCtx → CheckEnv → Term → List Path × Bool
  checkTm _   env (Var x) with lookupEnv env x
  ... | nothing           = ((liveP , u0) ∷ []) , false
  ... | just (erasedL , _) = ((liveP , u0) ∷ []) , false
  ... | just (_       , _) = ((liveP , u1 x) ∷ []) , true
  checkTm _   _   Ze    = ((liveP , u0) ∷ []) , true
  checkTm _   _   Tt    = ((liveP , u0) ∷ []) , true
  checkTm _   _   Abort = ((deadP , u0) ∷ []) , true
  checkTm ctx env (Let x erasedL g val body) =
    let valOk          = isZe? val
        bpaths , bok   = checkTm ctx ((x , erasedL , g) ∷ env) body
        unusedOk       = pathUnused x bpaths
    in map (dropBinder x) bpaths , (valOk ∧ bok ∧ unusedOk)
  checkTm ctx env (Let x lay g val body) =
    let vpaths , vok   = checkTm ctx env val
        liveOk         = liveLayOk lay
        layOk          = layoutAgree (inferLay ctx env val) lay
        capOk          = reuseCaptureOk g val env lay
        bpaths , bok   = checkTm ctx ((x , lay , g) ∷ env) body
        gOk            = pathGradeOk g x bpaths
    in seqPaths vpaths (map (dropBinder x) bpaths) ,
       (liveOk ∧ vok ∧ layOk ∧ capOk ∧ bok ∧ gOk)
  checkTm ctx env (Letp a b e body) =
    let epaths , eok   = checkTm ctx env e
        la , lb        = pairLayouts (inferLay ctx env e)
        bpaths , bok   = checkTm ctx ((b , lb , affineG) ∷ (a , la , affineG) ∷ env) body
        gbOk           = pathGradeOk affineG b bpaths
        bpaths₁        = map (dropBinder b) bpaths
        gaOk           = pathGradeOk affineG a bpaths₁
        bpaths₂        = map (dropBinder a) bpaths₁
    in seqPaths epaths bpaths₂ , (eok ∧ bok ∧ gbOk ∧ gaOk)
  checkTm ctx env (Su u)     = checkTm ctx env u
  checkTm ctx env (Uncons u) = checkTm ctx env u
  checkTm ctx env (Pair a b) =
    let pa , oa = checkTm ctx env a
        pb , ob = checkTm ctx env b
    in seqPaths pa pb , (oa ∧ ob)
  checkTm ctx env (Wrd lay _ ts) =
    let ps , es = checkSeq ctx env ts
    in ps , (liveLayOk lay ∧ es)
  checkTm ctx env (Call name args) =
    let ps , es = checkSeq ctx env args
    in ps , (es ∧ callTargetOk ctx env args (resolve (CheckCtx.funs ctx) name))
  checkTm ctx env (Con d c args) =
    let ps , es = checkSeq ctx env args
    in ps , (es ∧ ctorArgsOk ctx env d c args)
  -- Stream captures evaluate before `seed` (`Muro.IR.Eval` and `Muro.IR.Anf`).
  checkTm ctx env (Stream seed caps step) =
    let ps    , ec = checkCaps ctx env caps
        pseed , es = checkTm ctx env seed
    in seqPaths ps pseed , (ec ∧ es ∧ streamTargetOk env caps (resolve (CheckCtx.funs ctx) step))
  checkTm ctx env (Match s arms) =
    let spaths , sok = checkTm ctx env s
        slay         = inferLay ctx env s
        apaths , aok = checkArmsTop ctx env s slay arms
        exOk         = exhaustOk (CheckCtx.book ctx) slay arms
    in seqPaths spaths apaths , (sok ∧ aok ∧ exOk)

  checkSeq : CheckCtx → CheckEnv → List Term → List Path × Bool
  checkSeq _   _   []       = ((liveP , u0) ∷ []) , true
  checkSeq ctx env (t ∷ ts) =
    let p₁ , o₁ = checkTm ctx env t
        p₂ , o₂ = checkSeq ctx env ts
    in seqPaths p₁ p₂ , (o₁ ∧ o₂)

  checkCaps : CheckCtx → CheckEnv → List (String × Term) → List Path × Bool
  checkCaps _   _   []            = ((liveP , u0) ∷ []) , true
  checkCaps ctx env ((_ , t) ∷ cs) =
    let p₁ , o₁ = checkTm ctx env t
        p₂ , o₂ = checkCaps ctx env cs
    in seqPaths p₁ p₂ , (o₁ ∧ o₂)

  checkArmsTop : CheckCtx → CheckEnv → Term → Layout → List Arm → List Path × Bool
  checkArmsTop _   _   _     _    []       = ((deadP , u0) ∷ []) , true
  checkArmsTop ctx env scrut slay (a ∷ as) = checkArmsNE ctx env scrut slay (a ∷ as)

  checkArmsNE : CheckCtx → CheckEnv → Term → Layout → List Arm → List Path × Bool
  checkArmsNE _   _   _     _    []       = [] , true
  checkArmsNE ctx env scrut slay (a ∷ as) =
    let p₁ , o₁ = checkOneArm ctx env scrut slay a
        p₂ , o₂ = checkArmsNE ctx env scrut slay as
    in (p₁ ++ p₂) , (o₁ ∧ o₂)

  checkOneArm : CheckCtx → CheckEnv → Term → Layout → Arm → List Path × Bool
  checkOneArm ctx env scrut slay (arm tag names tm) =
    let arOk   = armArityOk (CheckCtx.book ctx) slay tag names
        lays   = armFieldLays (CheckCtx.book ctx) slay tag names
        mgs    = armFieldGrades (CheckCtx.book ctx) env scrut slay tag
        ps , o = checkArmBinders ctx env names lays mgs tm
    in ps , (arOk ∧ o)

  -- Binds arm fields left-to-right and checks/drops them innermost-first
  -- (right-to-left). When `mgs ≡ nothing` (unknown scrutinee or missing
  -- book), arm binders carry no grade obligation (`reuseG` placeholder)
  -- and are still dropped on exit.
  checkArmBinders : CheckCtx → CheckEnv → List String → List Layout →
                    Maybe (List IRGrade) → Term → List Path × Bool
  checkArmBinders ctx env [] _ _ tm = checkTm ctx env tm
  checkArmBinders ctx env (n ∷ ns) lays nothing tm =
    let l  , ls    = peelLay lays
        ps , okTm  = checkArmBinders ctx ((n , l , reuseG) ∷ env) ns ls nothing tm
    in map (dropBinder n) ps , okTm
  checkArmBinders ctx env (n ∷ ns) lays (just []) tm =
    let l  , ls    = peelLay lays
        ps , okTm  = checkArmBinders ctx ((n , l , reuseG) ∷ env) ns ls (just []) tm
    in map (dropBinder n) ps , okTm
  checkArmBinders ctx env (n ∷ ns) lays (just (g ∷ gs)) tm =
    let l  , ls    = peelLay lays
        ps , okTm  = checkArmBinders ctx ((n , l , g) ∷ env) ns ls (just gs) tm
        gOk        = pathGradeOk g n ps
    in map (dropBinder n) ps , (okTm ∧ gOk)

paramsWf : List (String × Layout × IRGrade) → Bool
paramsWf ps =
  allBool (λ p → liveLayOk (proj₁ (proj₂ p))) ps ∧
  noDupStrings (map proj₁ ps)

paramsGradeOk : List (String × Layout × IRGrade) → List Path → Bool
paramsGradeOk []                 _  = true
paramsGradeOk ((n , _ , g) ∷ ps) qs =
  pathGradeOk g n qs ∧ paramsGradeOk ps qs

checkFun : CheckCtx → Fun → Bool
checkFun ctx (fn _ _ ps ret body) =
  let env₀         = paramsToEnv ps
      paths , bok  = checkTm ctx env₀ body
      retOk        = layoutAgree (inferLay ctx env₀ body) ret
  in paramsWf ps ∧ liveLayOk ret ∧ bok ∧ paramsGradeOk ps paths ∧ retOk

checkProg : Maybe DataBook → List Fun → Bool
checkProg book funs =
  let ctx = mkCtx funs book
  in bookWf book ∧ allBool (checkFun ctx) funs

------------------------------------------------------------------------
-- Closed agreement witnesses (`-- agree-ir-check:*`), mirrored in
-- `test/muro_ir_tower_agree_test.exs` against Elixir's `Muro.IR.Check`.
------------------------------------------------------------------------

private
  pickBook : DataBook
  pickBook =
    irData "Pick"
      ( irCtor "yes" []
      ∷ irCtor "no"  []
      ∷ [] )
    ∷ irData "Pair1"
      ( irCtor "mk" ((natL , linearG) ∷ (natL , linearG) ∷ [])
      ∷ [] )
    ∷ []

-- agree-ir-check:linear-ok
agree-linear-ok :
  checkProg nothing
    (fn "go" true (("n" , natL , linearG) ∷ []) natL (Var "n") ∷ [])
  ≡ true
agree-linear-ok = refl

-- agree-ir-check:linear-unused
agree-linear-unused :
  checkProg nothing
    (fn "drop" true (("n" , natL , linearG) ∷ []) natL Ze ∷ [])
  ≡ false
agree-linear-unused = refl

-- agree-ir-check:linear-twice
agree-linear-twice :
  checkProg nothing
    (fn "dup" true (("n" , natL , linearG) ∷ []) (pairL natL natL)
       (Pair (Var "n") (Var "n")) ∷ [])
  ≡ false
agree-linear-twice = refl

-- agree-ir-check:affine-unused
agree-affine-unused :
  checkProg nothing
    (fn "drop" true (("n" , natL , affineG) ∷ []) natL Ze ∷ [])
  ≡ true
agree-affine-unused = refl

-- agree-ir-check:affine-twice
agree-affine-twice :
  checkProg nothing
    (fn "dup" true (("n" , natL , affineG) ∷ []) (pairL natL natL)
       (Pair (Var "n") (Var "n")) ∷ [])
  ≡ false
agree-affine-twice = refl

-- agree-ir-check:reuse-twice
agree-reuse-twice :
  checkProg nothing
    (fn "dup" true (("n" , natL , reuseG) ∷ []) (pairL natL natL)
       (Pair (Var "n") (Var "n")) ∷ [])
  ≡ true
agree-reuse-twice = refl

-- agree-ir-check:abort-dead-arm
agree-abort-dead-arm :
  checkProg (just pickBook)
    (fn "go" true (("n" , natL , linearG) ∷ []) natL
       (Match (Con "Pick" "yes" [])
         ( arm "yes" [] (Var "n")
         ∷ arm "no"  [] Abort
         ∷ [] )) ∷ [])
  ≡ true
agree-abort-dead-arm = refl

-- agree-ir-check:abort-after-dup
agree-abort-after-dup :
  checkProg (just pickBook)
    (fn "go" true (("n" , natL , linearG) ∷ []) natL
       (Match (Con "Pick" "yes" [])
         ( arm "yes" [] (Var "n")
         ∷ arm "no"  [] (Let "p" (pairL natL natL) affineG (Pair (Var "n") (Var "n")) Abort)
         ∷ [] )) ∷ [])
  ≡ false
agree-abort-after-dup = refl

-- agree-ir-check:erased-let-ok
agree-erased-let-ok :
  checkProg nothing
    (fn "go" true (("n" , natL , affineG) ∷ []) natL
       (Let "e" erasedL affineG Ze (Var "n")) ∷ [])
  ≡ true
agree-erased-let-ok = refl

-- agree-ir-check:erased-let-used
agree-erased-let-used :
  checkProg nothing
    (fn "go" true [] natL
       (Let "e" erasedL affineG Ze (Var "e")) ∷ [])
  ≡ false
agree-erased-let-used = refl

-- agree-ir-check:erased-let-nonze
agree-erased-let-nonze :
  checkProg nothing
    (fn "go" true [] natL
       (Let "e" erasedL affineG (Su Ze) Ze) ∷ [])
  ≡ false
agree-erased-let-nonze = refl

-- agree-ir-check:pred-reuse
agree-pred-reuse :
  checkProg (just pickBook)
    (fn "go" true (("n" , natL , reuseG) ∷ []) (pairL natL natL)
       (Match (Var "n")
         ( arm "zero" []        (Pair Ze Ze)
         ∷ arm "suc"  ("m" ∷ []) (Pair (Var "m") (Var "m"))
         ∷ [] )) ∷ [])
  ≡ true
agree-pred-reuse = refl

-- agree-ir-check:pred-affine
agree-pred-affine :
  checkProg (just pickBook)
    (fn "go" true (("n" , natL , affineG) ∷ []) (pairL natL natL)
       (Match (Var "n")
         ( arm "zero" []        (Pair Ze Ze)
         ∷ arm "suc"  ("m" ∷ []) (Pair (Var "m") (Var "m"))
         ∷ [] )) ∷ [])
  ≡ false
agree-pred-affine = refl

-- agree-ir-check:reuse-data-ok
agree-reuse-data-ok :
  checkProg nothing
    (fn "go" true (("x" , natL , affineG) ∷ []) (pairL natL natL)
       (Let "y" natL reuseG (Var "x") (Pair (Var "y") (Var "y"))) ∷ [])
  ≡ true
agree-reuse-data-ok = refl

-- agree-ir-check:reuse-nondata-bad
agree-reuse-nondata-bad :
  checkProg nothing
    (fn "go" true (("s" , streamL natL , linearG) ∷ []) (streamL natL)
       (Let "t" (streamL natL) reuseG (Var "s") (Var "t")) ∷ [])
  ≡ false
agree-reuse-nondata-bad = refl

-- agree-ir-check:wrd-none-opt-ok
agree-wrd-none-opt-ok :
  checkProg nothing
    (fn "n64" true [] (optL u64L) (Wrd u8L wnone []) ∷ [])
  ≡ true
agree-wrd-none-opt-ok = refl

-- agree-ir-check:wrd-none-nat-bad
agree-wrd-none-nat-bad :
  checkProg nothing
    (fn "bad" true [] natL (Wrd u8L wnone []) ∷ [])
  ≡ false
agree-wrd-none-nat-bad = refl

-- agree-ir-check:dup-linear-arm-binders
agree-dup-linear-arm-binders :
  checkProg (just pickBook)
    (fn "go" true (("p" , dataL "Pair1" , affineG) ∷ []) natL
       (Match (Var "p")
         ( arm "mk" ("x" ∷ "x" ∷ []) (Var "x")
         ∷ [] )) ∷ [])
  ≡ false
agree-dup-linear-arm-binders = refl

-- agree-ir-check:stream-order-abort
agree-stream-order-abort :
  checkProg nothing
    ( fn "step0" false (("c" , pairL natL natL , reuseG) ∷ ("s" , natL , affineG) ∷ [])
         (pairL natL natL) (Pair Ze Ze)
    ∷ fn "go" true (("x" , natL , linearG) ∷ []) (streamL natL)
         (Stream Abort (("c" , Pair (Var "x") (Var "x")) ∷ []) "step0")
    ∷ [] )
  ≡ false
agree-stream-order-abort = refl

-- agree-ir-check:erased-ret-bad
agree-erased-ret-bad :
  checkProg nothing
    (fn "bad" true [] erasedL Abort ∷ [])
  ≡ false
agree-erased-ret-bad = refl

-- agree-ir-check:wrd-erased-bool-bad
agree-wrd-erased-bool-bad :
  checkProg nothing
    (fn "f1" true [] wboolL (Wrd erasedL wtrue []) ∷ [])
  ≡ false
agree-wrd-erased-bool-bad = refl

-- agree-ir-check:wrd-erased-opt-bad
agree-wrd-erased-opt-bad :
  checkProg nothing
    (fn "f2" true [] (optL opaqueL) (Wrd (optL erasedL) wnone []) ∷ [])
  ≡ false
agree-wrd-erased-opt-bad = refl

-- agree-ir-check:wrd-erased-pair-bad
agree-wrd-erased-pair-bad :
  checkProg nothing
    (fn "f3" true [] opaqueL (Wrd (pairL erasedL natL) wadd []) ∷ [])
  ≡ false
agree-wrd-erased-pair-bad = refl

-- agree-ir-check:wrd-erased-su-bad
agree-wrd-erased-su-bad :
  checkProg nothing
    (fn "f4" true [] natL
       (Su (Wrd erasedL wadd (Wrd u64L (wlit ku64 1) [] ∷ []))) ∷ [])
  ≡ false
agree-wrd-erased-su-bad = refl
