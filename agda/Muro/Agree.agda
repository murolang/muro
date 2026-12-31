------------------------------------------------------------------------
-- Read the signature the agreement gate writes and run checkSig.
--
-- The text is a fuel line, then one s-expression. decide prints
-- accept, refuse, or bad. This module does not change the rules.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.Agree where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; _∨_)
open import Data.Char.Base using (Char; isDigit; isSpace; isAlpha; toℕ; _≈ᵇ_)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List.Base using (List; []; _∷_; reverse)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_)
open import Data.Product.Base using (_×_; _,_)
open import Data.String.Base using (String; fromList; toList; _++_)
open import Data.Unit.Base using (⊤)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)

open import Muro.Base using (Qty; affine; reuse; erased; Mode; run; spec; evid; Result; ok; fail)
open import Muro.Check using (checkSig)
open import Muro.Agree.Fast using (checkSigFast; checkSigFast-≡)
open import Muro.Env using (Sig; mkSig; Def; mkDef; DataDecl; mkData; Ctor; mkCtor)
open import Muro.Syntax
  using ( Tm; WOp; FOp; WKind; ku8; ku32; ku64; ki64
        ; wty; wlit; wof; wton; wadd; wsub; wmul; wcadd; wcsub; wcmul
        ; wdiv; wrem; weq; wlt; wle; wand; wor; wxor; wnot; wshl; wshr
        ; wcast; wbool; wtrue; wfalse; wopt; woptk; wsome; wnone; wlink; wlaw
        ; flit; fneg; frsqrt; fadd; fsub; fmul; fdiv; fmin; fmax; flt; fle
        ; var; typ; pi; lam; app; nat; ze; su; unit; one; empty
        ; dty; ctor; mData; mNat; mEmp; mUnit; idt; rfl; rwt; def; ann
        ; prod; pair; letp; nu; unf; ucons; i64; f32ty; tensor
        ; addi; muli; addt; toi64; packi; word; f32
        ; ivl; i0; i1; pathP; plam; papp; coe; hcom
        ; trunc; tinc; tsquash; trec
        ; quot; qcls; qeq; qsquash; qind; pdiscr
        )

------------------------------------------------------------------------
-- Maybe bind. Local, so it does not clash with Result.
------------------------------------------------------------------------

_>>=_ : ∀ {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
just x  >>= f = f x
nothing >>= _ = nothing

infixl 1 _>>=_

mmap : ∀ {A B : Set} → (A → B) → Maybe A → Maybe B
mmap f (just x) = just (f x)
mmap _ nothing  = nothing

------------------------------------------------------------------------
-- Tokens and the s-expression they build.
------------------------------------------------------------------------

data Tok : Set where
  lp rp : Tok
  atm   : String → Tok
  num   : ℕ → Tok

data S : Set where
  atm : String → S
  num : ℕ → S
  lst : List S → S

data St : Set where
  ground : St
  ident  : List Char → St
  str    : List Char → St
  esc    : List Char → St

data Frame : Set where
  fr : List S → Frame

isIdent : Char → Bool
isIdent c = isAlpha c ∨ isDigit c ∨ (c ≈ᵇ '_') ∨ (c ≈ᵇ '-') ∨ (c ≈ᵇ '\'')

readNat : List Char → ℕ
readNat = go 0
  where
  go : ℕ → List Char → ℕ
  go acc []       = acc
  go acc (c ∷ cs) = go (acc * 10 + (toℕ c ∸ toℕ '0')) cs

allDigits : List Char → Bool
allDigits []         = false
allDigits (c ∷ [])   = isDigit c
allDigits (c ∷ cs)   = isDigit c ∧ allDigits cs

classify : List Char → Tok
classify cs =
  if allDigits cs then num (readNat cs) else atm (fromList cs)

eqChars : List Char → List Char → Bool
eqChars []       []       = true
eqChars (c ∷ cs) (d ∷ ds) = (c ≈ᵇ d) ∧ eqChars cs ds
eqChars _        _        = false

eqStr : String → String → Bool
eqStr a b = eqChars (toList a) (toList b)

------------------------------------------------------------------------
-- One tail call on the remaining characters.
------------------------------------------------------------------------

lex : List Char → St → List Tok → Maybe (List Tok)
lex [] ground       acc = just (reverse acc)
lex [] (ident buf)  acc = just (reverse (classify (reverse buf) ∷ acc))
lex [] (str _)      _   = nothing
lex [] (esc _)      _   = nothing
lex (c ∷ cs) ground acc =
  if c ≈ᵇ '(' then lex cs ground (lp ∷ acc)
  else if c ≈ᵇ ')' then lex cs ground (rp ∷ acc)
  else if isSpace c then lex cs ground acc
  else if c ≈ᵇ '"' then lex cs (str []) acc
  else if isIdent c then lex cs (ident (c ∷ [])) acc
  else nothing
lex (c ∷ cs) (ident buf) acc =
  if isIdent c then lex cs (ident (c ∷ buf)) acc
  else
    let acc' = classify (reverse buf) ∷ acc in
    if isSpace c then lex cs ground acc'
    else if c ≈ᵇ '(' then lex cs ground (lp ∷ acc')
    else if c ≈ᵇ ')' then lex cs ground (rp ∷ acc')
    else if c ≈ᵇ '"' then lex cs (str []) acc'
    else nothing
lex (c ∷ cs) (str buf) acc =
  if c ≈ᵇ '"' then lex cs ground (atm (fromList (reverse buf)) ∷ acc)
  else if c ≈ᵇ '\\' then lex cs (esc buf) acc
  else lex cs (str (c ∷ buf)) acc
lex (c ∷ cs) (esc buf) acc =
  if (c ≈ᵇ '\\') ∨ (c ≈ᵇ '"') then lex cs (str (c ∷ buf)) acc
  else nothing

------------------------------------------------------------------------
-- Stack machine. Every call is on the tail of the token list.
------------------------------------------------------------------------

step : List Tok → List Frame → Maybe (List S)
step [] (fr xs ∷ []) = just (reverse xs)
step [] _ = nothing
step (lp ∷ ts) st = step ts (fr [] ∷ st)
step (rp ∷ ts) (fr xs ∷ fr ys ∷ st) =
  step ts (fr (lst (reverse xs) ∷ ys) ∷ st)
step (rp ∷ ts) (fr _ ∷ []) = nothing
step (atm s ∷ ts) (fr xs ∷ st) = step ts (fr (atm s ∷ xs) ∷ st)
step (num n ∷ ts) (fr xs ∷ st) = step ts (fr (num n ∷ xs) ∷ st)
step _ _ = nothing

only : List S → Maybe S
only (x ∷ []) = just x
only _        = nothing

parseSexp : String → Maybe S
parseSexp s =
  lex (toList s) ground [] >>= λ ts →
  step ts (fr [] ∷ []) >>= λ xs →
  only xs

------------------------------------------------------------------------
-- Atoms that do not contain a term.
------------------------------------------------------------------------

nullary : (n : ℕ) → String → Maybe (Tm n)
nullary _ s =
  if eqStr s "typ" then just typ
  else if eqStr s "nat" then just nat
  else if eqStr s "ze" then just ze
  else if eqStr s "unit" then just unit
  else if eqStr s "one" then just one
  else if eqStr s "empty" then just empty
  else if eqStr s "rfl" then just rfl
  else if eqStr s "i64" then just i64
  else if eqStr s "f32ty" then just f32ty
  else if eqStr s "ivl" then just ivl
  else if eqStr s "i0" then just i0
  else if eqStr s "i1" then just i1
  else nothing

numOf : S → Maybe ℕ
numOf (num k) = just k
numOf _       = nothing

atomOf : S → Maybe String
atomOf (atm s) = just s
atomOf _       = nothing

natFin : (n : ℕ) → ℕ → Maybe (Fin n)
natFin zero    _       = nothing
natFin (suc _) zero    = just fzero
natFin (suc n) (suc k) = mmap fsuc (natFin n k)

kindOf : S → Maybe WKind
kindOf (atm s) =
  if eqStr s "ku8" then just ku8
  else if eqStr s "ku32" then just ku32
  else if eqStr s "ku64" then just ku64
  else if eqStr s "ki64" then just ki64
  else nothing
kindOf _ = nothing

qtyOf : S → Maybe Qty
qtyOf (atm s) =
  if eqStr s "affine" then just affine
  else if eqStr s "reuse" then just reuse
  else if eqStr s "erased" then just erased
  else nothing
qtyOf _ = nothing

modeOf : S → Maybe Mode
modeOf (atm s) =
  if eqStr s "run" then just run
  else if eqStr s "spec" then just spec
  else if eqStr s "evid" then just evid
  else nothing
modeOf _ = nothing

wopAtom : String → Maybe WOp
wopAtom s =
  if eqStr s "wton" then just wton
  else if eqStr s "wadd" then just wadd
  else if eqStr s "wsub" then just wsub
  else if eqStr s "wmul" then just wmul
  else if eqStr s "wcadd" then just wcadd
  else if eqStr s "wcsub" then just wcsub
  else if eqStr s "wcmul" then just wcmul
  else if eqStr s "wdiv" then just wdiv
  else if eqStr s "wrem" then just wrem
  else if eqStr s "weq" then just weq
  else if eqStr s "wlt" then just wlt
  else if eqStr s "wle" then just wle
  else if eqStr s "wand" then just wand
  else if eqStr s "wor" then just wor
  else if eqStr s "wxor" then just wxor
  else if eqStr s "wnot" then just wnot
  else if eqStr s "wshl" then just wshl
  else if eqStr s "wshr" then just wshr
  else if eqStr s "wbool" then just wbool
  else if eqStr s "wtrue" then just wtrue
  else if eqStr s "wfalse" then just wfalse
  else if eqStr s "wopt" then just wopt
  else if eqStr s "wsome" then just wsome
  else if eqStr s "wnone" then just wnone
  else if eqStr s "wlink" then just wlink
  else if eqStr s "wlaw" then just wlaw
  else nothing

wopForm : String → List S → Maybe WOp
wopForm s (k ∷ []) =
  kindOf k >>= λ kd →
  if eqStr s "wty" then just (wty kd)
  else if eqStr s "wof" then just (wof kd)
  else if eqStr s "wcast" then just (wcast kd)
  else if eqStr s "woptk" then just (woptk kd)
  else nothing
wopForm s (k ∷ num n ∷ []) =
  if eqStr s "wlit" then (kindOf k >>= λ kd → just (wlit kd n)) else nothing
wopForm _ _ = nothing

wop : S → Maybe WOp
wop (atm s)             = wopAtom s
wop (lst (atm s ∷ xs))  = wopForm s xs
wop _                   = nothing

fopAtom : String → Maybe FOp
fopAtom s =
  if eqStr s "fneg" then just fneg
  else if eqStr s "frsqrt" then just frsqrt
  else if eqStr s "fadd" then just fadd
  else if eqStr s "fsub" then just fsub
  else if eqStr s "fmul" then just fmul
  else if eqStr s "fdiv" then just fdiv
  else if eqStr s "fmin" then just fmin
  else if eqStr s "fmax" then just fmax
  else if eqStr s "flt" then just flt
  else if eqStr s "fle" then just fle
  else nothing

fop : S → Maybe FOp
fop (atm s) = fopAtom s
fop (lst (atm s ∷ num k ∷ [])) =
  if eqStr s "flit" then just (flit k) else nothing
fop _ = nothing

natList : List S → Maybe (List ℕ)
natList []             = just []
natList (num k ∷ xs)   = natList xs >>= λ ks → just (k ∷ ks)
natList _              = nothing

arsOf : S → Maybe (List ℕ)
arsOf (lst (atm s ∷ xs)) =
  if eqStr s "ars" then natList xs else nothing
arsOf _ = nothing

-- Combine results. These do not call term, so they stay outside the
-- mutual block. The recursive calls are arguments, not under a lambda.
seq2 : ∀ {A B C : Set} → Maybe A → Maybe B → (A → B → C) → Maybe C
seq2 (just a) (just b) f = just (f a b)
seq2 _ _ _ = nothing

seq3 : ∀ {A B C D : Set} → Maybe A → Maybe B → Maybe C → (A → B → C → D) → Maybe D
seq3 (just a) (just b) (just c) f = just (f a b c)
seq3 _ _ _ _ = nothing

seq4 : ∀ {A B C D E : Set} → Maybe A → Maybe B → Maybe C → Maybe D → (A → B → C → D → E) → Maybe E
seq4 (just a) (just b) (just c) (just d) f = just (f a b c d)
seq4 _ _ _ _ _ = nothing

------------------------------------------------------------------------
-- Terms. The s-expression is the decreasing argument, and it is first,
-- so a larger context (suc n) is not the structural measure.
-- term calls sit in the clause that matched the cons.
------------------------------------------------------------------------

mutual
  term : S → (n : ℕ) → Maybe (Tm n)
  term (atm s) n = nullary n s
  term (num _) _ = nothing
  term (lst []) _ = nothing
  term (lst (atm s ∷ xs)) n = dispatch s xs n
  term (lst _) _ = nothing

  terms : List S → (n : ℕ) → Maybe (List (Tm n))
  terms [] _ = just []
  terms (x ∷ xs) n = seq2 (term x n) (terms xs n) _∷_

  bsOf : S → (n : ℕ) → Maybe (List (Tm n))
  bsOf (lst (atm s ∷ xs)) n =
    if eqStr s "bs" then terms xs n else nothing
  bsOf _ _ = nothing

  dispatch : String → List S → (n : ℕ) → Maybe (Tm n)
  dispatch _ [] _ = nothing
  dispatch s (x ∷ []) n =
    if eqStr s "word" then mmap (λ o → word o []) (wop x)
    else if eqStr s "f32" then mmap (λ o → f32 o []) (fop x)
    else if eqStr s "su" then mmap su (term x n)
    else if eqStr s "ucons" then mmap ucons (term x n)
    else if eqStr s "toi64" then mmap toi64 (term x n)
    else if eqStr s "nu" then mmap nu (term x (suc n))
    else if eqStr s "plam" then mmap plam (term x (suc n))
    else if eqStr s "trunc" then mmap trunc (term x n)
    else if eqStr s "tinc" then mmap tinc (term x n)
    else if eqStr s "qcls" then mmap qcls (term x n)
    else if eqStr s "var" then (numOf x >>= λ k → mmap var (natFin n k))
    else if eqStr s "dty" then mmap dty (numOf x)
    else if eqStr s "def" then mmap def (numOf x)
    else nothing
  dispatch s (x ∷ y ∷ []) n =
    if eqStr s "word" then seq2 (wop x) (terms (y ∷ []) n) word
    else if eqStr s "f32" then seq2 (fop x) (terms (y ∷ []) n) f32
    else if eqStr s "app" then seq2 (term x n) (term y n) app
    else if eqStr s "prod" then seq2 (term x n) (term y n) prod
    else if eqStr s "pair" then seq2 (term x n) (term y n) pair
    else if eqStr s "ann" then seq2 (term x n) (term y n) ann
    else if eqStr s "addi" then seq2 (term x n) (term y n) addi
    else if eqStr s "muli" then seq2 (term x n) (term y n) muli
    else if eqStr s "addt" then seq2 (term x n) (term y n) addt
    else if eqStr s "packi" then seq2 (term x n) (term y n) packi
    else if eqStr s "tensor" then seq2 (term x n) (term y n) tensor
    else if eqStr s "unf" then seq2 (term x n) (term y n) unf
    else if eqStr s "papp" then seq2 (term x n) (term y n) papp
    else if eqStr s "quot" then seq2 (term x n) (term y n) quot
    else if eqStr s "pdiscr" then seq2 (term x n) (term y n) pdiscr
    else if eqStr s "memp" then seq2 (term x n) (term y (suc n)) mEmp
    else if eqStr s "letp" then seq2 (term x n) (term y (suc (suc n))) letp
    else if eqStr s "ctor" then seq2 (numOf x) (numOf y) ctor
    else nothing
  dispatch s (x ∷ y ∷ z ∷ []) n =
    if eqStr s "word" then seq2 (wop x) (terms (y ∷ z ∷ []) n) word
    else if eqStr s "f32" then seq2 (fop x) (terms (y ∷ z ∷ []) n) f32
    else if eqStr s "pi" then seq3 (qtyOf x) (term y n) (term z (suc n)) pi
    else if eqStr s "lam" then seq3 (qtyOf x) (term y n) (term z (suc n)) lam
    else if eqStr s "idt" then seq3 (term x n) (term y n) (term z n) idt
    else if eqStr s "pathp" then seq3 (term x (suc n)) (term y n) (term z n) pathP
    else if eqStr s "tsquash" then seq3 (term x n) (term y n) (term z n) tsquash
    else if eqStr s "qsquash" then seq3 (term x n) (term y n) (term z n) qsquash
    else if eqStr s "munit" then seq3 (term x n) (term y (suc n)) (term z n) mUnit
    else if eqStr s "rwt" then seq3 (term x n) (term y (suc n)) (term z n) rwt
    else nothing
  dispatch s (x ∷ y ∷ z ∷ w ∷ []) n =
    if eqStr s "word" then seq2 (wop x) (terms (y ∷ z ∷ w ∷ []) n) word
    else if eqStr s "f32" then seq2 (fop x) (terms (y ∷ z ∷ w ∷ []) n) f32
    else if eqStr s "mnat" then
      seq4 (term x n) (term y (suc n)) (term z n) (term w (suc n)) mNat
    else if eqStr s "mdata" then
      seq4 (term x n) (term y (suc n)) (arsOf z) (bsOf w n) mData
    else if eqStr s "coe" then
      seq4 (term x n) (term y n) (term z (suc n)) (term w n) coe
    else if eqStr s "qeq" then
      seq4 (term x n) (term y n) (term z n) (term w n) qeq
    else nothing
  dispatch s (x ∷ y ∷ z ∷ w ∷ v ∷ []) n =
    if eqStr s "word" then seq2 (wop x) (terms (y ∷ z ∷ w ∷ v ∷ []) n) word
    else if eqStr s "f32" then seq2 (fop x) (terms (y ∷ z ∷ w ∷ v ∷ []) n) f32
    else if eqStr s "trec" then
      (term x n >>= λ A →
       term y n >>= λ B →
       term z n >>= λ h →
       term w n >>= λ f →
       term v n >>= λ e →
       just (trec A B h f e))
    else nothing
  dispatch s (x ∷ y ∷ z ∷ w ∷ v ∷ u ∷ c ∷ []) n =
    if eqStr s "word" then seq2 (wop x) (terms (y ∷ z ∷ w ∷ v ∷ u ∷ c ∷ []) n) word
    else if eqStr s "f32" then seq2 (fop x) (terms (y ∷ z ∷ w ∷ v ∷ u ∷ c ∷ []) n) f32
    else if eqStr s "hcom" then
      (term x n >>= λ r →
       term y n >>= λ s′ →
       term z (suc n) >>= λ A →
       term w n >>= λ x′ →
       term v (suc n) >>= λ u0 →
       term u (suc n) >>= λ u1 →
       term c (suc n) >>= λ cap →
       just (hcom r s′ A x′ u0 u1 cap))
    else if eqStr s "qind" then
      (term x n >>= λ A →
       term y n >>= λ R →
       term z n >>= λ B →
       term w n >>= λ h →
       term v n >>= λ f →
       term u n >>= λ resp →
       term c n >>= λ e →
       just (qind A R B h f resp e))
    else nothing
  dispatch s (x ∷ y ∷ z ∷ w ∷ v ∷ xs) n =
    if eqStr s "word" then seq2 (wop x) (terms (y ∷ z ∷ w ∷ v ∷ xs) n) word
    else if eqStr s "f32" then seq2 (fop x) (terms (y ∷ z ∷ w ∷ v ∷ xs) n) f32
    else nothing

------------------------------------------------------------------------
-- Signature. These call term and are not called from term.
------------------------------------------------------------------------

qtyList : List S → Maybe (List Qty)
qtyList []       = just []
qtyList (x ∷ xs) = qtyOf x >>= λ q → qtyList xs >>= λ qs → just (q ∷ qs)

qsOf : S → Maybe (List Qty)
qsOf (lst (atm s ∷ xs)) = if eqStr s "qs" then qtyList xs else nothing
qsOf _ = nothing

ixOne : S → Maybe (Qty × Tm 0)
ixOne (lst (q ∷ t ∷ [])) = qtyOf q >>= λ q' → term t 0 >>= λ tm → just (q' , tm)
ixOne _ = nothing

ixList : List S → Maybe (List (Qty × Tm 0))
ixList []       = just []
ixList (x ∷ xs) = ixOne x >>= λ i → ixList xs >>= λ is → just (i ∷ is)

ixsOf : S → Maybe (List (Qty × Tm 0))
ixsOf (lst (atm s ∷ xs)) = if eqStr s "ixs" then ixList xs else nothing
ixsOf _ = nothing

ctorOne : S → Maybe Ctor
ctorOne (lst (atm tag ∷ name ∷ ty ∷ [])) =
  if eqStr tag "ctor" then
    (atomOf name >>= λ nm → term ty 0 >>= λ t → just (mkCtor nm t))
  else nothing
ctorOne _ = nothing

ctorList : List S → Maybe (List Ctor)
ctorList []       = just []
ctorList (x ∷ xs) = ctorOne x >>= λ c → ctorList xs >>= λ cs → just (c ∷ cs)

ctorsOf : S → Maybe (List Ctor)
ctorsOf (lst (atm s ∷ xs)) = if eqStr s "ctors" then ctorList xs else nothing
ctorsOf _ = nothing

dataOne : S → Maybe DataDecl
dataOne (lst (atm tag ∷ name ∷ qs ∷ ixs ∷ ctors ∷ [])) =
  if eqStr tag "data" then
    (atomOf name >>= λ nm →
     qsOf qs >>= λ qs' →
     ixsOf ixs >>= λ ixs' →
     ctorsOf ctors >>= λ cs →
     just (mkData nm qs' ixs' cs))
  else nothing
dataOne _ = nothing

dataList : List S → Maybe (List DataDecl)
dataList []       = just []
dataList (x ∷ xs) = dataOne x >>= λ d → dataList xs >>= λ ds → just (d ∷ ds)

datasOf : S → Maybe (List DataDecl)
datasOf (lst (atm s ∷ xs)) = if eqStr s "datas" then dataList xs else nothing
datasOf _ = nothing

defOne : S → Maybe Def
defOne (lst (atm tag ∷ name ∷ mode ∷ ty ∷ body ∷ [])) =
  if eqStr tag "def" then
    (atomOf name >>= λ nm →
     modeOf mode >>= λ m →
     term ty 0 >>= λ t →
     term body 0 >>= λ b →
     just (mkDef nm m t b))
  else nothing
defOne _ = nothing

defList : List S → Maybe (List Def)
defList []       = just []
defList (x ∷ xs) = defOne x >>= λ d → defList xs >>= λ ds → just (d ∷ ds)

defsOf : S → Maybe (List Def)
defsOf (lst (atm s ∷ xs)) = if eqStr s "defs" then defList xs else nothing
defsOf _ = nothing

sigOf : S → Maybe Sig
sigOf (lst (atm tag ∷ d ∷ e ∷ [])) =
  if eqStr tag "sig" then
    (datasOf d >>= λ ds → defsOf e >>= λ fs → just (mkSig ds fs))
  else nothing
sigOf _ = nothing

------------------------------------------------------------------------
-- Fuel line, then one signature. No leading space on the fuel line.
------------------------------------------------------------------------

nl : String
nl = "\n"

bad : String → String
bad m = "bad" ++ nl ++ m

refuse : String → String
refuse m = "refuse" ++ nl ++ m

fuelSplit : List Char → Maybe (ℕ × List Char)
fuelSplit cs = go cs []
  where
  fin : List Char → List Char → Maybe (ℕ × List Char)
  fin [] _     = nothing
  fin buf rest = just (readNat (reverse buf) , rest)

  go : List Char → List Char → Maybe (ℕ × List Char)
  go [] _ = nothing
  go (c ∷ rest) buf =
    if c ≈ᵇ '\n' then fin buf rest
    else if isDigit c then go rest (c ∷ buf)
    else nothing

onResult : Result ⊤ → String
onResult (ok _)   = "accept"
onResult (fail m) = refuse m

onSig : ℕ → Maybe Sig → String
onSig _ nothing  = bad "expected a signature"
onSig k (just σ) = onResult (checkSigFast k σ)

onSig-≡ : ∀ k σ → onSig k (just σ) ≡ onResult (checkSig k σ)
onSig-≡ k σ = cong onResult (checkSigFast-≡ k σ)

onSexp : ℕ → Maybe S → String
onSexp _ nothing = bad "expected one s-expression"
onSexp k (just e) = onSig k (sigOf e)

onFuel : Maybe (ℕ × List Char) → String
onFuel nothing           = bad "expected a fuel line"
onFuel (just (k , rest)) = onSexp k (parseSexp (fromList rest))

decide : String → String
decide s = onFuel (fuelSplit (toList s))

private
  emptyAccepts : decide "0\n(sig (datas) (defs))" ≡ "accept"
  emptyAccepts = refl

  missingFuel : decide "(sig (datas) (defs))" ≡ bad "expected a fuel line"
  missingFuel = refl
