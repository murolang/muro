------------------------------------------------------------------------
-- S-expression harness for cross-checking Muro.Deriv against Elixir.
--
-- Each non-empty input line is `(deriv S (m1 m2 ...))` where `S` is a
-- finite `Proto` and `m1 m2 ...` are `Mv` moves. `decideDerivLine`
-- evaluates `Muro.Deriv.δ*` and prints `ok <residual>`, `none`, or
-- `bad <reason>`. This module stays `--safe --without-K` with no
-- `--guardedness`.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.Agree.Deriv where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; _∨_)
open import Data.Char.Base using (Char; isDigit; isSpace; isAlpha; toℕ; _≈ᵇ_)
open import Data.List.Base using (List; []; _∷_; reverse; map)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_)
open import Data.Nat.Show using (show)
open import Data.Product using (_×_; _,_; ∃)
open import Data.String.Base using (String; fromList; toList; _++_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Negation using (¬_)

open import Muro.Session using
  ( Fld; fNat; fBound; fBit; fUnit; fPair; fPar; fSelf; fDat
  ; Ctor; ctor; Decl; mkDecl
  ; NExp; nlit; nvar
  ; Fields; noFields; named
  ; Ty; nat; bit; unit; pair; vec; dat
  ; Row; noRow; cell
  ; Val; zero; suc; b0; b1; tt; tup; rep; con
  ; Spine; snil; scons
  ; Tag; tagNat; tagBit; tagDat
  ; Scrut; byVal; byRun; bySplit
  ; Proto; end; send; recv; dsend; drecv; esend; erecv
  ; isend; irecv; choose; branch; pcase
  )
  renaming (rec to trec)
open import Muro.Prefix using (Dir; out; inn; Mv; say; sel; Leg)
open import Muro.Deriv using (δ*; leg-δ*; δ*-sound)

------------------------------------------------------------------------
-- Maybe helpers.
------------------------------------------------------------------------

_>>=_ : ∀ {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
just x  >>= f = f x
nothing >>= _ = nothing

infixl 1 _>>=_

mmap : ∀ {A B : Set} → (A → B) → Maybe A → Maybe B
mmap f (just x) = just (f x)
mmap _ nothing  = nothing

seq2 : ∀ {A B C : Set} → Maybe A → Maybe B → (A → B → C) → Maybe C
seq2 (just a) (just b) f = just (f a b)
seq2 _ _ _ = nothing

seq3 : ∀ {A B C D : Set} → Maybe A → Maybe B → Maybe C → (A → B → C → D) → Maybe D
seq3 (just a) (just b) (just c) f = just (f a b c)
seq3 _ _ _ _ = nothing

------------------------------------------------------------------------
-- S-expression lexer and parser, structural on character and token lists.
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
allDigits []       = false
allDigits (c ∷ []) = isDigit c
allDigits (c ∷ cs) = isDigit c ∧ allDigits cs

classify : List Char → Tok
classify cs =
  if allDigits cs then num (readNat cs) else atm (fromList cs)

eqChars : List Char → List Char → Bool
eqChars []       []       = true
eqChars (c ∷ cs) (d ∷ ds) = (c ≈ᵇ d) ∧ eqChars cs ds
eqChars _        _        = false

eqStr : String → String → Bool
eqStr a b = eqChars (toList a) (toList b)

lex : List Char → St → List Tok → Maybe (List Tok)
lex [] ground      acc = just (reverse acc)
lex [] (ident buf) acc = just (reverse (classify (reverse buf) ∷ acc))
lex [] (str _)     _   = nothing
lex [] (esc _)     _   = nothing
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

stepParse : List Tok → List Frame → Maybe (List S)
stepParse [] (fr xs ∷ []) = just (reverse xs)
stepParse [] _ = nothing
stepParse (lp ∷ ts) st = stepParse ts (fr [] ∷ st)
stepParse (rp ∷ ts) (fr xs ∷ fr ys ∷ st) =
  stepParse ts (fr (lst (reverse xs) ∷ ys) ∷ st)
stepParse (rp ∷ _) (fr _ ∷ []) = nothing
stepParse (rp ∷ _) [] = nothing
stepParse (atm s ∷ ts) (fr xs ∷ st) = stepParse ts (fr (atm s ∷ xs) ∷ st)
stepParse (atm _ ∷ _) [] = nothing
stepParse (num n ∷ ts) (fr xs ∷ st) = stepParse ts (fr (num n ∷ xs) ∷ st)
stepParse (num _ ∷ _) [] = nothing

only : List S → Maybe S
only (x ∷ []) = just x
only _        = nothing

parseSexp : String → Maybe S
parseSexp s =
  lex (toList s) ground [] >>= λ ts →
  stepParse ts (fr [] ∷ []) >>= λ xs →
  only xs

------------------------------------------------------------------------
-- Line splitting and string printing helpers.
------------------------------------------------------------------------

allSpace : List Char → Bool
allSpace []       = true
allSpace (c ∷ cs) = isSpace c ∧ allSpace cs

splitLines : String → List String
splitLines s = go (toList s) [] []
  where
  flush : List Char → List String → List String
  flush buf acc =
    let line = reverse buf in
    if allSpace line then acc else fromList line ∷ acc

  go : List Char → List Char → List String → List String
  go [] buf acc = reverse (flush buf acc)
  go (c ∷ cs) buf acc =
    if c ≈ᵇ '\n' then go cs [] (flush buf acc)
    else if c ≈ᵇ '\r' then go cs buf acc
    else go cs (c ∷ buf) acc

joinWith : String → List String → String
joinWith _   []       = ""
joinWith _   (x ∷ []) = x
joinWith sep (x ∷ xs) = x ++ sep ++ joinWith sep xs

joinLines : List String → String
joinLines = joinWith "\n"

joinSpaces : List String → String
joinSpaces = joinWith " "

escapeChars : List Char → List Char
escapeChars [] = []
escapeChars (c ∷ cs) =
  if (c ≈ᵇ '\\') ∨ (c ≈ᵇ '"')
  then '\\' ∷ c ∷ escapeChars cs
  else c ∷ escapeChars cs

quoteStr : String → String
quoteStr s = "\"" ++ fromList (escapeChars (toList s)) ++ "\""

------------------------------------------------------------------------
-- Parsing Decl, Ty, Val, Mv, Scrut, and Proto from S-expressions.
------------------------------------------------------------------------

nexpOf : S → Maybe NExp
nexpOf (lst (atm s ∷ num n ∷ [])) = if eqStr s "nlit" then just (nlit n) else nothing
nexpOf (lst (atm s ∷ atm x ∷ [])) = if eqStr s "nvar" then just (nvar x) else nothing
nexpOf _ = nothing

mutual
  fldOf : S → Maybe Fld
  fldOf (atm s) =
    if eqStr s "fnat" then just fNat
    else if eqStr s "fbit" then just fBit
    else if eqStr s "funit" then just fUnit
    else nothing
  fldOf (lst (atm s ∷ num w ∷ [])) =
    if eqStr s "fbound" then just (fBound w)
    else if eqStr s "fpar" then just (fPar w)
    else nothing
  fldOf (lst (atm s ∷ a ∷ b ∷ [])) =
    if eqStr s "fpair" then seq2 (fldOf a) (fldOf b) fPair
    else if eqStr s "fdat" then fdatOf a b
    else nothing
  fldOf (lst (atm s ∷ lst fs ∷ [])) =
    if eqStr s "fself" then mmap fSelf (fldsOf fs) else nothing
  fldOf _ = nothing

  fdatOf : S → S → Maybe Fld
  fdatOf d (lst fs) = seq2 (declOf d) (fldsOf fs) fDat
  fdatOf _ _ = nothing

  fldsOf : List S → Maybe (List Fld)
  fldsOf [] = just []
  fldsOf (x ∷ xs) = seq2 (fldOf x) (fldsOf xs) _∷_

  ctorOf : S → Maybe Ctor
  ctorOf (lst (atm s ∷ atm nm ∷ lst fs ∷ [])) =
    if eqStr s "ctor" then mmap (ctor nm) (fldsOf fs) else nothing
  ctorOf _ = nothing

  ctorsOf : List S → Maybe (List Ctor)
  ctorsOf [] = just []
  ctorsOf (x ∷ xs) = seq2 (ctorOf x) (ctorsOf xs) _∷_

  declOf : S → Maybe Decl
  declOf (lst (atm s ∷ atm nm ∷ num np ∷ lst cs ∷ [])) =
    if eqStr s "decl" then mmap (mkDecl nm np) (ctorsOf cs) else nothing
  declOf _ = nothing

mutual
  tyOf : S → Maybe Ty
  tyOf (atm s) =
    if eqStr s "nat" then just nat
    else if eqStr s "bit" then just bit
    else if eqStr s "unit" then just unit
    else nothing
  tyOf (lst (atm s ∷ lst fs ∷ [])) =
    if eqStr s "rec" then mmap trec (fieldsOf fs) else nothing
  tyOf (lst (atm s ∷ a ∷ b ∷ [])) =
    if eqStr s "pair" then seq2 (tyOf a) (tyOf b) pair
    else if eqStr s "vec" then seq2 (tyOf a) (nexpOf b) vec
    else if eqStr s "dat" then datTyOf a b
    else nothing
  tyOf _ = nothing

  datTyOf : S → S → Maybe Ty
  datTyOf d (lst as) = seq2 (declOf d) (tysOf as) dat
  datTyOf _ _ = nothing

  tysOf : List S → Maybe (List Ty)
  tysOf [] = just []
  tysOf (x ∷ xs) = seq2 (tyOf x) (tysOf xs) _∷_

  fieldsOf : List S → Maybe Fields
  fieldsOf [] = just noFields
  fieldsOf (lst (atm s ∷ atm nm ∷ a ∷ []) ∷ rest) =
    if eqStr s "field" then seq2 (tyOf a) (fieldsOf rest) (named nm) else nothing
  fieldsOf _ = nothing

natVal : ℕ → Val nat
natVal zero    = zero
natVal (suc n) = suc (natVal n)

bitVal : String → Maybe (Val bit)
bitVal s =
  if eqStr s "b0" then just b0
  else if eqStr s "b1" then just b1
  else nothing

mutual
  valOf : S → (A : Ty) → Maybe (Val A)
  valOf (num n) nat = just (natVal n)
  valOf (atm s) bit = bitVal s
  valOf (atm s) unit = if eqStr s "tt" then just tt else nothing
  valOf (lst (atm s ∷ a ∷ b ∷ [])) (pair A B) =
    if eqStr s "tup" then seq2 (valOf a A) (valOf b B) tup else nothing
  valOf (lst (atm s ∷ lst vs ∷ [])) (trec fs) =
    if eqStr s "row" then mmap trec (rowOf vs fs) else nothing
  valOf (lst (atm s ∷ v ∷ [])) (vec A _) =
    if eqStr s "rep" then mmap rep (valOf v A) else nothing
  valOf (lst (atm s ∷ atm c ∷ lst sp ∷ [])) (dat _ _) =
    if eqStr s "con" then mmap (con c) (spineOf sp) else nothing
  valOf _ _ = nothing

  rowOf : List S → (fs : Fields) → Maybe (Row fs)
  rowOf [] noFields = just noRow
  rowOf (v ∷ vs) (named _ A fs) = seq2 (valOf v A) (rowOf vs fs) cell
  rowOf _ _ = nothing

  spineOf : List S → Maybe Spine
  spineOf [] = just snil
  spineOf (lst (atm s ∷ a ∷ v ∷ []) ∷ sp) with eqStr s "arg" | tyOf a
  ... | true | just A = seq2 (valOf v A) (spineOf sp) (scons A)
  ... | _    | _      = nothing
  spineOf _ = nothing

dirOf : S → Maybe Dir
dirOf (atm s) =
  if eqStr s "out" then just out
  else if eqStr s "inn" then just inn
  else nothing
dirOf _ = nothing

mvOf : S → Maybe Mv
mvOf (lst (atm s ∷ d ∷ a ∷ v ∷ [])) with eqStr s "say" | dirOf d | tyOf a
... | true | just dr | just A = mmap (say dr A) (valOf v A)
... | _    | _       | _      = nothing
mvOf (lst (atm s ∷ d ∷ atm b ∷ [])) =
  if eqStr s "sel" then seq2 (dirOf d) (bitVal b) sel else nothing
mvOf _ = nothing

mvsOf : S → Maybe (List Mv)
mvsOf (lst xs) = go xs
  where
  go : List S → Maybe (List Mv)
  go [] = just []
  go (m ∷ ms) = seq2 (mvOf m) (go ms) _∷_
mvsOf _ = nothing

strListOf : List S → Maybe (List String)
strListOf [] = just []
strListOf (atm s ∷ xs) = mmap (s ∷_) (strListOf xs)
strListOf _ = nothing

tagOf : S → Maybe Tag
tagOf (lst (atm s ∷ atm x ∷ num w ∷ [])) =
  if eqStr s "tagNat" then just (tagNat x w) else nothing
tagOf (lst (atm s ∷ atm x ∷ [])) =
  if eqStr s "tagBit" then just (tagBit x) else nothing
tagOf (lst (atm s ∷ atm x ∷ lst cs ∷ [])) =
  if eqStr s "tagDat" then mmap (tagDat x) (strListOf cs) else nothing
tagOf _ = nothing

tagsOf : List S → Maybe (List Tag)
tagsOf [] = just []
tagsOf (x ∷ xs) = seq2 (tagOf x) (tagsOf xs) _∷_

scrutOf : S → Maybe Scrut
scrutOf (lst (atm s ∷ atm x ∷ [])) =
  if eqStr s "byVal" then just (byVal x) else nothing
scrutOf (lst (atm s ∷ atm f ∷ atm x ∷ t ∷ [])) =
  if eqStr s "byRun" then mmap (byRun f x) (tyOf t) else nothing
scrutOf (lst (atm s ∷ atm f ∷ lst ts ∷ t ∷ [])) =
  if eqStr s "bySplit" then seq2 (tagsOf ts) (tyOf t) (bySplit f) else nothing
scrutOf _ = nothing

mutual
  protoOf : S → Maybe Proto
  protoOf (atm s) = if eqStr s "end" then just end else nothing
  protoOf (lst (atm s ∷ a ∷ b ∷ [])) =
    if eqStr s "send" then seq2 (tyOf a) (protoOf b) send
    else if eqStr s "recv" then seq2 (tyOf a) (protoOf b) recv
    else if eqStr s "choose" then seq2 (protoOf a) (protoOf b) choose
    else if eqStr s "branch" then seq2 (protoOf a) (protoOf b) branch
    else if eqStr s "pcase" then pcaseOf a b
    else nothing
  protoOf (lst (atm s ∷ atm x ∷ a ∷ b ∷ [])) =
    if eqStr s "dsend" then seq2 (tyOf a) (protoOf b) (dsend x)
    else if eqStr s "drecv" then seq2 (tyOf a) (protoOf b) (drecv x)
    else if eqStr s "esend" then seq2 (nexpOf a) (protoOf b) (esend x)
    else if eqStr s "erecv" then seq2 (nexpOf a) (protoOf b) (erecv x)
    else if eqStr s "isend" then seq2 (protoOf a) (protoOf b) (isend x)
    else if eqStr s "irecv" then seq2 (protoOf a) (protoOf b) (irecv x)
    else nothing
  protoOf _ = nothing

  pcaseOf : S → S → Maybe Proto
  pcaseOf sc (lst as) = seq2 (scrutOf sc) (armsOf as) pcase
  pcaseOf _ _ = nothing

  armsOf : List S → Maybe (List (String × Proto))
  armsOf [] = just []
  armsOf (lst (atm c ∷ p ∷ []) ∷ rest) =
    seq2 (protoOf p) (armsOf rest) (λ q qs → (c , q) ∷ qs)
  armsOf _ = nothing

------------------------------------------------------------------------
-- Canonical S-expression printing for residual protocols and types.
------------------------------------------------------------------------

showNExp : NExp → String
showNExp (nlit n) = "(nlit " ++ show n ++ ")"
showNExp (nvar x) = "(nvar " ++ quoteStr x ++ ")"

mutual
  showFld : Fld → String
  showFld fNat = "fnat"
  showFld (fBound w) = "(fbound " ++ show w ++ ")"
  showFld fBit = "fbit"
  showFld fUnit = "funit"
  showFld (fPair a b) = "(fpair " ++ showFld a ++ " " ++ showFld b ++ ")"
  showFld (fPar i) = "(fpar " ++ show i ++ ")"
  showFld (fSelf fs) = "(fself (" ++ joinSpaces (showFlds fs) ++ "))"
  showFld (fDat d fs) = "(fdat " ++ showDecl d ++ " (" ++ joinSpaces (showFlds fs) ++ "))"

  showFlds : List Fld → List String
  showFlds [] = []
  showFlds (f ∷ fs) = showFld f ∷ showFlds fs

  showCtor : Ctor → String
  showCtor (ctor nm fs) = "(ctor " ++ quoteStr nm ++ " (" ++ joinSpaces (showFlds fs) ++ "))"

  showCtors : List Ctor → List String
  showCtors [] = []
  showCtors (c ∷ cs) = showCtor c ∷ showCtors cs

  showDecl : Decl → String
  showDecl (mkDecl nm np cs) =
    "(decl " ++ quoteStr nm ++ " " ++ show np ++ " (" ++ joinSpaces (showCtors cs) ++ "))"

mutual
  showTy : Ty → String
  showTy nat = "nat"
  showTy bit = "bit"
  showTy unit = "unit"
  showTy (pair A B) = "(pair " ++ showTy A ++ " " ++ showTy B ++ ")"
  showTy (trec fs) = "(rec (" ++ joinSpaces (showFields fs) ++ "))"
  showTy (vec A e) = "(vec " ++ showTy A ++ " " ++ showNExp e ++ ")"
  showTy (dat d as) = "(dat " ++ showDecl d ++ " (" ++ joinSpaces (showTys as) ++ "))"

  showTys : List Ty → List String
  showTys [] = []
  showTys (A ∷ as) = showTy A ∷ showTys as

  showFields : Fields → List String
  showFields noFields = []
  showFields (named nm A fs) =
    ("(field " ++ quoteStr nm ++ " " ++ showTy A ++ ")") ∷ showFields fs

showTag : Tag → String
showTag (tagNat x w) = "(tagNat " ++ quoteStr x ++ " " ++ show w ++ ")"
showTag (tagBit x) = "(tagBit " ++ quoteStr x ++ ")"
showTag (tagDat x cs) = "(tagDat " ++ quoteStr x ++ " (" ++ joinSpaces (map quoteStr cs) ++ "))"

showScrut : Scrut → String
showScrut (byVal x) = "(byVal " ++ quoteStr x ++ ")"
showScrut (byRun f x T) = "(byRun " ++ quoteStr f ++ " " ++ quoteStr x ++ " " ++ showTy T ++ ")"
showScrut (bySplit f ts T) =
  "(bySplit " ++ quoteStr f ++ " (" ++ joinSpaces (map showTag ts) ++ ") " ++ showTy T ++ ")"

mutual
  showProto : Proto → String
  showProto end = "end"
  showProto (send A S) = "(send " ++ showTy A ++ " " ++ showProto S ++ ")"
  showProto (recv A S) = "(recv " ++ showTy A ++ " " ++ showProto S ++ ")"
  showProto (dsend x A S) = "(dsend " ++ quoteStr x ++ " " ++ showTy A ++ " " ++ showProto S ++ ")"
  showProto (drecv x A S) = "(drecv " ++ quoteStr x ++ " " ++ showTy A ++ " " ++ showProto S ++ ")"
  showProto (esend x e S) = "(esend " ++ quoteStr x ++ " " ++ showNExp e ++ " " ++ showProto S ++ ")"
  showProto (erecv x e S) = "(erecv " ++ quoteStr x ++ " " ++ showNExp e ++ " " ++ showProto S ++ ")"
  showProto (isend x S T) = "(isend " ++ quoteStr x ++ " " ++ showProto S ++ " " ++ showProto T ++ ")"
  showProto (irecv x S T) = "(irecv " ++ quoteStr x ++ " " ++ showProto S ++ " " ++ showProto T ++ ")"
  showProto (choose S T) = "(choose " ++ showProto S ++ " " ++ showProto T ++ ")"
  showProto (branch S T) = "(branch " ++ showProto S ++ " " ++ showProto T ++ ")"
  showProto (pcase sc as) = "(pcase " ++ showScrut sc ++ " (" ++ joinSpaces (showArms as) ++ "))"

  showArms : List (String × Proto) → List String
  showArms [] = []
  showArms ((c , S) ∷ as) = ("(" ++ quoteStr c ++ " " ++ showProto S ++ ")") ∷ showArms as

------------------------------------------------------------------------
-- Query evaluation and general correctness lemmas.
------------------------------------------------------------------------

queryOf : S → Maybe (Proto × List Mv)
queryOf (lst (atm s ∷ p ∷ ms ∷ [])) =
  if eqStr s "deriv" then seq2 (protoOf p) (mvsOf ms) _,_ else nothing
queryOf _ = nothing

onDeriv : Maybe (Proto × List Mv) → String
onDeriv nothing = "bad"
onDeriv (just (S , ms)) with δ* ms S
... | just R  = "ok " ++ showProto R
... | nothing = "none"

onDeriv-just : ∀ S ms R → δ* ms S ≡ just R → onDeriv (just (S , ms)) ≡ "ok " ++ showProto R
onDeriv-just S ms R eq rewrite eq = refl

onDeriv-nothing : ∀ S ms → δ* ms S ≡ nothing → onDeriv (just (S , ms)) ≡ "none"
onDeriv-nothing S ms eq rewrite eq = refl

onDeriv-leg : ∀ S ms → Leg ms S → ∃ λ R → onDeriv (just (S , ms)) ≡ "ok " ++ showProto R
onDeriv-leg S ms l with leg-δ* l
... | R , eq = R , onDeriv-just S ms R eq

onDeriv-refuse : ∀ S ms → ¬ Leg ms S → onDeriv (just (S , ms)) ≡ "none"
onDeriv-refuse S ms ¬l with δ* ms S in eq
... | just R  with ¬l (δ*-sound eq)
...   | ()
onDeriv-refuse S ms _ | nothing = refl

decideDerivLine : String → String
decideDerivLine line = onDeriv (parseSexp line >>= queryOf)

decideDeriv : String → String
decideDeriv txt = joinLines (map decideDerivLine (splitLines txt))

private
  ex-window-ok :
    decideDerivLine
      "(deriv (drecv \"w\" nat (esend \"d\" (nvar \"w\") end)) ((say inn nat 2) (say out nat 1)))"
      ≡ "ok end"
  ex-window-ok = refl

  ex-window-step1 :
    decideDerivLine
      "(deriv (drecv \"w\" nat (esend \"d\" (nvar \"w\") end)) ((say inn nat 2)))"
      ≡ "ok (esend \"d\" (nlit 2) end)"
  ex-window-step1 = refl

  ex-window-over :
    decideDerivLine
      "(deriv (drecv \"w\" nat (esend \"d\" (nvar \"w\") end)) ((say inn nat 1) (say out nat 2)))"
      ≡ "none"
  ex-window-over = refl

  ex-sized-ok :
    decideDerivLine
      "(deriv (drecv \"n\" nat (send (vec nat (nvar \"n\")) end)) ((say inn nat 2) (say out (vec nat (nlit 2)) (rep 0))))"
      ≡ "ok end"
  ex-sized-ok = refl

  ex-evcase-ok :
    decideDerivLine
      "(deriv (erecv \"d\" (nlit 1) (pcase (byVal \"d\") ((\"0\" end) (\"1\" (send unit end))))) ((say inn nat 1) (say out unit tt)))"
      ≡ "ok end"
  ex-evcase-ok = refl

  ex-idx-left :
    decideDerivLine
      "(deriv (isend \"b\" (recv unit end) (send nat end)) ((say out bit b0)))"
      ≡ "ok (recv unit end)"
  ex-idx-left = refl

  ex-pair-rec-ok :
    decideDerivLine
      "(deriv (send (pair nat bit) (recv (rec ((field \"x\" nat) (field \"y\" bit))) end)) ((say out (pair nat bit) (tup 1 b0)) (say inn (rec ((field \"x\" nat) (field \"y\" bit))) (row (2 b1)))))"
      ≡ "ok end"
  ex-pair-rec-ok = refl

  ex-dat-fbound-ok :
    decideDerivLine
      "(deriv (drecv \"r\" (dat (decl \"Req\" 0 ((ctor \"req\" ((fbound 1))))) ()) (pcase (byVal \"r\") ((\"req\" (send unit end))))) ((say inn (dat (decl \"Req\" 0 ((ctor \"req\" ((fbound 1))))) ()) (con \"req\" ((arg nat 1)))) (say out unit tt)))"
      ≡ "ok end"
  ex-dat-fbound-ok = refl

  ex-dat-fbound-over :
    decideDerivLine
      "(deriv (drecv \"r\" (dat (decl \"Req\" 0 ((ctor \"req\" ((fbound 1))))) ()) (pcase (byVal \"r\") ((\"req\" (send unit end))))) ((say inn (dat (decl \"Req\" 0 ((ctor \"req\" ((fbound 1))))) ()) (con \"req\" ((arg nat 2))))))"
      ≡ "none"
  ex-dat-fbound-over = refl

  ex-byrun-rest :
    decideDerivLine
      "(deriv (drecv \"b\" bit (pcase (byRun \"late\" \"b\" bit) ((\"b0\" end) (\"b1\" (send nat end))))) ((say inn bit b0)))"
      ≡ "ok (pcase (byRun \"late\" \"b\" bit) ((\"b0\" end) (\"b1\" (send nat end))))"
  ex-byrun-rest = refl

  ex-bysplit-rest :
    decideDerivLine
      "(deriv (erecv \"d\" (nlit 1) (pcase (bySplit \"mix\" ((tagNat \"d\" 1) (tagBit \"b\")) bit) ((\"b0\" end) (\"b1\" (send nat end))))) ((say inn nat 1)))"
      ≡ "ok (pcase (bySplit \"mix\" ((tagNat \"d\" 1) (tagBit \"b\")) bit) ((\"b0\" end) (\"b1\" (send nat end))))"
  ex-bysplit-rest = refl
