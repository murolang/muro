------------------------------------------------------------------------
-- Closed-run image. Not a source syntax: none of these constructors is
-- added to Tm.
--
-- An atom is a nullary constructor of one closed data declaration named
-- Atom. `atom` and `matom` are `ctor` and `mData` of that declaration, so
-- they are inside Tm. An index outside the declaration is refused. Nothing
-- here builds an atom from a string.
--
-- Elaboration is structural on a fuel of `size`. Every child is strictly
-- smaller, so one less fuel is enough. It does not re-check the book.
-- Affine and reuse are already discharged. Erased λ-arguments are dropped.
-- Motives, rewrite, and annotation erase to the run body.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.IR where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∨_)
open import Data.Fin.Base using (toℕ)
import Data.Fin.Base as F
open import Data.Char.Base using (Char)
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; _≡ᵇ_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-refl; ≤-<-trans; <-≤-trans; <-trans; m≤m+n; m≤n+m)
open import Data.Nat.Show using (show; charsInBase)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.String.Base using (String; fromList)
open import Data.String.Properties using (_==_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Muro.Base
open import Muro.Syntax
open import Muro.Env
open import Muro.Subst using (stream)

infix 5 _<>_
_<>_ : String → String → String
_<>_ = Data.String.Base._++_

------------------------------------------------------------------------
-- Image.
------------------------------------------------------------------------

-- Live binder grades on the closed-run image.
--
-- Elixir `Muro.Grade.kernel_qty` has four kernel quantities: erased,
-- linear (`%1`, or a grade pair whose compute grade is 1), affine, and
-- reuse. Agda `Qty` in `Muro.Base` has only `erased`, `affine`, and
-- `reuse`. This module does not extend `Qty`, so there is no linear
-- constructor to map.
--
-- `qtyGrade` therefore cannot produce `linearG` from a `Qty`. It
-- sends `reuse` to `reuseG` and every other quantity (affine, and a
-- leftover erased) to `affineG`. `linearG` is still a constructor of
-- `IRGrade` so a hand-written Agda image can represent a linear binder
-- the same way the Elixir image does.
data IRGrade : Set where
  linearG affineG reuseG : IRGrade

qtyGrade : Qty → IRGrade
qtyGrade reuse = reuseG
qtyGrade _     = affineG

data Layout : Set where
  natL unitL opaqueL : Layout
  -- The let of an erased constructor field. A use stays `opaqueL`.
  -- The term under this layout is `Ze`, and emitters ignore it.
  erasedL : Layout
  pairL : Layout → Layout → Layout
  streamL : Layout → Layout
  -- Nominal. Constructor fields live in `ctorShapes`, not in the layout:
  -- inlining them would make `layoutOf` recurse through a data type that
  -- mentions itself (List A inside cons).
  dataL : String → Layout
  -- Fixed-width words. Passed by value. wboolL is 0 or 1. optL is a
  -- tagged payload; wnone elaborates at optL opaqueL and the function's
  -- declared return layout still comes from the type.
  u8L u32L u64L i64L wboolL : Layout
  optL : Layout → Layout

mutual
  data Term : Set where
    Var : String → Term
    Let : String → Layout → IRGrade → Term → Term → Term
    Call : String → List Term → Term
    Con : String → String → List Term → Term
    Match : Term → List Arm → Term
    Ze : Term
    Su : Term → Term
    Tt : Term
    Pair : Term → Term → Term
    -- Names are a then b. In the body, b is de Bruijn 0 and a is de Bruijn 1.
    Letp : String → String → Term → Term → Term
    Uncons : Term → Term
    Abort : Term
    Stream : Term → List (String × Term) → String → Term
    -- The payload layout. A word operation stores `wordLay` of its
    -- kind. `wsome` of ordinary data stores `dataL`, the slot Elixir
    -- fills with `{:data, name}`. A pair is not stored.
    Wrd : Layout → WOp → List Term → Term

  data Arm : Set where
    arm : String → List String → Term → Arm

record Fun : Set where
  constructor fn
  field
    fname : String
    fexport : Bool
    params : List (String × Layout × IRGrade)
    ret : Layout
    body : Term

record E : Set where
  constructor mkE
  field
    etm : Term
    elay : Layout
    esteps : List Fun

------------------------------------------------------------------------
-- Atoms. The declaration occupies data index 0 in the signature that
-- `atom` / `matom` are read against. Any other closed enumeration is an
-- ordinary `ctor` / `mData`; these two names are that case.
------------------------------------------------------------------------

atomDecl : (di : ℕ) → List String → DataDecl
atomDecl di names = mkData "Atom" [] [] (map (λ s → mkCtor s (dty di)) names)

atom : ∀ {n} → ℕ → Tm n
atom ci = ctor 0 ci

zeroArities : ∀ {A : Set} → List A → List ℕ
zeroArities [] = []
zeroArities (_ ∷ xs) = zero ∷ zeroArities xs

matom : ∀ {n} → Tm n → Tm (suc n) → List (Tm n) → Tm n
matom e P bs = mData e P (zeroArities bs) bs

atomCon : (names : List String) → F.Fin (length names) → Term
atomCon names i = Con "Atom" (Data.List.Base.lookup names i) []

------------------------------------------------------------------------
-- Size. Every immediate child is strictly smaller.
------------------------------------------------------------------------

mutual
  size : ∀ {n} → Tm n → ℕ
  size (var _)        = 1
  size typ            = 1
  size (pi _ A B)     = suc (size A + size B)
  size (lam _ A t)    = suc (size A + size t)
  size (app f a)      = suc (size f + size a)
  size nat            = 1
  size ze             = 1
  size (su t)         = suc (size t)
  size unit           = 1
  size one            = 1
  size empty          = 1
  size (dty _)        = 1
  size (ctor _ _)     = 1
  size (mData e P ars bs) = suc (size e + size P + sumSize bs)
  size (mNat e P z s) = suc (size e + size P + size z + size s)
  size (mEmp e P)     = suc (size e + size P)
  size (mUnit e P u)  = suc (size e + size P + size u)
  size (idt A x y)    = suc (size A + size x + size y)
  size rfl            = 1
  size (rwt e P t)    = suc (size e + size P + size t)
  size (def _)        = 1
  size (ann e A)      = suc (size e + size A)
  size (prod A B)     = suc (size A + size B)
  size (pair a b)     = suc (size a + size b)
  size (letp e t)     = suc (size e + size t)
  size (nu F)         = suc (size F)
  size (unf s f)      = suc (size s + size f)
  size (ucons s)      = suc (size s)
  size i64            = 1
  size f32ty          = 1
  size (tensor d s)   = suc (size d + size s)
  size (addi x y)     = suc (size x + size y)
  size (muli x y)     = suc (size x + size y)
  size (addt t u)     = suc (size t + size u)
  size (toi64 t)      = suc (size t)
  size (packi x y)    = suc (size x + size y)
  size (word _ ts)    = suc (sumSize ts)
  size (f32 _ ts)    = suc (sumSize ts)
  size ivl            = 1
  size i0             = 1
  size i1             = 1
  size (pathP A a b)  = suc (size A + size a + size b)
  size (plam t)       = suc (size t)
  size (papp p r)     = suc (size p + size r)
  size (coe r s A e)  = suc (size r + size s + size A + size e)
  size (hcom r s A x u0 u1 c) =
    suc (size r + size s + size A + size x + size u0 + size u1 + size c)
  size (trunc A)      = suc (size A)
  size (tinc a)       = suc (size a)
  size (tsquash x y r) = suc (size x + size y + size r)
  size (trec A B h f e) = suc (size A + size B + size h + size f + size e)
  size (quot A R)     = suc (size A + size R)
  size (qcls a)       = suc (size a)
  size (qeq a b rel r) = suc (size a + size b + size rel + size r)
  size (qsquash p q r) = suc (size p + size q + size r)
  size (qind A R B h f resp e) =
    suc (size A + size R + size B + size h + size f + size resp + size e)
  size (pdiscr b p)   = suc (size b + size p)

  sumSize : ∀ {n} → List (Tm n) → ℕ
  sumSize []       = 0
  sumSize (t ∷ ts) = size t + sumSize ts

a<+ : ∀ a b → a < suc (a + b)
a<+ a b = s≤s (m≤m+n a b)

b<+ : ∀ a b → b < suc (a + b)
b<+ a b = s≤s (m≤n+m b a)

abc-a : ∀ a b c → a < suc (a + b + c)
abc-a a b c = <-≤-trans (a<+ a b) (s≤s (m≤m+n (a + b) c))

abc-b : ∀ a b c → b < suc (a + b + c)
abc-b a b c = <-≤-trans (b<+ a b) (s≤s (m≤m+n (a + b) c))

abc-c : ∀ a b c → c < suc (a + b + c)
abc-c a b c = b<+ (a + b) c

abcd-a : ∀ a b c d → a < suc (a + b + c + d)
abcd-a a b c d = <-≤-trans (abc-a a b c) (s≤s (m≤m+n (a + b + c) d))

abcd-b : ∀ a b c d → b < suc (a + b + c + d)
abcd-b a b c d = <-≤-trans (abc-b a b c) (s≤s (m≤m+n (a + b + c) d))

abcd-c : ∀ a b c d → c < suc (a + b + c + d)
abcd-c a b c d = <-≤-trans (abc-c a b c) (s≤s (m≤m+n (a + b + c) d))

abcd-d : ∀ a b c d → d < suc (a + b + c + d)
abcd-d a b c d = b<+ (a + b + c) d

-- `suc (a + b)` is the size of a λ whose domain has size `a` and whose
-- body has size `b`. The body is smaller than any bound that λ sits under.
under : ∀ a b {n} → suc (a + b) < n → b < n
under a b p = <-trans (b<+ a b) p

here< : ∀ {ℓ b} (t : Tm ℓ) (ts : List (Tm ℓ)) → sumSize (t ∷ ts) < b → size t < b
here< t ts p = ≤-<-trans (m≤m+n (size t) (sumSize ts)) p

rest< : ∀ {ℓ b} (t : Tm ℓ) (ts : List (Tm ℓ)) → sumSize (t ∷ ts) < b → sumSize ts < b
rest< t ts p = ≤-<-trans (m≤n+m (sumSize ts) (size t)) p

------------------------------------------------------------------------
-- Names. de Bruijn 0 is the head of the list. A `gone` entry is an erased
-- λ-binder; using it is c:erased. An erased constructor field is `live`
-- at `opaqueL`, so a use is `Var`. The let that binds it is `erasedL`.
------------------------------------------------------------------------

data Entry : Set where
  live : String → Layout → Entry
  gone : Entry

ICtx : Set
ICtx = List Entry

lookupIx : ICtx → ℕ → Result Entry
lookupIx []       _       = fail "c:unsupported"
lookupIx (e ∷ _)  zero    = ok e
lookupIx (_ ∷ es) (suc i) = lookupIx es i

-- "b" and the decimal digits of the context length. `charsInBase 10`
-- is that decimal rendering: on a concrete length it is the string
-- `show` prints, and it is injective, so two context lengths are two
-- names. Step ids still use `show`.
fresh : ICtx → String
fresh ctx = fromList ('b' ∷ charsInBase 10 (length ctx))

hard : ∀ {A : Set} → Result A → Result A
hard (ok x)   = ok x
hard (fail _) = fail "c:unsupported"

isZero : ∀ {n} → Tm n → Bool
isZero (var i) = toℕ i ≡ᵇ 0
isZero _       = false

------------------------------------------------------------------------
-- Word layouts. I64's type is i64L. U8, U32, and U64 are word type
-- formers. A binary operator takes its kind from the arguments.
------------------------------------------------------------------------

wordLay : WKind → Layout
wordLay ku8  = u8L
wordLay ku32 = u32L
wordLay ku64 = u64L
wordLay ki64 = i64L

layKind : Layout → Maybe WKind
layKind u8L  = just ku8
layKind u32L = just ku32
layKind u64L = just ku64
layKind i64L = just ki64
layKind _    = nothing

sameKind : Layout → Layout → Maybe WKind
sameKind lx ly = join (layKind lx) (layKind ly)
  where
  join : Maybe WKind → Maybe WKind → Maybe WKind
  join (just k) (just k′) with wk≡ᵇ k k′
  ... | true  = just k
  ... | false = nothing
  join _ _ = nothing

binW : (WKind → Layout) → WOp → List Term → List Layout → Result (Term × Layout)
binW ret op (x ∷ y ∷ []) (lx ∷ ly ∷ []) with sameKind lx ly
... | just k  = ok (Wrd (wordLay k) op (x ∷ y ∷ []) , ret k)
... | nothing = fail "c:unsupported"
binW _ _ _ _ = fail "c:unsupported"

-- A machine payload keeps the word layout. Ordinary data is that
-- value: the option's payload layout is dataL. A pair stays
-- c:unsupported, as Elixir's word_image does.
wsomeData : Term → Layout → Result (Term × Layout)
wsomeData t (dataL name) = ok (Wrd (dataL name) wsome (t ∷ []) , optL (dataL name))
wsomeData _ _            = fail "c:unsupported"

-- wnone has no payload kind. optL opaqueL is a placeholder; elabFun
-- keeps the return layout taken from the function's type.
wordImage : WOp → List Term → List Layout → Result (Term × Layout)
wordImage (wlit k n) [] [] = ok (Wrd (wordLay k) (wlit k n) [] , wordLay k)
wordImage (wof k) (t ∷ []) (natL ∷ []) = ok (Wrd (wordLay k) (wof k) (t ∷ []) , wordLay k)
wordImage wton (t ∷ []) (lay ∷ []) with layKind lay
... | just k  = ok (Wrd (wordLay k) wton (t ∷ []) , natL)
... | nothing = fail "c:unsupported"
wordImage wadd ts ls = binW wordLay wadd ts ls
wordImage wsub ts ls = binW wordLay wsub ts ls
wordImage wmul ts ls = binW wordLay wmul ts ls
wordImage wand ts ls = binW wordLay wand ts ls
wordImage wor ts ls = binW wordLay wor ts ls
wordImage wxor ts ls = binW wordLay wxor ts ls
wordImage wcadd ts ls = binW (λ k → optL (wordLay k)) wcadd ts ls
wordImage wcsub ts ls = binW (λ k → optL (wordLay k)) wcsub ts ls
wordImage wcmul ts ls = binW (λ k → optL (wordLay k)) wcmul ts ls
wordImage wdiv ts ls = binW (λ k → optL (wordLay k)) wdiv ts ls
wordImage wrem ts ls = binW (λ k → optL (wordLay k)) wrem ts ls
wordImage weq ts ls = binW (λ _ → wboolL) weq ts ls
wordImage wlt ts ls = binW (λ _ → wboolL) wlt ts ls
wordImage wle ts ls = binW (λ _ → wboolL) wle ts ls
wordImage wnot (t ∷ []) (lay ∷ []) with layKind lay
... | just k  = ok (Wrd (wordLay k) wnot (t ∷ []) , wordLay k)
... | nothing = fail "c:unsupported"
wordImage wshl (x ∷ a ∷ []) (lx ∷ natL ∷ []) with layKind lx
... | just k  = ok (Wrd (wordLay k) wshl (x ∷ a ∷ []) , wordLay k)
... | nothing = fail "c:unsupported"
wordImage wshr (x ∷ a ∷ []) (lx ∷ natL ∷ []) with layKind lx
... | just k  = ok (Wrd (wordLay k) wshr (x ∷ a ∷ []) , wordLay k)
... | nothing = fail "c:unsupported"
wordImage (wcast k) (t ∷ []) (lay ∷ []) with layKind lay
... | just _  = ok (Wrd (wordLay k) (wcast k) (t ∷ []) , wordLay k)
... | nothing = fail "c:unsupported"
wordImage wtrue [] [] = ok (Wrd (wordLay ku8) wtrue [] , wboolL)
wordImage wfalse [] [] = ok (Wrd (wordLay ku8) wfalse [] , wboolL)
wordImage wsome (t ∷ []) (lay ∷ []) with layKind lay
... | just k  = ok (Wrd (wordLay k) wsome (t ∷ []) , optL (wordLay k))
... | nothing = wsomeData t lay
wordImage wnone [] [] = ok (Wrd (wordLay ku8) wnone [] , optL opaqueL)
wordImage _ _ _ = fail "c:unsupported"

------------------------------------------------------------------------
-- Layouts. `app` peels to the head. A Π is an unknown layout: a use of a higher-order
-- value is c:lambda, not a layout. Floats and tensors are c:machine.
-- I64 is i64L. A ν that is not `ν X. A × X` is c:stream; that one shape is `streamL`.
------------------------------------------------------------------------

layoutOf : Sig → ∀ {n} → Tm n → Result Layout
layoutOf _ (var _) = ok opaqueL
layoutOf _ typ = ok opaqueL
layoutOf _ (pi _ _ _) = ok opaqueL
layoutOf _ (lam _ _ _) = fail "c:unsupported"
layoutOf σ (app f _) = layoutOf σ f
layoutOf _ nat = ok natL
layoutOf _ ze = fail "c:unsupported"
layoutOf _ (su _) = fail "c:unsupported"
layoutOf _ unit = ok unitL
layoutOf _ one = fail "c:unsupported"
layoutOf _ empty = ok opaqueL
layoutOf σ (dty i) with hard (lookupData σ i)
... | fail e = fail e
... | ok d = ok (dataL (DataDecl.dname d))
layoutOf _ (ctor _ _) = fail "c:unsupported"
layoutOf _ (mData _ _ ars _) = fail "c:unsupported"
layoutOf _ (mNat _ _ _ _) = fail "c:unsupported"
layoutOf _ (mEmp _ _) = fail "c:unsupported"
layoutOf _ (mUnit _ _ _) = fail "c:unsupported"
layoutOf _ (idt _ _ _) = ok opaqueL
layoutOf _ rfl = fail "c:unsupported"
layoutOf σ (rwt _ _ t) = layoutOf σ t
layoutOf _ (def _) = ok opaqueL
layoutOf σ (ann e _) = layoutOf σ e
layoutOf σ (prod A B) = pairL <$> layoutOf σ A ⊛ layoutOf σ B
layoutOf _ (pair _ _) = fail "c:unsupported"
layoutOf _ (letp _ _) = fail "c:unsupported"
layoutOf σ (nu (prod A arg)) =
  if isZero arg then streamL <$> layoutOf σ A else fail "c:stream"
layoutOf _ (nu _) = fail "c:stream"
layoutOf _ (unf _ _) = fail "c:unsupported"
layoutOf _ (ucons _) = fail "c:unsupported"
layoutOf _ i64 = ok i64L
layoutOf _ (word (wty ku8) []) = ok u8L
layoutOf _ (word (wty ku32) []) = ok u32L
layoutOf _ (word (wty ku64) []) = ok u64L
layoutOf _ (word (wty ki64) _) = fail "c:unsupported"
layoutOf _ (word wbool []) = ok wboolL
layoutOf _ (word (woptk k) []) = ok (optL (wordLay k))
layoutOf σ (word wopt (A ∷ [])) = optL <$> layoutOf σ A
layoutOf _ (word _ _) = fail "c:unsupported"
layoutOf _ (f32 _ _) = fail "c:machine"
layoutOf _ f32ty = fail "c:machine"
layoutOf _ (tensor _ _) = fail "c:machine"
layoutOf _ (addi _ _) = fail "c:machine"
layoutOf _ (muli _ _) = fail "c:machine"
layoutOf _ (addt _ _) = fail "c:machine"
layoutOf _ (toi64 _) = fail "c:machine"
layoutOf _ (packi _ _) = fail "c:machine"
layoutOf _ ivl = fail "c:unsupported"
layoutOf _ i0 = fail "c:unsupported"
layoutOf _ i1 = fail "c:unsupported"
layoutOf _ (pathP _ _ _) = ok opaqueL
layoutOf _ (plam _) = fail "c:unsupported"
layoutOf _ (papp _ _) = fail "c:unsupported"
layoutOf _ (coe _ _ _ _) = fail "c:unsupported"
layoutOf _ (hcom _ _ _ _ _ _ _) = fail "c:unsupported"
layoutOf _ (trunc _) = ok opaqueL
layoutOf _ (tinc _) = fail "c:unsupported"
layoutOf _ (tsquash _ _ _) = fail "c:unsupported"
layoutOf _ (trec _ _ _ _ _) = fail "c:unsupported"
layoutOf _ (quot _ _) = ok opaqueL
layoutOf _ (qcls _) = fail "c:unsupported"
layoutOf _ (qeq _ _ _ _) = fail "c:unsupported"
layoutOf _ (qsquash _ _ _) = fail "c:unsupported"
layoutOf _ (qind _ _ _ _ _ _ _) = fail "c:unsupported"
layoutOf _ (pdiscr _ _) = fail "c:unsupported"

-- `var 0` in a motive is the scrutinee. Any other motive is a layout.
motiveLay : Sig → ∀ {n} → Tm (suc n) → Layout → Result Layout
motiveLay σ t scr = if isZero t then ok scr else layoutOf σ t

pairHalves : Layout → Layout × Layout
pairHalves (pairL a b) = a , b
pairHalves _           = opaqueL , opaqueL

unconsLay : Layout → Layout
unconsLay (streamL s) = pairL opaqueL (streamL s)
unconsLay _           = pairL opaqueL opaqueL

findData : Sig → String → Result DataDecl
findData σ name = go (Sig.datas σ)
  where
  go : List DataDecl → Result DataDecl
  go []       = fail "c:unsupported"
  go (d ∷ ds) = if DataDecl.dname d == name then ok d else go ds

dataKey : Layout → Result String
dataKey (dataL name) = ok name
dataKey _            = fail "c:unsupported"

------------------------------------------------------------------------
-- Side table of live fields. Erased fields are omitted. Names are lost
-- with de Bruijn, so a live field is `f` plus its position among live fields.
------------------------------------------------------------------------

record LiveField : Set where
  constructor liveF
  field
    lname : String
    llay : Layout

record CtorShape : Set where
  constructor cshape
  field
    sname : String
    sfields : List LiveField

fieldsOf : Sig → ℕ → ∀ {n} → Tm n → Result (List LiveField)
fieldsOf σ i (pi q A B) with eqQty q erased
... | true = fieldsOf σ i B
... | false with layoutOf σ A
... | fail e = fail e
... | ok lay with fieldsOf σ (suc i) B
... | fail e = fail e
... | ok fs = ok (liveF ("f" <> show i) lay ∷ fs)
fieldsOf _ _ _ = ok []

shapeCtor : Sig → ℕ → String → ∀ {n} → Tm n → Result CtorShape
shapeCtor σ (suc k) name (pi _ _ B) = shapeCtor σ k name B
shapeCtor _ (suc _) _ _ = fail "c:unsupported"
shapeCtor σ zero name ty = fieldsOf σ 0 ty >>= λ fs → ok (cshape name fs)

ctorShapes : Sig → ℕ → Result (String × List CtorShape)
ctorShapes σ i with hard (lookupData σ i)
... | fail e = fail e
... | ok d = go (nparams d) (DataDecl.ctors d) >>= λ cs → ok (DataDecl.dname d , cs)
  where
  go : ℕ → List Ctor → Result (List CtorShape)
  go _ [] = ok []
  go np (c ∷ cs) with shapeCtor σ np (Ctor.cname c) (Ctor.ctype c)
  ... | fail e = fail e
  ... | ok s with go np cs
  ... | fail e = fail e
  ... | ok ss = ok (s ∷ ss)

------------------------------------------------------------------------
-- Free de Bruijn indices, then the ones that escape one binder.
------------------------------------------------------------------------

outers : List ℕ → List ℕ
outers []           = []
outers (zero ∷ xs)  = outers xs
outers (suc i ∷ xs) = i ∷ outers xs

mutual
  freeIdxs : ∀ {n} → Tm n → List ℕ
  freeIdxs (var i)        = toℕ i ∷ []
  freeIdxs typ            = []
  freeIdxs (pi _ A B)     = freeIdxs A ++ outers (freeIdxs B)
  freeIdxs (lam _ A t)    = freeIdxs A ++ outers (freeIdxs t)
  freeIdxs (app f a)      = freeIdxs f ++ freeIdxs a
  freeIdxs nat            = []
  freeIdxs ze             = []
  freeIdxs (su t)         = freeIdxs t
  freeIdxs unit           = []
  freeIdxs one            = []
  freeIdxs empty          = []
  freeIdxs (dty _)        = []
  freeIdxs (ctor _ _)     = []
  freeIdxs (mData e P ars bs) = freeIdxs e ++ outers (freeIdxs P) ++ freeList bs
  freeIdxs (mNat e P z s) = freeIdxs e ++ outers (freeIdxs P) ++ freeIdxs z ++ outers (freeIdxs s)
  freeIdxs (mEmp e P)     = freeIdxs e ++ outers (freeIdxs P)
  freeIdxs (mUnit e P u)  = freeIdxs e ++ outers (freeIdxs P) ++ freeIdxs u
  freeIdxs (idt A x y)    = freeIdxs A ++ freeIdxs x ++ freeIdxs y
  freeIdxs rfl            = []
  freeIdxs (rwt e P t)    = freeIdxs e ++ outers (freeIdxs P) ++ freeIdxs t
  freeIdxs (def _)        = []
  freeIdxs (ann e A)      = freeIdxs e ++ freeIdxs A
  freeIdxs (prod A B)     = freeIdxs A ++ freeIdxs B
  freeIdxs (pair a b)     = freeIdxs a ++ freeIdxs b
  freeIdxs (letp e t)     = freeIdxs e ++ outers (outers (freeIdxs t))
  freeIdxs (nu F)         = outers (freeIdxs F)
  freeIdxs (unf s f)      = freeIdxs s ++ freeIdxs f
  freeIdxs (ucons s)      = freeIdxs s
  freeIdxs i64            = []
  freeIdxs f32ty          = []
  freeIdxs (tensor d s)   = freeIdxs d ++ freeIdxs s
  freeIdxs (addi x y)     = freeIdxs x ++ freeIdxs y
  freeIdxs (muli x y)     = freeIdxs x ++ freeIdxs y
  freeIdxs (addt t u)     = freeIdxs t ++ freeIdxs u
  freeIdxs (toi64 t)      = freeIdxs t
  freeIdxs (packi x y)    = freeIdxs x ++ freeIdxs y
  freeIdxs (word _ ts)    = freeList ts
  freeIdxs (f32 _ ts)    = freeList ts
  freeIdxs ivl            = []
  freeIdxs i0             = []
  freeIdxs i1             = []
  freeIdxs (pathP A a b)  = outers (freeIdxs A) ++ freeIdxs a ++ freeIdxs b
  freeIdxs (plam t)       = outers (freeIdxs t)
  freeIdxs (papp p r)     = freeIdxs p ++ freeIdxs r
  freeIdxs (coe r s A e)  = freeIdxs r ++ freeIdxs s ++ outers (freeIdxs A) ++ freeIdxs e
  freeIdxs (hcom r s A x u0 u1 c) =
    freeIdxs r ++ freeIdxs s ++ outers (freeIdxs A) ++ freeIdxs x ++
    outers (freeIdxs u0) ++ outers (freeIdxs u1) ++ outers (freeIdxs c)
  freeIdxs (trunc A)      = freeIdxs A
  freeIdxs (tinc a)       = freeIdxs a
  freeIdxs (tsquash x y r) = freeIdxs x ++ freeIdxs y ++ freeIdxs r
  freeIdxs (trec A B h f e) = freeIdxs A ++ freeIdxs B ++ freeIdxs h ++ freeIdxs f ++ freeIdxs e
  freeIdxs (quot A R)     = freeIdxs A ++ freeIdxs R
  freeIdxs (qcls a)       = freeIdxs a
  freeIdxs (qeq a b rel r) = freeIdxs a ++ freeIdxs b ++ freeIdxs rel ++ freeIdxs r
  freeIdxs (qsquash p q r) = freeIdxs p ++ freeIdxs q ++ freeIdxs r
  freeIdxs (qind A R B h f resp e) =
    freeIdxs A ++ freeIdxs R ++ freeIdxs B ++ freeIdxs h ++
    freeIdxs f ++ freeIdxs resp ++ freeIdxs e
  freeIdxs (pdiscr b p)   = freeIdxs b ++ freeIdxs p

  freeList : ∀ {n} → List (Tm n) → List ℕ
  freeList []       = []
  freeList (t ∷ ts) = freeIdxs t ++ freeList ts

elem : ℕ → List ℕ → Bool
elem _ []       = false
elem x (y ∷ ys) = if x ≡ᵇ y then true else elem x ys

uniq : List ℕ → List ℕ
uniq = go []
  where
  go : List ℕ → List ℕ → List ℕ
  go _ [] = []
  go seen (x ∷ xs) = if elem x seen then go seen xs else x ∷ go (x ∷ seen) xs

------------------------------------------------------------------------
-- Match arms. Skip the data parameters, then one λ per field. An erased
-- field is omitted from the binder list and wrapped as `Let x erasedL affineG Ze`
-- after the body is elaborated, so a use is `Var`. The layout is the
-- mark. Emitters ignore the `Ze`. The field stays live at `opaqueL`.
------------------------------------------------------------------------

data Wrap : Set where
  wLive : String → Wrap
  wGone : String → Wrap

data Opened (bound : ℕ) : Set where
  opened : ∀ {ℓ} (ws : List Wrap) (body : Tm ℓ) (sp : size body < bound) (ctx : ICtx) → Opened bound

data Prep (bound : ℕ) : Set where
  mkPrep : String → Opened bound → Prep bound

data SArg (bound : ℕ) : Set where
  sarg : ∀ {ℓ} (t : Tm ℓ) (sp : size t < bound) (ctx : ICtx) → SArg bound

dropTo : ∀ {n} → ℕ → Tm n → Result (Σ ℕ (λ n' → Tm n'))
dropTo {n} zero t = ok (n , t)
dropTo (suc k) (pi _ _ B) = dropTo k B
dropTo (suc _) _ = fail "c:unsupported"

peelFields : Sig → (bound : ℕ) → ∀ {nc nb} (ty : Tm nc) (br : Tm nb) → size br < bound → ICtx → List Wrap → Result (Opened bound)
peelFields σ bound (pi q A B) (lam _ dom body) sp ctx ws with eqQty q erased
... | true =
  peelFields σ bound B body (under (size dom) (size body) sp)
    (live (fresh ctx) opaqueL ∷ ctx) (ws ++ (wGone (fresh ctx) ∷ []))
... | false with layoutOf σ A
... | fail e = fail e
... | ok lay =
  peelFields σ bound B body (under (size dom) (size body) sp)
    (live (fresh ctx) lay ∷ ctx) (ws ++ (wLive (fresh ctx) ∷ []))
peelFields _ _ (pi _ _ _) _ _ _ _ = fail "c:unsupported"
peelFields _ _ _ br sp ctx ws = ok (opened ws br sp ctx)

prepAll : Sig → (bound : ℕ) → ℕ → List Ctor → ∀ {ℓ} (bs : List (Tm ℓ)) → sumSize bs < bound → ICtx → Result (List (Prep bound))
prepAll _ _ _ [] [] _ _ = ok []
prepAll σ bound np (c ∷ cs) (b ∷ bs) sp ctx with dropTo np (Ctor.ctype c)
... | fail e = fail e
... | ok (_ , ty) with peelFields σ bound ty b (here< b bs sp) ctx []
... | fail e = fail e
... | ok op with prepAll σ bound np cs bs (rest< b bs sp) ctx
... | fail e = fail e
... | ok rest = ok (mkPrep (Ctor.cname c) op ∷ rest)
prepAll _ _ _ _ _ _ _ = fail "c:unsupported"

wrapTerm : List Wrap → Term → List String × Term
wrapTerm [] tm = [] , tm
wrapTerm (wLive x ∷ ws) tm =
  let (ns , tm') = wrapTerm ws tm
  in x ∷ ns , tm'
wrapTerm (wGone x ∷ ws) tm =
  let (ns , tm') = wrapTerm ws tm
  in ns , Let x erasedL affineG Ze tm'

------------------------------------------------------------------------
-- Stream captures. Index 0 of the step body is the seed.
------------------------------------------------------------------------

Cap : Set
Cap = String × Layout × Term

capγ : List ℕ → ICtx → List Cap
capγ [] _ = []
capγ (i ∷ is) ctx with lookupIx ctx i
... | ok (live name lay) = (name , lay , Var name) ∷ capγ is ctx
... | _ = capγ is ctx

capParams : List Cap → List (String × Layout × IRGrade)
capParams [] = []
capParams ((name , lay , _) ∷ xs) = (name , lay , reuseG) ∷ capParams xs

capTerms : List Cap → List (String × Term)
capTerms [] = []
capTerms ((name , _ , tm) ∷ xs) = (name , tm) ∷ capTerms xs

seedCtx : Qty → String → Layout → ICtx → ICtx
seedCtx q x lay ctx = if eqQty q erased then gone ∷ ctx else live x lay ∷ ctx

seedParam : Qty → String → Layout → List (String × Layout × IRGrade)
seedParam q x lay = if eqQty q erased then [] else (x , lay , qtyGrade q) ∷ []

-- A head that is already a refusal, applied or not.
badHead : ∀ {n} → Tm n → Maybe String
badHead f32ty = just "c:machine"
badHead (tensor _ _) = just "c:machine"
badHead (addi _ _) = just "c:machine"
badHead (muli _ _) = just "c:machine"
badHead (addt _ _) = just "c:machine"
badHead (toi64 _) = just "c:machine"
badHead (packi _ _) = just "c:machine"
badHead (f32 _ _) = just "c:machine"
badHead (nu _) = just "c:stream"
badHead _ = nothing

------------------------------------------------------------------------
-- Elaboration.
------------------------------------------------------------------------

-- A recursive call at the predecessor fuel. Subterms are elaborated by
-- this function; the size proofs on spines only keep the bound honest.
Child : Set
Child = ∀ {ℓ} → Tm ℓ → ICtx → ℕ → Result (E × ℕ)

zipLive : ∀ {n} → Child → Sig → ∀ {ℓ} → Tm ℓ → List (SArg n) → ℕ → Result (List Term × List Fun × ℕ × Layout)
zipLive rec σ (pi q _ B) (sarg t _ ctxa ∷ as) k with eqQty q erased
... | true = zipLive rec σ B as k
... | false with rec t ctxa k
... | fail e = fail e
... | ok (mkE tm _ ss , k1) with zipLive rec σ B as k1
... | fail e = fail e
... | ok (ts , ss2 , k2 , lay) = ok (tm ∷ ts , ss ++ ss2 , k2 , lay)
zipLive _ _ (pi _ _ _) [] _ = fail "c:lambda"
zipLive _ σ ty [] k with layoutOf σ ty
... | fail e = fail e
... | ok lay = ok ([] , [] , k , lay)
zipLive _ _ _ (_ ∷ _) _ = fail "c:lambda"

finishDef : ∀ {n} → Child → Sig → ℕ → List (SArg n) → ℕ → Result (E × ℕ)
finishDef rec σ i args k with hard (lookupDef σ i)
... | fail e = fail e
... | ok d with eqMode (Def.dmode d) run
... | false = fail "c:unsupported"
... | true with zipLive rec σ (Def.dtype d) args k
... | fail e = fail e
... | ok (ts , ss , k' , lay) = ok (mkE (Call (Def.dname d) ts) lay ss , k')

finishCtor : ∀ {n} → Child → Sig → ℕ → ℕ → List (SArg n) → ℕ → Result (E × ℕ)
finishCtor rec σ di ci args k with hard (lookupData σ di)
... | fail e = fail e
... | ok d with hard (lookupCtor d ci)
... | fail e = fail e
... | ok c with dropTo (nparams d) (Ctor.ctype c)
... | fail e = fail e
... | ok (_ , rest) with zipLive rec σ rest args k
... | fail e = fail e
... | ok (ts , ss , k' , _) =
  ok (mkE (Con (DataDecl.dname d) (Ctor.cname c) ts) (dataL (DataDecl.dname d)) ss , k')

-- Spine arguments are stored with the context they were written in.
-- A λ consumes one. Its body is elaborated in the extended context.
-- Arguments that were already on the spine keep the context they carry,
-- which is the context outside that λ.
applyTo : ∀ {n} → Child → Sig → ∀ {ℓ} (t : Tm ℓ) → size t < n → List (SArg n) → ICtx → ℕ → Result (E × ℕ)
applyTo rec σ t _ [] ctx k = rec t ctx k
applyTo rec σ (app f a) sp (s ∷ rest) ctx k =
  applyTo rec σ f (<-trans (a<+ (size f) (size a)) sp)
    (sarg a (<-trans (b<+ (size f) (size a)) sp) ctx ∷ s ∷ rest) ctx k
applyTo rec σ (ann e A) sp (s ∷ rest) ctx k =
  applyTo rec σ e (<-trans (a<+ (size e) (size A)) sp) (s ∷ rest) ctx k
applyTo rec σ (rwt eq mot body) sp (s ∷ rest) ctx k =
  applyTo rec σ body (<-trans (abc-c (size eq) (size mot) (size body)) sp) (s ∷ rest) ctx k
applyTo rec σ (lam q A body) sp (sarg t _ ctxa ∷ rest) ctx k with eqQty q erased
... | true =
  applyTo rec σ body (under (size A) (size body) sp) rest (gone ∷ ctx) k
... | false with layoutOf σ A
... | fail e = fail e
... | ok lay with rec t ctxa k
... | fail e = fail e
... | ok (mkE atm _ ss , k1) with
    applyTo rec σ body (under (size A) (size body) sp) rest (live (fresh ctx) lay ∷ ctx) k1
... | fail e = fail e
... | ok (mkE btm blay ss2 , k2) =
  ok (mkE (Let (fresh ctx) lay (qtyGrade q) atm btm) blay (ss ++ ss2) , k2)
applyTo rec σ (def i) _ (s ∷ rest) _ k = finishDef rec σ i (s ∷ rest) k
applyTo rec σ (ctor di ci) _ (s ∷ rest) _ k = finishCtor rec σ di ci (s ∷ rest) k
applyTo _ _ t _ (_ ∷ _) _ _ with badHead t
... | just e = fail e
... | nothing = fail "c:lambda"

elabPreps : ∀ {n} → Child → Sig → List (Prep n) → ℕ → Result (List Arm × List Fun × ℕ)
elabPreps _ _ [] k = ok ([] , [] , k)
elabPreps rec σ (mkPrep cname (opened ws body _ ctx) ∷ ps) k with rec body ctx k
... | fail e = fail e
... | ok (mkE tm _ ss , k1) with elabPreps rec σ ps k1
... | fail e = fail e
... | ok (arms , ss2 , k2) =
  let (ns , tm') = wrapTerm ws tm
  in ok (arm cname ns tm' ∷ arms , ss ++ ss2 , k2)

-- One sub-result, then a successor. Used so a proof can rewrite the
-- child without opening a with-abstraction.
suR : Result (E × ℕ) → Result (E × ℕ)
suR (fail e) = fail e
suR (ok (mkE tm _ ss , k1)) = ok (mkE (Su tm) natL ss , k1)

pairR : Result (E × ℕ) → Result (E × ℕ) → Result (E × ℕ)
pairR (fail e) _ = fail e
pairR (ok (mkE ta la sa , k1)) (fail e) = fail e
pairR (ok (mkE ta la sa , k1)) (ok (mkE tb lb sb , k2)) =
  ok (mkE (Pair ta tb) (pairL la lb) (sa ++ sb) , k2)

-- The step counter the next child must start from. A failure does not
-- continue, and the caller does not force the next child.
kOf : Result (E × ℕ) → ℕ
kOf (fail _) = zero
kOf (ok (_ , k1)) = k1

letpFinish : String → String → Term → List Fun → Result (E × ℕ) → Result (E × ℕ)
letpFinish _ _ _ _ (fail e') = fail e'
letpFinish xa xb etm ess (ok (mkE btm blay bss , k2)) =
  ok (mkE (Letp xa xb etm btm) blay (ess ++ bss) , k2)

streamFinish : ℕ → String → Layout → Qty → List Cap → Term → List Fun → Result (E × ℕ) → Result (E × ℕ)
streamFinish _ _ _ _ _ _ _ (fail e) = fail e
streamFinish id x dlay q caps stm sss (ok (mkE btm blay bss , k2)) =
  let stepName = "step" <> show id
      stepf = fn stepName false (capParams caps ++ seedParam q x dlay) blay btm
  in ok (mkE (Stream stm (capTerms caps) stepName) (streamL dlay)
           (sss ++ bss ++ (stepf ∷ [])) , k2)

wordArgs : Child → ICtx → ∀ {ℓ} → List (Tm ℓ) → ℕ → Result (List Term × List Layout × List Fun × ℕ)
wordArgs _ _ [] k0 = ok ([] , [] , [] , k0)
wordArgs rec ctx (u ∷ us) k0 with rec u ctx k0
... | fail e = fail e
... | ok (mkE tm lay ss , k1) with wordArgs rec ctx us k1
... | fail e = fail e
... | ok (tms , lays , ss2 , k2) = ok (tm ∷ tms , lay ∷ lays , ss ++ ss2 , k2)

wordFrom : WOp → Result (List Term × List Layout × List Fun × ℕ) → Result (E × ℕ)
wordFrom _ (fail e) = fail e
wordFrom op (ok (tms , lays , ss , k1)) with wordImage op tms lays
... | fail e = fail e
... | ok (tm , lay) = ok (mkE tm lay ss , k1)

uconsR : Result (E × ℕ) → Result (E × ℕ)
uconsR (fail e) = fail e
uconsR (ok (mkE tm lay ss , k1)) = ok (mkE (Uncons tm) (unconsLay lay) ss , k1)

-- `elab (suc n)` calls `elab n` on every child. `elaborate` starts at
-- `size`, so the fuel is the old size measure. `c:fuel` is the zero
-- case; a term's size is at least one, and every child is smaller.
elab : ℕ → Sig → ℕ → ICtx → ∀ {ℓ} → Tm ℓ → Result (E × ℕ)
elab zero _ _ _ _ = fail "c:fuel"
elab (suc n) σ k ctx t = go t
  where
  rec : Child
  rec u ctx' k' = elab n σ k' ctx' u

  go : ∀ {ℓ} → Tm ℓ → Result (E × ℕ)
  go (var i) with lookupIx ctx (toℕ i)
  ... | ok (live name lay) = ok (mkE (Var name) lay [] , k)
  ... | ok gone = fail "c:erased"
  ... | fail e = fail e
  go typ = fail "c:unsupported"
  go (pi _ _ _) = fail "c:unsupported"
  go (lam _ _ _) = fail "c:lambda"
  go (app f a) =
    applyTo rec σ f (a<+ (size f) (size a))
      (sarg a (b<+ (size f) (size a)) ctx ∷ []) ctx k
  go nat = fail "c:unsupported"
  go ze = ok (mkE Ze natL [] , k)
  go (su u) = suR (rec u ctx k)
  go unit = fail "c:unsupported"
  go one = ok (mkE Tt unitL [] , k)
  go empty = fail "c:unsupported"
  go (dty _) = fail "c:unsupported"
  go (ctor di ci) = finishCtor rec σ di ci ([] {A = SArg 1}) k
  go (mData e mot _ bs) = mDataGo (rec e ctx k)
    where
    bound : ℕ
    bound = suc (size e + size mot + sumSize bs)
    mDataGo : Result (E × ℕ) → Result (E × ℕ)
    mDataGo (fail e') = fail e'
    mDataGo (ok (mkE etm elay ess , k1)) with dataKey elay
    ... | fail e' = fail e'
    ... | ok dname with findData σ dname
    ... | fail e' = fail e'
    ... | ok d with length (DataDecl.ctors d) ≡ᵇ 0
    ... | true = fail "c:unsupported"
    ... | false with length (DataDecl.ctors d) ≡ᵇ length bs
    ... | false = fail "c:unsupported"
    ... | true with prepAll σ bound (nparams d) (DataDecl.ctors d) bs (abc-c (size e) (size mot) (sumSize bs)) ctx
    ... | fail e' = fail e'
    ... | ok preps with elabPreps rec σ preps k1
    ... | fail e' = fail e'
    ... | ok (arms , ss , k2) with motiveLay σ mot elay
    ... | fail e' = fail e'
    ... | ok rlay = ok (mkE (Match etm arms) rlay (ess ++ ss) , k2)
  -- The suc arm is already open one binder. Index 0 is the predecessor.
  -- A λ in that position is a value, and a value λ is c:lambda.
  go (mNat e mot z s) = mNatGo (fresh ctx) (rec e ctx k)
    where
    mNatGo : String → Result (E × ℕ) → Result (E × ℕ)
    mNatGo _ (fail e') = fail e'
    mNatGo x (ok (mkE etm elay ess , k1)) with rec z ctx k1
    ... | fail e' = fail e'
    ... | ok (mkE ztm _ zss , k2) with rec s (live x natL ∷ ctx) k2
    ... | fail e' = fail e'
    ... | ok (mkE stm _ sss , k3) with motiveLay σ mot elay
    ... | fail e' = fail e'
    ... | ok rlay =
      ok (mkE (Match etm (arm "zero" [] ztm ∷ arm "suc" (x ∷ []) stm ∷ [])) rlay
            (ess ++ zss ++ sss) , k3)
  go (mEmp e mot) = mEmpGo (rec e ctx k)
    where
    mEmpGo : Result (E × ℕ) → Result (E × ℕ)
    mEmpGo (fail e') = fail e'
    mEmpGo (ok (mkE etm elay ess , k1)) with motiveLay σ mot elay
    ... | fail e' = fail e'
    ... | ok rlay = ok (mkE (Let (fresh ctx) elay affineG etm Abort) rlay ess , k1)
  go (mUnit e mot u) = mUnitGo (rec e ctx k)
    where
    mUnitGo : Result (E × ℕ) → Result (E × ℕ)
    mUnitGo (fail e') = fail e'
    mUnitGo (ok (mkE etm _ ess , k1)) with rec u ctx k1
    ... | fail e' = fail e'
    ... | ok (mkE utm ulay uss , k2) =
      ok (mkE (Let (fresh ctx) unitL affineG etm utm) ulay (ess ++ uss) , k2)
  go (idt _ _ _) = fail "c:unsupported"
  go rfl = fail "c:unsupported"
  go (rwt _ _ body) = rec body ctx k
  go (def i) = finishDef rec σ i ([] {A = SArg 1}) k
  go (ann e _) = rec e ctx k
  go (prod _ _) = fail "c:unsupported"
  go (pair a b) =
    let r1 = rec a ctx k
    in pairR r1 (rec b ctx (kOf r1))
  go (letp e body) with rec e ctx k
  ... | fail e' = fail e'
  ... | ok (mkE etm elay ess , k1) =
    let (la , lb) = pairHalves elay
        xa = fresh ctx
        xb = fresh (live xa la ∷ ctx)
    in letpFinish xa xb etm ess (rec body (live xb lb ∷ live xa la ∷ ctx) k1)
  go (nu _) = fail "c:stream"
  go (unf seed (lam q dom body)) with rec seed ctx k
  ... | fail e = fail e
  ... | ok (mkE stm _ sss , k1) with layoutOf σ dom
  ... | fail e = fail e
  ... | ok dlay =
    let x = fresh ctx
        caps = capγ (uniq (outers (freeIdxs body))) ctx
    in streamFinish k1 x dlay q caps stm sss (rec body (seedCtx q x dlay ctx) (suc k1))
  go (unf _ _) = fail "c:lambda"
  go (ucons s) = uconsR (rec s ctx k)
  go i64 = fail "c:unsupported"
  go f32ty = fail "c:machine"
  go (tensor _ _) = fail "c:machine"
  go (addi _ _) = fail "c:machine"
  go (muli _ _) = fail "c:machine"
  go (addt _ _) = fail "c:machine"
  go (toi64 _) = fail "c:machine"
  go (packi _ _) = fail "c:machine"
  go (word op ts) = wordFrom op (wordArgs rec ctx ts k)
  go (f32 _ _) = fail "c:machine"
  go ivl = fail "c:unsupported"
  go i0 = fail "c:unsupported"
  go i1 = fail "c:unsupported"
  go (pathP _ _ _) = fail "c:unsupported"
  go (plam _) = fail "c:unsupported"
  go (papp _ _) = fail "c:unsupported"
  go (coe _ _ _ _) = fail "c:unsupported"
  go (hcom _ _ _ _ _ _ _) = fail "c:unsupported"
  go (trunc _) = fail "c:unsupported"
  go (tinc _) = fail "c:unsupported"
  go (tsquash _ _ _) = fail "c:unsupported"
  go (trec _ _ _ _ _) = fail "c:unsupported"
  go (quot _ _) = fail "c:unsupported"
  go (qcls _) = fail "c:unsupported"
  go (qeq _ _ _ _) = fail "c:unsupported"
  go (qsquash _ _ _) = fail "c:unsupported"
  go (qind _ _ _ _ _ _ _) = fail "c:unsupported"
  go (pdiscr _ _) = fail "c:unsupported"

elaborate : Sig → ℕ → ICtx → ∀ {ℓ} → Tm ℓ → Result (E × ℕ)
elaborate σ k ctx t = elab (size t) σ k ctx t

------------------------------------------------------------------------
-- A run definition. Supplied names are the live parameters, in order.
-- An erased Π is `gone` and is not a parameter. Fewer λs than Πs is
-- c:unsupported. Agda's `Def` has no export bit; the flag is an argument.
-- Generated step functions are returned beside the function.
------------------------------------------------------------------------

takeName : List String → ICtx → String × List String
takeName [] ctx = fresh ctx , []
takeName (s ∷ ss) _ = s , ss

peel : Sig → ICtx → List String → List (String × Layout × IRGrade) → ∀ {ℓ} → Tm ℓ → Tm ℓ
     → Result (List (String × Layout × IRGrade) × ICtx × Σ ℕ (λ ℓ' → Tm ℓ') × Layout)
peel σ ctx names acc (pi q A B) (lam q' _ body) with eqQty q erased ∨ eqQty q' erased
... | true = peel σ (gone ∷ ctx) names acc B body
... | false with layoutOf σ A
... | fail e = fail e
... | ok lay =
  let (x , names') = takeName names ctx
  in peel σ (live x lay ∷ ctx) names' (acc ++ ((x , lay , qtyGrade q) ∷ [])) B body
peel _ _ _ _ (pi _ _ _) _ = fail "c:unsupported"
peel σ ctx _ acc {ℓ} ty body with layoutOf σ ty
... | fail e = fail e
... | ok lay = ok (acc , ctx , (ℓ , body) , lay)

elabFun : Sig → ℕ → Bool → String → List String → Tm 0 → Tm 0 → Result (Fun × List Fun × ℕ)
elabFun σ k exp name names ty body with peel σ [] names [] ty body
... | fail e = fail e
... | ok (ps , ctx , (_ , inner) , ret) with elaborate σ k ctx inner
... | fail e = fail e
... | ok (mkE tm _ ss , k') = ok (fn name exp ps ret tm , ss , k')

-- The traversal list, not the signature. A non-run entry is skipped.
-- `def` indices keep naming `Sig.defs`, so dropping a non-run entry
-- from the signature itself would renumber them. `elabRuns` is this
-- function at fuel 0 on `Sig.defs`.
elabRunList : Sig → ℕ → List Def → Result (List Fun)
elabRunList _ _ [] = ok []
elabRunList σ k (d ∷ ds) with eqMode (Def.dmode d) run
... | false = elabRunList σ k ds
... | true with elabFun σ k true (Def.dname d) [] (Def.dtype d) (Def.dbody d)
... | fail e = fail e
... | ok (f , ss , k') with elabRunList σ k' ds
... | fail e = fail e
... | ok fs = ok (f ∷ (ss ++ fs))

elabRuns : Sig → Result (List Fun)
elabRuns σ = elabRunList σ 0 (Sig.defs σ)

termOf : Result (E × ℕ) → Result Term
termOf (ok (mkE tm _ _ , _)) = ok tm
termOf (fail e) = fail e

------------------------------------------------------------------------
-- Agreement. Each `refl` is the elaboration computing to that image.
-- `atom` is `ctor`. `matom` is `mData` with a zero-arity list of the
-- same length as the arm list; the equations are definitional.
------------------------------------------------------------------------

atom-is-ctor : ∀ {n} → atom {n} 0 ≡ ctor {n} 0 0
atom-is-ctor = refl

matom-is-match : ∀ {n} (e : Tm n) P bs →
  matom e P bs ≡ mData e P (zeroArities bs) bs
matom-is-match _ _ _ = refl

ascDesc : List String
ascDesc = "asc" ∷ "desc" ∷ []

atomSig : Sig
atomSig = mkSig (atomDecl 0 ascDesc ∷ []) []

atom-shape : ctorShapes atomSig 0 ≡ ok ("Atom" , cshape "asc" [] ∷ cshape "desc" [] ∷ [])
atom-shape = refl

atom-elab : termOf (elaborate atomSig 0 [] {0} (atom {0} 0)) ≡ ok (atomCon ascDesc F.zero)
atom-elab = refl

atom-match : termOf (elaborate atomSig 0 [] {0} (matom {0} (atom {0} 0) nat (ze ∷ su ze ∷ [])))
           ≡ ok (Match (Con "Atom" "asc" []) (arm "asc" [] Ze ∷ arm "desc" [] (Su Ze) ∷ []))
atom-match = refl

atom-oob : elaborate atomSig 0 [] {0} (ctor {0} 0 2) ≡ fail "c:unsupported"
atom-oob = refl

plusTy : Tm 0
plusTy = pi affine nat (pi affine nat nat)

-- The suc arm is open at `Tm 3`. Variable 0 is the predecessor.
plusBody : Tm 0
plusBody =
  lam affine nat
    (lam affine nat
      (mNat (var (F.suc (F.zero {0}))) nat
        (var (F.zero {1}))
        (su (app (app (def 0) (var (F.zero {2}))) (var (F.suc {2} (F.zero {1})))))))

plusIR : Term
plusIR =
  Match (Var "n")
    ( arm "zero" [] (Var "m")
    ∷ arm "suc" ("b2" ∷ []) (Su (Call "plus" (Var "b2" ∷ Var "m" ∷ [])))
    ∷ [])

plusSig : Sig
plusSig = fromDefs (mkDef "plus" run plusTy plusBody ∷ [])

plus-elab : elabFun plusSig 0 true "plus" ("n" ∷ "m" ∷ []) plusTy plusBody
          ≡ ok ( fn "plus" true (("n" , natL , affineG) ∷ ("m" , natL , affineG) ∷ []) natL plusIR
               , []
               , 0)
plus-elab = refl

plus-value : elaborate plusSig 0 [] {0} (def {0} 0) ≡ fail "c:lambda"
plus-value = refl

let-elab : termOf (elaborate (fromDefs []) 0 [] {0} (app (lam affine nat (su (var (F.zero {0})))) ze))
         ≡ ok (Let "b0" natL affineG Ze (Su (Var "b0")))
let-elab = refl

erased-drop : termOf (elaborate (fromDefs []) 0 [] {0} (app (lam erased nat ze) (su ze))) ≡ ok Ze
erased-drop = refl

erased-skips-machine : termOf (elaborate (fromDefs []) 0 [] {0} (app (lam erased nat ze) (addi ze ze))) ≡ ok Ze
erased-skips-machine = refl

erased-use : elaborate (fromDefs []) 0 [] {0} (app (lam erased nat (var (F.zero {0}))) ze) ≡ fail "c:erased"
erased-use = refl

bare-lam : elaborate (fromDefs []) 0 [] {0} (lam affine nat ze) ≡ fail "c:lambda"
bare-lam = refl

addi-refused : elaborate (fromDefs []) 0 [] {0} (addi ze ze) ≡ fail "c:machine"
addi-refused = refl

nu-refused : elaborate (fromDefs []) 0 [] {0} (nu nat) ≡ fail "c:stream"
nu-refused = refl

zerosTm : Tm 0
zerosTm = unf ze (lam affine nat (pair ze ze))

zeros-elab : elaborate (fromDefs []) 0 [] zerosTm
           ≡ ok ( mkE (Stream Ze [] "step0") (streamL natL)
                    (fn "step0" false (("b0" , natL , affineG) ∷ []) (pairL natL natL) (Pair Ze Ze) ∷ [])
                , 1)
zeros-elab = refl

stream-layout : layoutOf (fromDefs []) {0} (stream {0} nat) ≡ ok (streamL natL)
stream-layout = refl

spec-skip : elabRuns (fromDefs (mkDef "ghost" spec ze ze ∷ [])) ≡ ok []
spec-skip = refl

-- An erased constructor field is `Let x erasedL affineG Ze`. The live field
-- stays in the binder list. Emitters ignore the `Ze`.
boxDecl : DataDecl
boxDecl = mkData "Box" [] [] (mkCtor "mk" (pi erased nat (pi affine nat (dty 0))) ∷ [])

boxSig : Sig
boxSig = mkSig (boxDecl ∷ []) []

boxBranch : Tm 0
boxBranch = lam erased nat (lam affine nat (var (F.zero {1})))

boxMatch : Tm 0
boxMatch = mData (app (app (ctor 0 0) ze) (su ze)) nat (suc (suc zero) ∷ []) (boxBranch ∷ [])

box-erased : termOf (elaborate boxSig 0 [] boxMatch)
           ≡ ok (Match (Con "Box" "mk" (Su Ze ∷ []))
                   (arm "mk" ("b1" ∷ []) (Let "b0" erasedL affineG Ze (Var "b1")) ∷ []))
box-erased = refl

-- `wsome` of a word keeps the word layout. `wsome` of data stores
-- dataL in the same slot. A pair has no image.
wsome-word : wordImage wsome (Var "n" ∷ []) (u64L ∷ [])
           ≡ ok (Wrd u64L wsome (Var "n" ∷ []) , optL u64L)
wsome-word = refl

wsome-data : wordImage wsome (Var "c" ∷ []) (dataL "Cell" ∷ [])
           ≡ ok (Wrd (dataL "Cell") wsome (Var "c" ∷ []) , optL (dataL "Cell"))
wsome-data = refl

wsome-pair : wordImage wsome (Var "p" ∷ []) (pairL (dataL "Cell") u64L ∷ [])
           ≡ fail "c:unsupported"
wsome-pair = refl
