------------------------------------------------------------------------
-- Erase a core term to the grade judgment.
--
-- `erase` reads a binder's quantity the way `Muro.Grade` does:
-- affine is the interval [0, 1], reuse is ω, erased is 0. The type
-- component of each of those is 0. A grade pair and the `%1` mark are
-- not constructors of `Tm`; the Elixir emitter reads them.
--
-- Domains, annotations, and a match motive are dropped. Everything
-- else fails, and the failure is the first constructor, not a walk
-- into it. `GTm` and `decide` are unchanged. The image is text. The
-- runtime that reads it checks the term again, so this erasure is not
-- part of that check.
--
-- In this module alone there is no `decide ∘ erase` lemma; a binder
-- used only as a type is charged one type use, and type grade 0 refuses
-- it (`type-use-refused`). Context-free `erase` keeps every `(app f a)`
-- argument as a computational `gapp`, so `decide ∘ erase` holds on the
-- live `Beam⇒`/`Beam⇐` `run` fragment (`Muro.Tower.Wall`) and does not
-- hold in general for `⇒-app-era`. Context- and signature-aware
-- `eraseIn` (`eraseTyped`, `eraseClosed`) tracks each subterm's
-- synthesized type, weak-head reduces the callee's type (`whnfTy`), and
-- erases any `⇒-app-era` argument to `gze` (failing with `"app"` when
-- `whnfTy` does not expose a `Π`), extending `decide ∘ eraseIn` across
-- `⇒-app-era` while keeping `.mbi` boundary 1 unchanged. Top-level
-- `run` / `run internal` calls (`gref` in Format 2 `.mbi`), numerals,
-- `%1`, and `(c, t)` grade pairs are Elixir extensions in
-- `lib/muro/emit/mbi.ex`, outside `Tm` / `GTm` and outside `Muro.Tower.Wall`.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.Beam where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.List.Base using ([])
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Nat.Show using () renaming (show to showℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String; _++_)
open import Data.Vec.Base as Vec using (Vec)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Muro.Base using (Qty; affine; reuse; erased; Result; ok; fail; run; _<$>_; _⊛_; _>>=_)
open import Muro.Syntax using (Tm; var; typ; pi; lam; app; nat; ze; su; unit; one; empty; dty; ctor; mData; mNat; mEmp; mUnit; idt; rfl; rwt; def; ann; prod; pair; letp; nu; unf; ucons; i64; f32ty; tensor; addi; muli; addt; toi64; packi; word; wadd; f32; ivl; i0; i1; pathP; plam; papp; coe; hcom; trunc; tinc; tsquash; trec; quot; qcls; qeq; qsquash; qind; pdiscr)
open import Muro.Subst using (inst; closed)
open import Muro.Env using (Sig; Def; mkSig; Ctx; ext; typOf; predQty; lookupDef)
open import Muro.Grade using (Grade; Point; fin; inf; pt; iv; g0; g1; gω; aff; GTm; gvar; gtyp; glam; gpi; gapp; gze; gsu; gmatch; decide)

------------------------------------------------------------------------
-- Image version. Both numbers are printed by `showℕ`, so a change
-- breaks the closed equalities below.
------------------------------------------------------------------------

format-version : ℕ
format-version = 1

boundary-version : ℕ
boundary-version = 1

------------------------------------------------------------------------
-- A quantity atom. The type grade is 0: a run use charges one
-- computational use and no type use, so an identity checks.
------------------------------------------------------------------------

type0 : Grade
type0 = g0

compGrade : Qty → Grade
compGrade affine = aff
compGrade reuse  = gω
compGrade erased = g0

erase : ∀ {n} → Tm n → Result (GTm n)
erase (var x) = ok (gvar x)
erase (lam q _ t) = glam (compGrade q) type0 <$> erase t
erase (pi q _ t) = gpi (compGrade q) type0 <$> erase t
erase (app f a) = gapp <$> erase f ⊛ erase a
erase ze = ok gze
erase (su t) = gsu <$> erase t
erase (mNat e _ z s) = (λ e z s → gmatch e z s) <$> erase e ⊛ erase z ⊛ erase s
erase (ann e _) = erase e
erase typ = fail "typ"
erase nat = fail "nat"
erase unit = fail "unit"
erase one = fail "unit"
erase (mUnit _ _ _) = fail "unit"
erase empty = fail "empty"
erase (mEmp _ _) = fail "empty"
erase (dty _) = fail "data"
erase (ctor _ _) = fail "data"
erase (mData _ _ ars _) = fail "data"
erase (idt _ _ _) = fail "id"
erase rfl = fail "id"
erase (rwt _ _ _) = fail "id"
erase (def _) = fail "def"
erase (prod _ _) = fail "pair"
erase (pair _ _) = fail "pair"
erase (letp _ _) = fail "pair"
erase (nu _) = fail "stream"
erase (unf _ _) = fail "stream"
erase (ucons _) = fail "stream"
erase i64 = fail "machine"
erase f32ty = fail "machine"
erase (tensor _ _) = fail "machine"
erase (addi _ _) = fail "machine"
erase (muli _ _) = fail "machine"
erase (addt _ _) = fail "machine"
erase (toi64 _) = fail "machine"
erase (packi _ _) = fail "machine"
erase (word _ _) = fail "word"
erase (f32 _ _) = fail "machine"
erase ivl = fail "path"
erase i0 = fail "path"
erase i1 = fail "path"
erase (pathP _ _ _) = fail "path"
erase (plam _) = fail "path"
erase (papp _ _) = fail "path"
erase (coe _ _ _ _) = fail "path"
erase (hcom _ _ _ _ _ _ _) = fail "path"
erase (trunc _) = fail "trunc"
erase (tinc _) = fail "trunc"
erase (tsquash _ _ _) = fail "trunc"
erase (trec _ _ _ _ _) = fail "trunc"
erase (quot _ _) = fail "quot"
erase (qcls _) = fail "quot"
erase (qeq _ _ _ _) = fail "quot"
erase (qsquash _ _ _) = fail "quot"
erase (qind _ _ _ _ _ _ _) = fail "quot"
erase (pdiscr _ _) = fail "path"

------------------------------------------------------------------------
-- Context- and signature-aware erasure (`eraseTyped`, `eraseIn`,
-- `eraseClosed`).
--
-- Synthesizes a type alongside the erased `GTm` and weak-head reduces
-- the callee's type (`whnfTy k σ`) at every `app f a`. When the head Π
-- has quantity `erased` (`⇒-app-era`), the unread argument `a` is
-- replaced by `gze` without erasing `a`.
------------------------------------------------------------------------

data LamView {n} : Tm n → Set where
  lv-lam   : ∀ q A t → LamView (lam q A t)
  lv-other : ∀ f → LamView f

lamView : ∀ {n} (f : Tm n) → LamView f
lamView (lam q A t) = lv-lam q A t
lamView f           = lv-other f

data NatCtor {n} : Tm n → Set where
  nc-ze    : NatCtor ze
  nc-su    : ∀ u → NatCtor (su u)
  nc-other : ∀ e → NatCtor e

natCtor : ∀ {n} (e : Tm n) → NatCtor e
natCtor ze     = nc-ze
natCtor (su u) = nc-su u
natCtor e      = nc-other e

data StepTyView {n} : Tm n → Set where
  stv-def   : ∀ i → StepTyView (def i)
  stv-ann   : ∀ e A → StepTyView (ann e A)
  stv-app   : ∀ f a → StepTyView (app f a)
  stv-mNat  : ∀ e P z s → StepTyView (mNat e P z s)
  stv-other : ∀ t → StepTyView t

stepTyView : ∀ {n} (t : Tm n) → StepTyView t
stepTyView (def i)        = stv-def i
stepTyView (ann e A)      = stv-ann e A
stepTyView (app f a)      = stv-app f a
stepTyView (mNat e P z s) = stv-mNat e P z s
stepTyView t              = stv-other t

-- One call-by-name type weak-head reduction step (`σ ⊢[ spec ] t ⟶ t′`).
-- Because types reduce in `spec` mode, `allowedDef m spec ≡ true` for
-- every `m` (`run`, `evid`, and `spec`), so `stv-def` unfolds `run` and
-- `evid` definitions inside types (e.g. a `run` helper computing a `Nat`
-- type-family argument) as well as `spec` aliases, while computational
-- `(def i)` terms still fail in `eraseTyped` below.
stepTy : Sig → ∀ {n} → Tm n → Maybe (Tm n)
stepTy σ t with stepTyView t
... | stv-def i with lookupDef σ i
...   | ok d   = just (closed (Def.dbody d))
...   | fail _ = nothing
stepTy _ _ | stv-ann e _ = just e
stepTy σ _ | stv-app f a with lamView f
...   | lv-lam _ _ body = just (inst body a)
...   | lv-other _ with stepTy σ f
...     | just f′ = just (app f′ a)
...     | nothing = nothing
stepTy σ _ | stv-mNat e P z s with natCtor e
...   | nc-ze      = just z
...   | nc-su u    = just (inst s u)
...   | nc-other _ with stepTy σ e
...     | just e′ = just (mNat e′ P z s)
...     | nothing = nothing
stepTy _ _ | stv-other _ = nothing

whnfTy : ℕ → Sig → ∀ {n} → Tm n → Tm n
whnfTy zero    _ t = t
whnfTy (suc k) σ t with stepTy σ t
... | just t′ = whnfTy k σ t′
... | nothing = t

data PiView {n} : Tm n → Set where
  pv-pi    : ∀ q A B → PiView (pi q A B)
  pv-other : ∀ t → PiView t

piView : ∀ {n} (t : Tm n) → PiView t
piView (pi q A B) = pv-pi q A B
piView t          = pv-other t

viewPiOf : ∀ {n} (u : Tm n) → PiView u → Maybe (Qty × Tm n × Tm (suc n))
viewPiOf _ (pv-pi q A B) = just (q , A , B)
viewPiOf _ (pv-other _)  = nothing

viewPiTy : ℕ → Sig → ∀ {n} → Tm n → Maybe (Qty × Tm n × Tm (suc n))
viewPiTy k σ t = viewPiOf (whnfTy k σ t) (piView (whnfTy k σ t))

eraseTyped : ℕ → Sig → ∀ {n} → Ctx n → Tm n → Result (GTm n × Tm n)
eraseTyped _ _ Γ (var x) = ok (gvar x , typOf Γ x)
eraseTyped k σ Γ (lam q A t) =
  eraseTyped k σ (ext Γ q A) t >>= λ p →
  ok (glam (compGrade q) type0 (proj₁ p) , pi q A (proj₂ p))
eraseTyped k σ Γ (pi q A t) =
  eraseTyped k σ (ext Γ q A) t >>= λ p →
  ok (gpi (compGrade q) type0 (proj₁ p) , typ)
eraseTyped k σ Γ (app f a) with eraseTyped k σ Γ f
... | fail msg     = fail msg
... | ok (gf , ft) with viewPiTy k σ ft
...   | just (erased , _ , B) = ok (gapp gf gze , inst B a)
...   | just (_      , _ , B) =
  eraseTyped k σ Γ a >>= λ pa →
  ok (gapp gf (proj₁ pa) , inst B a)
...   | nothing = fail "app"
eraseTyped _ _ _ ze = ok (gze , nat)
eraseTyped k σ Γ (su t) =
  eraseTyped k σ Γ t >>= λ p →
  ok (gsu (proj₁ p) , nat)
eraseTyped k σ Γ (mNat e P z s) =
  eraseTyped k σ Γ e >>= λ pe →
  eraseTyped k σ Γ z >>= λ pz →
  eraseTyped k σ (ext Γ (predQty Γ e) nat) s >>= λ ps →
  ok (gmatch (proj₁ pe) (proj₁ pz) (proj₁ ps) , inst P e)
eraseTyped k σ Γ (ann e A) =
  eraseTyped k σ Γ e >>= λ p →
  ok (proj₁ p , A)
eraseTyped _ _ _ typ             = fail "typ"
eraseTyped _ _ _ nat             = fail "nat"
eraseTyped _ _ _ unit            = fail "unit"
eraseTyped _ _ _ one             = fail "unit"
eraseTyped _ _ _ (mUnit _ _ _)   = fail "unit"
eraseTyped _ _ _ empty           = fail "empty"
eraseTyped _ _ _ (mEmp _ _)      = fail "empty"
eraseTyped _ _ _ (dty _)         = fail "data"
eraseTyped _ _ _ (ctor _ _)      = fail "data"
eraseTyped _ _ _ (mData _ _ _ _) = fail "data"
eraseTyped _ _ _ (idt _ _ _)     = fail "id"
eraseTyped _ _ _ rfl             = fail "id"
eraseTyped _ _ _ (rwt _ _ _)     = fail "id"
eraseTyped _ _ _ (def _)         = fail "def"
eraseTyped _ _ _ (prod _ _)      = fail "pair"
eraseTyped _ _ _ (pair _ _)      = fail "pair"
eraseTyped _ _ _ (letp _ _)      = fail "pair"
eraseTyped _ _ _ (nu _)          = fail "stream"
eraseTyped _ _ _ (unf _ _)       = fail "stream"
eraseTyped _ _ _ (ucons _)       = fail "stream"
eraseTyped _ _ _ i64             = fail "machine"
eraseTyped _ _ _ f32ty           = fail "machine"
eraseTyped _ _ _ (tensor _ _)    = fail "machine"
eraseTyped _ _ _ (addi _ _)      = fail "machine"
eraseTyped _ _ _ (muli _ _)      = fail "machine"
eraseTyped _ _ _ (addt _ _)      = fail "machine"
eraseTyped _ _ _ (toi64 _)       = fail "machine"
eraseTyped _ _ _ (packi _ _)     = fail "machine"
eraseTyped _ _ _ (word _ _)      = fail "word"
eraseTyped _ _ _ (f32 _ _)       = fail "machine"
eraseTyped _ _ _ ivl             = fail "path"
eraseTyped _ _ _ i0              = fail "path"
eraseTyped _ _ _ i1              = fail "path"
eraseTyped _ _ _ (pathP _ _ _)   = fail "path"
eraseTyped _ _ _ (plam _)        = fail "path"
eraseTyped _ _ _ (papp _ _)      = fail "path"
eraseTyped _ _ _ (coe _ _ _ _)   = fail "path"
eraseTyped _ _ _ (hcom _ _ _ _ _ _ _) = fail "path"
eraseTyped _ _ _ (trunc _)       = fail "trunc"
eraseTyped _ _ _ (tinc _)        = fail "trunc"
eraseTyped _ _ _ (tsquash _ _ _) = fail "trunc"
eraseTyped _ _ _ (trec _ _ _ _ _) = fail "trunc"
eraseTyped _ _ _ (quot _ _)      = fail "quot"
eraseTyped _ _ _ (qcls _)        = fail "quot"
eraseTyped _ _ _ (qeq _ _ _ _)   = fail "quot"
eraseTyped _ _ _ (qsquash _ _ _) = fail "quot"
eraseTyped _ _ _ (qind _ _ _ _ _ _ _) = fail "quot"
eraseTyped _ _ _ (pdiscr _ _) = fail "path"

eraseIn : ℕ → Sig → ∀ {n} → Ctx n → Tm n → Result (GTm n)
eraseIn k σ Γ t = proj₁ <$> eraseTyped k σ Γ t

eraseClosed : ℕ → Sig → Tm 0 → Result (GTm 0)
eraseClosed k σ = eraseIn k σ Vec.[]

appPiOk : ℕ → Sig → ∀ {n} → Ctx n → Tm n → Bool
appPiOk k σ Γ f with eraseTyped k σ Γ f
... | fail _      = false
... | ok (_ , ft) with viewPiTy k σ ft
...   | just _  = true
...   | nothing = false

------------------------------------------------------------------------
-- Printer. Points are decimal, with no leading zero except 0. ω is `w`.
-- An interval is `(iv a b)`. A pair is `(c t)`. `gze` is bare.
------------------------------------------------------------------------

showPoint : Point → String
showPoint (fin n) = showℕ n
showPoint inf     = "w"

showGrade : Grade → String
showGrade (pt p)   = showPoint p
showGrade (iv a b) = "(iv " ++ showPoint a ++ " " ++ showPoint b ++ ")"

showPair : Grade → Grade → String
showPair c t = "(" ++ showGrade c ++ " " ++ showGrade t ++ ")"

showGTm : ∀ {n} → GTm n → String
showGTm (gvar x) = "(gvar " ++ showℕ (toℕ x) ++ ")"
showGTm (gtyp x) = "(gtyp " ++ showℕ (toℕ x) ++ ")"
showGTm (glam c t b) = "(glam " ++ showPair c t ++ " " ++ showGTm b ++ ")"
showGTm (gpi c t b) = "(gpi " ++ showPair c t ++ " " ++ showGTm b ++ ")"
showGTm (gapp f a) = "(gapp " ++ showGTm f ++ " " ++ showGTm a ++ ")"
showGTm gze = "gze"
showGTm (gsu e) = "(gsu " ++ showGTm e ++ ")"
showGTm (gmatch e z s) = "(gmatch " ++ showGTm e ++ " " ++ showGTm z ++ " " ++ showGTm s ++ ")"

showPure : ∀ {n} → GTm n → String
showPure t =
  "(muro-beam-image " ++ showℕ format-version ++ " (boundary " ++ showℕ boundary-version
    ++ ") (entry (seq " ++ showGTm t ++ " (done))))"

------------------------------------------------------------------------
-- Closed terms. Each `agree:` name is the string the Elixir emitter
-- prints for the same term.
------------------------------------------------------------------------

-- agree:once
show-once : showPure {zero} (glam g1 g0 (gvar fzero)) ≡ "(muro-beam-image 1 (boundary 1) (entry (seq (glam (1 0) (gvar 0)) (done))))"
show-once = refl

once-decides : decide run Vec.[] (glam g1 g0 (gvar fzero)) ≡ ok Vec.[]
once-decides = refl

-- agree:affine
show-affine : showPure {zero} (glam aff g0 (gvar fzero)) ≡ "(muro-beam-image 1 (boundary 1) (entry (seq (glam ((iv 0 1) 0) (gvar 0)) (done))))"
show-affine = refl

erase-affine : erase {zero} (lam affine nat (var fzero)) ≡ ok (glam aff g0 (gvar fzero))
erase-affine = refl

affine-decides : decide run Vec.[] (glam aff g0 (gvar fzero)) ≡ ok Vec.[]
affine-decides = refl

-- agree:reuse
show-reuse : showPure {zero} (glam gω g0 (gvar fzero)) ≡ "(muro-beam-image 1 (boundary 1) (entry (seq (glam (w 0) (gvar 0)) (done))))"
show-reuse = refl

-- agree:twice
show-twice : showPure {zero} (glam gω g0 (gapp (gvar fzero) (gvar fzero))) ≡ "(muro-beam-image 1 (boundary 1) (entry (seq (glam (w 0) (gapp (gvar 0) (gvar 0))) (done))))"
show-twice = refl

erase-reuse : erase {zero} (lam reuse nat (app (var fzero) (var fzero))) ≡ ok (glam gω g0 (gapp (gvar fzero) (gvar fzero)))
erase-reuse = refl

reuse-decides : decide run Vec.[] (glam gω g0 (gapp (gvar fzero) (gvar fzero))) ≡ ok Vec.[]
reuse-decides = refl

-- agree:drop
show-drop : showPure {zero} (glam g0 g0 gze) ≡ "(muro-beam-image 1 (boundary 1) (entry (seq (glam (0 0) gze) (done))))"
show-drop = refl

erase-drop : erase {zero} (lam erased nat ze) ≡ ok (glam g0 g0 gze)
erase-drop = refl

drop-decides : decide run Vec.[] (glam g0 g0 gze) ≡ ok Vec.[]
drop-decides = refl

-- agree:app
show-app : showPure {zero} (gapp (glam aff g0 (gvar fzero)) gze) ≡ "(muro-beam-image 1 (boundary 1) (entry (seq (gapp (glam ((iv 0 1) 0) (gvar 0)) gze) (done))))"
show-app = refl

erase-app : erase {zero} (app (lam affine nat (var fzero)) ze) ≡ ok (gapp (glam aff g0 (gvar fzero)) gze)
erase-app = refl

app-decides : decide run Vec.[] (gapp (glam aff g0 (gvar fzero)) gze) ≡ ok Vec.[]
app-decides = refl

-- agree:suc
show-suc : showPure {zero} (gsu (gsu gze)) ≡ "(muro-beam-image 1 (boundary 1) (entry (seq (gsu (gsu gze)) (done))))"
show-suc = refl

erase-suc : erase {zero} (su (su ze)) ≡ ok (gsu (gsu gze))
erase-suc = refl

suc-decides : decide run Vec.[] (gsu (gsu gze)) ≡ ok Vec.[]
suc-decides = refl

-- agree:match
show-match : showPure {zero} (gmatch gze gze (gvar fzero)) ≡ "(muro-beam-image 1 (boundary 1) (entry (seq (gmatch gze gze (gvar 0)) (done))))"
show-match = refl

erase-match : erase {zero} (mNat ze (lam affine nat nat) ze (var fzero)) ≡ ok (gmatch gze gze (gvar fzero))
erase-match = refl

match-decides : decide run Vec.[] (gmatch gze gze (gvar fzero)) ≡ ok Vec.[]
match-decides = refl

erase-match-ze : erase {zero} (mNat ze nat ze ze) ≡ ok (gmatch gze gze gze)
erase-match-ze = refl

-- agree:pi
show-pi : showPure {zero} (gpi aff g0 (gvar fzero)) ≡ "(muro-beam-image 1 (boundary 1) (entry (seq (gpi ((iv 0 1) 0) (gvar 0)) (done))))"
show-pi = refl

erase-pi : erase {zero} (pi affine nat (var fzero)) ≡ ok (gpi aff g0 (gvar fzero))
erase-pi = refl

-- agree:iv
show-iv : showPure {zero} (glam (iv (fin zero) (fin 2)) g0 (gvar fzero)) ≡ "(muro-beam-image 1 (boundary 1) (entry (seq (glam ((iv 0 2) 0) (gvar 0)) (done))))"
show-iv = refl

erase-ann : erase {zero} (ann ze nat) ≡ ok gze
erase-ann = refl

erase-domain : erase {zero} (lam affine (prod nat nat) (var fzero)) ≡ ok (glam aff g0 (gvar fzero))
erase-domain = refl

-- The outer binder is used once, as a type, under the Π. Spec charges
-- that use to the type grade. Grade 0 does not allow it.
erase-type-use :
  erase {zero} (lam affine nat (pi affine nat (var (fsuc fzero))))
    ≡ ok (glam aff g0 (gpi aff g0 (gvar (fsuc fzero))))
erase-type-use = refl

type-use-refused :
  decide run Vec.[] (glam aff g0 (gpi aff g0 (gvar (fsuc fzero))))
    ≡ fail "type grade 0 does not allow 1 uses"
type-use-refused = refl

-- agree:fail-typ
fail-typ : erase {zero} typ ≡ fail "typ"
fail-typ = refl

-- agree:fail-nat
fail-nat : erase {zero} nat ≡ fail "nat"
fail-nat = refl

-- agree:fail-unit
fail-unit : erase {zero} unit ≡ fail "unit"
fail-unit = refl

fail-one : erase {zero} one ≡ fail "unit"
fail-one = refl

-- agree:fail-empty
fail-empty : erase {zero} empty ≡ fail "empty"
fail-empty = refl

-- agree:fail-data
fail-data : erase {zero} (dty 0) ≡ fail "data"
fail-data = refl

-- agree:fail-id
fail-id : erase {zero} rfl ≡ fail "id"
fail-id = refl

-- agree:fail-def
fail-def : erase {zero} (def 0) ≡ fail "def"
fail-def = refl

-- agree:fail-pair
fail-pair : erase {zero} (pair ze ze) ≡ fail "pair"
fail-pair = refl

-- agree:fail-stream
fail-stream : erase {zero} (nu ze) ≡ fail "stream"
fail-stream = refl

-- agree:fail-machine
fail-machine : erase {zero} i64 ≡ fail "machine"
fail-machine = refl

-- agree:fail-word
fail-word : erase {zero} (word wadd []) ≡ fail "word"
fail-word = refl

-- Erased applications erase their unread argument to `gze` under
-- `eraseClosed` and are accepted by `decide run`.
eraseClosed-erased-app :
  eraseClosed 0 (mkSig [] []) (lam erased nat (app (lam erased nat ze) (var fzero)))
    ≡ ok (glam g0 g0 (gapp (glam g0 g0 gze) gze))
eraseClosed-erased-app = refl

erased-app-decides :
  decide run Vec.[] (glam g0 g0 (gapp (glam g0 g0 gze) gze)) ≡ ok Vec.[]
erased-app-decides = refl

eraseClosed-erased-type-app :
  eraseClosed 0 (mkSig [] []) (app (lam erased typ ze) nat)
    ≡ ok (gapp (glam g0 g0 gze) gze)
eraseClosed-erased-type-app = refl
