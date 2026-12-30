------------------------------------------------------------------------
-- Shape of a data match the elaborator accepts.
--
-- A `Walk` is one arm. It follows the constructor telescope and the
-- tower of λs `embTower` builds. An erased field is `wGone` and stays
-- a live context entry at `opaqueL`. A field whose quantity is not
-- erased is `wLive`, and its layout is `layoutOf` of the domain.
-- `peel-walk` says `peelFields` returns that opening. `prep-arms` says
-- `prepAll` returns one opening per constructor.
--
-- The value theorem is `toIR-runs` in `Muro.IR.Soundness.Preserve`.
-- This file does not claim it. The source exclusions of
-- `Muro.IR.Soundness` still apply. Also out: a motive other than
-- `var zero`, a λ that is not a tower arm, streams, `Uncons`, `Abort`,
-- loops, `bfold`, Share, Loop, ANF, Rep, closures, session and
-- protocol IR, backends, and the checker proof.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.IR.Soundness.Match where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≡ᵇ_; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; m≤m+n; m≤n+m; m≤n⇒m≤1+n)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; cong; subst)

open import Muro.Base
open import Muro.Syntax
open import Muro.Env
open import Muro.IR
open import Muro.IR.Soundness
open import Muro.IR.Soundness.Run

------------------------------------------------------------------------
-- A field the two match environments bind. The layout is the one
-- `peelFields` pushed. `Preserve` reads the name, the value, and the
-- kind; the layout is what the arm's context holds.
------------------------------------------------------------------------

data Kind : Set where
  liveK : Kind
  goneK : Kind

Fld : Set
Fld = String × Val × Layout × Kind

------------------------------------------------------------------------
-- `var zero` is the scrutinee. Two lists of equal length compare equal.
------------------------------------------------------------------------

motive-zero : ∀ {n} (σ : Sig) (lay : Layout) →
  motiveLay σ (var (F.zero {n})) lay ≡ ok lay
motive-zero _ _ = refl

≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
≡ᵇ-refl zero = refl
≡ᵇ-refl (suc n) = ≡ᵇ-refl n

len≡ᵇ : ∀ {A : Set} (xs ys : List A) →
  length xs ≡ length ys → (length xs ≡ᵇ length ys) ≡ true
len≡ᵇ xs ys eq rewrite eq = ≡ᵇ-refl (length ys)

------------------------------------------------------------------------
-- The type left after the fields is not a Π, so peeling stops.
------------------------------------------------------------------------

data EndTy : ∀ {ℓ} → Tm ℓ → Set where
  eVar  : ∀ {ℓ} {i : Fin ℓ} → EndTy (var i)
  eTyp  : ∀ {ℓ} → EndTy (typ {ℓ})
  eLam  : ∀ {ℓ} {q : Qty} {A : Tm ℓ} {b : Tm (suc ℓ)} → EndTy (lam q A b)
  eApp  : ∀ {ℓ} {f a : Tm ℓ} → EndTy (app f a)
  eNat  : ∀ {ℓ} → EndTy (nat {ℓ})
  eZe   : ∀ {ℓ} → EndTy (ze {ℓ})
  eSu   : ∀ {ℓ} {t : Tm ℓ} → EndTy (su t)
  eUnit : ∀ {ℓ} → EndTy (unit {ℓ})
  eOne  : ∀ {ℓ} → EndTy (one {ℓ})
  eEmp  : ∀ {ℓ} → EndTy (empty {ℓ})
  eDty  : ∀ {ℓ} {i : ℕ} → EndTy (dty {ℓ} i)
  eCtor : ∀ {ℓ} {di ci : ℕ} → EndTy (ctor {ℓ} di ci)
  eData : ∀ {ℓ} {e : Tm ℓ} {P : Tm (suc ℓ)} {ar : List ℕ} {bs : List (Tm ℓ)} →
          EndTy (mData e P ar bs)
  eNatM : ∀ {ℓ} {e : Tm ℓ} {P : Tm (suc ℓ)} {z : Tm ℓ} {s : Tm (suc ℓ)} →
          EndTy (mNat e P z s)
  eEmpM : ∀ {ℓ} {e : Tm ℓ} {P : Tm (suc ℓ)} → EndTy (mEmp e P)
  eUnitM : ∀ {ℓ} {e : Tm ℓ} {P : Tm (suc ℓ)} {u : Tm ℓ} → EndTy (mUnit e P u)
  eIdt  : ∀ {ℓ} {A x y : Tm ℓ} → EndTy (idt A x y)
  eRfl  : ∀ {ℓ} → EndTy (rfl {ℓ})
  eRwt  : ∀ {ℓ} {e : Tm ℓ} {P : Tm (suc ℓ)} {t : Tm ℓ} → EndTy (rwt e P t)
  eDef  : ∀ {ℓ} {i : ℕ} → EndTy (def {ℓ} i)
  eAnn  : ∀ {ℓ} {e A : Tm ℓ} → EndTy (ann e A)
  eProd : ∀ {ℓ} {A B : Tm ℓ} → EndTy (prod A B)
  ePair : ∀ {ℓ} {a b : Tm ℓ} → EndTy (pair a b)
  eLetp : ∀ {ℓ} {e : Tm ℓ} {t : Tm (suc (suc ℓ))} → EndTy (letp e t)
  eNu   : ∀ {ℓ} {F : Tm (suc ℓ)} → EndTy (nu F)
  eUnf  : ∀ {ℓ} {s f : Tm ℓ} → EndTy (unf s f)
  eUcons : ∀ {ℓ} {s : Tm ℓ} → EndTy (ucons s)
  eI64  : ∀ {ℓ} → EndTy (i64 {ℓ})
  eF32  : ∀ {ℓ} → EndTy (f32ty {ℓ})
  eTensor : ∀ {ℓ} {d s : Tm ℓ} → EndTy (tensor d s)
  eAddi : ∀ {ℓ} {x y : Tm ℓ} → EndTy (addi x y)
  eMuli : ∀ {ℓ} {x y : Tm ℓ} → EndTy (muli x y)
  eAddt : ∀ {ℓ} {t u : Tm ℓ} → EndTy (addt t u)
  eTo   : ∀ {ℓ} {t : Tm ℓ} → EndTy (toi64 t)
  ePack : ∀ {ℓ} {x y : Tm ℓ} → EndTy (packi x y)
  eWord : ∀ {ℓ} {op : WOp} {ts : List (Tm ℓ)} → EndTy (word op ts)
  eIvl  : ∀ {ℓ} → EndTy (ivl {ℓ})
  eI0   : ∀ {ℓ} → EndTy (i0 {ℓ})
  eI1   : ∀ {ℓ} → EndTy (i1 {ℓ})
  ePathP : ∀ {ℓ} {A : Tm (suc ℓ)} {a b : Tm ℓ} → EndTy (pathP A a b)
  ePlam : ∀ {ℓ} {t : Tm (suc ℓ)} → EndTy (plam t)
  ePapp : ∀ {ℓ} {p r : Tm ℓ} → EndTy (papp p r)
  eCoe  : ∀ {ℓ} {r s : Tm ℓ} {A : Tm (suc ℓ)} {e : Tm ℓ} → EndTy (coe r s A e)
  eHcom : ∀ {ℓ} {r s : Tm ℓ} {A : Tm (suc ℓ)} {x : Tm ℓ} {u0 u1 c : Tm (suc ℓ)} → EndTy (hcom r s A x u0 u1 c)
  eTrunc : ∀ {ℓ} {A : Tm ℓ} → EndTy (trunc A)
  eTinc  : ∀ {ℓ} {a : Tm ℓ} → EndTy (tinc a)
  eTsquash : ∀ {ℓ} {x y r : Tm ℓ} → EndTy (tsquash x y r)
  eTrec : ∀ {ℓ} {A B h f e : Tm ℓ} → EndTy (trec A B h f e)
  eQuot : ∀ {ℓ} {A R : Tm ℓ} → EndTy (quot A R)
  eQcls : ∀ {ℓ} {a : Tm ℓ} → EndTy (qcls a)
  eQeq  : ∀ {ℓ} {a b rel r : Tm ℓ} → EndTy (qeq a b rel r)
  eQsquash : ∀ {ℓ} {p q r : Tm ℓ} → EndTy (qsquash p q r)
  eQind : ∀ {ℓ} {A R B h f resp e : Tm ℓ} → EndTy (qind A R B h f resp e)
  ePdiscr : ∀ {ℓ} {b p : Tm ℓ} → EndTy (pdiscr b p)

peel-end : ∀ σ bound {ℓ n} {ty : Tm ℓ} {body : Tm n}
    {sp : size body < bound} {ctx : ICtx} {ws : List Wrap} →
    EndTy ty →
    peelFields σ bound ty body sp ctx ws ≡ ok (opened ws body sp ctx)
peel-end _ _ eVar = refl
peel-end _ _ eTyp = refl
peel-end _ _ eLam = refl
peel-end _ _ eApp = refl
peel-end _ _ eNat = refl
peel-end _ _ eZe = refl
peel-end _ _ eSu = refl
peel-end _ _ eUnit = refl
peel-end _ _ eOne = refl
peel-end _ _ eEmp = refl
peel-end _ _ eDty = refl
peel-end _ _ eCtor = refl
peel-end _ _ eData = refl
peel-end _ _ eNatM = refl
peel-end _ _ eEmpM = refl
peel-end _ _ eUnitM = refl
peel-end _ _ eIdt = refl
peel-end _ _ eRfl = refl
peel-end _ _ eRwt = refl
peel-end _ _ eDef = refl
peel-end _ _ eAnn = refl
peel-end _ _ eProd = refl
peel-end _ _ ePair = refl
peel-end _ _ eLetp = refl
peel-end _ _ eNu = refl
peel-end _ _ eUnf = refl
peel-end _ _ eUcons = refl
peel-end _ _ eI64 = refl
peel-end _ _ eF32 = refl
peel-end _ _ eTensor = refl
peel-end _ _ eAddi = refl
peel-end _ _ eMuli = refl
peel-end _ _ eAddt = refl
peel-end _ _ eTo = refl
peel-end _ _ ePack = refl
peel-end _ _ eWord = refl
peel-end _ _ eIvl = refl
peel-end _ _ eI0 = refl
peel-end _ _ eI1 = refl
peel-end _ _ ePathP = refl
peel-end _ _ ePlam = refl
peel-end _ _ ePapp = refl
peel-end _ _ eCoe = refl
peel-end _ _ eHcom = refl
peel-end _ _ eTrunc = refl
peel-end _ _ eTinc = refl
peel-end _ _ eTsquash = refl
peel-end _ _ eTrec = refl
peel-end _ _ eQuot = refl
peel-end _ _ eQcls = refl
peel-end _ _ eQeq = refl
peel-end _ _ eQsquash = refl
peel-end _ _ eQind = refl
peel-end _ _ ePdiscr = refl

-- A live field. The λ's own quantity is not the telescope's.
peel-live : ∀ σ bound {ℓ n} (q qLam : Qty) (A : Tm ℓ) (B : Tm (suc ℓ))
    (dom : Tm n) (body : Tm (suc n)) (sp : size (lam qLam dom body) < bound)
    (ctx : ICtx) (ws : List Wrap) (lay : Layout) →
    eqQty q erased ≡ false →
    layoutOf σ A ≡ ok lay →
    peelFields σ bound (pi q A B) (lam qLam dom body) sp ctx ws
    ≡ peelFields σ bound B body (under (size dom) (size body) sp)
        (live (fresh ctx) lay ∷ ctx) (ws ++ (wLive (fresh ctx) ∷ []))
peel-live σ bound q qLam A B dom body sp ctx ws lay eqQ eqL
  with eqQty q erased | eqQ
... | true | ()
... | false | refl with layoutOf σ A | eqL
... | ok .lay | refl = refl
... | fail _ | ()

------------------------------------------------------------------------
-- One arm. `ws` is first field first. `bt` is the body under the fields.
------------------------------------------------------------------------

data Walk (σ : Sig) : ICtx → ∀ {ℓ} → Tm ℓ → ∀ {n k} → Tower n k →
    List Wrap → ICtx → ∀ {m} → FTm m → Set where
  wTop : ∀ {ctx : ICtx} {ℓ n : ℕ} {ty : Tm ℓ} {t : FTm n} →
         EndTy ty →
         Walk σ ctx ty (top t) [] ctx t
  wGone : ∀ {ctx : ICtx} {ℓ n k : ℕ} {A : Tm ℓ} {B : Tm (suc ℓ)}
            {tw : Tower (suc n) k} {ws : List Wrap} {ctxB : ICtx} {m : ℕ}
            {bt : FTm m} →
          Walk σ (live (fresh ctx) opaqueL ∷ ctx) B tw ws ctxB bt →
          Walk σ ctx (pi erased A B) (below tw)
            (wGone (fresh ctx) ∷ ws) ctxB bt
  wLive : ∀ {ctx : ICtx} {ℓ n k : ℕ} {lay : Layout} {A : Tm ℓ} {B : Tm (suc ℓ)}
            {q : Qty} {tw : Tower (suc n) k} {ws : List Wrap} {ctxB : ICtx}
            {m : ℕ} {bt : FTm m} →
          eqQty q erased ≡ false →
          layoutOf σ A ≡ ok lay →
          Walk σ (live (fresh ctx) lay ∷ ctx) B tw ws ctxB bt →
          Walk σ ctx (pi q A B) (below tw)
            (wLive (fresh ctx) ∷ ws) ctxB bt

ok-opened : ∀ {b ℓ} {ws₁ ws₂ : List Wrap} {body : Tm ℓ}
    {sp : size body < b} {ctx : ICtx} →
    ws₁ ≡ ws₂ →
    ok (opened {b} ws₁ body sp ctx) ≡ ok (opened ws₂ body sp ctx)
ok-opened refl = refl

peel-walk : ∀ σ bound {ℓ n k m : ℕ} {ctx : ICtx} {ty : Tm ℓ}
    {tw : Tower n k} {ws : List Wrap} {ctxB : ICtx} {bt : FTm m} →
    Walk σ ctx ty tw ws ctxB bt →
    (sp : size (embTower tw) < bound) (acc : List Wrap) →
    Σ (size (emb bt) < bound) (λ spB →
      peelFields σ bound ty (embTower tw) sp ctx acc
      ≡ ok (opened (acc ++ ws) (emb bt) spB ctxB))
peel-walk σ bound {ctx = ctx} {ty = ty} (wTop {t = t} end) sp acc =
  let eq : peelFields σ bound ty (emb t) sp ctx acc
         ≡ ok (opened acc (emb t) sp ctx)
      eq = peel-end σ bound end
  in sp , subst (λ zs → peelFields σ bound ty (emb t) sp ctx acc
                      ≡ ok (opened zs (emb t) sp ctx))
           (sym (++-identityʳ acc)) eq
peel-walk σ bound {n = n} (wGone {ctx = ctx} {A = A} {B = B} {tw = tw} {ws = ws} w) sp acc =
  let dom = nat {n}
      body = embTower tw
      sp1 = under (size dom) (size body) sp
      step = peelFields-erased σ bound A B affine dom body sp ctx acc
      rec = peel-walk σ bound w sp1 (acc ++ (wGone (fresh ctx) ∷ []))
      joined = ++-assoc acc (wGone (fresh ctx) ∷ []) ws
  in proj₁ rec , trans step (trans (proj₂ rec) (ok-opened joined))
peel-walk σ bound {n = n} (wLive {ctx = ctx} {lay = lay} {A = A} {B = B} {q = q}
                    {tw = tw} {ws = ws} eqQ eqL w) sp acc =
  let dom = nat {n}
      body = embTower tw
      sp1 = under (size dom) (size body) sp
      step = peel-live σ bound q affine A B dom body sp ctx acc lay eqQ eqL
      rec = peel-walk σ bound w sp1 (acc ++ (wLive (fresh ctx) ∷ []))
      joined = ++-assoc acc (wLive (fresh ctx) ∷ []) ws
  in proj₁ rec , trans step (trans (proj₂ rec) (ok-opened joined))

------------------------------------------------------------------------
-- The live values of the taken arm, in telescope order.
------------------------------------------------------------------------

data Fill {σ} : {ctx : ICtx} → {ℓ : ℕ} → {ty : Tm ℓ} → {n k : ℕ} →
    {tw : Tower n k} → {ws : List Wrap} → {ctxB : ICtx} → {m : ℕ} →
    {bt : FTm m} → Walk σ ctx ty tw ws ctxB bt → List Val → List Fld → Set where
  fTop : ∀ {ctx : ICtx} {ℓ n : ℕ} {ty : Tm ℓ} {t : FTm n} {end : EndTy ty} →
         Fill (wTop {ctx = ctx} {ℓ = ℓ} {n = n} {ty = ty} {t = t} end) [] []
  fGone : ∀ {ctx : ICtx} {ℓ n k : ℕ} {A : Tm ℓ} {B : Tm (suc ℓ)}
            {tw : Tower (suc n) k} {ws : List Wrap} {ctxB : ICtx} {m : ℕ}
            {bt : FTm m} {lives : List Val} {fs : List Fld} →
          {w : Walk σ (live (fresh ctx) opaqueL ∷ ctx) B tw ws ctxB bt} →
          Fill w lives fs →
          Fill (wGone {ctx = ctx} {ℓ = ℓ} {n = n} {k = k} {A = A} {B = B}
                  {tw = tw} {ws = ws} {ctxB = ctxB} {m = m} {bt = bt} w)
            lives ((fresh ctx , erasedV , opaqueL , goneK) ∷ fs)
  fLive : ∀ {ctx : ICtx} {ℓ n k : ℕ} {lay : Layout} {A : Tm ℓ} {B : Tm (suc ℓ)}
            {q : Qty} {tw : Tower (suc n) k} {ws : List Wrap} {ctxB : ICtx}
            {m : ℕ} {bt : FTm m} {lives : List Val} {fs : List Fld} {v : Val} →
          {eqQ : eqQty q erased ≡ false} {eqL : layoutOf σ A ≡ ok lay}
          {w : Walk σ (live (fresh ctx) lay ∷ ctx) B tw ws ctxB bt} →
          Fill w lives fs →
          Fill (wLive {ctx = ctx} {ℓ = ℓ} {n = n} {k = k} {lay = lay} {A = A} {B = B}
                  {q = q} {tw = tw} {ws = ws} {ctxB = ctxB} {m = m} {bt = bt} eqQ eqL w)
            (v ∷ lives) ((fresh ctx , v , lay , liveK) ∷ fs)

------------------------------------------------------------------------
-- Every constructor has an arm, and `prepAll` returns those openings.
------------------------------------------------------------------------

data ArmsW (σ : Sig) (np : ℕ) (ctx : ICtx) {n}
    : List Ctor → List (ArmF n) → Set where
  aw[] : ArmsW σ np ctx [] []
  aw∷ : ∀ {ℓ k : ℕ} {rest : Tm ℓ} {c : Ctor} {cs : List Ctor}
          {tw : Tower n k} {ws : List Wrap} {ctxB : ICtx} {m : ℕ} {bt : FTm m}
          {as : List (ArmF n)} →
        dropTo np (Ctor.ctype c) ≡ ok (ℓ , rest) →
        Walk σ ctx rest tw ws ctxB bt →
        ArmsW σ np ctx cs as →
        ArmsW σ np ctx (c ∷ cs) (mkArm (Ctor.cname c) tw ∷ as)

data Shape (bound : ℕ) : List (Prep bound) → Set where
  sh[] : Shape bound []
  sh∷ : ∀ {c : String} {ws : List Wrap} {ℓ : ℕ} {body : Tm ℓ}
          {spB : size body < bound} {ctxB : ICtx} {ps : List (Prep bound)} →
        Shape bound ps →
        Shape bound (mkPrep c (opened ws body spB ctxB) ∷ ps)

prep-arms : ∀ {n} σ bound np ctx (cs : List Ctor) (as : List (ArmF n)) →
    ArmsW σ np ctx cs as →
    (sp : sumSize (armBodies as) < bound) →
    Σ (List (Prep bound)) (λ ps →
      prepAll σ bound np cs (armBodies as) sp ctx ≡ ok ps × Shape bound ps)
prep-arms σ bound np ctx [] [] aw[] sp = [] , refl , sh[]
prep-arms σ bound np ctx (c ∷ cs) (mkArm _ tw ∷ as)
    (aw∷ {ℓ = ℓ} {rest = rest} {ws = ws} {ctxB = ctxB} {bt = bt} eqD w more) sp =
  go (peel-walk σ bound w (here< (embTower tw) (armBodies as) sp) [])
     (prep-arms σ bound np ctx cs as more (rest< (embTower tw) (armBodies as) sp))
  where
  go : Σ (size (emb bt) < bound) (λ spB →
         peelFields σ bound rest (embTower tw)
           (here< (embTower tw) (armBodies as) sp) ctx []
         ≡ ok (opened ws (emb bt) spB ctxB)) →
       Σ (List (Prep bound)) (λ ps →
         prepAll σ bound np cs (armBodies as) (rest< (embTower tw) (armBodies as) sp) ctx
         ≡ ok ps × Shape bound ps) →
       Σ (List (Prep bound)) (λ ps →
         prepAll σ bound np (c ∷ cs) (embTower tw ∷ armBodies as) sp ctx ≡ ok ps
         × Shape bound ps)
  go (spB , eqP) (ps , eqT , sh) rewrite eqD | eqP | eqT =
    mkPrep (Ctor.cname c) (opened ws (emb bt) spB ctxB) ∷ ps , refl , sh∷ sh
