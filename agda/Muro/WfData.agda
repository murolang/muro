------------------------------------------------------------------------
-- What checkDatas establishes, and what it does not.
--
-- checkSig runs checkDatas and then checkDefs. checkDatas walks each
-- data declaration and each constructor type. For a constructor it
-- skips nparams leading Π binders, then demands that every remaining
-- domain passes posField and that the end is the data type applied to
-- nparams + nidxs arguments (checkTelPos, via skipCtor). posField
-- accepts a domain whose cover mentionsD is false, recorded as Pos by
-- pos-clear, and otherwise the fuelled walk. This module stores Pos
-- and does not inspect its constructor. It turns a successful run
-- into GoodSig and WfData.
--
--   CtorShape   the telescope, with Pos on every domain after the
--               parameters (index binders included: the checker does
--               not separate them from fields);
--   WfDecl      that shape for every constructor, the kind built by
--               dtyType, and FragIdxs for the declared index types;
--   WfData      one WfDecl per data declaration in the signature;
--   checkDatas-sound
--               checkSig k σ ≡ ok tt and FragSig σ give GoodSig σ and
--               WfData σ.
--
-- FragSig is a hypothesis. It is not derived from checkSig. GoodSig.frag
-- is that hypothesis. GoodSig.tel is the telescope checkDatas performs.
--
-- Not theorems of checkDatas, and not claimed here:
--
--   Distinct data, constructor, or definition names. checkSig does not
--   compare names. A duplicate is refused earlier, by the loader.
--   ⊢ of DataDecl.idxs. The checker never type-checks those types, and
--   it does not ask them to equal the constructor's index binders.
--   idxFrag records only that each index type is in the fragment, which
--   is the FragSig hypothesis. kind records that dtyType builds a
--   parameter telescope of Type and then one Π per declared index
--   type. Both hold by the shape of a DataDecl, not by a checker pass.
--   A ⊢ derivation for the constructor type, or for the smallness test
--   in checkCtorFields. checkCtorTy does run checkTy and
--   checkCtorFields, and this proof uses their success only to reach
--   checkCtorRest. The derivation those two return is Chk and TyR in
--   Muro.Soundness, which includes the miss and chk′ cases.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.WfData where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_; _+_)
open import Data.String.Base using (String)
open import Data.Nat.Properties using (+-suc; +-identityʳ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.Vec.Base using (Vec)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; cong; subst)

open import Muro.Base using (Qty; Result; ok; fail; _>>_; guard; tag)
open import Muro.Syntax
open import Muro.Subst using (closed)
open import Muro.Env
open import Muro.Spine using (Spine; dtyArgs; unspine; unspine→Spine′)
open import Muro.Frag using (FragSig; FragIdxs)
open FragSig using (datas)
open import Muro.Pos using (Pos; posField-sound)
open import Muro.Check
  using ( apps; isDType; posField; checkTelPos; skipCtor; checkCtorRest; checkCtorTy
        ; checkCtors; checkData; checkDatasGo; checkDatas; checkDefs; checkSig
        ; emptyRec; checkTy; checkCtorFields; ≡ᵇ-≡ )
open import Muro.Soundness.Views using (Tel; tel-pi; tel-end; GoodSig)
open GoodSig using (frag; tel)

false≢true : false ≡ true → ⊥
false≢true ()

fail≢ok : ∀ {A : Set} {e} {x : A} → fail e ≡ ok x → ⊥
fail≢ok ()

-- The two sides of _>>_ are explicit. A case split on a neutral
-- result does not reduce, and projecting it does not unify.
>>-left : ∀ {A B : Set} (r : Result A) (r′ : Result B) {x}
  → (r >> r′) ≡ ok x → ∃ λ y → r ≡ ok y
>>-left r r′ eq with r
... | ok y = y , refl
... | fail _ = ⊥-elim (fail≢ok eq)

>>-right : ∀ {A B : Set} (r : Result A) (r′ : Result B) {x}
  → (r >> r′) ≡ ok x → r′ ≡ ok x
>>-right r r′ eq with r
... | ok _ = eq
... | fail _ = ⊥-elim (fail≢ok eq)

tag-ok : ∀ {A : Set} (s : String) (r : Result A) {x}
  → tag s r ≡ ok x → r ≡ ok x
tag-ok s r eq with r
... | ok _ = eq
... | fail _ = ⊥-elim (fail≢ok eq)

ok-⊤ : (r : Result ⊤) (y : ⊤) → r ≡ ok y → r ≡ ok tt
ok-⊤ r tt eq with r
... | ok tt = eq
... | fail _ = ⊥-elim (fail≢ok eq)

------------------------------------------------------------------------
-- The kind of a data type, by the shape of dtyType. Every List Qty is
-- a parameter telescope of Type. Each declared index type is one more
-- Π. Nothing here is a typing derivation.
------------------------------------------------------------------------

data KindTel {n} : List Qty → List (Qty × Tm 0) → Tm n → Set where
  kt-typ : KindTel [] [] typ
  kt-par : ∀ {q qs ixs B} → KindTel qs ixs B → KindTel (q ∷ qs) ixs (pi q typ B)
  kt-idx : ∀ {q T ixs B}
    → KindTel [] ixs B
    → KindTel [] ((q , T) ∷ ixs) (pi q (closed T) B)

kindTel : ∀ {n} qs ixs → KindTel {n} qs ixs (dtyType qs ixs)
kindTel [] [] = kt-typ
kindTel (q ∷ qs) ixs = kt-par (kindTel qs ixs)
kindTel [] ((_ , _) ∷ ixs) = kt-idx (kindTel [] ixs)

------------------------------------------------------------------------
-- One constructor type: skip c parameter binders, then a positive
-- telescope ending at this data type.
------------------------------------------------------------------------

data CtorShape (k : ℕ) (σ : Sig) (i np ni : ℕ) {n} : ℕ → Tm n → Set where
  cs-skip : ∀ {c q A B}
    → CtorShape k σ i np ni c B
    → CtorShape k σ i np ni (suc c) (pi q A B)
  cs-pi : ∀ {q A B}
    → Pos k σ i [] A
    → CtorShape k σ i np ni zero B
    → CtorShape k σ i np ni zero (pi q A B)
  cs-end : ∀ {as e}
    → Spine (dty i) as e
    → length as ≡ np + ni
    → CtorShape k σ i np ni zero e

shapeTel : ∀ {k σ i np ni n c} {t : Tm n}
  → CtorShape k σ i np ni c t → Tel i (np + ni) t
shapeTel (cs-skip s) = tel-pi (shapeTel s)
shapeTel (cs-pi _ s) = tel-pi (shapeTel s)
shapeTel (cs-end sp len) = tel-end sp len

data WfCtors (k : ℕ) (σ : Sig) (i np ni : ℕ) : List Ctor → Set where
  wc-[] : WfCtors k σ i np ni []
  wc-∷  : ∀ {c cs}
    → CtorShape k σ i np ni np (Ctor.ctype c)
    → WfCtors k σ i np ni cs
    → WfCtors k σ i np ni (c ∷ cs)

record WfDecl (k : ℕ) (σ : Sig) (i : ℕ) (d : DataDecl) : Set where
  constructor wfDecl
  field
    kind    : KindTel {0} (DataDecl.pqtys d) (DataDecl.idxs d)
                (dtyType {0} (DataDecl.pqtys d) (DataDecl.idxs d))
    idxFrag : FragIdxs (DataDecl.idxs d)
    ctors   : WfCtors k σ i (nparams d) (nidxs d) (DataDecl.ctors d)

record WfData (σ : Sig) : Set where
  constructor wfData
  field
    fuel : ℕ
    decl : ∀ i d → lookupData σ i ≡ ok d → WfDecl fuel σ i d

ctorAt : ∀ {k σ i np ni cs j c}
  → WfCtors k σ i np ni cs → lookupList cs j ≡ ok c
  → CtorShape k σ i np ni np (Ctor.ctype c)
ctorAt {j = zero} (wc-∷ w _) refl = w
ctorAt {j = suc _} (wc-∷ _ ws) eq = ctorAt ws eq
ctorAt wc-[] ()

------------------------------------------------------------------------
-- isDType and the length guard are a dty spine of the right arity.
------------------------------------------------------------------------

isDType-just : ∀ {n} i (t : Tm n) {j as}
  → dtyArgs t ≡ just (j , as) → isDType i t ≡ (i ≡ᵇ j)
isDType-just i t eq with dtyArgs t
isDType-just _ _ refl | just _ = refl
isDType-just _ _ ()   | nothing

isDType-none : ∀ {n} i (t : Tm n)
  → dtyArgs t ≡ nothing → isDType i t ≡ false
isDType-none i t eq with dtyArgs t
isDType-none _ _ refl | nothing = refl
isDType-none _ _ ()   | just _

module _ (k : ℕ) (σ : Sig) where

  shape-end : ∀ {n} i np ni {t : Tm n}
    → isDType i t ≡ true
    → (length (proj₂ (apps t)) ≡ᵇ (np + ni)) ≡ true
    → CtorShape k σ i np ni zero t
  -- unspine is what isDType and the length guard read. The with
  -- puts that spine in their types: a dty head is (i ≡ᵇ j) and a
  -- real spine, and every other head is false.
  shape-end i np ni {t} dt len with unspine t in ueq
  ... | (dty j , as) =
    cs-end (subst (λ z → Spine (dty z) as t) (sym (≡ᵇ-≡ i j dt))
                  (unspine→Spine′ ueq))
           (≡ᵇ-≡ (length as) (np + ni) len)
  ... | (var _ , _) = ⊥-elim (false≢true dt)
  ... | (typ , _) = ⊥-elim (false≢true dt)
  ... | (pi _ _ _ , _) = ⊥-elim (false≢true dt)
  ... | (lam _ _ _ , _) = ⊥-elim (false≢true dt)
  ... | (app _ _ , _) = ⊥-elim (false≢true dt)
  ... | (nat , _) = ⊥-elim (false≢true dt)
  ... | (ze , _) = ⊥-elim (false≢true dt)
  ... | (su _ , _) = ⊥-elim (false≢true dt)
  ... | (unit , _) = ⊥-elim (false≢true dt)
  ... | (one , _) = ⊥-elim (false≢true dt)
  ... | (empty , _) = ⊥-elim (false≢true dt)
  ... | (ctor _ _ , _) = ⊥-elim (false≢true dt)
  ... | (mData _ _ _ _ , _) = ⊥-elim (false≢true dt)
  ... | (mNat _ _ _ _ , _) = ⊥-elim (false≢true dt)
  ... | (mEmp _ _ , _) = ⊥-elim (false≢true dt)
  ... | (mUnit _ _ _ , _) = ⊥-elim (false≢true dt)
  ... | (idt _ _ _ , _) = ⊥-elim (false≢true dt)
  ... | (rfl , _) = ⊥-elim (false≢true dt)
  ... | (rwt _ _ _ , _) = ⊥-elim (false≢true dt)
  ... | (def _ , _) = ⊥-elim (false≢true dt)
  ... | (ann _ _ , _) = ⊥-elim (false≢true dt)
  ... | (prod _ _ , _) = ⊥-elim (false≢true dt)
  ... | (pair _ _ , _) = ⊥-elim (false≢true dt)
  ... | (letp _ _ , _) = ⊥-elim (false≢true dt)
  ... | (nu _ , _) = ⊥-elim (false≢true dt)
  ... | (unf _ _ , _) = ⊥-elim (false≢true dt)
  ... | (ucons _ , _) = ⊥-elim (false≢true dt)
  ... | (i64 , _) = ⊥-elim (false≢true dt)
  ... | (f32ty , _) = ⊥-elim (false≢true dt)
  ... | (tensor _ _ , _) = ⊥-elim (false≢true dt)
  ... | (addi _ _ , _) = ⊥-elim (false≢true dt)
  ... | (muli _ _ , _) = ⊥-elim (false≢true dt)
  ... | (addt _ _ , _) = ⊥-elim (false≢true dt)
  ... | (toi64 _ , _) = ⊥-elim (false≢true dt)
  ... | (packi _ _ , _) = ⊥-elim (false≢true dt)
  ... | (word _ _ , _) = ⊥-elim (false≢true dt)
  ... | (f32 _ _ , _) = ⊥-elim (false≢true dt)
  ... | (ivl , _) = ⊥-elim (false≢true dt)
  ... | (i0 , _) = ⊥-elim (false≢true dt)
  ... | (i1 , _) = ⊥-elim (false≢true dt)
  ... | (pathP _ _ _ , _) = ⊥-elim (false≢true dt)
  ... | (plam _ , _) = ⊥-elim (false≢true dt)
  ... | (papp _ _ , _) = ⊥-elim (false≢true dt)
  ... | (coe _ _ _ _ , _) = ⊥-elim (false≢true dt)
  ... | (hcom _ _ _ _ _ _ _ , _) = ⊥-elim (false≢true dt)

  -- checkTelPos on a non-Π is the two guards. Case on each boolean:
  -- a false guard is fail, and fail is not ok.
  telEnd : ∀ {n} i np ni (t : Tm n)
    → (guard "constructor does not target the data type" (isDType i t) >>
       guard "constructor target has the wrong number of arguments"
         (length (proj₂ (apps t)) ≡ᵇ (np + ni))) ≡ ok tt
    → CtorShape k σ i np ni zero t
  telEnd i np ni t eq with isDType i t in dt
  ... | false = ⊥-elim (fail≢ok eq)
  ... | true with (length (proj₂ (apps t)) ≡ᵇ (np + ni)) in lq
  ...   | false = ⊥-elim (fail≢ok eq)
  ...   | true  = shape-end i np ni dt lq

  mutual
    telPos : ∀ {n} i np ni (t : Tm n)
      → checkTelPos k σ i np ni t ≡ ok tt
      → CtorShape k σ i np ni zero t

    -- The positivity bit is an argument, so the guard reduces when
    -- the bit is true or false. checkTelPos on a Π is that guard.
    pi-sound : ∀ {n} i np ni q (A : Tm n) (B : Tm (suc n)) b
      → posField k σ i [] A ≡ b
      → (guard "constructor is not strictly positive" b >>
         checkTelPos k σ i np ni B) ≡ ok tt
      → CtorShape k σ i np ni zero (pi q A B)
    pi-sound i np ni _ A B true peq eq =
      cs-pi (posField-sound k σ i [] A peq) (telPos i np ni B eq)
    pi-sound _ _ _ _ _ _ false _ eq = ⊥-elim (fail≢ok eq)

    telPos i np ni (pi q A B) eq =
      pi-sound i np ni q A B (posField k σ i [] A) refl eq
    telPos i np ni (var _) eq = telEnd i np ni (var _) eq
    telPos i np ni typ eq = telEnd i np ni typ eq
    telPos i np ni (lam q A t) eq = telEnd i np ni (lam q A t) eq
    telPos i np ni (app f a) eq = telEnd i np ni (app f a) eq
    telPos i np ni nat eq = telEnd i np ni nat eq
    telPos i np ni ze eq = telEnd i np ni ze eq
    telPos i np ni (su t) eq = telEnd i np ni (su t) eq
    telPos i np ni unit eq = telEnd i np ni unit eq
    telPos i np ni one eq = telEnd i np ni one eq
    telPos i np ni empty eq = telEnd i np ni empty eq
    telPos i np ni (dty j) eq = telEnd i np ni (dty j) eq
    telPos i np ni (ctor a b) eq = telEnd i np ni (ctor a b) eq
    telPos i np ni (mData e P ar bs) eq = telEnd i np ni (mData e P ar bs) eq
    telPos i np ni (mNat e P z s) eq = telEnd i np ni (mNat e P z s) eq
    telPos i np ni (mEmp e P) eq = telEnd i np ni (mEmp e P) eq
    telPos i np ni (mUnit e P u) eq = telEnd i np ni (mUnit e P u) eq
    telPos i np ni (idt A a b) eq = telEnd i np ni (idt A a b) eq
    telPos i np ni rfl eq = telEnd i np ni rfl eq
    telPos i np ni (rwt e P t) eq = telEnd i np ni (rwt e P t) eq
    telPos i np ni (def j) eq = telEnd i np ni (def j) eq
    telPos i np ni (ann e A) eq = telEnd i np ni (ann e A) eq
    telPos i np ni (prod A B) eq = telEnd i np ni (prod A B) eq
    telPos i np ni (pair a b) eq = telEnd i np ni (pair a b) eq
    telPos i np ni (letp e t) eq = telEnd i np ni (letp e t) eq
    telPos i np ni (nu F) eq = telEnd i np ni (nu F) eq
    telPos i np ni (unf s f) eq = telEnd i np ni (unf s f) eq
    telPos i np ni (ucons s) eq = telEnd i np ni (ucons s) eq
    telPos i np ni i64 eq = telEnd i np ni i64 eq
    telPos i np ni f32ty eq = telEnd i np ni f32ty eq
    telPos i np ni (tensor d s) eq = telEnd i np ni (tensor d s) eq
    telPos i np ni (addi a b) eq = telEnd i np ni (addi a b) eq
    telPos i np ni (muli a b) eq = telEnd i np ni (muli a b) eq
    telPos i np ni (addt t u) eq = telEnd i np ni (addt t u) eq
    telPos i np ni (toi64 t) eq = telEnd i np ni (toi64 t) eq
    telPos i np ni (packi a b) eq = telEnd i np ni (packi a b) eq
    telPos i np ni (word op ts) eq = telEnd i np ni (word op ts) eq
    telPos i np ni (f32 op ts) eq = telEnd i np ni (f32 op ts) eq
    telPos i np ni ivl eq = telEnd i np ni ivl eq
    telPos i np ni i0 eq = telEnd i np ni i0 eq
    telPos i np ni i1 eq = telEnd i np ni i1 eq
    telPos i np ni (pathP A a b) eq = telEnd i np ni (pathP A a b) eq
    telPos i np ni (plam t) eq = telEnd i np ni (plam t) eq
    telPos i np ni (papp p r) eq = telEnd i np ni (papp p r) eq
    telPos i np ni (coe r s A e) eq = telEnd i np ni (coe r s A e) eq
    telPos i np ni (hcom r s A x u0 u1 c) eq = telEnd i np ni (hcom r s A x u0 u1 c) eq

    skip-sound : ∀ {n} i np ni c (t : Tm n)
      → skipCtor k σ i np ni c t ≡ ok tt
      → CtorShape k σ i np ni c t
    skip-sound i np ni (suc c) (pi _ _ B) eq = cs-skip (skip-sound i np ni c B eq)
    skip-sound _ _ _ (suc _) (var _) ()
    skip-sound _ _ _ (suc _) typ ()
    skip-sound _ _ _ (suc _) (lam _ _ _) ()
    skip-sound _ _ _ (suc _) (app _ _) ()
    skip-sound _ _ _ (suc _) nat ()
    skip-sound _ _ _ (suc _) ze ()
    skip-sound _ _ _ (suc _) (su _) ()
    skip-sound _ _ _ (suc _) unit ()
    skip-sound _ _ _ (suc _) one ()
    skip-sound _ _ _ (suc _) empty ()
    skip-sound _ _ _ (suc _) (dty _) ()
    skip-sound _ _ _ (suc _) (ctor _ _) ()
    skip-sound _ _ _ (suc _) (mData _ _ _ _) ()
    skip-sound _ _ _ (suc _) (mNat _ _ _ _) ()
    skip-sound _ _ _ (suc _) (mEmp _ _) ()
    skip-sound _ _ _ (suc _) (mUnit _ _ _) ()
    skip-sound _ _ _ (suc _) (idt _ _ _) ()
    skip-sound _ _ _ (suc _) rfl ()
    skip-sound _ _ _ (suc _) (rwt _ _ _) ()
    skip-sound _ _ _ (suc _) (def _) ()
    skip-sound _ _ _ (suc _) (ann _ _) ()
    skip-sound _ _ _ (suc _) (prod _ _) ()
    skip-sound _ _ _ (suc _) (pair _ _) ()
    skip-sound _ _ _ (suc _) (letp _ _) ()
    skip-sound _ _ _ (suc _) (nu _) ()
    skip-sound _ _ _ (suc _) (unf _ _) ()
    skip-sound _ _ _ (suc _) (ucons _) ()
    skip-sound _ _ _ (suc _) i64 ()
    skip-sound _ _ _ (suc _) f32ty ()
    skip-sound _ _ _ (suc _) (tensor _ _) ()
    skip-sound _ _ _ (suc _) (addi _ _) ()
    skip-sound _ _ _ (suc _) (muli _ _) ()
    skip-sound _ _ _ (suc _) (addt _ _) ()
    skip-sound _ _ _ (suc _) (toi64 _) ()
    skip-sound _ _ _ (suc _) (packi _ _) ()
    skip-sound _ _ _ (suc _) (word _ _) ()
    skip-sound _ _ _ (suc _) (f32 _ _) ()
    skip-sound _ _ _ (suc _) ivl ()
    skip-sound _ _ _ (suc _) i0 ()
    skip-sound _ _ _ (suc _) i1 ()
    skip-sound _ _ _ (suc _) (pathP _ _ _) ()
    skip-sound _ _ _ (suc _) (plam _) ()
    skip-sound _ _ _ (suc _) (papp _ _) ()
    skip-sound _ _ _ (suc _) (coe _ _ _ _) ()
    skip-sound _ _ _ (suc _) (hcom _ _ _ _ _ _ _) ()
    skip-sound _ _ _ (suc _) (trunc _) ()
    skip-sound _ _ _ (suc _) (tinc _) ()
    skip-sound _ _ _ (suc _) (tsquash _ _ _) ()
    skip-sound _ _ _ (suc _) (trec _ _ _ _ _) ()
    skip-sound _ _ _ (suc _) (quot _ _) ()
    skip-sound _ _ _ (suc _) (qcls _) ()
    skip-sound _ _ _ (suc _) (qeq _ _ _ _) ()
    skip-sound _ _ _ (suc _) (qsquash _ _ _) ()
    skip-sound _ _ _ (suc _) (qind _ _ _ _ _ _ _) ()
    skip-sound _ _ _ (suc _) (pdiscr _ _) ()
    skip-sound i np ni zero t eq = telPos i np ni t eq

  ctor-rest : ∀ i np ni (t : Tm 0)
    → checkCtorTy k σ i np ni t ≡ ok tt
    → CtorShape k σ i np ni np t
  ctor-rest i np ni t eq =
    skip-sound i np ni np t
      (>>-right (checkTy k σ emptyRec Vec.[] t >>
                 checkCtorFields k σ emptyRec Vec.[] np t)
                (checkCtorRest k σ i np ni t)
                eq)

  ctors-sound : ∀ i np ni cs
    → checkCtors k σ i np ni cs ≡ ok tt
    → WfCtors k σ i np ni cs
  ctors-sound i np ni [] _ = wc-[]
  ctors-sound i np ni (c ∷ cs) eq =
    let ty  = checkCtorTy k σ i np ni (Ctor.ctype c)
        rest = checkCtors k σ i np ni cs
        tagged = tag (Ctor.cname c) ty
        y , pr = >>-left tagged rest eq
    in wc-∷ (ctor-rest i np ni (Ctor.ctype c)
              (ok-⊤ ty y (tag-ok (Ctor.cname c) ty pr)))
            (ctors-sound i np ni cs (>>-right tagged rest eq))

  data-ctors : ∀ i d → checkData k σ i d ≡ ok tt
    → WfCtors k σ i (nparams d) (nidxs d) (DataDecl.ctors d)
  data-ctors i d eq =
    ctors-sound i (nparams d) (nidxs d) (DataDecl.ctors d)
      (tag-ok (DataDecl.dname d)
              (checkCtors k σ i (nparams d) (nidxs d) (DataDecl.ctors d))
              eq)

  go-sound : ∀ i ds → checkDatasGo k σ i ds ≡ ok tt
    → ∀ j d → lookupList ds j ≡ ok d
    → WfCtors k σ (i + j) (nparams d) (nidxs d) (DataDecl.ctors d)
  go-sound i [] _ j d ()
  -- i + zero does not reduce to i. +-identityʳ is that equation.
  go-sound i (x ∷ ds) eq zero d refl =
    let y , pr = >>-left (checkData k σ i x) (checkDatasGo k σ (suc i) ds) eq
    in subst (λ n → WfCtors k σ n (nparams d) (nidxs d) (DataDecl.ctors d))
         (sym (+-identityʳ i))
         (data-ctors i d (ok-⊤ (checkData k σ i x) y pr))
  go-sound i (x ∷ ds) eq (suc j) d leq =
    subst (λ n → WfCtors k σ n (nparams d) (nidxs d) (DataDecl.ctors d))
      (sym (+-suc i j))
      (go-sound (suc i) ds
        (>>-right (checkData k σ i x) (checkDatasGo k σ (suc i) ds) eq)
        j d leq)

  pack : ∀ i d → lookupData σ i ≡ ok d → FragSig σ
    → WfCtors k σ i (nparams d) (nidxs d) (DataDecl.ctors d)
    → WfDecl k σ i d
  pack i d leq fs cs = wfDecl
    (kindTel {0} (DataDecl.pqtys d) (DataDecl.idxs d))
    (proj₁ (datas fs i d leq))
    cs

  checked : checkDatas k σ ≡ ok tt → FragSig σ → WfData σ
  checked eq fs = wfData k λ i d leq →
    pack i d leq fs (go-sound 0 (Sig.datas σ) eq i d leq)

-- Acceptance of the signature, plus the fragment, is GoodSig and WfData.
-- The fragment is not proved. The telescope is.
checkDatas-sound : ∀ k σ → checkSig k σ ≡ ok tt → FragSig σ → GoodSig σ × WfData σ
checkDatas-sound k σ eq fs =
  let y , pr = >>-left (checkDatas k σ) (checkDefs k σ 0 (Sig.defs σ)) eq
      W = checked k σ (ok-⊤ (checkDatas k σ) y pr) fs
  in good W , W
  where
    good : WfData σ → GoodSig σ
    frag (good _) = fs
    tel (good W) i d leq j c ceq =
      shapeTel (ctorAt (WfDecl.ctors (WfData.decl W i d leq)) ceq)
