------------------------------------------------------------------------
-- Well-founded descent for mutual components and earlier-index calls.
--
-- Milestone T2 of #420:
--
-- 1. Lifts NoEarlier from Muro.Descent.checkRecGo-small. checkRecGo-descend
--    turns the full leaf of checkRecGo (including an unchanged recOk
--    argument passed to a callee strictly earlier in the signature) into
--    DescHead and DescArg. blockCallsA lifts that certificate across any
--    At walk with RecSt.coind clear, without NoEarlier.
--
-- 2. Proves mutual strongly connected component descent for Check's
--    existing component, sharedArgs, findPos, allOk, posOf, and defRec.
--    reaches-trans proves reachability is transitive, so every member j
--    of component σ i has component σ j ≡ component σ i (component-eq)
--    and shares the same block and position map at defRec. accepted-block,
--    accepted-component, and accepted-component-frag produce DefDescends
--    and BlockCallsA for every member of an accepted block whose bodies
--    are in InWalk (and SharedPosCert for non-erased argument positions
--    selected by findPos on sharedArgs).
--
-- 3. Proves that accepted descent implies a well-founded inter-definition
--    call relation, for both a mutual block and a single definition.
--    CallNode pairs a definition index with its descended-on argument,
--    and callMeasure computes (tmSize arg , callee), matching the
--    lexicographic (size of the argument, index of the definition) order
--    of Check.RecSt. BlockCall extracts the call edges of the block's At
--    walks by constructor decomposition on mNat and mData scrutinees,
--    with no size premise in the relation. Under leadLams on each member
--    (so leading λs step nextArg to the member's recursive parameter,
--    matching Check's specification of lamRec; nonLeadLam-loops shows
--    why leadLams is required), blockCall-lex< proves every call step
--    lowers callMeasure in Lex<, lex-acc proves Acc Lex< for every pair,
--    and blockCall-acc / blockCall-wf (with accepted-component-wf,
--    accepted-component-frag-wf, accepted-single-wf, and
--    accepted-single-frag-wf) prove Acc and WellFounded.
--
-- This is syntactic call-graph well-foundedness, not evaluation
-- termination, not normalisation, and not Empty-evid. Tying component =
-- [self] and descent into checkSig-sound stays milestone T3.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.DescentWF where

open import Data.Bool.Base
  using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List.Base as List using (List; []; _∷_; _++_; length; map)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base
  using (ℕ; zero; suc; _≡ᵇ_; _<ᵇ_; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Induction using (<-wellFounded; Acc; acc)
open import Data.Product.Base using (_×_; _,_; ∃; Σ; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Vec.Base as Vec using (Vec; []; _∷_; lookup)
open import Induction.WellFounded using (WellFounded)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; cong; subst)

open import Muro.Base
open import Muro.Syntax
open import Muro.Subst
open import Muro.Env using (mkDef; mkCtor; mkData; mkSig)
open import Muro.Spine using (sp-[])
open import Muro.Frag
open import Muro.Check
open import Muro.Convert
  using (_⊢[_]_⟶_; _⊢[_]_⟶*_; ⟶*-refl; ⟶*-step)
  renaming (δ to ⟶-δ; β to ⟶-β; app-f to ⟶-app-f; ιs to ⟶-ιs)
open import Muro.Soundness.Views using (GoodSig; tel-pi; tel-end)
open import Muro.Descent
open import Muro.DescentAccept

------------------------------------------------------------------------
-- Small boolean, equality, and arithmetic helpers.
------------------------------------------------------------------------

private
  cong₂ : ∀ {A B C : Set} (f : A → B → C) {x₁ x₂ y₁ y₂}
        → x₁ ≡ x₂ → y₁ ≡ y₂ → f x₁ y₁ ≡ f x₂ y₂
  cong₂ _ refl refl = refl

just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
just-inj refl = refl

∨-trueˡ : ∀ a b → a ≡ true → (a ∨ b) ≡ true
∨-trueˡ .true _ refl = refl

∨-trueʳ : ∀ a b → b ≡ true → (a ∨ b) ≡ true
∨-trueʳ false .true refl = refl
∨-trueʳ true  .true refl = refl

∨-elim : ∀ {a b} → (a ∨ b) ≡ true → (a ≡ true) ⊎ (b ≡ true)
∨-elim {true}  {_}    _  = inj₁ refl
∨-elim {false} {true} _  = inj₂ refl
∨-elim {false} {false} ()

∨-false-elim : ∀ {a b} → (a ∨ b) ≡ false → (a ≡ false) × (b ≡ false)
∨-false-elim {false} {false} _ = refl , refl
∨-false-elim {false} {true}  ()
∨-false-elim {true}  {_}     ()

∨-false₃ : ∀ a b c → (a ∨ b ∨ c) ≡ false → (a ≡ false) × (b ≡ false) × (c ≡ false)
∨-false₃ false false false _ = refl , refl , refl
∨-false₃ false false true  ()
∨-false₃ false true  _     ()
∨-false₃ true  _     _     ()

∨-false₄ : ∀ a b c d → (a ∨ b ∨ c ∨ d) ≡ false → (a ≡ false) × (b ≡ false) × (c ≡ false) × (d ≡ false)
∨-false₄ false false false false _ = refl , refl , refl , refl
∨-false₄ false false false true  ()
∨-false₄ false false true  _     ()
∨-false₄ false true  _     _     ()
∨-false₄ true  _     _     _     ()

∧-elim : ∀ {a b} → (a ∧ b) ≡ true → (a ≡ true) × (b ≡ true)
∧-elim {true}  {true}  _ = refl , refl
∧-elim {true}  {false} ()
∧-elim {false} {_}     ()

∧-intro : ∀ {a b} → a ≡ true → b ≡ true → (a ∧ b) ≡ true
∧-intro refl refl = refl

∧-not-true : ∀ a b → (a ∧ not b) ≡ true → (a ≡ true) × (b ≡ false)
∧-not-true true  false _ = refl , refl
∧-not-true true  true  ()
∧-not-true false _     ()

not-true⇒false : ∀ b → not b ≡ true → b ≡ false
not-true⇒false false _ = refl
not-true⇒false true  ()

≡ᵇ-sym : ∀ i j → (i ≡ᵇ j) ≡ (j ≡ᵇ i)
≡ᵇ-sym zero    zero    = refl
≡ᵇ-sym zero    (suc _) = refl
≡ᵇ-sym (suc _) zero    = refl
≡ᵇ-sym (suc i) (suc j) = ≡ᵇ-sym i j

≡⇒≡ᵇ : ∀ {i j} → i ≡ j → (i ≡ᵇ j) ≡ true
≡⇒≡ᵇ {i} refl = ≡ᵇ-refl i

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n       _         = z≤n
≤-trans (s≤s ab)  (s≤s bc)  = s≤s (≤-trans ab bc)

≤-suc : ∀ {a b} → a ≤ b → a ≤ suc b
≤-suc z≤n      = z≤n
≤-suc (s≤s le) = s≤s (≤-suc le)

<-≤-trans : ∀ {a b c} → a < b → b ≤ c → a < c
<-≤-trans = ≤-trans

<-trans : ∀ {a b c} → a < b → b < c → a < c
<-trans ab bc = ≤-trans (≤-suc ab) (≤-trans (s≤s (≤-refl _)) bc)

m≤m+n : ∀ m n → m ≤ m + n
m≤m+n zero    _ = z≤n
m≤m+n (suc m) n = s≤s (m≤m+n m n)

m≤n+m : ∀ n m → m ≤ n + m
m≤n+m zero    m = ≤-refl m
m≤n+m (suc n) m = ≤-suc (m≤n+m n m)

<ᵇ⇒< : ∀ i s → (i <ᵇ s) ≡ true → i < s
<ᵇ⇒< zero    zero    ()
<ᵇ⇒< zero    (suc _) _  = s≤s z≤n
<ᵇ⇒< (suc _) zero    ()
<ᵇ⇒< (suc i) (suc s) eq = s≤s (<ᵇ⇒< i s eq)

<⇒<ᵇ : ∀ i s → i < s → (i <ᵇ s) ≡ true
<⇒<ᵇ zero    (suc _) (s≤s _)  = refl
<⇒<ᵇ (suc i) (suc s) (s≤s lt) = <⇒<ᵇ i s lt

------------------------------------------------------------------------
-- 1. Lifting NoEarlier: full descent leaf and mutual walk certificate.
------------------------------------------------------------------------

earlier-< : ∀ ms i → earlier ms i ≡ true → ∃ λ s → ms ≡ just s × i < s
earlier-< (just s) i eq = s , refl , <ᵇ⇒< i s eq
earlier-< nothing  _ ()

argVar-ix : ∀ {n} (rs : RecSt n) (a : Tm n)
  → isArgVar rs a ≡ true
  → ∃ λ (x : Fin n) →
      a ≡ var x
      × lookup (RecSt.recOk rs) x ≡ true
      × lookup (RecSt.smaller rs) x ≡ false
argVar-ix rs (var x) eq =
  let okEq , smEq = ∧-not-true (lookup (RecSt.recOk rs) x) (lookup (RecSt.smaller rs) x) eq
  in x , refl , okEq , smEq
argVar-ix rs typ ()
argVar-ix rs (pi _ _ _) ()
argVar-ix rs (lam _ _ _) ()
argVar-ix rs (app _ _) ()
argVar-ix rs nat ()
argVar-ix rs ze ()
argVar-ix rs (su _) ()
argVar-ix rs unit ()
argVar-ix rs one ()
argVar-ix rs empty ()
argVar-ix rs (dty _) ()
argVar-ix rs (ctor _ _) ()
argVar-ix rs (mData _ _ _ _) ()
argVar-ix rs (mNat _ _ _ _) ()
argVar-ix rs (mEmp _ _) ()
argVar-ix rs (mUnit _ _ _) ()
argVar-ix rs (idt _ _ _) ()
argVar-ix rs rfl ()
argVar-ix rs (rwt _ _ _) ()
argVar-ix rs (def _) ()
argVar-ix rs (ann _ _) ()
argVar-ix rs (prod _ _) ()
argVar-ix rs (pair _ _) ()
argVar-ix rs (letp _ _) ()
argVar-ix rs (nu _) ()
argVar-ix rs (unf _ _) ()
argVar-ix rs (ucons _) ()
argVar-ix rs i64 ()
argVar-ix rs f32ty ()
argVar-ix rs (tensor _ _) ()
argVar-ix rs (addi _ _) ()
argVar-ix rs (muli _ _) ()
argVar-ix rs (addt _ _) ()
argVar-ix rs (toi64 _) ()
argVar-ix rs (packi _ _) ()
argVar-ix rs (word _ _) ()
argVar-ix rs (f32 _ _) ()
argVar-ix rs ivl ()
argVar-ix rs i0 ()
argVar-ix rs i1 ()
argVar-ix rs (pathP _ _ _) ()
argVar-ix rs (plam _) ()
argVar-ix rs (papp _ _) ()
argVar-ix rs (coe _ _ _ _) ()
argVar-ix rs (hcom _ _ _ _ _ _ _) ()
argVar-ix rs (trunc _) ()
argVar-ix rs (tinc _) ()
argVar-ix rs (tsquash _ _ _) ()
argVar-ix rs (trec _ _ _ _ _) ()

-- Accepted argument at the callee's recursive position, with NoEarlier
-- lifted: either a smaller variable, or the caller's own unchanged
-- recursive argument passed to a strictly earlier definition index.
data DescArg {n} (rs : RecSt n) (i : ℕ) : Tm n → Set where
  da-small : ∀ (x : Fin n)
           → lookup (RecSt.smaller rs) x ≡ true
           → DescArg rs i (var x)
  da-early : ∀ (x : Fin n) (s : ℕ)
           → lookup (RecSt.recOk rs) x ≡ true
           → lookup (RecSt.smaller rs) x ≡ false
           → RecSt.self rs ≡ just s
           → i < s
           → DescArg rs i (var x)

data DescHead {n} (rs : RecSt n) : Tm n × List (Tm n) → Set where
  dh-out  : ∀ {i as} → elemℕ i (RecSt.block rs) ≡ false
          → DescHead rs (def i , as)
  dh-in   : ∀ {i as a p}
          → elemℕ i (RecSt.block rs) ≡ true
          → posOf (RecSt.block rs) (RecSt.poss rs) i ≡ just p
          → lookupList as p ≡ ok a
          → DescArg rs i a
          → DescHead rs (def i , as)
  dh-ndef : ∀ {h as} → def? h ≡ nothing → DescHead rs (h , as)

passes-descArg : ∀ {n} (rs : RecSt n) i (a : Tm n)
  → Passes rs i a
  → DescArg rs i a
passes-descArg rs i a (ps-small sm) =
  let x , aEq , smEq = smaller-ix rs a sm
  in subst (DescArg rs i) (sym aEq) (da-small x smEq)
passes-descArg rs i a (ps-early ar er) =
  let x , aEq , okEq , smEq = argVar-ix rs a ar
      s , sEq , lt          = earlier-< (RecSt.self rs) i er
  in subst (DescArg rs i) (sym aEq) (da-early x s okEq smEq sEq lt)

head-descend : ∀ {n} (rs : RecSt n) sp
  → HeadOk rs sp
  → DescHead rs sp
head-descend rs (def _ , _) (hk-out out) = dh-out out
head-descend rs (def i , _) (hk-in bel pq lq ps) =
  dh-in bel pq lq (passes-descArg rs i _ ps)
head-descend rs (_ , _) (hk-ndef nd) = dh-ndef nd

-- Full mutual descent leaf certificate for checkRecGo, with NoEarlier
-- lifted. Fuel does not appear.
checkRecGo-descend : ∀ {n} (rs : RecSt n) (t : Tm n)
  → checkRecGo rs t ≡ ok tt
  → DescHead rs (apps t)
checkRecGo-descend rs t eq = head-descend rs (apps t) (checkRecGo-sound rs t eq)

descArg⇒Passes : ∀ {n} {rs : RecSt n} {i} {a : Tm n}
  → DescArg rs i a → Passes rs i a
descArg⇒Passes (da-small _ smEq) = ps-small smEq
descArg⇒Passes {rs = rs} {i = i} (da-early x s okEq smEq selfEq lt) =
  ps-early (argEq okEq smEq) (earEq selfEq lt)
  where
  argEq : lookup (RecSt.recOk rs) x ≡ true
        → lookup (RecSt.smaller rs) x ≡ false
        → isArgVar rs (var x) ≡ true
  argEq ok′ sm′ rewrite ok′ | sm′ = refl

  earEq : RecSt.self rs ≡ just s → i < s → earlier (RecSt.self rs) i ≡ true
  earEq sEq lt′ rewrite sEq = <⇒<ᵇ i s lt′

descHead⇒Head : ∀ {n} (rs : RecSt n) sp → DescHead rs sp → HeadOk rs sp
descHead⇒Head _ _ (dh-out out) = hk-out out
descHead⇒Head _ _ (dh-in bel pq lq da) = hk-in bel pq lq (descArg⇒Passes da)
descHead⇒Head _ _ (dh-ndef nd) = hk-ndef nd

-- Under NoEarlier, the earlier-index constructor da-early is ruled out,
-- recovering Muro.Descent.SmallHead as a special case of DescHead.
descHead-small : ∀ {n} (rs : RecSt n) sp
  → NoEarlier rs
  → DescHead rs sp
  → SmallHead rs sp
descHead-small _ _ _ (dh-out out) = sm-out out
descHead-small _ _ _ (dh-ndef nd) = sm-ndef nd
descHead-small _ _ _ (dh-in bel pq lq (da-small x smEq)) =
  sm-in bel pq lq (x , refl , smEq)
descHead-small rs (def i , _) ne (dh-in bel _ _ (da-early _ s _ _ selfEq lt)) =
  ⊥-elim (false≢true (trans (sym (ne i bel)) earTrue))
  where
  earTrue : earlier (RecSt.self rs) i ≡ true
  earTrue rewrite selfEq = <⇒<ᵇ i s lt

app-descend : ∀ {n} m hd (rs : RecSt n) t
  → RecSt.coind rs ≡ false
  → hd ≡ false
  → CallOk m hd rs t
  → DescHead rs (apps t)
app-descend _ _ _ _ _  hdf (co-hd eq)     = ⊥-elim (true≢false (trans (sym eq) hdf))
app-descend _ _ _ _ cf _   (co-coind _ g) = ⊥-elim (true≢false (trans (sym g) cf))
app-descend _ _ rs t _ _   (co-go hk)     = head-descend rs (apps t) hk

-- Walk-wide descent certificate without NoEarlier: only RecSt.coind ≡ false
-- is required, which holds unconditionally at defRec for every member of
-- any single or mutual block.
BlockCert : ∀ {n} → Bool → RecSt n → Tm n → Tm n → Set
BlockCert true  _  _ _ = ⊤
BlockCert false rs f a = DescHead rs (apps (app f a))

mutual
  BlockCallsD : ∀ {σ m hd n rs t} → Descends σ m hd {n} rs t → Set
  BlockCallsA : ∀ {σ m n rs e T} → At σ m {n} rs e T → Set
  BlockCallsR : ∀ {σ m n rs di sm np ci mot ty body args}
              → Arm σ m {n} rs di sm np ci mot ty body args → Set
  BlockCallsB : ∀ {σ m n rs di sm np params idxs mot ci cs bs}
              → Brs σ m {n} rs di sm np params idxs mot ci cs bs → Set
  BlockCallsM : ∀ {σ n rs di ixs params P} → Mot σ {n} rs di ixs params P → Set

  BlockCallsD {hd = hd} {rs = rs} (d-app {f = f} {a = a} _ df da) =
    BlockCert hd rs f a × BlockCallsD df × BlockCallsA da
  BlockCallsD d-var = ⊤
  BlockCallsD d-ze = ⊤
  BlockCallsD d-one = ⊤
  BlockCallsD (d-su a) = BlockCallsA a
  BlockCallsD d-nat = ⊤
  BlockCallsD d-unit = ⊤
  BlockCallsD d-empty = ⊤
  BlockCallsD d-wbool = ⊤
  BlockCallsD d-typ = ⊤
  BlockCallsD d-dty = ⊤
  BlockCallsD d-ctor = ⊤
  BlockCallsD (d-def _) = ⊤
  BlockCallsD (d-lam dA dt) = BlockCallsD dA × BlockCallsD dt
  BlockCallsD (d-pi dA dB) = BlockCallsD dA × BlockCallsA dB
  BlockCallsD (d-knd dA dB) = BlockCallsD dA × BlockCallsD dB
  BlockCallsD (d-idt dA da db) = BlockCallsD dA × BlockCallsA da × BlockCallsA db
  BlockCallsD (d-rwt de dP dt) = BlockCallsD de × BlockCallsD dP × BlockCallsA dt
  BlockCallsD (d-ann dA de) = BlockCallsD dA × BlockCallsA de
  BlockCallsD (d-prod dA dB) = BlockCallsA dA × BlockCallsA dB
  BlockCallsD (d-pair da db) = BlockCallsD da × BlockCallsD db
  BlockCallsD (d-letp de dt) = BlockCallsD de × BlockCallsD dt
  BlockCallsD (d-nu _ dF) = BlockCallsA dF
  BlockCallsD (d-unf ds df) = BlockCallsD ds × BlockCallsD df
  BlockCallsD (d-ucons ds) = BlockCallsD ds
  BlockCallsD (d-mNat de dP dz ds) =
    BlockCallsA de × BlockCallsD dP × BlockCallsA dz × BlockCallsA ds
  BlockCallsD (d-mEmp de dP) = BlockCallsA de × BlockCallsD dP
  BlockCallsD (d-mUnit de dP du) = BlockCallsA de × BlockCallsD dP × BlockCallsA du
  BlockCallsD (d-mData _ de dM dB) = BlockCallsD de × BlockCallsM dM × BlockCallsB dB

  BlockCallsA (at-else _ d) = BlockCallsD d
  BlockCallsA (at-lam _ dA dt) = BlockCallsD dA × BlockCallsA dt
  BlockCallsA (at-lam-conv d) = BlockCallsD d
  BlockCallsA at-rfl = ⊤
  BlockCallsA (at-pair _ da db) = BlockCallsA da × BlockCallsA db
  BlockCallsA (at-letp de dt) = BlockCallsD de × BlockCallsA dt
  BlockCallsA (at-unf-lam-inf {fam = false} _ ds dt) = BlockCallsD ds × BlockCallsA dt
  BlockCallsA (at-unf-lam-inf {fam = true} _ ds _) = BlockCallsD ds
  BlockCallsA (at-unf-lam-chk {fam = false} _ ds dt) = BlockCallsA ds × BlockCallsA dt
  BlockCallsA (at-unf-lam-chk {fam = true} _ ds _) = BlockCallsA ds
  BlockCallsA (at-unf {fam = false} _ _ ds df) = BlockCallsD ds × BlockCallsA df
  BlockCallsA (at-unf {fam = true} _ _ ds _) = BlockCallsD ds

  BlockCallsR (aw-end _ body) = BlockCallsA body
  BlockCallsR (aw-pi dA arm) = BlockCallsD dA × BlockCallsR arm

  BlockCallsB brs-[] = ⊤
  BlockCallsB (brs-clash _ _ _ tail) = BlockCallsB tail
  BlockCallsB (brs-live _ arm tail) = BlockCallsR arm × BlockCallsB tail

  BlockCallsM (mot-[] d) = BlockCallsD d
  BlockCallsM (mot-∷ a) = BlockCallsA a

  blockCallsD : ∀ {σ m hd n rs t}
              → RecSt.coind {n} rs ≡ false
              → (δ : Descends σ m hd rs t) → BlockCallsD δ
  blockCallsA : ∀ {σ m n rs e T}
              → RecSt.coind {n} rs ≡ false
              → (δ : At σ m rs e T) → BlockCallsA δ
  blockCallsR : ∀ {σ m n rs di sm np ci mot ty body args}
              → RecSt.coind {n} rs ≡ false
              → (δ : Arm σ m rs di sm np ci mot ty body args) → BlockCallsR δ
  blockCallsB : ∀ {σ m n rs di sm np params idxs mot ci cs bs}
              → RecSt.coind {n} rs ≡ false
              → (δ : Brs σ m rs di sm np params idxs mot ci cs bs) → BlockCallsB δ
  blockCallsM : ∀ {σ n rs di ixs params P}
              → RecSt.coind {n} rs ≡ false
              → (δ : Mot σ rs di ixs params P) → BlockCallsM δ

  blockCallsD {m = m} {hd = hd} {rs = rs} cf (d-app {f = f} {a = a} cok df da) =
    go hd cok , blockCallsD cf df , blockCallsA cf da
    where
    go : ∀ h → CallOk m h rs (app f a) → BlockCert h rs f a
    go true  _   = tt
    go false ok′ = app-descend m false rs (app f a) cf refl ok′
  blockCallsD _ d-var = tt
  blockCallsD _ d-ze = tt
  blockCallsD _ d-one = tt
  blockCallsD cf (d-su a) = blockCallsA cf a
  blockCallsD _ d-nat = tt
  blockCallsD _ d-unit = tt
  blockCallsD _ d-empty = tt
  blockCallsD _ d-wbool = tt
  blockCallsD _ d-typ = tt
  blockCallsD _ d-dty = tt
  blockCallsD _ d-ctor = tt
  blockCallsD _ (d-def _) = tt
  blockCallsD {rs = rs} cf (d-lam dA dt) =
    blockCallsD cf dA , blockCallsD (trans (lamRec-coind rs) cf) dt
  blockCallsD {rs = rs} cf (d-pi dA dB) =
    blockCallsD cf dA , blockCallsA (trans (extRec-coind rs false false) cf) dB
  blockCallsD {rs = rs} cf (d-knd dA dB) =
    blockCallsD cf dA , blockCallsD (trans (extRec-coind rs false false) cf) dB
  blockCallsD cf (d-idt dA da db) =
    blockCallsD cf dA , blockCallsA cf da , blockCallsA cf db
  blockCallsD {rs = rs} cf (d-rwt de dP dt) =
    blockCallsD cf de
    , blockCallsD (trans (extRec-coind rs false false) cf) dP
    , blockCallsA cf dt
  blockCallsD cf (d-ann dA de) = blockCallsD cf dA , blockCallsA cf de
  blockCallsD cf (d-prod dA dB) = blockCallsA cf dA , blockCallsA cf dB
  blockCallsD cf (d-pair da db) = blockCallsD cf da , blockCallsD cf db
  blockCallsD {rs = rs} cf (d-letp de dt) =
    blockCallsD cf de
    , blockCallsD
        (trans (extRec-coind (extRec rs false false) false false)
               (trans (extRec-coind rs false false) cf))
        dt
  blockCallsD {rs = rs} cf (d-nu _ dF) =
    blockCallsA (trans (extRec-coind rs false false) cf) dF
  blockCallsD cf (d-unf ds df) = blockCallsD cf ds , blockCallsD cf df
  blockCallsD cf (d-ucons ds) = blockCallsD cf ds
  blockCallsD {rs = rs} cf (d-mNat {e = e} de dP dz ds) =
    blockCallsA cf de
    , blockCallsD (trans (extRec-coind rs false false) cf) dP
    , blockCallsA cf dz
    , blockCallsA (trans (extRec-coind rs (scrutOk rs e) (scrutOk rs e)) cf) ds
  blockCallsD {rs = rs} cf (d-mEmp de dP) =
    blockCallsA cf de , blockCallsD (trans (extRec-coind rs false false) cf) dP
  blockCallsD {rs = rs} cf (d-mUnit de dP du) =
    blockCallsA cf de
    , blockCallsD (trans (extRec-coind rs false false) cf) dP
    , blockCallsA cf du
  blockCallsD cf (d-mData _ de dM dB) =
    blockCallsD cf de , blockCallsM cf dM , blockCallsB cf dB

  blockCallsA cf (at-else _ d) = blockCallsD cf d
  blockCallsA {rs = rs} cf (at-lam _ dA dt) =
    blockCallsD cf dA , blockCallsA (trans (lamRec-coind rs) cf) dt
  blockCallsA cf (at-lam-conv d) = blockCallsD cf d
  blockCallsA _ at-rfl = tt
  blockCallsA cf (at-pair _ da db) = blockCallsA cf da , blockCallsA cf db
  blockCallsA {rs = rs} cf (at-letp de dt) =
    blockCallsD cf de
    , blockCallsA
        (trans (extRec-coind (extRec rs false false) false false)
               (trans (extRec-coind rs false false) cf))
        dt
  blockCallsA {rs = rs} cf (at-unf-lam-inf {fam = false} _ ds dt) =
    blockCallsD cf ds , blockCallsA (trans (extRec-coind rs false false) cf) dt
  blockCallsA cf (at-unf-lam-inf {fam = true} _ ds _) = blockCallsD cf ds
  blockCallsA {rs = rs} cf (at-unf-lam-chk {fam = false} _ ds dt) =
    blockCallsA cf ds , blockCallsA (trans (extRec-coind rs false false) cf) dt
  blockCallsA cf (at-unf-lam-chk {fam = true} _ ds _) = blockCallsA cf ds
  blockCallsA cf (at-unf {fam = false} _ _ ds df) =
    blockCallsD cf ds , blockCallsA cf df
  blockCallsA cf (at-unf {fam = true} _ _ ds _) = blockCallsD cf ds

  blockCallsR cf (aw-end _ body) = blockCallsA cf body
  blockCallsR {rs = rs} {di = di} {sm = sm} cf (aw-pi {A = A} dA arm) =
    blockCallsD cf dA
    , blockCallsR (trans (extRec-coind rs (sm ∧ isDType di A) (sm ∧ isDType di A)) cf) arm

  blockCallsB _ brs-[] = tt
  blockCallsB cf (brs-clash _ _ _ tail) = blockCallsB cf tail
  blockCallsB cf (brs-live _ arm tail) = blockCallsR cf arm , blockCallsB cf tail

  blockCallsM {rs = rs} cf (mot-[] d) =
    blockCallsD (trans (extRec-coind rs false false) cf) d
  blockCallsM {rs = rs} cf (mot-∷ a) =
    blockCallsA (trans (extRec-coind rs false false) cf) a

-- Descent certificate for one member of any block (mutual or singleton),
-- requiring no component ≡ [self] hypothesis.
member-descends : ∀ σ i d ps
  → (lk : lookupDef σ i ≡ ok d)
  → (δ : At σ (Def.dmode d) (defRec σ i ps) (Def.dbody d) (Def.dtype d))
  → DefDescends σ i × BlockCallsA δ
member-descends σ i d ps lk δ =
  (ps , d , lk , δ) , blockCallsA (defRec-coind σ i ps) δ

------------------------------------------------------------------------
-- 2. Mutual SCC reachability, component equality, sharedArgs, findPos.
------------------------------------------------------------------------

data NoDup : List ℕ → Set where
  nd-[] : NoDup []
  nd-∷  : ∀ {x xs} → elemℕ x xs ≡ false → NoDup xs → NoDup (x ∷ xs)

downFrom-< : ∀ n i → elemℕ i (downFrom n) ≡ true → i < n
downFrom-< zero    _ ()
downFrom-< (suc n) i eq with i ≡ᵇ n in beq
... | true  rewrite ≡ᵇ-≡ i n beq = s≤s (≤-refl n)
... | false = ≤-suc (downFrom-< n i eq)

downFrom-in : ∀ n i → i < n → elemℕ i (downFrom n) ≡ true
downFrom-in zero    _ ()
downFrom-in (suc n) i (s≤s le) with i ≡ᵇ n in beq
... | true  = refl
... | false = downFrom-in n i (step≤ le (trans (≡ᵇ-sym n i) beq))

downFrom-not-self : ∀ n → elemℕ n (downFrom n) ≡ false
downFrom-not-self n with elemℕ n (downFrom n) in eq
... | false = refl
... | true  = ⊥-elim (squeeze (≤-refl n) (downFrom-< n n eq))

downFrom-nodup : ∀ n → NoDup (downFrom n)
downFrom-nodup zero    = nd-[]
downFrom-nodup (suc n) = nd-∷ (downFrom-not-self n) (downFrom-nodup n)

elemℕ-remove-sub : ∀ x y xs → elemℕ y (removeℕ x xs) ≡ true → elemℕ y xs ≡ true
elemℕ-remove-sub _ _ [] ()
elemℕ-remove-sub x y (z ∷ zs) eq with x ≡ᵇ z
... | true  = ∨-trueʳ (y ≡ᵇ z) (elemℕ y zs) eq
... | false with ∨-elim {a = y ≡ᵇ z} {b = elemℕ y (removeℕ x zs)} eq
...   | inj₁ yz  = ∨-trueˡ (y ≡ᵇ z) (elemℕ y zs) yz
...   | inj₂ yrm = ∨-trueʳ (y ≡ᵇ z) (elemℕ y zs) (elemℕ-remove-sub x y zs yrm)

elemℕ-remove-false : ∀ x y xs → elemℕ y xs ≡ false → elemℕ y (removeℕ x xs) ≡ false
elemℕ-remove-false x y xs nf with elemℕ y (removeℕ x xs) in eq
... | false = refl
... | true  = ⊥-elim (false≢true (trans (sym nf) (elemℕ-remove-sub x y xs eq)))

remove-nodup : ∀ x {xs} → NoDup xs → NoDup (removeℕ x xs)
remove-nodup _ nd-[] = nd-[]
remove-nodup x (nd-∷ {x = z} {xs = zs} z∉ nd) with x ≡ᵇ z
... | true  = nd
... | false = nd-∷ (elemℕ-remove-false x z zs z∉) (remove-nodup x nd)

nodup-remove-neq : ∀ x y {xs}
  → NoDup xs → elemℕ y (removeℕ x xs) ≡ true → (y ≡ᵇ x) ≡ false
nodup-remove-neq _ _ nd-[] ()
nodup-remove-neq x y (nd-∷ {x = z} {xs = zs} z∉ nd) el with x ≡ᵇ z in xz
... | true with y ≡ᵇ x in yx
...   | false = refl
...   | true  =
  let y≡z = trans (≡ᵇ-≡ y x yx) (≡ᵇ-≡ x z xz)
  in ⊥-elim (false≢true (trans (sym z∉) (subst (λ k → elemℕ k zs ≡ true) y≡z el)))
nodup-remove-neq x y (nd-∷ {x = z} {xs = zs} _ nd) el | false with y ≡ᵇ z in yz
... | true  rewrite ≡ᵇ-≡ y z yz = trans (≡ᵇ-sym z x) xz
... | false = nodup-remove-neq x y nd el

elemℕ-remove-keep : ∀ x y xs
  → (y ≡ᵇ x) ≡ false → elemℕ y xs ≡ true → elemℕ y (removeℕ x xs) ≡ true
elemℕ-remove-keep _ _ [] _ ()
elemℕ-remove-keep x y (z ∷ zs) y≢x el with x ≡ᵇ z in xz
... | true  rewrite sym (≡ᵇ-≡ x z xz) | y≢x = el
... | false with y ≡ᵇ z in yz
...   | true  = refl
...   | false = elemℕ-remove-keep x y zs y≢x el

removeℕ-comm : ∀ x y xs
  → (x ≡ᵇ y) ≡ false → removeℕ x (removeℕ y xs) ≡ removeℕ y (removeℕ x xs)
removeℕ-comm _ _ [] _ = refl
removeℕ-comm x y (z ∷ zs) x≢y with y ≡ᵇ z in yz | x ≡ᵇ z in xz
... | true  | true  =
  let x≡y = trans (≡ᵇ-≡ x z xz) (sym (≡ᵇ-≡ y z yz))
  in ⊥-elim (false≢true (trans (sym x≢y) (≡⇒≡ᵇ x≡y)))
... | true  | false rewrite yz = refl
... | false | true  rewrite xz = refl
... | false | false rewrite yz | xz = cong (z ∷_) (removeℕ-comm x y zs x≢y)

-- Acc proof irrelevance of Check.reachAt / reachOn / reachEdges.
mutual
  reachOn-irr : ∀ σ tgt cur rest e eq₁ eq₂
    (r₁ r₂ : ∀ {y} → y < length rest → Acc _<_ y)
    → reachOn σ tgt cur rest e eq₁ r₁ ≡ reachOn σ tgt cur rest e eq₂ r₂
  reachOn-irr _ _ _ _ false _ _ _ _ = refl
  reachOn-irr σ tgt cur rest true eq₁ eq₂ r₁ r₂ =
    reachEdges-irr σ tgt (edge σ cur) (removeℕ cur rest)
      (r₁ (removeℕ-len cur rest eq₁)) (r₂ (removeℕ-len cur rest eq₂))

  reachAt-irr : ∀ σ tgt cur rest a₁ a₂
    → reachAt σ tgt cur rest a₁ ≡ reachAt σ tgt cur rest a₂
  reachAt-irr σ tgt cur rest (acc r₁) (acc r₂) with cur ≡ᵇ tgt
  ... | true  = refl
  ... | false = reachOn-irr σ tgt cur rest (elemℕ cur rest) refl refl r₁ r₂

  reachEdges-irr : ∀ σ tgt xs rest′ a₁ a₂
    → reachEdges σ tgt xs rest′ a₁ ≡ reachEdges σ tgt xs rest′ a₂
  reachEdges-irr _ _ [] _ _ _ = refl
  reachEdges-irr σ tgt (x ∷ xs) rest′ a₁ a₂ =
    cong₂ _∨_ (reachAt-irr σ tgt x rest′ a₁ a₂)
              (reachEdges-irr σ tgt xs rest′ a₁ a₂)

-- Directed paths in the definition call graph, and loop-free paths
-- tracking the remaining unvisited node set.
data EdgePath (σ : Sig) : ℕ → ℕ → Set where
  ep-refl : ∀ {u} → EdgePath σ u u
  ep-step : ∀ {u v w}
          → u < length (Sig.defs σ)
          → elemℕ v (edge σ u) ≡ true
          → EdgePath σ v w
          → EdgePath σ u w

ep-trans : ∀ {σ a b c} → EdgePath σ a b → EdgePath σ b c → EdgePath σ a c
ep-trans ep-refl            q = q
ep-trans (ep-step lt el p)  q = ep-step lt el (ep-trans p q)

AllBelow : ℕ → List ℕ → Set
AllBelow N xs = ∀ z → elemℕ z xs ≡ true → z < N

remove-below : ∀ {N} u xs → AllBelow N xs → AllBelow N (removeℕ u xs)
remove-below u xs bel z el = bel z (elemℕ-remove-sub u z xs el)

mutual
  reachOn⇒ep : ∀ σ tgt cur rest e eq (rec : ∀ {y} → y < length rest → Acc _<_ y)
    → AllBelow (length (Sig.defs σ)) rest
    → reachOn σ tgt cur rest e eq rec ≡ true
    → EdgePath σ cur tgt
  reachOn⇒ep _ _ _ _ false _ _ _ ()
  reachOn⇒ep σ tgt cur rest true eq rec bel rok =
    let v , v∈ , ep = reachEdges⇒ep σ tgt (edge σ cur) (removeℕ cur rest)
                        (rec (removeℕ-len cur rest eq)) (remove-below cur rest bel) rok
    in ep-step (bel cur eq) v∈ ep

  reachAt⇒ep : ∀ σ tgt cur rest (a : Acc _<_ (length rest))
    → AllBelow (length (Sig.defs σ)) rest
    → reachAt σ tgt cur rest a ≡ true
    → EdgePath σ cur tgt
  reachAt⇒ep σ tgt cur rest (acc rec) bel rok with cur ≡ᵇ tgt in ceq
  ... | true  rewrite ≡ᵇ-≡ cur tgt ceq = ep-refl
  ... | false = reachOn⇒ep σ tgt cur rest (elemℕ cur rest) refl rec bel rok

  reachEdges⇒ep : ∀ σ tgt xs rest′ (a : Acc _<_ (length rest′))
    → AllBelow (length (Sig.defs σ)) rest′
    → reachEdges σ tgt xs rest′ a ≡ true
    → ∃ λ v → elemℕ v xs ≡ true × EdgePath σ v tgt
  reachEdges⇒ep _ _ [] _ _ _ ()
  reachEdges⇒ep σ tgt (x ∷ xs) rest′ a bel rok with reachAt σ tgt x rest′ a in xeq
  ... | true  = x , ∨-trueˡ (x ≡ᵇ x) (elemℕ x xs) (≡ᵇ-refl x) , reachAt⇒ep σ tgt x rest′ a bel xeq
  ... | false =
    let v , v∈ , ep = reachEdges⇒ep σ tgt xs rest′ a bel rok
    in v , ∨-trueʳ (v ≡ᵇ x) (elemℕ v xs) v∈ , ep

reaches⇒ep : ∀ σ src tgt → reaches σ src tgt ≡ true → EdgePath σ src tgt
reaches⇒ep σ src tgt rok =
  reachAt⇒ep σ tgt src (downFrom (length (Sig.defs σ)))
    (<-wellFounded (length (downFrom (length (Sig.defs σ)))))
    (downFrom-< (length (Sig.defs σ))) rok

data SimplePath (σ : Sig) : List ℕ → ℕ → ℕ → Set where
  sp-refl : ∀ {avail u} → SimplePath σ avail u u
  sp-step : ∀ {avail u v w}
          → elemℕ u avail ≡ true
          → elemℕ v (edge σ u) ≡ true
          → SimplePath σ (removeℕ u avail) v w
          → SimplePath σ avail u w

sp-unremove′ : ∀ {σ} x {avail avail′ y w}
  → NoDup avail
  → avail′ ≡ removeℕ x avail
  → SimplePath σ avail′ y w
  → SimplePath σ avail y w
sp-unremove′ _ _ _ sp-refl = sp-refl
sp-unremove′ x {avail = avail} nd eq (sp-step {u = u} u∈ v∈ rest) =
  let u∈rm = subst (λ l → elemℕ u l ≡ true) eq u∈
      u≢x  = nodup-remove-neq x u nd u∈rm
      eq′  = trans (cong (removeℕ u) eq) (removeℕ-comm u x avail u≢x)
  in sp-step (elemℕ-remove-sub x u avail u∈rm) v∈
       (sp-unremove′ x (remove-nodup u nd) eq′ rest)

sp-unremove : ∀ {σ} x {avail y w}
  → NoDup avail
  → SimplePath σ (removeℕ x avail) y w
  → SimplePath σ avail y w
sp-unremove x nd p = sp-unremove′ x nd refl p

-- Loop-cutting: either u already appears along the path (giving a suffix
-- from u to w), or u is absent (so the path lives in removeℕ u avail).
sp-trim : ∀ {σ} u {avail x w}
  → NoDup avail
  → SimplePath σ avail x w
  → SimplePath σ avail u w ⊎ SimplePath σ (removeℕ u avail) x w
sp-trim _ _ sp-refl = inj₂ sp-refl
sp-trim u nd full@(sp-step {avail = avail} {u = x} {v = y} {w = w} x∈ y∈ rest)
  with x ≡ᵇ u in xueq
... | true  = inj₁ (subst (λ z → SimplePath _ avail z w) (≡ᵇ-≡ x u xueq) full)
... | false with sp-trim u (remove-nodup x nd) rest
...   | inj₁ hit  = inj₁ (sp-unremove x nd hit)
...   | inj₂ miss =
  inj₂ (sp-step (elemℕ-remove-keep u x avail xueq x∈) y∈
         (subst (λ l → SimplePath _ l y w)
                (removeℕ-comm u x avail (trans (≡ᵇ-sym u x) xueq)) miss))

ep⇒sp : ∀ {σ avail src tgt}
  → NoDup avail
  → (∀ z → z < length (Sig.defs σ) → elemℕ z avail ≡ true)
  → EdgePath σ src tgt
  → SimplePath σ avail src tgt
ep⇒sp _  _     ep-refl = sp-refl
ep⇒sp nd allIn (ep-step {u = u} u<N v∈ p) with sp-trim u nd (ep⇒sp nd allIn p)
... | inj₁ hit  = hit
... | inj₂ miss = sp-step (allIn u u<N) v∈ miss

reachEdges-hit : ∀ σ tgt v xs rest′ a
  → elemℕ v xs ≡ true
  → reachAt σ tgt v rest′ a ≡ true
  → reachEdges σ tgt xs rest′ a ≡ true
reachEdges-hit _ _ _ [] _ _ () _
reachEdges-hit σ tgt v (x ∷ xs) rest′ a el rok with v ≡ᵇ x in vx
... | true  rewrite sym (≡ᵇ-≡ v x vx) | rok = refl
... | false = ∨-trueʳ (reachAt σ tgt x rest′ a)
                      (reachEdges σ tgt xs rest′ a)
                      (reachEdges-hit σ tgt v xs rest′ a el rok)

reachOn-step : ∀ σ tgt cur rest (rec : ∀ {y} → y < length rest → Acc _<_ y)
  → (b : Bool) (beq : elemℕ cur rest ≡ b)
  → (elm : elemℕ cur rest ≡ true)
  → reachEdges σ tgt (edge σ cur) (removeℕ cur rest) (rec (removeℕ-len cur rest elm)) ≡ true
  → reachOn σ tgt cur rest b beq rec ≡ true
reachOn-step _ _ _ _ _ false beq elm _ =
  ⊥-elim (false≢true (trans (sym beq) elm))
reachOn-step σ tgt cur rest rec true _ _ rok =
  trans (reachEdges-irr σ tgt (edge σ cur) (removeℕ cur rest) _ _) rok

sp⇒reachAt : ∀ {σ rest cur tgt}
  → SimplePath σ rest cur tgt
  → (a : Acc _<_ (length rest))
  → reachAt σ tgt cur rest a ≡ true
sp⇒reachAt {cur = u} sp-refl (acc _) rewrite ≡ᵇ-refl u = refl
sp⇒reachAt {σ = σ} {rest = rest} {tgt = tgt}
           (sp-step {u = cur} {v = v} cur∈ v∈ restPath) (acc rec)
  with cur ≡ᵇ tgt
... | true  = refl
... | false =
  reachOn-step σ tgt cur rest rec (elemℕ cur rest) refl cur∈
    (reachEdges-hit σ tgt v (edge σ cur) (removeℕ cur rest)
      (rec (removeℕ-len cur rest cur∈)) v∈
      (sp⇒reachAt restPath (rec (removeℕ-len cur rest cur∈))))

ep⇒reaches : ∀ σ src tgt → EdgePath σ src tgt → reaches σ src tgt ≡ true
ep⇒reaches σ src tgt ep =
  sp⇒reachAt
    (ep⇒sp (downFrom-nodup (length (Sig.defs σ)))
           (downFrom-in (length (Sig.defs σ))) ep)
    (<-wellFounded (length (downFrom (length (Sig.defs σ)))))

reaches-trans : ∀ σ a b c
  → reaches σ a b ≡ true → reaches σ b c ≡ true → reaches σ a c ≡ true
reaches-trans σ a b c ab bc =
  ep⇒reaches σ a c (ep-trans (reaches⇒ep σ a b ab) (reaches⇒ep σ b c bc))

-- Strongly connected component properties of Check.component.
compGo-reaches : ∀ σ i m ds j
  → elemℕ j (compGo σ i m ds) ≡ true
  → reaches σ i j ≡ true × reaches σ j i ≡ true
compGo-reaches _ _ _ [] _ ()
compGo-reaches σ i m (_ ∷ ds) j el with reaches σ i m ∧ reaches σ m i in rm
... | false = compGo-reaches σ i (suc m) ds j el
... | true with j ≡ᵇ m in jm
...   | true  rewrite ≡ᵇ-≡ j m jm = ∧-elim rm
...   | false = compGo-reaches σ i (suc m) ds j el

compGo-≥ : ∀ σ i m ds j → elemℕ j (compGo σ i m ds) ≡ true → m ≤ j
compGo-≥ _ _ _ [] _ ()
compGo-≥ σ i m (_ ∷ ds) j el with reaches σ i m ∧ reaches σ m i
... | false = ≤-trans (≤-suc (≤-refl m)) (compGo-≥ σ i (suc m) ds j el)
... | true with j ≡ᵇ m in jm
...   | true  rewrite ≡ᵇ-≡ j m jm = ≤-refl m
...   | false = ≤-trans (≤-suc (≤-refl m)) (compGo-≥ σ i (suc m) ds j el)

compGo-not-below : ∀ σ i m ds → elemℕ m (compGo σ i (suc m) ds) ≡ false
compGo-not-below σ i m ds with elemℕ m (compGo σ i (suc m) ds) in eq
... | false = refl
... | true  = ⊥-elim (squeeze (≤-refl m) (compGo-≥ σ i (suc m) ds m eq))

compGo-nodup : ∀ σ i m ds → NoDup (compGo σ i m ds)
compGo-nodup _ _ _ [] = nd-[]
compGo-nodup σ i m (_ ∷ ds) with reaches σ i m ∧ reaches σ m i
... | false = compGo-nodup σ i (suc m) ds
... | true  = nd-∷ (compGo-not-below σ i m ds) (compGo-nodup σ i (suc m) ds)

component-nodup : ∀ σ i → NoDup (component σ i)
component-nodup σ i = compGo-nodup σ i zero (Sig.defs σ)

compGo-cong : ∀ σ i₁ i₂ m ds
  → (∀ k → (reaches σ i₁ k ∧ reaches σ k i₁) ≡ (reaches σ i₂ k ∧ reaches σ k i₂))
  → compGo σ i₁ m ds ≡ compGo σ i₂ m ds
compGo-cong _ _ _ _ [] _ = refl
compGo-cong σ i₁ i₂ m (_ ∷ ds) eq
  rewrite eq m | compGo-cong σ i₁ i₂ (suc m) ds eq = refl

mutual-reaches-eq : ∀ σ i j
  → reaches σ i j ≡ true → reaches σ j i ≡ true
  → ∀ k → (reaches σ i k ∧ reaches σ k i) ≡ (reaches σ j k ∧ reaches σ k j)
mutual-reaches-eq σ i j ij ji k
  with reaches σ i k in ik | reaches σ k i in ki
     | reaches σ j k in jk | reaches σ k j in kj
... | true  | true  | true  | true  = refl
... | true  | true  | false | _     =
  ⊥-elim (false≢true (trans (sym jk) (reaches-trans σ j i k ji ik)))
... | true  | true  | true  | false =
  ⊥-elim (false≢true (trans (sym kj) (reaches-trans σ k i j ki ij)))
... | false | _     | true  | true  =
  ⊥-elim (false≢true (trans (sym ik) (reaches-trans σ i j k ij jk)))
... | true  | false | true  | true  =
  ⊥-elim (false≢true (trans (sym ki) (reaches-trans σ k j i kj ji)))
... | false | _     | false | _     = refl
... | false | _     | true  | false = refl
... | true  | false | false | _     = refl
... | true  | false | true  | false = refl

-- Every member j of i's strongly connected component computes the exact
-- same component list, so defRec σ j ps shares RecSt.block and posOf.
component-eq : ∀ σ i j
  → elemℕ j (component σ i) ≡ true
  → component σ j ≡ component σ i
component-eq σ i j el =
  let ij , ji = compGo-reaches σ i zero (Sig.defs σ) j el
  in compGo-cong σ j i zero (Sig.defs σ) (mutual-reaches-eq σ j i ji ij)

------------------------------------------------------------------------
-- sharedArgs, choices, findPos, allOk, and mutual component descent.
------------------------------------------------------------------------

data ElemList {A : Set} (x : A) : List A → Set where
  el-here  : ∀ {xs} → ElemList x (x ∷ xs)
  el-there : ∀ {y xs} → ElemList x xs → ElemList x (y ∷ xs)

elemList-++ : ∀ {A : Set} {x : A} xs ys
  → ElemList x (xs ++ ys) → ElemList x xs ⊎ ElemList x ys
elemList-++ []       _  el            = inj₂ el
elemList-++ (_ ∷ _)  _  el-here       = inj₁ el-here
elemList-++ (_ ∷ xs) ys (el-there el) with elemList-++ xs ys el
... | inj₁ l = inj₁ (el-there l)
... | inj₂ r = inj₂ r

elemList-map : ∀ {A B : Set} (f : A → B) {y} xs
  → ElemList y (map f xs) → ∃ λ x → ElemList x xs × f x ≡ y
elemList-map _ []       ()
elemList-map f (x ∷ _)  el-here       = x , el-here , refl
elemList-map f (_ ∷ xs) (el-there el) =
  let x′ , el′ , eq = elemList-map f xs el
  in x′ , el-there el′ , eq

findPos-ok : ∀ k σ blk pss {ps}
  → findPos k σ blk pss ≡ just ps
  → ElemList ps pss × allOk k σ blk ps ≡ true
findPos-ok _ _ _ [] ()
findPos-ok k σ blk (q ∷ qss) eq with allOk k σ blk q in aq
... | true  rewrite just-inj eq = el-here , aq
... | false =
  let el , okEq = findPos-ok k σ blk qss eq
  in el-there el , okEq

allOk-elem : ∀ k σ blk ps j
  → allOk k σ blk ps ≡ true
  → elemℕ j blk ≡ true
  → ∃ λ d → ∃ λ u →
      lookupDef σ j ≡ ok d
      × check k σ (defRec σ j ps) Vec.[] (Def.dmode d) (Def.dbody d) (Def.dtype d) ≡ ok u
allOk-elem _ _ [] _ _ _ ()
allOk-elem k σ (i ∷ is) ps j okEq el with lookupDef σ i in lk
... | fail _ = ⊥-elim (false≢true okEq)
... | ok d with check k σ (defRec σ i ps) Vec.[] (Def.dmode d) (Def.dbody d) (Def.dtype d) in ceq
...   | fail _ = ⊥-elim (false≢true okEq)
...   | ok u with j ≡ᵇ i in ji
...     | true  rewrite ≡ᵇ-≡ j i ji = d , u , lk , ceq
...     | false = allOk-elem k σ is ps j okEq el

data AlignedArgs (σ : Sig) : List ℕ → List ℕ → Set where
  aa-[] : AlignedArgs σ [] []
  aa-∷  : ∀ {j js p ps}
        → elemℕ p (argsOf σ j) ≡ true
        → AlignedArgs σ js ps
        → AlignedArgs σ (j ∷ js) (p ∷ ps)

choices-aligned : ∀ σ blk {ps}
  → ElemList ps (choices (map (argsOf σ) blk))
  → AlignedArgs σ blk ps
choices-aligned σ [] el-here = aa-[]
choices-aligned σ [] (el-there ())
choices-aligned σ (j ∷ js) {ps = ps} el = go (argsOf σ j) (λ _ p∈ → p∈) el
  where
  go : ∀ xs
     → (∀ p → elemℕ p xs ≡ true → elemℕ p (argsOf σ j) ≡ true)
     → ElemList ps (choices (xs ∷ map (argsOf σ) js))
     → AlignedArgs σ (j ∷ js) ps
  go [] _ ()
  go (x ∷ ys) sub el′
    with elemList-++ (map (x ∷_) (choices (map (argsOf σ) js)))
                     (choices (ys ∷ map (argsOf σ) js)) el′
  ... | inj₁ inHead =
    let tailPs , inTail , consEq = elemList-map (x ∷_) (choices (map (argsOf σ) js)) inHead
        p∈j = sub x (∨-trueˡ (x ≡ᵇ x) (elemℕ x ys) (≡ᵇ-refl x))
    in subst (AlignedArgs σ (j ∷ js)) consEq
             (aa-∷ p∈j (choices-aligned σ js inTail))
  ... | inj₂ inRest =
    go ys (λ p p∈ → sub p (∨-trueʳ (p ≡ᵇ x) (elemℕ p ys) p∈)) inRest

sharedArgs-aligned : ∀ σ blk {ps}
  → ElemList ps (sharedArgs σ blk)
  → AlignedArgs σ blk ps
sharedArgs-aligned _ [] ()
sharedArgs-aligned σ (j ∷ js) el = choices-aligned σ (j ∷ js) el

aligned-posOf : ∀ {σ blk ps} j
  → NoDup blk
  → AlignedArgs σ blk ps
  → elemℕ j blk ≡ true
  → ∃ λ p → posOf blk ps j ≡ just p × elemℕ p (argsOf σ j) ≡ true
aligned-posOf _ _ aa-[] ()
aligned-posOf j (nd-∷ _ nd) (aa-∷ {j = b} {js = bs} {p = p} p∈ aa) el with b ≡ᵇ j in bj
... | true  rewrite sym (≡ᵇ-≡ b j bj) = p , refl , p∈
... | false =
  let j≢b = trans (≡ᵇ-sym j b) bj
      el′ = subst (λ flag → (flag ∨ elemℕ j bs) ≡ true) j≢b el
  in aligned-posOf j nd aa el′

elemℕ-++ : ∀ x xs ys → elemℕ x (xs ++ ys) ≡ true → elemℕ x xs ≡ true ⊎ elemℕ x ys ≡ true
elemℕ-++ _ []       _  el = inj₂ el
elemℕ-++ x (z ∷ zs) ys el with x ≡ᵇ z
... | true  = inj₁ refl
... | false = elemℕ-++ x zs ys el

argPositions-ok : ∀ {n} m (T : Tm n) p
  → elemℕ p (argPositions m T) ≡ true
  → ∃ λ r → m + r ≡ p × ∃ λ q → nthQty T r ≡ ok q × eqQty q erased ≡ false
argPositions-ok m (pi q _ B) p el with eqQty q erased in eqE
... | true =
  let r , mr≡p , q′ , nq , ne = argPositions-ok (suc m) B p el
  in suc r , trans (suc-+ m r) mr≡p , q′ , nq , ne
  where
  suc-+ : ∀ a b → a + suc b ≡ suc a + b
  suc-+ zero    _ = refl
  suc-+ (suc a) b = cong suc (suc-+ a b)
... | false with p ≡ᵇ m in pm
...   | true =
  zero , trans (+-zero m) (sym (≡ᵇ-≡ p m pm)) , q , refl , eqE
...   | false =
  let r , mr≡p , q′ , nq , ne = argPositions-ok (suc m) B p el
  in suc r , trans (suc-+ m r) mr≡p , q′ , nq , ne
  where
  suc-+ : ∀ a b → a + suc b ≡ suc a + b
  suc-+ zero    _ = refl
  suc-+ (suc a) b = cong suc (suc-+ a b)
argPositions-ok _ (var _) _ ()
argPositions-ok _ typ _ ()
argPositions-ok _ (lam _ _ _) _ ()
argPositions-ok _ (app _ _) _ ()
argPositions-ok _ nat _ ()
argPositions-ok _ ze _ ()
argPositions-ok _ (su _) _ ()
argPositions-ok _ unit _ ()
argPositions-ok _ one _ ()
argPositions-ok _ empty _ ()
argPositions-ok _ (dty _) _ ()
argPositions-ok _ (ctor _ _) _ ()
argPositions-ok _ (mData _ _ _ _) _ ()
argPositions-ok _ (mNat _ _ _ _) _ ()
argPositions-ok _ (mEmp _ _) _ ()
argPositions-ok _ (mUnit _ _ _) _ ()
argPositions-ok _ (idt _ _ _) _ ()
argPositions-ok _ rfl _ ()
argPositions-ok _ (rwt _ _ _) _ ()
argPositions-ok _ (def _) _ ()
argPositions-ok _ (ann _ _) _ ()
argPositions-ok _ (prod _ _) _ ()
argPositions-ok _ (pair _ _) _ ()
argPositions-ok _ (letp _ _) _ ()
argPositions-ok _ (nu _) _ ()
argPositions-ok _ (unf _ _) _ ()
argPositions-ok _ (ucons _) _ ()
argPositions-ok _ i64 _ ()
argPositions-ok _ f32ty _ ()
argPositions-ok _ (tensor _ _) _ ()
argPositions-ok _ (addi _ _) _ ()
argPositions-ok _ (muli _ _) _ ()
argPositions-ok _ (addt _ _) _ ()
argPositions-ok _ (toi64 _) _ ()
argPositions-ok _ (packi _ _) _ ()
argPositions-ok _ (word _ _) _ ()
argPositions-ok _ (f32 _ _) _ ()
argPositions-ok _ ivl _ ()
argPositions-ok _ i0 _ ()
argPositions-ok _ i1 _ ()
argPositions-ok _ (pathP _ _ _) _ ()
argPositions-ok _ (plam _) _ ()
argPositions-ok _ (papp _ _) _ ()
argPositions-ok _ (coe _ _ _ _) _ ()
argPositions-ok _ (hcom _ _ _ _ _ _ _) _ ()
argPositions-ok _ (trunc _) _ ()
argPositions-ok _ (tinc _) _ ()
argPositions-ok _ (tsquash _ _ _) _ ()
argPositions-ok _ (trec _ _ _ _ _) _ ()

argsOf-nonErased : ∀ σ j d p
  → lookupDef σ j ≡ ok d
  → elemℕ p (argsOf σ j) ≡ true
  → ∃ λ q → nthQty (Def.dtype d) p ≡ ok q × eqQty q erased ≡ false
argsOf-nonErased σ j d p lk el rewrite lk =
  let r , r≡p , q , nq , ne = argPositions-ok zero (Def.dtype d) p el
  in q , subst (λ z → nthQty (Def.dtype d) z ≡ ok q) r≡p nq , ne

-- Per-member mutual descent certificate and shared-position certificate.
record MemberCert (σ : Sig) (blk ps : List ℕ) (j : ℕ) : Set where
  field
    defEntry : Def
    lookEq   : lookupDef σ j ≡ ok defEntry
    compEq   : component σ j ≡ blk
    walk     : At σ (Def.dmode defEntry) (defRec σ j ps)
                 (Def.dbody defEntry) (Def.dtype defEntry)
    defDesc  : DefDescends σ j
    callCert : BlockCallsA walk

record SharedPosCert (σ : Sig) (blk ps : List ℕ) (j : ℕ) (d : Def) : Set where
  field
    pos       : ℕ
    qty       : Qty
    posEq     : posOf blk ps j ≡ just pos
    qtyEq     : nthQty (Def.dtype d) pos ≡ ok qty
    nonErased : eqQty qty erased ≡ false

BlockInWalk : Sig → List ℕ → Set
BlockInWalk σ blk =
  ∀ j d → elemℕ j blk ≡ true → lookupDef σ j ≡ ok d → InWalk (Def.dbody d)

BlockNoMData : ∀ σ blk → BlockInWalk σ blk → Set
BlockNoMData σ blk biw =
  ∀ j d (el : elemℕ j blk ≡ true) (lk : lookupDef σ j ≡ ok d)
  → hasMData (biw j d el lk) ≡ false

-- Mutual block descent from allOk under GoodSig.
accepted-block : ∀ k σ blk ps
  → allOk k σ blk ps ≡ true
  → (∀ j → elemℕ j blk ≡ true → component σ j ≡ blk)
  → GoodSig σ
  → BlockInWalk σ blk
  → ∀ j → elemℕ j blk ≡ true → MemberCert σ blk ps j
accepted-block k σ blk ps okAll sameComp G biw j el =
  let d , u , lk , ceq = allOk-elem k σ blk ps j okAll el
      iw = biw j d el lk
      FT = proj₁ (FragSig.defs (GoodSig.frag G) j d lk)
      δ  = fromAt k σ (defRec σ j ps) Vec.[] (Def.dmode d)
             (GoodSig.frag G) nilCtx iw (λ _ → GoodSig.tel G)
             (inWalk-Frag iw) FT ceq
      dd , bc = member-descends σ j d ps lk δ
  in record
       { defEntry = d
       ; lookEq   = lk
       ; compEq   = sameComp j el
       ; walk     = δ
       ; defDesc  = dd
       ; callCert = bc
       }

-- Mutual block descent from allOk under FragSig alone (no mData).
accepted-block-frag : ∀ k σ blk ps
  → allOk k σ blk ps ≡ true
  → (∀ j → elemℕ j blk ≡ true → component σ j ≡ blk)
  → FragSig σ
  → (biw : BlockInWalk σ blk)
  → BlockNoMData σ blk biw
  → ∀ j → elemℕ j blk ≡ true → MemberCert σ blk ps j
accepted-block-frag k σ blk ps okAll sameComp fs biw noMD j el =
  let d , u , lk , ceq = allOk-elem k σ blk ps j okAll el
      iw = biw j d el lk
      FT = proj₁ (FragSig.defs fs j d lk)
      δ  = fromAt k σ (defRec σ j ps) Vec.[] (Def.dmode d)
             fs nilCtx iw
             (λ md → ⊥-elim (false≢true (trans (sym (noMD j d el lk)) md)))
             (inWalk-Frag iw) FT ceq
      dd , bc = member-descends σ j d ps lk δ
  in record
       { defEntry = d
       ; lookEq   = lk
       ; compEq   = sameComp j el
       ; walk     = δ
       ; defDesc  = dd
       ; callCert = bc
       }

-- Mutual component descent directly from Check's findPos on sharedArgs of
-- component σ i₀: component-eq supplies component σ j ≡ component σ i₀
-- for every member j automatically.
accepted-component : ∀ k σ i₀ {ps}
  → findPos k σ (component σ i₀) (sharedArgs σ (component σ i₀)) ≡ just ps
  → GoodSig σ
  → BlockInWalk σ (component σ i₀)
  → ∀ j → elemℕ j (component σ i₀) ≡ true
  → Σ (MemberCert σ (component σ i₀) ps j) λ mc →
      SharedPosCert σ (component σ i₀) ps j (MemberCert.defEntry mc)
accepted-component k σ i₀ {ps} fp G biw j el =
  let inSh , okAll = findPos-ok k σ (component σ i₀) (sharedArgs σ (component σ i₀)) fp
      aa           = sharedArgs-aligned σ (component σ i₀) inSh
      mc           = accepted-block k σ (component σ i₀) ps okAll (component-eq σ i₀) G biw j el
      p , peq , p∈ = aligned-posOf j (component-nodup σ i₀) aa el
      q , qeq , ne = argsOf-nonErased σ j (MemberCert.defEntry mc) p (MemberCert.lookEq mc) p∈
  in mc , record { pos = p ; qty = q ; posEq = peq ; qtyEq = qeq ; nonErased = ne }

accepted-component-frag : ∀ k σ i₀ {ps}
  → findPos k σ (component σ i₀) (sharedArgs σ (component σ i₀)) ≡ just ps
  → FragSig σ
  → (biw : BlockInWalk σ (component σ i₀))
  → BlockNoMData σ (component σ i₀) biw
  → ∀ j → elemℕ j (component σ i₀) ≡ true
  → Σ (MemberCert σ (component σ i₀) ps j) λ mc →
      SharedPosCert σ (component σ i₀) ps j (MemberCert.defEntry mc)
accepted-component-frag k σ i₀ {ps} fp fs biw noMD j el =
  let inSh , okAll = findPos-ok k σ (component σ i₀) (sharedArgs σ (component σ i₀)) fp
      aa           = sharedArgs-aligned σ (component σ i₀) inSh
      mc           = accepted-block-frag k σ (component σ i₀) ps okAll
                       (component-eq σ i₀) fs biw noMD j el
      p , peq , p∈ = aligned-posOf j (component-nodup σ i₀) aa el
      q , qeq , ne = argsOf-nonErased σ j (MemberCert.defEntry mc) p (MemberCert.lookEq mc) p∈
  in mc , record { pos = p ; qty = q ; posEq = peq ; qtyEq = qeq ; nonErased = ne }

------------------------------------------------------------------------
-- 3. Computed lexicographic measure (tmSize arg , defIndex) and Acc.
------------------------------------------------------------------------

mutual
  tmSize : ∀ {n} → Tm n → ℕ
  tmSize (var _)                  = 0
  tmSize typ                      = 0
  tmSize (pi _ A B)               = suc (tmSize A + tmSize B)
  tmSize (lam _ A t)              = suc (tmSize A + tmSize t)
  tmSize (app f a)                = suc (tmSize f + tmSize a)
  tmSize nat                      = 0
  tmSize ze                       = 0
  tmSize (su t)                   = suc (tmSize t)
  tmSize unit                     = 0
  tmSize one                      = 0
  tmSize empty                    = 0
  tmSize (dty _)                  = 0
  tmSize (ctor _ _)               = 0
  tmSize (mData e P _ bs)         = suc (tmSize e + tmSize P + tmSizeList bs)
  tmSize (mNat e P z s)           = suc (tmSize e + tmSize P + tmSize z + tmSize s)
  tmSize (mEmp e P)               = suc (tmSize e + tmSize P)
  tmSize (mUnit e P u)            = suc (tmSize e + tmSize P + tmSize u)
  tmSize (idt A a b)              = suc (tmSize A + tmSize a + tmSize b)
  tmSize rfl                      = 0
  tmSize (rwt e P t)              = suc (tmSize e + tmSize P + tmSize t)
  tmSize (def _)                  = 0
  tmSize (ann e A)                = suc (tmSize e + tmSize A)
  tmSize (prod A B)               = suc (tmSize A + tmSize B)
  tmSize (pair a b)               = suc (tmSize a + tmSize b)
  tmSize (letp e t)               = suc (tmSize e + tmSize t)
  tmSize (nu F)                   = suc (tmSize F)
  tmSize (unf s f)                = suc (tmSize s + tmSize f)
  tmSize (ucons s)                = suc (tmSize s)
  tmSize i64                      = 0
  tmSize f32ty                    = 0
  tmSize (tensor d s)             = suc (tmSize d + tmSize s)
  tmSize (addi x y)               = suc (tmSize x + tmSize y)
  tmSize (muli x y)               = suc (tmSize x + tmSize y)
  tmSize (addt t u)               = suc (tmSize t + tmSize u)
  tmSize (toi64 t)                = suc (tmSize t)
  tmSize (packi x y)              = suc (tmSize x + tmSize y)
  tmSize (word _ ts)              = suc (tmSizeList ts)
  tmSize (f32 _ ts)               = suc (tmSizeList ts)
  tmSize ivl                      = 0
  tmSize i0                       = 0
  tmSize i1                       = 0
  tmSize (pathP A a0 a1)          = suc (tmSize A + tmSize a0 + tmSize a1)
  tmSize (plam t)                 = suc (tmSize t)
  tmSize (papp p r)               = suc (tmSize p + tmSize r)
  tmSize (coe r s A e)            = suc (tmSize r + tmSize s + tmSize A + tmSize e)
  tmSize (hcom r s A x u0 u1 cap) =
    suc (tmSize r + tmSize s + tmSize A + tmSize x + tmSize u0 + tmSize u1 + tmSize cap)
  tmSize (trunc A)                = suc (tmSize A)
  tmSize (tinc a)                 = suc (tmSize a)
  tmSize (tsquash x y r)          = suc (tmSize x + tmSize y + tmSize r)
  tmSize (trec A B h f e)         = suc (tmSize A + tmSize B + tmSize h + tmSize f + tmSize e)

  tmSizeList : ∀ {n} → List (Tm n) → ℕ
  tmSizeList []       = 0
  tmSizeList (t ∷ ts) = suc (tmSize t + tmSizeList ts)

tmSize-su-< : ∀ {n} (u : Tm n) → tmSize u < tmSize (su u)
tmSize-su-< u = s≤s (≤-refl (tmSize u))

tmSize-appsFrom-≤ : ∀ {n} (f : Tm n) as → tmSize f ≤ tmSize (appsFrom f as)
tmSize-appsFrom-≤ f []       = ≤-refl (tmSize f)
tmSize-appsFrom-≤ f (a ∷ as) =
  ≤-trans (≤-suc (m≤m+n (tmSize f) (tmSize a)))
          (tmSize-appsFrom-≤ (app f a) as)

tmSize-appsFrom-< : ∀ {n} (h u : Tm n) as
  → ElemList u as
  → tmSize u < tmSize (appsFrom h as)
tmSize-appsFrom-< h u (u ∷ as) el-here =
  <-≤-trans (s≤s (m≤n+m (tmSize h) (tmSize u)))
            (tmSize-appsFrom-≤ (app h u) as)
tmSize-appsFrom-< h u (a ∷ as) (el-there el) =
  tmSize-appsFrom-< (app h a) u as el

-- Lexicographic order on (argument size, definition index).
data Lex< : ℕ × ℕ → ℕ × ℕ → Set where
  lex-size  : ∀ {sz₁ sz₂ i₁ i₂} → sz₁ < sz₂ → Lex< (sz₁ , i₁) (sz₂ , i₂)
  lex-index : ∀ {sz i₁ i₂} → i₁ < i₂ → Lex< (sz , i₁) (sz , i₂)

-- Explicit Acc proof for Lex< by nested structural induction on Acc _<_
-- of the argument size and Acc _<_ of the definition index.
lex-acc-idx : ∀ sz
  → (∀ {sz′} → sz′ < sz → ∀ j → Acc Lex< (sz′ , j))
  → ∀ i → Acc _<_ i → Acc Lex< (sz , i)
lex-acc-idx sz smallSz i (acc recI) = acc go
  where
  go : ∀ {q} → Lex< q (sz , i) → Acc Lex< q
  go {sz′ , j} (lex-size lt)  = smallSz lt j
  go {.sz , j} (lex-index lt) = lex-acc-idx sz smallSz j (recI lt)

lex-acc-sz : ∀ sz → Acc _<_ sz → ∀ i → Acc Lex< (sz , i)
lex-acc-sz sz (acc recSz) i =
  lex-acc-idx sz (λ lt j → lex-acc-sz _ (recSz lt) j) i (<-wellFounded i)

lex-acc : ∀ (p : ℕ × ℕ) → Acc Lex< p
lex-acc (sz , i) = lex-acc-sz sz (<-wellFounded sz) i

lex-wf : WellFounded Lex<
lex-wf = lex-acc

-- A call site in a block: definition index and its descended-on argument.
record CallNode (v : ℕ) : Set where
  constructor callAt
  field
    callee : ℕ
    arg    : Tm v

-- Computed lexicographic measure: size of the descended-on argument,
-- then index of the definition, matching Check.RecSt.
callMeasure : ∀ {v} → CallNode v → ℕ × ℕ
callMeasure (callAt i a) = (tmSize a , i)

------------------------------------------------------------------------
-- Inter-definition call relation extracted from At walks of a block.
-- Constructor decomposition on mNat and mData scrutinees binds smaller
-- variables; no size inequality appears in the relation's definition.
------------------------------------------------------------------------

readVar : ∀ {v n} → Vec (Maybe (Tm v)) n → Tm n → Maybe (Tm v)
readVar ρ (var x) = lookup ρ x
readVar _ _       = nothing

mutual
  hasLam : ∀ {n} → Tm n → Bool
  hasLam (lam _ _ _)            = true
  hasLam (var _)                = false
  hasLam typ                    = false
  hasLam (pi _ A B)             = hasLam A ∨ hasLam B
  hasLam (app f a)              = hasLam f ∨ hasLam a
  hasLam nat                    = false
  hasLam ze                     = false
  hasLam (su t)                 = hasLam t
  hasLam unit                   = false
  hasLam one                    = false
  hasLam empty                  = false
  hasLam (dty _)                = false
  hasLam (ctor _ _)             = false
  hasLam (mData e P _ bs)       = hasLam e ∨ hasLam P ∨ hasLamList bs
  hasLam (mNat e P z s)         = hasLam e ∨ hasLam P ∨ hasLam z ∨ hasLam s
  hasLam (mEmp e P)             = hasLam e ∨ hasLam P
  hasLam (mUnit e P u)          = hasLam e ∨ hasLam P ∨ hasLam u
  hasLam (idt A a b)            = hasLam A ∨ hasLam a ∨ hasLam b
  hasLam rfl                    = false
  hasLam (rwt e P t)            = hasLam e ∨ hasLam P ∨ hasLam t
  hasLam (def _)                = false
  hasLam (ann e A)              = hasLam e ∨ hasLam A
  hasLam (prod A B)             = hasLam A ∨ hasLam B
  hasLam (pair a b)             = hasLam a ∨ hasLam b
  hasLam (letp e t)             = hasLam e ∨ hasLam t
  hasLam (nu F)                 = hasLam F
  hasLam (unf s f)              = hasLam s ∨ hasLam f
  hasLam (ucons s)              = hasLam s
  hasLam i64                    = false
  hasLam f32ty                  = false
  hasLam (tensor d s)           = hasLam d ∨ hasLam s
  hasLam (addi x y)             = hasLam x ∨ hasLam y
  hasLam (muli x y)             = hasLam x ∨ hasLam y
  hasLam (addt t u)             = hasLam t ∨ hasLam u
  hasLam (toi64 t)              = hasLam t
  hasLam (packi x y)            = hasLam x ∨ hasLam y
  hasLam (word _ ts)            = hasLamList ts
  hasLam (f32 _ ts)             = hasLamList ts
  hasLam ivl                    = false
  hasLam i0                     = false
  hasLam i1                     = false
  hasLam (pathP A a0 a1)        = hasLam A ∨ hasLam a0 ∨ hasLam a1
  hasLam (plam t)               = hasLam t
  hasLam (papp p r)             = hasLam p ∨ hasLam r
  hasLam (coe r s A e)          = hasLam r ∨ hasLam s ∨ hasLam A ∨ hasLam e
  hasLam (hcom r s A x u0 u1 c) =
    hasLam r ∨ hasLam s ∨ hasLam A ∨ hasLam x ∨ hasLam u0 ∨ hasLam u1 ∨ hasLam c
  hasLam (trunc A)              = hasLam A
  hasLam (tinc a)               = hasLam a
  hasLam (tsquash x y r)        = hasLam x ∨ hasLam y ∨ hasLam r
  hasLam (trec A B h f e)       = hasLam A ∨ hasLam B ∨ hasLam h ∨ hasLam f ∨ hasLam e

  hasLamList : ∀ {n} → List (Tm n) → Bool
  hasLamList []       = false
  hasLamList (t ∷ ts) = hasLam t ∨ hasLamList ts

-- A definition body opens with k leading λs whose binder domains contain
-- no λ, so nextArg is stepped only by those leading parameter binders.
leadLams : ∀ {n} → ℕ → Tm n → Bool
leadLams zero    _           = true
leadLams (suc k) (lam _ A t) = not (hasLam A) ∧ leadLams k t
leadLams (suc _) _           = false

mutual
  data EmitsD (blk ps : List ℕ) {v : ℕ}
    : ∀ {σ m hd n rs t} → Vec (Maybe (Tm v)) n → Descends σ m hd {n} rs t → CallNode v → Set
  data EmitsA (blk ps : List ℕ) {v : ℕ}
    : ∀ {σ m n rs e T} → Vec (Maybe (Tm v)) n → At σ m {n} rs e T → CallNode v → Set
  data EmitsRFree (blk ps : List ℕ) {v : ℕ}
    : ∀ {σ m n rs di sm np ci mot ty body args}
    → Vec (Maybe (Tm v)) n → Arm σ m {n} rs di sm np ci mot ty body args → CallNode v → Set
  data EmitsBFree (blk ps : List ℕ) {v : ℕ}
    : ∀ {σ m n rs di sm np params idxs mot ci cs bs}
    → Vec (Maybe (Tm v)) n → Brs σ m {n} rs di sm np params idxs mot ci cs bs → CallNode v → Set
  data EmitsRAt (blk ps : List ℕ) {v : ℕ}
    : ∀ {σ m n rs di sm np ci mot ty body args}
    → List (Tm v) → Vec (Maybe (Tm v)) n → Arm σ m {n} rs di sm np ci mot ty body args → CallNode v → Set
  data EmitsBAt (blk ps : List ℕ) {v : ℕ} (targetCi : ℕ) (fieldArgs : List (Tm v))
    : ∀ {σ m n rs di sm np params idxs mot ci cs bs}
    → Vec (Maybe (Tm v)) n → Brs σ m {n} rs di sm np params idxs mot ci cs bs → CallNode v → Set
  data EmitsM (blk ps : List ℕ) {v : ℕ}
    : ∀ {σ n rs di ixs params P} → Vec (Maybe (Tm v)) n → Mot σ {n} rs di ixs params P → CallNode v → Set

  data EmitsD blk ps {v} where
    -- Maximal in-block call at this application node.
    em-call : ∀ {σ m hd n rs f a q A cok df da ρ i callArgs pᵢ argTm calleeArg}
            → hd ≡ false
            → RecSt.coind rs ≡ false
            → apps (app f a) ≡ (def i , callArgs)
            → elemℕ i blk ≡ true
            → posOf blk ps i ≡ just pᵢ
            → lookupList callArgs pᵢ ≡ ok argTm
            → readVar ρ argTm ≡ just calleeArg
            → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} ρ
                (d-app {f = f} {a = a} {q = q} {A = A} cok df da)
                (callAt i calleeArg)
    em-app-fun : ∀ {σ m hd n rs f a q A cok df da ρ target}
               → EmitsD blk ps ρ df target
               → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} ρ (d-app {f = f} {a = a} {q = q} {A = A} cok df da) target
    em-app-arg : ∀ {σ m hd n rs f a q A cok df da ρ target}
               → EmitsA blk ps ρ da target
               → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} ρ (d-app {f = f} {a = a} {q = q} {A = A} cok df da) target
    em-su : ∀ {σ m hd n rs t da ρ target}
          → EmitsA blk ps ρ da target
          → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {su t} ρ (d-su da) target
    em-lam-dom : ∀ {σ m hd n rs q A t dA dt ρ target}
               → EmitsD blk ps ρ dA target
               → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {lam q A t} ρ (d-lam dA dt) target
    em-lam-body : ∀ {σ m hd n rs q A t dA dt ρ mb target}
                → EmitsD blk ps (mb ∷ ρ) dt target
                → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {lam q A t} ρ (d-lam dA dt) target
    em-pi-dom : ∀ {σ m hd n rs q A B dA dB ρ target}
              → EmitsD blk ps ρ dA target
              → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {pi q A B} ρ (d-pi dA dB) target
    em-pi-cod : ∀ {σ m hd n rs q A B dA dB ρ mb target}
              → EmitsA blk ps (mb ∷ ρ) dB target
              → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {pi q A B} ρ (d-pi dA dB) target
    em-knd-dom : ∀ {σ m hd n rs q A B dA dB ρ target}
               → EmitsD blk ps ρ dA target
               → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {pi q A B} ρ (d-knd dA dB) target
    em-knd-cod : ∀ {σ m hd n rs q A B dA dB ρ mb target}
               → EmitsD blk ps (mb ∷ ρ) dB target
               → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {pi q A B} ρ (d-knd dA dB) target
    em-idt-ty : ∀ {σ m hd n rs A a b dA da db ρ target}
              → EmitsD blk ps ρ dA target
              → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {idt A a b} ρ (d-idt dA da db) target
    em-idt-l : ∀ {σ m hd n rs A a b dA da db ρ target}
             → EmitsA blk ps ρ da target
             → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {idt A a b} ρ (d-idt dA da db) target
    em-idt-r : ∀ {σ m hd n rs A a b dA da db ρ target}
             → EmitsA blk ps ρ db target
             → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {idt A a b} ρ (d-idt dA da db) target
    em-rwt-eq : ∀ {σ m hd n rs eq P t r de dP dt ρ target}
              → EmitsD blk ps ρ de target
              → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {rwt eq P t} ρ (d-rwt {r = r} de dP dt) target
    em-rwt-mot : ∀ {σ m hd n rs eq P t r de dP dt ρ mb target}
               → EmitsD blk ps (mb ∷ ρ) dP target
               → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {rwt eq P t} ρ (d-rwt {r = r} de dP dt) target
    em-rwt-body : ∀ {σ m hd n rs eq P t r de dP dt ρ target}
                → EmitsA blk ps ρ dt target
                → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {rwt eq P t} ρ (d-rwt {r = r} de dP dt) target
    em-ann-ty : ∀ {σ m hd n rs e A dA de ρ target}
              → EmitsD blk ps ρ dA target
              → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {ann e A} ρ (d-ann dA de) target
    em-ann-tm : ∀ {σ m hd n rs e A dA de ρ target}
              → EmitsA blk ps ρ de target
              → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {ann e A} ρ (d-ann dA de) target
    em-prod-l : ∀ {σ m hd n rs A B dA dB ρ target}
              → EmitsA blk ps ρ dA target
              → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {prod A B} ρ (d-prod dA dB) target
    em-prod-r : ∀ {σ m hd n rs A B dA dB ρ target}
              → EmitsA blk ps ρ dB target
              → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {prod A B} ρ (d-prod dA dB) target
    em-pair-l : ∀ {σ m hd n rs a b da db ρ target}
              → EmitsD blk ps ρ da target
              → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {pair a b} ρ (d-pair da db) target
    em-pair-r : ∀ {σ m hd n rs a b da db ρ target}
              → EmitsD blk ps ρ db target
              → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {pair a b} ρ (d-pair da db) target
    em-letp-scrut : ∀ {σ m hd n rs e t de dt ρ target}
                  → EmitsD blk ps ρ de target
                  → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {letp e t} ρ (d-letp de dt) target
    em-letp-body : ∀ {σ m hd n rs e t de dt ρ mb₁ mb₂ target}
                 → EmitsD blk ps (mb₂ ∷ mb₁ ∷ ρ) dt target
                 → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {letp e t} ρ (d-letp de dt) target
    em-nu : ∀ {σ m hd n rs F K nk dF ρ mb target}
          → EmitsA blk ps (mb ∷ ρ) dF target
          → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {nu F} ρ (d-nu {K = K} nk dF) target
    em-unf-seed : ∀ {σ m hd n rs s f ds df ρ target}
                → EmitsD blk ps ρ ds target
                → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {unf s f} ρ (d-unf ds df) target
    em-unf-step : ∀ {σ m hd n rs s f ds df ρ target}
                → EmitsD blk ps ρ df target
                → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {unf s f} ρ (d-unf ds df) target
    em-ucons : ∀ {σ m hd n rs s ds ρ target}
             → EmitsD blk ps ρ ds target
             → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {ucons s} ρ (d-ucons ds) target
    em-mNat-scrut : ∀ {σ m hd n rs e P z s de dP dz ds ρ target}
                  → EmitsA blk ps ρ de target
                  → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {mNat e P z s} ρ (d-mNat de dP dz ds) target
    em-mNat-mot : ∀ {σ m hd n rs e P z s de dP dz ds ρ mb target}
                → EmitsD blk ps (mb ∷ ρ) dP target
                → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {mNat e P z s} ρ (d-mNat de dP dz ds) target
    em-mNat-ze : ∀ {σ m hd n rs e P z s de dP dz ds ρ target}
               → EmitsA blk ps ρ dz target
               → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {mNat e P z s} ρ (d-mNat de dP dz ds) target
    em-mNat-su-free : ∀ {σ m hd n rs e P z s de dP dz ds ρ mb target}
                    → scrutOk rs e ≡ false
                    → EmitsA blk ps (mb ∷ ρ) ds target
                    → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {mNat e P z s} ρ (d-mNat de dP dz ds) target
    em-mNat-su : ∀ {σ m hd n rs e P z s de dP dz ds ρ u target}
               → scrutOk rs e ≡ true
               → readVar ρ e ≡ just (su u)
               → EmitsA blk ps (just u ∷ ρ) ds target
               → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {mNat e P z s} ρ (d-mNat de dP dz ds) target
    em-mEmp-scrut : ∀ {σ m hd n rs e P de dP ρ target}
                  → EmitsA blk ps ρ de target
                  → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {mEmp e P} ρ (d-mEmp de dP) target
    em-mEmp-mot : ∀ {σ m hd n rs e P de dP ρ mb target}
                → EmitsD blk ps (mb ∷ ρ) dP target
                → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {mEmp e P} ρ (d-mEmp de dP) target
    em-mUnit-scrut : ∀ {σ m hd n rs e P u de dP du ρ target}
                   → EmitsA blk ps ρ de target
                   → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {mUnit e P u} ρ (d-mUnit de dP du) target
    em-mUnit-mot : ∀ {σ m hd n rs e P u de dP du ρ mb target}
                 → EmitsD blk ps (mb ∷ ρ) dP target
                 → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {mUnit e P u} ρ (d-mUnit de dP du) target
    em-mUnit-body : ∀ {σ m hd n rs e P u de dP du ρ target}
                  → EmitsA blk ps ρ du target
                  → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {mUnit e P u} ρ (d-mUnit de dP du) target
    em-mData-scrut : ∀ {σ m hd n rs e P ars bs di d params is lk de dM dB ρ target}
                   → EmitsD blk ps ρ de target
                   → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {mData e P ars bs}
                       ρ (d-mData {di = di} {d = d} {params = params} {is = is} lk de dM dB) target
    em-mData-mot : ∀ {σ m hd n rs e P ars bs di d params is lk de dM dB ρ target}
                 → EmitsM blk ps ρ dM target
                 → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {mData e P ars bs}
                     ρ (d-mData {di = di} {d = d} {params = params} {is = is} lk de dM dB) target
    em-mData-free : ∀ {σ m hd n rs e P ars bs di d params is lk de dM dB ρ target}
                  → scrutOk rs e ≡ false
                  → EmitsBFree blk ps ρ dB target
                  → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {mData e P ars bs}
                      ρ (d-mData {di = di} {d = d} {params = params} {is = is} lk de dM dB) target
    em-mData-ctor : ∀ {σ m hd n rs e P ars bs di d params is lk de dM dB ρ ci fieldArgs target}
                  → scrutOk rs e ≡ true
                  → readVar ρ e ≡ just (appsFrom (ctor di ci) fieldArgs)
                  → EmitsBAt blk ps ci fieldArgs ρ dB target
                  → EmitsD blk ps {v} {σ} {m} {hd} {n} {rs} {mData e P ars bs}
                      ρ (d-mData {di = di} {d = d} {params = params} {is = is} lk de dM dB) target

  data EmitsA blk ps {v} where
    ema-else : ∀ {σ m n rs e T cf d ρ target}
             → EmitsD blk ps ρ d target
             → EmitsA blk ps {v} {σ} {m} {n} {rs} {e} {T} ρ (at-else cf d) target
    ema-lam-dom : ∀ {σ m n rs q A t T q′ A′ B cv dA dt ρ target}
                → EmitsD blk ps ρ dA target
                → EmitsA blk ps {v} {σ} {m} {n} {rs} {lam q A t} {T}
                    ρ (at-lam {q′ = q′} {A′ = A′} {B = B} cv dA dt) target
    ema-lam-body : ∀ {σ m n rs q A t T q′ A′ B cv dA dt ρ mb target}
                 → EmitsA blk ps (mb ∷ ρ) dt target
                 → EmitsA blk ps {v} {σ} {m} {n} {rs} {lam q A t} {T}
                     ρ (at-lam {q′ = q′} {A′ = A′} {B = B} cv dA dt) target
    ema-lam-conv : ∀ {σ m n rs q A t T d ρ target}
                 → EmitsD blk ps ρ d target
                 → EmitsA blk ps {v} {σ} {m} {n} {rs} {lam q A t} {T} ρ (at-lam-conv d) target
    ema-pair-l : ∀ {σ m n rs a b T A B cv da db ρ target}
               → EmitsA blk ps ρ da target
               → EmitsA blk ps {v} {σ} {m} {n} {rs} {pair a b} {T}
                   ρ (at-pair {A = A} {B = B} cv da db) target
    ema-pair-r : ∀ {σ m n rs a b T A B cv da db ρ target}
               → EmitsA blk ps ρ db target
               → EmitsA blk ps {v} {σ} {m} {n} {rs} {pair a b} {T}
                   ρ (at-pair {A = A} {B = B} cv da db) target
    ema-letp-scrut : ∀ {σ m n rs e t T de dt ρ target}
                   → EmitsD blk ps ρ de target
                   → EmitsA blk ps {v} {σ} {m} {n} {rs} {letp e t} {T} ρ (at-letp de dt) target
    ema-letp-body : ∀ {σ m n rs e t T de dt ρ mb₁ mb₂ target}
                  → EmitsA blk ps (mb₂ ∷ mb₁ ∷ ρ) dt target
                  → EmitsA blk ps {v} {σ} {m} {n} {rs} {letp e t} {T} ρ (at-letp de dt) target
    -- Unfold: seeds are always walked; step bodies are walked outside the
    -- coinductive family guard (fam ≡ false), matching CallsA.
    ema-unf-lam-inf-seed : ∀ {σ m n rs seed q A t T S goal fam ug ds dt ρ target}
                         → EmitsD blk ps ρ ds target
                         → EmitsA blk ps {v} {σ} {m} {n} {rs} {unf seed (lam q A t)} {T}
                             ρ (at-unf-lam-inf {S = S} {goal = goal} {fam = fam} ug ds dt) target
    ema-unf-lam-inf-step : ∀ {σ m n rs seed q A t T S goal ug ds dt ρ mb target}
                         → EmitsA blk ps (mb ∷ ρ) dt target
                         → EmitsA blk ps {v} {σ} {m} {n} {rs} {unf seed (lam q A t)} {T}
                             ρ (at-unf-lam-inf {S = S} {goal = goal} {fam = false} ug ds dt) target
    ema-unf-lam-chk-seed : ∀ {σ m n rs seed q A t T goal fam ug ds dt ρ target}
                         → EmitsA blk ps ρ ds target
                         → EmitsA blk ps {v} {σ} {m} {n} {rs} {unf seed (lam q A t)} {T}
                             ρ (at-unf-lam-chk {goal = goal} {fam = fam} ug ds dt) target
    ema-unf-lam-chk-step : ∀ {σ m n rs seed q A t T goal ug ds dt ρ mb target}
                         → EmitsA blk ps (mb ∷ ρ) dt target
                         → EmitsA blk ps {v} {σ} {m} {n} {rs} {unf seed (lam q A t)} {T}
                             ρ (at-unf-lam-chk {goal = goal} {fam = false} ug ds dt) target
    ema-unf-seed : ∀ {σ m n rs seed f T S goal fam nl ug ds df ρ target}
                 → EmitsD blk ps ρ ds target
                 → EmitsA blk ps {v} {σ} {m} {n} {rs} {unf seed f} {T}
                     ρ (at-unf {S = S} {goal = goal} {fam = fam} nl ug ds df) target
    ema-unf-step : ∀ {σ m n rs seed f T S goal nl ug ds df ρ target}
                 → EmitsA blk ps ρ df target
                 → EmitsA blk ps {v} {σ} {m} {n} {rs} {unf seed f} {T}
                     ρ (at-unf {S = S} {goal = goal} {fam = false} nl ug ds df) target

  data EmitsRFree blk ps {v} where
    emrf-end : ∀ {σ m n rs di sm np ci mot ty body args ip da ρ target}
             → EmitsA blk ps ρ da target
             → EmitsRFree blk ps {v} {σ} {m} {n} {rs} {di} {sm} {np} {ci} {mot} {ty} {body} {args}
                 ρ (aw-end ip da) target
    emrf-dom : ∀ {σ m n rs di sm np ci mot q A B q′ A′ t args dA arm ρ target}
             → EmitsD blk ps ρ dA target
             → EmitsRFree blk ps {v} {σ} {m} {n} {rs} {di} {sm} {np} {ci} {mot} {pi q A B} {lam q′ A′ t} {args}
                 ρ (aw-pi dA arm) target
    emrf-body : ∀ {σ m n rs di sm np ci mot q A B q′ A′ t args dA arm ρ mb target}
              → EmitsRFree blk ps (mb ∷ ρ) arm target
              → EmitsRFree blk ps {v} {σ} {m} {n} {rs} {di} {sm} {np} {ci} {mot} {pi q A B} {lam q′ A′ t} {args}
                  ρ (aw-pi dA arm) target

  data EmitsBFree blk ps {v} where
    embf-clash : ∀ {σ m n rs di sm np params idxs mot ci c cs b bs rest it cl al tail ρ target}
               → EmitsBFree blk ps ρ tail target
               → EmitsBFree blk ps {v} {σ} {m} {n} {rs} {di} {sm} {np} {params} {idxs} {mot} {ci} {c ∷ cs} {b ∷ bs}
                   ρ (brs-clash {rest = rest} it cl al tail) target
    embf-here : ∀ {σ m n rs di sm np params idxs mot ci c cs b bs rest it arm tail ρ target}
              → EmitsRFree blk ps ρ arm target
              → EmitsBFree blk ps {v} {σ} {m} {n} {rs} {di} {sm} {np} {params} {idxs} {mot} {ci} {c ∷ cs} {b ∷ bs}
                  ρ (brs-live {rest = rest} it arm tail) target
    embf-there : ∀ {σ m n rs di sm np params idxs mot ci c cs b bs rest it arm tail ρ target}
               → EmitsBFree blk ps ρ tail target
               → EmitsBFree blk ps {v} {σ} {m} {n} {rs} {di} {sm} {np} {params} {idxs} {mot} {ci} {c ∷ cs} {b ∷ bs}
                   ρ (brs-live {rest = rest} it arm tail) target

  data EmitsRAt blk ps {v} where
    emra-end : ∀ {σ m n rs di sm np ci mot ty body args ip da ρ target}
             → EmitsA blk ps ρ da target
             → EmitsRAt blk ps {v} {σ} {m} {n} {rs} {di} {sm} {np} {ci} {mot} {ty} {body} {args}
                 [] ρ (aw-end ip da) target
    emra-dom : ∀ {σ m n rs di sm np ci mot q A B q′ A′ t args dA arm u us ρ target}
             → EmitsD blk ps ρ dA target
             → EmitsRAt blk ps {v} {σ} {m} {n} {rs} {di} {sm} {np} {ci} {mot} {pi q A B} {lam q′ A′ t} {args}
                 (u ∷ us) ρ (aw-pi dA arm) target
    emra-body : ∀ {σ m n rs di sm np ci mot q A B q′ A′ t args dA arm u us ρ target}
              → EmitsRAt blk ps us (just u ∷ ρ) arm target
              → EmitsRAt blk ps {v} {σ} {m} {n} {rs} {di} {sm} {np} {ci} {mot} {pi q A B} {lam q′ A′ t} {args}
                  (u ∷ us) ρ (aw-pi dA arm) target

  data EmitsBAt blk ps {v} targetCi fieldArgs where
    emba-clash : ∀ {σ m n rs di sm np params idxs mot ci c cs b bs rest it cl al tail ρ target}
               → EmitsBAt blk ps targetCi fieldArgs ρ tail target
               → EmitsBAt blk ps {v} targetCi fieldArgs {σ} {m} {n} {rs} {di} {sm} {np} {params} {idxs} {mot} {ci} {c ∷ cs} {b ∷ bs}
                   ρ (brs-clash {rest = rest} it cl al tail) target
    emba-here : ∀ {σ m n rs di sm np params idxs mot c cs b bs rest it arm tail ρ target}
              → EmitsRAt blk ps fieldArgs ρ arm target
              → EmitsBAt blk ps {v} targetCi fieldArgs {σ} {m} {n} {rs} {di} {sm} {np} {params} {idxs} {mot} {targetCi} {c ∷ cs} {b ∷ bs}
                  ρ (brs-live {rest = rest} it arm tail) target
    emba-there : ∀ {σ m n rs di sm np params idxs mot ci c cs b bs rest it arm tail ρ target}
               → EmitsBAt blk ps targetCi fieldArgs ρ tail target
               → EmitsBAt blk ps {v} targetCi fieldArgs {σ} {m} {n} {rs} {di} {sm} {np} {params} {idxs} {mot} {ci} {c ∷ cs} {b ∷ bs}
                   ρ (brs-live {rest = rest} it arm tail) target

  data EmitsM blk ps {v} where
    emm-[] : ∀ {σ n rs di params P d ρ mb target}
           → EmitsD blk ps (mb ∷ ρ) d target
           → EmitsM blk ps {v} {σ} {n} {rs} {di} {[]} {params} {P} ρ (mot-[] d) target
    emm-∷ : ∀ {σ n rs di q T rest params P da ρ mb target}
          → EmitsA blk ps (mb ∷ ρ) da target
          → EmitsM blk ps {v} {σ} {n} {rs} {di} {(q , T) ∷ rest} {params} {P} ρ (mot-∷ da) target

-- Leading-parameter peeling down to position k, binding the k-th leading
-- λ parameter to callerArg and including any calls in the leading binder
-- annotations as well as the body.
mutual
  data PeelD (blk ps : List ℕ) {v : ℕ} (callerArg : Tm v)
    : ∀ {σ m n rs t} → ℕ → Vec (Maybe (Tm v)) n → Descends σ m false {n} rs t → CallNode v → Set where
    pd-dom : ∀ {σ m n rs q A t k dA dt ρ target}
           → EmitsD blk ps ρ dA target
           → PeelD blk ps {v} callerArg {σ} {m} {n} {rs} {lam q A t} k ρ (d-lam dA dt) target
    pd-hit : ∀ {σ m n rs q A t dA dt ρ target}
           → EmitsD blk ps (just callerArg ∷ ρ) dt target
           → PeelD blk ps {v} callerArg {σ} {m} {n} {rs} {lam q A t} zero ρ (d-lam dA dt) target
    pd-step : ∀ {σ m n rs q A t k dA dt ρ mb target}
            → PeelD blk ps callerArg k (mb ∷ ρ) dt target
            → PeelD blk ps {v} callerArg {σ} {m} {n} {rs} {lam q A t} (suc k) ρ (d-lam dA dt) target

  data PeelA (blk ps : List ℕ) {v : ℕ} (callerArg : Tm v)
    : ∀ {σ m n rs e T} → ℕ → Vec (Maybe (Tm v)) n → At σ m {n} rs e T → CallNode v → Set where
    pa-conv : ∀ {σ m n rs q A t T k d ρ target}
            → PeelD blk ps callerArg k ρ d target
            → PeelA blk ps {v} callerArg {σ} {m} {n} {rs} {lam q A t} {T} k ρ (at-lam-conv d) target
    pa-dom : ∀ {σ m n rs q A t T q′ A′ B k cv dA dt ρ target}
           → EmitsD blk ps ρ dA target
           → PeelA blk ps {v} callerArg {σ} {m} {n} {rs} {lam q A t} {T} k ρ
               (at-lam {q′ = q′} {A′ = A′} {B = B} cv dA dt) target
    pa-hit : ∀ {σ m n rs q A t T q′ A′ B cv dA dt ρ target}
           → EmitsA blk ps (just callerArg ∷ ρ) dt target
           → PeelA blk ps {v} callerArg {σ} {m} {n} {rs} {lam q A t} {T} zero ρ
               (at-lam {q′ = q′} {A′ = A′} {B = B} cv dA dt) target
    pa-step : ∀ {σ m n rs q A t T q′ A′ B k cv dA dt ρ mb target}
            → PeelA blk ps callerArg k (mb ∷ ρ) dt target
            → PeelA blk ps {v} callerArg {σ} {m} {n} {rs} {lam q A t} {T} (suc k) ρ
                (at-lam {q′ = q′} {A′ = A′} {B = B} cv dA dt) target

-- Walks of an accepted block: every member j ∈ blk has an At derivation
-- at defRec σ j ps with component σ j ≡ blk.
BlockWalks : Sig → List ℕ → List ℕ → Set
BlockWalks σ blk ps = ∀ j → elemℕ j blk ≡ true → MemberCert σ blk ps j

-- One inter-definition call step inside the block: calleeNode is invoked
-- during callerNode's walked body.
data BlockCall {σ : Sig} {blk ps : List ℕ} (bw : BlockWalks σ blk ps) {v : ℕ}
  : CallNode v → CallNode v → Set where
  mkBlockCall : ∀ {s callerArg calleeNode pₛ}
              → (el : elemℕ s blk ≡ true)
              → posOf blk ps s ≡ just pₛ
              → PeelA blk ps callerArg pₛ [] (MemberCert.walk (bw s el)) calleeNode
              → BlockCall bw calleeNode (callAt s callerArg)

------------------------------------------------------------------------
-- Proof that every BlockCall lowers callMeasure in Lex<.
------------------------------------------------------------------------

-- RecSt projections for nextArg, smaller, and recOk across lamRec / extRec.
private
  stepArg′ : Maybe ℕ → Maybe ℕ
  stepArg′ (just (suc k)) = just k
  stepArg′ _              = nothing

  isArg′ : Maybe ℕ → Bool
  isArg′ (just zero) = true
  isArg′ _           = false

lamRec-poss : ∀ {n} (rs : RecSt n) → RecSt.poss (lamRec rs) ≡ RecSt.poss rs
lamRec-poss rs = go rs refl
  where
  go : ∀ r → r ≡ rs → RecSt.poss (lamRec r) ≡ RecSt.poss rs
  go (recst _ p _ _ _ _ _) refl = refl

lamRec-nextArg : ∀ {n} (rs : RecSt n)
  → RecSt.nextArg (lamRec rs) ≡ stepArg′ (RecSt.nextArg rs)
lamRec-nextArg rs = go rs refl
  where
  go : ∀ r → r ≡ rs → RecSt.nextArg (lamRec r) ≡ stepArg′ (RecSt.nextArg rs)
  go (recst _ _ nothing        _ _ _ _) refl = refl
  go (recst _ _ (just zero)    _ _ _ _) refl = refl
  go (recst _ _ (just (suc _)) _ _ _ _) refl = refl

lamRec-smaller : ∀ {n} (rs : RecSt n)
  → RecSt.smaller (lamRec rs) ≡ (false ∷ RecSt.smaller rs)
lamRec-smaller rs = go rs refl
  where
  go : ∀ r → r ≡ rs → RecSt.smaller (lamRec r) ≡ (false ∷ RecSt.smaller rs)
  go (recst _ _ _ sm _ _ _) refl = refl

lamRec-recOk : ∀ {n} (rs : RecSt n)
  → RecSt.recOk (lamRec rs) ≡ (isArg′ (RecSt.nextArg rs) ∷ RecSt.recOk rs)
lamRec-recOk rs = go rs refl
  where
  go : ∀ r → r ≡ rs → RecSt.recOk (lamRec r) ≡ (isArg′ (RecSt.nextArg rs) ∷ RecSt.recOk rs)
  go (recst _ _ nothing        _ _ _ _) refl = refl
  go (recst _ _ (just zero)    _ _ _ _) refl = refl
  go (recst _ _ (just (suc _)) _ _ _ _) refl = refl

extRec-poss : ∀ {n} (rs : RecSt n) b c → RecSt.poss (extRec rs b c) ≡ RecSt.poss rs
extRec-poss rs b c = go rs refl
  where
  go : ∀ r → r ≡ rs → RecSt.poss (extRec r b c) ≡ RecSt.poss rs
  go (recst _ p _ _ _ _ _) refl = refl

extRec-nextArg : ∀ {n} (rs : RecSt n) b c → RecSt.nextArg (extRec rs b c) ≡ nothing
extRec-nextArg rs b c = go rs refl
  where
  go : ∀ r → r ≡ rs → RecSt.nextArg (extRec r b c) ≡ nothing
  go (recst _ _ _ _ _ _ _) refl = refl

extRec-smaller : ∀ {n} (rs : RecSt n) b c
  → RecSt.smaller (extRec rs b c) ≡ (b ∷ RecSt.smaller rs)
extRec-smaller rs b c = go rs refl
  where
  go : ∀ r → r ≡ rs → RecSt.smaller (extRec r b c) ≡ (b ∷ RecSt.smaller rs)
  go (recst _ _ _ sm _ _ _) refl = refl

extRec-recOk : ∀ {n} (rs : RecSt n) b c
  → RecSt.recOk (extRec rs b c) ≡ (c ∷ RecSt.recOk rs)
extRec-recOk rs b c = go rs refl
  where
  go : ∀ r → r ≡ rs → RecSt.recOk (extRec r b c) ≡ (c ∷ RecSt.recOk rs)
  go (recst _ _ _ _ rok _ _) refl = refl

-- Before the recursive parameter is bound, every variable has smaller and
-- recOk clear; any λ-free leading binder domain therefore emits no in-block call.
record ClearVars {n} (blk : List ℕ) (rs : RecSt n) : Set where
  field
    blkEq   : RecSt.block rs ≡ blk
    coindEq : RecSt.coind rs ≡ false
    noSmall : ∀ (x : Fin n) → lookup (RecSt.smaller rs) x ≡ false
    noOk    : ∀ (x : Fin n) → lookup (RecSt.recOk rs) x ≡ false

clearVars-ext : ∀ {n} {blk : List ℕ} {rs : RecSt n}
  → ClearVars blk rs → ClearVars blk (extRec rs false false)
clearVars-ext {rs = rs} cv = record
  { blkEq   = trans (extRec-block rs false false) (ClearVars.blkEq cv)
  ; coindEq = trans (extRec-coind rs false false) (ClearVars.coindEq cv)
  ; noSmall = goSm (RecSt.smaller (extRec rs false false)) (extRec-smaller rs false false)
  ; noOk    = goOk (RecSt.recOk (extRec rs false false)) (extRec-recOk rs false false)
  }
  where
  goSm : ∀ (v : Vec Bool _) → v ≡ (false ∷ RecSt.smaller rs) → ∀ x → lookup v x ≡ false
  goSm .(false ∷ RecSt.smaller rs) refl fzero    = refl
  goSm .(false ∷ RecSt.smaller rs) refl (fsuc x) = ClearVars.noSmall cv x

  goOk : ∀ (v : Vec Bool _) → v ≡ (false ∷ RecSt.recOk rs) → ∀ x → lookup v x ≡ false
  goOk .(false ∷ RecSt.recOk rs) refl fzero    = refl
  goOk .(false ∷ RecSt.recOk rs) refl (fsuc x) = ClearVars.noOk cv x

clearVars-scrutFalse : ∀ {n} {blk : List ℕ} {rs : RecSt n} (e : Tm n)
  → ClearVars blk rs → scrutOk rs e ≡ false
clearVars-scrutFalse (var x) cv
  rewrite ClearVars.noOk cv x | ClearVars.noSmall cv x = refl
clearVars-scrutFalse typ _ = refl
clearVars-scrutFalse (pi _ _ _) _ = refl
clearVars-scrutFalse (lam _ _ _) _ = refl
clearVars-scrutFalse (app _ _) _ = refl
clearVars-scrutFalse nat _ = refl
clearVars-scrutFalse ze _ = refl
clearVars-scrutFalse (su _) _ = refl
clearVars-scrutFalse unit _ = refl
clearVars-scrutFalse one _ = refl
clearVars-scrutFalse empty _ = refl
clearVars-scrutFalse (dty _) _ = refl
clearVars-scrutFalse (ctor _ _) _ = refl
clearVars-scrutFalse (mData _ _ _ _) _ = refl
clearVars-scrutFalse (mNat _ _ _ _) _ = refl
clearVars-scrutFalse (mEmp _ _) _ = refl
clearVars-scrutFalse (mUnit _ _ _) _ = refl
clearVars-scrutFalse (idt _ _ _) _ = refl
clearVars-scrutFalse rfl _ = refl
clearVars-scrutFalse (rwt _ _ _) _ = refl
clearVars-scrutFalse (def _) _ = refl
clearVars-scrutFalse (ann _ _) _ = refl
clearVars-scrutFalse (prod _ _) _ = refl
clearVars-scrutFalse (pair _ _) _ = refl
clearVars-scrutFalse (letp _ _) _ = refl
clearVars-scrutFalse (nu _) _ = refl
clearVars-scrutFalse (unf _ _) _ = refl
clearVars-scrutFalse (ucons _) _ = refl
clearVars-scrutFalse i64 _ = refl
clearVars-scrutFalse f32ty _ = refl
clearVars-scrutFalse (tensor _ _) _ = refl
clearVars-scrutFalse (addi _ _) _ = refl
clearVars-scrutFalse (muli _ _) _ = refl
clearVars-scrutFalse (addt _ _) _ = refl
clearVars-scrutFalse (toi64 _) _ = refl
clearVars-scrutFalse (packi _ _) _ = refl
clearVars-scrutFalse (word _ _) _ = refl
clearVars-scrutFalse (f32 _ _) _ = refl
clearVars-scrutFalse ivl _ = refl
clearVars-scrutFalse i0 _ = refl
clearVars-scrutFalse i1 _ = refl
clearVars-scrutFalse (pathP _ _ _) _ = refl
clearVars-scrutFalse (plam _) _ = refl
clearVars-scrutFalse (papp _ _) _ = refl
clearVars-scrutFalse (coe _ _ _ _) _ = refl
clearVars-scrutFalse (hcom _ _ _ _ _ _ _) _ = refl
clearVars-scrutFalse (trunc _) _ = refl
clearVars-scrutFalse (tinc _) _ = refl
clearVars-scrutFalse (tsquash _ _ _) _ = refl
clearVars-scrutFalse (trec _ _ _ _ _) _ = refl

clearVars-ext-scrut : ∀ {n} {blk : List ℕ} {rs : RecSt n} (e : Tm n)
  → ClearVars blk rs
  → ClearVars blk (extRec rs (scrutOk rs e) (scrutOk rs e))
clearVars-ext-scrut {blk = blk} {rs = rs} e cv =
  subst (λ b → ClearVars blk (extRec rs b b))
        (sym (clearVars-scrutFalse e cv))
        (clearVars-ext cv)

mutual
  noCall-noLamD : ∀ {blk ps v σ m hd n rs t} {ρ : Vec (Maybe (Tm v)) n}
    {δ : Descends σ m hd {n} rs t} {target : CallNode v}
    → ClearVars blk rs
    → hasLam t ≡ false
    → EmitsD blk ps ρ δ target
    → ⊥
  noCall-noLamD {blk = blk} {rs = rs} cv nl
    (em-call {m = m} {f = f} {a = a} {cok = cok} {i = i} {callArgs = callArgs} hdf _ spEq i∈ _ _ _)
    with subst (DescHead rs) spEq
               (app-descend m _ rs (app f a) (ClearVars.coindEq cv) hdf cok)
  ... | dh-out out =
    let i∉ = subst (λ b → elemℕ i b ≡ false) (ClearVars.blkEq cv) out
    in false≢true (trans (sym i∉) i∈)
  ... | dh-ndef ()
  ... | dh-in _ _ _ (da-small x smEq) =
    false≢true (trans (sym (ClearVars.noSmall cv x)) smEq)
  ... | dh-in _ _ _ (da-early x _ okEq _ _ _) =
    false≢true (trans (sym (ClearVars.noOk cv x)) okEq)
  noCall-noLamD cv nl (em-app-fun em) =
    noCall-noLamD cv (proj₁ (∨-false-elim nl)) em
  noCall-noLamD cv nl (em-app-arg em) =
    noCall-noLamA cv (proj₂ (∨-false-elim nl)) em
  noCall-noLamD cv nl (em-su em) = noCall-noLamA cv nl em
  noCall-noLamD _  () (em-lam-dom _)
  noCall-noLamD _  () (em-lam-body _)
  noCall-noLamD cv nl (em-pi-dom em) =
    noCall-noLamD cv (proj₁ (∨-false-elim nl)) em
  noCall-noLamD cv nl (em-pi-cod em) =
    noCall-noLamA (clearVars-ext cv) (proj₂ (∨-false-elim nl)) em
  noCall-noLamD cv nl (em-knd-dom em) =
    noCall-noLamD cv (proj₁ (∨-false-elim nl)) em
  noCall-noLamD cv nl (em-knd-cod em) =
    noCall-noLamD (clearVars-ext cv) (proj₂ (∨-false-elim nl)) em
  noCall-noLamD {t = idt A a b} cv nl (em-idt-ty em) =
    noCall-noLamD cv (proj₁ (∨-false₃ (hasLam A) (hasLam a) (hasLam b) nl)) em
  noCall-noLamD {t = idt A a b} cv nl (em-idt-l em) =
    noCall-noLamA cv (proj₁ (proj₂ (∨-false₃ (hasLam A) (hasLam a) (hasLam b) nl))) em
  noCall-noLamD {t = idt A a b} cv nl (em-idt-r em) =
    noCall-noLamA cv (proj₂ (proj₂ (∨-false₃ (hasLam A) (hasLam a) (hasLam b) nl))) em
  noCall-noLamD {t = rwt e P t} cv nl (em-rwt-eq em) =
    noCall-noLamD cv (proj₁ (∨-false₃ (hasLam e) (hasLam P) (hasLam t) nl)) em
  noCall-noLamD {t = rwt e P t} cv nl (em-rwt-mot em) =
    noCall-noLamD (clearVars-ext cv) (proj₁ (proj₂ (∨-false₃ (hasLam e) (hasLam P) (hasLam t) nl))) em
  noCall-noLamD {t = rwt e P t} cv nl (em-rwt-body em) =
    noCall-noLamA cv (proj₂ (proj₂ (∨-false₃ (hasLam e) (hasLam P) (hasLam t) nl))) em
  noCall-noLamD cv nl (em-ann-ty em) =
    noCall-noLamD cv (proj₂ (∨-false-elim nl)) em
  noCall-noLamD cv nl (em-ann-tm em) =
    noCall-noLamA cv (proj₁ (∨-false-elim nl)) em
  noCall-noLamD cv nl (em-prod-l em) =
    noCall-noLamA cv (proj₁ (∨-false-elim nl)) em
  noCall-noLamD cv nl (em-prod-r em) =
    noCall-noLamA cv (proj₂ (∨-false-elim nl)) em
  noCall-noLamD cv nl (em-pair-l em) =
    noCall-noLamD cv (proj₁ (∨-false-elim nl)) em
  noCall-noLamD cv nl (em-pair-r em) =
    noCall-noLamD cv (proj₂ (∨-false-elim nl)) em
  noCall-noLamD cv nl (em-letp-scrut em) =
    noCall-noLamD cv (proj₁ (∨-false-elim nl)) em
  noCall-noLamD cv nl (em-letp-body em) =
    noCall-noLamD (clearVars-ext (clearVars-ext cv)) (proj₂ (∨-false-elim nl)) em
  noCall-noLamD cv nl (em-nu em) = noCall-noLamA (clearVars-ext cv) nl em
  noCall-noLamD cv nl (em-unf-seed em) =
    noCall-noLamD cv (proj₁ (∨-false-elim nl)) em
  noCall-noLamD cv nl (em-unf-step em) =
    noCall-noLamD cv (proj₂ (∨-false-elim nl)) em
  noCall-noLamD cv nl (em-ucons em) = noCall-noLamD cv nl em
  noCall-noLamD {t = mNat e P z s} cv nl (em-mNat-scrut em) =
    noCall-noLamA cv (proj₁ (∨-false₄ (hasLam e) (hasLam P) (hasLam z) (hasLam s) nl)) em
  noCall-noLamD {t = mNat e P z s} cv nl (em-mNat-mot em) =
    noCall-noLamD (clearVars-ext cv)
      (proj₁ (proj₂ (∨-false₄ (hasLam e) (hasLam P) (hasLam z) (hasLam s) nl))) em
  noCall-noLamD {t = mNat e P z s} cv nl (em-mNat-ze em) =
    noCall-noLamA cv
      (proj₁ (proj₂ (proj₂ (∨-false₄ (hasLam e) (hasLam P) (hasLam z) (hasLam s) nl)))) em
  noCall-noLamD {t = mNat e P z s} cv nl (em-mNat-su-free _ em) =
    noCall-noLamA (clearVars-ext-scrut e cv)
      (proj₂ (proj₂ (proj₂ (∨-false₄ (hasLam e) (hasLam P) (hasLam z) (hasLam s) nl)))) em
  noCall-noLamD {t = mNat e _ _ _} cv _ (em-mNat-su scOk _ _) =
    false≢true (trans (sym (clearVars-scrutFalse e cv)) scOk)
  noCall-noLamD cv nl (em-mEmp-scrut em) =
    noCall-noLamA cv (proj₁ (∨-false-elim nl)) em
  noCall-noLamD cv nl (em-mEmp-mot em) =
    noCall-noLamD (clearVars-ext cv) (proj₂ (∨-false-elim nl)) em
  noCall-noLamD {t = mUnit e P u} cv nl (em-mUnit-scrut em) =
    noCall-noLamA cv (proj₁ (∨-false₃ (hasLam e) (hasLam P) (hasLam u) nl)) em
  noCall-noLamD {t = mUnit e P u} cv nl (em-mUnit-mot em) =
    noCall-noLamD (clearVars-ext cv) (proj₁ (proj₂ (∨-false₃ (hasLam e) (hasLam P) (hasLam u) nl))) em
  noCall-noLamD {t = mUnit e P u} cv nl (em-mUnit-body em) =
    noCall-noLamA cv (proj₂ (proj₂ (∨-false₃ (hasLam e) (hasLam P) (hasLam u) nl))) em
  noCall-noLamD {t = mData e P _ bs} cv nl (em-mData-scrut em) =
    noCall-noLamD cv (proj₁ (∨-false₃ (hasLam e) (hasLam P) (hasLamList bs) nl)) em
  noCall-noLamD {t = mData e P _ bs} cv nl (em-mData-mot em) =
    noCall-noLamM cv (proj₁ (proj₂ (∨-false₃ (hasLam e) (hasLam P) (hasLamList bs) nl))) em
  noCall-noLamD {t = mData e P _ bs} cv nl (em-mData-free _ em) =
    noCall-noLamBF cv (proj₂ (proj₂ (∨-false₃ (hasLam e) (hasLam P) (hasLamList bs) nl))) em
  noCall-noLamD {t = mData e _ _ _} cv _ (em-mData-ctor scOk _ _) =
    false≢true (trans (sym (clearVars-scrutFalse e cv)) scOk)

  noCall-noLamA : ∀ {blk ps v σ m n rs e T} {ρ : Vec (Maybe (Tm v)) n}
    {δ : At σ m {n} rs e T} {target : CallNode v}
    → ClearVars blk rs
    → hasLam e ≡ false
    → EmitsA blk ps ρ δ target
    → ⊥
  noCall-noLamA cv nl (ema-else em) = noCall-noLamD cv nl em
  noCall-noLamA _  () (ema-lam-dom _)
  noCall-noLamA _  () (ema-lam-body _)
  noCall-noLamA _  () (ema-lam-conv _)
  noCall-noLamA cv nl (ema-pair-l em) =
    noCall-noLamA cv (proj₁ (∨-false-elim nl)) em
  noCall-noLamA cv nl (ema-pair-r em) =
    noCall-noLamA cv (proj₂ (∨-false-elim nl)) em
  noCall-noLamA cv nl (ema-letp-scrut em) =
    noCall-noLamD cv (proj₁ (∨-false-elim nl)) em
  noCall-noLamA cv nl (ema-letp-body em) =
    noCall-noLamA (clearVars-ext (clearVars-ext cv)) (proj₂ (∨-false-elim nl)) em
  noCall-noLamA {e = unf seed _} _ nl (ema-unf-lam-inf-seed _)
    with ∨-false-elim {a = hasLam seed} {b = true} nl
  ... | _ , ()
  noCall-noLamA {e = unf seed _} _ nl (ema-unf-lam-inf-step _)
    with ∨-false-elim {a = hasLam seed} {b = true} nl
  ... | _ , ()
  noCall-noLamA {e = unf seed _} _ nl (ema-unf-lam-chk-seed _)
    with ∨-false-elim {a = hasLam seed} {b = true} nl
  ... | _ , ()
  noCall-noLamA {e = unf seed _} _ nl (ema-unf-lam-chk-step _)
    with ∨-false-elim {a = hasLam seed} {b = true} nl
  ... | _ , ()
  noCall-noLamA cv nl (ema-unf-seed em) =
    noCall-noLamD cv (proj₁ (∨-false-elim nl)) em
  noCall-noLamA cv nl (ema-unf-step em) =
    noCall-noLamA cv (proj₂ (∨-false-elim nl)) em

  noCall-noLamRF : ∀ {blk ps v σ m n rs di sm np ci mot ty body args}
    {ρ : Vec (Maybe (Tm v)) n}
    {δ : Arm σ m {n} rs di sm np ci mot ty body args} {target : CallNode v}
    → ClearVars blk rs
    → hasLam body ≡ false
    → EmitsRFree blk ps ρ δ target
    → ⊥
  noCall-noLamRF cv nl (emrf-end em) = noCall-noLamA cv nl em
  noCall-noLamRF _  () (emrf-dom _)
  noCall-noLamRF _  () (emrf-body _)

  noCall-noLamBF : ∀ {blk ps v σ m n rs di sm np params idxs mot ci cs bs}
    {ρ : Vec (Maybe (Tm v)) n}
    {δ : Brs σ m {n} rs di sm np params idxs mot ci cs bs} {target : CallNode v}
    → ClearVars blk rs
    → hasLamList bs ≡ false
    → EmitsBFree blk ps ρ δ target
    → ⊥
  noCall-noLamBF cv nl (embf-clash em) =
    noCall-noLamBF cv (proj₂ (∨-false-elim nl)) em
  noCall-noLamBF cv nl (embf-here em) =
    noCall-noLamRF cv (proj₁ (∨-false-elim nl)) em
  noCall-noLamBF cv nl (embf-there em) =
    noCall-noLamBF cv (proj₂ (∨-false-elim nl)) em

  noCall-noLamM : ∀ {blk ps v σ n rs di ixs params P}
    {ρ : Vec (Maybe (Tm v)) n}
    {δ : Mot σ {n} rs di ixs params P} {target : CallNode v}
    → ClearVars blk rs
    → hasLam P ≡ false
    → EmitsM blk ps ρ δ target
    → ⊥
  noCall-noLamM cv nl (emm-[] em) = noCall-noLamD (clearVars-ext cv) nl em
  noCall-noLamM cv nl (emm-∷ em)  = noCall-noLamA (clearVars-ext cv) nl em

-- Environment invariant once caller s's recursive parameter is bound to
-- callerArg and nextArg is nothing.
record EnvInv {v n : ℕ} (s : ℕ) (blk ps : List ℕ) (callerArg : Tm v)
              (rs : RecSt n) (ρ : Vec (Maybe (Tm v)) n) : Set where
  field
    selfEq  : RecSt.self rs ≡ just s
    possEq  : RecSt.poss rs ≡ ps
    blkEq   : RecSt.block rs ≡ blk
    coindEq : RecSt.coind rs ≡ false
    nextEq  : RecSt.nextArg rs ≡ nothing
    smallInv : ∀ (x : Fin n) → lookup (RecSt.smaller rs) x ≡ true
             → ∃ λ w → lookup ρ x ≡ just w × tmSize w < tmSize callerArg
    okInv    : ∀ (x : Fin n)
             → lookup (RecSt.recOk rs) x ≡ true
             → lookup (RecSt.smaller rs) x ≡ false
             → lookup ρ x ≡ just callerArg

envInv-lam : ∀ {v n s blk ps callerArg} {rs : RecSt n} {ρ : Vec (Maybe (Tm v)) n}
  → (mb : Maybe (Tm v))
  → EnvInv s blk ps callerArg rs ρ
  → EnvInv s blk ps callerArg (lamRec rs) (mb ∷ ρ)
envInv-lam {s = s} {callerArg = callerArg} {rs = rs} {ρ = ρ} mb inv = record
  { selfEq   = trans (lamRec-self rs) (EnvInv.selfEq inv)
  ; possEq   = trans (lamRec-poss rs) (EnvInv.possEq inv)
  ; blkEq    = trans (lamRec-block rs) (EnvInv.blkEq inv)
  ; coindEq  = trans (lamRec-coind rs) (EnvInv.coindEq inv)
  ; nextEq   = trans (lamRec-nextArg rs) (cong stepArg′ (EnvInv.nextEq inv))
  ; smallInv = goSm (RecSt.smaller (lamRec rs)) (lamRec-smaller rs)
  ; okInv    = goOk (RecSt.recOk (lamRec rs)) (RecSt.smaller (lamRec rs))
                    (trans (lamRec-recOk rs) (cong (λ na → isArg′ na ∷ RecSt.recOk rs) (EnvInv.nextEq inv)))
                    (lamRec-smaller rs)
  }
  where
  goSm : ∀ (sm : Vec Bool _) → sm ≡ (false ∷ RecSt.smaller rs)
       → ∀ x → lookup sm x ≡ true → ∃ λ w → lookup (mb ∷ ρ) x ≡ just w × tmSize w < tmSize callerArg
  goSm .(false ∷ RecSt.smaller rs) refl fzero    ()
  goSm .(false ∷ RecSt.smaller rs) refl (fsuc x) eq = EnvInv.smallInv inv x eq

  goOk : ∀ (rok sm : Vec Bool _)
       → rok ≡ (false ∷ RecSt.recOk rs)
       → sm ≡ (false ∷ RecSt.smaller rs)
       → ∀ x → lookup rok x ≡ true → lookup sm x ≡ false → lookup (mb ∷ ρ) x ≡ just callerArg
  goOk .(false ∷ RecSt.recOk rs) _ refl _ fzero () _
  goOk .(false ∷ RecSt.recOk rs) .(false ∷ RecSt.smaller rs) refl refl (fsuc x) okEq smEq =
    EnvInv.okInv inv x okEq smEq

envInv-ext-false : ∀ {v n s blk ps callerArg} {rs : RecSt n} {ρ : Vec (Maybe (Tm v)) n}
  → (mb : Maybe (Tm v))
  → EnvInv s blk ps callerArg rs ρ
  → EnvInv s blk ps callerArg (extRec rs false false) (mb ∷ ρ)
envInv-ext-false {callerArg = callerArg} {rs = rs} {ρ = ρ} mb inv = record
  { selfEq   = trans (extRec-self rs false false) (EnvInv.selfEq inv)
  ; possEq   = trans (extRec-poss rs false false) (EnvInv.possEq inv)
  ; blkEq    = trans (extRec-block rs false false) (EnvInv.blkEq inv)
  ; coindEq  = trans (extRec-coind rs false false) (EnvInv.coindEq inv)
  ; nextEq   = extRec-nextArg rs false false
  ; smallInv = goSm (RecSt.smaller (extRec rs false false)) (extRec-smaller rs false false)
  ; okInv    = goOk (RecSt.recOk (extRec rs false false)) (RecSt.smaller (extRec rs false false))
                    (extRec-recOk rs false false) (extRec-smaller rs false false)
  }
  where
  goSm : ∀ (sm : Vec Bool _) → sm ≡ (false ∷ RecSt.smaller rs)
       → ∀ x → lookup sm x ≡ true → ∃ λ w → lookup (mb ∷ ρ) x ≡ just w × tmSize w < tmSize callerArg
  goSm .(false ∷ RecSt.smaller rs) refl fzero    ()
  goSm .(false ∷ RecSt.smaller rs) refl (fsuc x) eq = EnvInv.smallInv inv x eq

  goOk : ∀ (rok sm : Vec Bool _)
       → rok ≡ (false ∷ RecSt.recOk rs)
       → sm ≡ (false ∷ RecSt.smaller rs)
       → ∀ x → lookup rok x ≡ true → lookup sm x ≡ false → lookup (mb ∷ ρ) x ≡ just callerArg
  goOk .(false ∷ RecSt.recOk rs) _ refl _ fzero () _
  goOk .(false ∷ RecSt.recOk rs) .(false ∷ RecSt.smaller rs) refl refl (fsuc x) okEq smEq =
    EnvInv.okInv inv x okEq smEq

envInv-ext-small : ∀ {v n s blk ps callerArg} {rs : RecSt n} {ρ : Vec (Maybe (Tm v)) n}
  → (b : Bool) (u : Tm v)
  → tmSize u < tmSize callerArg
  → EnvInv s blk ps callerArg rs ρ
  → EnvInv s blk ps callerArg (extRec rs b b) (just u ∷ ρ)
envInv-ext-small false u _  inv = envInv-ext-false (just u) inv
envInv-ext-small {callerArg = callerArg} {rs = rs} {ρ = ρ} true u u< inv = record
  { selfEq   = trans (extRec-self rs true true) (EnvInv.selfEq inv)
  ; possEq   = trans (extRec-poss rs true true) (EnvInv.possEq inv)
  ; blkEq    = trans (extRec-block rs true true) (EnvInv.blkEq inv)
  ; coindEq  = trans (extRec-coind rs true true) (EnvInv.coindEq inv)
  ; nextEq   = extRec-nextArg rs true true
  ; smallInv = goSm (RecSt.smaller (extRec rs true true)) (extRec-smaller rs true true)
  ; okInv    = goOk (RecSt.recOk (extRec rs true true)) (RecSt.smaller (extRec rs true true))
                    (extRec-recOk rs true true) (extRec-smaller rs true true)
  }
  where
  goSm : ∀ (sm : Vec Bool _) → sm ≡ (true ∷ RecSt.smaller rs)
       → ∀ x → lookup sm x ≡ true → ∃ λ w → lookup (just u ∷ ρ) x ≡ just w × tmSize w < tmSize callerArg
  goSm .(true ∷ RecSt.smaller rs) refl fzero    _  = u , refl , u<
  goSm .(true ∷ RecSt.smaller rs) refl (fsuc x) eq = EnvInv.smallInv inv x eq

  goOk : ∀ (rok sm : Vec Bool _)
       → rok ≡ (true ∷ RecSt.recOk rs)
       → sm ≡ (true ∷ RecSt.smaller rs)
       → ∀ x → lookup rok x ≡ true → lookup sm x ≡ false → lookup (just u ∷ ρ) x ≡ just callerArg
  goOk .(true ∷ RecSt.recOk rs) .(true ∷ RecSt.smaller rs) refl refl fzero    _    ()
  goOk .(true ∷ RecSt.recOk rs) .(true ∷ RecSt.smaller rs) refl refl (fsuc x) okEq smEq =
    EnvInv.okInv inv x okEq smEq

scrutOk-size-≤ : ∀ {v n s blk ps callerArg} {rs : RecSt n} {ρ : Vec (Maybe (Tm v)) n}
  → {e : Tm n} {w : Tm v}
  → EnvInv s blk ps callerArg rs ρ
  → scrutOk rs e ≡ true
  → readVar ρ e ≡ just w
  → tmSize w ≤ tmSize callerArg
scrutOk-size-≤ {callerArg = callerArg} {rs = rs} {ρ = ρ} {e = var y} {w = w} inv scOk rEq
  with lookup (RecSt.smaller rs) y in smY
... | true =
  let w′ , ρy , lt = EnvInv.smallInv inv y smY
      w′≡w = just-inj (trans (sym ρy) rEq)
  in ≤-trans (≤-suc (≤-refl (tmSize w))) (subst (λ z → tmSize z < tmSize callerArg) w′≡w lt)
scrutOk-size-≤ {callerArg = callerArg} {rs = rs} {ρ = ρ} {e = var y} {w = w} inv scOk rEq | false
  with lookup (RecSt.recOk rs) y in okY
... | false = ⊥-elim (false≢true scOk)
... | true =
  let ρy = EnvInv.okInv inv y okY smY
      c≡w = just-inj (trans (sym ρy) rEq)
  in subst (λ z → tmSize z ≤ tmSize callerArg) c≡w (≤-refl (tmSize callerArg))
scrutOk-size-≤ {e = typ} _ () _
scrutOk-size-≤ {e = pi _ _ _} _ () _
scrutOk-size-≤ {e = lam _ _ _} _ () _
scrutOk-size-≤ {e = app _ _} _ () _
scrutOk-size-≤ {e = nat} _ () _
scrutOk-size-≤ {e = ze} _ () _
scrutOk-size-≤ {e = su _} _ () _
scrutOk-size-≤ {e = unit} _ () _
scrutOk-size-≤ {e = one} _ () _
scrutOk-size-≤ {e = empty} _ () _
scrutOk-size-≤ {e = dty _} _ () _
scrutOk-size-≤ {e = ctor _ _} _ () _
scrutOk-size-≤ {e = mData _ _ _ _} _ () _
scrutOk-size-≤ {e = mNat _ _ _ _} _ () _
scrutOk-size-≤ {e = mEmp _ _} _ () _
scrutOk-size-≤ {e = mUnit _ _ _} _ () _
scrutOk-size-≤ {e = idt _ _ _} _ () _
scrutOk-size-≤ {e = rfl} _ () _
scrutOk-size-≤ {e = rwt _ _ _} _ () _
scrutOk-size-≤ {e = def _} _ () _
scrutOk-size-≤ {e = ann _ _} _ () _
scrutOk-size-≤ {e = prod _ _} _ () _
scrutOk-size-≤ {e = pair _ _} _ () _
scrutOk-size-≤ {e = letp _ _} _ () _
scrutOk-size-≤ {e = nu _} _ () _
scrutOk-size-≤ {e = unf _ _} _ () _
scrutOk-size-≤ {e = ucons _} _ () _
scrutOk-size-≤ {e = i64} _ () _
scrutOk-size-≤ {e = f32ty} _ () _
scrutOk-size-≤ {e = tensor _ _} _ () _
scrutOk-size-≤ {e = addi _ _} _ () _
scrutOk-size-≤ {e = muli _ _} _ () _
scrutOk-size-≤ {e = addt _ _} _ () _
scrutOk-size-≤ {e = toi64 _} _ () _
scrutOk-size-≤ {e = packi _ _} _ () _
scrutOk-size-≤ {e = word _ _} _ () _
scrutOk-size-≤ {e = f32 _ _} _ () _
scrutOk-size-≤ {e = ivl} _ () _
scrutOk-size-≤ {e = i0} _ () _
scrutOk-size-≤ {e = i1} _ () _
scrutOk-size-≤ {e = pathP _ _ _} _ () _
scrutOk-size-≤ {e = plam _} _ () _
scrutOk-size-≤ {e = papp _ _} _ () _
scrutOk-size-≤ {e = coe _ _ _ _} _ () _
scrutOk-size-≤ {e = hcom _ _ _ _ _ _ _} _ () _
scrutOk-size-≤ {e = trunc _} _ () _
scrutOk-size-≤ {e = tinc _} _ () _
scrutOk-size-≤ {e = tsquash _ _ _} _ () _
scrutOk-size-≤ {e = trec _ _ _ _ _} _ () _

mutual
  emitsD-lex< : ∀ {blk ps v σ m hd n rs t} {ρ : Vec (Maybe (Tm v)) n}
    {δ : Descends σ m hd {n} rs t} {target : CallNode v} {s callerArg}
    → EnvInv s blk ps callerArg rs ρ
    → EmitsD blk ps ρ δ target
    → Lex< (callMeasure target) (callMeasure (callAt s callerArg))
  emitsD-lex< {blk = blk} {ps = ps} {rs = rs} {ρ = ρ} {s = s} {callerArg = callerArg} inv
    (em-call {m = m} {f = f} {a = a} {cok = cok}
             {i = i} {callArgs = callArgs} {pᵢ = pᵢ} {argTm = argTm} {calleeArg = calleeArg}
             hdf _ spEq i∈ posEq lkEq rdEq)
    with subst (DescHead rs) spEq
               (app-descend m _ rs (app f a) (EnvInv.coindEq inv) hdf cok)
  ... | dh-out out =
    let i∉ = subst (λ b → elemℕ i b ≡ false) (EnvInv.blkEq inv) out
    in ⊥-elim (false≢true (trans (sym i∉) i∈))
  ... | dh-ndef ()
  ... | dh-in _ pq′ lq′ da =
    let pqBlk = subst₂ (λ b p → posOf b p i ≡ just _)
                       (EnvInv.blkEq inv) (EnvInv.possEq inv) pq′
        pEq   = just-inj (trans (sym pqBlk) posEq)
        lqᵢ   = subst (λ z → lookupList callArgs z ≡ ok _) pEq lq′
        aEq   = ok-inj (trans (sym lqᵢ) lkEq)
    in onArg (subst (DescArg rs i) aEq da) rdEq
    where
    subst₂ : ∀ {A B : Set} (P : A → B → Set) {a₁ a₂ b₁ b₂}
           → a₁ ≡ a₂ → b₁ ≡ b₂ → P a₁ b₁ → P a₂ b₂
    subst₂ _ refl refl x = x

    onArg : ∀ {t} → DescArg rs i t → readVar ρ t ≡ just calleeArg
          → Lex< (tmSize calleeArg , i) (tmSize callerArg , s)
    onArg (da-small x smEq) rEq =
      let w , ρx , w< = EnvInv.smallInv inv x smEq
          w≡c = just-inj (trans (sym ρx) rEq)
      in lex-size (subst (λ z → tmSize z < tmSize callerArg) w≡c w<)
    onArg (da-early x s′ okEq smEq selfEq i<s′) rEq =
      let ρx   = EnvInv.okInv inv x okEq smEq
          c≡ca = just-inj (trans (sym rEq) ρx)
          s′≡s = just-inj (trans (sym selfEq) (EnvInv.selfEq inv))
      in subst (λ z → Lex< (tmSize z , i) (tmSize callerArg , s)) (sym c≡ca)
               (lex-index (subst (i <_) s′≡s i<s′))
  emitsD-lex< inv (em-app-fun em)    = emitsD-lex< inv em
  emitsD-lex< inv (em-app-arg em)    = emitsA-lex< inv em
  emitsD-lex< inv (em-su em)         = emitsA-lex< inv em
  emitsD-lex< inv (em-lam-dom em)    = emitsD-lex< inv em
  emitsD-lex< inv (em-lam-body {mb = mb} em) =
    emitsD-lex< (envInv-lam mb inv) em
  emitsD-lex< inv (em-pi-dom em)     = emitsD-lex< inv em
  emitsD-lex< inv (em-pi-cod {mb = mb} em) =
    emitsA-lex< (envInv-ext-false mb inv) em
  emitsD-lex< inv (em-knd-dom em)    = emitsD-lex< inv em
  emitsD-lex< inv (em-knd-cod {mb = mb} em) =
    emitsD-lex< (envInv-ext-false mb inv) em
  emitsD-lex< inv (em-idt-ty em)     = emitsD-lex< inv em
  emitsD-lex< inv (em-idt-l em)      = emitsA-lex< inv em
  emitsD-lex< inv (em-idt-r em)      = emitsA-lex< inv em
  emitsD-lex< inv (em-rwt-eq em)     = emitsD-lex< inv em
  emitsD-lex< inv (em-rwt-mot {mb = mb} em) =
    emitsD-lex< (envInv-ext-false mb inv) em
  emitsD-lex< inv (em-rwt-body em)   = emitsA-lex< inv em
  emitsD-lex< inv (em-ann-ty em)     = emitsD-lex< inv em
  emitsD-lex< inv (em-ann-tm em)     = emitsA-lex< inv em
  emitsD-lex< inv (em-prod-l em)     = emitsA-lex< inv em
  emitsD-lex< inv (em-prod-r em)     = emitsA-lex< inv em
  emitsD-lex< inv (em-pair-l em)     = emitsD-lex< inv em
  emitsD-lex< inv (em-pair-r em)     = emitsD-lex< inv em
  emitsD-lex< inv (em-letp-scrut em) = emitsD-lex< inv em
  emitsD-lex< inv (em-letp-body {mb₁ = mb₁} {mb₂ = mb₂} em) =
    emitsD-lex< (envInv-ext-false mb₂ (envInv-ext-false mb₁ inv)) em
  emitsD-lex< inv (em-nu {mb = mb} em) =
    emitsA-lex< (envInv-ext-false mb inv) em
  emitsD-lex< inv (em-unf-seed em)   = emitsD-lex< inv em
  emitsD-lex< inv (em-unf-step em)   = emitsD-lex< inv em
  emitsD-lex< inv (em-ucons em)      = emitsD-lex< inv em
  emitsD-lex< inv (em-mNat-scrut em) = emitsA-lex< inv em
  emitsD-lex< inv (em-mNat-mot {mb = mb} em) =
    emitsD-lex< (envInv-ext-false mb inv) em
  emitsD-lex< inv (em-mNat-ze em)    = emitsA-lex< inv em
  emitsD-lex< {blk = blk} {ps = ps} {rs = rs} {ρ = ρ} {s = s} {callerArg = callerArg}
    inv (em-mNat-su-free {mb = mb} scFalse em) =
    emitsA-lex<
      (subst (λ b → EnvInv s blk ps callerArg (extRec rs b b) (mb ∷ ρ))
             (sym scFalse) (envInv-ext-false mb inv))
      em
  emitsD-lex< {blk = blk} {ps = ps} {rs = rs} {ρ = ρ} {s = s} {callerArg = callerArg}
    inv (em-mNat-su {e = e} {u = u} scTrue rdEq em) =
    let su≤ = scrutOk-size-≤ {e = e} inv scTrue rdEq
        u<  = <-≤-trans (tmSize-su-< u) su≤
    in emitsA-lex<
         (subst (λ b → EnvInv s blk ps callerArg (extRec rs b b) (just u ∷ ρ))
                (sym scTrue) (envInv-ext-small true u u< inv))
         em
  emitsD-lex< inv (em-mEmp-scrut em) = emitsA-lex< inv em
  emitsD-lex< inv (em-mEmp-mot {mb = mb} em) =
    emitsD-lex< (envInv-ext-false mb inv) em
  emitsD-lex< inv (em-mUnit-scrut em) = emitsA-lex< inv em
  emitsD-lex< inv (em-mUnit-mot {mb = mb} em) =
    emitsD-lex< (envInv-ext-false mb inv) em
  emitsD-lex< inv (em-mUnit-body em)  = emitsA-lex< inv em
  emitsD-lex< inv (em-mData-scrut em) = emitsD-lex< inv em
  emitsD-lex< inv (em-mData-mot em)   = emitsM-lex< inv em
  emitsD-lex< inv (em-mData-free scFalse em) =
    emitsBF-lex< inv scFalse em
  emitsD-lex< inv (em-mData-ctor {e = e} {di = di} {ci = ci} {fieldArgs = fieldArgs} scTrue rdEq em) =
    let ctor≤ = scrutOk-size-≤ {e = e} inv scTrue rdEq
    in emitsBAt-lex< inv
         (λ u el → <-≤-trans (tmSize-appsFrom-< (ctor di ci) u fieldArgs el) ctor≤)
         em

  emitsA-lex< : ∀ {blk ps v σ m n rs e T} {ρ : Vec (Maybe (Tm v)) n}
    {δ : At σ m {n} rs e T} {target : CallNode v} {s callerArg}
    → EnvInv s blk ps callerArg rs ρ
    → EmitsA blk ps ρ δ target
    → Lex< (callMeasure target) (callMeasure (callAt s callerArg))
  emitsA-lex< inv (ema-else em) = emitsD-lex< inv em
  emitsA-lex< inv (ema-lam-dom em) = emitsD-lex< inv em
  emitsA-lex< inv (ema-lam-body {mb = mb} em) =
    emitsA-lex< (envInv-lam mb inv) em
  emitsA-lex< inv (ema-lam-conv em) = emitsD-lex< inv em
  emitsA-lex< inv (ema-pair-l em) = emitsA-lex< inv em
  emitsA-lex< inv (ema-pair-r em) = emitsA-lex< inv em
  emitsA-lex< inv (ema-letp-scrut em) = emitsD-lex< inv em
  emitsA-lex< inv (ema-letp-body {mb₁ = mb₁} {mb₂ = mb₂} em) =
    emitsA-lex< (envInv-ext-false mb₂ (envInv-ext-false mb₁ inv)) em
  emitsA-lex< inv (ema-unf-lam-inf-seed em) = emitsD-lex< inv em
  emitsA-lex< inv (ema-unf-lam-inf-step {mb = mb} em) =
    emitsA-lex< (envInv-ext-false mb inv) em
  emitsA-lex< inv (ema-unf-lam-chk-seed em) = emitsA-lex< inv em
  emitsA-lex< inv (ema-unf-lam-chk-step {mb = mb} em) =
    emitsA-lex< (envInv-ext-false mb inv) em
  emitsA-lex< inv (ema-unf-seed em) = emitsD-lex< inv em
  emitsA-lex< inv (ema-unf-step em) = emitsA-lex< inv em

  emitsRF-lex< : ∀ {blk ps v σ m n rs di sm np ci mot ty body args}
    {ρ : Vec (Maybe (Tm v)) n}
    {δ : Arm σ m {n} rs di sm np ci mot ty body args} {target : CallNode v} {s callerArg}
    → EnvInv s blk ps callerArg rs ρ
    → sm ≡ false
    → EmitsRFree blk ps ρ δ target
    → Lex< (callMeasure target) (callMeasure (callAt s callerArg))
  emitsRF-lex< inv _ (emrf-end em) = emitsA-lex< inv em
  emitsRF-lex< inv _ (emrf-dom em) = emitsD-lex< inv em
  emitsRF-lex< {blk = blk} {ps = ps} {rs = rs} {di = di} {sm = sm} {ρ = ρ} {s = s} {callerArg = callerArg}
    inv smFalse (emrf-body {A = A} {mb = mb} em) =
    let flagFalse : (sm ∧ isDType di A) ≡ false
        flagFalse = cong (_∧ isDType di A) smFalse
    in emitsRF-lex<
         (subst (λ b → EnvInv s blk ps callerArg (extRec rs b b) (mb ∷ ρ))
                (sym flagFalse) (envInv-ext-false mb inv))
         smFalse em

  emitsBF-lex< : ∀ {blk ps v σ m n rs di sm np params idxs mot ci cs bs}
    {ρ : Vec (Maybe (Tm v)) n}
    {δ : Brs σ m {n} rs di sm np params idxs mot ci cs bs} {target : CallNode v} {s callerArg}
    → EnvInv s blk ps callerArg rs ρ
    → sm ≡ false
    → EmitsBFree blk ps ρ δ target
    → Lex< (callMeasure target) (callMeasure (callAt s callerArg))
  emitsBF-lex< inv smFalse (embf-clash em) = emitsBF-lex< inv smFalse em
  emitsBF-lex< inv smFalse (embf-here em)  = emitsRF-lex< inv smFalse em
  emitsBF-lex< inv smFalse (embf-there em) = emitsBF-lex< inv smFalse em

  emitsRAt-lex< : ∀ {blk ps v σ m n rs di sm np ci mot ty body args remFields}
    {ρ : Vec (Maybe (Tm v)) n}
    {δ : Arm σ m {n} rs di sm np ci mot ty body args} {target : CallNode v} {s callerArg}
    → EnvInv s blk ps callerArg rs ρ
    → (∀ u → ElemList u remFields → tmSize u < tmSize callerArg)
    → EmitsRAt blk ps remFields ρ δ target
    → Lex< (callMeasure target) (callMeasure (callAt s callerArg))
  emitsRAt-lex< inv _ (emra-end em) = emitsA-lex< inv em
  emitsRAt-lex< inv _ (emra-dom em) = emitsD-lex< inv em
  emitsRAt-lex< {di = di} {sm = sm} inv allSmall (emra-body {A = A} {u = u} em) =
    emitsRAt-lex<
      (envInv-ext-small (sm ∧ isDType di A) u (allSmall u el-here) inv)
      (λ w el → allSmall w (el-there el))
      em

  emitsBAt-lex< : ∀ {blk ps v σ m n rs di sm np params idxs mot ci cs bs targetCi fieldArgs}
    {ρ : Vec (Maybe (Tm v)) n}
    {δ : Brs σ m {n} rs di sm np params idxs mot ci cs bs} {target : CallNode v} {s callerArg}
    → EnvInv s blk ps callerArg rs ρ
    → (∀ u → ElemList u fieldArgs → tmSize u < tmSize callerArg)
    → EmitsBAt blk ps targetCi fieldArgs ρ δ target
    → Lex< (callMeasure target) (callMeasure (callAt s callerArg))
  emitsBAt-lex< inv allSmall (emba-clash em) = emitsBAt-lex< inv allSmall em
  emitsBAt-lex< inv allSmall (emba-here em)  = emitsRAt-lex< inv allSmall em
  emitsBAt-lex< inv allSmall (emba-there em) = emitsBAt-lex< inv allSmall em

  emitsM-lex< : ∀ {blk ps v σ n rs di ixs params P}
    {ρ : Vec (Maybe (Tm v)) n}
    {δ : Mot σ {n} rs di ixs params P} {target : CallNode v} {s callerArg}
    → EnvInv s blk ps callerArg rs ρ
    → EmitsM blk ps ρ δ target
    → Lex< (callMeasure target) (callMeasure (callAt s callerArg))
  emitsM-lex< inv (emm-[] {mb = mb} em) =
    emitsD-lex< (envInv-ext-false mb inv) em
  emitsM-lex< inv (emm-∷ {mb = mb} em) =
    emitsA-lex< (envInv-ext-false mb inv) em

-- Pre-parameter invariant while peeling the leading λs down to nextArg.
record PeelInv {n} (s : ℕ) (blk ps : List ℕ) (k : ℕ) (rs : RecSt n) : Set where
  field
    selfEq : RecSt.self rs ≡ just s
    possEq : RecSt.poss rs ≡ ps
    nextEq : RecSt.nextArg rs ≡ just k
    clearV : ClearVars blk rs

peelInv-init : ∀ σ s blk ps pₛ
  → component σ s ≡ blk
  → posOf blk ps s ≡ just pₛ
  → PeelInv s blk ps pₛ (defRec σ s ps)
peelInv-init σ s blk ps pₛ compEq posEq = record
  { selfEq = refl
  ; possEq = refl
  ; nextEq = trans (cong (λ b → posOf b ps s) compEq) posEq
  ; clearV = record
      { blkEq   = compEq
      ; coindEq = refl
      ; noSmall = λ ()
      ; noOk    = λ ()
      }
  }

peelInv-step : ∀ {n s blk ps k} {rs : RecSt n}
  → PeelInv s blk ps (suc k) rs
  → PeelInv s blk ps k (lamRec rs)
peelInv-step {rs = rs} pinv = record
  { selfEq = trans (lamRec-self rs) (PeelInv.selfEq pinv)
  ; possEq = trans (lamRec-poss rs) (PeelInv.possEq pinv)
  ; nextEq = trans (lamRec-nextArg rs) (cong stepArg′ (PeelInv.nextEq pinv))
  ; clearV = record
      { blkEq   = trans (lamRec-block rs) (ClearVars.blkEq (PeelInv.clearV pinv))
      ; coindEq = trans (lamRec-coind rs) (ClearVars.coindEq (PeelInv.clearV pinv))
      ; noSmall = goSm (RecSt.smaller (lamRec rs)) (lamRec-smaller rs)
      ; noOk    = goOk (RecSt.recOk (lamRec rs))
                       (trans (lamRec-recOk rs)
                              (cong (λ na → isArg′ na ∷ RecSt.recOk rs) (PeelInv.nextEq pinv)))
      }
  }
  where
  goSm : ∀ (sm : Vec Bool _) → sm ≡ (false ∷ RecSt.smaller rs) → ∀ x → lookup sm x ≡ false
  goSm .(false ∷ RecSt.smaller rs) refl fzero    = refl
  goSm .(false ∷ RecSt.smaller rs) refl (fsuc x) =
    ClearVars.noSmall (PeelInv.clearV pinv) x

  goOk : ∀ (rok : Vec Bool _) → rok ≡ (false ∷ RecSt.recOk rs) → ∀ x → lookup rok x ≡ false
  goOk .(false ∷ RecSt.recOk rs) refl fzero    = refl
  goOk .(false ∷ RecSt.recOk rs) refl (fsuc x) =
    ClearVars.noOk (PeelInv.clearV pinv) x

peelInv-hit : ∀ {v n s blk ps} {rs : RecSt n} (callerArg : Tm v) (ρ : Vec (Maybe (Tm v)) n)
  → PeelInv s blk ps zero rs
  → EnvInv s blk ps callerArg (lamRec rs) (just callerArg ∷ ρ)
peelInv-hit {rs = rs} callerArg ρ pinv = record
  { selfEq   = trans (lamRec-self rs) (PeelInv.selfEq pinv)
  ; possEq   = trans (lamRec-poss rs) (PeelInv.possEq pinv)
  ; blkEq    = trans (lamRec-block rs) (ClearVars.blkEq (PeelInv.clearV pinv))
  ; coindEq  = trans (lamRec-coind rs) (ClearVars.coindEq (PeelInv.clearV pinv))
  ; nextEq   = trans (lamRec-nextArg rs) (cong stepArg′ (PeelInv.nextEq pinv))
  ; smallInv = goSm (RecSt.smaller (lamRec rs)) (lamRec-smaller rs)
  ; okInv    = goOk (RecSt.recOk (lamRec rs))
                    (trans (lamRec-recOk rs)
                           (cong (λ na → isArg′ na ∷ RecSt.recOk rs) (PeelInv.nextEq pinv)))
  }
  where
  goSm : ∀ (sm : Vec Bool _) → sm ≡ (false ∷ RecSt.smaller rs)
       → ∀ x → lookup sm x ≡ true → ∃ λ w → lookup (just callerArg ∷ ρ) x ≡ just w × tmSize w < tmSize callerArg
  goSm .(false ∷ RecSt.smaller rs) refl fzero    ()
  goSm .(false ∷ RecSt.smaller rs) refl (fsuc x) eq =
    ⊥-elim (false≢true (trans (sym (ClearVars.noSmall (PeelInv.clearV pinv) x)) eq))

  goOk : ∀ (rok : Vec Bool _) → rok ≡ (true ∷ RecSt.recOk rs)
       → ∀ x → lookup rok x ≡ true → lookup (RecSt.smaller (lamRec rs)) x ≡ false
       → lookup (just callerArg ∷ ρ) x ≡ just callerArg
  goOk .(true ∷ RecSt.recOk rs) refl fzero    _    _ = refl
  goOk .(true ∷ RecSt.recOk rs) refl (fsuc x) okEq _ =
    ⊥-elim (false≢true (trans (sym (ClearVars.noOk (PeelInv.clearV pinv) x)) okEq))

mutual
  peelD-lex< : ∀ {blk ps v σ m n rs t k} {ρ : Vec (Maybe (Tm v)) n}
    {δ : Descends σ m false {n} rs t} {target : CallNode v} {s callerArg}
    → PeelInv s blk ps k rs
    → leadLams (suc k) t ≡ true
    → PeelD blk ps callerArg k ρ δ target
    → Lex< (callMeasure target) (callMeasure (callAt s callerArg))
  peelD-lex< {t = lam _ A _} pinv ll (pd-dom em) =
    let nlA = not-true⇒false (hasLam A) (proj₁ (∧-elim ll))
    in ⊥-elim (noCall-noLamD (PeelInv.clearV pinv) nlA em)
  peelD-lex< {ρ = ρ} {callerArg = callerArg} pinv _ (pd-hit em) =
    emitsD-lex< (peelInv-hit callerArg ρ pinv) em
  peelD-lex< pinv ll (pd-step em) =
    peelD-lex< (peelInv-step pinv) (proj₂ (∧-elim ll)) em

  peelA-lex< : ∀ {blk ps v σ m n rs e T k} {ρ : Vec (Maybe (Tm v)) n}
    {δ : At σ m {n} rs e T} {target : CallNode v} {s callerArg}
    → PeelInv s blk ps k rs
    → leadLams (suc k) e ≡ true
    → PeelA blk ps callerArg k ρ δ target
    → Lex< (callMeasure target) (callMeasure (callAt s callerArg))
  peelA-lex< pinv ll (pa-conv em) = peelD-lex< pinv ll em
  peelA-lex< {e = lam _ A _} pinv ll (pa-dom em) =
    let nlA = not-true⇒false (hasLam A) (proj₁ (∧-elim ll))
    in ⊥-elim (noCall-noLamD (PeelInv.clearV pinv) nlA em)
  peelA-lex< {ρ = ρ} {callerArg = callerArg} pinv _ (pa-hit em) =
    emitsA-lex< (peelInv-hit callerArg ρ pinv) em
  peelA-lex< pinv ll (pa-step em) =
    peelA-lex< (peelInv-step pinv) (proj₂ (∧-elim ll)) em

BlockLeadLams : Sig → List ℕ → List ℕ → Set
BlockLeadLams σ blk ps =
  ∀ j d p
  → elemℕ j blk ≡ true
  → lookupDef σ j ≡ ok d
  → posOf blk ps j ≡ just p
  → leadLams (suc p) (Def.dbody d) ≡ true

-- Fundamental decrease theorem: every BlockCall lowers the computed
-- lexicographic measure (tmSize arg , callee).
blockCall-lex< : ∀ {σ blk ps} (bw : BlockWalks σ blk ps)
  → BlockLeadLams σ blk ps
  → ∀ {v} {c′ c : CallNode v}
  → BlockCall bw c′ c
  → Lex< (callMeasure c′) (callMeasure c)
blockCall-lex< {σ = σ} {blk = blk} {ps = ps} bw ll
  (mkBlockCall {s = s} {pₛ = pₛ} el posEq peel) =
  let mc   = bw s el
      pinv = peelInv-init σ s blk ps pₛ (MemberCert.compEq mc) posEq
      llₛ  = ll s (MemberCert.defEntry mc) pₛ el (MemberCert.lookEq mc) posEq
  in peelA-lex< pinv llₛ peel

-- Accessibility of every call site in the block, by structural recursion
-- on Acc Lex< of its computed (tmSize arg , callee) measure.
blockCall-acc-go : ∀ {σ blk ps} (bw : BlockWalks σ blk ps)
  → BlockLeadLams σ blk ps
  → ∀ {v} (c : CallNode v)
  → Acc Lex< (callMeasure c)
  → Acc (BlockCall bw) c
blockCall-acc-go bw ll c (acc rec) =
  acc (λ step → blockCall-acc-go bw ll _ (rec (blockCall-lex< bw ll step)))

blockCall-acc : ∀ {σ blk ps} (bw : BlockWalks σ blk ps)
  → BlockLeadLams σ blk ps
  → ∀ {v} (c : CallNode v)
  → Acc (BlockCall bw) c
blockCall-acc bw ll c = blockCall-acc-go bw ll c (lex-acc (callMeasure c))

blockCall-wf : ∀ {σ blk ps} (bw : BlockWalks σ blk ps)
  → BlockLeadLams σ blk ps
  → ∀ {v} → WellFounded (BlockCall bw {v = v})
blockCall-wf bw ll = blockCall-acc bw ll

------------------------------------------------------------------------
-- End-to-end well-founded call theorems for mutual components and for
-- single definitions.
------------------------------------------------------------------------

accepted-block-wf : ∀ k σ blk ps
  → allOk k σ blk ps ≡ true
  → (∀ j → elemℕ j blk ≡ true → component σ j ≡ blk)
  → GoodSig σ
  → BlockInWalk σ blk
  → BlockLeadLams σ blk ps
  → Σ (BlockWalks σ blk ps) λ bw →
      ∀ {v} → WellFounded (BlockCall bw {v = v})
accepted-block-wf k σ blk ps okAll sameComp G biw ll =
  let bw = accepted-block k σ blk ps okAll sameComp G biw
  in bw , (λ {v} → blockCall-wf bw ll {v = v})

accepted-block-frag-wf : ∀ k σ blk ps
  → allOk k σ blk ps ≡ true
  → (∀ j → elemℕ j blk ≡ true → component σ j ≡ blk)
  → FragSig σ
  → (biw : BlockInWalk σ blk)
  → BlockNoMData σ blk biw
  → BlockLeadLams σ blk ps
  → Σ (BlockWalks σ blk ps) λ bw →
      ∀ {v} → WellFounded (BlockCall bw {v = v})
accepted-block-frag-wf k σ blk ps okAll sameComp fs biw noMD ll =
  let bw = accepted-block-frag k σ blk ps okAll sameComp fs biw noMD
  in bw , (λ {v} → blockCall-wf bw ll {v = v})

accepted-component-wf : ∀ k σ i₀ {ps}
  → findPos k σ (component σ i₀) (sharedArgs σ (component σ i₀)) ≡ just ps
  → GoodSig σ
  → BlockInWalk σ (component σ i₀)
  → BlockLeadLams σ (component σ i₀) ps
  → Σ (BlockWalks σ (component σ i₀) ps) λ bw →
      (∀ j (el : elemℕ j (component σ i₀) ≡ true) →
        SharedPosCert σ (component σ i₀) ps j (MemberCert.defEntry (bw j el)))
      × (∀ {v} → WellFounded (BlockCall bw {v = v}))
accepted-component-wf k σ i₀ {ps} fp G biw ll =
  let full = accepted-component k σ i₀ fp G biw
      bw   = λ j el → proj₁ (full j el)
      sp   = λ j el → proj₂ (full j el)
  in bw , sp , (λ {v} → blockCall-wf bw ll {v = v})

accepted-component-frag-wf : ∀ k σ i₀ {ps}
  → findPos k σ (component σ i₀) (sharedArgs σ (component σ i₀)) ≡ just ps
  → FragSig σ
  → (biw : BlockInWalk σ (component σ i₀))
  → BlockNoMData σ (component σ i₀) biw
  → BlockLeadLams σ (component σ i₀) ps
  → Σ (BlockWalks σ (component σ i₀) ps) λ bw →
      (∀ j (el : elemℕ j (component σ i₀) ≡ true) →
        SharedPosCert σ (component σ i₀) ps j (MemberCert.defEntry (bw j el)))
      × (∀ {v} → WellFounded (BlockCall bw {v = v}))
accepted-component-frag-wf k σ i₀ {ps} fp fs biw noMD ll =
  let full = accepted-component-frag k σ i₀ fp fs biw noMD
      bw   = λ j el → proj₁ (full j el)
      sp   = λ j el → proj₂ (full j el)
  in bw , sp , (λ {v} → blockCall-wf bw ll {v = v})

-- Single-definition specialization (component σ i ≡ i ∷ [] and ps = p ∷ []).
single-blockWalks : ∀ σ i (d : Def) p
  → (lk : lookupDef σ i ≡ ok d)
  → component σ i ≡ i ∷ []
  → At σ (Def.dmode d) (defRec σ i (p ∷ [])) (Def.dbody d) (Def.dtype d)
  → BlockWalks σ (i ∷ []) (p ∷ [])
single-blockWalks σ i d p lk blk δ j el =
  subst (MemberCert σ (i ∷ []) (p ∷ [])) (sym (elem-one j i el)) mcᵢ
  where
  mcᵢ : MemberCert σ (i ∷ []) (p ∷ []) i
  mcᵢ =
    let dd , bc = member-descends σ i d (p ∷ []) lk δ
    in record
         { defEntry = d
         ; lookEq   = lk
         ; compEq   = blk
         ; walk     = δ
         ; defDesc  = dd
         ; callCert = bc
         }

single-leadLams : ∀ σ i (d : Def) p
  → lookupDef σ i ≡ ok d
  → leadLams (suc p) (Def.dbody d) ≡ true
  → BlockLeadLams σ (i ∷ []) (p ∷ [])
single-leadLams σ i d p lk ll j d′ p′ el lk′ posEq
  rewrite elem-one j i el =
  let d≡d′ = ok-inj (trans (sym lk) lk′)
      p≡p′ = just-inj (trans (sym posI) posEq)
  in subst₂ (λ k e → leadLams (suc k) (Def.dbody e) ≡ true) p≡p′ d≡d′ ll
  where
  posI : posOf (i ∷ []) (p ∷ []) i ≡ just p
  posI rewrite ≡ᵇ-refl i = refl

  subst₂ : ∀ {A B : Set} (P : A → B → Set) {a₁ a₂ b₁ b₂}
         → a₁ ≡ a₂ → b₁ ≡ b₂ → P a₁ b₁ → P a₂ b₂
  subst₂ _ refl refl x = x

accepted-single-wf : ∀ k σ i (d : Def) p (u : UseVec 0)
  → (lk : lookupDef σ i ≡ ok d)
  → component σ i ≡ i ∷ []
  → (G : GoodSig σ)
  → (iw : InWalk (Def.dbody d))
  → leadLams (suc p) (Def.dbody d) ≡ true
  → check k σ (defRec σ i (p ∷ [])) Vec.[] (Def.dmode d) (Def.dbody d) (Def.dtype d) ≡ ok u
  → Σ (BlockWalks σ (i ∷ []) (p ∷ [])) λ bw →
      DefDescends σ i × (∀ {v} → WellFounded (BlockCall bw {v = v}))
accepted-single-wf k σ i d p u lk blk G iw ll eq =
  let δ , dd , _ = accepted-single k σ i d (p ∷ []) u lk blk G iw eq
      bw         = single-blockWalks σ i d p lk blk δ
      bll        = single-leadLams σ i d p lk ll
  in bw , dd , (λ {v} → blockCall-wf bw bll {v = v})

accepted-single-frag-wf : ∀ k σ i (d : Def) p (u : UseVec 0)
  → (lk : lookupDef σ i ≡ ok d)
  → component σ i ≡ i ∷ []
  → (fs : FragSig σ)
  → (iw : InWalk (Def.dbody d))
  → hasMData iw ≡ false
  → leadLams (suc p) (Def.dbody d) ≡ true
  → check k σ (defRec σ i (p ∷ [])) Vec.[] (Def.dmode d) (Def.dbody d) (Def.dtype d) ≡ ok u
  → Σ (BlockWalks σ (i ∷ []) (p ∷ [])) λ bw →
      DefDescends σ i × (∀ {v} → WellFounded (BlockCall bw {v = v}))
accepted-single-frag-wf k σ i d p u lk blk fs iw noMD ll eq =
  let δ , dd , _ = accepted-single-frag k σ i d (p ∷ []) u lk blk fs iw noMD eq
      bw         = single-blockWalks σ i d p lk blk δ
      bll        = single-leadLams σ i d p lk ll
  in bw , dd , (λ {v} → blockCall-wf bw bll {v = v})

------------------------------------------------------------------------
-- 4. Closed mutual component witness exercising both da-small (calling a
--    later index 1 > 0 on a smaller variable) and da-early (calling an
--    earlier index 0 < 1 on the unchanged recOk argument).
------------------------------------------------------------------------

stepATy : Tm 0
stepATy = pi affine nat nat

stepABody : Tm 0
stepABody =
  lam affine nat
    (mNat (var fzero) nat ze (su (app (def 1) (var fzero))))

stepBBody : Tm 0
stepBBody =
  lam affine nat
    (su (app (def 0) (var fzero)))

stepADef : Def
stepADef = mkDef "stepA" run stepATy stepABody

stepBDef : Def
stepBDef = mkDef "stepB" run stepATy stepBBody

stepSig : Sig
stepSig = mkSig [] (stepADef ∷ stepBDef ∷ [])

stepA-iw : InWalk stepABody
stepA-iw =
  iw-lam iw-nat
    (iw-mNat iw-var iw-nat iw-ze (iw-su (iw-app iw-def iw-var)))

stepB-iw : InWalk stepBBody
stepB-iw =
  iw-lam iw-nat
    (iw-su (iw-app iw-def iw-var))

stepSig-comp0 : component stepSig 0 ≡ 0 ∷ 1 ∷ []
stepSig-comp0 = refl

stepSig-comp1 : component stepSig 1 ≡ 0 ∷ 1 ∷ []
stepSig-comp1 = refl

stepSig-findPos :
  findPos 40 stepSig (component stepSig 0) (sharedArgs stepSig (component stepSig 0))
  ≡ just (0 ∷ 0 ∷ [])
stepSig-findPos = refl

stepSig-checks : checkSig! stepSig ≡ ok tt
stepSig-checks = refl

-- NoEarlier fails for stepB (index 1 in block [0, 1]), so checkRecGo-small
-- and accepted-single do not apply to stepB.
stepB-not-noEarlier : NoEarlier (defRec stepSig 1 (0 ∷ 0 ∷ [])) → ⊥
stepB-not-noEarlier ne = false≢true (sym (ne 0 refl))

stepSig-frag : FragSig stepSig
FragSig.defs stepSig-frag zero .stepADef refl =
  f-pi f-nat f-nat , inWalk-Frag stepA-iw
FragSig.defs stepSig-frag (suc zero) .stepBDef refl =
  f-pi f-nat f-nat , inWalk-Frag stepB-iw
FragSig.defs stepSig-frag (suc (suc _)) _ ()
FragSig.datas stepSig-frag _ _ ()

stepSig-biw : BlockInWalk stepSig (component stepSig 0)
stepSig-biw zero       .stepADef _ refl = stepA-iw
stepSig-biw (suc zero) .stepBDef _ refl = stepB-iw
stepSig-biw (suc (suc _)) _      () _

stepSig-noMD : BlockNoMData stepSig (component stepSig 0) stepSig-biw
stepSig-noMD zero       .stepADef _ refl = refl
stepSig-noMD (suc zero) .stepBDef _ refl = refl
stepSig-noMD (suc (suc _)) _      () _

stepSig-leadLams : BlockLeadLams stepSig (component stepSig 0) (0 ∷ 0 ∷ [])
stepSig-leadLams zero       .stepADef .0 _ refl refl = refl
stepSig-leadLams (suc zero) .stepBDef .0 _ refl refl = refl
stepSig-leadLams (suc (suc _)) _      _  () _   _

step-component-wf :
  Σ (BlockWalks stepSig (0 ∷ 1 ∷ []) (0 ∷ 0 ∷ [])) λ bw →
    (∀ j (el : elemℕ j (0 ∷ 1 ∷ []) ≡ true) →
      SharedPosCert stepSig (0 ∷ 1 ∷ []) (0 ∷ 0 ∷ []) j (MemberCert.defEntry (bw j el)))
    × (∀ {v} → WellFounded (BlockCall bw {v = v}))
step-component-wf =
  accepted-component-frag-wf 40 stepSig 0
    stepSig-findPos stepSig-frag stepSig-biw stepSig-noMD stepSig-leadLams

stepBW : BlockWalks stepSig (0 ∷ 1 ∷ []) (0 ∷ 0 ∷ [])
stepBW = proj₁ step-component-wf

-- Non-vacuous mutual call chain on stepSig:
-- (1 , su ze) -> (0 , su ze) [unchanged argument, earlier index 0 < 1,
--                             measure (1 , 0) < (1 , 1)]
--             -> (1 , ze)    [smaller argument ze < su ze, later index 1 > 0,
--                             measure (0 , 1) < (1 , 0)]
stepB-calls-stepA-same :
  BlockCall stepBW {v = 0} (callAt 0 (su ze)) (callAt 1 (su ze))
stepB-calls-stepA-same =
  mkBlockCall refl refl
    (pa-hit
      (ema-else
        (em-su
          (ema-else
            (em-call refl refl refl refl refl refl refl)))))

stepA-calls-stepB-smaller :
  BlockCall stepBW {v = 0} (callAt 1 ze) (callAt 0 (su ze))
stepA-calls-stepB-smaller =
  mkBlockCall refl refl
    (pa-hit
      (ema-else
        (em-mNat-su refl refl
          (ema-else
            (em-su
              (ema-else
                (em-call refl refl refl refl refl refl refl)))))))

step-chain-acc : Acc (BlockCall stepBW {v = 0}) (callAt 1 (su ze))
step-chain-acc = proj₂ (proj₂ step-component-wf) (callAt 1 (su ze))

------------------------------------------------------------------------
-- 5. Sharpness of leadLams: Check leaves nextArg active inside arguments
--    when a body has no leading λ, allowing applyToBig (λ m → ...) to
--    pass checkSig! with component [1] while looping on ze in 4 ⟶ steps.
------------------------------------------------------------------------

private
  applyToBigTy : Tm 0
  applyToBigTy = pi affine (pi affine nat nat) (pi affine nat nat)

  applyToBigBody : Tm 0
  applyToBigBody =
    lam affine (pi affine nat nat)
      (lam affine nat
        (app (var (fsuc fzero)) (su (var fzero))))

  loop1Body : Tm 0
  loop1Body =
    app (def 0)
      (lam affine nat
        (mNat (var fzero) nat ze (app (def 1) (var fzero))))

  applyToBigDef : Def
  applyToBigDef = mkDef "applyToBig" run applyToBigTy applyToBigBody

  loop1Def : Def
  loop1Def = mkDef "loop1" run (pi affine nat nat) loop1Body

  loopSig : Sig
  loopSig = mkSig [] (applyToBigDef ∷ loop1Def ∷ [])

  loop1-iw : InWalk loop1Body
  loop1-iw =
    iw-app iw-def
      (iw-lam iw-nat
        (iw-mNat iw-var iw-nat iw-ze (iw-app iw-def iw-var)))

  loopSig-frag : FragSig loopSig
  FragSig.defs loopSig-frag zero .applyToBigDef refl =
    f-pi (f-pi f-nat f-nat) (f-pi f-nat f-nat)
    , f-lam (f-pi f-nat f-nat) (f-lam f-nat (f-app f-var (f-su f-var)))
  FragSig.defs loopSig-frag (suc zero) .loop1Def refl =
    f-pi f-nat f-nat , inWalk-Frag loop1-iw
  FragSig.defs loopSig-frag (suc (suc _)) _ ()
  FragSig.datas loopSig-frag _ _ ()

  -- 5 one-step call-by-name reductions from (loop1 0) back to (loop1 0):
  --   def 1 ze
  --   ⟶ (def 0 callback) ze           (δ on def 1)
  --   ⟶ ((λ g → λ x → g (su x)) callback) ze  (δ on def 0)
  --   ⟶ (λ x → callback (su x)) ze    (β on g)
  --   ⟶ callback (su ze)              (β on x)
  --   ⟶ mNat (su ze) nat ze (def 1 v0) (β on m)
  --   ⟶ def 1 ze                      (ιs)
  loop1-step₁ : loopSig ⊢[ run ] app (def 1) ze ⟶ app loop1Body ze
  loop1-step₁ = ⟶-app-f (⟶-δ refl refl)

  loop1-rest : loopSig ⊢[ run ] app loop1Body ze ⟶* app (def 1) ze
  loop1-rest =
    ⟶*-step (⟶-app-f (⟶-app-f (⟶-δ refl refl)))
      (⟶*-step (⟶-app-f ⟶-β)
        (⟶*-step ⟶-β
          (⟶*-step ⟶-β
            (⟶*-step ⟶-ιs ⟶*-refl))))

nonLeadLam-loops :
  ∃ λ σ → ∃ λ (d : Def) →
    (lookupDef σ 1 ≡ ok d)
    × (component σ 1 ≡ 1 ∷ [])
    × FragSig σ
    × InWalk (Def.dbody d)
    × (checkSig! σ ≡ ok tt)
    × (check 40 σ (defRec σ 1 (0 ∷ [])) Vec.[] (Def.dmode d) (Def.dbody d) (Def.dtype d) ≡ ok Vec.[])
    × (leadLams 1 (Def.dbody d) ≡ false)
    × (∃ λ (mid : Tm 0) → (σ ⊢[ run ] app (def 1) ze ⟶ mid) × (σ ⊢[ run ] mid ⟶* app (def 1) ze))
nonLeadLam-loops =
  loopSig , loop1Def
  , refl
  , refl
  , loopSig-frag
  , loop1-iw
  , refl
  , refl
  , refl
  , app loop1Body ze , loop1-step₁ , loop1-rest

------------------------------------------------------------------------
-- 6. Closed single-definition and declared-data (mData, GoodSig) mutual
--    block witnesses with heterogeneous recursive positions [0, 1].
------------------------------------------------------------------------

wbool-single-wf :
  Σ (BlockWalks wboolRecSig (0 ∷ []) (0 ∷ [])) λ bw →
    DefDescends wboolRecSig 0 × (∀ {v} → WellFounded (BlockCall bw {v = v}))
wbool-single-wf =
  accepted-single-wf 20 wboolRecSig 0 wboolRecDef 0 Vec.[]
    refl refl wboolRec-good wboolRec-iw refl refl

wbool-single-frag-wf :
  Σ (BlockWalks wboolRecSig (0 ∷ []) (0 ∷ [])) λ bw →
    DefDescends wboolRecSig 0 × (∀ {v} → WellFounded (BlockCall bw {v = v}))
wbool-single-frag-wf =
  accepted-single-frag-wf 20 wboolRecSig 0 wboolRecDef 0 Vec.[]
    refl refl wboolRec-frag wboolRec-iw refl refl refl

wbool-single-call :
  BlockCall (proj₁ wbool-single-wf) {v = 0} (callAt 0 ze) (callAt 0 (su ze))
wbool-single-call =
  mkBlockCall refl refl
    (pa-hit
      (ema-lam-body {mb = nothing}
        (ema-else
          (em-mNat-su refl refl
            (ema-else
              (em-call refl refl refl refl refl refl refl))))))

wbool-single-acc : Acc (BlockCall (proj₁ wbool-single-wf) {v = 0}) (callAt 0 (su ze))
wbool-single-acc = proj₂ (proj₂ wbool-single-wf) (callAt 0 (su ze))

-- Declared recursive data Box with constructors nil : Box and wrap : Box -> Box.
-- boxF0 : Box -> Nat descends at position 0 (unwrapping wrap via mData
-- and calling boxF1 at 1 > 0 on the smaller Box field at position 1).
-- boxF1 : Nat -> Box -> Nat descends at position 1 (passing its Box
-- argument unchanged to earlier boxF0 at 0 < 1, at position 0).
-- findPos rejects candidate [0, 0] and selects [0, 1].
boxData : DataDecl
boxData =
  mkData "Box" [] []
    (mkCtor "nil" (dty 0) ∷ mkCtor "wrap" (pi affine (dty 0) (dty 0)) ∷ [])

boxF0Ty : Tm 0
boxF0Ty = pi affine (dty 0) nat

boxF0Body : Tm 0
boxF0Body =
  lam affine (dty 0)
    (mData (var fzero) nat (0 ∷ 1 ∷ [])
      (ze ∷ lam affine (dty 0) (app (app (def 1) ze) (var fzero)) ∷ []))

boxF1Ty : Tm 0
boxF1Ty = pi affine nat (pi affine (dty 0) nat)

boxF1Body : Tm 0
boxF1Body =
  lam affine nat
    (lam affine (dty 0)
      (su (app (def 0) (var fzero))))

boxF0Def : Def
boxF0Def = mkDef "boxF0" run boxF0Ty boxF0Body

boxF1Def : Def
boxF1Def = mkDef "boxF1" run boxF1Ty boxF1Body

boxMutSig : Sig
boxMutSig = mkSig (boxData ∷ []) (boxF0Def ∷ boxF1Def ∷ [])

boxF0-iw : InWalk boxF0Body
boxF0-iw =
  iw-lam iw-dty
    (iw-mData iw-var iw-nat
      (iwl-∷ iw-ze
        (iwl-∷ (iw-lam iw-dty (iw-app (iw-app iw-def iw-ze) iw-var)) iwl-[])))

boxF1-iw : InWalk boxF1Body
boxF1-iw =
  iw-lam iw-nat
    (iw-lam iw-dty
      (iw-su (iw-app iw-def iw-var)))

boxMutSig-findPos :
  findPos 40 boxMutSig (component boxMutSig 0) (sharedArgs boxMutSig (component boxMutSig 0))
  ≡ just (0 ∷ 1 ∷ [])
boxMutSig-findPos = refl

boxMutSig-checks : checkSig! boxMutSig ≡ ok tt
boxMutSig-checks = refl

boxMutSig-frag : FragSig boxMutSig
FragSig.defs boxMutSig-frag zero .boxF0Def refl =
  f-pi f-dty f-nat , inWalk-Frag boxF0-iw
FragSig.defs boxMutSig-frag (suc zero) .boxF1Def refl =
  f-pi f-nat (f-pi f-dty f-nat) , inWalk-Frag boxF1-iw
FragSig.defs boxMutSig-frag (suc (suc _)) _ ()
FragSig.datas boxMutSig-frag zero .boxData refl =
  fi-[] , fc-∷ f-dty (fc-∷ (f-pi f-dty f-dty) fc-[])
FragSig.datas boxMutSig-frag (suc _) _ ()

boxMutSig-good : GoodSig boxMutSig
GoodSig.frag boxMutSig-good = boxMutSig-frag
GoodSig.tel boxMutSig-good zero .boxData refl zero .(mkCtor "nil" (dty 0)) refl =
  tel-end sp-[] refl
GoodSig.tel boxMutSig-good zero .boxData refl (suc zero) .(mkCtor "wrap" (pi affine (dty 0) (dty 0))) refl =
  tel-pi (tel-end sp-[] refl)
GoodSig.tel boxMutSig-good zero .boxData refl (suc (suc _)) _ ()
GoodSig.tel boxMutSig-good (suc _) _ ()

boxMutSig-biw : BlockInWalk boxMutSig (component boxMutSig 0)
boxMutSig-biw zero       .boxF0Def _ refl = boxF0-iw
boxMutSig-biw (suc zero) .boxF1Def _ refl = boxF1-iw
boxMutSig-biw (suc (suc _)) _      () _

boxMutSig-leadLams : BlockLeadLams boxMutSig (component boxMutSig 0) (0 ∷ 1 ∷ [])
boxMutSig-leadLams zero       .boxF0Def .0 _ refl refl = refl
boxMutSig-leadLams (suc zero) .boxF1Def .1 _ refl refl = refl
boxMutSig-leadLams (suc (suc _)) _      _  () _   _

box-component-wf :
  Σ (BlockWalks boxMutSig (0 ∷ 1 ∷ []) (0 ∷ 1 ∷ [])) λ bw →
    (∀ j (el : elemℕ j (0 ∷ 1 ∷ []) ≡ true) →
      SharedPosCert boxMutSig (0 ∷ 1 ∷ []) (0 ∷ 1 ∷ []) j (MemberCert.defEntry (bw j el)))
    × (∀ {v} → WellFounded (BlockCall bw {v = v}))
box-component-wf =
  accepted-component-wf 40 boxMutSig 0
    boxMutSig-findPos boxMutSig-good boxMutSig-biw boxMutSig-leadLams

boxBW : BlockWalks boxMutSig (0 ∷ 1 ∷ []) (0 ∷ 1 ∷ [])
boxBW = proj₁ box-component-wf

boxWrapNil : Tm 0
boxWrapNil = app (ctor 0 1) (ctor 0 0)

boxF1-calls-boxF0-same :
  BlockCall boxBW {v = 0} (callAt 0 boxWrapNil) (callAt 1 boxWrapNil)
boxF1-calls-boxF0-same =
  mkBlockCall refl refl
    (pa-step {mb = nothing}
      (pa-hit
        (ema-else
          (em-su
            (ema-else
              (em-call refl refl refl refl refl refl refl))))))

boxF0-calls-boxF1-smaller :
  BlockCall boxBW {v = 0} (callAt 1 (ctor 0 0)) (callAt 0 boxWrapNil)
boxF0-calls-boxF1-smaller =
  mkBlockCall refl refl
    (pa-hit
      (ema-else
        (em-mData-ctor {ci = 1} {fieldArgs = ctor 0 0 ∷ []} refl refl
          (emba-there
            (emba-here
              (emra-body
                (emra-end
                  (ema-else
                    (em-call refl refl refl refl refl refl refl)))))))))

box-chain-acc : Acc (BlockCall boxBW {v = 0}) (callAt 1 boxWrapNil)
box-chain-acc = proj₂ (proj₂ box-component-wf) (callAt 1 boxWrapNil)
