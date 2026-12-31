------------------------------------------------------------------------
-- Descent of an accepted recursive call.
--
-- checkRecGo tests the head of a maximal application spine: the
-- argument at the callee's position is a smaller variable, or the
-- caller's own argument passed unchanged to a definition earlier in
-- the signature. recPasses, recDescend and checkRecSpine name that
-- test. HeadOk is the same test as a relation. Fuel is not in the
-- statement. checkRecGo-sound maps an accepting run to a HeadOk
-- derivation, by the shape of the term.
--
-- Descends is the walk infer takes. At is the walk check takes. They
-- disagree exactly where check sets the coinductive flag. Only an
-- unfold whose expected type converts to a ν, bare or applied
-- (UnfGoal), sets that flag, and only inside At. A bare ν does not
-- set it. Descends never sets it.
--
-- A definition descends when its body is At its declared type under
-- defRec (DefDescends). defRec starts with the flag clear and with
-- the block equal to the mutual component, so one relation covers a
-- single definition and a mutual group. An unapplied member of that
-- block has no derivation (no-self, no-loop).
--
-- The smaller bit is set only by a successor arm whose scrutinee is
-- already smaller or the recursive argument, and by a constructor
-- field of such a scrutinee whose domain is headed by that data type.
-- A λ marks the recursive argument, not a smaller one.
--
-- checkRecGo-small is the non-mutual cut of that leaf. It needs
-- NoEarlier: no member of the block is strictly earlier than self.
-- earlier (just s) i is i <ᵇ s. A block equal to [self] has this.
-- So does a block whose least index is self: every other member has
-- a greater index (least-no-earlier). Under it, an accepted in-block
-- head carries a variable marked in RecSt.smaller. The earlier-callee
-- disjunct of recPasses is not a descent in this cut. A block member
-- strictly below self is outside the theorem. A self-call cannot use
-- that disjunct, because earlier (just i) i is false.
-- checkRecGo⇒Descends is that certificate. Its recursion is the spine
-- checkRecGo already walks: apps, then posOf, lookupList, and
-- recPasses. The function is applied as checkRecGo rs t. σ is not an
-- argument, and the lemma does not look a definition up.
--
-- The Descends and At walks describe subterms. Muro.DescentAccept
-- builds them from an accepting check of a term in InWalk, by
-- structural recursion on that witness (and InWalkL on match arms),
-- outside this module and outside Check's mutual infer/check block.
-- InWalk covers every inductive former of Muro.Frag except the F32
-- scalars (f-f32ty, f-f32) and path, Kan, and interval terms
-- (f-ivl, f-i0, f-i1, f-pathP, f-plam, f-papp, f-coe, f-hcom):
-- variables, Nat/Unit/Empty and their recursors, nullary WBool, Type,
-- Π, λ, application, annotation, def, declared data types, constructors
-- and constructor spines, match on declared data (tracking recursive
-- constructor fields in RecSt.smaller), products, pairs, let (letp),
-- identity, rfl, and rewrite. Coinductive forms (ν, unfold, uncons)
-- stay with Muro.Productive, and path, Kan, and interval terms, other
-- machine words, I64, F32 scalars, and Tensor stay outside InWalk.
-- Fuel is operational around whnf and conv and is
-- not part of either walk. Fuel exhaustion is not a descent failure.
-- single-descends is the descent certificate for one definition whose
-- block is exactly [self]. The lookupDef equation is the one the
-- caller already has. The certificate is DefDescends and CallsA.
-- DefDescends packages that lookup and the given At derivation.
-- CallsA uses Clear from the [self] block: outside an unfold guard,
-- every maximal call in that derivation passes a smaller variable.
-- callBelowA and calls-wf are separate. callBelowA says every
-- application calls its function subderivation and its argument
-- subderivation, both strictly smaller in height by app-fun-< and
-- app-arg-<. calls-wf says the call relation on every walk of a
-- signature is well-founded, as a subrelation of the inverse image
-- of _<_ along that height. Neither uses the lookup, the block, or
-- acceptance, so the certificate returns neither. The height is not
-- a constructor subterm of the call, and the certificate is not
-- accessibility of a number. Muro.DescentWF lifts NoEarlier to mutual
-- blocks and earlier-index calls and proves well-foundedness of the
-- lexicographic (argument size, definition index) call relation. This
-- is not evaluation, not normalisation, and not Empty-evid.
-- ⊢ is unchanged: the descent certificate is the separate lemma
-- accepted-single, not a premise of ⇒-def.
--
-- Extra inhabitants of the walks, named so the statement stays the
-- checker's. d-pi is the infer walk of a Π and d-knd is the checkTy
-- walk, so a kind and a small Π are not the same clause. An
-- application argument is At a domain the derivation names; a
-- hand-written derivation need not use the Π domain the checker
-- inferred. A match names its data index and its parameter and index
-- spines. A rewrite names the right-hand side its motive is
-- instantiated at. The coinductive flag, once set by a genuine
-- UnfGoal, exempts evidence; a derivation can pick a non-erased
-- quantity and walk an argument in evidence that the checker would
-- walk in spec. The converse, that every derivation is one the
-- checker builds, is not claimed. None of these give a bare
-- self-call a derivation: at defRec the flag is clear, the
-- definition is in its block, and SelfOk has no inhabitant.
--
-- This is not a proof that evaluation terminates, not normalisation,
-- and not Empty-evid. Productivity of an unfold is a separate theorem.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.Descent where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List.Base using (List; []; _∷_; _++_; length; drop)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base
  using (ℕ; zero; suc; _≡ᵇ_; _<ᵇ_; _+_; _≤_; _<_; _⊔_; z≤n; s≤s)
open import Data.Nat.Induction using (<-wellFounded)
open import Induction.WellFounded using (WellFounded)
import Induction.WellFounded as WfInd
import Relation.Binary.Construct.On as On
open import Data.Nat.Properties using (+-suc)
open import Data.Vec.Base using (lookup)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; cong; subst)

open import Muro.Base
open import Muro.Syntax
open import Muro.Subst
open import Muro.Check
open import Muro.Convert using (_⊢[_]_≈_)
open import Muro.Data using (Clash)

------------------------------------------------------------------------
-- Shape tests the two walks disagree on.
------------------------------------------------------------------------

def? : ∀ {n} → Tm n → Maybe ℕ
def? (def i) = just i
def? _       = nothing

isLam : ∀ {n} → Tm n → Bool
isLam (lam _ _ _) = true
isLam _           = false

isPi : ∀ {n} → Tm n → Bool
isPi (pi _ _ _) = true
isPi _          = false

-- check′ handles these before the infer fallback. A checked unf must
-- not be read as the infer walk: that walk would mark a binder the
-- checker does not mark.
isCheckForm : ∀ {n} → Tm n → Bool
isCheckForm (lam _ _ _) = true
isCheckForm rfl         = true
isCheckForm (pair _ _)  = true
isCheckForm (letp _ _)  = true
isCheckForm (unf _ _)   = true
isCheckForm _           = false

-- instParams with the whnf steps omitted. Under a telescope whnf is
-- the identity, so the two agree; that equality is not stated here.
instTel : ∀ {n} → Tm n → List (Tm n) → Maybe (Tm n)
instTel t []             = just t
instTel (pi _ _ B) (p ∷ ps) = instTel (inst B p) ps
instTel _ (_ ∷ _)        = nothing

guardRs : ∀ {n} → Bool → RecSt n → RecSt n
guardRs false rs = rs
guardRs true  rs = setGuard rs

-- The type of a live match arm once its field λs are peeled: the
-- motive at the constructor target's indices and at the constructor
-- applied to the fields seen so far.
armGoal : ∀ {n} → ℕ → ℕ → Tm n → Tm n → List (Tm n) → ℕ → Tm n
armGoal di np mot ty args ci =
  appsFrom mot
    (drop np (proj₂ (apps ty)) ++ (appsFrom (ctor di ci) args ∷ []))

------------------------------------------------------------------------
-- The leaf test.
------------------------------------------------------------------------

data Passes {n} (rs : RecSt n) (i : ℕ) : Tm n → Set where
  ps-small : ∀ {a} → isSmallerVar rs a ≡ true → Passes rs i a
  ps-early : ∀ {a} → isArgVar rs a ≡ true → earlier (RecSt.self rs) i ≡ true
           → Passes rs i a

data HeadOk {n} (rs : RecSt n) : Tm n × List (Tm n) → Set where
  hk-out : ∀ {i as} → elemℕ i (RecSt.block rs) ≡ false
         → HeadOk rs (def i , as)
  hk-in  : ∀ {i as a p}
         → elemℕ i (RecSt.block rs) ≡ true
         → posOf (RecSt.block rs) (RecSt.poss rs) i ≡ just p
         → lookupList as p ≡ ok a
         → Passes rs i a
         → HeadOk rs (def i , as)
  hk-ndef : ∀ {h as} → def? h ≡ nothing → HeadOk rs (h , as)

-- How checkRec accepts. The coinductive exemption is evidence only,
-- and only where the flag is already set. A head of a larger spine
-- is not the maximal spine.
data CallOk (m : Mode) (hd : Bool) {n} (rs : RecSt n) (t : Tm n) : Set where
  co-hd    : hd ≡ true → CallOk m hd rs t
  co-coind : m ≡ evid → RecSt.coind rs ≡ true → CallOk m hd rs t
  co-go    : HeadOk rs (apps t) → CallOk m hd rs t

-- How selfApplied accepts an unapplied def. The same three reasons.
data SelfOk (m : Mode) (hd : Bool) {n} (rs : RecSt n) (i : ℕ) : Set where
  so-hd    : hd ≡ true → SelfOk m hd rs i
  so-coind : m ≡ evid → RecSt.coind rs ≡ true → SelfOk m hd rs i
  so-out   : elemℕ i (RecSt.block rs) ≡ false → SelfOk m hd rs i

-- The expected type of an unfold, and whether the checker treats the
-- step as an applied ν family. A bare ν, even one whose body is a λ,
-- does not set the flag. The seed type is not an index: the bare
-- clause does not read it, and the applied clause reads the ν.
data UnfGoal (σ : Sig) {n} (T S goal : Tm n) : Bool → Set where
  ug-bare : ∀ {F}
          → σ ⊢[ spec ] T ≈ nu F
          → σ ⊢[ spec ] goal ≈ inst F S
          → UnfGoal σ T S goal false
  ug-app  : ∀ {q A b idx idxs}
          → σ ⊢[ spec ] T ≈ appsFrom (nu (lam q A b)) (idx ∷ idxs)
          → σ ⊢[ spec ] goal
              ≈ applyFam (inst (lam q A b) (nu (lam q A b))) (idx ∷ idxs)
          → UnfGoal σ T S goal true

------------------------------------------------------------------------
-- An accepting leaf is a derivation.
------------------------------------------------------------------------

-- The conjunction left once a smaller variable has been ruled out.
recPasses-arg : ∀ {n} (rs : RecSt n) i (a : Tm n)
  → (isArgVar rs a ∧ earlier (RecSt.self rs) i) ≡ true
  → Passes rs i a
recPasses-arg rs i a eq with isArgVar rs a in ar
recPasses-arg rs i a eq | true = ps-early ar eq
recPasses-arg rs i a () | false

recPasses-sound : ∀ {n} (rs : RecSt n) i (a : Tm n)
  → recPasses rs i a ≡ true
  → Passes rs i a
recPasses-sound rs i a eq with isSmallerVar rs a in sm
recPasses-sound rs i a eq | true = ps-small sm
recPasses-sound rs i a eq | false = recPasses-arg rs i a eq

recDescend-sound : ∀ {n} (rs : RecSt n) i (args : List (Tm n))
  → elemℕ i (RecSt.block rs) ≡ true
  → recDescend rs i args ≡ ok tt
  → HeadOk rs (def i , args)
recDescend-sound rs i args bel eq
  with posOf (RecSt.block rs) (RecSt.poss rs) i in pq
recDescend-sound rs i args bel eq | nothing = ⊥-elim (fail≢ok eq)
recDescend-sound rs i args bel eq | just p
  with lookupList args p in lq
recDescend-sound rs i args bel eq | just p | fail _ = ⊥-elim (fail≢ok eq)
recDescend-sound rs i args bel eq | just p | ok a
  with recPasses rs i a in rq
recDescend-sound rs i args bel eq | just p | ok a | true =
  hk-in bel pq lq (recPasses-sound rs i a rq)
recDescend-sound rs i args bel eq | just p | ok a | false = ⊥-elim (fail≢ok eq)

defSpine : ∀ {n} (rs : RecSt n) i (args : List (Tm n))
  → checkRecSpine rs (def i , args) ≡ ok tt
  → HeadOk rs (def i , args)
defSpine rs i args eq with elemℕ i (RecSt.block rs) in bel
defSpine rs i args eq | false = hk-out bel
defSpine rs i args eq | true  = recDescend-sound rs i args bel eq

-- def? returns just only on def. The other constructors are absurd.
defSpineGo : ∀ {n} (rs : RecSt n) h i (args : List (Tm n))
  → def? h ≡ just i
  → checkRecSpine rs (h , args) ≡ ok tt
  → HeadOk rs (h , args)
defSpineGo rs (def i) .i args refl eq = defSpine rs i args eq
defSpineGo rs (var _) _ _ () _
defSpineGo rs typ _ _ () _
defSpineGo rs (pi _ _ _) _ _ () _
defSpineGo rs (lam _ _ _) _ _ () _
defSpineGo rs (app _ _) _ _ () _
defSpineGo rs nat _ _ () _
defSpineGo rs ze _ _ () _
defSpineGo rs (su _) _ _ () _
defSpineGo rs unit _ _ () _
defSpineGo rs one _ _ () _
defSpineGo rs empty _ _ () _
defSpineGo rs (dty _) _ _ () _
defSpineGo rs (ctor _ _) _ _ () _
defSpineGo rs (mData _ _ _ _) _ _ () _
defSpineGo rs (mNat _ _ _ _) _ _ () _
defSpineGo rs (mEmp _ _) _ _ () _
defSpineGo rs (mUnit _ _ _) _ _ () _
defSpineGo rs (idt _ _ _) _ _ () _
defSpineGo rs rfl _ _ () _
defSpineGo rs (rwt _ _ _) _ _ () _
defSpineGo rs (ann _ _) _ _ () _
defSpineGo rs (prod _ _) _ _ () _
defSpineGo rs (pair _ _) _ _ () _
defSpineGo rs (letp _ _) _ _ () _
defSpineGo rs (nu _) _ _ () _
defSpineGo rs (unf _ _) _ _ () _
defSpineGo rs (ucons _) _ _ () _
defSpineGo rs i64 _ _ () _
defSpineGo rs f32ty _ _ () _
defSpineGo rs (tensor _ _) _ _ () _
defSpineGo rs (addi _ _) _ _ () _
defSpineGo rs (muli _ _) _ _ () _
defSpineGo rs (addt _ _) _ _ () _
defSpineGo rs (toi64 _) _ _ () _
defSpineGo rs (packi _ _) _ _ () _
defSpineGo rs (word _ _) _ _ () _
defSpineGo rs (f32 _ _) _ _ () _
defSpineGo rs ivl _ _ () _
defSpineGo rs i0 _ _ () _
defSpineGo rs i1 _ _ () _
defSpineGo rs (pathP _ _ _) _ _ () _
defSpineGo rs (plam _) _ _ () _
defSpineGo rs (papp _ _) _ _ () _
defSpineGo rs (coe _ _ _ _) _ _ () _
defSpineGo rs (hcom _ _ _ _ _ _ _) _ _ () _
defSpineGo rs (trunc _) _ _ () _
defSpineGo rs (tinc _) _ _ () _
defSpineGo rs (tsquash _ _ _) _ _ () _
defSpineGo rs (trec _ _ _ _ _) _ _ () _
defSpineGo rs (quot _ _) _ _ () _
defSpineGo rs (qcls _) _ _ () _
defSpineGo rs (qeq _ _ _ _) _ _ () _
defSpineGo rs (qsquash _ _ _) _ _ () _
defSpineGo rs (qind _ _ _ _ _ _ _) _ _ () _
defSpineGo rs (pdiscr _ _) _ _ () _

-- The non-def clause of checkRecSpine does not inspect the head, so
-- the proof that the head is not a def is the equation from def?.
checkRecSpine-sound : ∀ {n} (rs : RecSt n) h (args : List (Tm n))
  → checkRecSpine rs (h , args) ≡ ok tt
  → HeadOk rs (h , args)
checkRecSpine-sound rs h args eq with def? h in deq
checkRecSpine-sound rs h args eq | nothing = hk-ndef deq
checkRecSpine-sound rs h args eq | just i  = defSpineGo rs h i args deq eq

checkRecGo-sound : ∀ {n} (rs : RecSt n) (t : Tm n)
  → checkRecGo rs t ≡ ok tt
  → HeadOk rs (apps t)
checkRecGo-sound rs t eq =
  checkRecSpine-sound rs (proj₁ (apps t)) (proj₂ (apps t)) eq

checkRec-sound : ∀ {n} m hd (rs : RecSt n) t
  → checkRec m hd rs t ≡ ok tt
  → CallOk m hd rs t
checkRec-sound m true rs t eq = co-hd refl
checkRec-sound evid false rs t eq with RecSt.coind rs in cf
checkRec-sound evid false rs t eq | true  = co-coind refl cf
checkRec-sound evid false rs t eq | false = co-go (checkRecGo-sound rs t eq)
checkRec-sound run  false rs t eq = co-go (checkRecGo-sound rs t eq)
checkRec-sound spec false rs t eq = co-go (checkRecGo-sound rs t eq)

------------------------------------------------------------------------
-- Non-mutual cut. The checker also accepts an unchanged recOk
-- argument passed to a callee whose index is strictly below self.
-- That disjunct is impossible when no block member is earlier than
-- self. The split is the one checkRecSpine already makes: a maximal
-- spine is a head and its arguments (apps), and the head is either
-- def or not. That is a constructor decomposition, so the certificate
-- is structural on the spine. It does not follow infer or check.
------------------------------------------------------------------------

false≢true : false ≡ true → ⊥
false≢true ()

-- n <ᵇ n is false by the clauses of _<ᵇ_. earlier (just i) i is that test.
<ᵇ-irrefl : ∀ n → (n <ᵇ n) ≡ false
<ᵇ-irrefl zero    = refl
<ᵇ-irrefl (suc n) = <ᵇ-irrefl n

not-earlier-self : ∀ i → earlier (just i) i ≡ false
not-earlier-self i = <ᵇ-irrefl i

-- No callee in the block is strictly earlier than the definition
-- being checked. earlier (just s) i is i <ᵇ s. A block equal to
-- [self] has this. So does a block whose least index is self.
-- A member strictly below self does not.
NoEarlier : ∀ {n} → RecSt n → Set
NoEarlier rs =
  ∀ i → elemℕ i (RecSt.block rs) ≡ true → earlier (RecSt.self rs) i ≡ false

elem-one : ∀ i j → elemℕ i (j ∷ []) ≡ true → i ≡ j
elem-one i j eq with i ≡ᵇ j in beq
... | true  = ≡ᵇ-≡ i j beq
... | false = ⊥-elim (false≢true eq)

-- The checker's non-mutual shape: self is just i and the block is [i].
singleton-no-earlier : ∀ {n} (rs : RecSt n) i
  → RecSt.self rs ≡ just i
  → RecSt.block rs ≡ i ∷ []
  → NoEarlier rs
singleton-no-earlier rs i seq blk j el rewrite seq | blk =
  subst (λ k → earlier (just i) k ≡ false) (sym (elem-one j i el))
    (not-earlier-self i)

-- i <ᵇ s is false once s ≤ i.
<ᵇ-≤ : ∀ i s → s ≤ i → (i <ᵇ s) ≡ false
<ᵇ-≤ zero    zero    z≤n      = refl
<ᵇ-≤ zero    (suc _) ()
<ᵇ-≤ (suc _) zero    _        = refl
<ᵇ-≤ (suc i) (suc s) (s≤s le) = <ᵇ-≤ i s le

-- NoEarlier when self is the least index of the block. Every member
-- is self or a greater index, so none is strictly earlier. A singleton
-- block is the special case singleton-no-earlier.
least-no-earlier : ∀ {n} (rs : RecSt n) s
  → RecSt.self rs ≡ just s
  → (∀ i → elemℕ i (RecSt.block rs) ≡ true → s ≤ i)
  → NoEarlier rs
least-no-earlier rs s seq le i el rewrite seq = <ᵇ-≤ i s (le i el)

-- isSmallerVar is true only of a variable whose smaller bit is set.
smaller-ix : ∀ {n} (rs : RecSt n) (a : Tm n)
  → isSmallerVar rs a ≡ true
  → ∃ λ (x : Fin n) → a ≡ var x × lookup (RecSt.smaller rs) x ≡ true
smaller-ix rs (var x) eq = x , refl , eq
smaller-ix rs typ ()
smaller-ix rs (pi _ _ _) ()
smaller-ix rs (lam _ _ _) ()
smaller-ix rs (app _ _) ()
smaller-ix rs nat ()
smaller-ix rs ze ()
smaller-ix rs (su _) ()
smaller-ix rs unit ()
smaller-ix rs one ()
smaller-ix rs empty ()
smaller-ix rs (dty _) ()
smaller-ix rs (ctor _ _) ()
smaller-ix rs (mData _ _ _ _) ()
smaller-ix rs (mNat _ _ _ _) ()
smaller-ix rs (mEmp _ _) ()
smaller-ix rs (mUnit _ _ _) ()
smaller-ix rs (idt _ _ _) ()
smaller-ix rs rfl ()
smaller-ix rs (rwt _ _ _) ()
smaller-ix rs (def _) ()
smaller-ix rs (ann _ _) ()
smaller-ix rs (prod _ _) ()
smaller-ix rs (pair _ _) ()
smaller-ix rs (letp _ _) ()
smaller-ix rs (nu _) ()
smaller-ix rs (unf _ _) ()
smaller-ix rs (ucons _) ()
smaller-ix rs i64 ()
smaller-ix rs f32ty ()
smaller-ix rs (tensor _ _) ()
smaller-ix rs (addi _ _) ()
smaller-ix rs (muli _ _) ()
smaller-ix rs (addt _ _) ()
smaller-ix rs (toi64 _) ()
smaller-ix rs (packi _ _) ()
smaller-ix rs (word _ _) ()
smaller-ix rs (f32 _ _) ()
smaller-ix rs ivl ()
smaller-ix rs i0 ()
smaller-ix rs i1 ()
smaller-ix rs (pathP _ _ _) ()
smaller-ix rs (plam _) ()
smaller-ix rs (papp _ _) ()
smaller-ix rs (coe _ _ _ _) ()
smaller-ix rs (hcom _ _ _ _ _ _ _) ()
smaller-ix rs (trunc _) ()
smaller-ix rs (tinc _) ()
smaller-ix rs (tsquash _ _ _) ()
smaller-ix rs (trec _ _ _ _ _) ()
smaller-ix rs (quot _ _) ()
smaller-ix rs (qcls _) ()
smaller-ix rs (qeq _ _ _ _) ()
smaller-ix rs (qsquash _ _ _) ()
smaller-ix rs (qind _ _ _ _ _ _ _) ()
smaller-ix rs (pdiscr _ _) ()

-- An accepted leaf under NoEarlier. An in-block head stores the
-- smaller variable. There is no constructor for the earlier disjunct.
data SmallHead {n} (rs : RecSt n) : Tm n × List (Tm n) → Set where
  sm-out : ∀ {i as} → elemℕ i (RecSt.block rs) ≡ false
         → SmallHead rs (def i , as)
  sm-in  : ∀ {i as a p}
         → elemℕ i (RecSt.block rs) ≡ true
         → posOf (RecSt.block rs) (RecSt.poss rs) i ≡ just p
         → lookupList as p ≡ ok a
         → (∃ λ (x : Fin n) → a ≡ var x × lookup (RecSt.smaller rs) x ≡ true)
         → SmallHead rs (def i , as)
  sm-ndef : ∀ {h as} → def? h ≡ nothing → SmallHead rs (h , as)

passes-small : ∀ {n} (rs : RecSt n) i (a : Tm n)
  → NoEarlier rs
  → elemℕ i (RecSt.block rs) ≡ true
  → Passes rs i a
  → isSmallerVar rs a ≡ true
passes-small rs i a ne bel (ps-small sm) = sm
passes-small rs i a ne bel (ps-early _ er) =
  ⊥-elim (false≢true (trans (sym (ne i bel)) er))

head-small : ∀ {n} (rs : RecSt n) sp
  → NoEarlier rs
  → HeadOk rs sp
  → SmallHead rs sp
head-small rs (def _ , _) ne (hk-out out) = sm-out out
head-small rs (def _ , _) ne (hk-in bel pq lq ps) =
  sm-in bel pq lq (smaller-ix _ _ (passes-small _ _ _ ne bel ps))
head-small rs (_ , _) ne (hk-ndef nd) = sm-ndef nd

-- Accepting checkRecGo, under NoEarlier, is a smaller-variable
-- certificate on the maximal spine. Fuel does not appear.
checkRecGo-small : ∀ {n} (rs : RecSt n) (t : Tm n)
  → NoEarlier rs
  → checkRecGo rs t ≡ ok tt
  → SmallHead rs (apps t)
checkRecGo-small rs t ne eq = head-small rs (apps t) ne (checkRecGo-sound rs t eq)

selfRefused-sound : ∀ {n} (rs : RecSt n) i
  → selfRefused rs i ≡ ok tt
  → elemℕ i (RecSt.block rs) ≡ false
selfRefused-sound rs i eq with elemℕ i (RecSt.block rs)
selfRefused-sound rs i () | true
selfRefused-sound rs i eq | false = refl

selfApplied-sound : ∀ {n} m hd (rs : RecSt n) i
  → selfApplied m hd rs i ≡ ok tt
  → SelfOk m hd rs i
selfApplied-sound m true rs i eq = so-hd refl
selfApplied-sound evid false rs i eq with RecSt.coind rs in cf
selfApplied-sound evid false rs i eq | true  = so-coind refl cf
selfApplied-sound evid false rs i eq | false = so-out (selfRefused-sound rs i eq)
selfApplied-sound run  false rs i eq = so-out (selfRefused-sound rs i eq)
selfApplied-sound spec false rs i eq = so-out (selfRefused-sound rs i eq)

------------------------------------------------------------------------
-- A definition is in its own block. reaches asks cur ≡ tgt before it
-- expands any edge, and that answer is true of a node and itself, so
-- the accessibility argument is not inspected.
------------------------------------------------------------------------

≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
≡ᵇ-refl zero    = refl
≡ᵇ-refl (suc n) = ≡ᵇ-refl n

reaches-self : ∀ σ i → reaches σ i i ≡ true
reaches-self σ i rewrite ≡ᵇ-refl i = refl

+-zero : ∀ m → m + zero ≡ m
+-zero zero    = refl
+-zero (suc m) = cong suc (+-zero m)

squeeze : ∀ {j i} → j ≤ i → suc i ≤ j → ⊥
squeeze z≤n ()
squeeze (s≤s le) (s≤s lt) = squeeze le lt

step≤ : ∀ {j i} → j ≤ i → (i ≡ᵇ j) ≡ false → suc j ≤ i
step≤ {zero} {zero} z≤n ()
step≤ {zero} {suc i} z≤n _ = s≤s z≤n
step≤ {suc j} {suc i} (s≤s le) eq = s≤s (step≤ le eq)
step≤ {suc _} {zero} () _

raise : ∀ j i n → i < j + suc n → i < suc j + n
raise j i n lt rewrite +-suc j n = lt

-- Membership of i is unchanged by a cons of some other j, whether or
-- not that j is in the component.
compGo-mem : ∀ σ i j d ds
  → (i ≡ᵇ j) ≡ false
  → elemℕ i (compGo σ i j (d ∷ ds)) ≡ elemℕ i (compGo σ i (suc j) ds)
compGo-mem σ i j d ds neq with reaches σ i j ∧ reaches σ j i
... | false = refl
... | true rewrite neq = refl

compGo-hit : ∀ σ i j d ds
  → (i ≡ᵇ j) ≡ true
  → elemℕ i (compGo σ i j (d ∷ ds)) ≡ true
compGo-hit σ i j d ds beq
  rewrite ≡ᵇ-≡ i j beq
        | reaches-self σ j
        | ≡ᵇ-refl j
  = refl

compGo-self : ∀ σ i j ds
  → j ≤ i
  → i < j + length ds
  → elemℕ i (compGo σ i j ds) ≡ true
compGo-self σ i j [] le lt rewrite +-zero j = ⊥-elim (squeeze le lt)
compGo-self σ i j (d ∷ ds) le lt = onEq (i ≡ᵇ j) refl le
  where
    -- A with on i ≡ᵇ j reduces the goal and not the callee, so the
    -- boolean is passed with its equation instead.
    onEq : (b : Bool) → (i ≡ᵇ j) ≡ b → j ≤ i
         → elemℕ i (compGo σ i j (d ∷ ds)) ≡ true
    onEq true beq _ = compGo-hit σ i j d ds beq
    onEq false beq le′ =
      trans (compGo-mem σ i j d ds beq)
            (compGo-self σ i (suc j) ds (step≤ le′ beq)
               (raise j i (length ds) lt))

component-self : ∀ σ i → i < length (Sig.defs σ) → elemℕ i (component σ i) ≡ true
component-self σ i lt = compGo-self σ i zero (Sig.defs σ) z≤n lt

defRec-coind : ∀ σ i ps → RecSt.coind (defRec σ i ps) ≡ false
defRec-coind σ i ps = refl

defRec-block : ∀ σ i ps → RecSt.block (defRec σ i ps) ≡ component σ i
defRec-block σ i ps = refl

lookupList-len : ∀ {A : Set} (xs : List A) i {a : A}
  → lookupList xs i ≡ ok a → i < length xs
lookupList-len []       i       ()
lookupList-len (_ ∷ _)  zero    _  = s≤s z≤n
lookupList-len (_ ∷ xs) (suc i) eq = s≤s (lookupList-len xs i eq)

lookupDef-len : ∀ σ i {d} → lookupDef σ i ≡ ok d → i < length (Sig.defs σ)
lookupDef-len σ i eq = lookupList-len (Sig.defs σ) i eq

-- No unapplied self-call at a clear flag, inside the block, off the
-- head of a spine.
no-self : ∀ {n} m hd (rs : RecSt n) i
  → RecSt.coind rs ≡ false
  → elemℕ i (RecSt.block rs) ≡ true
  → hd ≡ false
  → SelfOk m hd rs i
  → ⊥
no-self m hd rs i cf bel hdf (so-hd eq) = ⊥-elim (true≢false (trans (sym eq) hdf))
no-self m hd rs i cf bel hdf (so-coind _ cg) = ⊥-elim (true≢false (trans (sym cg) cf))
no-self m hd rs i cf bel hdf (so-out out) = ⊥-elim (true≢false (trans (sym bel) out))

------------------------------------------------------------------------
-- The two walks. Subterms the checker infers are Descends. Subterms
-- the checker checks are At. rs, the mode and the head bit are
-- parameters; a recursive occurrence may instantiate them differently.
------------------------------------------------------------------------

mutual
  data Descends (σ : Sig) (m : Mode) (hd : Bool) {n} (rs : RecSt n) : Tm n → Set
  data At (σ : Sig) (m : Mode) {n} (rs : RecSt n) : Tm n → Tm n → Set
  data Arm (σ : Sig) (m : Mode) {n} (rs : RecSt n)
           (di : ℕ) (sm : Bool) (np ci : ℕ) (mot : Tm n)
         : Tm n → Tm n → List (Tm n) → Set
  data Brs (σ : Sig) (m : Mode) {n} (rs : RecSt n)
           (di : ℕ) (sm : Bool) (np : ℕ)
           (params idxs : List (Tm n)) (mot : Tm n)
         : ℕ → List Ctor → List (Tm n) → Set
  data Mot (σ : Sig) {n} (rs : RecSt n) (di : ℕ)
         : List (Qty × Tm 0) → List (Tm n) → Tm (suc n) → Set

  data Descends σ m hd {n} rs where
    d-var : ∀ {x} → Descends σ m hd rs (var x)
    d-ze  : Descends σ m hd rs ze
    d-one : Descends σ m hd rs one
    d-su  : ∀ {t}
          → At σ m (clearNext rs) t nat
          → Descends σ m hd rs (su t)
    d-nat   : Descends σ m hd rs nat
    d-unit  : Descends σ m hd rs unit
    d-empty : Descends σ m hd rs empty
    d-wbool : Descends σ m hd rs (word wbool [])
    d-typ   : Descends σ m hd rs typ
    d-dty   : ∀ {i} → Descends σ m hd rs (dty i)
    d-ctor  : ∀ {di ci} → Descends σ m hd rs (ctor di ci)

    d-def : ∀ {i}
          → SelfOk m hd rs i
          → Descends σ m hd rs (def i)

    d-lam : ∀ {q A t}
          → Descends σ spec false rs A
          → Descends σ m false (extRec rs false false) t
          → Descends σ m hd rs (lam q A t)

    -- The domain is named. It is the checker's viewPi domain in the
    -- reflection proof, and a chosen term in a hand-written derivation.
    d-app : ∀ {f a} {q : Qty} {A : Tm n}
          → CallOk m hd rs (app f a)
          → Descends σ m true rs f
          → At σ (fieldMode q m) (clearNext rs) a A
          → Descends σ m hd rs (app f a)

    -- Infer of a Π checks the codomain at Type. checkTy of a Π
    -- checks both sides as types, so a kind is this clause.
    d-pi : ∀ {q A B}
         → Descends σ spec false rs A
         → At σ spec (extRec rs false false) B typ
         → Descends σ m hd rs (pi q A B)

    d-knd : ∀ {q A B}
          → Descends σ spec false rs A
          → Descends σ spec false (extRec rs false false) B
          → Descends σ m hd rs (pi q A B)

    d-idt : ∀ {A a b}
          → Descends σ spec false rs A
          → At σ spec (clearNext rs) a A
          → At σ spec (clearNext rs) b A
          → Descends σ m hd rs (idt A a b)

    -- r is the right-hand side the motive is opened at. The checker
    -- reads it from the inferred equation.
    d-rwt : ∀ {eq P t r}
          → Descends σ (rwtMode m) false rs eq
          → Descends σ spec false (extRec rs false false) P
          → At σ m (clearNext rs) t (inst P r)
          → Descends σ m hd rs (rwt eq P t)

    d-ann : ∀ {e A}
          → Descends σ spec false rs A
          → At σ m (clearNext rs) e A
          → Descends σ m hd rs (ann e A)

    d-prod : ∀ {A B}
           → At σ spec (clearNext rs) A typ
           → At σ spec (clearNext rs) B typ
           → Descends σ m hd rs (prod A B)

    d-pair : ∀ {a b}
           → Descends σ m false rs a
           → Descends σ m false rs b
           → Descends σ m hd rs (pair a b)

    d-letp : ∀ {e t}
           → Descends σ m false rs e
           → Descends σ m false (extRec (extRec rs false false) false false) t
           → Descends σ m hd rs (letp e t)

    d-nu : ∀ {F K}
         → nuKind F ≡ ok K
         → At σ spec (extRec rs false false) F (wk K)
         → Descends σ m hd rs (nu F)

    -- Infer of unfold does not set the flag. The checker sets it only
    -- when checking an unfold against a type.
    d-unf : ∀ {s f}
          → Descends σ m false rs s
          → Descends σ m false rs f
          → Descends σ m hd rs (unf s f)

    d-ucons : ∀ {s}
            → Descends σ m false rs s
            → Descends σ m hd rs (ucons s)

    d-mNat : ∀ {e P z s}
           → At σ m (clearNext rs) e nat
           → Descends σ spec false (extRec rs false false) P
           → At σ m (clearNext rs) z (inst P ze)
           → At σ m (extRec rs (scrutOk rs e) (scrutOk rs e)) s (motSuc P)
           → Descends σ m hd rs (mNat e P z s)

    d-mEmp : ∀ {e P}
           → At σ m (clearNext rs) e empty
           → Descends σ spec false (extRec rs false false) P
           → Descends σ m hd rs (mEmp e P)

    d-mUnit : ∀ {e P u}
            → At σ m (clearNext rs) e unit
            → Descends σ spec false (extRec rs false false) P
            → At σ m (clearNext rs) u (inst P one)
            → Descends σ m hd rs (mUnit e P u)

    -- di, params and the index spine are named. sm is the checker's
    -- scrutOk, and np is the declared parameter count.
    d-mData : ∀ {e P ars bs di d params is}
            → lookupData σ di ≡ ok d
            → Descends σ m false rs e
            → Mot σ rs di (DataDecl.idxs d) params P
            → Brs σ m rs di (scrutOk rs e) (nparams d) params is
                 (firstMotLam di (DataDecl.idxs d) params P)
                 zero (DataDecl.ctors d) bs
            → Descends σ m hd rs (mData e P ars bs)

  data At σ m {n} rs where
    at-else : ∀ {e T}
            → isCheckForm e ≡ false
            → Descends σ m false rs e
            → At σ m rs e T

    at-lam : ∀ {q A t T q′ A′ B}
           → σ ⊢[ spec ] T ≈ pi q′ A′ B
           → Descends σ spec false rs A
           → At σ m (lamRec rs) t B
           → At σ m rs (lam q A t) T

    -- viewPi failed: infer the λ. The goal is not threaded, so this
    -- cannot install a guard the infer walk does not already have.
    at-lam-conv : ∀ {q A t T}
                → Descends σ m false rs (lam q A t)
                → At σ m rs (lam q A t) T

    at-rfl : ∀ {T} → At σ m rs rfl T

    at-pair : ∀ {a b T A B}
            → σ ⊢[ spec ] T ≈ prod A B
            → At σ m (clearNext rs) a A
            → At σ m (clearNext rs) b B
            → At σ m rs (pair a b) T

    at-letp : ∀ {e t T}
            → Descends σ m false rs e
            → At σ m (extRec (extRec rs false false) false false) t (wk (wk T))
            → At σ m rs (letp e t) T

    -- Seed inferred. S is named; the checker uses the inferred type.
    at-unf-lam-inf : ∀ {seed q A t T S goal fam}
                   → UnfGoal σ T S goal fam
                   → Descends σ m false rs seed
                   → At σ m (extRec (guardRs fam rs) false false) t (wk goal)
                   → At σ m rs (unf seed (lam q A t)) T

    -- Seed checked at the annotation. The annotation is the goal's
    -- family index, so it is not a second free type.
    at-unf-lam-chk : ∀ {seed q A t T goal fam}
                   → UnfGoal σ T A goal fam
                   → At σ m (clearNext rs) seed A
                   → At σ m (extRec (guardRs fam rs) false false) t (wk goal)
                   → At σ m rs (unf seed (lam q A t)) T

    -- Not a λ: the checker does not mark a binder here.
    at-unf : ∀ {seed f T S goal fam}
           → isLam f ≡ false
           → UnfGoal σ T S goal fam
           → Descends σ m false rs seed
           → At σ m (clearNext (guardRs fam rs)) f (pi affine S (wk goal))
           → At σ m rs (unf seed f) T

  -- sm is the scrutinee's bit, not recomputed under the field binders.
  -- np stays the original parameter count. The smaller bit of a field
  -- is sm ∧ isDType di A, read off the telescope domain.
  data Arm σ m {n} rs di sm np ci mot where
    aw-end : ∀ {ty body args}
           → isPi ty ≡ false
           → At σ m (clearNext rs) body (armGoal di np mot ty args ci)
           → Arm σ m rs di sm np ci mot ty body args
    aw-pi  : ∀ {q A B q′ A′ t args}
           → Descends σ spec false rs A′
           → Arm σ m (extRec rs (sm ∧ isDType di A) (sm ∧ isDType di A))
                di sm np ci (wk mot) B t
                (renList fsuc args ++ (var fzero ∷ []))
           → Arm σ m rs di sm np ci mot (pi q A B) (lam q′ A′ t) args

  data Brs σ m {n} rs di sm np params idxs mot where
    -- [] [] is accepted at any index. The walk starts at zero and the
    -- empty tail is the constructors already consumed.
    brs-[] : ∀ {ci} → Brs σ m rs di sm np params idxs mot ci [] []
    brs-clash : ∀ {c cs b bs ci rest}
              → instTel (closed (Ctor.ctype c)) params ≡ just rest
              → Clash σ np idxs rest
              → armLams (piCount rest) b ≡ true
              → Brs σ m rs di sm np params idxs mot (suc ci) cs bs
              → Brs σ m rs di sm np params idxs mot ci (c ∷ cs) (b ∷ bs)
    brs-live : ∀ {c cs b bs ci rest}
             → instTel (closed (Ctor.ctype c)) params ≡ just rest
             → Arm σ m rs di sm np ci mot rest b []
             → Brs σ m rs di sm np params idxs mot (suc ci) cs bs
             → Brs σ m rs di sm np params idxs mot ci (c ∷ cs) (b ∷ bs)

  data Mot σ {n} rs di where
    mot-[] : ∀ {params P}
           → Descends σ spec false (extRec rs false false) P
           → Mot σ rs di [] params P
    mot-∷  : ∀ {q T rest params P}
           → At σ spec (extRec rs false false) P
               (motiveTail di (renList fsuc params ++ (var fzero ∷ [])) rest)
           → Mot σ rs di ((q , T) ∷ rest) params P

-- The body of definition i, checked at defRec against its declared type.
DefDescends : Sig → ℕ → Set
DefDescends σ i =
  ∃ λ ps → ∃ λ d →
    lookupDef σ i ≡ ok d
    × At σ (Def.dmode d) (defRec σ i ps) (Def.dbody d) (Def.dtype d)

AllDesc : Sig → Set
AllDesc σ = ∀ i d → lookupDef σ i ≡ ok d → DefDescends σ i

no-desc-def : ∀ {n} σ m (rs : RecSt n) i
  → RecSt.coind rs ≡ false
  → elemℕ i (RecSt.block rs) ≡ true
  → Descends σ m false rs (def i)
  → ⊥
no-desc-def σ m rs i cf bel (d-def sok) = no-self m false rs i cf bel refl sok

no-at-def : ∀ {n} σ m (rs : RecSt n) T i
  → RecSt.coind rs ≡ false
  → elemℕ i (RecSt.block rs) ≡ true
  → At σ m rs (def i) T
  → ⊥
no-at-def σ m rs T i cf bel (at-else _ d) = no-desc-def σ m rs i cf bel d

-- A looked-up definition whose body is itself does not descend, under
-- any position assignment. defRec's block contains i and its flag is clear.
no-loop : ∀ σ i d
  → lookupDef σ i ≡ ok d
  → Def.dbody d ≡ def i
  → DefDescends σ i
  → ⊥
no-loop σ i d lk bd (ps , d′ , lk′ , at) =
  let same : d ≡ d′
      same = ok-inj (trans (sym lk) lk′)
      at-d : At σ (Def.dmode d) (defRec σ i ps) (Def.dbody d) (Def.dtype d)
      at-d = subst (λ e → At σ (Def.dmode e) (defRec σ i ps) (Def.dbody e) (Def.dtype e))
                   (sym same) at
      at-loop : At σ (Def.dmode d) (defRec σ i ps) (def i) (Def.dtype d)
      at-loop = subst (λ b → At σ (Def.dmode d) (defRec σ i ps) b (Def.dtype d)) bd at-d
  in no-at-def σ (Def.dmode d) (defRec σ i ps) (Def.dtype d) i
       refl (component-self σ i (lookupDef-len σ i lk)) at-loop

------------------------------------------------------------------------
-- The non-mutual certificate, named for the test it follows.
-- checkRecGo rs t. No σ, and no second lookup of a definition.
-- The cases are the ones checkRecSpine-sound, defSpine, and
-- recDescend-sound already make.
------------------------------------------------------------------------

checkRecGo⇒Descends : ∀ {n} (rs : RecSt n) (t : Tm n)
  → NoEarlier rs
  → checkRecGo rs t ≡ ok tt
  → SmallHead rs (apps t)
checkRecGo⇒Descends rs t ne eq = checkRecGo-small rs t ne eq

-- The smaller-variable half of a SmallHead, as the boolean the
-- checker computed.
ix⇒small : ∀ {n} (rs : RecSt n) {a : Tm n}
  → (∃ λ (x : Fin n) → a ≡ var x × lookup (RecSt.smaller rs) x ≡ true)
  → isSmallerVar rs a ≡ true
ix⇒small rs (_ , refl , eq) = eq

small⇒Head : ∀ {n} (rs : RecSt n) sp → SmallHead rs sp → HeadOk rs sp
small⇒Head rs _ (sm-out o) = hk-out o
small⇒Head rs _ (sm-in b p l ix) = hk-in b p l (ps-small (ix⇒small rs ix))
small⇒Head rs _ (sm-ndef nd) = hk-ndef nd

small⇒Call : ∀ {n} m hd (rs : RecSt n) (t : Tm n)
  → SmallHead rs (apps t)
  → CallOk m hd rs t
small⇒Call m hd rs t sh = co-go (small⇒Head rs (apps t) sh)

-- Under a clear flag and off the head of a spine, checkRec is
-- checkRecGo. The coinductive exemption is the other branch.
checkRec-go : ∀ {n} m hd (rs : RecSt n) t
  → hd ≡ false
  → RecSt.coind rs ≡ false
  → checkRec m hd rs t ≡ ok tt
  → checkRecGo rs t ≡ ok tt
checkRec-go m true rs t () _ _
checkRec-go evid false rs t refl cf eq with RecSt.coind rs
checkRec-go evid false rs t refl () eq | true
checkRec-go evid false rs t refl refl eq | false = eq
checkRec-go run false rs t refl _ eq = eq
checkRec-go spec false rs t refl _ eq = eq

-- A maximal call whose CallOk was built by checkRec, read under
-- NoEarlier and a clear flag, is the smaller-variable certificate.
app-small : ∀ {n} m hd (rs : RecSt n) t
  → NoEarlier rs
  → RecSt.coind rs ≡ false
  → hd ≡ false
  → CallOk m hd rs t
  → SmallHead rs (apps t)
app-small m _ rs t ne cf hdf (co-hd eq) =
  ⊥-elim (true≢false (trans (sym eq) hdf))
app-small m _ rs t ne cf hdf (co-coind _ cg) =
  ⊥-elim (true≢false (trans (sym cg) cf))
app-small m _ rs t ne cf hdf (co-go hk) = head-small rs (apps t) ne hk

------------------------------------------------------------------------
-- NoEarlier and the coinductive flag survive the binders a body
-- opens. setGuard is the unfold exemption: it sets the flag, and a
-- call under it is not this certificate.
------------------------------------------------------------------------

Clear : ∀ {n} → RecSt n → Set
Clear rs = NoEarlier rs × (RecSt.coind rs ≡ false)

-- lamRec and extRec copy self, block, and coind. Matching the record
-- in the transport itself does not rewrite NoEarlier, whose motive
-- mentions those fields only: the equalities are refl once the
-- constructor is matched inside the projection lemma.
-- The three fields are copied. A constructor match on the record does
-- not rewrite NoEarlier, so the equality is stated on the variable and
-- discharged by splitting on a refl that forces the constructor.
lamRec-self : ∀ {n} (rs : RecSt n) → RecSt.self (lamRec rs) ≡ RecSt.self rs
lamRec-self rs = go rs refl
  where
    go : ∀ r → r ≡ rs → RecSt.self (lamRec r) ≡ RecSt.self rs
    go (recst sl _ _ _ _ _ _) refl = refl

lamRec-block : ∀ {n} (rs : RecSt n) → RecSt.block (lamRec rs) ≡ RecSt.block rs
lamRec-block rs = go rs refl
  where
    go : ∀ r → r ≡ rs → RecSt.block (lamRec r) ≡ RecSt.block rs
    go (recst _ _ _ _ _ _ blk) refl = refl

lamRec-coind : ∀ {n} (rs : RecSt n) → RecSt.coind (lamRec rs) ≡ RecSt.coind rs
lamRec-coind rs = go rs refl
  where
    go : ∀ r → r ≡ rs → RecSt.coind (lamRec r) ≡ RecSt.coind rs
    go (recst _ _ _ _ _ g _) refl = refl

extRec-self : ∀ {n} (rs : RecSt n) b c
  → RecSt.self (extRec rs b c) ≡ RecSt.self rs
extRec-self rs b c = go rs refl
  where
    go : ∀ r → r ≡ rs → RecSt.self (extRec r b c) ≡ RecSt.self rs
    go (recst sl _ _ _ _ _ _) refl = refl

extRec-block : ∀ {n} (rs : RecSt n) b c
  → RecSt.block (extRec rs b c) ≡ RecSt.block rs
extRec-block rs b c = go rs refl
  where
    go : ∀ r → r ≡ rs → RecSt.block (extRec r b c) ≡ RecSt.block rs
    go (recst _ _ _ _ _ _ blk) refl = refl

extRec-coind : ∀ {n} (rs : RecSt n) b c
  → RecSt.coind (extRec rs b c) ≡ RecSt.coind rs
extRec-coind rs b c = go rs refl
  where
    go : ∀ r → r ≡ rs → RecSt.coind (extRec r b c) ≡ RecSt.coind rs
    go (recst _ _ _ _ _ g _) refl = refl

clear-lam : ∀ {n} {rs : RecSt n} → Clear rs → Clear (lamRec rs)
clear-lam {rs = rs} (ne , cf) =
  (λ i bel →
     subst (λ s → earlier s i ≡ false) (sym (lamRec-self rs))
       (ne i (subst (λ blk → elemℕ i blk ≡ true) (lamRec-block rs) bel)))
  , trans (lamRec-coind rs) cf

clear-ext : ∀ {n} {rs : RecSt n} b c → Clear rs → Clear (extRec rs b c)
clear-ext {rs = rs} b c (ne , cf) =
  (λ i bel →
     subst (λ s → earlier s i ≡ false) (sym (extRec-self rs b c))
       (ne i (subst (λ blk → elemℕ i blk ≡ true) (extRec-block rs b c) bel)))
  , trans (extRec-coind rs b c) cf

clear-ext₂ : ∀ {n} {rs : RecSt n} b c b′ c′
  → Clear rs → Clear (extRec (extRec rs b c) b′ c′)
clear-ext₂ {rs = rs} b c b′ c′ cl =
  clear-ext {rs = extRec rs b c} b′ c′ (clear-ext {rs = rs} b c cl)

-- A real non-mutual state: defRec's block is the component, and the
-- component is exactly [i]. The SCC that computes the component is
-- not re-proved here; the equality is the caller's.
single-no-earlier : ∀ σ i ps
  → component σ i ≡ i ∷ []
  → NoEarlier (defRec σ i ps)
single-no-earlier σ i ps eq =
  singleton-no-earlier (defRec σ i ps) i refl (trans (defRec-block σ i ps) eq)

single-clear : ∀ σ i ps
  → component σ i ≡ i ∷ []
  → Clear (defRec σ i ps)
single-clear σ i ps eq = single-no-earlier σ i ps eq , defRec-coind σ i ps

------------------------------------------------------------------------
-- Height of a derivation, computed by walking it. For an application
-- the function and the argument sit strictly below that height
-- (app-fun-<, app-arg-<). The number is not a constructor subterm of
-- the call term.
------------------------------------------------------------------------

≤-refl : ∀ n → n ≤ n
≤-refl zero    = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

m≤m⊔n : ∀ m n → m ≤ m ⊔ n
m≤m⊔n zero    n       = z≤n
m≤m⊔n (suc m) zero    = s≤s (≤-refl m)
m≤m⊔n (suc m) (suc n) = s≤s (m≤m⊔n m n)

n≤m⊔n : ∀ m n → n ≤ m ⊔ n
n≤m⊔n zero    n       = ≤-refl n
n≤m⊔n (suc m) zero    = z≤n
n≤m⊔n (suc m) (suc n) = s≤s (n≤m⊔n m n)

mutual
  dh : ∀ {σ m hd n rs t} → Descends σ m hd {n} rs t → ℕ
  ah : ∀ {σ m n rs e T} → At σ m {n} rs e T → ℕ
  rh : ∀ {σ m n rs di sm np ci mot ty body args}
     → Arm σ m {n} rs di sm np ci mot ty body args → ℕ
  bh : ∀ {σ m n rs di sm np params idxs mot ci cs bs}
     → Brs σ m {n} rs di sm np params idxs mot ci cs bs → ℕ
  mh : ∀ {σ n rs di ixs params P} → Mot σ {n} rs di ixs params P → ℕ

  dh d-var = 0
  dh d-ze = 0
  dh d-one = 0
  dh (d-su a) = suc (ah a)
  dh d-nat = 0
  dh d-unit = 0
  dh d-empty = 0
  dh d-wbool = 0
  dh d-typ = 0
  dh d-dty = 0
  dh d-ctor = 0
  dh (d-def _) = 0
  dh (d-lam dA dt) = suc (dh dA ⊔ dh dt)
  dh (d-app _ df da) = suc (dh df ⊔ ah da)
  dh (d-pi dA dB) = suc (dh dA ⊔ ah dB)
  dh (d-knd dA dB) = suc (dh dA ⊔ dh dB)
  dh (d-idt dA da db) = suc (dh dA ⊔ ah da ⊔ ah db)
  dh (d-rwt de dP dt) = suc (dh de ⊔ dh dP ⊔ ah dt)
  dh (d-ann dA de) = suc (dh dA ⊔ ah de)
  dh (d-prod dA dB) = suc (ah dA ⊔ ah dB)
  dh (d-pair da db) = suc (dh da ⊔ dh db)
  dh (d-letp de dt) = suc (dh de ⊔ dh dt)
  dh (d-nu _ dF) = suc (ah dF)
  dh (d-unf ds df) = suc (dh ds ⊔ dh df)
  dh (d-ucons ds) = suc (dh ds)
  dh (d-mNat de dP dz ds) = suc (ah de ⊔ dh dP ⊔ ah dz ⊔ ah ds)
  dh (d-mEmp de dP) = suc (ah de ⊔ dh dP)
  dh (d-mUnit de dP du) = suc (ah de ⊔ dh dP ⊔ ah du)
  dh (d-mData _ de dM dB) = suc (dh de ⊔ mh dM ⊔ bh dB)

  ah (at-else _ d) = suc (dh d)
  ah (at-lam _ dA dt) = suc (dh dA ⊔ ah dt)
  ah (at-lam-conv d) = suc (dh d)
  ah at-rfl = 0
  ah (at-pair _ da db) = suc (ah da ⊔ ah db)
  ah (at-letp de dt) = suc (dh de ⊔ ah dt)
  ah (at-unf-lam-inf _ ds dt) = suc (dh ds ⊔ ah dt)
  ah (at-unf-lam-chk _ ds dt) = suc (ah ds ⊔ ah dt)
  ah (at-unf _ _ ds df) = suc (dh ds ⊔ ah df)

  rh (aw-end _ body) = suc (ah body)
  rh (aw-pi dA arm) = suc (dh dA ⊔ rh arm)

  bh brs-[] = 0
  bh (brs-clash _ _ _ tail) = suc (bh tail)
  bh (brs-live _ arm tail) = suc (rh arm ⊔ bh tail)

  mh (mot-[] d) = suc (dh d)
  mh (mot-∷ a) = suc (ah a)

-- The function part and the argument of a call are strictly below
-- the call. _⊔_ is the computed max; neither side is a subterm of
-- the application, whose callee argument is a variable.
app-fun-< : ∀ {σ m hd n rs f a q A}
  → (ok : CallOk m hd {n} rs (app f a))
  → (df : Descends σ m true rs f)
  → (da : At σ (fieldMode q m) (clearNext rs) a A)
  → dh df < dh (d-app ok df da)
app-fun-< _ df da = s≤s (m≤m⊔n (dh df) (ah da))

app-arg-< : ∀ {σ m hd n rs f a q A}
  → (ok : CallOk m hd {n} rs (app f a))
  → (df : Descends σ m true rs f)
  → (da : At σ (fieldMode q m) (clearNext rs) a A)
  → ah da < dh (d-app ok df da)
app-arg-< _ df da = s≤s (n≤m⊔n (dh df) (ah da))

------------------------------------------------------------------------
-- Every maximal call in a derivation whose flag is clear passes a
-- smaller variable. An unfold whose family flag is set is the
-- coinductive exemption: the body is not walked here.
------------------------------------------------------------------------

-- hd true: the application is the head of a larger spine, and
-- checkRec does not test it. hd false: the certificate.
Cert : ∀ {n} → Bool → RecSt n → Tm n → Tm n → Set
Cert true  _  _ _ = ⊤
Cert false rs f a = SmallHead rs (apps (app f a))

mutual
  CallsD : ∀ {σ m hd n rs t} → Descends σ m hd {n} rs t → Set
  CallsA : ∀ {σ m n rs e T} → At σ m {n} rs e T → Set
  CallsR : ∀ {σ m n rs di sm np ci mot ty body args}
         → Arm σ m {n} rs di sm np ci mot ty body args → Set
  CallsB : ∀ {σ m n rs di sm np params idxs mot ci cs bs}
         → Brs σ m {n} rs di sm np params idxs mot ci cs bs → Set
  CallsM : ∀ {σ n rs di ixs params P} → Mot σ {n} rs di ixs params P → Set

  CallsD {hd = hd} {rs = rs} (d-app {f = f} {a = a} _ df da) =
    Cert hd rs f a × CallsD df × CallsA da
  CallsD d-var = ⊤
  CallsD d-ze = ⊤
  CallsD d-one = ⊤
  CallsD (d-su a) = CallsA a
  CallsD d-nat = ⊤
  CallsD d-unit = ⊤
  CallsD d-empty = ⊤
  CallsD d-wbool = ⊤
  CallsD d-typ = ⊤
  CallsD d-dty = ⊤
  CallsD d-ctor = ⊤
  CallsD (d-def _) = ⊤
  CallsD (d-lam dA dt) = CallsD dA × CallsD dt
  CallsD (d-pi dA dB) = CallsD dA × CallsA dB
  CallsD (d-knd dA dB) = CallsD dA × CallsD dB
  CallsD (d-idt dA da db) = CallsD dA × CallsA da × CallsA db
  CallsD (d-rwt de dP dt) = CallsD de × CallsD dP × CallsA dt
  CallsD (d-ann dA de) = CallsD dA × CallsA de
  CallsD (d-prod dA dB) = CallsA dA × CallsA dB
  CallsD (d-pair da db) = CallsD da × CallsD db
  CallsD (d-letp de dt) = CallsD de × CallsD dt
  CallsD (d-nu _ dF) = CallsA dF
  CallsD (d-unf ds df) = CallsD ds × CallsD df
  CallsD (d-ucons ds) = CallsD ds
  CallsD (d-mNat de dP dz ds) = CallsA de × CallsD dP × CallsA dz × CallsA ds
  CallsD (d-mEmp de dP) = CallsA de × CallsD dP
  CallsD (d-mUnit de dP du) = CallsA de × CallsD dP × CallsA du
  CallsD (d-mData _ de dM dB) = CallsD de × CallsM dM × CallsB dB

  CallsA (at-else _ d) = CallsD d
  CallsA (at-lam _ dA dt) = CallsD dA × CallsA dt
  CallsA (at-lam-conv d) = CallsD d
  CallsA at-rfl = ⊤
  CallsA (at-pair _ da db) = CallsA da × CallsA db
  CallsA (at-letp de dt) = CallsD de × CallsA dt
  CallsA (at-unf-lam-inf {fam = false} _ ds dt) = CallsD ds × CallsA dt
  CallsA (at-unf-lam-inf {fam = true} _ ds _) = CallsD ds
  CallsA (at-unf-lam-chk {fam = false} _ ds dt) = CallsA ds × CallsA dt
  CallsA (at-unf-lam-chk {fam = true} _ ds _) = CallsA ds
  CallsA (at-unf {fam = false} _ _ ds df) = CallsD ds × CallsA df
  CallsA (at-unf {fam = true} _ _ ds _) = CallsD ds

  CallsR (aw-end _ body) = CallsA body
  CallsR (aw-pi dA arm) = CallsD dA × CallsR arm

  CallsB brs-[] = ⊤
  CallsB (brs-clash _ _ _ tail) = CallsB tail
  CallsB (brs-live _ arm tail) = CallsR arm × CallsB tail

  CallsM (mot-[] d) = CallsD d
  CallsM (mot-∷ a) = CallsA a

  callsD : ∀ {σ m hd n rs t} → Clear {n} rs → (δ : Descends σ m hd rs t) → CallsD δ
  callsA : ∀ {σ m n rs e T} → Clear {n} rs → (δ : At σ m rs e T) → CallsA δ
  callsR : ∀ {σ m n rs di sm np ci mot ty body args}
         → Clear {n} rs → (δ : Arm σ m rs di sm np ci mot ty body args) → CallsR δ
  callsB : ∀ {σ m n rs di sm np params idxs mot ci cs bs}
         → Clear {n} rs
         → (δ : Brs σ m rs di sm np params idxs mot ci cs bs) → CallsB δ
  callsM : ∀ {σ n rs di ixs params P}
         → Clear {n} rs → (δ : Mot σ rs di ixs params P) → CallsM δ

  callsD {m = m} {hd = hd} {rs = rs} c (d-app {f = f} {a = a} cok df da) =
    go hd cok , callsD c df , callsA c da
    where
    go : ∀ h → CallOk m h rs (app f a) → Cert h rs f a
    go true  _   = tt
    go false ok′ = app-small m false rs (app f a) (proj₁ c) (proj₂ c) refl ok′
  callsD c d-var = tt
  callsD c d-ze = tt
  callsD c d-one = tt
  callsD c (d-su a) = callsA c a
  callsD c d-nat = tt
  callsD c d-unit = tt
  callsD c d-empty = tt
  callsD c d-wbool = tt
  callsD c d-typ = tt
  callsD c d-dty = tt
  callsD c d-ctor = tt
  callsD c (d-def _) = tt
  -- rs of a transported Clear is not inferred: Clear unfolds to
  -- projections, and the record meta for that state stays blocked.
  callsD {rs = rs} c (d-lam dA dt) =
    callsD c dA , callsD {rs = extRec rs false false} (clear-ext {rs = rs} false false c) dt
  callsD {rs = rs} c (d-pi dA dB) =
    callsD c dA , callsA {rs = extRec rs false false} (clear-ext {rs = rs} false false c) dB
  callsD {rs = rs} c (d-knd dA dB) =
    callsD c dA , callsD {rs = extRec rs false false} (clear-ext {rs = rs} false false c) dB
  callsD c (d-idt dA da db) = callsD c dA , callsA c da , callsA c db
  callsD {rs = rs} c (d-rwt de dP dt) =
    callsD c de , callsD {rs = extRec rs false false} (clear-ext {rs = rs} false false c) dP
    , callsA c dt
  callsD c (d-ann dA de) = callsD c dA , callsA c de
  callsD c (d-prod dA dB) = callsA c dA , callsA c dB
  callsD c (d-pair da db) = callsD c da , callsD c db
  callsD {rs = rs} c (d-letp de dt) =
    callsD c de , callsD {rs = extRec (extRec rs false false) false false}
                         (clear-ext₂ {rs = rs} false false false false c) dt
  callsD {rs = rs} c (d-nu _ dF) =
    callsA {rs = extRec rs false false} (clear-ext {rs = rs} false false c) dF
  callsD c (d-unf ds df) = callsD c ds , callsD c df
  callsD c (d-ucons ds) = callsD c ds
  callsD {rs = rs} c (d-mNat {e = e} de dP dz ds) =
    callsA c de , callsD {rs = extRec rs false false} (clear-ext {rs = rs} false false c) dP
    , callsA c dz
    , callsA {rs = extRec rs (scrutOk rs e) (scrutOk rs e)}
             (clear-ext {rs = rs} (scrutOk rs e) (scrutOk rs e) c) ds
  callsD {rs = rs} c (d-mEmp de dP) =
    callsA c de , callsD {rs = extRec rs false false} (clear-ext {rs = rs} false false c) dP
  callsD {rs = rs} c (d-mUnit de dP du) =
    callsA c de , callsD {rs = extRec rs false false} (clear-ext {rs = rs} false false c) dP
    , callsA c du
  callsD c (d-mData _ de dM dB) = callsD c de , callsM c dM , callsB c dB

  callsA c (at-else _ d) = callsD c d
  callsA {rs = rs} c (at-lam _ dA dt) =
    callsD c dA , callsA {rs = lamRec rs} (clear-lam {rs = rs} c) dt
  callsA c (at-lam-conv d) = callsD c d
  callsA c at-rfl = tt
  callsA c (at-pair _ da db) = callsA c da , callsA c db
  callsA {rs = rs} c (at-letp de dt) =
    callsD c de , callsA {rs = extRec (extRec rs false false) false false}
                         (clear-ext₂ {rs = rs} false false false false c) dt
  callsA {rs = rs} c (at-unf-lam-inf {fam = false} _ ds dt) =
    callsD c ds , callsA {rs = extRec rs false false} (clear-ext {rs = rs} false false c) dt
  callsA c (at-unf-lam-inf {fam = true} _ ds _) = callsD c ds
  callsA {rs = rs} c (at-unf-lam-chk {fam = false} _ ds dt) =
    callsA c ds , callsA {rs = extRec rs false false} (clear-ext {rs = rs} false false c) dt
  callsA c (at-unf-lam-chk {fam = true} _ ds _) = callsA c ds
  callsA c (at-unf {fam = false} _ _ ds df) = callsD c ds , callsA c df
  callsA c (at-unf {fam = true} _ _ ds _) = callsD c ds

  callsR c (aw-end _ body) = callsA c body
  callsR {rs = rs} {di = di} {sm = sm} c (aw-pi {A = A} dA arm) =
    callsD c dA , callsR {rs = extRec rs (sm ∧ isDType di A) (sm ∧ isDType di A)}
                         (clear-ext {rs = rs} (sm ∧ isDType di A) (sm ∧ isDType di A) c) arm

  callsB c brs-[] = tt
  callsB c (brs-clash _ _ _ tail) = callsB c tail
  callsB c (brs-live _ arm tail) = callsR c arm , callsB c tail

  callsM {rs = rs} c (mot-[] d) =
    callsD {rs = extRec rs false false} (clear-ext {rs = rs} false false c) d
  callsM {rs = rs} c (mot-∷ a) =
    callsA {rs = extRec rs false false} (clear-ext {rs = rs} false false c) a

------------------------------------------------------------------------
-- The call relation on walks of one signature. An application calls
-- its function subderivation and its argument subderivation. walk-h
-- is the height of that node. calls-< is the decrease, and its two
-- clauses are app-fun-< and app-arg-<. calls-wf is well-foundedness
-- of that relation for every walk of the signature. calls-< makes it
-- a subrelation of the inverse image of _<_ along walk-h
-- (Relation.Binary.Construct.On, the inverse-image construction), and
-- <-wellFounded supplies that image. The lemma takes only σ. It does
-- not use a lookup, a block, or an accepting check. Accessibility of
-- the height number alone is not this fact.
------------------------------------------------------------------------

data Walk (σ : Sig) : Set where
  wD : ∀ {m hd n rs t} → Descends σ m hd {n} rs t → Walk σ
  wA : ∀ {m n rs e T} → At σ m {n} rs e T → Walk σ

walk-h : ∀ {σ} → Walk σ → ℕ
walk-h (wD d) = dh d
walk-h (wA a) = ah a

data _calls_ {σ} : Walk σ → Walk σ → Set where
  calls-fun : ∀ {m hd n rs f a q A}
    → (ok : CallOk m hd {n} rs (app f a))
    → (df : Descends σ m true rs f)
    → (da : At σ (fieldMode q m) (clearNext rs) a A)
    → wD df calls wD (d-app ok df da)
  calls-arg : ∀ {m hd n rs f a q A}
    → (ok : CallOk m hd {n} rs (app f a))
    → (df : Descends σ m true rs f)
    → (da : At σ (fieldMode q m) (clearNext rs) a A)
    → wA da calls wD (d-app ok df da)

calls-< : ∀ {σ} {x y : Walk σ} → x calls y → walk-h x < walk-h y
calls-< (calls-fun cok df da) = app-fun-< cok df da
calls-< (calls-arg cok df da) = app-arg-< cok df da

calls-wf : ∀ σ → WellFounded (_calls_ {σ})
calls-wf σ =
  WfInd.Subrelation.wellFounded
    (calls-< {σ})
    (On.wellFounded (walk-h {σ}) <-wellFounded)

-- Every application inside a derivation is a call step, and both
-- children are strictly below it in height (app-fun-< and app-arg-<).
-- This holds for every derivation. It does not use a lookup, a block,
-- or an accepting check, and it does not include Acc from calls-wf.
-- The walk reaches an application under a λ, a motive, or a branch.
mutual
  CallBelowD : ∀ {σ m hd n rs t} → Descends σ m hd {n} rs t → Set
  CallBelowA : ∀ {σ m n rs e T} → At σ m {n} rs e T → Set
  CallBelowR : ∀ {σ m n rs di sm np ci mot ty body args}
             → Arm σ m {n} rs di sm np ci mot ty body args → Set
  CallBelowB : ∀ {σ m n rs di sm np params idxs mot ci cs bs}
             → Brs σ m {n} rs di sm np params idxs mot ci cs bs → Set
  CallBelowM : ∀ {σ n rs di ixs params P}
             → Mot σ {n} rs di ixs params P → Set

  CallBelowD (d-app cok df da) =
      (wD df calls wD (d-app cok df da))
    × (wA da calls wD (d-app cok df da))
    × (dh df < dh (d-app cok df da))
    × (ah da < dh (d-app cok df da))
    × CallBelowD df
    × CallBelowA da
  CallBelowD d-var = ⊤
  CallBelowD d-ze = ⊤
  CallBelowD d-one = ⊤
  CallBelowD (d-su a) = CallBelowA a
  CallBelowD d-nat = ⊤
  CallBelowD d-unit = ⊤
  CallBelowD d-empty = ⊤
  CallBelowD d-wbool = ⊤
  CallBelowD d-typ = ⊤
  CallBelowD d-dty = ⊤
  CallBelowD d-ctor = ⊤
  CallBelowD (d-def _) = ⊤
  CallBelowD (d-lam dA dt) = CallBelowD dA × CallBelowD dt
  CallBelowD (d-pi dA dB) = CallBelowD dA × CallBelowA dB
  CallBelowD (d-knd dA dB) = CallBelowD dA × CallBelowD dB
  CallBelowD (d-idt dA da db) = CallBelowD dA × CallBelowA da × CallBelowA db
  CallBelowD (d-rwt de dP dt) = CallBelowD de × CallBelowD dP × CallBelowA dt
  CallBelowD (d-ann dA de) = CallBelowD dA × CallBelowA de
  CallBelowD (d-prod dA dB) = CallBelowA dA × CallBelowA dB
  CallBelowD (d-pair da db) = CallBelowD da × CallBelowD db
  CallBelowD (d-letp de dt) = CallBelowD de × CallBelowD dt
  CallBelowD (d-nu _ dF) = CallBelowA dF
  CallBelowD (d-unf ds df) = CallBelowD ds × CallBelowD df
  CallBelowD (d-ucons ds) = CallBelowD ds
  CallBelowD (d-mNat de dP dz ds) =
    CallBelowA de × CallBelowD dP × CallBelowA dz × CallBelowA ds
  CallBelowD (d-mEmp de dP) = CallBelowA de × CallBelowD dP
  CallBelowD (d-mUnit de dP du) = CallBelowA de × CallBelowD dP × CallBelowA du
  CallBelowD (d-mData _ de dM dB) = CallBelowD de × CallBelowM dM × CallBelowB dB

  CallBelowA (at-else _ d) = CallBelowD d
  CallBelowA (at-lam _ dA dt) = CallBelowD dA × CallBelowA dt
  CallBelowA (at-lam-conv d) = CallBelowD d
  CallBelowA at-rfl = ⊤
  CallBelowA (at-pair _ da db) = CallBelowA da × CallBelowA db
  CallBelowA (at-letp de dt) = CallBelowD de × CallBelowA dt
  CallBelowA (at-unf-lam-inf _ ds dt) = CallBelowD ds × CallBelowA dt
  CallBelowA (at-unf-lam-chk _ ds dt) = CallBelowA ds × CallBelowA dt
  CallBelowA (at-unf _ _ ds df) = CallBelowD ds × CallBelowA df

  CallBelowR (aw-end _ body) = CallBelowA body
  CallBelowR (aw-pi dA arm) = CallBelowD dA × CallBelowR arm

  CallBelowB brs-[] = ⊤
  CallBelowB (brs-clash _ _ _ tail) = CallBelowB tail
  CallBelowB (brs-live _ arm tail) = CallBelowR arm × CallBelowB tail

  CallBelowM (mot-[] d) = CallBelowD d
  CallBelowM (mot-∷ a) = CallBelowA a

mutual
  callBelowD : ∀ {σ m hd n rs t} (d : Descends σ m hd {n} rs t) → CallBelowD d
  callBelowA : ∀ {σ m n rs e T} (a : At σ m {n} rs e T) → CallBelowA a
  callBelowR : ∀ {σ m n rs di sm np ci mot ty body args}
             → (r : Arm σ m {n} rs di sm np ci mot ty body args) → CallBelowR r
  callBelowB : ∀ {σ m n rs di sm np params idxs mot ci cs bs}
             → (b : Brs σ m {n} rs di sm np params idxs mot ci cs bs) → CallBelowB b
  callBelowM : ∀ {σ n rs di ixs params P}
             → (m : Mot σ {n} rs di ixs params P) → CallBelowM m

  callBelowD (d-app cok df da) =
    let stepf = calls-fun cok df da
        stepa = calls-arg cok df da
    in stepf , stepa , calls-< stepf , calls-< stepa
     , callBelowD df , callBelowA da
  callBelowD d-var = tt
  callBelowD d-ze = tt
  callBelowD d-one = tt
  callBelowD (d-su a) = callBelowA a
  callBelowD d-nat = tt
  callBelowD d-unit = tt
  callBelowD d-empty = tt
  callBelowD d-wbool = tt
  callBelowD d-typ = tt
  callBelowD d-dty = tt
  callBelowD d-ctor = tt
  callBelowD (d-def _) = tt
  callBelowD (d-lam dA dt) = callBelowD dA , callBelowD dt
  callBelowD (d-pi dA dB) = callBelowD dA , callBelowA dB
  callBelowD (d-knd dA dB) = callBelowD dA , callBelowD dB
  callBelowD (d-idt dA da db) = callBelowD dA , callBelowA da , callBelowA db
  callBelowD (d-rwt de dP dt) = callBelowD de , callBelowD dP , callBelowA dt
  callBelowD (d-ann dA de) = callBelowD dA , callBelowA de
  callBelowD (d-prod dA dB) = callBelowA dA , callBelowA dB
  callBelowD (d-pair da db) = callBelowD da , callBelowD db
  callBelowD (d-letp de dt) = callBelowD de , callBelowD dt
  callBelowD (d-nu _ dF) = callBelowA dF
  callBelowD (d-unf ds df) = callBelowD ds , callBelowD df
  callBelowD (d-ucons ds) = callBelowD ds
  callBelowD (d-mNat de dP dz ds) =
    callBelowA de , callBelowD dP , callBelowA dz , callBelowA ds
  callBelowD (d-mEmp de dP) = callBelowA de , callBelowD dP
  callBelowD (d-mUnit de dP du) = callBelowA de , callBelowD dP , callBelowA du
  callBelowD (d-mData _ de dM dB) = callBelowD de , callBelowM dM , callBelowB dB

  callBelowA (at-else _ d) = callBelowD d
  callBelowA (at-lam _ dA dt) = callBelowD dA , callBelowA dt
  callBelowA (at-lam-conv d) = callBelowD d
  callBelowA at-rfl = tt
  callBelowA (at-pair _ da db) = callBelowA da , callBelowA db
  callBelowA (at-letp de dt) = callBelowD de , callBelowA dt
  callBelowA (at-unf-lam-inf _ ds dt) = callBelowD ds , callBelowA dt
  callBelowA (at-unf-lam-chk _ ds dt) = callBelowA ds , callBelowA dt
  callBelowA (at-unf _ _ ds df) = callBelowD ds , callBelowA df

  callBelowR (aw-end _ body) = callBelowA body
  callBelowR (aw-pi dA arm) = callBelowD dA , callBelowR arm

  callBelowB brs-[] = tt
  callBelowB (brs-clash _ _ _ tail) = callBelowB tail
  callBelowB (brs-live _ arm tail) = callBelowR arm , callBelowB tail

  callBelowM (mot-[] d) = callBelowD d
  callBelowM (mot-∷ a) = callBelowA a

-- Descent certificate for one definition whose block is exactly [self].
-- lk is the lookupDef equation the checker produced; this lemma does
-- not look the definition up again. DefDescends packages lk and δ.
-- CallsA uses Clear from that block (single-clear). callBelowA and
-- calls-wf do not use lk, the block, or δ, so they are not conjuncts.
single-descends : ∀ σ i d ps
  → (lk : lookupDef σ i ≡ ok d)
  → component σ i ≡ i ∷ []
  → (δ : At σ (Def.dmode d) (defRec σ i ps) (Def.dbody d) (Def.dtype d))
  → DefDescends σ i × CallsA δ
single-descends σ i d ps lk blk δ =
  (ps , d , lk , δ)
  , callsA {rs = defRec σ i ps} (single-clear σ i ps blk) δ
