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
-- checkRecGo-small is the non-mutual cut of that leaf. NoEarlier
-- says no member of the block is strictly earlier than self, which
-- holds for a block that is exactly [self]. Under it, an accepted
-- in-block head carries a variable marked in RecSt.smaller. The
-- earlier-callee disjunct of recPasses is not a descent in this cut:
-- a mutual block, where an unchanged recOk argument may be passed to
-- a strictly earlier index, is outside the theorem. A self-call
-- cannot use that disjunct, because earlier (just i) i is false.
--
-- The Descends and At walks below describe subterms. This cut does
-- not derive them from checkRecGo, and it does not replay infer or
-- check. Fuel is operational around checkRec and is not part of
-- either statement. Fuel exhaustion is not a descent failure.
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
  using (ℕ; zero; suc; _≡ᵇ_; _<ᵇ_; _+_; _≤_; _<_; z≤n; s≤s)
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
-- being checked. A block equal to [self] has this property. A mutual
-- block, whose component contains an earlier index, does not.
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
          → At σ m rs t nat
          → Descends σ m hd rs (su t)
    d-nat   : Descends σ m hd rs nat
    d-unit  : Descends σ m hd rs unit
    d-empty : Descends σ m hd rs empty
    d-typ   : Descends σ m hd rs typ
    d-dty   : ∀ {i} → Descends σ m hd rs (dty i)
    d-ctor  : ∀ {di ci} → Descends σ m hd rs (ctor di ci)

    d-def : ∀ {i}
          → SelfOk m hd rs i
          → Descends σ m hd rs (def i)

    d-lam : ∀ {q A t}
          → Descends σ spec false rs A
          → Descends σ m false (lamRec rs) t
          → Descends σ m hd rs (lam q A t)

    -- The domain is named. It is the checker's viewPi domain in the
    -- reflection proof, and a chosen term in a hand-written derivation.
    d-app : ∀ {f a} {q : Qty} {A : Tm n}
          → CallOk m hd rs (app f a)
          → Descends σ m true rs f
          → At σ (fieldMode q m) rs a A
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
          → At σ spec rs a A
          → At σ spec rs b A
          → Descends σ m hd rs (idt A a b)

    -- r is the right-hand side the motive is opened at. The checker
    -- reads it from the inferred equation.
    d-rwt : ∀ {eq P t r}
          → Descends σ (rwtMode m) false rs eq
          → Descends σ spec false (extRec rs false false) P
          → At σ m rs t (inst P r)
          → Descends σ m hd rs (rwt eq P t)

    d-ann : ∀ {e A}
          → Descends σ spec false rs A
          → At σ m rs e A
          → Descends σ m hd rs (ann e A)

    d-prod : ∀ {A B}
           → At σ spec rs A typ
           → At σ spec rs B typ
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
           → At σ m rs e nat
           → Descends σ spec false (extRec rs false false) P
           → At σ m rs z (inst P ze)
           → At σ m (extRec rs (scrutOk rs e) (scrutOk rs e)) s (motSuc P)
           → Descends σ m hd rs (mNat e P z s)

    d-mEmp : ∀ {e P}
           → At σ m rs e empty
           → Descends σ spec false (extRec rs false false) P
           → Descends σ m hd rs (mEmp e P)

    d-mUnit : ∀ {e P u}
            → At σ m rs e unit
            → Descends σ spec false (extRec rs false false) P
            → At σ m rs u (inst P one)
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
            → At σ m rs a A
            → At σ m rs b B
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
                   → At σ m rs seed A
                   → At σ m (extRec (guardRs fam rs) false false) t (wk goal)
                   → At σ m rs (unf seed (lam q A t)) T

    -- Not a λ: the checker does not mark a binder here. isLam keeps
    -- this from granting the infer walk's lamRec.
    at-unf : ∀ {seed f T S goal fam}
           → isLam f ≡ false
           → UnfGoal σ T S goal fam
           → Descends σ m false rs seed
           → At σ m (guardRs fam rs) f (pi affine S (wk goal))
           → At σ m rs (unf seed f) T

  -- sm is the scrutinee's bit, not recomputed under the field binders.
  -- np stays the original parameter count. The smaller bit of a field
  -- is sm ∧ isDType di A, read off the telescope domain.
  data Arm σ m {n} rs di sm np ci mot where
    aw-end : ∀ {ty body args}
           → isPi ty ≡ false
           → At σ m rs body (armGoal di np mot ty args ci)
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
