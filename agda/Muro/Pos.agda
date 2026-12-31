------------------------------------------------------------------------
-- Strict positivity, as an inductive predicate, of the boolean checks
-- Check.posField and Check.strictPos.
--
-- posField is fuelled and unfolds in the signature. A successful run is
-- Pos: a cover that does not mention the data type (mentionsD false),
-- or a Π with an absent domain and a positive codomain, a product
-- positive on both sides, a spine of the data type itself with absent
-- arguments, or a spine of another data type positive in every
-- constructor after its parameters are instantiated, unless that data
-- type is already on the stack. Fuel zero is refusal, so Pos has no
-- zero constructor. The reflection is posField-sound. Nothing outside
-- this module eliminates Pos, so the cover constructor is proof-local.
--
-- The absent half does not call the positive half. posWhnf calls
-- absentD at the fuel posField was given (one more than posWhnf's own
-- argument). That is the checker's recursion, copied here; the absent
-- proof is a separate block, so the larger fuel is not a recursive call.
--
-- strictPos is the structural check on a ν body (Check.spos). It does
-- not read a signature and it is not what checkDatas decides.
-- checkTelPos uses posField. strictPos-sound is the ν check.
--
-- No name distinctness lives here. checkSig does not enforce it.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.Pos where

open import Data.Bool.Base using (Bool; true; false; _∧_; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; take)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; _≢_; refl; sym; trans; cong; subst)

open import Muro.Base using (Result; ok; fail)
open import Muro.Syntax
open import Muro.Subst using (closed)
open import Muro.Env
open import Muro.Spine using (Spine; dtyArgs; dtyArgs-just; unspine)
open import Muro.Check
  using ( whnf; posField; posWhnf; posSpine; posData; posDecl; posCtors; posCtor; posTel
        ; absentD; absentWhnf; absentGo; absentData; absentDecl; absentCtors; absentTel
        ; absentDList; allAbsent; instParams; elemℕ; eqFin; occurs; argsPos; sposSpine
        ; spos; strictPos; ≡ᵇ-≡; mentionsD )

false≢true : false ≡ true → ⊥
false≢true ()

≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
≡ᵇ-refl zero    = refl
≡ᵇ-refl (suc n) = ≡ᵇ-refl n

≡ᵇ≢ : ∀ {m n} → (m ≡ᵇ n) ≡ false → m ≢ n
≡ᵇ≢ {m} eq refl = false≢true (trans (sym eq) (≡ᵇ-refl m))

∧-✓ : ∀ {a b} → a ∧ b ≡ true → a ≡ true × b ≡ true
∧-✓ {true}  eq = refl , eq
∧-✓ {false} ()

not-✓ : ∀ {b} → not b ≡ true → b ≡ false
not-✓ {false} _  = refl
not-✓ {true}  ()

------------------------------------------------------------------------
-- Membership of a natural number, decided by elemℕ.
------------------------------------------------------------------------

data Inℕ (i : ℕ) : List ℕ → Set where
  inH : ∀ {j js} → i ≡ j → Inℕ i (j ∷ js)
  inT : ∀ {j js} → i ≢ j → Inℕ i js → Inℕ i (j ∷ js)

data Outℕ (i : ℕ) : List ℕ → Set where
  out0 : Outℕ i []
  outT : ∀ {j js} → i ≢ j → Outℕ i js → Outℕ i (j ∷ js)

in-✓ : ∀ i ns → elemℕ i ns ≡ true → Inℕ i ns
in-✓ i [] ()
in-✓ i (j ∷ js) eq with i ≡ᵇ j in beq
... | true  = inH (≡ᵇ-≡ i j beq)
... | false = inT (≡ᵇ≢ beq) (in-✓ i js eq)

out-✓ : ∀ i ns → elemℕ i ns ≡ false → Outℕ i ns
out-✓ i [] _ = out0
out-✓ i (j ∷ js) eq with i ≡ᵇ j in beq
... | true  = ⊥-elim (false≢true (sym eq))
... | false = outT (≡ᵇ≢ beq) (out-✓ i js eq)

-- absentDList and allAbsent are the same fold. The positivity check
-- calls allAbsent; the absence check calls absentDList.
sameAbs : ∀ {n} k σ i seen (ts : List (Tm n))
  → absentDList k σ i seen ts ≡ allAbsent k σ i seen ts
sameAbs k σ i seen []        = refl
sameAbs k σ i seen (_ ∷ ts) rewrite sameAbs k σ i seen ts = refl

-- Heads absentGo accepts without inspecting them.
bare : ∀ {n} → Tm n → Bool
bare (var _)    = true
bare typ        = true
bare nat        = true
bare ze         = true
bare unit       = true
bare one        = true
bare empty      = true
bare (ctor _ _) = true
bare rfl        = true
bare (def _)    = true
bare i64        = true
bare f32ty      = true
bare ivl        = true
bare i0         = true
bare i1         = true
bare _          = false

-- Anything other than a Π. The catch-all of posTel and absentTel.
isPi : ∀ {n} → Tm n → Bool
isPi (pi _ _ _) = true
isPi _          = false

------------------------------------------------------------------------
-- Absence of data type i. Mirrors absentD and the functions it calls.
------------------------------------------------------------------------

mutual
  data AbsentD {n} : ℕ → Sig → ℕ → List ℕ → Tm n → Set where
    -- The cover found no occurrence of i. The fuelled walk is not run.
    abs-clear : ∀ {k σ i seen t}
      → mentionsD (suc k) σ i [] t ≡ false
      → AbsentD (suc k) σ i seen t
    abs-d : ∀ {k σ i seen t t′}
      → whnf (suc k) σ t ≡ ok t′
      → AbsentGo k σ i seen t′
      → AbsentD (suc k) σ i seen t

  data AbsentGo {n} (k : ℕ) (σ : Sig) (i : ℕ) (seen : List ℕ) : Tm n → Set where
    ago-pi : ∀ {q A B}
      → AbsentD k σ i seen A → AbsentD k σ i seen B → AbsentGo k σ i seen (pi q A B)
    ago-prod : ∀ {A B}
      → AbsentD k σ i seen A → AbsentD k σ i seen B → AbsentGo k σ i seen (prod A B)
    ago-lam : ∀ {q A t}
      → AbsentD k σ i seen A → AbsentD k σ i seen t → AbsentGo k σ i seen (lam q A t)
    ago-app : ∀ {f a}
      → AbsentD k σ i seen f → AbsentD k σ i seen a → AbsentGo k σ i seen (app f a)
    ago-pair : ∀ {a b}
      → AbsentD k σ i seen a → AbsentD k σ i seen b → AbsentGo k σ i seen (pair a b)
    ago-idt : ∀ {A a b}
      → AbsentD k σ i seen A → AbsentD k σ i seen a → AbsentD k σ i seen b
      → AbsentGo k σ i seen (idt A a b)
    ago-ann : ∀ {e A}
      → AbsentD k σ i seen e → AbsentD k σ i seen A → AbsentGo k σ i seen (ann e A)
    ago-su : ∀ {t} → AbsentD k σ i seen t → AbsentGo k σ i seen (su t)
    ago-letp : ∀ {e t}
      → AbsentD k σ i seen e → AbsentD k σ i seen t → AbsentGo k σ i seen (letp e t)
    ago-nu : ∀ {F} → AbsentD k σ i seen F → AbsentGo k σ i seen (nu F)
    ago-unf : ∀ {s f}
      → AbsentD k σ i seen s → AbsentD k σ i seen f → AbsentGo k σ i seen (unf s f)
    ago-ucons : ∀ {s} → AbsentD k σ i seen s → AbsentGo k σ i seen (ucons s)
    ago-mNat : ∀ {e P z s}
      → AbsentD k σ i seen e → AbsentD k σ i seen P → AbsentD k σ i seen z → AbsentD k σ i seen s
      → AbsentGo k σ i seen (mNat e P z s)
    ago-mEmp : ∀ {e P}
      → AbsentD k σ i seen e → AbsentD k σ i seen P → AbsentGo k σ i seen (mEmp e P)
    ago-mUnit : ∀ {e P u}
      → AbsentD k σ i seen e → AbsentD k σ i seen P → AbsentD k σ i seen u
      → AbsentGo k σ i seen (mUnit e P u)
    ago-rwt : ∀ {e P t}
      → AbsentD k σ i seen e → AbsentD k σ i seen P → AbsentD k σ i seen t
      → AbsentGo k σ i seen (rwt e P t)
    ago-tensor : ∀ {d s}
      → AbsentD k σ i seen d → AbsentD k σ i seen s → AbsentGo k σ i seen (tensor d s)
    ago-addi : ∀ {a b}
      → AbsentD k σ i seen a → AbsentD k σ i seen b → AbsentGo k σ i seen (addi a b)
    ago-muli : ∀ {a b}
      → AbsentD k σ i seen a → AbsentD k σ i seen b → AbsentGo k σ i seen (muli a b)
    ago-addt : ∀ {t u}
      → AbsentD k σ i seen t → AbsentD k σ i seen u → AbsentGo k σ i seen (addt t u)
    ago-toi64 : ∀ {t} → AbsentD k σ i seen t → AbsentGo k σ i seen (toi64 t)
    ago-packi : ∀ {a b}
      → AbsentD k σ i seen a → AbsentD k σ i seen b → AbsentGo k σ i seen (packi a b)
    ago-word : ∀ {op ts} → AbsL k σ i seen ts → AbsentGo k σ i seen (word op ts)
    ago-f32 : ∀ {op ts} → AbsL k σ i seen ts → AbsentGo k σ i seen (f32 op ts)
    ago-mData : ∀ {e P ars bs}
      → AbsentD k σ i seen e → AbsentD k σ i seen P → AbsL k σ i seen bs
      → AbsentGo k σ i seen (mData e P ars bs)
    ago-pathP : ∀ {A a b}
      → AbsentD k σ i seen A → AbsentD k σ i seen a → AbsentD k σ i seen b
      → AbsentGo k σ i seen (pathP A a b)
    ago-plam : ∀ {t} → AbsentD k σ i seen t → AbsentGo k σ i seen (plam t)
    ago-papp : ∀ {p r}
      → AbsentD k σ i seen p → AbsentD k σ i seen r → AbsentGo k σ i seen (papp p r)
    ago-coe : ∀ {r s A e}
      → AbsentD k σ i seen r → AbsentD k σ i seen s
      → AbsentD k σ i seen A → AbsentD k σ i seen e
      → AbsentGo k σ i seen (coe r s A e)
    ago-hcom : ∀ {r s A x u0 u1 c}
      → AbsentD k σ i seen r → AbsentD k σ i seen s
      → AbsentD k σ i seen A → AbsentD k σ i seen x
      → AbsentD k σ i seen u0 → AbsentD k σ i seen u1 → AbsentD k σ i seen c
      → AbsentGo k σ i seen (hcom r s A x u0 u1 c)
    ago-trunc : ∀ {A} → AbsentD k σ i seen A → AbsentGo k σ i seen (trunc A)
    ago-tinc : ∀ {a} → AbsentD k σ i seen a → AbsentGo k σ i seen (tinc a)
    ago-tsquash : ∀ {x y r}
      → AbsentD k σ i seen x → AbsentD k σ i seen y → AbsentD k σ i seen r
      → AbsentGo k σ i seen (tsquash x y r)
    ago-trec : ∀ {A B h f e}
      → AbsentD k σ i seen A → AbsentD k σ i seen B
      → AbsentD k σ i seen h → AbsentD k σ i seen f → AbsentD k σ i seen e
      → AbsentGo k σ i seen (trec A B h f e)
    ago-quot : ∀ {A R}
      → AbsentD k σ i seen A → AbsentD k σ i seen R
      → AbsentGo k σ i seen (quot A R)
    ago-qcls : ∀ {a} → AbsentD k σ i seen a → AbsentGo k σ i seen (qcls a)
    ago-qeq : ∀ {a b rel r}
      → AbsentD k σ i seen a → AbsentD k σ i seen b
      → AbsentD k σ i seen rel → AbsentD k σ i seen r
      → AbsentGo k σ i seen (qeq a b rel r)
    ago-qsquash : ∀ {p q r}
      → AbsentD k σ i seen p → AbsentD k σ i seen q → AbsentD k σ i seen r
      → AbsentGo k σ i seen (qsquash p q r)
    ago-qind : ∀ {A R B h f resp e}
      → AbsentD k σ i seen A → AbsentD k σ i seen R → AbsentD k σ i seen B
      → AbsentD k σ i seen h → AbsentD k σ i seen f → AbsentD k σ i seen resp
      → AbsentD k σ i seen e
      → AbsentGo k σ i seen (qind A R B h f resp e)
    ago-pdiscr : ∀ {b p}
      → AbsentD k σ i seen b → AbsentD k σ i seen p
      → AbsentGo k σ i seen (pdiscr b p)
    ago-dty : ∀ {j} → AbsentData k σ i seen j → AbsentGo k σ i seen (dty j)
    ago-bare : ∀ {t} → bare t ≡ true → AbsentGo k σ i seen t

  data AbsL {n} : ℕ → Sig → ℕ → List ℕ → List (Tm n) → Set where
    al-[] : ∀ {k σ i seen} → AbsL k σ i seen []
    al-∷  : ∀ {k σ i seen t ts}
      → AbsentD k σ i seen t → AbsL k σ i seen ts → AbsL k σ i seen (t ∷ ts)

  data AbsentData : ℕ → Sig → ℕ → List ℕ → ℕ → Set where
    ad-seen : ∀ {k σ i seen j} → i ≢ j → Inℕ j seen → AbsentData (suc k) σ i seen j
    ad-decl : ∀ {k σ i seen j}
      → i ≢ j → Outℕ j seen → AbsentDecl k σ i (j ∷ seen) j
      → AbsentData (suc k) σ i seen j

  data AbsentDecl (k : ℕ) (σ : Sig) (i : ℕ) (seen : List ℕ) (j : ℕ) : Set where
    adl : ∀ {d}
      → lookupData σ j ≡ ok d
      → AbsentCtors k σ i seen (nparams d) (DataDecl.ctors d)
      → AbsentDecl k σ i seen j

  data AbsentCtors (k : ℕ) (σ : Sig) (i : ℕ) (seen : List ℕ) (np : ℕ) : List Ctor → Set where
    ac-[] : AbsentCtors k σ i seen np []
    ac-∷  : ∀ {c cs}
      → AbsentTel k σ i seen np (Ctor.ctype c)
      → AbsentCtors k σ i seen np cs
      → AbsentCtors k σ i seen np (c ∷ cs)

  data AbsentTel {n} : ℕ → Sig → ℕ → List ℕ → ℕ → Tm n → Set where
    at-skip : ∀ {k σ i seen c q A B}
      → AbsentTel k σ i seen c B
      → AbsentTel (suc k) σ i seen (suc c) (pi q A B)
    at-field : ∀ {k σ i seen q A B}
      → AbsentD k σ i seen A
      → AbsentTel k σ i seen zero B
      → AbsentTel (suc k) σ i seen zero (pi q A B)
    at-end : ∀ {k σ i seen c} {t : Tm n}
      → isPi t ≡ false
      → AbsentTel (suc k) σ i seen c t

mutual
  absentD-✓ : ∀ {n} k σ i seen (t : Tm n) → absentD k σ i seen t ≡ true → AbsentD k σ i seen t
  absentGo-✓ : ∀ {n} k σ i seen (t : Tm n) → absentGo k σ i seen t ≡ true → AbsentGo k σ i seen t
  absL-✓ : ∀ {n} k σ i seen (ts : List (Tm n)) → absentDList k σ i seen ts ≡ true → AbsL k σ i seen ts
  absentData-✓ : ∀ k σ i seen j → absentData k σ i seen j ≡ true → AbsentData k σ i seen j
  absentDecl-✓ : ∀ k σ i seen j → absentDecl k σ i seen j ≡ true → AbsentDecl k σ i seen j
  absentCtors-✓ : ∀ k σ i seen np cs → absentCtors k σ i seen np cs ≡ true → AbsentCtors k σ i seen np cs
  absentTel-✓ : ∀ {n} k σ i seen c (t : Tm n) → absentTel k σ i seen c t ≡ true → AbsentTel k σ i seen c t

  absentD-✓ zero _ _ _ _ ()
  absentD-✓ (suc k) σ i seen t eq with mentionsD (suc k) σ i [] t in meq
  ... | false = abs-clear meq
  ... | true with whnf (suc k) σ t in weq
  ...   | fail _ = ⊥-elim (false≢true eq)
  ...   | ok t′  = abs-d weq (absentGo-✓ k σ i seen t′ eq)

  absL-✓ k σ i seen [] _ = al-[]
  absL-✓ k σ i seen (t ∷ ts) eq =
    let p , q = ∧-✓ eq in al-∷ (absentD-✓ k σ i seen t p) (absL-✓ k σ i seen ts q)

  absentData-✓ zero _ _ _ _ ()
  absentData-✓ (suc k) σ i seen j eq with i ≡ᵇ j in beq
  ... | true  = ⊥-elim (false≢true eq)
  ... | false with elemℕ j seen in eeq
  ...   | true  = ad-seen (≡ᵇ≢ beq) (in-✓ j seen eeq)
  ...   | false = ad-decl (≡ᵇ≢ beq) (out-✓ j seen eeq) (absentDecl-✓ k σ i (j ∷ seen) j eq)

  absentDecl-✓ k σ i seen j eq with lookupData σ j in leq
  ... | fail _ = ⊥-elim (false≢true eq)
  ... | ok d   = adl leq (absentCtors-✓ k σ i seen (nparams d) (DataDecl.ctors d) eq)

  absentCtors-✓ k σ i seen np [] _ = ac-[]
  absentCtors-✓ k σ i seen np (c ∷ cs) eq =
    let p , q = ∧-✓ eq in
    ac-∷ (absentTel-✓ k σ i seen np (Ctor.ctype c) p) (absentCtors-✓ k σ i seen np cs q)

  absentTel-✓ zero _ _ _ _ _ ()
  absentTel-✓ (suc k) σ i seen (suc c) (pi _ _ B) eq = at-skip (absentTel-✓ k σ i seen c B eq)
  absentTel-✓ (suc k) σ i seen zero (pi _ A B) eq =
    let p , q = ∧-✓ eq in
    at-field (absentD-✓ k σ i seen A p) (absentTel-✓ k σ i seen zero B q)
  absentTel-✓ (suc _) _ _ _ _ (var _)    _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ typ        _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (lam _ _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (app _ _)  _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ nat        _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ ze         _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (su _)     _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ unit       _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ one        _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ empty      _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (dty _)    _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (ctor _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (mData _ _ _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (mNat _ _ _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (mEmp _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (mUnit _ _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (idt _ _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ rfl        _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (rwt _ _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (def _)    _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (ann _ _)  _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (prod _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (pair _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (letp _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (nu _)     _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (unf _ _)  _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (ucons _)  _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ i64        _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ f32ty      _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (tensor _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (addi _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (muli _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (addt _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (toi64 _)  _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (packi _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (word _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (f32 _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ ivl        _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ i0         _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ i1         _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (pathP _ _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (plam _)   _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (papp _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (coe _ _ _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (hcom _ _ _ _ _ _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (trunc _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (tinc _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (tsquash _ _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (trec _ _ _ _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (quot _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (qcls _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (qeq _ _ _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (qsquash _ _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (qind _ _ _ _ _ _ _) _ = at-end refl
  absentTel-✓ (suc _) _ _ _ _ (pdiscr _ _) _ = at-end refl

  absentGo-✓ k σ i seen (pi _ A B) eq =
    let p , q = ∧-✓ eq in ago-pi (absentD-✓ k σ i seen A p) (absentD-✓ k σ i seen B q)
  absentGo-✓ k σ i seen (prod A B) eq =
    let p , q = ∧-✓ eq in ago-prod (absentD-✓ k σ i seen A p) (absentD-✓ k σ i seen B q)
  absentGo-✓ k σ i seen (lam _ A t) eq =
    let p , q = ∧-✓ eq in ago-lam (absentD-✓ k σ i seen A p) (absentD-✓ k σ i seen t q)
  absentGo-✓ k σ i seen (app f a) eq =
    let p , q = ∧-✓ eq in ago-app (absentD-✓ k σ i seen f p) (absentD-✓ k σ i seen a q)
  absentGo-✓ k σ i seen (pair a b) eq =
    let p , q = ∧-✓ eq in ago-pair (absentD-✓ k σ i seen a p) (absentD-✓ k σ i seen b q)
  absentGo-✓ k σ i seen (idt A a b) eq =
    let p , r = ∧-✓ eq in let q , s = ∧-✓ r in
    ago-idt (absentD-✓ k σ i seen A p) (absentD-✓ k σ i seen a q) (absentD-✓ k σ i seen b s)
  absentGo-✓ k σ i seen (ann e A) eq =
    let p , q = ∧-✓ eq in ago-ann (absentD-✓ k σ i seen e p) (absentD-✓ k σ i seen A q)
  absentGo-✓ k σ i seen (su t) eq = ago-su (absentD-✓ k σ i seen t eq)
  absentGo-✓ k σ i seen (letp e t) eq =
    let p , q = ∧-✓ eq in ago-letp (absentD-✓ k σ i seen e p) (absentD-✓ k σ i seen t q)
  absentGo-✓ k σ i seen (nu F) eq = ago-nu (absentD-✓ k σ i seen F eq)
  absentGo-✓ k σ i seen (unf s f) eq =
    let p , q = ∧-✓ eq in ago-unf (absentD-✓ k σ i seen s p) (absentD-✓ k σ i seen f q)
  absentGo-✓ k σ i seen (ucons s) eq = ago-ucons (absentD-✓ k σ i seen s eq)
  absentGo-✓ k σ i seen (mNat e P z s) eq =
    let p , r1 = ∧-✓ eq in let q , r2 = ∧-✓ r1 in let u , v = ∧-✓ r2 in
    ago-mNat (absentD-✓ k σ i seen e p) (absentD-✓ k σ i seen P q)
             (absentD-✓ k σ i seen z u) (absentD-✓ k σ i seen s v)
  absentGo-✓ k σ i seen (mEmp e P) eq =
    let p , q = ∧-✓ eq in ago-mEmp (absentD-✓ k σ i seen e p) (absentD-✓ k σ i seen P q)
  absentGo-✓ k σ i seen (mUnit e P u) eq =
    let p , r = ∧-✓ eq in let q , s = ∧-✓ r in
    ago-mUnit (absentD-✓ k σ i seen e p) (absentD-✓ k σ i seen P q) (absentD-✓ k σ i seen u s)
  absentGo-✓ k σ i seen (rwt e P t) eq =
    let p , r = ∧-✓ eq in let q , s = ∧-✓ r in
    ago-rwt (absentD-✓ k σ i seen e p) (absentD-✓ k σ i seen P q) (absentD-✓ k σ i seen t s)
  absentGo-✓ k σ i seen (tensor d s) eq =
    let p , q = ∧-✓ eq in ago-tensor (absentD-✓ k σ i seen d p) (absentD-✓ k σ i seen s q)
  absentGo-✓ k σ i seen (addi a b) eq =
    let p , q = ∧-✓ eq in ago-addi (absentD-✓ k σ i seen a p) (absentD-✓ k σ i seen b q)
  absentGo-✓ k σ i seen (muli a b) eq =
    let p , q = ∧-✓ eq in ago-muli (absentD-✓ k σ i seen a p) (absentD-✓ k σ i seen b q)
  absentGo-✓ k σ i seen (addt t u) eq =
    let p , q = ∧-✓ eq in ago-addt (absentD-✓ k σ i seen t p) (absentD-✓ k σ i seen u q)
  absentGo-✓ k σ i seen (toi64 t) eq = ago-toi64 (absentD-✓ k σ i seen t eq)
  absentGo-✓ k σ i seen (packi a b) eq =
    let p , q = ∧-✓ eq in ago-packi (absentD-✓ k σ i seen a p) (absentD-✓ k σ i seen b q)
  absentGo-✓ k σ i seen (word _ ts) eq = ago-word (absL-✓ k σ i seen ts eq)
  absentGo-✓ k σ i seen (f32 _ ts) eq = ago-f32 (absL-✓ k σ i seen ts eq)
  absentGo-✓ k σ i seen (mData e P _ bs) eq =
    let p , r = ∧-✓ eq in let q , s = ∧-✓ r in
    ago-mData (absentD-✓ k σ i seen e p) (absentD-✓ k σ i seen P q) (absL-✓ k σ i seen bs s)
  absentGo-✓ k σ i seen (pathP A a b) eq =
    let p , r = ∧-✓ eq in let q , s = ∧-✓ r in
    ago-pathP (absentD-✓ k σ i seen A p) (absentD-✓ k σ i seen a q) (absentD-✓ k σ i seen b s)
  absentGo-✓ k σ i seen (plam t) eq = ago-plam (absentD-✓ k σ i seen t eq)
  absentGo-✓ k σ i seen (papp p r) eq =
    let u , v = ∧-✓ eq in ago-papp (absentD-✓ k σ i seen p u) (absentD-✓ k σ i seen r v)
  absentGo-✓ k σ i seen (coe r s A e) eq =
    let p1 , rest1 = ∧-✓ eq in
    let p2 , rest2 = ∧-✓ rest1 in
    let p3 , p4 = ∧-✓ rest2 in
    ago-coe (absentD-✓ k σ i seen r p1) (absentD-✓ k σ i seen s p2)
            (absentD-✓ k σ i seen A p3) (absentD-✓ k σ i seen e p4)
  absentGo-✓ k σ i seen (hcom r s A x u0 u1 c) eq =
    let p1 , rest1 = ∧-✓ eq in
    let p2 , rest2 = ∧-✓ rest1 in
    let p3 , rest3 = ∧-✓ rest2 in
    let p4 , rest4 = ∧-✓ rest3 in
    let p5 , rest5 = ∧-✓ rest4 in
    let p6 , p7 = ∧-✓ rest5 in
    ago-hcom (absentD-✓ k σ i seen r p1) (absentD-✓ k σ i seen s p2)
      (absentD-✓ k σ i seen A p3) (absentD-✓ k σ i seen x p4)
      (absentD-✓ k σ i seen u0 p5) (absentD-✓ k σ i seen u1 p6)
      (absentD-✓ k σ i seen c p7)
  absentGo-✓ k σ i seen (trunc A) eq = ago-trunc (absentD-✓ k σ i seen A eq)
  absentGo-✓ k σ i seen (tinc a) eq = ago-tinc (absentD-✓ k σ i seen a eq)
  absentGo-✓ k σ i seen (tsquash x y r) eq =
    let p1 , rest = ∧-✓ eq in
    let p2 , p3 = ∧-✓ rest in
    ago-tsquash (absentD-✓ k σ i seen x p1) (absentD-✓ k σ i seen y p2) (absentD-✓ k σ i seen r p3)
  absentGo-✓ k σ i seen (trec A B h f e) eq =
    let p1 , rest1 = ∧-✓ eq in
    let p2 , rest2 = ∧-✓ rest1 in
    let p3 , rest3 = ∧-✓ rest2 in
    let p4 , p5 = ∧-✓ rest3 in
    ago-trec (absentD-✓ k σ i seen A p1) (absentD-✓ k σ i seen B p2)
             (absentD-✓ k σ i seen h p3) (absentD-✓ k σ i seen f p4) (absentD-✓ k σ i seen e p5)
  absentGo-✓ k σ i seen (quot A R) eq =
    let p1 , p2 = ∧-✓ eq in
    ago-quot (absentD-✓ k σ i seen A p1) (absentD-✓ k σ i seen R p2)
  absentGo-✓ k σ i seen (qcls a) eq = ago-qcls (absentD-✓ k σ i seen a eq)
  absentGo-✓ k σ i seen (qeq a b rel r) eq =
    let p1 , rest1 = ∧-✓ eq in
    let p2 , rest2 = ∧-✓ rest1 in
    let p3 , p4 = ∧-✓ rest2 in
    ago-qeq (absentD-✓ k σ i seen a p1) (absentD-✓ k σ i seen b p2)
            (absentD-✓ k σ i seen rel p3) (absentD-✓ k σ i seen r p4)
  absentGo-✓ k σ i seen (qsquash p q r) eq =
    let p1 , rest = ∧-✓ eq in
    let p2 , p3 = ∧-✓ rest in
    ago-qsquash (absentD-✓ k σ i seen p p1) (absentD-✓ k σ i seen q p2) (absentD-✓ k σ i seen r p3)
  absentGo-✓ k σ i seen (qind A R B h f resp e) eq =
    let p1 , rest1 = ∧-✓ eq in
    let p2 , rest2 = ∧-✓ rest1 in
    let p3 , rest3 = ∧-✓ rest2 in
    let p4 , rest4 = ∧-✓ rest3 in
    let p5 , rest5 = ∧-✓ rest4 in
    let p6 , p7 = ∧-✓ rest5 in
    ago-qind (absentD-✓ k σ i seen A p1) (absentD-✓ k σ i seen R p2)
             (absentD-✓ k σ i seen B p3) (absentD-✓ k σ i seen h p4)
             (absentD-✓ k σ i seen f p5) (absentD-✓ k σ i seen resp p6)
             (absentD-✓ k σ i seen e p7)
  absentGo-✓ k σ i seen (pdiscr b p) eq =
    let p1 , p2 = ∧-✓ eq in
    ago-pdiscr (absentD-✓ k σ i seen b p1) (absentD-✓ k σ i seen p p2)
  absentGo-✓ k σ i seen (dty j) eq = ago-dty (absentData-✓ k σ i seen j eq)
  absentGo-✓ _ _ _ _ (var _)    _ = ago-bare refl
  absentGo-✓ _ _ _ _ typ        _ = ago-bare refl
  absentGo-✓ _ _ _ _ nat        _ = ago-bare refl
  absentGo-✓ _ _ _ _ ze         _ = ago-bare refl
  absentGo-✓ _ _ _ _ unit       _ = ago-bare refl
  absentGo-✓ _ _ _ _ one        _ = ago-bare refl
  absentGo-✓ _ _ _ _ empty      _ = ago-bare refl
  absentGo-✓ _ _ _ _ (ctor _ _) _ = ago-bare refl
  absentGo-✓ _ _ _ _ rfl        _ = ago-bare refl
  absentGo-✓ _ _ _ _ (def _)    _ = ago-bare refl
  absentGo-✓ _ _ _ _ i64        _ = ago-bare refl
  absentGo-✓ _ _ _ _ f32ty      _ = ago-bare refl
  absentGo-✓ _ _ _ _ ivl        _ = ago-bare refl
  absentGo-✓ _ _ _ _ i0         _ = ago-bare refl
  absentGo-✓ _ _ _ _ i1         _ = ago-bare refl

allAbs-✓ : ∀ {n} k σ i seen (ts : List (Tm n)) → allAbsent k σ i seen ts ≡ true → AbsL k σ i seen ts
allAbs-✓ k σ i seen ts eq = absL-✓ k σ i seen ts (subst (λ b → b ≡ true) (sym (sameAbs k σ i seen ts)) eq)

------------------------------------------------------------------------
-- Positive occurrence of data type i. Mirrors posField.
------------------------------------------------------------------------

mutual
  data Pos {n} : ℕ → Sig → ℕ → List ℕ → Tm n → Set where
    -- The cover found no occurrence of i, so the field is positive.
    pos-clear : ∀ {k σ i seen t}
      → mentionsD (suc k) σ i [] t ≡ false
      → Pos (suc k) σ i seen t
    pos-ok : ∀ {k σ i seen t t′}
      → whnf (suc k) σ t ≡ ok t′
      → PosW k σ i seen t′
      → Pos (suc k) σ i seen t

  data PosW {n} (k : ℕ) (σ : Sig) (i : ℕ) (seen : List ℕ) : Tm n → Set where
    pw-pi : ∀ {q A B}
      → AbsentD (suc k) σ i seen A → Pos k σ i seen B → PosW k σ i seen (pi q A B)
    pw-prod : ∀ {A B}
      → Pos k σ i seen A → Pos k σ i seen B → PosW k σ i seen (prod A B)
    pw-sp : ∀ {t} → PosSp k σ i seen t (dtyArgs t) → PosW k σ i seen t

  data PosSp {n} (k : ℕ) (σ : Sig) (i : ℕ) (seen : List ℕ) (t : Tm n) : Maybe (ℕ × List (Tm n)) → Set where
    ps-self : ∀ {j args}
      → i ≡ j → Spine (dty j) args t → AbsL (suc k) σ i seen args
      → PosSp k σ i seen t (just (j , args))
    ps-other : ∀ {j args}
      → i ≢ j → Spine (dty j) args t → AbsL (suc k) σ i seen args
      → PosData k σ i seen j args
      → PosSp k σ i seen t (just (j , args))
    ps-none : dtyArgs t ≡ nothing → AbsentGo k σ i seen t → PosSp k σ i seen t nothing

  data PosData {n} : ℕ → Sig → ℕ → List ℕ → ℕ → List (Tm n) → Set where
    pd-seen : ∀ {k σ i seen j args} → Inℕ j seen → PosData (suc k) σ i seen j args
    pd-decl : ∀ {k σ i seen j args}
      → Outℕ j seen → PosDecl k σ i (j ∷ seen) j args
      → PosData (suc k) σ i seen j args

  data PosDecl {n} (k : ℕ) (σ : Sig) (i : ℕ) (seen : List ℕ) (j : ℕ) (args : List (Tm n)) : Set where
    pdec : ∀ {d}
      → lookupData σ j ≡ ok d
      → PosCtors k σ i seen (take (nparams d) args) (DataDecl.ctors d)
      → PosDecl k σ i seen j args

  data PosCtors {n} (k : ℕ) (σ : Sig) (i : ℕ) (seen : List ℕ) (ps : List (Tm n)) : List Ctor → Set where
    pcs-[] : PosCtors k σ i seen ps []
    pcs-∷  : ∀ {c cs}
      → PosCtor k σ i seen ps (Ctor.ctype c)
      → PosCtors k σ i seen ps cs
      → PosCtors k σ i seen ps (c ∷ cs)

  data PosCtor {n} (k : ℕ) (σ : Sig) (i : ℕ) (seen : List ℕ) (ps : List (Tm n)) (ty : Tm 0) : Set where
    pc-ok : ∀ {t}
      → instParams k σ (closed ty) ps ≡ ok t
      → PosTel k σ i seen t
      → PosCtor k σ i seen ps ty

  data PosTel {n} : ℕ → Sig → ℕ → List ℕ → Tm n → Set where
    pt-pi : ∀ {k σ i seen q A B}
      → Pos k σ i seen A → PosTel k σ i seen B
      → PosTel (suc k) σ i seen (pi q A B)
    pt-end : ∀ {k σ i seen} {t : Tm n}
      → isPi t ≡ false → PosTel (suc k) σ i seen t

mutual
  pos-✓ : ∀ {n} k σ i seen (t : Tm n) → posField k σ i seen t ≡ true → Pos k σ i seen t
  posW-✓ : ∀ {n} k σ i seen (t : Tm n) → posWhnf k σ i seen (ok t) ≡ true → PosW k σ i seen t
  posSp-✓ : ∀ {n} k σ i seen (t : Tm n) m → dtyArgs t ≡ m → posSpine k σ i seen t m ≡ true → PosSp k σ i seen t m
  posData-✓ : ∀ {n} k σ i seen j (args : List (Tm n)) → posData k σ i seen j args ≡ true → PosData k σ i seen j args
  posDecl-✓ : ∀ {n} k σ i seen j (args : List (Tm n)) → posDecl k σ i seen j args ≡ true → PosDecl k σ i seen j args
  posCtors-✓ : ∀ {n} k σ i seen (ps : List (Tm n)) cs → posCtors k σ i seen ps cs ≡ true → PosCtors k σ i seen ps cs
  posCtor-✓ : ∀ {n} k σ i seen (ps : List (Tm n)) ty → posCtor k σ i seen ps ty ≡ true → PosCtor k σ i seen ps ty
  posTel-✓ : ∀ {n} k σ i seen (t : Tm n) → posTel k σ i seen t ≡ true → PosTel k σ i seen t

  pos-✓ zero _ _ _ _ ()
  pos-✓ (suc k) σ i seen t eq with mentionsD (suc k) σ i [] t in meq
  ... | false = pos-clear meq
  ... | true with whnf (suc k) σ t in weq
  ...   | fail _ = ⊥-elim (false≢true eq)
  ...   | ok t′  = pos-ok weq (posW-✓ k σ i seen t′ eq)

  posW-✓ k σ i seen (pi _ A B) eq =
    let p , q = ∧-✓ eq in
    pw-pi (absentD-✓ (suc k) σ i seen A p) (pos-✓ k σ i seen B q)
  posW-✓ k σ i seen (prod A B) eq =
    let p , q = ∧-✓ eq in pw-prod (pos-✓ k σ i seen A p) (pos-✓ k σ i seen B q)
  posW-✓ k σ i seen (var x) eq = pw-sp (posSp-✓ k σ i seen (var x) (dtyArgs (var x)) refl eq)
  posW-✓ k σ i seen typ eq = pw-sp (posSp-✓ k σ i seen typ (dtyArgs typ) refl eq)
  posW-✓ k σ i seen (lam q A t) eq = pw-sp (posSp-✓ k σ i seen (lam q A t) (dtyArgs (lam q A t)) refl eq)
  posW-✓ k σ i seen (app f a) eq = pw-sp (posSp-✓ k σ i seen (app f a) (dtyArgs (app f a)) refl eq)
  posW-✓ k σ i seen nat eq = pw-sp (posSp-✓ k σ i seen nat (dtyArgs nat) refl eq)
  posW-✓ k σ i seen ze eq = pw-sp (posSp-✓ k σ i seen ze (dtyArgs ze) refl eq)
  posW-✓ k σ i seen (su t) eq = pw-sp (posSp-✓ k σ i seen (su t) (dtyArgs (su t)) refl eq)
  posW-✓ k σ i seen unit eq = pw-sp (posSp-✓ k σ i seen unit (dtyArgs unit) refl eq)
  posW-✓ k σ i seen one eq = pw-sp (posSp-✓ k σ i seen one (dtyArgs one) refl eq)
  posW-✓ k σ i seen empty eq = pw-sp (posSp-✓ k σ i seen empty (dtyArgs empty) refl eq)
  posW-✓ k σ i seen (dty j) eq = pw-sp (posSp-✓ k σ i seen (dty j) (dtyArgs (dty j)) refl eq)
  posW-✓ k σ i seen (ctor a b) eq = pw-sp (posSp-✓ k σ i seen (ctor a b) (dtyArgs (ctor a b)) refl eq)
  posW-✓ k σ i seen (mData e P ar bs) eq = pw-sp (posSp-✓ k σ i seen (mData e P ar bs) (dtyArgs (mData e P ar bs)) refl eq)
  posW-✓ k σ i seen (mNat e P z s) eq = pw-sp (posSp-✓ k σ i seen (mNat e P z s) (dtyArgs (mNat e P z s)) refl eq)
  posW-✓ k σ i seen (mEmp e P) eq = pw-sp (posSp-✓ k σ i seen (mEmp e P) (dtyArgs (mEmp e P)) refl eq)
  posW-✓ k σ i seen (mUnit e P u) eq = pw-sp (posSp-✓ k σ i seen (mUnit e P u) (dtyArgs (mUnit e P u)) refl eq)
  posW-✓ k σ i seen (idt A a b) eq = pw-sp (posSp-✓ k σ i seen (idt A a b) (dtyArgs (idt A a b)) refl eq)
  posW-✓ k σ i seen rfl eq = pw-sp (posSp-✓ k σ i seen rfl (dtyArgs rfl) refl eq)
  posW-✓ k σ i seen (rwt e P t) eq = pw-sp (posSp-✓ k σ i seen (rwt e P t) (dtyArgs (rwt e P t)) refl eq)
  posW-✓ k σ i seen (def j) eq = pw-sp (posSp-✓ k σ i seen (def j) (dtyArgs (def j)) refl eq)
  posW-✓ k σ i seen (ann e A) eq = pw-sp (posSp-✓ k σ i seen (ann e A) (dtyArgs (ann e A)) refl eq)
  posW-✓ k σ i seen (pair a b) eq = pw-sp (posSp-✓ k σ i seen (pair a b) (dtyArgs (pair a b)) refl eq)
  posW-✓ k σ i seen (letp e t) eq = pw-sp (posSp-✓ k σ i seen (letp e t) (dtyArgs (letp e t)) refl eq)
  posW-✓ k σ i seen (nu F) eq = pw-sp (posSp-✓ k σ i seen (nu F) (dtyArgs (nu F)) refl eq)
  posW-✓ k σ i seen (unf s f) eq = pw-sp (posSp-✓ k σ i seen (unf s f) (dtyArgs (unf s f)) refl eq)
  posW-✓ k σ i seen (ucons s) eq = pw-sp (posSp-✓ k σ i seen (ucons s) (dtyArgs (ucons s)) refl eq)
  posW-✓ k σ i seen i64 eq = pw-sp (posSp-✓ k σ i seen i64 (dtyArgs i64) refl eq)
  posW-✓ k σ i seen f32ty eq = pw-sp (posSp-✓ k σ i seen f32ty (dtyArgs f32ty) refl eq)
  posW-✓ k σ i seen (tensor d s) eq = pw-sp (posSp-✓ k σ i seen (tensor d s) (dtyArgs (tensor d s)) refl eq)
  posW-✓ k σ i seen (addi a b) eq = pw-sp (posSp-✓ k σ i seen (addi a b) (dtyArgs (addi a b)) refl eq)
  posW-✓ k σ i seen (muli a b) eq = pw-sp (posSp-✓ k σ i seen (muli a b) (dtyArgs (muli a b)) refl eq)
  posW-✓ k σ i seen (addt t u) eq = pw-sp (posSp-✓ k σ i seen (addt t u) (dtyArgs (addt t u)) refl eq)
  posW-✓ k σ i seen (toi64 t) eq = pw-sp (posSp-✓ k σ i seen (toi64 t) (dtyArgs (toi64 t)) refl eq)
  posW-✓ k σ i seen (packi a b) eq = pw-sp (posSp-✓ k σ i seen (packi a b) (dtyArgs (packi a b)) refl eq)
  posW-✓ k σ i seen (word op ts) eq = pw-sp (posSp-✓ k σ i seen (word op ts) (dtyArgs (word op ts)) refl eq)
  posW-✓ k σ i seen (f32 op ts) eq = pw-sp (posSp-✓ k σ i seen (f32 op ts) (dtyArgs (f32 op ts)) refl eq)
  posW-✓ k σ i seen ivl eq = pw-sp (posSp-✓ k σ i seen ivl (dtyArgs ivl) refl eq)
  posW-✓ k σ i seen i0 eq = pw-sp (posSp-✓ k σ i seen i0 (dtyArgs i0) refl eq)
  posW-✓ k σ i seen i1 eq = pw-sp (posSp-✓ k σ i seen i1 (dtyArgs i1) refl eq)
  posW-✓ k σ i seen (pathP A a b) eq = pw-sp (posSp-✓ k σ i seen (pathP A a b) (dtyArgs (pathP A a b)) refl eq)
  posW-✓ k σ i seen (plam t) eq = pw-sp (posSp-✓ k σ i seen (plam t) (dtyArgs (plam t)) refl eq)
  posW-✓ k σ i seen (papp p r) eq = pw-sp (posSp-✓ k σ i seen (papp p r) (dtyArgs (papp p r)) refl eq)
  posW-✓ k σ i seen (coe r s A e) eq =
    pw-sp (posSp-✓ k σ i seen (coe r s A e) (dtyArgs (coe r s A e)) refl eq)
  posW-✓ k σ i seen (hcom r s A x u0 u1 c) eq =
    pw-sp (posSp-✓ k σ i seen (hcom r s A x u0 u1 c) (dtyArgs (hcom r s A x u0 u1 c)) refl eq)
  posW-✓ k σ i seen (trunc A) eq =
    pw-sp (posSp-✓ k σ i seen (trunc A) (dtyArgs (trunc A)) refl eq)
  posW-✓ k σ i seen (tinc a) eq =
    pw-sp (posSp-✓ k σ i seen (tinc a) (dtyArgs (tinc a)) refl eq)
  posW-✓ k σ i seen (tsquash x y r) eq =
    pw-sp (posSp-✓ k σ i seen (tsquash x y r) (dtyArgs (tsquash x y r)) refl eq)
  posW-✓ k σ i seen (trec A B h f e) eq =
    pw-sp (posSp-✓ k σ i seen (trec A B h f e) (dtyArgs (trec A B h f e)) refl eq)
  posW-✓ k σ i seen (quot A R) eq =
    pw-sp (posSp-✓ k σ i seen (quot A R) (dtyArgs (quot A R)) refl eq)
  posW-✓ k σ i seen (qcls a) eq =
    pw-sp (posSp-✓ k σ i seen (qcls a) (dtyArgs (qcls a)) refl eq)
  posW-✓ k σ i seen (qeq a b rel r) eq =
    pw-sp (posSp-✓ k σ i seen (qeq a b rel r) (dtyArgs (qeq a b rel r)) refl eq)
  posW-✓ k σ i seen (qsquash p q r) eq =
    pw-sp (posSp-✓ k σ i seen (qsquash p q r) (dtyArgs (qsquash p q r)) refl eq)
  posW-✓ k σ i seen (qind A R B h f resp e) eq =
    pw-sp (posSp-✓ k σ i seen (qind A R B h f resp e) (dtyArgs (qind A R B h f resp e)) refl eq)
  posW-✓ k σ i seen (pdiscr b p) eq =
    pw-sp (posSp-✓ k σ i seen (pdiscr b p) (dtyArgs (pdiscr b p)) refl eq)

  posSp-✓ k σ i seen t (just (j , args)) deq eq with i ≡ᵇ j in beq
  ... | true =
    ps-self (≡ᵇ-≡ i j beq) (dtyArgs-just deq) (allAbs-✓ (suc k) σ i seen args eq)
  ... | false =
    let p , q = ∧-✓ eq in
    ps-other (≡ᵇ≢ beq) (dtyArgs-just deq) (allAbs-✓ (suc k) σ i seen args p) (posData-✓ k σ i seen j args q)
  posSp-✓ k σ i seen t nothing deq eq = ps-none deq (absentGo-✓ k σ i seen t eq)

  posData-✓ zero _ _ _ _ _ ()
  posData-✓ (suc k) σ i seen j args eq with elemℕ j seen in eeq
  ... | true  = pd-seen (in-✓ j seen eeq)
  ... | false = pd-decl (out-✓ j seen eeq) (posDecl-✓ k σ i (j ∷ seen) j args eq)

  posDecl-✓ k σ i seen j args eq with lookupData σ j in leq
  ... | fail _ = ⊥-elim (false≢true eq)
  ... | ok d   = pdec leq (posCtors-✓ k σ i seen (take (nparams d) args) (DataDecl.ctors d) eq)

  posCtors-✓ k σ i seen ps [] _ = pcs-[]
  posCtors-✓ k σ i seen ps (c ∷ cs) eq =
    let p , q = ∧-✓ eq in
    pcs-∷ (posCtor-✓ k σ i seen ps (Ctor.ctype c) p) (posCtors-✓ k σ i seen ps cs q)

  posCtor-✓ k σ i seen ps ty eq with instParams k σ (closed ty) ps in ieq
  ... | fail _ = ⊥-elim (false≢true eq)
  ... | ok t   = pc-ok ieq (posTel-✓ k σ i seen t eq)

  posTel-✓ zero _ _ _ _ ()
  posTel-✓ (suc k) σ i seen (pi _ A B) eq =
    let p , q = ∧-✓ eq in pt-pi (pos-✓ k σ i seen A p) (posTel-✓ k σ i seen B q)
  posTel-✓ (suc _) _ _ _ (var _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ typ _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (lam _ _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (app _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ nat _ = pt-end refl
  posTel-✓ (suc _) _ _ _ ze _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (su _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ unit _ = pt-end refl
  posTel-✓ (suc _) _ _ _ one _ = pt-end refl
  posTel-✓ (suc _) _ _ _ empty _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (dty _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (ctor _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (mData _ _ _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (mNat _ _ _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (mEmp _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (mUnit _ _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (idt _ _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ rfl _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (rwt _ _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (def _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (ann _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (prod _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (pair _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (letp _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (nu _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (unf _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (ucons _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ i64 _ = pt-end refl
  posTel-✓ (suc _) _ _ _ f32ty _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (tensor _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (addi _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (muli _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (addt _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (toi64 _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (packi _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (word _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (f32 _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ ivl _ = pt-end refl
  posTel-✓ (suc _) _ _ _ i0 _ = pt-end refl
  posTel-✓ (suc _) _ _ _ i1 _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (pathP _ _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (plam _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (papp _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (coe _ _ _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (hcom _ _ _ _ _ _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (trunc _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (tinc _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (tsquash _ _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (trec _ _ _ _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (quot _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (qcls _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (qeq _ _ _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (qsquash _ _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (qind _ _ _ _ _ _ _) _ = pt-end refl
  posTel-✓ (suc _) _ _ _ (pdiscr _ _) _ = pt-end refl

posField-sound : ∀ {n} k σ i seen (t : Tm n) → posField k σ i seen t ≡ true → Pos k σ i seen t
posField-sound = pos-✓

------------------------------------------------------------------------
-- strictPos, the structural check on a ν body.
------------------------------------------------------------------------

-- The six forms spos inspects. The rest is "does not occur".
sposForm : ∀ {n} → Tm n → Bool
sposForm (var _)     = true
sposForm (prod _ _)  = true
sposForm (pi _ _ _)  = true
sposForm (nu _)      = true
sposForm (lam _ _ _) = true
sposForm (app _ _)   = true
sposForm _           = false

data ArgsNot {n} (x : Fin n) : List (Tm n) → Set where
  an-[] : ArgsNot x []
  an-∷  : ∀ {a as} → occurs x a ≡ false → ArgsNot x as → ArgsNot x (a ∷ as)

data SPosApp {n} (x : Fin n) : Tm n → Set where
  sa-var : ∀ {y as e}
    → unspine e ≡ (var y , as) → x ≡ y → ArgsNot x as → SPosApp x e
  sa-occ : ∀ {e} → occurs x e ≡ false → SPosApp x e

data SPos {n} (x : Fin n) : Tm n → Set where
  s-var  : ∀ {y} → SPos x (var y)
  s-prod : ∀ {A B} → SPos x A → SPos x B → SPos x (prod A B)
  s-pi   : ∀ {q A B} → occurs x A ≡ false → SPos (suc x) B → SPos x (pi q A B)
  s-nu   : ∀ {F} → occurs (suc x) F ≡ false → SPos x (nu F)
  s-lam  : ∀ {q A t} → occurs x A ≡ false → SPos (suc x) t → SPos x (lam q A t)
  s-app  : ∀ {f a} → SPosApp x (app f a) → SPos x (app f a)
  s-rest : ∀ {t} → sposForm t ≡ false → occurs x t ≡ false → SPos x t

eqFin-✓ : ∀ {n} (x y : Fin n) → eqFin x y ≡ true → x ≡ y
eqFin-✓ {zero} () _
eqFin-✓ {suc _} zero zero _ = refl
eqFin-✓ {suc _} (suc x) (suc y) eq = cong suc (eqFin-✓ x y eq)
eqFin-✓ {suc _} zero (suc _) ()
eqFin-✓ {suc _} (suc _) zero ()

args-✓ : ∀ {n} (x : Fin n) as → argsPos x as ≡ true → ArgsNot x as
args-✓ x [] _ = an-[]
args-✓ x (a ∷ as) eq =
  let p , q = ∧-✓ eq in an-∷ (not-✓ p) (args-✓ x as q)

sposApp-✓ : ∀ {n} (x : Fin n) (t : Tm n) → sposSpine x t ≡ true → SPosApp x t
sposApp-✓ x t eq with unspine t in ueq
sposApp-✓ x t eq | var y , args with eqFin x y in feq
... | true  = sa-var ueq (eqFin-✓ x y feq) (args-✓ x args eq)
... | false = sa-occ (not-✓ eq)
-- sposSpine's catch-all is every head but var. A bare `_` does not
-- reduce that with, so each head is named.
sposApp-✓ x t eq | typ , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (pi _ _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (lam _ _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (app _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | nat , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | ze , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (su _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | unit , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | one , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | empty , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (dty _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (ctor _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (mData _ _ _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (mNat _ _ _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (mEmp _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (mUnit _ _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (idt _ _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | rfl , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (rwt _ _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (def _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (ann _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (prod _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (pair _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (letp _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (nu _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (unf _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (ucons _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | i64 , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | f32ty , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (tensor _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (addi _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (muli _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (addt _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (toi64 _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (packi _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (word _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (f32 _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | ivl , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | i0 , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | i1 , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (pathP _ _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (plam _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (papp _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (coe _ _ _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (hcom _ _ _ _ _ _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (trunc _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (tinc _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (tsquash _ _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (trec _ _ _ _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (quot _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (qcls _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (qeq _ _ _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (qsquash _ _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (qind _ _ _ _ _ _ _) , _ = sa-occ (not-✓ eq)
sposApp-✓ x t eq | (pdiscr _ _) , _ = sa-occ (not-✓ eq)

spos-✓ : ∀ {n} (x : Fin n) t → spos x t ≡ true → SPos x t
spos-✓ x (var _) _ = s-var
spos-✓ x (prod A B) eq =
  let p , q = ∧-✓ eq in s-prod (spos-✓ x A p) (spos-✓ x B q)
spos-✓ x (pi _ A B) eq =
  let p , q = ∧-✓ eq in s-pi (not-✓ p) (spos-✓ (suc x) B q)
spos-✓ x (nu F) eq = s-nu (not-✓ eq)
spos-✓ x (lam _ A t) eq =
  let p , q = ∧-✓ eq in s-lam (not-✓ p) (spos-✓ (suc x) t q)
spos-✓ x (app f a) eq = s-app (sposApp-✓ x (app f a) eq)
spos-✓ _ typ eq = s-rest refl (not-✓ eq)
spos-✓ _ nat eq = s-rest refl (not-✓ eq)
spos-✓ _ ze eq = s-rest refl (not-✓ eq)
spos-✓ _ (su _) eq = s-rest refl (not-✓ eq)
spos-✓ _ unit eq = s-rest refl (not-✓ eq)
spos-✓ _ one eq = s-rest refl (not-✓ eq)
spos-✓ _ empty eq = s-rest refl (not-✓ eq)
spos-✓ _ (dty _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (ctor _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (mData _ _ _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (mNat _ _ _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (mEmp _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (mUnit _ _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (idt _ _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ rfl eq = s-rest refl (not-✓ eq)
spos-✓ _ (rwt _ _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (def _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (ann _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (pair _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (letp _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (unf _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (ucons _) eq = s-rest refl (not-✓ eq)
spos-✓ _ i64 eq = s-rest refl (not-✓ eq)
spos-✓ _ f32ty eq = s-rest refl (not-✓ eq)
spos-✓ _ (tensor _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (addi _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (muli _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (addt _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (toi64 _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (packi _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (word _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (f32 _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ ivl eq = s-rest refl (not-✓ eq)
spos-✓ _ i0 eq = s-rest refl (not-✓ eq)
spos-✓ _ i1 eq = s-rest refl (not-✓ eq)
spos-✓ _ (pathP _ _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (plam _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (papp _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (coe _ _ _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (hcom _ _ _ _ _ _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (trunc _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (tinc _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (tsquash _ _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (trec _ _ _ _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (quot _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (qcls _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (qeq _ _ _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (qsquash _ _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (qind _ _ _ _ _ _ _) eq = s-rest refl (not-✓ eq)
spos-✓ _ (pdiscr _ _) eq = s-rest refl (not-✓ eq)

strictPos-sound : ∀ {n} (F : Tm (suc n)) → strictPos F ≡ true → SPos zero F
strictPos-sound F eq = spos-✓ zero F eq
