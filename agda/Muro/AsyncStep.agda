------------------------------------------------------------------------
-- Declarative steps of a bounded asynchronous meeting.
--
-- `_↦_` is an inductive relation, one constructor per rule. A send
-- enqueues at the back when the outgoing queue holds fewer than `cap`
-- messages and the value is discharged. A receive dequeues a head of
-- the type, label, bit, or arm the process names. A full queue waits.
-- An empty queue waits. A head of the wrong shape is not a step.
--
-- The relation does not mention the search. `snoc` appends a message.
-- `Sendable`, `Inst`, `Prepared`, `BitOf`, `Extends`, and `Selects`
-- are the side conditions. Each is an inductive reading of the
-- operation, and a bridge later shows the checker's function agrees.
--
-- `Final` is both processes halted and both queues empty. `Reach↦`
-- is the reflexive transitive closure. `Stuck` is not final and
-- has no step.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.AsyncStep where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (_+_; _<_; _≤_; z≤n; s≤s)
  renaming (ℕ to ℕ; zero to nzero; suc to nsuc)
open import Data.Nat.Properties using (_<?_; ≤-refl; ≤-trans; m≤m+n; m≤n+m)
open import Data.Nat.Show using (show)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Data.String.Properties using (_≟_; _==_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; ≡-≟-identity)
open import Relation.Nullary.Decidable.Core
  using () renaming (yes to yes′; no to no′)

open import Muro.Session hiding (yes; no; asBit)
open import Muro.Async
open Conf

------------------------------------------------------------------------
-- What a sender may transmit. A literal is sent when it inhabits its
-- type. A variable is a value already bound. A call is sent when it
-- evaluates to such a literal.
------------------------------------------------------------------------

data Sendable : ∀ {A} → ValExpr A → Set where
  send-lit  : ∀ {A} {v : Val A} → fits v ≡ true → Sendable (lit v)
  send-var  : ∀ {A} {x : String} → Sendable (var {A} x)
  send-call : ∀ {A f as v} →
              evalExpr (call {A} f as) ≡ just v →
              fits v ≡ true →
              Sendable (call {A} f as)

------------------------------------------------------------------------
-- Length instantiation. `none` leaves the type. A binding walks the
-- type, and a nat name is replaced when the index holds it.
------------------------------------------------------------------------

data InstN : Idx → NExp → NExp → Set where
  instN-lit  : ∀ {ρ n} → InstN ρ (nlit n) (nlit n)
  instN-miss : ∀ {ρ x} → lookupIdx ρ x ≡ nothing → InstN ρ (nvar x) (nvar x)
  instN-hit  : ∀ {ρ x e} → lookupIdx ρ x ≡ just e → InstN ρ (nvar x) e

data Inst : Idx → Ty → Ty → Set
data InstF : Idx → Fields → Fields → Set
data InstT : Idx → List Ty → List Ty → Set

data Inst where
  inst-none : ∀ {A} → Inst none A A
  inst-nat  : ∀ {x i ρ} → Inst (bind x i ρ) nat nat
  inst-bit  : ∀ {x i ρ} → Inst (bind x i ρ) bit bit
  inst-unit : ∀ {x i ρ} → Inst (bind x i ρ) unit unit
  inst-pair : ∀ {x i ρ A B C D} →
              Inst (bind x i ρ) A C → Inst (bind x i ρ) B D →
              Inst (bind x i ρ) (pair A B) (pair C D)
  inst-rec  : ∀ {x i ρ fs gs} →
              InstF (bind x i ρ) fs gs →
              Inst (bind x i ρ) (rec fs) (rec gs)
  inst-vec  : ∀ {x i ρ A B e f} →
              Inst (bind x i ρ) A B → InstN (bind x i ρ) e f →
              Inst (bind x i ρ) (vec A e) (vec B f)
  inst-dat  : ∀ {x i ρ d as bs} →
              InstT (bind x i ρ) as bs →
              Inst (bind x i ρ) (dat d as) (dat d bs)

data InstF where
  instF-none  : ∀ {fs} → InstF none fs fs
  instF-no    : ∀ {x i ρ} → InstF (bind x i ρ) noFields noFields
  instF-named : ∀ {x i ρ n A B fs gs} →
                Inst (bind x i ρ) A B → InstF (bind x i ρ) fs gs →
                InstF (bind x i ρ) (named n A fs) (named n B gs)

data InstT where
  instT-none : ∀ {ts} → InstT none ts ts
  instT-nil  : ∀ {x i ρ} → InstT (bind x i ρ) [] []
  instT-cons : ∀ {x i ρ A B ts us} →
               Inst (bind x i ρ) A B → InstT (bind x i ρ) ts us →
               InstT (bind x i ρ) (A ∷ ts) (B ∷ us)

------------------------------------------------------------------------
-- The expression a queue stores. Names already bound are replaced.
-- A call that evaluates becomes that literal. The original expression
-- stays in the carrier; this is the ready copy.
------------------------------------------------------------------------

data Resolved (e : VEnv) : ∀ {A} → ValExpr A → ValExpr A → Set where
  res-lit  : ∀ {A} {v : Val A} → Resolved e (lit v) (lit v)
  res-call : ∀ {A f as} → Resolved e (call {A} f as) (call f as)
  res-miss : ∀ {A x} → lookupVEnv x e ≡ nothing →
             Resolved e (var {A} x) (var x)
  res-bad  : ∀ {A x en} → lookupVEnv x e ≡ just en →
             pickEntry {A} en ≡ nothing →
             Resolved e (var {A} x) (var x)
  res-hit  : ∀ {A x en v} → lookupVEnv x e ≡ just en →
             pickEntry {A} en ≡ just v →
             Resolved e (var {A} x) v

data Normalized : ∀ {A} → ValExpr A → ValExpr A → Set where
  norm-lit : ∀ {A} {v : Val A} → Normalized (lit v) (lit v)
  norm-var : ∀ {A x} → Normalized (var {A} x) (var x)
  norm-yes : ∀ {A f as u} → evalExpr (call {A} f as) ≡ just u →
             Normalized (call f as) (lit u)
  norm-no  : ∀ {A f as} → evalExpr (call {A} f as) ≡ nothing →
             Normalized (call {A} f as) (call f as)

data Prepared (e : VEnv) {A : Ty} (v w : ValExpr A) : Set where
  prep : ∀ {u} → Resolved e v u → Normalized u w → Prepared e v w

------------------------------------------------------------------------
-- A bit carried in a queue. A literal bit is itself. A call is the
-- bit it evaluates to. A variable is not yet a bit.
------------------------------------------------------------------------

data BitOf : Carrier → Val bit → Set where
  bit-lit  : ∀ {orig b} → BitOf (car bit orig (lit b)) b
  bit-call : ∀ {orig f as b} →
             evalExpr (call {bit} f as) ≡ just b →
             BitOf (car bit orig (call f as)) b

------------------------------------------------------------------------
-- Extending the length index. A nat payload binds its expression.
-- Every other payload drops a binding of that name and adds none.
------------------------------------------------------------------------

data Extends (x : String) : Carrier → Idx → Idx → Set where
  ext-nat  : ∀ {orig ready ρ} →
             Extends x (car nat orig ready) ρ
                     (bind x (natExp orig) (shadow x ρ))
  ext-bit  : ∀ {orig ready ρ} →
             Extends x (car bit orig ready) ρ (shadow x ρ)
  ext-unit : ∀ {orig ready ρ} →
             Extends x (car unit orig ready) ρ (shadow x ρ)
  ext-pair : ∀ {A B orig ready ρ} →
             Extends x (car (pair A B) orig ready) ρ (shadow x ρ)
  ext-rec  : ∀ {fs orig ready ρ} →
             Extends x (car (rec fs) orig ready) ρ (shadow x ρ)
  ext-vec  : ∀ {A e orig ready ρ} →
             Extends x (car (vec A e) orig ready) ρ (shadow x ρ)
  ext-dat  : ∀ {d as orig ready ρ} →
             Extends x (car (dat d as) orig ready) ρ (shadow x ρ)

------------------------------------------------------------------------
-- The arm a carried value selects. A bare arm is that process. A
-- named arm is that process after the value's fields replace its
-- binders. A product arm does the same for a pair or a record. A
-- fork arm selects an inner arm from one named field, then replaces
-- the outer fields. No size is recorded.
------------------------------------------------------------------------

data AtField (y : String) : List String → Spine → (A : Ty) → Val A → Set where
  at-here  : ∀ {x xs A sp} {v : Val A} → x ≡ y →
             AtField y (x ∷ xs) (scons A v sp) A v
  at-there : ∀ {x xs A B v w sp} → x ≢ y →
             AtField y xs sp B w →
             AtField y (x ∷ xs) (scons A v sp) B w

data NatPicks : Val nat → List PArm → ℕ → Proc → Set where
  nat-bare  : ∀ {P ps i} → NatPicks zero (bare P ∷ ps) i P
  nat-named : ∀ {c P ps i} → (c == show i) ≡ true →
              NatPicks zero (named c [] P ∷ ps) i P
  nat-suc   : ∀ {v q ps i R} → NatPicks v ps (nsuc i) R →
              NatPicks (suc v) (q ∷ ps) i R

data Picks : (A : Ty) → Val A → List PArm → Proc → Set
data Hit : PArm → String → Spine → Proc → Set
data CtorPicks : List Ctor → String → Spine → List PArm → Proc → Set
data OpensRec : ∀ {fs} → List (String × String) → Row fs → FEnv → Set

data Hit where
  hit-bare  : ∀ {P c sp} → Hit (bare P) c sp P
  hit-named : ∀ {k c xs p sp rs e} →
              (k == c) ≡ true →
              rawSpine sp ≡ just rs →
              lenEnv xs rs ≡ just e →
              Hit (named k xs p) c sp (substProc e p)
  hit-fork  : ∀ {k c xs y qs sp rs e A v R} →
              (k == c) ≡ true →
              rawSpine sp ≡ just rs →
              lenEnv xs rs ≡ just e →
              AtField y xs sp A v →
              Picks A v qs R →
              Hit (fork k xs y qs) c sp (substProc e R)

data CtorPicks where
  cp-here  : ∀ {n fs cs c sp a ps R} →
             (c == n) ≡ true → Hit a c sp R →
             CtorPicks (ctor n fs ∷ cs) c sp (a ∷ ps) R
  cp-there : ∀ {n fs cs c sp a ps R} →
             (c == n) ≡ false → CtorPicks cs c sp ps R →
             CtorPicks (ctor n fs ∷ cs) c sp (a ∷ ps) R

data OpensRec where
  op-nil  : OpensRec [] noRow []
  op-cell : ∀ {n m b A fs v row bs e r} →
            n ≡ m →
            rawOf v ≡ just r →
            OpensRec {fs} bs row e →
            OpensRec ((n , b) ∷ bs) (cell {n = m} {A} {fs} v row)
                     (e ++ ((b , r) ∷ []))

data Picks where
  picks-b0-bare  : ∀ {P q} → Picks bit b0 (bare P ∷ q ∷ []) P
  picks-b0-named : ∀ {k P q} → Picks bit b0 (named k [] P ∷ q ∷ []) P
  picks-b1-bare  : ∀ {a P} → Picks bit b1 (a ∷ bare P ∷ []) P
  picks-b1-named : ∀ {a k P} → Picks bit b1 (a ∷ named k [] P ∷ []) P
  picks-nat      : ∀ {v ps R} → NatPicks v ps nzero R → Picks nat v ps R
  picks-dat      : ∀ {d as c sp ps R} →
                   CtorPicks (ctorsOf d) c sp ps R →
                   Picks (dat d as) (con c sp) ps R
  picks-pair     : ∀ {A B x y a b ra rb e P} →
                   rawOf a ≡ just ra → rawOf b ≡ just rb →
                   lenEnv (x ∷ y ∷ []) (ra ∷ rb ∷ []) ≡ just e →
                   Picks (pair A B) (tup a b) (prod (pPair x y) P ∷ [])
                         (substProc e P)
  picks-rec      : ∀ {fs bs row e P} →
                   OpensRec {fs} bs row e →
                   Picks (rec fs) (rec row) (prod (pRec bs) P ∷ [])
                         (substProc e P)

-- The ready expression is the copy the queue matches on. A literal
-- is known. A call is known when evaluation returns a value.
data Known : ∀ {A} → ValExpr A → Val A → Set where
  kn-lit  : ∀ {A} {v : Val A} → Known (lit v) v
  kn-call : ∀ {A f as v} → evalExpr (call {A} f as) ≡ just v →
            Known (call f as) v

data Selects : Carrier → List PArm → Proc → Set where
  selects : ∀ {A orig ready u ps R} →
            Known {A} ready u → Picks A u ps R →
            Selects (car A orig ready) ps R

------------------------------------------------------------------------
-- Next configurations. `enqL` and `enqR` append with `snoc`. `deqL`
-- and `deqR` drop the head, cons the ready value under the received
-- name, and take the length index the `Extends` premise names.
-- `bindV` is that cons: `(x , evar A ready) ∷ env`. It does not
-- choose a branch.
------------------------------------------------------------------------

enqL : (c : Conf) (P : Proc) (m : Msg) → Conf
enqL c P m = record c { lp = P ; l2r = snoc (l2r c) m }

enqR : (c : Conf) (P : Proc) (m : Msg) → Conf
enqR c P m = record c { rp = P ; r2l = snoc (r2l c) m }

-- `bindV` conses the carrier's ready expression. `extCar` is the
-- checker's length update. The rule names that update with `Extends`
-- and stores it in `σ′`. These two are the checker's image of `enq`
-- and `recv`, used only when a proof meets the search.
afterPutL : (c : Conf) {A : Ty} (v : ValExpr A) (P : Proc) → Conf
afterPutL c v P = enqL c P (mkPayL c v)

afterPutR : (c : Conf) {A : Ty} (v : ValExpr A) (P : Proc) → Conf
afterPutR c v P = enqR c P (mkPayR c v)

afterLabL : (c : Conf) (b : Bool) (P : Proc) → Conf
afterLabL c b P = enqL c P (lab b)

afterLabR : (c : Conf) (b : Bool) (P : Proc) → Conf
afterLabR c b P = enqR c P (lab b)

deqL : (c : Conf) (x : String) (P : Proc) (rest : List Msg)
        (ca : Carrier) (σ′ : Idx) → Conf
deqL c x P rest ca σ′ =
  record c { lp = P ; r2l = rest ; lv = bindV x ca (lv c) ; σ = σ′ }

deqR : (c : Conf) (x : String) (P : Proc) (rest : List Msg)
        (ca : Carrier) (τ′ : Idx) → Conf
deqR c x P rest ca τ′ =
  record c { rp = P ; l2r = rest ; rv = bindV x ca (rv c) ; τ = τ′ }

afterGetL : (c : Conf) (x : String) (P : Proc) (rest : List Msg) (ca : Carrier) → Conf
afterGetL c x P rest ca = deqL c x P rest ca (extCar x ca (σ c))

afterGetR : (c : Conf) (x : String) (P : Proc) (rest : List Msg) (ca : Carrier) → Conf
afterGetR c x P rest ca = deqR c x P rest ca (extCar x ca (τ c))

afterCovL : (c : Conf) (P : Proc) (rest : List Msg) → Conf
afterCovL c P rest = record c { lp = P ; r2l = rest }

afterCovR : (c : Conf) (P : Proc) (rest : List Msg) → Conf
afterCovR c P rest = record c { rp = P ; l2r = rest }

------------------------------------------------------------------------
-- The step relation. `takePay`, `mkPayL`, `mkPayR`, `sent`, `applyTy`,
-- `asBit`, `extCar`, and `armOfCar` are not premises. A rule names a
-- queue operation (`snoc`, the tail `rest`, `bindV`) or a relation
-- bridged below.
------------------------------------------------------------------------

data _↦_ : Conf → Conf → Set where
  -- `snoc` appends one message. `Sendable` meets `sent` by
  -- `send-sound` and `send-complete`. `Inst` meets `applyTy` by
  -- `inst-sound` and `inst-complete`. `Prepared` meets `prepare` by
  -- `prepared-sound` and `prepared-complete`.
  put-l : ∀ {c A} {v : ValExpr A} {P B w} →
          lp c ≡ put A v P →
          length (l2r c) < cap c →
          Sendable v →
          Inst (σ c) A B →
          Prepared (lv c) v w →
          c ↦ enqL c P (pay B (car A v w))
  put-r : ∀ {c A} {v : ValExpr A} {P B w} →
          rp c ≡ put A v P →
          length (r2l c) < cap c →
          Sendable v →
          Inst (τ c) A B →
          Prepared (rv c) v w →
          c ↦ enqR c P (pay B (car A v w))

  -- The label is the Boolean the choice wrote. `snoc` appends it.
  pick0-l : ∀ {c P} →
            lp c ≡ pick0 P →
            length (l2r c) < cap c →
            c ↦ afterLabL c false P
  pick1-l : ∀ {c P} →
            lp c ≡ pick1 P →
            length (l2r c) < cap c →
            c ↦ afterLabL c true P
  pick0-r : ∀ {c P} →
            rp c ≡ pick0 P →
            length (r2l c) < cap c →
            c ↦ afterLabR c false P
  pick1-r : ∀ {c P} →
            rp c ≡ pick1 P →
            length (r2l c) < cap c →
            c ↦ afterLabR c true P

  -- `rest` is the tail of the queue. `bindV`, inside `deqL` and
  -- `deqR`, is the cons `(x , evar A ready) ∷ env`. `Inst` meets
  -- `applyTy` by `inst-sound` and `inst-complete`. `Extends` meets
  -- `extCar` by `extends-sound` and `extends-complete`.
  get-l : ∀ {c A x P rest ca B σ′} →
          lp c ≡ get A x P →
          r2l c ≡ pay B ca ∷ rest →
          Inst (σ c) A B →
          Extends x ca (σ c) σ′ →
          c ↦ deqL c x P rest ca σ′
  get-r : ∀ {c A x P rest ca B τ′} →
          rp c ≡ get A x P →
          l2r c ≡ pay B ca ∷ rest →
          Inst (τ c) A B →
          Extends x ca (τ c) τ′ →
          c ↦ deqR c x P rest ca τ′

  -- `rest` is the queue without the label head.
  cover0-l : ∀ {c P Q rest} →
             lp c ≡ cover P Q →
             r2l c ≡ lab false ∷ rest →
             c ↦ afterCovL c P rest
  cover1-l : ∀ {c P Q rest} →
             lp c ≡ cover P Q →
             r2l c ≡ lab true ∷ rest →
             c ↦ afterCovL c Q rest
  cover0-r : ∀ {c P Q rest} →
             rp c ≡ cover P Q →
             l2r c ≡ lab false ∷ rest →
             c ↦ afterCovR c P rest
  cover1-r : ∀ {c P Q rest} →
             rp c ≡ cover P Q →
             l2r c ≡ lab true ∷ rest →
             c ↦ afterCovR c Q rest

  -- `BitOf` meets `asBit` by `bit-sound` and `bit-complete`.
  -- `Extends` meets `extCar` by `extends-sound` and
  -- `extends-complete`. `rest` and `bindV` are the projections in `get`.
  iget0-l : ∀ {c x P Q rest ca σ′} →
            lp c ≡ iget x P Q →
            r2l c ≡ pay bit ca ∷ rest →
            BitOf ca b0 →
            Extends x ca (σ c) σ′ →
            c ↦ deqL c x P rest ca σ′
  iget1-l : ∀ {c x P Q rest ca σ′} →
            lp c ≡ iget x P Q →
            r2l c ≡ pay bit ca ∷ rest →
            BitOf ca b1 →
            Extends x ca (σ c) σ′ →
            c ↦ deqL c x Q rest ca σ′
  iget0-r : ∀ {c x P Q rest ca τ′} →
            rp c ≡ iget x P Q →
            l2r c ≡ pay bit ca ∷ rest →
            BitOf ca b0 →
            Extends x ca (τ c) τ′ →
            c ↦ deqR c x P rest ca τ′
  iget1-r : ∀ {c x P Q rest ca τ′} →
            rp c ≡ iget x P Q →
            l2r c ≡ pay bit ca ∷ rest →
            BitOf ca b1 →
            Extends x ca (τ c) τ′ →
            c ↦ deqR c x Q rest ca τ′

  -- `Selects` meets `armOfCar` by `selects-sound` and
  -- `selects-complete`. `Inst` and `Extends` are the bridges from
  -- `get`. `rawOf`, `rawSpine`, `lenEnv`, and `substProc` replace
  -- fields inside `Selects`.
  mget-l : ∀ {c A x ps R rest ca B σ′} →
           lp c ≡ mget A x ps →
           r2l c ≡ pay B ca ∷ rest →
           Inst (σ c) A B →
           Selects ca ps R →
           Extends x ca (σ c) σ′ →
           c ↦ deqL c x R rest ca σ′
  mget-r : ∀ {c A x ps R rest ca B τ′} →
           rp c ≡ mget A x ps →
           l2r c ≡ pay B ca ∷ rest →
           Inst (τ c) A B →
           Selects ca ps R →
           Extends x ca (τ c) τ′ →
           c ↦ deqR c x R rest ca τ′

data Final (c : Conf) : Set where
  mkFinal : l2r c ≡ [] → r2l c ≡ [] →
            halt (lp c) ≡ true → halt (rp c) ≡ true →
            Final c

data Reach↦ (c : Conf) : Conf → Set where
  ρhere : Reach↦ c c
  ρthere : ∀ {e d} → c ↦ e → Reach↦ e d → Reach↦ c d

Stuck : Conf → Set
Stuck c = ¬ Final c × (∀ d → ¬ (c ↦ d))

------------------------------------------------------------------------
-- Adequacy. From here the search's functions are named.
------------------------------------------------------------------------

ty-diag : ∀ {A} → ty≟ A A ≡ yes′ refl
ty-diag {A} = ≡-≟-identity ty≟ refl

just-inj′ : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
just-inj′ refl = refl

actTarget : ∀ {c} → Act c → Maybe Conf
actTarget (does d _) = just d
actTarget waits = nothing
actTarget (bads _) = nothing

does-tgt : ∀ {c d lt e lt′} → does {c} d lt ≡ does e lt′ → d ≡ e
does-tgt eq = just-inj′ (cong actTarget eq)

waits≢does : ∀ {c d lt} → waits {c} ≡ does d lt → ⊥
waits≢does ()

does≢waits : ∀ {c d lt} → does {c} d lt ≡ waits → ⊥
does≢waits ()

bads≢does : ∀ {c m d lt} → bads {c} m ≡ does d lt → ⊥
bads≢does ()

does≢bads : ∀ {c d lt m} → does {c} d lt ≡ bads m → ⊥
does≢bads ()

waits≢bads : ∀ {c m} → waits {c} ≡ bads m → ⊥
waits≢bads ()

bads≢waits : ∀ {c m} → bads {c} m ≡ waits → ⊥
bads≢waits ()

tpay-ca : TakePay → Maybe Carrier
tpay-ca (tpay ca) = just ca
tpay-ca tbad = nothing

tpay-inj : ∀ {ca cb} → tpay ca ≡ tpay cb → ca ≡ cb
tpay-inj eq = just-inj′ (cong tpay-ca eq)

tbad≢tpay : ∀ {ca} → tbad ≡ tpay ca → ⊥
tbad≢tpay ()

-- A `tpay` head is a payload of the receiver's wire type.
pay-from : ∀ ρ A m ca → takePay ρ A m ≡ tpay ca → m ≡ pay (applyTy ρ A) ca
pay-from ρ A (lab _) ca ()
pay-from ρ A (pay w ca0) ca eq with ty≟ (applyTy ρ A) w
... | no′ _ = ⊥-elim (tbad≢tpay eq)
... | yes′ p rewrite p | tpay-inj eq = refl

-- A payload that is not a bit, or whose carrier is not a bit, is `bbad`.
-- The lemma does its own `with`, so a caller that has already inspected
-- `ty≟` can still use the equality.
takeBit-no : ∀ {w ca} {n : ¬ (w ≡ bit)} →
             ty≟ w bit ≡ no′ n → takeBit (pay w ca) ≡ bbad
takeBit-no {w} {ca} {n} p with ty≟ w bit
... | no′ _ = refl
... | yes′ y = ⊥-elim (bit-yes p)
  where
  bit-yes : yes′ y ≡ no′ n → ⊥
  bit-yes ()

takeBit-none : ∀ {w ca} {y : w ≡ bit} →
               ty≟ w bit ≡ yes′ y → asBit ca ≡ nothing →
               takeBit (pay w ca) ≡ bbad
takeBit-none {w} {ca} {y} p ab with ty≟ w bit
... | no′ n = ⊥-elim (bit-no p)
  where
  bit-no : no′ n ≡ yes′ y → ⊥
  bit-no ()
... | yes′ _ with asBit ca
... | nothing = refl
... | just b = ⊥-elim (bit-just ab)
  where
  bit-just : just b ≡ nothing → ⊥
  bit-just ()

takeArm-no : ∀ {ρ A w ca ps} {n : ¬ (applyTy ρ A ≡ w)} →
             ty≟ (applyTy ρ A) w ≡ no′ n →
             takeArm ρ A ps (pay w ca) ≡ abad
takeArm-no {ρ} {A} {w} {ca} {ps} {n} p with ty≟ (applyTy ρ A) w
... | no′ _ = refl
... | yes′ y = ⊥-elim (arm-yes p)
  where
  arm-yes : yes′ y ≡ no′ n → ⊥
  arm-yes ()

takeArm-none : ∀ {ρ A w ca ps} {y : applyTy ρ A ≡ w} →
               ty≟ (applyTy ρ A) w ≡ yes′ y →
               armOfCar ca ps ≡ nothing →
               takeArm ρ A ps (pay w ca) ≡ abad
takeArm-none {ρ} {A} {w} {ca} {ps} {y} p ab with ty≟ (applyTy ρ A) w
... | no′ n = ⊥-elim (arm-no p)
  where
  arm-no : no′ n ≡ yes′ y → ⊥
  arm-no ()
... | yes′ _ with armOfCar ca ps
... | nothing = refl
... | just pr = ⊥-elim (arm-just ab)
  where
  arm-just : just pr ≡ nothing → ⊥
  arm-just ()

------------------------------------------------------------------------
-- Each rule is the `does` the search returns for that process.
------------------------------------------------------------------------

reactL-put : ∀ {c A} {v : ValExpr A} {P}
             (eq : lp c ≡ put A v P)
             (room : length (l2r c) < cap c)
             (sv : sent v ≡ true) →
             Σ (measure (afterPutL c v P) < measure c)
               (λ lt → reactL c ≡ does (afterPutL c v P) lt)
reactL-put {c} {A} {v} {P} eq room sv = onProc eq
  where
  Goal : Set
  Goal = Σ (measure (afterPutL c v P) < measure c)
           (λ lt → reactL c ≡ does (afterPutL c v P) lt)
  onProc : lp c ≡ put A v P → Goal
  onProc refl with length (l2r c) <? cap c
  ... | no′ ¬r = ⊥-elim (¬r room)
  ... | yes′ _ with sent? v
  ... | no′ ¬s = ⊥-elim (¬s sv)
  ... | yes′ _ = _ , refl

reactR-put : ∀ {c A} {v : ValExpr A} {P}
             (eq : rp c ≡ put A v P)
             (room : length (r2l c) < cap c)
             (sv : sent v ≡ true) →
             Σ (measure (afterPutR c v P) < measure c)
               (λ lt → reactR c ≡ does (afterPutR c v P) lt)
reactR-put {c} {A} {v} {P} eq room sv = onProc eq
  where
  Goal : Set
  Goal = Σ (measure (afterPutR c v P) < measure c)
           (λ lt → reactR c ≡ does (afterPutR c v P) lt)
  onProc : rp c ≡ put A v P → Goal
  onProc refl with length (r2l c) <? cap c
  ... | no′ ¬r = ⊥-elim (¬r room)
  ... | yes′ _ with sent? v
  ... | no′ ¬s = ⊥-elim (¬s sv)
  ... | yes′ _ = _ , refl

reactL-pick0 : ∀ {c P} (eq : lp c ≡ pick0 P) (room : length (l2r c) < cap c) →
               Σ (measure (afterLabL c false P) < measure c)
                 (λ lt → reactL c ≡ does (afterLabL c false P) lt)
reactL-pick0 {c} {P} eq room = onProc eq
  where
  Goal : Set
  Goal = Σ (measure (afterLabL c false P) < measure c)
           (λ lt → reactL c ≡ does (afterLabL c false P) lt)
  onProc : lp c ≡ pick0 P → Goal
  onProc refl with length (l2r c) <? cap c
  ... | yes′ _ = _ , refl
  ... | no′ ¬r = ⊥-elim (¬r room)

reactL-pick1 : ∀ {c P} (eq : lp c ≡ pick1 P) (room : length (l2r c) < cap c) →
               Σ (measure (afterLabL c true P) < measure c)
                 (λ lt → reactL c ≡ does (afterLabL c true P) lt)
reactL-pick1 {c} {P} eq room = onProc eq
  where
  Goal : Set
  Goal = Σ (measure (afterLabL c true P) < measure c)
           (λ lt → reactL c ≡ does (afterLabL c true P) lt)
  onProc : lp c ≡ pick1 P → Goal
  onProc refl with length (l2r c) <? cap c
  ... | yes′ _ = _ , refl
  ... | no′ ¬r = ⊥-elim (¬r room)

reactR-pick0 : ∀ {c P} (eq : rp c ≡ pick0 P) (room : length (r2l c) < cap c) →
               Σ (measure (afterLabR c false P) < measure c)
                 (λ lt → reactR c ≡ does (afterLabR c false P) lt)
reactR-pick0 {c} {P} eq room = onProc eq
  where
  Goal : Set
  Goal = Σ (measure (afterLabR c false P) < measure c)
           (λ lt → reactR c ≡ does (afterLabR c false P) lt)
  onProc : rp c ≡ pick0 P → Goal
  onProc refl with length (r2l c) <? cap c
  ... | yes′ _ = _ , refl
  ... | no′ ¬r = ⊥-elim (¬r room)

reactR-pick1 : ∀ {c P} (eq : rp c ≡ pick1 P) (room : length (r2l c) < cap c) →
               Σ (measure (afterLabR c true P) < measure c)
                 (λ lt → reactR c ≡ does (afterLabR c true P) lt)
reactR-pick1 {c} {P} eq room = onProc eq
  where
  Goal : Set
  Goal = Σ (measure (afterLabR c true P) < measure c)
           (λ lt → reactR c ≡ does (afterLabR c true P) lt)
  onProc : rp c ≡ pick1 P → Goal
  onProc refl with length (r2l c) <? cap c
  ... | yes′ _ = _ , refl
  ... | no′ ¬r = ⊥-elim (¬r room)

reactL-get : ∀ {c A x P rest ca}
             (eq : lp c ≡ get A x P)
             (q : r2l c ≡ pay (applyTy (σ c) A) ca ∷ rest) →
             Σ (measure (afterGetL c x P rest ca) < measure c)
               (λ lt → reactL c ≡ does (afterGetL c x P rest ca) lt)
reactL-get {c} {A} {x} {P} {rest} {ca} eq q = onProc eq
  where
  Goal : Set
  Goal = Σ (measure (afterGetL c x P rest ca) < measure c)
           (λ lt → reactL c ≡ does (afterGetL c x P rest ca) lt)
  onProc : lp c ≡ get A x P → Goal
  onProc refl = onQueue q
    where
    onQueue : r2l c ≡ pay (applyTy (σ c) A) ca ∷ rest → Goal
    onQueue refl rewrite ty-diag {applyTy (σ c) A} = _ , refl

reactR-get : ∀ {c A x P rest ca}
             (eq : rp c ≡ get A x P)
             (q : l2r c ≡ pay (applyTy (τ c) A) ca ∷ rest) →
             Σ (measure (afterGetR c x P rest ca) < measure c)
               (λ lt → reactR c ≡ does (afterGetR c x P rest ca) lt)
reactR-get {c} {A} {x} {P} {rest} {ca} eq q = onProc eq
  where
  Goal : Set
  Goal = Σ (measure (afterGetR c x P rest ca) < measure c)
           (λ lt → reactR c ≡ does (afterGetR c x P rest ca) lt)
  onProc : rp c ≡ get A x P → Goal
  onProc refl = onQueue q
    where
    onQueue : l2r c ≡ pay (applyTy (τ c) A) ca ∷ rest → Goal
    onQueue refl rewrite ty-diag {applyTy (τ c) A} = _ , refl

reactL-cov0 : ∀ {c P Q rest} (eq : lp c ≡ cover P Q) (q : r2l c ≡ lab false ∷ rest) →
              Σ (measure (afterCovL c P rest) < measure c)
                (λ lt → reactL c ≡ does (afterCovL c P rest) lt)
reactL-cov0 {c} {P} {Q} {rest} eq q = onProc eq
  where
  Goal : Set
  Goal = Σ (measure (afterCovL c P rest) < measure c)
           (λ lt → reactL c ≡ does (afterCovL c P rest) lt)
  onProc : lp c ≡ cover P Q → Goal
  onProc refl = onQueue q
    where
    onQueue : r2l c ≡ lab false ∷ rest → Goal
    onQueue refl = _ , refl

reactL-cov1 : ∀ {c P Q rest} (eq : lp c ≡ cover P Q) (q : r2l c ≡ lab true ∷ rest) →
              Σ (measure (afterCovL c Q rest) < measure c)
                (λ lt → reactL c ≡ does (afterCovL c Q rest) lt)
reactL-cov1 {c} {P} {Q} {rest} eq q = onProc eq
  where
  Goal : Set
  Goal = Σ (measure (afterCovL c Q rest) < measure c)
           (λ lt → reactL c ≡ does (afterCovL c Q rest) lt)
  onProc : lp c ≡ cover P Q → Goal
  onProc refl = onQueue q
    where
    onQueue : r2l c ≡ lab true ∷ rest → Goal
    onQueue refl = _ , refl

reactR-cov0 : ∀ {c P Q rest} (eq : rp c ≡ cover P Q) (q : l2r c ≡ lab false ∷ rest) →
              Σ (measure (afterCovR c P rest) < measure c)
                (λ lt → reactR c ≡ does (afterCovR c P rest) lt)
reactR-cov0 {c} {P} {Q} {rest} eq q = onProc eq
  where
  Goal : Set
  Goal = Σ (measure (afterCovR c P rest) < measure c)
           (λ lt → reactR c ≡ does (afterCovR c P rest) lt)
  onProc : rp c ≡ cover P Q → Goal
  onProc refl = onQueue q
    where
    onQueue : l2r c ≡ lab false ∷ rest → Goal
    onQueue refl = _ , refl

reactR-cov1 : ∀ {c P Q rest} (eq : rp c ≡ cover P Q) (q : l2r c ≡ lab true ∷ rest) →
              Σ (measure (afterCovR c Q rest) < measure c)
                (λ lt → reactR c ≡ does (afterCovR c Q rest) lt)
reactR-cov1 {c} {P} {Q} {rest} eq q = onProc eq
  where
  Goal : Set
  Goal = Σ (measure (afterCovR c Q rest) < measure c)
           (λ lt → reactR c ≡ does (afterCovR c Q rest) lt)
  onProc : rp c ≡ cover P Q → Goal
  onProc refl = onQueue q
    where
    onQueue : l2r c ≡ lab true ∷ rest → Goal
    onQueue refl = _ , refl

reactL-ig0 : ∀ {c x P Q rest ca}
             (eq : lp c ≡ iget x P Q)
             (q : r2l c ≡ pay bit ca ∷ rest)
             (b : asBit ca ≡ just b0) →
             Σ (measure (afterGetL c x P rest ca) < measure c)
               (λ lt → reactL c ≡ does (afterGetL c x P rest ca) lt)
reactL-ig0 {c} {x} {P} {Q} {rest} {ca} eq q b = onProc eq
  where
  Goal : Set
  Goal = Σ (measure (afterGetL c x P rest ca) < measure c)
           (λ lt → reactL c ≡ does (afterGetL c x P rest ca) lt)
  onProc : lp c ≡ iget x P Q → Goal
  onProc refl = onQueue q
    where
    onQueue : r2l c ≡ pay bit ca ∷ rest → Goal
    onQueue refl rewrite b = _ , refl

reactL-ig1 : ∀ {c x P Q rest ca}
             (eq : lp c ≡ iget x P Q)
             (q : r2l c ≡ pay bit ca ∷ rest)
             (b : asBit ca ≡ just b1) →
             Σ (measure (afterGetL c x Q rest ca) < measure c)
               (λ lt → reactL c ≡ does (afterGetL c x Q rest ca) lt)
reactL-ig1 {c} {x} {P} {Q} {rest} {ca} eq q b = onProc eq
  where
  Goal : Set
  Goal = Σ (measure (afterGetL c x Q rest ca) < measure c)
           (λ lt → reactL c ≡ does (afterGetL c x Q rest ca) lt)
  onProc : lp c ≡ iget x P Q → Goal
  onProc refl = onQueue q
    where
    onQueue : r2l c ≡ pay bit ca ∷ rest → Goal
    onQueue refl rewrite b = _ , refl

reactR-ig0 : ∀ {c x P Q rest ca}
             (eq : rp c ≡ iget x P Q)
             (q : l2r c ≡ pay bit ca ∷ rest)
             (b : asBit ca ≡ just b0) →
             Σ (measure (afterGetR c x P rest ca) < measure c)
               (λ lt → reactR c ≡ does (afterGetR c x P rest ca) lt)
reactR-ig0 {c} {x} {P} {Q} {rest} {ca} eq q b = onProc eq
  where
  Goal : Set
  Goal = Σ (measure (afterGetR c x P rest ca) < measure c)
           (λ lt → reactR c ≡ does (afterGetR c x P rest ca) lt)
  onProc : rp c ≡ iget x P Q → Goal
  onProc refl = onQueue q
    where
    onQueue : l2r c ≡ pay bit ca ∷ rest → Goal
    onQueue refl rewrite b = _ , refl

reactR-ig1 : ∀ {c x P Q rest ca}
             (eq : rp c ≡ iget x P Q)
             (q : l2r c ≡ pay bit ca ∷ rest)
             (b : asBit ca ≡ just b1) →
             Σ (measure (afterGetR c x Q rest ca) < measure c)
               (λ lt → reactR c ≡ does (afterGetR c x Q rest ca) lt)
reactR-ig1 {c} {x} {P} {Q} {rest} {ca} eq q b = onProc eq
  where
  Goal : Set
  Goal = Σ (measure (afterGetR c x Q rest ca) < measure c)
           (λ lt → reactR c ≡ does (afterGetR c x Q rest ca) lt)
  onProc : rp c ≡ iget x P Q → Goal
  onProc refl = onQueue q
    where
    onQueue : l2r c ≡ pay bit ca ∷ rest → Goal
    onQueue refl rewrite b = _ , refl

reactL-mg : ∀ {c A x ps R rest ca le}
            (eq : lp c ≡ mget A x ps)
            (q : r2l c ≡ pay (applyTy (σ c) A) ca ∷ rest)
            (sel : armOfCar ca ps ≡ just (R , le)) →
            Σ (measure (afterGetL c x R rest ca) < measure c)
              (λ lt → reactL c ≡ does (afterGetL c x R rest ca) lt)
reactL-mg {c} {A} {x} {ps} {R} {rest} {ca} {le} eq q sel = onProc eq
  where
  Goal : Set
  Goal = Σ (measure (afterGetL c x R rest ca) < measure c)
           (λ lt → reactL c ≡ does (afterGetL c x R rest ca) lt)
  onProc : lp c ≡ mget A x ps → Goal
  onProc refl = onQueue q
    where
    onQueue : r2l c ≡ pay (applyTy (σ c) A) ca ∷ rest → Goal
    onQueue refl = onArm sel
      where
      onArm : armOfCar ca ps ≡ just (R , le) → Goal
      onArm eqa rewrite ty-diag {applyTy (σ c) A} | eqa = _ , refl

reactR-mg : ∀ {c A x ps R rest ca le}
            (eq : rp c ≡ mget A x ps)
            (q : l2r c ≡ pay (applyTy (τ c) A) ca ∷ rest)
            (sel : armOfCar ca ps ≡ just (R , le)) →
            Σ (measure (afterGetR c x R rest ca) < measure c)
              (λ lt → reactR c ≡ does (afterGetR c x R rest ca) lt)
reactR-mg {c} {A} {x} {ps} {R} {rest} {ca} {le} eq q sel = onProc eq
  where
  Goal : Set
  Goal = Σ (measure (afterGetR c x R rest ca) < measure c)
           (λ lt → reactR c ≡ does (afterGetR c x R rest ca) lt)
  onProc : rp c ≡ mget A x ps → Goal
  onProc refl = onQueue q
    where
    onQueue : l2r c ≡ pay (applyTy (τ c) A) ca ∷ rest → Goal
    onQueue refl = onArm sel
      where
      onArm : armOfCar ca ps ≡ just (R , le) → Goal
      onArm eqa rewrite ty-diag {applyTy (τ c) A} | eqa = _ , refl

------------------------------------------------------------------------
-- Bridges. Each side condition is defined above. These lemmas show
-- the checker's function agrees with it, in both directions. They are
-- the only appeals to `sent`, `applyTy`, `prepare`, `asBit`, `extCar`,
-- and `armOfCar` from a rule's premises. `takePay` is not a premise
-- of any rule.
------------------------------------------------------------------------

nothing≢just : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
nothing≢just ()

procEq : ∀ {B : Proc → Set} {R : Proc} {le : B R} {R0 : Proc} {b : B R0} →
        just (R0 , b) ≡ just (R , le) → R0 ≡ R
procEq refl = refl

------------------------------------------------------------------------
-- `sent v ≡ true` if and only if `Sendable v`.
------------------------------------------------------------------------

send-sound : ∀ {A} {v : ValExpr A} → sent v ≡ true → Sendable v
send-sound {v = lit u} eq = send-lit eq
send-sound {v = var _} _ = send-var
send-sound {A = A} {v = call f as} eq with evalExpr (call {A} f as) in ev
... | nothing = ⊥-elim (false≢true eq)
... | just u = send-call ev eq

send-complete : ∀ {A} {v : ValExpr A} → Sendable v → sent v ≡ true
send-complete (send-lit eq) = eq
send-complete send-var = refl
send-complete (send-call ev fit) =
  subst (λ m → sentOf m ≡ true) (sym ev) fit

------------------------------------------------------------------------
-- `Inst ρ A B` if and only if `B` is `applyTy ρ A`.
------------------------------------------------------------------------

instN-sound : (ρ : Idx) (e : NExp) → InstN ρ e (applyNExp ρ e)
instN-sound _ (nlit _) = instN-lit
instN-sound ρ (nvar x) with lookupIdx ρ x in lk
... | nothing = instN-miss lk
... | just e = instN-hit lk

mutual
  inst-sound : (ρ : Idx) (A : Ty) → Inst ρ A (applyTy ρ A)
  instF-sound : (ρ : Idx) (fs : Fields) → InstF ρ fs (applyFields ρ fs)
  instT-sound : (ρ : Idx) (ts : List Ty) → InstT ρ ts (applyTys ρ ts)

  inst-sound none _ = inst-none
  inst-sound (bind _ _ _) nat = inst-nat
  inst-sound (bind _ _ _) bit = inst-bit
  inst-sound (bind _ _ _) unit = inst-unit
  inst-sound ρ@(bind _ _ _) (pair A B) =
    inst-pair (inst-sound ρ A) (inst-sound ρ B)
  inst-sound ρ@(bind _ _ _) (rec fs) = inst-rec (instF-sound ρ fs)
  inst-sound ρ@(bind _ _ _) (vec A e) =
    inst-vec (inst-sound ρ A) (instN-sound ρ e)
  inst-sound ρ@(bind _ _ _) (dat _ as) = inst-dat (instT-sound ρ as)

  instF-sound none _ = instF-none
  instF-sound (bind _ _ _) noFields = instF-no
  instF-sound ρ@(bind _ _ _) (named _ A fs) =
    instF-named (inst-sound ρ A) (instF-sound ρ fs)

  instT-sound none _ = instT-none
  instT-sound (bind _ _ _) [] = instT-nil
  instT-sound ρ@(bind _ _ _) (A ∷ ts) =
    instT-cons (inst-sound ρ A) (instT-sound ρ ts)

instN-complete : ∀ {ρ e f} → InstN ρ e f → f ≡ applyNExp ρ e
instN-complete instN-lit = refl
instN-complete (instN-miss lk) rewrite lk = refl
instN-complete (instN-hit lk) rewrite lk = refl

mutual
  inst-complete : ∀ {ρ A B} → Inst ρ A B → B ≡ applyTy ρ A
  instF-complete : ∀ {ρ fs gs} → InstF ρ fs gs → gs ≡ applyFields ρ fs
  instT-complete : ∀ {ρ ts us} → InstT ρ ts us → us ≡ applyTys ρ ts

  inst-complete inst-none = refl
  inst-complete inst-nat = refl
  inst-complete inst-bit = refl
  inst-complete inst-unit = refl
  inst-complete (inst-pair p q) rewrite inst-complete p | inst-complete q = refl
  inst-complete (inst-rec f) rewrite instF-complete f = refl
  inst-complete (inst-vec p n) rewrite inst-complete p | instN-complete n = refl
  inst-complete (inst-dat t) rewrite instT-complete t = refl

  instF-complete instF-none = refl
  instF-complete instF-no = refl
  instF-complete (instF-named p f) rewrite inst-complete p | instF-complete f = refl

  instT-complete instT-none = refl
  instT-complete instT-nil = refl
  instT-complete (instT-cons p t) rewrite inst-complete p | instT-complete t = refl

------------------------------------------------------------------------
-- `Prepared e v w` if and only if `w` is `prepare e v`.
------------------------------------------------------------------------

res-sound : (e : VEnv) {A : Ty} (v : ValExpr A) → Resolved e v (resolveV e v)
res-sound _ (lit _) = res-lit
res-sound _ (call _ _) = res-call
res-sound e (var {A} x) with lookupVEnv x e in lk
... | nothing = res-miss lk
... | just en with pickEntry {A} en in pe
... | nothing = res-bad lk pe
... | just v = res-hit lk pe

res-complete : ∀ {e A v u} → Resolved e {A} v u → u ≡ resolveV e v
res-complete res-lit = refl
res-complete res-call = refl
res-complete (res-miss lk) rewrite lk = refl
res-complete (res-bad lk pe) rewrite lk | pe = refl
res-complete (res-hit lk pe) rewrite lk | pe = refl

norm-sound : ∀ {A} (v : ValExpr A) → Normalized v (normV v)
norm-sound (lit _) = norm-lit
norm-sound (var _) = norm-var
norm-sound (call {A} f as) with evalExpr (call {A} f as) in ev
... | just _ = norm-yes ev
... | nothing = norm-no ev

norm-complete : ∀ {A v w} → Normalized {A} v w → w ≡ normV v
norm-complete norm-lit = refl
norm-complete norm-var = refl
norm-complete (norm-yes ev) rewrite ev = refl
norm-complete (norm-no ev) rewrite ev = refl

prepared-sound : (e : VEnv) {A : Ty} (v : ValExpr A) → Prepared e v (prepare e v)
prepared-sound e v = prep (res-sound e v) (norm-sound (resolveV e v))

prepared-complete : ∀ {e A v w} → Prepared e {A} v w → w ≡ prepare e v
prepared-complete (prep r n) = trans (norm-complete n) (cong normV (res-complete r))

------------------------------------------------------------------------
-- `BitOf ca b` if and only if `asBit ca ≡ just b`.
------------------------------------------------------------------------

bit-sound : ∀ {ca b} → asBit ca ≡ just b → BitOf ca b
bit-sound {car bit orig (lit b')} eq =
  subst (λ z → BitOf (car bit orig (lit b')) z) (just-inj′ eq) bit-lit
bit-sound {car bit _ (var _)} eq = ⊥-elim (nothing≢just eq)
bit-sound {car bit orig (call f as)} eq with evalExpr (call {bit} f as) in ev
... | nothing = ⊥-elim (nothing≢just eq)
... | just b' =
  subst (λ z → BitOf (car bit orig (call f as)) z) (just-inj′ eq) (bit-call ev)
bit-sound {car nat _ _} eq = ⊥-elim (nothing≢just eq)
bit-sound {car unit _ _} eq = ⊥-elim (nothing≢just eq)
bit-sound {car (pair _ _) _ _} eq = ⊥-elim (nothing≢just eq)
bit-sound {car (rec _) _ _} eq = ⊥-elim (nothing≢just eq)
bit-sound {car (vec _ _) _ _} eq = ⊥-elim (nothing≢just eq)
bit-sound {car (dat _ _) _ _} eq = ⊥-elim (nothing≢just eq)

bit-complete : ∀ {ca b} → BitOf ca b → asBit ca ≡ just b
bit-complete bit-lit = refl
bit-complete (bit-call ev) rewrite ev = refl

------------------------------------------------------------------------
-- `Extends x ca ρ σ′` if and only if `σ′` is `extCar x ca ρ`.
------------------------------------------------------------------------

extends-sound : (x : String) (ca : Carrier) (ρ : Idx) → Extends x ca ρ (extCar x ca ρ)
extends-sound _ (car nat _ _) _ = ext-nat
extends-sound _ (car bit _ _) _ = ext-bit
extends-sound _ (car unit _ _) _ = ext-unit
extends-sound _ (car (pair _ _) _ _) _ = ext-pair
extends-sound _ (car (rec _) _ _) _ = ext-rec
extends-sound _ (car (vec _ _) _ _) _ = ext-vec
extends-sound _ (car (dat _ _) _ _) _ = ext-dat

extends-complete : ∀ {x ca ρ σ′} → Extends x ca ρ σ′ → σ′ ≡ extCar x ca ρ
extends-complete ext-nat = refl
extends-complete ext-bit = refl
extends-complete ext-unit = refl
extends-complete ext-pair = refl
extends-complete ext-rec = refl
extends-complete ext-vec = refl
extends-complete ext-dat = refl

-- The canonical derivations make the rule's target the search's target.
put-targetL : ∀ {c A} {v : ValExpr A} {P B w} →
              Inst (σ c) A B → Prepared (lv c) v w →
              enqL c P (pay B (car A v w)) ≡ afterPutL c v P
put-targetL i pr rewrite inst-complete i | prepared-complete pr = refl

put-targetR : ∀ {c A} {v : ValExpr A} {P B w} →
              Inst (τ c) A B → Prepared (rv c) v w →
              enqR c P (pay B (car A v w)) ≡ afterPutR c v P
put-targetR i pr rewrite inst-complete i | prepared-complete pr = refl

get-targetL : ∀ {c x P rest ca σ′} →
              Extends x ca (σ c) σ′ →
              deqL c x P rest ca σ′ ≡ afterGetL c x P rest ca
get-targetL ex rewrite extends-complete ex = refl

get-targetR : ∀ {c x P rest ca τ′} →
              Extends x ca (τ c) τ′ →
              deqR c x P rest ca τ′ ≡ afterGetR c x P rest ca
get-targetR ex rewrite extends-complete ex = refl

queue-ty : ∀ {ρ A B ca rest q} → Inst ρ A B →
           q ≡ pay B ca ∷ rest →
           q ≡ pay (applyTy ρ A) ca ∷ rest
queue-ty i eq rewrite inst-complete i = eq

------------------------------------------------------------------------
-- A record opens when each field name matches and each value has a
-- raw image. `openRec` is that walk.
------------------------------------------------------------------------

open-sound : ∀ {fs} (bs : List (String × String)) (row : Row fs) {e} →
             openRec bs row ≡ just e → OpensRec bs row e
open-sound [] noRow eq = subst (OpensRec [] noRow) (just-inj′ eq) op-nil
open-sound [] (cell _ _) eq = ⊥-elim (nothing≢just eq)
open-sound (_ ∷ _) noRow eq = ⊥-elim (nothing≢just eq)
open-sound ((n , b) ∷ bs) (cell {n = m} v row) eq with n ≟ m
... | no′ _ = ⊥-elim (nothing≢just eq)
... | yes′ n≡m with rawOf v in rv
... | nothing = ⊥-elim (nothing≢just eq)
... | just r with openRec bs row in oq
... | nothing = ⊥-elim (nothing≢just eq)
... | just e0 =
  subst (OpensRec ((n , b) ∷ bs) (cell {n = m} v row)) (just-inj′ eq)
        (op-cell n≡m rv (open-sound bs row oq))

-- `openRec` cases on the field name. The same decision is cased here,
-- so the yes branch is the environment the relation records.
open-cell : ∀ {n m b A fs v row bs e r} →
            n ≡ m →
            rawOf v ≡ just r →
            openRec bs row ≡ just e →
            openRec ((n , b) ∷ bs) (cell {n = m} {A} {fs} v row) ≡
              just (e ++ ((b , r) ∷ []))
open-cell {n = n} {m = m} n≡m rv oq with n ≟ m
... | no′ np = ⊥-elim (np n≡m)
... | yes′ _ rewrite rv | oq = refl

open-complete : ∀ {fs bs row e} → OpensRec {fs} bs row e → openRec bs row ≡ just e
open-complete op-nil = refl
open-complete (op-cell n≡m rv ih) = open-cell n≡m rv (open-complete ih)

------------------------------------------------------------------------
-- `NatPicks` if and only if `pickNat` returns that process.
------------------------------------------------------------------------

nat-sound : (v : Val nat) (ps : List PArm) (i : ℕ) →
            ∀ {R bd} →
            pickNat v ps i ≡ just (R , bd) → NatPicks v ps i R
nat-sound zero [] _ ()
nat-sound zero (bare p ∷ ps) i eq =
  subst (NatPicks zero (bare p ∷ ps) i) (procEq eq) nat-bare
nat-sound zero (named c [] p ∷ ps) i eq with c == show i in nb
... | true =
  subst (NatPicks zero (named c [] p ∷ ps) i) (procEq eq) (nat-named nb)
... | false = ⊥-elim (nothing≢just eq)
nat-sound zero (named _ (_ ∷ _) _ ∷ _) _ ()
nat-sound zero (prod _ _ ∷ _) _ ()
nat-sound zero (fork _ _ _ _ ∷ _) _ ()
nat-sound (suc _) [] _ ()
nat-sound (suc v) (q ∷ ps) i eq with pickNat v ps (nsuc i) in pq
... | nothing = ⊥-elim (nothing≢just eq)
... | just (R0 , _) =
  subst (NatPicks (suc v) (q ∷ ps) i) (procEq eq)
        (nat-suc (nat-sound v ps (nsuc i) pq))

nat-complete : ∀ {v ps i R} → NatPicks v ps i R →
               Σ (size R ≤ sizeArms ps) (λ bd → pickNat v ps i ≡ just (R , bd))
nat-complete (nat-bare {P} {ps}) = m≤m+n (size P) (sizeArms ps) , refl
nat-complete (nat-named {P = P} {ps = tail} nb) rewrite nb =
  m≤m+n (size P) (sizeArms tail) , refl
nat-complete (nat-suc {q = q} {ps = tail} pk) with nat-complete pk
... | bd , eq rewrite eq =
  ≤-trans bd (m≤n+m (sizeArms tail) (armSize q)) , refl

------------------------------------------------------------------------
-- `Picks` if and only if `armPick` returns that process. `Selects`
-- adds that the ready expression is that value. `armOfCar` is named
-- only here.
------------------------------------------------------------------------

SeekPack : (y : String) (xs : List String) (sp : Spine) (e : FEnv)
           (qs ps : List PArm) (R : Proc) → Set
SeekPack y xs sp e qs ps R =
  Σ Ty (λ A → Σ (Val A) (λ v → Σ Proc (λ R0 →
    AtField y xs sp A v × Picks A v qs R0 × (substProc e R0 ≡ R))))

mutual
  picks-complete : ∀ {A v ps R} → Picks A v ps R →
                   Σ (size R ≤ sizeArms ps)
                     (λ bd → armPick A v ps ≡ just (R , bd))
  ctor-complete : ∀ {cs c sp arms R} → CtorPicks cs c sp arms R →
                  Σ (size R ≤ sizeArms arms)
                    (λ bd → findIn c sp cs arms ≡ just (R , bd))
  seek-complete : ∀ {y xs sp A v R} (e : FEnv) (qs ps : List PArm) →
                  AtField y xs sp A v → Picks A v qs R →
                  Σ (size (substProc e R) ≤ sizeArms qs + sizeArms ps)
                    (λ bd → seekHit xs y e qs sp ps ≡ just (substProc e R , bd))

  picks-complete (picks-b0-bare {P} {q}) =
    m≤m+n (size P) (sizeArms (q ∷ [])) , refl
  picks-complete (picks-b0-named {P = P} {q = q}) =
    m≤m+n (size P) (sizeArms (q ∷ [])) , refl
  picks-complete (picks-b1-bare {a} {P}) = b1≤ a (bare P) , refl
  picks-complete (picks-b1-named {a} {k} {P}) = b1≤ a (named k [] P) , refl
  picks-complete (picks-nat pk) = nat-complete pk
  picks-complete (picks-dat h) = ctor-complete h
  picks-complete (picks-pair {e = e} {P = P} ra≡ rb≡ len)
    rewrite ra≡ | rb≡ | just-inj′ len = leSubst e P [] , refl
  picks-complete (picks-rec {e = e} {P = P} op)
    rewrite open-complete op = leSubst e P [] , refl

  ctor-complete (cp-here {ps = ps} nb (hit-bare {P = p})) rewrite nb =
    m≤m+n (size p) (sizeArms ps) , refl
  ctor-complete (cp-here {ps = ps} nb (hit-named {p = p} {e = e} kc rsp len))
    rewrite nb | kc | rsp | len = leSubst e p ps , refl
  ctor-complete
    (cp-here {ps = ps} nb
      (hit-fork {xs = xs} {y = y} {qs = qs} {sp = sp} {e = e} kc rsp len at pk))
    rewrite nb | kc | rsp | len
    with seek-complete e qs ps at pk
  ... | bd , seq rewrite seq = bd , refl
  ctor-complete (cp-there {a = bare p} {ps = ps} nb inner) with ctor-complete inner
  ... | bd , eq rewrite nb | eq = ≤-trans bd (m≤n+m (sizeArms ps) (size p)) , refl
  ctor-complete (cp-there {a = named _ _ p} {ps = ps} nb inner) with ctor-complete inner
  ... | bd , eq rewrite nb | eq = ≤-trans bd (m≤n+m (sizeArms ps) (size p)) , refl
  ctor-complete (cp-there {a = prod _ p} {ps = ps} nb inner) with ctor-complete inner
  ... | bd , eq rewrite nb | eq = ≤-trans bd (m≤n+m (sizeArms ps) (size p)) , refl
  ctor-complete (cp-there {a = fork _ _ _ qs} {ps = ps} nb inner) with ctor-complete inner
  ... | bd , eq rewrite nb | eq =
    ≤-trans bd (m≤n+m (sizeArms ps) (sizeArms qs)) , refl

  -- `seekHit` cases on the field name. The same decision is cased
  -- here, so the yes branch is the arm `armPick` returns.
  seek-complete {y = y} {R = R} e qs ps (at-here {x = x} x≡y) pk with x ≟ y
  ... | no′ np = ⊥-elim (np x≡y)
  ... | yes′ _ with picks-complete pk
  ... | bd , aeq rewrite aeq = boundFork e R qs ps bd , refl
  seek-complete {y = y} e qs ps (at-there {x = x} neq ih) pk with x ≟ y
  ... | yes′ x≡y = ⊥-elim (neq x≡y)
  ... | no′ _ with seek-complete e qs ps ih pk
  ... | bd , eq rewrite eq = bd , refl

mutual
  picks-sound : ∀ {A : Ty} (v : Val A) (ps : List PArm) {R bd} →
                armPick A v ps ≡ just (R , bd) → Picks A v ps R
  find-sound : (name : String) (sp : Spine) (cs : List Ctor) (ps : List PArm) →
               ∀ {R bd} →
               findIn name sp cs ps ≡ just (R , bd) → CtorPicks cs name sp ps R
  seek-pack : (xs : List String) (y : String) (e : FEnv) (qs : List PArm)
              (sp : Spine) (ps : List PArm) →
              ∀ {R bd} →
              seekHit xs y e qs sp ps ≡ just (R , bd) → SeekPack y xs sp e qs ps R
  namedYes : (name : String) (sp : Spine) (n : String) (fs : List Fld)
             (cs : List Ctor) (k : String) (xs : List String) (p : Proc)
             (ps : List PArm) →
             ∀ {R bd} →
             (name == n) ≡ true →
             openHit k name xs p sp ps ≡ just (R , bd) →
             CtorPicks (ctor n fs ∷ cs) name sp (named k xs p ∷ ps) R
  forkYes : (name : String) (sp : Spine) (n : String) (fs : List Fld)
            (cs : List Ctor) (k : String) (xs : List String) (y : String)
            (qs ps : List PArm) →
            ∀ {R bd} →
            (name == n) ≡ true →
            openForkHit k name xs y qs sp ps ≡ just (R , bd) →
            CtorPicks (ctor n fs ∷ cs) name sp (fork k xs y qs ∷ ps) R
  picks-sound {bit} b0 [] ()
  picks-sound {bit} b0 (_ ∷ []) ()
  picks-sound {bit} b0 (_ ∷ _ ∷ _ ∷ _) ()
  picks-sound {bit} b0 (bare p ∷ q ∷ []) eq =
    subst (Picks bit b0 (bare p ∷ q ∷ [])) (procEq eq) picks-b0-bare
  picks-sound {bit} b0 (named k [] p ∷ q ∷ []) eq =
    subst (Picks bit b0 (named k [] p ∷ q ∷ [])) (procEq eq) picks-b0-named
  picks-sound {bit} b0 (named _ (_ ∷ _) _ ∷ _ ∷ []) ()
  picks-sound {bit} b0 (prod _ _ ∷ _ ∷ []) ()
  picks-sound {bit} b0 (fork _ _ _ _ ∷ _ ∷ []) ()
  picks-sound {bit} b1 [] ()
  picks-sound {bit} b1 (_ ∷ []) ()
  picks-sound {bit} b1 (_ ∷ _ ∷ _ ∷ _) ()
  picks-sound {bit} b1 (a ∷ bare p ∷ []) eq =
    subst (Picks bit b1 (a ∷ bare p ∷ [])) (procEq eq) picks-b1-bare
  picks-sound {bit} b1 (a ∷ named k [] p ∷ []) eq =
    subst (Picks bit b1 (a ∷ named k [] p ∷ [])) (procEq eq) picks-b1-named
  picks-sound {bit} b1 (_ ∷ named _ (_ ∷ _) _ ∷ []) ()
  picks-sound {bit} b1 (_ ∷ prod _ _ ∷ []) ()
  picks-sound {bit} b1 (_ ∷ fork _ _ _ _ ∷ []) ()
  picks-sound {nat} v ps eq = picks-nat (nat-sound v ps nzero eq)
  picks-sound {dat d _} (con c sp) ps eq =
    picks-dat (find-sound c sp (ctorsOf d) ps eq)
  picks-sound {unit} _ _ ()
  picks-sound {vec _ _} _ _ ()
  picks-sound (tup _ _) (_ ∷ _ ∷ _) ()
  picks-sound (tup _ _) [] ()
  picks-sound {pair A B} (tup a b) (prod (pPair x y) p ∷ []) eq
    with rawOf a in ra | rawOf b in rb
  ... | nothing | _ = ⊥-elim (nothing≢just eq)
  ... | just _ | nothing = ⊥-elim (nothing≢just eq)
  ... | just r1 | just r2 =
    subst (λ z → Picks (pair A B) (tup a b) (prod (pPair x y) p ∷ []) z)
          (procEq eq)
          (picks-pair ra rb refl)
  picks-sound (tup _ _) (prod (pRec _) _ ∷ []) ()
  picks-sound (tup _ _) (bare _ ∷ []) ()
  picks-sound (tup _ _) (named _ _ _ ∷ []) ()
  picks-sound (tup _ _) (fork _ _ _ _ ∷ []) ()
  picks-sound (rec _) (_ ∷ _ ∷ _) ()
  picks-sound (rec _) [] ()
  picks-sound (rec row) (prod (pRec bs) p ∷ []) eq with openRec bs row in oq
  ... | nothing = ⊥-elim (nothing≢just eq)
  ... | just e =
    subst (Picks _ (rec row) (prod (pRec bs) p ∷ [])) (procEq eq)
          (picks-rec (open-sound bs row oq))
  picks-sound (rec _) (prod (pPair _ _) _ ∷ []) ()
  picks-sound (rec _) (bare _ ∷ []) ()
  picks-sound (rec _) (named _ _ _ ∷ []) ()
  picks-sound (rec _) (fork _ _ _ _ ∷ []) ()

  find-sound _ _ [] _ ()
  find-sound _ _ (_ ∷ _) [] ()
  find-sound name sp (ctor n fs ∷ cs) (bare p ∷ ps) eq with name == n in nb
  ... | true =
    subst (λ z → CtorPicks (ctor n fs ∷ cs) name sp (bare p ∷ ps) z) (procEq eq)
          (cp-here nb hit-bare)
  ... | false with findIn name sp cs ps in fq
  ... | nothing = ⊥-elim (nothing≢just eq)
  ... | just (R0 , _) =
    subst (λ z → CtorPicks (ctor n fs ∷ cs) name sp (bare p ∷ ps) z) (procEq eq)
          (cp-there nb (find-sound name sp cs ps fq))
  find-sound name sp (ctor n fs ∷ cs) (named k xs p ∷ ps) eq with name == n in nb
  ... | true = namedYes name sp n fs cs k xs p ps nb eq
  ... | false with findIn name sp cs ps in fq
  ... | nothing = ⊥-elim (nothing≢just eq)
  ... | just (R0 , _) =
    subst (λ z → CtorPicks (ctor n fs ∷ cs) name sp (named k xs p ∷ ps) z)
          (procEq eq)
          (cp-there nb (find-sound name sp cs ps fq))
  find-sound name sp (ctor n fs ∷ cs) (prod pat q ∷ ps) eq with name == n in nb
  ... | true = ⊥-elim (nothing≢just eq)
  ... | false with findIn name sp cs ps in fq
  ... | nothing = ⊥-elim (nothing≢just eq)
  ... | just (R0 , _) =
    subst (λ z → CtorPicks (ctor n fs ∷ cs) name sp (prod pat q ∷ ps) z)
          (procEq eq)
          (cp-there nb (find-sound name sp cs ps fq))
  find-sound name sp (ctor n fs ∷ cs) (fork k xs y qs ∷ ps) eq with name == n in nb
  ... | true = forkYes name sp n fs cs k xs y qs ps nb eq
  ... | false with findIn name sp cs ps in fq
  ... | nothing = ⊥-elim (nothing≢just eq)
  ... | just (R0 , _) =
    subst (λ z → CtorPicks (ctor n fs ∷ cs) name sp (fork k xs y qs ∷ ps) z)
          (procEq eq)
          (cp-there nb (find-sound name sp cs ps fq))

  namedYes name sp n fs cs k xs p ps nb eq
    with k == name in kc | rawSpine sp in rsp
  ... | false | _ = ⊥-elim (nothing≢just eq)
  ... | true | nothing = ⊥-elim (nothing≢just eq)
  ... | true | just rs with lenEnv xs rs in lq
  ... | nothing = ⊥-elim (nothing≢just eq)
  ... | just e =
    subst (λ z → CtorPicks (ctor n fs ∷ cs) name sp (named k xs p ∷ ps) z)
          (procEq eq)
          (cp-here nb (hit-named kc rsp lq))

  forkYes name sp n fs cs k xs y qs ps nb eq
    with k == name in kc | rawSpine sp in rsp
  ... | false | _ = ⊥-elim (nothing≢just eq)
  ... | true | nothing = ⊥-elim (nothing≢just eq)
  ... | true | just rs with lenEnv xs rs in lq
  ... | nothing = ⊥-elim (nothing≢just eq)
  ... | just e with seekHit xs y e qs sp ps in sq
  ... | nothing = ⊥-elim (nothing≢just eq)
  ... | just (R1 , _) with seek-pack xs y e qs sp ps sq
  ... | _ , _ , R0 , at , pk , pr =
    subst (λ z → CtorPicks (ctor n fs ∷ cs) name sp (fork k xs y qs ∷ ps) z)
          (procEq eq)
          (cp-here nb
            (subst (λ z → Hit (fork k xs y qs) name sp z) pr
                   (hit-fork kc rsp lq at pk)))

  seek-pack [] _ _ _ _ _ eq = ⊥-elim (nothing≢just eq)
  seek-pack (_ ∷ _) _ _ _ snil _ ()
  seek-pack (x ∷ xs) y e qs (scons B v sp) ps {R = R} eq with x ≟ y
  ... | no′ neq = packTail (seek-pack xs y e qs sp ps eq)
    where
    packTail : SeekPack y xs sp e qs ps R →
               SeekPack y (x ∷ xs) (scons B v sp) e qs ps R
    packTail (A , w , R0 , at , pk , pr) =
      A , w , R0 , at-there neq at , pk , pr
  ... | yes′ x≡y with armPick B v qs in aq
  ... | nothing = ⊥-elim (nothing≢just eq)
  ... | just (R0 , _) =
    B , v , R0 , at-here x≡y , picks-sound v qs aq , procEq eq

known-of : ∀ {A} {ready : ValExpr A} {u} → known ready ≡ just u → Known ready u
known-of {ready = lit v} eq = subst (Known (lit v)) (just-inj′ eq) kn-lit
known-of {ready = var _} eq = ⊥-elim (nothing≢just eq)
known-of {ready = call _ _} eq = kn-call eq

known-step : ∀ {A} {ready : ValExpr A} {u} → Known ready u → known ready ≡ just u
known-step kn-lit = refl
known-step (kn-call ev) = ev

selects-sound : ∀ {ca ps R bd} → armOfCar ca ps ≡ just (R , bd) → Selects ca ps R
selects-sound {car _ _ ready} {ps} eq with known ready in kn
... | nothing = ⊥-elim (nothing≢just eq)
... | just u = selects (known-of kn) (picks-sound u ps eq)

selects-complete : ∀ {ca ps R} → Selects ca ps R →
                   Σ (size R ≤ sizeArms ps)
                     (λ bd → armOfCar ca ps ≡ just (R , bd))
selects-complete (selects kn pk) with picks-complete pk
... | bd , pe rewrite known-step kn = bd , pe

------------------------------------------------------------------------
-- The other way: a `does` is a rule.
------------------------------------------------------------------------

fromL : ∀ {c d lt} → reactL c ≡ does d lt → c ↦ d
fromR : ∀ {c d lt} → reactR c ≡ does d lt → c ↦ d

fromL {c} {d} {lt} eq = go (lp c) refl eq
  where
  go : (P : Proc) → lp c ≡ P → reactL c ≡ does d lt → c ↦ d
  go done p eq′ = caseDone p eq′
    where
    caseDone : lp c ≡ done → reactL c ≡ does d lt → c ↦ d
    caseDone refl eq′ = ⊥-elim (waits≢does eq′)
  go stop p eq′ = caseStop p eq′
    where
    caseStop : lp c ≡ stop → reactL c ≡ does d lt → c ↦ d
    caseStop refl eq′ = ⊥-elim (waits≢does eq′)
  go (put A v P) p eq′ = casePut p eq′
    where
    casePut : lp c ≡ put A v P → reactL c ≡ does d lt → c ↦ d
    casePut refl eq′ with length (l2r c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢does eq′)
    ... | yes′ room with sent? v
    ... | no′ _ = ⊥-elim (waits≢does eq′)
    ... | yes′ sv =
      subst (_↦_ c) (does-tgt eq′)
        (put-l refl room (send-sound sv) (inst-sound (σ c) A)
               (prepared-sound (lv c) v))
  go (pick0 P) p eq′ = casePick0 p eq′
    where
    casePick0 : lp c ≡ pick0 P → reactL c ≡ does d lt → c ↦ d
    casePick0 refl eq′ with length (l2r c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢does eq′)
    ... | yes′ room = subst (_↦_ c) (does-tgt eq′) (pick0-l refl room)
  go (pick1 P) p eq′ = casePick1 p eq′
    where
    casePick1 : lp c ≡ pick1 P → reactL c ≡ does d lt → c ↦ d
    casePick1 refl eq′ with length (l2r c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢does eq′)
    ... | yes′ room = subst (_↦_ c) (does-tgt eq′) (pick1-l refl room)
  go (get A x P) p eq′ = caseGet p eq′
    where
    caseGet : lp c ≡ get A x P → reactL c ≡ does d lt → c ↦ d
    caseGet refl eq′ = onQ (r2l c) refl eq′
      where
      onQ : (q : List Msg) → r2l c ≡ q → reactL c ≡ does d lt → c ↦ d
      onQ [] qeq eq′ = onEmpty qeq eq′
        where
        onEmpty : r2l c ≡ [] → reactL c ≡ does d lt → c ↦ d
        onEmpty refl eq′ = ⊥-elim (waits≢does eq′)
      onQ (m ∷ rest) qeq eq′ = onCons qeq eq′
        where
        onCons : r2l c ≡ m ∷ rest → reactL c ≡ does d lt → c ↦ d
        onCons refl eq′ with takePay (σ c) A m in teq
        ... | tbad = ⊥-elim (bads≢does eq′)
        ... | tpay ca =
          subst (_↦_ c) (does-tgt eq′)
            (get-l refl (cong (_∷ rest) (pay-from (σ c) A m ca teq))
                   (inst-sound (σ c) A) (extends-sound x ca (σ c)))
  go (cover P Q) p eq′ = caseCov p eq′
    where
    caseCov : lp c ≡ cover P Q → reactL c ≡ does d lt → c ↦ d
    caseCov refl eq′ = onQ (r2l c) refl eq′
      where
      onQ : (q : List Msg) → r2l c ≡ q → reactL c ≡ does d lt → c ↦ d
      onQ [] qeq eq′ = onEmpty qeq eq′
        where
        onEmpty : r2l c ≡ [] → reactL c ≡ does d lt → c ↦ d
        onEmpty refl eq′ = ⊥-elim (waits≢does eq′)
      onQ (lab false ∷ rest) qeq eq′ = on0 qeq eq′
        where
        on0 : r2l c ≡ lab false ∷ rest → reactL c ≡ does d lt → c ↦ d
        on0 refl eq′ = subst (_↦_ c) (does-tgt eq′) (cover0-l refl refl)
      onQ (lab true ∷ rest) qeq eq′ = on1 qeq eq′
        where
        on1 : r2l c ≡ lab true ∷ rest → reactL c ≡ does d lt → c ↦ d
        on1 refl eq′ = subst (_↦_ c) (does-tgt eq′) (cover1-l refl refl)
      onQ (pay w ca ∷ rest) qeq eq′ = onBad qeq eq′
        where
        onBad : r2l c ≡ pay w ca ∷ rest → reactL c ≡ does d lt → c ↦ d
        onBad refl eq′ = ⊥-elim (bads≢does eq′)
  go (iget x P Q) p eq′ = caseIg p eq′
    where
    caseIg : lp c ≡ iget x P Q → reactL c ≡ does d lt → c ↦ d
    caseIg refl eq′ = onQ (r2l c) refl eq′
      where
      onQ : (q : List Msg) → r2l c ≡ q → reactL c ≡ does d lt → c ↦ d
      onQ [] qeq eq′ = onEmpty qeq eq′
        where
        onEmpty : r2l c ≡ [] → reactL c ≡ does d lt → c ↦ d
        onEmpty refl eq′ = ⊥-elim (waits≢does eq′)
      onQ (lab b ∷ rest) qeq eq′ = onLab qeq eq′
        where
        onLab : r2l c ≡ lab b ∷ rest → reactL c ≡ does d lt → c ↦ d
        onLab refl eq′ = ⊥-elim (bads≢does eq′)
      onQ (pay w ca ∷ rest) qeq eq′ = onPay qeq eq′
        where
        onPay : r2l c ≡ pay w ca ∷ rest → reactL c ≡ does d lt → c ↦ d
        onPay refl eq′ with ty≟ w bit
        ... | no′ _ = ⊥-elim (bads≢does eq′)
        ... | yes′ wb with asBit ca in beq
        ... | nothing = ⊥-elim (bads≢does eq′)
        ... | just b0 =
          subst (_↦_ c) (does-tgt eq′)
            (iget0-l refl (cong (λ t → pay t ca ∷ rest) wb)
                     (bit-sound beq) (extends-sound x ca (σ c)))
        ... | just b1 =
          subst (_↦_ c) (does-tgt eq′)
            (iget1-l refl (cong (λ t → pay t ca ∷ rest) wb)
                     (bit-sound beq) (extends-sound x ca (σ c)))
  go (mget A x ps) p eq′ = caseMg p eq′
    where
    caseMg : lp c ≡ mget A x ps → reactL c ≡ does d lt → c ↦ d
    caseMg refl eq′ = onQ (r2l c) refl eq′
      where
      onQ : (q : List Msg) → r2l c ≡ q → reactL c ≡ does d lt → c ↦ d
      onQ [] qeq eq′ = onEmpty qeq eq′
        where
        onEmpty : r2l c ≡ [] → reactL c ≡ does d lt → c ↦ d
        onEmpty refl eq′ = ⊥-elim (waits≢does eq′)
      onQ (lab b ∷ rest) qeq eq′ = onLab qeq eq′
        where
        onLab : r2l c ≡ lab b ∷ rest → reactL c ≡ does d lt → c ↦ d
        onLab refl eq′ = ⊥-elim (bads≢does eq′)
      onQ (pay w ca ∷ rest) qeq eq′ = onPay qeq eq′
        where
        onPay : r2l c ≡ pay w ca ∷ rest → reactL c ≡ does d lt → c ↦ d
        onPay refl eq′ with ty≟ (applyTy (σ c) A) w
        ... | no′ _ = ⊥-elim (bads≢does eq′)
        ... | yes′ aw = onW aw
          where
          onW : applyTy (σ c) A ≡ w → c ↦ d
          onW refl with armOfCar ca ps in seq
          ... | nothing = ⊥-elim (bads≢does eq′)
          ... | just (R , le) =
            subst (_↦_ c) (does-tgt eq′)
              (mget-l refl refl (inst-sound (σ c) A) (selects-sound seq)
                      (extends-sound x ca (σ c)))

fromR {c} {d} {lt} eq = go (rp c) refl eq
  where
  go : (P : Proc) → rp c ≡ P → reactR c ≡ does d lt → c ↦ d
  go done p eq′ = caseDone p eq′
    where
    caseDone : rp c ≡ done → reactR c ≡ does d lt → c ↦ d
    caseDone refl eq′ = ⊥-elim (waits≢does eq′)
  go stop p eq′ = caseStop p eq′
    where
    caseStop : rp c ≡ stop → reactR c ≡ does d lt → c ↦ d
    caseStop refl eq′ = ⊥-elim (waits≢does eq′)
  go (put A v P) p eq′ = casePut p eq′
    where
    casePut : rp c ≡ put A v P → reactR c ≡ does d lt → c ↦ d
    casePut refl eq′ with length (r2l c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢does eq′)
    ... | yes′ room with sent? v
    ... | no′ _ = ⊥-elim (waits≢does eq′)
    ... | yes′ sv =
      subst (_↦_ c) (does-tgt eq′)
        (put-r refl room (send-sound sv) (inst-sound (τ c) A)
               (prepared-sound (rv c) v))
  go (pick0 P) p eq′ = casePick0 p eq′
    where
    casePick0 : rp c ≡ pick0 P → reactR c ≡ does d lt → c ↦ d
    casePick0 refl eq′ with length (r2l c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢does eq′)
    ... | yes′ room = subst (_↦_ c) (does-tgt eq′) (pick0-r refl room)
  go (pick1 P) p eq′ = casePick1 p eq′
    where
    casePick1 : rp c ≡ pick1 P → reactR c ≡ does d lt → c ↦ d
    casePick1 refl eq′ with length (r2l c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢does eq′)
    ... | yes′ room = subst (_↦_ c) (does-tgt eq′) (pick1-r refl room)
  go (get A x P) p eq′ = caseGet p eq′
    where
    caseGet : rp c ≡ get A x P → reactR c ≡ does d lt → c ↦ d
    caseGet refl eq′ = onQ (l2r c) refl eq′
      where
      onQ : (q : List Msg) → l2r c ≡ q → reactR c ≡ does d lt → c ↦ d
      onQ [] qeq eq′ = onEmpty qeq eq′
        where
        onEmpty : l2r c ≡ [] → reactR c ≡ does d lt → c ↦ d
        onEmpty refl eq′ = ⊥-elim (waits≢does eq′)
      onQ (m ∷ rest) qeq eq′ = onCons qeq eq′
        where
        onCons : l2r c ≡ m ∷ rest → reactR c ≡ does d lt → c ↦ d
        onCons refl eq′ with takePay (τ c) A m in teq
        ... | tbad = ⊥-elim (bads≢does eq′)
        ... | tpay ca =
          subst (_↦_ c) (does-tgt eq′)
            (get-r refl (cong (_∷ rest) (pay-from (τ c) A m ca teq))
                   (inst-sound (τ c) A) (extends-sound x ca (τ c)))
  go (cover P Q) p eq′ = caseCov p eq′
    where
    caseCov : rp c ≡ cover P Q → reactR c ≡ does d lt → c ↦ d
    caseCov refl eq′ = onQ (l2r c) refl eq′
      where
      onQ : (q : List Msg) → l2r c ≡ q → reactR c ≡ does d lt → c ↦ d
      onQ [] qeq eq′ = onEmpty qeq eq′
        where
        onEmpty : l2r c ≡ [] → reactR c ≡ does d lt → c ↦ d
        onEmpty refl eq′ = ⊥-elim (waits≢does eq′)
      onQ (lab false ∷ rest) qeq eq′ = on0 qeq eq′
        where
        on0 : l2r c ≡ lab false ∷ rest → reactR c ≡ does d lt → c ↦ d
        on0 refl eq′ = subst (_↦_ c) (does-tgt eq′) (cover0-r refl refl)
      onQ (lab true ∷ rest) qeq eq′ = on1 qeq eq′
        where
        on1 : l2r c ≡ lab true ∷ rest → reactR c ≡ does d lt → c ↦ d
        on1 refl eq′ = subst (_↦_ c) (does-tgt eq′) (cover1-r refl refl)
      onQ (pay w ca ∷ rest) qeq eq′ = onBad qeq eq′
        where
        onBad : l2r c ≡ pay w ca ∷ rest → reactR c ≡ does d lt → c ↦ d
        onBad refl eq′ = ⊥-elim (bads≢does eq′)
  go (iget x P Q) p eq′ = caseIg p eq′
    where
    caseIg : rp c ≡ iget x P Q → reactR c ≡ does d lt → c ↦ d
    caseIg refl eq′ = onQ (l2r c) refl eq′
      where
      onQ : (q : List Msg) → l2r c ≡ q → reactR c ≡ does d lt → c ↦ d
      onQ [] qeq eq′ = onEmpty qeq eq′
        where
        onEmpty : l2r c ≡ [] → reactR c ≡ does d lt → c ↦ d
        onEmpty refl eq′ = ⊥-elim (waits≢does eq′)
      onQ (lab b ∷ rest) qeq eq′ = onLab qeq eq′
        where
        onLab : l2r c ≡ lab b ∷ rest → reactR c ≡ does d lt → c ↦ d
        onLab refl eq′ = ⊥-elim (bads≢does eq′)
      onQ (pay w ca ∷ rest) qeq eq′ = onPay qeq eq′
        where
        onPay : l2r c ≡ pay w ca ∷ rest → reactR c ≡ does d lt → c ↦ d
        onPay refl eq′ with ty≟ w bit
        ... | no′ _ = ⊥-elim (bads≢does eq′)
        ... | yes′ wb with asBit ca in beq
        ... | nothing = ⊥-elim (bads≢does eq′)
        ... | just b0 =
          subst (_↦_ c) (does-tgt eq′)
            (iget0-r refl (cong (λ t → pay t ca ∷ rest) wb)
                     (bit-sound beq) (extends-sound x ca (τ c)))
        ... | just b1 =
          subst (_↦_ c) (does-tgt eq′)
            (iget1-r refl (cong (λ t → pay t ca ∷ rest) wb)
                     (bit-sound beq) (extends-sound x ca (τ c)))
  go (mget A x ps) p eq′ = caseMg p eq′
    where
    caseMg : rp c ≡ mget A x ps → reactR c ≡ does d lt → c ↦ d
    caseMg refl eq′ = onQ (l2r c) refl eq′
      where
      onQ : (q : List Msg) → l2r c ≡ q → reactR c ≡ does d lt → c ↦ d
      onQ [] qeq eq′ = onEmpty qeq eq′
        where
        onEmpty : l2r c ≡ [] → reactR c ≡ does d lt → c ↦ d
        onEmpty refl eq′ = ⊥-elim (waits≢does eq′)
      onQ (lab b ∷ rest) qeq eq′ = onLab qeq eq′
        where
        onLab : l2r c ≡ lab b ∷ rest → reactR c ≡ does d lt → c ↦ d
        onLab refl eq′ = ⊥-elim (bads≢does eq′)
      onQ (pay w ca ∷ rest) qeq eq′ = onPay qeq eq′
        where
        onPay : l2r c ≡ pay w ca ∷ rest → reactR c ≡ does d lt → c ↦ d
        onPay refl eq′ with ty≟ (applyTy (τ c) A) w
        ... | no′ _ = ⊥-elim (bads≢does eq′)
        ... | yes′ aw = onW aw
          where
          onW : applyTy (τ c) A ≡ w → c ↦ d
          onW refl with armOfCar ca ps in seq
          ... | nothing = ⊥-elim (bads≢does eq′)
          ... | just (R , le) =
            subst (_↦_ c) (does-tgt eq′)
              (mget-r refl refl (inst-sound (τ c) A) (selects-sound seq)
                      (extends-sound x ca (τ c)))

------------------------------------------------------------------------
-- A real step is exactly one side's `does`.
------------------------------------------------------------------------

data SideStep (c d : Conf) : Set where
  onL : (lt : measure d < measure c) → reactL c ≡ does d lt → SideStep c d
  onR : (lt : measure d < measure c) → reactR c ≡ does d lt → SideStep c d

-- A rule carries an arbitrary derivation. The search's target is the
-- configuration the canonical derivation builds. `castSide` moves the
-- `does` across that propositional equality.
castSide : ∀ {c d e} → e ≡ d → SideStep c e → SideStep c d
castSide refl s = s

onSideL : ∀ {c d e} → e ≡ d →
          Σ (measure e < measure c) (λ lt → reactL c ≡ does e lt) →
          SideStep c d
onSideL eq (lt , pr) = castSide eq (onL lt pr)

onSideR : ∀ {c d e} → e ≡ d →
          Σ (measure e < measure c) (λ lt → reactR c ≡ does e lt) →
          SideStep c d
onSideR eq (lt , pr) = castSide eq (onR lt pr)

↦-side : ∀ {c d} → c ↦ d → SideStep c d
↦-side (put-l {c = c} {v = v} {P = P} {B = B} {w = w} eq room sv i pr) =
  onSideL (sym (put-targetL {c = c} {v = v} {P = P} {B = B} {w = w} i pr))
          (reactL-put {c = c} {v = v} {P = P} eq room (send-complete sv))
↦-side (put-r {c = c} {v = v} {P = P} {B = B} {w = w} eq room sv i pr) =
  onSideR (sym (put-targetR {c = c} {v = v} {P = P} {B = B} {w = w} i pr))
          (reactR-put {c = c} {v = v} {P = P} eq room (send-complete sv))
↦-side (pick0-l eq room) = let (lt , p) = reactL-pick0 eq room in onL lt p
↦-side (pick1-l eq room) = let (lt , p) = reactL-pick1 eq room in onL lt p
↦-side (pick0-r eq room) = let (lt , p) = reactR-pick0 eq room in onR lt p
↦-side (pick1-r eq room) = let (lt , p) = reactR-pick1 eq room in onR lt p
↦-side (get-l {c = c} {x = x} {P = P} {rest = rest} {ca = ca} {σ′ = σ′} eq q i ex) =
  onSideL (sym (get-targetL {c = c} {x = x} {P = P} {rest = rest} {ca = ca} {σ′ = σ′} ex))
          (reactL-get eq (queue-ty i q))
↦-side (get-r {c = c} {x = x} {P = P} {rest = rest} {ca = ca} {τ′ = τ′} eq q i ex) =
  onSideR (sym (get-targetR {c = c} {x = x} {P = P} {rest = rest} {ca = ca} {τ′ = τ′} ex))
          (reactR-get eq (queue-ty i q))
↦-side (cover0-l eq q) = let (lt , p) = reactL-cov0 eq q in onL lt p
↦-side (cover1-l eq q) = let (lt , p) = reactL-cov1 eq q in onL lt p
↦-side (cover0-r eq q) = let (lt , p) = reactR-cov0 eq q in onR lt p
↦-side (cover1-r eq q) = let (lt , p) = reactR-cov1 eq q in onR lt p
↦-side (iget0-l {c = c} {x = x} {P = P} {rest = rest} {ca = ca} {σ′ = σ′} eq q b ex) =
  onSideL (sym (get-targetL {c = c} {x = x} {P = P} {rest = rest} {ca = ca} {σ′ = σ′} ex))
          (reactL-ig0 eq q (bit-complete b))
↦-side (iget1-l {c = c} {x = x} {Q = Q} {rest = rest} {ca = ca} {σ′ = σ′} eq q b ex) =
  onSideL (sym (get-targetL {c = c} {x = x} {P = Q} {rest = rest} {ca = ca} {σ′ = σ′} ex))
          (reactL-ig1 eq q (bit-complete b))
↦-side (iget0-r {c = c} {x = x} {P = P} {rest = rest} {ca = ca} {τ′ = τ′} eq q b ex) =
  onSideR (sym (get-targetR {c = c} {x = x} {P = P} {rest = rest} {ca = ca} {τ′ = τ′} ex))
          (reactR-ig0 eq q (bit-complete b))
↦-side (iget1-r {c = c} {x = x} {Q = Q} {rest = rest} {ca = ca} {τ′ = τ′} eq q b ex) =
  onSideR (sym (get-targetR {c = c} {x = x} {P = Q} {rest = rest} {ca = ca} {τ′ = τ′} ex))
          (reactR-ig1 eq q (bit-complete b))
↦-side (mget-l {c = c} {x = x} {R = R} {rest = rest} {ca = ca} {σ′ = σ′} eq q i sel ex)
  with selects-complete sel
... | bd , aeq =
  onSideL (sym (get-targetL {c = c} {x = x} {P = R} {rest = rest} {ca = ca} {σ′ = σ′} ex))
          (reactL-mg {le = bd} eq (queue-ty i q) aeq)
↦-side (mget-r {c = c} {x = x} {R = R} {rest = rest} {ca = ca} {τ′ = τ′} eq q i sel ex)
  with selects-complete sel
... | bd , aeq =
  onSideR (sym (get-targetR {c = c} {x = x} {P = R} {rest = rest} {ca = ca} {τ′ = τ′} ex))
          (reactR-mg {le = bd} eq (queue-ty i q) aeq)

side-↦ : ∀ {c d} → SideStep c d → c ↦ d
side-↦ (onL _ p) = fromL p
side-↦ (onR _ p) = fromR p

↦-shrink : ∀ {c d} → c ↦ d → measure d < measure c
↦-shrink st = shrink (↦-side st)
  where
  shrink : ∀ {c d} → SideStep c d → measure d < measure c
  shrink (onL lt _) = lt
  shrink (onR lt _) = lt

------------------------------------------------------------------------
-- Soundness and completeness of the explored children.
------------------------------------------------------------------------

explore-sound : ∀ {c d} → c ⟶ d → c ↦ d
explore-sound {c} {d} st with reactL c in eqL | reactR c in eqR
... | does c1 lt1 | does c2 lt2 = takeBoth st
  where
  takeBoth : StepAt c (isGo c1 lt1 ((c2 , lt2) ∷ [])) d → c ↦ d
  takeBoth to0 = fromL eqL
  takeBoth (toS here) = fromR eqR
  takeBoth (toS (there ()))
... | does c1 lt1 | waits = takeL st
  where
  takeL : StepAt c (isGo c1 lt1 []) d → c ↦ d
  takeL to0 = fromL eqL
  takeL (toS ())
... | waits | does c2 lt2 = takeR st
  where
  takeR : StepAt c (isGo c2 lt2 []) d → c ↦ d
  takeR to0 = fromR eqR
  takeR (toS ())
... | bads m | _ = no st
  where
  no : StepAt c (isRecv m sideL) d → c ↦ d
  no ()
... | does _ _ | bads m = no st
  where
  no : StepAt c (isRecv m sideR) d → c ↦ d
  no ()
... | waits | bads m = no st
  where
  no : StepAt c (isRecv m sideR) d → c ↦ d
  no ()
... | waits | waits = ⊥-elim (no-idle st)
  where
  no-final : ∀ {a b hp hq e} → StepAt c (isFinal a b hp hq) e → ⊥
  no-final ()
  no-idle : StepAt c (idle c) d → ⊥
  no-idle st′ = go (halt? (lp c)) (halt? (rp c)) (l2r c) (r2l c) refl refl st′
    where
    go : (hL : Maybe (halt (lp c) ≡ true)) (hR : Maybe (halt (rp c) ≡ true))
         (lq rq : List Msg) (qL : l2r c ≡ lq) (qR : r2l c ≡ rq) →
         StepAt c (idleOn c hL hR lq rq qL qR) d → ⊥
    go (just _) (just _) [] [] _ _ st′ = no-final st′
    go (just _) (just _) [] (_ ∷ _) _ _ ()
    go (just _) (just _) (_ ∷ _) _ _ _ ()
    go (just _) nothing _ _ _ _ ()
    go nothing _ _ _ _ _ ()

explore-complete : ∀ {c d} → Safe c → c ↦ d → c ⟶ d
explore-complete {c} {d} safe st = to-step safe (↦-side st)
  where
  to-step : Safe c → SideStep c d → c ⟶ d
  to-step safe (onL lt p) = left p (reactR c) refl
    where
    left : reactL c ≡ does d lt → (a : Act c) → reactR c ≡ a → c ⟶ d
    left p (does e lt2) eq rewrite p | eq = to0
    left p waits eq rewrite p | eq = to0
    left p (bads m) eq = ⊥-elim (no-recv safe (recvR p eq))
      where
      recvR : reactL c ≡ does d lt → reactR c ≡ bads m →
              classify c ≡ isRecv m sideR
      recvR p′ q =
        trans (cong (λ a → merge a (reactR c)) p′)
              (cong (merge (does d lt)) q)
  to-step safe (onR lt p) = right p (reactL c) refl
    where
    right : reactR c ≡ does d lt → (a : Act c) → reactL c ≡ a → c ⟶ d
    right p (does e lt1) eq rewrite eq | p = toS here
    right p waits eq rewrite eq | p = to0
    right p (bads m) eq = ⊥-elim (no-recv safe (recvL eq))
      where
      recvL : reactL c ≡ bads m → classify c ≡ isRecv m sideL
      recvL q = cong (λ a → merge a (reactR c)) q

------------------------------------------------------------------------
-- A safe configuration that cannot step is final, queues included.
------------------------------------------------------------------------

final-of-class : ∀ {c a b hp hq} →
                 classify c ≡ isFinal a b hp hq → Final c
final-of-class {a = a} {b = b} {hp = hp} {hq = hq} _ = mkFinal a b hp hq

-- `isFinal` carries the empty queues and the halted bits.
safe-final : ∀ {c} → Safe c → (∀ d → ¬ (c ↦ d)) → Final c
safe-final {c} safe nostep with local safe
... | lfin a b hp hq eq = final-of-class eq
... | lstep e st = ⊥-elim (nostep e (explore-sound st))

safe-progress : ∀ {c} → Safe c → Final c ⊎ Σ Conf (λ e → c ↦ e)
safe-progress {c} safe with local safe
... | lfin a b hp hq eq = inj₁ (final-of-class eq)
... | lstep e st = inj₂ (e , explore-sound st)

reach-progress : ∀ {c d} → Safe c → Reach↦ c d → Final d ⊎ Σ Conf (λ e → d ↦ e)
reach-progress safe ρhere = safe-progress safe
reach-progress safe (ρthere st r) =
  reach-progress (step-safe safe (explore-complete safe st)) r

accept-nostuck : ∀ k P Q → kind (check (init k P Q)) ≡ is-yes →
                 ∀ {d} → Reach↦ (init k P Q) d → Final d ⊎ Σ Conf (λ e → d ↦ e)
accept-nostuck k P Q yes {d} r =
  reach-progress (fromYes (check (init k P Q)) yes) r

accept-final-empty : ∀ k P Q → kind (check (init k P Q)) ≡ is-yes →
                     ∀ {d} → Reach↦ (init k P Q) d → (∀ e → ¬ (d ↦ e)) →
                     l2r d ≡ [] × r2l d ≡ []
accept-final-empty k P Q yes {d} r nostep with accept-nostuck k P Q yes r
... | inj₁ (mkFinal a b _ _) = a , b
... | inj₂ (e , st) = ⊥-elim (nostep e st)

------------------------------------------------------------------------
-- Refusal. The search is structural on an upper bound of the process
-- size, the same bound `checkN` uses. A step drops that size, so the
-- walk from a refused configuration reaches a configuration with no
-- step. The bound is the process size, which is not a subterm of the
-- configuration, so the recursion follows the bound.
------------------------------------------------------------------------

halt?≢ : ∀ {P} → halt? P ≡ nothing → halt P ≢ true
halt?≢ {done} ()
halt?≢ {stop} ()
halt?≢ {put _ _ _} eq = λ ()
halt?≢ {get _ _ _} eq = λ ()
halt?≢ {pick0 _} eq = λ ()
halt?≢ {pick1 _} eq = λ ()
halt?≢ {cover _ _} eq = λ ()
halt?≢ {iget _ _ _} eq = λ ()
halt?≢ {mget _ _ _} eq = λ ()

not-halt-l : ∀ {c} → halt (lp c) ≢ true → ¬ Final c
not-halt-l ¬h (mkFinal _ _ h _) = ¬h h

not-halt-r : ∀ {c} → halt (rp c) ≢ true → ¬ Final c
not-halt-r ¬h (mkFinal _ _ _ h) = ¬h h

queue-l : ∀ {c} → l2r c ≢ [] → ¬ Final c
queue-l ¬e (mkFinal e _ _ _) = ¬e e

queue-r : ∀ {c} → r2l c ≢ [] → ¬ Final c
queue-r ¬e (mkFinal _ e _ _) = ¬e e

no-↦-waits : ∀ {c} → reactL c ≡ waits → reactR c ≡ waits →
             (d : Conf) → ¬ (c ↦ d)
no-↦-waits p q d st with ↦-side st
... | onL _ r = waits≢does (trans (sym p) r)
... | onR _ r = waits≢does (trans (sym q) r)

idle-dead-¬final : ∀ {c} → idle c ≡ isDead → ¬ Final c
idle-dead-¬final {c} eq fin =
  go (halt? (lp c)) (halt? (rp c)) (l2r c) (r2l c) refl refl refl refl eq fin
  where
  go : (hL : Maybe (halt (lp c) ≡ true)) (hR : Maybe (halt (rp c) ≡ true))
       (lq rq : List Msg) (eL : halt? (lp c) ≡ hL) (eR : halt? (rp c) ≡ hR)
       (qL : l2r c ≡ lq) (qR : r2l c ≡ rq) →
       idleOn c hL hR lq rq qL qR ≡ isDead → Final c → ⊥
  go hL hR lq rq eL eR qL qR eq fin with hL | hR | lq | rq
  ... | just _ | just _ | [] | [] = ⊥-elim (no eq)
    where
    no : idleOn c (just _) (just _) [] [] qL qR ≡ isDead → ⊥
    no ()
  ... | just _ | just _ | [] | (m ∷ ms) = queue-r (neq qR) fin
    where
    neq : r2l c ≡ m ∷ ms → r2l c ≢ []
    neq refl ()
  ... | just _ | just _ | (m ∷ ms) | _ = queue-l (neq qL) fin
    where
    neq : l2r c ≡ m ∷ ms → l2r c ≢ []
    neq refl ()
  ... | just _ | nothing | _ | _ = not-halt-r (halt?≢ eR) fin
  ... | nothing | _ | _ | _ = not-halt-l (halt?≢ eL) fin

dead-stuck : ∀ {c} → reactL c ≡ waits → reactR c ≡ waits →
             classify c ≡ isDead → Stuck c
dead-stuck {c} p q eq =
  idle-dead-¬final (trans (sym (waits-idle p q)) eq) , no-↦-waits p q
  where
  waits-idle : reactL c ≡ waits → reactR c ≡ waits → classify c ≡ idle c
  waits-idle p q =
    trans (cong (λ a → merge a (reactR c)) p) (cong (merge waits) q)

orphan-stuck : ∀ {c} → reactL c ≡ waits → reactR c ≡ waits →
               classify c ≡ isOrphan → Stuck c
orphan-stuck {c} p q eq =
  idle-orphan-¬final (trans (sym (waits-idle p q)) eq) , no-↦-waits p q
  where
  waits-idle : reactL c ≡ waits → reactR c ≡ waits → classify c ≡ idle c
  waits-idle p q =
    trans (cong (λ a → merge a (reactR c)) p) (cong (merge waits) q)
  idle-orphan-¬final : idle c ≡ isOrphan → ¬ Final c
  idle-orphan-¬final eq fin =
    go (halt? (lp c)) (halt? (rp c)) (l2r c) (r2l c) refl refl refl refl eq fin
    where
    go : (hL : Maybe (halt (lp c) ≡ true)) (hR : Maybe (halt (rp c) ≡ true))
         (lq rq : List Msg) (eL : halt? (lp c) ≡ hL) (eR : halt? (rp c) ≡ hR)
         (qL : l2r c ≡ lq) (qR : r2l c ≡ rq) →
         idleOn c hL hR lq rq qL qR ≡ isOrphan → Final c → ⊥
    -- `idleOn` on two halted processes and two empty queues is
    -- `isFinal`. One side not halted is `isDead`. Neither is `isOrphan`.
    not-final : ∀ {hp hq qL qR} →
                idleOn c (just hp) (just hq) [] [] qL qR ≡ isOrphan → ⊥
    not-final ()
    not-right : ∀ {hp lq′ rq′ qL qR} →
                idleOn c (just hp) nothing lq′ rq′ qL qR ≡ isOrphan → ⊥
    not-right ()
    not-left : ∀ {hR lq′ rq′ qL qR} →
               idleOn c nothing hR lq′ rq′ qL qR ≡ isOrphan → ⊥
    not-left ()
    go hL hR lq rq eL eR qL qR eq fin with hL | hR | lq | rq
    ... | just _ | just _ | [] | [] = ⊥-elim (not-final eq)
    ... | just _ | just _ | [] | (m ∷ ms) = queue-r (neq qR) fin
      where
      neq : r2l c ≡ m ∷ ms → r2l c ≢ []
      neq refl ()
    ... | just _ | just _ | (m ∷ ms) | _ = queue-l (neq qL) fin
      where
      neq : l2r c ≡ m ∷ ms → l2r c ≢ []
      neq refl ()
    ... | just hp | nothing | lq′ | rq′ =
      ⊥-elim (not-right {hp = hp} {lq′ = lq′} {rq′ = rq′} {qL = qL} {qR = qR} eq)
    ... | nothing | hR | lq′ | rq′ =
      ⊥-elim (not-left {hR = hR} {lq′ = lq′} {rq′ = rq′} {qL = qL} {qR = qR} eq)

-- A reception is a live process. `done` and `stop` wait.
bads-live-l : ∀ {c m} → reactL c ≡ bads m → halt (lp c) ≢ true
bads-live-l {c} {m} eq = go (lp c) refl eq
  where
  go : (P : Proc) → lp c ≡ P → reactL c ≡ bads m → halt P ≢ true
  go done p eq′ = caseDone p eq′
    where
    caseDone : lp c ≡ done → reactL c ≡ bads m → halt done ≢ true
    caseDone refl eq′ = ⊥-elim (waits≢bads eq′)
  go stop p eq′ = caseStop p eq′
    where
    caseStop : lp c ≡ stop → reactL c ≡ bads m → halt stop ≢ true
    caseStop refl eq′ = ⊥-elim (waits≢bads eq′)
  go (put A v P) p eq′ = casePut p eq′
    where
    casePut : lp c ≡ put A v P → reactL c ≡ bads m → halt (put A v P) ≢ true
    casePut refl eq′ with length (l2r c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢bads eq′)
    ... | yes′ _ with sent? v
    ... | no′ _ = ⊥-elim (waits≢bads eq′)
    ... | yes′ _ = ⊥-elim (does≢bads eq′)
  go (pick0 P) p eq′ = casePick0 p eq′
    where
    casePick0 : lp c ≡ pick0 P → reactL c ≡ bads m → halt (pick0 P) ≢ true
    casePick0 refl eq′ with length (l2r c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢bads eq′)
    ... | yes′ _ = ⊥-elim (does≢bads eq′)
  go (pick1 P) p eq′ = casePick1 p eq′
    where
    casePick1 : lp c ≡ pick1 P → reactL c ≡ bads m → halt (pick1 P) ≢ true
    casePick1 refl eq′ with length (l2r c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢bads eq′)
    ... | yes′ _ = ⊥-elim (does≢bads eq′)
  go (get _ _ _) _ _ = λ ()
  go (cover _ _) _ _ = λ ()
  go (iget _ _ _) _ _ = λ ()
  go (mget _ _ _) _ _ = λ ()

bads-live-r : ∀ {c m} → reactR c ≡ bads m → halt (rp c) ≢ true
bads-live-r {c} {m} eq = go (rp c) refl eq
  where
  go : (P : Proc) → rp c ≡ P → reactR c ≡ bads m → halt P ≢ true
  go done p eq′ = caseDone p eq′
    where
    caseDone : rp c ≡ done → reactR c ≡ bads m → halt done ≢ true
    caseDone refl eq′ = ⊥-elim (waits≢bads eq′)
  go stop p eq′ = caseStop p eq′
    where
    caseStop : rp c ≡ stop → reactR c ≡ bads m → halt stop ≢ true
    caseStop refl eq′ = ⊥-elim (waits≢bads eq′)
  go (put A v P) p eq′ = casePut p eq′
    where
    casePut : rp c ≡ put A v P → reactR c ≡ bads m → halt (put A v P) ≢ true
    casePut refl eq′ with length (r2l c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢bads eq′)
    ... | yes′ _ with sent? v
    ... | no′ _ = ⊥-elim (waits≢bads eq′)
    ... | yes′ _ = ⊥-elim (does≢bads eq′)
  go (pick0 P) p eq′ = casePick0 p eq′
    where
    casePick0 : rp c ≡ pick0 P → reactR c ≡ bads m → halt (pick0 P) ≢ true
    casePick0 refl eq′ with length (r2l c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢bads eq′)
    ... | yes′ _ = ⊥-elim (does≢bads eq′)
  go (pick1 P) p eq′ = casePick1 p eq′
    where
    casePick1 : rp c ≡ pick1 P → reactR c ≡ bads m → halt (pick1 P) ≢ true
    casePick1 refl eq′ with length (r2l c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢bads eq′)
    ... | yes′ _ = ⊥-elim (does≢bads eq′)
  go (get _ _ _) _ _ = λ ()
  go (cover _ _) _ _ = λ ()
  go (iget _ _ _) _ _ = λ ()
  go (mget _ _ _) _ _ = λ ()

-- A reception names its head. `takePay`, `takeLab`, `takeBit`, and
-- `takeArm` read that head. The other side either appends to this
-- queue or dequeues the opposite queue, so the head stays, and the
-- same read is still the bad one.

badMsg : ∀ {c} → Act c → Maybe Msg
badMsg (does _ _) = nothing
badMsg waits = nothing
badMsg (bads m) = just m

bads-inj : ∀ {c m m'} → bads {c} m ≡ bads m' → m ≡ m'
bads-inj eq = just-inj′ (cong badMsg eq)

data BadL (P : Proc) (ρ : Idx) (m : Msg) : Set where
  bget : ∀ {A x Q} → P ≡ get A x Q → takePay ρ A m ≡ tbad → BadL P ρ m
  bcov : ∀ {Q R} → P ≡ cover Q R → takeLab m ≡ lbad → BadL P ρ m
  big  : ∀ {x Q R} → P ≡ iget x Q R → takeBit m ≡ bbad → BadL P ρ m
  bmg  : ∀ {A x ps} → P ≡ mget A x ps → takeArm ρ A ps m ≡ abad → BadL P ρ m

data BadR (P : Proc) (ρ : Idx) (m : Msg) : Set where
  rget : ∀ {A x Q} → P ≡ get A x Q → takePay ρ A m ≡ tbad → BadR P ρ m
  rcov : ∀ {Q R} → P ≡ cover Q R → takeLab m ≡ lbad → BadR P ρ m
  rig  : ∀ {x Q R} → P ≡ iget x Q R → takeBit m ≡ bbad → BadR P ρ m
  rmg  : ∀ {A x ps} → P ≡ mget A x ps → takeArm ρ A ps m ≡ abad → BadR P ρ m

moveL : ∀ {P P' ρ ρ' m} → P ≡ P' → ρ ≡ ρ' → BadL P ρ m → BadL P' ρ' m
moveL refl refl b = b

moveR : ∀ {P P' ρ ρ' m} → P ≡ P' → ρ ≡ ρ' → BadR P ρ m → BadR P' ρ' m
moveR refl refl b = b

from-bads-l : ∀ {c m} → reactL c ≡ bads m →
              Σ (List Msg) (λ rest → r2l c ≡ m ∷ rest × BadL (lp c) (σ c) m)
from-bads-l {c} {m} bd = go (lp c) refl bd
  where
  Seen = Σ (List Msg) (λ rest → r2l c ≡ m ∷ rest × BadL (lp c) (σ c) m)
  go : (P : Proc) → lp c ≡ P → reactL c ≡ bads m → Seen
  go done p bd′ = caseDone p bd′
    where
    caseDone : lp c ≡ done → reactL c ≡ bads m → Seen
    caseDone refl bd′ = ⊥-elim (waits≢bads bd′)
  go stop p bd′ = caseStop p bd′
    where
    caseStop : lp c ≡ stop → reactL c ≡ bads m → Seen
    caseStop refl bd′ = ⊥-elim (waits≢bads bd′)
  go (put A v P) p bd′ = casePut p bd′
    where
    casePut : lp c ≡ put A v P → reactL c ≡ bads m → Seen
    casePut refl bd′ with length (l2r c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢bads bd′)
    ... | yes′ _ with sent? v
    ... | no′ _ = ⊥-elim (waits≢bads bd′)
    ... | yes′ _ = ⊥-elim (does≢bads bd′)
  go (pick0 P) p bd′ = casePick0 p bd′
    where
    casePick0 : lp c ≡ pick0 P → reactL c ≡ bads m → Seen
    casePick0 refl bd′ with length (l2r c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢bads bd′)
    ... | yes′ _ = ⊥-elim (does≢bads bd′)
  go (pick1 P) p bd′ = casePick1 p bd′
    where
    casePick1 : lp c ≡ pick1 P → reactL c ≡ bads m → Seen
    casePick1 refl bd′ with length (l2r c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢bads bd′)
    ... | yes′ _ = ⊥-elim (does≢bads bd′)
  go (get A x P) p bd′ = caseGet p bd′
    where
    caseGet : lp c ≡ get A x P → reactL c ≡ bads m → Seen
    caseGet refl bd′ = onQ (r2l c) refl bd′
      where
      onQ : (q : List Msg) → r2l c ≡ q → reactL c ≡ bads m → Seen
      onQ [] qeq bd′ = onEmpty qeq bd′
        where
        onEmpty : r2l c ≡ [] → reactL c ≡ bads m → Seen
        onEmpty refl bd′ = ⊥-elim (waits≢bads bd′)
      onQ (msg ∷ rest) qeq bd′ = onCons qeq bd′
        where
        onCons : r2l c ≡ msg ∷ rest → reactL c ≡ bads m → Seen
        onCons refl bd′ with takePay (σ c) A msg in teq
        ... | tpay _ = ⊥-elim (does≢bads bd′)
        ... | tbad rewrite sym (bads-inj bd′) = rest , refl , bget refl teq
  go (cover P Q) p bd′ = caseCov p bd′
    where
    caseCov : lp c ≡ cover P Q → reactL c ≡ bads m → Seen
    caseCov refl bd′ = onQ (r2l c) refl bd′
      where
      onQ : (q : List Msg) → r2l c ≡ q → reactL c ≡ bads m → Seen
      onQ [] qeq bd′ = onEmpty qeq bd′
        where
        onEmpty : r2l c ≡ [] → reactL c ≡ bads m → Seen
        onEmpty refl bd′ = ⊥-elim (waits≢bads bd′)
      onQ (lab false ∷ rest) qeq bd′ = on0 qeq bd′
        where
        on0 : r2l c ≡ lab false ∷ rest → reactL c ≡ bads m → Seen
        on0 refl bd′ = ⊥-elim (does≢bads bd′)
      onQ (lab true ∷ rest) qeq bd′ = on1 qeq bd′
        where
        on1 : r2l c ≡ lab true ∷ rest → reactL c ≡ bads m → Seen
        on1 refl bd′ = ⊥-elim (does≢bads bd′)
      onQ (pay w ca ∷ rest) qeq bd′ = onPay qeq bd′
        where
        onPay : r2l c ≡ pay w ca ∷ rest → reactL c ≡ bads m → Seen
        onPay refl bd′ rewrite sym (bads-inj bd′) = rest , refl , bcov refl refl
  go (iget x P Q) p bd′ = caseIg p bd′
    where
    caseIg : lp c ≡ iget x P Q → reactL c ≡ bads m → Seen
    caseIg refl bd′ = onQ (r2l c) refl bd′
      where
      onQ : (q : List Msg) → r2l c ≡ q → reactL c ≡ bads m → Seen
      onQ [] qeq bd′ = onEmpty qeq bd′
        where
        onEmpty : r2l c ≡ [] → reactL c ≡ bads m → Seen
        onEmpty refl bd′ = ⊥-elim (waits≢bads bd′)
      onQ (lab b ∷ rest) qeq bd′ = onLab qeq bd′
        where
        onLab : r2l c ≡ lab b ∷ rest → reactL c ≡ bads m → Seen
        onLab refl bd′ rewrite sym (bads-inj bd′) = rest , refl , big refl refl
      onQ (pay w ca ∷ rest) qeq bd′ = onPay qeq bd′
        where
        onPay : r2l c ≡ pay w ca ∷ rest → reactL c ≡ bads m → Seen
        onPay refl bd′ with ty≟ w bit in teq
        ... | no′ _ rewrite sym (bads-inj bd′) =
          rest , refl , big refl (takeBit-no teq)
        ... | yes′ _ with asBit ca in beq
        ... | nothing rewrite sym (bads-inj bd′) =
          rest , refl , big refl (takeBit-none teq beq)
        ... | just b0 = ⊥-elim (does≢bads bd′)
        ... | just b1 = ⊥-elim (does≢bads bd′)
  go (mget A x ps) p bd′ = caseMg p bd′
    where
    caseMg : lp c ≡ mget A x ps → reactL c ≡ bads m → Seen
    caseMg refl bd′ = onQ (r2l c) refl bd′
      where
      onQ : (q : List Msg) → r2l c ≡ q → reactL c ≡ bads m → Seen
      onQ [] qeq bd′ = onEmpty qeq bd′
        where
        onEmpty : r2l c ≡ [] → reactL c ≡ bads m → Seen
        onEmpty refl bd′ = ⊥-elim (waits≢bads bd′)
      onQ (lab b ∷ rest) qeq bd′ = onLab qeq bd′
        where
        onLab : r2l c ≡ lab b ∷ rest → reactL c ≡ bads m → Seen
        onLab refl bd′ rewrite sym (bads-inj bd′) = rest , refl , bmg refl refl
      onQ (pay w ca ∷ rest) qeq bd′ = onPay qeq bd′
        where
        onPay : r2l c ≡ pay w ca ∷ rest → reactL c ≡ bads m → Seen
        onPay refl bd′ with ty≟ (applyTy (σ c) A) w in teq
        ... | no′ _ rewrite sym (bads-inj bd′) =
          rest , refl , bmg refl (takeArm-no {ρ = σ c} {A = A} {w = w} {ca = ca} {ps = ps} teq)
        ... | yes′ _ with armOfCar ca ps in aeq
        ... | nothing rewrite sym (bads-inj bd′) =
          rest , refl , bmg refl (takeArm-none {ρ = σ c} {A = A} {w = w} {ca = ca} {ps = ps} teq aeq)
        ... | just _ = ⊥-elim (does≢bads bd′)

from-bads-r : ∀ {c m} → reactR c ≡ bads m →
              Σ (List Msg) (λ rest → l2r c ≡ m ∷ rest × BadR (rp c) (τ c) m)
from-bads-r {c} {m} bd = go (rp c) refl bd
  where
  Seen = Σ (List Msg) (λ rest → l2r c ≡ m ∷ rest × BadR (rp c) (τ c) m)
  go : (P : Proc) → rp c ≡ P → reactR c ≡ bads m → Seen
  go done p bd′ = caseDone p bd′
    where
    caseDone : rp c ≡ done → reactR c ≡ bads m → Seen
    caseDone refl bd′ = ⊥-elim (waits≢bads bd′)
  go stop p bd′ = caseStop p bd′
    where
    caseStop : rp c ≡ stop → reactR c ≡ bads m → Seen
    caseStop refl bd′ = ⊥-elim (waits≢bads bd′)
  go (put A v P) p bd′ = casePut p bd′
    where
    casePut : rp c ≡ put A v P → reactR c ≡ bads m → Seen
    casePut refl bd′ with length (r2l c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢bads bd′)
    ... | yes′ _ with sent? v
    ... | no′ _ = ⊥-elim (waits≢bads bd′)
    ... | yes′ _ = ⊥-elim (does≢bads bd′)
  go (pick0 P) p bd′ = casePick0 p bd′
    where
    casePick0 : rp c ≡ pick0 P → reactR c ≡ bads m → Seen
    casePick0 refl bd′ with length (r2l c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢bads bd′)
    ... | yes′ _ = ⊥-elim (does≢bads bd′)
  go (pick1 P) p bd′ = casePick1 p bd′
    where
    casePick1 : rp c ≡ pick1 P → reactR c ≡ bads m → Seen
    casePick1 refl bd′ with length (r2l c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢bads bd′)
    ... | yes′ _ = ⊥-elim (does≢bads bd′)
  go (get A x P) p bd′ = caseGet p bd′
    where
    caseGet : rp c ≡ get A x P → reactR c ≡ bads m → Seen
    caseGet refl bd′ = onQ (l2r c) refl bd′
      where
      onQ : (q : List Msg) → l2r c ≡ q → reactR c ≡ bads m → Seen
      onQ [] qeq bd′ = onEmpty qeq bd′
        where
        onEmpty : l2r c ≡ [] → reactR c ≡ bads m → Seen
        onEmpty refl bd′ = ⊥-elim (waits≢bads bd′)
      onQ (msg ∷ rest) qeq bd′ = onCons qeq bd′
        where
        onCons : l2r c ≡ msg ∷ rest → reactR c ≡ bads m → Seen
        onCons refl bd′ with takePay (τ c) A msg in teq
        ... | tpay _ = ⊥-elim (does≢bads bd′)
        ... | tbad rewrite sym (bads-inj bd′) = rest , refl , rget refl teq
  go (cover P Q) p bd′ = caseCov p bd′
    where
    caseCov : rp c ≡ cover P Q → reactR c ≡ bads m → Seen
    caseCov refl bd′ = onQ (l2r c) refl bd′
      where
      onQ : (q : List Msg) → l2r c ≡ q → reactR c ≡ bads m → Seen
      onQ [] qeq bd′ = onEmpty qeq bd′
        where
        onEmpty : l2r c ≡ [] → reactR c ≡ bads m → Seen
        onEmpty refl bd′ = ⊥-elim (waits≢bads bd′)
      onQ (lab false ∷ rest) qeq bd′ = on0 qeq bd′
        where
        on0 : l2r c ≡ lab false ∷ rest → reactR c ≡ bads m → Seen
        on0 refl bd′ = ⊥-elim (does≢bads bd′)
      onQ (lab true ∷ rest) qeq bd′ = on1 qeq bd′
        where
        on1 : l2r c ≡ lab true ∷ rest → reactR c ≡ bads m → Seen
        on1 refl bd′ = ⊥-elim (does≢bads bd′)
      onQ (pay w ca ∷ rest) qeq bd′ = onPay qeq bd′
        where
        onPay : l2r c ≡ pay w ca ∷ rest → reactR c ≡ bads m → Seen
        onPay refl bd′ rewrite sym (bads-inj bd′) = rest , refl , rcov refl refl
  go (iget x P Q) p bd′ = caseIg p bd′
    where
    caseIg : rp c ≡ iget x P Q → reactR c ≡ bads m → Seen
    caseIg refl bd′ = onQ (l2r c) refl bd′
      where
      onQ : (q : List Msg) → l2r c ≡ q → reactR c ≡ bads m → Seen
      onQ [] qeq bd′ = onEmpty qeq bd′
        where
        onEmpty : l2r c ≡ [] → reactR c ≡ bads m → Seen
        onEmpty refl bd′ = ⊥-elim (waits≢bads bd′)
      onQ (lab b ∷ rest) qeq bd′ = onLab qeq bd′
        where
        onLab : l2r c ≡ lab b ∷ rest → reactR c ≡ bads m → Seen
        onLab refl bd′ rewrite sym (bads-inj bd′) = rest , refl , rig refl refl
      onQ (pay w ca ∷ rest) qeq bd′ = onPay qeq bd′
        where
        onPay : l2r c ≡ pay w ca ∷ rest → reactR c ≡ bads m → Seen
        onPay refl bd′ with ty≟ w bit in teq
        ... | no′ _ rewrite sym (bads-inj bd′) =
          rest , refl , rig refl (takeBit-no teq)
        ... | yes′ _ with asBit ca in beq
        ... | nothing rewrite sym (bads-inj bd′) =
          rest , refl , rig refl (takeBit-none teq beq)
        ... | just b0 = ⊥-elim (does≢bads bd′)
        ... | just b1 = ⊥-elim (does≢bads bd′)
  go (mget A x ps) p bd′ = caseMg p bd′
    where
    caseMg : rp c ≡ mget A x ps → reactR c ≡ bads m → Seen
    caseMg refl bd′ = onQ (l2r c) refl bd′
      where
      onQ : (q : List Msg) → l2r c ≡ q → reactR c ≡ bads m → Seen
      onQ [] qeq bd′ = onEmpty qeq bd′
        where
        onEmpty : l2r c ≡ [] → reactR c ≡ bads m → Seen
        onEmpty refl bd′ = ⊥-elim (waits≢bads bd′)
      onQ (lab b ∷ rest) qeq bd′ = onLab qeq bd′
        where
        onLab : l2r c ≡ lab b ∷ rest → reactR c ≡ bads m → Seen
        onLab refl bd′ rewrite sym (bads-inj bd′) = rest , refl , rmg refl refl
      onQ (pay w ca ∷ rest) qeq bd′ = onPay qeq bd′
        where
        onPay : l2r c ≡ pay w ca ∷ rest → reactR c ≡ bads m → Seen
        onPay refl bd′ with ty≟ (applyTy (τ c) A) w in teq
        ... | no′ _ rewrite sym (bads-inj bd′) =
          rest , refl , rmg refl (takeArm-no {ρ = τ c} {A = A} {w = w} {ca = ca} {ps = ps} teq)
        ... | yes′ _ with armOfCar ca ps in aeq
        ... | nothing rewrite sym (bads-inj bd′) =
          rest , refl , rmg refl (takeArm-none {ρ = τ c} {A = A} {w = w} {ca = ca} {ps = ps} teq aeq)
        ... | just _ = ⊥-elim (does≢bads bd′)

to-bads-l : ∀ {c m extra} → r2l c ≡ m ∷ extra → BadL (lp c) (σ c) m →
            reactL c ≡ bads m
to-bads-l {c} {m} {extra} q (bget {A} {x} {Q} eq tb) = replayGet eq q tb
  where
  replayGet : lp c ≡ get A x Q → r2l c ≡ m ∷ extra →
              takePay (σ c) A m ≡ tbad → reactL c ≡ bads m
  replayGet refl refl tb = onM m refl tb
    where
    onM : (msg : Msg) → m ≡ msg → takePay (σ c) A m ≡ tbad →
          reactL c ≡ bads m
    onM (lab b) eq′ tb′ = onLab eq′
      where
      onLab : m ≡ lab b → reactL c ≡ bads m
      onLab refl = refl
    onM (pay w ca) eq′ tb′ = onPay eq′ tb′
      where
      onPay : m ≡ pay w ca → takePay (σ c) A m ≡ tbad → reactL c ≡ bads m
      onPay refl tb′ with ty≟ (applyTy (σ c) A) w
      ... | no′ _ = refl
      ... | yes′ _ = ⊥-elim (tbad≢tpay (sym tb′))
to-bads-l {c} {m} {extra} q (bcov {Q} {R} eq tb) = replayCov eq q tb
  where
  replayCov : lp c ≡ cover Q R → r2l c ≡ m ∷ extra →
              takeLab m ≡ lbad → reactL c ≡ bads m
  replayCov refl refl tb = onM m refl tb
    where
    onM : (msg : Msg) → m ≡ msg → takeLab m ≡ lbad → reactL c ≡ bads m
    onM (pay w ca) eq′ tb′ = onPay eq′
      where
      onPay : m ≡ pay w ca → reactL c ≡ bads m
      onPay refl = refl
    onM (lab false) eq′ tb′ = on0 eq′ tb′
      where
      on0 : m ≡ lab false → takeLab m ≡ lbad → reactL c ≡ bads m
      on0 refl tb′ = ⊥-elim (no0 tb′)
        where
        no0 : l0 ≡ lbad → ⊥
        no0 ()
    onM (lab true) eq′ tb′ = on1 eq′ tb′
      where
      on1 : m ≡ lab true → takeLab m ≡ lbad → reactL c ≡ bads m
      on1 refl tb′ = ⊥-elim (no1 tb′)
        where
        no1 : l1 ≡ lbad → ⊥
        no1 ()
to-bads-l {c} {m} {extra} q (big {x} {Q} {R} eq tb) = replayBit eq q tb
  where
  replayBit : lp c ≡ iget x Q R → r2l c ≡ m ∷ extra →
              takeBit m ≡ bbad → reactL c ≡ bads m
  replayBit refl refl tb = onM m refl tb
    where
    onM : (msg : Msg) → m ≡ msg → takeBit m ≡ bbad → reactL c ≡ bads m
    onM (lab b) eq′ tb′ = onLab eq′
      where
      onLab : m ≡ lab b → reactL c ≡ bads m
      onLab refl = refl
    onM (pay w ca) eq′ tb′ = onPay eq′ tb′
      where
      onPay : m ≡ pay w ca → takeBit m ≡ bbad → reactL c ≡ bads m
      onPay refl tb′ with ty≟ w bit
      ... | no′ _ = refl
      ... | yes′ _ with asBit ca
      ... | nothing = refl
      ... | just b0 = ⊥-elim (no0 tb′)
        where
        no0 : bb0 ca ≡ bbad → ⊥
        no0 ()
      ... | just b1 = ⊥-elim (no1 tb′)
        where
        no1 : bb1 ca ≡ bbad → ⊥
        no1 ()
to-bads-l {c} {m} {extra} q (bmg {A} {x} {ps} eq tb) = replayArm eq q tb
  where
  replayArm : lp c ≡ mget A x ps → r2l c ≡ m ∷ extra →
              takeArm (σ c) A ps m ≡ abad → reactL c ≡ bads m
  replayArm refl refl tb = onM m refl tb
    where
    onM : (msg : Msg) → m ≡ msg → takeArm (σ c) A ps m ≡ abad →
          reactL c ≡ bads m
    onM (lab b) eq′ tb′ = onLab eq′
      where
      onLab : m ≡ lab b → reactL c ≡ bads m
      onLab refl = refl
    onM (pay w ca) eq′ tb′ = onPay eq′ tb′
      where
      onPay : m ≡ pay w ca → takeArm (σ c) A ps m ≡ abad → reactL c ≡ bads m
      onPay refl tb′ with ty≟ (applyTy (σ c) A) w
      ... | no′ _ = refl
      ... | yes′ _ with armOfCar ca ps
      ... | nothing = refl
      ... | just (R , le) = ⊥-elim (noJust tb′)
        where
        noJust : aarm R ca le ≡ abad → ⊥
        noJust ()

to-bads-r : ∀ {c m extra} → l2r c ≡ m ∷ extra → BadR (rp c) (τ c) m →
            reactR c ≡ bads m
to-bads-r {c} {m} {extra} q (rget {A} {x} {Q} eq tb) = replayGet eq q tb
  where
  replayGet : rp c ≡ get A x Q → l2r c ≡ m ∷ extra →
              takePay (τ c) A m ≡ tbad → reactR c ≡ bads m
  replayGet refl refl tb = onM m refl tb
    where
    onM : (msg : Msg) → m ≡ msg → takePay (τ c) A m ≡ tbad →
          reactR c ≡ bads m
    onM (lab b) eq′ tb′ = onLab eq′
      where
      onLab : m ≡ lab b → reactR c ≡ bads m
      onLab refl = refl
    onM (pay w ca) eq′ tb′ = onPay eq′ tb′
      where
      onPay : m ≡ pay w ca → takePay (τ c) A m ≡ tbad → reactR c ≡ bads m
      onPay refl tb′ with ty≟ (applyTy (τ c) A) w
      ... | no′ _ = refl
      ... | yes′ _ = ⊥-elim (tbad≢tpay (sym tb′))
to-bads-r {c} {m} {extra} q (rcov {Q} {R} eq tb) = replayCov eq q tb
  where
  replayCov : rp c ≡ cover Q R → l2r c ≡ m ∷ extra →
              takeLab m ≡ lbad → reactR c ≡ bads m
  replayCov refl refl tb = onM m refl tb
    where
    onM : (msg : Msg) → m ≡ msg → takeLab m ≡ lbad → reactR c ≡ bads m
    onM (pay w ca) eq′ tb′ = onPay eq′
      where
      onPay : m ≡ pay w ca → reactR c ≡ bads m
      onPay refl = refl
    onM (lab false) eq′ tb′ = on0 eq′ tb′
      where
      on0 : m ≡ lab false → takeLab m ≡ lbad → reactR c ≡ bads m
      on0 refl tb′ = ⊥-elim (no0 tb′)
        where
        no0 : l0 ≡ lbad → ⊥
        no0 ()
    onM (lab true) eq′ tb′ = on1 eq′ tb′
      where
      on1 : m ≡ lab true → takeLab m ≡ lbad → reactR c ≡ bads m
      on1 refl tb′ = ⊥-elim (no1 tb′)
        where
        no1 : l1 ≡ lbad → ⊥
        no1 ()
to-bads-r {c} {m} {extra} q (rig {x} {Q} {R} eq tb) = replayBit eq q tb
  where
  replayBit : rp c ≡ iget x Q R → l2r c ≡ m ∷ extra →
              takeBit m ≡ bbad → reactR c ≡ bads m
  replayBit refl refl tb = onM m refl tb
    where
    onM : (msg : Msg) → m ≡ msg → takeBit m ≡ bbad → reactR c ≡ bads m
    onM (lab b) eq′ tb′ = onLab eq′
      where
      onLab : m ≡ lab b → reactR c ≡ bads m
      onLab refl = refl
    onM (pay w ca) eq′ tb′ = onPay eq′ tb′
      where
      onPay : m ≡ pay w ca → takeBit m ≡ bbad → reactR c ≡ bads m
      onPay refl tb′ with ty≟ w bit
      ... | no′ _ = refl
      ... | yes′ _ with asBit ca
      ... | nothing = refl
      ... | just b0 = ⊥-elim (no0 tb′)
        where
        no0 : bb0 ca ≡ bbad → ⊥
        no0 ()
      ... | just b1 = ⊥-elim (no1 tb′)
        where
        no1 : bb1 ca ≡ bbad → ⊥
        no1 ()
to-bads-r {c} {m} {extra} q (rmg {A} {x} {ps} eq tb) = replayArm eq q tb
  where
  replayArm : rp c ≡ mget A x ps → l2r c ≡ m ∷ extra →
              takeArm (τ c) A ps m ≡ abad → reactR c ≡ bads m
  replayArm refl refl tb = onM m refl tb
    where
    onM : (msg : Msg) → m ≡ msg → takeArm (τ c) A ps m ≡ abad →
          reactR c ≡ bads m
    onM (lab b) eq′ tb′ = onLab eq′
      where
      onLab : m ≡ lab b → reactR c ≡ bads m
      onLab refl = refl
    onM (pay w ca) eq′ tb′ = onPay eq′ tb′
      where
      onPay : m ≡ pay w ca → takeArm (τ c) A ps m ≡ abad → reactR c ≡ bads m
      onPay refl tb′ with ty≟ (applyTy (τ c) A) w
      ... | no′ _ = refl
      ... | yes′ _ with armOfCar ca ps
      ... | nothing = refl
      ... | just (R , le) = ⊥-elim (noJust tb′)
        where
        noJust : aarm R ca le ≡ abad → ⊥
        noJust ()

-- A right step keeps the left process, the left index, and the head
-- of the queue the left receives on. A send appends. A receive dequeues
-- the other queue.
head-kept-r : ∀ {c e lt m rest} →
              reactR c ≡ does e lt →
              r2l c ≡ m ∷ rest →
              lp e ≡ lp c × σ e ≡ σ c × Σ (List Msg) (λ extra → r2l e ≡ m ∷ extra)
head-kept-r {c} {e} {lt} {m} {rest} pr q = go (rp c) refl pr
  where
  Tri : Set
  Tri = lp e ≡ lp c × σ e ≡ σ c × Σ (List Msg) (λ extra → r2l e ≡ m ∷ extra)
  unchanged : ∀ {e'} → lp e' ≡ lp c → σ e' ≡ σ c → r2l e' ≡ r2l c →
              e' ≡ e → Tri
  unchanged lp≡ σ≡ rq≡ e≡ rewrite e≡ = lp≡ , σ≡ , (rest , trans rq≡ q)
  snoced : ∀ {e'} (msg : Msg) → lp e' ≡ lp c → σ e' ≡ σ c →
           r2l e' ≡ snoc (r2l c) msg → e' ≡ e → Tri
  snoced msg lp≡ σ≡ rq≡ e≡ rewrite e≡ | q = lp≡ , σ≡ , (snoc rest msg , rq≡)
  go : (P : Proc) → rp c ≡ P → reactR c ≡ does e lt → Tri
  go done eq pr′ = caseDone eq pr′
    where
    caseDone : rp c ≡ done → reactR c ≡ does e lt → Tri
    caseDone refl pr′ = ⊥-elim (waits≢does pr′)
  go stop eq pr′ = caseStop eq pr′
    where
    caseStop : rp c ≡ stop → reactR c ≡ does e lt → Tri
    caseStop refl pr′ = ⊥-elim (waits≢does pr′)
  go (put A v P) eq pr′ = casePut eq pr′
    where
    casePut : rp c ≡ put A v P → reactR c ≡ does e lt → Tri
    casePut refl pr′ with length (r2l c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢does pr′)
    ... | yes′ _ with sent? v
    ... | no′ _ = ⊥-elim (waits≢does pr′)
    ... | yes′ _ =
      snoced {e' = afterPutR c v P} (mkPayR c v) refl refl refl (does-tgt pr′)
  go (pick0 P) eq pr′ = casePick0 eq pr′
    where
    casePick0 : rp c ≡ pick0 P → reactR c ≡ does e lt → Tri
    casePick0 refl pr′ with length (r2l c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢does pr′)
    ... | yes′ _ =
      snoced {e' = afterLabR c false P} (lab false) refl refl refl (does-tgt pr′)
  go (pick1 P) eq pr′ = casePick1 eq pr′
    where
    casePick1 : rp c ≡ pick1 P → reactR c ≡ does e lt → Tri
    casePick1 refl pr′ with length (r2l c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢does pr′)
    ... | yes′ _ =
      snoced {e' = afterLabR c true P} (lab true) refl refl refl (does-tgt pr′)
  go (get A x P) eq pr′ = caseGet eq pr′
    where
    caseGet : rp c ≡ get A x P → reactR c ≡ does e lt → Tri
    caseGet refl pr′ = onQ (l2r c) refl pr′
      where
      onQ : (qs : List Msg) → l2r c ≡ qs → reactR c ≡ does e lt → Tri
      onQ [] qeq pr′ = onEmpty qeq pr′
        where
        onEmpty : l2r c ≡ [] → reactR c ≡ does e lt → Tri
        onEmpty refl pr′ = ⊥-elim (waits≢does pr′)
      onQ (msg ∷ xs) qeq pr′ = onCons qeq pr′
        where
        onCons : l2r c ≡ msg ∷ xs → reactR c ≡ does e lt → Tri
        onCons refl pr′ with takePay (τ c) A msg
        ... | tbad = ⊥-elim (bads≢does pr′)
        ... | tpay ca =
          unchanged {e' = afterGetR c x P xs ca} refl refl refl (does-tgt pr′)
  go (cover P Q) eq pr′ = caseCov eq pr′
    where
    caseCov : rp c ≡ cover P Q → reactR c ≡ does e lt → Tri
    caseCov refl pr′ = onQ (l2r c) refl pr′
      where
      onQ : (qs : List Msg) → l2r c ≡ qs → reactR c ≡ does e lt → Tri
      onQ [] qeq pr′ = onEmpty qeq pr′
        where
        onEmpty : l2r c ≡ [] → reactR c ≡ does e lt → Tri
        onEmpty refl pr′ = ⊥-elim (waits≢does pr′)
      onQ (lab false ∷ xs) qeq pr′ = on0 qeq pr′
        where
        on0 : l2r c ≡ lab false ∷ xs → reactR c ≡ does e lt → Tri
        on0 refl pr′ =
          unchanged {e' = afterCovR c P xs} refl refl refl (does-tgt pr′)
      onQ (lab true ∷ xs) qeq pr′ = on1 qeq pr′
        where
        on1 : l2r c ≡ lab true ∷ xs → reactR c ≡ does e lt → Tri
        on1 refl pr′ =
          unchanged {e' = afterCovR c Q xs} refl refl refl (does-tgt pr′)
      onQ (pay w ca ∷ xs) qeq pr′ = onBad qeq pr′
        where
        onBad : l2r c ≡ pay w ca ∷ xs → reactR c ≡ does e lt → Tri
        onBad refl pr′ = ⊥-elim (bads≢does pr′)
  go (iget x P Q) eq pr′ = caseIg eq pr′
    where
    caseIg : rp c ≡ iget x P Q → reactR c ≡ does e lt → Tri
    caseIg refl pr′ = onQ (l2r c) refl pr′
      where
      onQ : (qs : List Msg) → l2r c ≡ qs → reactR c ≡ does e lt → Tri
      onQ [] qeq pr′ = onEmpty qeq pr′
        where
        onEmpty : l2r c ≡ [] → reactR c ≡ does e lt → Tri
        onEmpty refl pr′ = ⊥-elim (waits≢does pr′)
      onQ (lab b ∷ xs) qeq pr′ = onLab qeq pr′
        where
        onLab : l2r c ≡ lab b ∷ xs → reactR c ≡ does e lt → Tri
        onLab refl pr′ = ⊥-elim (bads≢does pr′)
      onQ (pay w ca0 ∷ xs) qeq pr′ = onPay qeq pr′
        where
        onPay : l2r c ≡ pay w ca0 ∷ xs → reactR c ≡ does e lt → Tri
        onPay refl pr′ with ty≟ w bit
        ... | no′ _ = ⊥-elim (bads≢does pr′)
        ... | yes′ _ with asBit ca0
        ... | nothing = ⊥-elim (bads≢does pr′)
        ... | just b0 =
          unchanged {e' = afterGetR c x P xs ca0} refl refl refl (does-tgt pr′)
        ... | just b1 =
          unchanged {e' = afterGetR c x Q xs ca0} refl refl refl (does-tgt pr′)
  go (mget A x ps) eq pr′ = caseMg eq pr′
    where
    caseMg : rp c ≡ mget A x ps → reactR c ≡ does e lt → Tri
    caseMg refl pr′ = onQ (l2r c) refl pr′
      where
      onQ : (qs : List Msg) → l2r c ≡ qs → reactR c ≡ does e lt → Tri
      onQ [] qeq pr′ = onEmpty qeq pr′
        where
        onEmpty : l2r c ≡ [] → reactR c ≡ does e lt → Tri
        onEmpty refl pr′ = ⊥-elim (waits≢does pr′)
      onQ (lab b ∷ xs) qeq pr′ = onLab qeq pr′
        where
        onLab : l2r c ≡ lab b ∷ xs → reactR c ≡ does e lt → Tri
        onLab refl pr′ = ⊥-elim (bads≢does pr′)
      onQ (pay w ca0 ∷ xs) qeq pr′ = onPay qeq pr′
        where
        onPay : l2r c ≡ pay w ca0 ∷ xs → reactR c ≡ does e lt → Tri
        onPay refl pr′ with ty≟ (applyTy (τ c) A) w
        ... | no′ _ = ⊥-elim (bads≢does pr′)
        ... | yes′ _ with armOfCar ca0 ps
        ... | nothing = ⊥-elim (bads≢does pr′)
        ... | just (R , _) =
          unchanged {e' = afterGetR c x R xs ca0} refl refl refl (does-tgt pr′)

-- A left step keeps the right process, the right index, and the head
-- of the queue the right receives on.
head-kept-l : ∀ {c e lt m rest} →
              reactL c ≡ does e lt →
              l2r c ≡ m ∷ rest →
              rp e ≡ rp c × τ e ≡ τ c × Σ (List Msg) (λ extra → l2r e ≡ m ∷ extra)
head-kept-l {c} {e} {lt} {m} {rest} pr q = go (lp c) refl pr
  where
  Tri : Set
  Tri = rp e ≡ rp c × τ e ≡ τ c × Σ (List Msg) (λ extra → l2r e ≡ m ∷ extra)
  unchanged : ∀ {e'} → rp e' ≡ rp c → τ e' ≡ τ c → l2r e' ≡ l2r c →
              e' ≡ e → Tri
  unchanged rp≡ τ≡ rq≡ e≡ rewrite e≡ = rp≡ , τ≡ , (rest , trans rq≡ q)
  snoced : ∀ {e'} (msg : Msg) → rp e' ≡ rp c → τ e' ≡ τ c →
           l2r e' ≡ snoc (l2r c) msg → e' ≡ e → Tri
  snoced msg rp≡ τ≡ rq≡ e≡ rewrite e≡ | q = rp≡ , τ≡ , (snoc rest msg , rq≡)
  go : (P : Proc) → lp c ≡ P → reactL c ≡ does e lt → Tri
  go done eq pr′ = caseDone eq pr′
    where
    caseDone : lp c ≡ done → reactL c ≡ does e lt → Tri
    caseDone refl pr′ = ⊥-elim (waits≢does pr′)
  go stop eq pr′ = caseStop eq pr′
    where
    caseStop : lp c ≡ stop → reactL c ≡ does e lt → Tri
    caseStop refl pr′ = ⊥-elim (waits≢does pr′)
  go (put A v P) eq pr′ = casePut eq pr′
    where
    casePut : lp c ≡ put A v P → reactL c ≡ does e lt → Tri
    casePut refl pr′ with length (l2r c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢does pr′)
    ... | yes′ _ with sent? v
    ... | no′ _ = ⊥-elim (waits≢does pr′)
    ... | yes′ _ =
      snoced {e' = afterPutL c v P} (mkPayL c v) refl refl refl (does-tgt pr′)
  go (pick0 P) eq pr′ = casePick0 eq pr′
    where
    casePick0 : lp c ≡ pick0 P → reactL c ≡ does e lt → Tri
    casePick0 refl pr′ with length (l2r c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢does pr′)
    ... | yes′ _ =
      snoced {e' = afterLabL c false P} (lab false) refl refl refl (does-tgt pr′)
  go (pick1 P) eq pr′ = casePick1 eq pr′
    where
    casePick1 : lp c ≡ pick1 P → reactL c ≡ does e lt → Tri
    casePick1 refl pr′ with length (l2r c) <? cap c
    ... | no′ _ = ⊥-elim (waits≢does pr′)
    ... | yes′ _ =
      snoced {e' = afterLabL c true P} (lab true) refl refl refl (does-tgt pr′)
  go (get A x P) eq pr′ = caseGet eq pr′
    where
    caseGet : lp c ≡ get A x P → reactL c ≡ does e lt → Tri
    caseGet refl pr′ = onQ (r2l c) refl pr′
      where
      onQ : (qs : List Msg) → r2l c ≡ qs → reactL c ≡ does e lt → Tri
      onQ [] qeq pr′ = onEmpty qeq pr′
        where
        onEmpty : r2l c ≡ [] → reactL c ≡ does e lt → Tri
        onEmpty refl pr′ = ⊥-elim (waits≢does pr′)
      onQ (msg ∷ xs) qeq pr′ = onCons qeq pr′
        where
        onCons : r2l c ≡ msg ∷ xs → reactL c ≡ does e lt → Tri
        onCons refl pr′ with takePay (σ c) A msg
        ... | tbad = ⊥-elim (bads≢does pr′)
        ... | tpay ca =
          unchanged {e' = afterGetL c x P xs ca} refl refl refl (does-tgt pr′)
  go (cover P Q) eq pr′ = caseCov eq pr′
    where
    caseCov : lp c ≡ cover P Q → reactL c ≡ does e lt → Tri
    caseCov refl pr′ = onQ (r2l c) refl pr′
      where
      onQ : (qs : List Msg) → r2l c ≡ qs → reactL c ≡ does e lt → Tri
      onQ [] qeq pr′ = onEmpty qeq pr′
        where
        onEmpty : r2l c ≡ [] → reactL c ≡ does e lt → Tri
        onEmpty refl pr′ = ⊥-elim (waits≢does pr′)
      onQ (lab false ∷ xs) qeq pr′ = on0 qeq pr′
        where
        on0 : r2l c ≡ lab false ∷ xs → reactL c ≡ does e lt → Tri
        on0 refl pr′ =
          unchanged {e' = afterCovL c P xs} refl refl refl (does-tgt pr′)
      onQ (lab true ∷ xs) qeq pr′ = on1 qeq pr′
        where
        on1 : r2l c ≡ lab true ∷ xs → reactL c ≡ does e lt → Tri
        on1 refl pr′ =
          unchanged {e' = afterCovL c Q xs} refl refl refl (does-tgt pr′)
      onQ (pay w ca ∷ xs) qeq pr′ = onBad qeq pr′
        where
        onBad : r2l c ≡ pay w ca ∷ xs → reactL c ≡ does e lt → Tri
        onBad refl pr′ = ⊥-elim (bads≢does pr′)
  go (iget x P Q) eq pr′ = caseIg eq pr′
    where
    caseIg : lp c ≡ iget x P Q → reactL c ≡ does e lt → Tri
    caseIg refl pr′ = onQ (r2l c) refl pr′
      where
      onQ : (qs : List Msg) → r2l c ≡ qs → reactL c ≡ does e lt → Tri
      onQ [] qeq pr′ = onEmpty qeq pr′
        where
        onEmpty : r2l c ≡ [] → reactL c ≡ does e lt → Tri
        onEmpty refl pr′ = ⊥-elim (waits≢does pr′)
      onQ (lab b ∷ xs) qeq pr′ = onLab qeq pr′
        where
        onLab : r2l c ≡ lab b ∷ xs → reactL c ≡ does e lt → Tri
        onLab refl pr′ = ⊥-elim (bads≢does pr′)
      onQ (pay w ca0 ∷ xs) qeq pr′ = onPay qeq pr′
        where
        onPay : r2l c ≡ pay w ca0 ∷ xs → reactL c ≡ does e lt → Tri
        onPay refl pr′ with ty≟ w bit
        ... | no′ _ = ⊥-elim (bads≢does pr′)
        ... | yes′ _ with asBit ca0
        ... | nothing = ⊥-elim (bads≢does pr′)
        ... | just b0 =
          unchanged {e' = afterGetL c x P xs ca0} refl refl refl (does-tgt pr′)
        ... | just b1 =
          unchanged {e' = afterGetL c x Q xs ca0} refl refl refl (does-tgt pr′)
  go (mget A x ps) eq pr′ = caseMg eq pr′
    where
    caseMg : lp c ≡ mget A x ps → reactL c ≡ does e lt → Tri
    caseMg refl pr′ = onQ (r2l c) refl pr′
      where
      onQ : (qs : List Msg) → r2l c ≡ qs → reactL c ≡ does e lt → Tri
      onQ [] qeq pr′ = onEmpty qeq pr′
        where
        onEmpty : r2l c ≡ [] → reactL c ≡ does e lt → Tri
        onEmpty refl pr′ = ⊥-elim (waits≢does pr′)
      onQ (lab b ∷ xs) qeq pr′ = onLab qeq pr′
        where
        onLab : r2l c ≡ lab b ∷ xs → reactL c ≡ does e lt → Tri
        onLab refl pr′ = ⊥-elim (bads≢does pr′)
      onQ (pay w ca0 ∷ xs) qeq pr′ = onPay qeq pr′
        where
        onPay : r2l c ≡ pay w ca0 ∷ xs → reactL c ≡ does e lt → Tri
        onPay refl pr′ with ty≟ (applyTy (σ c) A) w
        ... | no′ _ = ⊥-elim (bads≢does pr′)
        ... | yes′ _ with armOfCar ca0 ps
        ... | nothing = ⊥-elim (bads≢does pr′)
        ... | just (R , _) =
          unchanged {e' = afterGetL c x R xs ca0} refl refl refl (does-tgt pr′)

keep-bad-l : ∀ {c m e lt} → reactL c ≡ bads m → reactR c ≡ does e lt →
             reactL e ≡ bads m
keep-bad-l bd pr with from-bads-l bd
... | rest , q , b with head-kept-r pr q
... | lp≡ , σ≡ , extra , qe = to-bads-l qe (moveL (sym lp≡) (sym σ≡) b)

keep-bad-r : ∀ {c m e lt} → reactR c ≡ bads m → reactL c ≡ does e lt →
             reactR e ≡ bads m
keep-bad-r bd pr with from-bads-r bd
... | rest , q , b with head-kept-l pr q
... | rp≡ , τ≡ , extra , qe = to-bads-r qe (moveR (sym rp≡) (sym τ≡) b)

stuck-bads-l : ∀ {c m} → reactL c ≡ bads m →
               (reactR c ≡ waits) ⊎ Σ Msg (λ m' → reactR c ≡ bads m') →
               Stuck c
stuck-bads-l {c} bd right =
  not-halt-l (bads-live-l bd) , blocked
  where
  blocked : (d : Conf) → ¬ (c ↦ d)
  blocked d st with ↦-side st
  ... | onL _ q = bads≢does (trans (sym bd) q)
  ... | onR _ q = noright q right
    where
    noright : ∀ {d lt} → reactR c ≡ does d lt →
              (reactR c ≡ waits) ⊎ Σ Msg (λ m' → reactR c ≡ bads m') → ⊥
    noright q (inj₁ p) = waits≢does (trans (sym p) q)
    noright q (inj₂ (_ , p)) = bads≢does (trans (sym p) q)

stuck-bads-r : ∀ {c m} → reactL c ≡ waits → reactR c ≡ bads m → Stuck c
stuck-bads-r {c} left bd =
  not-halt-r (bads-live-r bd) , blocked
  where
  blocked : (d : Conf) → ¬ (c ↦ d)
  blocked d st with ↦-side st
  ... | onL _ q = waits≢does (trans (sym left) q)
  ... | onR _ q = bads≢does (trans (sym bd) q)

no-step-zero : ∀ {c d} → measure c ≤ nzero → ¬ (c ↦ d)
no-step-zero le st = notBoth (↦-shrink st) le

still-recv : ∀ {c m} → reactL c ≡ bads m → classify c ≡ isRecv m sideL
still-recv {c} eq = cong (λ a → merge a (reactR c)) eq

class-from-bad-r : ∀ {c m} → reactR c ≡ bads m →
                   Σ Msg (λ m' → Σ Side (λ s → classify c ≡ isRecv m' s))
class-from-bad-r {c} {m} eq with reactL c in eqL
... | bads mL = mL , sideL , refl
... | does e lt = m , sideR , cong (merge (does e lt)) eq
... | waits = m , sideR , cong (merge waits) eq

-- `checkN` is `checkC` on `classify`. Rewriting that class inside
-- `checkN` is ill-typed: the equality argument of `checkC` mentions
-- `classify`. Matching `refl` unifies the class, and the two calls
-- are then the same term.
same-kind : ∀ {c n} {le : measure c ≤ n} {cl : Class c} →
            (eq : classify c ≡ cl) →
            kind (checkC n c le cl eq) ≡ kind (checkN n c le)
same-kind refl = refl

recv≢yes : is-recv ≢ is-yes
recv≢yes ()

bad≢yes : ∀ {c f} → kind (bad {c} f) ≢ is-yes
bad≢yes {f = freception _ _} ()
bad≢yes {f = forphan} ()
bad≢yes {f = fdead} ()

package : ∀ {c e} → c ↦ e → Σ Conf (λ d → Reach↦ e d × Stuck d) →
          Σ Conf (λ d → Reach↦ c d × Stuck d)
package st (d , r , sk) = d , ρthere st r , sk

-- `subst` along `x ≡ z` sends `refl` to that proof. Both sides of the
-- equality are variables, so `refl` unifies them.
push≡ : ∀ {A : Set} {x y : A} (p : x ≡ y) →
        subst (λ z → x ≡ z) p refl ≡ p
push≡ refl = refl

pairEq : ∀ {A : Set} {B : A → Set} {x y : A} {p : B x} {q : B y} →
         (e : x ≡ y) → subst B e p ≡ q → (x , p) ≡ (y , q)
pairEq refl refl = refl

-- `subst` along `sym p` sends `p` back to `refl`.
back : ∀ {A : Set} {x y : A} (p : x ≡ y) →
       subst (λ z → x ≡ z) (sym p) p ≡ refl
back refl = refl

-- `checkC` on a reception is `is-recv` at either fuel. The proof that
-- the class is that reception is not inspected.
kind-recv : (n : ℕ) (c : Conf) (le : measure c ≤ n) →
            ∀ {m s} → (eq : classify c ≡ isRecv m s) →
            kind (checkC n c le (isRecv m s) eq) ≡ is-recv
kind-recv nzero c le eq = refl
kind-recv (nsuc _) c le eq = refl

-- `checkC` on `isFinal` is `is-yes` at either fuel.
kind-final : (n : ℕ) (c : Conf) (le : measure c ≤ n) →
             ∀ {a b hp hq} → (eq : classify c ≡ isFinal a b hp hq) →
             kind (checkC n c le (isFinal a b hp hq) eq) ≡ is-yes
kind-final nzero c le eq = refl
kind-final (nsuc _) c le eq = refl

-- `checkN` is `checkC` on `classify` at `refl`. The pair keeps the
-- proof beside the class, `back` sends that proof to `refl`, and
-- `subst` moves the kind. The fuel stays the explicit `n`: the two
-- `checkC` terms are not required to be the same term.
to-checkN : ∀ {c} (n : ℕ) (le : measure c ≤ n) {cl : Class c} →
            (eq : classify c ≡ cl) {K : Kind} →
            kind (checkC n c le cl eq) ≡ K →
            kind (checkN n c le) ≡ K
to-checkN {c} n le {cl} eq {K} h = subst stepKind (toClass eq) h
  where
  stepKind : Σ (Class c) (λ cl′ → classify c ≡ cl′) → Set
  stepKind (cl′ , q) = kind (checkC n c le cl′ q) ≡ K
  toClass : (eq′ : classify c ≡ cl) → (cl , eq′) ≡ (classify c , refl)
  toClass eq′ =
    pairEq {A = Class c} {B = λ cl′ → classify c ≡ cl′}
           {x = cl} {y = classify c} {p = eq′} {q = refl}
           (sym eq′)
           (back {A = Class c} {x = classify c} {y = cl} eq′)

recv-refused : ∀ {c m s} (n : ℕ) (le : measure c ≤ n) →
               classify c ≡ isRecv m s →
               kind (checkN n c le) ≢ is-yes
recv-refused {c} n le eq p =
  recv≢yes (trans (sym (to-checkN n le eq (kind-recv n c le eq))) p)

recv-of-l : ∀ {c m} (n : ℕ) (le : measure c ≤ n) → reactL c ≡ bads m →
            kind (checkN n c le) ≢ is-yes
recv-of-l n le bd = recv-refused n le (still-recv bd)

recv-of-r : ∀ {c m} (n : ℕ) (le : measure c ≤ n) → reactR c ≡ bads m →
            kind (checkN n c le) ≢ is-yes
recv-of-r n le bd with class-from-bad-r bd
... | _ , _ , cl = recv-refused n le cl

final-yes : (n : ℕ) (c : Conf) (le : measure c ≤ n) →
            ∀ {a b hp hq} → classify c ≡ isFinal a b hp hq →
            kind (checkN n c le) ≡ is-yes
final-yes n c le eq = to-checkN n le eq (kind-final n c le eq)

list-∷≢[] : ∀ {A : Set} {x : A} {xs ys : List A} → xs ≡ x ∷ ys → xs ≢ []
list-∷≢[] eq eq0 = empty≢cons (trans (sym eq0) eq)
  where
  empty≢cons : ∀ {A : Set} {x : A} {ys : List A} → [] ≡ x ∷ ys → ⊥
  empty≢cons ()

-- The search is structural on an upper bound of the process size, the
-- same bound `checkN` uses. The size is computed from the two processes,
-- so it is not a subterm of the configuration, and the recursion follows
-- the bound. A step drops the size, and `boundNext` fits the target
-- under the predecessor.
--
-- The acts are arguments. A `with` on `reactL` is ill-typed in a goal
-- that mentions `checkN`: `checkC` carries `classify c ≡ cl`, and that
-- equality mentions `reactL`.
refuse-go : (n : ℕ) (c : Conf) (le : measure c ≤ n) →
            kind (checkN n c le) ≢ is-yes →
            Σ Conf (λ d → Reach↦ c d × Stuck d)

onActs : (n : ℕ) (c : Conf) (le : measure c ≤ n) →
         kind (checkN n c le) ≢ is-yes →
         (aL aR : Act c) → reactL c ≡ aL → reactR c ≡ aR →
         Σ Conf (λ d → Reach↦ c d × Stuck d)

refuse-go n c le ¬yes = onActs n c le ¬yes (reactL c) (reactR c) refl refl

onActs nzero c le ¬yes (does _ lt) _ _ _ = ⊥-elim (notBoth lt le)
onActs nzero c le ¬yes waits (does _ lt) _ _ = ⊥-elim (notBoth lt le)
onActs nzero c le ¬yes (bads _) (does _ lt) _ _ = ⊥-elim (notBoth lt le)

onActs (nsuc n) c le ¬yes (does c1 lt1) (does c2 lt2) eqL eqR
  with checkN n c1 (boundNext lt1 le) in r1
     | checkN n c2 (boundNext lt2 le) in r2
... | bad f | _ =
  package (fromL eqL) (refuse-go n c1 (boundNext lt1 le) (noL r1))
  where
  noL : checkN n c1 (boundNext lt1 le) ≡ bad f →
        kind (checkN n c1 (boundNext lt1 le)) ≢ is-yes
  noL eq p = bad≢yes (trans (sym (cong kind eq)) p)
... | ok _ | bad f =
  package (fromR eqR) (refuse-go n c2 (boundNext lt2 le) (noR r2))
  where
  noR : checkN n c2 (boundNext lt2 le) ≡ bad f →
        kind (checkN n c2 (boundNext lt2 le)) ≢ is-yes
  noR eq p = bad≢yes (trans (sym (cong kind eq)) p)
... | ok s1 | ok s2 =
  ⊥-elim (¬yes (trans (sym (same-kind {n = nsuc n} {le = le} (two-go eqL eqR)))
                      (two-at r1 r2 (two-go eqL eqR))))
  where
  two-go : reactL c ≡ does c1 lt1 → reactR c ≡ does c2 lt2 →
           classify c ≡ isGo c1 lt1 ((c2 , lt2) ∷ [])
  two-go p q = cong₂ merge p q
  two-at : checkN n c1 (boundNext lt1 le) ≡ ok s1 →
           checkN n c2 (boundNext lt2 le) ≡ ok s2 →
           (eq : classify c ≡ isGo c1 lt1 ((c2 , lt2) ∷ [])) →
           kind (checkC (nsuc n) c le (isGo c1 lt1 ((c2 , lt2) ∷ [])) eq)
             ≡ is-yes
  two-at e1 e2 eq =
    subst (λ r → kind (nextGo n c le c1 lt1 ((c2 , lt2) ∷ []) eq r) ≡ is-yes)
          (sym e1)
          (subst (λ r → kind (onOne c1 lt1 c2 lt2 eq s1 r) ≡ is-yes)
                 (sym e2)
                 refl)

onActs (nsuc n) c le ¬yes (does c1 lt1) waits eqL eqR
  with checkN n c1 (boundNext lt1 le) in r1
... | bad f =
  package (fromL eqL) (refuse-go n c1 (boundNext lt1 le) (noWait r1))
  where
  noWait : checkN n c1 (boundNext lt1 le) ≡ bad f →
           kind (checkN n c1 (boundNext lt1 le)) ≢ is-yes
  noWait eq p = bad≢yes (trans (sym (cong kind eq)) p)
... | ok s1 =
  ⊥-elim (¬yes (trans (sym (same-kind {n = nsuc n} {le = le} (one-l eqL eqR)))
                      (one-at r1 (one-l eqL eqR))))
  where
  one-l : reactL c ≡ does c1 lt1 → reactR c ≡ waits →
          classify c ≡ isGo c1 lt1 []
  one-l p q = cong₂ merge p q
  one-at : checkN n c1 (boundNext lt1 le) ≡ ok s1 →
           (eq : classify c ≡ isGo c1 lt1 []) →
           kind (checkC (nsuc n) c le (isGo c1 lt1 []) eq) ≡ is-yes
  one-at e1 eq =
    subst (λ r → kind (nextGo n c le c1 lt1 [] eq r) ≡ is-yes) (sym e1) refl

onActs (nsuc n) c le ¬yes (does e lt) (bads _) eqL eqR =
  package (fromL eqL)
    (refuse-go n e (boundNext lt le)
      (recv-of-r n (boundNext lt le) (keep-bad-r eqR eqL)))

onActs (nsuc n) c le ¬yes waits (does c2 lt2) eqL eqR
  with checkN n c2 (boundNext lt2 le) in r2
... | bad f =
  package (fromR eqR) (refuse-go n c2 (boundNext lt2 le) (noLeft r2))
  where
  noLeft : checkN n c2 (boundNext lt2 le) ≡ bad f →
           kind (checkN n c2 (boundNext lt2 le)) ≢ is-yes
  noLeft eq p = bad≢yes (trans (sym (cong kind eq)) p)
... | ok s2 =
  ⊥-elim (¬yes (trans (sym (same-kind {n = nsuc n} {le = le} (one-r eqL eqR)))
                      (one-at r2 (one-r eqL eqR))))
  where
  one-r : reactL c ≡ waits → reactR c ≡ does c2 lt2 →
          classify c ≡ isGo c2 lt2 []
  one-r p q = cong₂ merge p q
  one-at : checkN n c2 (boundNext lt2 le) ≡ ok s2 →
           (eq : classify c ≡ isGo c2 lt2 []) →
           kind (checkC (nsuc n) c le (isGo c2 lt2 []) eq) ≡ is-yes
  one-at e2 eq =
    subst (λ r → kind (nextGo n c le c2 lt2 [] eq r) ≡ is-yes) (sym e2) refl

onActs (nsuc n) c le ¬yes (bads _) (does e lt) eqL eqR =
  package (fromR eqR)
    (refuse-go n e (boundNext lt le)
      (recv-of-l n (boundNext lt le) (keep-bad-l eqL eqR)))

onActs n c le ¬yes waits (bads _) eqL eqR =
  c , ρhere , stuck-bads-r eqL eqR
onActs n c le ¬yes (bads _) waits eqL eqR =
  c , ρhere , stuck-bads-l eqL (inj₁ eqR)
onActs n c le ¬yes (bads _) (bads m) eqL eqR =
  c , ρhere , stuck-bads-l eqL (inj₂ (m , eqR))

onActs n c le ¬yes waits waits eqL eqR =
  byIdle eqL eqR (halt? (lp c)) (halt? (rp c)) (l2r c) (r2l c)
        refl refl refl refl
  where
  byIdle : reactL c ≡ waits → reactR c ≡ waits →
           (hL : Maybe (halt (lp c) ≡ true))
           (hR : Maybe (halt (rp c) ≡ true))
           (lq rq : List Msg) →
           halt? (lp c) ≡ hL → halt? (rp c) ≡ hR →
           l2r c ≡ lq → r2l c ≡ rq →
           Σ Conf (λ d → Reach↦ c d × Stuck d)
  byIdle p q (just hp) (just hq) [] [] eL eR qL qR =
    ⊥-elim (¬yes (final-yes n c le (trans (to-idle p q) (idle-final eL eR qL qR))))
    where
    to-idle : reactL c ≡ waits → reactR c ≡ waits → classify c ≡ idle c
    to-idle p′ q′ =
      trans (cong (λ a → merge a (reactR c)) p′) (cong (merge waits) q′)
    idle-final : (eL : halt? (lp c) ≡ just hp) (eR : halt? (rp c) ≡ just hq)
                 (qLl : l2r c ≡ []) (qRr : r2l c ≡ []) →
                 idle c ≡ isFinal qLl qRr hp hq
    idle-final eL eR qLl qRr =
      trans s1 (trans s2 (trans s3 (trans s4 refl)))
      where
      s1 : idle c ≡
           idleOn c (just hp) (halt? (rp c)) (l2r c) (r2l c) refl refl
      s1 = cong (λ h → idleOn c h (halt? (rp c)) (l2r c) (r2l c) refl refl) eL
      s2 : idleOn c (just hp) (halt? (rp c)) (l2r c) (r2l c) refl refl ≡
           idleOn c (just hp) (just hq) (l2r c) (r2l c) refl refl
      s2 = cong (λ h → idleOn c (just hp) h (l2r c) (r2l c) refl refl) eR
      applyL : Σ (List Msg) (λ lq → l2r c ≡ lq) → Class c
      applyL (lq , q) = idleOn c (just hp) (just hq) lq (r2l c) q refl
      s3 : idleOn c (just hp) (just hq) (l2r c) (r2l c) refl refl ≡
           idleOn c (just hp) (just hq) [] (r2l c) qLl refl
      s3 = cong applyL (pairEq qLl (push≡ qLl))
      applyR : Σ (List Msg) (λ rq → r2l c ≡ rq) → Class c
      applyR (rq , q) = idleOn c (just hp) (just hq) [] rq qLl q
      s4 : idleOn c (just hp) (just hq) [] (r2l c) qLl refl ≡
           idleOn c (just hp) (just hq) [] [] qLl qRr
      s4 = cong applyR (pairEq qRr (push≡ qRr))
  byIdle p q (just _) (just _) [] (m ∷ ms) _ _ _ qR =
    c , ρhere , queue-r (list-∷≢[] qR) , no-↦-waits p q
  byIdle p q (just _) (just _) (m ∷ ms) _ _ _ qL _ =
    c , ρhere , queue-l (list-∷≢[] qL) , no-↦-waits p q
  byIdle p q (just _) nothing _ _ _ eR _ _ =
    c , ρhere , not-halt-r (halt?≢ eR) , no-↦-waits p q
  byIdle p q nothing _ _ _ eL _ _ _ =
    c , ρhere , not-halt-l (halt?≢ eL) , no-↦-waits p q

refuse-stuck : ∀ k P Q → kind (check (init k P Q)) ≢ is-yes →
               Σ Conf (λ d → Reach↦ (init k P Q) d × Stuck d)
refuse-stuck k P Q ¬yes =
  refuse-go (measure (init k P Q)) (init k P Q) ≤-refl ¬yes
