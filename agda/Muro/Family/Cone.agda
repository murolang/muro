------------------------------------------------------------------------
-- Cone-of-influence smaller-model reduction and safety soundness theorem.
--
-- Stated over the unified keyed-family step relation (`Muro.Family.Unified`).
-- Given a family `fam` and a closed cone `cut` (keeping a subset of per-key
-- kinds and once steps, closed over the target kind of every kept
-- `for every key` step), the cone-reduced model drops all instances of
-- dropped kinds (shrinking the instance count to `keepRows cut (rows s)`),
-- drops dropped once steps, drops dropped blockers from rules and revert
-- guards, and adds the three over-approximations of `Muro.Family.Graph`:
--   1. `cArriveHeld`: a kept instance whose rule lost a dropped blocker
--      (`isLoose`) may arrive held even when unblocked in the smaller model.
--   2. `cGhost`: a key with dropped instances (`ghostKey`) may become a
--      member while the key set is open.
--   3. `cSeal`: `sealOnce` may fire when the key set is closed, matching
--      the seal side-effect of a dropped resolve or give-up.
--
-- Main theorems (all under --safe --without-K):
-- - `sim-init`                    : initial states are related by `Sim`
-- - `sim-step`                    : every full step maps to 0 or 1 cone step
-- - `sim-reach`                   : every reachable full state is simulated
-- - `sim-row-count` / `sim-shrink`: cone keeps only kept instances (≤ full)
-- - `sim-sat→` / `sim-sat←`       : every `ConeProp` agrees on related states
-- - `cone-always-sound`           : `always P` on cone implies `always P` on full
-- - `cone-always-sound-unbounded` : same directly over `Unified.Reach`
-- - `cone-obligation-sound`       : `for every key` obligation transfers too
-- - `cone-obligation-sound-unbounded`: same directly over `Unified.Reach`
------------------------------------------------------------------------

{-# OPTIONS --safe --without-K #-}

module Muro.Family.Cone where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; T; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties
  using (_≟_; _<?_; ≤-refl; <⇒≤; <⇒≱; m<n⇒m<1+n; n<1+n; <⇒≢; m≤n⇒m≤1+n)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; ⌊_⌋)

open import Muro.Family.Unified

------------------------------------------------------------------------
-- List filtering and size shrinking helpers.
------------------------------------------------------------------------

filterB : ∀ {A : Set} → (A → Bool) → List A → List A
filterB p []       = []
filterB p (x ∷ xs) = if p x then x ∷ filterB p xs else filterB p xs

length-filterB≤ : ∀ {A : Set} (p : A → Bool) (xs : List A) → length (filterB p xs) ≤ length xs
length-filterB≤ p []       = z≤n
length-filterB≤ p (x ∷ xs) with p x
... | true  = s≤s (length-filterB≤ p xs)
... | false = m≤n⇒m≤1+n (length-filterB≤ p xs)

filterB-any-back : ∀ {A : Set} {p : A → Bool} {xs : List A} {x : A} →
                   Any (_≡ x) (filterB p xs) → Any (_≡ x) xs × p x ≡ true
filterB-any-back {xs = []} ()
filterB-any-back {p = p} {x ∷ xs} m with p x in eq
... | true with m
...   | here refl = here refl , eq
...   | there mt  = let ma , pa = filterB-any-back mt in there ma , pa
filterB-any-back {p = p} {x ∷ xs} m | false =
  let ma , pa = filterB-any-back m in there ma , pa

filterB-any-fwd : ∀ {A : Set} {p : A → Bool} {xs : List A} {x : A} →
                  Any (_≡ x) xs → p x ≡ true → Any (_≡ x) (filterB p xs)
filterB-any-fwd {p = p} {x ∷ xs} (here refl) px rewrite px = here refl
filterB-any-fwd {p = p} {x ∷ xs} (there mt)  px with p x
... | true  = there (filterB-any-fwd mt px)
... | false = filterB-any-fwd mt px

filterB-elem-false : ∀ (p : ℕ → Bool) (n : ℕ) (xs : List ℕ) →
                     elem n xs ≡ false → elem n (filterB p xs) ≡ false
filterB-elem-false p n []       _  = refl
filterB-elem-false p n (x ∷ xs) eq with n ≟ x
... | yes _ = ⊥-elim (true≢false eq)
... | no ¬e with p x
...   | true  rewrite nat-no n x ¬e = filterB-elem-false p n xs eq
...   | false = filterB-elem-false p n xs eq

anyDropped : (ℕ → Bool) → List ℕ → Bool
anyDropped p []       = false
anyDropped p (x ∷ xs) = not (p x) ∨ anyDropped p xs

not-anyDropped : ∀ p xs → anyDropped p xs ≡ false →
                 ∀ x → Any (_≡ x) xs → p x ≡ true
not-anyDropped p []       _  x ()
not-anyDropped p (y ∷ ys) eq x (here refl) with p y | eq
... | true  | _ = refl
... | false | ()
not-anyDropped p (y ∷ ys) eq x (there mt) =
  not-anyDropped p ys (proj₂ (∨-false-elim eq)) x mt

filterB-id-all : ∀ p xs → anyDropped p xs ≡ false → filterB p xs ≡ xs
filterB-id-all p []       _  = refl
filterB-id-all p (x ∷ xs) eq with p x | eq
... | true  | eq' = cong (x ∷_) (filterB-id-all p xs eq')
... | false | ()

------------------------------------------------------------------------
-- Cone cut and cone-reduced family specification.
------------------------------------------------------------------------

record Cut (fam : Fam) : Set where
  constructor mkCut
  field
    keepKind   : ℕ → Bool
    keepOnce   : ℕ → Bool
    keepKeySet : Bool
    closedOnce : ∀ o B → keepOnce o ≡ true → onceSpec fam o ≡ just (oForEvery B) →
                 keepKind B ≡ true × keepKeySet ≡ true
    keySetOk   : keepKeySet ≡ true → hasHeldOnce fam ≡ true

open Cut public

shrinkRule : ∀ {fam} → Cut fam → HoldRule → HoldRule
shrinkRule _   rNever          = rNever
shrinkRule _   rEarlier        = rEarlier
shrinkRule _   rAny            = rAny
shrinkRule cut (rNamed ws uk uo) =
  rNamed (filterB (keepKind cut) ws)
         (filterB (keepKind cut) uk)
         (filterB (keepOnce cut) uo)

coneFam : (fam : Fam) → Cut fam → Fam
coneFam fam cut = record
  { mayRevert       = mayRevert fam
  ; mayRedeliver    = mayRedeliver fam
  ; restampOnRevert = restampOnRevert fam
  ; ruleOf          = λ kd → shrinkRule cut (ruleOf fam kd)
  ; oneWayKind      = oneWayKind fam
  ; onceSpec        = λ o → if keepOnce cut o then onceSpec fam o else nothing
  ; oneWayOnce      = oneWayOnce fam
  ; hasHeldOnce     = keepKeySet cut
  ; heldOnceOk      = hho-ok
  ; noSelfUntil     = nsu-ok
  }
  where
    hho-ok : ∀ o B → (if keepOnce cut o then onceSpec fam o else nothing) ≡ just (oForEvery B) →
             keepKeySet cut ≡ true
    hho-ok o B eq with keepOnce cut o in ko
    ... | true  = proj₂ (closedOnce cut o B ko eq)
    ... | false = ⊥-elim (no-just eq)
      where
        no-just : nothing ≡ just (oForEvery B) → ⊥
        no-just ()

    nsu-ok : ∀ kd → elem kd (untilKindsOf (shrinkRule cut (ruleOf fam kd))) ≡ false
    nsu-ok kd with ruleOf fam kd | noSelfUntil fam kd
    ... | rNever          | _  = refl
    ... | rEarlier        | _  = refl
    ... | rAny            | _  = refl
    ... | rNamed _ uk _   | eq = filterB-elem-false (keepKind cut) kd uk eq

isLooseRule : ∀ {fam} → Cut fam → (ℕ → Bool) → ℕ → HoldRule → Bool
isLooseRule _   _  _ rNever           = false
isLooseRule _   gk k rEarlier         = gk k
isLooseRule _   gk k rAny             = gk k
isLooseRule cut _  _ (rNamed ws uk uo) =
  anyDropped (keepKind cut) ws ∨ anyDropped (keepKind cut) uk ∨ anyDropped (keepOnce cut) uo

isLoose : (fam : Fam) → Cut fam → (ℕ → Bool) → ℕ → ℕ → Bool
isLoose fam cut gk k kd = isLooseRule cut gk k (ruleOf fam kd)

keepRows : ∀ {fam} → Cut fam → List Row → List Row
keepRows cut rs = filterB (λ r → keepKind cut (kind r)) rs

------------------------------------------------------------------------
-- Cone-reduced step relation and full step with ghost coverage.
------------------------------------------------------------------------

-- A step of the full family whose dropped arrivals satisfy `ghostKey`.
-- Setting `ghostKey = λ _ → true` embeds every `Unified.Step`.
data FullStep (fam : Fam) (cut : Cut fam) (gk : ℕ → Bool) : UState → Act → UState → Set where
  fs-step : ∀ {s a s'} →
    Step fam s a s' →
    (∀ k kd ix → a ≡ actArrive k kd ix → keepKind cut kd ≡ false → gk k ≡ true) →
    FullStep fam cut gk s a s'

data FullReach (fam : Fam) (cut : Cut fam) (gk : ℕ → Bool) : UState → Set where
  fr-init : FullReach fam cut gk (initState fam)
  fr-step : ∀ {s a s'} → FullReach fam cut gk s → FullStep fam cut gk s a s' → FullReach fam cut gk s'

reach→fullReach : ∀ {fam cut s} → Reach fam s → FullReach fam cut (λ _ → true) s
reach→fullReach r-init        = fr-init
reach→fullReach (r-step r st) = fr-step (reach→fullReach r) (fs-step st (λ _ _ _ _ _ → refl))

-- Cone-reduced transitions: every `Step (coneFam fam cut)` on kept kinds,
-- plus loose arrival into `pheld`, ghost key arrival, and ghost seal.
data ConeStep (fam : Fam) (cut : Cut fam) (gk : ℕ → Bool) : UState → UState → Set where

  cStep : ∀ {c a c'} →
    Step (coneFam fam cut) c a c' →
    (∀ k kd ix → a ≡ actArrive k kd ix → keepKind cut kd ≡ true) →
    ConeStep fam cut gk c c'

  cArriveHeld : ∀ {c k kd ix} →
    keepKind cut kd ≡ true →
    isLoose fam cut gk k kd ≡ true →
    (keepKeySet cut ≡ true → (closed c ≡ false) ⊎ T (elem k (members c))) →
    (∀ q → Any (_≡ q) (rows c) → ¬ (key q ≡ k × index q ≡ ix)) →
    opens? (coneFam fam cut) c k ix (next c) kd ≡ true →
    let ms' = if keepKeySet cut then addMember k (members c) else members c
        nr  = mkRow k ix (next c) kd pheld (tick c) (tick c)
    in ConeStep fam cut gk c (record c
         { rows    = nr ∷ rows c
         ; members = ms'
         ; tick    = suc (tick c)
         ; next    = suc (next c)
         })

  cGhost : ∀ {c k} →
    keepKeySet cut ≡ true →
    gk k ≡ true →
    closed c ≡ false →
    ConeStep fam cut gk c (record c
      { members = addMember k (members c)
      ; tick    = suc (tick c)
      })

  cSeal : ∀ {c} →
    keepKeySet cut ≡ true →
    closed c ≡ true →
    ConeStep fam cut gk c (record c
      { oncePhase = sealOnce (coneFam fam cut) true (members c) (facts c) (oncePhase c)
      ; tick      = suc (tick c)
      })

data ConeReach (fam : Fam) (cut : Cut fam) (gk : ℕ → Bool) : UState → Set where
  cr-init : ConeReach fam cut gk (initState (coneFam fam cut))
  cr-step : ∀ {c c'} → ConeReach fam cut gk c → ConeStep fam cut gk c c' → ConeReach fam cut gk c'

------------------------------------------------------------------------
-- ConeStep preserves UnifiedInv (coneFam fam cut).
------------------------------------------------------------------------

coneStep-inv : ∀ {fam cut gk c c'} →
               UnifiedInv (coneFam fam cut) c →
               ConeStep fam cut gk c c' →
               UnifiedInv (coneFam fam cut) c'
coneStep-inv inv (cStep st _) = step-inv inv st
coneStep-inv {fam} {cut} {gk} {c} inv (cArriveHeld {k = k} {kd = kd} {ix = ix} _ _ admit _ _) =
  mkInv below' dist' clk' fe' (onceFactExact inv) us' ous' oei'
  where
    nr  = mkRow k ix (next c) kd pheld (tick c) (tick c)
    rs' = nr ∷ rows c
    ms' = if keepKeySet cut then addMember k (members c) else members c

    below' : Below (suc (next c)) rs'
    below' _ (here refl) = n<1+n (next c)
    below' q (there mq)  = m<n⇒m<1+n (idsBelow inv q mq)

    freshId : ¬ Any (_≡ next c) (idsOf (rows c))
    freshId m = no-lt (go (rows c) (idsBelow inv) m)
      where
        go : ∀ qs → Below (next c) qs → Any (_≡ next c) (idsOf qs) → next c < next c
        go (q ∷ qs) bl (here eq)  = subst (_< next c) eq (bl q (here refl))
        go (q ∷ qs) bl (there mt) = go qs (λ p mp → bl p (there mp)) mt
        no-lt : next c < next c → ⊥
        no-lt lt = <⇒≢ lt refl

    dist' : Distinct (idsOf rs')
    dist' = freshId , idsDistinct inv

    clk' : Clock (suc (tick c)) rs'
    clk' _ (here refl) = n<1+n (tick c) , n<1+n (tick c)
    clk' q (there mq)  = let bn , oa = clockOk inv q mq in m<n⇒m<1+n bn , m<n⇒m<1+n oa

    fe' : FactExact rs' (facts c)
    fe' k' kd' =
      trans (factExact inv k' kd')
            (sym (cong (_∨ hasResolved (rows c) k' kd') (∧-false ⌊ k ≟ k' ⌋ ⌊ kd ≟ kd' ⌋)))
      where
        ∧-false : ∀ x y → x ∧ y ∧ false ≡ false
        ∧-false true  true  = refl
        ∧-false true  false = refl
        ∧-false false _     = refl

    us' : UntilSafe (coneFam fam cut) rs' (facts c)
    us' _ (here refl) ()
    us' q (there mq) ob B mem = untilSafe inv q mq ob B mem

    ous' : OnceUntilSafe (coneFam fam cut) rs' (onceFacts c)
    ous' _ (here refl) ()
    ous' q (there mq) ob o mem = onceUntilSafe inv q mq ob o mem

    oei' : OnceEveryInv (coneFam fam cut) (closed c) ms' (facts c) (oncePhase c)
    oei' o B spec op with onceEveryInv inv o B spec op
    ... | cl , mf = cl , mem-ok
      where
        hho : keepKeySet cut ≡ true
        hho = heldOnceOk (coneFam fam cut) o B spec

        inM : T (elem k (members c))
        inM with admit hho
        ... | inj₁ cf = ⊥-elim (true≢false (trans (sym cl) cf))
        ... | inj₂ tm = tm

        ms'-eq : ms' ≡ members c
        ms'-eq rewrite hho | T→≡true inM = refl

        mem-ok : ∀ k' → T (elem k' ms') → facts c k' B ≡ true
        mem-ok k' tk = mf k' (subst (λ z → T (elem k' z)) ms'-eq tk)
coneStep-inv {fam} {cut} {c = c} inv (cGhost {k = k} _ _ notCl) =
  mkInv (idsBelow inv) (idsDistinct inv) clk' (factExact inv) (onceFactExact inv)
        (untilSafe inv) (onceUntilSafe inv) oei'
  where
    clk' : Clock (suc (tick c)) (rows c)
    clk' q mq = let bn , oa = clockOk inv q mq in m<n⇒m<1+n bn , m<n⇒m<1+n oa

    oei' : OnceEveryInv (coneFam fam cut) (closed c) (addMember k (members c)) (facts c) (oncePhase c)
    oei' o B spec op =
      let cl , _ = onceEveryInv inv o B spec op
      in ⊥-elim (true≢false (trans (sym cl) notCl))
coneStep-inv {fam} {cut} {c = c} inv (cSeal _ isCl) =
  mkInv (idsBelow inv) (idsDistinct inv) clk' (factExact inv) ofe'
        (untilSafe inv) (onceUntilSafe inv) oei'
  where
    op' = sealOnce (coneFam fam cut) true (members c) (facts c) (oncePhase c)

    clk' : Clock (suc (tick c)) (rows c)
    clk' q mq = let bn , oa = clockOk inv q mq in m<n⇒m<1+n bn , m<n⇒m<1+n oa

    ofe' : OnceFactExact op' (onceFacts c)
    ofe' o = trans (onceFactExact inv o)
                   (sym (seal-isGRes (coneFam fam cut) true (members c) (facts c) (oncePhase c) o))

    oei0 : OnceEveryInv (coneFam fam cut) true (members c) (facts c) (oncePhase c)
    oei0 o B spec op =
      let _ , mf = onceEveryInv inv o B spec op
      in refl , mf

    oei' : OnceEveryInv (coneFam fam cut) (closed c) (members c) (facts c) op'
    oei' rewrite isCl =
      seal-onceEvery (coneFam fam cut) true (members c) (facts c) (oncePhase c) oei0

------------------------------------------------------------------------
-- Row-list correspondence and birth/open order simulation.
------------------------------------------------------------------------

record RowSim (r r' : Row) : Set where
  constructor mkRowSim
  field
    rsKey   : key r ≡ key r'
    rsIndex : index r ≡ index r'
    rsKind  : kind r ≡ kind r'
    rsPhase : phase r ≡ phase r'

open RowSim public

data RowListSim : List Row → List Row → Set where
  rls-nil  : RowListSim [] []
  rls-cons : ∀ {r r' rs rs'} → RowSim r r' → RowListSim rs rs' → RowListSim (r ∷ rs) (r' ∷ rs')

rls-length : ∀ {rs rs'} → RowListSim rs rs' → length rs' ≡ length rs
rls-length rls-nil           = refl
rls-length (rls-cons _ rest) = cong suc (rls-length rest)

data AtBoth : ∀ {rs rs'} → RowListSim rs rs' → Row → Row → Set where
  at-here  : ∀ {r r' rs rs'} {sim : RowSim r r'} {rest : RowListSim rs rs'} →
             AtBoth (rls-cons sim rest) r r'
  at-there : ∀ {x x' rs rs' r r'} {sim : RowSim x x'} {rest : RowListSim rs rs'} →
             AtBoth rest r r' → AtBoth (rls-cons sim rest) r r'

at-memL : ∀ {rs rs' r r'} {rls : RowListSim rs rs'} → AtBoth rls r r' → Any (_≡ r) rs
at-memL at-here      = here refl
at-memL (at-there m) = there (at-memL m)

at-memR : ∀ {rs rs' r r'} {rls : RowListSim rs rs'} → AtBoth rls r r' → Any (_≡ r') rs'
at-memR at-here      = here refl
at-memR (at-there m) = there (at-memR m)

at-sim : ∀ {rs rs' r r'} {rls : RowListSim rs rs'} → AtBoth rls r r' → RowSim r r'
at-sim (at-here {sim = sim}) = sim
at-sim (at-there m)          = at-sim m

at-fromL : ∀ {rs rs' r} (rls : RowListSim rs rs') → Any (_≡ r) rs →
           Σ Row (λ r' → AtBoth rls r r')
at-fromL rls-nil ()
at-fromL (rls-cons _ _)    (here refl) = _ , at-here
at-fromL (rls-cons _ rest) (there m)   =
  let r' , ab = at-fromL rest m in r' , at-there ab

at-fromR : ∀ {rs rs' r'} (rls : RowListSim rs rs') → Any (_≡ r') rs' →
           Σ Row (λ r → AtBoth rls r r')
at-fromR rls-nil ()
at-fromR (rls-cons _ _)    (here refl) = _ , at-here
at-fromR (rls-cons _ rest) (there m)   =
  let r , ab = at-fromR rest m in r , at-there ab

OrderSim : ∀ {rs rs'} → RowListSim rs rs' → Set
OrderSim rls =
  ∀ {r₁ r₁' r₂ r₂'} → AtBoth rls r₁ r₁' → AtBoth rls r₂ r₂' →
  (born r₁ ≤ openedAt r₂ → born r₁' ≤ openedAt r₂') ×
  (born r₁' ≤ openedAt r₂' → born r₁ ≤ openedAt r₂)

at-same-id : ∀ {rs rs' r₁ r₁' r₂ r₂'} {rls : RowListSim rs rs'} →
             Distinct (idsOf rs) → Distinct (idsOf rs') →
             AtBoth rls r₁ r₁' → AtBoth rls r₂ r₂' →
             (id r₁ ≡ id r₂ → id r₁' ≡ id r₂') × (id r₁' ≡ id r₂' → id r₁ ≡ id r₂)
at-same-id _ _ at-here at-here = (λ _ → refl) , (λ _ → refl)
at-same-id (frL , _) (frR , _) at-here (at-there m₂) =
  (λ eq → ⊥-elim (frL (subst (λ i → Any (_≡ i) (idsOf _)) (sym eq) (id-mem (at-memL m₂)))))
  , (λ eq → ⊥-elim (frR (subst (λ i → Any (_≡ i) (idsOf _)) (sym eq) (id-mem (at-memR m₂)))))
at-same-id (frL , _) (frR , _) (at-there m₁) at-here =
  (λ eq → ⊥-elim (frL (subst (λ i → Any (_≡ i) (idsOf _)) eq (id-mem (at-memL m₁)))))
  , (λ eq → ⊥-elim (frR (subst (λ i → Any (_≡ i) (idsOf _)) eq (id-mem (at-memR m₁)))))
at-same-id (_ , dL) (_ , dR) (at-there m₁) (at-there m₂) =
  at-same-id dL dR m₁ m₂

distinct-filterB : ∀ (p : Row → Bool) {rs} →
                   Distinct (idsOf rs) → Distinct (idsOf (filterB p rs))
distinct-filterB p {[]}     tt = tt
distinct-filterB p {r ∷ rs} (fresh , dist) with p r
... | false = distinct-filterB p dist
... | true  = (λ m → fresh (lift m)) , distinct-filterB p dist
  where
    lift : ∀ {x xs} → Any (_≡ x) (idsOf (filterB p xs)) → Any (_≡ x) (idsOf xs)
    lift {xs = []} ()
    lift {x} {y ∷ ys} m with p y
    ... | false = there (lift m)
    ... | true with m
    ...   | here eq  = here eq
    ...   | there mt = there (lift mt)

------------------------------------------------------------------------
-- The simulation relation between full state `s` and cone state `c`.
------------------------------------------------------------------------

record Sim (fam : Fam) (cut : Cut fam) (gk : ℕ → Bool) (s c : UState) : Set where
  constructor mkSim
  field
    invFull     : UnifiedInv fam s
    invCone     : UnifiedInv (coneFam fam cut) c
    rowMatch    : RowListSim (keepRows cut (rows s)) (rows c)
    orderMatch  : OrderSim rowMatch
    factMatch   : ∀ k kd → keepKind cut kd ≡ true → facts s k kd ≡ facts c k kd
    onceMatch   : ∀ o → keepOnce cut o ≡ true →
                  oncePhase s o ≡ oncePhase c o × onceFacts s o ≡ onceFacts c o
    keySetMatch : keepKeySet cut ≡ true →
                  closed s ≡ closed c × (∀ k → elem k (members s) ≡ elem k (members c))
    ghostCover  : ∀ r → Any (_≡ r) (rows s) → keepKind cut (kind r) ≡ false → gk (key r) ≡ true

open Sim public

-- Instance count shrinking: the cone state holds exactly the kept rows,
-- which is at most the full state's rows.
sim-row-count : ∀ {fam cut gk s c} → Sim fam cut gk s c →
                length (rows c) ≡ length (keepRows cut (rows s))
sim-row-count sim = rls-length (rowMatch sim)

sim-shrink : ∀ {fam cut gk s c} → Sim fam cut gk s c →
             length (rows c) ≤ length (rows s)
sim-shrink {cut = cut} {s = s} sim =
  subst (_≤ length (rows s)) (sym (sim-row-count sim))
        (length-filterB≤ (λ r → keepKind cut (kind r)) (rows s))

------------------------------------------------------------------------
-- Initial states are related by `Sim`.
------------------------------------------------------------------------

sim-init : ∀ fam cut gk → Sim fam cut gk (initState fam) (initState (coneFam fam cut))
sim-init fam cut gk = mkSim
  (init-inv fam)
  (init-inv (coneFam fam cut))
  rls-nil
  (λ ())
  (λ _ _ _ → refl)
  once-init
  (λ _ → refl , (λ _ → refl))
  (λ _ ())
  where
    once-init : ∀ o → keepOnce cut o ≡ true →
                initOncePhase fam o ≡ initOncePhase (coneFam fam cut) o × false ≡ false
    once-init o ko = go , refl
      where
        go : initOncePhase fam o ≡ initOncePhase (coneFam fam cut) o
        go rewrite ko with onceSpec fam o
        ... | just oUnheld       = refl
        ... | just (oForEvery _) = refl
        ... | nothing            = refl

------------------------------------------------------------------------
-- Member-list equivalence and `sealOnce` agreement.
------------------------------------------------------------------------

allMembersHave-ext : ∀ ms₁ ms₂ fs₁ fs₂ B →
  (∀ k → elem k ms₁ ≡ elem k ms₂) →
  (∀ k → fs₁ k B ≡ fs₂ k B) →
  allMembersHave ms₁ fs₁ B ≡ allMembersHave ms₂ fs₂ B
allMembersHave-ext ms₁ ms₂ fs₁ fs₂ B em ef with allMembersHave ms₁ fs₁ B in e₁ | allMembersHave ms₂ fs₂ B in e₂
... | true  | true  = refl
... | false | false = refl
... | true  | false =
  ⊥-elim (true≢false (trans (sym (allMembersHave-complete ms₂ fs₂ B
    (λ k tk₂ →
      let tk₁ = ≡true→T (trans (em k) (T→≡true tk₂))
      in trans (sym (ef k)) (allMembersHave-sound ms₁ fs₁ B e₁ k tk₁)))) e₂))
... | false | true  =
  ⊥-elim (true≢false (trans (sym (allMembersHave-complete ms₁ fs₁ B
    (λ k tk₁ →
      let tk₂ = ≡true→T (trans (sym (em k)) (T→≡true tk₁))
      in trans (ef k) (allMembersHave-sound ms₂ fs₂ B e₂ k tk₂)))) e₁))

elem-addMember : ∀ k ms x → elem x (addMember k ms) ≡ (⌊ x ≟ k ⌋ ∨ elem x ms)
elem-addMember k ms x with elem k ms in ek
... | true with x ≟ k
...   | yes refl = ek
...   | no _     = refl
elem-addMember k ms x | false with x ≟ k
...   | yes refl = refl
...   | no _     = refl

elem-dropMember : ∀ k ms x → elem x (dropMember k ms) ≡ (not ⌊ x ≟ k ⌋ ∧ elem x ms)
elem-dropMember k []       x with x ≟ k
... | yes _ = refl
... | no _  = refl
elem-dropMember k (y ∷ ys) x with y ≟ k
... | yes refl with x ≟ k
...   | yes refl = trans (elem-dropMember k ys k) (by-hit k)
  where
    by-hit : ∀ n → (not ⌊ n ≟ n ⌋ ∧ elem n ys) ≡ false
    by-hit n rewrite nat-yes n n refl = refl
...   | no ¬xk =
  trans (elem-dropMember k ys x)
        (cong (_∧ elem x ys) (cong not (nat-no x k ¬xk)))
elem-dropMember k (y ∷ ys) x | no ¬yk with x ≟ y
... | yes refl rewrite nat-no y k ¬yk = refl
... | no _     = elem-dropMember k ys x

sealOnce-agree : ∀ fam cut cl₁ cl₂ ms₁ ms₂ fs₁ fs₂ op₁ op₂ o →
  keepOnce cut o ≡ true →
  (keepKeySet cut ≡ true → cl₁ ≡ cl₂ × (∀ k → elem k ms₁ ≡ elem k ms₂)) →
  (∀ k kd → keepKind cut kd ≡ true → fs₁ k kd ≡ fs₂ k kd) →
  op₁ o ≡ op₂ o →
  sealOnce fam cl₁ ms₁ fs₁ op₁ o ≡ sealOnce (coneFam fam cut) cl₂ ms₂ fs₂ op₂ o
sealOnce-agree fam cut cl₁ cl₂ ms₁ ms₂ fs₁ fs₂ op₁ op₂ o ko ksm fm opEq
  rewrite ko | opEq with onceSpec fam o in eqsp
... | nothing          = refl
... | just oUnheld     = refl
... | just (oForEvery B) =
  let kB , kks = closedOnce cut o B ko eqsp
      ecl , em = ksm kks
  in go (op₂ o) cl₁ cl₂ ecl (allMembersHave-ext ms₁ ms₂ fs₁ fs₂ B em (λ k → fm k B kB))
  where
    go : ∀ ph c₁ c₂ → c₁ ≡ c₂ →
         allMembersHave ms₁ fs₁ B ≡ allMembersHave ms₂ fs₂ B →
         sealPhase (just (oForEvery B)) ph c₁ ms₁ fs₁ ≡
         sealPhase (just (oForEvery B)) ph c₂ ms₂ fs₂
    go gheld true  true  refl am rewrite am = refl
    go gheld false false refl _             = refl
    go gopen _     _     refl _             = refl
    go gres  _     _     refl _             = refl

------------------------------------------------------------------------
-- Query agreement and guard monotonicity under `Sim`.
------------------------------------------------------------------------

hasUnresolved-sound : ∀ rs k kd → hasUnresolved rs k kd ≡ true →
                      Σ Row (λ r → Any (_≡ r) rs × key r ≡ k × kind r ≡ kd × isUnresolved (phase r) ≡ true)
hasUnresolved-sound []       k kd ()
hasUnresolved-sound (r ∷ rs) k kd eq with ∨-true-elim eq
... | inj₁ h =
  let ek , rest = ∧-true-elim h
      ed , eu   = ∧-true-elim rest
  in r , here refl , ≟-yes ek , ≟-yes ed , eu
  where
    ≟-yes : ∀ {m n} → ⌊ m ≟ n ⌋ ≡ true → m ≡ n
    ≟-yes {m} {n} p with m ≟ n | p
    ... | yes q | _ = q
    ... | no _  | ()
... | inj₂ t =
  let q , mq , qk , qd , qu = hasUnresolved-sound rs k kd t
  in q , there mq , qk , qd , qu

hasUnresolved-complete : ∀ rs k kd r →
                         Any (_≡ r) rs → key r ≡ k → kind r ≡ kd → isUnresolved (phase r) ≡ true →
                         hasUnresolved rs k kd ≡ true
hasUnresolved-complete (r ∷ rs) k kd .r (here refl) ek ed eu
  rewrite nat-yes (key r) k ek | nat-yes (kind r) kd ed | eu = refl
hasUnresolved-complete (x ∷ rs) k kd r (there m) ek ed eu =
  ∨-true-introʳ (hasUnresolved-complete rs k kd r m ek ed eu)

hasEarlier-sound : ∀ rs k ix → hasEarlierUnresolved rs k ix ≡ true →
                   Σ Row (λ r → Any (_≡ r) rs × key r ≡ k × index r < ix × isUnresolved (phase r) ≡ true)
hasEarlier-sound []       k ix ()
hasEarlier-sound (r ∷ rs) k ix eq with ∨-true-elim eq
... | inj₁ h =
  let ek , rest = ∧-true-elim h
      ei , eu   = ∧-true-elim rest
  in r , here refl , ≟-yes ek , <?-yes ei , eu
  where
    ≟-yes : ∀ {m n} → ⌊ m ≟ n ⌋ ≡ true → m ≡ n
    ≟-yes {m} {n} p with m ≟ n | p
    ... | yes q | _ = q
    ... | no _  | ()
    <?-yes : ∀ {m n} → ⌊ m <? n ⌋ ≡ true → m < n
    <?-yes {m} {n} p with m <? n | p
    ... | yes q | _ = q
    ... | no _  | ()
... | inj₂ t =
  let q , mq , qk , qi , qu = hasEarlier-sound rs k ix t
  in q , there mq , qk , qi , qu

lt-yes : ∀ m n → m < n → ⌊ m <? n ⌋ ≡ true
lt-yes m n lt with m <? n
... | yes _  = refl
... | no ¬lt = ⊥-elim (¬lt lt)

hasEarlier-complete : ∀ rs k ix r →
                      Any (_≡ r) rs → key r ≡ k → index r < ix → isUnresolved (phase r) ≡ true →
                      hasEarlierUnresolved rs k ix ≡ true
hasEarlier-complete (r ∷ rs) k ix .r (here refl) ek ei eu
  rewrite nat-yes (key r) k ek | lt-yes (index r) ix ei | eu = refl
hasEarlier-complete (x ∷ rs) k ix r (there m) ek ei eu =
  ∨-true-introʳ (hasEarlier-complete rs k ix r m ek ei eu)

hasOtherOpen-sound : ∀ rs k selfId → hasOtherOpen rs k selfId ≡ true →
                     Σ Row (λ r → Any (_≡ r) rs × key r ≡ k × id r ≢ selfId × isOpen (phase r) ≡ true)
hasOtherOpen-sound []       k selfId ()
hasOtherOpen-sound (r ∷ rs) k selfId eq with ∨-true-elim eq
... | inj₁ h =
  let ek , rest = ∧-true-elim h
      ni , eo   = ∧-true-elim rest
  in r , here refl , ≟-yes ek , ≟-no ni , eo
  where
    ≟-yes : ∀ {m n} → ⌊ m ≟ n ⌋ ≡ true → m ≡ n
    ≟-yes {m} {n} p with m ≟ n | p
    ... | yes q | _ = q
    ... | no _  | ()
    ≟-no : ∀ {m n} → not ⌊ m ≟ n ⌋ ≡ true → m ≢ n
    ≟-no {m} {n} p with m ≟ n | p
    ... | no ¬q | _ = ¬q
    ... | yes _ | ()
... | inj₂ t =
  let q , mq , qk , qi , qo = hasOtherOpen-sound rs k selfId t
  in q , there mq , qk , qi , qo

hasOtherOpen-complete : ∀ rs k selfId r →
                        Any (_≡ r) rs → key r ≡ k → id r ≢ selfId → isOpen (phase r) ≡ true →
                        hasOtherOpen rs k selfId ≡ true
hasOtherOpen-complete (r ∷ rs) k selfId .r (here refl) ek ne eo
  rewrite nat-yes (key r) k ek | nat-no (id r) selfId ne | eo = refl
hasOtherOpen-complete (x ∷ rs) k selfId r (there m) ek ne eo =
  ∨-true-introʳ (hasOtherOpen-complete rs k selfId r m ek ne eo)

hasUnresolved-sim : ∀ {fam cut gk s c} → Sim fam cut gk s c → ∀ k kd →
                    keepKind cut kd ≡ true →
                    hasUnresolved (rows s) k kd ≡ hasUnresolved (rows c) k kd
hasUnresolved-sim {cut = cut} {s = s} {c = c} sim k kd kkd
  with hasUnresolved (rows s) k kd in e₁ | hasUnresolved (rows c) k kd in e₂
... | true  | true  = refl
... | false | false = refl
... | true  | false =
  let r , mr , rk , rd , ru = hasUnresolved-sound (rows s) k kd e₁
      mf = filterB-any-fwd mr (subst (λ x → keepKind cut x ≡ true) (sym rd) kkd)
      r' , ab = at-fromL (rowMatch sim) mf
      rs = at-sim ab
  in ⊥-elim (true≢false (trans (sym (hasUnresolved-complete (rows c) k kd r' (at-memR ab)
       (trans (sym (rsKey rs)) rk) (trans (sym (rsKind rs)) rd)
       (trans (sym (cong isUnresolved (rsPhase rs))) ru))) e₂))
... | false | true  =
  let r' , mr' , rk' , rd' , ru' = hasUnresolved-sound (rows c) k kd e₂
      r , ab = at-fromR (rowMatch sim) mr'
      rs = at-sim ab
      mr = proj₁ (filterB-any-back (at-memL ab))
  in ⊥-elim (true≢false (trans (sym (hasUnresolved-complete (rows s) k kd r mr
       (trans (rsKey rs) rk') (trans (rsKind rs) rd')
       (trans (cong isUnresolved (rsPhase rs)) ru'))) e₁))

allWhileClear-mono : ∀ {fam cut gk s c} → Sim fam cut gk s c → ∀ k ws →
                     allWhileClear (rows s) k ws ≡ true →
                     allWhileClear (rows c) k (filterB (keepKind cut) ws) ≡ true
allWhileClear-mono sim k []       _  = refl
allWhileClear-mono {cut = cut} sim k (w ∷ ws) eq with keepKind cut w in kw
... | false = allWhileClear-mono sim k ws (proj₂ (∧-true-elim eq))
... | true  =
  let hw , tw = ∧-true-elim eq
  in ∧-true-intro (subst (λ b → not b ≡ true) (hasUnresolved-sim sim k w kw) hw)
                  (allWhileClear-mono sim k ws tw)

allUntilKind-mono : ∀ {fam cut gk s c} → Sim fam cut gk s c → ∀ k uk →
                    allUntilKind (facts s) k uk ≡ true →
                    allUntilKind (facts c) k (filterB (keepKind cut) uk) ≡ true
allUntilKind-mono sim k []       _  = refl
allUntilKind-mono {cut = cut} sim k (u ∷ us) eq with keepKind cut u in ku
... | false = allUntilKind-mono sim k us (proj₂ (∧-true-elim eq))
... | true  =
  let hu , tu = ∧-true-elim eq
  in ∧-true-intro (trans (sym (factMatch sim k u ku)) hu)
                  (allUntilKind-mono sim k us tu)

allUntilOnce-mono : ∀ {fam cut gk s c} → Sim fam cut gk s c → ∀ uo →
                    allUntilOnce (onceFacts s) uo ≡ true →
                    allUntilOnce (onceFacts c) (filterB (keepOnce cut) uo) ≡ true
allUntilOnce-mono sim []       _  = refl
allUntilOnce-mono {cut = cut} sim (o ∷ os) eq with keepOnce cut o in ko
... | false = allUntilOnce-mono sim os (proj₂ (∧-true-elim eq))
... | true  =
  let ho , to = ∧-true-elim eq
  in ∧-true-intro (trans (sym (proj₂ (onceMatch sim o ko))) ho)
                  (allUntilOnce-mono sim os to)

-- Monotonicity of `opens?`: whenever `opens?` holds in the full state,
-- it holds in the cone state.
opens-mono : ∀ {fam cut gk s c} → (sim : Sim fam cut gk s c) →
             ∀ k ix idS idC kd →
             (∀ q q' → AtBoth (rowMatch sim) q q' → id q' ≢ idC → id q ≢ idS) →
             opens? fam s k ix idS kd ≡ true →
             opens? (coneFam fam cut) c k ix idC kd ≡ true
opens-mono {fam} {cut} {s = s} {c = c} sim k ix idS idC kd idMap eq with ruleOf fam kd
... | rNever   = refl
... | rEarlier = go (hasEarlierUnresolved (rows c) k ix) refl
  where
    go : ∀ b → hasEarlierUnresolved (rows c) k ix ≡ b → not b ≡ true
    go false _   = refl
    go true  heC =
      let r' , mr' , rk' , ri' , ru' = hasEarlier-sound (rows c) k ix heC
          r , ab = at-fromR (rowMatch sim) mr'
          rs = at-sim ab
          mr = proj₁ (filterB-any-back (at-memL ab))
          heS = hasEarlier-complete (rows s) k ix r mr
                  (trans (rsKey rs) rk')
                  (subst (_< ix) (sym (rsIndex rs)) ri')
                  (trans (cong isUnresolved (rsPhase rs)) ru')
      in ⊥-elim (false≢true (trans (sym (cong not heS)) eq))
... | rAny = go (hasOtherOpen (rows c) k idC) refl
  where
    go : ∀ b → hasOtherOpen (rows c) k idC ≡ b → not b ≡ true
    go false _   = refl
    go true  hoC =
      let r' , mr' , rk' , ni' , ro' = hasOtherOpen-sound (rows c) k idC hoC
          r , ab = at-fromR (rowMatch sim) mr'
          rs = at-sim ab
          mr = proj₁ (filterB-any-back (at-memL ab))
          hoS = hasOtherOpen-complete (rows s) k idS r mr
                  (trans (rsKey rs) rk')
                  (idMap r r' ab ni')
                  (trans (cong isOpen (rsPhase rs)) ro')
      in ⊥-elim (false≢true (trans (sym (cong not hoS)) eq))
... | rNamed ws uk uo =
  let wh , rest = ∧-true-elim {allWhileClear (rows s) k ws}
                              {allUntilKind (facts s) k uk ∧ allUntilOnce (onceFacts s) uo} eq
      ukOk , uoOk = ∧-true-elim {allUntilKind (facts s) k uk} {allUntilOnce (onceFacts s) uo} rest
  in ∧-true-intro (allWhileClear-mono sim k ws wh)
                  (∧-true-intro (allUntilKind-mono sim k uk ukOk)
                                (allUntilOnce-mono sim uo uoOk))

kept-from-not-ghost : ∀ {fam cut gk s c} → Sim fam cut gk s c →
  ∀ {r k} → Any (_≡ r) (rows s) → key r ≡ k → gk k ≡ false →
  keepKind cut (kind r) ≡ true
kept-from-not-ghost {cut = cut} {gk = gk} sim {r} {k} mr rk ng with keepKind cut (kind r) in eqk
... | true  = refl
... | false =
  ⊥-elim (true≢false (trans (sym (subst (λ x → gk x ≡ true) rk (ghostCover sim r mr eqk))) ng))

-- Strictness of `opens?` when the rule is NOT loose: if `opens?` holds
-- in the cone state and `isLoose ≡ false`, then `opens?` holds in full too.
opens-strict : ∀ {fam cut gk s c} → Sim fam cut gk s c →
               ∀ k ix kd →
               isLoose fam cut gk k kd ≡ false →
               opens? (coneFam fam cut) c k ix (next c) kd ≡ true →
               opens? fam s k ix (next s) kd ≡ true
opens-strict {fam} {cut} {gk} {s} {c} sim k ix kd notLoose eqC with ruleOf fam kd
... | rNever   = refl
... | rEarlier = go (hasEarlierUnresolved (rows s) k ix) refl
  where
    go : ∀ b → hasEarlierUnresolved (rows s) k ix ≡ b → not b ≡ true
    go false _   = refl
    go true  heS =
      let r , mr , rk , ri , ru = hasEarlier-sound (rows s) k ix heS
          kr = kept-from-not-ghost sim mr rk notLoose
          r' , ab = at-fromL (rowMatch sim) (filterB-any-fwd mr kr)
          rs = at-sim ab
          heC = hasEarlier-complete (rows c) k ix r' (at-memR ab)
                  (trans (sym (rsKey rs)) rk)
                  (subst (_< ix) (rsIndex rs) ri)
                  (trans (sym (cong isUnresolved (rsPhase rs))) ru)
      in ⊥-elim (false≢true (trans (sym (cong not heC)) eqC))
... | rAny = go (hasOtherOpen (rows s) k (next s)) refl
  where
    go : ∀ b → hasOtherOpen (rows s) k (next s) ≡ b → not b ≡ true
    go false _   = refl
    go true  hoS =
      let r , mr , rk , _ , ro = hasOtherOpen-sound (rows s) k (next s) hoS
          kr = kept-from-not-ghost sim mr rk notLoose
          r' , ab = at-fromL (rowMatch sim) (filterB-any-fwd mr kr)
          rs = at-sim ab
          neC : id r' ≢ next c
          neC = <⇒≢ (idsBelow (invCone sim) r' (at-memR ab))
          hoC = hasOtherOpen-complete (rows c) k (next c) r' (at-memR ab)
                  (trans (sym (rsKey rs)) rk) neC
                  (trans (sym (cong isOpen (rsPhase rs))) ro)
      in ⊥-elim (false≢true (trans (sym (cong not hoC)) eqC))
... | rNamed ws uk uo =
  let dws , drest = ∨-false-elim notLoose
      duk , duo   = ∨-false-elim drest
      eqC' : allWhileClear (rows c) k ws ∧ allUntilKind (facts c) k uk ∧ allUntilOnce (onceFacts c) uo ≡ true
      eqC' = subst (λ x → x ≡ true)
               (∧-cong (cong (allWhileClear (rows c) k) (filterB-id-all (keepKind cut) ws dws))
                       (∧-cong (cong (allUntilKind (facts c) k) (filterB-id-all (keepKind cut) uk duk))
                               (cong (allUntilOnce (onceFacts c)) (filterB-id-all (keepOnce cut) uo duo))))
               eqC
      whC , restC = ∧-true-elim {allWhileClear (rows c) k ws}
                                {allUntilKind (facts c) k uk ∧ allUntilOnce (onceFacts c) uo} eqC'
      ukC , uoC   = ∧-true-elim {allUntilKind (facts c) k uk} {allUntilOnce (onceFacts c) uo} restC
  in ∧-true-intro (wh-back ws dws whC)
                  (∧-true-intro (uk-back uk duk ukC) (uo-back uo duo uoC))
  where
    wh-back : ∀ xs → anyDropped (keepKind cut) xs ≡ false →
              allWhileClear (rows c) k xs ≡ true → allWhileClear (rows s) k xs ≡ true
    wh-back []       _  _  = refl
    wh-back (w ∷ xs) dw eq =
      let kw = not-anyDropped (keepKind cut) (w ∷ xs) dw w (here refl)
          hw , tw = ∧-true-elim eq
      in ∧-true-intro (subst (λ b → not b ≡ true) (sym (hasUnresolved-sim sim k w kw)) hw)
                      (wh-back xs (proj₂ (∨-false-elim dw)) tw)

    uk-back : ∀ xs → anyDropped (keepKind cut) xs ≡ false →
              allUntilKind (facts c) k xs ≡ true → allUntilKind (facts s) k xs ≡ true
    uk-back []       _  _  = refl
    uk-back (u ∷ xs) du eq =
      let ku = not-anyDropped (keepKind cut) (u ∷ xs) du u (here refl)
          hu , tu = ∧-true-elim eq
      in ∧-true-intro (trans (factMatch sim k u ku) hu)
                      (uk-back xs (proj₂ (∨-false-elim du)) tu)

    uo-back : ∀ xs → anyDropped (keepOnce cut) xs ≡ false →
              allUntilOnce (onceFacts c) xs ≡ true → allUntilOnce (onceFacts s) xs ≡ true
    uo-back []       _  _  = refl
    uo-back (o ∷ xs) do' eq =
      let ko = not-anyDropped (keepOnce cut) (o ∷ xs) do' o (here refl)
          ho , to = ∧-true-elim eq
      in ∧-true-intro (trans (proj₂ (onceMatch sim o ko)) ho)
                      (uo-back xs (proj₂ (∨-false-elim do')) to)

------------------------------------------------------------------------
-- Row-update commutation with `keepRows` and `RowListSim`.
------------------------------------------------------------------------

keepRows-setPhase : ∀ {fam} (cut : Cut fam) ident ph rs →
  keepRows cut (setRowPhase ident ph rs) ≡ setRowPhase ident ph (keepRows cut rs)
keepRows-setPhase cut ident ph []       = refl
keepRows-setPhase cut ident ph (r ∷ rs) with id r ≟ ident
... | yes p with keepKind cut (kind r)
...   | true  rewrite nat-yes (id r) ident p = cong (record r { phase = ph } ∷_) (keepRows-setPhase cut ident ph rs)
...   | false = keepRows-setPhase cut ident ph rs
keepRows-setPhase cut ident ph (r ∷ rs) | no ¬p with keepKind cut (kind r)
... | true  rewrite nat-no (id r) ident ¬p = cong (r ∷_) (keepRows-setPhase cut ident ph rs)
... | false = keepRows-setPhase cut ident ph rs

keepRows-openRowAt : ∀ {fam} (cut : Cut fam) ident t rs →
  keepRows cut (openRowAt ident t rs) ≡ openRowAt ident t (keepRows cut rs)
keepRows-openRowAt cut ident t []       = refl
keepRows-openRowAt cut ident t (r ∷ rs) with id r ≟ ident
... | yes p with keepKind cut (kind r)
...   | true  rewrite nat-yes (id r) ident p = cong (record r { phase = popen ; openedAt = t } ∷_) (keepRows-openRowAt cut ident t rs)
...   | false = keepRows-openRowAt cut ident t rs
keepRows-openRowAt cut ident t (r ∷ rs) | no ¬p with keepKind cut (kind r)
... | true  rewrite nat-no (id r) ident ¬p = cong (r ∷_) (keepRows-openRowAt cut ident t rs)
... | false = keepRows-openRowAt cut ident t rs

keepRows-revertRow : ∀ {fam} (cut : Cut fam) b ident t rs →
  keepRows cut (revertRow b ident t rs) ≡ revertRow b ident t (keepRows cut rs)
keepRows-revertRow cut true  ident t rs = keepRows-openRowAt cut ident t rs
keepRows-revertRow cut false ident _ rs = keepRows-setPhase cut ident popen rs

keepRows-dropKey : ∀ {fam} (cut : Cut fam) k rs →
  keepRows cut (dropKeyRows k rs) ≡ dropKeyRows k (keepRows cut rs)
keepRows-dropKey cut k []       = refl
keepRows-dropKey cut k (r ∷ rs) with key r ≟ k
... | yes p with keepKind cut (kind r)
...   | true  rewrite nat-yes (key r) k p = keepRows-dropKey cut k rs
...   | false = keepRows-dropKey cut k rs
keepRows-dropKey cut k (r ∷ rs) | no ¬p with keepKind cut (kind r)
... | true  rewrite nat-no (key r) k ¬p = cong (r ∷_) (keepRows-dropKey cut k rs)
... | false = keepRows-dropKey cut k rs

-- Updating a dropped row leaves `keepRows` unchanged.
setPhase-skip : ∀ ident ph rs →
                (∀ r → Any (_≡ r) rs → id r ≢ ident) →
                setRowPhase ident ph rs ≡ rs
setPhase-skip ident ph []       _ = refl
setPhase-skip ident ph (r ∷ rs) f rewrite nat-no (id r) ident (f r (here refl)) =
  cong (r ∷_) (setPhase-skip ident ph rs (λ q mq → f q (there mq)))

openRowAt-skip : ∀ ident t rs →
                 (∀ r → Any (_≡ r) rs → id r ≢ ident) →
                 openRowAt ident t rs ≡ rs
openRowAt-skip ident t []       _ = refl
openRowAt-skip ident t (r ∷ rs) f rewrite nat-no (id r) ident (f r (here refl)) =
  cong (r ∷_) (openRowAt-skip ident t rs (λ q mq → f q (there mq)))

revertRow-skip : ∀ b ident t rs →
                 (∀ r → Any (_≡ r) rs → id r ≢ ident) →
                 revertRow b ident t rs ≡ rs
revertRow-skip true  ident t rs f = openRowAt-skip ident t rs f
revertRow-skip false ident _ rs f = setPhase-skip ident popen rs f

dropped-absent-in-keep : ∀ {fam} (cut : Cut fam) {rs r} →
  Distinct (idsOf rs) →
  Any (_≡ r) rs →
  keepKind cut (kind r) ≡ false →
  ∀ q → Any (_≡ q) (keepRows cut rs) → id q ≢ id r
dropped-absent-in-keep cut {rs} {r} dist mr dropR q mq eq =
  let mq' , kq = filterB-any-back mq
      q≡r      = unique-id dist mq' mr eq
  in true≢false (trans (sym kq) (trans (cong (λ x → keepKind cut (kind x)) q≡r) dropR))

------------------------------------------------------------------------
-- Updating a matched pair of rows preserves `RowListSim` and `OrderSim`.
------------------------------------------------------------------------

subst₂ : ∀ {A B : Set} (P : A → B → Set) {a₁ a₂ b₁ b₂} → a₁ ≡ a₂ → b₁ ≡ b₂ → P a₁ b₁ → P a₂ b₂
subst₂ _ refl refl p = p

rls-setPhase : ∀ {rs rs' r r'} (rls : RowListSim rs rs') (ph : RPhase) →
  Distinct (idsOf rs) → Distinct (idsOf rs') →
  AtBoth rls r r' →
  RowListSim (setRowPhase (id r) ph rs) (setRowPhase (id r') ph rs')
rls-setPhase {x ∷ xs} {x' ∷ xs'} (rls-cons sim rest) ph (frL , dL) (frR , dR) at-here
  with id x ≟ id x | id x' ≟ id x'
... | no ¬e | _     = ⊥-elim (¬e refl)
... | yes _ | no ¬e = ⊥-elim (¬e refl)
... | yes _ | yes _ =
  rls-cons (mkRowSim (rsKey sim) (rsIndex sim) (rsKind sim) refl)
           (subst₂ RowListSim
              (sym (setPhase-skip (id x) ph xs (λ q mq eq → frL (subst (λ i → Any (_≡ i) (idsOf xs)) eq (id-mem mq)))))
              (sym (setPhase-skip (id x') ph xs' (λ q mq eq → frR (subst (λ i → Any (_≡ i) (idsOf xs')) eq (id-mem mq)))))
              rest)
rls-setPhase {x ∷ xs} {x' ∷ xs'} {r} {r'} (rls-cons sim rest) ph (frL , dL) (frR , dR) (at-there ab)
  with id x ≟ id r | id x' ≟ id r'
... | yes eq | _ =
  ⊥-elim (frL (subst (λ i → Any (_≡ i) (idsOf xs)) (sym eq) (id-mem (at-memL ab))))
... | no _   | yes eq =
  ⊥-elim (frR (subst (λ i → Any (_≡ i) (idsOf xs')) (sym eq) (id-mem (at-memR ab))))
... | no _   | no _ =
  rls-cons sim (rls-setPhase rest ph dL dR ab)

rls-openRowAt : ∀ {rs rs' r r'} (rls : RowListSim rs rs') (tS tC : ℕ) →
  Distinct (idsOf rs) → Distinct (idsOf rs') →
  AtBoth rls r r' →
  RowListSim (openRowAt (id r) tS rs) (openRowAt (id r') tC rs')
rls-openRowAt {x ∷ xs} {x' ∷ xs'} (rls-cons sim rest) tS tC (frL , dL) (frR , dR) at-here
  with id x ≟ id x | id x' ≟ id x'
... | no ¬e | _     = ⊥-elim (¬e refl)
... | yes _ | no ¬e = ⊥-elim (¬e refl)
... | yes _ | yes _ =
  rls-cons (mkRowSim (rsKey sim) (rsIndex sim) (rsKind sim) refl)
           (subst₂ RowListSim
              (sym (openRowAt-skip (id x) tS xs (λ q mq eq → frL (subst (λ i → Any (_≡ i) (idsOf xs)) eq (id-mem mq)))))
              (sym (openRowAt-skip (id x') tC xs' (λ q mq eq → frR (subst (λ i → Any (_≡ i) (idsOf xs')) eq (id-mem mq)))))
              rest)
rls-openRowAt {x ∷ xs} {x' ∷ xs'} {r} {r'} (rls-cons sim rest) tS tC (frL , dL) (frR , dR) (at-there ab)
  with id x ≟ id r | id x' ≟ id r'
... | yes eq | _ =
  ⊥-elim (frL (subst (λ i → Any (_≡ i) (idsOf xs)) (sym eq) (id-mem (at-memL ab))))
... | no _   | yes eq =
  ⊥-elim (frR (subst (λ i → Any (_≡ i) (idsOf xs')) (sym eq) (id-mem (at-memR ab))))
... | no _   | no _ =
  rls-cons sim (rls-openRowAt rest tS tC dL dR ab)

-- For `OrderSim` after `setRowPhase`: `born` and `openedAt` are unchanged on every row!
at-setPhase-back : ∀ {rs rs' r r' q q'} (rls : RowListSim rs rs') (ph : RPhase)
  (dL : Distinct (idsOf rs)) (dR : Distinct (idsOf rs')) (ab : AtBoth rls r r') →
  AtBoth (rls-setPhase rls ph dL dR ab) q q' →
  Σ Row (λ p → Σ Row (λ p' → AtBoth rls p p' ×
    born q ≡ born p × openedAt q ≡ openedAt p ×
    born q' ≡ born p' × openedAt q' ≡ openedAt p'))
at-setPhase-back {x ∷ xs} {x' ∷ xs'} (rls-cons sim rest) ph (frL , dL) (frR , dR) at-here m
  with id x ≟ id x | id x' ≟ id x'
... | no ¬e  | _      = ⊥-elim (¬e refl)
... | yes _  | no ¬e  = ⊥-elim (¬e refl)
... | yes _  | yes _  with m
...   | at-here    = x , x' , at-here , refl , refl , refl , refl
...   | at-there mt =
  go (setPhase-skip (id x) ph xs (λ q mq eq → frL (subst (λ i → Any (_≡ i) (idsOf xs)) eq (id-mem mq))))
     (setPhase-skip (id x') ph xs' (λ q mq eq → frR (subst (λ i → Any (_≡ i) (idsOf xs')) eq (id-mem mq))))
     mt
  where
    go : ∀ {as bs} (ea : as ≡ xs) (eb : bs ≡ xs') {q q'} →
         AtBoth (subst₂ RowListSim (sym ea) (sym eb) rest) q q' →
         Σ Row (λ p → Σ Row (λ p' → AtBoth (rls-cons sim rest) p p' ×
           born q ≡ born p × openedAt q ≡ openedAt p ×
           born q' ≡ born p' × openedAt q' ≡ openedAt p'))
    go refl refl m' = _ , _ , at-there m' , refl , refl , refl , refl
at-setPhase-back {x ∷ xs} {x' ∷ xs'} {r} {r'} (rls-cons sim rest) ph (frL , dL) (frR , dR) (at-there ab) m
  with id x ≟ id r | id x' ≟ id r'
... | yes eq | _ =
  ⊥-elim (frL (subst (λ i → Any (_≡ i) (idsOf xs)) (sym eq) (id-mem (at-memL ab))))
... | no _   | yes eq =
  ⊥-elim (frR (subst (λ i → Any (_≡ i) (idsOf xs')) (sym eq) (id-mem (at-memR ab))))
... | no _   | no _ with m
...   | at-here    = x , x' , at-here , refl , refl , refl , refl
...   | at-there mt =
  let p , p' , abp , eb , eo , eb' , eo' = at-setPhase-back rest ph dL dR ab mt
  in p , p' , at-there abp , eb , eo , eb' , eo'

orderSim-setPhase : ∀ {rs rs' r r'} (rls : RowListSim rs rs') (ph : RPhase)
  (dL : Distinct (idsOf rs)) (dR : Distinct (idsOf rs')) (ab : AtBoth rls r r') →
  OrderSim rls → OrderSim (rls-setPhase rls ph dL dR ab)
orderSim-setPhase rls ph dL dR ab ord m₁ m₂ =
  let p₁ , p₁' , ab₁ , eb₁ , _   , eb₁' , _    = at-setPhase-back rls ph dL dR ab m₁
      p₂ , p₂' , ab₂ , _   , eo₂ , _    , eo₂' = at-setPhase-back rls ph dL dR ab m₂
      fwd , bwd = ord ab₁ ab₂
  in (λ le → subst₂ _≤_ (sym eb₁') (sym eo₂') (fwd (subst₂ _≤_ eb₁ eo₂ le)))
   , (λ le → subst₂ _≤_ (sym eb₁) (sym eo₂) (bwd (subst₂ _≤_ eb₁' eo₂' le)))

-- For `OrderSim` after `openRowAt`: `born` is unchanged, and `openedAt` is
-- either unchanged on both sides or stamped to `(tS, tC)` on both sides!
at-openRowAt-back : ∀ {rs rs' r r' q q'} (rls : RowListSim rs rs') (tS tC : ℕ)
  (dL : Distinct (idsOf rs)) (dR : Distinct (idsOf rs')) (ab : AtBoth rls r r') →
  AtBoth (rls-openRowAt rls tS tC dL dR ab) q q' →
  Σ Row (λ p → Σ Row (λ p' → AtBoth rls p p' ×
    born q ≡ born p × born q' ≡ born p' ×
    ((openedAt q ≡ openedAt p × openedAt q' ≡ openedAt p')
     ⊎ (openedAt q ≡ tS × openedAt q' ≡ tC))))
at-openRowAt-back {x ∷ xs} {x' ∷ xs'} (rls-cons sim rest) tS tC (frL , dL) (frR , dR) at-here m
  with id x ≟ id x | id x' ≟ id x'
... | no ¬e  | _     = ⊥-elim (¬e refl)
... | yes _  | no ¬e = ⊥-elim (¬e refl)
... | yes _  | yes _ with m
...   | at-here    = x , x' , at-here , refl , refl , inj₂ (refl , refl)
...   | at-there mt =
  go (openRowAt-skip (id x) tS xs (λ q mq eq → frL (subst (λ i → Any (_≡ i) (idsOf xs)) eq (id-mem mq))))
     (openRowAt-skip (id x') tC xs' (λ q mq eq → frR (subst (λ i → Any (_≡ i) (idsOf xs')) eq (id-mem mq))))
     mt
  where
    go : ∀ {as bs} (ea : as ≡ xs) (eb : bs ≡ xs') {q q'} →
         AtBoth (subst₂ RowListSim (sym ea) (sym eb) rest) q q' →
         Σ Row (λ p → Σ Row (λ p' → AtBoth (rls-cons sim rest) p p' ×
           born q ≡ born p × born q' ≡ born p' ×
           ((openedAt q ≡ openedAt p × openedAt q' ≡ openedAt p')
            ⊎ (openedAt q ≡ tS × openedAt q' ≡ tC))))
    go refl refl m' = _ , _ , at-there m' , refl , refl , inj₁ (refl , refl)
at-openRowAt-back {x ∷ xs} {x' ∷ xs'} {r} {r'} (rls-cons sim rest) tS tC (frL , dL) (frR , dR) (at-there ab) m
  with id x ≟ id r | id x' ≟ id r'
... | yes eq | _ =
  ⊥-elim (frL (subst (λ i → Any (_≡ i) (idsOf xs)) (sym eq) (id-mem (at-memL ab))))
... | no _   | yes eq =
  ⊥-elim (frR (subst (λ i → Any (_≡ i) (idsOf xs')) (sym eq) (id-mem (at-memR ab))))
... | no _   | no _ with m
...   | at-here    = x , x' , at-here , refl , refl , inj₁ (refl , refl)
...   | at-there mt =
  let p , p' , abp , eb , eb' , eo = at-openRowAt-back rest tS tC dL dR ab mt
  in p , p' , at-there abp , eb , eb' , eo

orderSim-openRowAt : ∀ {rs rs' r r'} (rls : RowListSim rs rs') (tS tC : ℕ)
  (dL : Distinct (idsOf rs)) (dR : Distinct (idsOf rs')) (ab : AtBoth rls r r') →
  Clock tS rs → Clock tC rs' →
  OrderSim rls → OrderSim (rls-openRowAt rls tS tC dL dR ab)
orderSim-openRowAt rls tS tC dL dR ab clkS clkC ord {q₁} {q₁'} {q₂} {q₂'} m₁ m₂ =
  let p₁ , p₁' , ab₁ , eb₁ , eb₁' , _   = at-openRowAt-back rls tS tC dL dR ab m₁
      p₂ , p₂' , ab₂ , _   , _    , eo₂ = at-openRowAt-back rls tS tC dL dR ab m₂
  in case-eo (born q₁) (born q₁') (openedAt q₂) (openedAt q₂') p₁ p₁' p₂ p₂' ab₁ ab₂ eb₁ eb₁' eo₂
  where
    case-eo : ∀ b₁ b₁' o₂ o₂' p₁ p₁' p₂ p₂' →
      AtBoth rls p₁ p₁' → AtBoth rls p₂ p₂' →
      b₁ ≡ born p₁ → b₁' ≡ born p₁' →
      (o₂ ≡ openedAt p₂ × o₂' ≡ openedAt p₂') ⊎
      (o₂ ≡ tS × o₂' ≡ tC) →
      (b₁ ≤ o₂ → b₁' ≤ o₂') ×
      (b₁' ≤ o₂' → b₁ ≤ o₂)
    case-eo _ _ _ _ p₁ p₁' p₂ p₂' ab₁ ab₂ eb₁ eb₁' (inj₁ (eo , eo')) =
      let fwd , bwd = ord ab₁ ab₂
      in (λ le → subst₂ _≤_ (sym eb₁') (sym eo') (fwd (subst₂ _≤_ eb₁ eo le)))
       , (λ le → subst₂ _≤_ (sym eb₁) (sym eo) (bwd (subst₂ _≤_ eb₁' eo' le)))
    case-eo _ _ _ _ p₁ p₁' _ _ ab₁ _ eb₁ eb₁' (inj₂ (eo , eo')) =
      (λ _ → subst₂ _≤_ (sym eb₁') (sym eo') (<⇒≤ (proj₁ (clkC p₁' (at-memR ab₁)))))
      , (λ _ → subst₂ _≤_ (sym eb₁) (sym eo) (<⇒≤ (proj₁ (clkS p₁ (at-memL ab₁)))))

-- `OrderSim` after consing a freshly arrived row pair `(nr, nr')` at `(tS, tC)`.
orderSim-cons-fresh : ∀ {rs rs' nr nr' tS tC} {rls : RowListSim rs rs'} {sim : RowSim nr nr'} →
  Clock tS rs → Clock tC rs' →
  born nr ≡ tS → openedAt nr ≡ tS →
  born nr' ≡ tC → openedAt nr' ≡ tC →
  OrderSim rls → OrderSim (rls-cons sim rls)
orderSim-cons-fresh clkS clkC ebn eoa ebn' eoa' ord at-here at-here =
  (λ _ → subst₂ _≤_ (sym ebn') (sym eoa') ≤-refl)
  , (λ _ → subst₂ _≤_ (sym ebn) (sym eoa) ≤-refl)
orderSim-cons-fresh clkS clkC ebn _ ebn' _ _ at-here (at-there m₂) =
  (λ le → ⊥-elim (<⇒≱ (proj₂ (clkS _ (at-memL m₂))) (subst (_≤ _) ebn le)))
  , (λ le → ⊥-elim (<⇒≱ (proj₂ (clkC _ (at-memR m₂))) (subst (_≤ _) ebn' le)))
orderSim-cons-fresh clkS clkC _ eoa _ eoa' _ (at-there m₁) at-here =
  (λ _ → subst (_ ≤_) (sym eoa') (<⇒≤ (proj₁ (clkC _ (at-memR m₁)))))
  , (λ _ → subst (_ ≤_) (sym eoa) (<⇒≤ (proj₁ (clkS _ (at-memL m₁)))))
orderSim-cons-fresh _ _ _ _ _ _ ord (at-there m₁) (at-there m₂) = ord m₁ m₂

-- `RowListSim` and `OrderSim` after `dropKeyRows k`.
rls-dropKey : ∀ {rs rs'} (k : ℕ) (rls : RowListSim rs rs') →
              RowListSim (dropKeyRows k rs) (dropKeyRows k rs')
rls-dropKey k rls-nil = rls-nil
rls-dropKey {r ∷ rs} {r' ∷ rs'} k (rls-cons sim rest) with key r ≟ k | key r' ≟ k
... | yes _  | yes _  = rls-dropKey k rest
... | yes e₁ | no ¬e₂ = ⊥-elim (¬e₂ (trans (sym (rsKey sim)) e₁))
... | no ¬e₁ | yes e₂ = ⊥-elim (¬e₁ (trans (rsKey sim) e₂))
... | no _   | no _   = rls-cons sim (rls-dropKey k rest)

at-dropKey-back : ∀ {rs rs' q q'} (k : ℕ) (rls : RowListSim rs rs') →
                  AtBoth (rls-dropKey k rls) q q' → AtBoth rls q q'
at-dropKey-back k rls-nil ()
at-dropKey-back {r ∷ rs} {r' ∷ rs'} k (rls-cons sim rest) m with key r ≟ k | key r' ≟ k
... | yes _  | yes _  = at-there (at-dropKey-back k rest m)
... | yes e₁ | no ¬e₂ = ⊥-elim (¬e₂ (trans (sym (rsKey sim)) e₁))
... | no ¬e₁ | yes e₂ = ⊥-elim (¬e₁ (trans (rsKey sim) e₂))
... | no _   | no _ with m
...   | at-here    = at-here
...   | at-there mt = at-there (at-dropKey-back k rest mt)

orderSim-dropKey : ∀ {rs rs'} (k : ℕ) (rls : RowListSim rs rs') →
                   OrderSim rls → OrderSim (rls-dropKey k rls)
orderSim-dropKey k rls ord m₁ m₂ = ord (at-dropKey-back k rls m₁) (at-dropKey-back k rls m₂)

-- Transport `Sim` along `keepRows` equality.
rls-substL : ∀ {as bs cs} (eq : as ≡ bs) → RowListSim as cs → RowListSim bs cs
rls-substL refl rls = rls

orderSim-substL : ∀ {as bs cs} (eq : as ≡ bs) (rls : RowListSim as cs) →
                  OrderSim rls → OrderSim (rls-substL eq rls)
orderSim-substL refl _ ord = ord

clock-keepRows : ∀ {fam} (cut : Cut fam) {t rs} → Clock t rs → Clock t (keepRows cut rs)
clock-keepRows cut clk r mr = clk r (proj₁ (filterB-any-back mr))

hasResolved-rls : ∀ {fam} (cut : Cut fam) {rs rs'} →
                  RowListSim (keepRows cut rs) rs' →
                  ∀ k kd → keepKind cut kd ≡ true →
                  hasResolved rs k kd ≡ hasResolved rs' k kd
hasResolved-rls cut {rs} {rs'} rls k kd kkd
  with hasResolved rs k kd in e₁ | hasResolved rs' k kd in e₂
... | true  | true  = refl
... | false | false = refl
... | true  | false =
  let r , mr , rk , rd , rr = hasResolved-sound rs k kd e₁
      mf = filterB-any-fwd mr (subst (λ x → keepKind cut x ≡ true) (sym rd) kkd)
      r' , ab = at-fromL rls mf
      sim = at-sim ab
  in ⊥-elim (true≢false (trans (sym (hasResolved-complete rs' k kd r' (at-memR ab)
       (trans (sym (rsKey sim)) rk) (trans (sym (rsKind sim)) rd)
       (trans (sym (cong isResolved (rsPhase sim))) rr))) e₂))
... | false | true  =
  let r' , mr' , rk' , rd' , rr' = hasResolved-sound rs' k kd e₂
      r , ab = at-fromR rls mr'
      sim = at-sim ab
      mr = proj₁ (filterB-any-back (at-memL ab))
  in ⊥-elim (true≢false (trans (sym (hasResolved-complete rs k kd r mr
       (trans (rsKey sim) rk') (trans (rsKind sim) rd')
       (trans (cong isResolved (rsPhase sim)) rr'))) e₁))

revertRow-key-kind : ∀ b ident t rs {q} → Any (_≡ q) (revertRow b ident t rs) →
                     Σ Row (λ p → Any (_≡ p) rs × key q ≡ key p × kind q ≡ kind p)
revertRow-key-kind true ident t rs m =
  let p , mp , st = openRowAt-mem ident t rs m
  in p , mp , go st
  where
    go : ∀ {p q} → (id p ≡ ident × q ≡ record p { phase = popen ; openedAt = t }) ⊎ (id p ≢ ident × q ≡ p) →
         key q ≡ key p × kind q ≡ kind p
    go (inj₁ (_ , refl)) = refl , refl
    go (inj₂ (_ , refl)) = refl , refl
revertRow-key-kind false ident _ rs m =
  let p , mp , st = setPhase-mem ident popen rs m
  in p , mp , go st
  where
    go : ∀ {p q} → (id p ≡ ident × q ≡ record p { phase = popen }) ⊎ (id p ≢ ident × q ≡ p) →
         key q ≡ key p × kind q ≡ kind p
    go (inj₁ (_ , refl)) = refl , refl
    go (inj₂ (_ , refl)) = refl , refl

setPhase-key-kind : ∀ ident ph rs {q} → Any (_≡ q) (setRowPhase ident ph rs) →
                    Σ Row (λ p → Any (_≡ p) rs × key q ≡ key p × kind q ≡ kind p)
setPhase-key-kind ident ph rs m =
  let p , mp , st = setPhase-mem ident ph rs m
  in p , mp , go st
  where
    go : ∀ {p q} → (id p ≡ ident × q ≡ record p { phase = ph }) ⊎ (id p ≢ ident × q ≡ p) →
         key q ≡ key p × kind q ≡ kind p
    go (inj₁ (_ , refl)) = refl , refl
    go (inj₂ (_ , refl)) = refl , refl

openRowAt-key-kind : ∀ ident t rs {q} → Any (_≡ q) (openRowAt ident t rs) →
                     Σ Row (λ p → Any (_≡ p) rs × key q ≡ key p × kind q ≡ kind p)
openRowAt-key-kind ident t rs m =
  let p , mp , st = openRowAt-mem ident t rs m
  in p , mp , go st
  where
    go : ∀ {p q} → (id p ≡ ident × q ≡ record p { phase = popen ; openedAt = t }) ⊎ (id p ≢ ident × q ≡ p) →
         key q ≡ key p × kind q ≡ kind p
    go (inj₁ (_ , refl)) = refl , refl
    go (inj₂ (_ , refl)) = refl , refl

notBehind-shrink : ∀ {fam} (cut : Cut fam) {r r' q q'} →
                   RowSim r r' → RowSim q q' →
                   NotBehind fam r q → NotBehind (coneFam fam cut) r' q'
notBehind-shrink {fam} cut {r} {r'} {q} {q'} sr sq nb with ruleOf fam (kind q) in eqR
... | rNever   rewrite sym (rsKind sq) | eqR = tt
... | rEarlier rewrite sym (rsKind sq) | eqR =
  λ lt → nb (subst₂ _<_ (sym (rsIndex sr)) (sym (rsIndex sq)) lt)
... | rAny     rewrite sym (rsKind sq) | eqR =
  λ lt → nb (subst₂ _<_ (sym (rsIndex sr)) (sym (rsIndex sq)) lt)
... | rNamed ws uk uo rewrite sym (rsKind sq) | eqR =
  let ewh , euk = nb
  in subst (λ x → elem x (filterB (keepKind cut) ws) ≡ false) (rsKind sr) (filterB-elem-false (keepKind cut) (kind r) ws ewh)
   , subst (λ x → elem x (filterB (keepKind cut) uk) ≡ false) (rsKind sr) (filterB-elem-false (keepKind cut) (kind r) uk euk)

untilOnces-shrink-false : ∀ {fam} (cut : Cut fam) kd o →
                          elem o (untilOncesOf (ruleOf fam kd)) ≡ false →
                          elem o (untilOncesOf (ruleOf (coneFam fam cut) kd)) ≡ false
untilOnces-shrink-false {fam} cut kd o eq with ruleOf fam kd | eq
... | rNever        | _  = refl
... | rEarlier      | _  = refl
... | rAny          | _  = refl
... | rNamed _ _ uo | e  = filterB-elem-false (keepOnce cut) o uo e

sealOnce-no-keySet : ∀ fam (cut : Cut fam) cl ms fs op o →
                     keepKeySet cut ≡ false →
                     keepOnce cut o ≡ true →
                     sealOnce fam cl ms fs op o ≡ op o
sealOnce-no-keySet fam cut cl ms fs op o kks ko with onceSpec fam o in eqsp
... | nothing            = refl
... | just oUnheld       = refl
... | just (oForEvery B) =
  ⊥-elim (true≢false (trans (sym (proj₂ (closedOnce cut o B ko eqsp))) kks))

sealOnce-not-closed : ∀ fam ms fs op o → sealOnce fam false ms fs op o ≡ op o
sealOnce-not-closed fam ms fs op o with onceSpec fam o | op o
... | nothing            | _     = refl
... | just oUnheld       | _     = refl
... | just (oForEvery _) | gheld = refl
... | just (oForEvery _) | gopen = refl
... | just (oForEvery _) | gres  = refl

fm-set2-agree : ∀ {fam cut gk s c r r' v₁ v₂} → Sim fam cut gk s c →
  RowSim r r' → v₁ ≡ v₂ →
  ∀ k' kd' → keepKind cut kd' ≡ true →
  set2 (facts s) (key r) (kind r) v₁ k' kd' ≡ set2 (facts c) (key r') (kind r') v₂ k' kd'
fm-set2-agree {r = r} {r' = r'} sim rs veq k' kd' kkd' with k' ≟ key r | kd' ≟ kind r
... | yes ek | yes ed rewrite nat-yes k' (key r') (trans ek (rsKey rs))
                            | nat-yes kd' (kind r') (trans ed (rsKind rs)) = veq
... | yes ek | no ¬ed rewrite nat-no kd' (kind r') (λ e → ¬ed (trans e (sym (rsKind rs))))
                            | nat-yes k' (key r') (trans ek (rsKey rs)) = factMatch sim k' kd' kkd'
... | no ¬ek | _      rewrite nat-no k' (key r') (λ e → ¬ek (trans e (sym (rsKey rs)))) =
                        factMatch sim k' kd' kkd'

fm-dropKey-agree : ∀ {fam cut gk s c} → Sim fam cut gk s c →
  ∀ k k' kd' → keepKind cut kd' ≡ true →
  dropKeyFacts k (facts s) k' kd' ≡ dropKeyFacts k (facts c) k' kd'
fm-dropKey-agree sim k k' kd' kkd' with k' ≟ k
... | yes _ = refl
... | no _  = factMatch sim k' kd' kkd'

om-set1-agree : ∀ {fam cut gk s c} → Sim fam cut gk s c →
  ∀ o ph b o' → keepOnce cut o' ≡ true →
  set1 (oncePhase s) o ph o' ≡ set1 (oncePhase c) o ph o' ×
  set1 (onceFacts s) o b o' ≡ set1 (onceFacts c) o b o'
om-set1-agree sim o ph b o' ko' with o' ≟ o
... | yes _ = refl , refl
... | no _  = onceMatch sim o' ko'

notFrozen-cone : ∀ {fam cut gk s c} → Sim fam cut gk s c →
                 NotFrozen fam s → NotFrozen (coneFam fam cut) c
notFrozen-cone {cut = cut} sim nf o B specC with keepOnce cut o in ko
... | true  = trans (sym (proj₁ (onceMatch sim o ko))) (nf o B specC)
... | false = ⊥-elim (no-just specC)
  where no-just : nothing ≡ just (oForEvery B) → ⊥
        no-just ()

onceUnlocked-cone : ∀ {fam cut gk s c kd kd'} → Sim fam cut gk s c →
                    kd ≡ kd' → OnceUnlocked fam s kd → OnceUnlocked (coneFam fam cut) c kd'
onceUnlocked-cone {cut = cut} sim ekd ou o B specC eB with keepOnce cut o in ko
... | true  = trans (sym (proj₁ (onceMatch sim o ko))) (ou o B specC (trans eB (sym ekd)))
... | false = ⊥-elim (no-just specC)
  where no-just : nothing ≡ just (oForEvery B) → ⊥
        no-just ()

rls-order-revert : ∀ {fam} (cut : Cut fam) {rs rs' r r'} (b : Bool) (ident tS tC : ℕ) →
  (rls : RowListSim (keepRows cut rs) rs') →
  (dL : Distinct (idsOf (keepRows cut rs))) → (dR : Distinct (idsOf rs')) →
  (ab : AtBoth rls r r') → id r ≡ ident →
  Clock tS rs → Clock tC rs' → OrderSim rls →
  Σ (RowListSim (keepRows cut (revertRow b ident tS rs)) (revertRow b (id r') tC rs')) OrderSim
rls-order-revert cut {rs} true ident tS tC rls dL dR ab eid clkS clkC ord =
  let rls0  = rls-openRowAt rls tS tC dL dR ab
      ord0  = orderSim-openRowAt rls tS tC dL dR ab (clock-keepRows cut clkS) clkC ord
      kr-eq = trans (keepRows-openRowAt cut ident tS rs)
                    (cong (λ i → openRowAt i tS (keepRows cut rs)) (sym eid))
  in rls-substL (sym kr-eq) rls0 , orderSim-substL (sym kr-eq) rls0 ord0
rls-order-revert cut {rs} false ident _ _ rls dL dR ab eid _ _ ord =
  let rls0  = rls-setPhase rls popen dL dR ab
      ord0  = orderSim-setPhase rls popen dL dR ab ord
      kr-eq = trans (keepRows-setPhase cut ident popen rs)
                    (cong (λ i → setRowPhase i popen (keepRows cut rs)) (sym eid))
  in rls-substL (sym kr-eq) rls0 , orderSim-substL (sym kr-eq) rls0 ord0

------------------------------------------------------------------------
-- Single-step simulation helpers for `sArrive` and `sResolve`/`sGiveUp`.
------------------------------------------------------------------------

sim-arrive-dropped : ∀ {fam cut gk s c k kd ix} →
  (sim : Sim fam cut gk s c) →
  (admit : hasHeldOnce fam ≡ true → closed s ≡ false ⊎ T (elem k (members s))) →
  (fresh : ∀ q → Any (_≡ q) (rows s) → ¬ (key q ≡ k × index q ≡ ix)) →
  keepKind cut kd ≡ false →
  gk k ≡ true →
  let ph  = if opens? fam s k ix (next s) kd then popen else pheld
      ms' = if hasHeldOnce fam then addMember k (members s) else members s
      nr  = mkRow k ix (next s) kd ph (tick s) (tick s)
      s'  = record s { rows = nr ∷ rows s ; members = ms' ; tick = suc (tick s) ; next = suc (next s) }
  in Σ UState (λ c' → (c' ≡ c ⊎ ConeStep fam cut gk c c') × Sim fam cut gk s' c')
sim-arrive-dropped {fam} {cut} {gk} {s} {c} {k} {kd} {ix} sim admit fresh kkd gkk
  with keepKeySet cut in kks
... | false =
  c , inj₁ refl , mkSim
    invS' (invCone sim)
    (rls-substL (sym kr-eq) (rowMatch sim))
    (orderSim-substL (sym kr-eq) (rowMatch sim) (orderMatch sim))
    (factMatch sim)
    (onceMatch sim)
    (λ eq → ⊥-elim (false≢true (trans (sym kks) eq)))
    gc'
  where
    ph  = if opens? fam s k ix (next s) kd then popen else pheld
    nr  = mkRow k ix (next s) kd ph (tick s) (tick s)
    invS' = step-inv (invFull sim) (sArrive admit fresh)
    kr-eq : keepRows cut (nr ∷ rows s) ≡ keepRows cut (rows s)
    kr-eq rewrite kkd = refl
    gc' : ∀ r → Any (_≡ r) (nr ∷ rows s) → keepKind cut (kind r) ≡ false → gk (key r) ≡ true
    gc' _ (here refl) _  = gkk
    gc' q (there mq)  dk = ghostCover sim q mq dk
... | true with closed c in clC
...   | true =
  c , inj₁ refl , mkSim
    invS' (invCone sim)
    (rls-substL (sym kr-eq) (rowMatch sim))
    (orderSim-substL (sym kr-eq) (rowMatch sim) (orderMatch sim))
    (factMatch sim)
    (onceMatch sim)
    (λ _ → eclSC , λ x → trans (cong (elem x) ms-stay) (emSC x))
    gc'
  where
    ph  = if opens? fam s k ix (next s) kd then popen else pheld
    nr  = mkRow k ix (next s) kd ph (tick s) (tick s)
    invS' = step-inv (invFull sim) (sArrive admit fresh)
    kr-eq : keepRows cut (nr ∷ rows s) ≡ keepRows cut (rows s)
    kr-eq rewrite kkd = refl
    gc' : ∀ r → Any (_≡ r) (nr ∷ rows s) → keepKind cut (kind r) ≡ false → gk (key r) ≡ true
    gc' _ (here refl) _  = gkk
    gc' q (there mq)  dk = ghostCover sim q mq dk
    eclSC = proj₁ (keySetMatch sim kks)
    emSC  = proj₂ (keySetMatch sim kks)
    hho   = keySetOk cut kks
    clS   = trans eclSC clC
    case-admit : closed s ≡ false ⊎ T (elem k (members s)) → closed s ≡ true → T (elem k (members s))
    case-admit (inj₁ cf) ct = ⊥-elim (true≢false (trans (sym ct) cf))
    case-admit (inj₂ t)  _  = t
    inMs = case-admit (admit hho) clS
    go-add : hasHeldOnce fam ≡ true → elem k (members s) ≡ true →
             (if hasHeldOnce fam then addMember k (members s) else members s) ≡ members s
    go-add h e rewrite h | e = refl
    ms-stay = go-add hho (T→≡true inMs)
...   | false =
  c' , inj₂ stepC , mkSim
    invS' invC'
    (rls-substL (sym kr-eq) (rowMatch sim))
    (orderSim-substL (sym kr-eq) (rowMatch sim) (orderMatch sim))
    (factMatch sim)
    (onceMatch sim)
    (λ _ → eclSC , em')
    gc'
  where
    ph  = if opens? fam s k ix (next s) kd then popen else pheld
    nr  = mkRow k ix (next s) kd ph (tick s) (tick s)
    invS' = step-inv (invFull sim) (sArrive admit fresh)
    kr-eq : keepRows cut (nr ∷ rows s) ≡ keepRows cut (rows s)
    kr-eq rewrite kkd = refl
    gc' : ∀ r → Any (_≡ r) (nr ∷ rows s) → keepKind cut (kind r) ≡ false → gk (key r) ≡ true
    gc' _ (here refl) _  = gkk
    gc' q (there mq)  dk = ghostCover sim q mq dk
    eclSC = proj₁ (keySetMatch sim kks)
    emSC  = proj₂ (keySetMatch sim kks)
    hho   = keySetOk cut kks
    stepC = cGhost kks gkk clC
    c'    = record c { members = addMember k (members c) ; tick = suc (tick c) }
    invC' = coneStep-inv (invCone sim) stepC
    em' : ∀ x → elem x (if hasHeldOnce fam then addMember k (members s) else members s) ≡
                elem x (addMember k (members c))
    em' x rewrite hho =
      trans (elem-addMember k (members s) x)
            (trans (∨-cong refl (emSC x))
                   (sym (elem-addMember k (members c) x)))

sim-arrive-kept : ∀ {fam cut gk s c k kd ix} →
  (sim : Sim fam cut gk s c) →
  (admit : hasHeldOnce fam ≡ true → closed s ≡ false ⊎ T (elem k (members s))) →
  (fresh : ∀ q → Any (_≡ q) (rows s) → ¬ (key q ≡ k × index q ≡ ix)) →
  keepKind cut kd ≡ true →
  let ph  = if opens? fam s k ix (next s) kd then popen else pheld
      ms' = if hasHeldOnce fam then addMember k (members s) else members s
      nr  = mkRow k ix (next s) kd ph (tick s) (tick s)
      s'  = record s { rows = nr ∷ rows s ; members = ms' ; tick = suc (tick s) ; next = suc (next s) }
  in Σ UState (λ c' → (c' ≡ c ⊎ ConeStep fam cut gk c c') × Sim fam cut gk s' c')
sim-arrive-kept {fam} {cut} {gk} {s} {c} {k} {kd} {ix} sim admit fresh kkd =
  go (opens? fam s k ix (next s) kd) refl
  where
    invS' = step-inv (invFull sim) (sArrive admit fresh)

    admitC : keepKeySet cut ≡ true → closed c ≡ false ⊎ T (elem k (members c))
    admitC kks =
      let ecl , em = keySetMatch sim kks
      in case-a (admit (keySetOk cut kks)) ecl em
      where
        case-a : closed s ≡ false ⊎ T (elem k (members s)) →
                 closed s ≡ closed c →
                 (∀ x → elem x (members s) ≡ elem x (members c)) →
                 closed c ≡ false ⊎ T (elem k (members c))
        case-a (inj₁ cf) ecl _  = inj₁ (trans (sym ecl) cf)
        case-a (inj₂ tm) _   em = inj₂ (≡true→T (trans (sym (em k)) (T→≡true tm)))

    freshC : ∀ q' → Any (_≡ q') (rows c) → ¬ (key q' ≡ k × index q' ≡ ix)
    freshC q' mq' (qk' , qi') =
      let q , ab = at-fromR (rowMatch sim) mq'
          rs     = at-sim ab
          mq     = proj₁ (filterB-any-back (at-memL ab))
      in fresh q mq (trans (rsKey rs) qk' , trans (rsIndex rs) qi')

    ms-agree : keepKeySet cut ≡ true →
               ∀ x → elem x (if hasHeldOnce fam then addMember k (members s) else members s) ≡
                     elem x (if keepKeySet cut then addMember k (members c) else members c)
    ms-agree kks x rewrite kks | keySetOk cut kks =
      let _ , em = keySetMatch sim kks
      in trans (elem-addMember k (members s) x)
               (trans (∨-cong refl (em x))
                      (sym (elem-addMember k (members c) x)))

    gc' : ∀ ph → ∀ r → Any (_≡ r) (mkRow k ix (next s) kd ph (tick s) (tick s) ∷ rows s) →
          keepKind cut (kind r) ≡ false → gk (key r) ≡ true
    gc' _ _ (here refl) dk = ⊥-elim (true≢false (trans (sym kkd) dk))
    gc' _ q (there mq)  dk = ghostCover sim q mq dk

    kr-cons : ∀ ph → keepRows cut (mkRow k ix (next s) kd ph (tick s) (tick s) ∷ rows s) ≡
                     mkRow k ix (next s) kd ph (tick s) (tick s) ∷ keepRows cut (rows s)
    kr-cons _ rewrite kkd = refl

    idMap : ∀ q q' → AtBoth (rowMatch sim) q q' → id q' ≢ next c → id q ≢ next s
    idMap q _ ab _ = <⇒≢ (idsBelow (invFull sim) q (proj₁ (filterB-any-back (at-memL ab))))

    mk-stepC : Step (coneFam fam cut) c (actArrive k kd ix) _
    mk-stepC = sArrive admitC freshC

    arrive-ok : ∀ k' kd' ix' → actArrive k kd ix ≡ actArrive k' kd' ix' → keepKind cut kd' ≡ true
    arrive-ok _ _ _ refl = kkd

    finish-step : ∀ {phS phC} →
      (opens? fam s k ix (next s) kd ≡ phS) →
      (opens? (coneFam fam cut) c k ix (next c) kd ≡ phC) →
      (if phS then popen else pheld) ≡ (if phC then popen else pheld) →
      let ph  = if opens? fam s k ix (next s) kd then popen else pheld
          ms' = if hasHeldOnce fam then addMember k (members s) else members s
          nr  = mkRow k ix (next s) kd ph (tick s) (tick s)
          s'  = record s { rows = nr ∷ rows s ; members = ms' ; tick = suc (tick s) ; next = suc (next s) }
      in Σ UState (λ c' → (c' ≡ c ⊎ ConeStep fam cut gk c c') × Sim fam cut gk s' c')
    finish-step {phS} {phC} eqS eqC phEq =
      let ph1   = if opens? fam s k ix (next s) kd then popen else pheld
          ph2   = if opens? (coneFam fam cut) c k ix (next c) kd then popen else pheld
          ph1≡2 : ph1 ≡ ph2
          ph1≡2 = trans (cong (λ b → if b then popen else pheld) eqS)
                        (trans phEq (sym (cong (λ b → if b then popen else pheld) eqC)))
          stepC = cStep mk-stepC arrive-ok
          invC' = coneStep-inv (invCone sim) stepC
          rsim  = mkRowSim refl refl refl ph1≡2
          rls0  = rls-cons rsim (rowMatch sim)
          ord0  = orderSim-cons-fresh
                    (clock-keepRows cut (clockOk (invFull sim)))
                    (clockOk (invCone sim))
                    refl refl refl refl (orderMatch sim)
      in _ , inj₂ stepC , mkSim
           invS' invC'
           (rls-substL (sym (kr-cons ph1)) rls0)
           (orderSim-substL (sym (kr-cons ph1)) rls0 ord0)
           (factMatch sim)
           (onceMatch sim)
           (λ kks → proj₁ (keySetMatch sim kks) , ms-agree kks)
           (gc' ph1)

    go : ∀ b → opens? fam s k ix (next s) kd ≡ b →
         let ph  = if opens? fam s k ix (next s) kd then popen else pheld
             ms' = if hasHeldOnce fam then addMember k (members s) else members s
             nr  = mkRow k ix (next s) kd ph (tick s) (tick s)
             s'  = record s { rows = nr ∷ rows s ; members = ms' ; tick = suc (tick s) ; next = suc (next s) }
         in Σ UState (λ c' → (c' ≡ c ⊎ ConeStep fam cut gk c c') × Sim fam cut gk s' c')
    go true opS =
      let opC = opens-mono sim k ix (next s) (next c) kd idMap opS
      in finish-step opS opC refl
    go false opS with opens? (coneFam fam cut) c k ix (next c) kd in opC
    ... | false = finish-step opS opC refl
    ... | true  =
      let loose : isLoose fam cut gk k kd ≡ true
          loose = is-loose (isLoose fam cut gk k kd) refl
          stepC = cArriveHeld kkd loose admitC freshC opC
          invC' = coneStep-inv (invCone sim) stepC
          ph1   = if opens? fam s k ix (next s) kd then popen else pheld
          ph1≡h : ph1 ≡ pheld
          ph1≡h = cong (λ b → if b then popen else pheld) opS
          rsim  = mkRowSim refl refl refl ph1≡h
          rls0  = rls-cons rsim (rowMatch sim)
          ord0  = orderSim-cons-fresh
                    (clock-keepRows cut (clockOk (invFull sim)))
                    (clockOk (invCone sim))
                    refl refl refl refl (orderMatch sim)
      in _ , inj₂ stepC , mkSim
           invS' invC'
           (rls-substL (sym (kr-cons ph1)) rls0)
           (orderSim-substL (sym (kr-cons ph1)) rls0 ord0)
           (factMatch sim)
           (onceMatch sim)
           (λ kks → proj₁ (keySetMatch sim kks) , ms-agree kks)
           (gc' ph1)
      where
        is-loose : ∀ b → isLoose fam cut gk k kd ≡ b → b ≡ true
        is-loose true  _  = refl
        is-loose false nl =
          ⊥-elim (true≢false (trans (sym (opens-strict sim k ix kd nl opC)) opS))

sim-dropped-resolve-like : ∀ {fam cut gk s c ident r ph} →
  (sim : Sim fam cut gk s c) →
  Any (_≡ r) (rows s) →
  id r ≡ ident →
  keepKind cut (kind r) ≡ false →
  let rs' = setRowPhase ident ph (rows s)
      fs' = set2 (facts s) (key r) (kind r) true
      op' = sealOnce fam (closed s) (members s) fs' (oncePhase s)
      s'  = record s { rows = rs' ; facts = fs' ; oncePhase = op' ; tick = suc (tick s) }
  in UnifiedInv fam s' →
     Σ UState (λ c' → (c' ≡ c ⊎ ConeStep fam cut gk c c') × Sim fam cut gk s' c')
sim-dropped-resolve-like {fam} {cut} {gk} {s} {c} {ident} {r} {ph} sim mr eid kkd invS' =
  go (keepKeySet cut) refl
  where
    rs' = setRowPhase ident ph (rows s)
    fs' = set2 (facts s) (key r) (kind r) true
    op' = sealOnce fam (closed s) (members s) fs' (oncePhase s)
    s'  = record s { rows = rs' ; facts = fs' ; oncePhase = op' ; tick = suc (tick s) }

    kr-eq : keepRows cut rs' ≡ keepRows cut (rows s)
    kr-eq = trans (keepRows-setPhase cut ident ph (rows s))
                  (setPhase-skip ident ph (keepRows cut (rows s))
                    (λ q mq eq → dropped-absent-in-keep cut (idsDistinct (invFull sim)) mr kkd q mq (trans eq (sym eid))))

    fm' : ∀ k' kd' → keepKind cut kd' ≡ true → fs' k' kd' ≡ facts c k' kd'
    fm' k' kd' kkd' =
      trans (set2-miss (facts s) (key r) (kind r) true k' kd'
              (λ { (_ , ed) → true≢false (trans (sym kkd') (trans (cong (keepKind cut) ed) kkd)) }))
            (factMatch sim k' kd' kkd')

    gc' : ∀ q → Any (_≡ q) rs' → keepKind cut (kind q) ≡ false → gk (key q) ≡ true
    gc' q mq dk =
      let p , mp , ek , ed = setPhase-key-kind ident ph (rows s) mq
      in subst (λ x → gk x ≡ true) (sym ek)
               (ghostCover sim p mp (subst (λ x → keepKind cut x ≡ false) ed dk))

    go : ∀ b → keepKeySet cut ≡ b →
         Σ UState (λ c' → (c' ≡ c ⊎ ConeStep fam cut gk c c') × Sim fam cut gk s' c')
    go false kks =
      c , inj₁ refl , mkSim
        invS' (invCone sim)
        (rls-substL (sym kr-eq) (rowMatch sim))
        (orderSim-substL (sym kr-eq) (rowMatch sim) (orderMatch sim))
        fm'
        (λ o ko → trans (sealOnce-no-keySet fam cut (closed s) (members s) fs' (oncePhase s) o kks ko)
                        (proj₁ (onceMatch sim o ko))
                , proj₂ (onceMatch sim o ko))
        (λ eq → ⊥-elim (false≢true (trans (sym kks) eq)))
        gc'
    go true kks with closed c in clC
    ... | false =
      let ecl , _ = keySetMatch sim kks
          clS     = trans ecl clC
      in c , inj₁ refl , mkSim
           invS' (invCone sim)
           (rls-substL (sym kr-eq) (rowMatch sim))
           (orderSim-substL (sym kr-eq) (rowMatch sim) (orderMatch sim))
           fm'
           (λ o ko → trans (trans (cong (λ cl → sealOnce fam cl (members s) fs' (oncePhase s) o) clS)
                                  (sealOnce-not-closed fam (members s) fs' (oncePhase s) o))
                           (proj₁ (onceMatch sim o ko))
                   , proj₂ (onceMatch sim o ko))
           (keySetMatch sim)
           gc'
    ... | true =
      let stepC = cSeal kks clC
          c'    = record c { oncePhase = sealOnce (coneFam fam cut) true (members c) (facts c) (oncePhase c)
                           ; tick = suc (tick c) }
          invC' = coneStep-inv (invCone sim) stepC
          om' : ∀ o → keepOnce cut o ≡ true →
                op' o ≡ sealOnce (coneFam fam cut) true (members c) (facts c) (oncePhase c) o ×
                onceFacts s o ≡ onceFacts c o
          om' o ko =
            sealOnce-agree fam cut (closed s) true (members s) (members c) fs' (facts c)
              (oncePhase s) (oncePhase c) o ko
              (λ kks' → let ecl , em = keySetMatch sim kks' in trans ecl clC , em)
              fm'
              (proj₁ (onceMatch sim o ko))
            , proj₂ (onceMatch sim o ko)
      in c' , inj₂ stepC , mkSim
           invS' invC'
           (rls-substL (sym kr-eq) (rowMatch sim))
           (orderSim-substL (sym kr-eq) (rowMatch sim) (orderMatch sim))
           fm'
           om'
           (keySetMatch sim)
           gc'

------------------------------------------------------------------------
-- Single-step simulation: every full step maps to 0 or 1 cone step!
------------------------------------------------------------------------

sim-step : ∀ {fam cut gk s c a s'} →
           Sim fam cut gk s c →
           FullStep fam cut gk s a s' →
           Σ UState (λ c' → (c' ≡ c ⊎ ConeStep fam cut gk c c') × Sim fam cut gk s' c')

-- 1. Arrive
sim-step {cut = cut} sim (fs-step (sArrive {k = k} {kd = kd} {ix = ix} admit fresh) gh)
  with keepKind cut kd in kkd
... | false = sim-arrive-dropped sim admit fresh kkd (gh k kd ix refl kkd)
... | true  = sim-arrive-kept sim admit fresh kkd

-- 2. Open
sim-step {fam} {cut} {gk} {s} {c} sim (fs-step st@(sOpen {ident = ident} {r = r} mr eid phr opS) _)
  with keepKind cut (kind r) in kkd
... | false =
  let invS' = step-inv (invFull sim) st
      kr-eq : keepRows cut (openRowAt ident (tick s) (rows s)) ≡ keepRows cut (rows s)
      kr-eq = trans (keepRows-openRowAt cut ident (tick s) (rows s))
                    (openRowAt-skip ident (tick s) (keepRows cut (rows s))
                      (λ q mq eq → dropped-absent-in-keep cut (idsDistinct (invFull sim)) mr kkd q mq (trans eq (sym eid))))
      gc' : ∀ q → Any (_≡ q) (openRowAt ident (tick s) (rows s)) →
            keepKind cut (kind q) ≡ false → gk (key q) ≡ true
      gc' q mq dk =
        let p , mp , ek , ed = openRowAt-key-kind ident (tick s) (rows s) mq
        in subst (λ x → gk x ≡ true) (sym ek)
                 (ghostCover sim p mp (subst (λ x → keepKind cut x ≡ false) ed dk))
  in c , inj₁ refl , mkSim
       invS' (invCone sim)
       (rls-substL (sym kr-eq) (rowMatch sim))
       (orderSim-substL (sym kr-eq) (rowMatch sim) (orderMatch sim))
       (factMatch sim)
       (onceMatch sim)
       (keySetMatch sim)
       gc'
... | true =
  let invS'   = step-inv (invFull sim) st
      r' , ab = at-fromL (rowMatch sim) (filterB-any-fwd mr kkd)
      rs      = at-sim ab
      dL      = distinct-filterB (λ q → keepKind cut (kind q)) (idsDistinct (invFull sim))
      dR      = idsDistinct (invCone sim)
      idMap : ∀ q q' → AtBoth (rowMatch sim) q q' → id q' ≢ id r' → id q ≢ id r
      idMap q q' abq neC eqS = neC (proj₁ (at-same-id dL dR abq ab) eqS)
      opS' : opens? fam s (key r') (index r') (id r) (kind r') ≡ true
      opS' = subst (λ kd → opens? fam s (key r') (index r') (id r) kd ≡ true) (rsKind rs)
               (subst (λ ix → opens? fam s (key r') ix (id r) (kind r) ≡ true) (rsIndex rs)
                 (subst (λ k → opens? fam s k (index r) (id r) (kind r) ≡ true) (rsKey rs) opS))
      opC     = opens-mono sim (key r') (index r') (id r) (id r') (kind r') idMap opS'
      stepC   = cStep (sOpen (at-memR ab) refl (trans (sym (rsPhase rs)) phr) opC) (λ _ _ _ ())
      invC'   = coneStep-inv (invCone sim) stepC
      rls0    = rls-openRowAt (rowMatch sim) (tick s) (tick c) dL dR ab
      ord0    = orderSim-openRowAt (rowMatch sim) (tick s) (tick c) dL dR ab
                  (clock-keepRows cut (clockOk (invFull sim))) (clockOk (invCone sim)) (orderMatch sim)
      kr-eq : keepRows cut (openRowAt ident (tick s) (rows s)) ≡
              openRowAt (id r) (tick s) (keepRows cut (rows s))
      kr-eq = trans (keepRows-openRowAt cut ident (tick s) (rows s))
                    (cong (λ i → openRowAt i (tick s) (keepRows cut (rows s))) (sym eid))
      gc' : ∀ q → Any (_≡ q) (openRowAt ident (tick s) (rows s)) →
            keepKind cut (kind q) ≡ false → gk (key q) ≡ true
      gc' q mq dk =
        let p , mp , ek , ed = openRowAt-key-kind ident (tick s) (rows s) mq
        in subst (λ x → gk x ≡ true) (sym ek)
                 (ghostCover sim p mp (subst (λ x → keepKind cut x ≡ false) ed dk))
  in _ , inj₂ stepC , mkSim
       invS' invC'
       (rls-substL (sym kr-eq) rls0)
       (orderSim-substL (sym kr-eq) rls0 ord0)
       (factMatch sim)
       (onceMatch sim)
       (keySetMatch sim)
       gc'

-- 3. Meet
sim-step sim (fs-step (sMeet _ _ _) _) = _ , inj₁ refl , sim

-- 4. Resolve
sim-step {fam} {cut} {gk} {s} {c} sim (fs-step st@(sResolve {ident = ident} {r = r} mr eid phr) _)
  with keepKind cut (kind r) in kkd
... | false = sim-dropped-resolve-like sim mr eid kkd (step-inv (invFull sim) st)
... | true =
  let invS'   = step-inv (invFull sim) st
      r' , ab = at-fromL (rowMatch sim) (filterB-any-fwd mr kkd)
      rs      = at-sim ab
      dL      = distinct-filterB (λ q → keepKind cut (kind q)) (idsDistinct (invFull sim))
      dR      = idsDistinct (invCone sim)
      stepC   = cStep (sResolve (at-memR ab) refl (trans (sym (rsPhase rs)) phr)) (λ _ _ _ ())
      invC'   = coneStep-inv (invCone sim) stepC
      rls0    = rls-setPhase (rowMatch sim) pres dL dR ab
      ord0    = orderSim-setPhase (rowMatch sim) pres dL dR ab (orderMatch sim)
      kr-eq : keepRows cut (setRowPhase ident pres (rows s)) ≡
              setRowPhase (id r) pres (keepRows cut (rows s))
      kr-eq = trans (keepRows-setPhase cut ident pres (rows s))
                    (cong (λ i → setRowPhase i pres (keepRows cut (rows s))) (sym eid))
      fsS'    = set2 (facts s) (key r) (kind r) true
      fsC'    = set2 (facts c) (key r') (kind r') true
      fm'     = fm-set2-agree sim rs refl
      om' : ∀ o → keepOnce cut o ≡ true →
            sealOnce fam (closed s) (members s) fsS' (oncePhase s) o ≡
            sealOnce (coneFam fam cut) (closed c) (members c) fsC' (oncePhase c) o ×
            onceFacts s o ≡ onceFacts c o
      om' o ko =
        sealOnce-agree fam cut (closed s) (closed c) (members s) (members c) fsS' fsC'
          (oncePhase s) (oncePhase c) o ko (keySetMatch sim) fm' (proj₁ (onceMatch sim o ko))
        , proj₂ (onceMatch sim o ko)
      gc' : ∀ q → Any (_≡ q) (setRowPhase ident pres (rows s)) →
            keepKind cut (kind q) ≡ false → gk (key q) ≡ true
      gc' q mq dk =
        let p , mp , ek , ed = setPhase-key-kind ident pres (rows s) mq
        in subst (λ x → gk x ≡ true) (sym ek)
                 (ghostCover sim p mp (subst (λ x → keepKind cut x ≡ false) ed dk))
  in _ , inj₂ stepC , mkSim
       invS' invC'
       (rls-substL (sym kr-eq) rls0)
       (orderSim-substL (sym kr-eq) rls0 ord0)
       fm' om' (keySetMatch sim) gc'

-- 5. GiveUp
sim-step {fam} {cut} {gk} {s} {c} sim (fs-step st@(sGiveUp {ident = ident} {r = r} mr eid phr) _)
  with keepKind cut (kind r) in kkd
... | false = sim-dropped-resolve-like sim mr eid kkd (step-inv (invFull sim) st)
... | true =
  let invS'   = step-inv (invFull sim) st
      r' , ab = at-fromL (rowMatch sim) (filterB-any-fwd mr kkd)
      rs      = at-sim ab
      dL      = distinct-filterB (λ q → keepKind cut (kind q)) (idsDistinct (invFull sim))
      dR      = idsDistinct (invCone sim)
      stepC   = cStep (sGiveUp (at-memR ab) refl (trans (sym (rsPhase rs)) phr)) (λ _ _ _ ())
      invC'   = coneStep-inv (invCone sim) stepC
      rls0    = rls-setPhase (rowMatch sim) pgaveup dL dR ab
      ord0    = orderSim-setPhase (rowMatch sim) pgaveup dL dR ab (orderMatch sim)
      kr-eq : keepRows cut (setRowPhase ident pgaveup (rows s)) ≡
              setRowPhase (id r) pgaveup (keepRows cut (rows s))
      kr-eq = trans (keepRows-setPhase cut ident pgaveup (rows s))
                    (cong (λ i → setRowPhase i pgaveup (keepRows cut (rows s))) (sym eid))
      fsS'    = set2 (facts s) (key r) (kind r) true
      fsC'    = set2 (facts c) (key r') (kind r') true
      fm'     = fm-set2-agree sim rs refl
      om' : ∀ o → keepOnce cut o ≡ true →
            sealOnce fam (closed s) (members s) fsS' (oncePhase s) o ≡
            sealOnce (coneFam fam cut) (closed c) (members c) fsC' (oncePhase c) o ×
            onceFacts s o ≡ onceFacts c o
      om' o ko =
        sealOnce-agree fam cut (closed s) (closed c) (members s) (members c) fsS' fsC'
          (oncePhase s) (oncePhase c) o ko (keySetMatch sim) fm' (proj₁ (onceMatch sim o ko))
        , proj₂ (onceMatch sim o ko)
      gc' : ∀ q → Any (_≡ q) (setRowPhase ident pgaveup (rows s)) →
            keepKind cut (kind q) ≡ false → gk (key q) ≡ true
      gc' q mq dk =
        let p , mp , ek , ed = setPhase-key-kind ident pgaveup (rows s) mq
        in subst (λ x → gk x ≡ true) (sym ek)
                 (ghostCover sim p mp (subst (λ x → keepKind cut x ≡ false) ed dk))
  in _ , inj₂ stepC , mkSim
       invS' invC'
       (rls-substL (sym kr-eq) rls0)
       (orderSim-substL (sym kr-eq) rls0 ord0)
       fm' om' (keySetMatch sim) gc'

-- 6. Withdraw
sim-step {fam} {cut} {gk} {s} {c} sim (fs-step st@(sWithdraw {ident = ident} {r = r} mr eid phr) _)
  with keepKind cut (kind r) in kkd
... | false =
  let invS' = step-inv (invFull sim) st
      kr-eq : keepRows cut (setRowPhase ident pwithdrawn (rows s)) ≡ keepRows cut (rows s)
      kr-eq = trans (keepRows-setPhase cut ident pwithdrawn (rows s))
                    (setPhase-skip ident pwithdrawn (keepRows cut (rows s))
                      (λ q mq eq → dropped-absent-in-keep cut (idsDistinct (invFull sim)) mr kkd q mq (trans eq (sym eid))))
      gc' : ∀ q → Any (_≡ q) (setRowPhase ident pwithdrawn (rows s)) →
            keepKind cut (kind q) ≡ false → gk (key q) ≡ true
      gc' q mq dk =
        let p , mp , ek , ed = setPhase-key-kind ident pwithdrawn (rows s) mq
        in subst (λ x → gk x ≡ true) (sym ek)
                 (ghostCover sim p mp (subst (λ x → keepKind cut x ≡ false) ed dk))
  in c , inj₁ refl , mkSim
       invS' (invCone sim)
       (rls-substL (sym kr-eq) (rowMatch sim))
       (orderSim-substL (sym kr-eq) (rowMatch sim) (orderMatch sim))
       (factMatch sim) (onceMatch sim) (keySetMatch sim) gc'
... | true =
  let invS'   = step-inv (invFull sim) st
      r' , ab = at-fromL (rowMatch sim) (filterB-any-fwd mr kkd)
      rs      = at-sim ab
      dL      = distinct-filterB (λ q → keepKind cut (kind q)) (idsDistinct (invFull sim))
      dR      = idsDistinct (invCone sim)
      stepC   = cStep (sWithdraw (at-memR ab) refl (trans (sym (rsPhase rs)) phr)) (λ _ _ _ ())
      invC'   = coneStep-inv (invCone sim) stepC
      rls0    = rls-setPhase (rowMatch sim) pwithdrawn dL dR ab
      ord0    = orderSim-setPhase (rowMatch sim) pwithdrawn dL dR ab (orderMatch sim)
      kr-eq : keepRows cut (setRowPhase ident pwithdrawn (rows s)) ≡
              setRowPhase (id r) pwithdrawn (keepRows cut (rows s))
      kr-eq = trans (keepRows-setPhase cut ident pwithdrawn (rows s))
                    (cong (λ i → setRowPhase i pwithdrawn (keepRows cut (rows s))) (sym eid))
      gc' : ∀ q → Any (_≡ q) (setRowPhase ident pwithdrawn (rows s)) →
            keepKind cut (kind q) ≡ false → gk (key q) ≡ true
      gc' q mq dk =
        let p , mp , ek , ed = setPhase-key-kind ident pwithdrawn (rows s) mq
        in subst (λ x → gk x ≡ true) (sym ek)
                 (ghostCover sim p mp (subst (λ x → keepKind cut x ≡ false) ed dk))
  in _ , inj₂ stepC , mkSim
       invS' invC'
       (rls-substL (sym kr-eq) rls0)
       (orderSim-substL (sym kr-eq) rls0 ord0)
       (factMatch sim) (onceMatch sim) (keySetMatch sim) gc'

-- 7. Revert
sim-step {fam} {cut} {gk} {s} {c} sim (fs-step st@(sRevert {ident = ident} {r = r} mrRev mr eid resR notOw guard ou) _)
  with keepKind cut (kind r) in kkd
... | false =
  let invS' = step-inv (invFull sim) st
      rsS'  = revertRow (restampOnRevert fam) ident (tick s) (rows s)
      kr-eq : keepRows cut rsS' ≡ keepRows cut (rows s)
      kr-eq = trans (keepRows-revertRow cut (restampOnRevert fam) ident (tick s) (rows s))
                    (revertRow-skip (restampOnRevert fam) ident (tick s) (keepRows cut (rows s))
                      (λ q mq eq → dropped-absent-in-keep cut (idsDistinct (invFull sim)) mr kkd q mq (trans eq (sym eid))))
      fm' : ∀ k' kd' → keepKind cut kd' ≡ true →
            set2 (facts s) (key r) (kind r) (hasResolved rsS' (key r) (kind r)) k' kd' ≡ facts c k' kd'
      fm' k' kd' kkd' =
        trans (set2-miss (facts s) (key r) (kind r) (hasResolved rsS' (key r) (kind r)) k' kd'
                (λ { (_ , ed) → true≢false (trans (sym kkd') (trans (cong (keepKind cut) ed) kkd)) }))
              (factMatch sim k' kd' kkd')
      gc' : ∀ q → Any (_≡ q) rsS' → keepKind cut (kind q) ≡ false → gk (key q) ≡ true
      gc' q mq dk =
        let p , mp , ek , ed = revertRow-key-kind (restampOnRevert fam) ident (tick s) (rows s) mq
        in subst (λ x → gk x ≡ true) (sym ek)
                 (ghostCover sim p mp (subst (λ x → keepKind cut x ≡ false) ed dk))
  in c , inj₁ refl , mkSim
       invS' (invCone sim)
       (rls-substL (sym kr-eq) (rowMatch sim))
       (orderSim-substL (sym kr-eq) (rowMatch sim) (orderMatch sim))
       fm' (onceMatch sim) (keySetMatch sim) gc'
... | true =
  let invS'   = step-inv (invFull sim) st
      r' , ab = at-fromL (rowMatch sim) (filterB-any-fwd mr kkd)
      rs      = at-sim ab
      dL      = distinct-filterB (λ q → keepKind cut (kind q)) (idsDistinct (invFull sim))
      dR      = idsDistinct (invCone sim)
      resR' : isResolved (phase r') ≡ true
      resR' = trans (sym (cong isResolved (rsPhase rs))) resR
      notOw' : oneWayKind fam (kind r') ≡ false
      notOw' = subst (λ kd → oneWayKind fam kd ≡ false) (rsKind rs) notOw
      guardC : ∀ q' → Any (_≡ q') (rows c) → id q' ≢ id r' → key q' ≡ key r' →
               isOblig (phase q') ≡ true → NotBehind (coneFam fam cut) r' q'
      guardC q' mq' neC ekC obC =
        let q , abq = at-fromR (rowMatch sim) mq'
            sq      = at-sim abq
            mq      = proj₁ (filterB-any-back (at-memL abq))
            neS : id q ≢ id r
            neS eq = neC (proj₁ (at-same-id dL dR abq ab) eq)
            ekS : key q ≡ key r
            ekS = trans (rsKey sq) (trans ekC (sym (rsKey rs)))
            obS : isOblig (phase q) ≡ true
            obS = trans (cong isOblig (rsPhase sq)) obC
        in notBehind-shrink cut rs sq (guard q mq neS ekS obS)
      ouC     = onceUnlocked-cone sim (rsKind rs) ou
      stepC   = cStep (sRevert mrRev (at-memR ab) refl resR' notOw' guardC ouC) (λ _ _ _ ())
      invC'   = coneStep-inv (invCone sim) stepC
      rsS'    = revertRow (restampOnRevert fam) ident (tick s) (rows s)
      rsC'    = revertRow (restampOnRevert fam) (id r') (tick c) (rows c)
      rlsOrd  = rls-order-revert cut (restampOnRevert fam) ident (tick s) (tick c)
                  (rowMatch sim) dL dR ab eid (clockOk (invFull sim)) (clockOk (invCone sim)) (orderMatch sim)
      rls'    = proj₁ rlsOrd
      ord'    = proj₂ rlsOrd
      hr-eq' : hasResolved rsS' (key r) (kind r) ≡ hasResolved rsC' (key r') (kind r')
      hr-eq' = trans (hasResolved-rls cut {rs = rsS'} rls' (key r) (kind r) kkd)
                     (trans (cong (λ k → hasResolved rsC' k (kind r)) (rsKey rs))
                            (cong (hasResolved rsC' (key r')) (rsKind rs)))
      fm'     = fm-set2-agree sim rs hr-eq'
      gc' : ∀ q → Any (_≡ q) rsS' → keepKind cut (kind q) ≡ false → gk (key q) ≡ true
      gc' q mq dk =
        let p , mp , ek , ed = revertRow-key-kind (restampOnRevert fam) ident (tick s) (rows s) mq
        in subst (λ x → gk x ≡ true) (sym ek)
                 (ghostCover sim p mp (subst (λ x → keepKind cut x ≡ false) ed dk))
  in _ , inj₂ stepC , mkSim
       invS' invC' rls' ord' fm' (onceMatch sim) (keySetMatch sim) gc'

-- 8. CloseKeys
sim-step {fam} {cut} {s = s} {c = c} sim (fs-step st@(sCloseKeys hho notCl) _)
  with keepKeySet cut in kks
... | false =
  let invS' = step-inv (invFull sim) st
      om' : ∀ o → keepOnce cut o ≡ true →
            sealOnce fam true (members s) (facts s) (oncePhase s) o ≡ oncePhase c o ×
            onceFacts s o ≡ onceFacts c o
      om' o ko =
        trans (sealOnce-no-keySet fam cut true (members s) (facts s) (oncePhase s) o kks ko)
              (proj₁ (onceMatch sim o ko))
        , proj₂ (onceMatch sim o ko)
  in c , inj₁ refl , mkSim
       invS' (invCone sim) (rowMatch sim) (orderMatch sim) (factMatch sim) om'
       (λ eq → ⊥-elim (false≢true (trans (sym kks) eq)))
       (ghostCover sim)
... | true =
  let invS'   = step-inv (invFull sim) st
      ecl , em = keySetMatch sim kks
      notClC  = trans (sym ecl) notCl
      stepC   = cStep (sCloseKeys kks notClC) (λ _ _ _ ())
      invC'   = coneStep-inv (invCone sim) stepC
      om' : ∀ o → keepOnce cut o ≡ true →
            sealOnce fam true (members s) (facts s) (oncePhase s) o ≡
            sealOnce (coneFam fam cut) true (members c) (facts c) (oncePhase c) o ×
            onceFacts s o ≡ onceFacts c o
      om' o ko =
        sealOnce-agree fam cut true true (members s) (members c) (facts s) (facts c)
          (oncePhase s) (oncePhase c) o ko (λ _ → refl , em) (factMatch sim) (proj₁ (onceMatch sim o ko))
        , proj₂ (onceMatch sim o ko)
  in _ , inj₂ stepC , mkSim
       invS' invC' (rowMatch sim) (orderMatch sim) (factMatch sim) om'
       (λ _ → refl , em)
       (ghostCover sim)

-- 9. DropKey
sim-step {fam} {cut} {gk} {s} {c} sim (fs-step st@(sDropKey {k = k} nf idle) _) =
  let invS' = step-inv (invFull sim) st
      nfC   = notFrozen-cone sim nf
      idleC : IdleKey (rows c) k
      idleC q' mq' ek' =
        let q , ab = at-fromR (rowMatch sim) mq'
            sq     = at-sim ab
            mq     = proj₁ (filterB-any-back (at-memL ab))
        in trans (sym (cong isUnresolved (rsPhase sq)))
                 (idle q mq (trans (rsKey sq) ek'))
      stepC = cStep (sDropKey nfC idleC) (λ _ _ _ ())
      invC' = coneStep-inv (invCone sim) stepC
      rls0  = rls-dropKey k (rowMatch sim)
      ord0  = orderSim-dropKey k (rowMatch sim) (orderMatch sim)
      kr-eq = keepRows-dropKey cut k (rows s)
      fsS'  = dropKeyFacts k (facts s)
      fsC'  = dropKeyFacts k (facts c)
      fm'   = fm-dropKey-agree sim k
      ksm' : keepKeySet cut ≡ true →
             closed s ≡ closed c × (∀ x → elem x (dropMember k (members s)) ≡ elem x (dropMember k (members c)))
      ksm' kks =
        let ecl , em = keySetMatch sim kks
        in ecl , (λ x → trans (elem-dropMember k (members s) x)
                              (trans (∧-cong refl (em x))
                                     (sym (elem-dropMember k (members c) x))))
      om' : ∀ o → keepOnce cut o ≡ true →
            sealOnce fam (closed s) (dropMember k (members s)) fsS' (oncePhase s) o ≡
            sealOnce (coneFam fam cut) (closed c) (dropMember k (members c)) fsC' (oncePhase c) o ×
            onceFacts s o ≡ onceFacts c o
      om' o ko =
        sealOnce-agree fam cut (closed s) (closed c) (dropMember k (members s)) (dropMember k (members c))
          fsS' fsC' (oncePhase s) (oncePhase c) o ko ksm' fm' (proj₁ (onceMatch sim o ko))
        , proj₂ (onceMatch sim o ko)
      gc' : ∀ q → Any (_≡ q) (dropKeyRows k (rows s)) → keepKind cut (kind q) ≡ false → gk (key q) ≡ true
      gc' q mq dk = ghostCover sim q (proj₁ (dropKeyRows-mem mq)) dk
  in _ , inj₂ stepC , mkSim
       invS' invC'
       (rls-substL (sym kr-eq) rls0)
       (orderSim-substL (sym kr-eq) rls0 ord0)
       fm' om' ksm' gc'

-- 10. DropMember
sim-step {fam} {cut} {s = s} {c = c} sim (fs-step st@(sDropMember {k = k} hho nf inM idle) _)
  with keepKeySet cut in kks
... | false =
  let invS' = step-inv (invFull sim) st
      om' : ∀ o → keepOnce cut o ≡ true →
            sealOnce fam (closed s) (dropMember k (members s)) (facts s) (oncePhase s) o ≡ oncePhase c o ×
            onceFacts s o ≡ onceFacts c o
      om' o ko =
        trans (sealOnce-no-keySet fam cut (closed s) (dropMember k (members s)) (facts s) (oncePhase s) o kks ko)
              (proj₁ (onceMatch sim o ko))
        , proj₂ (onceMatch sim o ko)
  in c , inj₁ refl , mkSim
       invS' (invCone sim) (rowMatch sim) (orderMatch sim) (factMatch sim) om'
       (λ eq → ⊥-elim (false≢true (trans (sym kks) eq)))
       (ghostCover sim)
... | true =
  let invS'    = step-inv (invFull sim) st
      ecl , em = keySetMatch sim kks
      nfC      = notFrozen-cone sim nf
      inMC : T (elem k (members c))
      inMC = ≡true→T (trans (sym (em k)) (T→≡true inM))
      idleC : IdleKey (rows c) k
      idleC q' mq' ek' =
        let q , ab = at-fromR (rowMatch sim) mq'
            sq     = at-sim ab
            mq     = proj₁ (filterB-any-back (at-memL ab))
        in trans (sym (cong isUnresolved (rsPhase sq)))
                 (idle q mq (trans (rsKey sq) ek'))
      stepC = cStep (sDropMember kks nfC inMC idleC) (λ _ _ _ ())
      invC' = coneStep-inv (invCone sim) stepC
      ksm' : keepKeySet cut ≡ true →
             closed s ≡ closed c × (∀ x → elem x (dropMember k (members s)) ≡ elem x (dropMember k (members c)))
      ksm' _ =
        ecl , (λ x → trans (elem-dropMember k (members s) x)
                           (trans (∧-cong refl (em x))
                                  (sym (elem-dropMember k (members c) x))))
      om' : ∀ o → keepOnce cut o ≡ true →
            sealOnce fam (closed s) (dropMember k (members s)) (facts s) (oncePhase s) o ≡
            sealOnce (coneFam fam cut) (closed c) (dropMember k (members c)) (facts c) (oncePhase c) o ×
            onceFacts s o ≡ onceFacts c o
      om' o ko =
        sealOnce-agree fam cut (closed s) (closed c) (dropMember k (members s)) (dropMember k (members c))
          (facts s) (facts c) (oncePhase s) (oncePhase c) o ko ksm' (factMatch sim) (proj₁ (onceMatch sim o ko))
        , proj₂ (onceMatch sim o ko)
  in _ , inj₂ stepC , mkSim
       invS' invC' (rowMatch sim) (orderMatch sim) (factMatch sim) om' ksm' (ghostCover sim)

-- 11. ResolveOnce
sim-step {fam} {cut} {s = s} {c = c} sim (fs-step st@(sResolveOnce {o = o} spec op) _)
  with keepOnce cut o in ko
... | false =
  let invS' = step-inv (invFull sim) st
      om' : ∀ o' → keepOnce cut o' ≡ true →
            set1 (oncePhase s) o gres o' ≡ oncePhase c o' ×
            set1 (onceFacts s) o true o' ≡ onceFacts c o'
      om' o' ko' =
        let ne : o' ≢ o
            ne eq = true≢false (trans (sym ko') (trans (cong (keepOnce cut) eq) ko))
        in trans (set1-miss (oncePhase s) o gres o' ne) (proj₁ (onceMatch sim o' ko'))
         , trans (set1-miss (onceFacts s) o true o' ne) (proj₂ (onceMatch sim o' ko'))
  in c , inj₁ refl , mkSim
       invS' (invCone sim) (rowMatch sim) (orderMatch sim) (factMatch sim) om'
       (keySetMatch sim) (ghostCover sim)
... | true =
  let invS' = step-inv (invFull sim) st
      specC = trans (cong (λ b → if b then onceSpec fam o else nothing) ko) spec
      opC   = trans (sym (proj₁ (onceMatch sim o ko))) op
      stepC = cStep (sResolveOnce specC opC) (λ _ _ _ ())
      invC' = coneStep-inv (invCone sim) stepC
      om'   = om-set1-agree sim o gres true
  in _ , inj₂ stepC , mkSim
       invS' invC' (rowMatch sim) (orderMatch sim) (factMatch sim) om'
       (keySetMatch sim) (ghostCover sim)

-- 12. RevertOnce
sim-step {fam} {cut} {s = s} {c = c} sim (fs-step st@(sRevertOnce {o = o} mrRev spec res notOw noW) _)
  with keepOnce cut o in ko
... | false =
  let invS' = step-inv (invFull sim) st
      om' : ∀ o' → keepOnce cut o' ≡ true →
            set1 (oncePhase s) o gopen o' ≡ oncePhase c o' ×
            set1 (onceFacts s) o false o' ≡ onceFacts c o'
      om' o' ko' =
        let ne : o' ≢ o
            ne eq = true≢false (trans (sym ko') (trans (cong (keepOnce cut) eq) ko))
        in trans (set1-miss (oncePhase s) o gopen o' ne) (proj₁ (onceMatch sim o' ko'))
         , trans (set1-miss (onceFacts s) o false o' ne) (proj₂ (onceMatch sim o' ko'))
  in c , inj₁ refl , mkSim
       invS' (invCone sim) (rowMatch sim) (orderMatch sim) (factMatch sim) om'
       (keySetMatch sim) (ghostCover sim)
... | true =
  let invS' = step-inv (invFull sim) st
      specC = trans (cong (λ b → if b then onceSpec fam o else nothing) ko) spec
      resC  = trans (sym (proj₁ (onceMatch sim o ko))) res
      noWC : NoOnceWaiter (coneFam fam cut) (rows c) o
      noWC q' mq' ob' =
        let q , ab = at-fromR (rowMatch sim) mq'
            sq     = at-sim ab
            mq     = proj₁ (filterB-any-back (at-memL ab))
            ob     = trans (cong isOblig (rsPhase sq)) ob'
        in subst (λ kd → elem o (untilOncesOf (ruleOf (coneFam fam cut) kd)) ≡ false) (rsKind sq)
                 (untilOnces-shrink-false cut (kind q) o (noW q mq ob))
      stepC = cStep (sRevertOnce mrRev specC resC notOw noWC) (λ _ _ _ ())
      invC' = coneStep-inv (invCone sim) stepC
      om'   = om-set1-agree sim o gopen false
  in _ , inj₂ stepC , mkSim
       invS' invC' (rowMatch sim) (orderMatch sim) (factMatch sim) om'
       (keySetMatch sim) (ghostCover sim)

-- 13. Redeliver and 14. Stay
sim-step sim (fs-step (sRedeliver _) _) = _ , inj₁ refl , sim
sim-step sim (fs-step sStay _)          = _ , inj₁ refl , sim

------------------------------------------------------------------------
-- Multi-step reachability simulation.
------------------------------------------------------------------------

sim-reach : ∀ {fam cut gk s} →
            FullReach fam cut gk s →
            Σ UState (λ c → ConeReach fam cut gk c × Sim fam cut gk s c)
sim-reach {fam} {cut} {gk} fr-init =
  initState (coneFam fam cut) , cr-init , sim-init fam cut gk
sim-reach (fr-step reach fst) =
  let c , cr , sim    = sim-reach reach
      c' , stepC , s' = sim-step sim fst
  in c' , lift-cr cr stepC , s'
  where
    lift-cr : ∀ {fam cut gk c c'} →
              ConeReach fam cut gk c →
              (c' ≡ c ⊎ ConeStep fam cut gk c c') →
              ConeReach fam cut gk c'
    lift-cr cr (inj₁ refl) = cr
    lift-cr cr (inj₂ st)   = cr-step cr st

------------------------------------------------------------------------
-- Cone-reduced safety formulas and atom preservation.
------------------------------------------------------------------------

-- `earlier_resolved k kd`: every open row of `(k, kd)` has every earlier
-- row (smaller `index`, same `key` and `kind`) known at its opening resolved.
EarlierResolvedAt : UState → ℕ → ℕ → Set
EarlierResolvedAt s k kd =
  ∀ r → Any (_≡ r) (rows s) → key r ≡ k → kind r ≡ kd → phase r ≡ popen →
  ∀ q → Any (_≡ q) (rows s) → key q ≡ k → kind q ≡ kd →
        index q < index r → born q ≤ openedAt r →
        isResolved (phase q) ≡ true

-- Propositions whose atoms all lie inside the cone cut `cut`.
data ConeProp (fam : Fam) (cut : Cut fam) : Set where
  cpTrue         : ConeProp fam cut
  cpFalse        : ConeProp fam cut
  cpNot          : ConeProp fam cut → ConeProp fam cut
  cpAnd          : ConeProp fam cut → ConeProp fam cut → ConeProp fam cut
  cpOr           : ConeProp fam cut → ConeProp fam cut → ConeProp fam cut
  cpImp          : ConeProp fam cut → ConeProp fam cut → ConeProp fam cut
  cpOpened       : (k kd : ℕ) → keepKind cut kd ≡ true → ConeProp fam cut
  cpHeld         : (k kd : ℕ) → keepKind cut kd ≡ true → ConeProp fam cut
  cpSomeRes      : (k kd : ℕ) → keepKind cut kd ≡ true → ConeProp fam cut
  cpEarlierRes   : (k kd : ℕ) → keepKind cut kd ≡ true → ConeProp fam cut
  cpOpenedOnce   : (o : ℕ) → keepOnce cut o ≡ true → ConeProp fam cut
  cpResolvedOnce : (o : ℕ) → keepOnce cut o ≡ true → ConeProp fam cut
  cpMember       : (k : ℕ) → keepKeySet cut ≡ true → ConeProp fam cut

Sat : ∀ {fam cut} → UState → ConeProp fam cut → Set
Sat _ cpTrue               = ⊤
Sat _ cpFalse              = ⊥
Sat s (cpNot p)            = ¬ Sat s p
Sat s (cpAnd p q)          = Sat s p × Sat s q
Sat s (cpOr p q)           = Sat s p ⊎ Sat s q
Sat s (cpImp p q)          = Sat s p → Sat s q
Sat s (cpOpened k kd _)    = Opened s k kd
Sat s (cpHeld k kd _)      = Held s k kd
Sat s (cpSomeRes k kd _)   = SomeResolved s k kd
Sat s (cpEarlierRes k kd _) = EarlierResolvedAt s k kd
Sat s (cpOpenedOnce o _)   = OpenedOnce s o
Sat s (cpResolvedOnce o _) = ResolvedOnce s o
Sat s (cpMember k _)       = Member s k

sim-sat : ∀ {fam cut gk s c} → Sim fam cut gk s c →
          (p : ConeProp fam cut) →
          (Sat s p → Sat c p) × (Sat c p → Sat s p)
sim-sat _ cpTrue  = (λ _ → tt) , (λ _ → tt)
sim-sat _ cpFalse = (λ x → x) , (λ x → x)
sim-sat sim (cpNot p) =
  let fwd , bwd = sim-sat sim p
  in (λ np sc → np (bwd sc)) , (λ nc ss → nc (fwd ss))
sim-sat sim (cpAnd p q) =
  let fp , bp = sim-sat sim p
      fq , bq = sim-sat sim q
  in (λ { (sp , sq) → fp sp , fq sq }) , (λ { (cp , cq) → bp cp , bq cq })
sim-sat sim (cpOr p q) =
  let fp , bp = sim-sat sim p
      fq , bq = sim-sat sim q
  in (λ { (inj₁ sp) → inj₁ (fp sp) ; (inj₂ sq) → inj₂ (fq sq) })
   , (λ { (inj₁ cp) → inj₁ (bp cp) ; (inj₂ cq) → inj₂ (bq cq) })
sim-sat sim (cpImp p q) =
  let fp , bp = sim-sat sim p
      fq , bq = sim-sat sim q
  in (λ f cp → fq (f (bp cp))) , (λ f sp → bq (f (fp sp)))
sim-sat {cut = cut} {s = s} {c = c} sim (cpOpened k kd kkd) = fwd , bwd
  where
    fwd : Opened s k kd → Opened c k kd
    fwd (r , mr , ek , ed , ph) =
      let mf      = filterB-any-fwd mr (subst (λ x → keepKind cut x ≡ true) (sym ed) kkd)
          r' , ab = at-fromL (rowMatch sim) mf
          sr      = at-sim ab
      in r' , at-memR ab , trans (sym (rsKey sr)) ek , trans (sym (rsKind sr)) ed , trans (sym (rsPhase sr)) ph
    bwd : Opened c k kd → Opened s k kd
    bwd (r' , mr' , ek' , ed' , ph') =
      let r , ab = at-fromR (rowMatch sim) mr'
          sr     = at-sim ab
          mr     = proj₁ (filterB-any-back (at-memL ab))
      in r , mr , trans (rsKey sr) ek' , trans (rsKind sr) ed' , trans (rsPhase sr) ph'
sim-sat {cut = cut} {s = s} {c = c} sim (cpHeld k kd kkd) = fwd , bwd
  where
    fwd : Held s k kd → Held c k kd
    fwd (r , mr , ek , ed , ph) =
      let mf      = filterB-any-fwd mr (subst (λ x → keepKind cut x ≡ true) (sym ed) kkd)
          r' , ab = at-fromL (rowMatch sim) mf
          sr      = at-sim ab
      in r' , at-memR ab , trans (sym (rsKey sr)) ek , trans (sym (rsKind sr)) ed , trans (sym (rsPhase sr)) ph
    bwd : Held c k kd → Held s k kd
    bwd (r' , mr' , ek' , ed' , ph') =
      let r , ab = at-fromR (rowMatch sim) mr'
          sr     = at-sim ab
          mr     = proj₁ (filterB-any-back (at-memL ab))
      in r , mr , trans (rsKey sr) ek' , trans (rsKind sr) ed' , trans (rsPhase sr) ph'
sim-sat {cut = cut} {s = s} {c = c} sim (cpSomeRes k kd kkd) = fwd , bwd
  where
    fwd : SomeResolved s k kd → SomeResolved c k kd
    fwd (r , mr , ek , ed , pr) =
      let mf      = filterB-any-fwd mr (subst (λ x → keepKind cut x ≡ true) (sym ed) kkd)
          r' , ab = at-fromL (rowMatch sim) mf
          sr      = at-sim ab
      in r' , at-memR ab , trans (sym (rsKey sr)) ek , trans (sym (rsKind sr)) ed
         , trans (sym (cong isResolved (rsPhase sr))) pr
    bwd : SomeResolved c k kd → SomeResolved s k kd
    bwd (r' , mr' , ek' , ed' , pr') =
      let r , ab = at-fromR (rowMatch sim) mr'
          sr     = at-sim ab
          mr     = proj₁ (filterB-any-back (at-memL ab))
      in r , mr , trans (rsKey sr) ek' , trans (rsKind sr) ed'
         , trans (cong isResolved (rsPhase sr)) pr'
sim-sat {cut = cut} {s = s} {c = c} sim (cpEarlierRes k kd kkd) = fwd , bwd
  where
    fwd : EarlierResolvedAt s k kd → EarlierResolvedAt c k kd
    fwd erS r' mr' ek' ed' ph' q' mq' qk' qd' lt' kn' =
      let r , abr = at-fromR (rowMatch sim) mr'
          sr      = at-sim abr
          mr      = proj₁ (filterB-any-back (at-memL abr))
          q , abq = at-fromR (rowMatch sim) mq'
          sq      = at-sim abq
          mq      = proj₁ (filterB-any-back (at-memL abq))
          knS     = proj₂ (orderMatch sim abq abr) kn'
          ltS     = subst₂ _<_ (sym (rsIndex sq)) (sym (rsIndex sr)) lt'
          prS     = erS r mr (trans (rsKey sr) ek') (trans (rsKind sr) ed') (trans (rsPhase sr) ph')
                        q mq (trans (rsKey sq) qk') (trans (rsKind sq) qd') ltS knS
      in trans (sym (cong isResolved (rsPhase sq))) prS
    bwd : EarlierResolvedAt c k kd → EarlierResolvedAt s k kd
    bwd erC r mr ek ed ph q mq qk qd lt kn =
      let r' , abr = at-fromL (rowMatch sim) (filterB-any-fwd mr (subst (λ x → keepKind cut x ≡ true) (sym ed) kkd))
          sr       = at-sim abr
          q' , abq = at-fromL (rowMatch sim) (filterB-any-fwd mq (subst (λ x → keepKind cut x ≡ true) (sym qd) kkd))
          sq       = at-sim abq
          knC      = proj₁ (orderMatch sim abq abr) kn
          ltC      = subst₂ _<_ (rsIndex sq) (rsIndex sr) lt
          prC      = erC r' (at-memR abr) (trans (sym (rsKey sr)) ek) (trans (sym (rsKind sr)) ed) (trans (sym (rsPhase sr)) ph)
                         q' (at-memR abq) (trans (sym (rsKey sq)) qk) (trans (sym (rsKind sq)) qd) ltC knC
      in trans (cong isResolved (rsPhase sq)) prC
sim-sat sim (cpOpenedOnce o ko) =
  (λ opS → trans (sym (proj₁ (onceMatch sim o ko))) opS)
  , (λ opC → trans (proj₁ (onceMatch sim o ko)) opC)
sim-sat sim (cpResolvedOnce o ko) =
  (λ rsS → trans (sym (proj₁ (onceMatch sim o ko))) rsS)
  , (λ rsC → trans (proj₁ (onceMatch sim o ko)) rsC)
sim-sat sim (cpMember k kks) =
  let _ , em = keySetMatch sim kks
  in (λ mS → ≡true→T (trans (sym (em k)) (T→≡true mS)))
   , (λ mC → ≡true→T (trans (em k) (T→≡true mC)))

sim-sat→ : ∀ {fam cut gk s c} → Sim fam cut gk s c → (p : ConeProp fam cut) → Sat s p → Sat c p
sim-sat→ sim p = proj₁ (sim-sat sim p)

sim-sat← : ∀ {fam cut gk s c} → Sim fam cut gk s c → (p : ConeProp fam cut) → Sat c p → Sat s p
sim-sat← sim p = proj₂ (sim-sat sim p)

------------------------------------------------------------------------
-- Main safety soundness theorems for the cone-reduced model.
------------------------------------------------------------------------

-- If a cone proposition holds on every state reachable in the cone-reduced
-- model (which shrinks instances to `keepRows`), it holds on every state
-- reachable in the full family under `ghostKey` coverage `gk`.
cone-always-sound : ∀ {fam cut gk} (p : ConeProp fam cut) →
                    (∀ {c} → ConeReach fam cut gk c → Sat c p) →
                    (∀ {s} → FullReach fam cut gk s → Sat s p)
cone-always-sound p coneHolds reachFull =
  let _ , cr , sim = sim-reach reachFull
  in sim-sat← sim p (coneHolds cr)

-- Unbounded form directly over `Unified.Reach` (any number of keys and
-- instances), setting `gk = λ _ → true`.
cone-always-sound-unbounded : ∀ {fam cut} (p : ConeProp fam cut) →
                              (∀ {c} → ConeReach fam cut (λ _ → true) c → Sat c p) →
                              (∀ {s} → Reach fam s → Sat s p)
cone-always-sound-unbounded p coneHolds reach =
  cone-always-sound p coneHolds (reach→fullReach reach)

-- Built-in `for every key` obligation: if the obligation holds for a kept
-- held once step `o` (`onceSpec fam o ≡ just (oForEvery B)`) on every
-- reachable state of the cone-reduced model, it holds on every reachable
-- state of the full family.
cone-obligation-sound : ∀ {fam cut gk} (o B : ℕ) →
                        keepOnce cut o ≡ true →
                        onceSpec fam o ≡ just (oForEvery B) →
                        (∀ {c} → ConeReach fam cut gk c →
                          (OpenedOnce c o ⊎ ResolvedOnce c o) →
                          closed c ≡ true × (∀ k → Member c k → SomeResolved c k B)) →
                        (∀ {s} → FullReach fam cut gk s →
                          (OpenedOnce s o ⊎ ResolvedOnce s o) →
                          closed s ≡ true × (∀ k → Member s k → SomeResolved s k B))
cone-obligation-sound {cut = cut} o B ko spec coneOk reachFull phS =
  let c , cr , sim = sim-reach reachFull
      kB , kks     = closedOnce cut o B ko spec
      phC : OpenedOnce c o ⊎ ResolvedOnce c o
      phC = map-ph (proj₁ (onceMatch sim o ko)) phS
      clC , mfC    = coneOk cr phC
      ecl , _      = keySetMatch sim kks
  in trans ecl clC
   , (λ k mk → sim-sat← sim (cpSomeRes k B kB) (mfC k (sim-sat→ sim (cpMember k kks) mk)))
  where
    map-ph : ∀ {a b} → a ≡ b → (a ≡ gopen ⊎ a ≡ gres) → (b ≡ gopen ⊎ b ≡ gres)
    map-ph refl x = x

cone-obligation-sound-unbounded : ∀ {fam cut} (o B : ℕ) →
                                  keepOnce cut o ≡ true →
                                  onceSpec fam o ≡ just (oForEvery B) →
                                  (∀ {c} → ConeReach fam cut (λ _ → true) c →
                                    (OpenedOnce c o ⊎ ResolvedOnce c o) →
                                    closed c ≡ true × (∀ k → Member c k → SomeResolved c k B)) →
                                  (∀ {s} → Reach fam s →
                                    (OpenedOnce s o ⊎ ResolvedOnce s o) →
                                    closed s ≡ true × (∀ k → Member s k → SomeResolved s k B))
cone-obligation-sound-unbounded o B ko spec coneOk reach =
  cone-obligation-sound o B ko spec coneOk (reach→fullReach reach)
