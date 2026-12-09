------------------------------------------------------------------------
-- One description of an exchange. A party is a name. `say` is one
-- party sending a payload of a named type, then one continuation.
-- The payload is a nat, a bit, unit, a pair, or a record of named
-- fields. A pair is a tuple. A record is a fixed map. `offer` is
-- one party choosing and the other offering both arms. A party
-- does not talk to itself. A description binds no name, so it has
-- no dependent payload and no evidence payload: `seen` gives neither
-- `esend` nor `erecv`. A session that owes evidence is written as a
-- session.
--
-- On the channel between two parties, the sender's session is
-- `send` or `choose` and the receiver's session is `recv` or
-- `branch`. A party off a `say` has that continuation's session.
-- A party off an `offer` has a session only when both arms are the
-- same description, and then it is that arm's session. The other
-- party's session is the other end. A description that does not
-- give a party a session has no evidence at that party.
--
-- Spec holds the description. Evidence is one party's session. A
-- run term has no seat. None of these constructors is added to Tm.
-- A `.muro` file writes the description, and the checker
-- follows `seen`.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.Talk where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Data.String.Properties using (_≟_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import Muro.Base using (Mode; spec; evid; run)
open import Muro.Session using (Proto; Ty; nat; end; send; recv; choose; branch; ty≟)
open import Muro.Dual using (dual)

¬_ : Set → Set
¬ A = A → ⊥

------------------------------------------------------------------------
-- A party is a name. The description finishes, or one party sends
-- a payload and continues, or one party chooses.
------------------------------------------------------------------------

data Party : Set where
  party : String → Party

party≟ : (p q : Party) → Dec (p ≡ q)
party≟ (party x) (party y) with x ≟ y
... | yes eq = yes (cong party eq)
... | no ¬eq = no (λ { refl → ¬eq refl })

data Talk : Set where
  over  : Talk
  say   : Party → Party → Ty → Talk → Talk
  offer : Party → Party → Talk → Talk → Talk

------------------------------------------------------------------------
-- Where this pair sits in one communication. `out` sends. `got`
-- receives. `off` is some other channel. `bad` is a party talking
-- to itself, or a channel from a party to itself.
------------------------------------------------------------------------

data Hear : Set where
  out : Hear
  got : Hear
  off : Hear
  bad : Hear

hear-of :
  (p q a b : Party) →
  Dec (a ≡ b) → Dec (p ≡ q) →
  Dec (p ≡ a) → Dec (q ≡ b) →
  Dec (p ≡ b) → Dec (q ≡ a) →
  Hear
hear-of _ _ _ _ (yes _) _ _ _ _ _ = bad
hear-of _ _ _ _ (no _) (yes _) _ _ _ _ = bad
hear-of _ _ _ _ (no _) (no _) (yes _) (yes _) _ _ = out
hear-of _ _ _ _ (no _) (no _) _ _ (yes _) (yes _) = got
hear-of _ _ _ _ (no _) (no _) _ _ _ _ = off

hear : Party → Party → Party → Party → Hear
hear p q a b =
  hear-of p q a b
    (party≟ a b) (party≟ p q) (party≟ p a) (party≟ q b) (party≟ p b) (party≟ q a)

------------------------------------------------------------------------
-- The two views of one communication. Sending here is receiving
-- there. A channel that is off for one party is off for the other.
------------------------------------------------------------------------

data Swapped : Hear → Hear → Set where
  out-got : Swapped out got
  got-out : Swapped got out
  off-off : Swapped off off
  bad-bad : Swapped bad bad

swapped :
  (p q a b : Party) →
  (ab : Dec (a ≡ b)) (pq : Dec (p ≡ q)) (qp : Dec (q ≡ p)) →
  (pa : Dec (p ≡ a)) (qa : Dec (q ≡ a)) →
  (qb : Dec (q ≡ b)) (pb : Dec (p ≡ b)) →
  Swapped
    (hear-of p q a b ab pq pa qb pb qa)
    (hear-of q p a b ab qp qa pb qb pa)
swapped _ _ _ _ (yes _) _ _ _ _ _ _ = bad-bad
swapped _ _ _ _ (no _) (yes refl) (no ¬qp) _ _ _ _ = ⊥-elim (¬qp refl)
swapped _ _ _ _ (no _) (no ¬pq) (yes refl) _ _ _ _ = ⊥-elim (¬pq refl)
swapped _ _ _ _ (no _) (yes _) (yes _) _ _ _ _ = bad-bad
swapped _ _ _ _ (no ¬ab) (no ¬pq) (no _) pa qa qb pb with pa | qa | qb | pb
... | yes refl | yes refl | _        | _        = ⊥-elim (¬pq refl)
... | yes refl | no _     | yes refl | yes refl = ⊥-elim (¬ab refl)
... | yes refl | no _     | yes refl | no _     = out-got
... | yes refl | no _     | no _     | yes refl = ⊥-elim (¬ab refl)
... | yes refl | no _     | no _     | no _     = off-off
... | no _     | yes refl | yes refl | _        = ⊥-elim (¬ab refl)
... | no _     | yes refl | no _     | yes refl = got-out
... | no _     | yes refl | no _     | no _     = off-off
... | no _     | no _     | yes refl | yes refl = off-off
... | no _     | no _     | yes refl | no _     = off-off
... | no _     | no _     | no _     | yes refl = off-off
... | no _     | no _     | no _     | no _     = off-off

swapped-hear : (p q a b : Party) → Swapped (hear p q a b) (hear q p a b)
swapped-hear p q a b =
  swapped p q a b
    (party≟ a b) (party≟ p q) (party≟ q p)
    (party≟ p a) (party≟ q a) (party≟ q b) (party≟ p b)

------------------------------------------------------------------------
-- Two descriptions are the same, or they are not. An outsider needs
-- them to be the same.
------------------------------------------------------------------------

say-inj :
  ∀ a b A t c d B u →
  say a b A t ≡ say c d B u →
  (a ≡ c) × (b ≡ d) × (A ≡ B) × (t ≡ u)
say-inj a b A t c d B u refl = refl , refl , refl , refl

offer-inj :
  ∀ a b t0 t1 c d u0 u1 →
  offer a b t0 t1 ≡ offer c d u0 u1 →
  (a ≡ c) × (b ≡ d) × (t0 ≡ u0) × (t1 ≡ u1)
offer-inj a b t0 t1 c d u0 u1 refl = refl , refl , refl , refl

talk≟ : (t u : Talk) → Dec (t ≡ u)
talk≟ over over = yes refl
talk≟ over (say _ _ _ _) = no (λ ())
talk≟ over (offer _ _ _ _) = no (λ ())
talk≟ (say _ _ _ _) over = no (λ ())
talk≟ (offer _ _ _ _) over = no (λ ())
talk≟ (say _ _ _ _) (offer _ _ _ _) = no (λ ())
talk≟ (offer _ _ _ _) (say _ _ _ _) = no (λ ())
talk≟ (say a b A t) (say c d B u)
  with party≟ a c | party≟ b d | ty≟ A B | talk≟ t u
... | no ¬eq | _ | _ | _ =
  no (λ q → ¬eq (proj₁ (say-inj a b A t c d B u q)))
... | yes eqa | no ¬eq | _ | _ =
  no (λ q → ¬eq (proj₁ (proj₂ (say-inj a b A t c d B u q))))
... | yes eqa | yes eqb | no ¬eq | _ =
  no (λ q → ¬eq (proj₁ (proj₂ (proj₂ (say-inj a b A t c d B u q)))))
... | yes eqa | yes eqb | yes eqA | no ¬eq =
  no (λ q → ¬eq (proj₂ (proj₂ (proj₂ (say-inj a b A t c d B u q)))))
... | yes eqa | yes eqb | yes eqA | yes eqt =
  yes (trans (cong (λ z → say z b A t) eqa)
      (trans (cong (λ z → say c z A t) eqb)
      (trans (cong (λ z → say c d z t) eqA)
             (cong (say c d B) eqt))))
talk≟ (offer a b t0 t1) (offer c d u0 u1)
  with party≟ a c | party≟ b d | talk≟ t0 u0 | talk≟ t1 u1
... | no ¬eq | _ | _ | _ =
  no (λ q → ¬eq (proj₁ (offer-inj a b t0 t1 c d u0 u1 q)))
... | yes eqa | no ¬eq | _ | _ =
  no (λ q → ¬eq (proj₁ (proj₂ (offer-inj a b t0 t1 c d u0 u1 q))))
... | yes eqa | yes eqb | no ¬eq | _ =
  no (λ q → ¬eq (proj₁ (proj₂ (proj₂ (offer-inj a b t0 t1 c d u0 u1 q)))))
... | yes eqa | yes eqb | yes eq0 | no ¬eq =
  no (λ q → ¬eq (proj₂ (proj₂ (proj₂ (offer-inj a b t0 t1 c d u0 u1 q)))))
... | yes eqa | yes eqb | yes eq0 | yes eq1 =
  yes (trans (cong (λ z → offer z b t0 t1) eqa)
      (trans (cong (λ z → offer c z t0 t1) eqb)
      (trans (cong (λ z → offer c d z t1) eq0)
             (cong (offer c d u0) eq1))))

------------------------------------------------------------------------
-- The session one party has with another. `nothing` is a party
-- with no session there.
------------------------------------------------------------------------

wrap : (Proto → Proto) → Maybe Proto → Maybe Proto
wrap _ nothing = nothing
wrap ctor (just S) = just (ctor S)

both : (Proto → Proto → Proto) → Maybe Proto → Maybe Proto → Maybe Proto
both _ nothing _ = nothing
both _ _ nothing = nothing
both ctor (just S) (just T) = just (ctor S T)

-- A `say` names one payload and one continuation. `off` has that
-- continuation. `out` sends the payload. `got` receives it.
said : Hear → Ty → Maybe Proto → Maybe Proto
said bad _ _ = nothing
said off _ m = m
said out A m = wrap (send A) m
said got A m = wrap (recv A) m

-- An `offer` still has two arms. An outsider needs them equal.
join : Hear → {A : Set} → Dec A → Maybe Proto → Maybe Proto → Maybe Proto
join bad _ _ _ = nothing
join off (no _) _ _ = nothing
join off (yes _) m _ = m
join out _ m n = both choose m n
join got _ m n = both branch m n

seen : Party → Party → Talk → Maybe Proto
seen p q over = just end
seen p q (say a b A t) = said (hear p q a b) A (seen p q t)
seen p q (offer a b t0 t1) =
  join (hear p q a b) (talk≟ t0 t1) (seen p q t0) (seen p q t1)

------------------------------------------------------------------------
-- The other party's session is the other end. Both have one, or
-- neither does.
------------------------------------------------------------------------

data Agree : Maybe Proto → Maybe Proto → Set where
  none : Agree nothing nothing
  ends : ∀ {S T} → T ≡ dual S → Agree (just S) (just T)

said-dual :
  ∀ A h h′ m n →
  Swapped h h′ →
  Agree m n →
  Agree (said h A m) (said h′ A n)
said-dual _ _ _ _ _ bad-bad _ = none
said-dual _ off off _ _ off-off agr = agr
said-dual A out got _ _ out-got none = none
said-dual A out got _ _ out-got (ends eq) = ends (cong (recv A) eq)
said-dual A got out _ _ got-out none = none
said-dual A got out _ _ got-out (ends eq) = ends (cong (send A) eq)

join-dual :
  ∀ h h′ {A} (eq : Dec A) m0 n0 m1 n1 →
  Swapped h h′ →
  Agree m0 n0 →
  Agree m1 n1 →
  Agree (join h eq m0 m1) (join h′ eq n0 n1)
join-dual _ _ _ _ _ _ _ bad-bad _ _ = none
join-dual off off (yes _) _ _ _ _ off-off agr0 _ = agr0
join-dual off off (no _) _ _ _ _ off-off _ _ = none
join-dual out got _ _ _ _ _ out-got none none = none
join-dual out got _ _ _ _ _ out-got none (ends _) = none
join-dual out got _ _ _ _ _ out-got (ends _) none = none
join-dual out got _ _ _ _ _ out-got (ends eq0) (ends eq1) = ends (cong₂ branch eq0 eq1)
join-dual got out _ _ _ _ _ got-out none none = none
join-dual got out _ _ _ _ _ got-out none (ends _) = none
join-dual got out _ _ _ _ _ got-out (ends _) none = none
join-dual got out _ _ _ _ _ got-out (ends eq0) (ends eq1) = ends (cong₂ choose eq0 eq1)

ends-dual : (p q : Party) (t : Talk) → Agree (seen p q t) (seen q p t)
ends-dual p q over = ends refl
ends-dual p q (say a b A t) =
  said-dual A (hear p q a b) (hear q p a b)
    (seen p q t) (seen q p t)
    (swapped-hear p q a b) (ends-dual p q t)
ends-dual p q (offer a b t0 t1) =
  join-dual (hear p q a b) (hear q p a b) (talk≟ t0 t1)
    (seen p q t0) (seen q p t0) (seen p q t1) (seen q p t1)
    (swapped-hear p q a b) (ends-dual p q t0) (ends-dual p q t1)

other-end : (p q : Party) (t : Talk) {S : Proto} →
  seen p q t ≡ just S → seen q p t ≡ just (dual S)
other-end p q t {S} eq = go (ends-dual p q t) eq
  where
  go : ∀ {m n} → Agree m n → m ≡ just S → n ≡ just (dual S)
  go (ends r) refl = cong just r
  go none ()

------------------------------------------------------------------------
-- The wall. Spec holds the description. Evidence is one party's
-- session.
------------------------------------------------------------------------

data Seat : Mode → Set where
  described : Talk → Seat spec
  projected : ∀ {p q t S} → seen p q t ≡ just S → Seat evid

no-run : ¬ Seat run
no-run ()

------------------------------------------------------------------------
-- `pong` receives a nat and then sends a nat. The other party sends
-- a nat and then receives a nat. A party off that `say` has the
-- continuation's session, which here is `end`. An `offer` whose
-- arms differ still gives that party nothing.
------------------------------------------------------------------------

ping-talk : Talk
ping-talk =
  say (party "peer") (party "pong") nat
    (say (party "pong") (party "peer") nat over)

pong-seen : seen (party "pong") (party "peer") ping-talk ≡ just (recv nat (send nat end))
pong-seen = refl

peer-seen : seen (party "peer") (party "pong") ping-talk ≡ just (send nat (recv nat end))
peer-seen = refl

ping-ends : seen (party "peer") (party "pong") ping-talk ≡ just (dual (recv nat (send nat end)))
ping-ends = other-end (party "pong") (party "peer") ping-talk pong-seen

ping-log : seen (party "log") (party "peer") ping-talk ≡ just end
ping-log = refl

-- The arms differ, so a party off the choice has no session.
split : Talk
split =
  offer (party "peer") (party "pong") over
    (say (party "pong") (party "peer") nat over)

split-log : seen (party "log") (party "peer") split ≡ nothing
split-log = refl

-- Both arms carry the same message from `b` to `c`, so `a` with `b`
-- chooses that send, `b` with `c` sends the nat, and `a` with `c`
-- is `end`.
both-arms : Talk
both-arms =
  offer (party "a") (party "b")
    (say (party "b") (party "c") nat over)
    (say (party "b") (party "c") nat over)

arms-ab : seen (party "a") (party "b") both-arms ≡ just (choose end end)
arms-ab = refl

arms-bc : seen (party "b") (party "c") both-arms ≡ just (send nat end)
arms-bc = refl

arms-ac : seen (party "a") (party "c") both-arms ≡ just end
arms-ac = refl

-- One arm is silence and the other is a message, so `b` with `c`
-- has no session.
one-arm : Talk
one-arm =
  offer (party "a") (party "b") over
    (say (party "b") (party "c") nat over)

one-arm-bc : seen (party "b") (party "c") one-arm ≡ nothing
one-arm-bc = refl

-- The left arm finishes. The right arm sends a nat.
arm : Talk
arm =
  offer (party "a") (party "b") over
    (say (party "a") (party "b") nat over)

arm-a : seen (party "a") (party "b") arm ≡ just (choose end (send nat end))
arm-a = refl

arm-b : seen (party "b") (party "a") arm ≡ just (branch end (recv nat end))
arm-b = refl

arm-log : seen (party "log") (party "a") arm ≡ nothing
arm-log = refl

-- A party does not talk to itself.
self : Talk
self = say (party "a") (party "a") nat over

self-ab : seen (party "a") (party "b") self ≡ nothing
self-ab = refl
