------------------------------------------------------------------------
-- The state machine `Muro.IR.Session.machine/2` builds from one end.
--
-- The fragment is the finite one of `Muro.Prefix`: end, send, recv,
-- choose, and branch. A protocol node (`Node`) carries the direction
-- and the payload type of `Muro.IR.Session`, and optional choreography
-- metadata (`Meta`): the peer at the other end and the labels. A plain
-- session has no metadata (`peer: nil`, `labels: nil`).
--
-- `states o n` allocates one state per action node in the order the
-- Elixir lowering does: a state takes the next id, then its
-- continuation is lowered, the left arm before the right one. A state
-- id is its position in the list. A transition is `done` or `at id`.
-- `entry o n` is the transition into the node, and `lowerM` starts at
-- id 0.
--
-- `Img M n k` says the states of table `M` reachable from `k` are the
-- image of `n`. `img-machine` proves the lowering builds that image.
-- `Run M k ms` is a run of the machine on the directed moves of
-- `Muro.Prefix`. `run-sound` and `run-complete` prove a run of the
-- image is a legal prefix of the erased protocol, and the converse:
-- no move is dropped, reordered, or added. `session-sound` and
-- `session-complete` state it for the machine of a source protocol.
--
-- Out of this model: the step label of a state, its label text
-- (`Send1`), the binder and bound of a dependent payload, recursion
-- and back-edges, jumps to templates, data cases, the payload hook,
-- and the node-key sharing of `key: :node`. Two nodes share a state
-- only when their step labels are equal. The labelling gives each node
-- its own step, so that sharing does not change this lowering, and that
-- is not proved here.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.IR.Session.Machine where

open import Data.Bool.Base using (true)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-suc; +-identityʳ)
open import Data.Product using (_×_; _,_)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong; cong₂)

open import Muro.Session using (
  Proto; Ty; Val; fits; end; send; recv; dsend; drecv; esend; erecv;
  isend; irecv; choose; branch; pcase; bit; b0; b1)
open import Muro.Prefix using (
  Dir; out; inn; Mv; say; sel; Leg; halt; go-send; go-recv;
  go-c0; go-c1; go-b0; go-b1)
open import Muro.Choreo using (Role; Bin; bend; bsend; brecv; bchoose; bbranch; ⌊_⌋)

------------------------------------------------------------------------
-- Protocol nodes.
------------------------------------------------------------------------

-- The other end of a participant's action. `all` is the chooser's
-- split, which tells every other role.
data Peer : Set where
  peer : Role → Peer
  all  : Peer

Meta : Set
Meta = Maybe (Peer × List String)

-- `npay out` is send and `npay inn` is recv. `nsplit out` is choose
-- and `nsplit inn` is branch.
data Node : Set where
  nend   : Node
  npay   : Dir → Meta → Ty → Node → Node
  nsplit : Dir → Meta → Node → Node → Node

payP : Dir → Ty → Proto → Proto
payP out A S = send A S
payP inn A S = recv A S

splitP : Dir → Proto → Proto → Proto
splitP out S T = choose S T
splitP inn S T = branch S T

-- The protocol a node follows, without its metadata.
eraseN : Node → Proto
eraseN nend = end
eraseN (npay d _ A n) = payP d A (eraseN n)
eraseN (nsplit d _ l r) = splitP d (eraseN l) (eraseN r)

-- A plain session: no peer and no labels.
plain : Bin → Node
plain bend = nend
plain (bsend A b) = npay out nothing A (plain b)
plain (brecv A b) = npay inn nothing A (plain b)
plain (bchoose b c) = nsplit out nothing (plain b) (plain c)
plain (bbranch b c) = nsplit inn nothing (plain b) (plain c)

plain-erase : ∀ b → eraseN (plain b) ≡ ⌊ b ⌋
plain-erase bend = refl
plain-erase (bsend A b) = cong (send A) (plain-erase b)
plain-erase (brecv A b) = cong (recv A) (plain-erase b)
plain-erase (bchoose b c) = cong₂ choose (plain-erase b) (plain-erase c)
plain-erase (bbranch b c) = cong₂ branch (plain-erase b) (plain-erase c)

-- The source protocols of the fragment. Any other constructor is
-- outside it.
bmap : (Bin → Bin) → Maybe Bin → Maybe Bin
bmap _ nothing = nothing
bmap f (just b) = just (f b)

bmap₂ : (Bin → Bin → Bin) → Maybe Bin → Maybe Bin → Maybe Bin
bmap₂ f (just b) (just c) = just (f b c)
bmap₂ _ (just _) nothing = nothing
bmap₂ _ nothing _ = nothing

fromProto : Proto → Maybe Bin
fromProto end = just bend
fromProto (send A S) = bmap (bsend A) (fromProto S)
fromProto (recv A S) = bmap (brecv A) (fromProto S)
fromProto (choose S T) = bmap₂ bchoose (fromProto S) (fromProto T)
fromProto (branch S T) = bmap₂ bbranch (fromProto S) (fromProto T)
fromProto (dsend _ _ _) = nothing
fromProto (drecv _ _ _) = nothing
fromProto (esend _ _ _) = nothing
fromProto (erecv _ _ _) = nothing
fromProto (isend _ _ _) = nothing
fromProto (irecv _ _ _) = nothing
fromProto (pcase _ _) = nothing


fromProto-sound : ∀ S b → fromProto S ≡ just b → ⌊ b ⌋ ≡ S
fromProto-sound end .bend refl = refl
fromProto-sound (send A S) b eq with fromProto S in e
... | just c with eq
... | refl = cong (send A) (fromProto-sound S c e)
fromProto-sound (recv A S) b eq with fromProto S in e
... | just c with eq
... | refl = cong (recv A) (fromProto-sound S c e)
fromProto-sound (choose S T) b eq with fromProto S in e | fromProto T in e′
... | just c | just d with eq
... | refl = cong₂ choose (fromProto-sound S c e) (fromProto-sound T d e′)
fromProto-sound (branch S T) b eq with fromProto S in e | fromProto T in e′
... | just c | just d with eq
... | refl = cong₂ branch (fromProto-sound S c e) (fromProto-sound T d e′)

fromProto-complete : ∀ b → fromProto ⌊ b ⌋ ≡ just b
fromProto-complete bend = refl
fromProto-complete (bsend A b) rewrite fromProto-complete b = refl
fromProto-complete (brecv A b) rewrite fromProto-complete b = refl
fromProto-complete (bchoose b c) rewrite fromProto-complete b | fromProto-complete c = refl
fromProto-complete (bbranch b c) rewrite fromProto-complete b | fromProto-complete c = refl

------------------------------------------------------------------------
-- States and the lowering.
------------------------------------------------------------------------

data Dest : Set where
  done : Dest
  at   : ℕ → Dest

data State : Set where
  pay   : Dir → Meta → Ty → Dest → State
  split : Dir → Meta → Dest → Dest → State

infixl 9 _!_
_!_ : List State → ℕ → Maybe State
[] ! _ = nothing
(x ∷ _) ! zero = just x
(_ ∷ xs) ! suc n = xs ! n

entry : ℕ → Node → Dest
entry _ nend = done
entry o (npay _ _ _ _) = at o
entry o (nsplit _ _ _ _) = at o

states : ℕ → Node → List State
states _ nend = []
states o (npay d m A k) = pay d m A (entry (suc o) k) ∷ states (suc o) k
states o (nsplit d m l r) =
  split d m (entry (suc o) l) (entry (suc o + length (states (suc o) l)) r) ∷
  (states (suc o) l ++ states (suc o + length (states (suc o) l)) r)

record Machine : Set where
  constructor mach
  field
    start : Dest
    table : List State

open Machine public

lowerM : Node → Machine
lowerM n = mach (entry 0 n) (states 0 n)

------------------------------------------------------------------------
-- The image of a node in a table.
------------------------------------------------------------------------

data Img (M : List State) : Node → Dest → Set where
  iend   : Img M nend done
  ipay   : ∀ {n d m A c k} →
    M ! n ≡ just (pay d m A k) → Img M c k →
    Img M (npay d m A c) (at n)
  isplit : ∀ {n d m l r kl kr} →
    M ! n ≡ just (split d m kl kr) → Img M l kl → Img M r kr →
    Img M (nsplit d m l r) (at n)

-- `Has M o xs`: the list `xs` sits in `M` from id `o`.
data Has (M : List State) : ℕ → List State → Set where
  h[] : ∀ {o} → Has M o []
  h∷  : ∀ {o x xs} → M ! o ≡ just x → Has M (suc o) xs → Has M o (x ∷ xs)

has-shift : ∀ {M y o xs} → Has M o xs → Has (y ∷ M) (suc o) xs
has-shift h[] = h[]
has-shift (h∷ p h) = h∷ p (has-shift h)

has-self : ∀ xs → Has xs 0 xs
has-self [] = h[]
has-self (x ∷ xs) = h∷ refl (has-shift (has-self xs))

has-split : ∀ {M o} xs ys → Has M o (xs ++ ys) → Has M o xs × Has M (o + length xs) ys
has-split {M} {o} [] ys h = h[] , subst (λ i → Has M i ys) (sym (+-identityʳ o)) h
has-split {M} {o} (x ∷ xs) ys (h∷ p h) with has-split xs ys h
... | hx , hy = h∷ p hx , subst (λ i → Has M i ys) (sym (+-suc o (length xs))) hy

img : ∀ {M} o n → Has M o (states o n) → Img M n (entry o n)
img o nend _ = iend
img o (npay d m A k) (h∷ p h) = ipay p (img (suc o) k h)
img o (nsplit d m l r) (h∷ p h) with has-split (states (suc o) l) _ h
... | hl , hr = isplit p (img (suc o) l hl) (img (suc o + length (states (suc o) l)) r hr)

-- The lowering builds the image of the node it lowers.
img-machine : ∀ n → Img (table (lowerM n)) n (start (lowerM n))
img-machine n = img 0 n (has-self (states 0 n))

------------------------------------------------------------------------
-- Runs of a machine.
------------------------------------------------------------------------

data Run (M : List State) : Dest → List Mv → Set where
  rhalt : ∀ {k} → Run M k []
  rsay  : ∀ {n d m A k} {v : Val A} {ms} →
    M ! n ≡ just (pay d m A k) → fits v ≡ true → Run M k ms →
    Run M (at n) (say d A v ∷ ms)
  rsel0 : ∀ {n d m kl kr ms} →
    M ! n ≡ just (split d m kl kr) → Run M kl ms →
    Run M (at n) (sel d b0 ∷ ms)
  rsel1 : ∀ {n d m kl kr ms} →
    M ! n ≡ just (split d m kl kr) → Run M kr ms →
    Run M (at n) (sel d b1 ∷ ms)

leg-pay : ∀ d {A} {v : Val A} {ms S} →
  fits v ≡ true → Leg ms S → Leg (say d A v ∷ ms) (payP d A S)
leg-pay out = go-send
leg-pay inn = go-recv

leg-sel0 : ∀ d {ms S T} → Leg ms S → Leg (sel d b0 ∷ ms) (splitP d S T)
leg-sel0 out = go-c0
leg-sel0 inn = go-b0

leg-sel1 : ∀ d {ms S T} → Leg ms T → Leg (sel d b1 ∷ ms) (splitP d S T)
leg-sel1 out = go-c1
leg-sel1 inn = go-b1

-- Theorem 1, soundness: a run of the image is a legal prefix of the
-- protocol the node follows.
run-sound : ∀ {M n k ms} → Img M n k → Run M k ms → Leg ms (eraseN n)
run-sound _ rhalt = halt
run-sound (ipay p i) (rsay q f r) with trans (sym p) q
... | refl = leg-pay _ f (run-sound i r)
run-sound (ipay p i) (rsel0 q r) with trans (sym p) q
... | ()
run-sound (ipay p i) (rsel1 q r) with trans (sym p) q
... | ()
run-sound (isplit p il ir) (rsay q f r) with trans (sym p) q
... | ()
run-sound (isplit p il ir) (rsel0 q r) with trans (sym p) q
... | refl = leg-sel0 _ (run-sound il r)
run-sound (isplit p il ir) (rsel1 q r) with trans (sym p) q
... | refl = leg-sel1 _ (run-sound ir r)

-- Theorem 1, completeness: every legal prefix is a run of the image.
run-complete : ∀ {M n k ms} → Img M n k → Leg ms (eraseN n) → Run M k ms
run-complete iend halt = rhalt
run-complete (ipay {d = out} p i) halt = rhalt
run-complete (ipay {d = inn} p i) halt = rhalt
run-complete (isplit {d = out} p il ir) halt = rhalt
run-complete (isplit {d = inn} p il ir) halt = rhalt
run-complete (ipay {d = out} p i) (go-send f l) = rsay p f (run-complete i l)
run-complete (ipay {d = inn} p i) (go-recv f l) = rsay p f (run-complete i l)
run-complete (isplit {d = out} p il ir) (go-c0 l) = rsel0 p (run-complete il l)
run-complete (isplit {d = out} p il ir) (go-c1 l) = rsel1 p (run-complete ir l)
run-complete (isplit {d = inn} p il ir) (go-b0 l) = rsel0 p (run-complete il l)
run-complete (isplit {d = inn} p il ir) (go-b1 l) = rsel1 p (run-complete ir l)

------------------------------------------------------------------------
-- The machine of a source session.
------------------------------------------------------------------------

sessionM : Bin → Machine
sessionM b = lowerM (plain b)

session-sound : ∀ b {ms} →
  Run (table (sessionM b)) (start (sessionM b)) ms → Leg ms ⌊ b ⌋
session-sound b r = subst (Leg _) (plain-erase b) (run-sound (img-machine (plain b)) r)

session-complete : ∀ b {ms} →
  Leg ms ⌊ b ⌋ → Run (table (sessionM b)) (start (sessionM b)) ms
session-complete b l =
  run-complete (img-machine (plain b)) (subst (Leg _) (sym (plain-erase b)) l)

-- The same two directions from a protocol of the fragment.
proto-sound : ∀ S b {ms} → fromProto S ≡ just b →
  Run (table (sessionM b)) (start (sessionM b)) ms → Leg ms S
proto-sound S b e r = subst (Leg _) (fromProto-sound S b e) (session-sound b r)

proto-complete : ∀ S b {ms} → fromProto S ≡ just b →
  Leg ms S → Run (table (sessionM b)) (start (sessionM b)) ms
proto-complete S b e l = session-complete b (subst (Leg _) (sym (fromProto-sound S b e)) l)
