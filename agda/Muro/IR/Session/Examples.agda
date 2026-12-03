------------------------------------------------------------------------
-- Closed examples of `Muro.IR.Session.Machine` and
-- `Muro.IR.Session.Choreo`: the table of a two-party session and its
-- runs, the participants of the release `plan` of `Muro.ChoreoPrefix`
-- and of two-phase commit, a three-arm choice, and a choreography that
-- does not project.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.IR.Session.Examples where

open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Negation.Core using (¬_)

open import Muro.Session using (nat; bit; unit; zero; tt; b0; b1; send; recv; end)
open import Muro.Prefix using (
  out; inn; say; sel; Leg; halt; go-send; go-recv; go-c1; wire)
open import Muro.Choreo using (
  role; bend; bsend; brecv; bchoose; bbranch; projectBin; project;
  tpc; C; Al; Bo; three; untold)
open import Muro.ChoreoPrefix using (
  msg; pick; here; there; smsg; spick; GLeg; ghalt; gstep;
  plan; rel; front; worker; front-first)
open import Data.Empty using (⊥)
open import Data.Maybe.Base using (Maybe)
open import Muro.Choreo using (GType; Role)
open import Muro.IR.Session.Machine
open import Muro.IR.Session.Choreo

-- Role `r`'s machine of `g` runs the labelled events `es`.
On : Maybe Node → List LEv → Set
On (just n) es = LRun (table (lowerM n)) (start (lowerM n)) es
On nothing _ = ⊥

RunsOn : GType → Role → List LEv → Set
RunsOn g r es = On (local g r) es

------------------------------------------------------------------------
-- A two-party session: send a nat, receive a bit, then choose to stop
-- or to send a unit.
------------------------------------------------------------------------

ex : _
ex = bsend nat (brecv bit (bchoose bend (bsend unit bend)))

ex-machine : sessionM ex ≡
  mach (at 0)
    (pay out nothing nat (at 1) ∷
     pay inn nothing bit (at 2) ∷
     split out nothing done (at 3) ∷
     pay out nothing unit done ∷ [])
ex-machine = refl

ex-moves : List _
ex-moves = say out nat zero ∷ say inn bit b0 ∷ sel out b1 ∷ say out unit tt ∷ []

ex-legal : Leg ex-moves (send nat (recv bit (Muro.Session.choose end (send unit end))))
ex-legal = go-send refl (go-recv refl (go-c1 (go-send refl halt)))

ex-run : Run (table (sessionM ex)) (start (sessionM ex)) ex-moves
ex-run = session-complete ex ex-legal

-- Receiving first is not a run: the source refuses it.
ex-early : ¬ Run (table (sessionM ex)) (start (sessionM ex)) (say inn bit b0 ∷ [])
ex-early r with session-sound ex r
... | ()

-- `wire` of `Muro.Prefix` is in the fragment, and its machine runs
-- exactly the legal prefixes of `wire`.
wire-bin : fromProto wire ≡ just (bsend nat (brecv bit bend))
wire-bin = refl

wire-run : Run (table (sessionM (bsend nat (brecv bit bend))))
               (start (sessionM (bsend nat (brecv bit bend))))
               (say out nat zero ∷ say inn bit b0 ∷ [])
wire-run = proto-complete wire _ wire-bin (go-send refl (go-recv refl halt))

------------------------------------------------------------------------
-- The release plan: three roles, messages only.
------------------------------------------------------------------------

plan-release : local plan rel ≡ just
  (npay out (just (peer front , "deploy" ∷ [])) unit
  (npay inn (just (peer front , "deployed" ∷ [])) unit
  (npay out (just (peer worker , "deploy" ∷ [])) unit
  (npay inn (just (peer worker , "deployed" ∷ [])) unit nend))))
plan-release = refl

plan-machine : choreoM plan rel ≡ just (mach (at 0)
  (pay out (just (peer front , "deploy" ∷ [])) unit (at 1) ∷
   pay inn (just (peer front , "deployed" ∷ [])) unit (at 2) ∷
   pay out (just (peer worker , "deploy" ∷ [])) unit (at 3) ∷
   pay inn (just (peer worker , "deployed" ∷ [])) unit done ∷ []))
plan-machine = refl

plan-front : bindM (local plan rel) (λ n → restrict n front) ≡ projectBin plan rel front
plan-front = restrict-agrees plan rel front (λ ())

plan-front-is : bindM (local plan rel) (λ n → restrict n front) ≡ just (bsend unit (brecv unit bend))
plan-front-is = refl

plan-worker : bindM (local plan worker) (λ n → restrict n front) ≡ projectBin plan worker front
plan-worker = restrict-agrees plan worker front (λ ())

plan-worker-is : projectBin plan worker front ≡ just bend
plan-worker-is = refl

-- The prefix `front-first` on each role's machine.
release-run : RunsOn plan rel
  (lsend front "deploy" unit ∷ lrecv front "deployed" unit ∷ lsend worker "deploy" unit ∷ [])
release-run = choreo-run rel front-first plan-release

release-view : view rel (msg rel front "deploy" unit ∷ msg front rel "deployed" unit ∷
                         msg rel worker "deploy" unit ∷ []) ≡
  lsend front "deploy" unit ∷ lrecv front "deployed" unit ∷ lsend worker "deploy" unit ∷ []
release-view = refl

front-run : RunsOn plan front (lrecv rel "deploy" unit ∷ lsend rel "deployed" unit ∷ [])
front-run = choreo-run front front-first refl

worker-run : RunsOn plan worker (lrecv rel "deploy" unit ∷ [])
worker-run = choreo-run worker front-first refl

------------------------------------------------------------------------
-- Two-phase commit: a choice by the coordinator.
------------------------------------------------------------------------

alice-machine : choreoM tpc Al ≡ just (mach (at 0)
  (pay inn (just (peer C , "prepare" ∷ [])) unit (at 1) ∷
   pay out (just (peer C , "vote" ∷ [])) unit (at 2) ∷
   split inn (just (peer C , "commit" ∷ "abort" ∷ [])) (at 3) (at 4) ∷
   pay inn (just (peer C , "commit" ∷ [])) unit done ∷
   pay inn (just (peer C , "abort" ∷ [])) unit done ∷ []))
alice-machine = refl

coordinator-machine : choreoM tpc C ≡ just (mach (at 0)
  (pay out (just (peer Al , "prepare" ∷ [])) unit (at 1) ∷
   pay out (just (peer Bo , "prepare" ∷ [])) unit (at 2) ∷
   pay inn (just (peer Al , "vote" ∷ [])) unit (at 3) ∷
   pay inn (just (peer Bo , "vote" ∷ [])) unit (at 4) ∷
   split out (just (all , "commit" ∷ "abort" ∷ [])) (at 5) (at 7) ∷
   pay out (just (peer Al , "commit" ∷ [])) unit (at 6) ∷
   pay out (just (peer Bo , "commit" ∷ [])) unit done ∷
   pay out (just (peer Al , "abort" ∷ [])) unit (at 8) ∷
   pay out (just (peer Bo , "abort" ∷ [])) unit done ∷ []))
coordinator-machine = refl

alice-coordinator : bindM (local tpc Al) (λ n → restrict n C) ≡ projectBin tpc Al C
alice-coordinator = restrict-agrees tpc Al C (λ ())

alice-coordinator-is : project tpc Al C ≡
  just (recv unit (send unit (Muro.Session.branch (recv unit end) (recv unit end))))
alice-coordinator-is = refl

alice-coordinator-machine : bindM (choreoM tpc Al) (λ M → restrictM M C) ≡ projectBin tpc Al C
alice-coordinator-machine = machine-restrict tpc Al C (λ ())

alice-coordinator-table : bindM (choreoM tpc Al) (λ M → restrictM M C) ≡
  just (brecv unit (bsend unit (bbranch (brecv unit bend) (brecv unit bend))))
alice-coordinator-table = refl

coordinator-bob-table : bindM (choreoM tpc C) (λ M → restrictM M Bo) ≡
  just (bsend unit (brecv unit (bchoose (bsend unit bend) (bsend unit bend))))
coordinator-bob-table = refl

-- Alice and Bob never talk. Every arm agrees on that.
alice-bob : bindM (local tpc Al) (λ n → restrict n Bo) ≡ just bend
alice-bob = refl

abort : GLeg (msg C Al "prepare" unit ∷ msg C Bo "prepare" unit ∷
              msg Al C "vote" unit ∷ msg Bo C "vote" unit ∷
              pick C "abort" ∷ msg C Al "abort" unit ∷ []) tpc
abort = gstep smsg (gstep smsg (gstep smsg (gstep smsg
          (gstep (spick (there (λ ()) here)) (gstep smsg ghalt)))))

alice-abort : RunsOn tpc Al
  (lrecv C "prepare" unit ∷ lsend C "vote" unit ∷ lbranch C "abort" ∷
   lrecv C "abort" unit ∷ [])
alice-abort = choreo-run Al abort refl

coordinator-abort : RunsOn tpc C
  (lsend Al "prepare" unit ∷ lsend Bo "prepare" unit ∷ lrecv Al "vote" unit ∷
   lrecv Bo "vote" unit ∷ lchoose "abort" ∷ lsend Al "abort" unit ∷ [])
coordinator-abort = choreo-run C abort refl

bob-abort : RunsOn tpc Bo
  (lrecv C "prepare" unit ∷ lsend C "vote" unit ∷ lbranch C "abort" ∷ [])
bob-abort = choreo-run Bo abort refl

------------------------------------------------------------------------
-- Three arms nest to the right.
------------------------------------------------------------------------

three-b : local three (role "b") ≡ just
  (nsplit inn (just (peer (role "a") , "l" ∷ "m" ∷ "r" ∷ [])) nend
    (nsplit inn (just (peer (role "a") , "m" ∷ "r" ∷ [])) nend
      (npay inn (just (peer (role "a") , "z" ∷ [])) unit nend)))
three-b = refl

three-ba : bindM (local three (role "b")) (λ n → restrict n (role "a")) ≡
  projectBin three (role "b") (role "a")
three-ba = restrict-agrees three (role "b") (role "a") (λ ())

three-ba-is : projectBin three (role "b") (role "a") ≡
  just (bbranch bend (bbranch bend (brecv unit bend)))
three-ba-is = refl

right-arm : GLeg (pick (role "a") "r" ∷ msg (role "a") (role "b") "z" unit ∷ []) three
right-arm = gstep (spick (there (λ ()) (there (λ ()) here))) (gstep smsg ghalt)

three-run : RunsOn three (role "b")
  (lbranch (role "a") "r" ∷ lrecv (role "a") "z" unit ∷ [])
three-run = choreo-run (role "b") right-arm refl

------------------------------------------------------------------------
-- A choreography that does not project for alice and bob: the
-- restriction refuses it too.
------------------------------------------------------------------------

untold-ab : bindM (local untold Al) (λ n → restrict n Bo) ≡ nothing
untold-ab = restrict-agrees untold Al Bo (λ ())

untold-machine : bindM (choreoM untold Al) (λ M → restrictM M Bo) ≡ nothing
untold-machine = machine-restrict untold Al Bo (λ ())
