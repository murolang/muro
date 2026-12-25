# Deadlock freedom for finite choreographies

Phase A. No crashes. The Agda module is `agda/Muro/ChoreoLive.agda`.

## Execution model

Synchronous rendezvous. One interaction is one event: a message `msg a b ℓ A` is a send and a receive of the same label and payload at the same moment. A choice is a synchronous multicast step: the chooser selects the label and every other role of the choreography takes that arm in the same step. `Ready` requires every other role to be at its `bra p`. An asynchronous reading, where a role learns the choice only when it interacts, is not covered. There are no queues.

Asynchronous FIFO, one queue per ordered pair, is the model of Honda, Yoshida, and Carbone (2008). It is not cheaper here. The events already in `Muro.ChoreoPrefix` are atomic, and a queue would be a second configuration the correspondence would have to track. The synchronous reading is the one used for finite global types with plain merge.

## What may fire

`g ─[ e ]→ᵍ g′` is the written-order step of `Muro.ChoreoPrefix.Step`, plus one extra rule: a message may fire under a prefix message that shares no role with it. A choice fires only at the head. A message does not fire under a choice, and a choice does not fire under a message.

That is the commuting the local types already perform. A role that is not an endpoint of a message skips it, so an independent message is at the head of its two roles even when it is not the first line written. A choice is at the head of every role, because every role other than the chooser branches on it, so nothing inside a branch is at the head until the choice has fired.

## Local types

`local g r`, written `g ↾ r`, is a partial function in the same style as `project`.

```
end
send s ℓ A · L
recv s ℓ A · L
sel (ℓᵢ : Lᵢ)ᵢ      when r is the chooser
bra p (ℓᵢ : Lᵢ)ᵢ    when the chooser is p and r is not p
```

A choice with fewer than two branches is refused. A message from a role to itself is refused. Both refusals are `nothing`, as in `project`.

A role other than the chooser is an end of that choice: its pair with the chooser is a `branch` in `project`. Its local type is `bra`, not a merge. Plain merge of the full local type would erase that choice. The system could then fire an action inside a branch before the choice, and `proj-unstep` would fail, because the global type cannot fire under a choice. Keeping the `bra` is the fix. It is the same shape as `Muro.IR.Session.Choreo.local` and the Rust participant.

Plain merge remains the rule for a pair that is neither end of the choice. `restrict L s` reads the actions of a local type whose peer is `s`. On a `bra` from a third role it plain-merges the arms. `restrict-agrees` says that for `s ≠ r`, restricting `local g r` to `s` is `projectBin g r s`. One is `nothing` exactly when the other is. The existing `pairwise-dual` result and this development are about that same projection.

## What the theorem says about a muro program

`WellFormed g rs` is decidable (`wf?`). It is the structural part of `Muro.Choreo.check/4`:

- the roles in `rs` are distinct
- every role written in `g` is in `rs`
- no message has the same role on both ends
- every choice has at least two branches, and the labels of one choice are distinct
- every ordered pair of distinct roles in `rs` has a pairwise projection

`wf-ok` decides it. `choreo-progress` says that every system reachable from `sys-of g rs w` is all `end`, or it can step. The system is the list of `local g r` for `r` in `rs`: every role runs its full local projection. A step matches one `send` with one `recv`, or one `sel` with the `bra` of every other role in the same step. `Ready` requires every other role to be at its `bra p`. The theorem is about that system. It is not about processes that conform pairwise.

A declaration `check/4` accepts already has a local type for every role: `local` refuses only a self-message and a short choice, and `project` refuses those too. No choreography that checks today is refused by the local projection. The checker does not grow a new refusal.

Three checks `check/4` and `check_decl/2` perform are outside `WellFormed`. A payload that is not a session payload, two names that spell one Elixir atom, and a shared-role message written after a per-key step. They do not change the local types. A choreography they refuse is not a counterexample to `choreo-progress`.

The theorem is about the system in which every role runs its full local projection. It is not about processes that conform pairwise. A process which `conform`s to one pairwise `seen` session can order its peers differently from `g ↾ r`. The chain `a → b`, `b → c`, `c → a` projects, and its local types step. The system where `a` waits for `c` first is stuck, and it is not the projected system. There is no process form that runs one role against all of its peers, so there is no place to attach that check. The Rust emitter builds the machine. The checker does not require a term to match it.

The prefix judgment and the monitor stay on the written order. They are not this semantics.

## Not in Phase A

Surface recursion in a `.muro` choreography declaration (guarded recursive global types `RGType`, conservative extension over `GType` via `embedG`, and coinductive `ChoreoProgress∞` / `choreo-progress∞` / `embedG-progress∞` are proved separately in `agda/Muro/ChoreoRec.agda` and `agda/Muro/ChoreoRecLive.agda`). A crash mark. The runtime running the roles as a multiparty system. Fairness between keys. Placement of one choreography at more than one place.
