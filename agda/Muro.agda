------------------------------------------------------------------------
-- Muro — an explicit affine dependent type theory:
-- Elixir checks it, Agda specifies it, only run terms run.
------------------------------------------------------------------------

-- `Muro.Rec`, `Muro.RecStep`, `Muro.ChoreoRecLive`, and `Muro.Temporal`
-- are coinductive. `--guardedness` is infective, and it is allowed
-- under `--safe`. `Muro.RecStep`, `Muro.ChoreoRecLive`, and
-- `Muro.Linear` import `Muro.Rec`. `Muro.DerivAdeq` imports `Muro.Rec`
-- through `Muro.DerivRec`. The temporal modules import `Muro.Temporal`.
{-# OPTIONS --safe --guardedness #-}
module Muro where

open import Muro.Base public
open import Muro.Syntax public
open import Muro.Subst public
open import Muro.Env public
open import Muro.Check public
import Muro.Descent
import Muro.DescentAccept
import Muro.DescentWF
import Muro.String
import Muro.Bytes
import Muro.Reals
import Muro.RealBridge
import Muro.Exact
import Muro.Gpu
import Muro.WordElim
import Muro.WordLink
import Muro.WordLaw
import Muro.SubstLemmas
import Muro.Spine
import Muro.Reduction
import Muro.Convert
import Muro.Data
import Muro.Judgement
import Muro.Typing
import Muro.Wall
import Muro.Wall.Mode
import Muro.Wall.Frag
import Muro.Consistency
import Muro.Pos
import Muro.WfData
import Muro.Frag
import Muro.Tag
import Muro.Soundness.Conv
import Muro.Soundness.Views
import Muro.Soundness.F32
import Muro.Soundness.Cubical
import Muro.Soundness
import Muro.SigWf
import Muro.Productive
import Muro.IR
import Muro.IR.Soundness
import Muro.IR.Check
import Muro.Own.Share
import Muro.Own.Perm
import Muro.Own.Heap
import Muro.Own.Run
import Muro.Own.Example
import Muro.Own.Image
import Muro.IR.Soundness.Run
import Muro.IR.Soundness.Match
import Muro.IR.Soundness.Preserve
import Muro.IR.Closures
import Muro.IR.Soundness.Closures
import Muro.IR.Session
import Muro.Session
import Muro.Prefix
import Muro.Rec
import Muro.RecStep
import Muro.Dual
import Muro.Deriv
import Muro.DerivRec
import Muro.DerivAdeq
import Muro.Meet
import Muro.Async
import Muro.AsyncStep
import Muro.AsyncFail
import Muro.FailDirect
import Muro.AsyncFailDirect
import Muro.AsyncSync
import Muro.AsyncRec
import Muro.AsyncRecStep
import Muro.Temporal
import Muro.Temporal.Source
import Muro.Temporal.Bridge
import Muro.Temporal.Pic
import Muro.Temporal.Agree
import Muro.Temporal.Ordinal
import Muro.Temporal.Fire
import Muro.Temporal.Den
import Muro.Temporal.Denote
import Muro.Temporal.Nest
import Muro.Temporal.Reveal
import Muro.Temporal.Chase
import Muro.Temporal.Expose
import Muro.Temporal.Back
import Muro.Temporal.Invert
import Muro.Temporal.Follow
import Muro.Temporal.Carry
import Muro.Temporal.Graph
import Muro.Temporal.Safety
import Muro.Temporal.Live
import Muro.Temporal.Fair
import Muro.Temporal.Decide
import Muro.Temporal.Span
import Muro.Temporal.Finite
import Muro.Temporal.Search
import Muro.Temporal.Sound
import Muro.Temporal.Examples
import Muro.Talk
import Muro.Choreo
import Muro.ChoreoPrefix
import Muro.ChoreoLive
import Muro.ChoreoRec
import Muro.ChoreoRecLive
import Muro.Seated
import Muro.Held
import Muro.Arrow
import Muro.Grade
import Muro.Beam
import Muro.Linear
import Muro.Place
import Muro.Located
import Muro.Tower
import Muro.Tower.IR
import Muro.Tower.IR.Check
import Muro.Tower.IR.Share
import Muro.Tower.Wall
import Muro.Tower.Migrate
import Muro.Tower.Migrate.VM
import Muro.Tower.Control
import Muro.Tower.Skew
import Muro.Tower.Quot
open import Muro.Example public
open import Muro.ExampleStream public
import Muro.ExampleEither
import Muro.ExampleAlways
import Muro.ExampleBisim
import Muro.ExampleFamily
import Muro.FamilyGap
import Muro.ExampleList
import Muro.ExampleVec
import Muro.ExampleNx
import Muro.ExampleReals
