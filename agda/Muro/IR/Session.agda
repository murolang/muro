------------------------------------------------------------------------
-- The session IR, `Muro.IR.Session`, on the finite fragment.
--
-- `Muro.IR.Session.Machine` models the state machine `machine/2`
-- lowers an end to, and proves that the machine of a session runs
-- exactly the legal prefixes of its protocol (`session-sound`,
-- `session-complete`). `Muro.IR.Session.Choreo` models the
-- participant `choreography/3` projects a role onto, proves that its
-- restriction to one peer is the pairwise projection of `Muro.Choreo`
-- (`restrict-agrees`), and that every legal global prefix of
-- `Muro.ChoreoPrefix` runs on every role's machine (`choreo-run`).
-- `Muro.IR.Session.Examples` checks closed examples.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module Muro.IR.Session where

open import Muro.IR.Session.Machine public
open import Muro.IR.Session.Choreo public
import Muro.IR.Session.Examples
