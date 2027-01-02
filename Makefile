AGDA  ?= agda
# --no-libraries: vendored stdlib ships extra .agda-lib files (tests, cubical).
AFLAGS := --no-libraries -i agda -i vendor/agda-stdlib/src --warning=noUnsupportedIndexedMatch --without-K

# The Agda tree: Judgement, Wall, Wall.Mode, Wall.Frag, Consistency, Typing, Convert,
# Reduction, Spine, Data, Frag, Tag, Session, Prefix, Rec, RecStep, Dual, Deriv, DerivRec, DerivAdeq, Meet, Talk, Choreo, ChoreoPrefix, ChoreoLive, ChoreoRec, ChoreoRecLive, Seated, Held, Arrow, Grade, Beam, Linear, Place, Family, Located, Tower (IR, IR.Check, IR.Share, Wall, Migrate, Migrate.VM, Protocol, Control, Skew, Quot), the checker Check and its
# soundness proof Soundness (with Soundness.Conv, Soundness.Views),
# Descent, DescentAccept, DescentWF (single and mutual descent and well-founded call relation),
# Pos (the positivity reflection), WfData (GoodSig and WfData from
# checkDatas), SigWf (WfSig when every body is chk), FamilyGap
# (acceptance and FragSig do not give WfSig), the
# session IR model IR.Session (Machine, Choreo, Examples), the IR layout/grade
# checker IR.Check,
# what they import (Base, Syntax, Subst, SubstLemmas, Env), Async,
# AsyncStep, AsyncFail, FailDirect, AsyncFailDirect, AsyncSync, AsyncRec, AsyncRecStep, Temporal (Source, Bridge, Graph, Safety, Live,
# Fair, Decide, Search, Sound, Examples, Pic, Agree, Ordinal, Fire, Den,
# Denote, Nest, Expose, Back, Reveal), and the examples — is checked under --safe --without-K: no postulates,
# no TERMINATING, no --type-in-type. `Muro.agda`, `Muro.Rec`, `Muro.RecStep`, `Muro.DerivRec`, `Muro.DerivAdeq`, `Muro.ChoreoRecLive`, `Muro.Linear`,
# and `Muro.Temporal` also pass `--guardedness`, which `--safe` allows.
# Each module carries the --safe pragma (plus --guardedness where it is used).
# agda/muro.agda-lib and AFLAGS add --without-K, so every module is checked
# with --safe --without-K.
# A repeating protocol, and an infinite run of a buffered meeting, are
# guarded coinductive definitions. The option is infective, so a module
# that imports one of those carries it too. `Muro.Linear` imports `Muro.Rec`.
# `Muro.DerivRec` imports `Muro.Rec`: the derivative of a guarded
# recursive protocol, whose residuals lie in the finite node table.
# `Muro.Prefix` and `Muro.Deriv` cover every finite constructor,
# including a dependent payload, an evidence bound, an indexed bit,
# and pcase, and `embed` / `prefix⇔∞` in `Muro.DerivAdeq` embed every
# finite `Proto` into `∞Proto`. Guarded rec together with those four
# heads stays an inert slot on the recursive table.
# `Muro.DerivAdeq` imports that table: a node denotes an infinite
# protocol, and legality on the table is legality on that denotation
# when every edge stays inside the table (`leg⇔∞`, `leg∞-~`). A variable restores the
# mu-frame of its binder and drops frames the path pushed later.
# The old jump kept the caller's environment. A process variable
# restores the same frame. `compiled` (`compiled-leg⇔∞`, `compiled-accept⇔∞`) is that bisimulation for every
# successful closed elaboration of the derivative fragment. An inert
# slot on that table is not that unfolding.
# `Muro.RecStep` imports `Muro.Rec`. `_⇄∞_` is the rendezvous step of a
# `Meets∞` meeting, `rec-progress` recurses on the finite chain, and
# `Progress∞` (`progress∞`, `dual-conforms-progress∞`) is the guarded
# coinductive progress witness.
# `Muro.FailDirect` and `Muro.AsyncFailDirect` import `Muro.AsyncFail` and
# decide and prove crash-stop progress directly on `FProc`, `SConf`, and
# `FConf`, without `erase` or `eraseC`.
# `Muro.ChoreoRec` (`--safe`) and `Muro.ChoreoRecLive` (`--safe --guardedness`)
# extend `Muro.ChoreoLive` to guarded recursive global types (`ChoreoProgress∞`,
# `choreo-progress∞`).
# Check is structurally recursive on the term, with fuel only where it reduces
# or where the positivity cover unfolds a definition.
# Productive is the observation theorem for an accepted unfold. It is --safe --without-K
# and is not imported by Check or Soundness. Reals is the evidence Cauchy
# real and the absolute projection onto a finite binary32 value. It is
# --safe --without-K and is not imported by Check or Soundness. ExampleReals is the checker
# mirror of examples/real_proj.muro. It imports Check. Family is the keyed-family
# hold rule. It is --safe --without-K and is not imported by Muro.agda. Own is a fractional
# buffer permission algebra on a sidecar heap beside the closed-run image (Share,
# Perm, Heap, Run, Example, Image). Authorized programs are never refused (safe). A write or a
# free without the whole local share is refused and leaves that heap
# unchanged (unauth-write, unauth-exec). A write or a free is also refused
# when the complementary share at that address is positive, and the heap
# stays (held-refuses-write, held-refuses-free, held-refuses-exec,
# held-refuses-exec-free). overlap-step-refused is that refusal for the
# closed program overlap-refuted rules out, on a live cell. An Auth write
# has an empty complementary share (auth-write-clear), so safe still holds.
# frame is the accepted class under Disj. For an
# Auth derivation, exec and the erased machine exec0 agree on the heap and the
# outcome (erase-agrees). erase-changes-heap is an unauthorized program: deleting
# a split turns a refusal into a write. Image imports Muro.IR.Soundness and proves
# the sidecar agrees with ev. The other five do not import the IR. None of them
# import Check, Judgement, or Muro.Soundness. The IR has no store. This is not a
# theorem about an emitter.
.PHONY: agda agda-safe agda-all agda-soundness agda-syntax agda-check agda-agree elixir clean

# `make agda` with no -j runs the recipes below, one process at a time,
# on the same modules with the same flags and in the same order.
#
# `make -j N agda` checks that same set. scripts/agda_plan.py gives each
# file under agda/ its own target. A target's prerequisites are the
# local modules it imports, so one module is one process and an
# interface exists before an importer starts. Two processes do not
# typecheck the same file. The standard library has no targets, so
# agda-warmup runs first and checks one generated module that imports
# every library module the project uses; the jobs after it only read
# those interfaces. `make agda-safe` stays one recipe, so it
# stays serial even when `-j` is set. Parallelism is `make -j N agda`.
#
# Memory cap. The Soundness development is a serial lane: at most one
# of agda/Muro/Soundness.agda and the files under agda/Muro/Soundness/
# runs at a time. Soundness peaks above 16 GB. Soundness.Views peaks
# near 13 GB. The other modules of that development are on the same
# lane, so they do not run beside those two. A module outside the lane
# may run beside the one lane member that is active. Choose N so that
# one of those heaps, plus the other jobs, fits in RAM. These recipes
# do not pass an RTS flag. A caller sets one with AGDA, for example
# AGDA="agda +RTS -M12G -A64M -RTS". With no -j the lane is unused,
# because make never runs two processes.
#
# A .agda file under agda/ that those recipes do not reach fails make
# before Agda starts. A file they import is part of the build, so a
# new module cannot be left out. The check needs python3.

PYTHON ?= python3

# The parallel plan is built only when the parallel target asks for it,
# so another goal, such as `make elixir`, never runs python3 while the
# makefile is read. `make agda` chooses at recipe time: a recipe sees
# `-j` in MAKEFLAGS on GNU Make 4.3 and later, while the makefile text
# does not see it on GNU Make 4.3. `$(MAKE)` keeps `-j` and the job
# server, and runs even under `-n`, so `make -n -j2 agda` prints the
# parallel plan. `make AGDA_PARALLEL=1 -j N agda-parallel` runs the
# parallel plan directly.
ifeq ($(AGDA_PARALLEL),1)
ifeq ($(filter clean,$(MAKECMDGOALS)),)
AGDA_PLAN_CHECK := $(shell $(PYTHON) scripts/agda_plan.py check --root "$(CURDIR)" 2>&1)
# .SHELLSTATUS is empty on a make that does not record it. A recorded
# non-zero status is the failure. An empty status is not.
ifneq ($(filter-out 0,$(.SHELLSTATUS)),)
$(error $(AGDA_PLAN_CHECK))
endif
endif
_AGDA_RULES := $(shell $(PYTHON) scripts/agda_plan.py rules --root "$(CURDIR)" > .agda-parallel.mk.tmp && mkdir -p .agda-warmup && $(PYTHON) scripts/agda_plan.py warmup --root "$(CURDIR)" > .agda-warmup/Warmup.agda && mv .agda-parallel.mk.tmp .agda-parallel.mk)
ifneq ($(filter-out 0,$(.SHELLSTATUS)),)
$(error could not write the Agda job rules)
endif
include .agda-parallel.mk
ifeq ($(strip $(AGDA_PARALLEL_GOALS)),)
$(error Agda job rules named no goals)
endif
agda-parallel: $(AGDA_PARALLEL_GOALS)
endif

.PHONY: agda-parallel

agda:
	@if [ -n "$(strip $(filter -j%,$(MAKEFLAGS)))" ]; then \
		$(MAKE) --no-print-directory AGDA_PARALLEL=1 agda-parallel; \
	else \
		$(MAKE) --no-print-directory agda-safe agda-all; \
	fi

agda-safe:
	$(AGDA) $(AFLAGS) --safe agda/Muro/IR.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/IR/Soundness.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/IR/Check.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Own/Share.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Own/Perm.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Own/Heap.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Own/Run.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Own/Example.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Own/Image.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/IR/Soundness/Run.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/IR/Soundness/Match.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/IR/Soundness/Preserve.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/IR/Closures.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/IR/Soundness/Closures.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/IR/Session.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Session.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Prefix.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Rec.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/RecStep.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Dual.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Deriv.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/DerivRec.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/DerivAdeq.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Meet.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Async.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/AsyncStep.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/AsyncFail.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/FailDirect.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/AsyncFailDirect.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/AsyncSync.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/AsyncRec.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/AsyncRecStep.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Source.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Bridge.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Pic.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Agree.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Ordinal.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Fire.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Den.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Denote.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Nest.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Reveal.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Chase.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Expose.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Back.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Invert.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Follow.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Carry.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Graph.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Safety.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Live.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Fair.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Decide.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Span.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Finite.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Search.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Sound.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Temporal/Examples.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Talk.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Choreo.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/ChoreoPrefix.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/ChoreoLive.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/ChoreoRec.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/ChoreoRecLive.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Seated.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Held.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Arrow.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Grade.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Beam.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Linear.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Place.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Family.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Family/Unified.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Family/Cone.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Tower.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Tower/IR.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Tower/IR/Check.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Tower/IR/Share.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Tower/Wall.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Tower/Migrate.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Tower/Migrate/VM.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Tower/Protocol.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Tower/Control.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Tower/Skew.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Tower/Quot.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Located.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Wall.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Wall/Mode.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Wall/Frag.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Consistency.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Frag.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Tag.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Word.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/WordLink.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/WordLaw.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/NatPrim.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/String.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Bytes.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Buf.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Reals.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/RealBridge.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Exact.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Gpu.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/WordElim.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Check.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Agree.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Agree/Deriv.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Agree/DerivRec.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Descent.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/DescentAccept.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/DescentWF.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Pos.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/WfData.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/ExampleReals.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Productive.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/Soundness.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/SigWf.agda
	$(AGDA) $(AFLAGS) --safe agda/Muro/FamilyGap.agda

agda-soundness:
	$(AGDA) $(AFLAGS) --safe agda/Muro/Soundness.agda

agda-all:
	$(AGDA) $(AFLAGS) --safe agda/Muro.agda

agda-syntax:
	$(AGDA) $(AFLAGS) agda/Muro/Syntax.agda
	$(AGDA) $(AFLAGS) agda/Muro/Subst.agda

agda-check:
	$(AGDA) $(AFLAGS) --safe agda/Muro/Check.agda

# Compare check_sig with the compiled checkSig. Not a prerequisite of
# `make agda`: that run typechecks the proof, and this one does not.
# CI passes `--jobs 3`, so three books are judged at a time.
STDLIB_SRC ?= vendor/agda-stdlib/src
AGREE_BIN := agda/_build/agree/Main
AGREE_STAMP := agda/_build/agree/stamp

agda-agree:
	@mkdir -p agda/_build/agree
	@stamp=$$($(PYTHON) scripts/agda-agree/stamp.py); \
	if [ -x $(AGREE_BIN) ] && [ "$$stamp" = "$$(cat $(AGREE_STAMP) 2>/dev/null)" ]; then \
	  echo "agda-agree: using the compiled checker"; \
	else \
	  $(AGDA) --no-libraries -i agda -i $(STDLIB_SRC) -i scripts/agda-agree --warning=noUnsupportedIndexedMatch --without-K --compile --compile-dir=agda/_build/agree scripts/agda-agree/Main.agda && \
	  printf '%s\n' "$$stamp" > $(AGREE_STAMP); \
	fi
	mix muro.agree --checker $(AGREE_BIN) --jobs 3
	mix muro.agree --deriv --checker $(AGREE_BIN)

elixir:
	mix test

clean:
	find agda -name '*.agdai' -delete
	rm -rf agda/_build _build deps .agda-parallel.mk .agda-parallel.mk.tmp .agda-warmup
