defmodule Muro.EmitBendLiveTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 600_000

  # Resolved when this file is compiled. Both values are read together
  # so a present bend does not drop the environment check as unused.
  @bend_home Path.expand("~/.bend/bin/bend")
  @bend System.find_executable("bend") || if(File.regular?(@bend_home), do: @bend_home)
  @require System.get_env("MURO_REQUIRE_BEND") == "1"
  @bend_mode (case {@bend, @require} do
                {nil, true} -> :fail
                {nil, false} -> :skip
                {_bin, _} -> :run
              end)

  if @bend_mode == :skip do
    @moduletag skip: "bend is not available"
  end

  if @bend_mode == :fail do
    setup_all do
      flunk("MURO_REQUIRE_BEND=1 but bend was not found on PATH")
    end
  end

  @emit [
    "examples/arrow.muro",
    "examples/classical.muro",
    "examples/cshrl/std/bool.muro",
    "examples/cshrl/std/nat.muro",
    "examples/drinker.muro",
    "examples/either_run.muro",
    "examples/even_dec.muro",
    "examples/fill/add1.filled.muro",
    "examples/grades.muro",
    "examples/half_ok.muro",
    "examples/internal_ok.muro",
    "examples/list.muro",
    "examples/maybe.muro",
    "examples/pair.muro",
    "examples/place.muro",
    "examples/repr.muro",
    "examples/repr_names.muro",
    "examples/result.muro",
    "examples/second_field.muro",
    "examples/string.muro",
    "examples/tree.muro",
    "examples/using_prelude.muro"
  ]

  @mayfail "c:mayfail\nmay fail is checked and not emitted"

  # Every bend or c refusal of a book that checks. A new one fails the scan.
  @refuse %{
    "examples/always.muro" => "bend: unsupported stream in zeros",
    "examples/async-meetings.muro" => "bend: session in out-frames",
    "examples/bisim.muro" => "bend: unsupported stream in zeros",
    "examples/bmssp.muro" => "bend: recursion in chunkBlocksFuel is not structural",
    "examples/bounded-fields.muro" => "bend: session in ask",
    "examples/bounded-split.muro" => "bend: session in direct",
    "examples/bytes-uncons.muro" => "bend: unsupported U8 in one",
    "examples/bytes.muro" => "bend: unsupported bytes in hello",
    "examples/clifford_wgsl.muro" => "bend: session in device",
    "examples/computed.muro" => "bend: session in answer",
    "examples/cross_backend_hello.muro" => "bend: session in device",
    "examples/cshrl/envs/binary_sacrifice.muro" => "bend: unsupported term in trace-le",
    "examples/cshrl/envs/class_probe.muro" => "bend: unsupported term in trace-le",
    "examples/cshrl/envs/list_cover.muro" => "bend: unsupported term in trace-le",
    "examples/cshrl/envs/maze_auto.muro" => "bend: unsupported term in trace-le",
    "examples/cshrl/envs/maze_auto_e2e.muro" => "bend: unsupported term in trace-le",
    "examples/cshrl/envs/nested_bin.muro" => "bend: unsupported term in trace-le",
    "examples/cshrl/envs/nested_bit.muro" => "bend: unsupported term in trace-le",
    "examples/cshrl/envs/optimal.muro" => "bend: unsupported stream in returns",
    "examples/cshrl/envs/placement.muro" => "bend: unsupported term in trace-le",
    "examples/cshrl/envs/queens4.muro" => "bend: unsupported term in trace-le",
    "examples/cshrl/envs/queens8.muro" => "bend: unsupported term in trace-le",
    "examples/cshrl/envs/reachable_bin.muro" => "bend: unsupported term in trace-le",
    "examples/cshrl/envs/reachable_fork.muro" => "bend: unsupported term in trace-le",
    "examples/cshrl/envs/skill_investment.muro" => "bend: unsupported term in trace-le",
    "examples/cshrl/envs/synth_bit.muro" => "bend: affine p used more than once in refine",
    "examples/cshrl/envs/tip_suc.muro" => "bend: unsupported term in trace-le",
    "examples/cshrl/envs/tree_cover.muro" => "bend: unsupported term in trace-le",
    "examples/cshrl/envs/two_state.muro" => "bend: unsupported term in trace-le",
    "examples/cshrl/std/list.muro" => "bend: function f used more than once in map",
    "examples/cshrl/std/stream.muro" => "bend: unsupported stream in tabulate",
    "examples/dijkstra.muro" => "bend: recursion in distOf is not structural",
    "examples/dominance.muro" => "bend: unsupported stream in zeros",
    "examples/dual.muro" => "bend: session in ping",
    "examples/even_odd.muro" => "bend: mutual recursion in even, odd",
    "examples/exact_reals.muro" => "bend: unsupported F32 in hold",
    "examples/field-bindings.muro" => "bend: session in ask",
    "examples/field-choice.muro" => "bend: session in gate",
    "examples/fnv.muro" => "bend: unsupported U8 in ByteList",
    "examples/fnv_slice.muro" => "bend: unsupported U8 in mix",
    "examples/gpu_f32_kernels.muro" => "bend: session in device",
    "examples/gpu_kernel_logic.muro" => "bend: session in device",
    "examples/gpu_kernels.muro" => "bend: session in device",
    "examples/higher_order.muro" => "bend: unsupported stream in tabulate",
    "examples/indexed.muro" => "bend: session in route",
    "examples/keyed-commands.muro" => "bend: session in task-work",
    "examples/keyed-publish.muro" => "bend: session in task-work",
    "examples/keyed-release.muro" => "bend: session in task-work",
    "examples/keyed-rollback.muro" => "bend: session in task-work",
    "examples/keyed-slots.muro" => @mayfail,
    "examples/levenshtein_buf.muro" => "bend: unsupported Buf in InitState",
    "examples/linear.muro" => "bend: session in ping",
    "examples/located.muro" => "bend: session in ping",
    "examples/lower-rust-verified/rust-core.muro" => "bend: unsupported U8 in WordVal",
    "examples/lower-rust/int_list.muro" => "bend: unsupported U64 in IntList",
    "examples/lower-rust/lookup.muro" => "bend: unsupported U64 in Entry",
    "examples/lower-rust/point.muro" => "bend: unsupported I64 in Point",
    "examples/may-fail-control.muro" => "bend: session in task-work",
    "examples/may-fail-free.muro" => @mayfail,
    "examples/may-fail-send.muro" => @mayfail,
    "examples/meet.muro" => "bend: session in ping",
    "examples/nats.muro" => "bend: unsupported stream in natsFrom",
    "examples/nx_add.muro" => "bend: unsupported tensor in addT",
    "examples/pair-bindings.muro" => "bend: session in pair-ping",
    "examples/path_quot_bag.muro" => "bend: unsupported non-Data type argument in popMin",
    "examples/ping.muro" => "bend: session in ping",
    "examples/prefix.muro" => "bend: session in ack",
    "examples/real_hybrid.muro" => "bend: affine p used more than once in iNorm",
    "examples/real_proj.muro" => "bend: unsupported F32 in hold",
    "examples/ramanujan.muro" => "bend: unsupported F32 in hold",
    "examples/real_proj_nx.muro" => "bend: unsupported tensor in addF",
    "examples/real_trig.muro" => "bend: unsupported F32 in holdCosF32",
    "examples/recursive.muro" => "bend: session in loop",
    "examples/release-plan.muro" => "bend: choreography in plan",
    "examples/release-rollout.muro" => "bend: choreography in plan",
    "examples/request-line.muro" => "bend: unsupported bytes in method",
    "examples/rl_cartpole.muro" => "bend: session in device",
    "examples/rl_cartpole_numeric.muro" => "bend: session in device",
    "examples/rl_cartpole_policy.muro" => "bend: session in device",
    "examples/rl_cartpole_reals.muro" => "bend: session in device",
    "examples/rl_cartpole_synth_policy.muro" => "bend: session in device",
    "examples/rl_grid.muro" => "bend: session in device",
    "examples/rl_grid_policy.muro" => "bend: session in device",
    "examples/rl_halfcheetah.muro" => "bend: nat literal above 4294967295 in SCALE_N",
    "examples/rl_halfcheetah_gpu.muro" => "bend: session in device",
    "examples/rl_halfcheetah_synth_policy.muro" => "bend: session in device",
    "examples/rl_halfcheetah_wide.muro" => "bend: unsupported I64 in FeedbackRuleW",
    "examples/rl_hopper.muro" => "bend: unsupported U64 in SInt",
    "examples/rl_hopper_numeric.muro" => "bend: unsupported U64 in SInt",
    "examples/rl_hopper_synth_policy.muro" => "bend: unsupported U64 in SInt",
    "examples/rl_inverted_pendulum.muro" => "bend: session in device",
    "examples/rl_inverted_pendulum_policy.muro" => "bend: session in device",
    "examples/rl_inverted_pendulum_reals.muro" => "bend: session in device",
    "examples/rl_swimmer.muro" => "bend: session in device",
    "examples/rl_swimmer_numeric.muro" => "bend: session in device",
    "examples/rl_swimmer_synth_policy.muro" => "bend: session in device",
    "examples/seated.muro" => "bend: session in ping",
    "examples/session-calls.muro" => "bend: session in ack",
    "examples/sort.muro" => "bend: recursion in insert is not structural",
    "examples/talk.muro" => "bend: session in ping",
    "examples/temporal.muro" => "bend: session in out-frames",
    "examples/tsort.muro" =>
      "bend: mutual recursion in extract, extractCons, kahn, stepOf, afterExtract, sortTokens, tsort",
    "examples/two-nodes.muro" => "bend: choreography in quote",
    "examples/two-phase-commit.muro" => "bend: choreography in two-phase-commit",
    "examples/unboxed.muro" => "bend: unsupported U64 in Acc",
    "examples/v_contracts.muro" => "bend: unsupported U8 in bump",
    "examples/value-protocols.muro" => "bend: session in server",
    "examples/vec.muro" => "bend: unsupported indexed match in vhead",
    "examples/verilog_alu.muro" => "bend: unsupported U8 in TaggedWord",
    "examples/window-trace.muro" => "bend: session in window",
    "examples/word_kind.muro" => "bend: unsupported bytes in nested",
    "examples/word_match.muro" => "bend: unsupported U64 in unwrap",
    "examples/zeros.muro" => "bend: unsupported stream in zeros"
  }

  test "emitted examples pass bend --check-only" do
    dir = fresh!()
    scanned = scan!()

    for path <- @emit do
      assert {:ok, src} = Map.fetch!(scanned, path), path
      check_only!(dir, path, src)
    end

    for {path, msg} <- @refuse do
      assert {:error, got} = Map.fetch!(scanned, path), path
      assert got == msg, path
    end

    # A book that does not check is a checker diagnostic. A bend or c
    # refusal of a book that does check is listed above. Anything else fails.
    Enum.each(scanned, fn
      {path, {:ok, src}} ->
        check_only!(dir, path, src)

      {path, {:error, msg}} ->
        cond do
          Map.get(@refuse, path) == msg ->
            :ok

          checker_diagnostic?(msg) and not Map.has_key?(@refuse, path) ->
            :ok

          true ->
            flunk("unexpected emit error for #{path}:\n#{msg}")
        end
    end)
  end

  test "a Nat at the literal ceiling checks, and one past it is refused" do
    dir = fresh!()
    ceil = emit_text!(dir, "ceil.muro", nat_src(4_294_967_295))
    assert ceil =~ "4294967295n"
    refute ceil =~ "4294967296n"
    check_only!(dir, "ceil.muro", ceil)

    assert {:error, "bend: nat literal above 4294967295 in big"} =
             render_text(dir, "over.muro", nat_src(4_294_967_296))

    assert {:error, "bend: nat literal above 4294967295 in big"} =
             render_text(dir, "suc.muro", nat_suc_src())
  end

  test "closed calls agree with the evaluator" do
    dir = fresh!()

    books = %{
      "half" => emit!("examples/half_ok.muro"),
      "tree" => emit!("examples/tree.muro"),
      "either" => emit!("examples/either_run.muro"),
      "pair" => emit!("examples/pair.muro"),
      "internal" => emit!("examples/internal_ok.muro"),
      "prelude" => emit!("examples/using_prelude.muro"),
      "grades" => emit!("examples/grades.muro"),
      "string" => emit!("examples/string.muro"),
      "result" => emit!("examples/result.muro"),
      "maybe" => emit!("examples/maybe.muro"),
      "list" => emit!("examples/list.muro"),
      "second" => emit!("examples/second_field.muro"),
      "add1" => emit!("examples/fill/add1.filled.muro"),
      "words" => emit_text!(dir, "words.muro", words_src()),
      "reorder" => emit_text!(dir, "reorder.muro", reorder_src()),
      "peel" => emit_text!(dir, "peel.muro", peel_src()),
      "left" => emit_text!(dir, "left.muro", left_src()),
      "poly" => emit_text!(dir, "poly.muro", poly_src())
    }

    check_only!(dir, "peel.muro", books["peel"])
    check_only!(dir, "left.muro", books["left"])
    check_only!(dir, "poly.muro", books["poly"])

    funs = %{
      "half" => open!("examples/half_ok.muro"),
      "tree" => open!("examples/tree.muro"),
      "either" => open!("examples/either_run.muro"),
      "pair" => open!("examples/pair.muro"),
      "internal" => open!("examples/internal_ok.muro"),
      "prelude" => open!("examples/using_prelude.muro"),
      "grades" => open!("examples/grades.muro"),
      "string" => open!("examples/string.muro"),
      "result" => open!("examples/result.muro"),
      "maybe" => open!("examples/maybe.muro"),
      "list" => open!("examples/list.muro"),
      "second" => open!("examples/second_field.muro"),
      "add1" => open!("examples/fill/add1.filled.muro"),
      "words" => open!(Path.join(dir, "words.muro")),
      "reorder" => open!(Path.join(dir, "reorder.muro")),
      "peel" => open!(Path.join(dir, "peel.muro")),
      "left" => open!(Path.join(dir, "left.muro")),
      "poly" => open!(Path.join(dir, "poly.muro"))
    }

    nat = fn stem, main, name, args -> {stem, main, name, args} end

    rows = [
      nat.("half", "def main() -> Nat:\n  half(0n)", "half", [{:nat, 0}]),
      nat.("half", "def main() -> Nat:\n  half(1n)", "half", [{:nat, 1}]),
      nat.("half", "def main() -> Nat:\n  half(4n)", "half", [{:nat, 4}]),
      nat.("half", "def main() -> Nat:\n  half(7n)", "half", [{:nat, 7}]),
      nat.("half", "def main() -> Nat:\n  plus(2n, 3n)", "plus", [{:nat, 2}, {:nat, 3}]),
      nat.("tree", "def main() -> Nat:\n  size(t2())", "size", [ev!(funs["tree"], "t2", [])]),
      nat.("either", "def main() -> Nat:\n  fromLeft(Either_k_left{3n})", "fromLeft", [
        {:con, "Either", "left", [{:nat, 3}]}
      ]),
      nat.("either", "def main() -> Nat:\n  fromLeft(Either_k_right{Unit{}})", "fromLeft", [
        {:con, "Either", "right", [:tt]}
      ]),
      nat.("pair", "def main() -> Nat:\n  three()", "three", []),
      nat.("pair", "def main() -> Nat:\n  addPair((1n, 2n))", "addPair", [
        {:pair, {:nat, 1}, {:nat, 2}}
      ]),
      nat.("pair", "def main() -> (Nat & Nat):\n  swap((1n, 2n))", "swap", [
        {:pair, {:nat, 1}, {:nat, 2}}
      ]),
      nat.("internal", "def main() -> Nat:\n  inc(4n)", "inc", [{:nat, 4}]),
      nat.("prelude", "def main() -> Nat:\n  before()", "before", []),
      nat.("grades", "def main() -> Nat:\n  once(4n)", "once", [{:nat, 4}]),
      nat.("grades", "def main() -> Nat:\n  many(3n)", "many", [{:nat, 3}]),
      nat.("add1", "def main() -> Nat:\n  add1(2n)", "add1", [{:nat, 2}]),
      nat.("reorder", "def main() -> Nat:\n  six()", "six", []),
      nat.("string", "def main() -> String:\n  hello()", "hello", []),
      nat.("string", "def main() -> String:\n  parts()", "parts", []),
      nat.("string", "def main() -> String:\n  empty()", "empty", []),
      nat.("string", "def main() -> String:\n  quoted()", "quoted", []),
      nat.("string", "def main() -> String:\n  slash()", "slash", []),
      nat.("string", "def main() -> String:\n  nl()", "nl", []),
      nat.("string", "def main() -> String:\n  nul()", "nul", []),
      nat.("string", "def main() -> String:\n  accent()", "accent", []),
      nat.("string", "def main() -> String:\n  wave()", "wave", []),
      nat.("string", "def main() -> String:\n  id(\"ab\")", "id", [{:str, "ab"}]),
      nat.("string", "def main() -> String:\n  twice(\"ab\")", "twice", [{:str, "ab"}]),
      nat.("string", "def main() -> Bool:\n  yes()", "yes", []),
      nat.("string", "def main() -> Bool:\n  no()", "no", []),
      nat.("string", "def main() -> Nat:\n  n()", "n", []),
      nat.("string", "def main() -> Nat:\n  two()", "two", []),
      nat.("words", "def main() -> U32:\n  five()", "five", []),
      nat.("words", "def main() -> U32:\n  shifted()", "shifted", []),
      nat.("words", "def main() -> U32:\n  far()", "far", []),
      nat.("words", "def main() -> Maybe<&2, U32>:\n  quo((1 : U32), (0 : U32))", "quo", [
        {:word, :u32, 1},
        {:word, :u32, 0}
      ]),
      nat.("words", "def main() -> Maybe<&2, U32>:\n  quo((6 : U32), (2 : U32))", "quo", [
        {:word, :u32, 6},
        {:word, :u32, 2}
      ]),
      nat.("words", "def main() -> U32:\n  add((4294967295 : U32), (1 : U32))", "add", [
        {:word, :u32, 4_294_967_295},
        {:word, :u32, 1}
      ]),
      nat.("words", "def main() -> Maybe<&2, U32>:\n  over((2 : U32), (3 : U32))", "over", [
        {:word, :u32, 2},
        {:word, :u32, 3}
      ]),
      nat.(
        "words",
        "def main() -> Maybe<&2, U32>:\n  over((4294967295 : U32), (1 : U32))",
        "over",
        [
          {:word, :u32, 4_294_967_295},
          {:word, :u32, 1}
        ]
      ),
      nat.("words", "def main() -> Maybe<&2, U32>:\n  rest((7 : U32), (3 : U32))", "rest", [
        {:word, :u32, 7},
        {:word, :u32, 3}
      ]),
      nat.("words", "def main() -> Maybe<&2, U32>:\n  rest((7 : U32), (0 : U32))", "rest", [
        {:word, :u32, 7},
        {:word, :u32, 0}
      ]),
      nat.("peel", "def main() -> Nat:\n  peel(0n)", "peel", [{:nat, 0}]),
      nat.("peel", "def main() -> Nat:\n  peel(1n)", "peel", [{:nat, 1}]),
      nat.("peel", "def main() -> Nat:\n  peel(4n)", "peel", [{:nat, 4}]),
      nat.("peel", "def main() -> Nat:\n  peel(5n)", "peel", [{:nat, 5}]),
      nat.("left", "def main() -> Nat:\n  left((1n, 2n))", "left", [
        {:pair, {:nat, 1}, {:nat, 2}}
      ]),
      nat.("result", "def main() -> Nat:\n  orZero(pred(0n))", "orZero", [
        ev!(funs["result"], "pred", [{:nat, 0}])
      ]),
      nat.("result", "def main() -> Nat:\n  orZero(pred(2n))", "orZero", [
        ev!(funs["result"], "pred", [{:nat, 2}])
      ]),
      nat.("maybe", "def main() -> Nat:\n  fromMaybe(Nat, 0n, Maybe_k_nothing{})", "fromMaybe", [
        {:nat, 0},
        {:con, "Maybe", "nothing", []}
      ]),
      nat.("maybe", "def main() -> Nat:\n  fromMaybe(Nat, 0n, Maybe_k_just{5n})", "fromMaybe", [
        {:nat, 0},
        {:con, "Maybe", "just", [{:nat, 5}]}
      ]),
      nat.("maybe", "def main() -> Bool_k:\n  isJust(Nat, Maybe_k_nothing{})", "isJust", [
        {:con, "Maybe", "nothing", []}
      ]),
      nat.("maybe", "def main() -> Bool_k:\n  isJust(Nat, Maybe_k_just{5n})", "isJust", [
        {:con, "Maybe", "just", [{:nat, 5}]}
      ]),
      nat.("maybe", "def main() -> Bool_k:\n  isNothing(Nat, Maybe_k_nothing{})", "isNothing", [
        {:con, "Maybe", "nothing", []}
      ]),
      nat.("maybe", "def main() -> Bool_k:\n  isNothing(Nat, Maybe_k_just{5n})", "isNothing", [
        {:con, "Maybe", "just", [{:nat, 5}]}
      ]),
      nat.("list", "def main() -> Nat:\n  length(Nat, List_k_nil{})", "length", [
        {:con, "List", "nil", []}
      ]),
      nat.("list", "def main() -> Nat:\n  length(Nat, ones2())", "length", [
        ev!(funs["list"], "ones2", [])
      ]),
      nat.(
        "list",
        "def main() -> Maybe_k<Nat>:\n  lookup(Nat, 0n, List_k_nil{})",
        "lookup",
        [{:nat, 0}, {:con, "List", "nil", []}]
      ),
      nat.(
        "list",
        "def main() -> Maybe_k<Nat>:\n  lookup(Nat, 0n, List_k_cons{10n, List_k_cons{20n, List_k_nil{}}})",
        "lookup",
        [
          {:nat, 0},
          {:con, "List", "cons",
           [{:nat, 10}, {:con, "List", "cons", [{:nat, 20}, {:con, "List", "nil", []}]}]}
        ]
      ),
      nat.(
        "list",
        "def main() -> Maybe_k<Nat>:\n  lookup(Nat, 1n, List_k_cons{10n, List_k_cons{20n, List_k_nil{}}})",
        "lookup",
        [
          {:nat, 1},
          {:con, "List", "cons",
           [{:nat, 10}, {:con, "List", "cons", [{:nat, 20}, {:con, "List", "nil", []}]}]}
        ]
      ),
      nat.(
        "list",
        "def main() -> Maybe_k<Nat>:\n  lookup(Nat, 2n, List_k_cons{10n, List_k_cons{20n, List_k_nil{}}})",
        "lookup",
        [
          {:nat, 2},
          {:con, "List", "cons",
           [{:nat, 10}, {:con, "List", "cons", [{:nat, 20}, {:con, "List", "nil", []}]}]}
        ]
      ),
      nat.("list", "def main() -> List_k<Nat>:\n  ones2()", "ones2", []),
      nat.("second", "def main() -> List_k<Nat>:\n  drop1(List_k_nil{})", "drop1", [
        {:con, "List", "nil", []}
      ]),
      nat.(
        "second",
        "def main() -> List_k<Nat>:\n  drop1(List_k_cons{3n, List_k_cons{4n, List_k_nil{}}})",
        "drop1",
        [
          {:con, "List", "cons",
           [{:nat, 3}, {:con, "List", "cons", [{:nat, 4}, {:con, "List", "nil", []}]}]}
        ]
      ),
      nat.("poly", "def main() -> Nat:\n  keep(Nat, 7n)", "keep", [{:nat, 7}]),
      nat.("poly", "def main() -> (Nat & Nat):\n  keep((Nat & Nat), (1n, 2n))", "keep", [
        {:pair, {:nat, 1}, {:nat, 2}}
      ]),
      nat.("poly", "def main() -> List_k<Nat>:\n  keep(List_k<Nat>, ones2())", "keep", [
        ev!(funs["poly"], "ones2", [])
      ]),
      nat.(
        "poly",
        "def main() -> List_k<Nat>:\n  rev(Nat, List_k_cons{1n, List_k_cons{2n, List_k_cons{3n, List_k_nil{}}}})",
        "rev",
        [
          {:con, "List", "cons",
           [
             {:nat, 1},
             {:con, "List", "cons",
              [{:nat, 2}, {:con, "List", "cons", [{:nat, 3}, {:con, "List", "nil", []}]}]}
           ]}
        ]
      ),
      nat.(
        "poly",
        "def main() -> List_k<Nat>:\n  append(Nat, List_k_cons{1n, List_k_nil{}}, List_k_cons{2n, List_k_cons{3n, List_k_nil{}}})",
        "append",
        [
          {:con, "List", "cons", [{:nat, 1}, {:con, "List", "nil", []}]},
          {:con, "List", "cons",
           [{:nat, 2}, {:con, "List", "cons", [{:nat, 3}, {:con, "List", "nil", []}]}]}
        ]
      ),
      nat.("poly", "def main() -> Nat:\n  keepOver()", "keepOver", []),
      nat.("poly", "def main() -> Nat:\n  keepPartial()", "keepPartial", []),
      nat.("poly", "def main() -> (Nat & List_k<Nat>):\n  keepPair()", "keepPair", []),
      nat.(
        "poly",
        "def main() -> (Bool_k & Nat):\n  swap(Nat, Bool_k, (3n, Bool_k_true_k{}))",
        "swap",
        [
          {:pair, {:nat, 3}, {:con, "Bool", "true", []}}
        ]
      ),
      nat.(
        "poly",
        "def main() -> Nat:\n  firstComputed(Nat, Bool_k, (9n, Bool_k_false_k{}))",
        "firstComputed",
        [
          {:pair, {:nat, 9}, {:con, "Bool", "false", []}}
        ]
      ),
      nat.(
        "poly",
        "def main() -> List_k<Nat>:\n  revAccReorder(Nat, List_k_nil{}, List_k_cons{1n, List_k_cons{2n, List_k_nil{}}})",
        "revAccReorder",
        [
          {:con, "List", "nil", []},
          {:con, "List", "cons",
           [{:nat, 1}, {:con, "List", "cons", [{:nat, 2}, {:con, "List", "nil", []}]}]}
        ]
      ),
      nat.("poly", "def main() -> Nat:\n  unwrapNat(Maybe_k_just{8n})", "unwrapNat", [
        {:con, "Maybe", "just", [{:nat, 8}]}
      ]),
      nat.("poly", "def main() -> Nat:\n  unwrapNat(Maybe_k_nothing{})", "unwrapNat", [
        {:con, "Maybe", "nothing", []}
      ]),
      nat.("poly", "def main() -> Nat:\n  useConst()", "useConst", []),
      nat.("poly", "def main() -> List_k<Nat>:\n  emptyB(Nat)", "emptyB", []),
      nat.("poly", "def main() -> Maybe_k<Nat>:\n  nothingB(Nat)", "nothingB", []),
      nat.("poly", "def main() -> List_k<Nat>:\n  useNilInLamB()", "useNilInLamB", []),
      nat.("poly", "def main() -> Maybe_k<Nat>:\n  useNothingInLamB()", "useNothingInLamB", []),
      nat.("poly", "def main() -> List_k<Nat>:\n  useNilInLamAB()", "useNilInLamAB", []),
      nat.("poly", "def main() -> Or_k<Nat, Bool_k>:\n  useOrInLam()", "useOrInLam", []),
      nat.(
        "poly",
        "def main() -> List_k<List_k<Nat>>:\n  useNestedNilInLam()",
        "useNestedNilInLam",
        []
      ),
      nat.(
        "poly",
        "def main() -> Maybe<&2, List_k<Nat>>:\n  useOptNoneInLam()",
        "useOptNoneInLam",
        []
      ),
      nat.(
        "poly",
        "def main() -> Maybe<&2, List_k<Nat>>:\n  useOptSomeNilInLam()",
        "useOptSomeNilInLam",
        []
      ),
      nat.("poly", "def main() -> List_k<Nat>:\n  applyNil(Nat)", "applyNil", []),
      nat.("poly", "def main() -> List_k<Nat>:\n  letLamNil(Nat)", "letLamNil", []),
      nat.("poly", "def main() -> List_k<Nat>:\n  useCtorLamNil()", "useCtorLamNil", []),
      nat.("poly", "def main() -> List_k<Nat>:\n  useMatchLamNil()", "useMatchLamNil", []),
      nat.(
        "poly",
        "def main() -> List_k<Nat>:\n  useMatchInsideLamNil()",
        "useMatchInsideLamNil",
        []
      ),
      nat.(
        "poly",
        "def main() -> Nat:\n  letpMatchNilUnused((Nat & Nat), Nat)",
        "letpMatchNilUnused",
        []
      ),
      nat.(
        "poly",
        "def main() -> List_k<Nat>:\n  letpMatchNilCall((Nat & Nat), Nat, 0n)",
        "letpMatchNilCall",
        [{:nat, 0}]
      ),
      nat.(
        "poly",
        "def main() -> List_k<Nat>:\n  letpMatchNilCall((Nat & Nat), Nat, 2n)",
        "letpMatchNilCall",
        [{:nat, 2}]
      ),
      nat.(
        "poly",
        "def main() -> Or_k<Nat, Bool_k>:\n  letpMatchOrCall(Nat, Bool_k, 4n, Bool_k_true_k{}, 0n)",
        "letpMatchOrCall",
        [{:nat, 4}, {:con, "Bool", "true", []}, {:nat, 0}]
      ),
      nat.(
        "poly",
        "def main() -> Or_k<Nat, Bool_k>:\n  letpMatchOrCall(Nat, Bool_k, 4n, Bool_k_true_k{}, 1n)",
        "letpMatchOrCall",
        [{:nat, 4}, {:con, "Bool", "true", []}, {:nat, 1}]
      ),
      nat.(
        "poly",
        "def main() -> Nat:\n  letpMatchDirectNil((Nat & Nat), Nat)",
        "letpMatchDirectNil",
        []
      ),
      nat.(
        "poly",
        "def main() -> Nat:\n  fstMatchLamNil((Nat & Nat), Nat)",
        "fstMatchLamNil",
        []
      ),
      nat.(
        "poly",
        "def main() -> List_k<Nat>:\n  letpWboolLamNil(Nat, True{})",
        "letpWboolLamNil",
        [true]
      ),
      nat.(
        "poly",
        "def main() -> List_k<Nat>:\n  letpWboolLamNil(Nat, False{})",
        "letpWboolLamNil",
        [false]
      ),
      nat.(
        "poly",
        "def main() -> List_k<Nat>:\n  letpDataLamNil(Nat, List_k_nil{})",
        "letpDataLamNil",
        [{:con, "List", "nil", []}]
      ),
      nat.(
        "poly",
        "def main() -> List_k<Nat>:\n  letpDataLamNil(Nat, List_k_cons{5n, List_k_nil{}})",
        "letpDataLamNil",
        [{:con, "List", "cons", [{:nat, 5}, {:con, "List", "nil", []}]}]
      ),
      nat.(
        "poly",
        "def main() -> Nat:\n  letpNestedMatchLamNil((Nat & Nat), Nat)",
        "letpNestedMatchLamNil",
        []
      ),
      nat.(
        "poly",
        "def main() -> Nat:\n  letpLetMatchLamNil((Nat & Nat), Nat)",
        "letpLetMatchLamNil",
        []
      ),
      nat.(
        "poly",
        "def main() -> Nat:\n  letpOfLetpMatch((Nat & Nat), Nat, (0n, 7n))",
        "letpOfLetpMatch",
        [{:pair, {:nat, 0}, {:nat, 7}}]
      ),
      nat.(
        "poly",
        "def main() -> Nat:\n  letpOfLetpMatch((Nat & Nat), Nat, (2n, 7n))",
        "letpOfLetpMatch",
        [{:pair, {:nat, 2}, {:nat, 7}}]
      ),
      nat.(
        "poly",
        "def main() -> Nat:\n  letpMatchThenMatch(Nat, 0n)",
        "letpMatchThenMatch",
        [{:nat, 0}]
      ),
      nat.(
        "poly",
        "def main() -> Nat:\n  letpMatchThenMatch(Nat, 3n)",
        "letpMatchThenMatch",
        [{:nat, 3}]
      ),
      nat.(
        "poly",
        "def main() -> Nat:\n  letpMatchPolyArgLam((Nat & Nat), Nat)",
        "letpMatchPolyArgLam",
        []
      ),
      nat.(
        "poly",
        "def main() -> Nat:\n  letpShadowOuter(Nat, 10n)",
        "letpShadowOuter",
        [{:nat, 10}]
      ),
      nat.(
        "poly",
        "def main() -> Nat:\n  letpMixedArms(Nat, 0n)",
        "letpMixedArms",
        [{:nat, 0}]
      ),
      nat.(
        "poly",
        "def main() -> Nat:\n  letpMixedArms(Nat, 1n)",
        "letpMixedArms",
        [{:nat, 1}]
      )
    ]

    for {stem, main, name, args} <- rows do
      got = run_main!(dir, stem, books[stem], main)
      expected = show!(ev!(funs[stem], name, args))
      assert got == expected, "#{stem} #{name}: bend #{inspect(got)} eval #{inspect(expected)}"
    end
  end

  test "floated matches agree with the evaluator" do
    dir = fresh!()
    path = Path.join(dir, "capture.muro")
    File.write!(path, capture_src())
    src = emit!(path)
    funs = open!(path)

    rows = [
      {"demo", "def main() -> Nat:\n  demo(5n, 1n)", "demo", [{:nat, 5}, {:nat, 1}]},
      {"pairL", "def main() -> (Nat & Nat):\n  pairL(5n, 1n)", "pairL", [{:nat, 5}, {:nat, 1}]},
      {"pairR", "def main() -> (Nat & Nat):\n  pairR(5n, 1n)", "pairR", [{:nat, 5}, {:nat, 1}]},
      {"letv", "def main() -> Nat:\n  letv(5n, 1n)", "letv", [{:nat, 5}, {:nat, 1}]},
      {"aliased", "def main() -> Nat:\n  aliased(5n, 1n)", "aliased", [{:nat, 5}, {:nat, 1}]},
      {"nest", "def main() -> Nat:\n  nest(5n, 1n)", "nest", [{:nat, 5}, {:nat, 1}]},
      {"shadowed", "def main() -> Nat:\n  shadowed(5n, 1n)", "shadowed", [{:nat, 5}, {:nat, 1}]},
      {"later", "def main() -> Nat:\n  later(5n, 1n)", "later", [{:nat, 5}, {:nat, 1}]}
    ]

    for {stem, main, name, args} <- rows do
      got = run_main!(dir, stem, src, main)
      expected = show!(ev!(funs, name, args))
      assert got == expected, "#{name}: bend #{inspect(got)} eval #{inspect(expected)}"
    end
  end

  defp scan! do
    "examples/**/*.muro"
    |> Path.wildcard()
    |> Enum.sort()
    |> Map.new(fn path ->
      {path, render(path)}
    end)
  end

  defp render(path) do
    case Muro.Load.file(path) do
      {:ok, book} -> Muro.Emit.Bend.render(book, path)
      {:error, msg} -> {:error, msg}
    end
  end

  defp emit!(path) do
    {:ok, src} = render(path)
    src
  end

  defp emit_text!(dir, name, text) do
    path = Path.join(dir, name)
    File.write!(path, text)
    emit!(path)
  end

  defp render_text(dir, name, text) do
    path = Path.join(dir, name)
    File.write!(path, text)
    render(path)
  end

  # A checker diagnostic names a file position. A bend or c refusal does not.
  defp checker_diagnostic?(msg) do
    not String.starts_with?(msg, "bend:") and not String.starts_with?(msg, "c:") and
      msg =~ ~r/:\d+:\d+:/
  end

  defp open!(path) do
    {:ok, book} = Muro.Load.file(path)
    book = Muro.Prelude.for_emit(book)
    {:ok, funs} = Muro.IR.elaborate(book, closures: true)
    Enum.map(funs, &Muro.IR.normalize_fun/1)
  end

  defp ev!(funs, name, args) do
    case Muro.IR.Eval.call(funs, name, args) do
      {:ok, value} -> value
      {:error, reason} -> flunk("eval #{name} #{inspect(args)}: #{inspect(reason)}")
    end
  end

  defp check_only!(dir, path, src) do
    file = Path.join(dir, slug(path) <> ".bend")
    File.write!(file, src)

    {out, code} =
      System.cmd(bend_bin!(), [Path.basename(file), "--check-only"],
        cd: dir,
        stderr_to_stdout: true
      )

    assert code == 0, "#{path}\n#{out}"
    assert out =~ "ALL PROOFS CHECK", path
    refute out =~ "SOME PROOFS FAIL", path
  end

  defp run_main!(dir, stem, src, main) do
    file = Path.join(dir, stem <> "_main.bend")
    File.write!(file, src <> "\n" <> main <> "\n")
    {out, code} = System.cmd(bend_bin!(), [Path.basename(file)], cd: dir, stderr_to_stdout: true)
    assert code == 0, "#{stem}\n#{main}\n#{out}"

    out
    |> String.replace(~r/(?:^|\n)bend [0-9.]+ is available: run bend update\s*\z/, "")
    |> String.trim()
  end

  defp slug(path) do
    path
    |> Path.rootname()
    |> String.replace(~r/[^A-Za-z0-9_]/, "_")
  end

  defp show!(value) do
    case show(value) do
      {:ok, text} -> text
      :error -> flunk("no bend print for #{inspect(value)}")
    end
  end

  defp show({:nat, n}) when is_integer(n) and n >= 0, do: {:ok, "#{n}n"}
  defp show(true), do: {:ok, "True{}"}
  defp show(false), do: {:ok, "False{}"}
  defp show(:tt), do: {:ok, "Unit{}"}
  defp show(:none), do: {:ok, "None{}"}
  defp show({:word, :u32, n}) when is_integer(n), do: {:ok, Integer.to_string(n)}
  defp show({:str, bin}) when is_binary(bin), do: {:ok, bend_string(bin)}

  defp show({:some, v}) do
    case show(v) do
      {:ok, inner} -> {:ok, "Some{#{inner}}"}
      :error -> :error
    end
  end

  defp show({:pair, a, b}) do
    with {:ok, ea} <- show(a), {:ok, eb} <- show(b), do: {:ok, "(#{ea}, #{eb})"}
  end

  defp show({:con, "Bool", "true", []}), do: {:ok, "Bool_k_true_k{}"}
  defp show({:con, "Bool", "false", []}), do: {:ok, "Bool_k_false_k{}"}
  defp show({:con, "Maybe", "nothing", []}), do: {:ok, "Maybe_k_nothing{}"}

  defp show({:con, "Maybe", "just", [v]}) do
    with {:ok, ev} <- show(v), do: {:ok, "Maybe_k_just{#{ev}}"}
  end

  defp show({:con, "List", "nil", []}), do: {:ok, "List_k_nil{}"}

  defp show({:con, "List", "cons", [h, t]}) do
    with {:ok, eh} <- show(h), {:ok, et} <- show(t), do: {:ok, "List_k_cons{#{eh}, #{et}}"}
  end

  defp show({:con, "Or", "yes", [v]}) do
    with {:ok, ev} <- show(v), do: {:ok, "Or_k_yes{#{ev}}"}
  end

  defp show({:con, "Or", "no", [v]}) do
    with {:ok, ev} <- show(v), do: {:ok, "Or_k_no{#{ev}}"}
  end

  defp show(_), do: :error

  # Bend prints a string in quotes. A null is `\0`. The other escapes match
  # the characters bend printed for the books in this file.
  defp bend_string(bin) do
    body =
      for <<cp::utf8 <- bin>>, into: "" do
        cond do
          cp == ?" -> "\\\""
          cp == ?\\ -> "\\\\"
          cp == ?\n -> "\\n"
          cp == ?\r -> "\\r"
          cp == ?\t -> "\\t"
          cp == 0 -> "\\0"
          true -> <<cp::utf8>>
        end
      end

    "\"" <> body <> "\""
  end

  defp bend_bin! do
    case System.find_executable("bend") do
      bin when is_binary(bin) ->
        bin

      _ ->
        if File.regular?(@bend_home),
          do: @bend_home,
          else: raise("bend was not found on PATH")
    end
  end

  defp fresh! do
    dir = Path.join(System.tmp_dir!(), "muro-bend-live-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    dir
  end

  defp words_src do
    """
    def add : run Π (a : U32) → Π (b : U32) → U32 :=
      λ (a : U32) → λ (b : U32) → addi a b

    def over : run Π (a : U32) → Π (b : U32) → Opt U32 :=
      λ (a : U32) → λ (b : U32) → addc a b

    def quo : run Π (a : U32) → Π (b : U32) → Opt U32 :=
      λ (a : U32) → λ (b : U32) → divi a b

    def rest : run Π (a : U32) → Π (b : U32) → Opt U32 :=
      λ (a : U32) → λ (b : U32) → remi a b

    def five : run U32 :=
      add (toU32 2) (toU32 3)

    def shifted : run U32 :=
      shli (toU32 1) 2

    def far : run U32 :=
      shli (toU32 1) 40
    """
  end

  defp nat_src(n) do
    """
    def big : run Nat :=
      #{n}
    """
  end

  defp nat_suc_src do
    """
    def big : run Nat :=
      suc 4294967295
    """
  end

  defp peel_src do
    """
    def peel : run Π (n : Nat) → Nat :=
      λ (n : Nat) →
        match (pred n) motive (λ _ → Nat)
          | 0 => 0
          | suc p => p
    """
  end

  defp left_src do
    """
    def swap : run Π (p : Nat × Nat) → Nat × Nat :=
      λ (p : Nat × Nat) → let (a, b) = p in (b, a)

    def left : run Π (p : Nat × Nat) → Nat :=
      λ (p : Nat × Nat) → let (x, y) = swap p in x
    """
  end

  defp reorder_src do
    """
    def add : run Π (acc : Nat) → Π (n : Nat) → Nat :=
      λ (acc : Nat) → λ (n : Nat) →
        match n motive (λ _ → Nat)
          | 0 => acc
          | suc p => add (suc acc) p

    def six : run Nat :=
      add 1 5
    """
  end

  defp poly_src do
    """
    import "std:list.muro"

    def keep : run Π (-A : Type) → Π (x : A) → A :=
      λ (-A : Type) → λ (x : A) → x

    def revAcc : run Π (-A : Type) → Π (xs : List A) → Π (acc : List A) → List A :=
      λ (-A : Type) → λ (xs : List A) → λ (acc : List A) →
        match xs motive (λ _ → List A)
          | nil => acc
          | cons z zs => revAcc A zs (cons z acc)

    def revAccReorder : run Π (-A : Type) → Π (acc : List A) → Π (xs : List A) → List A :=
      λ (-A : Type) → λ (acc : List A) → λ (xs : List A) →
        match xs motive (λ _ → List A)
          | nil => acc
          | cons z zs => revAccReorder A (cons z acc) zs

    def rev : run Π (-A : Type) → Π (xs : List A) → List A :=
      λ (-A : Type) → λ (xs : List A) → revAcc A xs nil

    def append : run Π (-A : Type) → Π (xs : List A) → Π (ys : List A) → List A :=
      λ (-A : Type) → λ (xs : List A) → λ (ys : List A) →
        match xs motive (λ _ → List A)
          | nil => ys
          | cons z zs => cons z (append A zs ys)

    def swap : run Π (-A : Type) → Π (-B : Type) → Π (p : A × B) → (B × A) :=
      λ (-A : Type) → λ (-B : Type) → λ (p : A × B) →
        let (a, b) = p in (b, a)

    def firstComputed : run Π (-A : Type) → Π (-B : Type) → Π (p : A × B) → A :=
      λ (-A : Type) → λ (-B : Type) → λ (p : A × B) →
        let (a, b) = swap B A (swap A B p) in a

    def apply1 : run Π (-A : Type) → Π (-B : Type) → Π (f : A → B) → Π (x : A) → B :=
      λ (-A : Type) → λ (-B : Type) → λ (f : A → B) → λ (x : A) → f x

    def keepOver : run Nat :=
      keep (Nat → Nat) (λ (n : Nat) → suc n) 4

    def keepPartial : run Nat :=
      apply1 Nat Nat (keep Nat) 7

    def keepPair : run (Nat × List Nat) :=
      keep (Nat × List Nat) (length Nat ones2, keep (List Nat) ones2)

    def unwrapNat : run Π (m : Maybe Nat) → Nat :=
      λ (m : Maybe Nat) →
        match (fromMaybe Nat 0 m) motive (λ _ → Nat)
          | 0 => 1
          | suc p => p

    def mkConst : run Π (-A : Type) → Π (-B : Type) → Π (x : A) → (Nat × (B → A)) :=
      λ (-A : Type) → λ (-B : Type) → λ (x : A) → (0, λ (y : B) → x)

    def useConst : run Nat :=
      let (_, f) = mkConst Nat Bool 6 in f true

    data FnBox (A : Type) : Type where
      mkFn : (Nat → A) → FnBox A

    def emptyB : run Π (-B : Type) → List B :=
      λ (-B : Type) → nil

    def nothingB : run Π (-B : Type) → Maybe B :=
      λ (-B : Type) → nothing

    def nilInLamB : run Π (-B : Type) → (Nat × (Nat → List B)) :=
      λ (-B : Type) → (0, λ (_ : Nat) → nil)

    def useNilInLamB : run List Nat :=
      let (_, f) = nilInLamB Nat in f 0

    def nothingInLamB : run Π (-B : Type) → (Nat × (Nat → Maybe B)) :=
      λ (-B : Type) → (0, λ (_ : Nat) → nothing)

    def useNothingInLamB : run Maybe Nat :=
      let (_, f) = nothingInLamB Nat in f 0

    def nilInLamAB : run Π (-A : Type) → Π (-B : Type) → (Nat × (A → List B)) :=
      λ (-A : Type) → λ (-B : Type) → (0, λ (_ : A) → nil)

    def useNilInLamAB : run List Nat :=
      let (_, f) = nilInLamAB (Nat × Nat) Nat in f (1, 2)

    def orInLam : run Π (-A : Type) → Π (-B : Type) → Π (x : A) → (Nat × (Nat → Or A B)) :=
      λ (-A : Type) → λ (-B : Type) → λ (x : A) → (0, λ (_ : Nat) → yes x)

    def useOrInLam : run Or Nat Bool :=
      let (_, f) = orInLam Nat Bool 3 in f 0

    def nestedNilInLam : run Π (-B : Type) → (Nat × (Nat → List (List B))) :=
      λ (-B : Type) → (0, λ (_ : Nat) → cons nil nil)

    def useNestedNilInLam : run List (List Nat) :=
      let (_, f) = nestedNilInLam Nat in f 0

    def optNoneInLam : run Π (-A : Type) → (Nat × (A → Opt (List Nat))) :=
      λ (-A : Type) → (0, λ (_ : A) → wnone)

    def useOptNoneInLam : run Opt (List Nat) :=
      let (_, f) = optNoneInLam (Nat × Nat) in f (1, 2)

    def optSomeNilInLam : run Π (-A : Type) → (Nat × (A → Opt (List Nat))) :=
      λ (-A : Type) → (0, λ (_ : A) → wsome nil)

    def useOptSomeNilInLam : run Opt (List Nat) :=
      let (_, f) = optSomeNilInLam (Nat × Nat) in f (1, 2)

    def applyNil : run Π (-B : Type) → List B :=
      λ (-B : Type) → apply1 Nat (List B) (λ (_ : Nat) → nil) 0

    def localAppNil : run Π (-B : Type) → Π (h : (Nat → List B) → Nat) → Nat :=
      λ (-B : Type) → λ (h : (Nat → List B) → Nat) → h (λ (_ : Nat) → nil)

    def letLamNil : run Π (-B : Type) → List B :=
      λ (-B : Type) → (λ (k : Nat → List B) → k 0) (λ (_ : Nat) → nil)

    def ctorLamNil : run Π (-B : Type) → FnBox (List B) :=
      λ (-B : Type) → mkFn (λ (_ : Nat) → nil)

    def useCtorLamNil : run List Nat :=
      match (ctorLamNil Nat) motive (λ _ → List Nat)
        | mkFn f => f 0

    def matchLamNil : run Π (-B : Type) → Π (n : Nat) → (Nat × (Nat → List B)) :=
      λ (-B : Type) → λ (n : Nat) →
        match n motive (λ _ → Nat × (Nat → List B))
          | 0 => (0, λ (_ : Nat) → nil)
          | suc _ => (1, λ (_ : Nat) → nil)

    def useMatchLamNil : run List Nat :=
      let (_, f) = matchLamNil Nat 1 in f 0

    def matchInsideLamNil : run Π (-B : Type) → (Nat × (Nat → List B)) :=
      λ (-B : Type) →
        (0, λ (n : Nat) →
          match n motive (λ _ → List B)
            | 0 => nil
            | suc _ => nil)

    def useMatchInsideLamNil : run List Nat :=
      let (_, f) = matchInsideLamNil Nat in f 1

    def letpMatchNilUnused : run Π (-A : Type) → Π (-B : Type) → Nat :=
      λ (-A : Type) → λ (-B : Type) →
        let (a, f) =
          (match 0 motive (λ _ → Nat × (Nat → List B))
            | 0 => (0, λ (_ : Nat) → nil)
            | suc _ => (1, λ (_ : Nat) → nil))
        in a

    def letpMatchNilCall : run Π (-A : Type) → Π (-B : Type) → Π (n : Nat) → List B :=
      λ (-A : Type) → λ (-B : Type) → λ (n : Nat) →
        let (a, f) =
          (match (pred n) motive (λ _ → Nat × (Nat → List B))
            | 0 => (0, λ (_ : Nat) → nil)
            | suc _ => (1, λ (_ : Nat) → nil))
        in f a

    def letpMatchOrCall : run Π (-A : Type) → Π (-B : Type) → Π (x : A) → Π (y : B) → Π (n : Nat) → Or A B :=
      λ (-A : Type) → λ (-B : Type) → λ (x : A) → λ (y : B) → λ (n : Nat) →
        let (a, f) =
          (match n motive (λ _ → Nat × (Nat → Or A B))
            | 0 => (0, λ (_ : Nat) → yes x)
            | suc _ => (1, λ (_ : Nat) → no y))
        in f a

    def letpMatchDirectNil : run Π (-A : Type) → Π (-B : Type) → Nat :=
      λ (-A : Type) → λ (-B : Type) →
        let (a, xs) =
          (match 0 motive (λ _ → Nat × List B)
            | 0 => (0, nil)
            | suc _ => (1, nil))
        in a

    def fstMatchLamNil : run Π (-A : Type) → Π (-B : Type) → Nat :=
      λ (-A : Type) → λ (-B : Type) →
        fst
          (match 0 motive (λ _ → Nat × (Nat → List B))
            | 0 => (0, λ (_ : Nat) → nil)
            | suc _ => (1, λ (_ : Nat) → nil))

    def letpWboolLamNil : run Π (-B : Type) → Π (b : WBool) → List B :=
      λ (-B : Type) → λ (b : WBool) →
        let (a, f) =
          (match b motive (λ _ → Nat × (Nat → List B))
            | wtrue => (0, λ (_ : Nat) → nil)
            | wfalse => (1, λ (_ : Nat) → nil))
        in f a

    def letpDataLamNil : run Π (-B : Type) → Π (xs : List B) → List B :=
      λ (-B : Type) → λ (xs : List B) →
        let (a, f) =
          (match xs motive (λ _ → Nat × (Nat → List B))
            | nil => (0, λ (_ : Nat) → nil)
            | cons a rest => (1, λ (_ : Nat) → cons a rest))
        in f a

    def letpNestedMatchLamNil : run Π (-A : Type) → Π (-B : Type) → Nat :=
      λ (-A : Type) → λ (-B : Type) →
        let (a, p) =
          (match 0 motive (λ _ → Nat × (Nat × (Nat → List B)))
            | 0 => (0, (1, λ (_ : Nat) → nil))
            | suc _ => (2, (3, λ (_ : Nat) → nil)))
        in
          let (b, f) = p in plus a b

    def letpLetMatchLamNil : run Π (-A : Type) → Π (-B : Type) → Nat :=
      λ (-A : Type) → λ (-B : Type) →
        let (a, f) =
          ((λ (x : Nat) →
            match x motive (λ _ → Nat × (Nat → List B))
              | 0 => (0, λ (_ : Nat) → nil)
              | suc _ => (1, λ (_ : Nat) → nil)) (pred 1))
        in a

    def letpOfLetpMatch : run Π (-A : Type) → Π (-B : Type) → Π (p : Nat × Nat) → Nat :=
      λ (-A : Type) → λ (-B : Type) → λ (p : Nat × Nat) →
        let (a, f) =
          (let (x, y) = p in
            match x motive (λ _ → Nat × (Nat → List B))
              | 0 => (y, λ (_ : Nat) → nil)
              | suc _ => (1, λ (_ : Nat) → nil))
        in a

    def letpMatchThenMatch : run Π (-B : Type) → Π (n : Nat) → Nat :=
      λ (-B : Type) → λ (n : Nat) →
        let (a, f) =
          (match n motive (λ _ → Nat × (Nat → List B))
            | 0 => (0, λ (_ : Nat) → nil)
            | suc p => (suc p, λ (_ : Nat) → nil))
        in
          match a motive (λ _ → Nat)
            | 0 => 0
            | suc q => q

    def letpMatchPolyArgLam : run Π (-A : Type) → Π (-B : Type) → Nat :=
      λ (-A : Type) → λ (-B : Type) →
        let (a, f) =
          (match 0 motive (λ _ → Nat × (A → List B))
            | 0 => (0, λ (_ : A) → nil)
            | suc _ => (1, λ (_ : A) → nil))
        in a

    def letpShadowOuter : run Π (-B : Type) → Π (x : Nat) → Nat :=
      λ (-B : Type) → λ (x : Nat) →
        let (x, y) =
          (match 0 motive (λ _ → Nat × (Nat × (Nat → List B)))
            | 0 => (1, (x, λ (_ : Nat) → nil))
            | suc _ => (2, (x, λ (_ : Nat) → nil)))
        in
          let (z, f) = y in plus x z

    def letpMixedArms : run Π (-B : Type) → Π (n : Nat) → Nat :=
      λ (-B : Type) → λ (n : Nat) →
        let (a, f) =
          (match n motive (λ _ → Nat × (Nat → List B))
            | 0 => keep (Nat × (Nat → List B)) (0, λ (_ : Nat) → nil)
            | suc _ => (1, λ (_ : Nat) → nil))
        in a
    """
  end

  defp capture_src do
    """
    def demo : run Π (y : Nat) → Π (n : Nat) → Nat :=
      λ (y : Nat) → λ (n : Nat) →
        plus (match n motive (λ _ → Nat) | 0 => 0 | suc y => 0) y

    def pairL : run Π (y : Nat) → Π (n : Nat) → Nat × Nat :=
      λ (y : Nat) → λ (n : Nat) →
        (match n motive (λ _ → Nat) | 0 => 0 | suc y => 0, y)

    def pairR : run Π (y : Nat) → Π (n : Nat) → Nat × Nat :=
      λ (y : Nat) → λ (n : Nat) →
        (y, match n motive (λ _ → Nat) | 0 => 0 | suc y => 0)

    def letv : run Π (y : Nat) → Π (n : Nat) → Nat :=
      λ (y : Nat) → λ (n : Nat) →
        (λ (z : Nat) →
          match n motive (λ _ → Nat)
            | 0 => z
            | suc y => z) (suc y)

    def aliased : run Π (y : Nat) → Π (n : Nat) → Nat :=
      λ (y : Nat) → λ (n : Nat) →
        (λ (z : Nat) →
          match n motive (λ _ → Nat)
            | 0 => z
            | suc y => z) y

    def nest : run Π (y : Nat) → Π (n : Nat) → Nat :=
      λ (y : Nat) → λ (n : Nat) →
        match (match n motive (λ _ → Nat) | 0 => 0 | suc y => 0) motive (λ _ → Nat)
          | 0 => y
          | suc k => y

    def shadowed : run Π (z : Nat) → Π (n : Nat) → Nat :=
      λ (z : Nat) → λ (n : Nat) →
        (λ (y : Nat) →
          match n motive (λ _ → Nat)
            | 0 => y
            | suc y => y) (suc z)

    def later : run Π (y : Nat) → Π (n : Nat) → Nat :=
      λ (y : Nat) → λ (n : Nat) →
        match n motive (λ _ → Nat)
          | 0 => (λ (y : Nat) → y) (suc 0)
          | suc k => y
    """
  end
end
