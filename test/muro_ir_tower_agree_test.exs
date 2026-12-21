defmodule Muro.IRTowerAgreeTest do
  use ExUnit.Case, async: true

  alias Muro.IR
  alias Muro.IR.{Anf, Check, Eval, Share}

  @ir_check_agda Path.expand("../agda/Muro/IR/Check.agda", __DIR__)
  @tower_ir_check_agda Path.expand("../agda/Muro/Tower/IR/Check.agda", __DIR__)
  @tower_ir_share_agda Path.expand("../agda/Muro/Tower/IR/Share.agda", __DIR__)

  @agree_tags [
    "linear-ok",
    "linear-unused",
    "linear-twice",
    "affine-unused",
    "affine-twice",
    "reuse-twice",
    "abort-dead-arm",
    "abort-after-dup",
    "erased-let-ok",
    "erased-let-used",
    "erased-let-nonze",
    "pred-reuse",
    "pred-affine",
    "reuse-data-ok",
    "reuse-nondata-bad",
    "wrd-none-opt-ok",
    "wrd-none-nat-bad",
    "dup-linear-arm-binders",
    "stream-order-abort",
    "erased-ret-bad",
    "wrd-erased-bool-bad",
    "wrd-erased-opt-bad",
    "wrd-erased-pair-bad",
    "wrd-erased-su-bad"
  ]

  test "Agda Muro.IR.Check markers match Elixir Muro.IR.Check verdicts" do
    agda = File.read!(@ir_check_agda)

    found_tags =
      Regex.scan(~r/-- agree-ir-check:([a-z0-9-]+)/, agda)
      |> Enum.map(fn [_, tag] -> tag end)

    assert found_tags == @agree_tags

    for tag <- @agree_tags do
      assert agda =~ "-- agree-ir-check:#{tag}",
             "missing `-- agree-ir-check:#{tag}` in agda/Muro/IR/Check.agda"
    end

    book = pick_book()

    # linear-ok / linear-unused / linear-twice
    assert :ok = Check.check([fun("go", [{"n", :nat, :linear}], :nat, {:var, "n"})])
    assert {:error, _} = Check.check([fun("drop", [{"n", :nat, :linear}], :nat, :ze)])

    assert {:error, _} =
             Check.check([
               fun(
                 "dup",
                 [{"n", :nat, :linear}],
                 {:pair, :nat, :nat},
                 {:pair, {:var, "n"}, {:var, "n"}}
               )
             ])

    # affine-unused / affine-twice / reuse-twice
    assert :ok = Check.check([fun("drop", [{"n", :nat, :affine}], :nat, :ze)])

    assert {:error, _} =
             Check.check([
               fun(
                 "dup",
                 [{"n", :nat, :affine}],
                 {:pair, :nat, :nat},
                 {:pair, {:var, "n"}, {:var, "n"}}
               )
             ])

    assert :ok =
             Check.check([
               fun(
                 "dup",
                 [{"n", :nat, :reuse}],
                 {:pair, :nat, :nat},
                 {:pair, {:var, "n"}, {:var, "n"}}
               )
             ])

    # abort-dead-arm / abort-after-dup
    assert :ok =
             Check.check(
               [
                 fun(
                   "go",
                   [{"n", :nat, :linear}],
                   :nat,
                   {:match, {:con, "Pick", "yes", []},
                    [{:arm, "yes", [], {:var, "n"}}, {:arm, "no", [], :abort}]}
                 )
               ],
               book: book
             )

    assert {:error, dup_dead_errors} =
             Check.check(
               [
                 fun(
                   "go",
                   [{"n", :nat, :linear}],
                   :nat,
                   {:match, {:con, "Pick", "yes", []},
                    [
                      {:arm, "yes", [], {:var, "n"}},
                      {:arm, "no", [],
                       {:let, "p", {:pair, :nat, :nat}, :affine,
                        {:pair, {:var, "n"}, {:var, "n"}}, :abort}}
                    ]}
                 )
               ],
               book: book
             )

    assert Enum.any?(dup_dead_errors, &(&1 =~ "linear binder n used 2"))

    # erased-let-ok / erased-let-used / erased-let-nonze
    assert :ok =
             Check.check([
               fun(
                 "go",
                 [{"n", :nat, :affine}],
                 :nat,
                 {:let, "e", :erased, :affine, :ze, {:var, "n"}}
               )
             ])

    assert {:error, _} =
             Check.check([fun("go", [], :nat, {:let, "e", :erased, :affine, :ze, {:var, "e"}})])

    assert {:error, _} =
             Check.check([fun("go", [], :nat, {:let, "e", :erased, :affine, {:su, :ze}, :ze})])

    # pred-reuse / pred-affine
    nat_arms = [
      {:arm, "zero", [], {:pair, :ze, :ze}},
      {:arm, "suc", ["m"], {:pair, {:var, "m"}, {:var, "m"}}}
    ]

    assert :ok =
             Check.check(
               [
                 fun(
                   "go",
                   [{"n", :nat, :reuse}],
                   {:pair, :nat, :nat},
                   {:match, {:var, "n"}, nat_arms}
                 )
               ],
               book: book
             )

    assert {:error, _} =
             Check.check(
               [
                 fun(
                   "go",
                   [{"n", :nat, :affine}],
                   {:pair, :nat, :nat},
                   {:match, {:var, "n"}, nat_arms}
                 )
               ],
               book: book
             )

    # reuse-data-ok / reuse-nondata-bad
    assert :ok =
             Check.check([
               fun(
                 "go",
                 [{"x", :nat, :affine}],
                 {:pair, :nat, :nat},
                 {:let, "y", :nat, :reuse, {:var, "x"}, {:pair, {:var, "y"}, {:var, "y"}}}
               )
             ])

    assert {:error, _} =
             Check.check([
               fun(
                 "go",
                 [{"s", {:stream, :nat}, :linear}],
                 {:stream, :nat},
                 {:let, "t", {:stream, :nat}, :reuse, {:var, "s"}, {:var, "t"}}
               )
             ])

    # wrd-none-opt-ok / wrd-none-nat-bad
    assert :ok = Check.check([fun("n64", [], {:opt, :u64}, {:wrd, :u8, :none, []})])
    assert {:error, _} = Check.check([fun("bad", [], :nat, {:wrd, :u8, :none, []})])

    # dup-linear-arm-binders
    assert {:error, errors} =
             Check.check(
               [
                 fun(
                   "go",
                   [{"p", {:data, "Pair1"}, :affine}],
                   :nat,
                   {:match, {:var, "p"}, [{:arm, "mk", ["x", "x"], {:var, "x"}}]}
                 )
               ],
               book: book
             )

    assert Enum.any?(errors, &(&1 =~ "linear binder x used 0"))

    # stream-order-abort
    step0 =
      fun(
        "step0",
        [{"c", {:pair, :nat, :nat}, :reuse}, {"s", :nat, :affine}],
        {:pair, :nat, :nat},
        {:pair, :ze, :ze},
        false
      )

    stream_bad =
      fun(
        "go",
        [{"x", :nat, :linear}],
        {:stream, :nat},
        {:stream, :abort, [{"c", {:pair, {:var, "x"}, {:var, "x"}}}], "step0"}
      )

    assert {:error, errors} = Check.check([step0, stream_bad])
    assert Enum.any?(errors, &(&1 =~ "linear binder x used 2"))

    # erased-ret-bad
    assert {:error, errors} = Check.check([fun("bad", [], :erased, :abort)])
    assert Enum.any?(errors, &(&1 =~ "bad: return has erased layout"))

    # wrd-erased-bool-bad / wrd-erased-opt-bad / wrd-erased-pair-bad / wrd-erased-su-bad
    f1 = fun("f1", [], :wbool, {:wrd, :erased, true, []})
    assert {:error, e1} = Check.check([f1])
    assert Enum.any?(e1, &(&1 =~ "f1: word operation has erased layout"))

    f2 = fun("f2", [], {:opt, :opaque}, {:wrd, {:opt, :erased}, :none, []})
    assert {:error, e2} = Check.check([f2])
    assert Enum.any?(e2, &(&1 =~ "f2: word operation has erased layout"))

    f3 = fun("f3", [], :opaque, {:wrd, {:pair, :erased, :nat}, :add, []})
    assert {:error, e3} = Check.check([f3])
    assert Enum.any?(e3, &(&1 =~ "f3: word operation has erased layout"))

    f4 = fun("f4", [], :nat, {:su, {:wrd, :erased, :add, [{:wrd, :u64, {:lit, :u64, 1}, []}]}})
    assert {:error, e4} = Check.check([f4])
    assert Enum.any?(e4, &(&1 =~ "f4: word operation has erased layout"))
    assert {:error, _} = Check.check(Anf.funs([f4]))
  end

  test "structural layout_agree accepts nested :opaque/:unknown wildcards including empty-match ANF" do
    assert :ok =
             Check.check(
               [
                 fun("p", [], {:pair, :nat, :nat}, {:pair, :abort, :ze}),
                 fun(
                   "s",
                   [],
                   {:stream, :nat},
                   {:let, "x", {:stream, :opaque}, :affine, :abort, {:var, "x"}}
                 ),
                 fun(
                   "h",
                   [],
                   {:fn, :nat, :nat},
                   {:lam, "n", :opaque, :affine, :ze}
                 )
               ],
               closures: true
             )

    assert {:error, errors} =
             Check.check([
               fun("bad_pair", [], {:pair, :nat, :u64}, {:pair, :abort, :ze})
             ])

    assert Enum.any?(errors, &(&1 =~ "expected {:pair, :nat, :u64}"))

    {:ok, book} =
      load_source("""
      def absurdPair : run Π (e : Empty) → Nat × Nat :=
        λ (e : Empty) →
          (matchEmpty e motive (λ _ → Nat), 0)
      """)

    assert {:ok, funs} = IR.elaborate(book)
    assert :ok = Check.check(funs, book: book)
    anf = Anf.funs(funs, book: book)
    assert Anf.anf?(anf)
    assert :ok = Check.check(anf, book: book)
  end

  test "stream checks and restricted_vars walk captures before seed" do
    step0 =
      fun(
        "step0",
        [{"c", :nat, :reuse}, {"s", :nat, :affine}],
        {:pair, :nat, :nat},
        {:pair, :ze, :ze},
        false
      )

    # An aborting capture makes the seed unreachable, matching Eval and Anf.
    cap_aborts =
      fun(
        "go",
        [{"x", :nat, :linear}],
        {:stream, {:pair, :nat, :nat}},
        {:stream, {:pair, {:var, "x"}, {:var, "x"}}, [{"c", :abort}], "step0"}
      )

    assert :ok = Check.check([step0, cap_aborts])

    env = %{"a" => %{grade: :affine, lay: :nat}, "b" => %{grade: :linear, lay: :nat}}
    tm = {:stream, {:var, "b"}, [{"c", {:var, "a"}}], "step0"}
    assert Check.restricted_vars(tm, env) == ["a", "b"]
  end

  test "duplicate arm binders check innermost-first: linear rejected, affine wildcards accepted" do
    book = pick_book() ++ affine_pair_book()

    dup_affine =
      fun(
        "ok_wild",
        [{"p", {:data, "PairA"}, :affine}],
        :nat,
        {:match, {:var, "p"}, [{:arm, "mk", ["_", "_"], :ze}]}
      )

    assert :ok = Check.check([dup_affine], book: book)

    dup_linear_used_twice =
      fun(
        "bad_lin",
        [{"p", {:data, "Pair1"}, :affine}],
        {:pair, :nat, :nat},
        {:match, {:var, "p"}, [{:arm, "mk", ["x", "x"], {:pair, {:var, "x"}, {:var, "x"}}}]}
      )

    assert {:error, errors} = Check.check([dup_linear_used_twice], book: book)
    assert Enum.any?(errors, &(&1 =~ "linear binder x used 2"))
    assert Enum.any?(errors, &(&1 =~ "linear binder x used 0"))
  end

  test "nested :erased inside compound layouts is rejected on parameters, returns, lets, wrds, lams, typed matches, and loops" do
    assert {:error, e_param} =
             Check.check([fun("f", [{"p", {:pair, :erased, :nat}, :affine}], :nat, :ze)])

    assert Enum.any?(e_param, &(&1 =~ "f: parameter p has erased layout"))

    assert {:error, e_ret} =
             Check.check([fun("g", [], {:opt, :erased}, {:wrd, :u8, :none, []})])

    assert Enum.any?(e_ret, &(&1 =~ "g: return has erased layout"))

    assert {:error, e_let} =
             Check.check([
               fun(
                 "h",
                 [],
                 :nat,
                 {:let, "x", {:pair, :erased, :nat}, :affine, :abort, :ze}
               )
             ])

    assert Enum.any?(e_let, &(&1 =~ "h: let x has erased layout"))

    assert {:error, e_wrd} =
             Check.check([
               fun("w", [], :opaque, {:wrd, {:pair, :erased, :nat}, :add, []})
             ])

    assert Enum.any?(e_wrd, &(&1 =~ "w: word operation has erased layout"))

    assert {:error, e_lam1} =
             Check.check(
               [fun("l1", [], {:fn, :opaque, :nat}, {:lam, "x", :erased, :affine, :ze})],
               closures: true
             )

    assert Enum.any?(e_lam1, &(&1 =~ "l1: λ x has erased layout"))

    assert {:error, e_lam2} =
             Check.check(
               [
                 fun(
                   "l2",
                   [],
                   {:fn, :opaque, :opaque},
                   {:lam, "x", {:pair, :erased, :nat}, :affine, {:var, "x"}}
                 )
               ],
               closures: true
             )

    assert Enum.any?(e_lam2, &(&1 =~ "l2: λ x has erased layout"))

    assert {:error, e_match1} =
             Check.check(
               [fun("m1", [], :nat, {:match, :abort, :erased, []})],
               closures: true
             )

    assert Enum.any?(e_match1, &(&1 =~ "m1: typed match has erased layout"))

    assert {:error, e_match2} =
             Check.check(
               [
                 fun(
                   "m2",
                   [],
                   :nat,
                   {:match, {:wrd, :u8, :none, []}, {:opt, :erased},
                    [{:arm, "wsome", ["x"], :ze}, {:arm, "wnone", [], :ze}]}
                 )
               ],
               closures: true
             )

    assert Enum.any?(e_match2, &(&1 =~ "m2: typed match has erased layout"))

    assert {:error, e_loop} =
             Check.check([
               fun(
                 "lp",
                 [{"s", :slice, :reuse}],
                 {:pair, :erased, :u64},
                 {:loop, [], {"b", :u8, :affine}, {"r", :slice, :reuse},
                  {"acc", {:pair, :erased, :u64}, :affine}, :abort, {:var, "s"}, :none,
                  {:var, "acc"}}
               )
             ])

    assert Enum.any?(e_loop, &(&1 =~ "lp: loop binder acc has erased layout"))
  end

  test "non-Data reuseG ANF counterexamples match Agda sharpness witnesses" do
    tower_check = File.read!(@tower_ir_check_agda)
    assert tower_check =~ "ex-anfTyped-floated-let-in-nondata-reuse"
    assert tower_check =~ "ex-anfTyped-floated-scrut-in-nondata-reuse"

    floated_let = [
      fun(
        "f",
        [],
        :opaque,
        {:let, "r", :opaque, :reuse, {:let, "y", :nat, :affine, :ze, {:var, "y"}}, {:var, "r"}}
      )
    ]

    assert :ok = Check.check(floated_let)
    assert {:error, errs1} = Check.check(Anf.funs(floated_let))
    assert Enum.any?(errs1, &(&1 =~ "as reusable"))

    floated_scrut = [
      fun(
        "g",
        [],
        :opaque,
        {:let, "r", :opaque, :reuse,
         {:match, {:su, :ze}, [{:arm, "zero", [], :ze}, {:arm, "suc", ["k"], {:var, "k"}}]},
         {:var, "r"}}
      )
    ]

    assert :ok = Check.check(floated_scrut)
    assert {:error, errs2} = Check.check(Anf.funs(floated_scrut))
    assert Enum.any?(errs2, &(&1 =~ "as reusable"))
  end

  test "post-ANF duplicate pure call CSE preserves ANF, Check, and Eval while reducing calls" do
    tower_share = File.read!(@tower_ir_share_agda)
    assert tower_share =~ "-- agree-ir-cse:reduces-calls"
    assert tower_share =~ "lowerToCse-checked :"

    # `step` is recursive so `Share` keeps it as a call rather than inlining it,
    # exercising duplicate-call CSE after `Anf.funs/2`.
    prog = [
      fun(
        "step",
        [{"n", :nat, :reuse}],
        :nat,
        {:match, {:var, "n"},
         [
           {:arm, "zero", [], {:su, :ze}},
           {:arm, "suc", ["p"], {:su, {:call, "step", [{:var, "p"}]}}}
         ]}
      ),
      fun(
        "twice",
        [{"s", :nat, :reuse}],
        {:pair, :nat, :nat},
        {:pair, {:call, "step", [{:var, "s"}]}, {:call, "step", [{:var, "s"}]}}
      )
    ]

    assert :ok = Check.check(prog)
    refute Anf.anf?(prog)

    anf = Anf.funs(prog)
    assert Anf.anf?(anf)
    assert :ok = Check.check(anf)
    assert call_count(body(anf, "twice")) == 2

    cse = Share.funs(anf)
    assert Anf.anf?(cse)
    assert :ok = Check.check(cse)
    assert call_count(body(cse, "twice")) == 1

    assert Eval.call(cse, "twice", [{:nat, 3}]) == {:ok, {:pair, {:nat, 4}, {:nat, 4}}}
    assert Eval.call(cse, "twice", [{:nat, 3}]) == Eval.call(prog, "twice", [{:nat, 3}])
  end

  # Recursive, so Share keeps `step` as a call instead of inlining it.
  defp rec_step do
    fun(
      "step",
      [{"n", :nat, :reuse}],
      :nat,
      {:match, {:var, "n"},
       [
         {:arm, "zero", [], {:su, :ze}},
         {:arm, "suc", ["p"], {:su, {:call, "step", [{:var, "p"}]}}}
       ]}
    )
  end

  test "CSE: a shadowed binder or argument kills an available CSE entry" do
    # `s` is rebound to 1 between the two `step` calls, so the second
    # call is `step 1`, not `step s`, and stays a call.
    prog = [
      rec_step(),
      fun(
        "twice",
        [{"s", :nat, :reuse}],
        {:pair, :nat, :nat},
        {:let, "a", :nat, :reuse, {:call, "step", [{:var, "s"}]},
         {:let, "s", :nat, :reuse, {:su, :ze},
          {:pair, {:var, "a"}, {:call, "step", [{:var, "s"}]}}}}
      )
    ]

    assert :ok = Check.check(prog)
    anf = Anf.funs(prog)
    assert Anf.anf?(anf)
    assert call_count(body(anf, "twice")) == 2

    cse = Share.funs(anf)
    assert Anf.anf?(cse)
    assert :ok = Check.check(cse)
    assert call_count(body(cse, "twice")) == 2
    assert Eval.call(cse, "twice", [{:nat, 3}]) == {:ok, {:pair, {:nat, 4}, {:nat, 2}}}
    assert Eval.call(cse, "twice", [{:nat, 3}]) == Eval.call(prog, "twice", [{:nat, 3}])
  end

  test "CSE: a linear or affine argument and the Elixir Share pass" do
    # Each arm calls `step s` once, so a linear or affine `s` checks.
    # The Agda model `cseProg` does not record a call whose arguments have
    # restricted free variables, so it leaves both calls. Elixir
    # `Muro.IR.Share` is the broader differential-tested pass: it hoists
    # `step s` above the match. That stays checked and evaluates the same.
    for grade <- [:linear, :affine] do
      prog = [
        rec_step(),
        fun(
          "twice",
          [{"p", :nat, :reuse}, {"s", :nat, grade}],
          :nat,
          {:match, {:var, "p"},
           [
             {:arm, "zero", [], {:call, "step", [{:var, "s"}]}},
             {:arm, "suc", ["k"], {:su, {:call, "step", [{:var, "s"}]}}}
           ]}
        )
      ]

      assert :ok = Check.check(prog)
      anf = Anf.funs(prog)
      assert Anf.anf?(anf)
      assert call_count(body(anf, "twice")) == 2

      cse = Share.funs(anf)
      assert Anf.anf?(cse)
      assert :ok = Check.check(cse)

      assert {:let, _, :nat, :reuse, {:call, "step", [var: "s"]}, {:match, {:var, "p"}, _}} =
               body(cse, "twice")

      assert call_count(body(cse, "twice")) == 1

      for {p, s} <- [{0, 3}, {1, 3}, {2, 0}] do
        args = [{:nat, p}, {:nat, s}]
        assert Eval.call(cse, "twice", args) == Eval.call(prog, "twice", args)
      end
    end
  end

  test "CSE: a match-root Call scrutinee and the Elixir Share pass" do
    # Outside ANF the scrutinee is itself a call. The Agda model
    # `cseScrut` rewrites inside a root `Call` scrutinee but never turns it
    # into `Var x0`, keeping `predGrade` invariant. Elixir
    # `Muro.IR.Share` does share it with the earlier `step s` binding and
    # matches on the shared variable. The result stays checked and
    # evaluates the same.
    prog = [
      rec_step(),
      fun(
        "twice",
        [{"s", :nat, :reuse}],
        :nat,
        {:let, "a", :nat, :reuse, {:call, "step", [{:var, "s"}]},
         {:match, {:call, "step", [{:var, "s"}]},
          [{:arm, "zero", [], {:var, "a"}}, {:arm, "suc", ["k"], {:su, {:var, "k"}}}]}}
      )
    ]

    assert :ok = Check.check(prog)
    refute Anf.anf?(prog)

    cse = Share.funs(prog)

    assert {:let, shared, :nat, :reuse, {:call, "step", [var: "s"]},
            {:let, "a", :nat, :reuse, {:var, shared}, {:match, {:var, shared}, _}}} =
             body(cse, "twice")

    assert :ok = Check.check(cse)

    for s <- [0, 1, 3] do
      assert Eval.call(cse, "twice", [{:nat, s}]) == Eval.call(prog, "twice", [{:nat, s}])
    end

    assert Eval.call(cse, "twice", [{:nat, 3}]) == {:ok, {:nat, 4}}
    assert Eval.call(cse, "twice", [{:nat, 0}]) == {:ok, {:nat, 1}}
  end

  defp fun(name, params, ret, body, export \\ true) do
    %{name: name, export: export, params: params, ret: ret, body: body}
  end

  defp body(funs, name), do: Enum.find(funs, &(&1.name == name)).body

  defp call_count({:call, _, args}), do: 1 + Enum.sum(Enum.map(args, &call_count/1))
  defp call_count({:let, _, :erased, _, _, b}), do: call_count(b)
  defp call_count({:let, _, _, _, v, b}), do: call_count(v) + call_count(b)
  defp call_count({:letp, _, _, e, b}), do: call_count(e) + call_count(b)
  defp call_count({:su, u}), do: call_count(u)
  defp call_count({:uncons, u}), do: call_count(u)
  defp call_count({:pair, a, b}), do: call_count(a) + call_count(b)
  defp call_count({:con, _, _, ts}), do: Enum.sum(Enum.map(ts, &call_count/1))
  defp call_count({:wrd, _, _, ts}), do: Enum.sum(Enum.map(ts, &call_count/1))

  defp call_count({:stream, seed, caps, _}),
    do: call_count(seed) + Enum.sum(Enum.map(caps, fn {_, t} -> call_count(t) end))

  defp call_count({:match, s, arms}),
    do: call_count(s) + Enum.sum(Enum.map(arms, fn {:arm, _, _, t} -> call_count(t) end))

  defp call_count(_), do: 0

  defp pick_book do
    [
      %{
        kind: :data,
        name: "Pick",
        params: [],
        indices: [],
        ctors: [
          %{name: "yes", type: {:const, "Pick"}},
          %{name: "no", type: {:const, "Pick"}}
        ]
      },
      %{
        kind: :data,
        name: "Pair1",
        params: [],
        indices: [],
        ctors: [
          %{
            name: "mk",
            type: {:pi, :linear, :nat, "a", {:pi, :linear, :nat, "b", {:const, "Pair1"}}}
          }
        ]
      }
    ]
  end

  defp affine_pair_book do
    [
      %{
        kind: :data,
        name: "PairA",
        params: [],
        indices: [],
        ctors: [
          %{
            name: "mk",
            type: {:pi, :affine, :nat, "a", {:pi, :affine, :nat, "b", {:const, "PairA"}}}
          }
        ]
      }
    ]
  end

  defp load_source(src) do
    dir = Path.join(System.tmp_dir!(), "muro_ir_tower_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, "book.muro")
    File.write!(path, src)

    with {:ok, book} <- Muro.Load.file(path) do
      {:ok, Muro.Prelude.for_emit(book)}
    end
  end
end
