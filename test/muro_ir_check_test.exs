defmodule Muro.IRCheckTest do
  use ExUnit.Case, async: true

  alias Muro.IR
  alias Muro.IR.Check
  alias Muro.IR.Share

  test "elaborated plus and half are well-formed" do
    {:ok, book} = load_example("examples/half_ok.muro")
    assert {:ok, funs} = IR.elaborate(book)
    assert :ok = Check.check(funs, book: book)
    assert :ok = Check.check(Share.funs(funs), book: book)
  end

  test "word results: a bare none is any option, checked ops an option, eq a boolean" do
    none = {:wrd, :u8, :none, []}
    assert :ok = Check.check([fun("n8", [], {:opt, :u8}, none)])
    assert :ok = Check.check([fun("n64", [], {:opt, :u64}, none)])
    assert :ok = Check.check([fun("ns", [], {:opt, :string}, none)])

    assert {:error, errors} = Check.check([fun("bad", [], :nat, none)])
    assert Enum.any?(errors, &(&1 =~ "bad: return has layout {:opt, :opaque}, expected :nat"))

    assert {:error, _} = Check.check([fun("w", [], :u8, none)])

    some = {:wrd, :u8, :some, [{:wrd, :u8, {:lit, :u8, 1}, []}]}
    assert :ok = Check.check([fun("s", [], {:opt, :u8}, some)])
    assert {:error, _} = Check.check([fun("s", [], {:opt, :u64}, some)])

    for op <- [:cadd, :csub, :cmul, :div, :rem] do
      w = {:wrd, :u64, op, [wrd(1), wrd(2)]}
      assert :ok = Check.check([fun("c", [], {:opt, :u64}, w)])
      assert {:error, errors} = Check.check([fun("c", [], :u64, w)])
      assert Enum.any?(errors, &(&1 =~ "c: return has layout {:opt, :u64}, expected :u64"))
    end

    assert :ok = Check.check([fun("t", [], :nat, {:wrd, :u64, :ton, [wrd(3)]})])

    eq = {:wrd, :u8, :eq, [wrd(1), wrd(2)]}
    assert :ok = Check.check([fun("e", [], :wbool, eq)])
    assert {:error, _} = Check.check([fun("e", [], :u8, eq)])
  end

  test "word operations reject direct and nested erased layouts, preserving ANF checks" do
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
    assert {:error, _} = Check.check(Muro.IR.Anf.funs([f4]))

    # Valid word operations still pass.
    assert :ok = Check.check([fun("ok_add", [], :u64, {:wrd, :u64, :add, [wrd(1), wrd(2)]})])
  end

  test "closures lambdas and typed matches reject direct and nested erased layouts" do
    lam_erased = fun("l1", [], {:fn, :opaque, :nat}, {:lam, "x", :erased, :affine, :ze})
    assert {:error, e1} = Check.check([lam_erased], closures: true)
    assert Enum.any?(e1, &(&1 =~ "l1: λ x has erased layout"))

    lam_nested =
      fun(
        "l2",
        [],
        {:fn, :opaque, :opaque},
        {:lam, "x", {:pair, :erased, :nat}, :affine, {:var, "x"}}
      )

    assert {:error, e2} = Check.check([lam_nested], closures: true)
    assert Enum.any?(e2, &(&1 =~ "l2: λ x has erased layout"))

    match_erased = fun("m1", [], :nat, {:match, :abort, :erased, []})
    assert {:error, e3} = Check.check([match_erased], closures: true)
    assert Enum.any?(e3, &(&1 =~ "m1: typed match has erased layout"))

    match_nested =
      fun(
        "m2",
        [],
        :nat,
        {:match, {:wrd, :u8, :none, []}, {:opt, :erased},
         [{:arm, "wsome", ["x"], :ze}, {:arm, "wnone", [], :ze}]}
      )

    assert {:error, e4} = Check.check([match_nested], closures: true)
    assert Enum.any?(e4, &(&1 =~ "m2: typed match has erased layout"))
  end

  test "a reuse parameter may be used twice" do
    fun = fun("twice", [{"s", :slice, :reuse}], :u64, {:call, "id", [{:var, "s"}, {:var, "s"}]})
    id = fun("id", [{"a", :slice, :reuse}, {"b", :slice, :reuse}], :u64, wrd(0))
    assert :ok = Check.check([fun, id])
  end

  test "a linear parameter must be used once on every path" do
    ok = fun("go", [{"n", :nat, :linear}], :nat, {:var, "n"})
    assert :ok = Check.check([ok])

    unused = fun("drop", [{"n", :nat, :linear}], :nat, :ze)
    assert {:error, errors} = Check.check([unused])
    assert Enum.any?(errors, &(&1 =~ "linear binder n used 0"))

    twice =
      fun("add", [{"n", :nat, :linear}], :nat, {:pair, {:var, "n"}, {:var, "n"}})

    assert {:error, errors} = Check.check([twice])
    assert Enum.any?(errors, &(&1 =~ "linear binder n used 2"))
  end

  test "an affine parameter may be unused but not used twice" do
    unused = fun("drop", [{"n", :nat, :affine}], :nat, :ze)
    assert :ok = Check.check([unused])

    once = fun("go", [{"n", :nat, :affine}], :nat, {:var, "n"})
    assert :ok = Check.check([once])

    twice =
      fun("add", [{"n", :nat, :affine}], :nat, {:pair, {:var, "n"}, {:var, "n"}})

    assert {:error, errors} = Check.check([twice])
    assert Enum.any?(errors, &(&1 =~ "affine binder n used 2"))
  end

  test "linear use must hold on every match arm" do
    both =
      fun(
        "go",
        [{"p", {:data, "Pick"}, :affine}, {"n", :nat, :linear}],
        :nat,
        {:match, {:var, "p"}, [{:arm, "yes", [], {:var, "n"}}, {:arm, "no", [], {:var, "n"}}]}
      )

    assert :ok = Check.check([both])

    one_arm =
      fun(
        "go",
        [{"p", {:data, "Pick"}, :affine}, {"n", :nat, :linear}],
        :nat,
        {:match, {:var, "p"}, [{:arm, "yes", [], {:var, "n"}}, {:arm, "no", [], :ze}]}
      )

    assert {:error, errors} = Check.check([one_arm])
    assert Enum.any?(errors, &(&1 =~ "linear binder n used 0"))
  end

  test "a free variable is rejected" do
    fun = fun("go", [], :nat, {:var, "missing"})
    assert {:error, errors} = Check.check([fun])
    assert Enum.any?(errors, &(&1 =~ "free variable missing"))
  end

  test "an erased dummy let is accepted when unused and rejected when used" do
    ok =
      fun("go", [{"n", :nat, :affine}], :nat, {:let, "e", :erased, :affine, :ze, {:var, "n"}})

    assert :ok = Check.check([ok])

    used =
      fun("go", [], :nat, {:let, "e", :erased, :affine, :ze, {:var, "e"}})

    assert {:error, errors} = Check.check([used])
    assert Enum.any?(errors, &(&1 =~ "erased variable e"))

    bad_val =
      fun("go", [], :nat, {:let, "e", :erased, :affine, {:su, :ze}, :ze})

    assert {:error, errors} = Check.check([bad_val])
    assert Enum.any?(errors, &(&1 =~ "erased let e does not bind Ze"))
  end

  test "erased layout is not a live parameter" do
    fun = fun("go", [{"e", :erased, :affine}], :nat, :ze)
    assert {:error, errors} = Check.check([fun])
    assert Enum.any?(errors, &(&1 =~ "parameter e has erased layout"))
  end

  test "call arity and argument layouts are checked" do
    callee = fun("id", [{"n", :nat, :affine}], :nat, {:var, "n"})

    bad_arity = fun("go", [{"n", :nat, :affine}], :nat, {:call, "id", []})
    assert {:error, errors} = Check.check([bad_arity, callee])
    assert Enum.any?(errors, &(&1 =~ "has 0 argument(s), expected 1"))

    bad_lay =
      fun("go", [{"s", :slice, :affine}], :nat, {:call, "id", [{:var, "s"}]})

    assert {:error, errors} = Check.check([bad_lay, callee])
    assert Enum.any?(errors, &(&1 =~ "expected :nat"))

    missing = fun("go", [], :nat, {:call, "absent", []})
    assert {:error, errors} = Check.check([missing])
    assert Enum.any?(errors, &(&1 =~ "unknown call absent"))
  end

  test "constructor field counts are checked when a book is given" do
    book = box_book()
    good = fun("go", [], {:data, "Box"}, {:con, "Box", "mk", [{:su, :ze}]})
    assert :ok = Check.check([good], book: book)

    bad = fun("go", [], {:data, "Box"}, {:con, "Box", "mk", []})
    assert {:error, errors} = Check.check([bad], book: book)
    assert Enum.any?(errors, &(&1 =~ "constructor mk has 0 field(s), expected 1"))
  end

  test "match exhaustiveness is checked when a book is given" do
    book = box_book()

    missing =
      fun("go", [{"b", {:data, "Box"}, :affine}], :nat, {:match, {:var, "b"}, []})

    assert {:error, errors} = Check.check([missing], book: book)
    assert Enum.any?(errors, &(&1 =~ "missing arm(s) mk"))

    extra =
      fun(
        "go",
        [{"b", {:data, "Box"}, :affine}],
        :nat,
        {:match, {:var, "b"}, [{:arm, "mk", ["n"], {:var, "n"}}, {:arm, "other", [], :ze}]}
      )

    assert {:error, errors} = Check.check([extra], book: book)
    assert Enum.any?(errors, &(&1 =~ "unknown arm(s) other"))
  end

  test "without a book, missing arms are not reported" do
    fun =
      fun("go", [{"b", {:data, "Box"}, :affine}], :nat, {:match, {:var, "b"}, []})

    assert :ok = Check.check([fun])
  end

  test "a nat match must cover zero and suc when a book is given" do
    fun =
      fun("go", [{"n", :nat, :affine}], :nat, {:match, {:var, "n"}, [{:arm, "zero", [], :ze}]})

    assert {:error, errors} = Check.check([fun], book: [])
    assert Enum.any?(errors, &(&1 =~ "missing arm(s) suc"))
  end

  test "an invalid grade is rejected" do
    fun = fun("go", [{"n", :nat, :omega}], :nat, {:var, "n"})
    assert {:error, errors} = Check.check([fun])
    assert Enum.any?(errors, &(&1 =~ "invalid grade"))
  end

  test "closure forms are refused outside the closures image" do
    lam =
      fun("go", [], {:fn, :nat, :nat}, {:lam, "n", :nat, :affine, {:var, "n"}})

    assert {:error, errors} = Check.check([lam], closures: false)
    assert Enum.any?(errors, &(&1 =~ "outside the closures image"))

    assert :ok = Check.check([lam], closures: true)
  end

  test "an application is refused outside the closures image" do
    f = {"f", {:fn, :nat, :nat}, :affine}
    a = {"n", :nat, :affine}
    fun = fun("go", [f, a], :nat, {:appv, {:var, "f"}, {:var, "n"}})
    assert {:error, errors} = Check.check([fun], closures: false)
    assert Enum.any?(errors, &(&1 =~ "application outside the closures image"))
    assert :ok = Check.check([fun], closures: true)
  end

  test "Share CSE lets stay reuse and the shared book still checks" do
    {:ok, book} = load_source(share_book())
    assert {:ok, funs} = IR.elaborate(book)
    assert :ok = Check.check(funs, book: book)
    shared = Share.funs(funs)
    assert :ok = Check.check(shared, book: book)

    twice = Enum.find(shared, &(&1.name == "twice"))
    assert reuse_let?(twice.body)
  end

  test "an unused linear let after pruning is affine and checks" do
    # Share downgrades; Check also accepts a hand-written affine leftover.
    fun =
      fun("go", [{"n", :nat, :affine}], :nat, {:let, "x", :nat, :affine, {:var, "n"}, :ze})

    assert :ok = Check.check([fun])

    still_linear =
      fun("go", [{"n", :nat, :affine}], :nat, {:let, "x", :nat, :linear, {:var, "n"}, :ze})

    assert {:error, errors} = Check.check([still_linear])
    assert Enum.any?(errors, &(&1 =~ "linear binder x used 0"))
  end

  test "let layout agrees with the right-hand side" do
    bad = fun("go", [], :nat, {:let, "x", :nat, :affine, {:str, "hi"}, {:var, "x"}})
    assert {:error, errors} = Check.check([bad])
    assert Enum.any?(errors, &(&1 =~ "let x has layout :string, expected :nat"))
  end

  test "Share pruning a dead arm does not require linear use on the abort path" do
    both =
      fun(
        "go",
        [{"n", :nat, :linear}],
        :nat,
        {:match, {:con, "Pick", "yes", []},
         [{:arm, "yes", [], {:var, "n"}}, {:arm, "no", [], {:var, "n"}}]}
      )

    # Share may collapse the match to the live arm. The image `kill_dead`
    # actually produces still has the unreachable arm as `:abort`; Check
    # must treat that path as bottom.
    pruned =
      fun(
        "go",
        [{"n", :nat, :linear}],
        :nat,
        {:match, {:con, "Pick", "yes", []},
         [{:arm, "yes", [], {:var, "n"}}, {:arm, "no", [], :abort}]}
      )

    assert :ok = Check.check([pruned])
    assert :ok = Check.check(Share.funs([both]))

    twice_pruned =
      fun(
        "go",
        [{"n", :nat, :linear}],
        :nat,
        {:match, {:con, "Pick", "yes", []},
         [
           {:arm, "yes", [], {:pair, {:var, "n"}, {:var, "n"}}},
           {:arm, "no", [], :abort}
         ]}
      )

    assert {:error, errors} = Check.check([twice_pruned])
    assert Enum.any?(errors, &(&1 =~ "linear binder n used 2"))

    twice =
      fun(
        "go",
        [{"n", :nat, :linear}],
        :nat,
        {:match, {:con, "Pick", "yes", []},
         [
           {:arm, "yes", [], {:pair, {:var, "n"}, {:var, "n"}}},
           {:arm, "no", [], {:var, "n"}}
         ]}
      )

    assert {:error, errors} = Check.check(Share.funs([twice]))
    assert Enum.any?(errors, &(&1 =~ "linear binder n used 2"))
  end

  test "linear arm fields are accounted from the book" do
    book = lin_box_book()

    once =
      fun(
        "go",
        [{"b", {:data, "LinBox"}, :affine}],
        :nat,
        {:match, {:var, "b"}, [{:arm, "mk", ["n"], {:var, "n"}}]}
      )

    assert :ok = Check.check([once], book: book)

    unused =
      fun(
        "go",
        [{"b", {:data, "LinBox"}, :affine}],
        :nat,
        {:match, {:var, "b"}, [{:arm, "mk", ["n"], :ze}]}
      )

    assert {:error, errors} = Check.check([unused], book: book)
    assert Enum.any?(errors, &(&1 =~ "linear binder n used 0"))

    twice =
      fun(
        "go",
        [{"b", {:data, "LinBox"}, :affine}],
        :nat,
        {:match, {:var, "b"}, [{:arm, "mk", ["n"], {:pair, {:var, "n"}, {:var, "n"}}}]}
      )

    assert {:error, errors} = Check.check([twice], book: book)
    assert Enum.any?(errors, &(&1 =~ "linear binder n used 2"))
  end

  test "linear fold-step parameters are accounted" do
    ok = fun("step0", [{"b", :nat, :linear}, {"acc", :nat, :reuse}], :nat, {:var, "b"})
    assert :ok = Check.check([ok])

    unused = fun("step0", [{"b", :nat, :linear}, {"acc", :nat, :reuse}], :nat, {:var, "acc"})
    assert {:error, errors} = Check.check([unused])
    assert Enum.any?(errors, &(&1 =~ "linear binder b used 0"))

    twice =
      fun(
        "step0",
        [{"b", :nat, :linear}, {"acc", :nat, :reuse}],
        :nat,
        {:pair, {:var, "b"}, {:var, "b"}}
      )

    assert {:error, errors} = Check.check([twice])
    assert Enum.any?(errors, &(&1 =~ "linear binder b used 2"))
  end

  test "a linear capture is charged at lambda formation" do
    returned =
      fun(
        "go",
        [{"x", :nat, :linear}],
        {:fn, :nat, :nat},
        {:lam, "n", :nat, :affine, {:var, "x"}}
      )

    assert :ok = Check.check([returned], closures: true)

    unused =
      fun(
        "go",
        [{"x", :nat, :linear}],
        {:fn, :nat, :nat},
        {:lam, "n", :nat, :affine, {:var, "n"}}
      )

    assert {:error, errors} = Check.check([unused], closures: true)
    assert Enum.any?(errors, &(&1 =~ "linear binder x used 0"))

    twice =
      fun(
        "go",
        [{"x", :nat, :linear}],
        {:fn, :nat, :nat},
        {:lam, "n", :nat, :affine, {:pair, {:var, "x"}, {:var, "x"}}}
      )

    assert {:error, errors} = Check.check([twice], closures: true)
    assert Enum.any?(errors, &(&1 =~ "linear binder x used 2"))

    reuse =
      fun(
        "go",
        [{"x", :nat, :linear}],
        {:fn, :nat, :nat},
        {:let, "f", {:fn, :nat, :nat}, :reuse, {:lam, "n", :nat, :affine, {:var, "x"}},
         {:var, "f"}}
      )

    assert {:error, errors} = Check.check([reuse], closures: true)
    assert Enum.any?(errors, &(&1 =~ "uses x as reusable"))
  end

  test "a missing grade is refused" do
    param = %{name: "go", export: true, params: [{"n", :nat}], ret: :nat, body: {:var, "n"}}
    assert {:error, errors} = Check.check([param])
    assert Enum.any?(errors, &(&1 =~ "parameter n is missing a grade"))

    let = %{
      name: "go",
      export: true,
      params: [],
      ret: :nat,
      body: {:let, "x", :nat, :ze, {:var, "x"}}
    }

    assert {:error, errors} = Check.check([let])
    assert Enum.any?(errors, &(&1 =~ "let x is missing a grade"))
  end

  test "a let-bound argument is inferred so a wrong layout is reported" do
    callee = fun("id", [{"n", :nat, :affine}], :nat, {:var, "n"})

    bad =
      fun(
        "go",
        [],
        :nat,
        {:call, "id", [{:let, "x", :string, :affine, {:str, "hi"}, {:var, "x"}}]}
      )

    assert {:error, errors} = Check.check([bad, callee])
    assert Enum.any?(errors, &(&1 =~ "expected :nat"))
  end

  test "the body layout must agree with the function return" do
    bad = fun("go", [], :nat, {:str, "hi"})
    assert {:error, errors} = Check.check([bad])
    assert Enum.any?(errors, &(&1 =~ "return has layout :string, expected :nat"))
  end

  test "match arm binder counts are checked when the fields are known" do
    book = box_book()

    few =
      fun(
        "go",
        [{"b", {:data, "Box"}, :affine}],
        :nat,
        {:match, {:var, "b"}, [{:arm, "mk", [], :ze}]}
      )

    assert {:error, errors} = Check.check([few], book: book)
    assert Enum.any?(errors, &(&1 =~ "arm mk has 0 binder(s), expected 1"))

    many =
      fun(
        "go",
        [{"b", {:data, "Box"}, :affine}],
        :nat,
        {:match, {:var, "b"}, [{:arm, "mk", ["n", "m"], {:var, "n"}}]}
      )

    assert {:error, errors} = Check.check([many], book: book)
    assert Enum.any?(errors, &(&1 =~ "arm mk has 2 binder(s), expected 1"))

    # Extra arm binders are padded with :unknown in bind_arm, so referencing
    # an extra binder reports only the arity error, not a spurious free variable.
    many_use_extra =
      fun(
        "go",
        [{"b", {:data, "Box"}, :affine}],
        :nat,
        {:match, {:var, "b"}, [{:arm, "mk", ["n", "m"], {:var, "m"}}]}
      )

    assert {:error, extra_errors} = Check.check([many_use_extra], book: book)
    assert Enum.any?(extra_errors, &(&1 =~ "arm mk has 2 binder(s), expected 1"))
    refute Enum.any?(extra_errors, &(&1 =~ "free variable m"))
  end

  test "Share relaxes an unused linear parameter after inlining drops its only use" do
    drop = fun("drop", [{"x", :nat, :affine}, {"k", :nat, :affine}], :nat, :ze)
    go = fun("go", [{"n", :nat, :linear}], :nat, {:call, "drop", [{:var, "n"}, :ze]})
    shared = Share.funs([drop, go])
    go_s = Enum.find(shared, &(&1.name == "go"))
    assert go_s.body == :ze
    assert IR.param_grade(hd(go_s.params)) == :affine
    assert :ok = Check.check(shared)
  end

  test "arrow.muro elaborates %1 as a linear parameter and checks in both images" do
    {:ok, book} = load_example("examples/arrow.muro")
    assert {:ok, funs} = IR.elaborate(book)
    keep = Enum.find(funs, &(&1.name == "keep"))
    assert keep
    assert IR.param_grade(hd(keep.params)) == :linear
    assert :ok = Check.check(funs, book: book)
    assert :ok = Check.check(Share.funs(funs), book: book)

    assert {:ok, closed} = IR.elaborate(book, closures: true)
    assert :ok = Check.check(closed, book: book, closures: true)
    assert :ok = Check.check(Share.funs(closed), book: book, closures: true)
  end

  test "letp binders are affine and may not be used twice" do
    once =
      fun(
        "go",
        [{"p", {:pair, :nat, :nat}, :reuse}],
        :nat,
        {:letp, "a", "b", {:var, "p"}, {:var, "a"}}
      )

    assert :ok = Check.check([once])

    both =
      fun(
        "go",
        [{"p", {:pair, :nat, :nat}, :reuse}],
        {:pair, :nat, :nat},
        {:letp, "a", "b", {:var, "p"}, {:pair, {:var, "a"}, {:var, "b"}}}
      )

    assert :ok = Check.check([both])

    twice =
      fun(
        "go",
        [{"p", {:pair, :nat, :nat}, :reuse}],
        {:pair, :nat, :nat},
        {:letp, "a", "b", {:var, "p"}, {:pair, {:var, "a"}, {:var, "a"}}}
      )

    assert {:error, errors} = Check.check([twice])
    assert Enum.any?(errors, &(&1 =~ "affine binder a used 2"))
  end

  test "a reusable Nat scrutinee gives a reusable suc predecessor" do
    ok =
      fun(
        "go",
        [{"n", :nat, :reuse}],
        {:pair, :nat, :nat},
        {:match, {:var, "n"},
         [
           {:arm, "zero", [], {:pair, :ze, :ze}},
           {:arm, "suc", ["m"], {:pair, {:var, "m"}, {:var, "m"}}}
         ]}
      )

    assert :ok = Check.check([ok])

    affine =
      fun(
        "go",
        [{"n", :nat, :affine}],
        {:pair, :nat, :nat},
        {:match, {:var, "n"},
         [
           {:arm, "zero", [], {:pair, :ze, :ze}},
           {:arm, "suc", ["m"], {:pair, {:var, "m"}, {:var, "m"}}}
         ]}
      )

    assert {:error, errors} = Check.check([affine])
    assert Enum.any?(errors, &(&1 =~ "affine binder m used 2"))

    {:ok, book} =
      load_source("""
      def go : run Π (+ n : Nat) → Nat × Nat :=
        λ (+ n : Nat) →
          match n motive (λ _ → (Nat × Nat))
          | 0 => (0, 0)
          | suc m => (m, m)
      """)

    assert {:ok, funs} = IR.elaborate(book)
    assert :ok = Check.check(funs, book: book)
  end

  test "a reuse constructor field may not capture a linear variable" do
    # A Data field at + copies by value, so an affine word is allowed.
    word =
      fun(
        "go",
        [{"x", :nat, :affine}],
        {:data, "ReuseBox"},
        {:con, "ReuseBox", "mk", [{:var, "x"}]}
      )

    assert :ok = Check.check([word], book: reuse_box_book())

    bad =
      fun(
        "go",
        [{"x", :nat, :linear}],
        {:data, "FnBox"},
        {:con, "FnBox", "mk", [{:lam, "n", :nat, :affine, {:var, "x"}}]}
      )

    assert {:error, errors} = Check.check([bad], book: reuse_fn_box_book(), closures: true)
    assert Enum.any?(errors, &(&1 =~ "uses x as reusable"))
  end

  test "with a book, an unknown constructor is an error" do
    book = box_book()
    bad = fun("go", [], {:data, "Box"}, {:con, "Box", "nope", []})
    assert {:error, errors} = Check.check([bad], book: book)
    assert Enum.any?(errors, &(&1 =~ "unknown constructor nope"))
  end

  test "application arguments agree with the function domain and reuse-capture" do
    ok =
      fun(
        "go",
        [{"n", :nat, :affine}],
        :nat,
        {:appv, {:lam, "x", :nat, :affine, {:var, "x"}}, {:var, "n"}}
      )

    assert :ok = Check.check([ok], closures: true)

    bad_lay =
      fun(
        "go",
        [{"s", :string, :affine}],
        :nat,
        {:appv, {:lam, "x", :nat, :affine, {:var, "x"}}, {:var, "s"}}
      )

    assert {:error, errors} = Check.check([bad_lay], closures: true)
    assert Enum.any?(errors, &(&1 =~ "application argument"))
    assert Enum.any?(errors, &(&1 =~ "expected :nat"))

    # Data at + copies by value, so an affine nat is allowed.
    data =
      fun(
        "go",
        [{"n", :nat, :affine}],
        :nat,
        {:appv, {:lam, "x", :nat, :reuse, {:var, "x"}}, {:var, "n"}}
      )

    assert :ok = Check.check([data], closures: true)

    capture =
      fun(
        "go",
        [{"y", :nat, :linear}],
        {:fn, :nat, :nat},
        {:appv, {:lam, "f", {:fn, :nat, :nat}, :reuse, {:var, "f"}},
         {:lam, "n", :nat, :affine, {:var, "y"}}}
      )

    assert {:error, errors} = Check.check([capture], closures: true)
    assert Enum.any?(errors, &(&1 =~ "uses y as reusable"))

    # A let-bound reuse λ is tracked the same way.
    bound =
      fun(
        "go",
        [{"y", :nat, :linear}],
        {:fn, :nat, :nat},
        {:let, "h", {:fn, {:fn, :nat, :nat}, {:fn, :nat, :nat}}, :affine,
         {:lam, "f", {:fn, :nat, :nat}, :reuse, {:var, "f"}},
         {:appv, {:var, "h"}, {:lam, "n", :nat, :affine, {:var, "y"}}}}
      )

    assert {:error, errors} = Check.check([bound], closures: true)
    assert Enum.any?(errors, &(&1 =~ "uses y as reusable"))
  end

  test "a closures atom match is exhaustive against the book's atoms" do
    book = atom_book()

    missing =
      fun(
        "go",
        [{"a", :atom, :affine}],
        :nat,
        {:match, {:var, "a"}, :atom, [{:arm, "hello", [], :ze}]}
      )

    assert {:error, errors} = Check.check([missing], book: book, closures: true)
    assert Enum.any?(errors, &(&1 =~ "missing arm(s) world"))

    covered =
      fun(
        "go",
        [{"a", :atom, :affine}],
        :nat,
        {:match, {:var, "a"}, :atom, [{:arm, "hello", [], :ze}, {:arm, "world", [], {:su, :ze}}]}
      )

    assert :ok = Check.check([covered], book: book, closures: true)
  end

  test "a reuse fold capture may not mention a linear variable" do
    step =
      fun(
        "step0",
        [
          {"f", {:fn, :nat, :nat}, :reuse},
          {"b", :u8, :affine},
          {"r", :slice, :reuse},
          {"acc", :u64, :reuse}
        ],
        :u64,
        {:var, "acc"}
      )

    bad =
      fun(
        "go",
        [{"x", :nat, :linear}, {"s", :slice, :reuse}],
        :u64,
        {:bfold, "step0", [{"f", {:lam, "n", :nat, :affine, {:var, "x"}}}], wrd(0), {:var, "s"}}
      )

    assert {:error, errors} = Check.check([bad, step], closures: true)
    assert Enum.any?(errors, &(&1 =~ "uses x as reusable"))

    ok =
      fun(
        "go",
        [{"s", :slice, :reuse}],
        :u64,
        {:bfold, "step0", [{"f", {:lam, "n", :nat, :affine, :ze}}], wrd(0), {:var, "s"}}
      )

    assert :ok = Check.check([ok, step], closures: true)
  end

  test "source run named step0 does not collide with generated fold or stream step0" do
    src = """
    data Out : Type where
      out : U64 → Out

    def count : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        sliceFold U64 (toU64 0)
          (λ (_b : U8) → λ (_r : Slice) → λ (acc : U64) → addi acc (toU64 1))
          s

    def nats : run Π (n : Nat) → Stream Nat :=
      λ (n : Nat) → unfold n (λ (+ k : Nat) → (k, suc k))

    def step0 : run Π (+ s : Slice) → Out :=
      λ (+ s : Slice) → out (count s)
    """

    {:ok, book} = load_source(src)
    erased = Muro.Grade.erase_book(book)

    for closures? <- [false, true] do
      assert {:ok, funs} = Muro.IR.elaborate(erased, closures: closures?)
      assert Enum.any?(funs, &(&1.name == "step0" and Map.get(&1, :generated, false)))
      assert Enum.any?(funs, &(&1.name == "step0" and not Map.get(&1, :generated, false)))
      assert :ok == Check.check(funs, book: erased, closures: closures?)
      assert :ok == Muro.IR.Rep.check(funs, erased)
    end
  end

  test "withBuf result check accepts nested wnone in pairs and wsome while rejecting opaque or buffer escapes" do
    src = """
    def pairNone : run Opt U32 × U32 :=
      withBuf U32 (toU64 2) (toU32 0) (Opt U32 × U32)
        (λ (_b : Buf U32) → (wnone, toU32 1))

    def pairMatchNone : run Π (flg : WBool) → Opt U32 × U32 :=
      λ (flg : WBool) →
        withBuf U32 (toU64 2) (toU32 0) (Opt U32 × U32)
          (λ (_b : Buf U32) →
            (match flg motive (λ _ → Opt U32)
              | wtrue => wnone
              | wfalse => wsome (toU32 5), toU32 1))
    """

    {:ok, book} = load_source(src)
    erased = Muro.Grade.erase_book(book)

    for closures? <- [false, true] do
      assert {:ok, funs} = Muro.IR.elaborate(erased, closures: closures?)
      assert :ok == Check.check(funs, book: erased, closures: closures?)
    end

    {:ok, eval_funs} = Muro.IR.elaborate(erased, closures: false)

    assert {:ok, {:pair, :none, {:word, :u32, 1}}} =
             Muro.IR.Eval.call(eval_funs, "pairNone", [])

    # Nested wsome wnone inside withBuf is also accepted by Check.check.
    nested_some_none = [
      fun(
        "nested_some_none",
        [],
        {:opt, {:opt, :u32}},
        {:with_buf, :u32, {:wrd, :u64, {:lit, :u64, 2}, []}, {:wrd, :u32, {:lit, :u32, 0}, []},
         "b", :affine, {:wrd, {:opt, :opaque}, :some, [{:wrd, :u8, :none, []}]}}
      )
    ]

    assert :ok == Check.check(nested_some_none)

    # Negative: buffer escape in pair component 2 after wnone.
    bad_buf_pair = [
      fun(
        "bad_buf_pair",
        [],
        {:pair, {:opt, :u32}, {:buf, :u32}},
        {:with_buf, :u32, {:wrd, :u64, {:lit, :u64, 2}, []}, {:wrd, :u32, {:lit, :u32, 0}, []},
         "b", :affine, {:pair, {:wrd, :u8, :none, []}, {:var, "b"}}}
      )
    ]

    assert {:error, errs} = Check.check(bad_buf_pair)
    assert Enum.any?(errs, &String.contains?(&1, "withBuf result contains a buffer"))

    # Negative: polymorphic {:opt, :opaque} variable in a pair.
    bad_poly_pair = [
      fun(
        "bad_poly_pair",
        [{"o", {:opt, :opaque}, :affine}],
        {:pair, {:opt, :opaque}, :u32},
        {:with_buf, :u32, {:wrd, :u64, {:lit, :u64, 2}, []}, {:wrd, :u32, {:lit, :u32, 0}, []},
         "b", :affine, {:pair, {:var, "o"}, {:wrd, :u32, {:lit, :u32, 1}, []}}}
      )
    ]

    assert {:error, errs} = Check.check(bad_poly_pair)

    assert Enum.any?(
             errs,
             &String.contains?(&1, "withBuf result layout {:opt, :opaque} is not Data")
           )

    # Negative: opaque variable inside a pair or wsome.
    bad_opaque_pair = [
      fun(
        "bad_opaque_pair",
        [{"a", :opaque, :affine}],
        {:pair, :opaque, :u32},
        {:with_buf, :u32, {:wrd, :u64, {:lit, :u64, 2}, []}, {:wrd, :u32, {:lit, :u32, 0}, []},
         "b", :affine, {:pair, {:var, "a"}, {:wrd, :u32, {:lit, :u32, 1}, []}}}
      )
    ]

    assert {:error, errs} = Check.check(bad_opaque_pair)
    assert Enum.any?(errs, &String.contains?(&1, "withBuf result layout :opaque is not Data"))

    bad_opaque_some = [
      fun(
        "bad_opaque_some",
        [{"a", :opaque, :affine}],
        {:opt, :opaque},
        {:with_buf, :u32, {:wrd, :u64, {:lit, :u64, 2}, []}, {:wrd, :u32, {:lit, :u32, 0}, []},
         "b", :affine, {:wrd, :opaque, :some, [{:var, "a"}]}}
      )
    ]

    assert {:error, errs} = Check.check(bad_opaque_some)
    assert Enum.any?(errs, &String.contains?(&1, "withBuf result layout :opaque is not Data"))
  end

  test "constructor reusable data fields resolve named AST types and respect parameter shadowing" do
    book = [
      %{kind: :data, name: "Tok", params: [], ctors: [%{name: "t0", type: {:var, "Tok"}}]},
      %{
        kind: :data,
        name: "Act",
        params: [],
        ctors: [%{name: "mkAct", type: {:pi, :reuse, {:var, "Tok"}, "u", {:var, "Act"}}}]
      },
      %{
        kind: :data,
        name: "ShadowBox",
        params: [{:erased, "Tok", :typ}],
        ctors: [%{name: "mkBox", type: {:pi, :reuse, {:var, "Tok"}, "v", {:var, "ShadowBox"}}}]
      },
      %{
        kind: :data,
        name: "PiShadow",
        params: [],
        ctors: [
          %{
            name: "mkPi",
            type:
              {:pi, :erased, :typ, "Tok", {:pi, :reuse, {:var, "Tok"}, "v", {:var, "PiShadow"}}}
          }
        ]
      }
    ]

    ok_funs = [
      fun("evalTok", [{"p", :opaque, :affine}], {:data, "Tok"}, {:con, "Tok", "t0", []}),
      fun(
        "buildAct",
        [{"p", :opaque, :affine}],
        {:data, "Act"},
        {:con, "Act", "mkAct", [{:call, "evalTok", [{:var, "p"}]}]}
      )
    ]

    assert :ok = Check.check(ok_funs, book: book)

    shadow_funs = [
      fun(
        "buildShadow",
        [{"p", :opaque, :affine}],
        {:data, "ShadowBox"},
        {:con, "ShadowBox", "mkBox", [{:var, "p"}]}
      )
    ]

    assert {:error, errors} = Check.check(shadow_funs, book: book)
    assert Enum.any?(errors, &(&1 =~ "field of mkBox uses p as reusable"))

    pi_shadow_funs = [
      fun(
        "buildPiShadow",
        [{"p", :opaque, :affine}],
        {:data, "PiShadow"},
        {:con, "PiShadow", "mkPi", [{:var, "p"}]}
      )
    ]

    assert {:error, pi_errors} = Check.check(pi_shadow_funs, book: book)
    assert Enum.any?(pi_errors, &(&1 =~ "field of mkPi uses p as reusable"))
  end

  test "constructor reusable fields match is_data/3 on applied parameterized data and Atom" do
    fn_ty = {:pi, :affine, :nat, "_", :nat}

    book = [
      %{name: "hello", type: :atom, body: {:atom, "hello"}},
      %{
        kind: :data,
        name: "Box",
        params: [{:erased, "A", :typ}],
        indices: [],
        ctors: [
          %{
            name: "box",
            type: {:pi, :affine, {:var, "A"}, "x", {:app, {:var, "Box"}, {:var, "A"}}}
          }
        ]
      },
      %{
        kind: :data,
        name: "Vec",
        params: [{:erased, "A", :typ}],
        indices: [{:erased, "n", :nat}],
        ctors: [
          %{
            name: "vnil",
            type: {:app, {:app, {:var, "Vec"}, {:var, "A"}}, :ze}
          }
        ]
      },
      %{
        kind: :data,
        name: "WrapFn",
        params: [],
        indices: [],
        ctors: [
          %{
            name: "mkWrapFn",
            type: {:pi, :reuse, {:app, {:var, "Box"}, fn_ty}, "b", {:var, "WrapFn"}}
          }
        ]
      },
      %{
        kind: :data,
        name: "WrapPoly",
        params: [{:erased, "A", :typ}],
        indices: [],
        ctors: [
          %{
            name: "mkWrapPoly",
            type:
              {:pi, :reuse, {:app, {:var, "Box"}, {:var, "A"}}, "b",
               {:app, {:var, "WrapPoly"}, {:var, "A"}}}
          }
        ]
      },
      %{
        kind: :data,
        name: "WrapNat",
        params: [],
        indices: [],
        ctors: [
          %{
            name: "mkWrapNat",
            type: {:pi, :reuse, {:app, {:var, "Box"}, :nat}, "b", {:var, "WrapNat"}}
          }
        ]
      },
      %{
        kind: :data,
        name: "WrapNested",
        params: [],
        indices: [],
        ctors: [
          %{
            name: "mkWrapNested",
            type:
              {:pi, :reuse, {:app, {:var, "Box"}, {:app, {:var, "Box"}, :nat}}, "b",
               {:var, "WrapNested"}}
          }
        ]
      },
      %{
        kind: :data,
        name: "WrapVecNat",
        params: [],
        indices: [{:erased, "n", :nat}],
        ctors: [
          %{
            name: "mkWrapVecNat",
            type:
              {:pi, :erased, :nat, "n",
               {:pi, :reuse, {:app, {:app, {:var, "Vec"}, :nat}, {:var, "n"}}, "v",
                {:app, {:var, "WrapVecNat"}, {:var, "n"}}}}
          }
        ]
      },
      %{
        kind: :data,
        name: "WrapVecFn",
        params: [],
        indices: [{:erased, "n", :nat}],
        ctors: [
          %{
            name: "mkWrapVecFn",
            type:
              {:pi, :erased, :nat, "n",
               {:pi, :reuse, {:app, {:app, {:var, "Vec"}, fn_ty}, {:var, "n"}}, "v",
                {:app, {:var, "WrapVecFn"}, {:var, "n"}}}}
          }
        ]
      },
      %{
        kind: :data,
        name: "WrapAtom",
        params: [],
        indices: [],
        ctors: [%{name: "mkWrapAtom", type: {:pi, :reuse, :atom, "a", {:var, "WrapAtom"}}}]
      },
      %{
        kind: :data,
        name: "WrapOptFn",
        params: [],
        indices: [],
        ctors: [
          %{
            name: "mkWrapOptFn",
            type:
              {:pi, :reuse, {:word, :opt, [{:app, {:var, "Box"}, fn_ty}]}, "o",
               {:var, "WrapOptFn"}}
          }
        ]
      }
    ]

    # Negative: Box (Nat -> Nat) is not Data; linear capture in + field must be refused.
    wrap_fn_bad = [
      fun(
        "badFn",
        [{"p", :nat, :linear}],
        {:data, "WrapFn"},
        {:con, "WrapFn", "mkWrapFn",
         [{:con, "Box", "box", [{:lam, "n", :nat, :affine, {:var, "p"}}]}]}
      )
    ]

    assert {:error, fn_errs} = Check.check(wrap_fn_bad, book: book, closures: true)
    assert Enum.any?(fn_errs, &(&1 =~ "field of mkWrapFn uses p as reusable"))

    # Layout agreement on Box (Nat -> Nat) is still preserved.
    wrap_fn_closed = [
      fun(
        "okFn",
        [],
        {:data, "WrapFn"},
        {:con, "WrapFn", "mkWrapFn", [{:con, "Box", "box", [{:lam, "n", :nat, :affine, :ze}]}]}
      )
    ]

    assert :ok = Check.check(wrap_fn_closed, book: book, closures: true)

    wrap_fn_wrong_lay = [
      fun("badLay", [], {:data, "WrapFn"}, {:con, "WrapFn", "mkWrapFn", [:ze]})
    ]

    assert {:error, lay_errs} = Check.check(wrap_fn_wrong_lay, book: book, closures: true)
    assert Enum.any?(lay_errs, &(&1 =~ "expected {:data, \"Box\"}"))

    # Negative: polymorphic Box A is not Data; affine capture in + field must be refused.
    wrap_poly_bad = [
      fun(
        "badPoly",
        [{"p", :opaque, :affine}],
        {:data, "WrapPoly"},
        {:con, "WrapPoly", "mkWrapPoly", [{:con, "Box", "box", [{:var, "p"}]}]}
      )
    ]

    assert {:error, poly_errs} = Check.check(wrap_poly_bad, book: book, closures: false)
    assert Enum.any?(poly_errs, &(&1 =~ "field of mkWrapPoly uses p as reusable"))

    assert {:error, poly_errs_cl} = Check.check(wrap_poly_bad, book: book, closures: true)
    assert Enum.any?(poly_errs_cl, &(&1 =~ "field of mkWrapPoly uses p as reusable"))

    # Positive: valid Data parameter arguments (Box Nat, Box (Box Nat), Vec Nat n) are accepted.
    wrap_nat_ok = [
      fun(
        "okNat",
        [{"p", :nat, :linear}],
        {:data, "WrapNat"},
        {:con, "WrapNat", "mkWrapNat", [{:con, "Box", "box", [{:var, "p"}]}]}
      )
    ]

    assert :ok = Check.check(wrap_nat_ok, book: book)

    wrap_nested_ok = [
      fun(
        "okNested",
        [{"p", :nat, :affine}],
        {:data, "WrapNested"},
        {:con, "WrapNested", "mkWrapNested",
         [{:con, "Box", "box", [{:con, "Box", "box", [{:var, "p"}]}]}]}
      )
    ]

    assert :ok = Check.check(wrap_nested_ok, book: book)

    wrap_vec_nat_ok = [
      fun(
        "okVecNat",
        [{"v", {:data, "Vec"}, :affine}],
        {:data, "WrapVecNat"},
        {:con, "WrapVecNat", "mkWrapVecNat", [{:var, "v"}]}
      )
    ]

    assert :ok = Check.check(wrap_vec_nat_ok, book: book)

    # Negative: Vec (Nat -> Nat) n has non-Data parameter argument.
    wrap_vec_fn_bad = [
      fun(
        "badVecFn",
        [{"v", {:data, "Vec"}, :affine}],
        {:data, "WrapVecFn"},
        {:con, "WrapVecFn", "mkWrapVecFn", [{:var, "v"}]}
      )
    ]

    assert {:error, vec_fn_errs} = Check.check(wrap_vec_fn_bad, book: book)
    assert Enum.any?(vec_fn_errs, &(&1 =~ "field of mkWrapVecFn uses v as reusable"))

    # Negative: Atom is not Data in Muro.Check.is_data/3, while layout agreement stays intact.
    wrap_atom_bad = [
      fun(
        "badAtom",
        [{"a", {:data, "Atom"}, :affine}],
        {:data, "WrapAtom"},
        {:con, "WrapAtom", "mkWrapAtom", [{:var, "a"}]}
      )
    ]

    assert {:error, atom_errs} = Check.check(wrap_atom_bad, book: book)
    assert Enum.any?(atom_errs, &(&1 =~ "field of mkWrapAtom uses a as reusable"))

    wrap_atom_closed = [
      fun(
        "okAtom",
        [],
        {:data, "WrapAtom"},
        {:con, "WrapAtom", "mkWrapAtom", [{:con, "Atom", "hello", []}]}
      )
    ]

    assert :ok = Check.check(wrap_atom_closed, book: book)

    wrap_atom_wrong_lay = [
      fun("badAtomLay", [], {:data, "WrapAtom"}, {:con, "WrapAtom", "mkWrapAtom", [:ze]})
    ]

    assert {:error, atom_lay_errs} = Check.check(wrap_atom_wrong_lay, book: book)
    assert Enum.any?(atom_lay_errs, &(&1 =~ "expected {:data, \"Atom\"}"))

    # Non-constructor reuse positions also reject Atom and non-Data parameterized layouts.
    atom_let_bad = [
      fun(
        "badAtomLet",
        [{"a", {:data, "Atom"}, :affine}],
        {:data, "Atom"},
        {:let, "x", {:data, "Atom"}, :reuse, {:var, "a"}, {:var, "x"}}
      )
    ]

    assert {:error, atom_let_errs} = Check.check(atom_let_bad, book: book)
    assert Enum.any?(atom_let_errs, &(&1 =~ "let x uses a as reusable"))

    box_fn_let_bad = [
      fun(
        "badBoxFnLet",
        [{"p", :nat, :linear}],
        {:data, "Box", [{:fn, :nat, :nat}]},
        {:let, "b", {:data, "Box", [{:fn, :nat, :nat}]}, :reuse,
         {:con, "Box", "box", [{:lam, "n", :nat, :affine, {:var, "p"}}]}, {:var, "b"}}
      )
    ]

    assert {:error, box_fn_let_errs} = Check.check(box_fn_let_bad, book: book, closures: true)
    assert Enum.any?(box_fn_let_errs, &(&1 =~ "let b uses p as reusable"))

    box_poly_let_bad = [
      fun(
        "badBoxPolyLet",
        [{"p", :opaque, :affine}],
        {:data, "Box", [:opaque]},
        {:let, "b", {:data, "Box", [:opaque]}, :reuse, {:con, "Box", "box", [{:var, "p"}]},
         {:var, "b"}}
      )
    ]

    assert {:error, box_poly_let_errs} = Check.check(box_poly_let_bad, book: book, closures: true)
    assert Enum.any?(box_poly_let_errs, &(&1 =~ "let b uses p as reusable"))

    wrap_opt_fn_bad = [
      fun(
        "badOptFn",
        [{"o", {:opt, {:data, "Box"}}, :affine}],
        {:data, "WrapOptFn"},
        {:con, "WrapOptFn", "mkWrapOptFn", [{:var, "o"}]}
      )
    ]

    assert {:error, opt_fn_errs} = Check.check(wrap_opt_fn_bad, book: book)
    assert Enum.any?(opt_fn_errs, &(&1 =~ "field of mkWrapOptFn uses o as reusable"))

    vec_f32_let_ok = [
      fun(
        "okVecF32Let",
        [{"v", {:data, "Vec", [:f32, :opaque]}, :affine}],
        {:data, "Vec", [:f32, :opaque]},
        {:let, "x", {:data, "Vec", [:f32, :opaque]}, :reuse, {:var, "v"}, {:var, "x"}}
      )
    ]

    assert :ok = Check.check(vec_f32_let_ok, book: book, closures: true)
  end

  # Parallel across the corpus so large Q40 examples stay well under the timeout.
  @tag timeout: 180_000
  test "corpus elaborations and Share images check" do
    {ok, skipped, failures} =
      corpus_paths()
      |> Task.async_stream(&check_corpus_path/1, timeout: :infinity)
      |> Enum.reduce({0, 0, []}, fn
        {:ok, :ok}, {ok, skipped, failures} ->
          {ok + 1, skipped, failures}

        {:ok, :skipped}, {ok, skipped, failures} ->
          {ok, skipped + 1, failures}

        {:ok, {:fail, entry}}, {ok, skipped, failures} ->
          {ok, skipped, [entry | failures]}
      end)

    assert failures == [], """
    Muro.IR.Check failed on #{length(failures)} file(s); checked #{ok}, skipped #{skipped}.

    #{Enum.map_join(Enum.take(failures, 12), "\n", &format_fail/1)}
    """

    assert ok > 0
  end

  defp check_corpus_path(path) do
    case load_path(path) do
      {:error, _} ->
        :skipped

      {:ok, book} ->
        case IR.elaborate(book) do
          {:error, _} ->
            :skipped

          {:ok, funs} ->
            default =
              {Check.check(funs, book: book), Check.check(Share.funs(funs), book: book)}

            closed =
              case IR.elaborate(book, closures: true) do
                {:error, _} ->
                  {:ok, :ok}

                {:ok, cfuns} ->
                  {Check.check(cfuns, book: book, closures: true),
                   Check.check(Share.funs(cfuns), book: book, closures: true)}
              end

            case {default, closed} do
              {{:ok, :ok}, {:ok, :ok}} -> :ok
              {a, b} -> {:fail, {path, a, b}}
            end
        end
    end
  end

  defp format_fail({path, a, b}),
    do: "#{path}\n  default: #{inspect(a)}\n  closures: #{inspect(b)}"

  defp fun(name, params, ret, body) do
    %{name: name, export: true, params: params, ret: ret, body: body}
  end

  defp wrd(n), do: {:wrd, :u64, {:lit, :u64, n}, []}

  defp reuse_let?({:let, _x, _lay, :reuse, _v, _b}), do: true
  defp reuse_let?({:let, _x, _lay, _g, v, b}), do: reuse_let?(v) or reuse_let?(b)
  defp reuse_let?(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&reuse_let?/1)
  defp reuse_let?(t) when is_list(t), do: Enum.any?(t, &reuse_let?/1)
  defp reuse_let?(_), do: false

  defp atom_book do
    [
      %{name: "hello", type: :atom, body: {:atom, "hello"}},
      %{name: "world", type: :atom, body: {:atom, "world"}}
    ]
  end

  defp reuse_fn_box_book do
    [
      %{
        kind: :data,
        name: "FnBox",
        params: [],
        indices: [],
        ctors: [
          %{
            name: "mk",
            type: {:pi, :reuse, {:pi, :affine, :nat, "_", :nat}, "f", {:const, "FnBox"}}
          }
        ]
      }
    ]
  end

  defp reuse_box_book do
    [
      %{
        kind: :data,
        name: "ReuseBox",
        params: [],
        indices: [],
        ctors: [
          %{
            name: "mk",
            type: {:pi, :reuse, :nat, "n", {:const, "ReuseBox"}}
          }
        ]
      }
    ]
  end

  defp lin_box_book do
    [
      %{
        kind: :data,
        name: "LinBox",
        params: [],
        indices: [],
        ctors: [
          %{
            name: "mk",
            type: {:pi, :linear, :nat, "n", {:const, "LinBox"}}
          }
        ]
      }
    ]
  end

  defp box_book do
    [
      %{
        kind: :data,
        name: "Box",
        params: [],
        indices: [],
        ctors: [
          %{
            name: "mk",
            type: {:pi, :erased, :nat, "e", {:pi, :affine, :nat, "n", {:const, "Box"}}}
          }
        ]
      }
    ]
  end

  defp load_example(path) do
    {:ok, book} = Muro.Load.file(path)
    {:ok, Muro.Prelude.for_emit(book)}
  end

  defp load_path(path) do
    with {:ok, book} <- Muro.Load.file(path) do
      {:ok, Muro.Prelude.for_emit(book)}
    end
  end

  defp load_source(src) do
    dir = Path.join(System.tmp_dir!(), "muro_ir_check_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, "book.muro")
    File.write!(path, src)
    load_path(path)
  end

  defp corpus_paths do
    ["examples", "test/fixtures", "lib/muro/std"]
    |> Enum.flat_map(&Path.wildcard("#{&1}/**/*.muro"))
    |> Enum.sort()
  end

  defp share_book do
    """
    data Pick : Type where
      yes : Pick
      no : Pick

    def count : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        sliceFold U64 (toU64 0)
          (λ (_b : U8) → λ (_r : Slice) → λ (acc : U64) → addi acc (toU64 1))
          s

    def twice : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) → addi (count s) (count s)
    """
  end
end
