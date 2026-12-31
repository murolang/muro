defmodule Muro.IRTest do
  use ExUnit.Case, async: true

  test "half_ok elaborates plus and half and drops evidence" do
    assert {:ok, funs} = Muro.IR.elaborate_file("examples/half_ok.muro")
    assert Enum.map(funs, & &1.name) == ["plus", "half"]

    plus = Enum.find(funs, &(&1.name == "plus"))

    assert plus == %{
             name: "plus",
             export: true,
             params: [{"n", :nat, :affine}, {"m", :nat, :affine}],
             ret: :nat,
             body:
               {:match, {:var, "n"},
                [
                  {:arm, "zero", [], {:var, "m"}},
                  {:arm, "suc", ["np"], {:su, {:call, "plus", [{:var, "np"}, {:var, "m"}]}}}
                ]}
           }

    half = Enum.find(funs, &(&1.name == "half"))

    assert half.body ==
             {:match, {:var, "n"},
              [
                {:arm, "zero", [], :ze},
                {:arm, "suc", ["n1"],
                 {:match, {:var, "n1"},
                  [
                    {:arm, "zero", [], :ze},
                    {:arm, "suc", ["p"], {:su, {:call, "half", [{:var, "p"}]}}}
                  ]}}
              ]}
  end

  test "nats is a stream step" do
    assert {:ok, funs} = Muro.IR.elaborate_file("examples/nats.muro")

    assert funs == [
             %{
               name: "natsFrom",
               export: true,
               params: [{"n", :nat, :affine}],
               ret: {:stream, :nat},
               body: {:stream, {:var, "n"}, [], "step0"}
             },
             %{
               name: "step0",
               export: false,
               generated: true,
               params: [{"k", :nat, :reuse}],
               ret: {:pair, :nat, :nat},
               body: {:pair, {:var, "k"}, {:su, {:var, "k"}}}
             }
           ]
  end

  test "list stores cons fields and drops the erased parameter" do
    assert {:ok, funs} = Muro.IR.elaborate_file("examples/list.muro")
    names = Enum.map(funs, & &1.name)
    assert "length" in names
    assert "ones2" in names

    length = Enum.find(funs, &(&1.name == "length"))
    assert length.params == [{"xs", {:data, "List"}, :affine}]
    assert length.ret == :nat

    assert length.body ==
             {:match, {:var, "xs"},
              [
                {:arm, "nil", [], :ze},
                {:arm, "cons", ["_", "as"], {:su, {:call, "length", [{:var, "as"}]}}}
              ]}

    ones2 = Enum.find(funs, &(&1.name == "ones2"))
    assert ones2.params == []
    assert ones2.ret == {:data, "List"}

    assert ones2.body ==
             {:con, "List", "cons",
              [
                {:su, :ze},
                {:con, "List", "cons", [{:su, :ze}, {:con, "List", "nil", []}]}
              ]}
  end

  test "sort lowers atom literals to the closed enumeration" do
    assert {:ok, funs} = Muro.IR.elaborate_file("examples/sort.muro")
    insert = Enum.find(funs, &(&1.name == "insert"))
    assert insert.params |> Enum.at(0) == {"d", {:data, "Atom"}, :affine}
    assert Enum.any?(funs, &(&1.name == "sort"))
    assert atom?(insert.body, "asc")
    assert atom?(insert.body, "desc")
    refute Enum.any?(funs, &(&1.name == "sort-two"))
  end

  test "nx_add is c:machine and names addT" do
    assert {:error, "c:machine: run addT"} = Muro.IR.elaborate_file("examples/nx_add.muro")
  end

  test "a bare lambda is c:lambda" do
    book = [
      %{
        name: "bad",
        mode: :run,
        type: :nat,
        body: {:lam, :affine, :nat, "n", :ze}
      }
    ]

    assert {:error, "c:lambda: run bad"} = Muro.IR.elaborate(book)
  end

  test "an erased argument is not elaborated" do
    book = [
      %{
        name: "drop",
        mode: :run,
        type: {:pi, :erased, :nat, "n", :nat},
        body: {:lam, :erased, :nat, "n", :ze}
      }
    ]

    assert {:ok, [fun]} = Muro.IR.elaborate(book)
    assert fun.params == []
    assert fun.body == :ze

    used = [
      %{
        name: "use",
        mode: :run,
        type: {:pi, :erased, :nat, "n", :nat},
        body: {:lam, :erased, :nat, "n", {:var, "n"}}
      }
    ]

    assert {:error, "c:erased: run use"} = Muro.IR.elaborate(used)
  end

  test "a zero-graded pair binder is dropped and is not a live parameter" do
    book = [
      %{
        name: "drop",
        mode: :run,
        type: {:pi, {:grade, 0, :w}, :nat, "n", :nat},
        body: {:lam, {:grade, 0, :w}, :nat, "n", :ze}
      }
    ]

    assert {:ok, [fun]} = Muro.IR.elaborate(book)
    assert fun.params == []
    assert fun.body == :ze

    used = [
      %{
        name: "use",
        mode: :run,
        type: {:pi, {:grade, 0, :w}, :nat, "n", :nat},
        body: {:lam, {:grade, 0, :w}, :nat, "n", {:var, "n"}}
      }
    ]

    assert {:error, "c:erased: run use"} = Muro.IR.elaborate(used)
  end

  test "a raw nu is c:stream and a name outside the book is c:unsupported" do
    nu = [
      %{
        name: "bad",
        mode: :run,
        type: :nat,
        body: {:nu, "X", :nat}
      }
    ]

    assert {:error, "c:stream: run bad"} = Muro.IR.elaborate(nu)

    missing = [
      %{
        name: "bad",
        mode: :run,
        type: :nat,
        body: {:var, "missing"}
      }
    ]

    assert {:error, "c:unsupported: run bad"} = Muro.IR.elaborate(missing)
  end

  test "free_names/2 respects :nu binder shadowing while keeping other and outer free names" do
    assert Muro.IR.free_names({:nu, "x", {:prod, {:var, "x"}, {:var, "y"}}}, MapSet.new()) ==
             ["y"]

    assert Muro.IR.free_names(
             {:pair, {:var, "x"}, {:nu, "x", {:prod, {:var, "x"}, {:var, "y"}}}},
             MapSet.new()
           ) == ["x", "y"]

    assert Muro.IR.free_names(
             {:pair, {:nu, "x", {:prod, {:var, "x"}, {:var, "y"}}}, {:var, "x"}},
             MapSet.new()
           ) == ["y", "x"]

    assert Muro.IR.free_names(
             {:pair, {:nu, "x", {:prod, {:var, "x"}, {:pair, {:var, "y"}, {:var, "z"}}}},
              {:pair, {:var, "x"}, {:var, "z"}}},
             MapSet.new(["z"])
           ) == ["y", "x"]

    book = [
      %{
        name: "mkStream",
        mode: :run,
        type: {:pi, :affine, :nat, "x", {:pi, :affine, :nat, "y", {:stream, :nat}}},
        body:
          {:lam, :affine, :nat, "x",
           {:lam, :affine, :nat, "y",
            {:unf, :ze,
             {:lam, :reuse, :nat, "k",
              {:munit, :one, "_", {:nu, "x", {:prod, {:var, "x"}, :nat}},
               {:pair, {:var, "y"}, {:su, {:var, "k"}}}}}}}}
      }
    ]

    assert {:ok, funs} = Muro.IR.elaborate(book)
    mk = Enum.find(funs, &(&1.name == "mkStream"))
    step = Enum.find(funs, &(&1.name == "step0"))
    assert {:stream, :ze, [{"y", {:var, "y"}}], "step0"} = mk.body
    assert step.params == [{"y", :nat, :reuse}, {"k", :nat, :reuse}]
  end

  test "an atom literal is a nullary constructor of Atom" do
    book = [
      %{
        name: "dir",
        mode: :run,
        type: :atom,
        body: {:atom, "asc"}
      }
    ]

    assert {:ok, [fun]} = Muro.IR.elaborate(book)
    assert fun.body == {:con, "Atom", "asc", []}
    assert fun.ret == {:data, "Atom"}
  end

  test "an erased constructor field is marked erased and a spec alias of Nat is not" do
    dir = Path.join(System.tmp_dir!(), "muro_ir_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, "mark.muro")

    File.write!(path, """
    def R : spec Type := Nat

    data Box : Type where
      mk : Π (- e : Nat) → Nat → Box

    def one : run Nat := (λ (r : R) → suc r) 0

    def boxed : run Box := mk 0 (suc (suc 0))

    def live : run Nat :=
      match boxed motive (λ _ → Nat)
        | mk e n => n
    """)

    {:ok, book} = Muro.Load.file(path)
    book = Muro.Prelude.for_emit(book)

    assert {:ok, plain} = Muro.IR.elaborate(book)
    assert {:ok, closed} = Muro.IR.elaborate(book, closures: true)

    assert fun_body(plain, "one") == {:let, "r", :nat, :affine, :ze, {:su, {:var, "r"}}}
    assert fun_body(closed, "one") == {:let, "r", :nat, :affine, :ze, {:su, {:var, "r"}}}

    assert fun_body(plain, "live") ==
             {:match, {:call, "boxed", []},
              [{:arm, "mk", ["n"], {:let, "e", :erased, :affine, :ze, {:var, "n"}}}]}

    assert fun_body(closed, "live") ==
             {:match, {:call, "boxed", []}, {:data, "Box"},
              [{:arm, "mk", ["n"], {:let, "e", :erased, :affine, :ze, {:var, "n"}}}]}

    assert fun_body(plain, "boxed") == {:con, "Box", "mk", [{:su, {:su, :ze}}]}

    for funs <- [plain, closed] do
      refute Enum.any?(["one", "live", "boxed"], fn name ->
               opaque_zero?(fun_body(funs, name))
             end)
    end
  end

  test "closures: true elaborates a live λ as Lam and applies it with Appv" do
    dir = Path.join(System.tmp_dir!(), "muro_ir_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, "closures.muro")

    File.write!(path, """
    def apply : run Nat := (λ (f : Nat → Nat) → f (suc 0)) (λ (x : Nat) → suc x)

    def compose : run Nat :=
      (λ (x : Nat) →
        (λ (k : Nat → Nat) →
          (λ (c : Π (f : Nat → Nat) → Π (g : Nat → Nat) → Nat → Nat) →
            c k (λ (z : Nat) → suc (suc z)) x)
            (λ (f : Nat → Nat) → λ (g : Nat → Nat) → λ (y : Nat) → f (g y)))
          ((λ (- e : Nat) → λ (z : Nat) → suc z) 0))
      (suc (suc 0))
    """)

    {:ok, book} = Muro.Load.file(path)
    book = Muro.Prelude.for_emit(book)
    assert :ok = Muro.Check.check_sig(book)
    assert {:ok, funs} = Muro.IR.elaborate(book, closures: true)

    assert fun_body(funs, "apply") ==
             {:let, "f", {:fn, :nat, :nat}, :affine,
              {:lam, "x", :nat, :affine, {:su, {:var, "x"}}}, {:appv, {:var, "f"}, {:su, :ze}}}

    assert {:ok, {:nat, 2}} = Muro.IR.Eval.call(funs, "apply", [])
    assert {:ok, {:nat, 5}} = Muro.IR.Eval.call(funs, "compose", [])
  end

  test "closures: true drops an argument at an erased Π of a binder's type" do
    funs =
      closure_funs("""
      def lead : run Nat :=
        (λ (f : Π (- A : Type) → Nat → Nat) → f F32 (suc (suc 0)))
          (λ (- A : Type) → λ (x : Nat) → suc x)

      def only : run Nat :=
        (λ (f : Π (- _ : Nat) → Nat) → f 7)
          (λ (- n : Nat) → suc (suc 0))

      def both : run Nat :=
        (λ (f : Π (- A : Type) → Π (- B : Type) → Nat) → f Nat F32)
          (λ (- A : Type) → λ (- B : Type) → suc 0)

      def mid : run Nat :=
        (λ (f : Π (x : Nat) → Π (- A : Type) → Nat → Nat) → f 1 F32 2)
          (λ (x : Nat) → λ (- A : Type) → λ (y : Nat) → suc y)
      """)

    # The erased argument is neither an `Appv` nor elaborated: `F32` and
    # `Nat` are refused on their own.
    assert fun_body(funs, "lead") ==
             {:let, "f", {:fn, :nat, :nat}, :affine,
              {:lam, "x", :nat, :affine, {:su, {:var, "x"}}},
              {:appv, {:var, "f"}, {:su, {:su, :ze}}}}

    # Every Π is erased: the layout is `:nat` and nothing is applied.
    assert fun_body(funs, "only") ==
             {:let, "f", :nat, :affine, {:su, {:su, :ze}}, {:var, "f"}}

    assert fun_body(funs, "both") == {:let, "f", :nat, :affine, {:su, :ze}, {:var, "f"}}

    assert fun_body(funs, "mid") ==
             {:let, "f", {:fn, :nat, {:fn, :nat, :nat}}, :affine,
              {:lam, "x", :nat, :affine, {:lam, "y", :nat, :affine, {:su, {:var, "y"}}}},
              {:appv, {:appv, {:var, "f"}, {:nat, 1}}, {:nat, 2}}}

    assert {:ok, {:nat, 3}} = Muro.IR.Eval.call(funs, "lead", [])
    assert {:ok, {:nat, 2}} = Muro.IR.Eval.call(funs, "only", [])
    assert {:ok, {:nat, 1}} = Muro.IR.Eval.call(funs, "both", [])
    assert {:ok, {:nat, 3}} = Muro.IR.Eval.call(funs, "mid", [])
  end

  test "closures: true applies erased-Π functions passed, returned, and instantiated" do
    funs =
      closure_funs("""
      def higher : run Nat :=
        (λ (k : Π (- A : Type) → Nat → Nat) →
          (λ (h : Π (g : Π (- A : Type) → Nat → Nat) → Nat) → h k)
            (λ (g : Π (- A : Type) → Nat → Nat) → g F32 (suc (suc 0))))
          (λ (- A : Type) → λ (z : Nat) → suc z)

      def poly : run Nat :=
        (λ (id : Π (- A : Type) → A → A) →
          id (Π (- _ : Nat) → Nat) (λ (- n : Nat) → suc (suc (suc 0))) 9)
          (λ (- A : Type) → λ (x : A) → x)

      def pid : run Π (- A : Type) → A → A := λ (- A : Type) → λ (x : A) → x

      def over : run Nat := pid (Π (- _ : Nat) → Nat) (λ (- n : Nat) → suc 0) 5

      def usef : run Π (f : Π (- A : Type) → Nat → Nat) → Nat :=
        λ (f : Π (- A : Type) → Nat → Nat) → f F32 4

      def param : run Nat := usef (λ (- A : Type) → λ (z : Nat) → suc z)
      """)

    # `A` is instantiated at an erased Π, so the trailing `9` is dropped.
    assert fun_body(funs, "poly") ==
             {:let, "id", {:fn, :opaque, :opaque}, :affine,
              {:lam, "x", :opaque, :affine, {:var, "x"}},
              {:appv, {:var, "id"}, {:su, {:su, {:su, :ze}}}}}

    assert fun_body(funs, "over") == {:call, "pid", [{:su, :ze}]}
    assert fun_body(funs, "usef") == {:appv, {:var, "f"}, {:nat, 4}}

    assert {:ok, {:nat, 3}} = Muro.IR.Eval.call(funs, "higher", [])
    assert {:ok, {:nat, 3}} = Muro.IR.Eval.call(funs, "poly", [])
    assert {:ok, {:nat, 1}} = Muro.IR.Eval.call(funs, "over", [])
    assert {:ok, {:nat, 5}} = Muro.IR.Eval.call(funs, "param", [])
  end

  test "an erased-Π application leaves the default image unchanged" do
    path =
      write_muro("""
      def lead : run Nat :=
        (λ (f : Π (- A : Type) → Nat → Nat) → f F32 (suc (suc 0)))
          (λ (- A : Type) → λ (x : Nat) → suc x)
      """)

    {:ok, book} = Muro.Load.file(path)
    book = Muro.Prelude.for_emit(book)
    assert {:error, "c:lambda: run lead"} = Muro.IR.elaborate(book)
  end

  test "type_params: true records the pair layout on letp without changing other IR modes" do
    path =
      write_muro("""
      import "std:list.muro"

      def fromMatch : run Π (-A : Type) → Π (-B : Type) → Nat :=
        λ (-A : Type) → λ (-B : Type) →
          let (a, f) =
            (match 0 motive (λ _ → Nat × (Nat → List B))
              | 0 => (0, λ (_ : Nat) → nil)
              | suc _ => (1, λ (_ : Nat) → nil))
          in a
      """)

    {:ok, book} = Muro.Load.file(path)
    book = Muro.Prelude.for_emit(book)
    expected_pair = {:pair, :nat, {:fn, :nat, {:data, "List", [{:tparam, "B"}]}}}

    assert {:ok, typed} = Muro.IR.elaborate(book, closures: true, type_params: true)
    assert {:ok, closed} = Muro.IR.elaborate(book, closures: true)

    assert {:letp, "a", "f", ^expected_pair, {:match, :ze, :nat, _}, {:var, "a"}} =
             fun_body(typed, "fromMatch")

    assert {:letp, "a", "f", {:match, :ze, :nat, _}, {:var, "a"}} =
             fun_body(closed, "fromMatch")

    norm_typed = Muro.IR.normalize_fun(Enum.find(typed, &(&1.name == "fromMatch")))

    assert {:letp, "a", "f", ^expected_pair, {:match, :ze, :nat, _}, {:var, "a"}} =
             norm_typed.body

    munit_book =
      book ++
        [
          %{
            name: "fromUnit",
            mode: :run,
            type: {:pi, :erased, :typ, "B", :nat},
            body:
              {:lam, :erased, :typ, "B",
               {:letp,
                {:munit, :one, "_",
                 {:prod, :nat, {:pi, :affine, :nat, "_", {:app, {:var, "List"}, {:var, "B"}}}},
                 {:pair, :ze, {:lam, :affine, :nat, "_", {:var, "nil"}}}}, "a", "f", {:var, "a"}}}
          }
        ]

    assert {:ok, typed_unit} = Muro.IR.elaborate(munit_book, closures: true, type_params: true)

    assert {:letp, "a", "f", ^expected_pair, {:let, _, :unit, :affine, :tt, _}, {:var, "a"}} =
             fun_body(typed_unit, "fromUnit")

    plain_path =
      write_muro("""
      def first : run Π (p : Nat × Nat) → Nat :=
        λ (p : Nat × Nat) → let (a, b) = p in a
      """)

    {:ok, plain_book} = Muro.Load.file(plain_path)
    plain_book = Muro.Prelude.for_emit(plain_book)
    assert {:ok, plain} = Muro.IR.elaborate(plain_book)
    assert fun_body(plain, "first") == {:letp, "a", "b", {:var, "p"}, {:var, "a"}}
  end

  defp closure_funs(src) do
    {:ok, book} = Muro.Load.file(write_muro(src))
    book = Muro.Prelude.for_emit(book)
    assert :ok = Muro.Check.check_sig(book)
    assert {:ok, funs} = Muro.IR.elaborate(book, closures: true)
    funs
  end

  defp write_muro(src) do
    dir = Path.join(System.tmp_dir!(), "muro_ir_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, "erased_pi.muro")
    File.write!(path, src)
    path
  end

  test "a run internal closed word folds into its callers" do
    dir = Path.join(System.tmp_dir!(), "muro-fold-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "lim.muro")

    File.write!(path, """
    def lim : run internal U64 := toU64 4096
    def mid : run internal U64 := lim
    def pub : run U64 := toU64 7
    def useLim : run U64 := mid
    def usePub : run U64 := pub
    """)

    assert {:ok, book} = Muro.Load.file(path, [])
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    assert {:ok, funs} = Muro.IR.elaborate(book)
    refute Enum.any?(funs, &(&1.name in ["lim", "mid"]))
    assert Enum.any?(funs, &(&1.name == "pub"))
    assert fun_body(funs, "useLim") == {:wrd, :u64, {:lit, :u64, 4096}, []}
    assert match?({:call, "pub", []}, fun_body(funs, "usePub"))
    File.rm_rf!(dir)
  end

  defp fun_body(funs, name) do
    Enum.find(funs, &(&1.name == name)).body
  end

  defp opaque_zero?({:let, _, :opaque, :ze, _}), do: true
  defp opaque_zero?({:let, _, :opaque, _, :ze, _}), do: true
  defp opaque_zero?(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&opaque_zero?/1)
  defp opaque_zero?(t) when is_list(t), do: Enum.any?(t, &opaque_zero?/1)
  defp opaque_zero?(_), do: false

  defp atom?({:con, "Atom", name, []}, name), do: true
  defp atom?(t, name) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&atom?(&1, name))
  defp atom?(t, name) when is_list(t), do: Enum.any?(t, &atom?(&1, name))
  defp atom?(_, _), do: false
end
