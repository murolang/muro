defmodule Muro.EmitWgslTest do
  use ExUnit.Case, async: false

  @kernels ~w(saxpy shift1 ident sum32 prefixes iota)

  test "gpu_kernels.muro is the U32 fragment" do
    assert {:ok, text} = Muro.emit_wgsl("examples/gpu_kernels.muro")

    for name <- @kernels do
      assert text =~ "// kernel #{name}\n", "missing kernel #{name}"
      refute text =~ "// refused #{name}:", "refused #{name}"
    end

    assert text =~ "gid.x >= params.n"
    assert text =~ "fn muro_shr_32"
    assert text =~ "if (amount >= 32u) { return 0u; }"
    assert text =~ "op(smem[lid.x], smem[lid.x + offset])"
    assert text =~ "op(a[lid.x - offset], a[lid.x])"
    assert text =~ "pub mod muro__sessions"
    refute text =~ "unsafe"
  end

  test "a shift at the width is the guarded value, not a masked shift" do
    text =
      refuse("""
      import "std:gpu.muro"
      def wide : run Π (-n : Nat) → Π (xs : Vec U32 n) → Vec U32 n :=
        λ (-n : Nat) → λ (xs : Vec U32 n) →
          gmap U32 U32 n (λ (x : U32) → shri x 32) xs
      """)

    assert text =~ "// kernel wide\n"
    assert text =~ "if (amount >= 32u) { return 0u; }"
  end

  test "the schedule test entry keeps left then right" do
    op = "fn op(a: u32, b: u32) -> u32 { if (b == 0u) { return a; } return b; }\n"
    sch = Muro.Emit.Wgsl.emit_schedule_for_test(op, "0u")
    assert sch.reduce =~ "op(smem[lid.x], smem[lid.x + offset])"
    assert sch.scan =~ "op(a[lid.x - offset], a[lid.x])"
    refute sch.reduce =~ "op(smem[lid.x + offset], smem[lid.x])"
  end

  test "the generated crate names the argument-order probe" do
    dir = tmp("crate")
    assert {:ok, paths} = Muro.emit_wgsl("examples/gpu_kernels.muro", out: dir)
    lib = File.read!(Path.join(dir, "src/lib.rs"))
    assert lib =~ "pub fn last_nonzero_for_test"
    assert lib =~ "if (b == 0u) { return a; }"
    assert lib =~ "fn read_before_wait"
    assert lib =~ "fn double_free"
    assert lib =~ "fn use_after_free"
    assert Enum.any?(paths, &String.ends_with?(&1, "sum32.wgsl"))
    assert Enum.any?(paths, &String.ends_with?(&1, "prefixes_add.wgsl"))
  end

  test "named refusals" do
    assert refuse("def bad : run I64 := toI64 1\n") =~
             "// refused bad: I64 is outside the U32 fragment"

    assert refuse("def bad : run U64 := toU64 1\n") =~
             "// refused bad: U64 is outside the U32 fragment"

    assert refuse("""
           def bad : run Π (x : F32) → F32 :=
             λ (x : F32) → x
           """) =~ "// refused bad: F32 is outside the U32 fragment"

    assert refuse("def plain : run U32 := toU32 1\n") =~
             "// refused plain: not a combinator kernel"

    for {op, expr} <- [
          {"divi",
           "(match (divi x (toU32 2)) motive (λ _ → U32) | wsome y => y | wnone => toU32 0)"},
          {"remi",
           "(match (remi x (toU32 2)) motive (λ _ → U32) | wsome y => y | wnone => toU32 0)"},
          {"toNat", "toU32 (toNat x)"}
        ] do
      text =
        refuse("""
        import "std:gpu.muro"
        def bad : run Π (-n : Nat) → Π (xs : Vec U32 n) → Vec U32 n :=
          λ (-n : Nat) → λ (xs : Vec U32 n) →
            gmap U32 U32 n (λ (x : U32) → #{expr}) xs
        """)

      assert text =~ "// refused bad: #{op} is outside the U32 fragment", text
    end

    for op <- ["addc", "subc", "mulc"] do
      text =
        refuse("""
        def bad : run Π (x : U32) → Π (y : U32) → Opt U32 :=
          λ (x : U32) → λ (y : U32) → #{op} x y
        """)

      assert text =~ "// refused bad: #{op} is outside the U32 fragment", text
    end

    assert refuse("""
           import "std:gpu.muro"
           def nats : run Π (-n : Nat) → Π (xs : Vec Nat n) → Vec Nat n :=
             λ (-n : Nat) → λ (xs : Vec Nat n) →
               gmap Nat Nat n (λ (x : Nat) → suc x) xs
           """) =~ "// refused nats: non-scalar body is outside the U32 fragment"

    assert recurse_reason() == "recursion is outside the U32 fragment"

    std = refuse_path("lib/muro/std/gpu.muro")
    assert std =~ "// refused gmap: recursion is outside the U32 fragment"
    assert std =~ "// refused add32: not a combinator kernel"

    assert law_reason(:law) == "wlaw is outside the U32 fragment"
    assert law_reason(:link) == "wlink is outside the U32 fragment"
  end

  test "--out is only valid with wgsl" do
    assert {:raise, "", "--out is only valid with --backend wgsl"} =
             Muro.CLI.Emit.run(["examples/vec.muro", "--backend", "rust", "--out", "out"])

    assert {:ok, text, ""} =
             Muro.CLI.Emit.run(["examples/gpu_kernels.muro", "--backend", "wgsl"])

    assert text =~ "// kernel saxpy\n"
  end

  test "a U8 combine is masked at the load and at op" do
    assert {:ok, text} = Muro.emit_wgsl("examples/gpu_kernels.muro")
    sum8 = kernel_src(text, "sum8")
    assert sum8 =~ "(xs[gid.x] & 255u)"
    assert sum8 =~ "return (((x + y) & 255u) & 255u);"
    prefixes8 = kernel_src(text, "prefixes8")
    assert prefixes8 =~ "(xs[gid.x] & 255u)"
    assert prefixes8 =~ "return (((x + y) & 255u) & 255u);"
    assert prefixes8 =~ "fn scan_add"
    inc8 = kernel_src(text, "inc8")
    assert inc8 =~ "(xs[gid.x] & 255u)"

    funs = kernels_image()
    assert ev(funs, "sum8", [vec8([200, 200])]) == [144]
    assert ev(funs, "prefixes8", [vec8([200, 200])]) == [200, 144]
    assert ev(funs, "inc8", [vec8([200, 255])]) == [201, 0]
  end

  test "inlining freshens every cloned binder and keeps a free reference" do
    ctr = :counters.new(1, [:atomics])
    base = %{clone_counter: ctr, defs: %{}}
    body = {:lam, :reuse, :nat, "a", {:lam, :reuse, :nat, "b", {:var, "a"}}}

    assert {:ok, {:lam, _, _, b1, {:var, "z"}}, env} =
             Muro.Emit.Wgsl.inline_for_test(body, [{:var, "z"}], base)

    assert b1 != "b"

    assert {:ok, {:lam, _, _, b2, {:var, "z"}}, _} =
             Muro.Emit.Wgsl.inline_for_test(body, [{:var, "z"}], env)

    assert b2 != "b"
    assert b2 != b1

    defs = %{"seven" => %{name: "seven", body: {:word, {:of, :u32}, [{:nat, 7}]}}}
    look = {:lam, :reuse, {:var, "U32"}, "a", {:pair, {:var, "a"}, {:var, "seven"}}}

    assert {:ok, {:pair, {:var, "seven"}, {:open, "seven"}}, _} =
             Muro.Emit.Wgsl.inline_for_test(look, [{:var, "seven"}], %{
               defs: defs,
               clone_counter: ctr
             })

    ghost = {:lam, :reuse, :nat, "a", {:var, "ghost"}}

    assert {:error, "capture is outside the U32 fragment"} =
             Muro.Emit.Wgsl.inline_for_test(ghost, [{:var, "ghost"}], %{
               "ghost" => {:word, "params.s_ghost", :u32},
               defs: %{},
               clone_counter: ctr
             })

    assert {:error, "capture is outside the U32 fragment"} =
             Muro.Emit.Wgsl.inline_for_test(ghost, [{:var, "z"}], %{
               "ghost" => {:word, "params.s_ghost", :u32},
               defs: %{},
               clone_counter: ctr
             })

    assert {:ok, text} = Muro.emit_wgsl("examples/gpu_kernels.muro")
    free = kernel_src(text, "capFree")
    assert free =~ "out[gid.x] = 7u;"
    refute free =~ "params.s_seven"
    refute free =~ "xs[gid.x]"
    free_add = kernel_src(text, "capFreeAdd")
    assert free_add =~ "((xs[gid.x] + params.s_seven) + 7u)"
    refute free_add =~ "7u + 7u"
    refute free_add =~ "params.s_seven + params.s_seven"

    funs = kernels_image()
    assert ev(funs, "capFree", [u32(9), vec([1, 2, 3])]) == [7, 7, 7]
    assert ev(funs, "capFreeAdd", [u32(9), vec([1, 2, 3])]) == [17, 18, 19]
  end

  test "naga validates every emitted kernel" do
    dir = tmp("kernels")
    assert {:ok, paths} = Muro.emit_wgsl("examples/gpu_kernels.muro", out: dir)
    files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))
    assert length(files) >= 7

    root = Path.expand("test/support/naga_validate")

    {out, status} =
      System.cmd(
        "cargo",
        ["run", "--quiet", "--release", "--locked", "--" | files],
        cd: root,
        stderr_to_stdout: true
      )

    assert status == 0, out
  end

  defp u32(n), do: {:word, :u32, n}

  defp vec(words) do
    Enum.reduce(Enum.reverse(words), {:con, "Vec", "vnil", []}, fn w, tail ->
      {:con, "Vec", "vcons", [{:nat, vlen(tail)}, {:word, :u32, w}, tail]}
    end)
  end

  defp kernel_src(text, name) do
    marker = "// kernel #{name}\n"
    [_, rest] = String.split(text, marker, parts: 2)
    [src | _] = String.split(rest, "\n// kernel ", parts: 2)
    src
  end

  defp kernels_image do
    {:ok, book} = Muro.Load.file("examples/gpu_kernels.muro")
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, funs} = Muro.IR.elaborate(book, closures: true)
    funs
  end

  defp ev(funs, name, args) do
    assert {:ok, value} = Muro.IR.Eval.call(funs, name, args, fuel: 2_000_000)
    flatten(value)
  end

  defp vec8(words) do
    Enum.reduce(Enum.reverse(words), {:con, "Vec", "vnil", []}, fn w, tail ->
      {:con, "Vec", "vcons", [{:nat, vlen(tail)}, {:word, :u8, w}, tail]}
    end)
  end

  defp vlen({:con, "Vec", "vnil", []}), do: 0
  defp vlen({:con, "Vec", "vcons", [{:nat, n}, _, _]}), do: n + 1

  defp flatten({:word, _, n}), do: [n]
  defp flatten({:con, "Vec", "vnil", []}), do: []

  defp flatten({:con, "Vec", "vcons", [_, {:word, _, w}, tail]}) do
    [w | flatten(tail)]
  end

  defp refuse(src) do
    dir = tmp("book")
    path = Path.join(dir, "b.muro")
    File.write!(path, src)
    refuse_path(path)
  end

  defp refuse_path(path) do
    case Muro.emit_wgsl(path) do
      {:ok, text} when is_binary(text) -> text
      other -> flunk("emit failed: #{inspect(other)}")
    end
  end

  defp law_reason(op) do
    book = erased("examples/gpu_kernels.muro")
    saxpy = Enum.find(book, &(&1.name == "saxpy"))
    kernels = Muro.Emit.Wgsl.kernels([%{saxpy | body: {:word, op, []}}])
    kernel = Enum.find(kernels, &(&1.name == "saxpy"))
    kernel.reason
  end

  # `step` checks as the identity. The emitter then sees a body that calls
  # `step`. The checker would refuse that body (`recursive call does not
  # descend`), so this entry is the emitter's own recursion refusal.
  defp recurse_reason do
    src = """
    import "std:gpu.muro"
    def step : run Π (x : U32) → U32 :=
      λ (x : U32) → x
    def loop : run Π (-n : Nat) → Π (xs : Vec U32 n) → Vec U32 n :=
      λ (-n : Nat) → λ (xs : Vec U32 n) →
        gmap U32 U32 n (λ (x : U32) → step x) xs
    """

    path = Path.join(tmp("rec"), "rec.muro")
    File.write!(path, src)
    book = erased(path)

    book =
      Enum.map(book, fn
        %{name: "step", body: {:lam, q, ty, name, {:var, name}}} = defn ->
          %{defn | body: {:lam, q, ty, name, {:app, {:var, "step"}, {:var, name}}}}

        other ->
          other
      end)

    kernel = Enum.find(Muro.Emit.Wgsl.kernels(book), &(&1.name == "loop"))
    kernel.reason
  end

  defp erased(path) do
    {:ok, loaded} = Muro.Load.file(path)
    loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
  end

  defp tmp(tag) do
    dir = Path.join(System.tmp_dir!(), "muro_wgsl_#{tag}_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    dir
  end
end
