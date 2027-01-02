defmodule Muro.EmitWgslTest do
  use ExUnit.Case, async: false

  @kernels ~w(
    saxpy shift1 ident sum32 prefixes iota
    capMap capLet capGather capReduce capScan capFree capFreeAdd
    inc8 sum8 prefixes8 prod32 mask32
    mapShr mapShl mapShr8 sumShr prefixesShr sumShl prefixesShl
  )

  @nz_sizes [0, 1, 3, 63, 64, 65, 127, 128, 129, 192, 255, 256, 257, 4096, 4097, 8192]

  test "gpu_kernels.muro is the scalar fragment" do
    assert {:ok, text} = Muro.emit_wgsl("examples/gpu_kernels.muro")

    for name <- @kernels do
      assert text =~ "// kernel #{name}\n", "missing kernel #{name}"
      refute text =~ "// refused #{name}:", "refused #{name}"
    end

    assert text =~
             "// The WGSL backend is trusted generated code, covered by emit tests. There is no verified compilation."

    assert text =~ "muro_ix >= params.n"
    assert text =~ "if (muro_g >= muro_groups(params.n)) { return; }"
    assert text =~ "let muro_ix = muro_g * 64u + lid.x;"
    assert guard_before_multiply?(text)
    assert text =~ "fn muro_shr_32"
    assert text =~ "if (amount >= 32u) { return 0u; }"
    assert text =~ "op(smem[lid.x], smem[lid.x + offset])"
    assert text =~ "op(a[lid.x - offset], a[lid.x])"
    assert text =~ "pub mod muro__sessions"
    refute text =~ "unsafe"
    refute text =~ "gid.x >= params.n"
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

  test "the schedule test entry keeps left then right and uses the identity" do
    op = "fn op(a: u32, b: u32) -> u32 { if (b == 0u) { return a; } return b; }\n"
    sch = Muro.Emit.Wgsl.emit_schedule_for_test(op, "0u")
    assert sch.reduce =~ "op(smem[lid.x], smem[lid.x + offset])"
    assert sch.scan =~ "op(a[lid.x - offset], a[lid.x])"
    assert sch.scan_tile =~ "op(a[lid.x - offset], a[lid.x])"
    assert sch.scan_add =~ "op(pref, vals[muro_ix])"
    refute sch.reduce =~ "op(smem[lid.x + offset], smem[lid.x])"
    assert sch.reduce =~ "var mine: u32 = 0u;"
    assert sch.scan_add =~ "var pref: u32 = 0u;"

    seven = Muro.Emit.Wgsl.emit_schedule_for_test(op, "7u")
    assert seven.reduce =~ "var mine: u32 = 7u;"
    assert seven.scan_tile =~ "var mine: u32 = 7u;"
    assert seven.scan_add =~ "var pref: u32 = 7u;"
    refute seven.reduce =~ "params.identity"

    assert_raise ArgumentError, ~r/u32 literal/, fn ->
      Muro.Emit.Wgsl.emit_schedule_for_test(op, "params.identity")
    end

    assert_raise ArgumentError, ~r/u32 literal/, fn ->
      Muro.Emit.Wgsl.emit_schedule_for_test(op, "0")
    end
  end

  test "the generated crate names the argument-order probe" do
    dir = tmp("crate")
    assert {:ok, paths} = Muro.emit_wgsl("examples/gpu_kernels.muro", out: dir)
    lib = File.read!(Path.join(dir, "src/lib.rs"))

    assert lib =~
             "// The WGSL backend is trusted generated code, covered by emit tests. There is no verified compilation."

    shader = File.read!(Path.join(dir, "kernels/sum32.wgsl"))

    assert shader =~
             "// The WGSL backend is trusted generated code, covered by emit tests. There is no verified compilation."

    assert lib =~ "pub fn last_nonzero_for_test"
    assert lib =~ "pub fn last_nonzero_scan_for_test"
    assert lib =~ "if (b == 0u) { return a; }"
    assert lib =~ "fn read_before_wait"
    assert lib =~ "fn double_free"
    assert lib =~ "fn use_after_free"
    assert lib =~ "dispatch_workgroups(gx, gy, 1)"
    assert lib =~ "create_bind_group_layout"
    assert lib =~ "GpuError::Poll"
    assert lib =~ "const WORKGROUP: u32 = 64;"
    assert lib =~ "const MAX_GROUPS: u32 = 65535;"
    assert lib =~ "Result<Vec<u32>, GpuError>"
    refute lib =~ "timeout: None"
    refute lib =~ ".expect(\"wait"
    refute lib =~ ".expect(\"poll"
    refute lib =~ ".expect(\"map the staging"
    assert lib =~ "pub fn capGather(gpu: &Gpu, xs: &[u32]) -> Result<Vec<u32>, GpuError>"
    assert lib =~ "u32::try_from(xs.len()).expect(\"capGather: length fits in u32\")"
    assert Enum.any?(paths, &String.ends_with?(&1, "sum32.wgsl"))
    assert Enum.any?(paths, &String.ends_with?(&1, "prefixes_add.wgsl"))
    assert Enum.any?(paths, &String.ends_with?(&1, "sum8.wgsl"))
    assert Enum.any?(paths, &String.ends_with?(&1, "prefixes8_add.wgsl"))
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

    # divi and remi inside gmap/gzip/ggen now lower through the structured WGSL path.
    for expr <- [
          "(match (divi x (toU32 2)) motive (λ _ → U32) | wsome y => y | wnone => toU32 0)",
          "(match (remi x (toU32 2)) motive (λ _ → U32) | wsome y => y | wnone => toU32 0)"
        ] do
      text =
        refuse("""
        import "std:gpu.muro"
        def okDiv : run Π (-n : Nat) → Π (xs : Vec U32 n) → Vec U32 n :=
          λ (-n : Nat) → λ (xs : Vec U32 n) →
            gmap U32 U32 n (λ (x : U32) → #{expr}) xs
        """)

      assert text =~ "// kernel okDiv\n", text
      refute text =~ "// refused okDiv:", text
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

  @f32_kernels ~w(saxpy clamp lower leq inv scale quot neg1 identf halves negz)

  test "F32 element kernels are array<f32> shaders" do
    assert {:ok, text} = emit_src(f32_book())

    for name <- @f32_kernels do
      assert text =~ "// kernel #{name}\n", "missing kernel #{name}"
      refute text =~ "// refused #{name}:", "refused #{name}"
      src = kernel_src(text, name)
      assert src =~ "array<f32>", name
      refute src =~ ~r/(^|[^0-9])\d+\.\d+/, name
    end

    saxpy = kernel_src(text, "saxpy")
    assert saxpy =~ "bitcast<f32>(params.s_a)"
    assert saxpy =~ "(bitcast<f32>(params.s_a) * xs[muro_ix])"
    assert saxpy =~ "out[muro_ix] ="

    clamp = kernel_src(text, "clamp")
    assert clamp =~ "bitcast<f32>(0x00000000u)"
    assert clamp =~ "bitcast<f32>(0x3F800000u)"
    assert clamp =~ "min("
    assert clamp =~ "max("

    lower = kernel_src(text, "lower")
    assert lower =~ "select(bitcast<f32>(0x3F800000u), ys[muro_ix],"
    assert lower =~ "<"
    assert kernel_src(text, "leq") =~ "<="
    assert kernel_src(text, "inv") =~ "inverseSqrt("
    assert kernel_src(text, "scale") =~ " * "
    assert kernel_src(text, "quot") =~ " / "
    assert kernel_src(text, "neg1") =~ "(-("
    assert kernel_src(text, "halves") =~ "bitcast<f32>(0x3DCCCCCDu)"
    assert kernel_src(text, "negz") =~ "bitcast<f32>(0x80000000u)"
    assert kernel_src(text, "identf") =~ "xs[muro_ix]"

    refute text =~ "fn reduce_tile"
    refute text =~ "fn scan_tile"
    refute text =~ "fn scan_add"
    refute text =~ "unsafe"
  end

  test "the F32 host crate copies bytes and keeps the U32 job" do
    dir = tmp("f32crate")
    assert {:ok, _} = emit_src(f32_book(), dir)
    lib = File.read!(Path.join(dir, "src/lib.rs"))

    assert lib =~
             "pub fn saxpy(gpu: &Gpu, a: f32, xs: &[f32], ys: &[f32]) -> Result<Vec<f32>, GpuError>"

    assert lib =~ "f32_word(a)"
    assert lib =~ "f32_words(xs)"
    assert lib =~ "f32_words(ys)"
    assert lib =~ ".map(words_f32)"
    assert lib =~ "u32::from_le_bytes(x.to_le_bytes())"
    assert lib =~ "f32::from_le_bytes(w.to_le_bytes())"
    assert lib =~ "pub fn identf(gpu: &Gpu, xs: &[f32]) -> Result<Vec<f32>, GpuError>"
    assert lib =~ "pub fn halves(gpu: &Gpu, n: u64) -> Result<Vec<f32>, GpuError>"
    refute lib =~ "unsafe"
    refute lib =~ "bytemuck"
    refute lib =~ "transmute"

    u32 = tmp("u32crate")
    assert {:ok, _} = Muro.emit_wgsl("examples/gpu_kernels.muro", out: u32)
    u32_lib = File.read!(Path.join(u32, "src/lib.rs"))
    assert u32_lib =~ "Result<Vec<u32>, GpuError>"
    refute u32_lib =~ "fn f32_word"
    refute u32_lib =~ "Vec<f32>"
  end

  test "greduce and gscan of F32 are named refusals" do
    reduce = %{
      name: "bad_reduce",
      mode: :run,
      type: :f32ty,
      body:
        {:lam, :erased, :nat, "n",
         {:lam, :affine, {:app, {:app, {:var, "Vec"}, :f32ty}, {:var, "n"}}, "xs",
          {:app, {:app, {:app, {:app, {:var, "greduce"}, :f32ty}, {:var, "n"}}, {:var, "m"}},
           {:var, "xs"}}}}
    }

    scan = %{
      name: "bad_scan",
      mode: :run,
      type: {:var, "U32"},
      body:
        {:lam, :erased, :nat, "n",
         {:lam, :affine, {:app, {:app, {:var, "Vec"}, {:var, "U32"}}, {:var, "n"}}, "xs",
          {:app, {:app, {:app, {:var, "gscan"}, {:var, "n"}}, {:f32, :fadd, []}}, {:var, "xs"}}}}
    }

    index = %{
      name: "bad_index",
      mode: :run,
      type: :f32ty,
      body:
        {:lam, :affine, :nat, "n",
         {:lam, :affine, {:app, {:app, {:var, "Vec"}, :f32ty}, {:var, "n"}}, "xs",
          {:app,
           {:app, {:app, {:app, {:var, "ggatherf"}, {:var, "n"}}, {:var, "n"}}, {:var, "xs"}},
           {:lam, :affine, :nat, "i", {:f32, :fadd, []}}}}}
    }

    kernels = Muro.Emit.Wgsl.kernels([reduce, scan, index])
    assert kernel_reason(kernels, "bad_reduce") == "greduce is outside the F32 fragment"
    assert kernel_reason(kernels, "bad_scan") == "gscan is outside the F32 fragment"

    assert kernel_reason(kernels, "bad_index") ==
             "non-scalar body is outside the U32 fragment"
  end

  test "--out is only valid with wgsl" do
    assert {:raise, "", "--out is only valid with --backend wgsl or --backend rattle"} =
             Muro.CLI.Emit.run(["examples/vec.muro", "--backend", "rust", "--out", "out"])

    assert {:ok, text, ""} =
             Muro.CLI.Emit.run(["examples/gpu_kernels.muro", "--backend", "wgsl"])

    assert text =~ "// kernel saxpy\n"
  end

  test "naga validates every emitted kernel" do
    dir = tmp("kernels")
    assert {:ok, paths} = Muro.emit_wgsl("examples/gpu_kernels.muro", out: dir)
    files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))
    assert length(files) >= 7

    for name <- @kernels do
      assert Enum.any?(files, &String.ends_with?(&1, "/#{name}.wgsl")), "missing #{name}.wgsl"
    end

    op = "fn op(a: u32, b: u32) -> u32 { if (b == 0u) { return a; } return b; }\n"
    sch = Muro.Emit.Wgsl.emit_schedule_for_test(op, "0u")

    schedule =
      for {name, src} <- [
            {"nz_reduce", sch.reduce},
            {"nz_scan", sch.scan_tile},
            {"nz_add", sch.scan_add}
          ] do
        path = Path.join(dir, name <> ".wgsl")
        File.write!(path, src)
        path
      end

    root = Path.expand("test/support/naga_validate")

    {out, status} =
      System.cmd(
        "cargo",
        ["run", "--quiet", "--release", "--locked", "--" | files ++ schedule],
        cd: root,
        stderr_to_stdout: true
      )

    assert status == 0, out
  end

  test "naga validates the F32 element kernels" do
    dir = tmp("f32naga")
    assert {:ok, paths} = emit_src(f32_book(), dir)
    files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))

    for name <- @f32_kernels do
      assert Enum.any?(files, &String.ends_with?(&1, "/#{name}.wgsl")), "missing #{name}.wgsl"
    end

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

  test "gfold2 is a sequential F32 loop and a pair let stays inlined on element kernels" do
    assert {:ok, text} = emit_src(fold_book())
    src = kernel_src(text, "pullX")
    assert src =~ "array<f32>"
    assert src =~ "var muro_acc: f32 = bitcast<f32>(0x00000000u);"
    assert src =~ "var muro_j: u32 = 0u;"
    assert src =~ "if (muro_j >= params.n) { break; }"
    assert src =~ "let dx = (xs[muro_j] - xs[muro_ix]);"
    assert src =~ "let dy = (ys[muro_j] - ys[muro_ix]);"
    assert src =~ "let inv = inverseSqrt("

    assert src =~
             "muro_acc = (muro_acc + (bitcast<f32>(params.s_g) * (dx * (inv * (inv * inv)))));"

    assert src =~ "out[muro_ix] = muro_acc;"
    assert length(String.split(src, "inverseSqrt")) == 2

    bare = kernel_src(text, "sumAll")
    assert bare =~ "muro_acc = (muro_acc + (xs[muro_ix] + xs[muro_j]));"
    refute bare =~ "let dx"

    # The pair let is inlined into the store. The template's own lets
    # (muro_g, muro_ix, and q inside muro_groups) stay.
    elem = kernel_src(text, "elemLet")
    assert elem =~ "out[muro_ix] = (inverseSqrt(xs[muro_ix]) + bitcast<f32>(0x3F800000u));"
    refute elem =~ "let dx"
    refute elem =~ "let dy"
    assert length(String.split(elem, "inverseSqrt")) == 2

    assert text =~ "// refused named: non-scalar body is outside the U32 fragment"
    assert text =~ "// refused idstep: F32 is outside the U32 fragment"
  end

  test "a storage name that is a WGSL keyword is prefixed" do
    text =
      refuse("""
      import "std:gpu.muro"
      def moved : run Π (-n : Nat) → Π (as : Vec U32 n) → Vec U32 n :=
        λ (-n : Nat) → λ (as : Vec U32 n) →
          gmap U32 U32 n (λ (x : U32) → addi x (toU32 1)) as
      """)

    src = kernel_src(text, "moved")
    assert src =~ "var<storage, read> buf_as: array<u32>"
    assert src =~ "buf_as[muro_ix]"
    refute src =~ "read> as:"
  end

  test "sibling fold lets, a nested lambda, and buffer names are unique" do
    dir = tmp("names")
    assert {:ok, _paths} = emit_src(name_book(), dir)
    text = File.read!(Path.join(dir, "src/lib.rs"))
    # Shaders are embedded. Read the files so the lets are not wrapped.
    read! = fn name -> File.read!(Path.join(dir, "kernels/#{name}.wgsl")) end

    shadow = read!.("shadowArg")

    assert shadow =~ "let dx = (xs[muro_j] - xs[muro_ix]);"
    assert shadow =~ "let dx_1 = (dx * dx);"
    assert shadow =~ "muro_acc = (muro_acc + (dx_1 * (ys[muro_j] - ys[muro_ix])));"
    assert length(String.split(shadow, "let dx =")) == 2
    assert unique_lets?(shadow)

    pair = read!.("shadowPair")
    assert pair =~ "let dx = (xs[muro_j] - xs[muro_ix]);"
    assert pair =~ "let dx_1 = (ys[muro_j] - ys[muro_ix]);"
    assert pair =~ "let p = (dx * dx);"
    assert pair =~ "let q = (dx_1 * dx_1);"
    assert pair =~ "muro_acc = (muro_acc + (p + q));"
    assert unique_lets?(pair)

    kw = read!.("kwPair")
    assert kw =~ "let fv = (xs[muro_j] - xs[muro_ix]);"
    assert kw =~ "let fv_1 = (ys[muro_j] - ys[muro_ix]);"
    assert kw =~ "let p = (fv * fv);"
    assert kw =~ "let q = (fv_1 * fv_1);"
    assert unique_lets?(kw)

    under = read!.("underLam")
    assert under =~ "let dx = (xs[muro_j] - xs[muro_ix]);"
    assert under =~ "muro_acc = (muro_acc + (dx * dx));"
    assert unique_lets?(under)

    nested = read!.("underPair")
    assert nested =~ "let p = (xs[muro_j] - xs[muro_ix]);"
    assert nested =~ "let q = (ys[muro_j] - ys[muro_ix]);"
    assert nested =~ "muro_acc = (muro_acc + (p + q));"
    refute nested =~ "let p = (xs[muro_j] - xs[muro_ix]);\n        let p ="

    arms = read!.("underMatch")
    assert arms =~ "let dx = (xs[muro_j] - xs[muro_ix]);"
    assert arms =~ "let dy = (ys[muro_j] - ys[muro_ix]);"
    assert arms =~ "let p = dx;"
    assert arms =~ "let p_1 = dy;"

    assert arms =~
             "muro_acc = (muro_acc + select((p_1 * p_1), (p * p), (dx < dy)));"

    assert unique_lets?(arms)

    helped = read!.("underHelp")
    assert helped =~ "let v_0_2 = (xs[muro_j] - xs[muro_ix]);"
    assert helped =~ "muro_acc = (muro_acc + (v_0_2 * v_0_2));"
    assert length(String.split(helped, "xs[muro_j] - xs[muro_ix]")) == 2

    buf = read!.("shadowBuf")
    assert buf =~ "let xs_1 = (xs[muro_j] - xs[muro_ix]);"
    assert buf =~ "muro_acc = (muro_acc + (xs_1 * xs_1));"
    assert unique_lets?(buf)

    same = read!.("sameXs")
    assert same =~ "var<storage, read> xs: array<f32>;"
    refute same =~ "xs_1"
    assert same =~ "muro_acc = (muro_acc + (xs[muro_ix] + xs[muro_j]));"
    assert length(Regex.scan(~r/var<storage, read>/, same)) == 1
    assert text =~ "pub fn sameXs(gpu: &Gpu, xs: &[f32])"
    assert text =~ "inputs: vec![f32_words(xs)],"

    clash = read!.("clash")
    assert clash =~ "var<storage, read> buf_as: array<u32>;"
    assert clash =~ "var<storage, read> buf_as_1: array<u32>;"
    assert clash =~ "out[muro_ix] = (buf_as[muro_ix] + buf_as_1[muro_ix]);"
    assert text =~ "pub fn clash(gpu: &Gpu, as_k: &[u32], buf_as: &[u32])"
    assert text =~ "inputs: vec![as_k.to_vec(), buf_as.to_vec()],"

    hit = read!.("hitOut")
    assert hit =~ "var<storage, read> out_1: array<u32>;"
    assert hit =~ "var<storage, read_write> out: array<u32>;"
    assert hit =~ "out[muro_ix] = (out_1[muro_ix] + 1u);"
    assert text =~ "pub fn hitOut(gpu: &Gpu, out: &[u32])"
    assert text =~ "inputs: vec![out.to_vec()],"

    files = Path.join(dir, "kernels/*.wgsl") |> Path.wildcard()
    assert files != []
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

  test "a fold let or scalar field that would hide a WGSL name is freshened" do
    dir = tmp("avoid")
    assert {:ok, _paths} = emit_src(avoid_book(), dir)
    text = File.read!(Path.join(dir, "src/lib.rs"))
    read! = fn name -> File.read!(Path.join(dir, "kernels/#{name}.wgsl")) end

    clamp = read!.("clampMM")
    assert clamp =~ "let min_1 = bitcast<f32>(0x00000000u);"
    assert clamp =~ "let max_1 = bitcast<f32>(0x3F800000u);"
    assert clamp =~ "muro_acc = min(max(muro_acc, min_1), max_1);"
    refute clamp =~ "let min ="
    refute clamp =~ "let max ="

    bit = read!.("nameBit")
    assert bit =~ "let bitcast_1 = bitcast<f32>(0x3F800000u);"
    assert bit =~ "muro_acc = (muro_acc + (bitcast_1 + bitcast<f32>(0x40000000u)));"
    refute bit =~ "let bitcast ="

    sel = read!.("nameSel")
    assert sel =~ "let select_1 = (xs[muro_j] - xs[muro_ix]);"

    assert sel =~
             "muro_acc = (muro_acc + select(bitcast<f32>(0x3F800000u), select_1, (select_1 < bitcast<f32>(0x00000000u))));"

    refute sel =~ "let select ="

    inv = read!.("nameInv")
    assert inv =~ "let inverseSqrt_1 = (xs[muro_j] - xs[muro_ix]);"

    assert inv =~
             "muro_acc = (muro_acc + (inverseSqrt_1 * inverseSqrt(bitcast<f32>(0x40800000u))));"

    refute inv =~ "let inverseSqrt ="

    use_min = read!.("useMin")
    assert use_min =~ "let min_1 = bitcast<f32>(0x3F800000u);"
    assert use_min =~ "muro_acc = (muro_acc + min_1);"
    refute use_min =~ "let min ="

    abs = read!.("nameAbs")
    assert abs =~ "let abs_1 = bitcast<f32>(0x3F800000u);"
    assert abs =~ "let clamp_1 = bitcast<f32>(0x00000000u);"
    assert abs =~ "muro_acc = ((muro_acc + abs_1) + clamp_1);"
    refute abs =~ "let abs ="
    refute abs =~ "let clamp ="

    arms = read!.("armMin")
    assert arms =~ "let dx = (xs[muro_j] - xs[muro_ix]);"
    assert arms =~ "let dy = (ys[muro_j] - ys[muro_ix]);"
    assert arms =~ "let min_1 = bitcast<f32>(0x00000000u);"
    assert arms =~ "let min_2 = bitcast<f32>(0x3F800000u);"

    assert arms =~
             "muro_acc = (muro_acc + select(min(min_2, dy), min(min_1, dx), (dx < dy)));"

    refute arms =~ "let min ="

    pair = read!.("pairMM")
    assert pair =~ "let min_1 = bitcast<f32>(0x00000000u);"
    assert pair =~ "let max_1 = bitcast<f32>(0x3F800000u);"
    assert pair =~ "muro_acc = min(max(muro_acc, min_1), max_1);"

    flat = read!.("flat2")
    assert flat =~ "let a = (xs[muro_j] - xs[muro_ix]);"
    assert flat =~ "let b = (ys[muro_j] - ys[muro_ix]);"
    assert flat =~ "muro_acc = (muro_acc + ((a * a) + b));"
    refute text =~ "refused flat2"

    typed = read!.("nameType")
    assert typed =~ "let type_1 = bitcast<f32>(0x3F800000u);"
    assert typed =~ "muro_acc = (muro_acc + type_1);"
    refute typed =~ "let type ="
    refute typed =~ "let fv ="

    both = read!.("bothMin")
    assert both =~ "var<storage, read> min_1: array<f32>;"
    assert both =~ "let min_2 = bitcast<f32>(0x00000000u);"
    assert both =~ "muro_acc = min(max(muro_acc, min_2), bitcast<f32>(0x3F800000u));"
    refute both =~ "var<storage, read> min:"
    refute both =~ "let min ="
    assert text =~ "pub fn bothMin(gpu: &Gpu, min: &[f32], ys: &[f32])"

    for name <-
          ~w(clampMM nameBit nameSel nameInv useMin nameAbs armMin pairMM flat2 nameType bothMin) do
      assert unique_lets?(read!.(name)), "#{name} redeclares a let"
    end

    as_s = read!.("scAsS")
    assert as_s =~ "s_s: u32,"
    assert as_s =~ "s_s_1: u32,"

    assert as_s =~
             "out[muro_ix] = ((bitcast<f32>(params.s_s) * xs[muro_ix]) + bitcast<f32>(params.s_s_1));"

    assert length(String.split(as_s, "s_s: u32")) == 2
    assert text =~ "pub fn scAsS(gpu: &Gpu, as_k: f32, s: f32, xs: &[f32])"
    assert text =~ "scalars: vec![f32_word(as_k), f32_word(s)],"

    as_fn = read!.("scAsFn")

    assert as_fn =~
             "out[muro_ix] = ((bitcast<f32>(params.s_s) * xs[muro_ix]) + bitcast<f32>(params.s_s_1));"

    assert text =~ "pub fn scAsFn(gpu: &Gpu, as_k: f32, fn_k: f32, xs: &[f32])"
    assert text =~ "scalars: vec![f32_word(as_k), f32_word(fn_k)],"

    fn_s = read!.("scFnS")

    assert fn_s =~
             "out[muro_ix] = ((bitcast<f32>(params.s_s) * xs[muro_ix]) + bitcast<f32>(params.s_s_1));"

    assert text =~ "pub fn scFnS(gpu: &Gpu, fn_k: f32, s: f32, xs: &[f32])"
    assert text =~ "scalars: vec![f32_word(fn_k), f32_word(s)],"

    lone = read!.("scAs")
    assert lone =~ "s_s: u32,"
    assert lone =~ "out[muro_ix] = (bitcast<f32>(params.s_s) * xs[muro_ix]);"
    refute lone =~ "s_s_1"
    assert text =~ "pub fn scAs(gpu: &Gpu, as_k: f32, xs: &[f32])"
    assert text =~ "scalars: vec![f32_word(as_k)],"

    many = read!.("scMany")

    assert many =~ """
               n: u32,
               s_s: u32,
               s_s_1: u32,
               s_s_2: u32,
               s_s_3: u32,
           """

    assert many =~
             "out[muro_ix] = (((bitcast<f32>(params.s_s) * xs[muro_ix]) + bitcast<f32>(params.s_s_1)) + (bitcast<f32>(params.s_s_2) + bitcast<f32>(params.s_s_3)));"

    assert text =~ "pub fn scMany(gpu: &Gpu, as_k: f32, fn_k: f32, if_k: f32, s: f32, xs: &[f32])"

    assert text =~
             "scalars: vec![f32_word(as_k), f32_word(fn_k), f32_word(if_k), f32_word(s)],"

    chain = read!.("scChain")
    assert chain =~ "s_s: u32,"
    assert chain =~ "s_s_1: u32,"
    assert chain =~ "s_s_1_1: u32,"

    assert chain =~
             "out[muro_ix] = (((bitcast<f32>(params.s_s) * xs[muro_ix]) + bitcast<f32>(params.s_s_1)) + bitcast<f32>(params.s_s_1_1));"

    assert text =~ "pub fn scChain(gpu: &Gpu, as_k: f32, fn_k: f32, s_1: f32, xs: &[f32])"
    assert text =~ "scalars: vec![f32_word(as_k), f32_word(fn_k), f32_word(s_1)],"

    scn = read!.("scN")
    assert scn =~ "n: u32,"
    assert scn =~ "s_n: u32,"
    assert scn =~ "out[muro_ix] = (bitcast<f32>(params.s_n) * xs[muro_ix]);"
    assert scn =~ "muro_ix >= params.n"
    assert text =~ "pub fn scN(gpu: &Gpu, n: f32, xs: &[f32])"
    assert text =~ "scalars: vec![f32_word(n)],"

    elem = read!.("elemMin")
    assert elem =~ "out[muro_ix] = min(xs[muro_ix], bitcast<f32>(0x00000000u));"
    refute elem =~ "let min"

    buf = read!.("bufMin")
    assert buf =~ "var<storage, read> min_1: array<f32>;"
    assert buf =~ "out[muro_ix] = min(min_1[muro_ix], bitcast<f32>(0x00000000u));"
    refute buf =~ "var<storage, read> min:"
    assert text =~ "pub fn bufMin(gpu: &Gpu, min: &[f32])"
    assert text =~ "inputs: vec![f32_words(min)],"

    store = read!.("bufStore")
    assert store =~ "var<storage, read> storage_1: array<u32>;"
    assert store =~ "out[muro_ix] = (storage_1[muro_ix] + 1u);"
    refute store =~ "var<storage, read> storage:"
    assert text =~ "pub fn bufStore(gpu: &Gpu, storage: &[u32])"
    assert text =~ "inputs: vec![storage.to_vec()],"

    readb = read!.("bufRead")
    assert readb =~ "var<storage, read> read_1: array<u32>;"
    assert readb =~ "out[muro_ix] = (read_1[muro_ix] + 1u);"
    refute readb =~ "var<storage, read> read:"
    assert text =~ "pub fn bufRead(gpu: &Gpu, read: &[u32])"
    assert text =~ "inputs: vec![read.to_vec()],"

    kw = read!.("kwRed")
    assert kw =~ "fn op(a: u32, a_1: u32) -> u32 {\n    return (a + a_1);\n}"
    refute kw =~ "fn op(a: u32, a: u32)"

    min_red = read!.("minRed")
    assert min_red =~ "fn op(min_1: u32, max_1: u32) -> u32 {\n    return (min_1 + max_1);\n}"
    refute min_red =~ "fn op(min: u32, max: u32)"

    files = Path.join(dir, "kernels/*.wgsl") |> Path.wildcard()
    assert files != []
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

  test "a curried fold argument keeps the outer binding the binder shadows" do
    dir = tmp("capture")
    assert {:ok, _paths} = emit_src(capture_book(), dir)
    text = File.read!(Path.join(dir, "src/lib.rs"))
    read! = fn name -> File.read!(Path.join(dir, "kernels/#{name}.wgsl")) end
    lane = %{xs: 3.0, ys: 0.0, scalars: %{}}
    with_g = %{xs: 0.0, ys: 0.0, scalars: %{"s_g" => 5.0}}
    flat = read!.("flatLane")
    nest = read!.("nestLane")
    helped = read!.("helpLane")
    cont = read!.("contLane")
    earlier = read!.("letLane")
    scalar = read!.("scalarFold")
    scalar_nest = read!.("scalarNest")
    scalar_help = read!.("scalarHelp")
    pair = read!.("pairLane")
    outer = read!.("pairOuter")
    arm = read!.("armLane")
    three = read!.("threeLane")
    under = read!.("underOp")
    zero_help = read!.("zeroHelp")

    assert flat =~ "let b = xs[muro_ix];"
    refute flat =~ "let b = a;"
    assert nest =~ "let b = a;"
    assert helped =~ "xs[muro_ix]"
    refute helped =~ "let b ="
    assert cont =~ "let b = t;"
    assert earlier =~ "let q = p;"
    refute earlier =~ "let q = p_1;"
    assert scalar =~ "let b = bitcast<f32>(params.s_g);"
    refute scalar =~ "let b = g_1;"
    assert scalar_nest =~ "let b = g_1;"
    assert scalar_help =~ "params.s_g"
    assert pair =~ "let b = a;"
    assert pair =~ "let q = a;"
    assert outer =~ "let b = xs[muro_ix];"
    assert arm =~ "let b = a;"
    assert arm =~ "let b_1 = a;"
    assert three =~ "let b = a;"
    assert three =~ "let c = a;"
    assert under =~ "let b = xs[muro_ix];"
    assert zero_help =~ "bitcast<f32>(params.s_g)"

    for src <- [
          flat,
          nest,
          helped,
          cont,
          earlier,
          scalar,
          scalar_nest,
          scalar_help,
          pair,
          outer,
          arm,
          three,
          under,
          zero_help
        ] do
      assert unique_lets?(src)
    end

    four = checked_f32(flat_redex(), 4.0)
    two = checked_f32(nest_redex(), 2.0)
    nine = checked_f32(scalar_redex(), 9.0)
    six = checked_f32(nest_scalar_redex(), 6.0)
    seven = checked_f32(three_redex(), 7.0)

    assert fold_lane(flat, lane) == four
    assert fold_lane(helped, lane) == four
    assert fold_lane(cont, lane) == four
    assert fold_lane(earlier, lane) == four
    assert fold_lane(outer, lane) == four
    assert fold_lane(arm, lane) == four
    assert fold_lane(under, lane) == four
    assert fold_lane(nest, lane) == two
    assert fold_lane(three, lane) == seven
    assert fold_lane(pair, lane) == seven
    assert fold_lane(scalar, with_g) == nine
    assert fold_lane(scalar_help, with_g) == nine
    assert fold_lane(scalar_nest, with_g) == six
    assert fold_lane(zero_help, with_g) == nine
    assert four != two
    assert nine != six

    assert text =~ "pub fn scalarFold(gpu: &Gpu, g: f32, xs: &[f32], ys: &[f32])"
    assert text =~ "scalars: vec![f32_word(g)],"
    assert text =~ "// refused zeroLam: non-scalar body is outside the U32 fragment"
    assert text =~ "// refused zeroWrap: non-scalar body is outside the U32 fragment"
    refute File.exists?(Path.join(dir, "kernels/zeroLam.wgsl"))
    refute File.exists?(Path.join(dir, "kernels/zeroWrap.wgsl"))

    files = Path.join(dir, "kernels/*.wgsl") |> Path.wildcard()
    assert files != []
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

  test "naga validates a gfold2 kernel" do
    dir = tmp("foldnaga")
    assert {:ok, paths} = emit_src(fold_book(), dir)
    files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))
    assert Enum.any?(files, &String.ends_with?(&1, "/pullX.wgsl"))
    assert Enum.any?(files, &String.ends_with?(&1, "/sumAll.wgsl"))

    lib = File.read!(Path.join(dir, "src/lib.rs"))
    # The erased length is not a Rust argument. The buffer carries n.
    assert lib =~ "pub fn pullX(gpu: &Gpu, g: f32, eps: f32, xs: &[f32], ys: &[f32])"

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

  test "lone underscore and double-underscore Muro names emit valid WGSL identifiers" do
    dir = tmp("ident")
    muro_path = Path.join(dir, "ident.muro")
    File.write!(muro_path, underscore_ident_book())
    assert Muro.check_file(muro_path) == :ok
    assert {:ok, paths} = Muro.emit_wgsl(muro_path, out: dir)
    lib = File.read!(Path.join(dir, "src/lib.rs"))
    read! = fn name -> File.read!(Path.join(dir, "kernels/#{name}.wgsl")) end

    under_pair = read!.("underPair")
    assert under_pair =~ "let fv = (xs[muro_j] - xs[muro_ix]);"
    assert under_pair =~ "let q = (ys[muro_j] - ys[muro_ix]);"
    refute under_pair =~ "let _ ="

    two_under = read!.("twoUnder")
    assert two_under =~ "let fv = xs[muro_j];"
    assert two_under =~ "let fv_1 = ys[muro_j];"
    refute two_under =~ "let _ ="
    refute two_under =~ "let __"

    under_lam = read!.("underLam")
    assert under_lam =~ "let fv = xs[muro_j];"
    refute under_lam =~ "let _ ="

    two_under_lam = read!.("twoUnderLam")
    assert two_under_lam =~ "let fv = xs[muro_j];"
    assert two_under_lam =~ "let fv_1 = ys[muro_j];"
    refute two_under_lam =~ "let __"

    dbl_lam = read!.("dblUnderLam")
    assert dbl_lam =~ "let fv = (xs[muro_j] - xs[muro_ix]);"
    assert dbl_lam =~ "muro_acc = (muro_acc + (fv * fv));"
    refute dbl_lam =~ "__x"

    dbl_pair = read!.("dblUnderPair")
    assert dbl_pair =~ "let fv = (xs[muro_j] - xs[muro_ix]);"
    assert dbl_pair =~ "let fv_1 = (ys[muro_j] - ys[muro_ix]);"
    assert dbl_pair =~ "muro_acc = (muro_acc + (fv + fv_1));"
    refute dbl_pair =~ "__a"
    refute dbl_pair =~ "__b"

    single_lead = read!.("singleUnderLead")
    assert single_lead =~ "let _x = (xs[muro_j] - xs[muro_ix]);"
    assert single_lead =~ "let _y = (ys[muro_j] - ys[muro_ix]);"
    assert single_lead =~ "let _x_1 = _x;"
    assert single_lead =~ "muro_acc = (muro_acc + ((_x_1 * _x_1) + _y));"

    dbl_buf = read!.("dblUnderBuf")
    assert dbl_buf =~ "var<storage, read> buf___xs: array<f32>;"
    assert dbl_buf =~ "buf___xs[muro_ix]"
    refute dbl_buf =~ "read> __xs:"

    under_buf = read!.("underBuf")
    assert under_buf =~ "var<storage, read> buf__: array<f32>;"
    assert under_buf =~ "buf__[muro_ix]"
    refute under_buf =~ "read> _:"
    assert lib =~ "pub fn underBuf(gpu: &Gpu, arg: &[f32])"
    assert lib =~ "inputs: vec![f32_words(arg)],"

    under_and_buf = read!.("underAndBuf")
    assert under_and_buf =~ "var<storage, read> buf__: array<f32>;"
    assert under_and_buf =~ "var<storage, read> buf___1: array<f32>;"
    assert under_and_buf =~ "(buf__[muro_ix] + buf___1[muro_ix])"

    dbl_red = read!.("dblRed")
    assert dbl_red =~ "fn op(a: u32, b: u32) -> u32 {\n    return (a + b);\n}"
    refute dbl_red =~ "__a"
    refute dbl_red =~ "__b"

    under_red = read!.("underRed")
    assert under_red =~ "fn op(a: u32, b: u32) -> u32 {\n    return (a + b);\n}"

    files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))
    assert length(files) == 12

    for file <- files do
      src = File.read!(file)
      refute src =~ ~r/\blet\s+(_|__[A-Za-z0-9_]*)\s*=/, "invalid let in #{file}"
      refute src =~ ~r/var<storage,\s*read>\s+(_|__[A-Za-z0-9_]*)\s*:/, "invalid buf in #{file}"
      refute src =~ ~r/fn op\([^)]*\b(_|__[A-Za-z0-9_]*)\s*:/, "invalid op param in #{file}"
    end

    root = Path.expand("test/support/naga_validate")

    {out, status} =
      System.cmd(
        "cargo",
        ["run", "--quiet", "--release", "--locked", "--" | files],
        cd: root,
        stderr_to_stdout: true
      )

    assert status == 0, out
    cargo_check_crate(dir)
  end

  test "duplicate parameters and underscore scalars emit distinct Params fields and valid host signatures" do
    dir = tmp("dupparams")
    muro_path = Path.join(dir, "dup.muro")
    File.write!(muro_path, dup_param_book())
    assert Muro.check_file(muro_path) == :ok
    assert {:ok, paths} = Muro.emit_wgsl(muro_path, out: dir)
    lib = File.read!(Path.join(dir, "src/lib.rs"))
    read! = fn name -> File.read!(Path.join(dir, "kernels/#{name}.wgsl")) end

    single_under = read!.("singleUnderScalar")
    assert single_under =~ "s_s: u32,"
    assert single_under =~ "out[muro_ix] = (bitcast<f32>(params.s_s) + xs[muro_ix]);"
    assert lib =~ "pub fn singleUnderScalar(gpu: &Gpu, arg: f32, xs: &[f32])"
    assert lib =~ "scalars: vec![f32_word(arg)],"
    refute lib =~ "f32_word(_)"

    dup_under = read!.("dupUnderScalar")
    assert dup_under =~ "s_s: u32,"
    assert dup_under =~ "s_s_1: u32,"
    assert dup_under =~ "out[muro_ix] = (bitcast<f32>(params.s_s_1) + xs[muro_ix]);"
    assert lib =~ "pub fn dupUnderScalar(gpu: &Gpu, arg: f32, arg_1: f32, xs: &[f32])"
    assert lib =~ "scalars: vec![f32_word(arg), f32_word(arg_1)],"

    dup_named = read!.("dupNamedScalar")
    assert dup_named =~ "s_a: u32,"
    assert dup_named =~ "s_a_1: u32,"
    assert dup_named =~ "out[muro_ix] = (bitcast<f32>(params.s_a_1) + xs[muro_ix]);"
    assert lib =~ "pub fn dupNamedScalar(gpu: &Gpu, a: f32, a_1: f32, xs: &[f32])"
    assert lib =~ "scalars: vec![f32_word(a), f32_word(a_1)],"

    dup_named_fold = read!.("dupNamedScalarFold")
    assert dup_named_fold =~ "s_a: u32,"
    assert dup_named_fold =~ "s_a_1: u32,"
    assert dup_named_fold =~ "bitcast<f32>(params.s_a_1)"

    assert fold_lane(dup_named_fold, %{
             xs: 1.0,
             ys: 0.0,
             scalars: %{"s_a" => 10.0, "s_a_1" => 20.0}
           }) == 22.0

    dup_mixed = read!.("dupScalarMixed")
    assert dup_mixed =~ "s_a: u32,"
    assert dup_mixed =~ "s_a_1: u32,"
    assert dup_mixed =~ "out[muro_ix] = (bitcast<f32>(params.s_a_1) + xs[muro_ix]);"
    assert lib =~ "pub fn dupScalarMixed(gpu: &Gpu, a: u32, a_1: f32, xs: &[f32])"
    assert lib =~ "scalars: vec![a, f32_word(a_1)],"

    dup_vec = read!.("dupVec")
    assert length(Regex.scan(~r/var<storage, read>/, dup_vec)) == 1
    assert lib =~ "pub fn dupVec(gpu: &Gpu, xs: &[f32], xs_1: &[f32])"
    assert lib =~ ~s[assert_eq!(xs.len(), xs_1.len(), "dupVec: input lengths differ");]
    assert lib =~ "u32::try_from(xs_1.len()).expect(\"dupVec: length fits in u32\")"
    assert lib =~ "inputs: vec![f32_words(xs_1)],"

    dup_vec_map = read!.("dupVecMap")
    assert length(Regex.scan(~r/var<storage, read>/, dup_vec_map)) == 1
    assert lib =~ "pub fn dupVecMap(gpu: &Gpu, xs: &[f32], xs_1: &[f32])"
    assert lib =~ ~s[assert_eq!(xs.len(), xs_1.len(), "dupVecMap: input lengths differ");]
    assert lib =~ "u32::try_from(xs_1.len()).expect(\"dupVecMap: length fits in u32\")"

    assert lib =~ "pub fn dupVecMixed(gpu: &Gpu, xs: &[u32], xs_1: &[f32])"
    assert lib =~ ~s[assert_eq!(xs.len(), xs_1.len(), "dupVecMixed: input lengths differ");]

    assert lib =~ "pub fn dupVecDiffLen(gpu: &Gpu, xs: &[u32], xs_1: &[f32])"
    assert lib =~ "let _ = xs;"
    refute lib =~ ~s("dupVecDiffLen: input lengths differ")

    dup_under_vec = read!.("dupUnderVec")
    assert dup_under_vec =~ "var<storage, read> buf__: array<f32>;"
    assert lib =~ "pub fn dupUnderVec(gpu: &Gpu, arg: &[f32], arg_1: &[f32])"
    assert lib =~ "inputs: vec![f32_words(arg_1)],"

    same_xs = read!.("sameXs")
    assert length(Regex.scan(~r/var<storage, read>/, same_xs)) == 1
    assert lib =~ "pub fn sameXs(gpu: &Gpu, xs: &[f32])"

    assert lib =~
             "pub fn rustCollide(gpu: &Gpu, a_b: f32, a_b_1: f32, as_k: f32, as_k_1: f32, gpu_1: f32, n: f32, xs: &[f32])"

    assert lib =~
             "scalars: vec![f32_word(a_b), f32_word(a_b_1), f32_word(as_k), f32_word(as_k_1), f32_word(gpu_1), f32_word(n)],"

    assert lib =~ "pub fn genDupNat(gpu: &Gpu, n: u64, n_1: u64)"
    assert lib =~ "let _ = n;"
    assert lib =~ "u32::try_from(n_1).expect(\"genDupNat: length fits in u32\")"

    assert lib =~ "pub fn shadowScalarByVec(gpu: &Gpu, xs: f32, xs_1: &[f32])"
    assert lib =~ "// refused unusedVec: not a combinator kernel"
    refute File.exists?(Path.join(dir, "kernels/unusedVec.wgsl"))

    for [_, fn_name, sig] <- Regex.scan(~r/pub fn ([A-Za-z0-9_]+)\(([^)]*)\)/, lib) do
      pnames =
        sig
        |> String.split(",", trim: true)
        |> Enum.map(fn part -> part |> String.split(":", parts: 2) |> hd() |> String.trim() end)

      assert pnames == Enum.uniq(pnames),
             "duplicate Rust params in #{fn_name}: #{inspect(pnames)}"

      refute "_" in pnames, "lone underscore Rust param in #{fn_name}: #{inspect(pnames)}"
    end

    files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))
    assert length(files) == 14
    root = Path.expand("test/support/naga_validate")

    {out, status} =
      System.cmd(
        "cargo",
        ["run", "--quiet", "--release", "--locked", "--" | files],
        cd: root,
        stderr_to_stdout: true
      )

    assert status == 0, out
    cargo_check_crate(dir)
  end

  test "input-dispatched kernels assert lengths of active uploaded vectors with distinct length syntax" do
    dir = tmp("difflen")
    muro_path = Path.join(dir, "difflen.muro")
    File.write!(muro_path, diff_len_syntax_book())
    assert Muro.check_file(muro_path) == :ok
    assert {:ok, paths} = Muro.emit_wgsl(muro_path, out: dir)
    lib = File.read!(Path.join(dir, "src/lib.rs"))

    for name <- ~w(zipPlusZero foldPlusZero foldPlusZeroRight zipAliasLit foldAliasLit) do
      assert lib =~ "pub fn #{name}(gpu: &Gpu, xs: &[f32], ys: &[f32])"
      assert lib =~ ~s[assert_eq!(ys.len(), xs.len(), "#{name}: input lengths differ");]
    end

    files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))
    assert length(files) == 5
    naga_check!(files)
    cargo_check_crate(dir)
  end

  test "Rust prelude variants and crate-root const names are freshened as host parameters" do
    dir = tmp("hostreserved")
    muro_path = Path.join(dir, "hostreserved.muro")
    File.write!(muro_path, host_reserved_book())
    assert Muro.check_file(muro_path) == :ok
    assert {:ok, paths} = Muro.emit_wgsl(muro_path, out: dir)
    lib = File.read!(Path.join(dir, "src/lib.rs"))

    assert lib =~ "pub fn pErr(gpu: &Gpu, Err_1: f32, xs: &[f32])"
    assert lib =~ "scalars: vec![f32_word(Err_1)],"

    assert lib =~
             "pub fn pPrelude(gpu: &Gpu, Ok_1: f32, Err_1: f32, Some_1: f32, None_1: f32, xs: &[f32])"

    assert lib =~
             "pub fn pCrateConstsF32(gpu: &Gpu, WORKGROUP_1: f32, MAX_GROUPS_1: f32, POLL_STEP_MS_1: f32, POLL_BUDGET_MS_1: f32, LAST_NONZERO_FOR_TEST_1: f32, LAST_NONZERO_SCAN_FOR_TEST_1: f32, LAST_NONZERO_SCAN_ADD_FOR_TEST_1: f32, xs: &[f32])"

    assert lib =~
             "pub fn pCrateConstsU32(gpu: &Gpu, WORKGROUP_1: u32, MAX_GROUPS_1: u32, POLL_STEP_MS_1: u32, POLL_BUDGET_MS_1: u32, xs: &[u32])"

    assert lib =~ "pub fn pReservedVec(gpu: &Gpu, Err_1: &[f32], WORKGROUP_1: &[f32])"

    assert lib =~
             ~s[assert_eq!(WORKGROUP_1.len(), Err_1.len(), "pReservedVec: input lengths differ");]

    assert lib =~ "inputs: vec![f32_words(Err_1), f32_words(WORKGROUP_1)],"

    files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))
    assert length(files) == 5
    naga_check!(files)
    cargo_check_crate(dir)
  end

  test "shadowed compound vector lengths do not emit spurious length assertions" do
    dir = tmp("shadowlen")
    muro_path = Path.join(dir, "shadowlen.muro")
    File.write!(muro_path, shadow_compound_len_book())
    assert Muro.check_file(muro_path) == :ok

    # Muro accepts and normalizes calls whose shadowed vector has a different length.
    {:ok, loaded} = Muro.Load.file(muro_path)
    book = Muro.Prelude.for_check(loaded)
    {:ok, db} = Muro.Ast.book_to_db(book)

    for {call_name, expected} <- [
          {"callShadowLenExpr", [1.0, 2.0, 3.0]},
          {"callShadowLenExprFold", [5.0, 7.0]},
          {"callShadowPlusN1", [1.0, 2.0, 3.0]},
          {"callShadowPlusMN", [1.0, 2.0, 3.0]},
          {"callGatherShadowLenExpr", [1.0, 1.0]}
        ] do
      defn = Enum.find(db, &(Map.get(&1, :name) == call_name))
      assert {:ok, nf} = Muro.Check.normalize(db, defn.body)
      assert nf_f32_vec(nf) == expected
    end

    assert {:ok, paths} = Muro.emit_wgsl(muro_path, out: dir)
    lib = File.read!(Path.join(dir, "src/lib.rs"))
    read! = fn name -> File.read!(Path.join(dir, "kernels/#{name}.wgsl")) end

    for name <- ~w(
          shadowLenExpr shadowLenExprFold shadowPlusN1 shadowPlusMN
          shadowLocalLamLen shadowGlobalLen
        ) do
      fn_src = rust_fn_src(lib, name)
      assert fn_src =~ "pub fn #{name}(gpu: &Gpu, xs: &[f32], xs_1: &[f32])"
      assert fn_src =~ "    let _ = xs;"
      refute fn_src =~ "assert_eq!"
      assert fn_src =~ "u32::try_from(xs_1.len()).expect(\"#{name}: length fits in u32\")"
      assert fn_src =~ "inputs: vec![f32_words(xs_1)],"
    end

    fold_wgsl = read!.("shadowLenExprFold")
    assert length(Regex.scan(~r/var<storage, read>/, fold_wgsl)) == 1

    gather_fn = rust_fn_src(lib, "gatherShadowLenExpr")

    assert gather_fn =~
             "pub fn gatherShadowLenExpr(gpu: &Gpu, xs: &[f32], k: u64, xs_1: &[f32], n: u64)"

    assert gather_fn =~ "    let _ = xs;"
    assert gather_fn =~ "    let _ = k;"
    refute gather_fn =~ "assert_eq!"
    assert gather_fn =~ "u32::try_from(n).expect(\"gatherShadowLenExpr: length fits in u32\")"
    assert gather_fn =~ "inputs: vec![f32_words(xs_1)],"

    for name <- ~w(shadowAndActivePlusZero shadowZipPlusZero) do
      fn_src = rust_fn_src(lib, name)
      assert fn_src =~ "pub fn #{name}(gpu: &Gpu, xs: &[f32], xs_1: &[f32], ys: &[f32])"
      assert fn_src =~ "    let _ = xs;"
      refute fn_src =~ "assert_eq!(xs.len(),"
      assert fn_src =~ ~s[assert_eq!(ys.len(), xs_1.len(), "#{name}: input lengths differ");]
    end

    for name <- ~w(sameBinderPlusN1 shadowClosedLamLen) do
      fn_src = rust_fn_src(lib, name)
      assert fn_src =~ "pub fn #{name}(gpu: &Gpu, xs: &[f32], xs_1: &[f32])"
      assert fn_src =~ ~s[assert_eq!(xs.len(), xs_1.len(), "#{name}: input lengths differ");]
    end

    gather_same = rust_fn_src(lib, "gatherSameCompoundLen")
    assert gather_same =~ "pub fn gatherSameCompoundLen(gpu: &Gpu, k: u64, xs: &[f32])"
    assert gather_same =~ "    let _ = k;"

    assert gather_same =~
             "u32::try_from(xs.len()).expect(\"gatherSameCompoundLen: length fits in u32\")"

    files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))
    assert length(files) == 12
    naga_check!(files)
    cargo_check_crate(dir)
    run_precheck_harness!(dir, lib)
  end

  test "gather dispatch keeps live output-length Nats and refuses mismatched output lengths" do
    dir = tmp("gatherdisp")
    muro_path = Path.join(dir, "gatherdisp.muro")
    File.write!(muro_path, gather_dispatch_book())
    assert Muro.check_file(muro_path) == :ok

    {:ok, loaded} = Muro.Load.file(muro_path)
    book = Muro.Prelude.for_check(loaded)
    {:ok, db} = Muro.Ast.book_to_db(book)

    for {call_name, expected} <- [
          {"callDropHead", [20.0, 30.0]},
          {"callDropHeadZero", []},
          {"callFirstN", [10.0, 10.0]},
          {"callDropTwo", [30.0]},
          {"callFirstKWithExtra", [10.0, 10.0]},
          {"callGatherOne", [99.0, 99.0, 99.0, 99.0]},
          {"callGatherShadowOuterN", [99.0, 99.0, 99.0, 99.0]},
          {"callGatherConst4", [42.0, 42.0, 42.0, 42.0]},
          {"callGatherGrowSuc", [42.0, 42.0]}
        ] do
      defn = Enum.find(db, &(Map.get(&1, :name) == call_name))
      assert {:ok, nf} = Muro.Check.normalize(db, defn.body)
      assert nf_f32_vec(nf) == expected
    end

    for {call_name, expected} <- [
          {"callFirstNU32", [10, 10]},
          {"callCapGather", [10, 20, 30]}
        ] do
      defn = Enum.find(db, &(Map.get(&1, :name) == call_name))
      assert {:ok, nf} = Muro.Check.normalize(db, defn.body)
      assert nf_u32_vec(nf) == expected
    end

    assert {:ok, paths} = Muro.emit_wgsl(muro_path, out: dir)
    lib = File.read!(Path.join(dir, "src/lib.rs"))
    read! = fn name -> File.read!(Path.join(dir, "kernels/#{name}.wgsl")) end

    # Shrink gathers dispatch on the live output-length Nat k, not xs.len().
    drop_head = rust_fn_src(lib, "dropHead")

    assert drop_head =~
             "pub fn dropHead(gpu: &Gpu, k: u64, xs: &[f32]) -> Result<Vec<f32>, GpuError>"

    assert drop_head =~ "u32::try_from(k).expect(\"dropHead: length fits in u32\")"
    assert drop_head =~ "inputs: vec![f32_words(xs)],"
    assert read!.("dropHead") =~ "out[muro_ix] = xs[(muro_ix + 1u)];"

    first_n = rust_fn_src(lib, "firstN")
    assert first_n =~ "pub fn firstN(gpu: &Gpu, k: u64, xs: &[f32]) -> Result<Vec<f32>, GpuError>"
    assert first_n =~ "u32::try_from(k).expect(\"firstN: length fits in u32\")"
    assert read!.("firstN") =~ "out[muro_ix] = xs[0u];"

    first_n_u32 = rust_fn_src(lib, "firstNU32")

    assert first_n_u32 =~
             "pub fn firstNU32(gpu: &Gpu, k: u64, xs: &[u32]) -> Result<Vec<u32>, GpuError>"

    assert first_n_u32 =~ "u32::try_from(k).expect(\"firstNU32: length fits in u32\")"
    assert read!.("firstNU32") =~ "out[muro_ix] = xs[0u];"

    drop_two = rust_fn_src(lib, "dropTwo")

    assert drop_two =~
             "pub fn dropTwo(gpu: &Gpu, k: u64, xs: &[f32]) -> Result<Vec<f32>, GpuError>"

    assert drop_two =~ "u32::try_from(k).expect(\"dropTwo: length fits in u32\")"
    assert read!.("dropTwo") =~ "out[muro_ix] = xs[((muro_ix + 1u) + 1u)];"

    first_k_extra = rust_fn_src(lib, "firstKWithExtra")

    assert first_k_extra =~
             "pub fn firstKWithExtra(gpu: &Gpu, k: u64, xs: &[f32], unused: u64) -> Result<Vec<f32>, GpuError>"

    assert first_k_extra =~ "    let _ = unused;"
    assert first_k_extra =~ "u32::try_from(k).expect(\"firstKWithExtra: length fits in u32\")"

    # Dead shadowed vectors do not steal the live output-length Nat n.
    gather_one = rust_fn_src(lib, "gatherOne")

    assert gather_one =~
             "pub fn gatherOne(gpu: &Gpu, n: u64, xs: &[f32], xs_1: &[f32]) -> Result<Vec<f32>, GpuError>"

    assert gather_one =~ "    let _ = xs;"
    refute gather_one =~ "assert_eq!"
    assert gather_one =~ "u32::try_from(n).expect(\"gatherOne: length fits in u32\")"
    assert gather_one =~ "inputs: vec![f32_words(xs_1)],"

    gather_outer = rust_fn_src(lib, "gatherShadowOuterN")

    assert gather_outer =~
             "pub fn gatherShadowOuterN(gpu: &Gpu, n: u64, xs: &[f32], xs_1: &[f32]) -> Result<Vec<f32>, GpuError>"

    assert gather_outer =~ "    let _ = xs;"
    refute gather_outer =~ "assert_eq!"
    assert gather_outer =~ "u32::try_from(n).expect(\"gatherShadowOuterN: length fits in u32\")"
    assert gather_outer =~ "inputs: vec![f32_words(xs_1)],"

    # Matching input/output length still dispatches on xs and omits k.
    cap_gather = rust_fn_src(lib, "capGather")
    assert cap_gather =~ "pub fn capGather(gpu: &Gpu, xs: &[u32]) -> Result<Vec<u32>, GpuError>"
    assert cap_gather =~ "u32::try_from(xs.len()).expect(\"capGather: length fits in u32\")"
    assert read!.("capGather") =~ "out[muro_ix] = xs[muro_ix];"

    # Mismatched constant or growing output lengths are refused, not miscompiled.
    for refused_name <- ~w(gatherConst4 gatherGrowSuc gatherConst1To4) do
      assert lib =~ "// refused #{refused_name}: not a combinator kernel"
      refute File.exists?(Path.join(dir, "kernels/#{refused_name}.wgsl"))
    end

    files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))
    assert length(files) == 8
    naga_check!(files)
    cargo_check_crate(dir)
    run_gather_harness!(dir, lib)
  end

  test "resolve_len resolves compound parameter references capture-avoidingly" do
    scope = %{"n" => 0, "m" => 1}
    resolve = &Muro.Emit.Wgsl.resolve_len_for_test(&1, scope)

    assert resolve.({:app, {:app, {:var, "plus"}, {:nat, 0}}, {:var, "n"}}) ==
             {:app, {:app, {:var, "plus"}, {:nat, 0}}, {:param, 0}}

    assert resolve.({:app, {:app, {:var, "plus"}, {:var, "m"}}, {:var, "n"}}) ==
             {:app, {:app, {:var, "plus"}, {:param, 1}}, {:param, 0}}

    assert resolve.({:lam, :reuse, {:var, "n"}, "n", {:pair, {:var, "n"}, {:var, "m"}}}) ==
             {:lam, :reuse, {:param, 0}, "n", {:pair, {:var, "n"}, {:param, 1}}}

    assert resolve.({:pi, :reuse, {:var, "n"}, "n", {:pair, {:var, "n"}, {:var, "m"}}}) ==
             {:pi, :reuse, {:param, 0}, "n", {:pair, {:var, "n"}, {:param, 1}}}

    assert resolve.({:letp, {:var, "n"}, "n", "k", {:pair, {:var, "n"}, {:var, "m"}}}) ==
             {:letp, {:param, 0}, "n", "k", {:pair, {:var, "n"}, {:param, 1}}}

    assert resolve.({:nu, "n", {:pair, {:var, "n"}, {:var, "m"}}}) ==
             {:nu, "n", {:pair, {:var, "n"}, {:param, 1}}}

    assert resolve.(
             {:mnat, {:var, "n"}, "n", {:pair, {:var, "n"}, {:var, "m"}}, {:var, "n"}, "m",
              {:pair, {:var, "n"}, {:var, "m"}}}
           ) ==
             {:mnat, {:param, 0}, "n", {:pair, {:var, "n"}, {:param, 1}}, {:param, 0}, "m",
              {:pair, {:param, 0}, {:var, "m"}}}

    for tag <- [:mdata, :mwbool, :mopt] do
      assert resolve.(
               {tag, {:var, "n"}, "n", {:pair, {:var, "n"}, {:var, "m"}},
                [{"c", ["m"], {:pair, {:var, "n"}, {:var, "m"}}}]}
             ) ==
               {tag, {:param, 0}, "n", {:pair, {:var, "n"}, {:param, 1}},
                [{"c", ["m"], {:pair, {:param, 0}, {:var, "m"}}}]}
    end

    assert resolve.({:memp, {:var, "n"}, "n", {:pair, {:var, "n"}, {:var, "m"}}}) ==
             {:memp, {:param, 0}, "n", {:pair, {:var, "n"}, {:param, 1}}}

    assert resolve.({:munit, {:var, "n"}, "n", {:pair, {:var, "n"}, {:var, "m"}}, {:var, "n"}}) ==
             {:munit, {:param, 0}, "n", {:pair, {:var, "n"}, {:param, 1}}, {:param, 0}}

    assert resolve.({:rwt, {:var, "n"}, "n", {:pair, {:var, "n"}, {:var, "m"}}, {:var, "n"}}) ==
             {:rwt, {:param, 0}, "n", {:pair, {:var, "n"}, {:param, 1}}, {:param, 0}}

    assert resolve.(
             {:matom, {:var, "n"}, "n", {:pair, {:var, "n"}, {:var, "m"}}, [{"c", {:var, "n"}}]}
           ) ==
             {:matom, {:param, 0}, "n", {:pair, {:var, "n"}, {:param, 1}}, [{"c", {:param, 0}}]}

    assert resolve.({:pathp, "n", {:pair, {:var, "n"}, {:var, "m"}}, {:var, "n"}, {:var, "m"}}) ==
             {:pathp, "n", {:pair, {:var, "n"}, {:param, 1}}, {:param, 0}, {:param, 1}}

    assert resolve.({:plam, "n", {:pair, {:var, "n"}, {:var, "m"}}}) ==
             {:plam, "n", {:pair, {:var, "n"}, {:param, 1}}}

    assert resolve.(
             {:coe, {:var, "n"}, {:var, "m"}, "n", {:pair, {:var, "n"}, {:var, "m"}}, {:var, "n"}}
           ) ==
             {:coe, {:param, 0}, {:param, 1}, "n", {:pair, {:var, "n"}, {:param, 1}}, {:param, 0}}

    assert resolve.(
             {:hcom, {:var, "n"}, {:var, "m"}, "n", {:pair, {:var, "n"}, {:var, "m"}},
              {:var, "n"}, "m", {:pair, {:var, "n"}, {:var, "m"}}, "n",
              {:pair, {:var, "n"}, {:var, "m"}}, "m", {:pair, {:var, "n"}, {:var, "m"}}}
           ) ==
             {:hcom, {:param, 0}, {:param, 1}, "n", {:pair, {:var, "n"}, {:param, 1}},
              {:param, 0}, "m", {:pair, {:param, 0}, {:var, "m"}}, "n",
              {:pair, {:var, "n"}, {:param, 1}}, "m", {:pair, {:param, 0}, {:var, "m"}}}
  end

  test "substitution renames a binder that is free in the substitute" do
    free_b = {:var, "b"}

    assert {:lam, _, _, renamed, {:var, "b"}} =
             subst({:lam, :reuse, :nat, "b", {:var, "a"}}, "a", free_b)

    assert renamed != "b"

    assert {:pi, _, _, renamed, {:var, "b"}} =
             subst({:pi, :reuse, :nat, "b", {:var, "a"}}, "a", free_b)

    assert renamed != "b"

    assert {:letp, _, renamed, "c", {:var, "b"}} =
             subst({:letp, {:pair, {:nat, 0}, {:nat, 0}}, "b", "c", {:var, "a"}}, "a", free_b)

    assert renamed != "b"

    assert {:nu, renamed, {:var, "b"}} = subst({:nu, "b", {:var, "a"}}, "a", free_b)
    assert renamed != "b"

    assert {:mnat, _, "q", {:var, "b"}, _, renamed, {:var, "b"}} =
             subst({:mnat, :nat, "q", {:var, "a"}, :nat, "b", {:var, "a"}}, "a", free_b)

    assert renamed != "b"

    for tag <- [:mdata, :mwbool, :mopt] do
      assert {^tag, _, "p", {:var, "b"}, [{"c", [renamed], {:var, "b"}}]} =
               subst({tag, :nat, "p", {:var, "a"}, [{"c", ["b"], {:var, "a"}}]}, "a", free_b)

      assert renamed != "b"
    end

    assert {:memp, _, renamed, {:var, "b"}} =
             subst({:memp, :nat, "b", {:var, "a"}}, "a", free_b)

    assert renamed != "b"

    assert {:munit, _, renamed, {:var, "b"}, :nat} =
             subst({:munit, :nat, "b", {:var, "a"}, :nat}, "a", free_b)

    assert renamed != "b"

    assert {:rwt, _, renamed, {:var, "b"}, :nat} =
             subst({:rwt, :nat, "b", {:var, "a"}, :nat}, "a", free_b)

    assert renamed != "b"

    assert {:matom, _, renamed, {:var, "z"}, [{"c", {:var, "b"}}]} =
             subst({:matom, :nat, "b", {:var, "z"}, [{"c", {:var, "a"}}]}, "a", free_b)

    assert renamed != "b"

    shadowed = {:lam, :reuse, :nat, "b", {:var, "b"}}
    assert subst(shadowed, "b", {:var, "a"}) == shadowed

    assert subst({:addi, {:var, "a"}, {:var, "c"}}, "a", free_b) ==
             {:addi, {:var, "b"}, {:var, "c"}}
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

    # The helper's seven and the argument's seven are different bindings.
    # 7 is the definition. The argument keeps the caller's var.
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
  end

  test "every named tuple tag is a binder or an open form" do
    {:ok, types} = Code.Typespec.fetch_types(Muro.Ast)

    spec =
      Enum.find_value(types, fn
        {:type, {:named, body, _vars}} -> body
        _ -> nil
      end)

    tags =
      spec
      |> type_tuple_tags()
      |> Enum.reject(&(&1 in [:type, :ann_type, :remote_type, :user_type]))
      |> Enum.uniq()
      |> Enum.sort()

    classes = Muro.Emit.Wgsl.binder_classes()
    assert Enum.sort(Map.keys(classes)) == tags
    assert Enum.all?(classes, fn {_tag, kind} -> kind in [:binder, :open] end)
    assert classes[:pdiscr] == :open

    binders =
      classes
      |> Enum.filter(fn {_tag, kind} -> kind == :binder end)
      |> Enum.map(&elem(&1, 0))
      |> Enum.sort()

    assert binders ==
             Enum.sort([
               :lam,
               :pi,
               :letp,
               :nu,
               :mnat,
               :mdata,
               :mwbool,
               :mopt,
               :memp,
               :munit,
               :rwt,
               :matom,
               :pathp,
               :plam,
               :coe,
               :hcom
             ])
  end

  test "a kernel passing pdiscr in an erased argument emits WGSL without pdiscr" do
    src = """
    import "std:gpu.muro"

    def keepU32 : run Π (x : U32) → Π (-e : Empty) → U32 :=
      λ (x : U32) → λ (-e : Empty) → x

    def erasedArg : run
      Π (n : Nat) →
      Π (-p : {0 ≡ suc n : (_ : I) → Nat}) →
      Π (xs : Vec U32 n) →
      Vec U32 n :=
      λ (n : Nat) →
      λ (-p : {0 ≡ suc n : (_ : I) → Nat}) →
      λ (xs : Vec U32 n) →
        gmap U32 U32 n (λ (x : U32) → keepU32 x (pdiscr n p)) xs
    """

    path =
      Path.join(
        System.tmp_dir!(),
        "muro_wgsl_erased_#{System.unique_integer([:positive])}.muro"
      )

    try do
      File.write!(path, src)
      assert Muro.check_file(path) == :ok
      assert {:ok, text} = Muro.emit_wgsl(path)
      assert text =~ "// kernel erasedArg\n"
      refute text =~ "// refused erasedArg:"
      refute text =~ "pdiscr"
    after
      File.rm(path)
    end
  end

  test "inlined helpers keep the caller's scalar and splice shift helpers" do
    assert {:ok, text} = Muro.emit_wgsl("examples/gpu_kernels.muro")
    cap = kernel_src(text, "capMap")
    assert cap =~ "out[muro_ix] = params.s_b;"
    refute cap =~ "xs[muro_ix]"

    cap_let = kernel_src(text, "capLet")
    assert cap_let =~ "out[muro_ix] = params.s_b;"
    refute cap_let =~ "xs[muro_ix]"

    gather = kernel_src(text, "capGather")
    assert gather =~ "xs[muro_ix]"
    refute gather =~ "xs[0u]"

    reduce = kernel_src(text, "capReduce")
    assert reduce =~ "fn op(x: u32, y: u32) -> u32 {\n    return (x + y);\n}"
    refute reduce =~ "0u + y"
    refute reduce =~ "x + 0u"

    scan = kernel_src(text, "capScan")
    assert scan =~ "fn op(x: u32, y: u32) -> u32 {\n    return (x + y);\n}"

    # 7 is the helper's definition. 9 is the caller scalar. The elements
    # are loaded only when the helper actually reads them.
    free = kernel_src(text, "capFree")
    assert free =~ "out[muro_ix] = 7u;"
    refute free =~ "params.s_seven"
    refute free =~ "xs[muro_ix]"

    free_add = kernel_src(text, "capFreeAdd")
    assert free_add =~ "((xs[muro_ix] + params.s_seven) + 7u)"
    refute free_add =~ "7u + 7u"
    refute free_add =~ "params.s_seven + params.s_seven"

    for name <- ["mapShr", "sumShr", "prefixesShr"] do
      src = kernel_src(text, name)
      assert src =~ "fn muro_shr_32", "#{name} missing shr helper"
      assert src =~ "fn muro_shr_8", "#{name} missing shr width"
      assert src =~ "muro_shr_32(", "#{name} does not call shr"
    end

    shr_scan = kernel_src(text, "prefixesShr")
    assert shr_scan =~ "fn scan_add"
    assert shr_scan =~ "fn muro_shr_32"
    assert shr_scan =~ "muro_shr_32("

    for name <- ["mapShl", "sumShl", "prefixesShl"] do
      src = kernel_src(text, name)
      assert src =~ "fn muro_shl_32", "#{name} missing shl helper"
      assert src =~ "fn muro_shl_8", "#{name} missing shl width"
      assert src =~ "muro_shl_32(", "#{name} does not call shl"
    end

    assert kernel_src(text, "prefixesShl") =~ "fn scan_add"
    assert kernel_src(text, "mapShr8") =~ "muro_shr_8("

    sum8 = kernel_src(text, "sum8")
    assert sum8 =~ "(xs[muro_ix] & 255u)"
    assert sum8 =~ "return (((x + y) & 255u) & 255u);"

    prefixes8 = kernel_src(text, "prefixes8")
    assert prefixes8 =~ "return (((x + y) & 255u) & 255u);"
    assert prefixes8 =~ "fn scan_add"

    assert kernel_src(text, "prod32") =~ "return (x * y);"
    assert kernel_src(text, "mask32") =~ "var mine: u32 = 4294967295u;"
  end

  test "capture, mask, shift, and last-nonzero agree with the evaluator" do
    funs = kernels_image()

    assert ev(funs, "capMap", [u32(9), vec([1, 2, 3])]) == [9, 9, 9]
    assert ev(funs, "capLet", [u32(9), vec([1, 2, 3])]) == [9, 9, 9]
    assert ev(funs, "capFree", [u32(9), vec([1, 2, 3])]) == [7, 7, 7]
    assert ev(funs, "capFreeAdd", [u32(9), vec([1, 2, 3])]) == [17, 18, 19]
    assert ev(funs, "capGather", [{:nat, 2}, vec([10, 20, 30])]) == [10, 20, 30]
    assert ev(funs, "capReduce", [vec([1, 2, 3])]) == [6]
    assert ev(funs, "capScan", [vec([1, 2, 3])]) == [1, 3, 6]

    assert ev(funs, "sum8", [vec8([200, 200])]) == [144]
    assert ev(funs, "prefixes8", [vec8([200, 200])]) == [200, 144]
    assert ev(funs, "inc8", [vec8([200, 255])]) == [201, 0]
    assert ev(funs, "sum8", [vec8(List.duplicate(200, 80))]) == [128]

    assert ev(funs, "prod32", [vec([2, 3, 4])]) == [24]
    assert ev(funs, "mask32", [vec([7, 3])]) == [3]
    assert ev(funs, "prod32", [vec([])]) == [1]
    assert ev(funs, "mask32", [vec([])]) == [4_294_967_295]

    assert ev(funs, "mapShr", [vec([1, 2, 4])]) == [1, 2, 4]
    assert ev(funs, "mapShl", [vec([1, 2, 4])]) == [1, 2, 4]
    assert ev(funs, "sumShr", [vec([1, 2, 3])]) == [6]
    assert ev(funs, "prefixesShr", [vec([1, 2, 3])]) == [1, 3, 6]
    assert ev(funs, "sumShl", [vec([1, 2, 3])]) == [6]
    assert ev(funs, "prefixesShl", [vec([1, 2, 3])]) == [1, 3, 6]
    assert ev(funs, "mapShr8", [vec8([1, 2])]) == [1, 2]

    nz = [1, 0, 5, 0, 7]
    assert ev(funs, "foldnz", [vec(nz)]) == [7]
    assert ev(funs, "scannz", [vec(nz)]) == scan_nz(nz)
    assert ev(funs, "foldnz", [vec([])]) == [0]
    assert ev(funs, "scannz", [vec([])]) == []
  end

  test "last nonzero reduce and scan match across workgroup sizes" do
    funs = kernels_image()

    for n <- @nz_sizes do
      xs = nz_series(n)
      assert tree_reduce(xs) == foldr_nz(xs), "reduce schedule #{n}"
      assert tree_scan(xs) == scan_nz(xs), "scan schedule #{n}"
    end

    for n <- [0, 1, 3, 63, 64, 65] do
      xs = nz_series(n)
      assert ev(funs, "foldnz", [vec(xs)]) == [foldr_nz(xs)]
      assert ev(funs, "scannz", [vec(xs)]) == scan_nz(xs)
    end
  end

  test "dispatch shape covers the workgroup limit" do
    host = Muro.Emit.WgslHost
    assert host.workgroup_size() == 64
    assert host.max_groups_per_dim() == 65_535
    assert host.groups_of(0) == 0
    assert host.groups_of(1) == 1
    assert host.groups_of(64) == 1
    assert host.groups_of(65) == 2
    assert host.groups_of(65_535 * 64) == 65_535
    assert host.groups_of(65_535 * 64 + 1) == 65_536
    assert host.groups_of(4_294_967_295) == 67_108_864

    assert host.dispatch_shape(0) == {:ok, 0, 1}
    assert host.dispatch_shape(1) == {:ok, 1, 1}
    assert host.dispatch_shape(65_535) == {:ok, 65_535, 1}
    assert host.dispatch_shape(65_536) == {:ok, 65_535, 2}
    assert host.dispatch_shape(65_535 * 256) == {:ok, 65_535, 256}
    assert host.dispatch_shape(65_535 * 256 + 1) == {:ok, 65_535, 257}
    assert host.dispatch_shape(67_108_864) == {:ok, 65_535, 1025}
    assert host.dispatch_shape(4_294_967_295) == :error

    assert host.linear_group(0, 7) == 7
    assert host.linear_index(0, 7, 3) == 7 * 64 + 3
    assert host.linear_group(1, 0) == 65_535
    assert host.linear_group(1, 1) == 65_536
    assert host.linear_group(1024, 1024) == 65_535 * 1024 + 1024
    assert host.linear_index(1024, 1024, 0) == (65_535 * 1024 + 1024) * 64

    # The first group past a full u32 of lanes wraps to 0 if multiplied
    # before the guard. The guard compares the linear group first.
    wrapped = Bitwise.band(67_108_864 * 64, 0xFFFFFFFF)
    assert wrapped == 0
    assert host.linear_group(1024, 1024) == 67_108_864
  end

  test "structured WGSL filters erased constructor fields by quantity in leading, middle, and trailing positions" do
    src = """
    import "std:gpu.muro"

    data BoxTrail : Type where
      mkBoxTrail : Π (+ x : U32) → Π (+ y : U32) → Π (- p : Unit) → BoxTrail

    data BoxMid : Type where
      mkBoxMid : Π (+ x : U32) → Π (- p : Unit) → Π (+ y : U32) → BoxMid

    data BoxAll : Type where
      mkBoxAll : Π (- p0 : Unit) → Π (+ x : U32) → Π (- p1 : Unit) → Π (+ y : U32) → Π (- p2 : Unit) → BoxAll

    data BigBoxErased : Type where
      mkBigBoxErased :
        Π (- p0 : Unit) →
        Π (+ f0 : U32) → Π (+ f1 : U32) → Π (- p1 : Unit) →
        Π (+ f2 : U32) → Π (+ f3 : U32) → Π (+ f4 : U32) →
        Π (+ f5 : U32) → Π (+ f6 : U32) → Π (+ f7 : U32) →
        Π (- p2 : Unit) → BigBoxErased

    def readTrailY : run Π (- n : Nat) → Π (xs : Vec BoxTrail n) → Vec U32 n :=
      λ (- n : Nat) → λ (xs : Vec BoxTrail n) →
        gmap BoxTrail U32 n (λ (b : BoxTrail) → match b motive (λ _ → U32) | mkBoxTrail _ y _ => y) xs

    def readMidY : run Π (- n : Nat) → Π (xs : Vec BoxMid n) → Vec U32 n :=
      λ (- n : Nat) → λ (xs : Vec BoxMid n) →
        gmap BoxMid U32 n (λ (b : BoxMid) → match b motive (λ _ → U32) | mkBoxMid _ _ y => y) xs

    def readAllSum : run Π (- n : Nat) → Π (xs : Vec BoxAll n) → Vec U32 n :=
      λ (- n : Nat) → λ (xs : Vec BoxAll n) →
        gmap BoxAll U32 n (λ (b : BoxAll) → match b motive (λ _ → U32) | mkBoxAll _ x _ y _ => addi x y) xs

    def bigPickHelper : run Π (+ b : BigBoxErased) → U32 :=
      λ (+ b : BigBoxErased) →
        match b motive (λ _ → U32)
          | mkBigBoxErased _ _ a1 _ _ _ _ _ _ a7 _ => addi a1 a7

    def readBigErased : run Π (- n : Nat) → Π (xs : Vec BigBoxErased n) → Vec U32 n :=
      λ (- n : Nat) → λ (xs : Vec BigBoxErased n) →
        gmap BigBoxErased U32 n (λ (b : BigBoxErased) → bigPickHelper b) xs
    """

    dir = tmp("erased_fields")
    muro_path = Path.join(dir, "erased_fields.muro")
    File.write!(muro_path, src)
    assert Muro.check_file(muro_path) == :ok
    assert {:ok, paths} = Muro.emit_wgsl(muro_path, out: dir)
    read! = fn name -> File.read!(Path.join(dir, "kernels/#{name}.wgsl")) end

    trail = read!.("readTrailY")
    assert trail =~ ~r/let _t\d+_y: u32 = _t\d+_d\.f1;/
    refute trail =~ ~r/let _t\d+_y: u32 = _t\d+_d\.f0;/

    mid = read!.("readMidY")
    assert mid =~ ~r/let _t\d+_y: u32 = _t\d+_d\.f1;/
    refute mid =~ ~r/let _t\d+_y: u32 = _t\d+_d\.f0;/

    all = read!.("readAllSum")
    assert all =~ ~r/let _t\d+_x: u32 = _t\d+_d\.f0;/
    assert all =~ ~r/let _t\d+_y: u32 = _t\d+_d\.f1;/

    big = read!.("readBigErased")
    assert big =~ "ptr<function, MuroD_BigBoxErased>"
    assert big =~ ~r/let _t\d+_a1: u32 = \(\*p0_b\)\.f1;/
    assert big =~ ~r/let _t\d+_a7: u32 = \(\*p0_b\)\.f7;/

    files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))
    assert length(files) == 4
    naga_check!(files)
    cargo_check_crate(dir)
  end

  test "structured WGSL host matches shader layouts for Opt, Pair, WBool, and conditional Eq on F32 structs" do
    src = """
    import "std:gpu.muro"

    data OptBox : Type where
      mkOptBox :
        Π (+ o : Opt U32) →
        Π (+ o64 : Opt I64) →
        Π (+ p : U32 × U64) →
        Π (+ flag : WBool) →
        Π (+ tag : U32) → OptBox

    data FPair : Type where
      mkFPair : Π (+ x : F32) → Π (+ y : F32) → FPair

    data OuterF : Type where
      mkOuterF : Π (+ fp : FPair) → Π (+ tag : U32) → OuterF

    data OuterPairF : Type where
      mkOuterPairF : Π (+ p : U32 × FPair) → OuterPairF

    def divOpt32 : run Π (- n : Nat) → Π (xs : Vec U32 n) → Vec (Opt U32) n :=
      λ (- n : Nat) → λ (xs : Vec U32 n) →
        gmap U32 (Opt U32) n (λ (x : U32) → divi x (toU32 2)) xs

    def divOpt64 : run Π (- n : Nat) → Π (xs : Vec U64 n) → Vec (Opt U64) n :=
      λ (- n : Nat) → λ (xs : Vec U64 n) →
        gmap U64 (Opt U64) n (λ (x : U64) → divi x (toU64 2)) xs

    def optI64Id : run Π (- n : Nat) → Π (xs : Vec (Opt I64) n) → Vec (Opt I64) n :=
      λ (- n : Nat) → λ (xs : Vec (Opt I64) n) →
        gmap (Opt I64) (Opt I64) n (λ (o : Opt I64) → o) xs

    def pairSwap : run Π (- n : Nat) → Π (xs : Vec (U32 × U64) n) → Vec (U64 × U32) n :=
      λ (- n : Nat) → λ (xs : Vec (U32 × U64) n) →
        gmap (U32 × U64) (U64 × U32) n (λ (p : U32 × U64) → let (a, b) = p in (b, a)) xs

    def boolNot : run Π (- n : Nat) → Π (xs : Vec WBool n) → Vec WBool n :=
      λ (- n : Nat) → λ (xs : Vec WBool n) →
        gmap WBool WBool n (λ (b : WBool) → match b motive (λ _ → WBool) | wtrue => wfalse | wfalse => wtrue) xs

    def optBoxId : run Π (- n : Nat) → Π (xs : Vec OptBox n) → Vec OptBox n :=
      λ (- n : Nat) → λ (xs : Vec OptBox n) →
        gmap OptBox OptBox n (λ (b : OptBox) → b) xs

    def outerFMap : run Π (- n : Nat) → Π (xs : Vec OuterF n) → Vec OuterF n :=
      λ (- n : Nat) → λ (xs : Vec OuterF n) →
        gmap OuterF OuterF n (λ (o : OuterF) →
          match o motive (λ _ → OuterF)
            | mkOuterF fp tag =>
                (match fp motive (λ _ → OuterF)
                  | mkFPair x y => mkOuterF (mkFPair (fadd x y) y) (addi tag (toU32 1)))) xs

    def outerPairFId : run Π (- n : Nat) → Π (xs : Vec OuterPairF n) → Vec OuterPairF n :=
      λ (- n : Nat) → λ (xs : Vec OuterPairF n) →
        gmap OuterPairF OuterPairF n (λ (o : OuterPairF) → o) xs
    """

    dir = tmp("host_layouts")
    muro_path = Path.join(dir, "host_layouts.muro")
    File.write!(muro_path, src)
    assert Muro.check_file(muro_path) == :ok
    assert {:ok, paths} = Muro.emit_wgsl(muro_path, out: dir)
    lib = File.read!(Path.join(dir, "src/lib.rs"))

    # Top-level Opt, Pair, and WBool signatures and word counts match WGSL.
    assert lib =~ "pub fn divOpt32(gpu: &Gpu, xs: &[u32]) -> Result<Vec<Option<u32>>, GpuError>"
    assert rust_fn_src(lib, "divOpt32") =~ "out_len: muro_n.checked_mul(2)"

    assert lib =~ "pub fn divOpt64(gpu: &Gpu, xs: &[u64]) -> Result<Vec<Option<u64>>, GpuError>"
    assert rust_fn_src(lib, "divOpt64") =~ "out_len: muro_n.checked_mul(3)"

    assert lib =~
             "pub fn optI64Id(gpu: &Gpu, xs: &[Option<i64>]) -> Result<Vec<Option<i64>>, GpuError>"

    assert rust_fn_src(lib, "optI64Id") =~ "out_len: muro_n.checked_mul(3)"

    assert lib =~
             "pub fn pairSwap(gpu: &Gpu, xs: &[(u32, u64)]) -> Result<Vec<(u64, u32)>, GpuError>"

    assert rust_fn_src(lib, "pairSwap") =~ "out_len: muro_n.checked_mul(3)"

    assert lib =~ "pub fn boolNot(gpu: &Gpu, xs: &[bool]) -> Result<Vec<bool>, GpuError>"

    # OptBox derives Eq (no f32 fields); FPair, OuterF, OuterPairF omit Eq transitively.
    assert lib =~ "#[derive(Clone, Copy, Debug, PartialEq, Eq)]\npub struct OptBox {"
    assert lib =~ "pub o: Option<u32>,"
    assert lib =~ "pub o64: Option<i64>,"
    assert lib =~ "pub p: (u32, u64),"
    assert lib =~ "pub flag: bool,"
    assert lib =~ "pub tag: u32,"
    assert lib =~ "pub const WORDS: usize = 10;"

    assert lib =~ "#[derive(Clone, Copy, Debug, PartialEq)]\npub struct FPair {"
    assert lib =~ "#[derive(Clone, Copy, Debug, PartialEq)]\npub struct OuterF {"
    assert lib =~ "#[derive(Clone, Copy, Debug, PartialEq)]\npub struct OuterPairF {"
    refute lib =~ "#[derive(Clone, Copy, Debug, PartialEq, Eq)]\npub struct FPair"
    refute lib =~ "#[derive(Clone, Copy, Debug, PartialEq, Eq)]\npub struct OuterF"
    refute lib =~ "#[derive(Clone, Copy, Debug, PartialEq, Eq)]\npub struct OuterPairF"

    files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))
    assert length(files) == 8
    naga_check!(files)
    cargo_check_crate(dir)
    cargo_clippy_crate(dir)
    run_host_layout_roundtrip_harness!(dir, lib)
  end

  test "structured WGSL respects redefined pred/plus/minus/times and refuses unbounded or overflowing Nat" do
    # 1a. User redefinitions of plus, minus, times must compile as written.
    redef_src = """
    import "std:gpu.muro"

    def plus : run Π (+ a : Nat) → Π (+ b : Nat) → Nat := λ (+ a : Nat) → λ (+ b : Nat) → 42
    def minus : run Π (+ a : Nat) → Π (+ b : Nat) → Nat := λ (+ a : Nat) → λ (+ b : Nat) → 22
    def times : run Π (+ a : Nat) → Π (+ b : Nat) → Nat := λ (+ a : Nat) → λ (+ b : Nat) → 33

    def useRedefPlus : run Π (- n : Nat) → Π (xs : Vec U64 n) → Vec U64 n :=
      λ (- n : Nat) → λ (xs : Vec U64 n) →
        gmap U64 U64 n (λ (x : U64) → addi x (toU64 (plus 1 2))) xs

    def useRedefAll : run Π (- n : Nat) → Π (xs : Vec U64 n) → Vec U64 n :=
      λ (- n : Nat) → λ (xs : Vec U64 n) →
        gmap U64 U64 n (λ (x : U64) →
          addi x (addi (toU64 (minus 9 3)) (toU64 (times 2 3)))) xs
    """

    dir = tmp("nat_redef")
    muro_path = Path.join(dir, "nat_redef.muro")
    File.write!(muro_path, redef_src)
    assert Muro.check_file(muro_path) == :ok
    assert {:ok, paths} = Muro.emit_wgsl(muro_path, out: dir)
    read! = fn name -> File.read!(Path.join(dir, "kernels/#{name}.wgsl")) end

    redef_plus = read!.("useRedefPlus")
    assert redef_plus =~ "fn muro_f_plus("
    assert redef_plus =~ "return 42u;"
    assert redef_plus =~ "MuroU64(muro_f_plus(1u, 2u), 0u)"
    refute redef_plus =~ "(1u + 2u)"

    redef_all = read!.("useRedefAll")
    assert redef_all =~ "fn muro_f_minus("
    assert redef_all =~ "return 22u;"
    assert redef_all =~ "fn muro_f_times("
    assert redef_all =~ "return 33u;"
    refute redef_all =~ "select((9u - 3u)"
    refute redef_all =~ "(2u * 3u)"

    naga_check!(Enum.filter(paths, &String.ends_with?(&1, ".wgsl")))

    # 1b. User redefinition of pred (without std:gpu.muro's own pred) compiles as written.
    redef_pred_src = """
    data Vec (A : Type) : Nat → Type where
      vnil  : Vec A 0
      vcons : Π (n : Nat) → A → Vec A n → Vec A (suc n)

    def gmap : run Π (- A : Type) → Π (- B : Type) → Π (- n : Nat) → Π (+ f : A → B) → Vec A n → Vec B n :=
      λ (- A : Type) → λ (- B : Type) → λ (- n : Nat) → λ (+ f : A → B) → λ (xs : Vec A n) →
        match xs motive (λ (k : Nat) → λ (_ : Vec A k) → Vec B k)
          | vnil => vnil
          | vcons m x rest => vcons m (f x) (gmap A B m f rest)

    def pred : run Π (+ n : Nat) → Nat := λ (+ n : Nat) → 11

    def useRedefPred : run Π (- n : Nat) → Π (xs : Vec U64 n) → Vec U64 n :=
      λ (- n : Nat) → λ (xs : Vec U64 n) →
        gmap U64 U64 n (λ (x : U64) → addi x (toU64 (pred 9))) xs
    """

    pdir = tmp("nat_redef_pred")
    ppath = Path.join(pdir, "nat_redef_pred.muro")
    File.write!(ppath, redef_pred_src)
    assert Muro.check_file(ppath) == :ok
    assert {:ok, ptext} = Muro.emit_wgsl(ppath)
    redef_pred = kernel_src(ptext, "useRedefPred")
    assert redef_pred =~ "fn muro_f_pred("
    assert redef_pred =~ "return 11u;"
    assert redef_pred =~ "MuroU64(muro_f_pred(9u), 0u)"
    refute redef_pred =~ "select((9u - 1u)"

    # 2. Standard Nat ops: statically bounded ops succeed; overflowing/unbounded ops are refused.
    bounds_src = """
    import "std:gpu.muro"
    import "std:word.muro"

    def addLoop : run Π (+ rem : Nat) → Π (+ acc : Nat) → Nat :=
      λ (+ rem : Nat) → λ (+ acc : Nat) →
        match rem motive (λ _ → Nat)
          | 0 => acc
          | suc r => addLoop r (suc acc)

    def doubleLoop : run Π (+ rem : Nat) → Π (+ acc : Nat) → Nat :=
      λ (+ rem : Nat) → λ (+ acc : Nat) →
        match rem motive (λ _ → Nat)
          | 0 => acc
          | suc r => doubleLoop r (plus acc acc)

    def okBoundedPlus : run Π (- n : Nat) → Π (xs : Vec U64 n) → Vec U64 n :=
      λ (- n : Nat) → λ (xs : Vec U64 n) →
        gmap U64 U64 n (λ (x : U64) → addi x (toU64 (plus 1 2))) xs

    def okBoundedLoop : run Π (- n : Nat) → Π (xs : Vec U64 n) → Vec U64 n :=
      λ (- n : Nat) → λ (xs : Vec U64 n) →
        gmap U64 U64 n (λ (x : U64) → addi x (toU64 (addLoop 9 0))) xs

    def okPredScalar : run Π (- n : Nat) → Π (+ h : Nat) → Π (xs : Vec U64 n) → Vec U64 n :=
      λ (- n : Nat) → λ (+ h : Nat) → λ (xs : Vec U64 n) →
        gmap U64 U64 n (λ (x : U64) → addi x (toU64 (pred h))) xs

    def badPlusWrap : run Π (- n : Nat) → Π (xs : Vec U64 n) → Vec U64 n :=
      λ (- n : Nat) → λ (xs : Vec U64 n) →
        gmap U64 U64 n (λ (x : U64) → addi x (toU64 (plus 4294967295 5))) xs

    def badTimesWrap : run Π (- n : Nat) → Π (xs : Vec U64 n) → Vec U64 n :=
      λ (- n : Nat) → λ (xs : Vec U64 n) →
        gmap U64 U64 n (λ (x : U64) → addi x (toU64 (times 65536 65536))) xs

    def badClosedSucWrap : run Π (- n : Nat) → Π (xs : Vec U64 n) → Vec U64 n :=
      λ (- n : Nat) → λ (xs : Vec U64 n) →
        gmap U64 U64 n (λ (x : U64) → addi x ((λ (+ k : Nat) → toU64 k) (suc 4294967295))) xs

    def badDynSuc : run Π (- n : Nat) → Π (+ h : Nat) → Π (xs : Vec U64 n) → Vec U64 n :=
      λ (- n : Nat) → λ (+ h : Nat) → λ (xs : Vec U64 n) →
        gmap U64 U64 n (λ (x : U64) → addi x (toU64 (suc h))) xs

    def badDynPlus : run Π (- n : Nat) → Π (+ h : Nat) → Π (xs : Vec U64 n) → Vec U64 n :=
      λ (- n : Nat) → λ (+ h : Nat) → λ (xs : Vec U64 n) →
        gmap U64 U64 n (λ (x : U64) → addi x (toU64 (plus h 1))) xs

    def badDynTimes : run Π (- n : Nat) → Π (+ h : Nat) → Π (xs : Vec U64 n) → Vec U64 n :=
      λ (- n : Nat) → λ (+ h : Nat) → λ (xs : Vec U64 n) →
        gmap U64 U64 n (λ (x : U64) → addi x (toU64 (times h 2))) xs

    def badLoopOverflow : run Π (- n : Nat) → Π (xs : Vec U64 n) → Vec U64 n :=
      λ (- n : Nat) → λ (xs : Vec U64 n) →
        gmap U64 U64 n (λ (x : U64) → addi x (toU64 (addLoop 4294967295 5))) xs

    def badLoopScalarPlus1 : run Π (- n : Nat) → Π (+ h : Nat) → Π (xs : Vec U64 n) → Vec U64 n :=
      λ (- n : Nat) → λ (+ h : Nat) → λ (xs : Vec U64 n) →
        gmap U64 U64 n (λ (x : U64) → addi x (toU64 (addLoop h 1))) xs

    def badDoubleLoop : run Π (- n : Nat) → Π (xs : Vec U64 n) → Vec U64 n :=
      λ (- n : Nat) → λ (xs : Vec U64 n) →
        gmap U64 U64 n (λ (x : U64) → addi x (toU64 (doubleLoop 40 1))) xs
    """

    bdir = tmp("nat_bounds")
    bpath = Path.join(bdir, "nat_bounds.muro")
    File.write!(bpath, bounds_src)
    assert Muro.check_file(bpath) == :ok
    assert {:ok, text} = Muro.emit_wgsl(bpath)

    for ok_k <- ~w(okBoundedPlus okBoundedLoop okPredScalar) do
      assert text =~ "// kernel #{ok_k}\n", "expected #{ok_k} to emit"
      refute text =~ "// refused #{ok_k}:", "unexpected refusal of #{ok_k}"
    end

    assert kernel_src(text, "okBoundedPlus") =~ "(1u + 2u)"

    for bad_k <- ~w(
          badPlusWrap badTimesWrap badClosedSucWrap badDynSuc
          badDynPlus badDynTimes badLoopOverflow badLoopScalarPlus1 badDoubleLoop
        ) do
      assert text =~ "// refused #{bad_k}:", "expected #{bad_k} to be refused"
      refute text =~ "// kernel #{bad_k}\n", "unexpected emission of #{bad_k}"
    end

    assert {:ok, bpaths} = Muro.emit_wgsl(bpath, out: bdir)
    naga_check!(Enum.filter(bpaths, &String.ends_with?(&1, ".wgsl")))
  end

  test "structured WGSL host avoids collisions with local packing vars and 64-bit helper names" do
    src = """
    import "std:gpu.muro"

    data MyStruct : Type where
      mkMyStruct : Π (+ a : U32) → Π (+ b : U64) → MyStruct

    def kStructV : run Π (- n : Nat) → Π (v : Vec MyStruct n) → Vec MyStruct n :=
      λ (- n : Nat) → λ (v : Vec MyStruct n) →
        gmap MyStruct MyStruct n (λ (x : MyStruct) → x) v

    def kStructVItem : run Π (- n : Nat) → Π (v : Vec MyStruct n) → Π (item : Vec MyStruct n) → Vec U32 n :=
      λ (- n : Nat) → λ (v : Vec MyStruct n) → λ (item : Vec MyStruct n) →
        gzip MyStruct MyStruct U32 n v
          (λ (a : MyStruct) → λ (b : MyStruct) →
            match a motive (λ _ → U32)
              | mkMyStruct x _ =>
                  (match b motive (λ _ → U32)
                    | mkMyStruct y _ => addi x y))
          item

    def kStructMuroV : run Π (- n : Nat) → Π (muro_v : Vec MyStruct n) → Π (muro_item : Vec MyStruct n) → Vec U32 n :=
      λ (- n : Nat) → λ (muro_v : Vec MyStruct n) → λ (muro_item : Vec MyStruct n) →
        gzip MyStruct MyStruct U32 n muro_v
          (λ (a : MyStruct) → λ (b : MyStruct) →
            match a motive (λ _ → U32)
              | mkMyStruct x _ =>
                  (match b motive (λ _ → U32)
                    | mkMyStruct y _ => addi x y))
          muro_item

    def kU64Shadow : run Π (- n : Nat) → Π (u64_words : Vec U64 n) → Π (words_u64 : Vec U64 n) → Vec U64 n :=
      λ (- n : Nat) → λ (u64_words : Vec U64 n) → λ (words_u64 : Vec U64 n) →
        gzip U64 U64 U64 n u64_words (λ (a : U64) → λ (b : U64) → addi a b) words_u64

    def kI64Shadow : run Π (- n : Nat) → Π (i64_words : Vec I64 n) → Π (words_i64 : Vec I64 n) → Vec I64 n :=
      λ (- n : Nat) → λ (i64_words : Vec I64 n) → λ (words_i64 : Vec I64 n) →
        gzip I64 I64 I64 n i64_words (λ (a : I64) → λ (b : I64) → addi a b) words_i64

    def kOptPairV : run Π (- n : Nat) → Π (v : Vec (Opt U64) n) → Π (item : Vec (U32 × I64) n) → Vec (Opt U64) n :=
      λ (- n : Nat) → λ (v : Vec (Opt U64) n) → λ (item : Vec (U32 × I64) n) →
        gzip (Opt U64) (U32 × I64) (Opt U64) n v (λ (o : Opt U64) → λ (_p : U32 × I64) → o) item

    def kHostScalars : run Π (+ run : U64) → Π (+ muro_n : I64) → Π (+ muro_job : U32) → Π (- n : Nat) → Π (xs : Vec U64 n) → Vec U64 n :=
      λ (+ run : U64) → λ (+ muro_n : I64) → λ (+ muro_job : U32) → λ (- n : Nat) → λ (xs : Vec U64 n) →
        gmap U64 U64 n (λ (x : U64) → addi x run) xs
    """

    dir = tmp("host_shadow")
    muro_path = Path.join(dir, "host_shadow.muro")
    File.write!(muro_path, src)
    assert Muro.check_file(muro_path) == :ok
    assert {:ok, paths} = Muro.emit_wgsl(muro_path, out: dir)
    lib = File.read!(Path.join(dir, "src/lib.rs"))

    assert rust_fn_src(lib, "kStructV") =~ "pub fn kStructV(gpu: &Gpu, v: &[MyStruct])"
    assert rust_fn_src(lib, "kStructV") =~ "let mut muro_v = Vec::with_capacity(v.len()"

    assert rust_fn_src(lib, "kStructV") =~
             "for muro_item in v { muro_item.to_words(&mut muro_v); }"

    assert rust_fn_src(lib, "kStructVItem") =~
             "pub fn kStructVItem(gpu: &Gpu, v: &[MyStruct], item: &[MyStruct])"

    assert rust_fn_src(lib, "kStructMuroV") =~
             "pub fn kStructMuroV(gpu: &Gpu, muro_v_1: &[MyStruct], muro_item_1: &[MyStruct])"

    assert rust_fn_src(lib, "kU64Shadow") =~
             "pub fn kU64Shadow(gpu: &Gpu, u64_words_1: &[u64], words_u64_1: &[u64])"

    assert rust_fn_src(lib, "kU64Shadow") =~
             "inputs: vec![u64_words(u64_words_1), u64_words(words_u64_1)]"

    assert rust_fn_src(lib, "kU64Shadow") =~ "run(gpu, muro_job).map(words_u64)"

    assert rust_fn_src(lib, "kI64Shadow") =~
             "pub fn kI64Shadow(gpu: &Gpu, i64_words_1: &[i64], words_i64_1: &[i64])"

    assert rust_fn_src(lib, "kI64Shadow") =~
             "inputs: vec![i64_words(i64_words_1), i64_words(words_i64_1)]"

    assert rust_fn_src(lib, "kI64Shadow") =~ "run(gpu, muro_job).map(words_i64)"

    assert rust_fn_src(lib, "kOptPairV") =~
             "pub fn kOptPairV(gpu: &Gpu, v: &[Option<u64>], item: &[(u32, i64)])"

    assert rust_fn_src(lib, "kHostScalars") =~
             "pub fn kHostScalars(gpu: &Gpu, run_1: u64, muro_n_1: i64, muro_job_1: u32, xs: &[u64])"

    files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))
    assert length(files) == 7
    naga_check!(files)
    cargo_check_crate!(dir)
    cargo_clippy_crate(dir)
  end

  test "structured WGSL host deduplicates colliding sanitized struct field names" do
    src = """
    import "std:gpu.muro"

    data CollideFields : Type where
      mkCollideFields :
        Π (+ a-b : U32) →
        Π (+ a_b : U32) →
        Π (+ a_b_1 : U32) → CollideFields

    data CollideOrder : Type where
      mkCollideOrder :
        Π (+ a_b_1 : U32) →
        Π (+ a-b : U32) →
        Π (+ a_b : U32) → CollideOrder

    data CollideKinds : Type where
      mkCollideKinds :
        Π (+ _ : U32) →
        Π (+ f0 : U32) →
        Π (+ type : U32) →
        Π (+ type_f : U32) →
        Π (+ x : U32) →
        Π (+ x : U64) → CollideKinds

    def idCollideFields : run Π (- n : Nat) → Π (xs : Vec CollideFields n) → Vec CollideFields n :=
      λ (- n : Nat) → λ (xs : Vec CollideFields n) →
        gmap CollideFields CollideFields n (λ (c : CollideFields) → c) xs

    def idCollideOrder : run Π (- n : Nat) → Π (xs : Vec CollideOrder n) → Vec CollideOrder n :=
      λ (- n : Nat) → λ (xs : Vec CollideOrder n) →
        gmap CollideOrder CollideOrder n (λ (c : CollideOrder) → c) xs

    def idCollideKinds : run Π (- n : Nat) → Π (xs : Vec CollideKinds n) → Vec CollideKinds n :=
      λ (- n : Nat) → λ (xs : Vec CollideKinds n) →
        gmap CollideKinds CollideKinds n (λ (c : CollideKinds) → c) xs
    """

    dir = tmp("host_field_dedup")
    muro_path = Path.join(dir, "host_field_dedup.muro")
    File.write!(muro_path, src)
    assert Muro.check_file(muro_path) == :ok
    assert {:ok, paths} = Muro.emit_wgsl(muro_path, out: dir)
    lib = File.read!(Path.join(dir, "src/lib.rs"))

    assert lib =~ """
           pub struct CollideFields {
               pub a_b: u32,
               pub a_b_1: u32,
               pub a_b_1_1: u32,
           }
           """

    assert lib =~ """
           pub struct CollideOrder {
               pub a_b_1: u32,
               pub a_b: u32,
               pub a_b_2: u32,
           }
           """

    assert lib =~ """
           pub struct CollideKinds {
               pub f0: u32,
               pub f0_1: u32,
               pub type_f: u32,
               pub type_f_1: u32,
               pub x: u32,
               pub x_1: u64,
           }
           """

    files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))
    assert length(files) == 3
    naga_check!(files)
    cargo_check_crate!(dir)
    cargo_clippy_crate(dir)

    # Verify exact word-offset round-trip serialization on deduplicated fields.
    rustc =
      System.find_executable("rustc") || Path.join(System.user_home!(), ".cargo/bin/rustc")

    assert is_binary(rustc) and File.exists?(rustc), "rustc executable not found"

    [_, rest] =
      String.split(lib, "#[derive(Clone, Copy, Debug, PartialEq, Eq)]\npub struct CollideFields",
        parts: 2
      )

    [structs_src | _] = String.split(rest, "\npub fn idCollideFields(", parts: 2)

    harness = """
    #![allow(non_snake_case, dead_code)]
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct CollideFields#{structs_src}

    #[test]
    fn deduplicated_fields_roundtrip() {
        let cf = CollideFields { a_b: 11, a_b_1: 22, a_b_1_1: 33 };
        let mut w = Vec::new();
        cf.to_words(&mut w);
        assert_eq!(w, vec![11, 22, 33]);
        assert_eq!(CollideFields::from_words(&w), cf);

        let co = CollideOrder { a_b_1: 44, a_b: 55, a_b_2: 66 };
        let mut w2 = Vec::new();
        co.to_words(&mut w2);
        assert_eq!(w2, vec![44, 55, 66]);
        assert_eq!(CollideOrder::from_words(&w2), co);

        let ck = CollideKinds {
            f0: 1,
            f0_1: 2,
            type_f: 3,
            type_f_1: 4,
            x: 5,
            x_1: 0x0102_0304_0506_0708,
        };
        let mut w3 = Vec::new();
        ck.to_words(&mut w3);
        assert_eq!(w3.len(), CollideKinds::WORDS);
        assert_eq!(CollideKinds::WORDS, 7);
        assert_eq!(CollideKinds::from_words(&w3), ck);
    }
    """

    harness_path = Path.join(dir, "src/dedup_harness.rs")
    bin_path = Path.join(dir, "dedup_harness")
    File.write!(harness_path, harness)

    {out, status} =
      System.cmd(rustc, ["--edition", "2021", "--test", harness_path, "-o", bin_path],
        stderr_to_stdout: true
      )

    assert status == 0, out
    {run_out, run_status} = System.cmd(bin_path, ["--quiet"], stderr_to_stdout: true)
    assert run_status == 0, run_out
  end

  defp run_host_layout_roundtrip_harness!(dir, lib) do
    case System.find_executable("rustc") || Path.join(System.user_home!(), ".cargo/bin/rustc") do
      path when is_binary(path) ->
        if File.exists?(path) do
          [_, rest] = String.split(lib, "fn u64_words(", parts: 2)
          [emitted_fns | _] = String.split(rest, "\nconst LAST_NONZERO_FOR_TEST", parts: 2)

          harness = """
          #![allow(non_snake_case, dead_code)]
          use std::cell::RefCell;

          pub struct Gpu {
              last: RefCell<Option<(u32, u32, Vec<Vec<u32>>)>>,
          }

          impl Gpu {
              fn mock() -> Self {
                  Self { last: RefCell::new(None) }
              }
              fn last(&self) -> (u32, u32, Vec<Vec<u32>>) {
                  self.last.borrow().clone().expect("expected run call")
              }
          }

          #[derive(Debug)]
          pub enum GpuError {
              Submit,
          }

          enum Kind {
              Element,
              Reduce,
              Scan,
          }

          struct Job {
              kind: Kind,
              shader: &'static str,
              shader_add: Option<&'static str>,
              n: u32,
              out_len: u32,
              arena_words: u32,
              identity: u32,
              scalars: Vec<u32>,
              inputs: Vec<Vec<u32>>,
          }

          fn run(gpu: &Gpu, job: Job) -> Result<Vec<u32>, GpuError> {
              let out_len = job.out_len as usize;
              let inp = job.inputs.clone();
              *gpu.last.borrow_mut() = Some((job.n, job.out_len, job.inputs));
              // Echo input words when sizes match so identity kernels test exact round-trip.
              if inp.len() == 1 && inp[0].len() == out_len {
                  Ok(inp[0].clone())
              } else {
                  Ok(vec![0; out_len])
              }
          }

          fn u64_words(#{emitted_fns}

          #[test]
          fn opt_pair_wbool_and_f32_struct_host_layouts_roundtrip() {
              let gpu = Gpu::mock();

              // OptBox: 10 words per element, exact stride for multiple elements
              let boxes = vec![
                  OptBox { o: Some(0x1234_5678), o64: Some(-42), p: (7, 0x0102_0304_0506_0708), flag: true, tag: 99 },
                  OptBox { o: None, o64: None, p: (8, 0), flag: false, tag: 100 },
              ];
              let mut packed = Vec::new();
              for b in &boxes {
                  b.to_words(&mut packed);
              }
              assert_eq!(packed.len(), boxes.len() * OptBox::WORDS);
              assert_eq!(OptBox::WORDS, 10);
              let got_boxes = optBoxId(&gpu, &boxes).unwrap();
              assert_eq!(got_boxes, boxes);
              assert_eq!(gpu.last().0, 2);
              assert_eq!(gpu.last().1, 20);

              // Top-level Opt U32 / U64 / I64
              let _ = divOpt32(&gpu, &[10, 20, 30]).unwrap();
              assert_eq!(gpu.last().0, 3);
              assert_eq!(gpu.last().1, 6);

              let _ = divOpt64(&gpu, &[10, 20]).unwrap();
              assert_eq!(gpu.last().0, 2);
              assert_eq!(gpu.last().1, 6);

              let opt_i64s = vec![Some(i64::MIN), None, Some(1234567890123)];
              assert_eq!(optI64Id(&gpu, &opt_i64s).unwrap(), opt_i64s);
              assert_eq!(gpu.last().0, 3);
              assert_eq!(gpu.last().1, 9);

              // Top-level Pair (u32, u64): lane count is pairs.len(), NOT word count!
              let pairs = vec![(1u32, 0xDEAD_BEEF_CAFE_BABEu64), (2u32, 42u64)];
              let _ = pairSwap(&gpu, &pairs).unwrap();
              assert_eq!(gpu.last().0, 2);
              assert_eq!(gpu.last().1, 6);
              assert_eq!(gpu.last().2[0].len(), 6);

              // Top-level WBool
              let flags = vec![true, false, true];
              let _ = boolNot(&gpu, &flags).unwrap();
              assert_eq!(gpu.last().0, 3);
              assert_eq!(gpu.last().1, 3);
              assert_eq!(gpu.last().2[0], vec![1, 0, 1]);

              // F32-bearing structs (direct and nested, incl. inside pair)
              let of = vec![OuterF { fp: FPair { x: 1.5, y: -2.25 }, tag: 5 }];
              assert_eq!(outerFMap(&gpu, &of).unwrap(), of);

              let opf = vec![OuterPairF { p: (7, FPair { x: 3.25, y: -0.5 }) }];
              assert_eq!(outerPairFId(&gpu, &opf).unwrap(), opf);
              assert_eq!(OuterPairF::WORDS, 3);
          }
          """

          harness_path = Path.join(dir, "src/host_layout_harness.rs")
          bin_path = Path.join(dir, "host_layout_harness")
          File.write!(harness_path, harness)

          {out, status} =
            System.cmd(
              path,
              ["--edition", "2021", "--test", harness_path, "-o", bin_path],
              stderr_to_stdout: true
            )

          assert status == 0, out
          {run_out, run_status} = System.cmd(bin_path, ["--quiet"], stderr_to_stdout: true)
          assert run_status == 0, run_out
        end

      _ ->
        :ok
    end
  end

  test "structured WGSL handles self-named parameters and pattern binders without false self-recursion" do
    src = """
    import "std:gpu.muro"

    data GradedBox : Type where
      mkGradedBox : Π (-ghost : String) → Π (val : U32) → GradedBox

    def bump : run Π (-ghost : String) → Π (bump : U32) → U32 :=
      λ (-ghost : String) → λ (bump : U32) →
        addi bump (toU32 1)

    def pick : run Π (b : GradedBox) → U32 :=
      λ (b : GradedBox) →
        match b motive (λ _ → U32)
          | mkGradedBox g pick => bump g pick

    def mapGraded : run Π (-n : Nat) → Π (xs : Vec GradedBox n) → Vec U32 n :=
      λ (-n : Nat) → λ (xs : Vec GradedBox n) →
        gmap GradedBox U32 n pick xs
    """

    assert {:ok, wgsl} = emit_src(src)
    assert wgsl =~ "// kernel mapGraded\n", wgsl
    refute wgsl =~ "// refused mapGraded:", wgsl
    assert wgsl =~ "struct MuroD_GradedBox"
    assert wgsl =~ "f0: u32,"
    refute wgsl =~ "f1:"
    assert wgsl =~ "fn muro_f_bump(p0_bump: u32) -> u32"
    assert wgsl =~ "fn muro_f_pick(p0_b: MuroD_GradedBox) -> u32"

    out = tmp("graded_shadow_wgsl")
    assert {:ok, _paths} = emit_src(src, out)
    lib_rs = File.read!(Path.join(out, "src/lib.rs"))
    assert lib_rs =~ "pub const WORDS: usize = 1;"
  end

  test "structured WGSL handles shadowed ggen/Vec lengths, refuses non-parameter ggen lengths, dead Vec Nat, and empty data" do
    src = """
    import "std:gpu.muro"

    data Void : Type where

    def genShadowNat : run Π (+n : Nat) → Π (+n : Nat) → Vec U64 n :=
      λ (+n : Nat) → λ (+n : Nat) →
        ggen U64 n (λ (i : Fin n) → toU64 7)

    def genShadowNatBody : run Π (+n : Nat) → Π (+n : Nat) → Vec U64 n :=
      λ (+n : Nat) → λ (+n : Nat) →
        ggen U64 n (λ (i : Fin n) → toU64 n)

    def shadowErasedVecLen : run Π (+n : Nat) → Π (-n : Nat) → Π (xs : Vec U64 n) → Vec U64 n :=
      λ (+n : Nat) → λ (-n : Nat) → λ (xs : Vec U64 n) →
        gmap U64 U64 n (λ (x : U64) → x) xs

    def genConstLen : run Π (+k : Nat) → Vec U64 4 :=
      λ (+k : Nat) →
        ggen U64 4 (λ (i : Fin 4) → toU64 7)

    def genSucLen : run Π (+n : Nat) → Vec U64 (suc n) :=
      λ (+n : Nat) →
        ggen U64 (suc n) (λ (i : Fin (suc n)) → toU64 7)

    def shadowVecNat : run Π (+n : Nat) → Π (xs : Vec U64 n) → Π (+n : Nat) → Π (xs : Vec U64 n) → Vec U64 n :=
      λ (+n : Nat) → λ (xs : Vec U64 n) → λ (+n : Nat) → λ (xs : Vec U64 n) →
        gmap U64 U64 n (λ (x : U64) → x) xs

    def sucVecLen : run Π (+m : Nat) → Π (xs : Vec U64 (suc m)) → Vec U64 (suc m) :=
      λ (+m : Nat) → λ (xs : Vec U64 (suc m)) →
        gmap U64 U64 (suc m) (λ (x : U64) → x) xs

    def deadVecNat : run Π (-n : Nat) → Π (xs : Vec Nat n) → Π (xs : Vec U64 n) → Vec U64 n :=
      λ (-n : Nat) → λ (xs : Vec Nat n) → λ (xs : Vec U64 n) →
        gmap U64 U64 n (λ (x : U64) → x) xs

    def mapVoid : run Π (-n : Nat) → Π (xs : Vec Void n) → Vec Void n :=
      λ (-n : Nat) → λ (xs : Vec Void n) →
        gmap Void Void n (λ (x : Void) → x) xs
    """

    dir = tmp("struct_len_shadow")
    muro_path = Path.join(dir, "struct_len_shadow.muro")
    File.write!(muro_path, src)
    assert Muro.check_file(muro_path) == :ok
    assert {:ok, text} = Muro.emit_wgsl(muro_path)

    for ok_k <- ~w(genShadowNat genShadowNatBody shadowErasedVecLen shadowVecNat sucVecLen) do
      assert text =~ "// kernel #{ok_k}\n", "expected #{ok_k} to emit:\n#{text}"
      refute text =~ "// refused #{ok_k}:", "unexpected refusal of #{ok_k}"
    end

    for bad_k <- ~w(genConstLen genSucLen deadVecNat mapVoid) do
      assert text =~ "// refused #{bad_k}:", "expected #{bad_k} to be refused:\n#{text}"
      refute text =~ "// kernel #{bad_k}\n", "unexpected emission of #{bad_k}"
    end

    # Shadowed outer n must not be read when live inner n is referenced in ggen body.
    gen_body_wgsl = kernel_src(text, "genShadowNatBody")
    assert gen_body_wgsl =~ "MuroU64(params.n, 0u)"
    refute gen_body_wgsl =~ "params.s_n"

    # suc m length must not leak into WGSL Params as an unused uniform.
    suc_vec_wgsl = kernel_src(text, "sucVecLen")
    refute suc_vec_wgsl =~ "s_m"

    assert {:ok, paths} = Muro.emit_wgsl(muro_path, out: dir)
    lib = File.read!(Path.join(dir, "src/lib.rs"))

    # Shadowed ggen dispatches on live inner n_1, never shadowed outer n.
    gen_fn = rust_fn_src(lib, "genShadowNat")
    assert gen_fn =~ "pub fn genShadowNat(gpu: &Gpu, n: u32, n_1: u64)"
    assert gen_fn =~ "let muro_n = u32::try_from(n_1)"
    refute gen_fn =~ "u32::try_from(n)"

    # Shadowed Vec with shadowed Nat length must not emit spurious assert_eq! between independent slices.
    sh_vec_fn = rust_fn_src(lib, "shadowVecNat")
    assert sh_vec_fn =~ "pub fn shadowVecNat(gpu: &Gpu, n: u32, xs: &[u64], xs_1: &[u64])"
    assert sh_vec_fn =~ "let _ = xs;"
    refute sh_vec_fn =~ "assert_eq!(xs.len(), xs_1.len()"

    # Outer live +n shadowed by inner erased -n must NOT be omitted as xs's length.
    sh_erased_fn = rust_fn_src(lib, "shadowErasedVecLen")
    assert sh_erased_fn =~ "pub fn shadowErasedVecLen(gpu: &Gpu, n: u32, xs: &[u64])"

    # suc m length is omitted from the Rust host signature.
    suc_vec_fn = rust_fn_src(lib, "sucVecLen")
    assert suc_vec_fn =~ "pub fn sucVecLen(gpu: &Gpu, xs: &[u64])"

    files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))
    assert length(files) == 5
    naga_check!(files)
    cargo_check_crate!(dir)
    cargo_clippy_crate(dir)

    # Verify at runtime with mock Gpu that genShadowNat dispatches inner n_1 and
    # shadowVecNat accepts independent lengths on the shadowed vs live Vec parameters.
    rustc =
      System.find_executable("rustc") || Path.join(System.user_home!(), ".cargo/bin/rustc")

    assert is_binary(rustc) and File.exists?(rustc), "rustc executable not found"
    [_, rest] = String.split(lib, "fn u64_words(", parts: 2)
    [emitted_fns | _] = String.split(rest, "\nconst LAST_NONZERO_FOR_TEST", parts: 2)

    harness = """
    #![allow(non_snake_case, dead_code)]
    use std::cell::RefCell;

    pub struct Gpu {
        last: RefCell<Option<(u32, u32, Vec<u32>, Vec<Vec<u32>>)>>,
    }

    impl Gpu {
        fn mock() -> Self { Self { last: RefCell::new(None) } }
        fn last(&self) -> (u32, u32, Vec<u32>, Vec<Vec<u32>>) {
            self.last.borrow().clone().expect("expected run call")
        }
    }

    #[derive(Debug)]
    pub enum GpuError { Submit }
    enum Kind { Element, Reduce, Scan }
    struct Job {
        kind: Kind,
        shader: &'static str,
        shader_add: Option<&'static str>,
        n: u32,
        out_len: u32,
        arena_words: u32,
        identity: u32,
        scalars: Vec<u32>,
        inputs: Vec<Vec<u32>>,
    }

    fn run(gpu: &Gpu, job: Job) -> Result<Vec<u32>, GpuError> {
        let out_len = job.out_len as usize;
        *gpu.last.borrow_mut() = Some((job.n, job.out_len, job.scalars, job.inputs));
        Ok(vec![0; out_len])
    }

    fn u64_words(#{emitted_fns}

    #[test]
    fn shadowed_ggen_and_vec_dispatch_runtime() {
        let gpu = Gpu::mock();
        let out = genShadowNat(&gpu, 99, 3).unwrap();
        assert_eq!(out.len(), 3);
        assert_eq!(gpu.last().0, 3);
        assert_eq!(gpu.last().1, 6);

        let out2 = shadowVecNat(&gpu, 1, &[100], &[10, 20, 30]).unwrap();
        assert_eq!(out2.len(), 3);
        assert_eq!(gpu.last().0, 3);
        assert_eq!(gpu.last().1, 6);
        assert_eq!(gpu.last().3[0].len(), 6);

        let out3 = sucVecLen(&gpu, &[5, 6]).unwrap();
        assert_eq!(out3.len(), 2);
        assert_eq!(gpu.last().0, 2);
        assert!(gpu.last().2.is_empty());
    }
    """

    harness_path = Path.join(dir, "src/shadow_len_harness.rs")
    bin_path = Path.join(dir, "shadow_len_harness")
    File.write!(harness_path, harness)

    {out, status} =
      System.cmd(rustc, ["--edition", "2021", "--test", harness_path, "-o", bin_path],
        stderr_to_stdout: true
      )

    assert status == 0, out
    {run_out, run_status} = System.cmd(bin_path, ["--quiet"], stderr_to_stdout: true)
    assert run_status == 0, run_out
  end

  test "structured WGSL and WgslHost deduplicate colliding and runtime-reserved struct names" do
    src = """
    import "std:gpu.muro"

    data Foo-Bar : Type where
      mkFooDash : Π (+a : U32) → Foo-Bar

    data Foo_Bar : Type where
      mkFooUnder : Π (+b : U64) → Foo_Bar

    data Foo_Bar_1 : Type where
      mkFooOne : Π (+c : I64) → Foo_Bar_1

    data Gpu : Type where
      mkGpu : Π (+g : U32) → Gpu

    data GpuError : Type where
      mkGpuError : Π (+code : U32) → GpuError

    data Ready : Type where
      mkReady : Π (+r : U32) → Ready

    data Job : Type where
      mkJob : Π (+j : U32) → Job

    data Resources : Type where
      mkRes : Π (+gpu : Gpu) → Π (+fb1 : Foo-Bar) → Π (+fb2 : Foo_Bar) → Resources

    def mapCollide : run Π (-n : Nat) → Π (xs : Vec Foo-Bar n) → Π (ys : Vec Foo_Bar n) → Vec Foo_Bar_1 n :=
      λ (-n : Nat) → λ (xs : Vec Foo-Bar n) → λ (ys : Vec Foo_Bar n) →
        gzip Foo-Bar Foo_Bar Foo_Bar_1 n xs
          (λ (x : Foo-Bar) → λ (y : Foo_Bar) →
            match x motive (λ _ → Foo_Bar_1)
              | mkFooDash a =>
                  (match y motive (λ _ → Foo_Bar_1)
                    | mkFooUnder b => mkFooOne (asI64 (addi (asU64 a) b))))
          ys

    def mapGpu : run Π (-n : Nat) → Π (xs : Vec Gpu n) → Vec Gpu n :=
      λ (-n : Nat) → λ (xs : Vec Gpu n) →
        gmap Gpu Gpu n (λ (x : Gpu) → x) xs

    def mapRuntime : run Π (-n : Nat) → Π (xs : Vec Resources n) → Vec (GpuError × (Ready × Job)) n :=
      λ (-n : Nat) → λ (xs : Vec Resources n) →
        gmap Resources (GpuError × (Ready × Job)) n
          (λ (r : Resources) →
            match r motive (λ _ → GpuError × (Ready × Job))
              | mkRes g f1 _ =>
                  (match g motive (λ _ → GpuError × (Ready × Job))
                    | mkGpu v =>
                        (match f1 motive (λ _ → GpuError × (Ready × Job))
                          | mkFooDash a => (mkGpuError (addi v a), (mkReady v, mkJob a)))))
          xs
    """

    dir = tmp("struct_name_dedup")
    muro_path = Path.join(dir, "struct_name_dedup.muro")
    File.write!(muro_path, src)
    assert Muro.check_file(muro_path) == :ok
    assert {:ok, paths} = Muro.emit_wgsl(muro_path, out: dir)

    collide_wgsl = File.read!(Path.join(dir, "kernels/mapCollide.wgsl"))
    assert collide_wgsl =~ "struct MuroD_Foo_Bar {"
    assert collide_wgsl =~ "struct MuroD_Foo_Bar_1 {"
    assert collide_wgsl =~ "struct MuroD_Foo_Bar_2 {"

    lib = File.read!(Path.join(dir, "src/lib.rs"))
    assert lib =~ "pub struct Foo_Bar {"
    assert lib =~ "pub struct Foo_Bar_1 {"
    assert lib =~ "pub struct Foo_Bar_2 {"
    assert lib =~ "pub struct Gpu {"
    assert lib =~ "pub struct Gpu_1 {"
    assert lib =~ "pub enum GpuError {"
    assert lib =~ "pub struct GpuError_1 {"
    assert lib =~ "pub struct Ready<'a> {"
    assert lib =~ "pub struct Ready_1 {"
    assert lib =~ "pub struct Job_1 {"
    assert lib =~ "pub struct Resources_1 {"
    assert lib =~ "pub fn mapGpu(gpu: &Gpu, xs: &[Gpu_1]) -> Result<Vec<Gpu_1>, GpuError>"

    assert lib =~
             "pub fn mapRuntime(gpu: &Gpu, xs: &[Resources_1]) -> Result<Vec<(GpuError_1, (Ready_1, Job_1))>, GpuError>"

    files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))
    assert length(files) == 3
    naga_check!(files)
    cargo_check_crate!(dir)
    cargo_clippy_crate(dir)
  end

  test "WgslHost exposes wgpu_device and wgpu_queue without emitting pub fn device" do
    dir = tmp("host_accessors")
    assert {:ok, _paths} = Muro.emit_wgsl("examples/gpu_kernels.muro", out: dir)
    lib = File.read!(Path.join(dir, "src/lib.rs"))
    assert lib =~ "pub fn wgpu_device(&self) -> &wgpu::Device"
    assert lib =~ "pub fn wgpu_queue(&self) -> &wgpu::Queue"
    assert lib =~ "wgpu::PowerPreference::HighPerformance"
    refute lib =~ "pub fn device("
    refute lib =~ "pub fn queue("
  end

  test "structured WGSL lowers large structs to a per-thread storage arena with in-place updates and loop-safe Nat dispatch" do
    src = """
    import "std:gpu.muro"

    data Quad4 : Type where
      quad4 : Π (+a : U32) → Π (+b : U32) → Π (+c : U32) → Π (+d : U32) → Quad4

    data Big7 : Type where
      big7 :
        Π (+x0 : Quad4) → Π (+x1 : Quad4) → Π (+x2 : Quad4) → Π (+x3 : Quad4) →
        Π (+x4 : Quad4) → Π (+x5 : Quad4) → Π (+x6 : Quad4) → Big7

    def qZero : run Quad4 := quad4 (toU32 0) (toU32 0) (toU32 0) (toU32 0)
    def bigZero : run Big7 := big7 qZero qZero qZero qZero qZero qZero qZero

    def bigGet : run Π (+v : Big7) → Π (+i : Nat) → Quad4 :=
      λ (+v : Big7) → λ (+i : Nat) →
        match v motive (λ _ → Quad4)
          | big7 x0 x1 x2 x3 x4 x5 x6 =>
              (match i motive (λ _ → Quad4)
                | 0 => x0
                | suc i1 => (match i1 motive (λ _ → Quad4)
                  | 0 => x1
                  | suc i2 => (match i2 motive (λ _ → Quad4)
                    | 0 => x2
                    | suc i3 => (match i3 motive (λ _ → Quad4)
                      | 0 => x3
                      | suc i4 => (match i4 motive (λ _ → Quad4)
                        | 0 => x4
                        | suc i5 => (match i5 motive (λ _ → Quad4)
                          | 0 => x5
                          | suc _ => x6))))))

    def bigSet : run Π (+v : Big7) → Π (+i : Nat) → Π (+q : Quad4) → Big7 :=
      λ (+v : Big7) → λ (+i : Nat) → λ (+q : Quad4) →
        match v motive (λ _ → Big7)
          | big7 x0 x1 x2 x3 x4 x5 x6 =>
              (match i motive (λ _ → Big7)
                | 0 => big7 q x1 x2 x3 x4 x5 x6
                | suc i1 => (match i1 motive (λ _ → Big7)
                  | 0 => big7 x0 q x2 x3 x4 x5 x6
                  | suc i2 => (match i2 motive (λ _ → Big7)
                    | 0 => big7 x0 x1 q x3 x4 x5 x6
                    | suc i3 => (match i3 motive (λ _ → Big7)
                      | 0 => big7 x0 x1 x2 q x4 x5 x6
                      | suc i4 => (match i4 motive (λ _ → Big7)
                        | 0 => big7 x0 x1 x2 x3 q x5 x6
                        | suc i5 => (match i5 motive (λ _ → Big7)
                          | 0 => big7 x0 x1 x2 x3 x4 q x6
                          | suc _ => big7 x0 x1 x2 x3 x4 x5 q))))))

    def qAdd : run Π (+p : Quad4) → Π (+q : Quad4) → Quad4 :=
      λ (+p : Quad4) → λ (+q : Quad4) →
        match p motive (λ _ → Quad4)
          | quad4 a0 a1 a2 a3 =>
              (match q motive (λ _ → Quad4)
                | quad4 b0 b1 b2 b3 =>
                    quad4 (addi a0 b0) (addi a1 b1) (addi a2 b2) (addi a3 b3))

    def bigAddGo : run Π (+rem : Nat) → Π (+acc : Big7) → Π (+rhs : Big7) → Big7 :=
      λ (+rem : Nat) → λ (+acc : Big7) → λ (+rhs : Big7) →
        match rem motive (λ _ → Big7)
          | 0 => acc
          | suc i =>
              bigAddGo i (bigSet acc i (qAdd (bigGet acc i) (bigGet rhs i))) rhs

    def phaseLoop : run Π (+rem : Nat) → Π (+phase : Nat) → Π (+acc : Big7) → Big7 :=
      λ (+rem : Nat) → λ (+phase : Nat) → λ (+acc : Big7) →
        match rem motive (λ _ → Big7)
          | 0 => acc
          | suc r =>
              (match phase motive (λ _ → Big7)
                | 0 => phaseLoop r 1 (bigAddGo 7 acc acc)
                | suc p1 =>
                    (match p1 motive (λ _ → Big7)
                      | 0 => phaseLoop r 2 (bigSet acc 0 (quad4 (toU32 1) (toU32 2) (toU32 3) (toU32 4)))
                      | suc _ => acc))

    def runArena : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) →
        gmap Big7 Big7 n (λ (x : Big7) → phaseLoop 4 0 (bigAddGo 7 bigZero x)) xs
    """

    dir = tmp("arena_lowering")
    muro_path = Path.join(dir, "arena_test.muro")
    File.write!(muro_path, src)
    assert :ok = Muro.check_file(muro_path)

    crate_dir = Path.join(dir, "crate")
    assert {:ok, _paths} = Muro.emit_wgsl(muro_path, out: crate_dir)

    wgsl_path = Path.join([crate_dir, "kernels", "runArena.wgsl"])
    wgsl = File.read!(wgsl_path)
    lib = File.read!(Path.join(crate_dir, "src/lib.rs"))

    # Per-thread storage arena is emitted for >= 24-word structs (Big7 = 28 words)
    assert wgsl =~ ~r/const MURO_ARENA_WORDS: u32 = \d+u;/
    assert wgsl =~ "@group(0) @binding(3) var<storage, read_write> muro_arena: array<u32>;"
    assert wgsl =~ "return muro_a_zero(28u);"
    # Linear-stride arithmetic replaces multi-arm switches for uniform field indexing
    assert wgsl =~ "min(p1_i, 6u) * 4u"
    # In-place accumulator lowering eliminates return type and whole-struct copies on bigAddGo
    assert wgsl =~ ~r/fn muro_f_bigAddGo\([^)]*\)\s*\{/
    assert wgsl =~ ~r/muro_a_store_MuroD_Quad4\(\(pin1_acc \+ \(min\([^,]+, 6u\) \* 4u\)\)/
    # Tail-position Nat chain inside phaseLoop must not emit break inside a WGSL switch
    [phase_fn] = Regex.run(~r/fn muro_f_phaseLoop\b.*?\n\}/s, wgsl)
    refute phase_fn =~ "switch ("
    assert phase_fn =~ "break;"
    # Aliased call bigAddGo 7 acc acc must copy before mutating instead of aliasing pin2_acc
    assert phase_fn =~ "muro_a_copy("
    # Host passes non-zero arena_words for the scratch buffer
    assert lib =~ ~r/arena_words: [1-9]\d*,/

    naga_check!([wgsl_path])
    cargo_check_crate!(crate_dir)
    cargo_clippy_crate(crate_dir)
  end

  test "storage arena regression suite: deferred sizing, loop mutator ordering, aliases, and shadowing" do
    dir = tmp("arena_regressions")
    muro_path = Path.join(dir, "arena_reg.muro")
    File.write!(muro_path, Muro.ArenaRegressionFixture.book())
    assert :ok = Muro.check_file(muro_path)

    crate_dir = Path.join(dir, "crate")
    assert {:ok, paths} = Muro.emit_wgsl(muro_path, out: crate_dir)

    wgsl_files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))
    expected_kernels = ~w(
      runLoopOOB runLoopOOBStg runNonTailAlloc runLoopB1 runLoopB2 runLoopCycle
      runLoopChain runBadMut runBadLoop runLazyFieldAlias runSelfAliasFresh
      runIndirectAlias runIndirectAliasPair runIndirectAliasInvLoop
      runBugLocalTagStrip runBugLocalTagField runTwoAliasesMut runNestedMdataFresh
      runLetpMdataFresh runLetFstAlias runBigMedSet runBigMedMut runBigMedLoop
      runOverwriteA runOverwriteA2 runOverwriteNat runDupDestr
      runBigSetShadow runShadowedMut runShadowedLoop runBadWrap runLetShadowLoop
      runShadowNatLoop runSetByOwnIdx runGetByOwnIdx runDupBind
    )

    assert length(wgsl_files) == length(expected_kernels)

    for k <- expected_kernels do
      wgsl = File.read!(Path.join([crate_dir, "kernels", "#{k}.wgsl"]))
      assert wgsl =~ "arrayLength(&muro_arena) / MURO_ARENA_WORDS", "missing bounds guard in #{k}"
      assert wgsl =~ "var<private> muro_sp_base: u32;", "missing sp_base in #{k}"
      assert wgsl =~ "var<private> muro_sp_end: u32;", "missing sp_end in #{k}"
      assert wgsl =~ "if (dst > src && dst < src + words)", "missing overlap-safe copy in #{k}"
    end

    # Bug 1: deferred :mut_stmt call must include callee_peak AFTER ls and staging allocs
    oob_wgsl = File.read!(Path.join([crate_dir, "kernels", "runLoopOOB.wgsl"]))
    [_, oob_words_s] = Regex.run(~r/const MURO_ARENA_WORDS: u32 = (\d+)u;/, oob_wgsl)

    # Must exceed the buggy 224 words: main + runOne + 2 slots + 2 fresh big7 + heavyMut (3 Big7 = 84)
    assert String.to_integer(oob_words_s) >= 256, "MURO_ARENA_WORDS too small: #{oob_words_s}"

    oob_stg_wgsl = File.read!(Path.join([crate_dir, "kernels", "runLoopOOBStg.wgsl"]))
    [_, stg_words_s] = Regex.run(~r/const MURO_ARENA_WORDS: u32 = (\d+)u;/, oob_stg_wgsl)
    # Staging copies for swap + heavyMut peak must all be covered
    assert String.to_integer(stg_words_s) >= 224, "MURO_ARENA_WORDS too small: #{stg_words_s}"

    # Bug 2a: loopB1 must run muro_f_bigAddGo BEFORE overwriting p2_b via muro_a_copy inside the loop
    b1_wgsl = File.read!(Path.join([crate_dir, "kernels", "runLoopB1.wgsl"]))
    [b1_fn] = Regex.run(~r/fn muro_f_loopB1\b.*?\n\}/s, b1_wgsl)
    [_, b1_loop] = String.split(b1_fn, "loop {", parts: 2)
    {add_pos, _} = :binary.match(b1_loop, "muro_f_bigAddGo(")
    {copy_pos, _} = :binary.match(b1_loop, "muro_a_copy(p2_b,")
    assert add_pos < copy_pos, "loopB1 overwrote p2_b before bigAddGo read it:\n#{b1_fn}"

    # Bug 2b: loopB2 must run muro_f_bigAddGo BEFORE overwriting p1_b via inplace store inside the loop
    b2_wgsl = File.read!(Path.join([crate_dir, "kernels", "runLoopB2.wgsl"]))
    [b2_fn] = Regex.run(~r/fn muro_f_loopB2\b.*?\n\}/s, b2_wgsl)
    [_, b2_loop] = String.split(b2_fn, "loop {", parts: 2)
    {add2_pos, _} = :binary.match(b2_loop, "muro_f_bigAddGo(")
    {store_pos, _} = :binary.match(b2_loop, "muro_a_store_MuroD_Quad4((p1_b +")
    assert add2_pos < store_pos, "loopB2 overwrote p1_b before bigAddGo read it:\n#{b2_fn}"

    # Bug 3a: badMut must not mutate p0_p in place before reading aliasA
    bm_wgsl = File.read!(Path.join([crate_dir, "kernels", "runBadMut.wgsl"]))

    assert bm_wgsl =~ ~r/fn muro_f_badMut\([^)]*\) -> u32/,
           "badMut should not lower as in-place mutator:\n#{bm_wgsl}"

    # Bug 3b: badLoop must copy before calling muro_f_bigRevAddGo when snap aliases acc
    bl_wgsl = File.read!(Path.join([crate_dir, "kernels", "runBadLoop.wgsl"]))
    [bl_fn] = Regex.run(~r/fn muro_f_badLoop\b.*?\n\}/s, bl_wgsl)
    assert bl_fn =~ "muro_a_copy(", "badLoop must copy aliased snap before bigRevAddGo:\n#{bl_fn}"

    # Bug 4: overwriteA / overwriteA2 / overwriteNat must not compile to silent no-op mutators
    for fname <- ~w(overwriteA overwriteA2 overwriteNat) do
      kname = "run" <> String.upcase(String.slice(fname, 0, 1)) <> String.slice(fname, 1..-1//1)
      wgsl = File.read!(Path.join([crate_dir, "kernels", "#{kname}.wgsl"]))

      assert wgsl =~ ~r/fn muro_f_#{fname}\([^)]*\) -> u32/,
             "#{fname} should not be a no-op mutator:\n#{wgsl}"
    end

    # Bug 5b: setByOwnIdx must switch on the struct's own field, never outer parameter p0_i
    own_wgsl = File.read!(Path.join([crate_dir, "kernels", "runSetByOwnIdx.wgsl"]))
    [own_fn] = Regex.run(~r/fn muro_f_setByOwnIdx\b.*?\n\}/s, own_wgsl)
    refute own_fn =~ "min(p0_i,", "setByOwnIdx must not index by outer shadowed p0_i:\n#{own_fn}"

    # Bug 5c: dupBind must not silently treat shadowed field 0 as unchanged
    dup_wgsl = File.read!(Path.join([crate_dir, "kernels", "runDupBind.wgsl"]))

    assert dup_wgsl =~ ~r/fn muro_f_dupBind\([^)]*\) -> u32/,
           "dupBind should not lower as single-field mutator:\n#{dup_wgsl}"

    # Round 4 Bug 1: mdata/letp/fst must preserve outer provenance and copy before bigRevAddGo
    for k <- ~w(
      runBugLocalTagStrip runBugLocalTagField runTwoAliasesMut
      runNestedMdataFresh runLetpMdataFresh runLetFstAlias
    ) do
      wgsl = File.read!(Path.join([crate_dir, "kernels", "#{k}.wgsl"]))
      [fn_src] = Regex.run(~r/fn muro_f_#{k}One\b.*?\n\}/s, wgsl)

      assert fn_src =~ ~r/muro_a_copy\(_t\d+_mut,/,
             "#{k} failed to copy aliased arena arg before mutator:\n#{fn_src}"

      refute Regex.match?(~r/muro_f_bigRevAddGo\(7u,\s*([A-Za-z0-9_]+),\s*\1\)/, fn_src),
             "#{k} passed identical aliased pointer to bigRevAddGo:\n#{fn_src}"
    end

    # Round 4 strengthened indirect-alias coverage: genuine mut_param == nil helpers (ret_prov)
    ind_wgsl = File.read!(Path.join([crate_dir, "kernels", "runIndirectAlias.wgsl"]))

    assert ind_wgsl =~ ~r/fn muro_f_chooseBig\([^)]*\) -> u32/,
           "chooseBig must compile as mut_param == nil helper returning u32:\n#{ind_wgsl}"

    [ind_loop_fn] = Regex.run(~r/fn muro_f_indirectAliasLoop\b.*?\n\}/s, ind_wgsl)

    assert ind_loop_fn =~ "muro_a_copy(",
           "indirectAliasLoop must copy aliased acc before bigRevAddGo:\n#{ind_loop_fn}"

    ind_pair_wgsl = File.read!(Path.join([crate_dir, "kernels", "runIndirectAliasPair.wgsl"]))

    assert ind_pair_wgsl =~ ~r/fn muro_f_firstOfPair\([^)]*\) -> u32/,
           "firstOfPair must compile as mut_param == nil helper returning u32:\n#{ind_pair_wgsl}"

    [ind_pair_fn] = Regex.run(~r/fn muro_f_indirectAliasPairLoop\b.*?\n\}/s, ind_pair_wgsl)

    assert ind_pair_fn =~ "muro_a_copy(",
           "indirectAliasPairLoop must copy aliased field before bigRevAddGo:\n#{ind_pair_fn}"

    ind_inv_wgsl = File.read!(Path.join([crate_dir, "kernels", "runIndirectAliasInvLoop.wgsl"]))

    assert ind_inv_wgsl =~ ~r/fn muro_f_pickInvLoop\([^)]*\) -> u32/,
           "pickInvLoop must compile as mut_param == nil tail loop returning u32:\n#{ind_inv_wgsl}"

    [ind_inv_fn] = Regex.run(~r/fn muro_f_indirectAliasInvLoop\b.*?\n\}/s, ind_inv_wgsl)

    assert ind_inv_fn =~ "muro_a_copy(",
           "indirectAliasInvLoop must copy aliased acc before bigRevAddGo:\n#{ind_inv_fn}"

    # Round 4 Bug 2: arena struct with medium-struct (8..23 words) fields updated via detect_arena_update_fn
    med_set_wgsl = File.read!(Path.join([crate_dir, "kernels", "runBigMedSet.wgsl"]))

    assert med_set_wgsl =~
             ~r/fn muro_f_bigMedSet\(p0_v: u32, p1_i: u32, p2_m: ptr<function, MuroD_Med8>\)/,
           "bigMedSet must lower as pointer-accepting arena setter:\n#{med_set_wgsl}"

    assert med_set_wgsl =~ "muro_a_store_MuroD_Med8((p0_v + (min(p1_i, 3u) * 8u)), (*p2_m));",
           "bigMedSet must dereference medium struct ptr when storing:\n#{med_set_wgsl}"

    naga_check!(wgsl_files)
    cargo_check_crate!(crate_dir)
    cargo_clippy_crate(crate_dir)
  end

  test "storage arena provenance lattice fails closed on empty or unknown provenance and preserves outer roots" do
    alias Muro.Emit.Wgsl.Structured

    empty_roots = {:roots, MapSet.new()}
    outer_let = {:roots, MapSet.new([[:let, 1]])}
    written = MapSet.new([[:loop, 0]])

    # Only explicit :fresh is safe to mutate in place; empty/unknown/non_arena fail closed.
    assert Structured.arena_prov_fresh?(:fresh)
    refute Structured.arena_prov_fresh?(empty_roots)
    refute Structured.arena_prov_fresh?(:unknown)
    refute Structured.arena_prov_fresh?(:non_arena)
    refute Structured.arena_prov_fresh?(outer_let)

    # Empty or unknown provenance conservatively overlaps any written root set.
    refute Structured.prov_overlaps_roots?(:fresh, written)
    assert Structured.prov_overlaps_roots?(empty_roots, written)
    assert Structured.prov_overlaps_roots?(:unknown, written)
    assert Structured.prov_overlaps_roots?(:non_arena, written)

    # Inner mdata scope cannot erase an enclosing let scope tag.
    inner_field = Structured.prov_enter_scope(outer_let, [:mdata, 2, 0])
    assert Structured.prov_exit_scope(outer_let, [:mdata, 2], outer_let) == outer_let
    assert Structured.prov_exit_scope(inner_field, [:mdata, 2], outer_let) == outer_let

    # Distinct projections of the same outer binding retain their shared outer root.
    proj_a = Structured.prov_enter_scope(outer_let, [:let, 3])
    proj_b = Structured.prov_enter_scope(outer_let, [:let, 4])
    assert Structured.prov_overlaps_roots?(proj_a, MapSet.new([[:let, 1]]))
    assert Structured.prov_overlaps_roots?(proj_b, MapSet.new([[:let, 1]]))

    # Joining with empty roots or unknown fails closed to :unknown.
    assert Structured.prov_join(:fresh, empty_roots) == :unknown
    assert Structured.prov_join(outer_let, :unknown) == :unknown
    assert Structured.prov_enter_scope(empty_roots, [:mdata, 5, 0]) == :unknown
    assert Structured.prov_exit_scope(empty_roots, [:mdata, 5], :fresh) == :unknown
  end

  test "storage arena verifier refuses unsafe schedules and host refuses u32 arena overflow" do
    alias Muro.Emit.Wgsl.Structured
    alias Muro.Emit.WgslHost

    # Verifier computes peak of deferred call after staging allocation
    lines_deferred = [
      "let _muro_loop_sp: u32 = muro_sp;",
      "loop {",
      "    let _t0_ar: u32 = muro_a_alloc(28u);",
      "    let _t1_stg: u32 = muro_a_alloc(28u);",
      "    muro_f_heavy(2u, pin1_a);",
      "    muro_sp = _muro_loop_sp;",
      "    continue;",
      "}"
    ]

    assert {:ok, 140, 0} =
             Structured.verify_arena_lines(
               lines_deferred,
               %{"muro_f_heavy" => %{peak: 84, delta: 0}},
               "test"
             )

    # Verifier refuses unbounded loop arena growth (missing muro_sp reset before continue)
    lines_unbounded = [
      "let _muro_loop_sp: u32 = muro_sp;",
      "loop {",
      "    let _t0_ar: u32 = muro_a_alloc(28u);",
      "    continue;",
      "}"
    ]

    assert {:error, {:arena_error, msg1}} =
             Structured.verify_arena_lines(lines_unbounded, %{}, "unbounded")

    assert msg1 =~ "unbounded loop arena growth"

    # Verifier refuses loop fall-through growth without sp reset
    lines_fallthrough = [
      "loop {",
      "    let _t0_ar: u32 = muro_a_alloc(28u);",
      "}"
    ]

    assert {:error, {:arena_error, msg2}} =
             Structured.verify_arena_lines(lines_fallthrough, %{}, "fallthrough")

    assert msg2 =~ "unbounded loop arena growth"

    # Verifier refuses reset without matching saved sp
    assert {:error, {:arena_error, msg3}} =
             Structured.verify_arena_lines(["muro_sp = _muro_loop_sp;"], %{}, "no_save")

    assert msg3 =~ "without saved loop sp"

    # Verifier refuses dynamic allocation size
    assert {:error, {:arena_error, msg4}} =
             Structured.verify_arena_lines(["let x: u32 = muro_a_alloc(n);"], %{}, "dyn")

    assert msg4 =~ "non-constant muro_a_alloc argument"

    # Elixir and Rust WgslHost reject n * arena_words > u32::MAX (prevents WGSL u32 wraparound)
    assert {:ok, 0} = WgslHost.checked_arena_words(100, 0)
    assert {:ok, 4_294_967_295} = WgslHost.checked_arena_words(4_294_967_295, 1)
    assert :error = WgslHost.checked_arena_words(100_000_000, 64)
    assert :error = WgslHost.checked_arena_words(4_294_967_295, 2)

    dir = tmp("arena_host_overflow")
    muro_path = Path.join(dir, "overflow.muro")
    File.write!(muro_path, Muro.ArenaRegressionFixture.book())
    crate_dir = Path.join(dir, "crate")
    assert {:ok, _paths} = Muro.emit_wgsl(muro_path, out: crate_dir)
    lib = File.read!(Path.join(crate_dir, "src/lib.rs"))

    assert lib =~ "fn checked_arena_words(n: u32, arena_words: u32) -> Result<u64, GpuError>"
    assert lib =~ "n.checked_mul(arena_words)"

    # Compile and execute the emitted Rust checked_arena_words directly with rustc --test
    rustc = System.find_executable("rustc") || Path.join(System.user_home!(), ".cargo/bin/rustc")
    assert is_binary(rustc) and File.exists?(rustc), "rustc executable not found"

    [checked_fn_src] =
      Regex.run(
        ~r/fn checked_arena_words\(n: u32, arena_words: u32\) -> Result<u64, GpuError> \{.*?\n\}/s,
        lib
      )

    harness = """
    #[derive(Debug, PartialEq, Eq)]
    pub enum GpuError {
        Dispatch,
    }

    #{checked_fn_src}

    #[test]
    fn checked_arena_words_prevents_u32_wrap() {
        assert_eq!(checked_arena_words(100, 0), Ok(0));
        assert_eq!(checked_arena_words(1024, 4144), Ok(4_243_456));
        assert_eq!(checked_arena_words(u32::MAX, 1), Ok(u64::from(u32::MAX)));
        assert_eq!(checked_arena_words(100_000_000, 64), Err(GpuError::Dispatch));
        assert_eq!(checked_arena_words(u32::MAX, 2), Err(GpuError::Dispatch));
    }
    """

    harness_path = Path.join(dir, "arena_overflow_test.rs")
    bin_path = Path.join(dir, "arena_overflow_test")
    File.write!(harness_path, harness)

    {out, status} =
      System.cmd(rustc, ["--edition", "2021", "--test", harness_path, "-o", bin_path],
        stderr_to_stdout: true
      )

    assert status == 0, out
    {run_out, run_status} = System.cmd(bin_path, ["--quiet"], stderr_to_stdout: true)
    assert run_status == 0, run_out

    # GpuRollout checked arithmetic
    gpu_rollout_src = File.read!("lib/muro/synth/numeric/gpu_rollout.ex")
    assert gpu_rollout_src =~ ".checked_mul(arena_words)"
  end

  test "structured WGSL refuses closed shift literals above 2^32 - 1 while accepting valid shifts" do
    src = """
    import "std:gpu.muro"

    def shlOk32 : run Π (-n : Nat) → Π (xs : Vec U32 n) → Vec U32 n :=
      λ (-n : Nat) → λ (xs : Vec U32 n) →
        gmap U32 U32 n (λ (x : U32) → shli x 4294967295) xs

    def shrOk64 : run Π (-n : Nat) → Π (xs : Vec I64 n) → Vec I64 n :=
      λ (-n : Nat) → λ (xs : Vec I64 n) →
        gmap I64 I64 n (λ (x : I64) → shri x 64) xs

    def shlHuge32 : run Π (-n : Nat) → Π (xs : Vec U32 n) → Vec U32 n :=
      λ (-n : Nat) → λ (xs : Vec U32 n) →
        gmap U32 U32 n (λ (x : U32) → shli x 4294967296) xs

    def shrHuge64 : run Π (-n : Nat) → Π (xs : Vec U64 n) → Vec U64 n :=
      λ (-n : Nat) → λ (xs : Vec U64 n) →
        gmap U64 U64 n (λ (x : U64) → shri x 4294967296) xs

    def shrHugeI64 : run Π (-n : Nat) → Π (xs : Vec I64 n) → Vec I64 n :=
      λ (-n : Nat) → λ (xs : Vec I64 n) →
        gmap I64 I64 n (λ (x : I64) → shri x 4294967296) xs
    """

    dir = tmp("shift_literal_guard")
    path = Path.join(dir, "shift_guard.muro")
    File.write!(path, src)
    assert :ok = Muro.check_file(path)
    assert {:ok, text} = Muro.emit_wgsl(path)

    assert text =~ "// kernel shlOk32\n"
    assert text =~ "// kernel shrOk64\n"
    assert text =~ "// refused shlHuge32:"
    assert text =~ "// refused shrHuge64:"
    assert text =~ "// refused shrHugeI64:"
    refute text =~ "// kernel shlHuge32\n"
    refute text =~ "// kernel shrHuge64\n"
    refute text =~ "// kernel shrHugeI64\n"
  end

  defp kernel_reason(kernels, name) do
    Enum.find(kernels, &(&1.name == name)).reason
  end

  defp emit_src(src, out \\ nil) do
    dir = tmp("book")
    path = Path.join(dir, "f32.muro")
    File.write!(path, src)

    if out do
      Muro.emit_wgsl(path, out: out)
    else
      Muro.emit_wgsl(path)
    end
  end

  defp capture_book do
    """
    import "std:gpu.muro"

    def help2 : run Π (p : F32) → Π (q : F32) → F32 :=
      λ (p : F32) → λ (q : F32) → fadd p q

    def sqAdd : run Π (+p : F32) → Π (q : F32) → F32 :=
      λ (+p : F32) → λ (q : F32) → fadd (fmul p p) q

    def flatLane : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (a : F32) → λ (_b : F32) → λ (_c : F32) → λ (_d : F32) → λ (acc : F32) →
          fadd acc (((λ (+a : F32) → λ (+b : F32) → fadd a b) (f32 1.0)) a)) (f32 0.0)

    def nestLane : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (_a : F32) → λ (_b : F32) → λ (_c : F32) → λ (_d : F32) → λ (acc : F32) →
          fadd acc ((λ (+a : F32) → (λ (+b : F32) → fadd a b) a) (f32 1.0))) (f32 0.0)

    def helpLane : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (a : F32) → λ (_b : F32) → λ (_c : F32) → λ (_d : F32) → λ (acc : F32) →
          fadd acc (help2 (f32 1.0) a)) (f32 0.0)

    def contLane : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (a : F32) → λ (_b : F32) → λ (_c : F32) → λ (_d : F32) → λ (acc : F32) →
          fadd acc ((λ (+t : F32) → ((λ (+a : F32) → λ (+b : F32) → fadd a b) (f32 1.0)) t) a)) (f32 0.0)

    def letLane : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (a : F32) → λ (_b : F32) → λ (_c : F32) → λ (_d : F32) → λ (acc : F32) →
          fadd acc ((λ (+p : F32) → ((λ (+p : F32) → λ (+q : F32) → fadd p q) (f32 1.0)) p) a)) (f32 0.0)

    def scalarFold : run Π (+g : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (+g : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (_a : F32) → λ (_b : F32) → λ (_c : F32) → λ (_d : F32) → λ (acc : F32) →
          fadd acc (((λ (+g : F32) → λ (+b : F32) → fadd (fmul g g) b) (f32 2.0)) g)) (f32 0.0)

    def scalarNest : run Π (+g : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (+g : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (_a : F32) → λ (_b : F32) → λ (_c : F32) → λ (_d : F32) → λ (acc : F32) →
          fadd acc ((λ (+g : F32) → (λ (+b : F32) → fadd (fmul g g) b) g) (f32 2.0))) (f32 0.0)

    def scalarHelp : run Π (+g : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (+g : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (_a : F32) → λ (_b : F32) → λ (_c : F32) → λ (_d : F32) → λ (acc : F32) →
          fadd acc (sqAdd (f32 2.0) g)) (f32 0.0)

    def pairLane : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (a : F32) → λ (_b : F32) → λ (_c : F32) → λ (_d : F32) → λ (acc : F32) →
          fadd acc ((λ (+a : F32) →
            let (p, q) = ((((λ (+a : F32) → λ (+b : F32) → fadd a b) (f32 1.0)) a), a) in
              fadd p q) a)) (f32 0.0)

    def pairOuter : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (a : F32) → λ (_b : F32) → λ (_c : F32) → λ (_d : F32) → λ (acc : F32) →
          let (a, b) = ((f32 1.0), a) in fadd acc (fadd a b)) (f32 0.0)

    def armLane : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (a : F32) → λ (_b : F32) → λ (_c : F32) → λ (_d : F32) → λ (acc : F32) →
          fadd acc ((λ (+a : F32) →
            match (flt (f32 0.0) (f32 1.0)) motive (λ _ → F32)
              | wtrue => (((λ (+a : F32) → λ (+b : F32) → fadd a b) (f32 1.0)) a)
              | wfalse => (((λ (+a : F32) → λ (+b : F32) → fadd a b) (f32 2.0)) a)) a)) (f32 0.0)

    def threeLane : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (a : F32) → λ (_b : F32) → λ (_c : F32) → λ (_d : F32) → λ (acc : F32) →
          fadd acc ((λ (+a : F32) →
            (((λ (+a : F32) → λ (+b : F32) → λ (+c : F32) → fadd a (fadd b c)) (f32 1.0)) a) a) a)) (f32 0.0)

    def underOp : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (a : F32) → λ (_b : F32) → λ (_c : F32) → λ (_d : F32) → λ (acc : F32) →
          fadd acc (fadd (((λ (+a : F32) → λ (+b : F32) → fadd a b) (f32 1.0)) a) (f32 0.0))) (f32 0.0)

    def zeroLam : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (_a : F32) → λ (_b : F32) → λ (_c : F32) → λ (_d : F32) → λ (acc : F32) →
          acc) (((λ (+a : F32) → λ (+b : F32) → fadd a b) (f32 1.0)) (f32 3.0))

    def zeroHelp : run Π (+g : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (+g : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (_a : F32) → λ (_b : F32) → λ (_c : F32) → λ (_d : F32) → λ (acc : F32) →
          acc) (sqAdd (f32 2.0) g)

    def zeroWrap : run Π (+g : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (+g : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (_a : F32) → λ (_b : F32) → λ (_c : F32) → λ (_d : F32) → λ (acc : F32) →
          acc) (((λ (+g : F32) → λ (+b : F32) → fadd (fmul g g) b) (f32 2.0)) g)
    """
  end

  defp checked_f32(term, expect) do
    assert {:ok, nf} = Muro.Check.normalize([], term, 50)
    got = eval_nf(nf)
    assert got == f32_round(expect)
    got
  end

  defp flat_redex do
    inner = lam(lam(fadd(v(1), v(0))))
    app(lam(app(app(inner, f32_term(1.0)), v(0))), f32_term(3.0))
  end

  defp nest_redex do
    app(lam(app(lam(fadd(v(1), v(0))), v(0))), f32_term(1.0))
  end

  defp scalar_redex do
    inner = lam(lam(fadd(fmul(v(1), v(1)), v(0))))
    app(app(inner, f32_term(2.0)), f32_term(5.0))
  end

  defp nest_scalar_redex do
    app(lam(app(lam(fadd(fmul(v(1), v(1)), v(0))), v(0))), f32_term(2.0))
  end

  defp three_redex do
    inner = lam(lam(lam(fadd(v(2), fadd(v(1), v(0))))))
    app(lam(app(app(app(inner, f32_term(1.0)), v(0)), v(0))), f32_term(3.0))
  end

  defp lam(body), do: {:lam, :reuse, :f32ty, "x", body}
  defp app(f, arg), do: {:app, f, arg}
  defp v(i), do: {:var, i}
  defp fadd(x, y), do: {:f32, :fadd, [x, y]}
  defp fmul(x, y), do: {:f32, :fmul, [x, y]}

  defp f32_term(f) do
    <<bits::32-big>> = <<f::float-32-big>>
    {:f32, {:flit, bits}, []}
  end

  defp f32_round(n) do
    <<f::float-32-big>> = <<n::float-32-big>>
    f
  end

  defp f32_bits(bits) do
    <<f::float-32-big>> = <<bits::32-big>>
    f
  end

  defp eval_nf({:f32, {:flit, bits}, []}), do: f32_bits(bits)
  defp eval_nf({:f32, :fadd, [x, y]}), do: f32_round(eval_nf(x) + eval_nf(y))
  defp eval_nf({:f32, :fmul, [x, y]}), do: f32_round(eval_nf(x) * eval_nf(y))
  defp eval_nf({:f32, :fsub, [x, y]}), do: f32_round(eval_nf(x) - eval_nf(y))

  # One iteration, n = 1. xs[muro_ix] and xs[muro_j] are the lane value.
  defp fold_lane(src, env) do
    [init] = Regex.run(~r/var muro_acc: f32 = (.*);/, src, capture: :all_but_first)
    [_, loop] = String.split(src, "loop {", parts: 2)
    [body | _] = String.split(loop, "\n    }", parts: 2)
    acc0 = wgsl_eval(init, env, %{})

    {acc, _} =
      body
      |> String.split("\n")
      |> Enum.map(&String.trim/1)
      |> Enum.reduce({acc0, %{"muro_acc" => acc0}}, fn
        "let " <> rest, {acc, binds} ->
          [name, expr] = String.split(rest, " = ", parts: 2)
          expr = String.trim_trailing(expr, ";")
          {acc, Map.put(binds, name, wgsl_eval(expr, env, binds))}

        "muro_acc = " <> expr, {acc, binds} ->
          expr = String.trim_trailing(expr, ";")
          binds = Map.put(binds, "muro_acc", acc)
          value = wgsl_eval(expr, env, binds)
          {value, Map.put(binds, "muro_acc", value)}

        _, acc_binds ->
          acc_binds
      end)

    acc
  end

  defp wgsl_eval(src, env, binds) do
    src = String.trim(src)

    cond do
      String.starts_with?(src, "select(") ->
        [fals, tru, cond] = call_args(src, "select(")

        if wgsl_eval(cond, env, binds),
          do: wgsl_eval(tru, env, binds),
          else: wgsl_eval(fals, env, binds)

      String.starts_with?(src, "min(") ->
        [x, y] = call_args(src, "min(")
        min(wgsl_eval(x, env, binds), wgsl_eval(y, env, binds))

      String.starts_with?(src, "max(") ->
        [x, y] = call_args(src, "max(")
        max(wgsl_eval(x, env, binds), wgsl_eval(y, env, binds))

      String.starts_with?(src, "inverseSqrt(") ->
        [x] = call_args(src, "inverseSqrt(")
        1.0 / :math.sqrt(wgsl_eval(x, env, binds))

      String.starts_with?(src, "bitcast<f32>(") ->
        bitcast_f32(src, env)

      String.starts_with?(src, "(") ->
        case whole_paren(src) do
          {:ok, inner} ->
            case split_top_op(inner) do
              {left, op, right} ->
                apply_wgsl(op, wgsl_eval(left, env, binds), wgsl_eval(right, env, binds))

              nil ->
                wgsl_eval(inner, env, binds)
            end

          :no ->
            raise "unbalanced wgsl expr"
        end

      String.starts_with?(src, "xs[") ->
        env.xs

      String.starts_with?(src, "ys[") ->
        env.ys

      true ->
        Map.fetch!(binds, src)
    end
  end

  defp bitcast_f32(src, env) do
    inner = src |> String.trim_leading("bitcast<f32>(") |> String.trim_trailing(")")

    cond do
      String.starts_with?(inner, "0x") ->
        hex = inner |> String.trim_leading("0x") |> String.trim_trailing("u")
        {bits, ""} = Integer.parse(hex, 16)
        f32_bits(bits)

      String.starts_with?(inner, "params.") ->
        field = String.trim_leading(inner, "params.")
        Map.fetch!(env.scalars, field)
    end
  end

  defp apply_wgsl("+", x, y), do: f32_round(x + y)
  defp apply_wgsl("-", x, y), do: f32_round(x - y)
  defp apply_wgsl("*", x, y), do: f32_round(x * y)
  defp apply_wgsl("/", x, y), do: f32_round(x / y)
  defp apply_wgsl("<", x, y), do: x < y
  defp apply_wgsl("<=", x, y), do: x <= y

  # The opening parenthesis is already consumed. The call ends at the
  # matching close, which may follow other trailing parentheses.
  defp call_args(src, prefix) do
    src |> String.trim_leading(prefix) |> call_body() |> split_commas()
  end

  defp call_body(src) do
    {body, _} =
      Enum.reduce_while(String.to_charlist(src), {[], 1}, fn
        ?(, {acc, d} -> {:cont, {[?( | acc], d + 1}}
        ?), {acc, 1} -> {:halt, {Enum.reverse(acc), 0}}
        ?), {acc, d} -> {:cont, {[?) | acc], d - 1}}
        ch, {acc, d} -> {:cont, {[ch | acc], d}}
      end)

    to_string(body)
  end

  defp split_commas(src) do
    {acc, cur, _depth} =
      Enum.reduce(String.to_charlist(src), {[], [], 0}, fn
        ?(, {acc, cur, d} -> {acc, [?( | cur], d + 1}
        ?), {acc, cur, d} -> {acc, [?) | cur], d - 1}
        ?,, {acc, cur, 0} -> {[to_string(Enum.reverse(cur)) | acc], [], 0}
        ch, {acc, cur, d} -> {acc, [ch | cur], d}
      end)

    Enum.reverse([to_string(Enum.reverse(cur)) | acc])
  end

  defp whole_paren(src) do
    case close_at(src, 0) do
      i when i == byte_size(src) - 1 -> {:ok, binary_part(src, 1, byte_size(src) - 2)}
      _ -> :no
    end
  end

  defp close_at(src, from) do
    src
    |> String.to_charlist()
    |> Enum.drop(from)
    |> Enum.reduce_while({from, 0}, fn
      ?(, {i, d} -> {:cont, {i + 1, d + 1}}
      ?), {i, 1} -> {:halt, i}
      ?), {i, d} -> {:cont, {i + 1, d - 1}}
      _, {i, d} -> {:cont, {i + 1, d}}
    end)
  end

  defp split_top_op(src) do
    scan_op(src, [" <= ", " < ", " + ", " - ", " * ", " / "])
  end

  defp scan_op(src, ops) do
    chars = String.to_charlist(src)

    Enum.reduce_while(chars, {0, 0, nil}, fn
      ?(, {i, d, _} ->
        {:cont, {i + 1, d + 1, nil}}

      ?), {i, d, _} ->
        {:cont, {i + 1, d - 1, nil}}

      _, {i, 0, _} ->
        hit =
          Enum.find(ops, fn op ->
            String.slice(src, i, String.length(op)) == op
          end)

        if hit do
          left = String.slice(src, 0, i)
          right = String.slice(src, i + String.length(hit), String.length(src))
          {:halt, {left, String.trim(hit), right}}
        else
          {:cont, {i + 1, 0, nil}}
        end

      _, {i, d, _} ->
        {:cont, {i + 1, d, nil}}
    end)
    |> case do
      {left, op, right} when is_binary(left) -> {left, op, right}
      _ -> nil
    end
  end

  defp fold_book do
    """
    import "std:gpu.muro"

    def pullX : run Π (+g : F32) → Π (+eps : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (+g : F32) → λ (+eps : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          (λ (+dx : F32) →
            (λ (+dy : F32) →
              (λ (+inv : F32) →
                fadd acc (fmul g (fmul dx (fmul inv (fmul inv inv)))))
              (frsqrt (fadd (fadd (fmul dx dx) (fmul dy dy)) eps)))
            (fsub yj yi))
          (fsub xj xi)) (f32 0.0)

    def sumAll : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          fadd acc (fadd xi xj)) (f32 0.0)

    def idstep : run Π (a : F32) → Π (b : F32) → Π (c : F32) → Π (d : F32) → Π (e : F32) → F32 :=
      λ (a : F32) → λ (b : F32) → λ (c : F32) → λ (d : F32) → λ (e : F32) → a

    def named : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys idstep (f32 0.0)

    def elemLet : run Π (-n : Nat) → Π (xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) →
          let (dx, dy) = (frsqrt x, f32 1.0) in fadd dx dy) xs
    """
  end

  defp name_book do
    """
    import "std:gpu.muro"

    def shadowArg : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          (λ (+dx : F32) →
            fadd acc (fmul dx (fsub yj yi)))
          ((λ (+dx : F32) → fmul dx dx) (fsub xj xi))) (f32 0.0)

    def shadowPair : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          let (p, q) = (
            ((λ (+dx : F32) → fmul dx dx) (fsub xj xi)),
            ((λ (+dx : F32) → fmul dx dx) (fsub yj yi))
          ) in fadd acc (fadd p q)) (f32 0.0)

    def kwPair : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          let (p, q) = (
            ((λ (+as : F32) → fmul as as) (fsub xj xi)),
            ((λ (+fn : F32) → fmul fn fn) (fsub yj yi))
          ) in fadd acc (fadd p q)) (f32 0.0)

    def underLam : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          fadd acc ((λ (+dx : F32) → fmul dx dx) (fsub xj xi))) (f32 0.0)

    def underPair : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          fadd acc (let (p, q) = (fsub xj xi, fsub yj yi) in fadd p q)) (f32 0.0)

    def underMatch : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          ((λ (+dx : F32) →
            ((λ (+dy : F32) →
              fadd acc (match (flt dx dy) motive (λ _ → F32)
                | wtrue => ((λ (+p : F32) → fmul p p) dx)
                | wfalse => ((λ (+p : F32) → fmul p p) dy)))
             (fsub yj yi)))
           (fsub xj xi))) (f32 0.0)

    def sqDist : run Π (a : F32) → Π (b : F32) → F32 :=
      λ (a : F32) → λ (b : F32) →
        (λ (+dx : F32) → fmul dx dx) (fsub a b)

    def underHelp : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          fadd acc (sqDist xj xi)) (f32 0.0)

    def shadowBuf : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          (λ (+xs : F32) → fadd acc (fmul xs xs)) (fsub xj xi)) (f32 0.0)

    def sameXs : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+xs : Vec F32 n) →
        gfold2 n xs xs (λ (xi : F32) → λ (yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          fadd acc (fadd xi xj)) (f32 0.0)

    def clash : run Π (-n : Nat) → Π (as : Vec U32 n) → Π (buf_as : Vec U32 n) → Vec U32 n :=
      λ (-n : Nat) → λ (as : Vec U32 n) → λ (buf_as : Vec U32 n) →
        gzip U32 U32 U32 n as (λ (x : U32) → λ (y : U32) → addi x y) buf_as

    def hitOut : run Π (-n : Nat) → Π (out : Vec U32 n) → Vec U32 n :=
      λ (-n : Nat) → λ (out : Vec U32 n) →
        gmap U32 U32 n (λ (x : U32) → addi x (toU32 1)) out
    """
  end

  defp avoid_book do
    """
    import "std:gpu.muro"

    def clampMM : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (_yi : F32) → λ (_xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          (λ (+min : F32) →
            (λ (+max : F32) → fmin (fmax acc min) max)
            (f32 1.0))
          (f32 0.0)) (f32 0.0)

    def nameBit : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (_xi : F32) → λ (_yi : F32) → λ (_xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          (λ (+bitcast : F32) → fadd acc (fadd bitcast (f32 2.0))) (f32 1.0)) (f32 0.0)

    def nameSel : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          (λ (+select : F32) →
            fadd acc (match (flt select (f32 0.0)) motive (λ _ → F32)
              | wtrue => select
              | wfalse => (f32 1.0)))
          (fsub xj xi)) (f32 0.0)

    def nameInv : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          (λ (+inverseSqrt : F32) → fadd acc (fmul inverseSqrt (frsqrt (f32 4.0)))) (fsub xj xi)) (f32 0.0)

    def useMin : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (_xi : F32) → λ (_yi : F32) → λ (_xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          (λ (+min : F32) → fadd acc min) (f32 1.0)) (f32 0.0)

    def nameAbs : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (_xi : F32) → λ (_yi : F32) → λ (_xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          let (abs, clamp) = (f32 1.0, f32 0.0) in fadd (fadd acc abs) clamp) (f32 0.0)

    def armMin : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          ((λ (+dx : F32) →
            ((λ (+dy : F32) →
              fadd acc (match (flt dx dy) motive (λ _ → F32)
                | wtrue => ((λ (+min : F32) → fmin min dx) (f32 0.0))
                | wfalse => ((λ (+min : F32) → fmin min dy) (f32 1.0))))
             (fsub yj yi)))
           (fsub xj xi))) (f32 0.0)

    def pairMM : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (_xi : F32) → λ (_yi : F32) → λ (_xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          let (min, max) = (f32 0.0, f32 1.0) in fmin (fmax acc min) max) (f32 0.0)

    def flat2 : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          fadd acc (((λ (+a : F32) → λ (+b : F32) → fadd (fmul a a) b) (fsub xj xi)) (fsub yj yi))) (f32 0.0)

    def nameType : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (_xi : F32) → λ (_yi : F32) → λ (_xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          (λ (+type : F32) → fadd acc type) (f32 1.0)) (f32 0.0)

    def bothMin : run Π (-n : Nat) → Π (min : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (min : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n min ys (λ (_xi : F32) → λ (_yi : F32) → λ (_xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          (λ (+min : F32) → fmin (fmax acc min) (f32 1.0)) (f32 0.0)) (f32 0.0)

    def scAsS : run Π (+as : F32) → Π (+s : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Vec F32 n :=
      λ (+as : F32) → λ (+s : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → fadd (fmul as x) s) xs

    def scAsFn : run Π (+as : F32) → Π (+fn : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Vec F32 n :=
      λ (+as : F32) → λ (+fn : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → fadd (fmul as x) fn) xs

    def scFnS : run Π (+fn : F32) → Π (+s : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Vec F32 n :=
      λ (+fn : F32) → λ (+s : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → fadd (fmul fn x) s) xs

    def scAs : run Π (+as : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Vec F32 n :=
      λ (+as : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → fmul as x) xs

    def scMany : run Π (+as : F32) → Π (+fn : F32) → Π (+if : F32) → Π (+s : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Vec F32 n :=
      λ (+as : F32) → λ (+fn : F32) → λ (+if : F32) → λ (+s : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → fadd (fadd (fmul as x) fn) (fadd if s)) xs

    def scChain : run Π (+as : F32) → Π (+fn : F32) → Π (+s_1 : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Vec F32 n :=
      λ (+as : F32) → λ (+fn : F32) → λ (+s_1 : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → fadd (fadd (fmul as x) fn) s_1) xs

    def scN : run Π (+n : F32) → Π (-m : Nat) → Π (xs : Vec F32 m) → Vec F32 m :=
      λ (+n : F32) → λ (-m : Nat) → λ (xs : Vec F32 m) →
        gmap F32 F32 m (λ (x : F32) → fmul n x) xs

    def elemMin : run Π (-n : Nat) → Π (xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) →
        gmap F32 F32 n (λ (min : F32) → fmin min (f32 0.0)) xs

    def bufMin : run Π (-n : Nat) → Π (min : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (min : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → fmin x (f32 0.0)) min

    def bufStore : run Π (-n : Nat) → Π (storage : Vec U32 n) → Vec U32 n :=
      λ (-n : Nat) → λ (storage : Vec U32 n) →
        gmap U32 U32 n (λ (x : U32) → addi x (toU32 1)) storage

    def bufRead : run Π (-n : Nat) → Π (read : Vec U32 n) → Vec U32 n :=
      λ (-n : Nat) → λ (read : Vec U32 n) →
        gmap U32 U32 n (λ (x : U32) → addi x (toU32 1)) read

    def kwOp : run Monoid U32 :=
      monoid (λ (fn : U32) → λ (a : U32) → addi fn a) (toU32 0) add-assoc32 add-idl32 add-idr32

    def kwRed : run Π (-n : Nat) → Π (xs : Vec U32 n) → U32 :=
      λ (-n : Nat) → λ (xs : Vec U32 n) →
        greduce U32 n kwOp xs

    def minOp : run Monoid U32 :=
      monoid (λ (min : U32) → λ (max : U32) → addi min max) (toU32 0) add-assoc32 add-idl32 add-idr32

    def minRed : run Π (-n : Nat) → Π (xs : Vec U32 n) → U32 :=
      λ (-n : Nat) → λ (xs : Vec U32 n) →
        greduce U32 n minOp xs
    """
  end

  defp underscore_ident_book do
    """
    import "std:gpu.muro"

    def underPair : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          let (_, q) = (fsub xj xi, fsub yj yi) in fadd acc q) (f32 0.0)

    def twoUnder : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          let (_, _) = (xj, yj) in fadd acc xi) (f32 0.0)

    def underLam : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          (λ (_ : F32) → fadd acc xi) xj) (f32 0.0)

    def twoUnderLam : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          ((λ (_ : F32) → λ (_ : F32) → fadd acc xi) xj) yj) (f32 0.0)

    def dblUnderLam : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          (λ (+__x : F32) → fadd acc (fmul __x __x)) (fsub xj xi)) (f32 0.0)

    def dblUnderPair : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          let (__a, __b) = (fsub xj xi, fsub yj yi) in fadd acc (fadd __a __b)) (f32 0.0)

    def singleUnderLead : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          let (_x, _y) = (fsub xj xi, fsub yj yi) in
            (λ (+_x : F32) → fadd acc (fadd (fmul _x _x) _y)) _x) (f32 0.0)

    def dblUnderBuf : run Π (-n : Nat) → Π (__xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (__xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → fadd x (f32 1.0)) __xs

    def underBuf : run Π (-n : Nat) → Π (_ : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (_ : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → fadd x (f32 1.0)) _

    def underAndBuf : run Π (-n : Nat) → Π (_ : Vec F32 n) → Π (buf__ : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (_ : Vec F32 n) → λ (buf__ : Vec F32 n) →
        gzip F32 F32 F32 n _ (λ (x : F32) → λ (y : F32) → fadd x y) buf__

    def dblOp : run Monoid U32 :=
      monoid (λ (__a : U32) → λ (__b : U32) → addi __a __b) (toU32 0) add-assoc32 add-idl32 add-idr32

    def dblRed : run Π (-n : Nat) → Π (xs : Vec U32 n) → U32 :=
      λ (-n : Nat) → λ (xs : Vec U32 n) →
        greduce U32 n dblOp xs

    def underOp : run Monoid U32 :=
      monoid (λ (_ : U32) → λ (__b : U32) → addi _ __b) (toU32 0) add-assoc32 add-idl32 add-idr32

    def underRed : run Π (-n : Nat) → Π (xs : Vec U32 n) → U32 :=
      λ (-n : Nat) → λ (xs : Vec U32 n) →
        greduce U32 n underOp xs
    """
  end

  defp dup_param_book do
    """
    import "std:gpu.muro"

    def singleUnderScalar : run Π (+_ : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Vec F32 n :=
      λ (+_ : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → fadd _ x) xs

    def dupUnderScalar : run Π (+_ : F32) → Π (+_ : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Vec F32 n :=
      λ (+_ : F32) → λ (+_ : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → fadd _ x) xs

    def dupNamedScalar : run Π (+a : F32) → Π (+a : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Vec F32 n :=
      λ (+a : F32) → λ (+a : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → fadd a x) xs

    def dupNamedScalarFold : run Π (+a : F32) → Π (+a : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (+a : F32) → λ (+a : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          fadd acc (fadd a (fadd xi xj))) (f32 0.0)

    def dupScalarMixed : run Π (+a : U32) → Π (+a : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Vec F32 n :=
      λ (+a : U32) → λ (+a : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → fadd a x) xs

    def dupVec : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+xs : Vec F32 n) → λ (+xs : Vec F32 n) →
        gfold2 n xs xs (λ (xi : F32) → λ (yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          fadd acc (fadd xi xj)) (f32 0.0)

    def dupVecMap : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+xs : Vec F32 n) → λ (+xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → x) xs

    def dupVecMixed : run Π (-n : Nat) → Π (+xs : Vec U32 n) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+xs : Vec U32 n) → λ (+xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → x) xs

    def dupVecDiffLen : run Π (-m : Nat) → Π (+xs : Vec U32 m) → Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (-m : Nat) → λ (+xs : Vec U32 m) → λ (-n : Nat) → λ (+xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → x) xs

    def dupUnderVec : run Π (-n : Nat) → Π (+_ : Vec F32 n) → Π (+_ : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+_ : Vec F32 n) → λ (+_ : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → x) _

    def sameXs : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+xs : Vec F32 n) →
        gfold2 n xs xs (λ (xi : F32) → λ (yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          fadd acc (fadd xi xj)) (f32 0.0)

    def rustCollide : run Π (+a-b : F32) → Π (+a_b : F32) → Π (+as : F32) → Π (+as_k : F32) → Π (+gpu : F32) → Π (+n : F32) → Π (-m : Nat) → Π (xs : Vec F32 m) → Vec F32 m :=
      λ (+a-b : F32) → λ (+a_b : F32) → λ (+as : F32) → λ (+as_k : F32) → λ (+gpu : F32) → λ (+n : F32) → λ (-m : Nat) → λ (xs : Vec F32 m) →
        gmap F32 F32 m (λ (x : F32) → fadd (fadd (fadd a-b a_b) (fadd as as_k)) (fadd (fadd gpu n) x)) xs

    def genDupNat : run Π (+n : Nat) → Π (+n : Nat) → Vec F32 n :=
      λ (+n : Nat) → λ (+n : Nat) →
        ggen F32 n (λ (i : Fin n) → f32 1.0)

    def shadowScalarByVec : run Π (+xs : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Vec F32 n :=
      λ (+xs : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → x) xs

    def unusedVec : run Π (-n : Nat) → Π (+unused : Vec F32 n) → Π (xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+unused : Vec F32 n) → λ (xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → x) xs
    """
  end

  defp diff_len_syntax_book do
    """
    import "std:gpu.muro"

    def Four : run Nat := 4

    def zipPlusZero : run Π (-n : Nat) → Π (xs : Vec F32 (plus 0 n)) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 (plus 0 n)) → λ (ys : Vec F32 n) →
        gzip F32 F32 F32 n xs (λ (x : F32) → λ (y : F32) → fadd x y) ys

    def foldPlusZero : run Π (-n : Nat) → Π (xs : Vec F32 (plus 0 n)) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 (plus 0 n)) → λ (ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          fadd acc (fadd (fsub xj xi) yj)) (f32 0.0)

    def foldPlusZeroRight : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 (plus 0 n)) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 (plus 0 n)) →
        gfold2 n xs ys (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          fadd acc (fadd (fsub xj xi) yj)) (f32 0.0)

    def zipAliasLit : run Π (xs : Vec F32 Four) → Π (ys : Vec F32 4) → Vec F32 4 :=
      λ (xs : Vec F32 Four) → λ (ys : Vec F32 4) →
        gzip F32 F32 F32 4 xs (λ (x : F32) → λ (y : F32) → fadd x y) ys

    def foldAliasLit : run Π (xs : Vec F32 Four) → Π (ys : Vec F32 4) → Vec F32 4 :=
      λ (xs : Vec F32 Four) → λ (ys : Vec F32 4) →
        gfold2 4 xs ys (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          fadd acc (fadd (fsub xj xi) yj)) (f32 0.0)
    """
  end

  defp host_reserved_book do
    """
    import "std:gpu.muro"

    def pErr : run Π (+Err : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Vec F32 n :=
      λ (+Err : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → fadd Err x) xs

    def pPrelude : run Π (+Ok : F32) → Π (+Err : F32) → Π (+Some : F32) → Π (+None : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Vec F32 n :=
      λ (+Ok : F32) → λ (+Err : F32) → λ (+Some : F32) → λ (+None : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → fadd (fadd Ok Err) (fadd (fadd Some None) x)) xs

    def pCrateConstsF32 : run Π (+WORKGROUP : F32) → Π (+MAX_GROUPS : F32) → Π (+POLL_STEP_MS : F32) → Π (+POLL_BUDGET_MS : F32) → Π (+LAST_NONZERO_FOR_TEST : F32) → Π (+LAST_NONZERO_SCAN_FOR_TEST : F32) → Π (+LAST_NONZERO_SCAN_ADD_FOR_TEST : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Vec F32 n :=
      λ (+WORKGROUP : F32) → λ (+MAX_GROUPS : F32) → λ (+POLL_STEP_MS : F32) → λ (+POLL_BUDGET_MS : F32) → λ (+LAST_NONZERO_FOR_TEST : F32) → λ (+LAST_NONZERO_SCAN_FOR_TEST : F32) → λ (+LAST_NONZERO_SCAN_ADD_FOR_TEST : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) →
          fadd (fadd (fadd WORKGROUP MAX_GROUPS) (fadd POLL_STEP_MS POLL_BUDGET_MS))
            (fadd (fadd LAST_NONZERO_FOR_TEST LAST_NONZERO_SCAN_FOR_TEST) (fadd LAST_NONZERO_SCAN_ADD_FOR_TEST x))) xs

    def pCrateConstsU32 : run Π (+WORKGROUP : U32) → Π (+MAX_GROUPS : U32) → Π (+POLL_STEP_MS : U32) → Π (+POLL_BUDGET_MS : U32) → Π (-n : Nat) → Π (xs : Vec U32 n) → Vec U32 n :=
      λ (+WORKGROUP : U32) → λ (+MAX_GROUPS : U32) → λ (+POLL_STEP_MS : U32) → λ (+POLL_BUDGET_MS : U32) → λ (-n : Nat) → λ (xs : Vec U32 n) →
        gmap U32 U32 n (λ (x : U32) → addi (addi WORKGROUP MAX_GROUPS) (addi (addi POLL_STEP_MS POLL_BUDGET_MS) x)) xs

    def pReservedVec : run Π (-n : Nat) → Π (Err : Vec F32 n) → Π (WORKGROUP : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (Err : Vec F32 n) → λ (WORKGROUP : Vec F32 n) →
        gfold2 n Err WORKGROUP (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          fadd acc (fadd (fsub xj xi) yj)) (f32 0.0)
    """
  end

  defp shadow_compound_len_book do
    """
    import "std:gpu.muro"

    def Four : run Nat := 4

    def shadowLenExpr : run Π (-n : Nat) → Π (+xs : Vec F32 (plus 0 n)) → Π (-n : Nat) → Π (xs : Vec F32 (plus 0 n)) → Vec F32 n :=
      λ (-n : Nat) → λ (+xs : Vec F32 (plus 0 n)) → λ (-n : Nat) → λ (xs : Vec F32 (plus 0 n)) →
        gmap F32 F32 n (λ (x : F32) → x) xs

    def shadowLenExprFold : run Π (-n : Nat) → Π (+xs : Vec F32 (plus 0 n)) → Π (-n : Nat) → Π (+xs : Vec F32 (plus 0 n)) → Vec F32 n :=
      λ (-n : Nat) → λ (+xs : Vec F32 (plus 0 n)) → λ (-n : Nat) → λ (+xs : Vec F32 (plus 0 n)) →
        gfold2 n xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          fadd acc (fadd xi xj)) (f32 0.0)

    def shadowPlusN1 : run Π (-n : Nat) → Π (+xs : Vec F32 (plus n 1)) → Π (-n : Nat) → Π (xs : Vec F32 (plus n 1)) → Vec F32 (plus n 1) :=
      λ (-n : Nat) → λ (+xs : Vec F32 (plus n 1)) → λ (-n : Nat) → λ (xs : Vec F32 (plus n 1)) →
        gmap F32 F32 (plus n 1) (λ (x : F32) → x) xs

    def shadowPlusMN : run Π (-m : Nat) → Π (-n : Nat) → Π (+xs : Vec F32 (plus m n)) → Π (-m : Nat) → Π (xs : Vec F32 (plus m n)) → Vec F32 (plus m n) :=
      λ (-m : Nat) → λ (-n : Nat) → λ (+xs : Vec F32 (plus m n)) → λ (-m : Nat) → λ (xs : Vec F32 (plus m n)) →
        gmap F32 F32 (plus m n) (λ (x : F32) → x) xs

    def gatherShadowLenExpr : run Π (-k : Nat) → Π (+xs : Vec F32 (plus 1 k)) → Π (+k : Nat) → Π (+xs : Vec F32 (plus 1 k)) → Π (+n : Nat) → Vec F32 n :=
      λ (-k : Nat) → λ (+xs : Vec F32 (plus 1 k)) → λ (+k : Nat) → λ (+xs : Vec F32 (plus 1 k)) → λ (+n : Nat) →
        ggatherf n (plus 1 k) xs (λ (_i : Fin n) → fzero k)

    def shadowAndActivePlusZero : run Π (-n : Nat) → Π (+xs : Vec F32 (plus 0 n)) → Π (-n : Nat) → Π (+xs : Vec F32 (plus 0 n)) → Π (+ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+xs : Vec F32 (plus 0 n)) → λ (-n : Nat) → λ (+xs : Vec F32 (plus 0 n)) → λ (+ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          fadd acc (fadd (fsub xj xi) yj)) (f32 0.0)

    def shadowZipPlusZero : run Π (-n : Nat) → Π (+xs : Vec F32 (plus 0 n)) → Π (-n : Nat) → Π (xs : Vec F32 (plus 0 n)) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+xs : Vec F32 (plus 0 n)) → λ (-n : Nat) → λ (xs : Vec F32 (plus 0 n)) → λ (ys : Vec F32 n) →
        gzip F32 F32 F32 n xs (λ (x : F32) → λ (y : F32) → fadd x y) ys

    def sameBinderPlusN1 : run Π (-n : Nat) → Π (+xs : Vec F32 (plus n 1)) → Π (xs : Vec F32 (plus n 1)) → Vec F32 (plus n 1) :=
      λ (-n : Nat) → λ (+xs : Vec F32 (plus n 1)) → λ (xs : Vec F32 (plus n 1)) →
        gmap F32 F32 (plus n 1) (λ (x : F32) → x) xs

    def gatherSameCompoundLen : run Π (+k : Nat) → Π (+xs : Vec F32 (plus 1 k)) → Vec F32 (plus 1 k) :=
      λ (+k : Nat) → λ (+xs : Vec F32 (plus 1 k)) →
        ggatherf (plus 1 k) (plus 1 k) xs (λ (i : Fin (plus 1 k)) → i)

    def shadowLocalLamLen : run Π (-n : Nat) → Π (+xs : Vec F32 ((λ (k : Nat) → plus k n) 1)) → Π (-n : Nat) → Π (xs : Vec F32 ((λ (k : Nat) → plus k n) 1)) → Vec F32 (plus 1 n) :=
      λ (-n : Nat) → λ (+xs : Vec F32 ((λ (k : Nat) → plus k n) 1)) → λ (-n : Nat) → λ (xs : Vec F32 ((λ (k : Nat) → plus k n) 1)) →
        gmap F32 F32 (plus 1 n) (λ (x : F32) → x) xs

    def shadowClosedLamLen : run Π (-n : Nat) → Π (+xs : Vec F32 ((λ (n : Nat) → n) 2)) → Π (-n : Nat) → Π (xs : Vec F32 ((λ (n : Nat) → n) 2)) → Vec F32 2 :=
      λ (-n : Nat) → λ (+xs : Vec F32 ((λ (n : Nat) → n) 2)) → λ (-n : Nat) → λ (xs : Vec F32 ((λ (n : Nat) → n) 2)) →
        gmap F32 F32 2 (λ (x : F32) → x) xs

    def shadowGlobalLen : run Π (+xs : Vec F32 (plus 0 Four)) → Π (-Four : Nat) → Π (xs : Vec F32 (plus 0 Four)) → Vec F32 Four :=
      λ (+xs : Vec F32 (plus 0 Four)) → λ (-Four : Nat) → λ (xs : Vec F32 (plus 0 Four)) →
        gmap F32 F32 Four (λ (x : F32) → x) xs

    def callShadowLenExpr : run Vec F32 3 :=
      shadowLenExpr 1 (vcons 0 (f32 99.0) vnil) 3 (vcons 2 (f32 1.0) (vcons 1 (f32 2.0) (vcons 0 (f32 3.0) vnil)))

    def callShadowLenExprFold : run Vec F32 2 :=
      shadowLenExprFold 1 (vcons 0 (f32 99.0) vnil) 2 (vcons 1 (f32 1.0) (vcons 0 (f32 2.0) vnil))

    def callShadowPlusN1 : run Vec F32 3 :=
      shadowPlusN1 0 (vcons 0 (f32 99.0) vnil) 2 (vcons 2 (f32 1.0) (vcons 1 (f32 2.0) (vcons 0 (f32 3.0) vnil)))

    def callShadowPlusMN : run Vec F32 3 :=
      shadowPlusMN 0 1 (vcons 0 (f32 99.0) vnil) 2 (vcons 2 (f32 1.0) (vcons 1 (f32 2.0) (vcons 0 (f32 3.0) vnil)))

    def callGatherShadowLenExpr : run Vec F32 2 :=
      gatherShadowLenExpr 0 (vcons 0 (f32 99.0) vnil) 2 (vcons 2 (f32 1.0) (vcons 1 (f32 2.0) (vcons 0 (f32 3.0) vnil))) 2
    """
  end

  defp nf_f32_vec({:app, {:app, {:app, {:def, "vcons"}, _}, elem}, tail}) do
    [eval_nf(elem) | nf_f32_vec(tail)]
  end

  defp nf_f32_vec({:def, "vnil"}), do: []

  defp nf_u32_vec({:app, {:app, {:app, {:def, "vcons"}, _}, {:word, {:lit, :u32, n}, []}}, tail}) do
    [n | nf_u32_vec(tail)]
  end

  defp nf_u32_vec({:def, "vnil"}), do: []

  defp gather_dispatch_book do
    """
    import "std:gpu.muro"

    def pickFin : run Π (-m : Nat) → Π (a : Fin m) → Π (b : Fin m) → Fin m :=
      λ (-m : Nat) → λ (a : Fin m) → λ (b : Fin m) → a

    def dropHead : run Π (+k : Nat) → Π (+xs : Vec F32 (suc k)) → Vec F32 k :=
      λ (+k : Nat) → λ (+xs : Vec F32 (suc k)) →
        ggatherf k (suc k) xs (λ (i : Fin k) → fsuc k i)

    def firstN : run Π (+k : Nat) → Π (+xs : Vec F32 (suc k)) → Vec F32 k :=
      λ (+k : Nat) → λ (+xs : Vec F32 (suc k)) →
        ggatherf k (suc k) xs (λ (_i : Fin k) → fzero k)

    def firstNU32 : run Π (+k : Nat) → Π (+xs : Vec U32 (suc k)) → Vec U32 k :=
      λ (+k : Nat) → λ (+xs : Vec U32 (suc k)) →
        ggather k (suc k) xs (λ (_i : Fin k) → fzero k)

    def dropTwo : run Π (+k : Nat) → Π (+xs : Vec F32 (suc (suc k))) → Vec F32 k :=
      λ (+k : Nat) → λ (+xs : Vec F32 (suc (suc k))) →
        ggatherf k (suc (suc k)) xs (λ (i : Fin k) → fsuc (suc k) (fsuc k i))

    def firstKWithExtra : run Π (+k : Nat) → Π (+xs : Vec F32 (suc k)) → Π (+unused : Nat) → Vec F32 k :=
      λ (+k : Nat) → λ (+xs : Vec F32 (suc k)) → λ (+unused : Nat) →
        ggatherf k (suc k) xs (λ (_i : Fin k) → fzero k)

    def gatherConst4 : run Π (+k : Nat) → Π (+xs : Vec F32 (suc k)) → Vec F32 4 :=
      λ (+k : Nat) → λ (+xs : Vec F32 (suc k)) →
        ggatherf 4 (suc k) xs (λ (_i : Fin 4) → fzero k)

    def gatherGrowSuc : run Π (+k : Nat) → Π (+xs : Vec F32 (suc k)) → Vec F32 (suc (suc k)) :=
      λ (+k : Nat) → λ (+xs : Vec F32 (suc k)) →
        ggatherf (suc (suc k)) (suc k) xs (λ (_i : Fin (suc (suc k))) → fzero k)

    def gatherConst1To4 : run Π (+xs : Vec F32 1) → Vec F32 4 :=
      λ (+xs : Vec F32 1) →
        ggatherf 4 1 xs (λ (_i : Fin 4) → fzero 0)

    def gatherOne : run Π (+n : Nat) → Π (+xs : Vec F32 n) → Π (+xs : Vec F32 1) → Vec F32 n :=
      λ (+n : Nat) → λ (+xs : Vec F32 n) → λ (+xs : Vec F32 1) →
        ggatherf n 1 xs (λ (_i : Fin n) → fzero 0)

    def gatherShadowOuterN : run Π (+n : Nat) → Π (+xs : Vec F32 n) → Π (+m : Nat) → Π (+xs : Vec F32 (suc m)) → Vec F32 n :=
      λ (+n : Nat) → λ (+xs : Vec F32 n) → λ (+m : Nat) → λ (+xs : Vec F32 (suc m)) →
        ggatherf n (suc m) xs (λ (_i : Fin n) → fzero m)

    def capGather : run Π (+k : Nat) → Π (+xs : Vec U32 (suc k)) → Vec U32 (suc k) :=
      λ (+k : Nat) → λ (+xs : Vec U32 (suc k)) →
        ggather (suc k) (suc k) xs (λ (b : Fin (suc k)) → pickFin (suc k) b (fzero k))

    def callDropHead : run Vec F32 2 :=
      dropHead 2 (vcons 2 (f32 10.0) (vcons 1 (f32 20.0) (vcons 0 (f32 30.0) vnil)))

    def callDropHeadZero : run Vec F32 0 :=
      dropHead 0 (vcons 0 (f32 10.0) vnil)

    def callFirstN : run Vec F32 2 :=
      firstN 2 (vcons 2 (f32 10.0) (vcons 1 (f32 20.0) (vcons 0 (f32 30.0) vnil)))

    def callFirstNU32 : run Vec U32 2 :=
      firstNU32 2 (vcons 2 (toU32 10) (vcons 1 (toU32 20) (vcons 0 (toU32 30) vnil)))

    def callDropTwo : run Vec F32 1 :=
      dropTwo 1 (vcons 2 (f32 10.0) (vcons 1 (f32 20.0) (vcons 0 (f32 30.0) vnil)))

    def callFirstKWithExtra : run Vec F32 2 :=
      firstKWithExtra 2 (vcons 2 (f32 10.0) (vcons 1 (f32 20.0) (vcons 0 (f32 30.0) vnil))) 99

    def callGatherOne : run Vec F32 4 :=
      gatherOne 4 (vcons 3 (f32 1.0) (vcons 2 (f32 2.0) (vcons 1 (f32 3.0) (vcons 0 (f32 4.0) vnil)))) (vcons 0 (f32 99.0) vnil)

    def callGatherShadowOuterN : run Vec F32 4 :=
      gatherShadowOuterN 4 (vcons 3 (f32 1.0) (vcons 2 (f32 2.0) (vcons 1 (f32 3.0) (vcons 0 (f32 4.0) vnil)))) 1 (vcons 1 (f32 99.0) (vcons 0 (f32 88.0) vnil))

    def callGatherConst4 : run Vec F32 4 :=
      gatherConst4 0 (vcons 0 (f32 42.0) vnil)

    def callGatherGrowSuc : run Vec F32 2 :=
      gatherGrowSuc 0 (vcons 0 (f32 42.0) vnil)

    def callCapGather : run Vec U32 3 :=
      capGather 2 (vcons 2 (toU32 10) (vcons 1 (toU32 20) (vcons 0 (toU32 30) vnil)))
    """
  end

  defp run_gather_harness!(dir, lib) do
    case System.find_executable("rustc") || Path.join(System.user_home!(), ".cargo/bin/rustc") do
      path when is_binary(path) ->
        if File.exists?(path) do
          [_, rest] = String.split(lib, "fn f32_word(", parts: 2)
          [emitted_fns | _] = String.split(rest, "\nconst LAST_NONZERO_FOR_TEST", parts: 2)

          harness = """
          #![allow(non_snake_case, dead_code)]
          use std::cell::RefCell;

          pub struct Gpu {
              last: RefCell<Option<(u32, u32, Vec<Vec<u32>>)>>,
          }

          impl Gpu {
              fn mock() -> Self {
                  Self { last: RefCell::new(None) }
              }
              fn clear(&self) {
                  *self.last.borrow_mut() = None;
              }
              fn last(&self) -> (u32, u32, Vec<Vec<u32>>) {
                  self.last.borrow().clone().expect("expected run call")
              }
              fn was_called(&self) -> bool {
                  self.last.borrow().is_some()
              }
          }

          #[derive(Debug, PartialEq)]
          pub enum GpuError {
              Submit,
          }

          enum Kind {
              Element,
              Reduce,
              Scan,
          }

          struct Job {
              kind: Kind,
              shader: &'static str,
              shader_add: Option<&'static str>,
              n: u32,
              out_len: u32,
              arena_words: u32,
              identity: u32,
              scalars: Vec<u32>,
              inputs: Vec<Vec<u32>>,
          }

          fn eval_gather_ix(expr: &str, ix: usize) -> usize {
              let e = expr.trim();
              if e == "muro_ix" {
                  ix
              } else if e == "0u" {
                  0
              } else if let Some(inner) = e.strip_prefix('(').and_then(|s| s.strip_suffix(" + 1u)")) {
                  eval_gather_ix(inner, ix) + 1
              } else {
                  panic!("unexpected gather index expression: {e}");
              }
          }

          fn run(gpu: &Gpu, job: Job) -> Result<Vec<u32>, GpuError> {
              assert_eq!(job.n, job.out_len);
              assert_eq!(job.inputs.len(), 1);
              let marker = "out[muro_ix] = xs[";
              let start = job.shader.find(marker).expect("missing gather store") + marker.len();
              let end = job.shader[start..].find("];").expect("missing gather store end") + start;
              let idx_expr = &job.shader[start..end];
              let src = &job.inputs[0];
              let mut out = Vec::with_capacity(job.out_len as usize);
              for lane in 0..(job.n as usize) {
                  let r = eval_gather_ix(idx_expr, lane);
                  assert!(r < src.len(), "gather out of bounds: lane={lane} read={r} len={}", src.len());
                  out.push(src[r]);
              }
              *gpu.last.borrow_mut() = Some((job.n, job.out_len, job.inputs));
              Ok(out)
          }

          fn f32_word(#{emitted_fns}

          #[test]
          fn gather_dispatch_lengths_and_bounds() {
              let gpu = Gpu::mock();

              assert_eq!(dropHead(&gpu, 2, &[10.0, 20.0, 30.0]).unwrap(), vec![20.0, 30.0]);
              assert_eq!(gpu.last(), (2, 2, vec![f32_words(&[10.0, 20.0, 30.0])]));

              gpu.clear();
              assert_eq!(dropHead(&gpu, 0, &[10.0]).unwrap(), Vec::<f32>::new());
              assert!(!gpu.was_called());

              assert_eq!(firstN(&gpu, 2, &[10.0, 20.0, 30.0]).unwrap(), vec![10.0, 10.0]);
              assert_eq!(gpu.last(), (2, 2, vec![f32_words(&[10.0, 20.0, 30.0])]));

              assert_eq!(firstNU32(&gpu, 2, &[10, 20, 30]).unwrap(), vec![10, 10]);
              assert_eq!(gpu.last(), (2, 2, vec![vec![10, 20, 30]]));

              assert_eq!(dropTwo(&gpu, 1, &[10.0, 20.0, 30.0]).unwrap(), vec![30.0]);
              assert_eq!(gpu.last(), (1, 1, vec![f32_words(&[10.0, 20.0, 30.0])]));

              gpu.clear();
              assert_eq!(dropTwo(&gpu, 0, &[10.0, 20.0]).unwrap(), Vec::<f32>::new());
              assert!(!gpu.was_called());

              assert_eq!(firstKWithExtra(&gpu, 2, &[10.0, 20.0, 30.0], 99).unwrap(), vec![10.0, 10.0]);
              assert_eq!(gpu.last(), (2, 2, vec![f32_words(&[10.0, 20.0, 30.0])]));

              assert_eq!(
                  gatherOne(&gpu, 4, &[1.0, 2.0, 3.0, 4.0], &[99.0]).unwrap(),
                  vec![99.0, 99.0, 99.0, 99.0]
              );
              assert_eq!(gpu.last(), (4, 4, vec![f32_words(&[99.0])]));

              assert_eq!(
                  gatherShadowOuterN(&gpu, 4, &[1.0, 2.0, 3.0, 4.0], &[99.0, 88.0]).unwrap(),
                  vec![99.0, 99.0, 99.0, 99.0]
              );
              assert_eq!(gpu.last(), (4, 4, vec![f32_words(&[99.0, 88.0])]));

              assert_eq!(capGather(&gpu, &[10, 20, 30]).unwrap(), vec![10, 20, 30]);
              assert_eq!(gpu.last(), (3, 3, vec![vec![10, 20, 30]]));
          }
          """

          harness_path = Path.join(dir, "src/gather_harness.rs")
          bin_path = Path.join(dir, "gather_harness")
          File.write!(harness_path, harness)

          {out, status} =
            System.cmd(
              path,
              ["--edition", "2021", "--test", harness_path, "-o", bin_path],
              stderr_to_stdout: true
            )

          assert status == 0, out
          {run_out, run_status} = System.cmd(bin_path, ["--quiet"], stderr_to_stdout: true)
          assert run_status == 0, run_out
        end

      _ ->
        :ok
    end
  end

  defp rust_fn_src(lib, name) do
    marker = "pub fn #{name}("
    [_, rest] = String.split(lib, marker, parts: 2)
    [body | _] = String.split(rest, "\n}\n", parts: 2)
    marker <> body <> "\n}\n"
  end

  defp run_precheck_harness!(dir, lib) do
    case System.find_executable("rustc") || Path.join(System.user_home!(), ".cargo/bin/rustc") do
      path when is_binary(path) ->
        if File.exists?(path) do
          [_, rest] = String.split(lib, "fn f32_word(", parts: 2)
          [emitted_fns | _] = String.split(rest, "\nconst LAST_NONZERO_FOR_TEST", parts: 2)

          harness = """
          #![allow(non_snake_case, dead_code)]
          use std::cell::RefCell;

          pub struct Gpu {
              last: RefCell<Option<(u32, Vec<Vec<u32>>)>>,
          }

          impl Gpu {
              fn mock() -> Self {
                  Self { last: RefCell::new(None) }
              }
              fn last(&self) -> (u32, Vec<Vec<u32>>) {
                  self.last.borrow().clone().expect("expected run call")
              }
          }

          #[derive(Debug)]
          pub enum GpuError {
              Submit,
          }

          enum Kind {
              Element,
              Reduce,
              Scan,
          }

          struct Job {
              kind: Kind,
              shader: &'static str,
              shader_add: Option<&'static str>,
              n: u32,
              out_len: u32,
              arena_words: u32,
              identity: u32,
              scalars: Vec<u32>,
              inputs: Vec<Vec<u32>>,
          }

          fn run(gpu: &Gpu, job: Job) -> Result<Vec<u32>, GpuError> {
              let out_len = job.out_len as usize;
              *gpu.last.borrow_mut() = Some((job.n, job.inputs));
              Ok(vec![0; out_len])
          }

          fn f32_word(#{emitted_fns}

          #[test]
          fn shadowed_compound_lengths_do_not_panic() {
              let gpu = Gpu::mock();
              let dead = [99.0f32];
              let dead4 = [99.0f32, 98.0, 97.0, 96.0];
              let live = [1.0f32, 2.0, 3.0];
              let ys = [10.0f32, 20.0, 30.0];

              assert!(shadowLenExpr(&gpu, &dead, &live).is_ok());
              assert_eq!(gpu.last(), (3, vec![f32_words(&live)]));

              assert!(shadowLenExprFold(&gpu, &dead, &live).is_ok());
              assert_eq!(gpu.last(), (3, vec![f32_words(&live)]));

              assert!(shadowPlusN1(&gpu, &dead, &live).is_ok());
              assert_eq!(gpu.last(), (3, vec![f32_words(&live)]));

              assert!(shadowPlusMN(&gpu, &dead, &live).is_ok());
              assert_eq!(gpu.last(), (3, vec![f32_words(&live)]));

              assert!(gatherShadowLenExpr(&gpu, &dead, 2, &live, 4).is_ok());
              assert_eq!(gpu.last(), (4, vec![f32_words(&live)]));

              assert!(shadowLocalLamLen(&gpu, &dead, &live).is_ok());
              assert_eq!(gpu.last(), (3, vec![f32_words(&live)]));

              assert!(shadowGlobalLen(&gpu, &dead4, &live).is_ok());
              assert_eq!(gpu.last(), (3, vec![f32_words(&live)]));

              assert!(shadowAndActivePlusZero(&gpu, &dead, &live, &ys).is_ok());
              assert_eq!(gpu.last(), (3, vec![f32_words(&live), f32_words(&ys)]));

              assert!(shadowZipPlusZero(&gpu, &dead, &live, &ys).is_ok());
              assert_eq!(gpu.last(), (3, vec![f32_words(&live), f32_words(&ys)]));

              assert!(gatherSameCompoundLen(&gpu, 2, &live).is_ok());
              assert_eq!(gpu.last(), (3, vec![f32_words(&live)]));
          }

          #[test]
          #[should_panic(expected = "shadowAndActivePlusZero: input lengths differ")]
          fn active_plus_zero_beside_n_still_asserts_fold() {
              let gpu = Gpu::mock();
              let _ = shadowAndActivePlusZero(&gpu, &[99.0], &[1.0, 2.0, 3.0], &[10.0]);
          }

          #[test]
          #[should_panic(expected = "shadowZipPlusZero: input lengths differ")]
          fn active_plus_zero_beside_n_still_asserts_zip() {
              let gpu = Gpu::mock();
              let _ = shadowZipPlusZero(&gpu, &[99.0], &[1.0, 2.0, 3.0], &[10.0]);
          }

          #[test]
          #[should_panic(expected = "sameBinderPlusN1: input lengths differ")]
          fn same_binder_compound_length_still_asserts() {
              let gpu = Gpu::mock();
              let _ = sameBinderPlusN1(&gpu, &[99.0], &[1.0, 2.0, 3.0]);
          }

          #[test]
          #[should_panic(expected = "shadowClosedLamLen: input lengths differ")]
          fn locally_shadowed_closed_length_still_asserts() {
              let gpu = Gpu::mock();
              let _ = shadowClosedLamLen(&gpu, &[99.0], &[1.0, 2.0]);
          }
          """

          harness_path = Path.join(dir, "src/precheck_harness.rs")
          bin_path = Path.join(dir, "precheck_harness")
          File.write!(harness_path, harness)

          {out, status} =
            System.cmd(
              path,
              ["--edition", "2021", "--test", harness_path, "-o", bin_path],
              stderr_to_stdout: true
            )

          assert status == 0, out
          {run_out, run_status} = System.cmd(bin_path, ["--quiet"], stderr_to_stdout: true)
          assert run_status == 0, run_out
        end

      _ ->
        :ok
    end
  end

  defp naga_check!(files) do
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

  defp cargo_check_crate!(dir) do
    cargo = System.find_executable("cargo")
    assert is_binary(cargo), "cargo executable not found"
    target = Path.join(Muro.TestTmp.shared_dir(), "muro_wgsl_check_target")
    File.mkdir_p!(target)
    env = [{"CARGO_TARGET_DIR", target}]

    args =
      if wgpu_cached?(),
        do: ["check", "--offline", "--quiet", "--all-targets"],
        else: ["check", "--quiet", "--all-targets"]

    {out, status} = System.cmd(cargo, args, cd: dir, stderr_to_stdout: true, env: env)
    assert status == 0, out
  end

  defp cargo_check_crate(dir) do
    case System.find_executable("cargo") do
      nil ->
        :ok

      cargo ->
        target = Path.join(Muro.TestTmp.shared_dir(), "muro_wgsl_check_target")
        File.mkdir_p!(target)
        env = [{"CARGO_TARGET_DIR", target}]

        args =
          if wgpu_cached?(),
            do: ["check", "--offline", "--quiet"],
            else: ["check", "--quiet"]

        {out, status} = System.cmd(cargo, args, cd: dir, stderr_to_stdout: true, env: env)
        assert status == 0, out
    end
  end

  defp cargo_clippy_crate(dir) do
    case System.find_executable("cargo") do
      nil ->
        :ok

      cargo ->
        target = Path.join(Muro.TestTmp.shared_dir(), "muro_wgsl_check_target")
        File.mkdir_p!(target)
        env = [{"CARGO_TARGET_DIR", target}]

        case System.cmd(cargo, ["clippy", "--version"],
               cd: dir,
               stderr_to_stdout: true,
               env: env
             ) do
          {_, 0} ->
            args =
              if wgpu_cached?(),
                do: ["clippy", "--offline", "--quiet", "--all-targets", "--", "-D", "warnings"],
                else: ["clippy", "--quiet", "--all-targets", "--", "-D", "warnings"]

            {out, status} = System.cmd(cargo, args, cd: dir, stderr_to_stdout: true, env: env)
            assert status == 0, out

          _ ->
            :ok
        end
    end
  end

  defp wgpu_cached? do
    home = System.get_env("CARGO_HOME") || Path.join(System.user_home!(), ".cargo")
    cache = Path.join(home, "registry/cache")

    case File.ls(cache) do
      {:ok, dirs} ->
        Enum.any?(dirs, fn idx ->
          File.regular?(Path.join([cache, idx, "wgpu-31.0.1.crate"])) and
            File.regular?(Path.join([cache, idx, "pollster-0.4.0.crate"]))
        end)

      _ ->
        false
    end
  end

  # `let q` in muro_groups is a different function from a loop let.
  # WGSL rejects a second let only in the same block.
  defp unique_lets?(src) do
    [_, loop] = String.split(src, "loop {", parts: 2)
    [body | _] = String.split(loop, "\n    }", parts: 2)

    names =
      Regex.scan(~r/^\s*let ([A-Za-z_][A-Za-z0-9_]*) =/m, body)
      |> Enum.map(fn [_, name] -> name end)

    names == Enum.uniq(names)
  end

  defp f32_book do
    """
    import "std:gpu.muro"

    def saxpy : run Π (+a : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (+a : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gzip F32 F32 F32 n xs (λ (x : F32) → λ (y : F32) → fadd (fmul a x) y) ys

    def clamp : run Π (-n : Nat) → Π (xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → fmin (fmax x (f32 0.0)) (f32 1.0)) xs

    def lower : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gzip F32 F32 F32 n xs (λ (x : F32) → λ (y : F32) →
          (match (flt x (f32 0.0)) motive (λ _ → F32)
            | wtrue => y
            | wfalse => f32 1.0)) ys

    def leq : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gzip F32 F32 F32 n xs (λ (x : F32) → λ (y : F32) →
          (match (fle y (f32 0.0)) motive (λ _ → F32)
            | wtrue => x
            | wfalse => f32 0.0)) ys

    def inv : run Π (-n : Nat) → Π (xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → frsqrt x) xs

    def scale : run Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
        gzip F32 F32 F32 n xs (λ (x : F32) → λ (y : F32) → fmul (fsub x (f32 0.5)) y) ys

    def quot : run Π (-n : Nat) → Π (xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → fdiv x (f32 2.0)) xs

    def neg1 : run Π (-n : Nat) → Π (xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → fneg x) xs

    def identf : run Π (+n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (+n : Nat) → λ (+xs : Vec F32 n) →
        ggatherf n n xs (λ (i : Fin n) → i)

    def halves : run Π (n : Nat) → Vec F32 n :=
      λ (n : Nat) → ggen F32 n (λ (i : Fin n) → f32 0.1)

    def negz : run Π (-n : Nat) → Π (xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (xs : Vec F32 n) →
        gmap F32 F32 n (λ (x : F32) → fadd x (f32 -0.0)) xs
    """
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

  defp subst(term, name, arg), do: Muro.Emit.Wgsl.subst_for_test(term, name, arg)

  defp type_tuple_tags({:type, _, :tuple, [{:atom, _, tag} | _]}), do: [tag]
  defp type_tuple_tags({:type, _, :union, ts}), do: Enum.flat_map(ts, &type_tuple_tags/1)
  defp type_tuple_tags({:ann_type, _, inner, _}), do: type_tuple_tags(inner)

  defp type_tuple_tags({:type, _, _, ts}) when is_list(ts),
    do: Enum.flat_map(ts, &type_tuple_tags/1)

  defp type_tuple_tags(ts) when is_list(ts), do: Enum.flat_map(ts, &type_tuple_tags/1)
  defp type_tuple_tags(_), do: []

  defp guard_before_multiply?(text) do
    mul = "let muro_ix = muro_g * 64u + lid.x;"

    String.contains?(text, mul) and
      text
      |> String.split(mul)
      |> Enum.drop(-1)
      |> Enum.all?(fn prefix ->
        trimmed = String.trim_trailing(prefix)

        String.ends_with?(trimmed, "if (muro_g >= muro_groups(params.n)) { return; }") or
          String.ends_with?(trimmed, "if (muro_g >= muro_groups(params_add.n)) { return; }")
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

  defp u32(n), do: {:word, :u32, n}

  defp vec(words) do
    Enum.reduce(Enum.reverse(words), {:con, "Vec", "vnil", []}, fn w, tail ->
      {:con, "Vec", "vcons", [{:nat, vlen(tail)}, {:word, :u32, w}, tail]}
    end)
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

  defp nz_series(n) do
    Enum.map(0..(n - 1)//1, fn i ->
      cond do
        i == 0 -> 0
        rem(i, 5) == 0 -> i
        rem(i, 2) == 0 -> 0
        true -> rem(i, 97) + 1
      end
    end)
  end

  defp op_nz(_left, right) when right != 0, do: right
  defp op_nz(left, _right), do: left

  defp foldr_nz(xs), do: Enum.reduce(Enum.reverse(xs), 0, &op_nz/2)

  defp scan_nz([]), do: []
  defp scan_nz(xs), do: Enum.scan(xs, 0, fn x, acc -> op_nz(acc, x) end)

  defp tree_reduce([]), do: 0

  defp tree_reduce(xs) do
    partials = xs |> chunk_pad() |> Enum.map(&reduce_tile/1)

    if partials == [hd(partials)] and length(xs) <= 64,
      do: hd(partials),
      else: tree_reduce(partials)
  end

  defp reduce_tile(smem), do: smem |> reduce_offsets(1) |> hd()

  defp reduce_offsets(smem, offset) when offset >= 64, do: smem

  defp reduce_offsets(smem, offset) do
    smem =
      Enum.reduce(0..63, smem, fn lid, acc ->
        if rem(lid, offset * 2) == 0 do
          List.replace_at(acc, lid, op_nz(Enum.at(acc, lid), Enum.at(acc, lid + offset)))
        else
          acc
        end
      end)

    reduce_offsets(smem, offset * 2)
  end

  defp tree_scan([]), do: []

  defp tree_scan(xs) do
    tiles = chunk_pad(xs)

    {outs, sums} =
      tiles
      |> Enum.map(fn tile ->
        scanned = hillis(tile, 1)
        {scanned, List.last(scanned)}
      end)
      |> Enum.unzip()

    prefixes =
      if length(sums) > 1 do
        [0 | Enum.drop(tree_scan(sums), -1)]
      else
        [0]
      end

    outs
    |> Enum.zip(prefixes)
    |> Enum.flat_map(fn {tile, pref} -> Enum.map(tile, &op_nz(pref, &1)) end)
    |> Enum.take(length(xs))
  end

  defp hillis(a, offset) when offset >= 64, do: a

  defp hillis(a, offset) do
    b =
      Enum.map(0..63, fn lid ->
        if lid >= offset do
          op_nz(Enum.at(a, lid - offset), Enum.at(a, lid))
        else
          Enum.at(a, lid)
        end
      end)

    hillis(b, offset * 2)
  end

  defp chunk_pad(xs) do
    extra = rem(64 - rem(length(xs), 64), 64)
    xs |> Kernel.++(List.duplicate(0, extra)) |> Enum.chunk_every(64)
  end
end
