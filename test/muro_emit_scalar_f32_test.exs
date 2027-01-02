defmodule Muro.EmitScalarF32Test do
  use ExUnit.Case, async: false

  import Bitwise

  @moduletag timeout: 180_000

  @ops_book """
  data Stereo : Type where
    stereo : F32 → F32 → Stereo

  def hold : run Π (x : F32) → F32 :=
    λ (x : F32) → x

  def f_neg : run Π (a : F32) → F32 :=
    λ (a : F32) → fneg a

  def f_rsqrt : run Π (a : F32) → F32 :=
    λ (a : F32) → frsqrt a

  def f_add : run Π (a : F32) → Π (b : F32) → F32 :=
    λ (a : F32) → λ (b : F32) → fadd a b

  def f_sub : run Π (a : F32) → Π (b : F32) → F32 :=
    λ (a : F32) → λ (b : F32) → fsub a b

  def f_mul : run Π (a : F32) → Π (b : F32) → F32 :=
    λ (a : F32) → λ (b : F32) → fmul a b

  def f_div : run Π (a : F32) → Π (b : F32) → F32 :=
    λ (a : F32) → λ (b : F32) → fdiv a b

  def f_min : run Π (a : F32) → Π (b : F32) → F32 :=
    λ (a : F32) → λ (b : F32) → fmin a b

  def f_max : run Π (a : F32) → Π (b : F32) → F32 :=
    λ (a : F32) → λ (b : F32) → fmax a b

  def f_lt : run Π (a : F32) → Π (b : F32) → WBool :=
    λ (a : F32) → λ (b : F32) → flt a b

  def f_le : run Π (a : F32) → Π (b : F32) → WBool :=
    λ (a : F32) → λ (b : F32) → fle a b

  def fma_trap : run Π (a : F32) → Π (b : F32) → Π (c : F32) → F32 :=
    λ (a : F32) → λ (b : F32) → λ (c : F32) → fadd (fmul a b) c

  def lit_pzero : run F32 := f32 0.0
  def lit_nzero : run F32 := f32 -0.0
  def lit_one_half : run F32 := f32 1.5
  def lit_neg_tenth : run F32 := f32 -0.1
  def lit_pi : run F32 := f32 3.14159265

  def biquad : run Π (+x : F32) → Π (b0 : F32) → Π (b1 : F32) → Π (b2 : F32) → Π (a1 : F32) → Π (a2 : F32) → Π (z1 : F32) → Π (z2 : F32) → F32 :=
    λ (+x : F32) → λ (b0 : F32) → λ (b1 : F32) → λ (b2 : F32) → λ (a1 : F32) → λ (a2 : F32) → λ (z1 : F32) → λ (z2 : F32) →
      fsub (fadd (fmul b0 x) z1) (fmul a1 (fadd (fmul b1 x) (fsub z2 (fmul a2 x))))

  def softClip : run Π (+x : F32) → Π (drive : F32) → F32 :=
    λ (+x : F32) → λ (drive : F32) →
      (λ (+d : F32) →
        match flt d (f32 -1.0) motive (λ _ → F32)
          | wtrue => f32 -1.0
          | wfalse =>
            match fle d (f32 1.0) motive (λ _ → F32)
              | wtrue => fmul d (frsqrt (fadd (f32 1.0) (fmul d d)))
              | wfalse => f32 1.0)
        (fmax (fmin (fmul x drive) (f32 4.0)) (f32 -4.0))

  def pan : run Π (s : Stereo) → Π (+g : F32) → Stereo :=
    λ (s : Stereo) → λ (+g : F32) →
      match s motive (λ _ → Stereo)
        | stereo l r => stereo (fmul l g) (fmul r g)

  def panL : run Π (l : F32) → Π (r : F32) → Π (+g : F32) → F32 :=
    λ (l : F32) → λ (r : F32) → λ (+g : F32) →
      match pan (stereo l r) g motive (λ _ → F32)
        | stereo nl _ => nl

  def panR : run Π (l : F32) → Π (r : F32) → Π (+g : F32) → F32 :=
    λ (l : F32) → λ (r : F32) → λ (+g : F32) →
      match pan (stereo l r) g motive (λ _ → F32)
        | stereo _ nr => nr

  def optInc : run Π (o : Opt F32) → F32 :=
    λ (o : Opt F32) →
      match o motive (λ _ → F32)
        | wsome x => fadd x (f32 1.0)
        | wnone => f32 -0.0

  def mkOpt : run Π (x : F32) → Opt F32 :=
    λ (x : F32) → wsome x

  def noOpt : run Opt F32 := wnone

  def sum17 : run Π (a0 : F32) → Π (a1 : F32) → Π (a2 : F32) → Π (a3 : F32) → Π (a4 : F32) → Π (a5 : F32) → Π (a6 : F32) → Π (a7 : F32) → Π (a8 : F32) → Π (a9 : F32) → Π (a10 : F32) → Π (a11 : F32) → Π (a12 : F32) → Π (a13 : F32) → Π (a14 : F32) → Π (a15 : F32) → Π (a16 : F32) → F32 :=
    λ (a0 : F32) → λ (a1 : F32) → λ (a2 : F32) → λ (a3 : F32) → λ (a4 : F32) → λ (a5 : F32) → λ (a6 : F32) → λ (a7 : F32) → λ (a8 : F32) → λ (a9 : F32) → λ (a10 : F32) → λ (a11 : F32) → λ (a12 : F32) → λ (a13 : F32) → λ (a14 : F32) → λ (a15 : F32) → λ (a16 : F32) →
      fadd a0 (fadd a1 (fadd a2 (fadd a3 (fadd a4 (fadd a5 (fadd a6 (fadd a7 (fadd a8 (fadd a9 (fadd a10 (fadd a11 (fadd a12 (fadd a13 (fadd a14 (fadd a15 a16)))))))))))))))

  def call17 : run Π (+x : F32) → F32 :=
    λ (+x : F32) → sum17 x x x x x x x x x x x x x x x x (f32 2.0)

  def mixArgs : run Π (tag : U32) → Π (a : F32) → Π (k : U64) → Π (b : F32) → F32 :=
    λ (tag : U32) → λ (a : F32) → λ (k : U64) → λ (b : F32) →
      match eqi tag (asU32 k) motive (λ _ → F32)
        | wtrue => fadd a b
        | wfalse => fsub a b

  def callKeep : run Π (+a : F32) → Π (+b : F32) → Π (+c : F32) → F32 :=
    λ (+a : F32) → λ (+b : F32) → λ (+c : F32) →
      (λ (m : F32) →
        (λ (r : F32) → fadd (fadd m r) (fmul a (fsub b c)))
          (f_rsqrt (fadd (fmul b b) (f32 1.0))))
        (f_min a b)
  """

  # Full 24-value binary32 edge-case corpus for C and Rust Cartesian testing.
  @edge_vals [
    0x00000000,
    0x80000000,
    0x00000001,
    0x80000001,
    0x007FFFFF,
    0x807FFFFF,
    0x00800000,
    0x80800000,
    0x3F000000,
    0x3F800000,
    0xBF800000,
    0x3FC00000,
    0xBFC00000,
    0x40000000,
    0xC0000000,
    0x40400000,
    0x7F7FFFFF,
    0xFF7FFFFF,
    0x7F800000,
    0xFF800000,
    0x7FC00000,
    0x7FC00001,
    0xFFC00001,
    0x7F800001
  ]

  # 1-ULP frsqrt boundary inputs where single-precision 1.0f / sqrtf(a) differs from
  # binary64-rounded frsqrt, plus zeros, negatives, subnormals, infinities, and NaNs.
  @rsqrt_vals [
    0x7F7FFFFF,
    0x00000003,
    0x003FFFFF,
    0x00400001,
    0x00800001,
    0x00000000,
    0x80000000,
    0x00000001,
    0x80000001,
    0x3F800000,
    0x40800000,
    0xBF800000,
    0x7F800000,
    0xFF800000,
    0x7FC00001,
    0x7F800001,
    0xFF800001
  ]

  # Compact 14-value edge-case subset for QEMU Cortex-M4F / M7 Cartesian testing
  # (14 * 14 = 196 pairs * 8 binary ops = 1,568 binary checks per target/lowering).
  @qemu_edge_vals [
    0x00000000,
    0x80000000,
    0x00000001,
    0x80000001,
    0x00800000,
    0x3F800000,
    0xC0000000,
    0x7F7FFFFF,
    0xFF7FFFFF,
    0x7F800000,
    0xFF800000,
    0x7FC00000,
    0xFFC00001,
    0x7F800001
  ]

  setup_all do
    {:ok, parsed} = Muro.Parser.parse(@ops_book)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(parsed))
    erased = parsed |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, ir_funs} = Muro.IR.elaborate(erased, refuse_f32: false)
    %{erased: erased, ir: ir_funs}
  end

  test "C backend matches Muro.F32 and Muro.IR.Eval bit for bit and pins the IEEE-754 contract",
       %{erased: book, ir: ir} do
    dir = tmp_dir!("c-f32")
    assert {:ok, h, c, _sigs} = Muro.Emit.C.prepare(book, "dsp")
    File.write!(Path.join(dir, "dsp.h"), h)
    File.write!(Path.join(dir, "dsp.c"), c)

    # Contract assertions: reject -ffast-math / finite-math-only and disable FP contraction.
    assert c =~
             "#if defined(__FAST_MATH__) || (defined(__FINITE_MATH_ONLY__) && __FINITE_MATH_ONLY__)"

    assert c =~ "#pragma STDC FP_CONTRACT OFF"
    assert c =~ ~s|#pragma GCC optimize("fp-contract=off")|
    # Scalar DSP runs (biquad, softClip) must not allocate.
    [_, bq_fn] = String.split(c, "float biquad(", parts: 2)
    [bq_body, _] = String.split(bq_fn, "\n}\n", parts: 2)
    refute bq_body =~ "muro__ALLOC"
    [_, sc_fn] = String.split(c, "float softClip(", parts: 2)
    [sc_body, _] = String.split(sc_fn, "\n}\n", parts: 2)
    refute sc_body =~ "muro__ALLOC"

    # Confirm compiling with -ffast-math is refused at compile time.
    cc = cc_bin!()

    {fast_out, fast_st} =
      System.cmd(cc, ["-ffast-math", "-std=c11", "-c", "dsp.c", "-o", "fast.o"],
        cd: dir,
        stderr_to_stdout: true
      )

    assert fast_st != 0, "expected -ffast-math to fail"
    assert fast_out =~ "muro F32 requires IEEE-754 semantics"

    # Build differential driver against Muro.F32 and Muro.IR.Eval.
    driver = c_driver_source()
    File.write!(Path.join(dir, "driver.c"), driver)

    compilers =
      [
        {"cc", cc, ["-Wall", "-Wextra", "-Werror", "-std=c11", "-Wpedantic", "-O2"]},
        maybe_compiler("gcc", ["-Wall", "-Wextra", "-Werror", "-std=c11", "-Wpedantic", "-O2"]),
        maybe_compiler("clang", ["-Wall", "-Wextra", "-Werror", "-std=c11", "-Wpedantic", "-O2"]),
        maybe_gcc_fma()
      ]
      |> Enum.reject(&is_nil/1)
      |> Enum.uniq_by(fn {_lbl, bin, flags} -> {bin, flags} end)

    expected = expected_full_results(ir)

    for {label, bin, flags} <- compilers do
      exe = Path.join(dir, "run_#{label}")

      {cout, cst} =
        System.cmd(bin, flags ++ ["-o", exe, "dsp.c", "driver.c"],
          cd: dir,
          stderr_to_stdout: true
        )

      assert cst == 0, "#{label} compile failed:\n#{cout}"

      {out, st} = System.cmd(exe, [], cd: dir, stderr_to_stdout: true)
      assert st == 0, "#{label} failed:\n#{out}"

      assert parse_hex_lines(out) == expected,
             "C (#{label}) differed from Muro.F32 / Muro.IR.Eval"
    end
  end

  test "Rust backend matches Muro.F32 and Muro.IR.Eval bit for bit, stays allocation-free, and passes rustfmt",
       %{erased: book, ir: ir} do
    dir = tmp_dir!("rust-f32")
    assert {:ok, rs} = Muro.Emit.Rust.render(book, "dsp")
    assert {:ok, rs_rt} = Muro.Emit.Rust.render(book, "dsp", runtime: "crate::muro_rt")
    rt_src = Muro.Emit.Rust.runtime_source()

    # Zero heap allocations in scalar F32 functions and helpers.
    assert rs =~ "pub fn biquad("
    assert rs =~ "pub fn softClip("
    assert rs =~ "fn muro__f32_add("
    assert rs =~ "fn muro__f32_rsqrt("

    # Confirm the generated scalar DSP functions themselves do not allocate.
    for fn_head <- ["pub fn hold(", "pub fn biquad(", "pub fn softClip(", "pub fn fzuadd("] do
      [_, rest] = String.split(rs, fn_head, parts: 2)
      [body, _] = String.split(rest, "\n}\n", parts: 2)
      refute body =~ "Arc::new", "#{fn_head} allocated via Arc::new"
      refute body =~ "Box::new", "#{fn_head} allocated via Box::new"
      refute body =~ "Vec::new", "#{fn_head} allocated via Vec::new"
      refute body =~ "Vec::with_capacity", "#{fn_head} allocated via Vec::with_capacity"
    end

    # rustfmt must be a no-op on both 2021 and 2024 editions.
    for {label, src} <- [{"standalone", rs}, {"runtime-module", rs_rt}] do
      for ed <- ["2021", "2024"] do
        assert_rustfmt_clean!(src, ed, "scalar F32 #{label}")
      end
    end

    File.write!(Path.join(dir, "dsp.rs"), rs)
    File.write!(Path.join(dir, "muro_rt.rs"), rt_src)
    File.write!(Path.join(dir, "dsp_rt.rs"), rs_rt)
    File.write!(Path.join(dir, "main.rs"), rust_driver_source())

    rustc = rustc_bin!()
    exe = Path.join(dir, "driver_rs")

    {cout, cst} =
      System.cmd(
        rustc,
        ["--edition", "2021", "-O", "-F", "unsafe_code", "-D", "warnings", "-o", exe, "main.rs"],
        cd: dir,
        stderr_to_stdout: true
      )

    assert cst == 0, "rustc failed:\n#{cout}"

    {out, st} = System.cmd(exe, [], cd: dir, stderr_to_stdout: true)
    assert st == 0, "Rust driver failed:\n#{out}"
    assert parse_hex_lines(out) == expected_full_results(ir)
  end

  test "Cortex-M4F and Cortex-M7 hard-float asm match Muro.F32 and Muro.IR.Eval bit for bit on QEMU",
       %{erased: book, ir: ir} do
    expected = expected_qemu_results(ir)

    for {cpu, as_cpu, machine, lowering} <- [
          {:cortex_m4f, "cortex-m4", "mps2-an386", :alloc},
          {:cortex_m4f, "cortex-m4", "mps2-an386", :slots},
          {:cortex_m7, "cortex-m7", "mps2-an500", :alloc}
        ] do
      dir = tmp_dir!("qemu-#{cpu}-#{lowering}")
      assert {:ok, asm} = Muro.Emit.Asm.render(book, "dsp", cpu: cpu, lowering: lowering)

      # Zero-heap DSP image: no arena, no svc, no bkpt.
      refute asm =~ "muro_alloc"
      refute asm =~ "arena_at"
      refute asm =~ "\n  svc "
      refute asm =~ "\n  bkpt "

      File.write!(Path.join(dir, "dsp.s"), asm)
      File.write!(Path.join(dir, "harness.s"), qemu_harness_source())
      File.write!(Path.join(dir, "link.ld"), qemu_linker_script())

      assemble_vfp!(dir, as_cpu, "dsp.s")
      assemble_vfp!(dir, as_cpu, "harness.s")

      # No undefined symbols in emitted object file.
      {undef, 0} =
        System.cmd(tool!("arm-none-eabi-nm"), ["-u", "dsp.o"],
          cd: dir,
          stderr_to_stdout: true
        )

      assert String.trim(undef) == "",
             "unexpected undefined symbols for #{cpu}/#{lowering}: #{undef}"

      {ld_out, ld_st} =
        System.cmd(
          tool!("arm-none-eabi-ld"),
          ["-T", "link.ld", "--nmagic", "-o", "prog.elf", "harness.o", "dsp.o"],
          cd: dir,
          stderr_to_stdout: true
        )

      assert ld_st == 0, "ld failed for #{cpu}/#{lowering}:\n#{ld_out}"

      {qout, qst} = qemu_run!(dir, machine)
      assert qst == 0, "qemu #{machine} (#{cpu}/#{lowering}) failed:\n#{qout}"

      got = parse_hex_lines(qout)

      if got != expected do
        mismatch =
          Enum.zip(got, expected)
          |> Enum.with_index()
          |> Enum.find(fn {{g, e}, _idx} -> g != e end)

        flunk(
          "#{cpu}/#{lowering} on #{machine} differed (len got=#{length(got)} exp=#{length(expected)}): first mismatch #{inspect(mismatch, base: :hex)}"
        )
      end
    end
  end

  test "F32 inside boxed data, pairs, Vec F32, and gfold2 interops cleanly with Muro.Run and Muro.IR.Eval" do
    # 1) Arena-backed Cortex-M4F + C + Rust: F32 inside multi-constructor boxed data and Pair.
    boxed_src = """
    data MaybeF : Type where
      nof : MaybeF
      justf : F32 → MaybeF

    def wrapPair : run Π (a : F32) → Π (b : F32) → F32 × F32 :=
      λ (a : F32) → λ (b : F32) → (a, b)

    def pairSum : run Π (p : F32 × F32) → F32 :=
      λ (p : F32 × F32) →
        let (a, b) = p in fadd a b

    def unwrapOr : run Π (m : MaybeF) → Π (d : F32) → F32 :=
      λ (m : MaybeF) → λ (d : F32) →
        match m motive (λ _ → F32)
          | nof => d
          | justf x => fmul x (f32 2.0)

    def roundTrip : run Π (+a : F32) → Π (+b : F32) → F32 :=
      λ (+a : F32) → λ (+b : F32) →
        fadd (pairSum (wrapPair a b)) (unwrapOr (justf a) b)
    """

    {:ok, parsed} = Muro.Parser.parse(boxed_src)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(parsed))
    book = parsed |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, ir} = Muro.IR.elaborate(book, refuse_f32: false)

    {:ok, {:f32, ref_bits}} =
      Muro.IR.Eval.call(ir, "roundTrip", [{:f32, 0x3FC00000}, {:f32, 0x40200000}])

    assert ref_bits ==
             Muro.F32.add(
               Muro.F32.add(0x3FC00000, 0x40200000),
               Muro.F32.mul(0x3FC00000, 0x40000000)
             )

    dir = tmp_dir!("boxed-f32")
    assert {:ok, h, c, _} = Muro.Emit.C.prepare(book, "boxed")
    assert {:ok, rs} = Muro.Emit.Rust.render(book, "boxed")
    assert {:ok, asm} = Muro.Emit.Asm.render(book, "boxed", cpu: :cortex_m4f)

    File.write!(Path.join(dir, "boxed.h"), h)
    File.write!(Path.join(dir, "boxed.c"), c)
    File.write!(Path.join(dir, "boxed.rs"), rs)
    File.write!(Path.join(dir, "boxed.s"), asm)

    {cout, cst} =
      System.cmd(cc_bin!(), ["-Wall", "-Wextra", "-Werror", "-std=c11", "-O2", "-c", "boxed.c"],
        cd: dir,
        stderr_to_stdout: true
      )

    assert cst == 0, cout

    {rout, rst} =
      System.cmd(
        rustc_bin!(),
        [
          "--edition",
          "2021",
          "--crate-type",
          "lib",
          "-O",
          "-F",
          "unsafe_code",
          "-D",
          "warnings",
          "boxed.rs"
        ],
        cd: dir,
        stderr_to_stdout: true
      )

    assert rst == 0, rout

    assemble_vfp!(dir, "cortex-m4", "boxed.s")

    # Execute roundTrip on QEMU Cortex-M4F (arena-backed).
    File.write!(Path.join(dir, "link.ld"), qemu_linker_script())

    File.write!(
      Path.join(dir, "harness.s"),
      qemu_single_call_harness("roundTrip", 0x3FC00000, 0x40200000)
    )

    assemble_vfp!(dir, "cortex-m4", "harness.s")

    {ld_out, 0} =
      System.cmd(
        tool!("arm-none-eabi-ld"),
        ["-T", "link.ld", "--nmagic", "-o", "prog.elf", "harness.o", "boxed.o"],
        cd: dir,
        stderr_to_stdout: true
      )

    assert ld_out == ""
    {qout, 0} = qemu_run!(dir, "mps2-an386")
    assert parse_hex_lines(qout) == [ref_bits]

    # 2) Scalar F32 + Vec F32 + gfold2 + Muro.Run cross-check.
    gf_src = """
    import "std:gpu.muro"

    def sqPub : run Π (+x : F32) → F32 :=
      λ (+x : F32) → fmul x x

    def firstF : run Π (-n : Nat) → Π (xs : Vec F32 (suc n)) → F32 :=
      λ (-n : Nat) → λ (xs : Vec F32 (suc n)) → vhead F32 n xs

    def sumSq : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+xs : Vec F32 n) →
        gfold2 n xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          fadd acc (fadd (sqPub xi) xj)) (f32 0.0)

    def sampleVec : run Vec F32 2 :=
      vcons 1 (f32 1.5) (vcons 0 (f32 -2.0) vnil)

    def runSample : run Vec F32 2 :=
      sumSq 2 sampleVec
    """

    gf_path = Path.join(dir, "gf.muro")
    File.write!(gf_path, gf_src)
    {:ok, gf_loaded} = Muro.Load.file(gf_path)
    gf_book = gf_loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    gf_plans = Muro.Emit.Gfold2.plans(gf_book)
    gf_filtered = Muro.Emit.Gfold2.filter_book(gf_book, gf_plans)
    {:ok, gf_ir} = Muro.IR.elaborate(gf_filtered, refuse_f32: false, gfold2: gf_plans)

    # Compute expected element 0 of sumSq [1.5, -2.0] via Muro.F32:
    # j = 0: 0.0 + (1.5*1.5 + 1.5) = 3.75
    # j = 1: 3.75 + (1.5*1.5 + (-2.0)) = 4.0
    sq_15 = Muro.F32.mul(0x3FC00000, 0x3FC00000)
    acc1 = Muro.F32.add(0x00000000, Muro.F32.add(sq_15, 0x3FC00000))
    first_ir = Muro.F32.add(acc1, Muro.F32.add(sq_15, 0xC0000000))

    assert {:ok, {:f32, ^sq_15}} = Muro.IR.Eval.call(gf_ir, "sqPub", [{:f32, 0x3FC00000}])
    assert {:ok, sample_ir} = Muro.IR.Eval.call(gf_ir, "sampleVec", [])
    assert {:ok, {:f32, 0x3FC00000}} = Muro.IR.Eval.call(gf_ir, "firstF", [sample_ir])

    # Elixir still refuses runSample (non-gfold2 caller of f32 literal), while C and Rust emit it.
    assert Muro.Emit.emit_module(MuroScalarF32GfoldExRefuse, gf_book) =~
             "# c:machine in runSample (f32)"

    # On a gfold2 book with a carrier, Elixir lowers sumSq via Muro.F32 and agrees bit for bit.
    ex_gf_path = Path.join(dir, "ex_gf.muro")

    File.write!(ex_gf_path, """
    import "std:gpu.muro"
    def sqInt : run internal Π (+x : F32) → F32 := λ (+x : F32) → fmul x x
    def sumSq : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+xs : Vec F32 n) →
        gfold2 n xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          fadd acc (fadd (sqInt xi) xj)) (f32 0.0)
    """)

    {:ok, ex_loaded} = Muro.Load.file(ex_gf_path)
    ex_book = ex_loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    ex_src = Muro.Emit.emit_module(MuroScalarF32GfoldEx, ex_book)
    assert ex_src =~ "def sumSq("
    compiled = Code.compile_string(ex_src)

    on_exit(fn ->
      for {m, _} <- compiled do
        :code.purge(m)
        :code.delete(m)
      end
    end)

    {:vcons, 1, ex_first, {:vcons, 0, _ex_second, :vnil}} =
      apply(MuroScalarF32GfoldEx, :sumSq, [
        {:vcons, 1, 0x3FC00000, {:vcons, 0, 0xC0000000, :vnil}}
      ])

    assert ex_first == first_ir

    assert {:ok, gf_h, gf_c, _} = Muro.Emit.C.prepare(gf_book, "gf")
    assert gf_h =~ "float sqPub("
    assert gf_h =~ "float firstF("
    assert {:ok, gf_rs} = Muro.Emit.Rust.render(gf_book, "gf")
    assert gf_rs =~ "pub fn sqPub("
    assert gf_rs =~ "pub fn firstF("

    File.write!(Path.join(dir, "gf.h"), gf_h)
    File.write!(Path.join(dir, "gf.c"), gf_c)
    File.write!(Path.join(dir, "gf.rs"), gf_rs)

    File.write!(Path.join(dir, "gf_check.c"), """
    #include <stdio.h>
    #include <stdint.h>
    #include <string.h>
    #include "gf.h"
    int main(void) {
      float v = firstF(runSample());
      uint32_t b;
      memcpy(&b, &v, 4);
      printf("%08x\\n", b);
      return 0;
    }
    """)

    {_, 0} =
      System.cmd(
        cc_bin!(),
        ["-Wall", "-Wextra", "-Werror", "-std=c11", "-O2", "-o", "gf_c", "gf.c", "gf_check.c"],
        cd: dir,
        stderr_to_stdout: true
      )

    {c_out, 0} = System.cmd(Path.join(dir, "gf_c"), [], cd: dir)
    assert parse_hex_lines(c_out) == [first_ir]

    File.write!(Path.join(dir, "gf_check.rs"), """
    #[path = "gf.rs"]
    mod gf;
    fn main() {
        let v = gf::firstF(gf::runSample());
        println!("{:08x}", v.to_bits());
    }
    """)

    {_, 0} =
      System.cmd(
        rustc_bin!(),
        [
          "--edition",
          "2021",
          "-O",
          "-F",
          "unsafe_code",
          "-D",
          "warnings",
          "-o",
          "gf_rs",
          "gf_check.rs"
        ],
        cd: dir,
        stderr_to_stdout: true
      )

    {r_out, 0} = System.cmd(Path.join(dir, "gf_rs"), [], cd: dir)
    assert parse_hex_lines(r_out) == [first_ir]
  end

  test "Cortex-M CPU selection refuses F32 on non-FPU targets and supports --asm-prefix, --asm-skip-unsupported, and --explain" do
    dir = tmp_dir!("asm-cpu-flags")

    src = """
    def keepU32 : run Π (x : U32) → U32 :=
      λ (x : U32) → addi x (toU32 1)

    def scaleF : run Π (x : F32) → Π (g : F32) → F32 :=
      λ (x : F32) → λ (g : F32) → fmin (fmul x g) (f32 1.0)

    def litF : run F32 := f32 2.5
    """

    path = Path.join(dir, "mix.muro")
    File.write!(path, src)
    {:ok, loaded} = Muro.Load.file(path)
    book = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    # Default (cortex-m0) and explicit cortex-m4 (no FPU) cleanly refuse F32.
    assert {:error, m0_err} = Muro.Emit.Asm.render(book, "mix")
    assert m0_err =~ "asm:scope: run scaleF:"
    assert m0_err =~ "target cortex-m0 has no FPU"
    assert m0_err =~ "--asm-cpu cortex-m4f or cortex-m7"

    assert {:error, m4_err} = Muro.Emit.Asm.render(book, "mix", cpu: :cortex_m4)
    assert m4_err =~ "asm:scope: run scaleF:"
    assert m4_err =~ "target cortex-m4 has no FPU"

    # --explain lists every refused F32 run on cortex-m0 and cortex-m4.
    assert {:error, explain_m0} = Muro.Emit.Asm.render(book, "mix", explain: true)
    assert explain_m0 =~ "asm:scope: run scaleF:"
    assert explain_m0 =~ "asm:scope: run litF:"

    # --asm-skip-unsupported skips F32 runs on cortex-m0 while keeping keepU32.
    assert {:ok, skipped_m0} =
             Muro.Emit.Asm.render(book, "mix", cpu: :cortex_m0, skip_unsupported: true)

    assert skipped_m0 =~ ".global keepU32"
    refute skipped_m0 =~ ".global scaleF"
    assert skipped_m0 =~ "@ skipped: scaleF:"
    assert skipped_m0 =~ "@ skipped: litF:"

    # --asm-cpu cortex-m4f + --asm-prefix emits and assembles with renamed helpers.
    assert {:ok, prefixed} =
             Muro.Emit.Asm.render(book, "mix", cpu: :cortex_m4f, prefix: "dsp_")

    assert prefixed =~ ".fpu fpv4-sp-d16"
    assert prefixed =~ ".eabi_attribute 28, 1"
    assert prefixed =~ ".global dsp_scaleF"
    assert prefixed =~ "bl dsp_muro_f32_min"
    assert prefixed =~ "dsp_muro_f32_min:"
    refute prefixed =~ "\n.global scaleF\n"
    File.write!(Path.join(dir, "prefixed.s"), prefixed)
    assemble_vfp!(dir, "cortex-m4", "prefixed.s")

    # CLI validation for --asm-cpu.
    assert {:raise, "", err_bad} =
             Muro.CLI.Emit.run([path, "--backend", "asm", "--asm-cpu", "cortex-m99"])

    assert err_bad =~ "asm: cpu must be one of"

    assert {:raise, "", err_other} =
             Muro.CLI.Emit.run([path, "--backend", "rust", "--asm-cpu", "cortex-m4f"])

    assert err_other =~ "--asm-cpu is only valid with --backend asm"

    assert {:ok, out_path, ""} =
             Muro.CLI.Emit.run([path, "--backend", "asm", "--asm-cpu", "cortex-m4f"])

    assert String.trim(out_path) == Path.join(dir, "mix.s")
    assert File.read!(Path.join(dir, "mix.s")) =~ ".fpu fpv4-sp-d16"
  end

  test "golden emits for C, Rust, Cortex-M4F, and Cortex-M7 match expected shapes" do
    src = """
    def gain : run Π (x : F32) → Π (g : F32) → F32 :=
      λ (x : F32) → λ (g : F32) → fadd (fmul x g) (f32 0.5)
    """

    {:ok, parsed} = Muro.Parser.parse(src)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(parsed))
    book = parsed |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    # C golden
    assert {:ok, h, c, _} = Muro.Emit.C.prepare(book, "gain")
    assert h =~ "float gain(float x, float g);"
    assert c =~ "#pragma STDC FP_CONTRACT OFF"
    assert c =~ ~s|#pragma GCC optimize("fp-contract=off")|
    assert c =~ "float gain(float x, float g) {"
    assert c =~ "return muro__f32_add(muro__f32_mul(x, g), muro__f32_from_bits(0x3F000000u));"
    refute c =~ "muro__ALLOC"
    refute c =~ "malloc("

    # Rust golden
    assert {:ok, rs} = Muro.Emit.Rust.render(book, "gain")
    assert rs =~ "pub fn gain(x: f32, g: f32) -> f32 {"
    assert rs =~ "muro__f32_add(muro__f32_mul(x, g), f32::from_bits(0x3F000000u32))"

    # Cortex-M4F golden
    assert {:ok, s_m4f} = Muro.Emit.Asm.render(book, "gain", cpu: :cortex_m4f, lowering: :alloc)
    assert String.starts_with?(s_m4f, "@ generated by muro - do not edit\n")
    refute s_m4f =~ "\u2014"

    assert s_m4f =~
             ".arch armv7e-m\n.cpu cortex-m4\n.fpu fpv4-sp-d16\n.eabi_attribute 28, 1\n.thumb\n"

    assert s_m4f =~ "vmul.f32 "
    assert s_m4f =~ "vadd.f32 "
    assert s_m4f =~ "vcmp.f32 "
    assert s_m4f =~ "vmrs APSR_nzcv, FPSCR"
    assert s_m4f =~ "movt r0, #0x3F00"

    # Cortex-M7 golden
    assert {:ok, s_m7} = Muro.Emit.Asm.render(book, "gain", cpu: :cortex_m7, lowering: :alloc)
    assert String.starts_with?(s_m7, "@ generated by muro - do not edit\n")
    refute s_m7 =~ "\u2014"

    assert s_m7 =~
             ".arch armv7e-m\n.cpu cortex-m7\n.fpu fpv4-sp-d16\n.eabi_attribute 28, 1\n.thumb\n"

    assert s_m7 =~ "vmul.f32 "
    assert s_m7 =~ "vadd.f32 "

    # Cortex-M4 header uses plain hyphen and rsqrt helper does not push unused r11.
    {:ok, nat_parsed} =
      Muro.Parser.parse("def idU32 : run Π (x : U32) → U32 := λ (x : U32) → x\n")

    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(nat_parsed))
    nat_book = nat_parsed |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    assert {:ok, s_m4} = Muro.Emit.Asm.render(nat_book, "id", cpu: :cortex_m4)
    assert String.starts_with?(s_m4, "@ generated by muro - do not edit\n")
    refute s_m4 =~ "\u2014"

    {:ok, rsq_parsed} =
      Muro.Parser.parse("def rsq : run Π (x : F32) → F32 := λ (x : F32) → frsqrt x\n")

    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(rsq_parsed))
    rsq_book = rsq_parsed |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    assert {:ok, s_rsq} = Muro.Emit.Asm.render(rsq_book, "rsq", cpu: :cortex_m4f)
    assert s_rsq =~ "push {r4, r5, r6, r7, r8, r9, r10, lr}"
    assert s_rsq =~ "pop {r4, r5, r6, r7, r8, r9, r10, pc}"
    refute s_rsq =~ "r11"
  end

  test "checker keeps F32 uninterpreted and Tensor F32 stays refused on C, Rust, and Cortex-M" do
    # 1) Identity at F32 remains refused by the checker.
    id_src = """
    def badId : evidence Π (x : F32) → {x ≡ x : F32} :=
      λ (x : F32) → refl
    """

    {:ok, id_parsed} = Muro.Parser.parse(id_src)
    assert {:error, id_err} = Muro.Check.check_sig(Muro.Prelude.for_check(id_parsed))
    assert id_err =~ "kernel identity is not defined on F32"

    # 2) Tensor / addt / packI remain refused by C, Rust, and Cortex-M4F/M7.
    {:ok, nx_loaded} = Muro.Load.file("examples/nx_add.muro")
    nx_book = nx_loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    assert {:error, "c:machine: run " <> _} = Muro.Emit.C.prepare(nx_book, "nx_add")
    assert {:error, "c:machine: run " <> _} = Muro.Emit.Rust.render(nx_book, "nx_add")

    assert {:error, "c:machine: run " <> _} =
             Muro.Emit.Asm.render(nx_book, "nx_add", cpu: :cortex_m4f)

    assert {:error, "c:machine: run " <> _} =
             Muro.Emit.Asm.render(nx_book, "nx_add", cpu: :cortex_m7)
  end

  test "nested 1-float HFA structs follow AAPCS-VFP and return exact bits on Cortex-M4F and Cortex-M7 QEMU" do
    src = """
    data Inner : Type where
      inner : F32 → Inner

    data Mid : Type where
      mid : Inner → Mid

    data Outer : Type where
      outer : Inner → Outer

    data Deep : Type where
      deep : Mid → Deep

    def mkOuter : run Π (x : F32) → Π (y : F32) → Outer :=
      λ (x : F32) → λ (y : F32) → outer (inner y)

    def unwrapOuter : run Π (o : Outer) → F32 :=
      λ (o : Outer) →
        match o motive (λ _ → F32)
          | outer i =>
            match i motive (λ _ → F32)
              | inner v => v

    def useOuter : run Π (x : F32) → Π (y : F32) → F32 :=
      λ (x : F32) → λ (y : F32) → unwrapOuter (mkOuter x y)

    def mkDeep : run Π (x : F32) → Π (y : F32) → Deep :=
      λ (x : F32) → λ (y : F32) → deep (mid (inner y))

    def useDeep : run Π (x : F32) → Π (y : F32) → F32 :=
      λ (x : F32) → λ (y : F32) →
        match mkDeep x y motive (λ _ → F32)
          | deep m =>
            match m motive (λ _ → F32)
              | mid i =>
                match i motive (λ _ → F32)
                  | inner v => v

    def optOuter : run Π (+x : F32) → Π (y : F32) → F32 :=
      λ (+x : F32) → λ (y : F32) →
        (λ (o : Opt Outer) →
          match o motive (λ _ → F32)
            | wsome w => unwrapOuter w
            | wnone => x)
          (wsome (mkOuter x y))

    data PairOuter : Type where
      pairOuter : Outer → Outer → PairOuter

    def mkPairOuter : run Π (+x : F32) → Π (+y : F32) → PairOuter :=
      λ (+x : F32) → λ (+y : F32) → pairOuter (mkOuter x y) (mkOuter y x)

    def usePairOuter : run Π (+x : F32) → Π (+y : F32) → F32 :=
      λ (+x : F32) → λ (+y : F32) →
        match mkPairOuter x y motive (λ _ → F32)
          | pairOuter p q => fsub (unwrapOuter p) (unwrapOuter q)
    """

    {:ok, parsed} = Muro.Parser.parse(src)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(parsed))
    book = parsed |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, ir} = Muro.IR.elaborate(book, refuse_f32: false, scalar_aliases: :f32)

    a = 0x3F800000
    b = 0x40000000
    c = 0x40400000
    d = 0x40200000
    e = 0x40800000
    diff = Muro.F32.sub(b, a)

    assert {:ok, {:f32, ^b}} = Muro.IR.Eval.call(ir, "useOuter", [{:f32, a}, {:f32, b}])
    assert {:ok, {:f32, ^d}} = Muro.IR.Eval.call(ir, "useDeep", [{:f32, a}, {:f32, d}])
    assert {:ok, {:f32, ^e}} = Muro.IR.Eval.call(ir, "optOuter", [{:f32, a}, {:f32, e}])
    assert {:ok, {:f32, ^diff}} = Muro.IR.Eval.call(ir, "usePairOuter", [{:f32, a}, {:f32, b}])

    expected = [b, b, c, d, d, e, diff]

    harness = """
    .syntax unified
    .arch armv7e-m
    .fpu fpv4-sp-d16
    .thumb

    .section .isr_vector, "a", %progbits
    .word _stack_top
    .word Reset_Handler + 1

    .text
    .align 1
    .global Reset_Handler
    .type Reset_Handler, %function
    .thumb_func
    Reset_Handler:
      ldr r0, =0xE000ED88
      ldr r1, [r0]
      orr r1, r1, #(0xF << 20)
      str r1, [r0]
      dsb
      isb

      @ 1) useOuter(1.0, 2.0) -> 2.0 in s0
      ldr r0, =0x#{hex8(a)}
      vmov s0, r0
      ldr r0, =0x#{hex8(b)}
      vmov s1, r0
      bl useOuter
      vmov r0, s0
      bl print_hex

      @ 2) direct AAPCS-VFP call to mkOuter(1.0, 2.0) -> 2.0 in s0
      ldr r0, =0x#{hex8(a)}
      vmov s0, r0
      ldr r0, =0x#{hex8(b)}
      vmov s1, r0
      bl mkOuter
      vmov r0, s0
      bl print_hex

      @ 3) direct AAPCS-VFP call to unwrapOuter(3.0 in s0) -> 3.0 in s0
      ldr r0, =0x#{hex8(c)}
      vmov s0, r0
      bl unwrapOuter
      vmov r0, s0
      bl print_hex

      @ 4) useDeep(1.0, 2.5) -> 2.5 in s0
      ldr r0, =0x#{hex8(a)}
      vmov s0, r0
      ldr r0, =0x#{hex8(d)}
      vmov s1, r0
      bl useDeep
      vmov r0, s0
      bl print_hex

      @ 5) direct AAPCS-VFP call to mkDeep(1.0, 2.5) -> 2.5 in s0
      ldr r0, =0x#{hex8(a)}
      vmov s0, r0
      ldr r0, =0x#{hex8(d)}
      vmov s1, r0
      bl mkDeep
      vmov r0, s0
      bl print_hex

      @ 6) optOuter(1.0, 4.0) -> 4.0 in s0
      ldr r0, =0x#{hex8(a)}
      vmov s0, r0
      ldr r0, =0x#{hex8(e)}
      vmov s1, r0
      bl optOuter
      vmov r0, s0
      bl print_hex

      @ 7) usePairOuter(1.0, 2.0) -> 2.0 - 1.0 = 1.0 in s0
      ldr r0, =0x#{hex8(a)}
      vmov s0, r0
      ldr r0, =0x#{hex8(b)}
      vmov s1, r0
      bl usePairOuter
      vmov r0, s0
      bl print_hex

      movs r0, #0x18
      ldr r1, =0x20026
      bkpt #0xAB
    .Lhalt:
      b .Lhalt

    #{qemu_print_hex_asm()}
    """

    for {cpu, as_cpu, machine, lowering} <- [
          {:cortex_m4f, "cortex-m4", "mps2-an386", :alloc},
          {:cortex_m4f, "cortex-m4", "mps2-an386", :slots},
          {:cortex_m7, "cortex-m7", "mps2-an500", :alloc}
        ] do
      dir = tmp_dir!("nested-hfa-#{cpu}-#{lowering}")
      assert {:ok, asm} = Muro.Emit.Asm.render(book, "nested_hfa", cpu: cpu, lowering: lowering)
      File.write!(Path.join(dir, "nested_hfa.s"), asm)
      File.write!(Path.join(dir, "harness.s"), harness)
      File.write!(Path.join(dir, "link.ld"), qemu_linker_script())
      assemble_vfp!(dir, as_cpu, "nested_hfa.s")
      assemble_vfp!(dir, as_cpu, "harness.s")

      {ld_out, ld_st} =
        System.cmd(
          tool!("arm-none-eabi-ld"),
          ["-T", "link.ld", "--nmagic", "-o", "prog.elf", "harness.o", "nested_hfa.o"],
          cd: dir,
          stderr_to_stdout: true
        )

      assert ld_st == 0, ld_out
      {qout, qst} = qemu_run!(dir, machine)
      assert qst == 0, qout

      assert parse_hex_lines(qout) == expected,
             "nested 1-float HFA mismatch for #{cpu}/#{lowering}: got #{inspect(parse_hex_lines(qout), base: :hex)}, expected #{inspect(expected, base: :hex)}"
    end
  end

  test "sliceFold with a 2-to-4-float HFA accumulator lowers cleanly and matches IR.Eval on Cortex-M4F and Cortex-M7 QEMU" do
    src = """
    data Stereo : Type where
      stereo : F32 → F32 → Stereo

    data Quad : Type where
      quad : F32 → F32 → F32 → F32 → Quad

    def foldStereo : run Π (s : Slice) → Stereo :=
      λ (s : Slice) →
        sliceFold Stereo (stereo (f32 0.0) (f32 10.0))
          (λ (b : U8) → λ (_rest : Slice) → λ (acc : Stereo) →
            match acc motive (λ _ → Stereo)
              | stereo l r =>
                match eqi b (toU8 1) motive (λ _ → Stereo)
                  | wtrue => stereo (fadd l (f32 1.5)) (fadd r (f32 0.5))
                  | wfalse => stereo (fadd l (f32 0.25)) (fsub r (f32 0.5)))
          s

    def foldQuad : run Π (s : Slice) → Quad :=
      λ (s : Slice) →
        sliceFold Quad (quad (f32 1.0) (f32 2.0) (f32 3.0) (f32 4.0))
          (λ (b : U8) → λ (_rest : Slice) → λ (acc : Quad) →
            match acc motive (λ _ → Quad)
              | quad a0 a1 a2 a3 =>
                match eqi b (toU8 1) motive (λ _ → Quad)
                  | wtrue => quad (fadd a0 (f32 0.5)) a1 (fadd a2 (f32 1.0)) a3
                  | wfalse => quad a0 (fadd a1 (f32 0.25)) a2 (fsub a3 (f32 0.5)))
          s

    def stereoEmptyL : run F32 :=
      match foldStereo b"" motive (λ _ → F32)
        | stereo l _ => l

    def stereoEmptyR : run F32 :=
      match foldStereo b"" motive (λ _ → F32)
        | stereo _ r => r

    def stereoRunL : run F32 :=
      match foldStereo b"\\x01\\x02\\x01" motive (λ _ → F32)
        | stereo l _ => l

    def stereoRunR : run F32 :=
      match foldStereo b"\\x01\\x02\\x01" motive (λ _ → F32)
        | stereo _ r => r

    def quadSum : run F32 :=
      match foldQuad b"\\x01\\x02\\x01" motive (λ _ → F32)
        | quad a0 a1 a2 a3 => fadd (fadd a0 a1) (fadd a2 a3)

    data TaggedStereo : Type where
      taggedStereo : U32 → Stereo → TaggedStereo

    def mkTaggedFold : run Π (s : Slice) → TaggedStereo :=
      λ (s : Slice) →
        taggedStereo (toU32 7)
          (sliceFold Stereo (stereo (f32 0.0) (f32 10.0))
            (λ (b : U8) → λ (_rest : Slice) → λ (acc : Stereo) →
              match acc motive (λ _ → Stereo)
                | stereo l r =>
                  match eqi b (toU8 1) motive (λ _ → Stereo)
                    | wtrue => stereo (fadd l (f32 1.5)) (fadd r (f32 0.5))
                    | wfalse => stereo (fadd l (f32 0.25)) (fsub r (f32 0.5)))
            s)

    def taggedFoldSum : run F32 :=
      match mkTaggedFold b"\\x01\\x02\\x01" motive (λ _ → F32)
        | taggedStereo _ st =>
          match st motive (λ _ → F32)
            | stereo l r => fadd l r
    """

    {:ok, parsed} = Muro.Parser.parse(src)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(parsed))
    book = parsed |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, ir} = Muro.IR.elaborate(book, refuse_f32: false, scalar_aliases: :f32)

    fns = ["stereoEmptyL", "stereoEmptyR", "stereoRunL", "stereoRunR", "quadSum", "taggedFoldSum"]

    expected =
      for name <- fns do
        assert {:ok, {:f32, bits}} = Muro.IR.Eval.call(ir, name, [])
        bits
      end

    calls =
      Enum.map_join(fns, "\n", fn name ->
        """
          bl #{name}
          vmov r0, s0
          bl print_hex
        """
      end)

    harness = """
    .syntax unified
    .arch armv7e-m
    .fpu fpv4-sp-d16
    .thumb

    .section .isr_vector, "a", %progbits
    .word _stack_top
    .word Reset_Handler + 1

    .text
    .align 1
    .global Reset_Handler
    .type Reset_Handler, %function
    .thumb_func
    Reset_Handler:
      ldr r0, =0xE000ED88
      ldr r1, [r0]
      orr r1, r1, #(0xF << 20)
      str r1, [r0]
      dsb
      isb

    #{calls}

      movs r0, #0x18
      ldr r1, =0x20026
      bkpt #0xAB
    .Lhalt:
      b .Lhalt

    #{qemu_print_hex_asm()}
    """

    for {cpu, as_cpu, machine, lowering} <- [
          {:cortex_m4f, "cortex-m4", "mps2-an386", :alloc},
          {:cortex_m4f, "cortex-m4", "mps2-an386", :slots},
          {:cortex_m7, "cortex-m7", "mps2-an500", :alloc}
        ] do
      dir = tmp_dir!("fold-hfa-#{cpu}-#{lowering}")
      assert {:ok, asm} = Muro.Emit.Asm.render(book, "fold_hfa", cpu: cpu, lowering: lowering)
      File.write!(Path.join(dir, "fold_hfa.s"), asm)
      File.write!(Path.join(dir, "harness.s"), harness)
      File.write!(Path.join(dir, "link.ld"), qemu_linker_script())
      assemble_vfp!(dir, as_cpu, "fold_hfa.s")
      assemble_vfp!(dir, as_cpu, "harness.s")

      {ld_out, ld_st} =
        System.cmd(
          tool!("arm-none-eabi-ld"),
          ["-T", "link.ld", "--nmagic", "-o", "prog.elf", "harness.o", "fold_hfa.o"],
          cd: dir,
          stderr_to_stdout: true
        )

      assert ld_st == 0, ld_out
      {qout, qst} = qemu_run!(dir, machine)
      assert qst == 0, qout
      assert parse_hex_lines(qout) == expected
    end
  end

  test "Cortex-M4F asm_alloc handles :fop with 16 live VFP regs, duplicate operands, and forced VFP eviction" do
    # 1) End-to-end Muro book: 16 live F32 args across flt a0 a0 and fle a0 a0 (0-temp :fop, emerg == 0).
    src = """
    data Vec16 : Type where
      vec16 : F32 → F32 → F32 → F32 → F32 → F32 → F32 → F32 →
              F32 → F32 → F32 → F32 → F32 → F32 → F32 → F32 → Vec16

    def cmpSelfLt : run Π (+a0 : F32) → Π (+a1 : F32) → Π (+a2 : F32) → Π (+a3 : F32) →
                        Π (+a4 : F32) → Π (+a5 : F32) → Π (+a6 : F32) → Π (+a7 : F32) →
                        Π (+a8 : F32) → Π (+a9 : F32) → Π (+a10 : F32) → Π (+a11 : F32) →
                        Π (+a12 : F32) → Π (+a13 : F32) → Π (+a14 : F32) → Π (+a15 : F32) → Vec16 :=
      λ (+a0 : F32) → λ (+a1 : F32) → λ (+a2 : F32) → λ (+a3 : F32) →
      λ (+a4 : F32) → λ (+a5 : F32) → λ (+a6 : F32) → λ (+a7 : F32) →
      λ (+a8 : F32) → λ (+a9 : F32) → λ (+a10 : F32) → λ (+a11 : F32) →
      λ (+a12 : F32) → λ (+a13 : F32) → λ (+a14 : F32) → λ (+a15 : F32) →
        match flt a0 a0 motive (λ _ → Vec16)
          | wtrue => vec16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
          | wfalse => vec16 a15 a14 a13 a12 a11 a10 a9 a8 a7 a6 a5 a4 a3 a2 a1 a0

    def cmpSelfLe : run Π (+a0 : F32) → Π (+a1 : F32) → Π (+a2 : F32) → Π (+a3 : F32) →
                        Π (+a4 : F32) → Π (+a5 : F32) → Π (+a6 : F32) → Π (+a7 : F32) →
                        Π (+a8 : F32) → Π (+a9 : F32) → Π (+a10 : F32) → Π (+a11 : F32) →
                        Π (+a12 : F32) → Π (+a13 : F32) → Π (+a14 : F32) → Π (+a15 : F32) → Vec16 :=
      λ (+a0 : F32) → λ (+a1 : F32) → λ (+a2 : F32) → λ (+a3 : F32) →
      λ (+a4 : F32) → λ (+a5 : F32) → λ (+a6 : F32) → λ (+a7 : F32) →
      λ (+a8 : F32) → λ (+a9 : F32) → λ (+a10 : F32) → λ (+a11 : F32) →
      λ (+a12 : F32) → λ (+a13 : F32) → λ (+a14 : F32) → λ (+a15 : F32) →
        match fle a0 a0 motive (λ _ → Vec16)
          | wtrue => vec16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
          | wfalse => vec16 a15 a14 a13 a12 a11 a10 a9 a8 a7 a6 a5 a4 a3 a2 a1 a0

    def checkLtFirst : run Π (+x : F32) → Π (+y : F32) → F32 :=
      λ (+x : F32) → λ (+y : F32) →
        match cmpSelfLt x y y y y y y y y y y y y y y y motive (λ _ → F32)
          | vec16 r0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => r0

    def checkLeFirst : run Π (+x : F32) → Π (+y : F32) → F32 :=
      λ (+x : F32) → λ (+y : F32) →
        match cmpSelfLe x y y y y y y y y y y y y y y y motive (λ _ → F32)
          | vec16 r0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => r0
    """

    {:ok, parsed} = Muro.Parser.parse(src)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(parsed))
    book = parsed |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, ir} = Muro.IR.elaborate(book, refuse_f32: false, scalar_aliases: :f32)

    one = 0x3F800000
    two = 0x40000000
    nan = 0x7FC00000

    assert {:ok, {:f32, ^two}} = Muro.IR.Eval.call(ir, "checkLtFirst", [{:f32, one}, {:f32, two}])
    assert {:ok, {:f32, ^one}} = Muro.IR.Eval.call(ir, "checkLeFirst", [{:f32, one}, {:f32, two}])
    assert {:ok, {:f32, ^two}} = Muro.IR.Eval.call(ir, "checkLtFirst", [{:f32, nan}, {:f32, two}])
    assert {:ok, {:f32, ^two}} = Muro.IR.Eval.call(ir, "checkLeFirst", [{:f32, nan}, {:f32, two}])

    dir = tmp_dir!("fop-16-live")
    assert {:ok, asm} = Muro.Emit.Asm.render(book, "fop16", cpu: :cortex_m4f, lowering: :alloc)
    File.write!(Path.join(dir, "fop16.s"), asm)
    File.write!(Path.join(dir, "link.ld"), qemu_linker_script())

    harness = """
    .syntax unified
    .arch armv7e-m
    .fpu fpv4-sp-d16
    .thumb

    .section .isr_vector, "a", %progbits
    .word _stack_top
    .word Reset_Handler + 1

    .text
    .align 1
    .global Reset_Handler
    .type Reset_Handler, %function
    .thumb_func
    Reset_Handler:
      ldr r0, =0xE000ED88
      ldr r1, [r0]
      orr r1, r1, #(0xF << 20)
      str r1, [r0]
      dsb
      isb

      ldr r0, =0x#{hex8(one)}
      vmov s0, r0
      ldr r0, =0x#{hex8(two)}
      vmov s1, r0
      bl checkLtFirst
      vmov r0, s0
      bl print_hex

      ldr r0, =0x#{hex8(one)}
      vmov s0, r0
      ldr r0, =0x#{hex8(two)}
      vmov s1, r0
      bl checkLeFirst
      vmov r0, s0
      bl print_hex

      ldr r0, =0x#{hex8(nan)}
      vmov s0, r0
      ldr r0, =0x#{hex8(two)}
      vmov s1, r0
      bl checkLtFirst
      vmov r0, s0
      bl print_hex

      ldr r0, =0x#{hex8(nan)}
      vmov s0, r0
      ldr r0, =0x#{hex8(two)}
      vmov s1, r0
      bl checkLeFirst
      vmov r0, s0
      bl print_hex

      movs r0, #0x18
      ldr r1, =0x20026
      bkpt #0xAB
    .Lhalt:
      b .Lhalt

    #{qemu_print_hex_asm()}
    """

    File.write!(Path.join(dir, "harness.s"), harness)
    assemble_vfp!(dir, "cortex-m4", "fop16.s")
    assemble_vfp!(dir, "cortex-m4", "harness.s")

    {ld_out, ld_st} =
      System.cmd(
        tool!("arm-none-eabi-ld"),
        ["-T", "link.ld", "--nmagic", "-o", "prog.elf", "harness.o", "fop16.o"],
        cd: dir,
        stderr_to_stdout: true
      )

    assert ld_st == 0, ld_out
    {qout, qst} = qemu_run!(dir, "mps2-an386")
    assert qst == 0, qout
    assert parse_hex_lines(qout) == [two, one, two, two]

    # 2) Direct AsmAlloc test: 16 live s0..s15, s_push == [], ntemp == 0,
    #    both duplicate fuses (reused without eviction) and forced VFP eviction (reserves emergency slots).
    fvars = MapSet.new(for i <- 0..15, do: :"f#{i}")
    binds = for i <- 0..15, do: {:bind, :"f#{i}", {:sreg, i}}

    keep_all =
      for i <- 0..15 do
        {:fop, [], [:"f#{i}"], [], [], 0,
         fn [], [s], [], [], [] -> ["  vcmp.f32 s#{s}, s#{s}"] end}
      end

    dup_ops =
      binds ++
        [
          {:fop, [], [:f0, :f0], [:g], [], 0,
           fn [], [sa, sb], [rd], [], [] ->
             ["  movs r#{rd}, #0", "  vcmp.f32 s#{sa}, s#{sb}", "  vmrs APSR_nzcv, FPSCR"]
           end}
        ] ++
        keep_all ++
        [{:ret, [{:g, 0}]}]

    assert {:ok, dup_body} =
             Muro.Emit.AsmAlloc.lower(%{
               name: "dup_fop",
               export: true,
               prefix: ".Ldup",
               ops: dup_ops,
               mems: [],
               out_bytes: 0,
               known: MapSet.new(),
               fvars: fvars
             })

    assert dup_body =~ "vcmp.f32 s0, s0"
    refute dup_body =~ "vmov.f32 "

    evict_ops =
      binds ++
        [
          {:fop, [:dead_f], [:f0], [:g], [], 0,
           fn [sd], [sa], [rd], [], [] ->
             ["  vneg.f32 s#{sd}, s#{sa}", "  movs r#{rd}, #1"]
           end}
        ] ++
        keep_all ++
        [{:ret, [{:g, 0}]}]

    assert {:ok, evict_body} =
             Muro.Emit.AsmAlloc.lower(%{
               name: "evict_fop",
               export: true,
               prefix: ".Lev",
               ops: evict_ops,
               mems: [],
               out_bytes: 0,
               known: MapSet.new(),
               fvars: MapSet.put(fvars, :dead_f)
             })

    unit_header = """
    .syntax unified
    .arch armv7e-m
    .cpu cortex-m4
    .fpu fpv4-sp-d16
    .eabi_attribute 28, 1
    .thumb
    """

    File.write!(Path.join(dir, "unit.s"), unit_header <> dup_body <> "\n" <> evict_body <> "\n")
    assemble_vfp!(dir, "cortex-m4", "unit.s")
  end

  test "F32 spec aliases (direct, chained, applied, and Opt) inside data work in C, Rust, and Cortex-M4F" do
    src = """
    def Sample : spec Type := F32
    def Sample2 : spec Type := Sample
    def Id : spec Π (A : Type) → Type := λ (A : Type) → A
    def A : spec Type := F32

    data HolderS : Type where
      holderS : Opt Sample → HolderS

    data HolderId : Type where
      holderId : Opt (Id F32) → HolderId

    data WrapS : Type where
      wrapS : Sample2 → WrapS

    data PolyBox (A : Type) : Type where
      polyBox : A → PolyBox A

    def mkHolderS : run Π (x : Sample) → HolderS :=
      λ (x : Sample) → holderS (wsome x)

    def mkHolderNone : run HolderS :=
      holderS wnone

    def useHolderS : run Π (h : HolderS) → Sample :=
      λ (h : HolderS) →
        match h motive (λ _ → Sample)
          | holderS opt =>
            match opt motive (λ _ → Sample)
              | wsome v => fadd v (f32 1.0)
              | wnone => f32 -0.0

    def roundHolderS : run Π (x : Sample) → Sample :=
      λ (x : Sample) → useHolderS (mkHolderS x)

    def roundHolderNone : run Sample :=
      useHolderS mkHolderNone

    def mkHolderId : run Π (x : Id F32) → HolderId :=
      λ (x : Id F32) → holderId (wsome x)

    def roundHolderId : run Π (x : Id F32) → Id F32 :=
      λ (x : Id F32) →
        match mkHolderId x motive (λ _ → F32)
          | holderId opt =>
            match opt motive (λ _ → F32)
              | wsome v => fmul v (f32 2.0)
              | wnone => f32 0.0

    def mkWrapS : run Π (x : Sample2) → WrapS :=
      λ (x : Sample2) → wrapS x

    def roundWrapS : run Π (x : Sample2) → Sample2 :=
      λ (x : Sample2) →
        match mkWrapS x motive (λ _ → Sample2)
          | wrapS v => fneg v

    def mkPolyNat : run Π (n : Nat) → PolyBox Nat :=
      λ (n : Nat) → polyBox n

    def roundPolyNat : run Π (n : Nat) → Nat :=
      λ (n : Nat) →
        match mkPolyNat n motive (λ _ → Nat)
          | polyBox v => suc v
    """

    {:ok, parsed} = Muro.Parser.parse(src)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(parsed))
    book = parsed |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, ir} = Muro.IR.elaborate(book, refuse_f32: false, scalar_aliases: :f32)

    x_bits = 0x3FC00000
    assert {:ok, {:f32, exp_some}} = Muro.IR.Eval.call(ir, "roundHolderS", [{:f32, x_bits}])
    assert {:ok, {:f32, exp_none}} = Muro.IR.Eval.call(ir, "roundHolderNone", [])
    assert {:ok, {:f32, exp_id}} = Muro.IR.Eval.call(ir, "roundHolderId", [{:f32, x_bits}])
    assert {:ok, {:f32, exp_wrap}} = Muro.IR.Eval.call(ir, "roundWrapS", [{:f32, x_bits}])
    assert {:ok, {:nat, 42}} = Muro.IR.Eval.call(ir, "roundPolyNat", [{:nat, 41}])

    expected = [exp_some, exp_none, exp_id, exp_wrap, 42]

    # 1) C: compile with -Werror and execute.
    dir = tmp_dir!("f32-spec-alias")
    assert {:ok, h, c, _} = Muro.Emit.C.prepare(book, "alias_f32")
    File.write!(Path.join(dir, "alias_f32.h"), h)
    File.write!(Path.join(dir, "alias_f32.c"), c)

    c_driver = """
    #include <stdio.h>
    #include <stdint.h>
    #include <string.h>
    #include "alias_f32.h"

    static float from_bits(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
    static uint32_t to_bits(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

    int main(void) {
      float x = from_bits(0x#{hex8(x_bits)}u);
      printf("%08x\\n", to_bits(roundHolderS(x)));
      printf("%08x\\n", to_bits(roundHolderNone()));
      printf("%08x\\n", to_bits(roundHolderId(x)));
      printf("%08x\\n", to_bits(roundWrapS(x)));
      printf("%08x\\n", (unsigned)roundPolyNat((muro__nat)41u));
      return 0;
    }
    """

    File.write!(Path.join(dir, "driver.c"), c_driver)

    {cout, cst} =
      System.cmd(
        cc_bin!(),
        [
          "-Wall",
          "-Wextra",
          "-Werror",
          "-std=c11",
          "-O2",
          "alias_f32.c",
          "driver.c",
          "-o",
          "c_bin"
        ],
        cd: dir,
        stderr_to_stdout: true
      )

    assert cst == 0, "C compile failed:\n#{cout}"
    {run_out, run_st} = System.cmd(Path.join(dir, "c_bin"), [], cd: dir, stderr_to_stdout: true)
    assert run_st == 0, run_out
    assert parse_hex_lines(run_out) == expected

    # 2) Rust: compile with -D warnings, rustfmt check, and execute (must not SIGABRT).
    assert {:ok, rs} = Muro.Emit.Rust.render(book, "alias_f32")
    assert rs =~ "Option<f32>"
    refute rs =~ "Option<muro__Erased>"
    assert_rustfmt_clean!(rs, "2021", "alias_f32")
    assert_rustfmt_clean!(rs, "2024", "alias_f32")
    File.write!(Path.join(dir, "alias_f32.rs"), rs)

    rs_main = """
    mod alias_f32;
    fn main() {
        let x = f32::from_bits(0x#{hex8(x_bits)}u32);
        println!("{:08x}", alias_f32::roundHolderS(x).to_bits());
        println!("{:08x}", alias_f32::roundHolderNone().to_bits());
        println!("{:08x}", alias_f32::roundHolderId(x).to_bits());
        println!("{:08x}", alias_f32::roundWrapS(x).to_bits());
        println!("{:08x}", alias_f32::roundPolyNat(41u64) as u32);
    }
    """

    File.write!(Path.join(dir, "main.rs"), rs_main)

    {rout, rst} =
      System.cmd(
        rustc_bin!(),
        [
          "--edition",
          "2021",
          "-O",
          "-F",
          "unsafe_code",
          "-D",
          "warnings",
          "main.rs",
          "-o",
          "rs_bin"
        ],
        cd: dir,
        stderr_to_stdout: true
      )

    assert rst == 0, "Rust compile failed:\n#{rout}"
    {rs_out, rs_st} = System.cmd(Path.join(dir, "rs_bin"), [], cd: dir, stderr_to_stdout: true)
    assert rs_st == 0, "Rust binary failed (status #{rs_st}):\n#{rs_out}"
    assert parse_hex_lines(rs_out) == expected

    # 3) Cortex-M4F: F32 spec aliases in data (Opt Sample, Opt (Id F32), Sample2) assemble and execute on QEMU.
    asm_src = """
    def Sample : spec Type := F32
    def Sample2 : spec Type := Sample
    def Id : spec Π (A : Type) → Type := λ (A : Type) → A

    data HolderS : Type where
      holderS : Opt Sample → HolderS

    data HolderId : Type where
      holderId : Opt (Id F32) → HolderId

    data WrapS : Type where
      wrapS : Sample2 → WrapS

    def mkHolderS : run Π (x : Sample) → HolderS :=
      λ (x : Sample) → holderS (wsome x)

    def roundHolderS : run Π (x : Sample) → Sample :=
      λ (x : Sample) →
        match mkHolderS x motive (λ _ → Sample)
          | holderS opt =>
            match opt motive (λ _ → Sample)
              | wsome v => fadd v (f32 1.0)
              | wnone => f32 -0.0

    def mkHolderId : run Π (x : Id F32) → HolderId :=
      λ (x : Id F32) → holderId (wsome x)

    def roundHolderId : run Π (x : Id F32) → Id F32 :=
      λ (x : Id F32) →
        match mkHolderId x motive (λ _ → F32)
          | holderId opt =>
            match opt motive (λ _ → F32)
              | wsome v => fmul v (f32 2.0)
              | wnone => f32 0.0

    def mkWrapS : run Π (x : Sample2) → WrapS :=
      λ (x : Sample2) → wrapS x

    def roundWrapS : run Π (x : Sample2) → Sample2 :=
      λ (x : Sample2) →
        match mkWrapS x motive (λ _ → Sample2)
          | wrapS v => fneg v
    """

    {:ok, asm_parsed} = Muro.Parser.parse(asm_src)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(asm_parsed))
    asm_book = asm_parsed |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    assert {:ok, asm} =
             Muro.Emit.Asm.render(asm_book, "alias_asm", cpu: :cortex_m4f, lowering: :alloc)

    File.write!(Path.join(dir, "alias_asm.s"), asm)
    File.write!(Path.join(dir, "link.ld"), qemu_linker_script())

    asm_harness = """
    .syntax unified
    .arch armv7e-m
    .fpu fpv4-sp-d16
    .thumb

    .section .isr_vector, "a", %progbits
    .word _stack_top
    .word Reset_Handler + 1

    .text
    .align 1
    .global Reset_Handler
    .type Reset_Handler, %function
    .thumb_func
    Reset_Handler:
      ldr r0, =0xE000ED88
      ldr r1, [r0]
      orr r1, r1, #(0xF << 20)
      str r1, [r0]
      dsb
      isb

      ldr r0, =0x#{hex8(x_bits)}
      vmov s0, r0
      bl roundHolderS
      vmov r0, s0
      bl print_hex

      ldr r0, =0x#{hex8(x_bits)}
      vmov s0, r0
      bl roundHolderId
      vmov r0, s0
      bl print_hex

      ldr r0, =0x#{hex8(x_bits)}
      vmov s0, r0
      bl roundWrapS
      vmov r0, s0
      bl print_hex

      movs r0, #0x18
      ldr r1, =0x20026
      bkpt #0xAB
    .Lhalt:
      b .Lhalt

    #{qemu_print_hex_asm()}
    """

    File.write!(Path.join(dir, "asm_harness.s"), asm_harness)
    assemble_vfp!(dir, "cortex-m4", "alias_asm.s")
    assemble_vfp!(dir, "cortex-m4", "asm_harness.s")

    {ld_out, ld_st} =
      System.cmd(
        tool!("arm-none-eabi-ld"),
        ["-T", "link.ld", "--nmagic", "-o", "prog.elf", "asm_harness.o", "alias_asm.o"],
        cd: dir,
        stderr_to_stdout: true
      )

    assert ld_st == 0, ld_out
    {qout, qst} = qemu_run!(dir, "mps2-an386")
    assert qst == 0, qout
    assert parse_hex_lines(qout) == [exp_some, exp_id, exp_wrap]
  end

  # -- expected bit patterns (from Muro.F32 and Muro.IR.Eval) -------------

  defp expected_full_results(ir) do
    # 1) f_neg on @edge_vals
    neg_ref =
      for a <- @edge_vals do
        b = Muro.F32.neg(a)
        assert {:ok, {:f32, ^b}} = Muro.IR.Eval.call(ir, "f_neg", [{:f32, a}])
        b
      end

    # 2) f_rsqrt on @rsqrt_vals
    rsqrt_ref =
      for a <- @rsqrt_vals do
        b = Muro.F32.rsqrt(a)
        assert {:ok, {:f32, ^b}} = Muro.IR.Eval.call(ir, "f_rsqrt", [{:f32, a}])
        b
      end

    # 3) All 8 binary ops on full 24x24 grid (checked against Muro.F32; spot-checked against IR.Eval)
    bin_ref =
      for a <- @edge_vals, b <- @edge_vals do
        [
          Muro.F32.add(a, b),
          Muro.F32.sub(a, b),
          Muro.F32.mul(a, b),
          Muro.F32.div(a, b),
          Muro.F32.min(a, b),
          Muro.F32.max(a, b),
          bool_u32(Muro.F32.lt(a, b)),
          bool_u32(Muro.F32.le(a, b))
        ]
      end
      |> List.flatten()

    # Cross-check IR.Eval against Muro.F32 on key boundary pairs.
    for a <- [0x00000000, 0x80000000, 0x00000001, 0x7F800000, 0xFF800000, 0x7FC00001, 0x7F800001],
        b <- [0x00000000, 0x80000000, 0x3F800000, 0x7F800000, 0xFFC00001] do
      for {name, ref} <- [
            {"f_add", Muro.F32.add(a, b)},
            {"f_sub", Muro.F32.sub(a, b)},
            {"f_mul", Muro.F32.mul(a, b)},
            {"f_div", Muro.F32.div(a, b)},
            {"f_min", Muro.F32.min(a, b)},
            {"f_max", Muro.F32.max(a, b)}
          ] do
        assert {:ok, {:f32, ^ref}} = Muro.IR.Eval.call(ir, name, [{:f32, a}, {:f32, b}])
      end

      lt_b = Muro.F32.lt(a, b)
      le_b = Muro.F32.le(a, b)
      assert {:ok, ^lt_b} = Muro.IR.Eval.call(ir, "f_lt", [{:f32, a}, {:f32, b}])
      assert {:ok, ^le_b} = Muro.IR.Eval.call(ir, "f_le", [{:f32, a}, {:f32, b}])
    end

    neg_ref ++ rsqrt_ref ++ bin_ref ++ expected_extra_results(ir)
  end

  defp expected_qemu_results(ir) do
    neg_ref = Enum.map(@edge_vals, &Muro.F32.neg/1)
    rsqrt_ref = Enum.map(@rsqrt_vals, &Muro.F32.rsqrt/1)

    bin_ref =
      for a <- @qemu_edge_vals, b <- @qemu_edge_vals do
        [
          Muro.F32.add(a, b),
          Muro.F32.sub(a, b),
          Muro.F32.mul(a, b),
          Muro.F32.div(a, b),
          Muro.F32.min(a, b),
          Muro.F32.max(a, b),
          bool_u32(Muro.F32.lt(a, b)),
          bool_u32(Muro.F32.le(a, b))
        ]
      end
      |> List.flatten()

    neg_ref ++ rsqrt_ref ++ bin_ref ++ expected_extra_results(ir)
  end

  defp expected_extra_results(ir) do
    # FMA contraction trap: (1 + 2^-23)*(1 + 2^-23) + (-(1 + 2^-22)) == +0.0 unfused,
    # whereas fused FMA would produce 2^-46 (0x28800000).
    {:ok, {:f32, fma_res}} =
      Muro.IR.Eval.call(ir, "fma_trap", [
        {:f32, 0x3F800001},
        {:f32, 0x3F800001},
        {:f32, 0xBF800002}
      ])

    assert fma_res == 0x00000000

    lits =
      for name <- ~w(lit_pzero lit_nzero lit_one_half lit_neg_tenth lit_pi) do
        {:ok, {:f32, bits}} = Muro.IR.Eval.call(ir, name, [])
        bits
      end

    # hold preserves payload NaN bit pattern unchanged.
    {:ok, {:f32, hold_res}} = Muro.IR.Eval.call(ir, "hold", [{:f32, 0xFFC00001}])
    assert hold_res == 0xFFC00001

    # biquad DSP step
    bq_args = [
      {:f32, 0x3E800000},
      {:f32, 0x3F000000},
      {:f32, 0x3E000000},
      {:f32, 0x3D800000},
      {:f32, 0xBF400000},
      {:f32, 0x3E800000},
      {:f32, 0x3DCCCCCD},
      {:f32, 0xBD4CCCCD}
    ]

    {:ok, {:f32, bq_res}} = Muro.IR.Eval.call(ir, "biquad", bq_args)

    # softClip on interior, positive saturation, negative saturation, and NaN
    clip_res =
      for {x, drv} <- [
            {0x3F000000, 0x3FC00000},
            {0x40000000, 0x40400000},
            {0xC0000000, 0x40400000},
            {0x7FC00001, 0x3F800000}
          ] do
        {:ok, {:f32, r}} = Muro.IR.Eval.call(ir, "softClip", [{:f32, x}, {:f32, drv}])
        r
      end

    # pan (HFA 2-float Stereo)
    {:ok, {:con, "Stereo", "stereo", [{:f32, pan_l}, {:f32, pan_r}]}} =
      Muro.IR.Eval.call(ir, "pan", [
        {:con, "Stereo", "stereo", [{:f32, 0x3F000000}, {:f32, 0xBF800000}]},
        {:f32, 0x3FC00000}
      ])

    # Opt F32
    {:ok, {:f32, opt_some}} = Muro.IR.Eval.call(ir, "optInc", [{:some, {:f32, 0x40200000}}])
    {:ok, {:f32, opt_none}} = Muro.IR.Eval.call(ir, "optInc", [:none])
    {:ok, {:some, {:f32, mk_opt_v}}} = Muro.IR.Eval.call(ir, "mkOpt", [{:f32, 0xBF000000}])
    {:ok, :none} = Muro.IR.Eval.call(ir, "noOpt", [])

    # 17-float-arg ABI (spilling past s15 onto stack)
    {:ok, {:f32, c17}} = Muro.IR.Eval.call(ir, "call17", [{:f32, 0x3F000000}])

    # Mixed GPR + VFP ABI
    {:ok, {:f32, mix_eq}} =
      Muro.IR.Eval.call(ir, "mixArgs", [
        {:word, :u32, 7},
        {:f32, 0x40400000},
        {:word, :u64, 0x1_0000_0007},
        {:f32, 0x3F000000}
      ])

    {:ok, {:f32, mix_ne}} =
      Muro.IR.Eval.call(ir, "mixArgs", [
        {:word, :u32, 7},
        {:f32, 0x40400000},
        {:word, :u64, 8},
        {:f32, 0x3F000000}
      ])

    # Callee-saved VFP registers across calls
    {:ok, {:f32, ck}} =
      Muro.IR.Eval.call(ir, "callKeep", [
        {:f32, 0x40200000},
        {:f32, 0x3FC00000},
        {:f32, 0xBF000000}
      ])

    [fma_res] ++
      lits ++
      [hold_res, bq_res] ++
      clip_res ++
      [pan_l, pan_r, opt_some, opt_none, 1, mk_opt_v, 0, c17, mix_eq, mix_ne, ck]
  end

  defp bool_u32(true), do: 1
  defp bool_u32(false), do: 0

  # -- C driver -----------------------------------------------------------

  defp c_driver_source do
    edges = Enum.map_join(@edge_vals, ", ", &"0x#{hex8(&1)}u")
    rsqrts = Enum.map_join(@rsqrt_vals, ", ", &"0x#{hex8(&1)}u")

    """
    #include <stdint.h>
    #include <stdio.h>
    #include <string.h>
    #include "dsp.h"

    static float fb(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
    static uint32_t tb(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
    static void p(uint32_t u) { printf("%08x\\n", u); }

    int main(void) {
      static const uint32_t edges[] = { #{edges} };
      static const uint32_t rsqrts[] = { #{rsqrts} };
      size_t ne = sizeof(edges) / sizeof(edges[0]);
      size_t nr = sizeof(rsqrts) / sizeof(rsqrts[0]);

      for (size_t i = 0; i < ne; i++) p(tb(fzu_neg(fb(edges[i]))));
      for (size_t i = 0; i < nr; i++) p(tb(fzu_rsqrt(fb(rsqrts[i]))));
      for (size_t i = 0; i < ne; i++) {
        for (size_t j = 0; j < ne; j++) {
          float a = fb(edges[i]);
          float b = fb(edges[j]);
          p(tb(fzu_add(a, b)));
          p(tb(fzu_sub(a, b)));
          p(tb(fzu_mul(a, b)));
          p(tb(fzu_div(a, b)));
          p(tb(fzu_min(a, b)));
          p(tb(fzu_max(a, b)));
          p((uint32_t)fzu_lt(a, b));
          p((uint32_t)fzu_le(a, b));
        }
      }

      p(tb(fmazutrap(fb(0x3f800001u), fb(0x3f800001u), fb(0xbf800002u))));
      p(tb(litzupzzero()));
      p(tb(litzunzzero()));
      p(tb(litzuonezuhalf()));
      p(tb(litzunegzutenth()));
      p(tb(litzupi()));
      p(tb(hold(fb(0xffc00001u))));
      p(tb(biquad(fb(0x3e800000u), fb(0x3f000000u), fb(0x3e000000u), fb(0x3d800000u),
                  fb(0xbf400000u), fb(0x3e800000u), fb(0x3dcccccd), fb(0xbd4ccccd))));
      p(tb(softClip(fb(0x3f000000u), fb(0x3fc00000u))));
      p(tb(softClip(fb(0x40000000u), fb(0x40400000u))));
      p(tb(softClip(fb(0xc0000000u), fb(0x40400000u))));
      p(tb(softClip(fb(0x7fc00001u), fb(0x3f800000u))));

      p(tb(panL(fb(0x3f000000u), fb(0xbf800000u), fb(0x3fc00000u))));
      p(tb(panR(fb(0x3f000000u), fb(0xbf800000u), fb(0x3fc00000u))));

      muro__opt_f32 o1 = { 1, fb(0x40200000u) };
      muro__opt_f32 o0 = { 0, 0.0f };
      p(tb(optInc(o1)));
      p(tb(optInc(o0)));
      muro__opt_f32 m1 = mkOpt(fb(0xbf000000u));
      p((uint32_t)m1.tag);
      p(tb(m1.val));
      muro__opt_f32 m0 = noOpt();
      p((uint32_t)m0.tag);

      p(tb(call17(fb(0x3f000000u))));
      p(tb(mixArgs(7u, fb(0x40400000u), 0x100000007ULL, fb(0x3f000000u))));
      p(tb(mixArgs(7u, fb(0x40400000u), 8ULL, fb(0x3f000000u))));
      p(tb(callKeep(fb(0x40200000u), fb(0x3fc00000u), fb(0xbf000000u))));
      return 0;
    }
    """
    |> String.replace("fzu_", "fzu")
    |> String.replace("fmazu_", "fmazu")
    |> String.replace("litzu_", "litzu")
    |> String.replace("onezu_", "onezu")
    |> String.replace("negzu_", "negzu")
  end

  # -- Rust driver --------------------------------------------------------

  defp rust_driver_source do
    edges = Enum.map_join(@edge_vals, ", ", &"0x#{hex8(&1)}u32")
    rsqrts = Enum.map_join(@rsqrt_vals, ", ", &"0x#{hex8(&1)}u32")

    """
    #[path = "dsp.rs"]
    mod dsp;
    #[path = "muro_rt.rs"]
    pub mod muro_rt;
    #[path = "dsp_rt.rs"]
    mod dsp_rt;

    fn run_all() {
        let edges: [u32; #{length(@edge_vals)}] = [#{edges}];
        let rsqrts: [u32; #{length(@rsqrt_vals)}] = [#{rsqrts}];

        for &a in &edges {
            let r1 = dsp::fzuneg(f32::from_bits(a)).to_bits();
            let r2 = dsp_rt::fzuneg(f32::from_bits(a)).to_bits();
            assert_eq!(r1, r2);
            println!("{:08x}", r1);
        }
        for &a in &rsqrts {
            let r1 = dsp::fzursqrt(f32::from_bits(a)).to_bits();
            let r2 = dsp_rt::fzursqrt(f32::from_bits(a)).to_bits();
            assert_eq!(r1, r2);
            println!("{:08x}", r1);
        }
        for &ab in &edges {
            for &bb in &edges {
                let a = f32::from_bits(ab);
                let b = f32::from_bits(bb);
                println!("{:08x}", dsp::fzuadd(a, b).to_bits());
                println!("{:08x}", dsp::fzusub(a, b).to_bits());
                println!("{:08x}", dsp::fzumul(a, b).to_bits());
                println!("{:08x}", dsp::fzudiv(a, b).to_bits());
                println!("{:08x}", dsp::fzumin(a, b).to_bits());
                println!("{:08x}", dsp::fzumax(a, b).to_bits());
                println!("{:08x}", if dsp::fzult(a, b) { 1u32 } else { 0u32 });
                println!("{:08x}", if dsp::fzule(a, b) { 1u32 } else { 0u32 });
            }
        }

        println!("{:08x}", dsp::fmazutrap(f32::from_bits(0x3f800001), f32::from_bits(0x3f800001), f32::from_bits(0xbf800002)).to_bits());
        println!("{:08x}", dsp::litzupzzero().to_bits());
        println!("{:08x}", dsp::litzunzzero().to_bits());
        println!("{:08x}", dsp::litzuonezuhalf().to_bits());
        println!("{:08x}", dsp::litzunegzutenth().to_bits());
        println!("{:08x}", dsp::litzupi().to_bits());
        println!("{:08x}", dsp::hold(f32::from_bits(0xffc00001)).to_bits());
        println!("{:08x}", dsp::biquad(
            f32::from_bits(0x3e800000), f32::from_bits(0x3f000000),
            f32::from_bits(0x3e000000), f32::from_bits(0x3d800000),
            f32::from_bits(0xbf400000), f32::from_bits(0x3e800000),
            f32::from_bits(0x3dcccccd), f32::from_bits(0xbd4ccccd)
        ).to_bits());
        println!("{:08x}", dsp::softClip(f32::from_bits(0x3f000000), f32::from_bits(0x3fc00000)).to_bits());
        println!("{:08x}", dsp::softClip(f32::from_bits(0x40000000), f32::from_bits(0x40400000)).to_bits());
        println!("{:08x}", dsp::softClip(f32::from_bits(0xc0000000), f32::from_bits(0x40400000)).to_bits());
        println!("{:08x}", dsp::softClip(f32::from_bits(0x7fc00001), f32::from_bits(0x3f800000)).to_bits());

        println!("{:08x}", dsp::panL(f32::from_bits(0x3f000000), f32::from_bits(0xbf800000), f32::from_bits(0x3fc00000)).to_bits());
        println!("{:08x}", dsp::panR(f32::from_bits(0x3f000000), f32::from_bits(0xbf800000), f32::from_bits(0x3fc00000)).to_bits());

        println!("{:08x}", dsp::optInc(Some(f32::from_bits(0x40200000))).to_bits());
        println!("{:08x}", dsp::optInc(None).to_bits());
        match dsp::mkOpt(f32::from_bits(0xbf000000)) {
            Some(v) => {
                println!("{:08x}", 1u32);
                println!("{:08x}", v.to_bits());
            }
            None => panic!("expected Some"),
        }
        assert!(dsp::noOpt().is_none());
        println!("{:08x}", 0u32);

        println!("{:08x}", dsp::call17(f32::from_bits(0x3f000000)).to_bits());
        println!("{:08x}", dsp::mixArgs(7, f32::from_bits(0x40400000), 0x1_0000_0007, f32::from_bits(0x3f000000)).to_bits());
        println!("{:08x}", dsp::mixArgs(7, f32::from_bits(0x40400000), 8, f32::from_bits(0x3f000000)).to_bits());
        println!("{:08x}", dsp::callKeep(f32::from_bits(0x40200000), f32::from_bits(0x3fc00000), f32::from_bits(0xbf000000)).to_bits());
    }

    fn main() {
        run_all();
    }
    """
  end

  # -- Cortex-M4F / M7 QEMU harness ---------------------------------------

  defp qemu_linker_script do
    """
    MEMORY {
      FLASH (rx)  : ORIGIN = 0x00000000, LENGTH = 256K
      RAM   (rwx) : ORIGIN = 0x20000000, LENGTH = 64K
    }
    _stack_top = ORIGIN(RAM) + LENGTH(RAM);
    SECTIONS {
      .isr_vector : { KEEP(*(.isr_vector)) } > FLASH
      .text : { *(.text*) } > FLASH
      .rodata : { *(.rodata*) } > FLASH
      .bss : { *(.bss*) *(COMMON) } > RAM
    }
    """
  end

  defp qemu_harness_source do
    edges_words = Enum.map_join(@edge_vals, "\n", &"  .word 0x#{hex8(&1)}")
    rsqrt_words = Enum.map_join(@rsqrt_vals, "\n", &"  .word 0x#{hex8(&1)}")
    qedges_words = Enum.map_join(@qemu_edge_vals, "\n", &"  .word 0x#{hex8(&1)}")

    """
    .syntax unified
    .arch armv7e-m
    .fpu fpv4-sp-d16
    .thumb

    .section .isr_vector, "a", %progbits
    .word _stack_top
    .word Reset_Handler + 1

    .text
    .align 1
    .global Reset_Handler
    .type Reset_Handler, %function
    .thumb_func
    Reset_Handler:
      @ Enable VFP CP10 and CP11 full access in CPACR (0xE000ED88)
      ldr r0, =0xE000ED88
      ldr r1, [r0]
      orr r1, r1, #(0xF << 20)
      str r1, [r0]
      dsb
      isb

      @ 1) f_neg on @edge_vals
      ldr r4, =tbl_edges
      movs r5, ##{length(@edge_vals)}
    .Lneg_loop:
      ldr r0, [r4], #4
      vmov s0, r0
      bl f_neg
      vmov r0, s0
      bl print_hex
      subs r5, r5, #1
      bne .Lneg_loop

      @ 2) f_rsqrt on @rsqrt_vals
      ldr r4, =tbl_rsqrts
      movs r5, ##{length(@rsqrt_vals)}
    .Lrsq_loop:
      ldr r0, [r4], #4
      vmov s0, r0
      bl f_rsqrt
      vmov r0, s0
      bl print_hex
      subs r5, r5, #1
      bne .Lrsq_loop

      @ 3) 8 binary ops on 14x14 @qemu_edge_vals grid
      ldr r4, =tbl_qedges
      movs r5, ##{length(@qemu_edge_vals)}
    .Lbin_outer:
      ldr r8, [r4], #4
      ldr r6, =tbl_qedges
      movs r7, ##{length(@qemu_edge_vals)}
    .Lbin_inner:
      ldr r9, [r6], #4

      vmov s0, r8
      vmov s1, r9
      bl f_add
      vmov r0, s0
      bl print_hex

      vmov s0, r8
      vmov s1, r9
      bl f_sub
      vmov r0, s0
      bl print_hex

      vmov s0, r8
      vmov s1, r9
      bl f_mul
      vmov r0, s0
      bl print_hex

      vmov s0, r8
      vmov s1, r9
      bl f_div
      vmov r0, s0
      bl print_hex

      vmov s0, r8
      vmov s1, r9
      bl f_min
      vmov r0, s0
      bl print_hex

      vmov s0, r8
      vmov s1, r9
      bl f_max
      vmov r0, s0
      bl print_hex

      vmov s0, r8
      vmov s1, r9
      bl f_lt
      bl print_hex

      vmov s0, r8
      vmov s1, r9
      bl f_le
      bl print_hex

      subs r7, r7, #1
      bne .Lbin_inner
      subs r5, r5, #1
      bne .Lbin_outer

      @ 4) fma_trap
      ldr r0, =0x3F800001
      vmov s0, r0
      vmov s1, r0
      ldr r0, =0xBF800002
      vmov s2, r0
      bl fma_trap
      vmov r0, s0
      bl print_hex

      @ 5) literals
      bl lit_pzero
      vmov r0, s0
      bl print_hex
      bl lit_nzero
      vmov r0, s0
      bl print_hex
      bl lit_one_half
      vmov r0, s0
      bl print_hex
      bl lit_neg_tenth
      vmov r0, s0
      bl print_hex
      bl lit_pi
      vmov r0, s0
      bl print_hex

      @ 6) hold preserves payload NaN
      ldr r0, =0xFFC00001
      vmov s0, r0
      bl hold
      vmov r0, s0
      bl print_hex

      @ 7) biquad
      ldr r0, =0x3E800000
      vmov s0, r0
      ldr r0, =0x3F000000
      vmov s1, r0
      ldr r0, =0x3E000000
      vmov s2, r0
      ldr r0, =0x3D800000
      vmov s3, r0
      ldr r0, =0xBF400000
      vmov s4, r0
      ldr r0, =0x3E800000
      vmov s5, r0
      ldr r0, =0x3DCCCCCD
      vmov s6, r0
      ldr r0, =0xBD4CCCCD
      vmov s7, r0
      bl biquad
      vmov r0, s0
      bl print_hex

      @ 8) softClip x4
      ldr r0, =0x3F000000
      vmov s0, r0
      ldr r0, =0x3FC00000
      vmov s1, r0
      bl softClip
      vmov r0, s0
      bl print_hex

      ldr r0, =0x40000000
      vmov s0, r0
      ldr r0, =0x40400000
      vmov s1, r0
      bl softClip
      vmov r0, s0
      bl print_hex

      ldr r0, =0xC0000000
      vmov s0, r0
      ldr r0, =0x40400000
      vmov s1, r0
      bl softClip
      vmov r0, s0
      bl print_hex

      ldr r0, =0x7FC00001
      vmov s0, r0
      ldr r0, =0x3F800000
      vmov s1, r0
      bl softClip
      vmov r0, s0
      bl print_hex

      @ 9) pan (HFA Stereo in s0, s1; gain in s2; returns Stereo in s0, s1)
      ldr r0, =0x3F000000
      vmov s0, r0
      ldr r0, =0xBF800000
      vmov s1, r0
      ldr r0, =0x3FC00000
      vmov s2, r0
      bl pan
      vmov r4, s0
      vmov r5, s1
      mov r0, r4
      bl print_hex
      mov r0, r5
      bl print_hex

      @ 10) Opt F32 (tag in r0, payload bits in r1)
      movs r0, #1
      ldr r1, =0x40200000
      bl optInc
      vmov r0, s0
      bl print_hex

      movs r0, #0
      movs r1, #0
      bl optInc
      vmov r0, s0
      bl print_hex

      ldr r0, =0xBF000000
      vmov s0, r0
      bl mkOpt
      mov r4, r0
      mov r5, r1
      mov r0, r4
      bl print_hex
      mov r0, r5
      bl print_hex

      bl noOpt
      bl print_hex

      @ 11) call17 (calls 17-float-arg sum17)
      ldr r0, =0x3F000000
      vmov s0, r0
      bl call17
      vmov r0, s0
      bl print_hex

      @ 12) mixArgs (tag=r0, a=s0, k=r2:r3 [8-byte aligned], b=s1)
      movs r0, #7
      movs r2, #7
      movs r3, #1
      ldr r1, =0x40400000
      vmov s0, r1
      ldr r1, =0x3F000000
      vmov s1, r1
      bl mixArgs
      vmov r0, s0
      bl print_hex

      movs r0, #7
      movs r2, #8
      movs r3, #0
      ldr r1, =0x40400000
      vmov s0, r1
      ldr r1, =0x3F000000
      vmov s1, r1
      bl mixArgs
      vmov r0, s0
      bl print_hex

      @ 13) callKeep (callee-saved VFP registers across calls)
      ldr r0, =0x40200000
      vmov s0, r0
      ldr r0, =0x3FC00000
      vmov s1, r0
      ldr r0, =0xBF000000
      vmov s2, r0
      bl callKeep
      vmov r0, s0
      bl print_hex

      @ Semihosting SYS_EXIT (0x18, ADP_Stopped_ApplicationExit = 0x20026)
      movs r0, #0x18
      ldr r1, =0x20026
      bkpt #0xAB
    .Lhalt:
      b .Lhalt

    @ Print r0 as 8 lowercase hex digits + newline via semihosting SYS_WRITE0.
    .align 1
    .type print_hex, %function
    .thumb_func
    print_hex:
      push {r4, r5, lr}
      ldr r4, =hex_buf
      movs r5, #8
    .Lph_loop:
      lsrs r1, r0, #28
      cmp r1, #10
      bcc .Lph_dig
      adds r1, r1, #('a' - 10)
      b .Lph_str
    .Lph_dig:
      adds r1, r1, #'0'
    .Lph_str:
      strb r1, [r4], #1
      lsls r0, r0, #4
      subs r5, r5, #1
      bne .Lph_loop
      movs r1, #10
      strb r1, [r4], #1
      movs r1, #0
      strb r1, [r4]
      movs r0, #4
      ldr r1, =hex_buf
      bkpt #0xAB
      pop {r4, r5, pc}

    .section .rodata
    .align 2
    tbl_edges:
    #{edges_words}
    tbl_rsqrts:
    #{rsqrt_words}
    tbl_qedges:
    #{qedges_words}

    .bss
    .align 2
    hex_buf:
      .space 16
    """
  end

  defp qemu_print_hex_asm do
    """
    .align 1
    .type print_hex, %function
    .thumb_func
    print_hex:
      push {r4, r5, lr}
      ldr r4, =hex_buf
      movs r5, #8
    .Lph_loop:
      lsrs r1, r0, #28
      cmp r1, #10
      bcc .Lph_dig
      adds r1, r1, #('a' - 10)
      b .Lph_str
    .Lph_dig:
      adds r1, r1, #'0'
    .Lph_str:
      strb r1, [r4], #1
      lsls r0, r0, #4
      subs r5, r5, #1
      bne .Lph_loop
      movs r1, #10
      strb r1, [r4], #1
      movs r1, #0
      strb r1, [r4]
      movs r0, #4
      ldr r1, =hex_buf
      bkpt #0xAB
      pop {r4, r5, pc}

    .bss
    .align 2
    hex_buf:
      .space 16
    """
  end

  defp qemu_single_call_harness(fn_name, a_bits, b_bits) do
    """
    .syntax unified
    .arch armv7e-m
    .fpu fpv4-sp-d16
    .thumb

    .section .isr_vector, "a", %progbits
    .word _stack_top
    .word Reset_Handler + 1

    .text
    .align 1
    .global Reset_Handler
    .type Reset_Handler, %function
    .thumb_func
    Reset_Handler:
      ldr r0, =0xE000ED88
      ldr r1, [r0]
      orr r1, r1, #(0xF << 20)
      str r1, [r0]
      dsb
      isb

      ldr r0, =0x#{hex8(a_bits)}
      vmov s0, r0
      ldr r0, =0x#{hex8(b_bits)}
      vmov s1, r0
      bl #{fn_name}
      vmov r0, s0
      bl print_hex

      movs r0, #0x18
      ldr r1, =0x20026
      bkpt #0xAB
    .Lhalt:
      b .Lhalt

    .align 1
    .type print_hex, %function
    .thumb_func
    print_hex:
      push {r4, r5, lr}
      ldr r4, =hex_buf
      movs r5, #8
    .Lph_loop:
      lsrs r1, r0, #28
      cmp r1, #10
      bcc .Lph_dig
      adds r1, r1, #('a' - 10)
      b .Lph_str
    .Lph_dig:
      adds r1, r1, #'0'
    .Lph_str:
      strb r1, [r4], #1
      lsls r0, r0, #4
      subs r5, r5, #1
      bne .Lph_loop
      movs r1, #10
      strb r1, [r4], #1
      movs r1, #0
      strb r1, [r4]
      movs r0, #4
      ldr r1, =hex_buf
      bkpt #0xAB
      pop {r4, r5, pc}

    .bss
    .align 2
    hex_buf:
      .space 16
    """
  end

  # -- helpers ------------------------------------------------------------

  defp hex8(n), do: n |> band(0xFFFFFFFF) |> Integer.to_string(16) |> String.pad_leading(8, "0")

  defp parse_hex_lines(text) do
    text
    |> String.split("\n", trim: true)
    |> Enum.map(fn line ->
      line |> String.trim() |> String.to_integer(16)
    end)
  end

  defp assemble_vfp!(dir, as_cpu, src) do
    obj = Path.basename(src, ".s") <> ".o"

    {out, st} =
      System.cmd(
        tool!("arm-none-eabi-as"),
        ["-mcpu=#{as_cpu}", "-mfpu=fpv4-sp-d16", "-mfloat-abi=hard", "-mthumb", "-o", obj, src],
        cd: dir,
        stderr_to_stdout: true
      )

    assert st == 0, "assemble #{src} (#{as_cpu}) failed:\n#{out}"
    assert out == "", "assembler warnings on #{src}:\n#{out}"
    obj
  end

  defp qemu_run!(dir, machine) do
    port =
      Port.open({:spawn_executable, tool!("qemu-system-arm")}, [
        :binary,
        :exit_status,
        :stderr_to_stdout,
        {:cd, dir},
        {:args,
         [
           "-M",
           machine,
           "-nographic",
           "-monitor",
           "none",
           "-semihosting-config",
           "enable=on,target=native",
           "-kernel",
           "prog.elf"
         ]}
      ])

    collect_port(port, "")
  end

  defp collect_port(port, acc) do
    receive do
      {^port, {:data, data}} ->
        collect_port(port, acc <> data)

      {^port, {:exit_status, status}} ->
        {acc, status}
    after
      20_000 ->
        case Port.info(port, :os_pid) do
          {:os_pid, pid} -> System.cmd("kill", ["-9", Integer.to_string(pid)])
          _ -> :ok
        end

        Port.close(port)
        flunk("qemu hung\n#{acc}")
    end
  end

  defp cc_bin! do
    System.find_executable("cc") ||
      System.find_executable("gcc") ||
      System.find_executable("clang") ||
      flunk("no C compiler found")
  end

  defp maybe_compiler(name, flags) do
    case System.find_executable(name) do
      nil -> nil
      bin -> {name, bin, flags}
    end
  end

  defp maybe_gcc_fma do
    with bin when is_binary(bin) <- System.find_executable("gcc"),
         arch <- to_string(:erlang.system_info(:system_architecture)),
         true <- String.contains?(arch, "x86_64") do
      # Without -std=c11, GCC enables -ffp-contract=fast by default; -mfma enables
      # hardware FMA instructions. The emitted pragma must still suppress contraction.
      {"gcc-fma", bin, ["-O2", "-mfma", "-Wall", "-Wextra", "-Werror"]}
    else
      _ -> nil
    end
  end

  defp rustc_bin! do
    System.find_executable("rustc") ||
      Path.join(System.user_home!(), ".cargo/bin/rustc")
      |> then(fn p -> if File.regular?(p), do: p, else: flunk("rustc not found") end)
  end

  defp rustfmt_bin! do
    System.find_executable("rustfmt") ||
      Path.join(System.user_home!(), ".cargo/bin/rustfmt")
      |> then(fn p -> if File.regular?(p), do: p, else: flunk("rustfmt not found") end)
  end

  defp assert_rustfmt_clean!(src, edition, label) do
    tmp = Path.join(System.tmp_dir!(), "muro_f32_rfmt_#{System.unique_integer([:positive])}.rs")
    File.write!(tmp, src)

    try do
      {formatted, code} =
        System.cmd(
          "sh",
          ["-c", ~s|"$1" --edition "$2" < "$3"|, "--", rustfmt_bin!(), edition, tmp],
          stderr_to_stdout: true
        )

      assert code == 0, "rustfmt (#{edition}) failed on #{label}:\n#{formatted}"
      assert formatted == src, "rustfmt (#{edition}) changed #{label}"
    after
      File.rm(tmp)
    end
  end

  defp tool!(name) do
    path =
      System.find_executable(name) ||
        Enum.find_value(["/opt/homebrew/bin", "/usr/local/bin"], fn dir ->
          candidate = Path.join(dir, name)
          if File.regular?(candidate), do: candidate
        end)

    path || flunk("#{name} not found")
  end

  defp tmp_dir!(tag) do
    dir =
      Path.join(System.tmp_dir!(), "muro_scalar_f32_#{tag}_#{System.unique_integer([:positive])}")

    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf(dir) end)
    dir
  end
end
