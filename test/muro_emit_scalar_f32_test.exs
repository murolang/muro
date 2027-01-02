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
    {:ok, ir} = Muro.IR.elaborate(book, refuse_f32: false)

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
    {:ok, ir} = Muro.IR.elaborate(book, refuse_f32: false)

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
    {:ok, ir} = Muro.IR.elaborate(book, refuse_f32: false)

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
    {:ok, ir} = Muro.IR.elaborate(book, refuse_f32: false)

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

  test "shadowed data parameter inside applied lambda and spec-function field types works in C, Rust, and Cortex-M4F" do
    # 1) Book with an unrelated F32 run (idF) plus shadowed data parameter A inside
    #    applied lambda / spec-function fields, alias chains, beta of an alias, and
    #    capture-avoiding top-level spec reference.
    with_f32_src = """
    def A : spec Type := F32
    def S1 : spec Type := A
    def S2 : spec Type := S1
    def Id : spec Π (X : Type) → Type := λ (X : Type) → X
    def ConstA : spec Π (X : Type) → Type := λ (X : Type) → A
    def Apply : spec Π (F : Π (X : Type) → Type) → Π (T : Type) → Type :=
      λ (F : Π (X : Type) → Type) → λ (T : Type) → F T

    def idF : run Π (x : F32) → F32 := λ (x : F32) → x

    data ShadowLam (A : Type) : Type where
      mkShadowLam : (λ (X : Type) → X) A → ShadowLam A

    data ShadowId (A : Type) : Type where
      mkShadowId : Id A → ShadowId A

    data ShadowHO (A : Type) : Type where
      mkShadowHO : Apply (λ (Z : Type) → Z) A → ShadowHO A

    data CaptureTop (A : Type) : Type where
      mkCaptureTop : ConstA A → CaptureTop A

    data BetaAlias : Type where
      mkBetaAlias : (λ (X : Type) → X) S2 → BetaAlias

    def wrapShadowLam : run Π (n : Nat) → ShadowLam Nat :=
      λ (n : Nat) → mkShadowLam n

    def testShadowLam : run Π (n : Nat) → Nat :=
      λ (n : Nat) →
        match wrapShadowLam n motive (λ _ → Nat)
          | mkShadowLam v => suc v

    def wrapShadowLamF32 : run Π (x : F32) → ShadowLam F32 :=
      λ (x : F32) → mkShadowLam x

    def testShadowLamF32 : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match wrapShadowLamF32 x motive (λ _ → F32)
          | mkShadowLam v => fadd v (f32 2.0)

    def wrapShadowId : run Π (n : Nat) → ShadowId Nat :=
      λ (n : Nat) → mkShadowId n

    def testShadowId : run Π (n : Nat) → Nat :=
      λ (n : Nat) →
        match wrapShadowId n motive (λ _ → Nat)
          | mkShadowId v => suc v

    def wrapShadowHO : run Π (n : Nat) → ShadowHO Nat :=
      λ (n : Nat) → mkShadowHO n

    def testShadowHO : run Π (n : Nat) → Nat :=
      λ (n : Nat) →
        match wrapShadowHO n motive (λ _ → Nat)
          | mkShadowHO v => suc v

    def wrapCaptureTop : run Π (x : F32) → CaptureTop Nat :=
      λ (x : F32) → mkCaptureTop x

    def testCaptureTop : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match wrapCaptureTop x motive (λ _ → F32)
          | mkCaptureTop v => fadd v (f32 1.0)

    def wrapBetaAlias : run Π (x : F32) → BetaAlias :=
      λ (x : F32) → mkBetaAlias x

    def testBetaAlias : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match wrapBetaAlias x motive (λ _ → F32)
          | mkBetaAlias v => fmul v (f32 3.0)
    """

    # 2) Same shadowed parameter book WITHOUT any unrelated F32 run.
    no_f32_src = """
    def A : spec Type := F32

    data ShadowOnly (A : Type) : Type where
      mkShadowOnly : (λ (X : Type) → X) A → ShadowOnly A

    def wrapShadowOnly : run Π (n : Nat) → ShadowOnly Nat :=
      λ (n : Nat) → mkShadowOnly n

    def testShadowOnly : run Π (n : Nat) → Nat :=
      λ (n : Nat) →
        match wrapShadowOnly n motive (λ _ → Nat)
          | mkShadowOnly v => suc v
    """

    {:ok, p1} = Muro.Parser.parse(with_f32_src)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(p1))
    book1 = p1 |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, ir1} = Muro.IR.elaborate(book1, refuse_f32: false)

    {:ok, p2} = Muro.Parser.parse(no_f32_src)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(p2))
    book2 = p2 |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, ir2} = Muro.IR.elaborate(book2, refuse_f32: false)

    x_bits = 0x3FC00000
    wide_in = 0x123456789ABCDEF0
    wide_out = 0x123456789ABCDEF1

    assert {:ok, {:nat, 42}} = Muro.IR.Eval.call(ir1, "testShadowLam", [{:nat, 41}])
    assert {:ok, {:nat, ^wide_out}} = Muro.IR.Eval.call(ir1, "testShadowLam", [{:nat, wide_in}])
    assert {:ok, {:f32, exp_shf}} = Muro.IR.Eval.call(ir1, "testShadowLamF32", [{:f32, x_bits}])
    assert {:ok, {:nat, 42}} = Muro.IR.Eval.call(ir1, "testShadowId", [{:nat, 41}])
    assert {:ok, {:nat, 42}} = Muro.IR.Eval.call(ir1, "testShadowHO", [{:nat, 41}])
    assert {:ok, {:f32, exp_cap}} = Muro.IR.Eval.call(ir1, "testCaptureTop", [{:f32, x_bits}])
    assert {:ok, {:f32, exp_beta}} = Muro.IR.Eval.call(ir1, "testBetaAlias", [{:f32, x_bits}])
    assert {:ok, {:nat, 42}} = Muro.IR.Eval.call(ir2, "testShadowOnly", [{:nat, 41}])
    assert {:ok, {:nat, ^wide_out}} = Muro.IR.Eval.call(ir2, "testShadowOnly", [{:nat, wide_in}])

    # Direct C.field_ctype sanity checks: top-level spec function (Id F32), beta of alias,
    # and shadowed data parameter A inside an applied lambda.
    assert Muro.Emit.C.field_ctype({:app, {:var, "Id"}, :f32ty}, book1, "") == "float "

    assert Muro.Emit.C.field_ctype(
             {:app, {:lam, :reuse, :typ, "X", {:var, "X"}}, {:var, "S2"}},
             book1,
             ""
           ) == "float "

    assert Muro.Emit.C.field_ctype(
             {:app, {:lam, :reuse, :typ, "X", {:var, "X"}}, {:var, "A"}},
             book1,
             "",
             %{"A" => :opaque}
           ) == "muro__slot "

    dir = tmp_dir!("f32-shadow-param")
    assert {:ok, h1, c1, _} = Muro.Emit.C.prepare(book1, "shadow1")
    assert {:ok, h2, c2, _} = Muro.Emit.C.prepare(book2, "shadow2")

    # Shadowed fields must be muro__slot, never float; book2 must not emit F32 helpers.
    assert h1 =~ "struct ShadowLam"
    refute h2 =~ "float "
    refute c2 =~ "muro__f32_from_bits"

    File.write!(Path.join(dir, "shadow1.h"), h1)
    File.write!(Path.join(dir, "shadow1.c"), c1)
    File.write!(Path.join(dir, "shadow2.h"), h2)
    File.write!(Path.join(dir, "shadow2.c"), c2)

    c_driver = """
    #include <inttypes.h>
    #include <stdint.h>
    #include <stdio.h>
    #include <string.h>
    #include "shadow1.h"
    #include "shadow2.h"

    static float fb(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
    static uint32_t tb(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

    int main(void) {
      float x = fb(0x#{hex8(x_bits)}u);
      printf("%016" PRIx64 "\\n", (uint64_t)testShadowLam((muro__nat)41ULL));
      printf("%016" PRIx64 "\\n", (uint64_t)testShadowLam((muro__nat)0x123456789abcdef0ULL));
      printf("%016" PRIx64 "\\n", (uint64_t)tb(testShadowLamF32(x)));
      printf("%016" PRIx64 "\\n", (uint64_t)testShadowId((muro__nat)41ULL));
      printf("%016" PRIx64 "\\n", (uint64_t)testShadowHO((muro__nat)41ULL));
      printf("%016" PRIx64 "\\n", (uint64_t)tb(testCaptureTop(x)));
      printf("%016" PRIx64 "\\n", (uint64_t)tb(testBetaAlias(x)));
      printf("%016" PRIx64 "\\n", (uint64_t)testShadowOnly((muro__nat)41ULL));
      printf("%016" PRIx64 "\\n", (uint64_t)testShadowOnly((muro__nat)0x123456789abcdef0ULL));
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
          "shadow1.c",
          "shadow2.c",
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

    expected64 = [42, wide_out, exp_shf, 42, 42, exp_cap, exp_beta, 42, wide_out]
    assert parse_hex_lines(run_out) == expected64

    # Rust: compile with -D warnings, check rustfmt, and execute both books.
    assert {:ok, rs1} = Muro.Emit.Rust.render(book1, "shadow1")
    assert {:ok, rs2} = Muro.Emit.Rust.render(book2, "shadow2")
    assert_rustfmt_clean!(rs1, "2021", "shadow1")
    assert_rustfmt_clean!(rs2, "2021", "shadow2")
    File.write!(Path.join(dir, "shadow1.rs"), rs1)
    File.write!(Path.join(dir, "shadow2.rs"), rs2)

    rs_main = """
    mod shadow1;
    mod shadow2;
    fn main() {
        let x = f32::from_bits(0x#{hex8(x_bits)}u32);
        println!("{:016x}", shadow1::testShadowLam(41u64));
        println!("{:016x}", shadow1::testShadowLam(0x1234_5678_9abc_def0u64));
        println!("{:016x}", shadow1::testShadowLamF32(x).to_bits() as u64);
        println!("{:016x}", shadow1::testShadowId(41u64));
        println!("{:016x}", shadow1::testShadowHO(41u64));
        println!("{:016x}", shadow1::testCaptureTop(x).to_bits() as u64);
        println!("{:016x}", shadow1::testBetaAlias(x).to_bits() as u64);
        println!("{:016x}", shadow2::testShadowOnly(41u64));
        println!("{:016x}", shadow2::testShadowOnly(0x1234_5678_9abc_def0u64));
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
    assert parse_hex_lines(rs_out) == expected64

    # Cortex-M4F (QEMU): execute book1 on both :alloc and :slots lowerings.
    for lowering <- [:alloc, :slots] do
      qdir = tmp_dir!("qemu-shadow-#{lowering}")

      assert {:ok, asm} =
               Muro.Emit.Asm.render(book1, "shadow1", cpu: :cortex_m4f, lowering: lowering)

      File.write!(Path.join(qdir, "shadow1.s"), asm)
      File.write!(Path.join(qdir, "link.ld"), qemu_linker_script())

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

        movs r0, #41
        movs r1, #0
        bl testShadowLam
        mov r4, r1
        bl print_hex
        mov r0, r4
        bl print_hex

        ldr r0, =0x9ABCDEF0
        ldr r1, =0x12345678
        bl testShadowLam
        mov r4, r1
        bl print_hex
        mov r0, r4
        bl print_hex

        ldr r0, =0x#{hex8(x_bits)}
        vmov s0, r0
        bl testShadowLamF32
        vmov r0, s0
        bl print_hex

        movs r0, #41
        movs r1, #0
        bl testShadowId
        bl print_hex

        movs r0, #41
        movs r1, #0
        bl testShadowHO
        bl print_hex

        ldr r0, =0x#{hex8(x_bits)}
        vmov s0, r0
        bl testCaptureTop
        vmov r0, s0
        bl print_hex

        ldr r0, =0x#{hex8(x_bits)}
        vmov s0, r0
        bl testBetaAlias
        vmov r0, s0
        bl print_hex

        movs r0, #0x18
        ldr r1, =0x20026
        bkpt #0xAB
      .Lhalt:
        b .Lhalt

      #{qemu_print_hex_asm()}
      """

      File.write!(Path.join(qdir, "harness.s"), harness)
      assemble_vfp!(qdir, "cortex-m4", "shadow1.s")
      assemble_vfp!(qdir, "cortex-m4", "harness.s")

      {ld_out, ld_st} =
        System.cmd(
          tool!("arm-none-eabi-ld"),
          ["-T", "link.ld", "--nmagic", "-o", "prog.elf", "harness.o", "shadow1.o"],
          cd: qdir,
          stderr_to_stdout: true
        )

      assert ld_st == 0, ld_out
      {qout, qst} = qemu_run!(qdir, "mps2-an386")
      assert qst == 0, qout

      assert parse_hex_lines(qout) == [
               42,
               0,
               0x9ABCDEF1,
               0x12345678,
               exp_shf,
               42,
               42,
               exp_cap,
               exp_beta
             ]
    end
  end

  test "beta-reducible F32 field types work in a book with no top-level spec definitions across C, Rust, and Cortex-M4F" do
    # Zero top-level spec definitions in this book.
    src = """
    data WrapLam : Type where
      mkLam : (λ (X : Type) → X) F32 → Opt ((λ (X : Type) → X) F32) → WrapLam

    data WrapLam1 : Type where
      mkLam1 : (λ (X : Type) → X) F32 → WrapLam1

    data WrapLamNested : Type where
      mkLamNested : (λ (F : Π (Y : Type) → Type) → F) (λ (Y : Type) → Y) F32 → WrapLamNested

    data PairLam : Type where
      mkPairLam : (λ (X : Type) → X) F32 → ((λ (F : Π (Y : Type) → Type) → F) (λ (Y : Type) → Y) F32) → PairLam

    def wrapLam : run Π (+x : F32) → WrapLam :=
      λ (+x : F32) → mkLam x (wsome x)

    def wrapLamNone : run Π (x : F32) → WrapLam :=
      λ (x : F32) → mkLam x wnone

    def testLam : run Π (+x : F32) → F32 :=
      λ (+x : F32) →
        match wrapLam x motive (λ _ → F32)
          | mkLam a o =>
            match o motive (λ _ → F32)
              | wsome b => fadd a b
              | wnone => a

    def testLamNone : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match wrapLamNone x motive (λ _ → F32)
          | mkLam a o =>
            match o motive (λ _ → F32)
              | wsome b => fadd a b
              | wnone => fmul a (f32 0.5)

    def mk1 : run Π (x : F32) → WrapLam1 :=
      λ (x : F32) → mkLam1 x

    def un1 : run Π (w : WrapLam1) → F32 :=
      λ (w : WrapLam1) →
        match w motive (λ _ → F32)
          | mkLam1 v => v

    def testLam1 : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mk1 x motive (λ _ → F32)
          | mkLam1 v => fneg v

    def wrapLamNested : run Π (x : F32) → WrapLamNested :=
      λ (x : F32) → mkLamNested x

    def testLamNested : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match wrapLamNested x motive (λ _ → F32)
          | mkLamNested v => fmul v (f32 2.5)

    def wrapPairLam : run Π (+x : F32) → PairLam :=
      λ (+x : F32) → mkPairLam x (fadd x (f32 4.0))

    def testPairLam : run Π (+x : F32) → F32 :=
      λ (+x : F32) →
        match wrapPairLam x motive (λ _ → F32)
          | mkPairLam a b => fadd a b
    """

    {:ok, parsed} = Muro.Parser.parse(src)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(parsed))
    book = parsed |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    # Confirm the book truly has zero top-level spec definitions.
    assert Muro.IR.spec_defs(book) == %{}

    reps = Muro.IR.Rep.of_book(book)

    assert reps["WrapLam"] ==
             {:boxed, [{"mkLam", [{"_", :f32, :live}, {"_", {:opt, :f32}, :live}]}]}

    assert reps["WrapLam1"] == {:boxed, [{"mkLam1", [{"_", :f32, :live}]}]}
    assert reps["WrapLamNested"] == {:boxed, [{"mkLamNested", [{"_", :f32, :live}]}]}
    assert reps["PairLam"] == {:boxed, [{"mkPairLam", [{"_", :f32, :live}, {"_", :f32, :live}]}]}

    # Verify Cortex-M4F HFA classification for WrapLam1, WrapLamNested, and PairLam.
    asm_ctx = %{reps: reps, fpu?: true, cpu: :cortex_m4f, heap?: false}
    assert Muro.Emit.AsmProto.hfa_words({:data, "WrapLam1"}, asm_ctx) == 1
    assert Muro.Emit.AsmProto.shape({:data, "WrapLam1"}, asm_ctx) == {1, 4, :s1}
    assert Muro.Emit.AsmProto.hfa_words({:data, "WrapLamNested"}, asm_ctx) == 1
    assert Muro.Emit.AsmProto.shape({:data, "WrapLamNested"}, asm_ctx) == {1, 4, :s1}
    assert Muro.Emit.AsmProto.hfa_words({:data, "PairLam"}, asm_ctx) == 2

    {:ok, ir} = Muro.IR.elaborate(book, refuse_f32: false)
    x_bits = 0x3FC00000
    assert {:ok, {:f32, exp_lam}} = Muro.IR.Eval.call(ir, "testLam", [{:f32, x_bits}])
    assert {:ok, {:f32, exp_none}} = Muro.IR.Eval.call(ir, "testLamNone", [{:f32, x_bits}])
    assert {:ok, {:f32, exp_1}} = Muro.IR.Eval.call(ir, "testLam1", [{:f32, x_bits}])
    assert {:ok, {:f32, exp_nest}} = Muro.IR.Eval.call(ir, "testLamNested", [{:f32, x_bits}])
    assert {:ok, {:f32, exp_pair}} = Muro.IR.Eval.call(ir, "testPairLam", [{:f32, x_bits}])
    expected = [exp_lam, exp_none, x_bits, exp_1, exp_nest, exp_pair]

    # 1) C: compile with -Werror and execute.
    dir = tmp_dir!("f32-nospec-beta")
    assert {:ok, h, c, _} = Muro.Emit.C.prepare(book, "nospec_lam")
    assert h =~ "muro__opt_f32"
    refute h =~ "muro__opt_opaque"
    File.write!(Path.join(dir, "nospec_lam.h"), h)
    File.write!(Path.join(dir, "nospec_lam.c"), c)

    c_driver = """
    #include <stdint.h>
    #include <stdio.h>
    #include <string.h>
    #include "nospec_lam.h"

    static float fb(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
    static uint32_t tb(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

    int main(void) {
      float x = fb(0x#{hex8(x_bits)}u);
      printf("%08x\\n", tb(testLam(x)));
      printf("%08x\\n", tb(testLamNone(x)));
      printf("%08x\\n", tb(mk1(x)->muro__as.mkLam1.muro__f_0));
      printf("%08x\\n", tb(testLam1(x)));
      printf("%08x\\n", tb(testLamNested(x)));
      printf("%08x\\n", tb(testPairLam(x)));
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
          "nospec_lam.c",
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

    # 2) Rust: compile with -D warnings, rustfmt check, and execute without SIGABRT.
    assert {:ok, rs} = Muro.Emit.Rust.render(book, "nospec_lam")
    assert rs =~ "Option<f32>"
    refute rs =~ "Option<muro__Erased>"
    assert_rustfmt_clean!(rs, "2021", "nospec_lam")
    assert_rustfmt_clean!(rs, "2024", "nospec_lam")
    File.write!(Path.join(dir, "nospec_lam.rs"), rs)

    rs_main = """
    mod nospec_lam;
    fn main() {
        let x = f32::from_bits(0x#{hex8(x_bits)}u32);
        println!("{:08x}", nospec_lam::testLam(x).to_bits());
        println!("{:08x}", nospec_lam::testLamNone(x).to_bits());
        println!("{:08x}", nospec_lam::un1(nospec_lam::mk1(x)).to_bits());
        println!("{:08x}", nospec_lam::testLam1(x).to_bits());
        println!("{:08x}", nospec_lam::testLamNested(x).to_bits());
        println!("{:08x}", nospec_lam::testPairLam(x).to_bits());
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

    # 3) Cortex-M4F (QEMU): zero-heap HFA execution on both :alloc and :slots.
    for lowering <- [:alloc, :slots] do
      qdir = tmp_dir!("qemu-nospec-lam-#{lowering}")

      assert {:ok, asm} =
               Muro.Emit.Asm.render(book, "nospec_lam", cpu: :cortex_m4f, lowering: lowering)

      refute asm =~ "muro_alloc", "WrapLam1 should stay zero-heap HFA, not boxed"
      File.write!(Path.join(qdir, "nospec_lam.s"), asm)
      File.write!(Path.join(qdir, "link.ld"), qemu_linker_script())

      # mk1 returns WrapLam1 (1-float HFA) directly in s0 under AAPCS-VFP.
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

        ldr r0, =0x#{hex8(x_bits)}
        vmov s0, r0
        bl testLam
        vmov r0, s0
        bl print_hex

        ldr r0, =0x#{hex8(x_bits)}
        vmov s0, r0
        bl testLamNone
        vmov r0, s0
        bl print_hex

        ldr r0, =0x#{hex8(x_bits)}
        vmov s0, r0
        bl mk1
        vmov r0, s0
        bl print_hex

        ldr r0, =0x#{hex8(x_bits)}
        vmov s0, r0
        bl testLam1
        vmov r0, s0
        bl print_hex

        ldr r0, =0x#{hex8(x_bits)}
        vmov s0, r0
        bl testLamNested
        vmov r0, s0
        bl print_hex

        ldr r0, =0x#{hex8(x_bits)}
        vmov s0, r0
        bl testPairLam
        vmov r0, s0
        bl print_hex

        movs r0, #0x18
        ldr r1, =0x20026
        bkpt #0xAB
      .Lhalt:
        b .Lhalt

      #{qemu_print_hex_asm()}
      """

      File.write!(Path.join(qdir, "harness.s"), harness)
      assemble_vfp!(qdir, "cortex-m4", "nospec_lam.s")
      assemble_vfp!(qdir, "cortex-m4", "harness.s")

      {ld_out, ld_st} =
        System.cmd(
          tool!("arm-none-eabi-ld"),
          ["-T", "link.ld", "--nmagic", "-o", "prog.elf", "harness.o", "nospec_lam.o"],
          cd: qdir,
          stderr_to_stdout: true
        )

      assert ld_st == 0, ld_out
      {qout, qst} = qemu_run!(qdir, "mps2-an386")
      assert qst == 0, qout
      assert parse_hex_lines(qout) == expected
    end
  end

  test "field-type layout resolution agrees across Muro.IR elaboration, IR.Rep, C, Rust, and Cortex-M4F" do
    # Corpus A: book with top-level spec aliases, spec functions, shadowed data parameters,
    # shadowed constructor binders, beta-redexes, Opt, Pair, Stream, data, and erased-Pi fields.
    spec_corpus = """
    ν Stream (A : Type) : Type where
      uncons : Stream A → A × Stream A

    def A : spec Type := F32
    def B : spec Type := F32
    def S1 : spec Type := A
    def S2 : spec Type := S1
    def Id : spec Π (X : Type) → Type := λ (X : Type) → X
    def K : spec Π (X : Type) → Π (Y : Type) → Type := λ (X : Type) → λ (Y : Type) → X
    def ConstA : spec Π (X : Type) → Type := λ (X : Type) → A
    def ConstOptA : spec Π (X : Type) → Type := λ (X : Type) → Opt A
    def OptOf : spec Π (X : Type) → Type := λ (X : Type) → Opt X
    def PairOf : spec Π (X : Type) → Π (Y : Type) → Type := λ (X : Type) → λ (Y : Type) → X × Y
    def Apply : spec Π (F : Π (X : Type) → Type) → Π (T : Type) → Type :=
      λ (F : Π (X : Type) → Type) → λ (T : Type) → F T
    def MyU32 : spec Type := U32
    def OptU32 : spec Type := Opt U32
    def OptF : spec Type := Opt F32
    def OptF2 : spec Type := OptF
    def PairF : spec Type := F32 × F32
    def PairF2 : spec Type := PairF
    def PairOptF : spec Type := (Opt F32) × F32
    def StreamF : spec Type := Stream F32
    def ErasedF : spec Type := Π (- n : Nat) → F32
    def ErasedOptF : spec Type := Π (- n : Nat) → Opt F32

    data Plain : Type where
      mkPlain : U32 → Plain

    def PlainAlias : spec Type := Plain

    data Flag : Type where
      fOn : Flag
      fOff : Flag

    unboxed data UFlag : Type where
      uOn : UFlag
      uOff : UFlag

    unboxed data UVal : Type where
      mkUVal : U32 → UVal

    data BoxF : Type where
      boxF : F32 → BoxF

    def BoxFAlias : spec Type := BoxF
    def BoxFAlias2 : spec Type := BoxFAlias
    def OptBoxF : spec Type := Opt BoxF
    def PairUFlagF : spec Type := PairOf UFlag F32
    def PairOptBoxF : spec Type := PairOf (Opt BoxF) F32
    def PairOptU32F : spec Type := PairOf (Opt U32) F32

    data D_f32 : Type where
      c_f32 : F32 → D_f32

    data D_alias : Type where
      c_alias : A → D_alias

    data D_chain : Type where
      c_chain : S2 → D_chain

    data D_id : Type where
      c_id : Id F32 → D_id

    data D_id_chain : Type where
      c_id_chain : Id (Id S2) → D_id_chain

    data D_k_f32 : Type where
      c_k_f32 : K F32 Nat → D_k_f32

    data D_k_nat : Type where
      c_k_nat : K Nat F32 → D_k_nat

    data D_ho_f32 : Type where
      c_ho_f32 : Apply (λ (Z : Type) → Z) S2 → D_ho_f32

    data D_beta_f32 : Type where
      c_beta_f32 : (λ (X : Type) → X) F32 → D_beta_f32

    data D_beta_alias : Type where
      c_beta_alias : (λ (X : Type) → X) S2 → D_beta_alias

    data D_beta_nested : Type where
      c_beta_nested : (λ (F : Π (Y : Type) → Type) → F) (λ (Y : Type) → Y) S2 → D_beta_nested

    data D_lam_shadow_f32 : Type where
      c_lam_shadow_f32 : (λ (A : Type) → A) F32 → D_lam_shadow_f32

    data D_lam_shadow_nat : Type where
      c_lam_shadow_nat : (λ (A : Type) → A) Nat → D_lam_shadow_nat

    data D_param_bare (A : Type) : Type where
      c_param_bare : A → D_param_bare A

    data D_param_beta (A : Type) : Type where
      c_param_beta : (λ (X : Type) → X) A → D_param_beta A

    data D_param_id (A : Type) : Type where
      c_param_id : Id A → D_param_id A

    data D_param_ho (A : Type) : Type where
      c_param_ho : Apply (λ (Z : Type) → Z) A → D_param_ho A

    data D_param_ho_cap (A : Type) : Type where
      c_param_ho_cap : Apply (λ (_ : Type) → A) F32 → D_param_ho_cap A

    data D_param_const_top (A : Type) : Type where
      c_param_const_top : ConstA A → D_param_const_top A

    data D_param_opt_top (A : Type) : Type where
      c_param_opt_top : Opt (ConstA A) → D_param_opt_top A

    data D_param_opt_const (A : Type) : Type where
      c_param_opt_const : ConstOptA A → D_param_opt_const A

    data D_param_pair_f32 (A : Type) : Type where
      c_param_pair_f32 : PairOf A F32 → D_param_pair_f32 A

    data D_param_data_shadow (Plain : Type) : Type where
      c_param_data_shadow : (λ (X : Type) → X) Plain → D_param_data_shadow Plain

    data D_ctor_binder_beta : Type where
      c_ctor_binder_beta : Π (- B : Nat) → (λ (_ : Nat) → F32) B → D_ctor_binder_beta

    data D_opt_f32 : Type where
      c_opt_f32 : Opt F32 → D_opt_f32

    data D_opt_alias : Type where
      c_opt_alias : Opt S2 → D_opt_alias

    data D_opt_id : Type where
      c_opt_id : Opt (Id F32) → D_opt_id

    data D_opt_beta : Type where
      c_opt_beta : Opt ((λ (X : Type) → X) F32) → D_opt_beta

    data D_opt_k_nat : Type where
      c_opt_k_nat : Opt (K Nat F32) → D_opt_k_nat

    data D_opt_alias_head : Type where
      c_opt_alias_head : OptF → D_opt_alias_head

    data D_opt_alias_chain : Type where
      c_opt_alias_chain : OptF2 → D_opt_alias_chain

    data D_opt_fn : Type where
      c_opt_fn : OptOf S2 → D_opt_fn

    data D_opt_ho : Type where
      c_opt_ho : Apply OptOf S2 → D_opt_ho

    data D_opt_k_f32 : Type where
      c_opt_k_f32 : K OptF Nat → D_opt_k_f32

    data D_opt_beta_head : Type where
      c_opt_beta_head : (λ (X : Type) → X) (Opt F32) → D_opt_beta_head

    data D_opt_beta_ho : Type where
      c_opt_beta_ho : (λ (F : Π (Y : Type) → Type) → F S2) (λ (Y : Type) → Opt Y) → D_opt_beta_ho

    data D_pair_beta : Type where
      c_pair_beta : ((λ (X : Type) → X) S2) × (Id F32) → D_pair_beta

    data D_pair_alias : Type where
      c_pair_alias : PairF2 → D_pair_alias

    data D_pair_fn_mix : Type where
      c_pair_fn_mix : PairOf F32 U32 → D_pair_fn_mix

    data D_pair_beta_head : Type where
      c_pair_beta_head : (λ (X : Type) → X) (F32 × F32) → D_pair_beta_head

    data D_pair_opt_f32 : Type where
      c_pair_opt_f32 : PairOptF → D_pair_opt_f32

    data D_stream_alias : Type where
      c_stream_alias : StreamF → D_stream_alias

    data D_stream_beta : Type where
      c_stream_beta : (λ (X : Type) → X) (Stream F32) → D_stream_beta

    data D_boxf_alias : Type where
      c_boxf_alias : BoxFAlias2 → D_boxf_alias

    data D_boxf_id : Type where
      c_boxf_id : Id BoxF → D_boxf_id

    data D_boxf_beta : Type where
      c_boxf_beta : (λ (X : Type) → X) BoxF → D_boxf_beta

    data D_opt_boxf : Type where
      c_opt_boxf : OptBoxF → D_opt_boxf

    data D_pair_uflag_f32 : Type where
      c_pair_uflag_f32 : PairUFlagF → D_pair_uflag_f32

    data D_pair_opt_boxf : Type where
      c_pair_opt_boxf : PairOptBoxF → D_pair_opt_boxf

    data D_pair_opt_u32 : Type where
      c_pair_opt_u32 : PairOptU32F → D_pair_opt_u32

    data D_opaque_u32 : Type where
      c_opaque_u32 : MyU32 → D_opaque_u32

    data D_opaque_opt_u32 : Type where
      c_opaque_opt_u32 : OptU32 → D_opaque_opt_u32

    data D_opaque_plain : Type where
      c_opaque_plain : PlainAlias → D_opaque_plain

    data D_erased_pi : Type where
      c_erased_pi : (Π (- n : Nat) → (λ (X : Type) → X) F32) → D_erased_pi

    data D_erased_pi_alias : Type where
      c_erased_pi_alias : ErasedF → D_erased_pi_alias

    data D_erased_pi_opt : Type where
      c_erased_pi_opt : ErasedOptF → D_erased_pi_opt

    data D_plain : Type where
      c_plain : Plain → D_plain

    data D_flag : Type where
      c_flag : Flag → D_flag

    data D_uval : Type where
      c_uval : UVal → D_uval

    def p_f32 : run Π (d : D_f32) → F32 := λ (d : D_f32) → match d motive (λ _ → F32) | c_f32 v => v
    def p_alias : run Π (d : D_alias) → A := λ (d : D_alias) → match d motive (λ _ → A) | c_alias v => v
    def p_chain : run Π (d : D_chain) → S2 := λ (d : D_chain) → match d motive (λ _ → S2) | c_chain v => v
    def p_id : run Π (d : D_id) → Id F32 := λ (d : D_id) → match d motive (λ _ → Id F32) | c_id v => v
    def p_id_chain : run Π (d : D_id_chain) → Id (Id S2) := λ (d : D_id_chain) → match d motive (λ _ → Id (Id S2)) | c_id_chain v => v
    def p_k_f32 : run Π (d : D_k_f32) → K F32 Nat := λ (d : D_k_f32) → match d motive (λ _ → K F32 Nat) | c_k_f32 v => v
    def p_k_nat : run Π (d : D_k_nat) → K Nat F32 := λ (d : D_k_nat) → match d motive (λ _ → K Nat F32) | c_k_nat v => v
    def p_ho_f32 : run Π (d : D_ho_f32) → Apply (λ (Z : Type) → Z) S2 := λ (d : D_ho_f32) → match d motive (λ _ → Apply (λ (Z : Type) → Z) S2) | c_ho_f32 v => v
    def p_beta_f32 : run Π (d : D_beta_f32) → (λ (X : Type) → X) F32 := λ (d : D_beta_f32) → match d motive (λ _ → (λ (X : Type) → X) F32) | c_beta_f32 v => v
    def p_beta_alias : run Π (d : D_beta_alias) → (λ (X : Type) → X) S2 := λ (d : D_beta_alias) → match d motive (λ _ → (λ (X : Type) → X) S2) | c_beta_alias v => v
    def p_beta_nested : run Π (d : D_beta_nested) → (λ (F : Π (Y : Type) → Type) → F) (λ (Y : Type) → Y) S2 := λ (d : D_beta_nested) → match d motive (λ _ → (λ (F : Π (Y : Type) → Type) → F) (λ (Y : Type) → Y) S2) | c_beta_nested v => v
    def p_lam_shadow_f32 : run Π (d : D_lam_shadow_f32) → (λ (A : Type) → A) F32 := λ (d : D_lam_shadow_f32) → match d motive (λ _ → (λ (A : Type) → A) F32) | c_lam_shadow_f32 v => v
    def p_lam_shadow_nat : run Π (d : D_lam_shadow_nat) → (λ (A : Type) → A) Nat := λ (d : D_lam_shadow_nat) → match d motive (λ _ → (λ (A : Type) → A) Nat) | c_lam_shadow_nat v => v
    def p_param_bare : run Π (- A : Type) → Π (d : D_param_bare A) → A := λ (- A : Type) → λ (d : D_param_bare A) → match d motive (λ _ → A) | c_param_bare v => v
    def p_param_beta : run Π (- A : Type) → Π (d : D_param_beta A) → (λ (X : Type) → X) A := λ (- A : Type) → λ (d : D_param_beta A) → match d motive (λ _ → (λ (X : Type) → X) A) | c_param_beta v => v
    def p_param_id : run Π (- A : Type) → Π (d : D_param_id A) → Id A := λ (- A : Type) → λ (d : D_param_id A) → match d motive (λ _ → Id A) | c_param_id v => v
    def p_param_ho : run Π (- A : Type) → Π (d : D_param_ho A) → Apply (λ (Z : Type) → Z) A := λ (- A : Type) → λ (d : D_param_ho A) → match d motive (λ _ → Apply (λ (Z : Type) → Z) A) | c_param_ho v => v
    def p_param_ho_cap : run Π (- A : Type) → Π (d : D_param_ho_cap A) → Apply (λ (_ : Type) → A) F32 := λ (- A : Type) → λ (d : D_param_ho_cap A) → match d motive (λ _ → Apply (λ (_ : Type) → A) F32) | c_param_ho_cap v => v
    def p_param_const_top : run Π (- A : Type) → Π (d : D_param_const_top A) → ConstA A := λ (- A : Type) → λ (d : D_param_const_top A) → match d motive (λ _ → ConstA A) | c_param_const_top v => v
    def p_param_opt_top : run Π (- A : Type) → Π (d : D_param_opt_top A) → Opt (ConstA A) := λ (- A : Type) → λ (d : D_param_opt_top A) → match d motive (λ _ → Opt (ConstA A)) | c_param_opt_top v => v
    def p_param_opt_const : run Π (- A : Type) → Π (d : D_param_opt_const A) → ConstOptA A := λ (- A : Type) → λ (d : D_param_opt_const A) → match d motive (λ _ → ConstOptA A) | c_param_opt_const v => v
    def p_param_pair_f32 : run Π (- A : Type) → Π (d : D_param_pair_f32 A) → PairOf A F32 := λ (- A : Type) → λ (d : D_param_pair_f32 A) → match d motive (λ _ → PairOf A F32) | c_param_pair_f32 v => v
    def p_param_data_shadow : run Π (- Plain : Type) → Π (d : D_param_data_shadow Plain) → (λ (X : Type) → X) Plain := λ (- Plain : Type) → λ (d : D_param_data_shadow Plain) → match d motive (λ _ → (λ (X : Type) → X) Plain) | c_param_data_shadow v => v
    def p_ctor_binder_beta : run Π (d : D_ctor_binder_beta) → F32 := λ (d : D_ctor_binder_beta) → match d motive (λ _ → F32) | c_ctor_binder_beta _ v => v
    def p_opt_f32 : run Π (d : D_opt_f32) → Opt F32 := λ (d : D_opt_f32) → match d motive (λ _ → Opt F32) | c_opt_f32 v => v
    def p_opt_alias : run Π (d : D_opt_alias) → Opt S2 := λ (d : D_opt_alias) → match d motive (λ _ → Opt S2) | c_opt_alias v => v
    def p_opt_id : run Π (d : D_opt_id) → Opt (Id F32) := λ (d : D_opt_id) → match d motive (λ _ → Opt (Id F32)) | c_opt_id v => v
    def p_opt_beta : run Π (d : D_opt_beta) → Opt ((λ (X : Type) → X) F32) := λ (d : D_opt_beta) → match d motive (λ _ → Opt ((λ (X : Type) → X) F32)) | c_opt_beta v => v
    def p_opt_k_nat : run Π (d : D_opt_k_nat) → Opt (K Nat F32) := λ (d : D_opt_k_nat) → match d motive (λ _ → Opt (K Nat F32)) | c_opt_k_nat v => v
    def p_opt_alias_head : run Π (d : D_opt_alias_head) → OptF := λ (d : D_opt_alias_head) → match d motive (λ _ → OptF) | c_opt_alias_head v => v
    def p_opt_alias_chain : run Π (d : D_opt_alias_chain) → OptF2 := λ (d : D_opt_alias_chain) → match d motive (λ _ → OptF2) | c_opt_alias_chain v => v
    def p_opt_fn : run Π (d : D_opt_fn) → OptOf S2 := λ (d : D_opt_fn) → match d motive (λ _ → OptOf S2) | c_opt_fn v => v
    def p_opt_ho : run Π (d : D_opt_ho) → Apply OptOf S2 := λ (d : D_opt_ho) → match d motive (λ _ → Apply OptOf S2) | c_opt_ho v => v
    def p_opt_k_f32 : run Π (d : D_opt_k_f32) → K OptF Nat := λ (d : D_opt_k_f32) → match d motive (λ _ → K OptF Nat) | c_opt_k_f32 v => v
    def p_opt_beta_head : run Π (d : D_opt_beta_head) → (λ (X : Type) → X) (Opt F32) := λ (d : D_opt_beta_head) → match d motive (λ _ → (λ (X : Type) → X) (Opt F32)) | c_opt_beta_head v => v
    def p_opt_beta_ho : run Π (d : D_opt_beta_ho) → (λ (F : Π (Y : Type) → Type) → F S2) (λ (Y : Type) → Opt Y) := λ (d : D_opt_beta_ho) → match d motive (λ _ → (λ (F : Π (Y : Type) → Type) → F S2) (λ (Y : Type) → Opt Y)) | c_opt_beta_ho v => v
    def p_pair_beta : run Π (d : D_pair_beta) → ((λ (X : Type) → X) S2) × (Id F32) := λ (d : D_pair_beta) → match d motive (λ _ → ((λ (X : Type) → X) S2) × (Id F32)) | c_pair_beta v => v
    def p_pair_alias : run Π (d : D_pair_alias) → PairF2 := λ (d : D_pair_alias) → match d motive (λ _ → PairF2) | c_pair_alias v => v
    def p_pair_fn_mix : run Π (d : D_pair_fn_mix) → PairOf F32 U32 := λ (d : D_pair_fn_mix) → match d motive (λ _ → PairOf F32 U32) | c_pair_fn_mix v => v
    def p_pair_beta_head : run Π (d : D_pair_beta_head) → (λ (X : Type) → X) (F32 × F32) := λ (d : D_pair_beta_head) → match d motive (λ _ → (λ (X : Type) → X) (F32 × F32)) | c_pair_beta_head v => v
    def p_pair_opt_f32 : run Π (d : D_pair_opt_f32) → PairOptF := λ (d : D_pair_opt_f32) → match d motive (λ _ → PairOptF) | c_pair_opt_f32 v => v
    def p_stream_alias : run Π (d : D_stream_alias) → StreamF := λ (d : D_stream_alias) → match d motive (λ _ → StreamF) | c_stream_alias v => v
    def p_stream_beta : run Π (d : D_stream_beta) → (λ (X : Type) → X) (Stream F32) := λ (d : D_stream_beta) → match d motive (λ _ → (λ (X : Type) → X) (Stream F32)) | c_stream_beta v => v
    def p_boxf_alias : run Π (d : D_boxf_alias) → BoxFAlias2 := λ (d : D_boxf_alias) → match d motive (λ _ → BoxFAlias2) | c_boxf_alias v => v
    def p_boxf_id : run Π (d : D_boxf_id) → Id BoxF := λ (d : D_boxf_id) → match d motive (λ _ → Id BoxF) | c_boxf_id v => v
    def p_boxf_beta : run Π (d : D_boxf_beta) → (λ (X : Type) → X) BoxF := λ (d : D_boxf_beta) → match d motive (λ _ → (λ (X : Type) → X) BoxF) | c_boxf_beta v => v
    def p_opt_boxf : run Π (d : D_opt_boxf) → OptBoxF := λ (d : D_opt_boxf) → match d motive (λ _ → OptBoxF) | c_opt_boxf v => v
    def p_pair_uflag_f32 : run Π (d : D_pair_uflag_f32) → PairUFlagF := λ (d : D_pair_uflag_f32) → match d motive (λ _ → PairUFlagF) | c_pair_uflag_f32 v => v
    def p_pair_opt_boxf : run Π (d : D_pair_opt_boxf) → PairOptBoxF := λ (d : D_pair_opt_boxf) → match d motive (λ _ → PairOptBoxF) | c_pair_opt_boxf v => v
    def p_pair_opt_u32 : run Π (d : D_pair_opt_u32) → PairOptU32F := λ (d : D_pair_opt_u32) → match d motive (λ _ → PairOptU32F) | c_pair_opt_u32 v => v
    def p_opaque_u32 : run Π (d : D_opaque_u32) → MyU32 := λ (d : D_opaque_u32) → match d motive (λ _ → MyU32) | c_opaque_u32 v => v
    def p_opaque_opt_u32 : run Π (d : D_opaque_opt_u32) → OptU32 := λ (d : D_opaque_opt_u32) → match d motive (λ _ → OptU32) | c_opaque_opt_u32 v => v
    def p_opaque_plain : run Π (d : D_opaque_plain) → PlainAlias := λ (d : D_opaque_plain) → match d motive (λ _ → PlainAlias) | c_opaque_plain v => v
    def p_erased_pi : run Π (d : D_erased_pi) → U32 := λ (d : D_erased_pi) → match d motive (λ _ → U32) | c_erased_pi v => (λ (_ : Π (- n : Nat) → (λ (X : Type) → X) F32) → toU32 0) v
    def p_erased_pi_alias : run Π (d : D_erased_pi_alias) → U32 := λ (d : D_erased_pi_alias) → match d motive (λ _ → U32) | c_erased_pi_alias v => (λ (_ : ErasedF) → toU32 0) v
    def p_erased_pi_opt : run Π (d : D_erased_pi_opt) → U32 := λ (d : D_erased_pi_opt) → match d motive (λ _ → U32) | c_erased_pi_opt v => (λ (_ : ErasedOptF) → toU32 0) v
    def p_plain : run Π (d : D_plain) → Plain := λ (d : D_plain) → match d motive (λ _ → Plain) | c_plain v => v
    def p_flag : run Π (d : D_flag) → Flag := λ (d : D_flag) → match d motive (λ _ → Flag) | c_flag v => v
    def p_uval : run Π (d : D_uval) → UVal := λ (d : D_uval) → match d motive (λ _ → UVal) | c_uval v => v
    """

    # Corpus B: book with ZERO top-level spec definitions, testing beta-redexes directly.
    nospec_corpus = """
    ν Stream (A : Type) : Type where
      uncons : Stream A → A × Stream A

    data NBoxF : Type where
      mkNBoxF : F32 → NBoxF

    data N_beta_f32 : Type where
      nc_beta_f32 : (λ (X : Type) → X) F32 → N_beta_f32

    data N_beta_nested : Type where
      nc_beta_nested : (λ (F : Π (Y : Type) → Type) → F) (λ (Y : Type) → Y) F32 → N_beta_nested

    data N_opt_beta : Type where
      nc_opt_beta : Opt ((λ (X : Type) → X) F32) → N_opt_beta

    data N_beta_opt_f32 : Type where
      nc_beta_opt_f32 : (λ (X : Type) → X) (Opt F32) → N_beta_opt_f32

    data N_beta_opt_ho : Type where
      nc_beta_opt_ho : (λ (F : Π (Y : Type) → Type) → F F32) (λ (Y : Type) → Opt Y) → N_beta_opt_ho

    data N_pair_beta : Type where
      nc_pair_beta : ((λ (X : Type) → X) F32) × F32 → N_pair_beta

    data N_beta_pair_f32 : Type where
      nc_beta_pair_f32 : (λ (X : Type) → X) (F32 × F32) → N_beta_pair_f32

    data N_beta_pair_opt_f32 : Type where
      nc_beta_pair_opt_f32 : (λ (X : Type) → X) ((Opt F32) × F32) → N_beta_pair_opt_f32

    data N_beta_boxf : Type where
      nc_beta_boxf : (λ (X : Type) → X) NBoxF → N_beta_boxf

    data N_beta_opt_boxf : Type where
      nc_beta_opt_boxf : (λ (X : Type) → X) (Opt NBoxF) → N_beta_opt_boxf

    data N_beta_stream_f32 : Type where
      nc_beta_stream_f32 : (λ (X : Type) → X) (Stream F32) → N_beta_stream_f32

    data N_param_beta (X : Type) : Type where
      nc_param_beta : (λ (Y : Type) → Y) X → N_param_beta X

    data N_param_pair_beta (X : Type) : Type where
      nc_param_pair_beta : (λ (Z : Type) → Z × F32) X → N_param_pair_beta X

    data N_erased_pi : Type where
      nc_erased_pi : (Π (- n : Nat) → (λ (X : Type) → X) F32) → N_erased_pi

    data N_beta_erased_opt : Type where
      nc_beta_erased_opt : (λ (X : Type) → X) (Π (- n : Nat) → Opt F32) → N_beta_erased_opt

    def np_beta_f32 : run Π (d : N_beta_f32) → (λ (X : Type) → X) F32 := λ (d : N_beta_f32) → match d motive (λ _ → (λ (X : Type) → X) F32) | nc_beta_f32 v => v
    def np_beta_nested : run Π (d : N_beta_nested) → (λ (F : Π (Y : Type) → Type) → F) (λ (Y : Type) → Y) F32 := λ (d : N_beta_nested) → match d motive (λ _ → (λ (F : Π (Y : Type) → Type) → F) (λ (Y : Type) → Y) F32) | nc_beta_nested v => v
    def np_opt_beta : run Π (d : N_opt_beta) → Opt ((λ (X : Type) → X) F32) := λ (d : N_opt_beta) → match d motive (λ _ → Opt ((λ (X : Type) → X) F32)) | nc_opt_beta v => v
    def np_beta_opt_f32 : run Π (d : N_beta_opt_f32) → (λ (X : Type) → X) (Opt F32) := λ (d : N_beta_opt_f32) → match d motive (λ _ → (λ (X : Type) → X) (Opt F32)) | nc_beta_opt_f32 v => v
    def np_beta_opt_ho : run Π (d : N_beta_opt_ho) → (λ (F : Π (Y : Type) → Type) → F F32) (λ (Y : Type) → Opt Y) := λ (d : N_beta_opt_ho) → match d motive (λ _ → (λ (F : Π (Y : Type) → Type) → F F32) (λ (Y : Type) → Opt Y)) | nc_beta_opt_ho v => v
    def np_pair_beta : run Π (d : N_pair_beta) → ((λ (X : Type) → X) F32) × F32 := λ (d : N_pair_beta) → match d motive (λ _ → ((λ (X : Type) → X) F32) × F32) | nc_pair_beta v => v
    def np_beta_pair_f32 : run Π (d : N_beta_pair_f32) → (λ (X : Type) → X) (F32 × F32) := λ (d : N_beta_pair_f32) → match d motive (λ _ → (λ (X : Type) → X) (F32 × F32)) | nc_beta_pair_f32 v => v
    def np_beta_pair_opt_f32 : run Π (d : N_beta_pair_opt_f32) → (λ (X : Type) → X) ((Opt F32) × F32) := λ (d : N_beta_pair_opt_f32) → match d motive (λ _ → (λ (X : Type) → X) ((Opt F32) × F32)) | nc_beta_pair_opt_f32 v => v
    def np_beta_boxf : run Π (d : N_beta_boxf) → (λ (X : Type) → X) NBoxF := λ (d : N_beta_boxf) → match d motive (λ _ → (λ (X : Type) → X) NBoxF) | nc_beta_boxf v => v
    def np_beta_opt_boxf : run Π (d : N_beta_opt_boxf) → (λ (X : Type) → X) (Opt NBoxF) := λ (d : N_beta_opt_boxf) → match d motive (λ _ → (λ (X : Type) → X) (Opt NBoxF)) | nc_beta_opt_boxf v => v
    def np_beta_stream_f32 : run Π (d : N_beta_stream_f32) → (λ (X : Type) → X) (Stream F32) := λ (d : N_beta_stream_f32) → match d motive (λ _ → (λ (X : Type) → X) (Stream F32)) | nc_beta_stream_f32 v => v
    def np_param_beta : run Π (- X : Type) → Π (d : N_param_beta X) → (λ (Y : Type) → Y) X := λ (- X : Type) → λ (d : N_param_beta X) → match d motive (λ _ → (λ (Y : Type) → Y) X) | nc_param_beta v => v
    def np_param_pair_beta : run Π (- X : Type) → Π (d : N_param_pair_beta X) → (λ (Z : Type) → Z × F32) X := λ (- X : Type) → λ (d : N_param_pair_beta X) → match d motive (λ _ → (λ (Z : Type) → Z × F32) X) | nc_param_pair_beta v => v
    def np_erased_pi : run Π (d : N_erased_pi) → U32 := λ (d : N_erased_pi) → match d motive (λ _ → U32) | nc_erased_pi v => (λ (_ : Π (- n : Nat) → (λ (X : Type) → X) F32) → toU32 0) v
    def np_beta_erased_opt : run Π (d : N_beta_erased_opt) → U32 := λ (d : N_beta_erased_opt) → match d motive (λ _ → U32) | nc_beta_erased_opt v => (λ (_ : (λ (X : Type) → X) (Π (- n : Nat) → Opt F32)) → toU32 0) v
    """

    expected_spec = %{
      "D_f32" => :f32,
      "D_alias" => :f32,
      "D_chain" => :f32,
      "D_id" => :f32,
      "D_id_chain" => :f32,
      "D_k_f32" => :f32,
      "D_k_nat" => :nat,
      "D_ho_f32" => :f32,
      "D_beta_f32" => :f32,
      "D_beta_alias" => :f32,
      "D_beta_nested" => :f32,
      "D_lam_shadow_f32" => :f32,
      "D_lam_shadow_nat" => :nat,
      "D_param_bare" => :opaque,
      "D_param_beta" => :opaque,
      "D_param_id" => :opaque,
      "D_param_ho" => :opaque,
      "D_param_ho_cap" => :opaque,
      "D_param_const_top" => :f32,
      "D_param_opt_top" => {:opt, :f32},
      "D_param_opt_const" => {:opt, :f32},
      "D_param_pair_f32" => {:pair, :opaque, :f32},
      "D_param_data_shadow" => :opaque,
      "D_ctor_binder_beta" => :f32,
      "D_opt_f32" => {:opt, :f32},
      "D_opt_alias" => {:opt, :f32},
      "D_opt_id" => {:opt, :f32},
      "D_opt_beta" => {:opt, :f32},
      "D_opt_k_nat" => {:opt, :nat},
      "D_opt_alias_head" => {:opt, :f32},
      "D_opt_alias_chain" => {:opt, :f32},
      "D_opt_fn" => {:opt, :f32},
      "D_opt_ho" => {:opt, :f32},
      "D_opt_k_f32" => {:opt, :f32},
      "D_opt_beta_head" => {:opt, :f32},
      "D_opt_beta_ho" => {:opt, :f32},
      "D_pair_beta" => {:pair, :f32, :f32},
      "D_pair_alias" => {:pair, :f32, :f32},
      "D_pair_fn_mix" => {:pair, :f32, :u32},
      "D_pair_beta_head" => {:pair, :f32, :f32},
      "D_pair_opt_f32" => {:pair, {:opt, :f32}, :f32},
      "D_stream_alias" => {:stream, :f32},
      "D_stream_beta" => {:stream, :f32},
      "D_boxf_alias" => {:data, "BoxF"},
      "D_boxf_id" => {:data, "BoxF"},
      "D_boxf_beta" => {:data, "BoxF"},
      "D_opt_boxf" => {:opt, {:data, "BoxF"}},
      "D_pair_uflag_f32" => {:pair, {:data, "UFlag"}, :f32},
      "D_pair_opt_boxf" => {:pair, {:opt, {:data, "BoxF"}}, :f32},
      "D_pair_opt_u32" => {:pair, {:opt, :u32}, :f32},
      "D_opaque_u32" => :u32,
      "D_opaque_opt_u32" => {:opt, :u32},
      "D_opaque_plain" => {:data, "Plain"},
      "D_erased_pi" => :f32,
      "D_erased_pi_alias" => :f32,
      "D_erased_pi_opt" => {:opt, :f32},
      "D_plain" => {:data, "Plain"},
      "D_flag" => {:data, "Flag"},
      "D_uval" => {:data, "UVal"}
    }

    expected_nospec = %{
      "N_beta_f32" => :f32,
      "N_beta_nested" => :f32,
      "N_opt_beta" => {:opt, :f32},
      "N_beta_opt_f32" => {:opt, :f32},
      "N_beta_opt_ho" => {:opt, :f32},
      "N_pair_beta" => {:pair, :f32, :f32},
      "N_beta_pair_f32" => {:pair, :f32, :f32},
      "N_beta_pair_opt_f32" => {:pair, {:opt, :f32}, :f32},
      "N_beta_boxf" => {:data, "NBoxF"},
      "N_beta_opt_boxf" => {:opt, {:data, "NBoxF"}},
      "N_beta_stream_f32" => {:stream, :f32},
      "N_param_beta" => :opaque,
      "N_param_pair_beta" => {:pair, :opaque, :f32},
      "N_erased_pi" => :f32,
      "N_beta_erased_opt" => {:opt, :f32}
    }

    erased_pi_datas =
      MapSet.new([
        "D_erased_pi",
        "D_erased_pi_alias",
        "D_erased_pi_opt",
        "N_erased_pi",
        "N_beta_erased_opt"
      ])

    for {label, src, exp_map, prefix_fn} <- [
          {"spec-corpus", spec_corpus, expected_spec, &"p_#{String.trim_leading(&1, "D_")}"},
          {"nospec-corpus", nospec_corpus, expected_nospec,
           &"np_#{String.trim_leading(&1, "N_")}"}
        ] do
      {:ok, parsed} = Muro.Parser.parse(src)
      :ok = Muro.Check.check_sig(Muro.Prelude.for_check(parsed))
      book = parsed |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

      if label == "nospec-corpus" do
        assert Muro.IR.spec_defs(book) == %{}
      end

      assert {:ok, funs} = Muro.IR.elaborate(book, refuse_f32: false)
      funs_by_name = Map.new(funs, &{&1.name, &1})

      reps = Muro.IR.Rep.of_book(book)
      assert {:ok, c_out} = Muro.Emit.C.outline(book, "corp")
      assert {:ok, c_h, _c_src, _sigs} = Muro.Emit.C.prepare(book, "corp")
      assert {:ok, rs_out} = Muro.Emit.Rust.outline(book, "corp")
      assert {:ok, _rs_src} = Muro.Emit.Rust.render(book, "corp")

      c_data =
        Map.new(for %{name: n, constructors: [%{fields: fs}]} <- c_out.layouts, do: {n, fs})

      rs_data =
        Map.new(for %{name: n, constructors: [%{fields: fs}]} <- rs_out.layouts, do: {n, fs})

      asm_ctx = %{reps: reps, fpu?: true, cpu: :cortex_m4f, heap?: false}

      for {dname, want} <- exp_map do
        # 1) IR.Rep.of_book / Rep.live_layouts
        {:boxed, [{_cname, fields}]} = Map.fetch!(reps, dname)
        live_rep = for {_x, lay, :live} <- fields, do: lay
        assert live_rep == [want], "#{label} #{dname}: Rep.of_book got #{inspect(live_rep)}"

        d_decl = Enum.find(book, &(Map.get(&1, :kind) == :data and &1.name == dname))
        [ctor] = d_decl.ctors
        assert Muro.IR.Rep.live_layouts(book, ctor) == [want]

        # 2) IR.elaborate (return layout or open_fields/applied-lambda binder layout)
        fname = prefix_fn.(dname)
        fun = Map.fetch!(funs_by_name, fname)

        if MapSet.member?(erased_pi_datas, dname) do
          {:match, {:var, "d"}, [{:arm, _, ["v"], {:let, _, blay, _, {:var, "v"}, _}}]} = fun.body
          assert blay == want, "#{label} #{dname}: IR.elaborate binder got #{inspect(blay)}"
        else
          assert fun.ret == want, "#{label} #{dname}: IR.elaborate ret got #{inspect(fun.ret)}"
        end

        # 3) C outline, C.field_ctype, and emitted C struct header field type
        assert Map.fetch!(c_data, dname) == [want],
               "#{label} #{dname}: C.outline data_layouts disagreed"

        want_cty =
          case want do
            :f32 -> "float"
            :u32 -> "uint32_t"
            :nat -> "muro__nat"
            :opaque -> "muro__slot"
            {:opt, :f32} -> "muro__opt_f32"
            {:opt, :u32} -> "muro__opt_u32"
            {:opt, :nat} -> "muro__opt_nat"
            {:opt, :opaque} -> "muro__opt_opaque"
            {:opt, {:data, dn}} -> "muro__opt_d_#{dn}"
            {:pair, _, _} -> "void *"
            {:stream, _} -> "muro__stream *"
            {:data, "Plain"} -> "Plain *"
            {:data, "Flag"} -> "Flag"
            {:data, "UFlag"} -> "UFlag"
            {:data, "UVal"} -> "UVal"
            {:data, "BoxF"} -> "BoxF *"
            {:data, "NBoxF"} -> "NBoxF *"
          end

        [got_cty] = Muro.Emit.C.ctor_field_ctypes(d_decl, ctor, book, "")

        assert String.trim(got_cty) == want_cty,
               "#{label} #{dname}: C.ctor_field_ctypes got #{inspect(got_cty)}, expected #{want_cty}"

        # Confirm the emitted C struct member actually has the same C type.
        c_struct = Muro.Emit.C.data_struct(dname)
        [_, after_struct] = String.split(c_h, "struct #{c_struct} {", parts: 2)
        [struct_body, _] = String.split(after_struct, "\n};", parts: 2)

        assert struct_body =~ ~r/#{Regex.escape(want_cty)}\s*muro__f_0;/,
               "#{label} #{dname}: C struct header field mismatch:\n#{struct_body}"

        # 4) Rust outline data_layouts
        assert Map.fetch!(rs_data, dname) == [want],
               "#{label} #{dname}: Rust.outline data_layouts disagreed"

        # 5) Cortex-M4F AsmProto HFA classification (for constructors without erased fields)
        has_erased? = Enum.any?(fields, &(elem(&1, 2) == :erased))

        hfa_expected? =
          not has_erased? and
            want in [:f32, {:data, "BoxF"}, {:data, "NBoxF"}]

        if hfa_expected? do
          assert Muro.Emit.AsmProto.hfa_words({:data, dname}, asm_ctx) == 1,
                 "#{label} #{dname}: expected 1-float HFA"

          assert Muro.Emit.AsmProto.shape({:data, dname}, asm_ctx) == {1, 4, :s1},
                 "#{label} #{dname}: expected :s1 shape"
        else
          assert Muro.Emit.AsmProto.hfa_words({:data, dname}, asm_ctx) == nil,
                 "#{label} #{dname}: non-F32 or erased-field struct should not be HFA"
        end
      end
    end

    # Fieldful unboxed data inside a pair behind an applied spec function resolves to
    # {:pair, {:data, "UVal"}, :f32} across IR, Rep, and Rust, and is refused as c:unboxed in C.
    uval_pair_src = """
    def PairOf : spec Π (X : Type) → Π (Y : Type) → Type := λ (X : Type) → λ (Y : Type) → X × Y
    unboxed data UVal : Type where
      mkUVal : U32 → UVal
    def PairUValF : spec Type := PairOf UVal F32
    data D_pair_uval_f32 : Type where
      c_pair_uval_f32 : PairUValF → D_pair_uval_f32
    def p_pair_uval_f32 : run Π (d : D_pair_uval_f32) → PairUValF :=
      λ (d : D_pair_uval_f32) → match d motive (λ _ → PairUValF) | c_pair_uval_f32 v => v
    """

    {:ok, uvp_parsed} = Muro.Parser.parse(uval_pair_src)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(uvp_parsed))
    uvp_book = uvp_parsed |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    assert {:ok, [uvp_fun]} = Muro.IR.elaborate(uvp_book, refuse_f32: false)
    assert uvp_fun.ret == {:pair, {:data, "UVal"}, :f32}

    assert {:boxed, [{"c_pair_uval_f32", [{"_", {:pair, {:data, "UVal"}, :f32}, :live}]}]} =
             Muro.IR.Rep.of_book(uvp_book)["D_pair_uval_f32"]

    assert {:ok, rs_uvp} = Muro.Emit.Rust.outline(uvp_book, "uvp")

    assert Enum.find(rs_uvp.layouts, &(&1.name == "D_pair_uval_f32")).constructors == [
             %{name: "c_pair_uval_f32", tag: 0, fields: [{:pair, {:data, "UVal"}, :f32}]}
           ]

    assert {:error, "c:unboxed: run p_pair_uval_f32: unboxed value in a pair"} =
             Muro.IR.Rep.check([uvp_fun], uvp_book)

    assert {:error, "c:unboxed: run p_pair_uval_f32: unboxed value in a pair"} =
             Muro.Emit.C.outline(uvp_book, "uvp")

    # Polymorphic Opt under shadowed parameter (both beta and applied OptOf) resolves identically
    # to {:opt, :opaque} across IR, Rep, C.outline, and Rust, and C.prepare refuses polymorphic Opt.
    poly_opt_src = """
    def A : spec Type := F32
    def OptOf : spec Π (X : Type) → Type := λ (X : Type) → Opt X

    data D_param_opt_beta (A : Type) : Type where
      c_param_opt_beta : Opt ((λ (X : Type) → X) A) → D_param_opt_beta A

    data D_param_opt_shadow (A : Type) : Type where
      c_param_opt_shadow : OptOf A → D_param_opt_shadow A

    def p_param_opt_beta : run Π (- A : Type) → Π (d : D_param_opt_beta A) → Opt ((λ (X : Type) → X) A) :=
      λ (- A : Type) → λ (d : D_param_opt_beta A) →
        match d motive (λ _ → Opt ((λ (X : Type) → X) A)) | c_param_opt_beta v => v

    def p_param_opt_shadow : run Π (- A : Type) → Π (d : D_param_opt_shadow A) → OptOf A :=
      λ (- A : Type) → λ (d : D_param_opt_shadow A) →
        match d motive (λ _ → OptOf A) | c_param_opt_shadow v => v
    """

    {:ok, po_parsed} = Muro.Parser.parse(poly_opt_src)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(po_parsed))
    po_book = po_parsed |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    assert {:ok, po_funs} = Muro.IR.elaborate(po_book, refuse_f32: false)
    po_reps = Muro.IR.Rep.of_book(po_book)
    assert {:ok, po_cout} = Muro.Emit.C.outline(po_book, "po")
    assert {:ok, po_rsout} = Muro.Emit.Rust.outline(po_book, "po")
    assert {:ok, _} = Muro.Emit.Rust.render(po_book, "po")

    for {dname, fname} <- [
          {"D_param_opt_beta", "p_param_opt_beta"},
          {"D_param_opt_shadow", "p_param_opt_shadow"}
        ] do
      assert {:boxed, [{_, [{"_", {:opt, :opaque}, :live}]}]} = po_reps[dname]
      assert Enum.find(po_funs, &(&1.name == fname)).ret == {:opt, :opaque}
      d_decl = Enum.find(po_book, &(Map.get(&1, :kind) == :data and &1.name == dname))
      [ctor] = d_decl.ctors

      assert Enum.map(Muro.Emit.C.ctor_field_ctypes(d_decl, ctor, po_book, ""), &String.trim/1) ==
               ["muro__opt_opaque"]

      assert hd(Enum.find(po_cout.layouts, &(&1.name == dname)).constructors).fields == [
               {:opt, :opaque}
             ]

      assert hd(Enum.find(po_rsout.layouts, &(&1.name == dname)).constructors).fields == [
               {:opt, :opaque}
             ]
    end

    assert {:error, "c:unsupported: run p_param_opt_beta: Opt of polymorphic payload"} =
             Muro.Emit.C.prepare(po_book, "po")
  end

  test "constructed values stored through normalized spec-alias, spec-function, and beta field heads round-trip on C, Rust, and Cortex-M4F" do
    # Book A: all non-stream normalized heads (Opt F32 wsome/wnone, pairs, nested Opt-in-Pair,
    # boxed/multi-ctor data, and shadowed parameters) executed on C, Rust, and QEMU Cortex-M4F
    # (:alloc and :slots).
    src = """
    def A : spec Type := F32
    def S1 : spec Type := A
    def S2 : spec Type := S1
    def Id : spec Π (X : Type) → Type := λ (X : Type) → X
    def K : spec Π (X : Type) → Π (Y : Type) → Type := λ (X : Type) → λ (Y : Type) → X
    def ConstOptA : spec Π (X : Type) → Type := λ (X : Type) → Opt A
    def OptOf : spec Π (X : Type) → Type := λ (X : Type) → Opt X
    def PairOf : spec Π (X : Type) → Π (Y : Type) → Type := λ (X : Type) → λ (Y : Type) → X × Y
    def Apply : spec Π (F : Π (X : Type) → Type) → Π (T : Type) → Type :=
      λ (F : Π (X : Type) → Type) → λ (T : Type) → F T

    def OptF : spec Type := Opt F32
    def OptF2 : spec Type := OptF
    def PairF : spec Type := F32 × F32
    def PairF2 : spec Type := PairF
    def PairOptF : spec Type := (Opt F32) × F32

    data BoxF : Type where
      boxF : F32 → BoxF

    data MultiF : Type where
      mfEmpty : MultiF
      mfVal : F32 → MultiF

    def BoxFAlias : spec Type := BoxF
    def BoxFAlias2 : spec Type := BoxFAlias
    def MultiFAlias : spec Type := MultiF

    data HoldOptDirect : Type where
      hod : Opt F32 → HoldOptDirect

    data HoldOptAlias : Type where
      hoa : OptF → HoldOptAlias

    data HoldOptChain : Type where
      hoc : OptF2 → HoldOptChain

    data HoldOptFn : Type where
      hof : OptOf S2 → HoldOptFn

    data HoldOptHO : Type where
      hoho : Apply OptOf S2 → HoldOptHO

    data HoldOptK : Type where
      hok : K OptF Nat → HoldOptK

    data HoldOptBeta : Type where
      hob : (λ (X : Type) → X) (Opt F32) → HoldOptBeta

    data HoldOptBetaHO : Type where
      hobh : (λ (F : Π (Y : Type) → Type) → F S2) (λ (Y : Type) → Opt Y) → HoldOptBetaHO

    data HoldPairDirect : Type where
      hpd : F32 × F32 → HoldPairDirect

    data HoldPairAlias : Type where
      hpa : PairF2 → HoldPairAlias

    data HoldPairMix : Type where
      hpm : PairOf F32 U32 → HoldPairMix

    data HoldPairBeta : Type where
      hpb : (λ (X : Type) → X) (F32 × F32) → HoldPairBeta

    data HoldPairOpt : Type where
      hpo : PairOptF → HoldPairOpt

    data HoldBoxAlias : Type where
      hba : BoxFAlias2 → HoldBoxAlias

    data HoldBoxFn : Type where
      hbf : Id BoxF → HoldBoxFn

    data HoldBoxBeta : Type where
      hbb : (λ (X : Type) → X) BoxF → HoldBoxBeta

    data HoldMultiAlias : Type where
      hma : MultiFAlias → HoldMultiAlias

    data ShadowParam (A : Type) : Type where
      mkSP : (λ (X : Type) → X) A → ShadowParam A

    data ShadowPair (A : Type) : Type where
      mkSPair : PairOf A F32 → ShadowPair A

    data ShadowOptTop (A : Type) : Type where
      mkSOT : ConstOptA A → ShadowOptTop A

    def noneOptF : run Opt F32 := wnone

    def mkHODSome : run Π (x : F32) → HoldOptDirect := λ (x : F32) → hod (wsome x)
    def mkHODNone : run HoldOptDirect := hod wnone
    def mkHOASome : run Π (x : F32) → HoldOptAlias := λ (x : F32) → hoa (wsome x)
    def mkHOANone : run HoldOptAlias := hoa wnone
    def mkHOCSome : run Π (x : F32) → HoldOptChain := λ (x : F32) → hoc (wsome x)
    def mkHOCNone : run HoldOptChain := hoc wnone
    def mkHOFSome : run Π (x : F32) → HoldOptFn := λ (x : F32) → hof (wsome x)
    def mkHOFNone : run HoldOptFn := hof wnone
    def mkHOHOSome : run Π (x : F32) → HoldOptHO := λ (x : F32) → hoho (wsome x)
    def mkHOKSome : run Π (x : F32) → HoldOptK := λ (x : F32) → hok (wsome x)
    def mkHOBSome : run Π (x : F32) → HoldOptBeta := λ (x : F32) → hob (wsome x)
    def mkHOBNone : run HoldOptBeta := hob wnone
    def mkHOBHSome : run Π (x : F32) → HoldOptBetaHO := λ (x : F32) → hobh (wsome x)
    def mkHPD : run Π (+x : F32) → HoldPairDirect := λ (+x : F32) → hpd (x, fadd x (f32 1.0))
    def mkHPA : run Π (+x : F32) → HoldPairAlias := λ (+x : F32) → hpa (x, fmul x (f32 2.0))
    def mkHPM : run Π (x : F32) → HoldPairMix := λ (x : F32) → hpm (x, toU32 41)
    def mkHPB : run Π (+x : F32) → HoldPairBeta := λ (+x : F32) → hpb (x, fsub x (f32 0.5))
    def mkHPOSome : run Π (x : F32) → HoldPairOpt := λ (x : F32) → hpo (wsome x, f32 2.0)
    def mkHPONone : run Π (x : F32) → HoldPairOpt := λ (x : F32) → hpo (noneOptF, x)
    def mkHBA : run Π (x : F32) → HoldBoxAlias := λ (x : F32) → hba (boxF x)
    def mkHBF : run Π (x : F32) → HoldBoxFn := λ (x : F32) → hbf (boxF x)
    def mkHBB : run Π (x : F32) → HoldBoxBeta := λ (x : F32) → hbb (boxF x)
    def mkHMAVal : run Π (x : F32) → HoldMultiAlias := λ (x : F32) → hma (mfVal x)
    def mkHMAEmpty : run HoldMultiAlias := hma mfEmpty
    def mkSPNat : run Π (n : Nat) → ShadowParam Nat := λ (n : Nat) → mkSP n
    def mkSPairNat : run Π (n : Nat) → Π (x : F32) → ShadowPair Nat := λ (n : Nat) → λ (x : F32) → mkSPair (n, x)
    def mkSOTSome : run Π (x : F32) → ShadowOptTop Nat := λ (x : F32) → mkSOT (wsome x)
    def mkSOTNone : run ShadowOptTop Nat := mkSOT wnone

    def useOptDirectSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHODSome x motive (λ _ → F32)
          | hod o => (match o motive (λ _ → F32) | wsome y => fadd y (f32 1.0) | wnone => f32 0.0)

    def useOptDirectNone : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHODNone motive (λ _ → F32)
          | hod o => (match o motive (λ _ → F32) | wsome y => y | wnone => fneg x)

    def useOptAliasSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHOASome x motive (λ _ → F32)
          | hoa o => (match o motive (λ _ → F32) | wsome y => y | wnone => f32 0.0)

    def useOptAliasNone : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHOANone motive (λ _ → F32)
          | hoa o => (match o motive (λ _ → F32) | wsome y => y | wnone => fsub x (f32 0.5))

    def useOptChainSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHOCSome x motive (λ _ → F32)
          | hoc o => (match o motive (λ _ → F32) | wsome y => fmul y (f32 2.0) | wnone => f32 0.0)

    def useOptChainNone : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHOCNone motive (λ _ → F32)
          | hoc o => (match o motive (λ _ → F32) | wsome y => y | wnone => fadd x (f32 2.0))

    def useOptFnSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHOFSome x motive (λ _ → F32)
          | hof o => (match o motive (λ _ → F32) | wsome y => fadd y (f32 0.25) | wnone => f32 0.0)

    def useOptFnNone : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHOFNone motive (λ _ → F32)
          | hof o => (match o motive (λ _ → F32) | wsome y => y | wnone => fmul x (f32 0.5))

    def useOptHOSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHOHOSome x motive (λ _ → F32)
          | hoho o => (match o motive (λ _ → F32) | wsome y => fadd y (f32 3.0) | wnone => f32 0.0)

    def useOptKSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHOKSome x motive (λ _ → F32)
          | hok o => (match o motive (λ _ → F32) | wsome y => fsub y (f32 0.25) | wnone => f32 0.0)

    def useOptBetaSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHOBSome x motive (λ _ → F32)
          | hob o => (match o motive (λ _ → F32) | wsome y => fmul y (f32 3.0) | wnone => f32 0.0)

    def useOptBetaNone : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHOBNone motive (λ _ → F32)
          | hob o => (match o motive (λ _ → F32) | wsome y => y | wnone => fadd x (f32 4.0))

    def useOptBetaHOSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHOBHSome x motive (λ _ → F32)
          | hobh o => (match o motive (λ _ → F32) | wsome y => fadd y (f32 5.0) | wnone => f32 0.0)

    def usePairDirect : run Π (+x : F32) → F32 :=
      λ (+x : F32) →
        match mkHPD x motive (λ _ → F32)
          | hpd p => let (u, v) = p in fadd u v

    def usePairAlias : run Π (+x : F32) → F32 :=
      λ (+x : F32) →
        match mkHPA x motive (λ _ → F32)
          | hpa p => let (u, v) = p in fadd u v

    def usePairMix : run Π (x : F32) → U32 :=
      λ (x : F32) →
        match mkHPM x motive (λ _ → U32)
          | hpm p => let (_f, w) = p in addi w (toU32 1)

    def usePairBeta : run Π (+x : F32) → F32 :=
      λ (+x : F32) →
        match mkHPB x motive (λ _ → F32)
          | hpb p => let (u, v) = p in fadd u v

    def usePairOptSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHPOSome x motive (λ _ → F32)
          | hpo p =>
            let (o, y) = p in
            (match o motive (λ _ → F32) | wsome z => fadd z y | wnone => y)

    def usePairOptNone : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHPONone x motive (λ _ → F32)
          | hpo p =>
            let (o, y) = p in
            (match o motive (λ _ → F32) | wsome z => fadd z y | wnone => fmul y (f32 2.0))

    def useBoxAlias : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHBA x motive (λ _ → F32)
          | hba b => (match b motive (λ _ → F32) | boxF y => fadd y (f32 1.0))

    def useBoxFn : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHBF x motive (λ _ → F32)
          | hbf b => (match b motive (λ _ → F32) | boxF y => fadd y (f32 2.0))

    def useBoxBeta : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHBB x motive (λ _ → F32)
          | hbb b => (match b motive (λ _ → F32) | boxF y => fadd y (f32 3.0))

    def useMultiVal : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHMAVal x motive (λ _ → F32)
          | hma m => (match m motive (λ _ → F32) | mfEmpty => f32 0.0 | mfVal y => fadd y (f32 6.0))

    def useMultiEmpty : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHMAEmpty motive (λ _ → F32)
          | hma m => (match m motive (λ _ → F32) | mfEmpty => fneg x | mfVal y => y)

    def useShadowNat : run Π (n : Nat) → Nat :=
      λ (n : Nat) →
        match mkSPNat n motive (λ _ → Nat)
          | mkSP k => suc k

    def useShadowPairNat : run Π (n : Nat) → Π (x : F32) → Nat :=
      λ (n : Nat) → λ (x : F32) →
        match mkSPairNat n x motive (λ _ → Nat)
          | mkSPair p => let (k, _f) = p in suc k

    def useShadowPairF32 : run Π (n : Nat) → Π (x : F32) → F32 :=
      λ (n : Nat) → λ (x : F32) →
        match mkSPairNat n x motive (λ _ → F32)
          | mkSPair p => let (_k, f) = p in fadd f (f32 7.0)

    def useShadowOptTopSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkSOTSome x motive (λ _ → F32)
          | mkSOT o => (match o motive (λ _ → F32) | wsome y => fadd y (f32 8.0) | wnone => f32 0.0)

    def useShadowOptTopNone : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkSOTNone motive (λ _ → F32)
          | mkSOT o => (match o motive (λ _ → F32) | wsome y => y | wnone => fadd x (f32 9.0))
    """

    # Separate book for Opt BoxF, Stream F32, and mixed pairs containing Opt BoxF and Opt U32
    # (C + Rust + IR.Eval; Cortex-M asm does not emit streams or Opt of boxed data).
    opt_box_and_stream_src = """
    ν Stream (A : Type) : Type where
      uncons : Stream A → A × Stream A

    data BoxF : Type where
      boxF : F32 → BoxF

    def PairOf : spec Π (X : Type) → Π (Y : Type) → Type := λ (X : Type) → λ (Y : Type) → X × Y
    def OptBoxF : spec Type := Opt BoxF
    def StreamF : spec Type := Stream F32
    def PairOptBoxF : spec Type := PairOf (Opt BoxF) F32
    def PairOptU32F : spec Type := PairOf (Opt U32) F32

    data HoldOptBox : Type where
      hobox : OptBoxF → HoldOptBox

    data HoldOptBoxBeta : Type where
      hoboxb : (λ (X : Type) → X) (Opt BoxF) → HoldOptBoxBeta

    data HoldStreamDirect : Type where
      hsd : Stream F32 → HoldStreamDirect

    data HoldStreamAlias : Type where
      hsa : StreamF → HoldStreamAlias

    data HoldStreamBeta : Type where
      hsb : (λ (X : Type) → X) (Stream F32) → HoldStreamBeta

    data HoldPairOptBox : Type where
      hpob : PairOptBoxF → HoldPairOptBox

    data HoldPairOptU32 : Type where
      hpou : PairOptU32F → HoldPairOptU32

    def mkHoboxSome : run Π (x : F32) → HoldOptBox := λ (x : F32) → hobox (wsome (boxF x))
    def mkHoboxNone : run HoldOptBox := hobox wnone
    def mkHoboxBetaSome : run Π (x : F32) → HoldOptBoxBeta := λ (x : F32) → hoboxb (wsome (boxF x))
    def mkHsd : run Π (x : F32) → HoldStreamDirect :=
      λ (x : F32) → hsd (unfold x (λ (+ s : F32) → (s, fadd s (f32 1.0))))
    def mkHsa : run Π (x : F32) → HoldStreamAlias :=
      λ (x : F32) → hsa (unfold x (λ (+ s : F32) → (s, fadd s (f32 2.0))))
    def mkHsb : run Π (x : F32) → HoldStreamBeta :=
      λ (x : F32) → hsb (unfold x (λ (+ s : F32) → (s, fadd s (f32 4.0))))
    def mkHpobSome : run Π (x : F32) → HoldPairOptBox :=
      λ (x : F32) → hpob (wsome (boxF x), f32 3.0)
    def mkHpouSome : run Π (x : F32) → HoldPairOptU32 :=
      λ (x : F32) → hpou (wsome (toU32 7), x)

    def useOptBoxSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHoboxSome x motive (λ _ → F32)
          | hobox o =>
            (match o motive (λ _ → F32)
              | wsome b => (match b motive (λ _ → F32) | boxF y => fadd y (f32 1.0))
              | wnone => f32 0.0)

    def useOptBoxNone : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHoboxNone motive (λ _ → F32)
          | hobox o =>
            (match o motive (λ _ → F32)
              | wsome b => (match b motive (λ _ → F32) | boxF y => y)
              | wnone => fneg x)

    def useOptBoxBetaSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHoboxBetaSome x motive (λ _ → F32)
          | hoboxb o =>
            (match o motive (λ _ → F32)
              | wsome b => (match b motive (λ _ → F32) | boxF y => fadd y (f32 2.0))
              | wnone => f32 0.0)

    def useStreamDirect : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHsd x motive (λ _ → F32)
          | hsd st =>
            let (h0, t0) = uncons st in
            let (h1, _t1) = uncons t0 in
            fadd h0 h1

    def useStreamAlias : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHsa x motive (λ _ → F32)
          | hsa st =>
            let (h0, t0) = uncons st in
            let (h1, _t1) = uncons t0 in
            fadd h0 h1

    def useStreamBeta : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHsb x motive (λ _ → F32)
          | hsb st =>
            let (h0, t0) = uncons st in
            let (h1, _t1) = uncons t0 in
            fadd h0 h1

    def usePairOptBox : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHpobSome x motive (λ _ → F32)
          | hpob p =>
            let (o, y) = p in
            (match o motive (λ _ → F32)
              | wsome b => (match b motive (λ _ → F32) | boxF z => fadd z y)
              | wnone => y)

    def usePairOptU32 : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkHpouSome x motive (λ _ → F32)
          | hpou p =>
            let (o, y) = p in
            (match o motive (λ _ → F32)
              | wsome k => (match eqi k (toU32 7) motive (λ _ → F32) | wtrue => fadd y (f32 10.0) | wfalse => f32 0.0)
              | wnone => f32 0.0)
    """

    {:ok, parsed} = Muro.Parser.parse(src)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(parsed))
    book = parsed |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    {:ok, ir} = Muro.IR.elaborate(book, refuse_f32: false)
    x_bits = 0x3FC00000

    f32_calls = [
      "useOptDirectSome",
      "useOptDirectNone",
      "useOptAliasSome",
      "useOptAliasNone",
      "useOptChainSome",
      "useOptChainNone",
      "useOptFnSome",
      "useOptFnNone",
      "useOptHOSome",
      "useOptKSome",
      "useOptBetaSome",
      "useOptBetaNone",
      "useOptBetaHOSome",
      "usePairDirect",
      "usePairAlias",
      "usePairBeta",
      "usePairOptSome",
      "usePairOptNone",
      "useBoxAlias",
      "useBoxFn",
      "useBoxBeta",
      "useMultiVal",
      "useMultiEmpty",
      "useShadowOptTopSome",
      "useShadowOptTopNone"
    ]

    expected_f32 =
      Enum.map(f32_calls, fn name ->
        assert {:ok, {:f32, bits}} = Muro.IR.Eval.call(ir, name, [{:f32, x_bits}])
        bits
      end)

    assert {:ok, {:word, :u32, exp_mix}} = Muro.IR.Eval.call(ir, "usePairMix", [{:f32, x_bits}])
    assert exp_mix == 42

    assert {:ok, {:nat, exp_sh_nat}} = Muro.IR.Eval.call(ir, "useShadowNat", [{:nat, 41}])
    assert exp_sh_nat == 42

    assert {:ok, {:nat, exp_sp_nat}} =
             Muro.IR.Eval.call(ir, "useShadowPairNat", [{:nat, 41}, {:f32, x_bits}])

    assert exp_sp_nat == 42

    assert {:ok, {:f32, exp_sp_f32}} =
             Muro.IR.Eval.call(ir, "useShadowPairF32", [{:nat, 41}, {:f32, x_bits}])

    expected_all = expected_f32 ++ [exp_mix, exp_sh_nat, exp_sp_nat, exp_sp_f32]

    # 1) C: compile with -Wall -Wextra -Werror -std=c11 -O2 and execute.
    dir = tmp_dir!("norm-heads-spec")
    assert {:ok, h, c, _} = Muro.Emit.C.prepare(book, "norm_spec")
    assert h =~ "muro__opt_f32"
    refute h =~ "muro__opt_opaque"
    File.write!(Path.join(dir, "norm_spec.h"), h)
    File.write!(Path.join(dir, "norm_spec.c"), c)

    c_f32_prints =
      Enum.map_join(f32_calls, "\n", fn name ->
        "  printf(\"%08x\\n\", f2u(#{name}(x)));"
      end)

    c_main = """
    #include <stdio.h>
    #include <stdint.h>
    #include <string.h>
    #include "norm_spec.h"

    static uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
    static float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

    int main(void) {
      float x = u2f(0x#{hex8(x_bits)}u);
    #{c_f32_prints}
      printf("%08x\\n", (unsigned)usePairMix(x));
      printf("%08x\\n", (unsigned)useShadowNat((muro__nat)41));
      printf("%08x\\n", (unsigned)useShadowPairNat((muro__nat)41, x));
      printf("%08x\\n", f2u(useShadowPairF32((muro__nat)41, x)));
      return 0;
    }
    """

    File.write!(Path.join(dir, "main.c"), c_main)

    {cout, cst} =
      System.cmd(
        cc_bin!(),
        [
          "-O2",
          "-std=c11",
          "-Wall",
          "-Wextra",
          "-Werror",
          "norm_spec.c",
          "main.c",
          "-o",
          "c_bin"
        ],
        cd: dir,
        stderr_to_stdout: true
      )

    assert cst == 0, "C compile failed:\n#{cout}"
    {c_out, c_st} = System.cmd(Path.join(dir, "c_bin"), [], cd: dir, stderr_to_stdout: true)
    assert c_st == 0, c_out
    assert parse_hex_lines(c_out) == expected_all

    # 2) Rust: compile with -O -F unsafe_code -D warnings, rustfmt check, and execute without SIGABRT.
    assert {:ok, rs} = Muro.Emit.Rust.render(book, "norm_spec")
    assert rs =~ "Option<f32>"
    refute rs =~ "Option<muro__Erased>"
    assert_rustfmt_clean!(rs, "2021", "norm_spec")
    assert_rustfmt_clean!(rs, "2024", "norm_spec")
    File.write!(Path.join(dir, "norm_spec.rs"), rs)

    rs_f32_prints =
      Enum.map_join(f32_calls, "\n", fn name ->
        "    println!(\"{:08x}\", norm_spec::#{name}(x).to_bits());"
      end)

    rs_main = """
    mod norm_spec;
    fn main() {
        let x = f32::from_bits(0x#{hex8(x_bits)}u32);
    #{rs_f32_prints}
        println!("{:08x}", norm_spec::usePairMix(x));
        println!("{:08x}", norm_spec::useShadowNat(41u64));
        println!("{:08x}", norm_spec::useShadowPairNat(41u64, x));
        println!("{:08x}", norm_spec::useShadowPairF32(41u64, x).to_bits());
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
    assert parse_hex_lines(rs_out) == expected_all

    # 3) Cortex-M4F (QEMU): execute on both :alloc and :slots lowerings.
    for lowering <- [:alloc, :slots] do
      qdir = tmp_dir!("qemu-norm-spec-#{lowering}")

      assert {:ok, asm} =
               Muro.Emit.Asm.render(book, "norm_spec", cpu: :cortex_m4f, lowering: lowering)

      File.write!(Path.join(qdir, "norm_spec.s"), asm)
      File.write!(Path.join(qdir, "link.ld"), qemu_linker_script())

      asm_f32_calls =
        Enum.map_join(f32_calls, "\n", fn name ->
          """
            ldr r0, =0x#{hex8(x_bits)}
            vmov s0, r0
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

      #{asm_f32_calls}
        ldr r0, =0x#{hex8(x_bits)}
        vmov s0, r0
        bl usePairMix
        bl print_hex

        movs r0, #41
        movs r1, #0
        bl useShadowNat
        bl print_hex

        movs r0, #41
        movs r1, #0
        ldr r2, =0x#{hex8(x_bits)}
        vmov s0, r2
        bl useShadowPairNat
        bl print_hex

        movs r0, #41
        movs r1, #0
        ldr r2, =0x#{hex8(x_bits)}
        vmov s0, r2
        bl useShadowPairF32
        vmov r0, s0
        bl print_hex

        movs r0, #0x18
        ldr r1, =0x20026
        bkpt #0xAB
      .Lhalt:
        b .Lhalt

      #{qemu_print_hex_asm()}
      """

      File.write!(Path.join(qdir, "harness.s"), harness)
      assemble_vfp!(qdir, "cortex-m4", "norm_spec.s")
      assemble_vfp!(qdir, "cortex-m4", "harness.s")

      {ld_out, ld_st} =
        System.cmd(
          tool!("arm-none-eabi-ld"),
          ["-T", "link.ld", "--nmagic", "-o", "prog.elf", "harness.o", "norm_spec.o"],
          cd: qdir,
          stderr_to_stdout: true
        )

      assert ld_st == 0, ld_out
      {qout, qst} = qemu_run!(qdir, "mps2-an386")
      assert qst == 0, qout
      assert parse_hex_lines(qout) == expected_all
    end

    # 4) Opt BoxF and Stream F32 (direct, alias, nu, beta) on C, Rust, and IR.Eval.
    {:ok, p_obs} = Muro.Parser.parse(opt_box_and_stream_src)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(p_obs))
    b_obs = p_obs |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, ir_obs} = Muro.IR.elaborate(b_obs, refuse_f32: false)

    obs_calls = [
      "useOptBoxSome",
      "useOptBoxNone",
      "useOptBoxBetaSome",
      "useStreamDirect",
      "useStreamAlias",
      "useStreamBeta",
      "usePairOptBox",
      "usePairOptU32"
    ]

    exp_obs =
      Enum.map(obs_calls, fn name ->
        assert {:ok, {:f32, bits}} = Muro.IR.Eval.call(ir_obs, name, [{:f32, x_bits}])
        bits
      end)

    obs_dir = tmp_dir!("norm-heads-obs")
    assert {:ok, h_obs, c_obs, _} = Muro.Emit.C.prepare(b_obs, "norm_obs")
    assert h_obs =~ "muro__opt_d_BoxF"
    refute h_obs =~ "muro__opt_opaque"
    File.write!(Path.join(obs_dir, "norm_obs.h"), h_obs)
    File.write!(Path.join(obs_dir, "norm_obs.c"), c_obs)

    c_obs_prints =
      Enum.map_join(obs_calls, "\n", fn name ->
        "  printf(\"%08x\\n\", f2u(#{name}(x)));"
      end)

    File.write!(Path.join(obs_dir, "main.c"), """
    #include <stdio.h>
    #include <stdint.h>
    #include <string.h>
    #include "norm_obs.h"

    static uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
    static float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

    int main(void) {
      float x = u2f(0x#{hex8(x_bits)}u);
    #{c_obs_prints}
      return 0;
    }
    """)

    {cout2, cst2} =
      System.cmd(
        cc_bin!(),
        ["-O2", "-std=c11", "-Wall", "-Wextra", "-Werror", "norm_obs.c", "main.c", "-o", "c_bin"],
        cd: obs_dir,
        stderr_to_stdout: true
      )

    assert cst2 == 0, "C compile (Opt BoxF / Stream) failed:\n#{cout2}"

    {c_out2, c_st2} =
      System.cmd(Path.join(obs_dir, "c_bin"), [], cd: obs_dir, stderr_to_stdout: true)

    assert c_st2 == 0, c_out2
    assert parse_hex_lines(c_out2) == exp_obs

    assert {:ok, rs_obs} = Muro.Emit.Rust.render(b_obs, "norm_obs")
    assert rs_obs =~ "Option<BoxF>"
    refute rs_obs =~ "Option<muro__Erased>"
    assert_rustfmt_clean!(rs_obs, "2021", "norm_obs")
    assert_rustfmt_clean!(rs_obs, "2024", "norm_obs")
    File.write!(Path.join(obs_dir, "norm_obs.rs"), rs_obs)

    rs_obs_prints =
      Enum.map_join(obs_calls, "\n", fn name ->
        "    println!(\"{:08x}\", norm_obs::#{name}(x).to_bits());"
      end)

    File.write!(Path.join(obs_dir, "main.rs"), """
    mod norm_obs;
    fn main() {
        let x = f32::from_bits(0x#{hex8(x_bits)}u32);
    #{rs_obs_prints}
    }
    """)

    {rout2, rst2} =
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
        cd: obs_dir,
        stderr_to_stdout: true
      )

    assert rst2 == 0, "Rust compile (Opt BoxF / Stream) failed:\n#{rout2}"

    {rs_out2, rs_st2} =
      System.cmd(Path.join(obs_dir, "rs_bin"), [], cd: obs_dir, stderr_to_stdout: true)

    assert rs_st2 == 0, "Rust binary (Opt BoxF / Stream) failed (status #{rs_st2}):\n#{rs_out2}"
    assert parse_hex_lines(rs_out2) == exp_obs
  end

  test "constructed values stored through beta-redex field heads in a zero-spec book round-trip on C, Rust, and Cortex-M4F" do
    # Book with ZERO top-level spec definitions: exercises beta-redexes to Opt F32 (wsome and wnone),
    # higher-order beta Opt, Pair, Opt-in-Pair, boxed/multi-ctor data, and shadowed parameters.
    src = """
    data NBoxF : Type where
      mkNBox : F32 → NBoxF

    data NMultiF : Type where
      nmEmpty : NMultiF
      nmVal : F32 → NMultiF

    data BO : Type where
      mkBO : (λ (X : Type) → X) (Opt F32) → BO

    data BOHO : Type where
      mkBOHO : (λ (F : Π (Y : Type) → Type) → F F32) (λ (Y : Type) → Opt Y) → BOHO

    data BP : Type where
      mkBP : (λ (X : Type) → X) (F32 × F32) → BP

    data BPO : Type where
      mkBPO : (λ (X : Type) → X) ((Opt F32) × F32) → BPO

    data BB : Type where
      mkBB : (λ (X : Type) → X) NBoxF → BB

    data BM : Type where
      mkBM : (λ (X : Type) → X) NMultiF → BM

    data NShadow (X : Type) : Type where
      mkNS : (λ (Y : Type) → Y) X → NShadow X

    data NShadowPair (X : Type) : Type where
      mkNSP : (λ (Z : Type) → Z × F32) X → NShadowPair X

    def noneF : run Opt F32 := wnone

    def holdBOSome : run Π (x : F32) → BO := λ (x : F32) → mkBO (wsome x)
    def holdBONone : run BO := mkBO wnone
    def holdBOHOSome : run Π (x : F32) → BOHO := λ (x : F32) → mkBOHO (wsome x)
    def holdBOHONone : run BOHO := mkBOHO wnone
    def holdBP : run Π (+x : F32) → BP := λ (+x : F32) → mkBP (x, fadd x (f32 2.0))
    def holdBPOSome : run Π (x : F32) → BPO := λ (x : F32) → mkBPO (wsome x, f32 3.0)
    def holdBPONone : run Π (x : F32) → BPO := λ (x : F32) → mkBPO (noneF, x)
    def holdBB : run Π (x : F32) → BB := λ (x : F32) → mkBB (mkNBox x)
    def holdBMVal : run Π (x : F32) → BM := λ (x : F32) → mkBM (nmVal x)
    def holdBMEmpty : run BM := mkBM nmEmpty
    def holdNS : run Π (n : Nat) → NShadow Nat := λ (n : Nat) → mkNS n
    def holdNSP : run Π (n : Nat) → Π (x : F32) → NShadowPair Nat := λ (n : Nat) → λ (x : F32) → mkNSP (n, x)

    def useBOSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match holdBOSome x motive (λ _ → F32)
          | mkBO o => (match o motive (λ _ → F32) | wsome y => y | wnone => f32 0.0)

    def useBONone : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match holdBONone motive (λ _ → F32)
          | mkBO o => (match o motive (λ _ → F32) | wsome y => y | wnone => fadd x (f32 1.0))

    def useBOHOSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match holdBOHOSome x motive (λ _ → F32)
          | mkBOHO o => (match o motive (λ _ → F32) | wsome y => fmul y (f32 2.0) | wnone => f32 0.0)

    def useBOHONone : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match holdBOHONone motive (λ _ → F32)
          | mkBOHO o => (match o motive (λ _ → F32) | wsome y => y | wnone => fsub x (f32 0.5))

    def useBP : run Π (+x : F32) → F32 :=
      λ (+x : F32) →
        match holdBP x motive (λ _ → F32)
          | mkBP p => let (u, v) = p in fadd u v

    def useBPOSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match holdBPOSome x motive (λ _ → F32)
          | mkBPO p =>
            let (o, y) = p in
            (match o motive (λ _ → F32) | wsome z => fadd z y | wnone => y)

    def useBPONone : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match holdBPONone x motive (λ _ → F32)
          | mkBPO p =>
            let (o, y) = p in
            (match o motive (λ _ → F32) | wsome z => fadd z y | wnone => fmul y (f32 4.0))

    def useBB : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match holdBB x motive (λ _ → F32)
          | mkBB b => (match b motive (λ _ → F32) | mkNBox y => fadd y (f32 5.0))

    def useBMVal : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match holdBMVal x motive (λ _ → F32)
          | mkBM m => (match m motive (λ _ → F32) | nmEmpty => f32 0.0 | nmVal y => fadd y (f32 6.0))

    def useBMEmpty : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match holdBMEmpty motive (λ _ → F32)
          | mkBM m => (match m motive (λ _ → F32) | nmEmpty => fneg x | nmVal y => y)

    def useNShadowNat : run Π (n : Nat) → Nat :=
      λ (n : Nat) →
        match holdNS n motive (λ _ → Nat)
          | mkNS k => suc k

    def useNShadowPairNat : run Π (n : Nat) → Π (x : F32) → Nat :=
      λ (n : Nat) → λ (x : F32) →
        match holdNSP n x motive (λ _ → Nat)
          | mkNSP p => let (k, _f) = p in suc k

    def useNShadowPairF32 : run Π (n : Nat) → Π (x : F32) → F32 :=
      λ (n : Nat) → λ (x : F32) →
        match holdNSP n x motive (λ _ → F32)
          | mkNSP p => let (_k, f) = p in fadd f (f32 7.0)
    """

    {:ok, parsed} = Muro.Parser.parse(src)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(parsed))
    book = parsed |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    assert Muro.IR.spec_defs(book) == %{}

    reps = Muro.IR.Rep.of_book(book)
    assert {:boxed, [{"mkBO", [{"_", {:opt, :f32}, :live}]}]} = reps["BO"]
    assert {:boxed, [{"mkBOHO", [{"_", {:opt, :f32}, :live}]}]} = reps["BOHO"]
    assert {:boxed, [{"mkBP", [{"_", {:pair, :f32, :f32}, :live}]}]} = reps["BP"]
    assert {:boxed, [{"mkBPO", [{"_", {:pair, {:opt, :f32}, :f32}, :live}]}]} = reps["BPO"]
    assert {:boxed, [{"mkBB", [{"_", {:data, "NBoxF"}, :live}]}]} = reps["BB"]
    assert {:boxed, [{"mkBM", [{"_", {:data, "NMultiF"}, :live}]}]} = reps["BM"]
    assert {:boxed, [{"mkNS", [{"_", :opaque, :live}]}]} = reps["NShadow"]
    assert {:boxed, [{"mkNSP", [{"_", {:pair, :opaque, :f32}, :live}]}]} = reps["NShadowPair"]

    asm_ctx = %{reps: reps, fpu?: true, cpu: :cortex_m4f, heap?: false}
    assert Muro.Emit.AsmProto.shape({:data, "BB"}, asm_ctx) == {1, 4, :s1}

    {:ok, ir} = Muro.IR.elaborate(book, refuse_f32: false)
    x_bits = 0x3FC00000

    f32_calls = [
      "useBOSome",
      "useBONone",
      "useBOHOSome",
      "useBOHONone",
      "useBP",
      "useBPOSome",
      "useBPONone",
      "useBB",
      "useBMVal",
      "useBMEmpty"
    ]

    expected_f32 =
      Enum.map(f32_calls, fn name ->
        assert {:ok, {:f32, bits}} = Muro.IR.Eval.call(ir, name, [{:f32, x_bits}])
        bits
      end)

    assert {:ok, {:nat, exp_ns}} = Muro.IR.Eval.call(ir, "useNShadowNat", [{:nat, 41}])
    assert exp_ns == 42

    assert {:ok, {:nat, exp_nsp_nat}} =
             Muro.IR.Eval.call(ir, "useNShadowPairNat", [{:nat, 41}, {:f32, x_bits}])

    assert exp_nsp_nat == 42

    assert {:ok, {:f32, exp_nsp_f32}} =
             Muro.IR.Eval.call(ir, "useNShadowPairF32", [{:nat, 41}, {:f32, x_bits}])

    expected_all = expected_f32 ++ [exp_ns, exp_nsp_nat, exp_nsp_f32]

    # 1) C: compile and execute.
    dir = tmp_dir!("norm-heads-nospec")
    assert {:ok, h, c, _} = Muro.Emit.C.prepare(book, "norm_nospec")
    assert h =~ "muro__opt_f32"
    refute h =~ "muro__opt_opaque"
    File.write!(Path.join(dir, "norm_nospec.h"), h)
    File.write!(Path.join(dir, "norm_nospec.c"), c)

    c_f32_prints =
      Enum.map_join(f32_calls, "\n", fn name ->
        "  printf(\"%08x\\n\", f2u(#{name}(x)));"
      end)

    File.write!(Path.join(dir, "main.c"), """
    #include <stdio.h>
    #include <stdint.h>
    #include <string.h>
    #include "norm_nospec.h"

    static uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
    static float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

    int main(void) {
      float x = u2f(0x#{hex8(x_bits)}u);
    #{c_f32_prints}
      printf("%08x\\n", (unsigned)useNShadowNat((muro__nat)41));
      printf("%08x\\n", (unsigned)useNShadowPairNat((muro__nat)41, x));
      printf("%08x\\n", f2u(useNShadowPairF32((muro__nat)41, x)));
      return 0;
    }
    """)

    {cout, cst} =
      System.cmd(
        cc_bin!(),
        [
          "-O2",
          "-std=c11",
          "-Wall",
          "-Wextra",
          "-Werror",
          "norm_nospec.c",
          "main.c",
          "-o",
          "c_bin"
        ],
        cd: dir,
        stderr_to_stdout: true
      )

    assert cst == 0, "C compile failed:\n#{cout}"
    {c_out, c_st} = System.cmd(Path.join(dir, "c_bin"), [], cd: dir, stderr_to_stdout: true)
    assert c_st == 0, c_out
    assert parse_hex_lines(c_out) == expected_all

    # 2) Rust: compile, rustfmt, and execute without SIGABRT.
    assert {:ok, rs} = Muro.Emit.Rust.render(book, "norm_nospec")
    assert rs =~ "Option<f32>"
    refute rs =~ "Option<muro__Erased>"
    assert_rustfmt_clean!(rs, "2021", "norm_nospec")
    assert_rustfmt_clean!(rs, "2024", "norm_nospec")
    File.write!(Path.join(dir, "norm_nospec.rs"), rs)

    rs_f32_prints =
      Enum.map_join(f32_calls, "\n", fn name ->
        "    println!(\"{:08x}\", norm_nospec::#{name}(x).to_bits());"
      end)

    File.write!(Path.join(dir, "main.rs"), """
    mod norm_nospec;
    fn main() {
        let x = f32::from_bits(0x#{hex8(x_bits)}u32);
    #{rs_f32_prints}
        println!("{:08x}", norm_nospec::useNShadowNat(41u64));
        println!("{:08x}", norm_nospec::useNShadowPairNat(41u64, x));
        println!("{:08x}", norm_nospec::useNShadowPairF32(41u64, x).to_bits());
    }
    """)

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
    assert parse_hex_lines(rs_out) == expected_all

    # 3) Cortex-M4F (QEMU): execute on both :alloc and :slots lowerings.
    for lowering <- [:alloc, :slots] do
      qdir = tmp_dir!("qemu-norm-nospec-#{lowering}")

      assert {:ok, asm} =
               Muro.Emit.Asm.render(book, "norm_nospec", cpu: :cortex_m4f, lowering: lowering)

      File.write!(Path.join(qdir, "norm_nospec.s"), asm)
      File.write!(Path.join(qdir, "link.ld"), qemu_linker_script())

      asm_f32_calls =
        Enum.map_join(f32_calls, "\n", fn name ->
          """
            ldr r0, =0x#{hex8(x_bits)}
            vmov s0, r0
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

      #{asm_f32_calls}
        movs r0, #41
        movs r1, #0
        bl useNShadowNat
        bl print_hex

        movs r0, #41
        movs r1, #0
        ldr r2, =0x#{hex8(x_bits)}
        vmov s0, r2
        bl useNShadowPairNat
        bl print_hex

        movs r0, #41
        movs r1, #0
        ldr r2, =0x#{hex8(x_bits)}
        vmov s0, r2
        bl useNShadowPairF32
        vmov r0, s0
        bl print_hex

        movs r0, #0x18
        ldr r1, =0x20026
        bkpt #0xAB
      .Lhalt:
        b .Lhalt

      #{qemu_print_hex_asm()}
      """

      File.write!(Path.join(qdir, "harness.s"), harness)
      assemble_vfp!(qdir, "cortex-m4", "norm_nospec.s")
      assemble_vfp!(qdir, "cortex-m4", "harness.s")

      {ld_out, ld_st} =
        System.cmd(
          tool!("arm-none-eabi-ld"),
          ["-T", "link.ld", "--nmagic", "-o", "prog.elf", "harness.o", "norm_nospec.o"],
          cd: qdir,
          stderr_to_stdout: true
        )

      assert ld_st == 0, ld_out
      {qout, qst} = qemu_run!(qdir, "mps2-an386")
      assert qst == 0, qout
      assert parse_hex_lines(qout) == expected_all
    end

    # 4) Zero-spec beta-redex Opt NBoxF and Stream F32 executed on C, Rust, and IR.Eval.
    nospec_obs_src = """
    ν Stream (A : Type) : Type where
      uncons : Stream A → A × Stream A

    data NBoxF : Type where
      mkNBox : F32 → NBoxF

    data BOptBox : Type where
      mkBOB : (λ (X : Type) → X) (Opt NBoxF) → BOptBox

    data BStream : Type where
      mkBS : (λ (X : Type) → X) (Stream F32) → BStream

    def holdBOBSome : run Π (x : F32) → BOptBox := λ (x : F32) → mkBOB (wsome (mkNBox x))
    def holdBOBNone : run BOptBox := mkBOB wnone
    def holdBS : run Π (x : F32) → BStream :=
      λ (x : F32) → mkBS (unfold x (λ (+ s : F32) → (s, fadd s (f32 2.5))))

    def useBOBSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match holdBOBSome x motive (λ _ → F32)
          | mkBOB o =>
            (match o motive (λ _ → F32)
              | wsome b => (match b motive (λ _ → F32) | mkNBox y => fadd y (f32 1.5))
              | wnone => f32 0.0)

    def useBOBNone : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match holdBOBNone motive (λ _ → F32)
          | mkBOB o =>
            (match o motive (λ _ → F32)
              | wsome b => (match b motive (λ _ → F32) | mkNBox y => y)
              | wnone => fneg x)

    def useBStream : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match holdBS x motive (λ _ → F32)
          | mkBS st =>
            let (h0, t0) = uncons st in
            let (h1, _t1) = uncons t0 in
            fadd h0 h1
    """

    {:ok, p_nobs} = Muro.Parser.parse(nospec_obs_src)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(p_nobs))
    b_nobs = p_nobs |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    assert Muro.IR.spec_defs(b_nobs) == %{}
    {:ok, ir_nobs} = Muro.IR.elaborate(b_nobs, refuse_f32: false)

    nobs_calls = ["useBOBSome", "useBOBNone", "useBStream"]

    exp_nobs =
      Enum.map(nobs_calls, fn name ->
        assert {:ok, {:f32, bits}} = Muro.IR.Eval.call(ir_nobs, name, [{:f32, x_bits}])
        bits
      end)

    nobs_dir = tmp_dir!("norm-heads-nospec-obs")
    assert {:ok, h_no, c_no, _} = Muro.Emit.C.prepare(b_nobs, "nospec_obs")
    assert h_no =~ "muro__opt_d_NBoxF"
    refute h_no =~ "muro__opt_opaque"
    File.write!(Path.join(nobs_dir, "nospec_obs.h"), h_no)
    File.write!(Path.join(nobs_dir, "nospec_obs.c"), c_no)

    File.write!(Path.join(nobs_dir, "main.c"), """
    #include <stdio.h>
    #include <stdint.h>
    #include <string.h>
    #include "nospec_obs.h"
    static uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
    static float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
    int main(void) {
      float x = u2f(0x#{hex8(x_bits)}u);
      printf("%08x\\n", f2u(useBOBSome(x)));
      printf("%08x\\n", f2u(useBOBNone(x)));
      printf("%08x\\n", f2u(useBStream(x)));
      return 0;
    }
    """)

    {cout_no, cst_no} =
      System.cmd(
        cc_bin!(),
        [
          "-O2",
          "-std=c11",
          "-Wall",
          "-Wextra",
          "-Werror",
          "nospec_obs.c",
          "main.c",
          "-o",
          "c_bin"
        ],
        cd: nobs_dir,
        stderr_to_stdout: true
      )

    assert cst_no == 0, cout_no

    {c_out_no, c_st_no} =
      System.cmd(Path.join(nobs_dir, "c_bin"), [], cd: nobs_dir, stderr_to_stdout: true)

    assert c_st_no == 0, c_out_no
    assert parse_hex_lines(c_out_no) == exp_nobs

    assert {:ok, rs_no} = Muro.Emit.Rust.render(b_nobs, "nospec_obs")
    assert rs_no =~ "Option<NBoxF>"
    refute rs_no =~ "Option<muro__Erased>"
    assert_rustfmt_clean!(rs_no, "2021", "nospec_obs")
    assert_rustfmt_clean!(rs_no, "2024", "nospec_obs")
    File.write!(Path.join(nobs_dir, "nospec_obs.rs"), rs_no)

    File.write!(Path.join(nobs_dir, "main.rs"), """
    mod nospec_obs;
    fn main() {
        let x = f32::from_bits(0x#{hex8(x_bits)}u32);
        println!("{:08x}", nospec_obs::useBOBSome(x).to_bits());
        println!("{:08x}", nospec_obs::useBOBNone(x).to_bits());
        println!("{:08x}", nospec_obs::useBStream(x).to_bits());
    }
    """)

    {rout_no, rst_no} =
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
        cd: nobs_dir,
        stderr_to_stdout: true
      )

    assert rst_no == 0, rout_no

    {rs_out_no, rs_st_no} =
      System.cmd(Path.join(nobs_dir, "rs_bin"), [], cd: nobs_dir, stderr_to_stdout: true)

    assert rs_st_no == 0, rs_out_no
    assert parse_hex_lines(rs_out_no) == exp_nobs
  end

  test "normalized layout resolution terminates cleanly and preserves refusals for Opt Nat, Opt (Opt F32), Opt of unboxed data, Tensor, and raw nu" do
    # 1) Termination on cyclic spec aliases, Omega beta-redex, mutually recursive data, and Dup4^25 F32.
    omega =
      {:app, {:lam, :affine, :typ, "x", {:app, {:var, "x"}, {:var, "x"}}},
       {:lam, :affine, :typ, "x", {:app, {:var, "x"}, {:var, "x"}}}}

    term_book = [
      %{kind: :def, mode: :spec, name: "Loop", type: :typ, body: {:var, "Loop"}},
      %{
        kind: :def,
        mode: :spec,
        name: "OptLoop",
        type: :typ,
        body: {:word, :opt, [{:var, "OptLoop"}]}
      },
      %{
        kind: :def,
        mode: :spec,
        name: "PairLoop",
        type: :typ,
        body: {:prod, {:var, "PairLoop"}, :f32ty}
      },
      %{kind: :def, mode: :spec, name: "Omega", type: :typ, body: omega},
      %{
        kind: :data,
        name: "MutA",
        params: [],
        ctors: [%{name: "mkA", type: {:pi, :affine, {:var, "MutBAlias"}, "_", {:var, "MutA"}}}]
      },
      %{
        kind: :data,
        name: "MutB",
        params: [],
        ctors: [%{name: "mkB", type: {:pi, :affine, {:var, "MutAAlias"}, "_", {:var, "MutB"}}}]
      },
      %{kind: :def, mode: :spec, name: "MutAAlias", type: :typ, body: {:var, "MutA"}},
      %{kind: :def, mode: :spec, name: "MutBAlias", type: :typ, body: {:var, "MutB"}},
      %{
        kind: :def,
        mode: :run,
        export: true,
        name: "useTerm",
        type:
          {:pi, :affine, {:var, "Loop"}, "a",
           {:pi, :affine, {:var, "OptLoop"}, "b",
            {:pi, :affine, {:var, "PairLoop"}, "c",
             {:pi, :affine, {:var, "Omega"}, "d", {:pi, :affine, {:var, "MutAAlias"}, "e", :nat}}}}},
        body:
          {:lam, :affine, {:var, "Loop"}, "a",
           {:lam, :affine, {:var, "OptLoop"}, "b",
            {:lam, :affine, {:var, "PairLoop"}, "c",
             {:lam, :affine, {:var, "Omega"}, "d", {:lam, :affine, {:var, "MutAAlias"}, "e", :ze}}}}}
      }
    ]

    {us_term, {:ok, [f_term]}} =
      :timer.tc(fn -> Muro.IR.elaborate(term_book, refuse_f32: false) end)

    assert us_term < 500_000

    assert f_term.params == [
             {"a", :opaque, :affine},
             {"b", {:opt, :opaque}, :affine},
             {"c", {:pair, :opaque, :f32}, :affine},
             {"d", :opaque, :affine},
             {"e", {:data, "MutA"}, :affine}
           ]

    {us_rep, reps_term} = :timer.tc(fn -> Muro.IR.Rep.of_book(term_book) end)
    assert us_rep < 500_000
    assert {:boxed, [{"mkA", [{"_", {:data, "MutB"}, :live}]}]} = reps_term["MutA"]

    # Exponential branching Dup4^25 F32 hits shared budget fast and returns :opaque cleanly.
    dup4_f32 = Enum.reduce(1..25, "F32", fn _, acc -> "Dup4 (#{acc})" end)

    dup4_src = """
    def Dup4 : spec Π (A : Type) → Type := λ (A : Type) → (A × A) × (A × A)
    def D4F : spec Type := #{dup4_f32}
    data HoldD4 : Type where
      mkD4 : D4F → HoldD4
    def idD4 : run Π (x : D4F) → Nat := λ (x : D4F) → 0
    """

    {:ok, dup4_parsed} = Muro.Parser.parse(dup4_src)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(dup4_parsed))
    dup4_book = dup4_parsed |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    {us_d4, {:ok, [f_d4]}} =
      :timer.tc(fn -> Muro.IR.elaborate(dup4_book, refuse_f32: false) end)

    assert us_d4 < 500_000
    assert f_d4.params == [{"x", :opaque, :affine}]

    assert {:boxed, [{"mkD4", [{"_", :opaque, :live}]}]} =
             Muro.IR.Rep.of_book(dup4_book)["HoldD4"]

    # 2) Opt Nat and Opt (Opt F32) (direct, alias, beta) keep c:unsupported on wsome.
    for {label, src} <- [
          {"opt_nat_direct",
           """
           data H : Type where
             h : Opt Nat → H
           def wrap : run Π (n : Nat) → H := λ (n : Nat) → h (wsome n)
           """},
          {"opt_opt_f32_direct",
           """
           data H : Type where
             h : Opt (Opt F32) → H
           def hold : run Π (x : F32) → H := λ (x : F32) → h (wsome (wsome x))
           """},
          {"opt_opt_f32_alias",
           """
           def OptOptF : spec Type := Opt (Opt F32)
           data H : Type where
             h : OptOptF → H
           def hold : run Π (x : F32) → H := λ (x : F32) → h (wsome (wsome x))
           """},
          {"opt_opt_f32_beta",
           """
           data H : Type where
             h : (λ (X : Type) → X) (Opt (Opt F32)) → H
           def hold : run Π (x : F32) → H := λ (x : F32) → h (wsome (wsome x))
           """}
        ] do
      {:ok, p} = Muro.Parser.parse(src)
      :ok = Muro.Check.check_sig(Muro.Prelude.for_check(p))
      b = p |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

      assert {:error, err} = Muro.IR.elaborate(b, refuse_f32: false),
             "#{label}: expected c:unsupported refusal"

      assert err =~ "c:unsupported:", "#{label}: unexpected error #{inspect(err)}"
    end

    # wnone at aliased Opt (Opt F32) compiles cleanly in C and Rust.
    opt_opt_none_src = """
    def OptOptF : spec Type := Opt (Opt F32)
    data HOO : Type where
      hoo : OptOptF → HOO
    def mkNone : run HOO := hoo wnone
    """

    {:ok, p_oon} = Muro.Parser.parse(opt_opt_none_src)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(p_oon))
    b_oon = p_oon |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    assert {:ok, h_oon, c_oon, _} = Muro.Emit.C.prepare(b_oon, "opt_opt_none")
    assert h_oon =~ "muro__opt_opt_f32"
    assert {:ok, rs_oon} = Muro.Emit.Rust.render(b_oon, "opt_opt_none")
    assert rs_oon =~ "Option<::std::option::Option<f32>>"

    oon_dir = tmp_dir!("opt-opt-none")
    File.write!(Path.join(oon_dir, "opt_opt_none.h"), h_oon)
    File.write!(Path.join(oon_dir, "opt_opt_none.c"), c_oon)

    File.write!(
      Path.join(oon_dir, "main.c"),
      "#include \"opt_opt_none.h\"\nint main(void){(void)mkNone();return 0;}\n"
    )

    {oon_out, oon_st} =
      System.cmd(
        cc_bin!(),
        [
          "-O2",
          "-std=c11",
          "-Wall",
          "-Wextra",
          "-Werror",
          "opt_opt_none.c",
          "main.c",
          "-o",
          "bin"
        ],
        cd: oon_dir,
        stderr_to_stdout: true
      )

    assert oon_st == 0, oon_out

    # 3) Opt of unboxed data (direct, and via normalized alias/beta on synthetic AST) is refused
    #    by Rep.check and C with c:unboxed, and direct Opt of unboxed UVal compiles and runs on Rust.
    opt_uval_src = """
    unboxed data UVal : Type where
      mkUVal : U32 → UVal
    data HoldOU : Type where
      hou : Opt UVal → HoldOU
    def mkOU : run Π (x : U32) → HoldOU := λ (x : U32) → hou (wsome (mkUVal x))
    def useOU : run Π (x : U32) → U32 :=
      λ (x : U32) →
        match mkOU x motive (λ _ → U32)
          | hou o =>
            (match o motive (λ _ → U32)
              | wsome u => (match u motive (λ _ → U32) | mkUVal y => y)
              | wnone => toU32 0)
    """

    {:ok, p_ou} = Muro.Parser.parse(opt_uval_src)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(p_ou))
    b_ou = p_ou |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    assert {:ok, funs_ou} = Muro.IR.elaborate(b_ou, refuse_f32: false)
    assert {:error, "c:unboxed:" <> _} = Muro.IR.Rep.check(funs_ou, b_ou)
    assert {:error, "c:unboxed:" <> _} = Muro.Emit.C.prepare(b_ou, "opt_uval")
    assert {:ok, rs_ou} = Muro.Emit.Rust.render(b_ou, "opt_uval")
    assert rs_ou =~ "Option<UVal>"

    ou_dir = tmp_dir!("opt_uval_rust")
    File.write!(Path.join(ou_dir, "opt_uval.rs"), rs_ou)

    File.write!(Path.join(ou_dir, "main.rs"), """
    mod opt_uval;
    fn main() {
        println!("{:08x}", opt_uval::useOU(42u32));
    }
    """)

    {rout_ou, rst_ou} =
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
        cd: ou_dir,
        stderr_to_stdout: true
      )

    assert rst_ou == 0, rout_ou

    {rs_out_ou, rs_st_ou} =
      System.cmd(Path.join(ou_dir, "rs_bin"), [], cd: ou_dir, stderr_to_stdout: true)

    assert rs_st_ou == 0, rs_out_ou
    assert parse_hex_lines(rs_out_ou) == [42]

    # Also verify Rep.unboxed_opt_fields? catches an aliased Opt of unboxed data (e.g. inside a pair
    # with F32, where normalized layout exposes {:pair, {:opt, {:data, "UVal"}}, :f32}).
    opt_uval_pair_src = """
    unboxed data UVal : Type where
      mkUVal : U32 → UVal
    def PairOUF : spec Type := (Opt UVal) × F32
    data HoldPOU : Type where
      hpou : PairOUF → HoldPOU
    def idPOU : run Π (h : HoldPOU) → HoldPOU := λ (h : HoldPOU) → h
    """

    {:ok, p_pou} = Muro.Parser.parse(opt_uval_pair_src)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(p_pou))
    b_pou = p_pou |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    assert {:ok, funs_pou} = Muro.IR.elaborate(b_pou, refuse_f32: false)
    assert {:error, "c:unboxed:" <> _} = Muro.IR.Rep.check(funs_pou, b_pou)
    assert {:error, "c:unboxed:" <> _} = Muro.Emit.C.prepare(b_pou, "opt_uval_pair")

    # Unboxed value inside a pair behind a normalized spec alias stays refused by Rep.check and C
    # as c:unboxed, while compiling and running on Rust.
    pair_uval_src = """
    unboxed data UVal : Type where
      mkUVal : U32 → UVal
    def PairUValF : spec Type := UVal × F32
    data HoldPUV : Type where
      hpuv : PairUValF → HoldPUV
    def mkPUV : run Π (x : F32) → HoldPUV := λ (x : F32) → hpuv (mkUVal (toU32 11), x)
    def usePUV : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match mkPUV x motive (λ _ → F32)
          | hpuv p =>
            let (uv, y) = p in
            (match uv motive (λ _ → F32)
              | mkUVal k => (match eqi k (toU32 11) motive (λ _ → F32) | wtrue => fadd y (f32 12.0) | wfalse => f32 0.0))
    """

    {:ok, p_puv} = Muro.Parser.parse(pair_uval_src)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(p_puv))
    b_puv = p_puv |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    assert {:ok, funs_puv} = Muro.IR.elaborate(b_puv, refuse_f32: false)
    assert {:error, "c:unboxed:" <> _} = Muro.IR.Rep.check(funs_puv, b_puv)
    assert {:error, "c:unboxed:" <> _} = Muro.Emit.C.prepare(b_puv, "pair_uval")
    assert {:ok, rs_puv} = Muro.Emit.Rust.render(b_puv, "pair_uval")
    {:ok, {:f32, exp_puv}} = Muro.IR.Eval.call(funs_puv, "usePUV", [{:f32, 0x3FC00000}])

    puv_dir = tmp_dir!("pair_uval_rust")
    File.write!(Path.join(puv_dir, "pair_uval.rs"), rs_puv)

    File.write!(Path.join(puv_dir, "main.rs"), """
    mod pair_uval;
    fn main() {
        let x = f32::from_bits(0x3fc00000u32);
        println!("{:08x}", pair_uval::usePUV(x).to_bits());
    }
    """)

    {rout_puv, rst_puv} =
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
        cd: puv_dir,
        stderr_to_stdout: true
      )

    assert rst_puv == 0, rout_puv

    {rs_out_puv, rs_st_puv} =
      System.cmd(Path.join(puv_dir, "rs_bin"), [], cd: puv_dir, stderr_to_stdout: true)

    assert rs_st_puv == 0, rs_out_puv
    assert parse_hex_lines(rs_out_puv) == [exp_puv]

    # Verify normalized nu-stream head ({:nu, "X", {:prod, :f32ty, {:var, "X"}}}) resolves to {:stream, :f32}.
    nu_stream_book = [
      %{
        kind: :def,
        mode: :spec,
        name: "NuStreamF",
        type: :typ,
        body: {:nu, "X", {:prod, :f32ty, {:var, "X"}}}
      },
      %{
        kind: :data,
        name: "HoldNu",
        params: [],
        ctors: [%{name: "mkNu", type: {:pi, :affine, {:var, "NuStreamF"}, "_", {:var, "HoldNu"}}}]
      },
      %{
        kind: :def,
        mode: :run,
        export: true,
        name: "takeNu",
        type: {:pi, :affine, {:var, "NuStreamF"}, "s", :nat},
        body: {:lam, :affine, {:var, "NuStreamF"}, "s", :ze}
      }
    ]

    assert {:ok, [f_nu]} =
             Muro.IR.elaborate(nu_stream_book, refuse_f32: false)

    assert f_nu.params == [{"s", {:stream, :f32}, :affine}]

    assert {:boxed, [{"mkNu", [{"_", {:stream, :f32}, :live}]}]} =
             Muro.IR.Rep.of_book(nu_stream_book)["HoldNu"]

    # 4) Refused Tensor and raw nu behind spec aliases stay refused in elaborate, total in type_layout,
    #    and stuck type-level match (Le) stays :opaque without spurious c:unsupported.
    tensor_src = """
    def TenF : spec Type := Tensor F32 (toI64 4)
    def badTen : run Π (t : TenF) → Nat := λ (t : TenF) → 0
    """

    {:ok, p_ten} = Muro.Parser.parse(tensor_src)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(p_ten))
    b_ten = p_ten |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    assert {:error, "c:machine: run badTen"} =
             Muro.IR.elaborate(b_ten, refuse_f32: false)

    assert Muro.IR.type_layout(b_ten, {:var, "TenF"}) == :opaque

    raw_nu_book = [
      %{kind: :def, mode: :spec, name: "RawNu", type: :typ, body: {:nu, "X", :nat}},
      %{
        kind: :def,
        mode: :run,
        export: true,
        name: "badNu",
        type: {:pi, :affine, {:var, "RawNu"}, "x", :nat},
        body: {:lam, :affine, {:var, "RawNu"}, "x", :ze}
      }
    ]

    assert {:error, "c:stream: run badNu"} =
             Muro.IR.elaborate(raw_nu_book, refuse_f32: false)

    assert Muro.IR.type_layout(raw_nu_book, {:var, "RawNu"}) == :opaque

    stuck_src = """
    def PickTy : spec Π (n : Nat) → Type :=
      λ (n : Nat) →
        match n motive (λ _ → Type)
          | 0 => Unit
          | suc _ => Nat
    def takeStuck : run Π (n : Nat) → Π (x : PickTy n) → Nat :=
      λ (n : Nat) → λ (x : PickTy n) → n
    """

    {:ok, p_st} = Muro.Parser.parse(stuck_src)
    :ok = Muro.Check.check_sig(Muro.Prelude.for_check(p_st))
    b_st = p_st |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    assert {:ok, [f_st]} = Muro.IR.elaborate(b_st, refuse_f32: false)
    assert f_st.params == [{"n", :nat, :affine}, {"x", :opaque, :affine}]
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

  test "review reproducers for Defects 1 to 4 compile and agree bit-for-bit across IR.Eval, C (-O0 and -O2), Rust, and QEMU Cortex-M4F" do
    dir = tmp_dir!("review-defects-1-4")
    x_bits = 0x3FC00000

    # Part 1: Cortex-M4F (:alloc and :slots) + C (-O0 and -O2) + Rust + IR.Eval
    # Covers Defect 1 (all-nullary unboxed data UColor across aliases, slots, and void *),
    # Defect 2 (Maybe F32 from std:maybe.muro), Defect 3 (polyId F32 in WBool/Opt/Nat/enum/data
    # match arms and let-bound Opt F32 from polyId), and Defect 4 (PairOptU32F vs OptU32 x F32
    # and (MyWrap U32) x F32).
    m4_src = """
    import "std:maybe.muro"

    def Id : spec Π (X : Type) → Type := λ (X : Type) → X

    data Color : Type where
      cred : Color
      cblue : Color

    unboxed data UColor : Type where
      ured : UColor
      ublue : UColor

    def UColorAlias : spec Type := UColor
    def UColorChain : spec Type := Id UColorAlias

    data OpaqueU : Type where
      mkOU : UColorChain → OpaqueU

    data PolyBox (A : Type) : Type where
      pbox : A → PolyBox A

    data BoxF : Type where
      boxF : F32 → BoxF

    def MF : spec Type := Maybe F32
    def MF2 : spec Type := Id MF

    data HoldMF : Type where
      hmf : MF2 → HoldMF

    def OptU32 : spec Type := Opt U32
    def PairOptU32F : spec Type := OptU32 × F32
    def MyWrap : spec Π (A : Type) → Type := λ (A : Type) → PolyBox A

    data HoldPairAlias : Type where
      hpa : PairOptU32F → HoldPairAlias

    data HoldPairDirect : Type where
      hpd : (OptU32 × F32) → HoldPairDirect

    def polyId : run Π (-A : Type) → Π (x : A) → A :=
      λ (-A : Type) → λ (x : A) → x

    def mkPBox : run Π (-A : Type) → Π (x : A) → PolyBox A :=
      λ (-A : Type) → λ (x : A) → pbox x

    def noneU32 : run Opt U32 := wnone
    def wrapOU : run Π (c : UColorChain) → OpaqueU := λ (c : UColorChain) → mkOU c
    def wrapMF : run Π (m : MF2) → HoldMF := λ (m : MF2) → hmf m
    def wrapBoxF : run Π (x : F32) → BoxF := λ (x : F32) → boxF x
    def litCBlue : run Color := cblue
    def litURed : run UColor := ured
    def wrapHPD : run Π (p : OptU32 × F32) → HoldPairDirect := λ (p : OptU32 × F32) → hpd p
    def wrapHPA : run Π (p : PairOptU32F) → HoldPairAlias := λ (p : PairOptU32F) → hpa p
    def mkMyWrapPair : run Π (x : F32) → (MyWrap U32) × F32 := λ (x : F32) → (pbox (toU32 9), x)

    -- Defect 1: UColor (both tag 0 ured and tag 1 ublue) across aliases, slots, and void *.
    def idOpaqueU : run Π (o : OpaqueU) → OpaqueU :=
      λ (o : OpaqueU) → match o motive (λ _ → OpaqueU) | mkOU c => mkOU c

    def idUColor : run Π (c : UColorChain) → UColor :=
      λ (c : UColorChain) → match wrapOU c motive (λ _ → UColor) | mkOU x => x

    def colorCode : run Π (c : UColor) → U32 :=
      λ (c : UColor) → match c motive (λ _ → U32) | ured => toU32 10 | ublue => toU32 20

    def d1AliasRed : run U32 :=
      match idOpaqueU (mkOU ured) motive (λ _ → U32) | mkOU c => colorCode c

    def d1AliasBlue : run U32 :=
      colorCode (idUColor ublue)

    def d1PolyRed : run U32 :=
      colorCode (polyId UColor ured)

    def d1PolyBlue : run U32 :=
      match mkPBox UColor ublue motive (λ _ → U32)
        | pbox c => colorCode (polyId UColorAlias c)

    def d1MatchArms : run Π (b : WBool) → U32 :=
      λ (b : WBool) →
        colorCode (match b motive (λ _ → UColor)
          | wtrue => polyId UColor ured
          | wfalse => polyId UColor ublue)

    def mkURedPair : run Π (x : F32) → UColor × F32 := λ (x : F32) → (ured, x)

    def d1PairRed : run Π (x : F32) → F32 :=
      λ (x : F32) →
        let (c, y) = mkURedPair x in
        match c motive (λ _ → F32) | ured => fadd y (f32 1.0) | ublue => f32 0.0

    -- Defect 2 (Maybe F32): std:maybe.muro instantiated at F32 directly, via spec alias, and via polyId.
    def d2MaybeJust : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match wrapMF (just x) motive (λ _ → F32)
          | hmf m =>
            (match polyId MF m motive (λ _ → F32)
              | nothing => f32 0.0
              | just y => fadd (fromMaybe F32 (f32 0.0) (just y)) (f32 2.0))

    def d2MaybeNothing : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match wrapMF nothing motive (λ _ → F32)
          | hmf m =>
            (match m motive (λ _ → F32)
              | nothing => fneg (fromMaybe F32 x nothing)
              | just y => y)

    -- Defect 3: polyId F32 returned from WBool, Opt, Nat, Color, UColor, and BoxF match arms,
    -- plus let-bound Opt F32 from polyId.
    def d3ViaWBool : run Π (b : WBool) → Π (x : F32) → F32 :=
      λ (b : WBool) → λ (x : F32) →
        match b motive (λ _ → F32)
          | wtrue => polyId F32 x
          | wfalse => f32 0.0

    def d3ViaOptSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match (wsome (toU32 1)) motive (λ _ → F32)
          | wsome _ => polyId F32 x
          | wnone => f32 0.0

    def d3ViaOptNone : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match noneU32 motive (λ _ → F32)
          | wsome _ => f32 0.0
          | wnone => polyId F32 x

    def d3ViaNat : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match 1 motive (λ _ → F32)
          | 0 => f32 0.0
          | suc _ => polyId F32 x

    def d3ViaEnum : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match litCBlue motive (λ _ → F32)
          | cred => f32 0.0
          | cblue => polyId F32 x

    def d3ViaUEnum : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match litURed motive (λ _ → F32)
          | ured => polyId F32 x
          | ublue => f32 0.0

    def d3ViaData : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match wrapBoxF x motive (λ _ → F32)
          | boxF y => polyId F32 y

    def useOptFSome : run Π (o : Opt F32) → F32 :=
      λ (o : Opt F32) → match o motive (λ _ → F32) | wsome y => fadd y (f32 0.5) | wnone => f32 0.0

    def d3LetOptFSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        (λ (o : Opt F32) → useOptFSome o) (polyId (Opt F32) (wsome x))

    def d3LetOptFNone : run Π (x : F32) → F32 :=
      λ (x : F32) →
        (λ (o : Opt F32) →
          match o motive (λ _ → F32) | wsome y => y | wnone => fadd x (f32 3.0))
          (polyId (Opt F32) wnone)

    -- Defect 4: PairOptU32F and OptU32 x F32 share the exact same layout {:pair, {:opt, :u32}, :f32}.
    def crossPair : run Π (p : PairOptU32F) → (OptU32 × F32) :=
      λ (p : PairOptU32F) → p

    def d4PairSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match wrapHPD (crossPair (wsome (toU32 7), x)) motive (λ _ → F32)
          | hpd p =>
            let (o, y) = p in
            (match o motive (λ _ → F32)
              | wsome k => (match eqi k (toU32 7) motive (λ _ → F32) | wtrue => fadd y (f32 4.0) | wfalse => f32 0.0)
              | wnone => f32 0.0)

    def d4PairNone : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match wrapHPA (wnone, x) motive (λ _ → F32)
          | hpa p =>
            let (o, y) = crossPair p in
            (match o motive (λ _ → F32)
              | wsome _ => f32 0.0
              | wnone => fmul y (f32 2.0))

    def d4MyWrapPair : run Π (x : F32) → F32 :=
      λ (x : F32) →
        let (w, y) = mkMyWrapPair x in
        match w motive (λ _ → F32)
          | pbox k => (match eqi k (toU32 9) motive (λ _ → F32) | wtrue => fadd y (f32 5.0) | wfalse => f32 0.0)
    """

    m4_path = Path.join(dir, "defects_m4.muro")
    File.write!(m4_path, m4_src)
    assert :ok == Muro.check_file(m4_path)
    {:ok, m4_loaded} = Muro.Load.file(m4_path)
    m4_book = m4_loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    m4_reps = Muro.IR.Rep.of_book(m4_book)
    assert m4_reps["UColor"] == {:enum, ["ured", "ublue"]}
    assert {:boxed, [{"hmf", [{"_", {:data, "Maybe"}, :live}]}]} = m4_reps["HoldMF"]

    assert {:boxed, [{"hpa", [{"_", {:pair, {:opt, :u32}, :f32}, :live}]}]} =
             m4_reps["HoldPairAlias"]

    assert {:boxed, [{"hpd", [{"_", {:pair, {:opt, :u32}, :f32}, :live}]}]} =
             m4_reps["HoldPairDirect"]

    assert {:ok, m4_ir} = Muro.IR.elaborate(m4_book, refuse_f32: false)
    cross_fun = Enum.find(m4_ir, &(&1.name == "crossPair"))
    assert cross_fun.params == [{"p", {:pair, {:opt, :u32}, :f32}, :affine}]
    assert cross_fun.ret == {:pair, {:opt, :u32}, :f32}

    u32_zero_calls = ["d1AliasRed", "d1AliasBlue", "d1PolyRed", "d1PolyBlue"]

    f32_one_calls = [
      "d1PairRed",
      "d2MaybeJust",
      "d2MaybeNothing",
      "d3ViaOptSome",
      "d3ViaOptNone",
      "d3ViaNat",
      "d3ViaEnum",
      "d3ViaUEnum",
      "d3ViaData",
      "d3LetOptFSome",
      "d3LetOptFNone",
      "d4PairSome",
      "d4PairNone",
      "d4MyWrapPair"
    ]

    exp_u32 =
      Enum.map(u32_zero_calls, fn name ->
        assert {:ok, {:word, :u32, v}} = Muro.IR.Eval.call(m4_ir, name, [])
        v
      end)

    assert exp_u32 == [10, 20, 10, 20]

    assert {:ok, {:word, :u32, 10}} =
             Muro.IR.Eval.call(m4_ir, "d1MatchArms", [true])

    assert {:ok, {:word, :u32, 20}} =
             Muro.IR.Eval.call(m4_ir, "d1MatchArms", [false])

    assert {:ok, {:f32, ^x_bits}} =
             Muro.IR.Eval.call(m4_ir, "d3ViaWBool", [true, {:f32, x_bits}])

    assert {:ok, {:f32, 0}} =
             Muro.IR.Eval.call(m4_ir, "d3ViaWBool", [false, {:f32, x_bits}])

    exp_f32 =
      Enum.map(f32_one_calls, fn name ->
        assert {:ok, {:f32, bits}} = Muro.IR.Eval.call(m4_ir, name, [{:f32, x_bits}])
        bits
      end)

    # Verify Defect 3 specifically returns 0x3FC00000 (not 0x4E7F0000) across all match kinds.
    for name <- [
          "d3ViaOptSome",
          "d3ViaOptNone",
          "d3ViaNat",
          "d3ViaEnum",
          "d3ViaUEnum",
          "d3ViaData"
        ] do
      assert {:ok, {:f32, ^x_bits}} = Muro.IR.Eval.call(m4_ir, name, [{:f32, x_bits}])
    end

    exp_m4_all = exp_u32 ++ [10, 20, x_bits, 0] ++ exp_f32

    # 1a) C at BOTH -O0 and -O2 with -std=c11 -Wall -Wextra -Werror (plus prefixed C).
    assert {:ok, h_m4, c_m4, _} = Muro.Emit.C.prepare(m4_book, "defects_m4", path: m4_path)
    refute h_m4 =~ "muro__opt_opaque"
    refute c_m4 =~ "*(UColor *)"

    assert {:ok, _, _, _} =
             Muro.Emit.C.prepare(m4_book, "defects_m4", path: m4_path, c_prefix: "p_")

    File.write!(Path.join(dir, "defects_m4.h"), h_m4)
    File.write!(Path.join(dir, "defects_m4.c"), c_m4)

    c_u32_lines =
      Enum.map_join(u32_zero_calls, "\n", fn n -> "  printf(\"%08x\\n\", (unsigned)#{n}());" end)

    c_f32_lines =
      Enum.map_join(f32_one_calls, "\n", fn n -> "  printf(\"%08x\\n\", f2u(#{n}(x)));" end)

    File.write!(Path.join(dir, "main_m4.c"), """
    #include <stdio.h>
    #include <stdint.h>
    #include <string.h>
    #include "defects_m4.h"
    static uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
    static float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
    int main(void) {
      float x = u2f(0x#{hex8(x_bits)}u);
    #{c_u32_lines}
      printf("%08x\\n", (unsigned)d1MatchArms(1));
      printf("%08x\\n", (unsigned)d1MatchArms(0));
      printf("%08x\\n", f2u(d3ViaWBool(1, x)));
      printf("%08x\\n", f2u(d3ViaWBool(0, x)));
    #{c_f32_lines}
      return 0;
    }
    """)

    for opt_flag <- ["-O0", "-O2"] do
      bin = "c_m4_#{String.trim_leading(opt_flag, "-")}"

      {cout, cst} =
        System.cmd(
          cc_bin!(),
          [
            opt_flag,
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "defects_m4.c",
            "main_m4.c",
            "-o",
            bin
          ],
          cd: dir,
          stderr_to_stdout: true
        )

      assert cst == 0, "C (#{opt_flag}) compile failed:\n#{cout}"
      {ro, rs} = System.cmd(Path.join(dir, bin), [], cd: dir, stderr_to_stdout: true)
      assert rs == 0, "C (#{opt_flag}) crashed:\n#{ro}"
      assert parse_hex_lines(ro) == exp_m4_all
    end

    # 1b) Rust
    assert {:ok, rs_m4} = Muro.Emit.Rust.render(m4_book, "defects_m4")
    refute rs_m4 =~ "Option<muro__Erased>"
    assert_rustfmt_clean!(rs_m4, "2021", "defects_m4")
    File.write!(Path.join(dir, "defects_m4.rs"), rs_m4)

    rs_u32_lines =
      Enum.map_join(u32_zero_calls, "\n", fn n ->
        "    println!(\"{:08x}\", defects_m4::#{n}());"
      end)

    rs_f32_lines =
      Enum.map_join(f32_one_calls, "\n", fn n ->
        "    println!(\"{:08x}\", defects_m4::#{n}(x).to_bits());"
      end)

    File.write!(Path.join(dir, "main_m4.rs"), """
    mod defects_m4;
    fn main() {
        let x = f32::from_bits(0x#{hex8(x_bits)}u32);
    #{rs_u32_lines}
        println!("{:08x}", defects_m4::d1MatchArms(true));
        println!("{:08x}", defects_m4::d1MatchArms(false));
        println!("{:08x}", defects_m4::d3ViaWBool(true, x).to_bits());
        println!("{:08x}", defects_m4::d3ViaWBool(false, x).to_bits());
    #{rs_f32_lines}
    }
    """)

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
          "main_m4.rs",
          "-o",
          "rs_m4"
        ],
        cd: dir,
        stderr_to_stdout: true
      )

    assert rst == 0, "Rust compile failed:\n#{rout}"
    {rs_out, rs_st} = System.cmd(Path.join(dir, "rs_m4"), [], cd: dir, stderr_to_stdout: true)
    assert rs_st == 0, "Rust binary failed (status #{rs_st}):\n#{rs_out}"
    assert parse_hex_lines(rs_out) == exp_m4_all

    # 1c) QEMU Cortex-M4F (:alloc and :slots)
    for lowering <- [:alloc, :slots] do
      qdir = tmp_dir!("qemu-defects-m4-#{lowering}")

      assert {:ok, asm} =
               Muro.Emit.Asm.render(m4_book, "defects_m4", cpu: :cortex_m4f, lowering: lowering)

      File.write!(Path.join(qdir, "defects_m4.s"), asm)
      File.write!(Path.join(qdir, "link.ld"), qemu_linker_script())

      asm_u32 =
        Enum.map_join(u32_zero_calls, "\n", fn n ->
          """
            bl #{n}
            bl print_hex
          """
        end)

      asm_f32 =
        Enum.map_join(f32_one_calls, "\n", fn n ->
          """
            ldr r0, =0x#{hex8(x_bits)}
            vmov s0, r0
            bl #{n}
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

      #{asm_u32}
        movs r0, #1
        bl d1MatchArms
        bl print_hex
        movs r0, #0
        bl d1MatchArms
        bl print_hex

        movs r0, #1
        ldr r1, =0x#{hex8(x_bits)}
        vmov s0, r1
        bl d3ViaWBool
        vmov r0, s0
        bl print_hex

        movs r0, #0
        ldr r1, =0x#{hex8(x_bits)}
        vmov s0, r1
        bl d3ViaWBool
        vmov r0, s0
        bl print_hex

      #{asm_f32}
        movs r0, #0x18
        ldr r1, =0x20026
        bkpt #0xAB
      .Lhalt:
        b .Lhalt

      #{qemu_print_hex_asm()}
      """

      File.write!(Path.join(qdir, "harness.s"), harness)
      assemble_vfp!(qdir, "cortex-m4", "defects_m4.s")
      assemble_vfp!(qdir, "harness.s" |> then(fn _ -> "cortex-m4" end), "harness.s")

      {ld_out, ld_st} =
        System.cmd(
          tool!("arm-none-eabi-ld"),
          ["-T", "link.ld", "--nmagic", "-o", "prog.elf", "harness.o", "defects_m4.o"],
          cd: qdir,
          stderr_to_stdout: true
        )

      assert ld_st == 0, ld_out
      {qout, qst} = qemu_run!(qdir, "mps2-an386")
      assert qst == 0, qout
      assert parse_hex_lines(qout) == exp_m4_all
    end

    # Part 2: Defect 2 (Opt (PolyBox F32), Opt WrapPB, both spec-alias and zero-spec beta books)
    # and Defect 3 (:atom match arm returning polyId F32, Atom across slots, and let-bound
    # Opt BoxF / Opt (PolyBox F32) from polyId) on C (-O0 and -O2), Rust, and IR.Eval.
    ext_spec_src = """
    def Id : spec Π (X : Type) → Type := λ (X : Type) → X

    data BoxF : Type where
      boxF : F32 → BoxF

    data PolyBox (A : Type) : Type where
      pbox : A → PolyBox A

    data WrapPB : Type where
      mkWPB : PolyBox F32 → WrapPB

    def OptPB : spec Type := Opt (PolyBox F32)
    def OptPB2 : spec Type := Id OptPB
    def OptWPB : spec Type := Opt WrapPB
    def OptBoxF : spec Type := Opt BoxF

    data HoldOptPB : Type where
      hopb : OptPB2 → HoldOptPB

    data HoldOptWPB : Type where
      howpb : OptWPB → HoldOptWPB

    def polyId : run Π (-A : Type) → Π (x : A) → A :=
      λ (-A : Type) → λ (x : A) → x

    def mkPBox : run Π (-A : Type) → Π (x : A) → PolyBox A :=
      λ (-A : Type) → λ (x : A) → pbox x

    def atomUse : run Atom := :use
    def atomSkip : run Atom := :skip
    def wrapHOPB : run Π (o : OptPB2) → HoldOptPB := λ (o : OptPB2) → hopb o
    def wrapHOWPB : run Π (o : OptWPB) → HoldOptWPB := λ (o : OptWPB) → howpb o

    def d2OptPBSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match wrapHOPB (wsome (pbox x)) motive (λ _ → F32)
          | hopb o =>
            (match o motive (λ _ → F32)
              | wsome b => (match b motive (λ _ → F32) | pbox y => fadd y (f32 1.0))
              | wnone => f32 0.0)

    def d2OptPBNone : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match wrapHOPB wnone motive (λ _ → F32)
          | hopb o =>
            (match o motive (λ _ → F32)
              | wsome b => (match b motive (λ _ → F32) | pbox y => y)
              | wnone => fneg x)

    def d2OptWPBSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match wrapHOWPB (wsome (mkWPB (pbox x))) motive (λ _ → F32)
          | howpb o =>
            (match o motive (λ _ → F32)
              | wsome w =>
                (match w motive (λ _ → F32)
                  | mkWPB b => (match b motive (λ _ → F32) | pbox y => fadd y (f32 2.0)))
              | wnone => f32 0.0)

    def d2OptWPBNone : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match wrapHOWPB wnone motive (λ _ → F32)
          | howpb o =>
            (match o motive (λ _ → F32)
              | wsome _ => f32 0.0
              | wnone => fadd x (f32 3.0))

    def d3ViaAtomUse : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match polyId Atom atomUse motive (λ _ → F32)
          | :use => polyId F32 x
          | :skip => f32 0.0

    def d3ViaAtomSkip : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match (match mkPBox Atom atomSkip motive (λ _ → Atom) | pbox a => a) motive (λ _ → F32)
          | :use => f32 0.0
          | :skip => polyId F32 (fadd x (f32 4.0))

    def d3LetOptBoxFSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        (λ (o : OptBoxF) →
          match o motive (λ _ → F32)
            | wsome b => (match b motive (λ _ → F32) | boxF y => fadd y (f32 5.0))
            | wnone => f32 0.0)
          (polyId (Opt BoxF) (wsome (boxF x)))

    def d3LetOptBoxFNone : run Π (x : F32) → F32 :=
      λ (x : F32) →
        (λ (o : Opt BoxF) →
          match o motive (λ _ → F32)
            | wsome b => (match b motive (λ _ → F32) | boxF y => y)
            | wnone => fadd x (f32 6.0))
          (polyId OptBoxF wnone)

    def d3LetOptPBSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        (λ (o : Opt (PolyBox F32)) →
          match o motive (λ _ → F32)
            | wsome b => (match b motive (λ _ → F32) | pbox y => fadd y (f32 7.0))
            | wnone => f32 0.0)
          (polyId OptPB (wsome (pbox x)))
    """

    ext_nospec_src = """
    data PolyBox (A : Type) : Type where
      pbox : A → PolyBox A

    data HoldBetaOptPB : Type where
      hbopb : (λ (X : Type) → X) (Opt (PolyBox ((λ (Y : Type) → Y) F32))) → HoldBetaOptPB

    def wrapHBOPBSome : run Π (x : F32) → HoldBetaOptPB := λ (x : F32) → hbopb (wsome (pbox x))
    def wrapHBOPBNone : run HoldBetaOptPB := hbopb wnone

    def d2BetaOptPBSome : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match wrapHBOPBSome x motive (λ _ → F32)
          | hbopb o =>
            (match o motive (λ _ → F32)
              | wsome b => (match b motive (λ _ → F32) | pbox y => fadd y (f32 8.0))
              | wnone => f32 0.0)

    def d2BetaOptPBNone : run Π (x : F32) → F32 :=
      λ (x : F32) →
        match wrapHBOPBNone motive (λ _ → F32)
          | hbopb o =>
            (match o motive (λ _ → F32)
              | wsome b => (match b motive (λ _ → F32) | pbox y => y)
              | wnone => fsub x (f32 0.25))
    """

    for {label, src, calls, zero_specs?} <- [
          {"ext_spec", ext_spec_src,
           [
             "d2OptPBSome",
             "d2OptPBNone",
             "d2OptWPBSome",
             "d2OptWPBNone",
             "d3ViaAtomUse",
             "d3ViaAtomSkip",
             "d3LetOptBoxFSome",
             "d3LetOptBoxFNone",
             "d3LetOptPBSome"
           ], false},
          {"ext_nospec", ext_nospec_src, ["d2BetaOptPBSome", "d2BetaOptPBNone"], true}
        ] do
      {:ok, p_ext} = Muro.Parser.parse(src)
      :ok = Muro.Check.check_sig(Muro.Prelude.for_check(p_ext))
      b_ext = p_ext |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

      if zero_specs?, do: assert(Muro.IR.spec_defs(b_ext) == %{})

      assert {:ok, ir_ext} = Muro.IR.elaborate(b_ext, refuse_f32: false)

      exp_ext =
        Enum.map(calls, fn n ->
          assert {:ok, {:f32, bits}} = Muro.IR.Eval.call(ir_ext, n, [{:f32, x_bits}])
          bits
        end)

      sdir = Path.join(dir, label)
      File.mkdir_p!(sdir)
      assert {:ok, h_e, c_e, _} = Muro.Emit.C.prepare(b_ext, label)
      assert h_e =~ "muro__opt_d_PolyBox"
      refute h_e =~ "muro__opt_opaque"
      File.write!(Path.join(sdir, "#{label}.h"), h_e)
      File.write!(Path.join(sdir, "#{label}.c"), c_e)

      c_prints =
        Enum.map_join(calls, "\n", fn n -> "  printf(\"%08x\\n\", f2u(#{n}(x)));" end)

      File.write!(Path.join(sdir, "main.c"), """
      #include <stdio.h>
      #include <stdint.h>
      #include <string.h>
      #include "#{label}.h"
      static uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
      static float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
      int main(void) {
        float x = u2f(0x#{hex8(x_bits)}u);
      #{c_prints}
        return 0;
      }
      """)

      for opt_flag <- ["-O0", "-O2"] do
        bin = "c_#{String.trim_leading(opt_flag, "-")}"

        {co, cs} =
          System.cmd(
            cc_bin!(),
            [
              opt_flag,
              "-std=c11",
              "-Wall",
              "-Wextra",
              "-Werror",
              "#{label}.c",
              "main.c",
              "-o",
              bin
            ],
            cd: sdir,
            stderr_to_stdout: true
          )

        assert cs == 0, "#{label} C (#{opt_flag}) failed:\n#{co}"
        {ro, rs} = System.cmd(Path.join(sdir, bin), [], cd: sdir, stderr_to_stdout: true)
        assert rs == 0, ro
        assert parse_hex_lines(ro) == exp_ext
      end

      assert {:ok, rs_e} = Muro.Emit.Rust.render(b_ext, label)
      refute rs_e =~ "Option<muro__Erased>"
      assert_rustfmt_clean!(rs_e, "2021", label)
      File.write!(Path.join(sdir, "#{label}.rs"), rs_e)

      rs_prints =
        Enum.map_join(calls, "\n", fn n ->
          "    println!(\"{:08x}\", #{label}::#{n}(x).to_bits());"
        end)

      File.write!(Path.join(sdir, "main.rs"), """
      mod #{label};
      fn main() {
          let x = f32::from_bits(0x#{hex8(x_bits)}u32);
      #{rs_prints}
      }
      """)

      {ro2, rs2} =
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
          cd: sdir,
          stderr_to_stdout: true
        )

      assert rs2 == 0, "#{label} Rust failed:\n#{ro2}"
      {r_out, r_st} = System.cmd(Path.join(sdir, "rs_bin"), [], cd: sdir, stderr_to_stdout: true)
      assert r_st == 0, r_out
      assert parse_hex_lines(r_out) == exp_ext
    end
  end

  test "property: generated definitional-equality type spellings get identical layouts and runtime values across IR.Rep, IR.Eval, C (-O0 and -O2), Rust, and Cortex-M4F" do
    x_bits = 0x3FC00000

    # Type descriptors: each generates 10 definitional-equality spellings in a spec-enabled book
    # (direct, spec alias, 2-hop alias chain, applied IdTy with inner aliases, applied ConstTy,
    # higher-order ApplyTy, outer+inner beta redex, higher-order beta redex, closed type-level
    # WBool match, and closed type-level pair let) plus 4 spellings in a zero-spec book, and
    # builds/reads real values across wsome/wnone, matches, let-bound polyId, and PolyBox slots.
    m4_types = [
      %{
        id: "F32",
        canon: "F32",
        inner_spec: "AliasF32",
        inner_beta: "((λ (Z : Type) → Z) F32)",
        lay: :f32,
        cty: "float",
        hfa?: true,
        cases: [
          {"A", "x", fn v -> "f2uMuro (#{v})" end}
        ]
      },
      %{
        id: "U32",
        canon: "U32",
        inner_spec: "AliasU32",
        inner_beta: "((λ (Z : Type) → Z) U32)",
        lay: :u32,
        cty: "uint32_t",
        hfa?: false,
        cases: [
          {"A", "toU32 42", fn v -> "addi #{v} (toU32 1)" end}
        ]
      },
      %{
        id: "U8",
        canon: "U8",
        inner_spec: "AliasU8",
        inner_beta: "((λ (Z : Type) → Z) U8)",
        lay: :u8,
        cty: "uint8_t",
        hfa?: false,
        cases: [
          {"A", "toU8 19", fn v -> "asU32 #{v}" end}
        ]
      },
      %{
        id: "WBool",
        canon: "WBool",
        inner_spec: "AliasWBool",
        inner_beta: "((λ (Z : Type) → Z) WBool)",
        lay: :wbool,
        cty: "uint8_t",
        hfa?: false,
        cases: [
          {"T", "wtrue",
           fn v -> "(match #{v} motive (λ _ → U32) | wtrue => toU32 11 | wfalse => toU32 22)" end},
          {"F", "wfalse",
           fn v -> "(match #{v} motive (λ _ → U32) | wtrue => toU32 11 | wfalse => toU32 22)" end}
        ]
      },
      %{
        id: "OptF32",
        canon: "Opt F32",
        inner_spec: "Opt (IdTy AliasF32)",
        inner_beta: "Opt ((λ (Z : Type) → Z) F32)",
        lay: {:opt, :f32},
        cty: "muro__opt_f32",
        hfa?: false,
        cases: [
          {"Some", "wsome x",
           fn v ->
             "(match #{v} motive (λ _ → U32) | wsome y => f2uMuro (fadd y (f32 1.0)) | wnone => toU32 0)"
           end},
          {"None", "wnone",
           fn v ->
             "(match #{v} motive (λ _ → U32) | wsome _ => toU32 0 | wnone => toU32 77)"
           end}
        ]
      },
      %{
        id: "OptU32",
        canon: "Opt U32",
        inner_spec: "Opt (ChainU32)",
        inner_beta: "Opt ((λ (Z : Type) → Z) U32)",
        lay: {:opt, :u32},
        cty: "muro__opt_u32",
        hfa?: false,
        cases: [
          {"Some", "wsome (toU32 55)",
           fn v ->
             "(match #{v} motive (λ _ → U32) | wsome y => addi y (toU32 2) | wnone => toU32 0)"
           end},
          {"None", "wnone",
           fn v ->
             "(match #{v} motive (λ _ → U32) | wsome _ => toU32 0 | wnone => toU32 88)"
           end}
        ]
      },
      %{
        id: "BoxF",
        canon: "BoxF",
        inner_spec: "AliasBoxF",
        inner_beta: "((λ (Z : Type) → Z) BoxF)",
        lay: {:data, "BoxF"},
        cty: "BoxF *",
        hfa?: true,
        cases: [
          {"A", "boxF x",
           fn v ->
             "(match #{v} motive (λ _ → U32) | boxF y => f2uMuro (fadd y (f32 2.5)))"
           end}
        ]
      },
      %{
        id: "PolyBoxF32",
        canon: "PolyBox F32",
        inner_spec: "PolyBox (ChainF32)",
        inner_beta: "PolyBox ((λ (Z : Type) → Z) F32)",
        lay: {:data, "PolyBox"},
        cty: "PolyBox *",
        hfa?: false,
        cases: [
          {"A", "pbox x",
           fn v ->
             "(match #{v} motive (λ _ → U32) | pbox y => f2uMuro (fmul y (f32 2.0)))"
           end}
        ]
      },
      %{
        id: "MaybePF32",
        canon: "MaybeP F32",
        inner_spec: "MaybeP (IdTy AliasF32)",
        inner_beta: "MaybeP ((λ (Z : Type) → Z) F32)",
        lay: {:data, "MaybeP"},
        cty: "MaybeP *",
        hfa?: false,
        cases: [
          {"Just", "pjust x",
           fn v ->
             "(match #{v} motive (λ _ → U32) | pnothing => toU32 0 | pjust y => f2uMuro (fadd y (f32 3.0)))"
           end},
          {"Nothing", "pnothing",
           fn v ->
             "(match #{v} motive (λ _ → U32) | pnothing => toU32 91 | pjust _ => toU32 0)"
           end}
        ]
      },
      %{
        id: "Color",
        canon: "Color",
        inner_spec: "AliasColor",
        inner_beta: "((λ (Z : Type) → Z) Color)",
        lay: {:data, "Color"},
        cty: "Color",
        hfa?: false,
        cases: [
          {"R", "cred",
           fn v -> "(match #{v} motive (λ _ → U32) | cred => toU32 31 | cblue => toU32 32)" end},
          {"B", "cblue",
           fn v -> "(match #{v} motive (λ _ → U32) | cred => toU32 31 | cblue => toU32 32)" end}
        ]
      },
      %{
        id: "UColor",
        canon: "UColor",
        inner_spec: "AliasUColor",
        inner_beta: "((λ (Z : Type) → Z) UColor)",
        lay: {:data, "UColor"},
        cty: "UColor",
        hfa?: false,
        cases: [
          {"R0", "ured",
           fn v -> "(match #{v} motive (λ _ → U32) | ured => toU32 41 | ublue => toU32 42)" end},
          {"B1", "ublue",
           fn v -> "(match #{v} motive (λ _ → U32) | ured => toU32 41 | ublue => toU32 42)" end}
        ]
      },
      %{
        id: "PairOptU32F32",
        canon: "(Opt U32) × F32",
        inner_spec: "(AliasOptU32) × (ChainF32)",
        inner_beta: "(Opt ((λ (Z : Type) → Z) U32)) × ((λ (Z : Type) → Z) F32)",
        lay: {:pair, {:opt, :u32}, :f32},
        cty: "void *",
        hfa?: false,
        cases: [
          {"Some", "(wsome (toU32 7), x)",
           fn v ->
             "(let (o, y) = #{v} in match o motive (λ _ → U32) | wsome k => addi k (f2uMuro y) | wnone => toU32 0)"
           end},
          {"None", "(wnone, x)",
           fn v ->
             "(let (o, y) = #{v} in match o motive (λ _ → U32) | wsome _ => toU32 0 | wnone => f2uMuro (fneg y))"
           end}
        ]
      },
      %{
        id: "PairOptF32PBF32",
        canon: "(Opt F32) × (PolyBox F32)",
        inner_spec: "(AliasOptF32) × (PolyBox ChainF32)",
        inner_beta: "(Opt ((λ (Z : Type) → Z) F32)) × (PolyBox ((λ (Z : Type) → Z) F32))",
        lay: {:pair, {:opt, :f32}, {:data, "PolyBox"}},
        cty: "void *",
        hfa?: false,
        cases: [
          {"Some", "(wsome x, pbox (f32 2.0))",
           fn v ->
             "(let (o, b) = #{v} in match b motive (λ _ → U32) | pbox z => (match o motive (λ _ → U32) | wsome y => f2uMuro (fadd y z) | wnone => toU32 0))"
           end},
          {"None", "(wnone, pbox x)",
           fn v ->
             "(let (o, b) = #{v} in match b motive (λ _ → U32) | pbox z => (match o motive (λ _ → U32) | wsome _ => toU32 0 | wnone => f2uMuro z))"
           end}
        ]
      }
    ]

    ext_types = [
      %{
        id: "OptBoxF",
        canon: "Opt BoxF",
        inner_spec: "Opt (IdTy AliasBoxF)",
        inner_beta: "Opt ((λ (Z : Type) → Z) BoxF)",
        lay: {:opt, {:data, "BoxF"}},
        cty: "muro__opt_d_BoxF",
        hfa?: false,
        cases: [
          {"Some", "wsome (boxF x)",
           fn v ->
             "(match #{v} motive (λ _ → U32) | wsome b => (match b motive (λ _ → U32) | boxF y => f2uMuro (fadd y (f32 1.0))) | wnone => toU32 0)"
           end},
          {"None", "wnone",
           fn v ->
             "(match #{v} motive (λ _ → U32) | wsome _ => toU32 0 | wnone => toU32 61)"
           end}
        ]
      },
      %{
        id: "OptPolyBoxF32",
        canon: "Opt (PolyBox F32)",
        inner_spec: "Opt (PolyBox (IdTy AliasF32))",
        inner_beta: "Opt (PolyBox ((λ (Z : Type) → Z) F32))",
        lay: {:opt, {:data, "PolyBox"}},
        cty: "muro__opt_d_PolyBox",
        hfa?: false,
        cases: [
          {"Some", "wsome (pbox x)",
           fn v ->
             "(match #{v} motive (λ _ → U32) | wsome b => (match b motive (λ _ → U32) | pbox y => f2uMuro (fadd y (f32 2.0))) | wnone => toU32 0)"
           end},
          {"None", "wnone",
           fn v ->
             "(match #{v} motive (λ _ → U32) | wsome _ => toU32 0 | wnone => toU32 62)"
           end}
        ]
      },
      %{
        id: "OptWrapPB",
        canon: "Opt WrapPB",
        inner_spec: "Opt (AliasWrapPB)",
        inner_beta: "Opt ((λ (Z : Type) → Z) WrapPB)",
        lay: {:opt, {:data, "WrapPB"}},
        cty: "muro__opt_d_WrapPB",
        hfa?: false,
        cases: [
          {"Some", "wsome (mkWPB (pbox x))",
           fn v ->
             "(match #{v} motive (λ _ → U32) | wsome w => (match w motive (λ _ → U32) | mkWPB b => (match b motive (λ _ → U32) | pbox y => f2uMuro (fadd y (f32 3.0)))) | wnone => toU32 0)"
           end},
          {"None", "wnone",
           fn v ->
             "(match #{v} motive (λ _ → U32) | wsome _ => toU32 0 | wnone => toU32 63)"
           end}
        ]
      },
      %{
        id: "StreamF32",
        canon: "Stream F32",
        inner_spec: "Stream (ChainF32)",
        inner_beta: "Stream ((λ (Z : Type) → Z) F32)",
        lay: {:stream, :f32},
        cty: "muro__stream *",
        hfa?: false,
        cases: [
          {"S", "unfold x (λ (+ s : F32) → (s, fadd s (f32 1.5)))",
           fn v ->
             "(let (h0, t0) = uncons #{v} in let (h1, _t1) = uncons t0 in f2uMuro (fadd h0 h1))"
           end}
        ]
      }
    ]

    spec_spellings_for = fn t ->
      id = t.id

      [
        {"S0Direct", t.canon},
        {"S1Alias", "Alias#{id}"},
        {"S2Chain", "Chain#{id}"},
        {"S3Id", "IdTy (#{t.inner_spec})"},
        {"S4Const", "ConstTy (Chain#{id}) Nat"},
        {"S5Apply", "ApplyTy IdTy (Alias#{id})"},
        {"S6Beta", "(λ (X : Type) → X) (#{t.inner_beta})"},
        {"S7HOBeta", "(λ (F : Π (Y : Type) → Type) → F (Alias#{id})) (λ (Y : Type) → Y)"},
        {"S8Match", "(match wtrue motive (λ _ → Type) | wtrue => Alias#{id} | wfalse => Nat)"},
        {"S9Letp",
         "(let (k, _m) = ((λ (p : Nat × Nat) → p) (0, 1)) in match k motive (λ _ → Type) | 0 => Alias#{id} | suc _ => Nat)"}
      ]
    end

    nospec_spellings_for = fn t ->
      [
        {"NS0Direct", t.canon},
        {"NS1Beta", "(λ (X : Type) → X) (#{t.inner_beta})"},
        {"NS2HOBeta", "(λ (F : Π (Y : Type) → Type) → F (#{t.inner_beta})) (λ (Y : Type) → Y)"},
        {"NS3Match",
         "(match wfalse motive (λ _ → Type) | wtrue => Nat | wfalse => #{t.inner_beta})"}
      ]
    end

    build_book_src = fn types, spellings_fn, with_specs?, with_stream? ->
      stream_decl =
        if with_stream? do
          """
          ν Stream (A : Type) : Type where
            uncons : Stream A → A × Stream A
          """
        else
          ""
        end

      base_decls = """
      #{stream_decl}
      data Color : Type where
        cred : Color
        cblue : Color

      unboxed data UColor : Type where
        ured : UColor
        ublue : UColor

      data BoxF : Type where
        boxF : F32 → BoxF

      data PolyBox (A : Type) : Type where
        pbox : A → PolyBox A

      data MaybeP (A : Type) : Type where
        pnothing : MaybeP A
        pjust : A → MaybeP A

      data WrapPB : Type where
        mkWPB : PolyBox F32 → WrapPB

      def polyId : run Π (-A : Type) → Π (x : A) → A :=
        λ (-A : Type) → λ (x : A) → x

      def mkPBox : run Π (-A : Type) → Π (x : A) → PolyBox A :=
        λ (-A : Type) → λ (x : A) → pbox x

      def f2uPos : run Π (+y : F32) → U32 :=
        λ (+y : F32) →
          match flt y (f32 2.0) motive (λ _ → U32)
            | wtrue => toU32 100
            | wfalse =>
              (match flt y (f32 3.25) motive (λ _ → U32)
                | wtrue => toU32 250
                | wfalse =>
                  (match flt y (f32 4.25) motive (λ _ → U32)
                    | wtrue => toU32 375
                    | wfalse => toU32 500))

      def f2uMuro : run Π (+y : F32) → U32 :=
        λ (+y : F32) →
          match fle y y motive (λ _ → U32)
            | wtrue =>
              (match flt y (f32 0.0) motive (λ _ → U32)
                | wtrue => addi (toU32 1000) (f2uPos (fneg y))
                | wfalse => f2uPos y)
            | wfalse => toU32 9999
      """

      spec_decls =
        if with_specs? do
          helper_aliases = """
          def IdTy : spec Π (X : Type) → Type := λ (X : Type) → X
          def ConstTy : spec Π (X : Type) → Π (Y : Type) → Type := λ (X : Type) → λ (_Y : Type) → X
          def ApplyTy : spec Π (F : Π (X : Type) → Type) → Π (T : Type) → Type :=
            λ (F : Π (X : Type) → Type) → λ (T : Type) → F T
          def AliasWrapPB : spec Type := WrapPB
          def AliasBoxF : spec Type := BoxF
          def ChainBoxF : spec Type := AliasBoxF
          def AliasF32 : spec Type := F32
          def ChainF32 : spec Type := AliasF32
          """

          per_type_aliases =
            types
            |> Enum.reject(&(&1.id in ["F32", "BoxF"]))
            |> Enum.map_join("\n", fn t ->
              """
              def Alias#{t.id} : spec Type := #{t.canon}
              def Chain#{t.id} : spec Type := Alias#{t.id}
              """
            end)

          shadow_decls = """
          data ShadowDataA (AliasF32 : Type) : Type where
            mkSDA : (λ (X : Type) → X) AliasF32 → ShadowDataA AliasF32

          data ShadowDataUC (UColor : Type) : Type where
            mkSDUC : IdTy UColor → ShadowDataUC UColor

          def shadowRunA : run Π (-AliasF32 : Type) → Π (v : AliasF32) → AliasF32 :=
            λ (-AliasF32 : Type) → λ (v : AliasF32) → v
          """

          helper_aliases <> "\n" <> per_type_aliases <> "\n" <> shadow_decls
        else
          ""
        end

      items =
        for t <- types, {stag, sp} <- spellings_fn.(t) do
          key = "#{t.id}#{stag}"
          dname = "H#{key}"
          cname = "mk#{key}"
          pdname = "HP#{key}"
          pcname = "mkp#{key}"

          runs =
            Enum.map_join(t.cases, "\n", fn {ctag, expr, read_fn} ->
              rname = "run#{key}#{ctag}"
              mk_val = "val#{key}#{ctag}"

              # Exercises: constructor store into Hold<key>, cross from canonical type into <sp>,
              # let-binding from polyId (<sp>), and PolyBox (<sp>) void-pointer/slot round-trip.
              """
              def #{mk_val} : run Π (+x : F32) → #{t.canon} := λ (+x : F32) → #{expr}

              def #{rname} : run Π (+x : F32) → U32 :=
                λ (+x : F32) →
                  match wrap#{key} ((λ (z : #{sp}) → z) (polyId (#{sp}) (#{mk_val} x))) motive (λ _ → U32)
                    | #{cname} v1 =>
                      (match mkPBox (#{sp}) v1 motive (λ _ → U32)
                        | pbox v2 => #{read_fn.("(id#{key} v2)")})
              """
            end)

          decls = """
          data #{dname} : Type where
            #{cname} : #{sp} → #{dname}

          data #{pdname} : Type where
            #{pcname} : (#{sp}) × F32 → #{pdname}

          def wrap#{key} : run Π (v : #{sp}) → #{dname} := λ (v : #{sp}) → #{cname} v
          def id#{key} : run Π (v : #{sp}) → #{sp} := λ (v : #{sp}) → v
          #{runs}
          """

          {t, stag, key, dname, cname, pdname, decls}
        end

      src = base_decls <> "\n" <> spec_decls <> "\n" <> Enum.map_join(items, "\n", &elem(&1, 6))
      {src, items}
    end

    run_property_suite = fn label, types, spellings_fn, with_specs?, with_stream?, run_qemu? ->
      {src, items} = build_book_src.(types, spellings_fn, with_specs?, with_stream?)
      {:ok, parsed} = Muro.Parser.parse(src)
      assert :ok == Muro.Check.check_sig(Muro.Prelude.for_check(parsed))
      book = parsed |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

      if not with_specs?, do: assert(Muro.IR.spec_defs(book) == %{})

      assert {:ok, funs} = Muro.IR.elaborate(book, refuse_f32: false)
      funs_by_name = Map.new(funs, &{&1.name, &1})
      reps = Muro.IR.Rep.of_book(book)
      assert {:ok, c_out} = Muro.Emit.C.outline(book, label)
      assert {:ok, c_h, c_src, _sigs} = Muro.Emit.C.prepare(book, label)
      assert {:ok, rs_out} = Muro.Emit.Rust.outline(book, label)
      assert {:ok, rs_src} = Muro.Emit.Rust.render(book, label)
      refute c_h =~ "muro__opt_opaque"
      refute c_src =~ "*(UColor *)"
      refute rs_src =~ "Option<muro__Erased>"

      if with_specs? do
        assert {:boxed, [{"mkSDA", [{"_", :opaque, :live}]}]} = reps["ShadowDataA"]
        assert {:boxed, [{"mkSDUC", [{"_", :opaque, :live}]}]} = reps["ShadowDataUC"]
        assert funs_by_name["shadowRunA"].params == [{"v", :opaque, :affine}]
        assert funs_by_name["shadowRunA"].ret == :opaque
      end

      c_data =
        Map.new(for %{name: n, constructors: [%{fields: fs}]} <- c_out.layouts, do: {n, fs})

      rs_data =
        Map.new(for %{name: n, constructors: [%{fields: fs}]} <- rs_out.layouts, do: {n, fs})

      asm_ctx = %{reps: reps, fpu?: true, cpu: :cortex_m4f, heap?: false}

      # 1) Static layout identity across all spellings of every type on Rep, IR, C, Rust, and AsmProto.
      for {t, _stag, key, dname, _cname, pdname, _decls} <- items do
        want = t.lay
        want_pair = {:pair, want, :f32}

        assert {:boxed, [{_, [{"_", ^want, :live}]}]} = reps[dname],
               "#{label} #{dname}: Rep disagreed"

        assert {:boxed, [{_, [{"_", ^want_pair, :live}]}]} = reps[pdname],
               "#{label} #{pdname}: nested Pair Rep disagreed"

        id_fun = Map.fetch!(funs_by_name, "id#{key}")
        assert id_fun.params == [{"v", want, :affine}], "#{label} id#{key} param layout disagreed"
        assert id_fun.ret == want, "#{label} id#{key} ret layout disagreed"

        assert Map.fetch!(c_data, dname) == [want]
        assert Map.fetch!(c_data, pdname) == [want_pair]
        assert Map.fetch!(rs_data, dname) == [want]
        assert Map.fetch!(rs_data, pdname) == [want_pair]

        d_decl = Enum.find(book, &(Map.get(&1, :kind) == :data and &1.name == dname))
        [ctor] = d_decl.ctors
        [got_cty] = Muro.Emit.C.ctor_field_ctypes(d_decl, ctor, book, "")
        assert String.trim(got_cty) == t.cty, "#{label} #{dname} C field type disagreed"

        if run_qemu? do
          if t.hfa? do
            assert Muro.Emit.AsmProto.shape({:data, dname}, asm_ctx) == {1, 4, :s1}
          else
            assert Muro.Emit.AsmProto.hfa_words({:data, dname}, asm_ctx) == nil
          end
        end
      end

      # 2) IR.Eval ground truth + verify all spellings of each type & case produce identical results!
      all_calls =
        for {t, _stag, key, _dname, _cname, _pdname, _} <- items,
            {ctag, _expr, _read} <- t.cases do
          {t.id, ctag, "run#{key}#{ctag}"}
        end

      eval_by_call =
        Map.new(all_calls, fn {_tid, _ctag, rname} ->
          assert {:ok, {:word, :u32, v}} = Muro.IR.Eval.call(funs, rname, [{:f32, x_bits}])
          {rname, v}
        end)

      for t <- types, {ctag, _, _} <- t.cases do
        vals =
          for {^t, _stag, key, _, _, _, _} <- items do
            Map.fetch!(eval_by_call, "run#{key}#{ctag}")
          end

        assert length(Enum.uniq(vals)) == 1,
               "#{label} #{t.id}/#{ctag} disagreed across spellings: #{inspect(vals)}"
      end

      call_names = Enum.map(all_calls, &elem(&1, 2))
      expected_vals = Enum.map(call_names, &Map.fetch!(eval_by_call, &1))

      # 3) Compile and execute on C (-O0 and -O2 with -std=c11 -Wall -Wextra -Werror)
      pdir = tmp_dir!("prop-#{label}")
      File.write!(Path.join(pdir, "#{label}.h"), c_h)
      File.write!(Path.join(pdir, "#{label}.c"), c_src)

      c_prints =
        Enum.map_join(call_names, "\n", fn r ->
          "  printf(\"%08x\\n\", (unsigned)#{r}(x));"
        end)

      File.write!(Path.join(pdir, "main.c"), """
      #include <stdio.h>
      #include <stdint.h>
      #include <string.h>
      #include "#{label}.h"
      static float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
      int main(void) {
        float x = u2f(0x#{hex8(x_bits)}u);
      #{c_prints}
        return 0;
      }
      """)

      for opt_flag <- ["-O0", "-O2"] do
        bin = "c_#{String.trim_leading(opt_flag, "-")}"

        {co, cs} =
          System.cmd(
            cc_bin!(),
            [
              opt_flag,
              "-std=c11",
              "-Wall",
              "-Wextra",
              "-Werror",
              "#{label}.c",
              "main.c",
              "-o",
              bin
            ],
            cd: pdir,
            stderr_to_stdout: true
          )

        assert cs == 0, "#{label} C (#{opt_flag}) failed:\n#{co}"
        {ro, rs} = System.cmd(Path.join(pdir, bin), [], cd: pdir, stderr_to_stdout: true)
        assert rs == 0, ro
        assert parse_hex_lines(ro) == expected_vals
      end

      # 4) Compile and execute on Rust (-O -F unsafe_code -D warnings)
      File.write!(Path.join(pdir, "#{label}.rs"), rs_src)

      rs_prints =
        Enum.map_join(call_names, "\n", fn r ->
          "    println!(\"{:08x}\", #{label}::#{r}(x));"
        end)

      File.write!(Path.join(pdir, "main.rs"), """
      mod #{label};
      fn main() {
          let x = f32::from_bits(0x#{hex8(x_bits)}u32);
      #{rs_prints}
      }
      """)

      {ro2, rs2} =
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
          cd: pdir,
          stderr_to_stdout: true
        )

      assert rs2 == 0, "#{label} Rust failed:\n#{ro2}"
      {r_out, r_st} = System.cmd(Path.join(pdir, "rs_bin"), [], cd: pdir, stderr_to_stdout: true)
      assert r_st == 0, r_out
      assert parse_hex_lines(r_out) == expected_vals

      # 5) Compile and execute on QEMU Cortex-M4F (:alloc and :slots)
      if run_qemu? do
        for lowering <- [:alloc, :slots] do
          qdir = tmp_dir!("qemu-prop-#{label}-#{lowering}")

          assert {:ok, asm} =
                   Muro.Emit.Asm.render(book, label, cpu: :cortex_m4f, lowering: lowering)

          File.write!(Path.join(qdir, "#{label}.s"), asm)
          File.write!(Path.join(qdir, "link.ld"), qemu_linker_script())

          asm_calls =
            Enum.map_join(call_names, "\n", fn r ->
              """
                ldr r0, =0x#{hex8(x_bits)}
                vmov s0, r0
                bl #{r}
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

          #{asm_calls}
            movs r0, #0x18
            ldr r1, =0x20026
            bkpt #0xAB
          .Lhalt:
            b .Lhalt

          #{qemu_print_hex_asm()}
          """

          File.write!(Path.join(qdir, "harness.s"), harness)
          assemble_vfp!(qdir, "cortex-m4", "#{label}.s")
          assemble_vfp!(qdir, "cortex-m4", "harness.s")

          {ld_out, ld_st} =
            System.cmd(
              tool!("arm-none-eabi-ld"),
              ["-T", "link.ld", "--nmagic", "-o", "prog.elf", "harness.o", "#{label}.o"],
              cd: qdir,
              stderr_to_stdout: true
            )

          assert ld_st == 0, ld_out
          {qout, qst} = qemu_run!(qdir, "mps2-an386")
          assert qst == 0, qout
          assert parse_hex_lines(qout) == expected_vals
        end
      end
    end

    run_property_suite.("propM4Spec", m4_types, spec_spellings_for, true, false, true)
    run_property_suite.("propM4Nospec", m4_types, nospec_spellings_for, false, false, true)
    run_property_suite.("propExtSpec", ext_types, spec_spellings_for, true, true, false)
    run_property_suite.("propExtNospec", ext_types, nospec_spellings_for, false, true, false)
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

  test "review regressions: recursive/eliminator spec normalization, nu streams, IR Check/Eval/Loop, and NatPrim" do
    # 1. Recursive spec type family (eliminator clears `seen`) and closed mdata eliminator.
    src_rec = """
    data Tag : Type where
      tF : Tag
      tN : Tag

    def Repeat : spec Π (n : Nat) → Π (A : Type) → Type :=
      λ (n : Nat) → λ (A : Type) →
        match n motive (λ _ → Type)
          | 0 => A
          | suc k => Repeat k A

    def TyTag : spec Π (t : Tag) → Type :=
      λ (t : Tag) →
        match t motive (λ _ → Type)
          | tF => F32
          | tN => Nat

    def addRep : run Π (x : Repeat 2 F32) → F32 :=
      λ (x : Repeat 2 F32) → fadd x (f32 1.0)

    def addTag : run Π (x : TyTag tF) → F32 :=
      λ (x : TyTag tF) → fadd x (f32 2.0)
    """

    {:ok, book_rec} = Muro.Parser.parse(src_rec)
    assert Muro.Check.check_sig(Muro.Prelude.for_check(book_rec)) == :ok
    assert {:ok, funs_rec} = Muro.IR.elaborate(book_rec, refuse_f32: false)
    assert Enum.find(funs_rec, &(&1.name == "addRep")).params == [{"x", :f32, :affine}]
    assert Enum.find(funs_rec, &(&1.name == "addTag")).params == [{"x", :f32, :affine}]
    assert {:error, "c:machine" <> _} = Muro.IR.elaborate(book_rec, refuse_f32: true)

    # 2. `Tensor F32` behind a spec alias stays refused under `refuse_f32: true`.
    src_tens = """
    def TensAlias : spec Type := Tensor F32 (toI64 4)
    def dropTens : run Π (_ : TensAlias) → Nat := λ (_ : TensAlias) → 0
    """

    {:ok, book_tens} = Muro.Parser.parse(src_tens)
    assert Muro.Check.check_sig(Muro.Prelude.for_check(book_tens)) == :ok
    assert {:error, "c:machine" <> _} = Muro.IR.elaborate(book_tens, refuse_f32: true)

    # 3. `nu` stream with shadowed parameter name `X` resolves to `{:stream, :f32}`,
    #    and non-stream `nu X . Step (Opt X) X` is rejected without leaking `:nu_self`.
    book_nu = [
      %{
        name: "Step",
        mode: :spec,
        type: {:pi, :affine, :typ, "X", {:pi, :affine, :typ, "Y", :typ}},
        body:
          {:lam, :affine, :typ, "X",
           {:lam, :affine, :typ, "Y", {:prod, {:var, "X"}, {:var, "Y"}}}}
      },
      %{
        name: "GoodS",
        mode: :spec,
        type: :typ,
        body: {:nu, "X", {:app, {:app, {:var, "Step"}, :f32ty}, {:var, "X"}}}
      },
      %{
        name: "BadS",
        mode: :spec,
        type: :typ,
        body:
          {:nu, "X", {:app, {:app, {:var, "Step"}, {:word, :opt, [{:var, "X"}]}}, {:var, "X"}}}
      }
    ]

    assert Muro.IR.type_layout(book_nu, {:var, "GoodS"}, %{}, nil) == {:stream, :f32}

    bad_nu_lay = Muro.IR.type_layout(book_nu, {:var, "BadS"}, %{}, nil)
    assert bad_nu_lay == :opaque
    refute inspect(bad_nu_lay) =~ "nu_self"

    # 4. `Muro.IR.Check` validates `:f32` ops/arities/operands/flit range, and `Eval` guards negative flit.
    bad_funs = [
      %{name: "bad_op", export: true, params: [], ret: :f32, body: {:f32, :bogus, []}},
      %{name: "bad_lit", export: true, params: [], ret: :f32, body: {:f32, {:flit, -1}, []}},
      %{
        name: "bad_arg",
        export: true,
        params: [],
        ret: :f32,
        body: {:f32, :fadd, [:ze, {:f32, {:flit, 0}, []}]}
      }
    ]

    for fun <- bad_funs do
      assert {:error, [_ | _]} = Muro.IR.Check.check([fun])
    end

    assert {:error, {:stuck_f32, {:flit, -1}, []}} =
             Muro.IR.Eval.eval([], {:f32, {:flit, -1}, []}, %{})

    # 5. `Muro.IR.Check` normalizes constructor fields (unboxed alias in pair, Data wrapper over applied spec, Buf beta-redex).
    src_unboxed_alias = """
    unboxed data Vec2 : Type where
      mkV2 : U32 → U32 → Vec2

    def MyVec2 : spec Type := Vec2

    data Holder : Type where
      mkHolder : MyVec2 → Holder

    def sneak : run Π (h : Holder) → Nat :=
      λ (h : Holder) →
        match h motive (λ _ → Nat)
          | mkHolder v => let (a, b) = (v, 0) in b
    """

    {:ok, book_ua} = Muro.Parser.parse(src_unboxed_alias)
    assert Muro.Check.check_sig(Muro.Prelude.for_check(book_ua)) == :ok
    assert {:error, msg_ua} = Muro.Emit.C.render(book_ua, "ua")
    assert msg_ua =~ "c:unboxed"

    src_data_wrap = """
    def Id : spec Π (A : Type) → Type := λ (A : Type) → A

    data Wrap : Type where
      mkW : Id F32 → Wrap

    def dup : run Π (+w : Wrap) → Wrap × Wrap := λ (+w : Wrap) → (w, w)
    def useWrap : run Π (x : F32) → Wrap × Wrap := λ (x : F32) → dup (mkW x)
    """

    {:ok, book_dw} = Muro.Parser.parse(src_data_wrap)
    assert Muro.Check.check_sig(Muro.Prelude.for_check(book_dw)) == :ok
    assert {:ok, {_h, _c}} = Muro.Emit.C.render(book_dw, "dw")

    # 6. `Muro.IR.Loop.try_join` declines joining a `:reuse` F32 fold into an affine-field constructor.
    src_join = """
    data PairF : Type where
      mkPF : F32 → F32 → PairF

    def sqF : run Π (+x : F32) → F32 := λ (+x : F32) → fmul x x

    def foldPair : run Π (+s : Slice) → PairF :=
      λ (+s : Slice) →
        mkPF
          (sliceFold F32 (f32 1.0) (λ (b : U8) → λ (r : Slice) → λ (acc : F32) → sqF acc) s)
          (sliceFold F32 (f32 0.0) (λ (b : U8) → λ (r : Slice) → λ (acc : F32) → fadd acc (f32 1.0)) s)
    """

    {:ok, book_join} = Muro.Parser.parse(src_join)
    assert Muro.Check.check_sig(Muro.Prelude.for_check(book_join)) == :ok
    assert {:ok, {_h, _c}} = Muro.Emit.C.render(book_join, "join_f32")

    reuse_loop_ir = [
      %{
        name: "reuseJoin",
        export: true,
        params: [{"s", :slice, :reuse}],
        ret: {:data, "PairF"},
        body:
          {:con, "PairF", "mkPF",
           [
             {:loop, [], {"b", :u8, :affine}, {"r", :slice, :affine}, {"acc", :f32, :reuse},
              {:f32, {:flit, 0x3F800000}, []}, {:var, "s"}, :none,
              {:f32, :fmul, [{:var, "acc"}, {:var, "acc"}]}},
             {:loop, [], {"b2", :u8, :affine}, {"r2", :slice, :affine}, {"acc2", :f32, :affine},
              {:f32, {:flit, 0}, []}, {:var, "s"}, :none,
              {:f32, :fadd, [{:var, "acc2"}, {:f32, {:flit, 0x3F800000}, []}]}}
           ]}
      }
    ]

    looped_reuse = Muro.IR.Loop.funs(reuse_loop_ir, book: book_join)
    assert Muro.IR.Check.check(looped_reuse, book: book_join) == :ok

    # 7. `NatPrim.refine_funs` terminates on cyclic `Pi` specs and peels erased `Pi` codomains.
    cyclic_book = [
      %{
        name: "LoopPi",
        mode: :spec,
        type: :typ,
        body: {:pi, :erased, :nat, "x", {:var, "LoopPi"}}
      },
      %{
        name: "cycRun",
        mode: :run,
        type: {:var, "LoopPi"},
        body: :ze
      }
    ]

    assert [%{name: "cycRun"}] =
             Muro.Emit.NatPrim.refine_funs(
               [%{name: "cycRun", params: [], ret: :opaque, body: :ze}],
               cyclic_book,
               type_param: true
             )

    # 8. Stream `unfold` `coerce_opt_tm` compares `head` against `head_lay` (not full step pair).
    src_unf_head = """
    def optHeadStream : run Stream (Nat × Opt U8) :=
      unfold (wsome (f32 1.0)) (λ (+s : Opt F32) → ((0, wnone), s))
    """

    {:ok, book_uh} = Muro.Parser.parse(src_unf_head)
    assert Muro.Check.check_sig(Muro.Prelude.for_check(book_uh)) == :ok
    assert {:ok, funs_uh} = Muro.IR.elaborate(book_uh, refuse_f32: false)
    step_uh = Enum.find(funs_uh, &(&1.name == "step0"))
    refute inspect(step_uh.body) =~ "{:opt, :f32}"
  end

  test "review regressions: C and Rust dependent matches, fused F32 sliceFold, Opt streams, and nested Opt unpack" do
    dir = tmp_dir!("c_rust_regressions")

    src = """
    data Bool : Type where
      btrue : Bool
      bfalse : Bool

    data Box (A : Type) : Type where
      box : A → Box A

    def boxNestedF32 : run Π (b1 : Bool) → Π (b2 : Bool) → Box F32 :=
      λ (b1 : Bool) → λ (b2 : Bool) →
        box
          (match b1 motive (λ _ → F32)
            | btrue =>
              (match b2 motive (λ _ → F32)
                | btrue => f32 1.5
                | bfalse => f32 2.5)
            | bfalse => f32 3.5)

    def boxNestedPoly : run Π (-A : Type) → Π (b1 : Bool) → Π (b2 : Bool) → Π (x : A) → Π (y : A) → Π (z : A) → A :=
      λ (-A : Type) → λ (b1 : Bool) → λ (b2 : Bool) → λ (x : A) → λ (y : A) → λ (z : A) →
        match b1 motive (λ _ → A)
          | btrue =>
            (match b2 motive (λ _ → A)
              | btrue => x
              | bfalse => y)
          | bfalse => z

    def drop : run Π (-A : Type) → Π (x : A) → Nat :=
      λ (-A : Type) → λ (_ : A) → 0

    def foldBoxDrop : run Π (b : Box F32) → Π (s : Slice) → Nat :=
      λ (b : Box F32) → λ (s : Slice) →
        match b motive (λ _ → Nat)
          | box x => drop F32 (sliceFold F32 x (λ (u : U8) → λ (r : Slice) → λ (acc : F32) → acc) s)

    def foldBoxSum : run Π (b : Box F32) → Π (s : Slice) → F32 :=
      λ (b : Box F32) → λ (s : Slice) →
        match b motive (λ _ → F32)
          | box x => sliceFold F32 x (λ (u : U8) → λ (r : Slice) → λ (acc : F32) → fadd acc (f32 1.0)) s

    def foldOptF32 : run Π (s : Slice) → F32 :=
      λ (s : Slice) →
        match sliceFold (Opt F32) wnone (λ (u : U8) → λ (r : Slice) → λ (acc : Opt F32) → wsome (f32 1.0)) s motive (λ _ → F32)
          | wsome x => x
          | wnone => f32 0.0

    def optStream : run Stream (Opt F32) :=
      unfold wnone (λ (+s : Opt F32) → (s, s))

    def unwrapNestedOpt : run Π (b : Box (Opt (Opt F32))) → Opt (Opt F32) :=
      λ (b : Box (Opt (Opt F32))) →
        match b motive (λ _ → Opt (Opt F32))
          | box o => o
    """

    {:ok, book} = Muro.Parser.parse(src)
    assert Muro.Check.check_sig(Muro.Prelude.for_check(book)) == :ok

    # C compiles cleanly with -Wall -Wextra -Werror (and a minimal fold-only book still emits f32_block).
    assert {:ok, {h_src, c_src}} = Muro.Emit.C.render(book, "creg")
    File.write!(Path.join(dir, "creg.h"), h_src)
    File.write!(Path.join(dir, "creg.c"), c_src)
    cc = tool!("cc")

    {out_c, rc_c} =
      System.cmd(
        cc,
        [
          "-std=c11",
          "-O2",
          "-Wall",
          "-Wextra",
          "-Werror",
          "-c",
          Path.join(dir, "creg.c"),
          "-o",
          Path.join(dir, "creg.o")
        ],
        stderr_to_stdout: true
      )

    assert rc_c == 0, "C compile failed:\n#{out_c}"

    # Minimal book where F32 only appears in a fused sliceFold over Box F32 must still emit f32_block.
    src_fold_only = """
    data Box (A : Type) : Type where
      box : A → Box A

    def drop : run Π (-A : Type) → Π (x : A) → Nat :=
      λ (-A : Type) → λ (_ : A) → 0

    def foldBoxOnly : run Π (b : Box F32) → Π (s : Slice) → Nat :=
      λ (b : Box F32) → λ (s : Slice) →
        match b motive (λ _ → Nat)
          | box x => drop F32 (sliceFold F32 x (λ (u : U8) → λ (r : Slice) → λ (acc : F32) → acc) s)
    """

    {:ok, book_fo} = Muro.Parser.parse(src_fold_only)
    assert Muro.Check.check_sig(Muro.Prelude.for_check(book_fo)) == :ok
    assert {:ok, {h_fo, c_fo}} = Muro.Emit.C.render(book_fo, "fold_only")
    assert c_fo =~ "muro__f32_from_bits"
    File.write!(Path.join(dir, "fold_only.h"), h_fo)
    File.write!(Path.join(dir, "fold_only.c"), c_fo)

    {out_fo, rc_fo} =
      System.cmd(
        cc,
        [
          "-std=c11",
          "-O2",
          "-Wall",
          "-Wextra",
          "-Werror",
          "-c",
          Path.join(dir, "fold_only.c"),
          "-o",
          Path.join(dir, "fold_only.o")
        ],
        stderr_to_stdout: true
      )

    assert rc_fo == 0, "fold-only C compile failed:\n#{out_fo}"

    # Rust compiles cleanly with -F unsafe_code -D warnings.
    assert {:ok, rs_src} = Muro.Emit.Rust.render(book, "rreg")
    rs_path = Path.join(dir, "rreg.rs")
    File.write!(rs_path, rs_src)

    {out_rs, rc_rs} =
      System.cmd(
        rustc_bin!(),
        [
          "--edition=2021",
          "--crate-type=lib",
          "-F",
          "unsafe_code",
          "-D",
          "warnings",
          rs_path,
          "-o",
          Path.join(dir, "librreg.rlib")
        ],
        stderr_to_stdout: true
      )

    assert rc_rs == 0, "Rust compile failed:\n#{out_rs}"
  end

  test "review regressions: Cortex-M asm 10-cycle pcopy, AsmScope flit term, Opt F32 non-FPU hint, and AsmBcat f32" do
    # 1. 4 GPR + 16 F32 pairwise-swapped call (10 disjoint 2-cycles) must not trip `pcopy_loop`.
    src_swap = """
    def callee : run
      Π (u0 : U32) → Π (u1 : U32) → Π (u2 : U32) → Π (u3 : U32) →
      Π (f0 : F32) → Π (f1 : F32) → Π (f2 : F32) → Π (f3 : F32) →
      Π (f4 : F32) → Π (f5 : F32) → Π (f6 : F32) → Π (f7 : F32) →
      Π (f8 : F32) → Π (f9 : F32) → Π (f10 : F32) → Π (f11 : F32) →
      Π (f12 : F32) → Π (f13 : F32) → Π (f14 : F32) → Π (f15 : F32) → F32 :=
      λ (_ : U32) → λ (_ : U32) → λ (_ : U32) → λ (_ : U32) →
      λ (f0 : F32) → λ (_ : F32) → λ (_ : F32) → λ (_ : F32) →
      λ (_ : F32) → λ (_ : F32) → λ (_ : F32) → λ (_ : F32) →
      λ (_ : F32) → λ (_ : F32) → λ (_ : F32) → λ (_ : F32) →
      λ (_ : F32) → λ (_ : F32) → λ (_ : F32) → λ (_ : F32) → f0

    def caller : run
      Π (u0 : U32) → Π (u1 : U32) → Π (u2 : U32) → Π (u3 : U32) →
      Π (f0 : F32) → Π (f1 : F32) → Π (f2 : F32) → Π (f3 : F32) →
      Π (f4 : F32) → Π (f5 : F32) → Π (f6 : F32) → Π (f7 : F32) →
      Π (f8 : F32) → Π (f9 : F32) → Π (f10 : F32) → Π (f11 : F32) →
      Π (f12 : F32) → Π (f13 : F32) → Π (f14 : F32) → Π (f15 : F32) → F32 :=
      λ (u0 : U32) → λ (u1 : U32) → λ (u2 : U32) → λ (u3 : U32) →
      λ (f0 : F32) → λ (f1 : F32) → λ (f2 : F32) → λ (f3 : F32) →
      λ (f4 : F32) → λ (f5 : F32) → λ (f6 : F32) → λ (f7 : F32) →
      λ (f8 : F32) → λ (f9 : F32) → λ (f10 : F32) → λ (f11 : F32) →
      λ (f12 : F32) → λ (f13 : F32) → λ (f14 : F32) → λ (f15 : F32) →
        callee u1 u0 u3 u2 f1 f0 f3 f2 f5 f4 f7 f6 f9 f8 f11 f10 f13 f12 f15 f14
    """

    {:ok, book_swap} = Muro.Parser.parse(src_swap)
    assert Muro.Check.check_sig(Muro.Prelude.for_check(book_swap)) == :ok
    assert {:ok, asm_src} = Muro.Emit.Asm.render(book_swap, "swap20", cpu: :cortex_m4f)
    assert asm_src =~ "caller:"

    # 2. `AsmScope.term/1` handles IR `{:f32, {:flit, bits}, []}` without crashing.
    assert Muro.Emit.AsmScope.term({:f32, {:flit, 0}, []}) ==
             "an F32 literal has no Cortex-M0 lowering"

    # 3. `Opt F32` on non-FPU targets preserves the FPU hint.
    src_opt_f32 = """
    def idOptF32 : run Π (x : Opt F32) → Opt F32 := λ (x : Opt F32) → x
    """

    {:ok, book_opt} = Muro.Parser.parse(src_opt_f32)
    assert Muro.Check.check_sig(Muro.Prelude.for_check(book_opt)) == :ok
    assert {:error, msg_m0} = Muro.Emit.Asm.render(book_opt, "opt_f32", cpu: :cortex_m0)
    assert msg_m0 =~ "has no FPU; use --asm-cpu cortex-m4f or cortex-m7"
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
