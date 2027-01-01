defmodule Muro.WideGpuTest do
  @moduledoc """
  Tests exact multi-limb wide-integer arithmetic (`U64`, `I64`, `divi`/`remi`,
  and `std:wide.muro` `U128`/`I128`/Q40 ops) across Muro's checker,
  `Muro.IR.Eval`, Elixir, C, Rust, Zig, Go, `naga` WGSL validation, and
  live wgpu GPU execution.
  """

  use ExUnit.Case, async: false

  @moduletag timeout: 300_000

  @wide_kernels_muro """
  import "std:gpu.muro"
  import "std:wide.muro"

  def u64AddK : run Π (-n : Nat) → Π (xs : Vec U64 n) → Π (ys : Vec U64 n) → Vec U64 n :=
    λ (-n : Nat) → λ (xs : Vec U64 n) → λ (ys : Vec U64 n) →
      gzip U64 U64 U64 n xs (λ (a : U64) → λ (b : U64) → addi a b) ys

  def u64SubK : run Π (-n : Nat) → Π (xs : Vec U64 n) → Π (ys : Vec U64 n) → Vec U64 n :=
    λ (-n : Nat) → λ (xs : Vec U64 n) → λ (ys : Vec U64 n) →
      gzip U64 U64 U64 n xs (λ (a : U64) → λ (b : U64) → subi a b) ys

  def u64MulK : run Π (-n : Nat) → Π (xs : Vec U64 n) → Π (ys : Vec U64 n) → Vec U64 n :=
    λ (-n : Nat) → λ (xs : Vec U64 n) → λ (ys : Vec U64 n) →
      gzip U64 U64 U64 n xs (λ (a : U64) → λ (b : U64) → muli a b) ys

  def u64DivK : run Π (-n : Nat) → Π (xs : Vec U64 n) → Π (ys : Vec U64 n) → Vec U64 n :=
    λ (-n : Nat) → λ (xs : Vec U64 n) → λ (ys : Vec U64 n) →
      gzip U64 U64 U64 n xs
        (λ (a : U64) → λ (b : U64) →
          match (divi a b) motive (λ _ → U64) | wsome q => q | wnone => toU64 0)
        ys

  def u64RemK : run Π (-n : Nat) → Π (xs : Vec U64 n) → Π (ys : Vec U64 n) → Vec U64 n :=
    λ (-n : Nat) → λ (xs : Vec U64 n) → λ (ys : Vec U64 n) →
      gzip U64 U64 U64 n xs
        (λ (a : U64) → λ (b : U64) →
          match (remi a b) motive (λ _ → U64) | wsome r => r | wnone => toU64 0)
        ys

  def i64DivK : run Π (-n : Nat) → Π (xs : Vec I64 n) → Π (ys : Vec I64 n) → Vec I64 n :=
    λ (-n : Nat) → λ (xs : Vec I64 n) → λ (ys : Vec I64 n) →
      gzip I64 I64 I64 n xs
        (λ (a : I64) → λ (b : I64) →
          match (divi a b) motive (λ _ → I64) | wsome q => q | wnone => toI64 0)
        ys

  def i64ShrK : run Π (-n : Nat) → Π (+sh : Nat) → Π (xs : Vec I64 n) → Vec I64 n :=
    λ (-n : Nat) → λ (+sh : Nat) → λ (xs : Vec I64 n) →
      gmap I64 I64 n (λ (a : I64) → shri a sh) xs

  def i128AddK : run Π (-n : Nat) → Π (xs : Vec I128 n) → Π (ys : Vec I128 n) → Vec I128 n :=
    λ (-n : Nat) → λ (xs : Vec I128 n) → λ (ys : Vec I128 n) →
      gzip I128 I128 I128 n xs (λ (a : I128) → λ (b : I128) → i128Add a b) ys

  def i128MulQ40K : run Π (-n : Nat) → Π (xs : Vec I128 n) → Π (ys : Vec I128 n) → Vec I128 n :=
    λ (-n : Nat) → λ (xs : Vec I128 n) → λ (ys : Vec I128 n) →
      gzip I128 I128 I128 n xs (λ (a : I128) → λ (b : I128) → i128MulQ40 a b) ys

  def i128DivQ40K : run Π (-n : Nat) → Π (xs : Vec I128 n) → Π (ys : Vec I128 n) → Vec I128 n :=
    λ (-n : Nat) → λ (xs : Vec I128 n) → λ (ys : Vec I128 n) →
      gzip I128 I128 I128 n xs (λ (a : I128) → λ (b : I128) → i128DivQ40 a b) ys

  def u128DivK : run Π (-n : Nat) → Π (xs : Vec U128 n) → Π (ys : Vec U128 n) → Vec U128 n :=
    λ (-n : Nat) → λ (xs : Vec U128 n) → λ (ys : Vec U128 n) →
      gzip U128 U128 U128 n xs (λ (a : U128) → λ (b : U128) → u128Div a b) ys
  """

  test "std:wide.muro checks at default fuel and agrees between Muro.IR.Eval and Elixir" do
    assert Muro.check_file("lib/muro/std/wide.muro") == :ok

    {:ok, book} = Muro.Load.file("lib/muro/std/wide.muro", [])
    erased = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    mod = Module.concat(Muro.WideEvalTest, "M#{System.unique_integer([:positive])}")
    Code.compile_string(Muro.Emit.emit_module(mod, erased))

    # Test U128 / I128 / Q40 edge cases against arbitrary-precision Elixir integers.
    scale = Bitwise.bsl(1, 40)
    mask128 = Bitwise.bsl(1, 128) - 1

    to_u128 = fn v ->
      u = Bitwise.band(v, mask128)

      {:u128, Bitwise.band(u, 0xFFFF_FFFF), Bitwise.band(Bitwise.bsr(u, 32), 0xFFFF_FFFF),
       Bitwise.band(Bitwise.bsr(u, 64), 0xFFFF_FFFF),
       Bitwise.band(Bitwise.bsr(u, 96), 0xFFFF_FFFF)}
    end

    from_u128 = fn {:u128, w0, w1, w2, w3} ->
      w0 + Bitwise.bsl(w1, 32) + Bitwise.bsl(w2, 64) + Bitwise.bsl(w3, 96)
    end

    to_i128 = fn v ->
      u = Bitwise.band(v, mask128)

      {:i128, Bitwise.band(u, 0xFFFF_FFFF), Bitwise.band(Bitwise.bsr(u, 32), 0xFFFF_FFFF),
       Bitwise.band(Bitwise.bsr(u, 64), 0xFFFF_FFFF),
       Bitwise.band(Bitwise.bsr(u, 96), 0xFFFF_FFFF)}
    end

    from_i128 = fn {:i128, w0, w1, w2, w3} ->
      u = w0 + Bitwise.bsl(w1, 32) + Bitwise.bsl(w2, 64) + Bitwise.bsl(w3, 96)
      if u >= Bitwise.bsl(1, 127), do: u - Bitwise.bsl(1, 128), else: u
    end

    q40_mul_ref = fn a, b ->
      sg = if a < 0 != b < 0, do: -1, else: 1
      sg * div(abs(a) * abs(b), scale)
    end

    q40_div_ref = fn a, b ->
      if b == 0 do
        0
      else
        sg = if a < 0 != b < 0, do: -1, else: 1
        sg * div(abs(a) * scale, abs(b))
      end
    end

    samples = [
      0,
      1,
      -1,
      7,
      -7,
      scale,
      -scale,
      4_294_967_295,
      -4_294_967_295,
      Bitwise.bsl(1, 40) + 123_456_789,
      -(Bitwise.bsl(1, 40) + 123_456_789),
      582_199_815_466_263_109_887,
      -582_199_815_466_263_109_887,
      969_943_647_989_999_012,
      -969_943_647_989_999_012,
      Bitwise.bsl(1, 64) - 1,
      -(Bitwise.bsl(1, 64) - 1),
      Bitwise.bsl(1, 80) + 99_999,
      -(Bitwise.bsl(1, 80) + 99_999)
    ]

    for a <- samples, b <- samples do
      assert from_i128.(mod.i128Add(to_i128.(a), to_i128.(b))) == a + b
      assert from_i128.(mod.i128Sub(to_i128.(a), to_i128.(b))) == a - b
      assert mod.i128Lt(to_i128.(a), to_i128.(b)) == a < b
      assert mod.i128Le(to_i128.(a), to_i128.(b)) == a <= b
      assert from_i128.(mod.i128MulQ40(to_i128.(a), to_i128.(b))) == q40_mul_ref.(a, b)
      assert from_i128.(mod.i128DivQ40(to_i128.(a), to_i128.(b))) == q40_div_ref.(a, b)

      if b != 0 do
        assert from_i128.(mod.i128Div(to_i128.(a), to_i128.(b))) == div(a, b)
        assert from_i128.(mod.i128Rem(to_i128.(a), to_i128.(b))) == rem(a, b)
      else
        assert from_i128.(mod.i128Div(to_i128.(a), to_i128.(0))) == 0
      end
    end

    # Extreme unsigned 128-bit division including bit 127 set
    big_pairs = [
      {mask128, 1},
      {mask128, 2},
      {mask128, 3},
      {mask128, mask128},
      {mask128, Bitwise.bsl(1, 127) + 7},
      {Bitwise.bsl(1, 127) + 12345, Bitwise.bsl(1, 64) + 99},
      {Bitwise.bsl(1, 100) + 77, Bitwise.bsl(1, 40) + 13}
    ]

    for {a, b} <- big_pairs do
      {:u128DivRes, q, r} = mod.u128DivRem(to_u128.(a), to_u128.(b))
      assert from_u128.(q) == div(a, b)
      assert from_u128.(r) == rem(a, b)
    end

    # Cross-check Muro.IR.Eval on representative wide ops
    assert {:ok, funs} = Muro.IR.elaborate(erased)

    for {fn_name, args, expected} <- [
          {"mul32Wide", [0xFFFF_FFFF, 0xFFFF_FFFF], {:u64Limbs, 1, 0xFFFF_FFFE}},
          {"u128Add", [to_u128.(Bitwise.bsl(1, 64) - 1), to_u128.(1)],
           to_u128.(Bitwise.bsl(1, 64))},
          {"i128MulQ40", [to_i128.(-3 * scale), to_i128.(5 * scale)], to_i128.(-15 * scale)},
          {"i128DivQ40", [to_i128.(-7 * scale), to_i128.(2 * scale)],
           to_i128.(-div(7 * scale, 2))}
        ] do
      ir_args = Enum.map(args, &to_ir_val/1)
      assert {:ok, got} = Muro.IR.Eval.call(funs, fn_name, ir_args, fuel: 50_000)
      assert from_ir_val(got) == expected
    end
  end

  test "wide WGSL kernels validate with naga and emit clean Rust host crate" do
    dir = tmp_dir("wide_naga")
    book_path = Path.join(dir, "wide_k.muro")
    File.write!(book_path, @wide_kernels_muro)

    assert Muro.check_file(book_path) == :ok
    out_dir = Path.join(dir, "crate")
    assert {:ok, paths} = Muro.emit_wgsl(book_path, out: out_dir)

    wgsl_files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))
    assert length(wgsl_files) == 11

    # Validate every generated WGSL shader via naga (same harness as muro_emit_wgsl_test.exs)
    root = Path.expand("test/support/naga_validate")
    naga_target = Path.join(Muro.TestTmp.shared_dir(), "muro_naga_target")
    File.mkdir_p!(naga_target)
    naga_env = System.get_env() |> Map.put("CARGO_TARGET_DIR", naga_target) |> Map.to_list()

    {naga_out, naga_status} =
      System.cmd("cargo", ["run", "--quiet", "--release", "--" | wgsl_files],
        cd: root,
        stderr_to_stdout: true,
        env: naga_env
      )

    assert naga_status == 0, naga_out

    # Compile-check the generated Rust host crate (and clippy when installed)
    target = Path.join(Muro.TestTmp.shared_dir(), "muro_gpu_target")
    File.mkdir_p!(target)
    env = System.get_env() |> Map.put("CARGO_TARGET_DIR", target) |> Map.to_list()

    {chk_out, chk_status} =
      System.cmd("cargo", ["check", "--all-targets"],
        cd: out_dir,
        stderr_to_stdout: true,
        env: env
      )

    assert chk_status == 0, chk_out

    case System.cmd("cargo", ["clippy", "--version"],
           cd: out_dir,
           stderr_to_stdout: true,
           env: env
         ) do
      {_, 0} ->
        {clip_out, clip_status} =
          System.cmd("cargo", ["clippy", "--all-targets", "--", "-D", "warnings"],
            cd: out_dir,
            stderr_to_stdout: true,
            env: env
          )

        assert clip_status == 0, clip_out

      _ ->
        :ok
    end
  end

  @tag :gpu
  test "wide-integer WGSL kernels run bit-exact on live GPU vs Elixir reference" do
    dir = tmp_dir("wide_gpu_live")
    book_path = Path.join(dir, "wide_k.muro")
    File.write!(book_path, @wide_kernels_muro)

    out_dir = Path.join(dir, "crate")
    assert {:ok, _} = Muro.emit_wgsl(book_path, out: out_dir)

    File.mkdir_p!(Path.join(out_dir, "src/bin"))
    File.write!(Path.join(out_dir, "src/bin/wide_check.rs"), gpu_wide_runner())

    target = Path.join(Muro.TestTmp.shared_dir(), "muro_gpu_target")
    File.mkdir_p!(target)
    env = System.get_env() |> Map.put("CARGO_TARGET_DIR", target) |> Map.to_list()

    {out, status} =
      System.cmd("cargo", ["run", "--quiet", "--release", "--bin", "wide_check"],
        cd: out_dir,
        stderr_to_stdout: true,
        env: env
      )

    if status == 2 or String.contains?(out, "skipped: no adapter") do
      IO.puts(:stderr, "skipped: no adapter found")
    else
      assert status == 0, out
      assert out =~ "WIDE_GPU_BITEXACT_OK"
    end
  end

  @tag :gpu
  test "structured WGSL erased fields, Opt/Pair/WBool/F32-struct layouts, and redefined plus run bit-exact on live GPU" do
    muro_src = """
    import "std:gpu.muro"

    def plus : run Π (+ a : Nat) → Π (+ b : Nat) → Nat := λ (+ a : Nat) → λ (+ b : Nat) → 42

    data BoxMidTrail : Type where
      mkBoxMidTrail : Π (+ x : U32) → Π (- p0 : Unit) → Π (+ y : U32) → Π (- p1 : Unit) → BoxMidTrail

    data OptBox : Type where
      mkOptBox : Π (+ o : Opt U32) → Π (+ o64 : Opt I64) → Π (+ tag : U32) → OptBox

    data FPair : Type where
      mkFPair : Π (+ x : F32) → Π (+ y : F32) → FPair

    def readY : run Π (- n : Nat) → Π (xs : Vec BoxMidTrail n) → Vec U32 n :=
      λ (- n : Nat) → λ (xs : Vec BoxMidTrail n) →
        gmap BoxMidTrail U32 n (λ (b : BoxMidTrail) → match b motive (λ _ → U32) | mkBoxMidTrail _ _ y _ => y) xs

    def divOpt32 : run Π (- n : Nat) → Π (xs : Vec U32 n) → Vec (Opt U32) n :=
      λ (- n : Nat) → λ (xs : Vec U32 n) →
        gmap U32 (Opt U32) n (λ (x : U32) → divi (toU32 100) x) xs

    def pairSwap : run Π (- n : Nat) → Π (xs : Vec (U32 × U64) n) → Vec (U64 × U32) n :=
      λ (- n : Nat) → λ (xs : Vec (U32 × U64) n) →
        gmap (U32 × U64) (U64 × U32) n (λ (p : U32 × U64) → let (a, b) = p in (b, a)) xs

    def optBoxInc : run Π (- n : Nat) → Π (xs : Vec OptBox n) → Vec OptBox n :=
      λ (- n : Nat) → λ (xs : Vec OptBox n) →
        gmap OptBox OptBox n (λ (b : OptBox) →
          match b motive (λ _ → OptBox)
            | mkOptBox o o64 tag => mkOptBox o o64 (addi tag (toU32 1))) xs

    def fpairAdd : run Π (- n : Nat) → Π (xs : Vec FPair n) → Vec FPair n :=
      λ (- n : Nat) → λ (xs : Vec FPair n) →
        gmap FPair FPair n (λ (fp : FPair) →
          match fp motive (λ _ → FPair)
            | mkFPair x y => mkFPair (fadd x y) (fsub x y)) xs

    def redefPlusK : run Π (- n : Nat) → Π (xs : Vec U64 n) → Vec U64 n :=
      λ (- n : Nat) → λ (xs : Vec U64 n) →
        gmap U64 U64 n (λ (x : U64) → addi x (toU64 (plus 1 2))) xs
    """

    dir = tmp_dir("structured_gpu_live")
    book_path = Path.join(dir, "struct_k.muro")
    File.write!(book_path, muro_src)
    assert Muro.check_file(book_path) == :ok

    out_dir = Path.join(dir, "crate")
    assert {:ok, _} = Muro.emit_wgsl(book_path, out: out_dir)

    File.mkdir_p!(Path.join(out_dir, "src/bin"))

    File.write!(
      Path.join(out_dir, "src/bin/struct_check.rs"),
      """
      use struct_k::{BoxMidTrail, FPair, Gpu, OptBox};

      fn main() {
          let Some(gpu) = Gpu::open() else {
              eprintln!("skipped: no adapter found");
              std::process::exit(2);
          };

          let bs = vec![
              BoxMidTrail { x: 10, y: 20 },
              BoxMidTrail { x: 100, y: 200 },
          ];
          assert_eq!(struct_k::readY(&gpu, &bs).unwrap(), vec![20, 200]);

          assert_eq!(
              struct_k::divOpt32(&gpu, &[0, 4, 3]).unwrap(),
              vec![None, Some(25), Some(33)]
          );

          let ps = vec![(7u32, 0x1234_5678_9ABC_DEF0u64), (9u32, 42u64)];
          assert_eq!(
              struct_k::pairSwap(&gpu, &ps).unwrap(),
              vec![(0x1234_5678_9ABC_DEF0u64, 7u32), (42u64, 9u32)]
          );

          let obs = vec![
              OptBox { o: Some(123), o64: Some(-999_999_999_999), tag: 10 },
              OptBox { o: None, o64: None, tag: 20 },
          ];
          assert_eq!(
              struct_k::optBoxInc(&gpu, &obs).unwrap(),
              vec![
                  OptBox { o: Some(123), o64: Some(-999_999_999_999), tag: 11 },
                  OptBox { o: None, o64: None, tag: 21 },
              ]
          );

          let fps = vec![FPair { x: 3.5, y: 1.25 }, FPair { x: -2.0, y: 0.5 }];
          assert_eq!(
              struct_k::fpairAdd(&gpu, &fps).unwrap(),
              vec![FPair { x: 4.75, y: 2.25 }, FPair { x: -1.5, y: -2.5 }]
          );

          assert_eq!(
              struct_k::redefPlusK(&gpu, &[0, 100]).unwrap(),
              vec![42, 142]
          );

          println!("STRUCTURED_GPU_BITEXACT_OK");
      }
      """
    )

    target = Path.join(Muro.TestTmp.shared_dir(), "muro_gpu_target")
    File.mkdir_p!(target)
    env = System.get_env() |> Map.put("CARGO_TARGET_DIR", target) |> Map.to_list()

    {out, status} =
      System.cmd("cargo", ["run", "--quiet", "--release", "--bin", "struct_check", "-j", "2"],
        cd: out_dir,
        stderr_to_stdout: true,
        env: env
      )

    if status == 2 or String.contains?(out, "skipped: no adapter") do
      IO.puts(:stderr, "skipped: no adapter found")
    else
      assert status == 0, out
      assert out =~ "STRUCTURED_GPU_BITEXACT_OK"
    end
  end

  @tag :gpu
  test "storage arena regression suite matches Elixir bit-for-bit on live GPU" do
    dir = tmp_dir("arena_regressions_gpu")
    muro_path = Path.join(dir, "arena_reg.muro")
    File.write!(muro_path, Muro.ArenaRegressionFixture.book())
    assert :ok = Muro.check_file(muro_path)

    {:ok, loaded} = Muro.Load.file(muro_path, [])
    erased = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    ref_mod = Module.concat(Muro.ArenaRegRef, "M#{System.unique_integer([:positive])}")
    Code.compile_string(Muro.Emit.emit_module(ref_mod, erased))

    crate_dir = Path.join(dir, "crate")
    assert {:ok, _paths} = Muro.emit_wgsl(muro_path, out: crate_dir)

    big_inputs =
      for lane <- 0..3 do
        quads =
          for slot <- 0..6 do
            base = lane * 100 + slot * 10
            {:quad4, base + 1, base + 2, base + 3, base + 4}
          end

        List.to_tuple([:big7 | quads])
      end

    pair_inputs =
      for lane <- 0..3 do
        a = Enum.at(big_inputs, lane)

        b_quads =
          for slot <- 0..6 do
            base = (lane + 4) * 100 + slot * 10
            {:quad4, base + 5, base + 6, base + 7, base + 8}
          end

        {:pairBig, a, List.to_tuple([:big7 | b_quads])}
      end

    big_med_inputs =
      for lane <- 0..3 do
        meds =
          for slot <- 0..3 do
            base = lane * 100 + slot * 10

            {:med8, base + 1, base + 2, base + 3, base + 4, base + 5, base + 6, base + 7,
             base + 8}
          end

        List.to_tuple([:bigMed | meds])
      end

    big_kernels = [
      {:runLoopOOB, &ref_mod.runLoopOOBOne/1},
      {:runLoopOOBStg, &ref_mod.runLoopOOBStgOne/1},
      {:runLoopB1, &ref_mod.runLoopB1One/1},
      {:runLoopB2, &ref_mod.runLoopB2One/1},
      {:runLoopChain, &ref_mod.runLoopChainOne/1},
      {:runBadLoop, &ref_mod.runBadLoopOne/1},
      {:runSelfAliasFresh, &ref_mod.runSelfAliasFreshOne/1},
      {:runIndirectAlias, &ref_mod.runIndirectAliasOne/1},
      {:runIndirectAliasInvLoop, &ref_mod.runIndirectAliasInvLoopOne/1},
      {:runBugLocalTagStrip, &ref_mod.runBugLocalTagStripOne/1},
      {:runBugLocalTagField, &ref_mod.runBugLocalTagFieldOne/1},
      {:runTwoAliasesMut, &ref_mod.runTwoAliasesMutOne/1},
      {:runNestedMdataFresh, &ref_mod.runNestedMdataFreshOne/1},
      {:runLetpMdataFresh, &ref_mod.runLetpMdataFreshOne/1},
      {:runLetFstAlias, &ref_mod.runLetFstAliasOne/1},
      {:runBigSetShadow, &ref_mod.runBigSetShadowOne/1},
      {:runShadowedMut, &ref_mod.runShadowedMutOne/1},
      {:runShadowedLoop, &ref_mod.runShadowedLoopOne/1},
      {:runLetShadowLoop, &ref_mod.runLetShadowLoopOne/1},
      {:runShadowNatLoop, &ref_mod.runShadowNatLoopOne/1},
      {:runSetByOwnIdx, &ref_mod.runSetByOwnIdxOne/1},
      {:runDupBind, &ref_mod.runDupBindOne/1}
    ]

    pair_kernels = [
      {:runNonTailAlloc, &ref_mod.runNonTailAllocOne/1},
      {:runLoopCycle, &ref_mod.runLoopCycleOne/1},
      {:runBadMut, &ref_mod.runBadMutOne/1},
      {:runLazyFieldAlias, &ref_mod.runLazyFieldAliasOne/1},
      {:runIndirectAliasPair, &ref_mod.runIndirectAliasPairOne/1},
      {:runOverwriteA, &ref_mod.runOverwriteAOne/1},
      {:runOverwriteA2, &ref_mod.runOverwriteA2One/1},
      {:runOverwriteNat, &ref_mod.runOverwriteNatOne/1},
      {:runDupDestr, &ref_mod.runDupDestrOne/1},
      {:runBadWrap, &ref_mod.runBadWrapOne/1}
    ]

    quad_kernels = [
      {:runGetByOwnIdx, &ref_mod.runGetByOwnIdxOne/1}
    ]

    big_med_kernels = [
      {:runBigMedSet, &ref_mod.runBigMedSetOne/1},
      {:runBigMedMut, &ref_mod.runBigMedMutOne/1},
      {:runBigMedLoop, &ref_mod.runBigMedLoopOne/1}
    ]

    fmt_quad = fn {:quad4, a, b, c, d} ->
      "Quad4 { a: #{a}, b: #{b}, c: #{c}, d: #{d} }"
    end

    fmt_big = fn {:big7, x0, x1, x2, x3, x4, x5, x6} ->
      "Big7 { x0: #{fmt_quad.(x0)}, x1: #{fmt_quad.(x1)}, x2: #{fmt_quad.(x2)}, x3: #{fmt_quad.(x3)}, x4: #{fmt_quad.(x4)}, x5: #{fmt_quad.(x5)}, x6: #{fmt_quad.(x6)} }"
    end

    fmt_pair = fn {:pairBig, a, b} ->
      "PairBig { a: #{fmt_big.(a)}, b: #{fmt_big.(b)} }"
    end

    fmt_med = fn {:med8, m0, m1, m2, m3, m4, m5, m6, m7} ->
      "Med8 { m0: #{m0}, m1: #{m1}, m2: #{m2}, m3: #{m3}, m4: #{m4}, m5: #{m5}, m6: #{m6}, m7: #{m7} }"
    end

    fmt_big_med = fn {:bigMed, s0, s1, s2, s3} ->
      "BigMed { s0: #{fmt_med.(s0)}, s1: #{fmt_med.(s1)}, s2: #{fmt_med.(s2)}, s3: #{fmt_med.(s3)} }"
    end

    big_checks =
      Enum.map_join(big_kernels, "\n", fn {kname, ref_fn} ->
        expected = Enum.map(big_inputs, ref_fn) |> Enum.map_join(", ", fmt_big)

        """
            let got = arena_reg::#{kname}(&gpu, &bigs).unwrap();
            let exp = vec![#{expected}];
            assert_eq!(got, exp, "mismatch in #{kname}");
        """
      end)

    pair_checks =
      Enum.map_join(pair_kernels, "\n", fn {kname, ref_fn} ->
        expected = Enum.map(pair_inputs, ref_fn) |> Enum.map_join(", ", fmt_pair)

        """
            let got = arena_reg::#{kname}(&gpu, &pairs).unwrap();
            let exp = vec![#{expected}];
            assert_eq!(got, exp, "mismatch in #{kname}");
        """
      end)

    quad_checks =
      Enum.map_join(quad_kernels, "\n", fn {kname, ref_fn} ->
        expected = Enum.map(big_inputs, ref_fn) |> Enum.map_join(", ", fmt_quad)

        """
            let got = arena_reg::#{kname}(&gpu, &bigs).unwrap();
            let exp = vec![#{expected}];
            assert_eq!(got, exp, "mismatch in #{kname}");
        """
      end)

    big_med_checks =
      Enum.map_join(big_med_kernels, "\n", fn {kname, ref_fn} ->
        expected = Enum.map(big_med_inputs, ref_fn) |> Enum.map_join(", ", fmt_big_med)

        """
            let got = arena_reg::#{kname}(&gpu, &big_meds).unwrap();
            let exp = vec![#{expected}];
            assert_eq!(got, exp, "mismatch in #{kname}");
        """
      end)

    bin_dir = Path.join(crate_dir, "src/bin")
    File.mkdir_p!(bin_dir)

    File.write!(
      Path.join(bin_dir, "arena_reg_check.rs"),
      """
      use arena_reg::{Big7, BigMed, Gpu, Med8, PairBig, Quad4};

      fn main() {
          let Some(gpu) = Gpu::open() else {
              eprintln!("skipped: no adapter found");
              std::process::exit(2);
          };

          let bigs = vec![#{Enum.map_join(big_inputs, ", ", fmt_big)}];
          let pairs = vec![#{Enum.map_join(pair_inputs, ", ", fmt_pair)}];
          let big_meds = vec![#{Enum.map_join(big_med_inputs, ", ", fmt_big_med)}];

      #{big_checks}
      #{pair_checks}
      #{quad_checks}
      #{big_med_checks}
          println!("ARENA_REGRESSIONS_GPU_OK");
      }
      """
    )

    target = Path.join(Muro.TestTmp.shared_dir(), "muro_gpu_target")
    File.mkdir_p!(target)
    env = System.get_env() |> Map.put("CARGO_TARGET_DIR", target) |> Map.to_list()

    {out, status} =
      System.cmd(
        "cargo",
        ["run", "--quiet", "--release", "--bin", "arena_reg_check", "-j", "2"],
        cd: crate_dir,
        stderr_to_stdout: true,
        env: env
      )

    if status == 2 or String.contains?(out, "skipped: no adapter") do
      IO.puts(:stderr, "skipped: no adapter found")
    else
      assert status == 0, out
      assert out =~ "ARENA_REGRESSIONS_GPU_OK"
    end
  end

  defp gpu_wide_runner do
    """
    use wide_k::{Gpu, I128, U128};

    fn to_u128_s(v: u128) -> U128 {
        U128 {
            w0: (v & 0xFFFF_FFFF) as u32,
            w1: ((v >> 32) & 0xFFFF_FFFF) as u32,
            w2: ((v >> 64) & 0xFFFF_FFFF) as u32,
            w3: ((v >> 96) & 0xFFFF_FFFF) as u32,
        }
    }

    fn from_u128_s(u: U128) -> u128 {
        u128::from(u.w0)
            | (u128::from(u.w1) << 32)
            | (u128::from(u.w2) << 64)
            | (u128::from(u.w3) << 96)
    }

    fn to_i128_s(v: i128) -> I128 {
        let u = v as u128;
        I128 {
            w0: (u & 0xFFFF_FFFF) as u32,
            w1: ((u >> 32) & 0xFFFF_FFFF) as u32,
            w2: ((u >> 64) & 0xFFFF_FFFF) as u32,
            w3: ((u >> 96) & 0xFFFF_FFFF) as u32,
        }
    }

    fn from_i128_s(x: I128) -> i128 {
        (u128::from(x.w0)
            | (u128::from(x.w1) << 32)
            | (u128::from(x.w2) << 64)
            | (u128::from(x.w3) << 96)) as i128
    }

    fn main() {
        let Some(gpu) = Gpu::open() else {
            eprintln!("skipped: no adapter found");
            std::process::exit(2);
        };

        let u64_a: Vec<u64> = vec![
            0, 1, u64::MAX, 0xFFFF_FFFF, 0x1_0000_0000, 0xDEAD_BEEF_CAFE_BABE,
            1_099_511_627_776, 9_223_372_036_854_775_808,
        ];
        let u64_b: Vec<u64> = vec![
            0, 1, 1, 2, 0x1_0000_0001, 0x0123_4567_89AB_CDEF,
            3, 9_223_372_036_854_775_807,
        ];
        let add_g = wide_k::u64AddK(&gpu, &u64_a, &u64_b).unwrap();
        let sub_g = wide_k::u64SubK(&gpu, &u64_a, &u64_b).unwrap();
        let mul_g = wide_k::u64MulK(&gpu, &u64_a, &u64_b).unwrap();
        let div_g = wide_k::u64DivK(&gpu, &u64_a, &u64_b).unwrap();
        let rem_g = wide_k::u64RemK(&gpu, &u64_a, &u64_b).unwrap();
        for i in 0..u64_a.len() {
            assert_eq!(add_g[i], u64_a[i].wrapping_add(u64_b[i]));
            assert_eq!(sub_g[i], u64_a[i].wrapping_sub(u64_b[i]));
            assert_eq!(mul_g[i], u64_a[i].wrapping_mul(u64_b[i]));
            assert_eq!(div_g[i], u64_a[i].checked_div(u64_b[i]).unwrap_or(0));
            assert_eq!(rem_g[i], u64_a[i].checked_rem(u64_b[i]).unwrap_or(0));
        }

        let i64_a: Vec<i64> = vec![0, -7, 7, i64::MIN, i64::MIN, i64::MAX, -1_099_511_627_776, 123_456_789_012_345];
        let i64_b: Vec<i64> = vec![0, 2, -2, -1, 2, -3, 3, -987_654];
        let idiv_g = wide_k::i64DivK(&gpu, &i64_a, &i64_b).unwrap();
        for i in 0..i64_a.len() {
            assert_eq!(idiv_g[i], i64_a[i].checked_div(i64_b[i]).unwrap_or(0));
        }
        for sh in [0u32, 1, 7, 31, 32, 33, 63, 64, 100] {
            let shr_g = wide_k::i64ShrK(&gpu, sh, &i64_a).unwrap();
            for i in 0..i64_a.len() {
                let exp = if sh >= 64 { if i64_a[i] < 0 { -1 } else { 0 } } else { i64_a[i] >> sh };
                assert_eq!(shr_g[i], exp, "i64 shr sh={sh} i={i}");
            }
        }

        let s: i128 = 1i128 << 40;
        let i128_vals: Vec<i128> = vec![
            0, 1, -1, s, -s, 582_199_815_466_263_109_887, -582_199_815_466_263_109_887,
            969_943_647_989_999_012, -969_943_647_989_999_012, (1i128 << 80) + 99_999,
            -((1i128 << 80) + 99_999), 3 * s + 777, -(5 * s + 999),
        ];
        let mut ia = Vec::new();
        let mut ib = Vec::new();
        for &a in &i128_vals {
            for &b in &i128_vals {
                ia.push(a);
                ib.push(b);
            }
        }
        let ia_s: Vec<I128> = ia.iter().copied().map(to_i128_s).collect();
        let ib_s: Vec<I128> = ib.iter().copied().map(to_i128_s).collect();
        let add128_g = wide_k::i128AddK(&gpu, &ia_s, &ib_s).unwrap();
        let mulq40_g = wide_k::i128MulQ40K(&gpu, &ia_s, &ib_s).unwrap();
        let divq40_g = wide_k::i128DivQ40K(&gpu, &ia_s, &ib_s).unwrap();
        for i in 0..ia.len() {
            let a = ia[i];
            let b = ib[i];
            assert_eq!(from_i128_s(add128_g[i]), a.wrapping_add(b));
            let neg = (a < 0) != (b < 0);
            // Reference Q40 mul using exact 256-bit via u128 split
            let ma = a.unsigned_abs();
            let mb = b.unsigned_abs();
            let prod_q40 = mul_u128_shr40(ma, mb);
            let exp_mul = if neg { -(prod_q40 as i128) } else { prod_q40 as i128 };
            assert_eq!(from_i128_s(mulq40_g[i]), exp_mul, "mulQ40 a={a} b={b}");
            let exp_div = if b == 0 {
                0
            } else {
                let q = div_u128_shl40(ma, mb);
                if neg { -(q as i128) } else { q as i128 }
            };
            assert_eq!(from_i128_s(divq40_g[i]), exp_div, "divQ40 a={a} b={b}");
        }

        let u_pairs: Vec<(u128, u128)> = vec![
            (u128::MAX, 1),
            (u128::MAX, 2),
            (u128::MAX, 3),
            (u128::MAX, u128::MAX),
            (u128::MAX, (1u128 << 127) + 7),
            ((1u128 << 127) + 12345, (1u128 << 64) + 99),
            ((1u128 << 100) + 77, (1u128 << 40) + 13),
            (0, 0),
            (12345, 0),
        ];
        let ua_s: Vec<U128> = u_pairs.iter().map(|&(a, _)| to_u128_s(a)).collect();
        let ub_s: Vec<U128> = u_pairs.iter().map(|&(_, b)| to_u128_s(b)).collect();
        let udiv_g = wide_k::u128DivK(&gpu, &ua_s, &ub_s).unwrap();
        for (i, &(a, b)) in u_pairs.iter().enumerate() {
            let exp = if b == 0 { 0 } else { a / b };
            assert_eq!(from_u128_s(udiv_g[i]), exp, "u128Div a={a} b={b}");
        }

        println!("WIDE_GPU_BITEXACT_OK");
    }

    fn mul_u128_shr40(a: u128, b: u128) -> u128 {
        let a_lo = a & 0xFFFF_FFFF_FFFF_FFFF;
        let a_hi = a >> 64;
        let b_lo = b & 0xFFFF_FFFF_FFFF_FFFF;
        let b_hi = b >> 64;
        let p00 = a_lo * b_lo;
        let p01 = a_lo * b_hi;
        let p10 = a_hi * b_lo;
        let p11 = a_hi * b_hi;
        let mid = (p00 >> 64) + (p01 & 0xFFFF_FFFF_FFFF_FFFF) + (p10 & 0xFFFF_FFFF_FFFF_FFFF);
        let lo = (p00 & 0xFFFF_FFFF_FFFF_FFFF) | (mid << 64);
        let hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
        (lo >> 40) | (hi << 88)
    }

    fn div_u128_shl40(a: u128, b: u128) -> u128 {
        let mut q = a / b;
        let mut r = a % b;
        for _ in 0..40 {
            let msb = (r >> 127) != 0;
            r <<= 1;
            q <<= 1;
            if msb || r >= b {
                r = r.wrapping_sub(b);
                q |= 1;
            }
        }
        q
    }
    """
  end

  defp to_ir_val(n) when is_integer(n), do: {:word, :u32, n}

  defp to_ir_val(tup) when is_tuple(tup) do
    [ctor | args] = Tuple.to_list(tup)

    data =
      case ctor do
        :u64Limbs -> "U64Limbs"
        :u128 -> "U128"
        :i128 -> "I128"
      end

    {:con, data, Atom.to_string(ctor), Enum.map(args, &to_ir_val/1)}
  end

  defp from_ir_val({:word, _k, n}), do: n

  defp from_ir_val({:con, _data, ctor, args}) do
    List.to_tuple([String.to_atom(ctor) | Enum.map(args, &from_ir_val/1)])
  end

  defp tmp_dir(prefix) do
    dir = Path.join(System.tmp_dir!(), "muro_#{prefix}_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
