defmodule Muro.EmitWgslVmTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 240_000

  defp tmp_dir(tag) do
    dir =
      Path.join(System.tmp_dir!(), "muro_wgsl_vm_#{tag}_#{System.unique_integer([:positive])}")

    File.rm_rf!(dir)
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end

  defp naga_validate!(wgsl_files) do
    root = Path.expand("test/support/naga_validate")
    naga_target = Path.join(Muro.TestTmp.shared_dir(), "muro_naga_target")
    File.mkdir_p!(naga_target)
    env = System.get_env() |> Map.put("CARGO_TARGET_DIR", naga_target) |> Map.to_list()

    {out, status} =
      System.cmd("cargo", ["run", "--quiet", "--release", "--" | wgsl_files],
        cd: root,
        stderr_to_stdout: true,
        env: env
      )

    assert status == 0, "naga_validate failed:\n#{out}"
  end

  defp gpu_cargo_env do
    target = Path.join(Muro.TestTmp.shared_dir(), "muro_gpu_target")
    File.mkdir_p!(target)
    System.get_env() |> Map.put("CARGO_TARGET_DIR", target) |> Map.to_list()
  end

  defp aliasing_and_pair_book do
    """
    import "std:gpu.muro"

    data Quad4 : Type where
      quad4 : Π (+a : U32) → Π (+b : U32) → Π (+c : U32) → Π (+d : U32) → Quad4

    data Big7 : Type where
      big7 :
        Π (+x0 : Quad4) → Π (+x1 : Quad4) → Π (+x2 : Quad4) → Π (+x3 : Quad4) →
        Π (+x4 : Quad4) → Π (+x5 : Quad4) → Π (+x6 : Quad4) → Big7

    data PairBig : Type where
      pairBig : Π (+a : Big7) → Π (+b : Big7) → PairBig

    data Color : Type where
      cRed : Color
      cGreen : Color
      cBlue : Color

    data VmTypesOut : Type where
      vmTypesOut :
        Π (+u8v : U8) → Π (+u32v : U32) → Π (+u64v : U64) → Π (+i64v : I64) →
        Π (+f32v : F32) → Π (+bv : WBool) → Π (+o32 : Opt U32) → Π (+o64 : Opt I64) →
        Π (+cv : Color) → Π (+pv : U32 × U32) → VmTypesOut

    def qOne : run Quad4 := quad4 (toU32 1) (toU32 2) (toU32 3) (toU32 4)
    def qTwo : run Quad4 := quad4 (toU32 10) (toU32 20) (toU32 30) (toU32 40)

    def qAdd : run Π (+p : Quad4) → Π (+q : Quad4) → Quad4 :=
      λ (+p : Quad4) → λ (+q : Quad4) →
        match p motive (λ _ → Quad4)
          | quad4 a0 a1 a2 a3 =>
              (match q motive (λ _ → Quad4)
                | quad4 b0 b1 b2 b3 =>
                    quad4 (addi a0 b0) (addi a1 b1) (addi a2 b2) (addi a3 b3))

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

    -- Arena-allocating helper that forces callers to remain in VM bytecode (not promoted as sp-free leaf).
    def mkSpBig : run Π (+v : Big7) → Big7 :=
      λ (+v : Big7) →
        match v motive (λ _ → Big7)
          | big7 x0 x1 x2 x3 x4 x5 x6 =>
              big7 (qAdd x0 (quad4 (toU32 0) (toU32 0) (toU32 0) (toU32 0))) x1 x2 x3 x4 x5 x6

    -- Defect 3 reproducer 1 (runC1Bc): two varying arena_ty? params (s, acc);
    -- acc reads lazy mdata field x0 of s while s is updated in place via bigSet.
    def loopC1Bc : run Π (+rem : Nat) → Π (+s : Big7) → Π (+acc : Big7) → PairBig :=
      λ (+rem : Nat) → λ (+s : Big7) → λ (+acc : Big7) →
        match rem motive (λ _ → PairBig)
          | 0 => pairBig (mkSpBig s) acc
          | suc r =>
              (match s motive (λ _ → PairBig)
                | big7 x0 _ _ _ _ _ _ =>
                    loopC1Bc r (bigSet s 0 qOne) (bigSet acc 0 x0))

    def runC1BcOne : run Π (+p : PairBig) → PairBig :=
      λ (+p : PairBig) →
        match p motive (λ _ → PairBig)
          | pairBig s acc => loopC1Bc 1 s acc

    def runC1Bc : run Π (-n : Nat) → Π (xs : Vec PairBig n) → Vec PairBig n :=
      λ (-n : Nat) → λ (xs : Vec PairBig n) → gmap PairBig PairBig n (λ (p : PairBig) → runC1BcOne p) xs

    -- Defect 3 reproducer 2 (runC2Bc): two varying arena_ty? params (s, acc);
    -- acc reads through a let alias `sa = s` while s is updated via bigSet.
    def loopC2Bc : run Π (+rem : Nat) → Π (+s : Big7) → Π (+acc : Big7) → PairBig :=
      λ (+rem : Nat) → λ (+s : Big7) → λ (+acc : Big7) →
        match rem motive (λ _ → PairBig)
          | 0 => pairBig (mkSpBig s) acc
          | suc r =>
              (λ (+sa : Big7) →
                loopC2Bc r (bigSet s 0 qOne) (bigSet acc 0 (bigGet sa 0))) s

    def runC2BcOne : run Π (+p : PairBig) → PairBig :=
      λ (+p : PairBig) →
        match p motive (λ _ → PairBig)
          | pairBig s acc => loopC2Bc 1 s acc

    def runC2Bc : run Π (-n : Nat) → Π (xs : Vec PairBig n) → Vec PairBig n :=
      λ (-n : Nat) → λ (xs : Vec PairBig n) → gmap PairBig PairBig n (λ (p : PairBig) → runC2BcOne p) xs

    -- Defect 3 extra 1: non-self-rec mutator with a let alias of mut_slot read in a later ctor field.
    def mutPairLetAlias : run Π (+p : PairBig) → PairBig :=
      λ (+p : PairBig) →
        (λ (+pa : PairBig) →
          match p motive (λ _ → PairBig)
            | pairBig a _ =>
                pairBig (bigSet a 0 qOne)
                  (match pa motive (λ _ → Big7) | pairBig aOld _ => aOld)) p

    def loopMutPairLet : run Π (+rem : Nat) → Π (+p : PairBig) → PairBig :=
      λ (+rem : Nat) → λ (+p : PairBig) →
        match rem motive (λ _ → PairBig)
          | 0 => p
          | suc r => loopMutPairLet r (mutPairLetAlias p)

    def runRetCtorLetAliasOne : run Π (+p : PairBig) → PairBig :=
      λ (+p : PairBig) → loopMutPairLet 1 p

    def runRetCtorLetAlias : run Π (-n : Nat) → Π (xs : Vec PairBig n) → Vec PairBig n :=
      λ (-n : Nat) → λ (xs : Vec PairBig n) → gmap PairBig PairBig n (λ (p : PairBig) → runRetCtorLetAliasOne p) xs

    -- Defect 3 extra 2: nested mdata inside ret_ctor field & inner mdata reading earlier-overwritten field.
    def mutPairNestedMdata : run Π (+p : PairBig) → PairBig :=
      λ (+p : PairBig) →
        match p motive (λ _ → PairBig)
          | pairBig a b =>
              pairBig (bigSet a 0 qOne)
                (match a motive (λ _ → Big7)
                  | big7 x0 _ _ _ _ _ _ => bigSet b 0 x0)

    def loopMutPairNested : run Π (+rem : Nat) → Π (+p : PairBig) → PairBig :=
      λ (+rem : Nat) → λ (+p : PairBig) →
        match rem motive (λ _ → PairBig)
          | 0 => p
          | suc r => loopMutPairNested r (mutPairNestedMdata p)

    def runRetCtorNestedMdataOne : run Π (+p : PairBig) → PairBig :=
      λ (+p : PairBig) → loopMutPairNested 1 p

    def runRetCtorNestedMdata : run Π (-n : Nat) → Π (xs : Vec PairBig n) → Vec PairBig n :=
      λ (-n : Nat) → λ (xs : Vec PairBig n) → gmap PairBig PairBig n (λ (p : PairBig) → runRetCtorNestedMdataOne p) xs

    -- Defect 3 extra 3: self-recursive mutator must not be called in-place with aliasing arg.
    def selfRecMut : run Π (+rem : Nat) → Π (+s : Big7) → Big7 :=
      λ (+rem : Nat) → λ (+s : Big7) →
        match rem motive (λ _ → Big7)
          | 0 => mkSpBig s
          | suc r =>
              match s motive (λ _ → Big7)
                | big7 x0 x1 x2 x3 x4 x5 x6 =>
                    selfRecMut r (big7 x6 x0 x1 x2 x3 x4 x5)

    def loopSelfRecCall : run Π (+rem : Nat) → Π (+s : Big7) → Big7 :=
      λ (+rem : Nat) → λ (+s : Big7) →
        match rem motive (λ _ → Big7)
          | 0 => s
          | suc r => loopSelfRecCall r (selfRecMut 2 s)

    def runSelfRecMutOne : run Π (+s : Big7) → Big7 :=
      λ (+s : Big7) → loopSelfRecCall 2 s

    def runSelfRecMut : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Big7 n (λ (s : Big7) → runSelfRecMutOne s) xs

    -- Defect 3 extra 4: inlined helper in :ret position under mutator frame.
    def swapPairTiny : run Π (+p : PairBig) → PairBig :=
      λ (+p : PairBig) →
        match p motive (λ _ → PairBig)
          | pairBig a b => pairBig b a

    def mutCallInlined : run Π (+p : PairBig) → PairBig :=
      λ (+p : PairBig) →
        match p motive (λ _ → PairBig)
          | pairBig a b =>
              match (eqi (match (bigGet a 0) motive (λ _ → U32) | quad4 x _ _ _ => x) (toU32 999999)) motive (λ _ → PairBig)
                | wtrue => pairBig (bigSet a 0 qTwo) b
                | wfalse => swapPairTiny p

    def loopInlinedRet : run Π (+rem : Nat) → Π (+p : PairBig) → PairBig :=
      λ (+rem : Nat) → λ (+p : PairBig) →
        match rem motive (λ _ → PairBig)
          | 0 => p
          | suc r => loopInlinedRet r (mutCallInlined p)

    def runInlinedRetOne : run Π (+p : PairBig) → PairBig :=
      λ (+p : PairBig) → loopInlinedRet 1 p

    def runInlinedRet : run Π (-n : Nat) → Π (xs : Vec PairBig n) → Vec PairBig n :=
      λ (-n : Nat) → λ (xs : Vec PairBig n) → gmap PairBig PairBig n (λ (p : PairBig) → runInlinedRetOne p) xs

    -- Defect 3 extra 5: multi-specialization callee under OP_CALL_RET from a mutator frame.
    def multiSpecSwap : run Π (+k : Nat) → Π (+p : PairBig) → PairBig :=
      λ (+k : Nat) → λ (+p : PairBig) →
        match k motive (λ _ → PairBig)
          | 0 => (match p motive (λ _ → PairBig) | pairBig a b => pairBig b a)
          | suc _ => p

    def mutCallMultiSpec : run Π (+p : PairBig) → PairBig :=
      λ (+p : PairBig) →
        match p motive (λ _ → PairBig)
          | pairBig a b =>
              match (eqi (match (bigGet a 0) motive (λ _ → U32) | quad4 x _ _ _ => x) (toU32 999999)) motive (λ _ → PairBig)
                | wtrue => pairBig (bigSet a 0 qTwo) b
                | wfalse => multiSpecSwap 0 (multiSpecSwap 1 p)

    def loopMultiSpecRet : run Π (+rem : Nat) → Π (+p : PairBig) → PairBig :=
      λ (+rem : Nat) → λ (+p : PairBig) →
        match rem motive (λ _ → PairBig)
          | 0 => p
          | suc r => loopMultiSpecRet r (mutCallMultiSpec p)

    def runMultiSpecRetOne : run Π (+p : PairBig) → PairBig :=
      λ (+p : PairBig) → loopMultiSpecRet 1 p

    def runMultiSpecRet : run Π (-n : Nat) → Π (xs : Vec PairBig n) → Vec PairBig n :=
      λ (-n : Nat) → λ (xs : Vec PairBig n) → gmap PairBig PairBig n (λ (p : PairBig) → runMultiSpecRetOne p) xs

    -- Defect 4 reproducer: promoted native WGSL leaf referencing a pair struct (`MuroPair_0`).
    def pairStep : run Π (+k : Nat) → Π (+p : U32 × U32) → U32 × U32 :=
      λ (+k : Nat) → λ (+p : U32 × U32) →
        match k motive (λ _ → U32 × U32)
          | 0 => p
          | suc r =>
              let (a, b) = p in
              (λ (+bb : U32) → pairStep r (addi a bb, addi bb (toU32 1))) b

    def runPairLeafOne : run Π (+p : U32 × U32) → U32 × U32 :=
      λ (+p : U32 × U32) → pairStep 8 p

    def runPairLeaf : run Π (-n : Nat) → Π (xs : Vec (U32 × U32) n) → Vec (U32 × U32) n :=
      λ (-n : Nat) → λ (xs : Vec (U32 × U32) n) → gmap (U32 × U32) (U32 × U32) n (λ (p : U32 × U32) → runPairLeafOne p) xs

    -- Broad VM value/opcode coverage: U8, U32, U64, I64, F32, WBool, Opt, enum switch, shifts, div/rem, pairs.
    def nextColor : run Π (+c : Color) → Color :=
      λ (+c : Color) →
        match c motive (λ _ → Color)
          | cRed => cGreen
          | cGreen => cBlue
          | cBlue => cRed

    def colorCode : run Π (+c : Color) → U32 :=
      λ (+c : Color) →
        match c motive (λ _ → U32)
          | cRed => toU32 11
          | cGreen => toU32 22
          | cBlue => toU32 33

    def sumLoop : run Π (+rem : Nat) → Π (+acc : U32) → U32 :=
      λ (+rem : Nat) → λ (+acc : U32) →
        match rem motive (λ _ → U32)
          | 0 => acc
          | suc r => sumLoop r (addi acc (toU32 r))

    def mkVmTypesOut : run
      Π (+u8v : U8) → Π (+u32v : U32) → Π (+u64v : U64) → Π (+i64v : I64) →
      Π (+f32v : F32) → Π (+bv : WBool) → Π (+o32 : Opt U32) → Π (+o64 : Opt I64) →
      Π (+cv : Color) → Π (+pv : U32 × U32) → VmTypesOut :=
      λ (+u8v : U8) → λ (+u32v : U32) → λ (+u64v : U64) → λ (+i64v : I64) →
      λ (+f32v : F32) → λ (+bv : WBool) → λ (+o32 : Opt U32) → λ (+o64 : Opt I64) →
      λ (+cv : Color) → λ (+pv : U32 × U32) →
        vmTypesOut u8v u32v u64v i64v f32v bv o32 o64 cv pv

    def runVmTypesOne : run Π (+x : U32) → VmTypesOut :=
      λ (+x : U32) →
        (λ (+spZero : U32) →
        (λ (+u8a : U8) →
        (λ (+u8b : U8) →
        (λ (+u8r : U8) →
        (λ (+u64v : U64) →
        (λ (+i64v : I64) →
        (λ (+f32v : F32) →
        (λ (+o32 : Opt U32) →
        (λ (+o64 : Opt I64) →
        (λ (+c : Color) →
          mkVmTypesOut
            u8r
            (addi (addi (sumLoop 10 (shli x 1)) (colorCode c)) spZero)
            u64v
            i64v
            f32v
            (lti x (toU32 3))
            o32
            o64
            c
            (pairStep 4 (x, addi x (toU32 2))))
        (nextColor (match (eqi (andi x (toU32 3)) (toU32 0)) motive (λ _ → Color)
          | wtrue => cRed
          | wfalse => (match (eqi (andi x (toU32 3)) (toU32 1)) motive (λ _ → Color)
            | wtrue => cGreen
            | wfalse => cBlue))))
        (divi i64v (subi (toI64 0) (toI64 3))))
        (divi (toU32 100) x))
        (fadd (f32 1.5) (fmul (f32 2.25) (f32 -0.5))))
        (shri (subi (toI64 0) (toI64 25)) 2))
        (addi (shli (asU64 x) 33) (toU64 7)))
        (shri (addi u8a u8b) 1))
        (toU8 250))
        (asU8 x))
        (subi (match (bigGet (mkSpBig (big7 qOne qOne qOne qOne qOne qOne qOne)) 0) motive (λ _ → U32) | quad4 a _ _ _ => a) (toU32 1))

    def runVmTypes : run Π (-n : Nat) → Π (xs : Vec U32 n) → Vec VmTypesOut n :=
      λ (-n : Nat) → λ (xs : Vec U32 n) → gmap U32 VmTypesOut n (λ (x : U32) → runVmTypesOne x) xs
    """
  end

  test "StructuredVm emits SSBO bytecode, resumable status, MuroPair_ structs, and no unused VM-inlined helpers" do
    dir = tmp_dir("vm_unit")
    path = Path.join(dir, "vm_unit.muro")
    File.write!(path, aliasing_and_pair_book())
    assert :ok = Muro.check_file(path)

    crate_dir = Path.join(dir, "crate")
    assert {:ok, paths} = Muro.emit_wgsl(path, out: crate_dir, force_vm: true)

    wgsl_files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))
    bc_files = Enum.filter(paths, &String.ends_with?(&1, ".bc"))
    assert length(wgsl_files) == 9
    assert length(bc_files) == 9

    # Defect 4: promoted leaf with U32 x U32 must declare struct MuroPair_0.
    pair_wgsl = File.read!(Path.join([crate_dir, "kernels", "runPairLeaf.wgsl"]))
    assert pair_wgsl =~ "struct MuroPair_0"
    assert pair_wgsl =~ "fn muro_f_pairStep"
    assert pair_wgsl =~ "var<storage, read> muro_bc: array<u32>;"
    assert pair_wgsl =~ "var<storage, read_write> muro_vm_status: array<atomic<u32>>;"
    assert pair_wgsl =~ "const MURO_VM_STATE_WORDS: u32 ="
    refute pair_wgsl =~ "var<private> muro_bc"

    # Nit 1: VM-inlined u32/u8 shifts and div/rem in runVmTypes must stay in VM bytecode
    # and must not pull unused WGSL helpers.
    types_wgsl = File.read!(Path.join([crate_dir, "kernels", "runVmTypes.wgsl"]))
    refute String.contains?(types_wgsl, "fn muro_f_runVmTypesOne")

    for unused_fn <- [
          "fn muro_shl_32",
          "fn muro_shr_32",
          "fn muro_shl_8",
          "fn muro_shr_8",
          "fn muro_u32_div",
          "fn muro_u32_rem",
          "fn muro_u8_div",
          "fn muro_u8_rem"
        ] do
      refute String.contains?(types_wgsl, unused_fn),
             "unexpected unused helper #{unused_fn} in runVmTypes.wgsl"
    end

    # Rust host crate exposes kernel_vm_bc/1 and validates with naga + cargo check + clippy.
    lib_rs = File.read!(Path.join([crate_dir, "src", "lib.rs"]))
    assert lib_rs =~ "pub fn kernel_vm_bc(name: &str) -> &'static [u8]"
    assert lib_rs =~ ~s|"runPairLeaf" => include_bytes!("../kernels/runPairLeaf.bc")|

    naga_validate!(wgsl_files)

    env = gpu_cargo_env()

    {chk_out, chk_status} =
      System.cmd("cargo", ["check", "--all-targets", "-j", "2"],
        cd: crate_dir,
        env: env,
        stderr_to_stdout: true
      )

    assert chk_status == 0, "cargo check failed:\n#{chk_out}"

    case System.cmd("cargo", ["clippy", "--version"],
           cd: crate_dir,
           env: env,
           stderr_to_stdout: true
         ) do
      {_, 0} ->
        {clip_out, clip_status} =
          System.cmd("cargo", ["clippy", "--all-targets", "-j", "2", "--", "-D", "warnings"],
            cd: crate_dir,
            env: env,
            stderr_to_stdout: true
          )

        assert clip_status == 0, "cargo clippy failed:\n#{clip_out}"

      _ ->
        :ok
    end
  end

  test "Structured.estimate_inlined_lines/2 grows across fan-in calls and leaves small kernels direct" do
    dir = tmp_dir("est_lines")
    path = Path.join(dir, "est.muro")

    File.write!(
      path,
      """
      import "std:gpu.muro"

      def f0 : run Π (+x : U32) → U32 := λ (+x : U32) → addi x (toU32 1)
      def f1 : run Π (+x : U32) → U32 := λ (+x : U32) → addi (f0 x) (f0 x)
      def f2 : run Π (+x : U32) → U32 := λ (+x : U32) → addi (f1 x) (f1 x)
      def f3 : run Π (+x : U32) → U32 := λ (+x : U32) → addi (f2 x) (f2 x)
      def f4 : run Π (+x : U32) → U32 := λ (+x : U32) → addi (f3 x) (f3 x)
      def f5 : run Π (+x : U32) → U32 := λ (+x : U32) → addi (f4 x) (f4 x)
      def f6 : run Π (+x : U32) → U32 := λ (+x : U32) → addi (f5 x) (f5 x)
      def f7 : run Π (+x : U32) → U32 := λ (+x : U32) → addi (f6 x) (f6 x)
      def f8 : run Π (+x : U32) → U32 := λ (+x : U32) → addi (f7 x) (f7 x)
      def f9 : run Π (+x : U32) → U32 := λ (+x : U32) → addi (f8 x) (f8 x)
      def f10 : run Π (+x : U32) → U32 := λ (+x : U32) → addi (f9 x) (f9 x)
      def f11 : run Π (+x : U32) → U32 := λ (+x : U32) → addi (f10 x) (f10 x)
      def kSmall : run Π (-n : Nat) → Π (xs : Vec U32 n) → Vec U32 n :=
        λ (-n : Nat) → λ (xs : Vec U32 n) → gmap U32 U32 n (λ (x : U32) → f2 x) xs
      def kLarge : run Π (-n : Nat) → Π (xs : Vec U32 n) → Vec U32 n :=
        λ (-n : Nat) → λ (xs : Vec U32 n) → gmap U32 U32 n (λ (x : U32) → f11 x) xs
      """
    )

    assert :ok = Muro.check_file(path)
    {:ok, closed} = Muro.Load.file(path, [])
    book = Muro.Prelude.for_emit(closed)
    defn = Enum.find(book, &(&1.name == "kSmall"))
    large_defn = Enum.find(book, &(&1.name == "kLarge"))

    assert {:ok, direct_k} = Muro.Emit.Wgsl.Structured.build(defn, book)
    assert direct_k.vm_bc == nil
    assert direct_k.wgsl_vm == nil
    refute direct_k.wgsl =~ "var<storage, read> muro_bc"

    assert {:ok, vm_k} = Muro.Emit.Wgsl.Structured.build(defn, book, force_vm: true)
    assert is_list(vm_k.vm_bc) and vm_k.vm_bc != []
    assert vm_k.wgsl_vm == nil
    assert vm_k.wgsl =~ "var<storage, read> muro_bc"

    # Large fan-in kernel (> 6,000 estimated inlined lines) emits both native WGSL
    # (`wgsl`) for hardware GPUs and compact SSBO VM (`wgsl_vm` + `vm_bc`) for CPU adapters.
    assert {:ok, dual_k} = Muro.Emit.Wgsl.Structured.build(large_defn, book)
    assert is_list(dual_k.vm_bc) and dual_k.vm_bc != []
    assert is_binary(dual_k.wgsl_vm)
    refute dual_k.wgsl =~ "var<storage, read> muro_bc"
    assert dual_k.wgsl_vm =~ "var<storage, read> muro_bc"

    # Synthetic call graph: main calls f2 twice -> f2 calls f1 twice -> f1 calls f0 twice.
    st = %{
      fn_order: [:k0, :k1, :k2],
      fns: %{
        k0: %{wgsl_name: "muro_f_f0", src: "fn muro_f_f0(x: u32) -> u32 {\n  return x;\n}"},
        k1: %{
          wgsl_name: "muro_f_f1",
          src: "fn muro_f_f1(x: u32) -> u32 {\n  return muro_f_f0(x) + muro_f_f0(x);\n}"
        },
        k2: %{
          wgsl_name: "muro_f_f2",
          src: "fn muro_f_f2(x: u32) -> u32 {\n  return muro_f_f1(x) + muro_f_f1(x);\n}"
        }
      }
    }

    # f0=3, f1=3+2*3=9, f2=3+2*9=21, main=1+2*21=43
    assert Muro.Emit.Wgsl.Structured.estimate_inlined_lines(
             ["let r = muro_f_f2(x) + muro_f_f2(x);"],
             st
           ) == 43
  end

  test "StructuredVm validates all 36 ArenaRegressionFixture kernels with naga under force_vm: true" do
    dir = tmp_dir("vm_arena_naga")
    muro_path = Path.join(dir, "arena_vm.muro")
    File.write!(muro_path, Muro.ArenaRegressionFixture.book())
    assert :ok = Muro.check_file(muro_path)

    crate_dir = Path.join(dir, "crate")
    assert {:ok, paths} = Muro.emit_wgsl(muro_path, out: crate_dir, force_vm: true)

    wgsl_files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))
    assert length(wgsl_files) == 36
    naga_validate!(wgsl_files)
  end

  @tag :gpu
  test "StructuredVm aliasing reproducers, MuroPair_ leaf, types, and resumable multi-chunk execution match Elixir bit-for-bit on live GPU" do
    dir = tmp_dir("vm_alias_gpu")
    muro_path = Path.join(dir, "vm_alias.muro")
    File.write!(muro_path, aliasing_and_pair_book())
    assert :ok = Muro.check_file(muro_path)

    {:ok, loaded} = Muro.Load.file(muro_path, [])
    erased = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    # Muro.Emit rejects F32 ops; omit only the F32-using definitions from the Elixir reference module.
    erased_no_f32 =
      Enum.reject(erased, fn entry ->
        Map.get(entry, :name) in ["runVmTypes", "runVmTypesOne", "mkVmTypesOut"]
      end)

    ref_mod = Module.concat(Muro.VmAliasRef, "M#{System.unique_integer([:positive])}")
    Code.compile_string(Muro.Emit.emit_module(ref_mod, erased_no_f32))

    crate_dir = Path.join(dir, "crate")
    assert {:ok, _paths} = Muro.emit_wgsl(muro_path, out: crate_dir, force_vm: true)

    big_inputs =
      for lane <- 0..2 do
        quads =
          for slot <- 0..6 do
            base = (lane + 1) * 100 + slot * 10
            {:quad4, base + 1, base + 2, base + 3, base + 4}
          end

        List.to_tuple([:big7 | quads])
      end

    pair_inputs =
      for lane <- 0..2 do
        a = Enum.at(big_inputs, lane)

        b_quads =
          for slot <- 0..6 do
            base = (lane + 5) * 100 + slot * 10
            {:quad4, base + 5, base + 6, base + 7, base + 8}
          end

        {:pairBig, a, List.to_tuple([:big7 | b_quads])}
      end

    pair_u32_inputs = [{0, 1}, {3, 5}, {10, 20}, {100, 7}]
    u32_inputs = [0, 1, 2, 3, 7, 255]

    fmt_quad = fn {:quad4, a, b, c, d} ->
      "Quad4 { a: #{a}, b: #{b}, c: #{c}, d: #{d} }"
    end

    fmt_big = fn {:big7, x0, x1, x2, x3, x4, x5, x6} ->
      "Big7 { x0: #{fmt_quad.(x0)}, x1: #{fmt_quad.(x1)}, x2: #{fmt_quad.(x2)}, x3: #{fmt_quad.(x3)}, x4: #{fmt_quad.(x4)}, x5: #{fmt_quad.(x5)}, x6: #{fmt_quad.(x6)} }"
    end

    fmt_pair = fn {:pairBig, a, b} ->
      "PairBig { a: #{fmt_big.(a)}, b: #{fmt_big.(b)} }"
    end

    color_to_tag = fn
      :cRed -> 0
      :cGreen -> 1
      :cBlue -> 2
    end

    fmt_opt = fn
      :wnone -> "None"
      {:wsome, v} -> "Some(#{v})"
    end

    fmt_vm_types = fn {:vmTypesOut, u8v, u32v, u64v, i64v, f32v, bv, o32, o64, cv, {p0, p1}} ->
      <<f32_bits::little-unsigned-32>> = <<f32v::little-float-32>>
      b_rs = if bv == :wtrue, do: "true", else: "false"

      "VmTypesOut { u8v: #{u8v}, u32v: #{u32v}, u64v: #{u64v}, i64v: #{i64v}, f32v: f32::from_bits(#{f32_bits}), bv: #{b_rs}, o32: #{fmt_opt.(o32)}, o64: #{fmt_opt.(o64)}, cv: #{color_to_tag.(cv)}, pv: (#{p0}, #{p1}) }"
    end

    pair_checks =
      for {kname, ref_fn} <- [
            {:runC1Bc, &ref_mod.runC1BcOne/1},
            {:runC2Bc, &ref_mod.runC2BcOne/1},
            {:runRetCtorLetAlias, &ref_mod.runRetCtorLetAliasOne/1},
            {:runRetCtorNestedMdata, &ref_mod.runRetCtorNestedMdataOne/1},
            {:runInlinedRet, &ref_mod.runInlinedRetOne/1},
            {:runMultiSpecRet, &ref_mod.runMultiSpecRetOne/1}
          ] do
        expected = Enum.map(pair_inputs, ref_fn) |> Enum.map_join(", ", fmt_pair)

        """
            let got = vm_alias::#{kname}(&gpu, &pairs).unwrap();
            let exp = vec![#{expected}];
            assert_eq!(got, exp, "mismatch in #{kname}");
        """
      end
      |> Enum.join("\n")

    self_rec_exp =
      Enum.map(big_inputs, &ref_mod.runSelfRecMutOne/1) |> Enum.map_join(", ", fmt_big)

    pair_leaf_exp =
      Enum.map(pair_u32_inputs, &ref_mod.runPairLeafOne/1)
      |> Enum.map_join(", ", fn {a, b} -> "(#{a}u32, #{b}u32)" end)

    vm_types_ref = fn x ->
      u8a = Bitwise.band(x, 0xFF)
      u8b = 250
      u8r = Bitwise.bsr(Bitwise.band(u8a + u8b, 0xFF), 1)
      u64v = Bitwise.band(Bitwise.bsl(x, 33) + 7, 0xFFFFFFFFFFFFFFFF)
      i64v = Bitwise.bsr(-25, 2)
      f32v = 1.5 + 2.25 * -0.5
      o32 = if x == 0, do: :wnone, else: {:wsome, div(100, x)}
      o64 = {:wsome, div(i64v, -3)}

      base_c =
        case Bitwise.band(x, 3) do
          0 -> :cRed
          1 -> :cGreen
          _ -> :cBlue
        end

      c = ref_mod.nextColor(base_c)

      u32v =
        Bitwise.band(
          ref_mod.sumLoop(10, Bitwise.band(Bitwise.bsl(x, 1), 0xFFFFFFFF)) + ref_mod.colorCode(c),
          0xFFFFFFFF
        )

      bv = if x < 3, do: :wtrue, else: :wfalse
      pv = ref_mod.pairStep(4, {x, Bitwise.band(x + 2, 0xFFFFFFFF)})
      {:vmTypesOut, u8r, u32v, u64v, i64v, f32v, bv, o32, o64, c, pv}
    end

    types_exp =
      Enum.map(u32_inputs, vm_types_ref) |> Enum.map_join(", ", fmt_vm_types)

    File.mkdir_p!(Path.join(crate_dir, "src/bin"))

    File.write!(
      Path.join(crate_dir, "src/bin/vm_alias_check.rs"),
      """
      use vm_alias::{Big7, Gpu, PairBig, Quad4, VmTypesOut};

      fn main() {
          let Some(gpu) = Gpu::open() else {
              eprintln!("skipped: no adapter found");
              std::process::exit(2);
          };

          let bigs = vec![#{Enum.map_join(big_inputs, ", ", fmt_big)}];
          let pairs = vec![#{Enum.map_join(pair_inputs, ", ", fmt_pair)}];
          let pair_u32s = vec![#{Enum.map_join(pair_u32_inputs, ", ", fn {a, b} -> "(#{a}u32, #{b}u32)" end)}];
          let u32s = vec![#{Enum.map_join(u32_inputs, ", ", &"#{&1}u32")}];

      #{pair_checks}

          let got_sr = vm_alias::runSelfRecMut(&gpu, &bigs).unwrap();
          let exp_sr = vec![#{self_rec_exp}];
          assert_eq!(got_sr, exp_sr, "mismatch in runSelfRecMut");

          let got_pl = vm_alias::runPairLeaf(&gpu, &pair_u32s).unwrap();
          let exp_pl = vec![#{pair_leaf_exp}];
          assert_eq!(got_pl, exp_pl, "mismatch in runPairLeaf");

          let got_ty = vm_alias::runVmTypes(&gpu, &u32s).unwrap();
          let exp_ty = vec![#{types_exp}];
          assert_eq!(got_ty.len(), exp_ty.len());
          for (i, (g, e)) in got_ty.iter().zip(exp_ty.iter()).enumerate() {
              assert_eq!(g.u8v, e.u8v, "u8v mismatch at {}", i);
              assert_eq!(g.u32v, e.u32v, "u32v mismatch at {}", i);
              assert_eq!(g.u64v, e.u64v, "u64v mismatch at {}", i);
              assert_eq!(g.i64v, e.i64v, "i64v mismatch at {}", i);
              assert_eq!(g.f32v.to_bits(), e.f32v.to_bits(), "f32v mismatch at {}", i);
              assert_eq!(g.bv, e.bv, "bv mismatch at {}", i);
              assert_eq!(g.o32, e.o32, "o32 mismatch at {}", i);
              assert_eq!(g.o64, e.o64, "o64 mismatch at {}", i);
              assert_eq!(g.cv, e.cv, "cv mismatch at {}", i);
              assert_eq!(g.pv, e.pv, "pv mismatch at {}", i);
          }

          println!("VM_ALIAS_PAIR_TYPES_OK");
      }
      """
    )

    env = gpu_cargo_env()

    {build_out, build_status} =
      System.cmd("cargo", ["build", "--quiet", "--release", "--bin", "vm_alias_check", "-j", "2"],
        cd: crate_dir,
        env: env,
        stderr_to_stdout: true
      )

    assert build_status == 0, "cargo build failed:\n#{build_out}"

    bin = Path.join([Muro.TestTmp.shared_dir(), "muro_gpu_target", "release", "vm_alias_check"])

    # Run once with default budget and once with tiny budget=16 to exercise multi-chunk resumption.
    for budget <- [nil, "16"] do
      run_env =
        if budget,
          do: [{"MURO_VM_STEP_BUDGET", budget} | env],
          else: env

      {out, status} = System.cmd(bin, [], env: run_env, stderr_to_stdout: true)

      if status == 2 or String.contains?(out, "skipped: no adapter") do
        IO.puts(:stderr, "skipped: no adapter found")
      else
        assert status == 0, "vm_alias_check (budget=#{inspect(budget)}) failed:\n#{out}"
        assert out =~ "VM_ALIAS_PAIR_TYPES_OK"
      end
    end
  end

  @tag :gpu
  test "StructuredVm matches Elixir bit-for-bit across all 36 ArenaRegressionFixture kernels on live GPU" do
    dir = tmp_dir("vm_arena_gpu")
    muro_path = Path.join(dir, "arena_vm.muro")
    File.write!(muro_path, Muro.ArenaRegressionFixture.book())
    assert :ok = Muro.check_file(muro_path)

    {:ok, loaded} = Muro.Load.file(muro_path, [])
    erased = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    ref_mod = Module.concat(Muro.ArenaVmRef, "M#{System.unique_integer([:positive])}")
    Code.compile_string(Muro.Emit.emit_module(ref_mod, erased))

    crate_dir = Path.join(dir, "crate")
    assert {:ok, _paths} = Muro.emit_wgsl(muro_path, out: crate_dir, force_vm: true)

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

    quad_kernels = [{:runGetByOwnIdx, &ref_mod.runGetByOwnIdxOne/1}]

    big_med_kernels = [
      {:runBigMedSet, &ref_mod.runBigMedSetOne/1},
      {:runBigMedMut, &ref_mod.runBigMedMutOne/1},
      {:runBigMedLoop, &ref_mod.runBigMedLoopOne/1}
    ]

    fmt_quad = fn {:quad4, a, b, c, d} -> "Quad4 { a: #{a}, b: #{b}, c: #{c}, d: #{d} }" end

    fmt_big = fn {:big7, x0, x1, x2, x3, x4, x5, x6} ->
      "Big7 { x0: #{fmt_quad.(x0)}, x1: #{fmt_quad.(x1)}, x2: #{fmt_quad.(x2)}, x3: #{fmt_quad.(x3)}, x4: #{fmt_quad.(x4)}, x5: #{fmt_quad.(x5)}, x6: #{fmt_quad.(x6)} }"
    end

    fmt_pair = fn {:pairBig, a, b} -> "PairBig { a: #{fmt_big.(a)}, b: #{fmt_big.(b)} }" end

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
            let got = arena_vm::#{kname}(&gpu, &bigs).unwrap();
            let exp = vec![#{expected}];
            assert_eq!(got, exp, "VM mismatch in #{kname}");
        """
      end)

    pair_checks =
      Enum.map_join(pair_kernels, "\n", fn {kname, ref_fn} ->
        expected = Enum.map(pair_inputs, ref_fn) |> Enum.map_join(", ", fmt_pair)

        """
            let got = arena_vm::#{kname}(&gpu, &pairs).unwrap();
            let exp = vec![#{expected}];
            assert_eq!(got, exp, "VM mismatch in #{kname}");
        """
      end)

    quad_checks =
      Enum.map_join(quad_kernels, "\n", fn {kname, ref_fn} ->
        expected = Enum.map(big_inputs, ref_fn) |> Enum.map_join(", ", fmt_quad)

        """
            let got = arena_vm::#{kname}(&gpu, &bigs).unwrap();
            let exp = vec![#{expected}];
            assert_eq!(got, exp, "VM mismatch in #{kname}");
        """
      end)

    big_med_checks =
      Enum.map_join(big_med_kernels, "\n", fn {kname, ref_fn} ->
        expected = Enum.map(big_med_inputs, ref_fn) |> Enum.map_join(", ", fmt_big_med)

        """
            let got = arena_vm::#{kname}(&gpu, &big_meds).unwrap();
            let exp = vec![#{expected}];
            assert_eq!(got, exp, "VM mismatch in #{kname}");
        """
      end)

    File.mkdir_p!(Path.join(crate_dir, "src/bin"))

    File.write!(
      Path.join(crate_dir, "src/bin/arena_vm_check.rs"),
      """
      use arena_vm::{Big7, BigMed, Gpu, Med8, PairBig, Quad4};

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
          println!("ARENA_VM_36_OK");
      }
      """
    )

    env = gpu_cargo_env()

    {out, status} =
      System.cmd("cargo", ["run", "--quiet", "--release", "--bin", "arena_vm_check", "-j", "2"],
        cd: crate_dir,
        env: env,
        stderr_to_stdout: true
      )

    if status == 2 or String.contains?(out, "skipped: no adapter") do
      IO.puts(:stderr, "skipped: no adapter found")
    else
      assert status == 0, out
      assert out =~ "ARENA_VM_36_OK"
    end
  end
end
