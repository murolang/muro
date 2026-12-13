defmodule Muro.EmitVContracts.Probe do
  @moduledoc false

  def classify do
    v = System.get_env("MURO_V_VERIFY") || System.find_executable("v")
    z3 = System.get_env("Z3_EXE") || System.find_executable("z3")
    require? = System.get_env("MURO_REQUIRE_V_VERIFY") == "1"

    case ready(v, z3) do
      :ok -> {:run, v, z3}
      {:missing, reason} when require? -> {:fail, reason}
      {:missing, reason} -> {:skip, reason}
    end
  end

  defp ready(nil, _), do: {:missing, "v with verify was not found"}
  defp ready(_, nil), do: {:missing, "z3 was not found"}

  defp ready(v, z3) do
    case System.cmd(v, ["verify", "--help"], stderr_to_stdout: true, env: [{"Z3_EXE", z3}]) do
      {out, 0} ->
        if String.contains?(out, "allow-skips") do
          :ok
        else
          {:missing, "v verify is not available"}
        end

      _ ->
        {:missing, "v verify is not available"}
    end
  end
end

defmodule Muro.EmitVContractsLiveTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 600_000

  @class Muro.EmitVContracts.Probe.classify()
  @mode elem(@class, 0)
  @v if(@mode == :run, do: elem(@class, 1), else: nil)
  @z3 if(@mode == :run, do: elem(@class, 2), else: nil)

  if @mode == :skip do
    @moduletag skip: elem(@class, 1)
  end

  if @mode == :fail do
    setup_all do
      flunk("MURO_REQUIRE_V_VERIFY=1 but #{elem(@class, 1)}")
    end
  end

  @kept """
  def inc : run Π (n : U32) → U32 := λ (n : U32) → addi n (toU32 1)
  def inc-ok : evidence Π (n : U32) → Π (h : {lti n (toU32 4294967295) ≡ wtrue : WBool}) → {inc n ≡ addi n (toU32 1) : U32} :=
    λ (n : U32) → λ (h : {lti n (toU32 4294967295) ≡ wtrue : WBool}) → refl
  def bump : run Π (n : U8) → U8 := λ (n : U8) → addi n (toU8 1)
  def bump-ok : evidence Π (n : U8) → Π (h : {lti n (toU8 255) ≡ wtrue : WBool}) → {bump n ≡ addi n (toU8 1) : U8} :=
    λ (n : U8) → λ (h : {lti n (toU8 255) ≡ wtrue : WBool}) → refl
  def flag : run Π (n : U32) → U32 := λ (n : U32) → n
  def flag-no : evidence Π (n : U32) → Π (h : {lti n (toU32 1) ≡ wfalse : WBool}) → {flag n ≡ n : U32} :=
    λ (n : U32) → λ (h : {lti n (toU32 1) ≡ wfalse : WBool}) → refl
  def dbl : run Π (n : U32) → U32 := λ (n : U32) → muli n (toU32 2)
  def dbl-ok : evidence Π (n : U32) → Π (h : {lei n (toU32 2147483647) ≡ wtrue : WBool}) → {dbl n ≡ muli n (toU32 2) : U32} :=
    λ (n : U32) → λ (h : {lei n (toU32 2147483647) ≡ wtrue : WBool}) → refl
  def mask : run Π (n : U32) → U32 := λ (n : U32) → andi n (toU32 7)
  def mask-ok : evidence Π (n : U32) → {mask n ≡ andi n (toU32 7) : U32} :=
    λ (n : U32) → refl
  def sl : run Π (s : Slice) → U64 := λ (s : Slice) → sliceLen s
  def sl-ok : evidence Π (s : Slice) → {sl s ≡ sliceLen s : U64} :=
    λ (s : Slice) → refl
  def id : run Π (n : U32) → U32 := λ (n : U32) → n
  def id-ok : evidence Π (n : U32) → {id n ≡ n : U32} :=
    λ (n : U32) → refl
  def idn : run Π (n : Nat) → Nat := λ (n : Nat) → n
  def idn-ok : evidence Π (n : Nat) → {idn n ≡ n : Nat} :=
    λ (n : Nat) → refl
  def idi : run Π (n : I64) → I64 := λ (n : I64) → n
  def idi-ok : evidence Π (n : I64) → Π (h : {lti n (toI64 9223372036854775807) ≡ wtrue : WBool}) → {idi n ≡ n : I64} :=
    λ (n : I64) → λ (h : {lti n (toI64 9223372036854775807) ≡ wtrue : WBool}) → refl
  def yes : run Π (n : U32) → WBool := λ (n : U32) → wtrue
  def yes-ok : evidence Π (n : U32) → {yes n ≡ wtrue : WBool} :=
    λ (n : U32) → refl
  def no : run Π (n : U32) → WBool := λ (n : U32) → wfalse
  def no-ok : evidence Π (n : U32) → {no n ≡ wfalse : WBool} :=
    λ (n : U32) → refl
  def w : run Π (n : U64) → U64 := λ (n : U64) → addi n (toU64 1)
  def w-ok : evidence Π (n : U64) → Π (h : {lti n (toU64 18446744073709551615) ≡ wtrue : WBool}) → {w n ≡ addi n (toU64 1) : U64} :=
    λ (n : U64) → λ (h : {lti n (toU64 18446744073709551615) ≡ wtrue : WBool}) → refl
  """

  @u64add """
  def w : run Π (n : U64) → U64 := λ (n : U64) → addi n (toU64 1)
  def w-ok : evidence Π (n : U64) → Π (h : {lti n (toU64 18446744073709551615) ≡ wtrue : WBool}) → {w n ≡ addi n (toU64 1) : U64} :=
    λ (n : U64) → λ (h : {lti n (toU64 18446744073709551615) ≡ wtrue : WBool}) → refl
  """

  @wrap """
  def wide : run Π (n : I64) → I64 := λ (n : I64) → addi n (toI64 1)
  def wide-ok : evidence Π (n : I64) → Π (h : {lti n (toI64 9223372036854775807) ≡ wtrue : WBool}) → {wide n ≡ addi n (toI64 1) : I64} :=
    λ (n : I64) → λ (h : {lti n (toI64 9223372036854775807) ≡ wtrue : WBool}) → refl
  def wide2 : run Π (n : I64) → I64 := λ (n : I64) → subi n (toI64 1)
  def wide2-ok : evidence Π (n : I64) → Π (h : {lti (toI64 9223372036854775808) n ≡ wtrue : WBool}) → {wide2 n ≡ subi n (toI64 1) : I64} :=
    λ (n : I64) → λ (h : {lti (toI64 9223372036854775808) n ≡ wtrue : WBool}) → refl
  def dec : run Π (n : U32) → U32 := λ (n : U32) → subi n (toU32 1)
  def dec-ok : evidence Π (n : U32) → Π (h : {lei (toU32 1) n ≡ wtrue : WBool}) → {dec n ≡ subi n (toU32 1) : U32} :=
    λ (n : U32) → λ (h : {lei (toU32 1) n ≡ wtrue : WBool}) → refl
  def sh1 : run Π (n : U32) → U32 := λ (n : U32) → shli n 1
  def sh1-ok : evidence Π (n : U32) → {sh1 n ≡ shli n 1 : U32} :=
    λ (n : U32) → refl
  def sh8 : run Π (n : U8) → U8 := λ (n : U8) → shli n 1
  def sh8-ok : evidence Π (n : U8) → {sh8 n ≡ shli n 1 : U8} :=
    λ (n : U8) → refl
  def shr8 : run Π (n : I64) → I64 := λ (n : I64) → shri n 1
  def shr8-ok : evidence Π (n : I64) → {shr8 n ≡ shri n 1 : I64} :=
    λ (n : I64) → refl
  def shl64 : run Π (n : U64) → U64 := λ (n : U64) → shli n 1
  def shl64-ok : evidence Π (n : U64) → {shl64 n ≡ shli n 1 : U64} :=
    λ (n : U64) → refl
  def shr64 : run Π (n : U64) → U64 := λ (n : U64) → shri n 1
  def shr64-ok : evidence Π (n : U64) → {shr64 n ≡ shri n 1 : U64} :=
    λ (n : U64) → refl
  def open : run Π (n : U32) → U32 := λ (n : U32) → addi n (toU32 1)
  def open-ok : evidence Π (n : U32) → {open n ≡ addi n (toU32 1) : U32} :=
    λ (n : U32) → refl
  def big : run Π (n : I64) → I64 := λ (n : I64) → toI64 9223372036854775808
  def big-ok : evidence Π (n : I64) → {big n ≡ toI64 9223372036854775808 : I64} :=
    λ (n : I64) → refl
  def big2 : run Π (n : I64) → I64 := λ (n : I64) → toI64 9223372036854775809
  def big2-ok : evidence Π (n : I64) → {big2 n ≡ toI64 9223372036854775809 : I64} :=
    λ (n : I64) → refl
  """

  @lits """
  def lo : run Π (n : I64) → I64 := λ (n : I64) → n
  def lo-ok : evidence Π (n : I64) → Π (h : {lei (toI64 9223372036854775808) n ≡ wtrue : WBool}) → {lo n ≡ n : I64} :=
    λ (n : I64) → λ (h : {lei (toI64 9223372036854775808) n ≡ wtrue : WBool}) → refl
  def hi : run Π (n : I64) → I64 := λ (n : I64) → n
  def hi-ok : evidence Π (n : I64) → Π (h : {lei n (toI64 9223372036854775809) ≡ wtrue : WBool}) → {hi n ≡ n : I64} :=
    λ (n : I64) → λ (h : {lei n (toI64 9223372036854775809) ≡ wtrue : WBool}) → refl
  def above : run Π (n : I64) → I64 := λ (n : I64) → n
  def above-ok : evidence Π (n : I64) → Π (h : {lti (toI64 9223372036854775809) n ≡ wtrue : WBool}) → {above n ≡ n : I64} :=
    λ (n : I64) → λ (h : {lti (toI64 9223372036854775809) n ≡ wtrue : WBool}) → refl
  def neg : run Π (n : I64) → I64 := λ (n : I64) → n
  def neg-ok : evidence Π (n : I64) → Π (h : {lti n (toI64 9223372036854775808) ≡ wfalse : WBool}) → {neg n ≡ n : I64} :=
    λ (n : I64) → λ (h : {lti n (toI64 9223372036854775808) ≡ wfalse : WBool}) → refl
  def past : run Π (n : I64) → I64 := λ (n : I64) → n
  def past-ok : evidence Π (n : I64) → Π (h : {lei n (toI64 18446744073709551615) ≡ wtrue : WBool}) → {past n ≡ n : I64} :=
    λ (n : I64) → λ (h : {lei n (toI64 18446744073709551615) ≡ wtrue : WBool}) → refl
  """

  @tag :live
  test "v verify accepts the contracted example and word_kind" do
    dir = emit!("examples/v_contracts.muro", contracts: true)
    {out, code} = verify(dir, "v_contracts.v")
    assert code == 0, out
    assert out =~ "20 proved, 0 disproved, 0 unknown; 4 functions checked; 0 skipped"
    assert out =~ "proved postcondition of `inc`"
    assert out =~ "proved postcondition of `bump`"
    assert out =~ "proved postcondition of `sl`"

    plain = emit!("examples/word_kind.muro", [])
    flagged = emit!("examples/word_kind.muro", contracts: true)

    assert File.read!(Path.join(plain, "word_kind.v")) ==
             File.read!(Path.join(flagged, "word_kind.v"))

    {word, word_code} = verify(flagged, "word_kind.v")
    assert word_code == 0, word
    assert word =~ "0 disproved"
  end

  test "a call inside the hypothesis runs, and a call outside it stops" do
    dir = emit!("examples/v_contracts.muro", contracts: true)
    file = Path.join(dir, "v_contracts.v")
    main = main_of(File.read!(file))

    File.write!(
      file,
      main <>
        """
        fn main() {
        \tprintln(inc(u32(1)))
        \tprintln(bump(u8(3)))
        \tmut s := []u8{}
        \ts << u8(9)
        \ts << u8(9)
        \ts << u8(9)
        \ts << u8(9)
        \ts << u8(9)
        \tprintln(sl(s))
        }
        """
    )

    {out, code} = vrun!(dir, file)
    assert code == 0, out
    assert out =~ "2\n4\n5\n"

    File.write!(
      file,
      main <>
        """
        fn main() {
        \tprintln(inc(u32(4294967295)))
        }
        """
    )

    {bad, code} = vrun!(dir, file)
    assert code != 0, bad
  end

  test "a tampered ensures is disproved" do
    dir = emit!("examples/v_contracts.muro", contracts: true)
    file = Path.join(dir, "v_contracts.v")
    body = File.read!(file)
    assert String.contains?(body, "ensures result == n + 1")

    tampered =
      String.replace(body, "ensures result == n + 1", "ensures result == n + 2", global: false)

    File.write!(file, tampered)
    {out, code} = verify(dir, "v_contracts.v")
    assert code == 1, out
    assert out =~ "disproved"
  end

  @tag :live
  test "the example without the flag leaves the wrapping bodies disproved" do
    dir = emit!("examples/v_contracts.muro", [])
    body = File.read!(Path.join(dir, "v_contracts.v"))
    refute body =~ "\trequires"
    refute body =~ "\tensures"
    {out, code} = verify(dir, "v_contracts.v")
    assert code == 1, out
    assert out =~ "disproved"
  end

  @tag :live
  test "kept contracts verify, and a U64 add through muro__wadd stays default" do
    {plain_dir, plain_file, plain} = book!("kept", @kept, [])
    {dir, file, src} = book!("kept", @kept, contracts: true)

    assert fun_chunk(src, "w") == fun_chunk(plain, "w")
    refute fun_chunk(src, "w") =~ "requires"
    refute fun_chunk(src, "w") =~ "ensures"

    assert src =~
             "pub fn inc(n u32) u32\n\trequires n < u32(4294967295)\n\tensures result == n + 1\n{"

    assert src =~ "pub fn bump(n u8) u8\n\trequires n < 255\n\tensures result == n + 1\n{"

    assert src =~
             "pub fn dbl(n u32) u32\n\trequires n <= 2147483647\n\tensures result == n * 2\n{"

    assert src =~ "pub fn mask(n u32) u32\n\tensures result == n & 7\n{"
    assert src =~ "pub fn sl(s []u8) u64\n\tensures result == u64(s.len)\n{"
    assert src =~ "pub fn id(n u32) u32\n\tensures result == n\n{"
    assert src =~ "pub fn idn(n u64) u64\n\tensures result == n\n{"

    assert src =~
             "pub fn idi(n i64) i64\n\trequires n < i64(9223372036854775807)\n\tensures result == n\n{"

    {out, code} = verify(dir, Path.basename(file))
    assert code == 0, out
    assert out =~ "0 disproved"
    assert out =~ "0 unknown"

    {bare, bare_code} = verify(plain_dir, Path.basename(plain_file))
    assert bare_code == 1, bare
    assert bare =~ "disproved"
  end

  @tag :live
  test "a U64 add is proved with and without the flag, and the files match" do
    {plain_dir, plain_file, plain} = book!("u64add", @u64add, [])
    {dir, file, src} = book!("u64add", @u64add, contracts: true)
    assert src == plain
    refute src =~ "\trequires"
    refute src =~ "\tensures"

    {out, code} = verify(dir, Path.basename(file))
    assert code == 0, out
    assert out =~ "0 disproved"
    assert out =~ "0 unknown"

    {bare, bare_code} = verify(plain_dir, Path.basename(plain_file))
    assert bare_code == 0, bare
    assert bare =~ "0 disproved"
    assert tally(out) == tally(bare)
  end

  @tag :live
  test "helper bodies and lossy casts stay the default file" do
    {plain_dir, plain_file, plain} = book!("wrap", @wrap, [])
    {dir, file, src} = book!("wrap", @wrap, contracts: true)
    assert src == plain
    refute src =~ "\trequires"
    refute src =~ "requires and ensures"

    {out, code} = verify(dir, Path.basename(file))
    {bare, bare_code} = verify(plain_dir, Path.basename(plain_file))
    assert code == bare_code
    assert code == 1
    assert tally(out) == tally(bare)
    assert out =~ "disproved"
  end

  @unsat """
  def pluseq : run Π (n : U32) → U32 := λ (n : U32) → n
  def pluseq-ok : evidence Π (n : U32) → Π (h1 : {lti n (toU32 10) ≡ wtrue : WBool}) → Π (h2 : {eqi (addi n (toU32 1)) n ≡ wtrue : WBool}) → {pluseq n ≡ n : U32} :=
    λ (n : U32) → λ (h1 : {lti n (toU32 10) ≡ wtrue : WBool}) → λ (h2 : {eqi (addi n (toU32 1)) n ≡ wtrue : WBool}) → refl
  def sumlt : run Π (n : U32) → Π (m : U32) → U32 := λ (n : U32) → λ (m : U32) → n
  def sumlt-ok : evidence Π (n : U32) → Π (m : U32) → Π (h1 : {lti n (toU32 10) ≡ wtrue : WBool}) → Π (h2 : {lti m (toU32 10) ≡ wtrue : WBool}) → Π (h3 : {lti (addi n m) (toU32 0) ≡ wtrue : WBool}) → {sumlt n m ≡ n : U32} :=
    λ (n : U32) → λ (m : U32) → λ (h1 : {lti n (toU32 10) ≡ wtrue : WBool}) → λ (h2 : {lti m (toU32 10) ≡ wtrue : WBool}) → λ (h3 : {lti (addi n m) (toU32 0) ≡ wtrue : WBool}) → refl
  def cross : run Π (n : U32) → Π (m : U32) → U32 := λ (n : U32) → λ (m : U32) → n
  def cross-ok : evidence Π (n : U32) → Π (m : U32) → Π (h1 : {lti n m ≡ wtrue : WBool}) → Π (h2 : {lei m n ≡ wtrue : WBool}) → {cross n m ≡ n : U32} :=
    λ (n : U32) → λ (m : U32) → λ (h1 : {lti n m ≡ wtrue : WBool}) → λ (h2 : {lei m n ≡ wtrue : WBool}) → refl
  def ltself : run Π (n : U32) → U32 := λ (n : U32) → n
  def ltself-ok : evidence Π (n : U32) → Π (h : {lti n n ≡ wtrue : WBool}) → {ltself n ≡ n : U32} :=
    λ (n : U32) → λ (h : {lti n n ≡ wtrue : WBool}) → refl
  def neself : run Π (n : U32) → U32 := λ (n : U32) → n
  def neself-ok : evidence Π (n : U32) → Π (h : {eqi n n ≡ wfalse : WBool}) → {neself n ≡ n : U32} :=
    λ (n : U32) → λ (h : {eqi n n ≡ wfalse : WBool}) → refl
  def leself : run Π (n : U32) → U32 := λ (n : U32) → n
  def leself-ok : evidence Π (n : U32) → Π (h : {lei n n ≡ wfalse : WBool}) → {leself n ≡ n : U32} :=
    λ (n : U32) → λ (h : {lei n n ≡ wfalse : WBool}) → refl
  def lenlt : run Π (s : Slice) → U64 := λ (s : Slice) → sliceLen s
  def lenlt-ok : evidence Π (s : Slice) → Π (h : {lti (sliceLen s) (toU64 0) ≡ wtrue : WBool}) → {lenlt s ≡ sliceLen s : U64} :=
    λ (s : Slice) → λ (h : {lti (sliceLen s) (toU64 0) ≡ wtrue : WBool}) → refl
  def biteq : run Π (n : U32) → U32 := λ (n : U32) → n
  def biteq-ok : evidence Π (n : U32) → Π (h : {eqi (andi n (toU32 1)) (toU32 2) ≡ wtrue : WBool}) → {biteq n ≡ n : U32} :=
    λ (n : U32) → λ (h : {eqi (andi n (toU32 1)) (toU32 2) ≡ wtrue : WBool}) → refl
  """

  @tag :live
  test "unsatisfiable requires are omitted and v verify disproves nothing" do
    {_plain_dir, _plain_file, plain} = book!("unsat", @unsat, [])
    {dir, file, src} = book!("unsat", @unsat, contracts: true)
    assert src == plain
    refute src =~ "\trequires"
    refute src =~ "\tensures"

    for name <- ~w(pluseq sumlt cross ltself neself leself lenlt biteq) do
      chunk = fun_chunk(src, name)
      refute String.contains?(chunk, "\trequires"), name
      refute String.contains?(chunk, "\tensures"), name
    end

    {out, code} = verify(dir, Path.basename(file))
    assert code == 0, out
    assert out =~ "0 disproved"
    assert out =~ "0 unknown"
  end

  @narrow """
  def eq254 : run Π (n : U8) → U8 := λ (n : U8) → n
  def eq254-ok : evidence Π (n : U8) → Π (h : {eqi (noti n) (toU8 254) ≡ wtrue : WBool}) → {eq254 n ≡ n : U8} :=
    λ (n : U8) → λ (h : {eqi (noti n) (toU8 254) ≡ wtrue : WBool}) → refl
  def notle : run Π (n : U8) → U8 := λ (n : U8) → n
  def notle-ok : evidence Π (n : U8) → Π (h : {lei (noti n) (toU8 249) ≡ wfalse : WBool}) → {notle n ≡ n : U8} :=
    λ (n : U8) → λ (h : {lei (noti n) (toU8 249) ≡ wfalse : WBool}) → refl
  def lt249 : run Π (n : U8) → U8 := λ (n : U8) → n
  def lt249-ok : evidence Π (n : U8) → Π (h : {lti (toU8 249) (noti n) ≡ wtrue : WBool}) → {lt249 n ≡ n : U8} :=
    λ (n : U8) → λ (h : {lti (toU8 249) (noti n) ≡ wtrue : WBool}) → refl
  def le250 : run Π (n : U8) → U8 := λ (n : U8) → n
  def le250-ok : evidence Π (n : U8) → Π (h : {lei (toU8 250) (noti n) ≡ wtrue : WBool}) → {le250 n ≡ n : U8} :=
    λ (n : U8) → λ (h : {lei (toU8 250) (noti n) ≡ wtrue : WBool}) → refl
  def gone : run Π (n : U8) → U8 := λ (n : U8) → noti n
  def gone-ok : evidence Π (n : U8) → {gone n ≡ noti n : U8} :=
    λ (n : U8) → refl
  def under : run Π (n : U8) → U8 := λ (n : U8) → n
  def under-ok : evidence Π (n : U8) → Π (h : {lti n (toU8 10) ≡ wtrue : WBool}) → {under n ≡ n : U8} :=
    λ (n : U8) → λ (h : {lti n (toU8 10) ≡ wtrue : WBool}) → refl
  def keep : run Π (n : U32) → U32 := λ (n : U32) → noti n
  def keep-ok : evidence Π (n : U32) → {keep n ≡ noti n : U32} :=
    λ (n : U32) → refl
  def keepreq : run Π (n : U32) → U32 := λ (n : U32) → n
  def keepreq-ok : evidence Π (n : U32) → Π (h : {eqi (noti n) (toU32 4294967294) ≡ wtrue : WBool}) → {keepreq n ≡ n : U32} :=
    λ (n : U32) → λ (h : {eqi (noti n) (toU32 4294967294) ≡ wtrue : WBool}) → refl
  """

  @tag :live
  test "a bitwise not of a u8 is omitted, and v verify disproves nothing" do
    {dir, file, src} = book!("narrow", @narrow, contracts: true)

    for name <- ~w(eq254 notle lt249 le250 gone) do
      chunk = fun_chunk(src, name)
      refute String.contains?(chunk, "\trequires"), name
      refute String.contains?(chunk, "\tensures"), name
    end

    for name <- ~w(eq254 notle lt249 le250) do
      refute fun_chunk(src, name) =~ "~"
    end

    assert src =~ "pub fn under(n u8) u8\n\trequires n < 10\n\tensures result == n\n{"
    assert src =~ "pub fn keep(n u32) u32\n\tensures result == ~n\n{"

    assert src =~
             "pub fn keepreq(n u32) u32\n\trequires ~n == u32(4294967294)\n\tensures result == n\n{"

    {out, code} = verify(dir, Path.basename(file))
    assert code == 0, out
    assert out =~ "0 disproved"
    assert out =~ "0 unknown"
    assert out =~ "proved postcondition of `keep`"
    assert out =~ "proved postcondition of `keepreq`"
    assert out =~ "proved postcondition of `under`"

    bad = Path.join(dir, "narrow_not.v")

    File.write!(bad, """
    module main

    fn eq254(n u8) u8
    \trequires ~n == u8(254)
    \tensures result == n
    {
    \treturn n
    }

    fn notle(n u8) u8
    \trequires !(~n <= u8(249))
    \tensures result == n
    {
    \treturn n
    }

    fn lt249(n u8) u8
    \trequires u8(249) < ~n
    \tensures result == n
    {
    \treturn n
    }

    fn le250(n u8) u8
    \trequires u8(250) <= ~n
    \tensures result == n
    {
    \treturn n
    }

    fn wide(n u16) u16
    \trequires ~n == u16(65534)
    \tensures result == n
    {
    \treturn n
    }
    """)

    {raw, status} = verify(dir, "narrow_not.v")
    assert status == 1, raw
    assert raw =~ "unsatisfiable"
    assert raw =~ "0 skipped"
    refute raw =~ "0 disproved"
  end

  @tag :live
  test "I64 clause literals at the signed minimum verify" do
    {plain_dir, plain_file, plain} = book!("lits", @lits, [])
    {dir, file, src} = book!("lits", @lits, contracts: true)
    refute src =~ "i64(u64("
    assert src =~ "requires i64(-9223372036854775808) <= n"
    assert src =~ "requires n <= i64(-9223372036854775807)"
    assert src =~ "requires i64(-9223372036854775807) < n"
    assert src =~ "requires !(n < i64(-9223372036854775808))"
    assert src =~ "requires n <= -1"
    refute plain =~ "\trequires"

    {out, code} = verify(dir, Path.basename(file))
    assert code == 0, out
    assert out =~ "0 disproved"
    assert out =~ "0 unknown"

    {bare, bare_code} = verify(plain_dir, Path.basename(plain_file))
    assert bare_code == 0, bare
    assert bare =~ "0 disproved"
    assert bare =~ "0 unknown"
  end

  @tag :live
  test "mixed arithmetic and bitwise contracts verify" do
    source = File.read!("test/fixtures/v_operator_prec.muro")
    {dir, file, src} = book!("prec", source, contracts: true)

    assert fun_chunk(src, "addandl") =~
             "\trequires n < u32(4294967295)\n\tensures result == (n + 1) & u32(7)\n{"

    assert fun_chunk(src, "addorr") =~
             "\trequires m < u32(4294967295)\n\tensures result == n | (m + 1)\n{"

    assert fun_chunk(src, "mulandr") =~
             "\trequires b <= 2147483647\n\tensures result == a & (b * 2)\n{"

    assert fun_chunk(src, "addxorr") =~ "\tensures result == n ^ (m + 1)\n{"
    assert fun_chunk(src, "mulxorl") =~ "\tensures result == (n * 2) ^ m\n{"
    assert fun_chunk(src, "addorl") =~ "\tensures result == (n + 1) | m\n{"
    assert fun_chunk(src, "mulandl") =~ "\tensures result == (n * 2) & m\n{"
    assert fun_chunk(src, "orxorl") =~ "\tensures result == (a | b) ^ c\n{"
    assert fun_chunk(src, "xororr") =~ "\tensures result == a | (b ^ c)\n{"
    assert fun_chunk(src, "andandl") =~ "\tensures result == a & b & c\n{"
    assert fun_chunk(src, "andandr") =~ "\tensures result == a & (b & c)\n{"

    assert fun_chunk(src, "reqsuband") =~
             "\trequires u32(1) <= n\n\trequires (n - 1) & u32(7) == u32(0)\n"

    assert fun_chunk(src, "reqsubor") =~ "\trequires n | (m - 1) == u32(0)\n"
    assert fun_chunk(src, "reqsubxorl") =~ "\trequires (n - 1) ^ m == u32(0)\n"
    assert fun_chunk(src, "reqsubxorr") =~ "\trequires n ^ (m - 1) == u32(0)\n"
    assert fun_chunk(src, "reqmuland") =~ "\trequires (n * 2) & m == u32(0)\n"
    assert fun_chunk(src, "reqmulor") =~ "\trequires n | (m * 2) == u32(0)\n"
    assert fun_chunk(src, "reqaddxor") =~ "\trequires (n + 1) ^ m == u32(0)\n"
    assert fun_chunk(src, "reqaddand") =~ "\trequires n & (m + 1) == u32(0)\n"

    refute src =~ "result == n + 1 &"
    refute src =~ "result == n | m +"
    refute src =~ "result == a & b *"

    {out, code} = verify(dir, Path.basename(file))
    assert code == 0, out
    assert out =~ "0 disproved"
    assert out =~ "0 unknown"
  end

  defp emit!(rel, opts) do
    dir = fresh!()
    name = Path.basename(rel)
    path = Path.join(dir, name)
    File.cp!(rel, path)
    assert {:ok, [file]} = Muro.emit_v(path, opts)
    assert File.regular?(file)
    dir
  end

  defp main_of(src) do
    String.replace(src, "module v_contracts\n", "module main\n", global: false)
  end

  defp verify(dir, name) do
    System.cmd(@v || "v", ["verify", "--allow-skips", name],
      cd: dir,
      stderr_to_stdout: true,
      env: [{"Z3_EXE", @z3 || "z3"}]
    )
  end

  defp vrun!(dir, file) do
    System.cmd(@v || "v", ["-cc", "gcc", "run", file],
      cd: dir,
      stderr_to_stdout: true,
      env: [{"Z3_EXE", @z3 || "z3"}]
    )
  end

  defp fresh! do
    dir = Path.join(System.tmp_dir!(), "muro-vc-live-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    dir
  end

  defp book!(name, source, opts) do
    dir = fresh!()
    path = Path.join(dir, "#{name}.muro")
    File.write!(path, source)
    assert {:ok, [file]} = Muro.emit_v(path, opts)
    {dir, file, File.read!(file)}
  end

  defp fun_chunk(src, name) do
    marker = "pub fn #{name}("
    [_, rest] = String.split(src, marker, parts: 2)
    marker <> (rest |> String.split("\n\n") |> hd())
  end

  defp tally(out) do
    case Regex.run(
           ~r/\d+ proved, \d+ disproved, \d+ unknown; \d+ functions checked; \d+ skipped; \d+ cached/,
           out
         ) do
      [line] -> line
      _ -> flunk("no summary line:\n" <> out)
    end
  end
end

defmodule Muro.EmitVContracts052Test do
  use ExUnit.Case, async: false

  @moduletag timeout: 180_000

  @v System.get_env("MURO_V_052")

  if @v in [nil, ""] do
    @moduletag skip: "MURO_V_052 is not set"
  end

  test "default V output runs on V 0.5.2" do
    dir = Path.join(System.tmp_dir!(), "muro-vc-052-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "v_contracts.muro")
    File.cp!("examples/v_contracts.muro", path)
    assert {:ok, [file]} = Muro.emit_v(path)
    body = File.read!(file)
    refute body =~ "requires"
    refute body =~ "ensures"

    main =
      body
      |> String.replace("module v_contracts\n", "module main\n", global: false)
      |> Kernel.<>("""
      fn main() {
      \tprintln(inc(u32(1)))
      \tprintln(id(u32(4)))
      }
      """)

    File.write!(file, main)

    {out, code} =
      System.cmd(@v || "v", ["-cc", "gcc", "-prod", "run", file], cd: dir, stderr_to_stdout: true)

    assert code == 0, out
    assert out =~ "2"
    assert out =~ "4"

    assert {:ok, [cfile]} = Muro.emit_v(path, contracts: true)

    rejected_src =
      File.read!(cfile)
      |> String.replace("module v_contracts\n", "module main\n", global: false)
      |> Kernel.<>("""
      fn main() {
      \tprintln(inc(u32(1)))
      }
      """)

    rejected_path = Path.join(dir, "contracted.v")
    File.write!(rejected_path, rejected_src)

    {rejected, status} =
      System.cmd(@v || "v", ["-cc", "gcc", "-prod", "run", rejected_path],
        cd: dir,
        stderr_to_stdout: true
      )

    assert status != 0
    assert rejected =~ "requires"
  end
end
