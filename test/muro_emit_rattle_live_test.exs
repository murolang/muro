defmodule Muro.EmitRattleLiveTest do
  use ExUnit.Case, async: false

  test "emitted .rt for half_ok matches Muro.Run across 0..20 under rustc -F unsafe_code -D warnings" do
    dir = tmp_dir()
    book = Path.join(dir, "half_rt.muro")
    File.cp!("examples/half_ok.muro", book)

    assert {:ok, [rt_path]} = Muro.emit_rattle(book)
    maybe_check_rattle_cli!(rt_path)
    write_shimmed_rs!(rt_path, Path.join(dir, "half_rt.rs"))

    out =
      run_rust!(
        dir,
        """
        fn main() {
            for n in 0u64..=20u64 {
                let h = half_rt::muro__to_u64(&half_rt::half(half_rt::muro__from_u64(n)));
                let p = half_rt::muro__to_u64(&half_rt::plus(
                    half_rt::muro__from_u64(n),
                    half_rt::muro__from_u64(7),
                ));
                println!("{n} {h} {p}");
            }
        }
        """,
        ["half_rt"]
      )

    expected =
      Enum.map_join(0..20, "\n", fn n ->
        assert {:ok, h} = Muro.Run.eval(book, "half", [Integer.to_string(n)])
        assert {:ok, p} = Muro.Run.eval(book, "plus", [Integer.to_string(n), "7"])
        "#{n} #{h} {p}" |> String.replace("{p}", p)
      end) <> "\n"

    assert out == expected
  end

  test "word arithmetic, modular casts without `as`, shifts, I64::MIN, slices, strings, streams, and cyclic data execute cleanly" do
    dir = tmp_dir()
    book = Path.join(dir, "exec_rt.muro")

    File.write!(book, """
    data Node : Type where
      leaf : U32 → Node
      branch : Node → Node → Node

    ν Stream (A : Type) : Type where
      uncons : Stream A → A × Stream A

    def natsFrom : run Π (n : Nat) → Stream Nat :=
      λ (n : Nat) → unfold n (λ (+ k : Nat) → (k, suc k))

    def third : run Π (s : Stream Nat) → Nat :=
      λ (s : Stream Nat) → head (tail (tail s))

    def castChain : run Π (+ x : U64) → U64 :=
      λ (+ x : U64) →
        addi
          (asU64 (asU8 x))
          (asU64 (asU32 x))

    def signedRoundtrip : run Π (x : I64) → I64 :=
      λ (x : I64) → asI64 (asU64 x)

    def minDivNegOne : run Opt I64 :=
      divi (toI64 9223372036854775808) (toI64 18446744073709551615)

    def arithShift : run Π (k : Nat) → I64 :=
      λ (k : Nat) → shri (toI64 18446744073709551600) k

    def byteHash : run Π (s : Slice) → U32 :=
      λ (s : Slice) →
        sliceFold
          U32
          (toU32 2166136261)
          (λ (b : U8) → λ (_ : Slice) → λ (h : U32) → muli (xori h (asU32 b)) (toU32 16777619))
          s

    def hashHello : run U32 := byteHash b"hello"

    def unicodeLen : run Nat := strLen (strCat "café" "\u{1F44B}")

    def buildTree : run Node :=
      branch (branch (leaf (toU32 1)) (leaf (toU32 2))) (leaf (toU32 3))

    def sameTree : run Node :=
      branch (branch (leaf (toU32 1)) (leaf (toU32 2))) (leaf (toU32 3))

    def diffTree : run Node :=
      branch (leaf (toU32 1)) (branch (leaf (toU32 2)) (leaf (toU32 3)))
    """)

    assert {:ok, [rt_path]} = Muro.emit_rattle(book)
    maybe_check_rattle_cli!(rt_path)
    write_shimmed_rs!(rt_path, Path.join(dir, "exec_rt.rs"))

    out =
      run_rust!(
        dir,
        """
        fn main() {
            let s3 = exec_rt::muro__to_u64(&exec_rt::third(exec_rt::natsFrom(10)));
            let c1 = exec_rt::castChain(0x1234_5678_9ABC_DEF0u64);
            let rt_min = exec_rt::signedRoundtrip(i64::MIN);
            let rt_neg1 = exec_rt::signedRoundtrip(-1i64);
            let div_min = exec_rt::minDivNegOne();
            let shr1 = exec_rt::arithShift(1);
            let shr64 = exec_rt::arithShift(64);
            let shr99 = exec_rt::arithShift(99);
            let hh = exec_rt::hashHello();
            let ulen = exec_rt::muro__to_u64(&exec_rt::unicodeLen());
            let t1 = exec_rt::buildTree();
            let t2 = exec_rt::sameTree();
            let t3 = exec_rt::diffTree();
            let eq12 = t1 == t2;
            let eq13 = t1 == t3;
            let dbg = format!("{:?}", t1);
            println!(
                "{s3} {c1} {} {} {} {shr1} {shr64} {shr99} {hh} {ulen} {eq12} {eq13} {}",
                rt_min == i64::MIN,
                rt_neg1 == -1i64,
                div_min.is_none(),
                dbg.contains("Node("),
            );
        }
        """,
        ["exec_rt"]
      )

    assert {:ok, hh_muro} = Muro.Run.eval(book, "hashHello", [])
    assert {:ok, ulen_muro} = Muro.Run.eval(book, "unicodeLen", [])
    expected_c1 = 0xF0 + 0x9ABC_DEF0

    assert out ==
             "12 #{expected_c1} true true true -8 -1 -1 #{hh_muro} #{ulen_muro} true false true\n"
  end

  test "two books emitted with --runtime-module share one compiled muro_rt crate" do
    dir = tmp_dir()
    a_book = Path.join(dir, "book_a.muro")
    b_book = Path.join(dir, "book_b.muro")
    File.cp!("examples/half_ok.muro", a_book)
    File.cp!("examples/word_kind.muro", b_book)

    assert {:ok, [a_rt, rt_file]} =
             Muro.emit_rattle(a_book, runtime: "muro_rt", emit_runtime: true)

    assert {:ok, [b_rt]} = Muro.emit_rattle(b_book, runtime: "muro_rt")

    write_shimmed_rs!(rt_file, Path.join(dir, "muro_rt.rs"))
    write_shimmed_rs!(a_rt, Path.join(dir, "book_a.rs"))
    write_shimmed_rs!(b_rt, Path.join(dir, "book_b.rs"))

    rustc_lib!(dir, "muro_rt")
    rustc_lib_with_externs!(dir, "book_a", ["muro_rt"])
    rustc_lib_with_externs!(dir, "book_b", ["muro_rt"])

    File.write!(Path.join(dir, "main.rs"), """
    fn main() {
        let h = book_a::half(12);
        let n1 = book_b::nestedOne();
        let m = book_b::masked(255);
        println!("{h} {n1} {m}");
    }
    """)

    {compiled, c_status} =
      System.cmd(
        rustc_bin(),
        [
          "--edition",
          "2021",
          "-F",
          "unsafe_code",
          "-D",
          "warnings",
          "-L",
          ".",
          "main.rs",
          "--extern",
          "muro_rt=libmuro_rt.rlib",
          "--extern",
          "book_a=libbook_a.rlib",
          "--extern",
          "book_b=libbook_b.rlib",
          "-o",
          "main"
        ],
        cd: dir,
        stderr_to_stdout: true
      )

    assert c_status == 0, compiled
    refute compiled =~ "warning:", compiled

    {ran, r_status} = System.cmd(Path.join(dir, "main"), [], stderr_to_stdout: true)
    assert r_status == 0, ran
    assert ran == "6 1 248\n"
  end

  test "linear session states and choreography role machines compile and step cleanly with -D warnings" do
    dir = tmp_dir()
    meet_book = Path.join(dir, "meet_rt.muro")
    tpc_book = Path.join(dir, "tpc_rt.muro")
    File.cp!("examples/meet.muro", meet_book)
    File.cp!("examples/two-phase-commit.muro", tpc_book)

    assert {:ok, [meet_rt]} = Muro.emit_rattle(meet_book)
    assert {:ok, [tpc_rt]} = Muro.emit_rattle(tpc_book)
    write_shimmed_rs!(meet_rt, Path.join(dir, "meet_rt.rs"))
    write_shimmed_rs!(tpc_rt, Path.join(dir, "tpc_rt.rs"))

    out =
      run_rust!(
        dir,
        """
        use meet_rt::muro__sessions as sess;
        use tpc_rt::muro__choreographies as ch;

        fn main() {
            // Basic ping / back
            sess::Ping::start().recv(&7).send(&8).finish();
            sess::Back::start().send(&7).recv(&8).finish();

            // Dependent bounded window session: refused bound hands state back via into_state(), then valid bound finishes
            let w = sess::Window::start().recv(&5);
            let err = w.send(&9).expect_err("9 > 5 must be refused");
            assert_eq!(err.reason(), sess::Refusal::Bound);
            let w = err.into_state();
            w.send(&4).expect("4 <= 5 must succeed").finish();

            // Two-phase commit choreography: Commit path
            let coord = ch::TwoPhaseCommitCoordinator::start().send().send().recv().recv();
            let alice = ch::TwoPhaseCommitAlice::start().recv().send();
            let bob = ch::TwoPhaseCommitBob::start().recv().send();

            let coord = coord.commit();
            let ch::TwoPhaseCommitAliceBranch1Next::Commit(alice) =
                alice.branch(ch::TwoPhaseCommitChoice1::Commit) else { panic!("expected commit") };
            let ch::TwoPhaseCommitBobBranch1Next::Commit(bob) =
                bob.branch(ch::TwoPhaseCommitChoice1::Commit) else { panic!("expected commit") };

            coord.send().send().finish();
            alice.recv().finish();
            bob.recv().finish();

            // Two-phase commit choreography: Abort path
            let coord = ch::TwoPhaseCommitCoordinator::start().send().send().recv().recv().abort();
            let ch::TwoPhaseCommitAliceBranch1Next::Abort(alice) =
                ch::TwoPhaseCommitAlice::start().recv().send().branch(ch::TwoPhaseCommitChoice1::Abort)
                else { panic!("expected abort") };
            let ch::TwoPhaseCommitBobBranch1Next::Abort(bob) =
                ch::TwoPhaseCommitBob::start().recv().send().branch(ch::TwoPhaseCommitChoice1::Abort)
                else { panic!("expected abort") };

            coord.send().send().finish();
            alice.recv().finish();
            bob.recv().finish();

            println!("protocols ok");
        }
        """,
        ["meet_rt", "tpc_rt"]
      )

    assert out == "protocols ok\n"
  end

  test "--contracts + --out DIR crate with shared runtime compiles as a single library crate and executes" do
    dir = tmp_dir()
    book = Path.join(dir, "v_contracts.muro")
    File.cp!("examples/v_contracts.muro", book)
    crate_dir = Path.join(dir, "vc_crate")

    assert {:ok, _paths} =
             Muro.emit_rattle(book,
               contracts: true,
               out: crate_dir,
               runtime: "crate::muro_rt",
               emit_runtime: true
             )

    src_dir = Path.join(crate_dir, "src")
    write_shimmed_rs!(Path.join(src_dir, "lib.rt"), Path.join(src_dir, "lib.rs"))
    write_shimmed_rs!(Path.join(src_dir, "muro_rt.rt"), Path.join(src_dir, "muro_rt.rs"))

    {out, status} =
      System.cmd(
        rustc_bin(),
        [
          "--edition",
          "2021",
          "-F",
          "unsafe_code",
          "-D",
          "warnings",
          "--crate-type",
          "lib",
          "--crate-name",
          "v_contracts",
          "src/lib.rs",
          "-o",
          Path.join(dir, "libv_contracts.rlib")
        ],
        cd: crate_dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
    refute out =~ "warning:", out

    File.write!(Path.join(dir, "main.rs"), """
    fn main() {
        let a = v_contracts::inc(41);
        let b = v_contracts::bump(9);
        let s = v_contracts::sl(v_contracts::muro_rt::muro__slice_static(b"rattle"));
        let i = v_contracts::id(77);
        println!("{a} {b} {s} {i}");
    }
    """)

    {compiled, c_status} =
      System.cmd(
        rustc_bin(),
        [
          "--edition",
          "2021",
          "-F",
          "unsafe_code",
          "-D",
          "warnings",
          "main.rs",
          "--extern",
          "v_contracts=libv_contracts.rlib",
          "-o",
          "main"
        ],
        cd: dir,
        stderr_to_stdout: true
      )

    assert c_status == 0, compiled
    refute compiled =~ "warning:", compiled

    {ran, r_status} = System.cmd(Path.join(dir, "main"), [], stderr_to_stdout: true)
    assert r_status == 0, ran
    assert ran == "42 10 6 77\n"
  end

  test "AnTT contracts (ℤ, Bool/Prop, «reserved») and sized Arc<Vec<u8>>/Arc<String> compile and match Muro.Run" do
    dir = tmp_dir()
    book = Path.join(dir, "antt_live.muro")

    File.write!(book, """
    def signedMinusFive : run Π (x : I64) → I64 :=
      λ (x : I64) → addi x (toI64 18446744073709551611)

    def signedMinusFive-ok : evidence
      Π (x : I64) →
      Π (h : {lei (toI64 0) x ≡ wtrue : WBool}) →
      {signedMinusFive x ≡ addi x (toI64 18446744073709551611) : I64} :=
      λ (x : I64) →
      λ (h : {lei (toI64 0) x ≡ wtrue : WBool}) →
      refl

    def boolCheck : run Π (flag : WBool) → Π (n : U32) → WBool :=
      λ (flag : WBool) → λ (n : U32) →
        match flag motive (λ _ → WBool)
          | wtrue => lti n (toU32 10)
          | wfalse => wfalse

    def boolCheck-ok : evidence
      Π (flag : WBool) →
      Π (n : U32) →
      Π (h1 : {flag ≡ wtrue : WBool}) →
      Π (h2 : {eqi n (toU32 0) ≡ wfalse : WBool}) →
      {boolCheck flag n ≡ (match flag motive (λ _ → WBool) | wtrue => lti n (toU32 10) | wfalse => wfalse) : WBool} :=
      λ (flag : WBool) →
      λ (n : U32) →
      λ (h1 : {flag ≡ wtrue : WBool}) →
      λ (h2 : {eqi n (toU32 0) ≡ wfalse : WBool}) →
      refl

    def boolNot : run Π (n : U32) → WBool :=
      λ (n : U32) →
        match lti n (toU32 10) motive (λ _ → WBool)
          | wtrue => wfalse
          | wfalse => wtrue

    def boolNot-ok : evidence
      Π (n : U32) →
      {boolNot n ≡ (match lti n (toU32 10) motive (λ _ → WBool) | wtrue => wfalse | wfalse => wtrue) : WBool} :=
      λ (n : U32) →
      refl

    def anttReserved : run Π (record : U32) → U32 :=
      λ (record : U32) → addi record (toU32 1)

    def anttReserved-ok : evidence
      Π (record : U32) →
      Π (h : {lti record (toU32 100) ≡ wtrue : WBool}) →
      {anttReserved record ≡ addi record (toU32 1) : U32} :=
      λ (record : U32) →
      λ (h : {lti record (toU32 100) ≡ wtrue : WBool}) →
      refl

    def dynByteLen : run Π (+ s : String) → U64 :=
      λ (+ s : String) → sliceLen (strBytes (strCat s "!"))
    """)

    assert {:ok, [rt_path]} = Muro.emit_rattle(book, contracts: true)
    rt = File.read!(rt_path)
    assert rt =~ "result ≡ x +ℤ (pos 0 -ℤ pos 5)"
    assert rt =~ "result ≡ (flag && ltb n 10)"
    assert rt =~ "result ≡ not (ltb n 10)"
    assert rt =~ "«record» < 100"
    refute rt =~ "Arc<[u8]>"
    refute rt =~ "Arc<str>"

    maybe_check_rattle_cli!(rt_path)
    write_shimmed_rs!(rt_path, Path.join(dir, "antt_live.rs"))

    out =
      run_rust!(
        dir,
        """
        fn main() {
            let m5 = antt_live::signedMinusFive(2);
            let bc1 = antt_live::boolCheck(true, 4);
            let bc2 = antt_live::boolCheck(true, 12);
            let bn1 = antt_live::boolNot(4);
            let bn2 = antt_live::boolNot(12);
            let ar = antt_live::anttReserved(41);
            let s = antt_live::muro__str_of("rattle");
            let bl = antt_live::dynByteLen(s);
            let sl = antt_live::muro__slice_of(b"abc");
            println!("{m5} {bc1} {bc2} {bn1} {bn2} {ar} {bl} {}", sl.len());
        }
        """,
        ["antt_live"]
      )

    assert out == "-3 true false false true 42 7 3\n"
  end

  defp maybe_check_rattle_cli!(rt_path) do
    case System.find_executable("rattle") do
      nil ->
        :ok

      rattle ->
        {out, status} = System.cmd(rattle, ["check", rt_path], stderr_to_stdout: true)
        assert status == 0, out
    end
  end

  # Strip ONLY Rattle-specific surface attributes (`Drop` derive/bound,
  # `#[total]`, and AnTT `requires` / `ensures` blocks) so `rustc` can
  # type-check and execute 100% of the emitted runtime and code bodies.
  defp write_shimmed_rs!(rt_path, rs_path) do
    shimmed =
      rt_path
      |> File.read!()
      |> String.replace(~r/#\[derive\(Drop\)\]\n/, "")
      |> String.replace(~r/(#\[derive\([^\]]*?),\s*Drop(\s*\)\])/, "\\1\\2")
      |> String.replace(~r/(#\[derive\(\s*)Drop,\s*/, "\\1")
      |> String.replace(~r/\s*\+\s*Drop\b/, "")
      |> String.replace(~r/#\[total\]\n/, "")
      |> String.replace(~r/\n(?:requires|ensures) \{\n(?:    [^\n]*\n)+\}/, "")

    File.write!(rs_path, shimmed)
  end

  defp rustc_bin do
    path =
      System.find_executable("rustc") ||
        Path.join(System.user_home!(), ".cargo/bin/rustc")

    assert File.regular?(path), "rustc not found"
    path
  end

  defp rustc_lib!(dir, name), do: rustc_lib_with_externs!(dir, name, [])

  defp rustc_lib_with_externs!(dir, name, externs) do
    ext_args =
      Enum.flat_map(externs, fn ext -> ["--extern", "#{ext}=lib#{ext}.rlib"] end)

    {out, status} =
      System.cmd(
        rustc_bin(),
        [
          "--edition",
          "2021",
          "-F",
          "unsafe_code",
          "-D",
          "warnings",
          "--crate-type",
          "lib",
          "--crate-name",
          name,
          "#{name}.rs",
          "-o",
          "lib#{name}.rlib"
        ] ++ ext_args,
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
    refute out =~ "warning:", out
  end

  defp run_rust!(dir, main, crates) do
    File.write!(Path.join(dir, "main.rs"), main)
    Enum.each(crates, &rustc_lib!(dir, &1))

    args =
      ["--edition", "2021", "-F", "unsafe_code", "-D", "warnings", "main.rs", "-o", "main"] ++
        Enum.flat_map(crates, fn name -> ["--extern", "#{name}=lib#{name}.rlib"] end)

    {compiled, status} =
      System.cmd(rustc_bin(), args, cd: dir, stderr_to_stdout: true)

    assert status == 0, compiled
    refute compiled =~ "warning:", compiled

    {ran, status} = System.cmd(Path.join(dir, "main"), [], stderr_to_stdout: true)
    assert status == 0, ran
    ran
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_rt_live_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
