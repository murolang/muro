defmodule Muro.LowerRustTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  @examples ~w(traffic point lookup int_list tree)

  describe "examples and laws" do
    test "every example in examples/lower-rust lowers identically to its committed .muro book and checks" do
      for name <- @examples do
        rs_path = "examples/lower-rust/#{name}.rs"
        laws_path = "examples/lower-rust/#{name}.laws"
        muro_path = "examples/lower-rust/#{name}.muro"

        assert {:ok, lowered} = Muro.Lower.lower_file(rs_path, from: "rust", laws: laws_path)

        assert lowered == File.read!(muro_path),
               "committed #{muro_path} drifted from lower output"

        assert :ok = Muro.check_file(muro_path)
      end
    end

    test "golden lowered Muro output is deterministic and readable" do
      rs = """
      #[derive(Clone, Copy, Debug, PartialEq, Eq)]
      pub struct Pair {
          pub left: u64,
          pub right: u64,
      }

      pub fn add_pair(p: Pair) -> u64 {
          p.left.wrapping_add(p.right)
      }
      """

      expected = """
      -- Lowered from Rust (pair.rs) by muro lower --from rust.
      -- Semantics: pure total subset with explicit wrapping/checked integer ops.

      data Pair : Type where
        mk-pair : Π (+ left : U64) → Π (+ right : U64) → Pair

      def add-pair : run Π (+ p : Pair) → U64 :=
        λ (+ p : Pair) →
          addi (match p motive (λ _ → U64)
            | mk-pair f _ => f) (match p motive (λ _ → U64)
            | mk-pair _ f => f)
      """

      assert {:ok, actual} = Muro.Lower.lower_source(rs, from: "rust", file: "pair.rs")
      assert actual == expected
      assert {:ok, book} = Muro.Parser.parse(actual)
      assert :ok = Muro.Check.check_sig(Muro.Prelude.for_check(book))
    end
  end

  describe "language features and name mapping" do
    test "handles structs, tuple structs, unit structs, enums, tuples, consts, let, blocks, and tail return" do
      rs = """
      #[derive(Clone, Copy, Debug, PartialEq, Eq)]
      pub struct UnitMark;

      #[derive(Clone, Copy, Debug, PartialEq, Eq)]
      pub struct Wrapper(pub u32, pub bool);

      #[derive(Clone, Copy, Debug, PartialEq, Eq)]
      pub enum Action {
          None,
          Scale(u32),
          Shift { by: i64, clamp: bool },
      }

      pub const DEFAULT_FACTOR: u32 = 2;

      pub fn run_action(a: Action, w: Wrapper, _m: UnitMark) -> (u32, i64) {
          let Wrapper(base, flag) = w;
          let scaled = if flag { base.wrapping_mul(DEFAULT_FACTOR) } else { base };
          match a {
              Action::None => {
                  return (scaled, 0);
              }
              Action::Scale(k) => (scaled.wrapping_mul(k), 1),
              Action::Shift { by, clamp } => {
                  let v = if clamp && by < 0 { 0 } else { by };
                  (scaled, v)
              }
          }
      }
      """

      assert {:ok, muro} = Muro.Lower.lower_source(rs, from: "rust", file: "features.rs")
      assert :ok = check_muro_source(muro)
    end

    test "handles mutual structural recursion over a recursive enum" do
      rs = """
      #[derive(Clone, Debug, PartialEq, Eq)]
      pub enum List {
          Nil,
          Cons(u8, Box<List>),
      }

      pub fn is_even_len(xs: List) -> bool {
          match xs {
              List::Nil => true,
              List::Cons(_, tail) => is_odd_len(*tail),
          }
      }

      pub fn is_odd_len(xs: List) -> bool {
          match xs {
              List::Nil => false,
              List::Cons(_, tail) => is_even_len(*tail),
          }
      }
      """

      laws = """
      def zero-even : evidence {is-even-len list-nil ≡ wtrue : WBool} := refl
      def one-odd : evidence {is-odd-len (list-cons (toU8 1) list-nil) ≡ wtrue : WBool} := refl
      def two-even : evidence {is-even-len (list-cons (toU8 1) (list-cons (toU8 2) list-nil)) ≡ wtrue : WBool} := refl
      """

      assert {:ok, muro} =
               Muro.Lower.lower_source(rs, from: "rust", file: "mutual.rs", laws_source: laws)

      assert :ok = check_muro_source(muro)
    end

    test "non-structural recursion lowers to Muro and is refused by Muro's checker" do
      rs = """
      pub fn countdown(n: u64) -> u64 {
          if n == 0 {
              0
          } else {
              countdown(n.wrapping_sub(1))
          }
      }
      """

      assert {:ok, muro} = Muro.Lower.lower_source(rs, from: "rust", file: "non_struct.rs")
      assert {:error, msg} = check_muro_source(muro)
      assert msg =~ "countdown"
    end

    test "avoids collisions with Muro keywords, prelude names, cross-enum variants, and local shadowing" do
      rs = """
      #[derive(Clone, Copy, Debug, PartialEq, Eq)]
      pub struct Unit;

      #[derive(Clone, Copy, Debug, PartialEq, Eq)]
      pub enum First {
          Empty,
          Val(u64),
      }

      #[derive(Clone, Copy, Debug, PartialEq, Eq)]
      pub enum Second {
          Empty,
          Flag(bool),
      }

      pub fn plus(head: u64, tail: u64) -> u64 {
          let data = head.wrapping_add(tail);
          let data = data.wrapping_add(1);
          let end = data;
          end
      }

      pub fn pred(x: u64, _u: Unit, a: First, b: Second) -> u64 {
          let plus = x;
          match (a, b) {
              (First::Val(v), Second::Flag(true)) => v.wrapping_add(plus),
              _ => plus,
          }
      }
      """

      assert {:ok, muro} = Muro.Lower.lower_source(rs, from: "rust", file: "names.rs")
      assert muro =~ "data Unit-rs : Type where"
      assert muro =~ "first-empty : First"
      assert muro =~ "second-empty : Second"
      assert muro =~ "def plus-rs :"
      assert muro =~ "def pred-rs :"
      assert :ok = check_muro_source(muro)
    end

    test "supports bitwise operations, comparisons, hex/bin/oct literals, and negative i64 literals including i64::MIN" do
      rs = """
      pub fn bit_ops(a: u32, b: u32) -> u32 {
          let mask: u32 = 0xff_00;
          let bits: u32 = 0b1010_0101;
          let oct: u32 = 0o77;
          ((a & mask) | (b ^ bits)) & !oct
      }

      pub fn cmp_i64(a: i64, b: i64) -> bool {
          let min: i64 = -9223372036854775808;
          let neg: i64 = -1;
          (a < b && b <= neg) || (a > min && a != b && a >= min)
      }

      pub fn bool_eq(a: bool, b: bool) -> bool {
          (a == b) != (!a && b)
      }
      """

      laws = """
      def cmp-neg-lt-zero : evidence {cmp-i64 (toI64 18446744073709551614) (toI64 18446744073709551615) ≡ wtrue : WBool} := refl
      def bool-eq-tt : evidence {bool-eq wtrue wtrue ≡ wtrue : WBool} := refl
      """

      assert {:ok, muro} =
               Muro.Lower.lower_source(rs, from: "rust", file: "ops.rs", laws_source: laws)

      assert :ok = check_muro_source(muro)
    end

    test "pins integer semantics policy: explicit wrapping and checked methods succeed and match Muro word ops" do
      rs = """
      pub fn wrap_ops(a: u8, b: u8) -> u8 {
          a.wrapping_add(b).wrapping_sub(1).wrapping_mul(2).wrapping_neg()
      }

      pub fn check_ops(a: i64, b: i64) -> Option<i64> {
          match a.checked_add(b) {
              None => None,
              Some(s) => match s.checked_sub(1) {
                  None => None,
                  Some(d) => match d.checked_mul(2) {
                      None => None,
                      Some(p) => match p.checked_div(b) {
                          None => None,
                          Some(q) => q.checked_rem(b),
                      },
                  },
              },
          }
      }
      """

      laws = """
      def wrap-u8-check : evidence {wrap-ops (toU8 250) (toU8 10) ≡ toU8 250 : U8} := refl
      def check-div-zero : evidence {check-ops (toI64 10) (toI64 0) ≡ wnone : Opt I64} := refl
      def check-overflow : evidence {check-ops (toI64 9223372036854775807) (toI64 1) ≡ wnone : Opt I64} := refl
      """

      assert {:ok, muro} =
               Muro.Lower.lower_source(rs, from: "rust", file: "int_policy.rs", laws_source: laws)

      assert :ok = check_muro_source(muro)
    end
  end

  describe "refusals" do
    @refusal_cases [
      {"unsafe fn", "pub unsafe fn bad(x: u64) -> u64 { x }", "unsafe"},
      {"unsafe block", "pub fn bad(x: u64) -> u64 { unsafe { x } }", "unsafe"},
      {"let mut", "pub fn bad(x: u64) -> u64 { let mut y = x; y }", "mut"},
      {"mut parameter", "pub fn bad(mut x: u64) -> u64 { x }", "mut"},
      {"mut pattern", "pub fn bad(x: u64) -> u64 { match x { mut y => y } }", "mut"},
      {"assignment", "pub fn bad(x: u64) -> u64 { x = 1; x }", "assignment"},
      {"compound assignment", "pub fn bad(x: u64) -> u64 { x += 1; x }", "assignment"},
      {"reference type", "pub fn bad(x: &u64) -> u64 { 0 }", "references and borrows"},
      {"mut reference type", "pub fn bad(x: &mut u64) -> u64 { 0 }", "references and borrows"},
      {"borrow expression", "pub fn bad(x: u64) -> u64 { let _r = &x; x }",
       "references and borrows"},
      {"ref pattern", "pub fn bad(x: u64) -> u64 { match x { ref y => 0 } }", "ref"},
      {"non-Box dereference", "pub fn bad(x: u64) -> u64 { *x }", "dereference"},
      {"raw pointer type", "pub fn bad(x: *const u64) -> u64 { 0 }", "raw pointers"},
      {"loop", "pub fn bad() -> u64 { loop {} }", "loop"},
      {"while", "pub fn bad(b: bool) -> () { while b {} }", "while"},
      {"for", "pub fn bad() -> () { for _x in 0..10 {} }", "for"},
      {"closure", "pub fn bad(x: u64) -> u64 { let _f = |y| y; x }", "closures"},
      {"move closure", "pub fn bad(x: u64) -> u64 { let _f = move |y| y; x }", "closures"},
      {"generic fn", "pub fn id<T>(x: T) -> T { x }", "generics"},
      {"generic struct", "pub struct Boxed<T> { pub x: T }", "generics"},
      {"generic enum", "pub enum Either<A, B> { Left(A), Right(B) }", "generics"},
      {"generic type arg", "pub fn bad(x: Vec<u64>) -> u64 { 0 }", "generic type arguments"},
      {"lifetime on fn", "pub fn bad<'a>(x: u64) -> u64 { x }", "lifetimes"},
      {"where clause", "pub fn bad(x: u64) -> u64 where u64: Copy { x }", "where"},
      {"trait decl", "pub trait Foo { fn f(&self) -> u64; }", "trait"},
      {"impl block", "pub struct S; impl S { pub fn f(&self) -> u64 { 0 } }", "impl"},
      {"macro invocation", "pub fn bad(x: u64) -> u64 { println!(\"x\"); x }",
       "macro invocation"},
      {"macro_rules", "macro_rules! m { () => {}; }", "macro_rules"},
      {"async fn", "pub async fn bad(x: u64) -> u64 { x }", "async"},
      {"await expr", "pub fn bad(x: u64) -> u64 { x.await }", "await"},
      {"mod decl", "mod sub;", "mod"},
      {"use import", "use std::cmp::Ordering;", "use"},
      {"self param", "pub fn bad(&self) -> u64 { 0 }", "self"},
      {"unsupported method call", "pub fn bad(x: u64) -> u64 { x.saturating_add(1) }",
       "method call"},
      {"try operator ?", "pub fn bad(x: Option<u64>) -> Option<u64> { Some(x?) }",
       "try operator"},
      {"f32 type", "pub fn bad(x: f32) -> f32 { x }", "floating-point"},
      {"f64 literal", "pub fn bad() -> u64 { let _x = 1.5; 0 }", "floating-point"},
      {"String type", "pub fn bad(s: String) -> u64 { 0 }", "string"},
      {"string literal", "pub fn bad() -> u64 { let _s = \"hi\"; 0 }", "string literal"},
      {"char literal", "pub fn bad() -> u64 { let _c = 'a'; 0 }", "char literal"},
      {"slice type", "pub fn bad(s: [u8]) -> u64 { 0 }", "arrays and slices"},
      {"array literal", "pub fn bad() -> u64 { let _a = [1u64, 2u64]; 0 }", "array and slice"},
      {"usize type", "pub fn bad(x: usize) -> usize { x }", "integer type 'usize'"},
      {"i32 type", "pub fn bad(x: i32) -> i32 { x }", "integer type 'i32'"},
      {"u16 literal suffix", "pub fn bad() -> u64 { let _x = 1u16; 0 }", "integer type 'u16'"},
      {"bare +", "pub fn bad(a: u64, b: u64) -> u64 { a + b }", "bare '+'"},
      {"bare -", "pub fn bad(a: u64, b: u64) -> u64 { a - b }", "bare '-'"},
      {"bare *", "pub fn bad(a: u64, b: u64) -> u64 { a * b }", "bare '*'"},
      {"bare unary -", "pub fn bad(a: i64) -> i64 { -a }", "bare unary '-'"},
      {"bare /", "pub fn bad(a: u64, b: u64) -> u64 { a / b }", "bare '/'"},
      {"bare %", "pub fn bad(a: u64, b: u64) -> u64 { a % b }", "bare '%'"},
      {"left shift <<", "pub fn bad(a: u64) -> u64 { a << 1 }", "shift operator '<<'"},
      {"right shift >>", "pub fn bad(a: u64) -> u64 { a >> 1 }", "shift operator '>>'"},
      {"cast as", "pub fn bad(a: u64) -> u32 { a as u32 }", "cast 'as'"},
      {"unsupported attribute", "#[inline]\npub fn bad(x: u64) -> u64 { x }",
       "attribute '#[inline]'"},
      {"inner attribute", "#![allow(dead_code)]\npub fn bad(x: u64) -> u64 { x }",
       "inner attributes"},
      {"unsupported derive", "#[derive(Default)]\npub struct S;",
       "unsupported derive trait 'Default'"},
      {"if let", "pub fn bad(x: Option<u64>) -> u64 { if let Some(v) = x { v } else { 0 } }",
       "if let"},
      {"match guard", "pub fn bad(x: u64) -> u64 { match x { n if n > 0 => n, _ => 0 } }",
       "match guards"},
      {"range pattern", "pub fn bad(x: u64) -> u64 { match x { 0..=5 => 1, _ => 0 } }",
       "range patterns"},
      {"@ pattern", "pub fn bad(x: u64) -> u64 { match x { a @ 0 => a, _ => 1 } }",
       "'@' pattern"},
      {"non-tail return", "pub fn bad(b: bool) -> u64 { if b { return 1; } else { 0 }; 2 }",
       "non-tail 'return'"},
      {"non-exhaustive enum match",
       "pub enum E { A, B }\npub fn bad(e: E) -> u64 { match e { E::A => 1 } }",
       "non-exhaustive match"},
      {"non-exhaustive int match", "pub fn bad(x: u8) -> u8 { match x { 0 => 1, 1 => 2 } }",
       "non-exhaustive match"},
      {"ambiguous unsuffixed literal", "pub fn bad() -> u64 { let _x = 5; 0 }",
       "cannot infer type of integer literal"},
      {"unsupported Option<bool>", "pub fn bad(x: Option<bool>) -> bool { true }",
       "Option<bool> is not supported"}
    ]

    for {label, source, expected_fragment} <- @refusal_cases do
      test "refuses #{label} with line:col and construct name" do
        assert {:error, msg} = Muro.Lower.lower_source(unquote(source), from: "rust")
        assert msg =~ ~r/\A\d+:\d+: /, "expected line:col prefix, got: #{msg}"

        assert msg =~ unquote(expected_fragment),
               "expected #{inspect(unquote(expected_fragment))} in: #{msg}"
      end
    end
  end

  describe "CLI" do
    test "muro lower writes stdout by default and writes -o file when requested" do
      dir = tmp_dir()
      rs = Path.join(dir, "simple.rs")
      laws = Path.join(dir, "simple.laws")
      out = Path.join(dir, "simple.muro")

      File.write!(rs, "pub fn inc(x: u64) -> u64 { x.wrapping_add(1) }\n")
      File.write!(laws, "def inc-zero : evidence {inc (toU64 0) ≡ toU64 1 : U64} := refl\n")

      {stdout, stderr, code} = cli(["lower", "--from", "rust", rs])
      assert code == 0
      assert stderr == ""
      assert stdout =~ "def inc : run Π (+ x : U64) → U64 :="

      {stdout2, stderr2, code2} = cli(["lower", "--from", "rust", rs, "--laws", laws, "-o", out])
      assert code2 == 0
      assert stdout2 == ""
      assert stderr2 == ""
      assert File.exists?(out)
      assert :ok = Muro.check_file(out)
    end

    test "muro lower exits 1 on missing/unsupported --from or refused Rust and writes nothing to -o" do
      dir = tmp_dir()
      bad_rs = Path.join(dir, "bad.rs")
      out = Path.join(dir, "bad.muro")
      File.write!(bad_rs, "pub fn bad(a: u64, b: u64) -> u64 { a + b }\n")

      assert Muro.Lower.frontends() == ["beam", "rust"]

      {s1, e1, c1} = cli(["lower", bad_rs])
      assert c1 == 1 and s1 == "" and e1 =~ "missing --from (supported: beam, rust)"

      {s1b, e1b, c1b} = cli(["lower", "--from", "", bad_rs])
      assert c1b == 1 and s1b == "" and e1b =~ "missing --from (supported: beam, rust)"

      {s2, e2, c2} = cli(["lower", "--from", "python", bad_rs])

      assert c2 == 1 and s2 == "" and
               e2 =~ ~s|unsupported --from "python" (supported: beam, rust)|

      {s3, e3, c3} = cli(["lower", "--from", "rust", bad_rs, "-o", out])
      assert c3 == 1 and s3 == "" and e3 =~ "1:39: bare '+'"
      refute File.exists?(out)

      for {flag, extra} <- [
            {"--spec", ["--spec", "s.exs"]},
            {"--check", ["--check"]},
            {"--print-muro", ["--print-muro"]},
            {"--fuel", ["--fuel", "100"]},
            {"--max-states", ["--max-states", "10"]},
            {"--reduction", ["--reduction", "none"]}
          ] do
        {sf, ef, cf} = cli(["lower", "--from", "rust", bad_rs | extra])
        assert cf == 1 and sf == "" and ef =~ "#{flag} is only valid with --from beam"
      end

      {s_empty_out, e_empty_out, c_empty_out} = cli(["lower", "--from", "rust", bad_rs, "-o", ""])

      assert c_empty_out == 1 and s_empty_out == "" and
               e_empty_out =~ "--out requires a file path"

      {s0, e0, c0} = cli(["lower", "--from", "rust"])
      assert c0 == 1 and s0 == "" and e0 =~ "expected one source file"

      {s_two, e_two, c_two} = cli(["lower", "--from", "rust", bad_rs, bad_rs])
      assert c_two == 1 and s_two == "" and e_two =~ "expected one source file, got 2"
    end

    test "mix muro.lower runs the same lowering path" do
      dir = tmp_dir()
      rs = Path.join(dir, "mix_test.rs")
      File.write!(rs, "pub fn id(x: bool) -> bool { x }\n")

      out =
        capture_io(fn ->
          assert :ok = Mix.Tasks.Muro.Lower.run(["--from", "rust", rs])
        end)

      assert out =~ "def id : run Π (+ x : WBool) → WBool :="
    end
  end

  defp check_muro_source(source) do
    dir = tmp_dir()
    path = Path.join(dir, "check.muro")
    File.write!(path, source)
    Muro.check_file(path)
  end

  defp cli(argv) do
    parent = self()

    stdout =
      capture_io(fn ->
        stderr =
          capture_io(:stderr, fn ->
            send(parent, {:code, Muro.CLI.main(argv)})
          end)

        send(parent, {:stderr, stderr})
      end)

    assert_received {:stderr, stderr}
    assert_received {:code, code}
    {stdout, stderr, code}
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_lower_rust_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
