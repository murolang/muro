defmodule Muro.EmitRustBorrowTest do
  use ExUnit.Case, async: true

  # Byte and string reads borrow: a literal is a byte string, a binder is
  # read in place, a sliceFold step borrows its Slice captures and the
  # rest of the input, and a run that only reads a parameter lends it.

  @rustc (
           path =
             System.find_executable("rustc") ||
               Path.join(System.user_home!(), ".cargo/bin/rustc")

           if is_binary(path) and File.regular?(path), do: path, else: nil
         )

  @rustc_skip if(@rustc, do: false, else: "rustc is not available")

  @book ~S"""
  import "std:maybe.muro"

  def isGet : run Π (+ s : Slice) → WBool :=
    λ (+ s : Slice) → sliceEq s b"GET"

  def oddLit : run Π (+ s : Slice) → WBool :=
    λ (+ s : Slice) → sliceEq s b"q\x22\x5C\xFF\x00"

  def noLit : run Π (+ s : Slice) → WBool :=
    λ (+ s : Slice) → sliceEq s b""

  def method : run Π (+ s : Slice) → U64 :=
    λ (+ s : Slice) →
      match (isGet s) motive (λ _ → U64)
        | wtrue => toU64 1
        | wfalse => sliceLen s

  def firstIsGet : run Π (+ s : Slice) → WBool :=
    λ (+ s : Slice) → isGet (sliceUntil s (toU8 32))

  def tailEq : run Π (+ s : Slice) → Π (+ t : Slice) → WBool :=
    λ (+ s : Slice) → λ (+ t : Slice) → sliceEq (sliceAfter s (toU8 32)) t

  def midEq : run Π (+ s : Slice) → Π (off : U64) → Π (len : U64) → WBool :=
    λ (+ s : Slice) → λ (off : U64) → λ (len : U64) → sliceEq (slice s off len) b"ell"

  def at : run Π (+ s : Slice) → Π (i : U64) → U64 :=
    λ (+ s : Slice) → λ (i : U64) →
      match (sliceGet (slice s (toU64 1) (toU64 3)) i) motive (λ _ → U64)
        | wsome b => asU64 b
        | wnone => toU64 999

  def wordLen : run Π (+ s : Slice) → U64 :=
    λ (+ s : Slice) → sliceLen (sliceUntil s (toU8 32))

  def keep : run Π (+ s : Slice) → Slice :=
    λ (+ s : Slice) → slice s (toU64 1) (toU64 2)

  def countIn : run Π (+ s : Slice) → Π (+ w : Slice) → U64 :=
    λ (+ s : Slice) → λ (+ w : Slice) →
      sliceFold U64 (toU64 0)
        (λ (b : U8) → λ (rest : Slice) → λ (n : U64) →
          match (sliceEq rest w) motive (λ _ → U64)
            | wtrue => addi n (toU64 1)
            | wfalse => n)
        s

  def lastWord : run Π (+ s : Slice) → Slice :=
    λ (+ s : Slice) →
      sliceFold Slice b""
        (λ (b : U8) → λ (rest : Slice) → λ (acc : Slice) →
          match (lti (asU64 b) (toU64 33)) motive (λ _ → Slice)
            | wtrue => rest
            | wfalse => acc)
        s

  def step0 : run Π (+ s : Slice) → U64 :=
    λ (+ s : Slice) → countIn s b"a"

  def sIs : run Π (+ a : String) → WBool :=
    λ (+ a : String) → strEq a "h\u{E9}"

  def sLen : run Π (+ a : String) → Nat :=
    λ (+ a : String) → strLen a

  def sBytes : run Π (+ a : String) → WBool :=
    λ (+ a : String) → sliceEq (strBytes a) b"\xc3\xa9"

  def unc : run Π (+ s : Slice) → Maybe (U8 × Slice) :=
    λ (+ s : Slice) → sliceUncons s
  """

  @host ~S"""
  use std::alloc::{GlobalAlloc, Layout, System};
  use std::sync::atomic::{AtomicUsize, Ordering};

  static ALLOCS: AtomicUsize = AtomicUsize::new(0);

  struct Counting;

  unsafe impl GlobalAlloc for Counting {
      unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
          ALLOCS.fetch_add(1, Ordering::SeqCst);
          unsafe { System.alloc(layout) }
      }

      unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
          unsafe { System.dealloc(ptr, layout) }
      }
  }

  #[global_allocator]
  static GLOBAL: Counting = Counting;

  #[path = "borrow.rs"]
  mod borrow;

  use borrow::*;

  fn of(b: &[u8]) -> muro__slice {
      muro__slice_of(b)
  }

  fn main() {
      let hello = of(b"hello");

      // Equality against a literal, including octets a byte string escapes.
      assert!(isGet(of(b"GET")));
      assert!(isGet(muro__slice_static(b"GET")));
      assert!(!isGet(of(b"GE")));
      assert!(!isGet(of(b"GETS")));
      assert!(isGet(keep(of(b"xGETx")).clone()) == false);
      assert!(oddLit(of(b"q\"\\\xff\x00")));
      assert!(!oddLit(of(b"q\"\\\xff")));
      assert!(noLit(muro__slice_static(b"")));
      assert!(!noLit(of(b"a")));

      // A run that lends its parameter on, and reads its length.
      assert_eq!(method(of(b"GET")), 1);
      assert_eq!(method(of(b"POST")), 4);
      assert_eq!(method(muro__slice_static(b"")), 0);

      // sliceUntil and sliceAfter under an equality or a length.
      assert!(firstIsGet(of(b"GET /x")));
      assert!(firstIsGet(of(b"GET")));
      assert!(!firstIsGet(of(b"GETS /x")));
      assert!(tailEq(of(b"GET /x"), of(b"/x")));
      assert!(tailEq(of(b"a b c"), of(b"b c")));
      assert!(tailEq(of(b"GET"), muro__slice_static(b"")));
      assert!(!tailEq(of(b"GET /x"), of(b"/y")));
      assert_eq!(wordLen(of(b"GET /x")), 3);
      assert_eq!(wordLen(of(b"GET")), 3);
      assert_eq!(wordLen(muro__slice_static(b"")), 0);

      // A sub-slice out of range is empty, as `slice` is.
      assert!(midEq(hello.clone(), 1, 3));
      assert!(!midEq(hello.clone(), 0, 3));
      assert!(!midEq(hello.clone(), 3, 3));
      assert!(!midEq(hello.clone(), 1, u64::MAX));
      assert!(!midEq(hello.clone(), u64::MAX, 1));
      assert_eq!(at(hello.clone(), 0), b'e' as u64);
      assert_eq!(at(hello.clone(), 2), b'l' as u64);
      assert_eq!(at(hello.clone(), 3), 999);
      assert_eq!(at(hello.clone(), u64::MAX), 999);
      assert_eq!(at(of(b"h"), 0), 999);

      // Owned narrowing is still a view of the same buffer.
      assert_eq!(keep(hello.clone()).as_bytes(), b"el");
      assert_eq!(keep(hello.clone()).as_bytes().as_ptr(), hello.as_bytes()[1..].as_ptr());

      // A fold whose step borrows a capture and the rest of the input.
      assert_eq!(countIn(of(b"abab"), of(b"ab")), 1);
      assert_eq!(countIn(of(b"aaa"), muro__slice_static(b"")), 1);
      assert_eq!(countIn(muro__slice_static(b""), muro__slice_static(b"")), 0);
      assert_eq!(countIn(of(b"xaxa"), of(b"a")), 1);
      assert_eq!(step0(of(b"bab a")), 1);

      // A step that keeps the rest clones it then.
      assert_eq!(lastWord(of(b"GET /x HTTP/1.1")).as_bytes(), b"HTTP/1.1");
      assert!(lastWord(of(b"abc")).is_empty());
      let line = of(b"a bc");
      assert_eq!(lastWord(line.clone()).as_bytes().as_ptr(), line.as_bytes()[2..].as_ptr());

      // Strings.
      assert!(sIs(muro__str_of("h\u{e9}")));
      assert!(!sIs(muro__str_static("he")));
      assert_eq!(muro__to_u64(&sLen(muro__str_of("e\u{301}"))), 2);
      assert_eq!(muro__to_u64(&sLen(muro__str_static(""))), 0);
      assert!(sBytes(muro__str_of("\u{e9}")));
      assert!(!sBytes(muro__str_static("e")));

      // sliceUncons on a borrowed binder.
      assert!(matches!(isJust(unc(of(b"ab"))), Bool::true_k));
      assert!(matches!(isNothing(unc(muro__slice_static(b""))), Bool::true_k));

      // Borrowed reads hold no share once they return.
      let arc: std::sync::Arc<[u8]> = std::sync::Arc::from(&b"GET /index HTTP/1.1"[..]);
      let s = muro__slice_shared(arc.clone());
      assert_eq!(std::sync::Arc::strong_count(&arc), 2);
      assert!(firstIsGet(s.clone()));
      assert_eq!(countIn(s.clone(), muro__slice_static(b"1")), 1);
      assert_eq!(lastWord(s.clone()).as_bytes(), b"HTTP/1.1");
      assert_eq!(std::sync::Arc::strong_count(&arc), 2);
      drop(s);
      assert_eq!(std::sync::Arc::strong_count(&arc), 1);

      // Literal comparisons, lengths, indexes, and folds do not allocate.
      let big = of(&[b'a'; 4096]);
      let w = of(b"aa");
      let before = ALLOCS.load(Ordering::SeqCst);
      let mut hits = 0u64;
      for i in 0..64u64 {
          hits += isGet(big.clone()) as u64;
          hits += midEq(big.clone(), i, 3) as u64;
          hits += at(big.clone(), i);
          hits += wordLen(big.clone());
          hits += countIn(big.clone(), w.clone());
      }
      assert_eq!(ALLOCS.load(Ordering::SeqCst), before);
      assert_eq!(hits, 64 * (4096 + 1) + 3 * (b'a' as u64) + 61 * 999);

      println!("OK");
  }
  """

  setup do
    dir = Path.join(System.tmp_dir!(), "muro_rust_borrow_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, "borrow.muro")
    File.write!(path, @book)
    assert {:ok, [rs]} = Muro.emit_rust(path)
    {:ok, dir: dir, path: path, source: File.read!(rs)}
  end

  test "a literal is compared as a byte string, and a binder is read in place", %{source: source} do
    assert source =~ ~S|muro__slice_eq(s.as_bytes(), b"GET")|
    assert source =~ ~S|muro__slice_eq(s.as_bytes(), b"q\x22\x5C\xFF\x00")|
    assert source =~ ~S|muro__slice_eq(s.as_bytes(), b"")|
    assert source =~ "muro__slice_eq(muro__bytes_after(s.as_bytes(), 32u8), t.as_bytes())"
    assert source =~ ~S|muro__slice_eq(muro__bytes_sub(s.as_bytes(), off, len), b"ell")|
    assert source =~ "muro__slice_get(muro__bytes_sub(s.as_bytes(), 1u64, 3u64), i)"
    assert source =~ "(muro__bytes_until(s.as_bytes(), 32u8).len() as u64)"
    assert source =~ "(s.as_bytes().len() as u64)"
    assert source =~ ~S|muro__str_eq(a.as_str(), "h\u{E9}")|
    assert source =~ "muro__str_len(a.as_str())"
    assert source =~ ~S|muro__slice_eq(a.as_str().as_bytes(), b"\xC3\xA9")|
    assert source =~ "match muro__slice_uncons(s) {"

    refute runs(source) =~ ~r/muro__slice_(eq|get)\([^;\n]*\.clone\(\)/
    refute runs(source) =~ ~r/muro__slice_(eq|get)\([^;\n]*muro__slice_static/
    refute runs(source) =~ ~r/muro__str_(eq|len)\([^;\n]*\.clone\(\)/
  end

  test "a sliceFold step borrows its Slice captures and the rest", %{source: source} do
    assert source =~ "fn muro__step_0(w: &muro__slice, b: u8, rest: &muro__slice, n: u64) -> u64"
    assert source =~ "muro__s = muro__step_0(&muro__c, muro__s_2, &muro__s_1, muro__s);"
    assert source =~ "fn muro__step_1(b: u8, rest: &muro__slice, acc: muro__slice) -> muro__slice"
    assert source =~ "true => rest.clone(),"
    refute source =~ ~r/let muro__s_\d+ = muro__s_\d+\.clone\(\);/
    # A run that shares a step's name is a run, not a step.
    assert source =~ "pub fn step0(s: muro__slice) -> u64 {"
  end

  test "a run that only reads a parameter lends it and keeps its signature", %{source: source} do
    assert source =~ "pub fn isGet(s: muro__slice) -> bool {\n    muro__ref_isGet(&s)\n}"
    assert source =~ "fn muro__ref_isGet(s: &muro__slice) -> bool {"

    assert source =~
             "pub fn tailEq(s: muro__slice, t: muro__slice) -> bool {\n    muro__ref_tailEq(&s, &t)\n}"

    assert source =~ "match ((muro__ref_isGet(s)))"
    assert source =~ "muro__ref_isGet(&(muro__slice_until(s, 32u8)))"
    assert source =~ "pub fn sIs(a: muro__str) -> bool {\n    muro__ref_sIs(&a)\n}"
    assert source =~ "fn muro__ref_sIs(a: &muro__str) -> bool {"
    assert source =~ "pub fn sLen(a: muro__str) -> muro__Nat {\n    muro__ref_sLen(&a)\n}"
    assert source =~ "fn muro__ref_sLen(a: &muro__str) -> muro__Nat {"

    # A run that keeps a view of its parameter takes it by value and moves it.
    assert source =~
             "pub fn keep(s: muro__slice) -> muro__slice {\n    muro__slice_sub(s, 1u64, 2u64)\n}"

    refute source =~ "muro__ref_keep"

    assert length(String.split(runs(source), ".clone()")) == 2
  end

  # The book's runs, from the first to the first imported one.
  defp runs(source) do
    [_, runs] = String.split(source, "pub fn isGet(", parts: 2)
    [runs, _] = String.split(runs, "pub fn fromMaybe(", parts: 2)
    runs
  end

  test "emission is deterministic", %{path: path, source: source} do
    assert {:ok, [rs]} = Muro.emit_rust(path)
    assert File.read!(rs) == source
  end

  test "the shared runtime reads borrowed views" do
    src = Muro.Emit.Rust.runtime_source()
    assert src =~ "pub fn muro__slice_eq(a: &[u8], b: &[u8]) -> bool"
    assert src =~ "pub fn muro__slice_get(s: &[u8], i: u64) -> ::std::option::Option<u8>"
    assert src =~ "pub fn muro__bytes_sub(s: &[u8], off: u64, len: u64) -> &[u8]"
    assert src =~ "pub fn muro__bytes_until(s: &[u8], b: u8) -> &[u8]"
    assert src =~ "pub fn muro__bytes_after(s: &[u8], b: u8) -> &[u8]"
    assert src =~ "pub fn muro__str_eq(a: &str, b: &str) -> bool"
    assert src =~ "pub fn muro__str_len(s: &str) -> muro__Nat"
    refute src =~ "unsafe"
  end

  test "bytes_literal escapes every octet a byte string would read differently" do
    assert Muro.Emit.Rust.bytes_literal("") == ~S|b""|
    assert Muro.Emit.Rust.bytes_literal("GET /") == ~S|b"GET /"|

    assert Muro.Emit.Rust.bytes_literal(<<0, ?", ?\\, ?a, 0x7F, 0xFF, ?\n>>) ==
             ~S|b"\x00\x22\x5Ca\x7F\xFF\x0A"|
  end

  @tag skip: @rustc_skip
  test "rustc -D warnings -F unsafe_code builds it, and the reads agree", %{dir: dir} do
    {out, status} =
      System.cmd(
        @rustc,
        ~w(--edition 2021 --crate-type lib -D warnings -F unsafe_code borrow.rs),
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
    refute out =~ "warning:"

    File.write!(Path.join(dir, "main.rs"), @host)

    {out, status} =
      System.cmd(@rustc, ~w(--edition 2021 -D warnings main.rs -o main),
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
    {ran, code} = System.cmd(Path.join(dir, "main"), [], stderr_to_stdout: true)
    assert code == 0, ran
    assert ran == "OK\n"
  end

  @edge ~S"""
  import "std:maybe.muro"

  ν Stream (A : Type) : Type where
    uncons : Stream A → A × Stream A

  def pick : run Π (+ s : Slice) → Π (b : WBool) → Slice :=
    λ (+ s : Slice) → λ (b : WBool) →
      match b motive (λ _ → Slice)
        | wtrue => s
        | wfalse => b""

  def pickStr : run Π (+ a : String) → Π (b : WBool) → String :=
    λ (+ a : String) → λ (b : WBool) →
      match b motive (λ _ → String)
        | wtrue => a
        | wfalse => ""

  def ping : run Π (n : Nat) → Π (+ s : Slice) → WBool :=
    λ (n : Nat) → λ (+ s : Slice) →
      match n motive (λ _ → WBool)
        | 0 => sliceEq s b""
        | suc n' => pong n' s

  def pong : run Π (n : Nat) → Π (+ s : Slice) → WBool :=
    λ (n : Nat) → λ (+ s : Slice) →
      match n motive (λ _ → WBool)
        | 0 => sliceEq s b"x"
        | suc n' => ping n' s

  def nestSum : run Π (+ s : Slice) → U64 :=
    λ (+ s : Slice) →
      sliceFold U64 (toU64 0)
        (λ (b : U8) → λ (rest : Slice) → λ (n : U64) →
          addi n (addi (asU64 b)
            (sliceFold U64 (toU64 0)
              (λ (c : U8) → λ (r2 : Slice) → λ (m : U64) → addi m (asU64 c))
              rest)))
        s

  def leftovers : run Π (+ s : Slice) → Stream Slice :=
    λ (+ s : Slice) →
      unfold s (λ (+ cur : Slice) → (cur, slice cur (toU64 1) (sliceLen cur)))

  def asPair : run Π (+ s : Slice) → Slice × U64 :=
    λ (+ s : Slice) → (s, sliceLen s)

  def asStrPair : run Π (+ a : String) → String × Nat :=
    λ (+ a : String) → (a, strLen a)
  """

  @edge_host ~S"""
  #[path = "edge.rs"]
  mod edge;

  use edge::*;

  fn of(b: &[u8]) -> muro__slice {
      muro__slice_of(b)
  }

  fn main() {
      let hi = of(b"hi");
      assert_eq!(pick(hi.clone(), true).as_bytes(), b"hi");
      assert!(pick(hi.clone(), false).is_empty());
      assert_eq!(pickStr(muro__str_of("é"), true).as_str(), "é");
      assert_eq!(pickStr(muro__str_of("é"), false).as_str(), "");

      assert!(ping(muro__from_u64(0), muro__slice_static(b"")));
      assert!(!ping(muro__from_u64(0), of(b"x")));
      assert!(pong(muro__from_u64(0), of(b"x")));
      assert!(!pong(muro__from_u64(0), muro__slice_static(b"")));
      assert!(ping(muro__from_u64(1), of(b"x")));
      assert!(pong(muro__from_u64(1), muro__slice_static(b"")));
      assert!(!ping(muro__from_u64(2), of(b"x")));

      assert_eq!(nestSum(of(&[1, 2, 3])), 14);
      assert_eq!(nestSum(muro__slice_static(b"")), 0);
      assert_eq!(nestSum(of(&[7])), 7);

      let _ = leftovers(hi.clone());
      let _ = asPair(hi);
      let _ = asStrPair(muro__str_of("é"));
      println!("OK");
  }
  """

  defp emit_edge do
    dir =
      Path.join(System.tmp_dir!(), "muro_rust_borrow_edge_#{System.unique_integer([:positive])}")

    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, "edge.muro")
    File.write!(path, @edge)
    assert {:ok, [rs]} = Muro.emit_rust(path)
    {dir, File.read!(rs)}
  end

  test "a match arm that returns a parameter keeps it by value" do
    {_dir, source} = emit_edge()

    assert source =~
             "pub fn pick(s: muro__slice, b: bool) -> muro__slice {\n    match ((b)) {\n        true => s,"

    assert source =~
             "pub fn pickStr(a: muro__str, b: bool) -> muro__str {\n    match ((b)) {\n        true => a,"

    refute source =~ "muro__ref_pick"
    refute source =~ "muro__ref_pickStr"
  end

  test "mutual recursion that only reads a Slice parameter lends it on both sides" do
    {_dir, source} = emit_edge()

    assert source =~
             "pub fn ping(n: muro__Nat, s: muro__slice) -> bool {\n    muro__ref_ping(n, &s)\n}"

    assert source =~ "fn muro__ref_ping(n: muro__Nat, s: &muro__slice) -> bool {"

    assert source =~
             "pub fn pong(n: muro__Nat, s: muro__slice) -> bool {\n    muro__ref_pong(n, &s)\n}"

    assert source =~ "fn muro__ref_pong(n: muro__Nat, s: &muro__slice) -> bool {"
    assert source =~ "muro__ref_pong(nzq, s)"
    assert source =~ "muro__ref_ping(nzq, s)"
  end

  test "a nested sliceFold borrows the rest at every level" do
    {_dir, source} = emit_edge()
    assert source =~ "fn muro__step_0(b: u8, rest: &muro__slice, n: u64) -> u64"
    assert source =~ "fn muro__step_1(c: u8, r2: &muro__slice, m: u64) -> u64"
    assert source =~ "muro__s = muro__step_0(muro__s_2, &muro__s_1, muro__s);"
    assert source =~ "muro__s = muro__step_1(muro__s_2, &muro__s_1, muro__s);"
  end

  test "a step named by a sliceFold and a stream stays by value" do
    fold = %{name: "f", body: {:bfold, "step0", [], {:nat, 0}, {:var, "s"}}}
    stream = %{name: "g", body: {:stream, {:var, "s"}, [], "step0"}}
    assert MapSet.equal?(Muro.Emit.Rust.fold_only_steps([fold]), MapSet.new(["step0"]))
    assert MapSet.equal?(Muro.Emit.Rust.fold_only_steps([fold, stream]), MapSet.new())

    {_dir, source} = emit_edge()
    # The book's own stream step, named only by unfold, stays by value.
    assert source =~ "fn muro__step_2(cur: muro__slice) -> muro__Pair"
    refute source =~ "fn muro__step_2(cur: &muro__slice)"
  end

  test "a parameter that escapes through a constructor or a pair stays by value" do
    {_dir, source} = emit_edge()

    assert source =~
             "pub fn asPair(s: muro__slice) -> muro__Pair {\n    muro__pair(s.clone(), (s.as_bytes().len() as u64))\n}"

    assert source =~
             "pub fn asStrPair(a: muro__str) -> muro__Pair {\n    muro__pair(a.clone(), muro__str_len(a.as_str()))\n}"

    refute source =~ "muro__ref_asPair"
    refute source =~ "muro__ref_asStrPair"
  end

  @tag skip: @rustc_skip
  test "rustc builds the edge cases, and the reads agree" do
    {dir, _source} = emit_edge()

    {out, status} =
      System.cmd(
        @rustc,
        ~w(--edition 2021 --crate-type lib -D warnings -F unsafe_code edge.rs),
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
    refute out =~ "warning:"

    File.write!(Path.join(dir, "main.rs"), @edge_host)

    {out, status} =
      System.cmd(@rustc, ~w(--edition 2021 -D warnings main.rs -o main),
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
    {ran, code} = System.cmd(Path.join(dir, "main"), [], stderr_to_stdout: true)
    assert code == 0, ran
    assert ran == "OK\n"
  end
end
