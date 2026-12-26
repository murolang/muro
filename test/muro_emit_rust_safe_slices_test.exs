defmodule Muro.EmitRustSafeSlicesTest do
  use ExUnit.Case, async: true

  # Resolved when this file is compiled. A missing rustc skips the
  # live tests; the source checks still run.
  @rustc (
           path =
             System.find_executable("rustc") ||
               Path.join(System.user_home!(), ".cargo/bin/rustc")

           if is_binary(path) and File.regular?(path), do: path, else: nil
         )

  @rustc_skip if(@rustc, do: false, else: "rustc is not available")

  @book ~S"""
  def cat : run Π (+ a : Bytes) → Π (+ b : Bytes) → Bytes :=
    λ (+ a : Bytes) → λ (+ b : Bytes) → bytesCat a b

  def scat : run Π (+ a : String) → Π (+ b : String) → String :=
    λ (+ a : String) → λ (+ b : String) → strCat a b

  def sub : run Π (+ s : Slice) → Π (off : U64) → Π (len : U64) → Slice :=
    λ (+ s : Slice) → λ (off : U64) → λ (len : U64) → slice s off len

  def slen : run Π (+ s : String) → Nat :=
    λ (+ s : String) → strLen s

  def sbytes : run Π (+ s : String) → Bytes :=
    λ (+ s : String) → strBytes s

  def seq : run Π (+ a : String) → Π (+ b : String) → WBool :=
    λ (+ a : String) → λ (+ b : String) → strEq a b

  def beq : run Π (+ a : Slice) → Π (+ b : Slice) → WBool :=
    λ (+ a : Slice) → λ (+ b : Slice) → sliceEq a b

  def blen : run Π (+ s : Slice) → U64 :=
    λ (+ s : Slice) → sliceLen s

  def get : run Π (+ s : Slice) → Π (i : U64) → Opt U8 :=
    λ (+ s : Slice) → λ (i : U64) → sliceGet s i

  def until : run Π (+ s : Slice) → Π (b : U8) → Slice :=
    λ (+ s : Slice) → λ (b : U8) → sliceUntil s b

  def after : run Π (+ s : Slice) → Π (b : U8) → Slice :=
    λ (+ s : Slice) → λ (b : U8) → sliceAfter s b

  def sum : run Π (+ s : Slice) → U64 :=
    λ (+ s : Slice) →
      sliceFold U64 (toU64 0) (λ (b : U8) → λ (rest : Slice) → λ (n : U64) → addi n (asU64 b)) s

  def lit : run String := "h\u{E9}llo \"q\" \\ \n\u{1F44B}"

  def blit : run Bytes := b"\xFF\x00a"

  def nostr : run String := ""

  def nobytes : run Bytes := b""

  def cat-ok : evidence {cat b"hel" b"lo" ≡ b"hello" : Bytes} := refl

  def scat-ok : evidence {scat "h\u{E9}" "llo" ≡ "h\u{E9}llo" : String} := refl

  def sub-ok : evidence {sub b"hello" (toU64 1) (toU64 3) ≡ b"ell" : Slice} := refl

  def after-ok : evidence {after b"GET /x" (toU8 32) ≡ b"/x" : Slice} := refl

  def bytes-ok : evidence {sbytes "\u{E9}" ≡ b"\xc3\xa9" : Bytes} := refl
  """

  @host ~S"""
  use std::alloc::{GlobalAlloc, Layout, System};
  use std::sync::atomic::{AtomicIsize, Ordering};

  static LIVE: AtomicIsize = AtomicIsize::new(0);

  struct Counting;

  unsafe impl GlobalAlloc for Counting {
      unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
          LIVE.fetch_add(layout.size() as isize, Ordering::SeqCst);
          unsafe { System.alloc(layout) }
      }

      unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
          LIVE.fetch_sub(layout.size() as isize, Ordering::SeqCst);
          unsafe { System.dealloc(ptr, layout) }
      }
  }

  #[global_allocator]
  static GLOBAL: Counting = Counting;

  #[path = "safe.rs"]
  mod safe;

  use safe::*;

  fn value<T: Send + Sync + Clone + PartialEq + Eq + std::hash::Hash + std::fmt::Debug + 'static>() {}

  fn main() {
      value::<muro__slice>();
      value::<muro__str>();

      // bytesCat and strCat, empty on both sides.
      let ab = cat(muro__slice_static(b"a"), muro__slice_of(b"b"));
      assert_eq!(ab.as_bytes(), b"ab");
      assert!(cat(muro__slice_static(b""), muro__slice_of(b"")).is_empty());
      assert_eq!(cat(muro__slice_static(b""), ab.clone()), ab);
      assert_eq!(scat(muro__str_static("h\u{e9}"), muro__str_of("llo")).as_str(), "h\u{e9}llo");
      assert!(scat(muro__str_static(""), muro__str_of("")).is_empty());

      // Sub-slices are views of the same buffer; out of range is empty.
      let hello = muro__slice_of(b"hello");
      assert_eq!(sub(hello.clone(), 1, 3).as_bytes(), b"ell");
      assert_eq!(sub(hello.clone(), 1, 3).as_bytes().as_ptr(), hello.as_bytes()[1..].as_ptr());
      assert_eq!(sub(sub(hello.clone(), 1, 3), 1, 1).as_bytes(), b"l");
      assert!(sub(hello.clone(), 5, 0).is_empty());
      assert!(sub(hello.clone(), 6, 0).is_empty());
      assert!(sub(hello.clone(), 1, u64::MAX).is_empty());
      assert!(sub(hello.clone(), u64::MAX, 1).is_empty());
      assert_eq!(blen(sub(hello.clone(), 2, 3)), 3);

      // strLen counts scalars.
      assert_eq!(muro__to_u64(&slen(muro__str_of("e\u{301}"))), 2);
      assert_eq!(muro__to_u64(&slen(muro__str_static("\u{1F44B}"))), 1);
      assert_eq!(muro__to_u64(&slen(muro__str_of("a\u{0}b"))), 3);
      assert_eq!(muro__to_u64(&slen(nostr())), 0);

      // strBytes is the UTF-8 encoding and shares the string's buffer.
      assert_eq!(sbytes(muro__str_of("\u{e9}")).as_bytes(), &[0xC3, 0xA9]);
      let st = muro__str_static("hi");
      assert_eq!(sbytes(st.clone()).as_bytes().as_ptr(), st.as_bytes().as_ptr());
      let sh = muro__str_of("hey");
      assert_eq!(sbytes(sh.clone()).as_bytes().as_ptr(), sh.as_bytes().as_ptr());

      // Equality is by content, whatever the buffer.
      assert!(seq(muro__str_static("ab"), muro__str_of("ab")));
      assert!(!seq(muro__str_static("ab"), muro__str_of("abc")));
      assert!(beq(muro__slice_static(b"xy"), sub(muro__slice_of(b"axyb"), 1, 2)));
      assert_eq!(muro__slice_static(b"xy"), muro__slice_of(b"xy"));
      assert_ne!(muro__slice_static(b"xy"), muro__slice_of(b"yx"));
      assert_eq!(muro__str_static("x"), muro__str_of("x"));

      assert_eq!(get(hello.clone(), 4), Some(b'o'));
      assert_eq!(get(hello.clone(), 5), None);
      assert_eq!(get(hello.clone(), u64::MAX), None);
      assert_eq!(until(muro__slice_of(b"GET /x"), 32).as_bytes(), b"GET");
      assert_eq!(until(muro__slice_of(b"GET"), 32).as_bytes(), b"GET");
      assert_eq!(after(muro__slice_of(b"GET /x"), 32).as_bytes(), b"/x");
      assert!(after(muro__slice_of(b"GET"), 32).is_empty());
      assert_eq!(sum(muro__slice_of(&[1, 2, 3])), 6);
      assert_eq!(sum(nobytes()), 0);

      assert_eq!(lit().as_str(), "h\u{e9}llo \"q\" \\ \n\u{1F44B}");
      assert_eq!(blit().as_bytes(), b"\xFF\x00a");
      assert!(nobytes().is_empty());
      assert_eq!(nostr().as_str(), "");

      assert_eq!(format!("{:?}", muro__str_static("a\"b")), "\"a\\\"b\"");
      assert_eq!(format!("{}", muro__str_of("hi")), "hi");
      assert_eq!(format!("{:?}", muro__slice_static(b"ab")), "[97, 98]");
      assert_eq!(format!("{:?}", sub(hello.clone(), 1, 2)), "[101, 108]");

      // A shared buffer is released when the last view drops.
      let arc: std::sync::Arc<[u8]> = std::sync::Arc::from(&b"shared buffer"[..]);
      {
          let s = muro__slice_shared(arc.clone());
          let v = sub(s.clone(), 1, 4);
          let w = until(v.clone(), b'r');
          assert!(std::sync::Arc::strong_count(&arc) >= 4);
          let c = cat(w, s);
          assert_eq!(c.as_bytes(), b"hashared buffer");
          drop(v);
      }
      assert_eq!(std::sync::Arc::strong_count(&arc), 1);

      // Values cross threads.
      let moved = muro__str_of("thread");
      let view = muro__slice_of(b"view");
      let h = std::thread::spawn(move || moved.len() + view.len());
      assert_eq!(h.join().unwrap(), 10);

      // bytesCat and strCat free what they allocate.
      let before = LIVE.load(Ordering::SeqCst);
      for _ in 0..10000 {
          let x = cat(muro__slice_of(b"abc"), muro__slice_of(b"def"));
          let y = scat(muro__str_of("abc"), muro__str_of("def"));
          let z = sub(x.clone(), 1, 2);
          assert_eq!(x.len() + y.len() + z.len(), 14);
      }
      assert_eq!(LIVE.load(Ordering::SeqCst), before);

      println!("OK");
  }
  """

  for stem <- ~w(bytes string unboxed fnv_slice bytes-uncons) do
    @stem stem
    test "#{stem}.rs has no unsafe, no raw pointer, and no leak" do
      dir = tmp_dir()
      File.cp!("examples/#{@stem}.muro", Path.join(dir, "#{@stem}.muro"))
      assert {:ok, [rs]} = Muro.emit_rust(Path.join(dir, "#{@stem}.muro"))
      source = File.read!(rs)
      assert_safe(source)

      if @rustc do
        assert rustc_lib!(dir, Path.basename(rs)) == :ok
      end
    end
  end

  test "the runtime is a shared or static buffer with an offset and a length" do
    dir = tmp_dir()
    path = Path.join(dir, "safe.muro")
    File.write!(path, @book)
    assert {:ok, [rs]} = Muro.emit_rust(path)
    source = File.read!(rs)
    assert_safe(source)

    assert source =~
             "pub struct muro__slice {\n    buf: muro__bytes_buf,\n    off: usize,\n    n: usize,\n}"

    assert source =~ "Shared(::std::sync::Arc<[u8]>)"
    assert source =~ "Static(&'static [u8])"
    assert source =~ "pub struct muro__str {\n    buf: muro__str_buf,\n}"
    assert source =~ "Shared(::std::sync::Arc<str>)"
    assert source =~ "pub fn muro__slice_of(b: &[u8]) -> muro__slice"
    assert source =~ "pub fn muro__slice_static(b: &'static [u8]) -> muro__slice"
    assert source =~ "pub fn muro__slice_shared(b: ::std::sync::Arc<[u8]>) -> muro__slice"
    assert source =~ "pub fn muro__str_of(s: &str) -> muro__str"
    assert source =~ "pub fn muro__str_static(s: &'static str) -> muro__str"
    assert source =~ "a.n.checked_add(b.n)"
    assert source =~ "a.len().checked_add(b.len())"
    assert source =~ ~S|muro__str_static("h\u{E9}llo \u{22}q\u{22} \u{5C} \u{A}\u{1F44B}")|
    assert source =~ "muro__slice_pop(&mut "
  end

  @tag skip: @rustc_skip
  test "rustc runs the safe runtime: views, cat, UTF-8, equality, Debug, drop" do
    dir = tmp_dir()
    path = Path.join(dir, "safe.muro")
    File.write!(path, @book)
    assert {:ok, [_]} = Muro.emit_rust(path)
    assert rustc_lib!(dir, "safe.rs") == :ok
    File.write!(Path.join(dir, "main.rs"), @host)

    {out, status} =
      System.cmd(@rustc, ["--edition", "2021", "-D", "warnings", "main.rs", "-o", "main"],
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
    {ran, code} = System.cmd(Path.join(dir, "main"), [], stderr_to_stdout: true)
    assert code == 0, ran
    assert ran == "OK\n"
  end

  @tag skip: @rustc_skip
  test "rustc --test runs the evidence of a slice and string book" do
    dir = tmp_dir()
    path = Path.join(dir, "safe.muro")
    File.write!(path, @book)

    assert {:ok, %{source: source, tests: 5}} =
             Muro.emit_rust_test(path, root: dir, book: "safe.muro")

    assert source =~ "muro__slice_static(&[104, 101, 108, 108, 111])"
    assert source =~ ~S|muro__str_static("h\u{E9}llo")|
    refute source =~ "unsafe"
    File.write!(Path.join(dir, "safe_test.rs"), source)
    assert {:ok, [_]} = Muro.emit_rust(path)

    {out, status} =
      System.cmd(
        @rustc,
        [
          "--edition",
          "2021",
          "-D",
          "warnings",
          "-F",
          "unsafe_code",
          "--test",
          "safe_test.rs",
          "-o",
          "suite"
        ],
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
    {ran, code} = System.cmd(Path.join(dir, "suite"), [], stderr_to_stdout: true)
    assert code == 0, ran
    assert ran =~ "5 passed"
  end

  test "str_literal escapes every scalar Rust would read differently" do
    assert Muro.Emit.Rust.str_literal("") == ~S|""|
    assert Muro.Emit.Rust.str_literal("ab") == ~S|"ab"|
    assert Muro.Emit.Rust.str_literal(~S|a"b\c|) == ~S|"a\u{22}b\u{5C}c"|
    assert Muro.Emit.Rust.str_literal("a\0\n\x7F") == ~S|"a\u{0}\u{A}\u{7F}"|
    assert Muro.Emit.Rust.str_literal("é👋") == ~S|"\u{E9}\u{1F44B}"|
  end

  test "an unboxed value with a Slice is Clone, and one of words stays Copy" do
    dir = tmp_dir()
    path = Path.join(dir, "u.muro")

    File.write!(path, ~S"""
    unboxed data View : Type where
      view : Π (+ n : U64) → Π (+ s : Slice) → View

    unboxed data Pt : Type where
      pt : Π (+ x : U64) → Π (+ y : U64) → Pt

    def mk : run Π (+ s : Slice) → View :=
      λ (+ s : Slice) → view (sliceLen s) s

    def origin : run Pt := pt (toU64 0) (toU64 0)
    """)

    assert {:ok, [rs]} = Muro.emit_rust(path)
    source = File.read!(rs)
    assert_safe(source)

    assert source =~
             "#[derive(::std::clone::Clone, ::std::cmp::PartialEq, ::std::fmt::Debug)]\npub enum View"

    assert source =~
             "#[derive(::std::clone::Clone, ::std::marker::Copy, ::std::cmp::PartialEq, ::std::fmt::Debug)]\npub enum Pt"

    if @rustc do
      assert rustc_lib!(dir, Path.basename(rs)) == :ok
    end
  end

  defp assert_safe(source) do
    refute source =~ "unsafe"
    refute source =~ "*const"
    refute source =~ "from_raw_parts"
    refute source =~ "mem::forget"
    refute source =~ "#[repr(C)]"
  end

  defp rustc_lib!(dir, src) do
    {out, status} =
      System.cmd(
        @rustc,
        ["--edition", "2021", "--crate-type", "lib", "-D", "warnings", "-F", "unsafe_code", src],
        cd: dir,
        stderr_to_stdout: true
      )

    cond do
      status != 0 -> {status, out}
      out =~ "warning:" -> {:warning, out}
      true -> :ok
    end
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_rust_safe_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
