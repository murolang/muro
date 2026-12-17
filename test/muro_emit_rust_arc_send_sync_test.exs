defmodule Muro.EmitRustArcSendSyncTest do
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
  unboxed data W : Type where
    w : Π (+ n : U64) → W

  unboxed data V : Type where
    v : Π (+ n : U64) → Π (+ s : Slice) → V

  data Holder : Type where
    holder : Π (+ o : Opt W) → Holder

  def both : run Π (+ n : U64) → (W × U64) :=
    λ (+ n : U64) → (w n, n)

  def unW : run Π (+ x : W) → U64 :=
    λ (+ x : W) → match x motive (λ _ → U64) | w n => n

  def sumBoth : run Π (+ p : W × U64) → U64 :=
    λ (+ p : W × U64) → let (a, b) = p in addi (unW a) b

  def some : run Π (+ n : U64) → Opt W :=
    λ (+ n : U64) → wsome (w n)

  def none : run Opt W := wnone

  def get : run Π (+ o : Opt W) → U64 :=
    λ (+ o : Opt W) →
      match o motive (λ _ → U64)
        | wsome x => unW x
        | wnone => toU64 0

  def vpair : run Π (+ s : Slice) → (V × V) :=
    λ (+ s : Slice) → (v (sliceLen s) s, v (toU64 0) s)

  def vopt : run Π (+ s : Slice) → Opt V :=
    λ (+ s : Slice) → wsome (v (sliceLen s) s)

  def hold : run Π (+ n : U64) → Holder :=
    λ (+ n : U64) → holder (wsome (w n))

  def seed : run W := w (toU64 0)

  def ticks : run Stream W :=
    unfold seed (λ (+ s : W) → (s, s))

  def both-ok : evidence {sumBoth (both (toU64 3)) ≡ toU64 6 : U64} := refl

  def get-ok : evidence {get (some (toU64 5)) ≡ toU64 5 : U64} := refl

  data L : Type where
    nil : L
    cons : Π (+ h : U64) → Π (+ t : L) → L

  def len : run Π (l : L) → Nat :=
    λ (l : L) →
      match l motive (λ _ → Nat)
        | nil => 0
        | cons _ t => suc(len t)

  def two : run L := cons (toU64 1) (cons (toU64 2) nil)

  def cat : run Π (+ a : String) → Π (+ b : String) → String :=
    λ (+ a : String) → λ (+ b : String) → strCat a b

  def sub : run Π (+ s : Slice) → Π (off : U64) → Π (n : U64) → Slice :=
    λ (+ s : Slice) → λ (off : U64) → λ (n : U64) → slice s off n

  def len-ok : evidence {len two ≡ suc(suc(0)) : Nat} := refl
  """

  @host ~S"""
  #[path = "lift.rs"]
  mod lift;

  use lift::*;
  use std::thread;

  fn assert_send_sync<T: Send + Sync + 'static>() {}
  fn assert_copy<T: Copy>() {}
  fn assert_clone<T: Clone>() {}

  fn main() {
      assert_send_sync::<muro__Nat>();
      assert_send_sync::<muro__Erased>();
      assert_send_sync::<muro__Pair>();
      assert_send_sync::<muro__Stream>();
      assert_send_sync::<muro__slice>();
      assert_send_sync::<muro__str>();
      assert_send_sync::<W>();
      assert_send_sync::<V>();
      assert_send_sync::<Holder>();
      assert_send_sync::<L>();
      assert_send_sync::<Option<W>>();
      assert_send_sync::<Option<V>>();
      assert_copy::<W>();
      assert_copy::<Option<W>>();
      assert_clone::<V>();
      assert_clone::<Option<V>>();

      let p = both(3);
      let n = thread::spawn(move || sumBoth(p)).join().unwrap();
      assert_eq!(n, 6);

      let o = some(5);
      let (a, b) = thread::spawn(move || (get(o), get(none()))).join().unwrap();
      assert_eq!((a, b), (5, 0));
      assert_eq!(some(5), Some(w(5)));

      let s = muro__slice_of(b"hello");
      let vp = vpair(s.clone());
      let vo = vopt(s.clone());
      let shown = thread::spawn(move || format!("{:?} {:?}", vp, vo)).join().unwrap();
      assert!(shown.contains("hello") || shown.contains("104"), "{}", shown);

      let h = hold(9);
      let h2 = h.clone();
      assert!(thread::spawn(move || h2 == hold(9)).join().unwrap());
      assert_eq!(h, hold(9));

      let l = two();
      let shared = std::sync::Arc::new(l);
      let mut joins = Vec::new();
      for _ in 0..4 {
          let l = std::sync::Arc::clone(&shared);
          joins.push(thread::spawn(move || muro__to_u64(&len((*l).clone()))));
      }
      for j in joins {
          assert_eq!(j.join().unwrap(), 2);
      }

      let big = muro__from_u64(1_000_000);
      let big2 = big.clone();
      assert_eq!(thread::spawn(move || muro__to_u64(&big2)).join().unwrap(), 1_000_000);
      assert_eq!(thread::spawn(move || muro__to_u64(&big)).join().unwrap(), 1_000_000);

      let st = ticks();
      let st2 = thread::spawn(move || st.clone()).join().unwrap();
      drop(st2);

      let c = cat(muro__str_static("a"), muro__str_of("b"));
      let sl = sub(muro__slice_of(b"hello"), 1, 3);
      let (c, sl) = thread::spawn(move || (c, sl)).join().unwrap();
      assert_eq!(c.as_str(), "ab");
      assert_eq!(sl.as_bytes(), b"ell");

      println!("OK");
  }
  """

  test "the image uses Arc, not Rc, and unboxed Option and pairs are value types" do
    dir = tmp_dir()
    path = Path.join(dir, "lift.muro")
    File.write!(path, @book)
    assert {:ok, [rs]} = Muro.emit_rust(path)
    source = File.read!(rs)
    assert_safe(source)
    refute source =~ "::std::rc::Rc"
    assert source =~ "::std::sync::Arc"
    assert source =~ "Arc<dyn ::std::any::Any + ::std::marker::Send + ::std::marker::Sync>"

    assert source =~
             "Arc<dyn ::std::ops::Fn(muro__Erased) -> muro__Pair + ::std::marker::Send + ::std::marker::Sync>"

    assert source =~
             "#[derive(::std::clone::Clone, ::std::marker::Copy, ::std::cmp::PartialEq, ::std::fmt::Debug)]\npub enum W"

    assert source =~
             "#[derive(::std::clone::Clone, ::std::cmp::PartialEq, ::std::fmt::Debug)]\npub enum V"

    refute source =~ "marker::Copy, ::std::cmp::PartialEq, ::std::fmt::Debug)]\npub enum V"
    assert source =~ "pub fn some(n: u64) -> ::std::option::Option<W>"
    assert source =~ "pub fn both(n: u64) -> muro__Pair"
    assert source =~ "pub struct Holder(::std::sync::Arc<muro__node_Holder>)"
    assert source =~ "pub struct L(::std::option::Option<::std::boxed::Box<muro__node_L>>)"
  end

  @tag skip: @rustc_skip
  test "rustc accepts the image with no unsafe, and the types are Send + Sync across threads" do
    dir = tmp_dir()
    path = Path.join(dir, "lift.muro")
    File.write!(path, @book)
    assert {:ok, [_]} = Muro.emit_rust(path)
    assert rustc_lib!(dir, "lift.rs") == :ok
    File.write!(Path.join(dir, "main.rs"), @host)

    {out, status} =
      System.cmd(
        @rustc,
        ["--edition", "2021", "-D", "warnings", "-F", "unsafe_code", "main.rs", "-o", "main"],
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
    {ran, code} = System.cmd(Path.join(dir, "main"), [], stderr_to_stdout: true)
    assert code == 0, ran
    assert ran == "OK\n"
  end

  @tag skip: @rustc_skip
  test "rust-test runs unboxed Option and pair equations with no skips" do
    dir = tmp_dir()
    path = Path.join(dir, "lift.muro")
    File.write!(path, @book)

    assert {:ok, %{source: source, tests: 3, skips: []}} =
             Muro.emit_rust_test(path, root: dir, book: "lift.muro")

    refute source =~ "ignore"
    refute source =~ "unsafe"
    refute source =~ "::std::rc::Rc"
    File.write!(Path.join(dir, "lift_test.rs"), source)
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
          "lift_test.rs",
          "-o",
          "suite"
        ],
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
    {ran, code} = System.cmd(Path.join(dir, "suite"), [], stderr_to_stdout: true)
    assert code == 0, ran
    assert ran =~ "3 passed"
    assert ran =~ "0 ignored"
  end

  defp assert_safe(source) do
    refute source =~ "unsafe"
    refute source =~ "::std::rc::Rc"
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
    dir = Path.join(System.tmp_dir!(), "muro_rust_arc_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
