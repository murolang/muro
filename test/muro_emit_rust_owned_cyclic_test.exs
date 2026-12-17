defmodule Muro.EmitRustOwnedCyclicTest do
  use ExUnit.Case, async: true

  # Unshared recursive data uses `Option<Box<muro__node_T>>` (collapsing a
  # unique fieldless constructor to `None`), walks Drop/Clone/PartialEq/Debug
  # iteratively, and reuses consumed `Box` allocations in place. Shared
  # recursive data keeps `Arc`.

  @rustc (
           path =
             System.find_executable("rustc") ||
               Path.join(System.user_home!(), ".cargo/bin/rustc")

           if is_binary(path) and File.regular?(path), do: path, else: nil
         )

  @rustc_skip if(@rustc, do: false, else: "rustc is not available")

  @row_book ~S"""
  data Row : Type where
    nil : Row
    cons : U64 → Row → Row

  def revRow : run Π (xs : Row) → Π (acc : Row) → Row :=
    λ (xs : Row) → λ (acc : Row) →
      match xs motive (λ _ → Row)
        | nil => acc
        | cons x rest => revRow rest (cons x acc)

  def bumpRow : run Π (xs : Row) → Row :=
    λ (xs : Row) →
      match xs motive (λ _ → Row)
        | nil => nil
        | cons x rest => cons (addi x (toU64 1)) (bumpRow rest)

  def stepPair : run Π (xs : Row) → (Row × U64) :=
    λ (xs : Row) →
      match xs motive (λ _ → (Row × U64))
        | nil => (nil, toU64 0)
        | cons x rest =>
            let (r, acc) = stepPair rest in
            (cons (addi x (toU64 1)) r, addi acc (toU64 1))

  def foldRow : run Π (+ s : Slice) → Π (init : Row) → Row :=
    λ (+ s : Slice) → λ (init : Row) →
      sliceFold Row init
        (λ (b : U8) → λ (_rest : Slice) → λ (acc : Row) →
          revRow (bumpRow acc) nil)
        s

  def dropEven : run Π (flag : WBool) → Π (xs : Row) → Row :=
    λ (flag : WBool) → λ (xs : Row) →
      match xs motive (λ _ → Row)
        | nil => nil
        | cons x rest =>
            match flag motive (λ _ → Row)
              | wtrue => dropEven wfalse rest
              | wfalse => cons x (dropEven wtrue rest)

  def swapTwo : run Π (xs : Row) → Row :=
    λ (xs : Row) →
      match xs motive (λ _ → Row)
        | nil => nil
        | cons x rest =>
            match rest motive (λ _ → Row)
              | nil => cons x nil
              | cons y more => cons y (cons x (swapTwo more))

  def sumRow : run Π (xs : Row) → Π (+ acc : U64) → U64 :=
    λ (xs : Row) → λ (+ acc : U64) →
      match xs motive (λ _ → U64)
        | nil => acc
        | cons x rest => sumRow rest (addi acc x)

  def bump-ok : evidence {bumpRow (cons (toU64 1) (cons (toU64 2) nil)) ≡ cons (toU64 2) (cons (toU64 3) nil) : Row} :=
    refl

  def rev-ok : evidence {revRow (cons (toU64 1) (cons (toU64 2) nil)) nil ≡ cons (toU64 2) (cons (toU64 1) nil) : Row} :=
    refl
  """

  @shared_book ~S"""
  data SharedTree : Type where
    sleaf : SharedTree
    snode : SharedTree → SharedTree → SharedTree

  data OwnedTree : Type where
    oleaf : OwnedTree
    onode : OwnedTree → OwnedTree → OwnedTree

  data PolyRow : Type where
    pnil : PolyRow
    pcons : U64 → PolyRow → PolyRow

  data LocalRow : Type where
    lnil : LocalRow
    lcons : U64 → LocalRow → LocalRow

  data CapRow : Type where
    cnil : CapRow
    ccons : U64 → CapRow → CapRow

  def dupTree : run Π (+ t : SharedTree) → SharedTree :=
    λ (+ t : SharedTree) → snode t t

  def dag : run Π (n : Nat) → SharedTree :=
    λ (n : Nat) →
      match n motive (λ _ → SharedTree)
        | 0 => sleaf
        | suc k => dupTree (dag k)

  def treeDepth : run Π (t : SharedTree) → Nat :=
    λ (t : SharedTree) →
      match t motive (λ _ → Nat)
        | sleaf => 0
        | snode l _ => suc (treeDepth l)

  def flipOwned : run Π (t : OwnedTree) → OwnedTree :=
    λ (t : OwnedTree) →
      match t motive (λ _ → OwnedTree)
        | oleaf => oleaf
        | onode l r => onode (flipOwned r) (flipOwned l)

  data BoxA (A : Type) : Type where
    boxA : A → BoxA A

  def unboxA : run Π (-A : Type) → Π (b : BoxA A) → A :=
    λ (-A : Type) → λ (b : BoxA A) →
      match b motive (λ _ → A)
        | boxA x => x

  def dupBox : run Π (+ b : BoxA PolyRow) → (BoxA PolyRow × BoxA PolyRow) :=
    λ (+ b : BoxA PolyRow) → (b, b)

  def sharePoly : run Π (r : PolyRow) → (PolyRow × PolyRow) :=
    λ (r : PolyRow) →
      let (x, y) = dupBox (boxA r) in
      (unboxA PolyRow x, unboxA PolyRow y)

  def revLocal : run Π (xs : LocalRow) → Π (acc : LocalRow) → LocalRow :=
    λ (xs : LocalRow) → λ (acc : LocalRow) →
      match xs motive (λ _ → LocalRow)
        | lnil => acc
        | lcons x rest => revLocal rest (lcons x acc)

  def lenCap : run Π (xs : CapRow) → U64 :=
    λ (xs : CapRow) →
      match xs motive (λ _ → U64)
        | cnil => toU64 0
        | ccons _ rest => addi (toU64 1) (lenCap rest)

  def sumWithCap : run Π (+ s : Slice) → Π (+ r : CapRow) → U64 :=
    λ (+ s : Slice) → λ (+ r : CapRow) →
      sliceFold U64 (toU64 0)
        (λ (_b : U8) → λ (_rest : Slice) → λ (acc : U64) → addi acc (lenCap r))
        s
  """

  @shapes_book ~S"""
  data TwoNil : Type where
    ta : TwoNil
    tb : TwoNil
    tc : TwoNil → TwoNil

  def flipTwo : run Π (x : TwoNil) → TwoNil :=
    λ (x : TwoNil) →
      match x motive (λ _ → TwoNil)
        | ta => tb
        | tb => ta
        | tc y => tc (flipTwo y)

  data MutA : Type where
    ma0 : MutA
    ma1 : MutB → MutA
    ma2 : (MutA × U64) → MutA

  data MutB : Type where
    mb0 : MutB
    mb1 : MutA → MutB

  def unwrapA : run Π (a : MutA) → U64 :=
    λ (a : MutA) →
      match a motive (λ _ → U64)
        | ma0 => toU64 0
        | ma1 b =>
            (match b motive (λ _ → U64)
              | mb0 => toU64 1
              | mb1 _ => toU64 2)
        | ma2 p =>
            let (_inner, n) = p in n

  data ShA : Type where
    sa0 : ShA
    sa1 : ShB → ShA

  data ShB : Type where
    sb0 : ShB
    sb1 : ShA → ShB

  def dupShB : run Π (+ b : ShB) → (ShB × ShB) :=
    λ (+ b : ShB) → (b, b)
  """

  test "unshared recursive Row uses Option<Box>, collapses nil, and reuses boxes in place" do
    {_dir, rs, source} = emit_book("row.muro", @row_book)
    assert Path.basename(rs) == "row.rs"
    refute source =~ "unsafe"
    refute source =~ "::std::rc::Rc"
    assert source =~ "pub struct Row(::std::option::Option<::std::boxed::Box<muro__node_Row>>);"
    assert source =~ "pub fn nil() -> Row {\n    Row(::std::option::Option::None)\n}"
    assert source =~ "enum muro__node_Row {\n    cons(u64, Row),\n    muro__hole,\n}"
    assert source =~ "fn muro__take_Row("
    assert source =~ "impl ::std::clone::Clone for Row"
    assert source =~ "impl ::std::ops::Drop for Row"
    assert source =~ "impl ::std::cmp::PartialEq for Row"
    assert source =~ "impl ::std::fmt::Debug for Row"
    assert source =~ "::std::mem::replace(&mut *muro__box, muro__node_Row::muro__hole)"
    refute source =~ "Arc<muro__node_Row>"
    refute source =~ "muro__p.0.clone()"
  end

  test "shared recursive types stay Arc while unshared siblings in the same book use Box" do
    {_dir, _rs, source} = emit_book("shared.muro", @shared_book)
    refute source =~ "unsafe"
    assert source =~ "pub struct SharedTree(::std::sync::Arc<muro__node_SharedTree>);"
    assert source =~ "pub struct PolyRow(::std::sync::Arc<muro__node_PolyRow>);"
    assert source =~ "pub struct CapRow(::std::sync::Arc<muro__node_CapRow>);"

    assert source =~
             "pub struct OwnedTree(::std::option::Option<::std::boxed::Box<muro__node_OwnedTree>>);"

    assert source =~
             "pub struct LocalRow(::std::option::Option<::std::boxed::Box<muro__node_LocalRow>>);"
  end

  test "two fieldless ctors, mutual Pair recursion, and partially shared mutual SCCs emit cleanly" do
    {_dir, _rs, source} = emit_book("shapes.muro", @shapes_book)
    refute source =~ "unsafe"

    assert source =~
             "pub struct TwoNil(::std::option::Option<::std::boxed::Box<muro__node_TwoNil>>);"

    assert source =~
             "enum muro__node_TwoNil {\n    ta,\n    tb,\n    tc(TwoNil),\n    muro__hole,\n}"

    assert source =~
             "pub struct MutA(::std::option::Option<::std::boxed::Box<muro__node_MutA>>);"

    assert source =~
             "pub struct MutB(::std::option::Option<::std::boxed::Box<muro__node_MutB>>);"

    # Cloning ShB keeps the whole mutual SCC (ShA and ShB) on Arc.
    assert source =~ "pub struct ShA(::std::sync::Arc<muro__node_ShA>);"
    assert source =~ "pub struct ShB(::std::sync::Arc<muro__node_ShB>);"
  end

  @tag skip: @rustc_skip
  test "rustc: zero allocations for nil and in-place reuse, zero leaks, stack-safe deep clone" do
    {dir, _rs, _source} = emit_book("row.muro", @row_book)
    assert rustc_lib!(dir, "row.rs") == :ok

    File.write!(Path.join(dir, "main.rs"), ~S"""
    use std::alloc::{GlobalAlloc, Layout, System};
    use std::sync::atomic::{AtomicIsize, AtomicUsize, Ordering};

    static ALLOCS: AtomicUsize = AtomicUsize::new(0);
    static LIVE: AtomicIsize = AtomicIsize::new(0);

    struct Counting;

    unsafe impl GlobalAlloc for Counting {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            ALLOCS.fetch_add(1, Ordering::SeqCst);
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

    #[path = "row.rs"]
    mod row;

    use row::*;

    fn assert_traits<T: Send + Sync + Clone + PartialEq + std::fmt::Debug + 'static>() {}

    fn build(n: u64) -> Row {
        let mut r = nil();
        let mut i = n;
        while i > 0 {
            i -= 1;
            r = cons(i, r);
        }
        r
    }

    fn main() {
        assert_traits::<Row>();

        let live0 = LIVE.load(Ordering::SeqCst);
        {
            // nil allocates nothing.
            let a0 = ALLOCS.load(Ordering::SeqCst);
            let e = nil();
            assert_eq!(ALLOCS.load(Ordering::SeqCst), a0);
            assert_eq!(e, nil());
            assert_eq!(format!("{:?}", e), "Row(1: Row::nil)");
            drop(e);

            // Build 500 elements: exactly 500 Box allocations.
            let a1 = ALLOCS.load(Ordering::SeqCst);
            let r = build(500);
            assert_eq!(ALLOCS.load(Ordering::SeqCst) - a1, 500);

            // revRow reuses every Box in place: 0 allocations!
            let a2 = ALLOCS.load(Ordering::SeqCst);
            let r = revRow(r, nil());
            assert_eq!(ALLOCS.load(Ordering::SeqCst), a2);

            // bumpRow (direct recursion) reuses every Box in place: 0 allocations!
            let a3 = ALLOCS.load(Ordering::SeqCst);
            let r = bumpRow(r);
            assert_eq!(ALLOCS.load(Ordering::SeqCst), a3);

            // foldRow (sliceFold with Row accumulator) reuses every Box across 8 iterations: 0 allocations!
            let s = muro__slice_static(b"12345678");
            let a4 = ALLOCS.load(Ordering::SeqCst);
            let r = foldRow(s, r);
            assert_eq!(ALLOCS.load(Ordering::SeqCst), a4);

            // Each of 500 elements (0..499) was bumped 1 + 8 = 9 times.
            // sum = sum(0..499) + 500 * 9 = 124750 + 4500 = 129250.
            assert_eq!(sumRow(r, 0), 129_250);

            // dropEven frees dropped boxes and reuses kept ones without leaking.
            let r2 = build(200);
            let a5 = ALLOCS.load(Ordering::SeqCst);
            let kept = dropEven(true, r2);
            assert_eq!(ALLOCS.load(Ordering::SeqCst), a5);
            // Kept odd elements: 1, 3, ..., 199 -> sum = 100 * 100 = 10000.
            assert_eq!(sumRow(kept, 0), 10_000);

            // swapTwo (nested match on Row) reuses both boxes in place: 0 allocations!
            let r3 = build(200);
            let a6 = ALLOCS.load(Ordering::SeqCst);
            let swapped = swapTwo(r3);
            assert_eq!(ALLOCS.load(Ordering::SeqCst), a6);
            assert_eq!(swapped, swapTwo(build(200)));
            let back = swapTwo(swapped);
            assert_eq!(back, build(200));

            // Pair round-trip via stepPair moves out of Pair without cloning Row.
            let p = stepPair(build(10));
            let expected = muro__pair(bumpRow(build(10)), 10u64);
            assert_eq!(p, expected);
        }
        assert_eq!(LIVE.load(Ordering::SeqCst), live0);

        // Stack-safe iterative Clone, PartialEq, Debug, and Drop at depth 100,000 on 256 KB stack.
        let handle = std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                let a = build(100_000);
                let b = a.clone();
                assert_eq!(a, b);
                let shown = format!("{:?}", a);
                assert!(shown.starts_with("Row(100001:"), "{shown}");
                assert!(shown.ends_with("...)"), "{shown}");
                let c = cons(999, build(99_999));
                assert_ne!(a, c);
                drop(a);
                drop(b);
                drop(c);
            })
            .unwrap();
        handle.join().unwrap();

        println!("OK");
    }
    """)

    assert run_main!(dir) == "OK\n"
  end

  @tag skip: @rustc_skip
  test "rustc: shared DAG stays O(n) via Arc while owned tree reuses boxes" do
    {dir, _rs, _source} = emit_book("shared.muro", @shared_book)
    assert rustc_lib!(dir, "shared.rs") == :ok

    File.write!(Path.join(dir, "main.rs"), ~S"""
    use std::alloc::{GlobalAlloc, Layout, System};
    use std::sync::atomic::{AtomicIsize, AtomicUsize, Ordering};

    static ALLOCS: AtomicUsize = AtomicUsize::new(0);
    static LIVE: AtomicIsize = AtomicIsize::new(0);

    struct Counting;

    unsafe impl GlobalAlloc for Counting {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            ALLOCS.fetch_add(1, Ordering::SeqCst);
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

    #[path = "shared.rs"]
    mod shared;

    use shared::*;

    fn main() {
        let live0 = LIVE.load(Ordering::SeqCst);
        {
            // SharedTree DAG of depth 26 has 2^26 leaves if unshared, but only 27 Arc nodes!
            let a0 = ALLOCS.load(Ordering::SeqCst);
            let d = dag(muro__from_u64(26));
            let used = ALLOCS.load(Ordering::SeqCst) - a0;
            assert!(used < 200, "expected O(n) Arc nodes, got {used}");
            assert_eq!(muro__to_u64(&treeDepth(d)), 26);

            // Small shared trees compare equal regardless of sharing.
            let d3 = dag(muro__from_u64(3));
            let s1 = dupTree(sleaf());
            let s2 = dupTree(s1.clone());
            let s3 = snode(s2.clone(), s2);
            assert_eq!(d3, s3);

            // OwnedTree flipOwned reuses every node box in place: 0 allocations.
            let t = onode(onode(oleaf(), oleaf()), oleaf());
            let a1 = ALLOCS.load(Ordering::SeqCst);
            let tf = flipOwned(t);
            assert_eq!(ALLOCS.load(Ordering::SeqCst), a1);
            assert_eq!(tf, onode(oleaf(), onode(oleaf(), oleaf())));
            assert_eq!(tf, tf.clone());

            // PolyRow stays Arc and duplicates cleanly through polymorphic BoxA/dupBox.
            let pr = pcons(7, pcons(9, pnil()));
            let pair = sharePoly(pr.clone());
            assert_eq!(pair, muro__pair(pr.clone(), pr));

            // LocalRow in the same book still uses Box and reuses in revLocal.
            let lr = lcons(1, lcons(2, lcons(3, lnil())));
            let a2 = ALLOCS.load(Ordering::SeqCst);
            let rev = revLocal(lr, lnil());
            assert_eq!(ALLOCS.load(Ordering::SeqCst), a2);
            assert_eq!(rev, lcons(3, lcons(2, lcons(1, lnil()))));

            // CapRow captured by sliceFold stays Arc and runs on every byte.
            let cr = ccons(1, ccons(2, ccons(3, cnil())));
            assert_eq!(sumWithCap(muro__slice_static(b"abcd"), cr), 12);
        }
        assert_eq!(LIVE.load(Ordering::SeqCst), live0);
        println!("OK");
    }
    """)

    assert run_main!(dir) == "OK\n"
  end

  @tag skip: @rustc_skip
  test "rustc: two fieldless ctors, mutual Pair recursion, and shared runtime module" do
    {dir, _rs, _source} = emit_book("shapes.muro", @shapes_book)
    assert rustc_lib!(dir, "shapes.rs") == :ok

    File.write!(Path.join(dir, "main.rs"), ~S"""
    use std::alloc::{GlobalAlloc, Layout, System};
    use std::sync::atomic::{AtomicIsize, AtomicUsize, Ordering};

    static ALLOCS: AtomicUsize = AtomicUsize::new(0);
    static LIVE: AtomicIsize = AtomicIsize::new(0);

    struct Counting;

    unsafe impl GlobalAlloc for Counting {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            ALLOCS.fetch_add(1, Ordering::SeqCst);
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

    #[path = "shapes.rs"]
    mod shapes;

    use shapes::*;

    fn main() {
        let live0 = LIVE.load(Ordering::SeqCst);
        {
            // TwoNil flipTwo reuses every node box, including leaf ta <-> tb.
            let v = tc(tc(ta()));
            let a0 = ALLOCS.load(Ordering::SeqCst);
            let f = flipTwo(v);
            assert_eq!(ALLOCS.load(Ordering::SeqCst), a0);
            assert_eq!(f, tc(tc(tb())));
            assert_eq!(f, f.clone());
            assert_eq!(format!("{:?}", f), "TwoNil(3: TwoNil::tc(TwoNil::tc(TwoNil::tb)))");

            // Mutual recursion with Pair-nested child at depth 20,000 on 256 KB stack.
            assert_eq!(unwrapA(ma0()), 0);
            assert_eq!(unwrapA(ma1(mb0())), 1);
            assert_eq!(unwrapA(ma1(mb1(ma0()))), 2);
            assert_eq!(unwrapA(ma2(muro__pair(ma0(), 42u64))), 42);

            std::thread::Builder::new()
                .stack_size(256 * 1024)
                .spawn(|| {
                    let mut a = ma0();
                    for i in 0..10_000u64 {
                        if i % 3 == 0 {
                            a = ma2(muro__pair(a, i));
                        } else {
                            a = ma1(mb1(a));
                        }
                    }
                    let b = a.clone();
                    assert_eq!(a, b);
                    let shown = format!("{:?}", a);
                    assert!(shown.starts_with("MutA("), "{shown}");
                    assert!(shown.ends_with("...)"), "{shown}");
                    drop(a);
                    drop(b);
                })
                .unwrap()
                .join()
                .unwrap();
        }
        assert_eq!(LIVE.load(Ordering::SeqCst), live0);
        println!("OK");
    }
    """)

    assert run_main!(dir) == "OK\n"

    # Shared runtime mode compiles cleanly with -D warnings -F unsafe_code.
    rt_dir = tmp_dir()
    path = Path.join(rt_dir, "row.muro")
    File.write!(path, @row_book)
    assert {:ok, [_rs, _rt]} = Muro.emit_rust(path, runtime: "crate::muro_rt", emit_runtime: true)

    File.write!(Path.join(rt_dir, "lib.rs"), """
    #![forbid(unsafe_code)]
    pub mod muro_rt;
    pub mod row;
    """)

    assert rustc_lib!(rt_dir, "lib.rs") == :ok
  end

  @tag skip: @rustc_skip
  test "rust-test runs closed equations on Box-backed recursive data" do
    {dir, _rs, _source} = emit_book("row.muro", @row_book)
    path = Path.join(dir, "row.muro")

    assert {:ok, %{source: suite, tests: 2, skips: []}} =
             Muro.emit_rust_test(path, root: dir, book: "row.muro")

    File.write!(Path.join(dir, "row_test.rs"), suite)

    {out, status} =
      System.cmd(
        @rustc,
        ~w(--edition 2021 -D warnings -F unsafe_code --test row_test.rs -o suite),
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
    {ran, code} = System.cmd(Path.join(dir, "suite"), [], stderr_to_stdout: true)
    assert code == 0, ran
    assert ran =~ "2 passed"
    assert ran =~ "0 ignored"
  end

  defp emit_book(filename, content) do
    dir = tmp_dir()
    path = Path.join(dir, filename)
    File.write!(path, content)
    assert {:ok, [rs]} = Muro.emit_rust(path)
    {dir, rs, File.read!(rs)}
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

  defp run_main!(dir) do
    {out, status} =
      System.cmd(@rustc, ~w(--edition 2021 -D warnings main.rs -o main),
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
    {ran, code} = System.cmd(Path.join(dir, "main"), [], stderr_to_stdout: true)
    assert code == 0, ran
    ran
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_rust_owned_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
