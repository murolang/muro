defmodule Muro.EmitRustSharedRuntimeTest do
  use ExUnit.Case, async: false

  # `mix muro.gen` reads muro.toml from the working directory, so the
  # gen test uses `File.cd!/2`. That changes the process directory.

  # Resolved when this file is compiled. A missing rustc skips the live
  # tests; the source checks still run.
  @rustc (
           path =
             System.find_executable("rustc") ||
               Path.join(System.user_home!(), ".cargo/bin/rustc")

           if is_binary(path) and File.regular?(path), do: path, else: nil
         )

  @rustc_skip if(@rustc, do: false, else: "rustc is not available")

  @colors """
  data Color : Type where
    red : Color
    green : Color
    blue : Color
  data Wrap : Type where
    wrap : Color → Wrap
  def start : run Color := red
  def next : run Π (c : Color) → Color :=
    λ (c : Color) →
      match c motive (λ _ → Color)
        | red => green
        | green => blue
        | blue => red
  def isred : run Π (c : Color) → WBool :=
    λ (c : Color) →
      match c motive (λ _ → WBool)
        | red => wtrue
        | green => wfalse
        | blue => wfalse
  def unwrap : run Π (w : Wrap) → Color :=
    λ (w : Wrap) →
      match w motive (λ _ → Color)
        | wrap c => c
  def twice : run Π (c : Color) → Color :=
    λ (c : Color) → next (next c)
  def next-ok : evidence {next red ≡ green : Color} := refl
  """

  @cat """
  def cat : run Π (+ a : Bytes) → Π (+ b : Bytes) → Bytes :=
    λ (+ a : Bytes) → λ (+ b : Bytes) → bytesCat a b

  def sub : run Π (+ s : Slice) → Π (off : U64) → Π (len : U64) → Slice :=
    λ (+ s : Slice) → λ (off : U64) → λ (len : U64) → slice s off len
  """

  @book_a """
  def mk : run Bytes := b"hello"

  def join : run Π (+ x : Bytes) → Π (+ y : Bytes) → Bytes :=
    λ (+ x : Bytes) → λ (+ y : Bytes) → bytesCat x y

  def seven : run Nat := 7
  """

  @book_b """
  def span : run Π (+ s : Slice) → U64 :=
    λ (+ s : Slice) → sliceLen s

  def head : run Π (+ s : Slice) → Opt U8 :=
    λ (+ s : Slice) → sliceGet s (toU64 0)

  def pred2 : run Π (n : Nat) → Nat :=
    λ (n : Nat) →
      match n motive (λ _ → Nat)
        | 0 => 0
        | suc m => m
  """

  describe "all-nullary data is a plain Copy enum" do
    test "the enum derives Copy, Eq, and Hash and allocates no Arc" do
      {_dir, path} = book("colors.muro", @colors)
      assert {:ok, [rs]} = Muro.emit_rust(path)
      source = File.read!(rs)

      assert source =~
               "#[derive(::std::clone::Clone, ::std::marker::Copy, ::std::cmp::PartialEq, ::std::cmp::Eq, ::std::hash::Hash, ::std::fmt::Debug)]\npub enum Color {"

      refute source =~ "muro__node_Color"
      refute source =~ "Arc<Color"
      assert source =~ "pub fn red() -> Color {\n    Color::red\n}"
      # A type with a live field is still boxed.
      assert source =~ "pub struct Wrap(::std::sync::Arc<muro__node_Wrap>);"
      refute source =~ "unsafe"
    end

    @tag skip: @rustc_skip
    test "rustc: Copy, Send, Sync, equality, match, and no warning" do
      {dir, path} = book("colors.muro", @colors)
      assert {:ok, [_rs]} = Muro.emit_rust(path)

      File.write!(Path.join(dir, "main.rs"), """
      #![forbid(unsafe_code)]
      mod colors;
      use colors::*;

      fn assert_copy<T: ::std::marker::Copy + ::std::marker::Send + ::std::marker::Sync + 'static>() {}
      fn assert_eq_hash<T: ::std::cmp::Eq + ::std::hash::Hash + ::std::fmt::Debug>() {}

      fn main() {
          assert_copy::<Color>();
          assert_eq_hash::<Color>();
          let c = start();
          let d = c;
          assert_eq!(c, d);
          assert_eq!(next(c), Color::green);
          assert_eq!(twice(c), Color::blue);
          assert_eq!(next(next(next(c))), c);
          assert!(isred(c));
          assert!(!isred(next(c)));
          assert_eq!(unwrap(wrap(Color::blue)), Color::blue);
          let mut seen = ::std::collections::HashSet::new();
          seen.insert(c);
          seen.insert(next(c));
          seen.insert(next(next(c)));
          seen.insert(c);
          assert_eq!(seen.len(), 3);
          println!("OK");
      }
      """)

      assert run_main(dir) == "OK\n"
    end
  end

  describe "muro__bytes_cat" do
    @tag skip: @rustc_skip
    test "never writes a buffer another view reads, and grows a unique one in place" do
      {dir, path} = book("catb.muro", @cat)
      assert {:ok, [_rs]} = Muro.emit_rust(path)

      File.write!(Path.join(dir, "main.rs"), """
      #![forbid(unsafe_code)]
      mod catb;
      use catb::*;

      fn lit(b: &'static [u8]) -> catb::muro__slice {
          catb::muro__slice_static(b)
      }

      fn main() {
          // `a` is a grown buffer. `shared` is a second view of it.
          let a = cat(lit(b"ab"), lit(b"cd"));
          let shared = a.clone();
          // Two views hold the buffer, so this must copy.
          let c = cat(a, lit(b"X"));
          assert_eq!(shared.as_bytes(), b"abcd");
          assert_eq!(c.as_bytes(), b"abcdX");

          // Two appends from one shared view stay independent.
          let d = cat(shared.clone(), lit(b"Y"));
          let e = cat(shared.clone(), lit(b"Z"));
          assert_eq!(d.as_bytes(), b"abcdY");
          assert_eq!(e.as_bytes(), b"abcdZ");
          assert_eq!(shared.as_bytes(), b"abcd");

          // A view into the middle copies and does not touch the buffer.
          let view = sub(c.clone(), 1, 2);
          let f = cat(view, lit(b"!"));
          assert_eq!(f.as_bytes(), b"bc!");
          assert_eq!(c.as_bytes(), b"abcdX");

          // A shorter prefix that holds the only share may grow in place.
          // The bytes past it are not visible to anyone else.
          let g = cat(lit(b"wxyz"), lit(b"1"));
          let prefix = sub(g, 0, 2);
          let h = cat(prefix, lit(b"Q"));
          assert_eq!(h.as_bytes(), b"wxQ");

          // The right operand may be a view of the same buffer.
          let base = cat(lit(b"12"), lit(b"34"));
          let tail = sub(base.clone(), 2, 2);
          let k = cat(base.clone(), tail);
          assert_eq!(k.as_bytes(), b"123434");
          assert_eq!(base.as_bytes(), b"1234");

          // Appending to an empty or from an empty returns the other side.
          let e0 = cat(lit(b""), lit(b""));
          assert!(e0.is_empty());
          let only = cat(lit(b""), lit(b"q"));
          assert_eq!(only.as_bytes(), b"q");
          let same = cat(only, lit(b""));
          assert_eq!(same.as_bytes(), b"q");

          // A unique accumulator appends in amortized constant time.
          // 400000 single-byte appends copying the whole buffer each time
          // would move 80 GB.
          let started = ::std::time::Instant::now();
          let mut acc = lit(b"");
          let mut i = 0u32;
          while i < 400_000 {
              acc = cat(acc, lit(b"x"));
              i += 1;
          }
          assert_eq!(acc.len(), 400_000);
          assert!(acc.as_bytes().iter().all(|&b| b == b'x'));
          let took = started.elapsed();
          assert!(took.as_secs() < 20, "{took:?}");
          println!("OK");
      }
      """)

      assert run_main(dir, ["-C", "opt-level=3"]) == "OK\n"
    end

    test "the emitted cat only grows a buffer it solely holds" do
      {_dir, path} = book("catb.muro", @cat)
      assert {:ok, [rs]} = Muro.emit_rust(path)
      source = File.read!(rs)
      assert source =~ "Grown(::std::sync::Arc<::std::vec::Vec<u8>>)"
      assert source =~ "::std::sync::Arc::get_mut(&mut g)"
      assert source =~ "if off == 0 {"
      refute source =~ "unsafe"
    end

    test "a run reads a binder once by move, so the accumulator stays unique" do
      book = """
      def tailcat : run Π (+ a : Bytes) → Π (+ b : Bytes) → Bytes :=
        λ (+ a : Bytes) → λ (+ b : Bytes) → bytesCat a b
      def tworead : run Π (+ a : Bytes) → Bytes :=
        λ (+ a : Bytes) → bytesCat a a
      """

      {_dir, path} = book("moves.muro", book)
      assert {:ok, [rs]} = Muro.emit_rust(path)
      source = File.read!(rs)

      assert source =~
               "pub fn tailcat(a: muro__slice, b: muro__slice) -> muro__slice {\n    muro__bytes_cat(a, b)\n}"

      # A binder read twice is cloned.
      assert source =~ "muro__bytes_cat(a.clone(), a.clone())"
    end
  end

  describe "shared runtime module" do
    test "a book is use'd from the runtime and does not carry its own copy" do
      {_dir, path} = book("a.muro", @book_a)

      assert {:ok, [rs, rt]} =
               Muro.emit_rust(path, runtime: "crate::muro_rt", emit_runtime: true)

      assert Path.basename(rs) == "a.rs"
      assert Path.basename(rt) == "muro_rt.rs"
      book = File.read!(rs)
      runtime = File.read!(rt)
      assert book =~ "use crate::muro_rt::*;"
      refute book =~ "pub struct muro__slice"
      refute book =~ "pub struct muro__Nat"
      refute book =~ "unsafe"
      assert runtime =~ "pub struct muro__slice {"
      assert runtime =~ "pub type muro__Nat = ::std::primitive::u64;"
      assert runtime =~ "pub struct muro__Erased("
      assert runtime =~ "pub struct muro__str {"
      assert runtime =~ "pub buf: muro__bytes_buf"
      assert runtime =~ "pub enum muro__bytes_buf"
      refute runtime =~ "pub(crate)"
      refute runtime =~ "unsafe"
      assert runtime == Muro.Emit.Rust.runtime_source()
    end

    test "without the option the book stays self-contained" do
      {_dir, path} = book("a.muro", @book_a)
      assert {:ok, [rs]} = Muro.emit_rust(path)
      source = File.read!(rs)
      assert source =~ "pub struct muro__slice {"
      assert source =~ "pub type muro__Nat = ::std::primitive::u64;"
      refute source =~ "use crate::"
    end

    @tag skip: @rustc_skip
    test "the runtime types and helpers are pub, so another crate can use them" do
      dir = tmp_dir()

      File.write!(
        Path.join(dir, "rt.rs"),
        "#![forbid(unsafe_code)]\n" <> Muro.Emit.Rust.runtime_source()
      )

      File.write!(Path.join(dir, "app.rs"), """
      #![forbid(unsafe_code)]
      #![allow(dead_code, unused_variables, non_snake_case, non_camel_case_types, unused_parens)]
      pub fn take(s: muro_rt::muro__slice) -> usize {
          s.n
      }
      pub fn cat(a: muro_rt::muro__slice, b: muro_rt::muro__slice) -> muro_rt::muro__slice {
          muro_rt::muro__bytes_cat(a, b)
      }
      """)

      {out, status} =
        System.cmd(
          @rustc,
          [
            "--edition",
            "2021",
            "-D",
            "warnings",
            "--crate-type",
            "lib",
            "--crate-name",
            "muro_rt",
            "rt.rs"
          ],
          cd: dir,
          stderr_to_stdout: true,
          env: [{"RUSTFLAGS", ""}]
        )

      assert status == 0, out

      {out, status} =
        System.cmd(
          @rustc,
          [
            "--edition",
            "2021",
            "-D",
            "warnings",
            "--crate-type",
            "lib",
            "--crate-name",
            "app",
            "--extern",
            "muro_rt=libmuro_rt.rlib",
            "app.rs"
          ],
          cd: dir,
          stderr_to_stdout: true,
          env: [{"RUSTFLAGS", ""}]
        )

      assert status == 0, out
    end

    test "the option is validated" do
      {_dir, path} = book("a.muro", @book_a)
      assert {:error, msg} = Muro.emit_rust(path, runtime: "not a path")
      assert msg =~ "Rust path"
      assert {:error, msg} = Muro.emit_rust(path, runtime: "crate::self")
      assert msg =~ "Rust path"
      assert {:error, msg} = Muro.emit_rust(path, runtime: "crate")
      assert msg =~ "Rust path"
      assert {:error, msg} = Muro.emit_rust(path, emit_runtime: true)
      assert msg =~ "--runtime-module"
      assert Muro.Emit.Rust.runtime_path?("crate::muro_rt")
      assert Muro.Emit.Rust.runtime_path?("crate::rt::muro_rt")
      refute Muro.Emit.Rust.runtime_path?("crate::super")
      refute Muro.Emit.Rust.runtime_path?("crate::Self")
      refute Muro.Emit.Rust.runtime_path?("")
    end

    @tag skip: @rustc_skip
    test "rustc: one slice and one Nat pass between books without a copy" do
      {dir, path_a} = book("a.muro", @book_a)
      {_dir, path_b} = book(dir, "b.muro", @book_b)

      assert {:ok, [_, _]} = Muro.emit_rust(path_a, runtime: "crate::muro_rt", emit_runtime: true)
      assert {:ok, [_]} = Muro.emit_rust(path_b, runtime: "crate::muro_rt")

      File.write!(Path.join(dir, "main.rs"), """
      #![forbid(unsafe_code)]
      mod muro_rt;
      mod a;
      mod b;

      fn main() {
          // `a` builds the slice and `b` reads it. Both name muro_rt::muro__slice.
          let s: muro_rt::muro__slice = a::mk();
          assert_eq!(b::span(s.clone()), 5);
          assert_eq!(b::head(s.clone()), ::std::option::Option::Some(b'h'));
          let j = a::join(s.clone(), muro_rt::muro__slice_static(b" world"));
          assert_eq!(b::span(j.clone()), 11);
          assert_eq!(j.as_bytes(), b"hello world");
          assert_eq!(s.as_bytes(), b"hello");

          // The same Nat type crosses too.
          let n: muro_rt::muro__Nat = a::seven();
          let six = b::pred2(n);
          assert_eq!(muro_rt::muro__to_u64(&six), 6);
          println!("OK");
      }
      """)

      assert run_main(dir) == "OK\n"
    end

    test "gen: a rust entry with runtime: and a rust_runtime entry" do
      dir = tmp_dir()
      write_file(dir, "muro/a.muro", @book_a)
      write_file(dir, "muro/b.muro", @book_b)

      File.write!(Path.join(dir, "muro.toml"), """
      muro = "#{Mix.Tasks.Muro.version()}"

      [[modules]]
      book = "muro/a.muro"
      target = "src/a.rs"
      backend = "rust"
      runtime = "crate::muro_rt"

      [[modules]]
      book = "muro/b.muro"
      target = "src/b.rs"
      backend = "rust"
      runtime = "crate::muro_rt"

      [[modules]]
      book = "muro/a.muro"
      target = "src/muro_rt.rs"
      backend = "rust-runtime"
      """)

      File.cd!(dir, fn ->
        ExUnit.CaptureIO.capture_io(fn -> assert Mix.Tasks.Muro.Gen.run([]) == :ok end)

        ExUnit.CaptureIO.capture_io(fn ->
          assert Mix.Tasks.Muro.Gen.run(["--check"]) == :ok
        end)
      end)

      assert File.read!(Path.join(dir, "src/a.rs")) =~ "use crate::muro_rt::*;"
      assert File.read!(Path.join(dir, "src/b.rs")) =~ "use crate::muro_rt::*;"
      rt = File.read!(Path.join(dir, "src/muro_rt.rs"))
      assert rt =~ "pub struct muro__slice {"
      assert rt =~ "Generated by Muro" or rt =~ "generated by muro" or rt =~ "// "
    end

    test "manifest: runtime: is only for kind: :rust, and must be a Rust path" do
      dir = tmp_dir()
      write_file(dir, "ok.muro", "def one : run Nat := suc 0\n")

      assert {:ok, manifest} =
               Muro.Manifest.validate(
                 [
                   muro: "1.0.0",
                   modules: [
                     {"ok.muro", "src/one.rs", [kind: :rust, runtime: "crate::muro_rt"]},
                     {"ok.muro", "src/rt.rs", [kind: :rust_runtime]}
                   ]
                 ],
                 dir
               )

      assert [%{kind: :rust, runtime: "crate::muro_rt"}, %{kind: :rust_runtime, runtime: nil}] =
               manifest.modules

      assert {:error, msg} =
               Muro.Manifest.validate(
                 [
                   muro: "1.0.0",
                   modules: [{"ok.muro", "src/one.c", [kind: :c, runtime: "crate::rt"]}]
                 ],
                 dir
               )

      assert msg =~ "runtime: is only valid for kind: :rust"

      assert {:error, msg} =
               Muro.Manifest.validate(
                 [
                   muro: "1.0.0",
                   modules: [{"ok.muro", "src/one.rs", [kind: :rust, runtime: "crate"]}]
                 ],
                 dir
               )

      assert msg =~ "runtime: must be a Rust path"

      assert {:error, msg} =
               Muro.Manifest.validate(
                 [muro: "1.0.0", modules: [{"ok.muro", "src/rt.txt", [kind: :rust_runtime]}]],
                 dir
               )

      assert msg =~ "must end with .rs"
    end
  end

  describe "--fuel on emit" do
    test "muro emit passes the fuel to the checker, for every backend" do
      assert {:raise, "", msg} =
               Muro.CLI.Emit.run(["--fuel", "2", "examples/half_ok.muro"])

      assert msg =~ "out of fuel"

      dir = tmp_dir()
      File.cp!("examples/half_ok.muro", Path.join(dir, "half_ok.muro"))
      path = Path.join(dir, "half_ok.muro")

      assert {:raise, "", msg} = Muro.CLI.Emit.run(["--backend", "rust", "--fuel", "2", path])
      assert msg =~ "out of fuel"
      refute File.exists?(Path.join(dir, "half_ok.rs"))

      assert {:ok, out, ""} =
               Muro.CLI.Emit.run([
                 "--backend",
                 "rust",
                 "--fuel",
                 Integer.to_string(10 * Muro.Check.default_fuel()),
                 path
               ])

      assert out == Path.join(dir, "half_ok.rs") <> "\n"
      assert {:ok, _, ""} = Muro.CLI.Emit.run(["--fuel", "5000000", path])
    end

    test "--fuel must be positive" do
      assert {:raise, "", msg} = Muro.CLI.Emit.run(["--fuel", "0", "examples/half_ok.muro"])
      assert msg =~ "--fuel must be a positive integer"
    end

    test "mix muro.emit takes --fuel" do
      assert_raise Mix.Error, ~r/out of fuel/, fn ->
        Mix.Tasks.Muro.Emit.run(["--fuel", "2", "examples/half_ok.muro"])
      end

      assert_raise Mix.Error, ~r/positive/, fn ->
        Mix.Tasks.Muro.Emit.run(["--fuel", "0", "examples/half_ok.muro"])
      end
    end

    test "the help names the flags" do
      help = Muro.CLI.Emit.help()
      assert help =~ "--fuel"
      assert help =~ "--runtime-module"
      assert help =~ "--emit-runtime"
    end
  end

  describe "runtime flags on the command line" do
    test "--runtime-module writes the book, and --emit-runtime the module beside it" do
      dir = tmp_dir()
      path = write_file(dir, "a.muro", @book_a)

      assert {:ok, out, ""} =
               Muro.CLI.Emit.run([
                 "--backend",
                 "rust",
                 "--runtime-module",
                 "crate::muro_rt",
                 "--emit-runtime",
                 path
               ])

      assert String.split(out, "\n", trim: true) ==
               [Path.join(dir, "a.rs"), Path.join(dir, "muro_rt.rs")]

      assert File.read!(Path.join(dir, "a.rs")) =~ "use crate::muro_rt::*;"

      File.rm!(Path.join(dir, "muro_rt.rs"))

      assert {:ok, out, ""} =
               Muro.CLI.Emit.run([
                 "--backend",
                 "rust",
                 "--runtime-module",
                 "crate::muro_rt",
                 path
               ])

      assert out == Path.join(dir, "a.rs") <> "\n"
      refute File.exists?(Path.join(dir, "muro_rt.rs"))
    end

    test "the runtime flags are refused unless the backend is rust" do
      for backend <- ["c", "zig", "elixir"] do
        assert {:raise, "", msg} =
                 Muro.CLI.Emit.run([
                   "--backend",
                   backend,
                   "--runtime-module",
                   "crate::muro_rt",
                   "examples/half_ok.muro"
                 ])

        assert msg =~ "only valid with --backend rust"
      end

      assert {:raise, "", msg} = Muro.CLI.Emit.run(["--emit-runtime", "examples/half_ok.muro"])
      assert msg =~ "only valid with --backend rust"
    end

    test "--emit-runtime needs --runtime-module, and the path must be a Rust path" do
      assert {:raise, "", msg} =
               Muro.CLI.Emit.run(["--backend", "rust", "--emit-runtime", "examples/half_ok.muro"])

      assert msg =~ "--emit-runtime needs --runtime-module"

      for bad <- ["crate", "crate::self", "crate::Self", "a-b", "crate::", ""] do
        assert {:raise, "", msg} =
                 Muro.CLI.Emit.run([
                   "--backend",
                   "rust",
                   "--runtime-module",
                   bad,
                   "examples/half_ok.muro"
                 ])

        assert msg =~ "Rust path"
      end
    end
  end

  defp run_main(dir, extra \\ []) do
    {out, status} =
      System.cmd(
        @rustc,
        ["--edition", "2021", "-D", "warnings"] ++ extra ++ ["main.rs", "-o", "main"],
        cd: dir,
        stderr_to_stdout: true,
        env: [{"RUSTFLAGS", ""}]
      )

    assert status == 0, out
    {ran, code} = System.cmd(Path.join(dir, "main"), [], stderr_to_stdout: true)
    assert code == 0, ran
    ran
  end

  defp book(name, source), do: book(tmp_dir(), name, source)

  defp book(dir, name, source) do
    {dir, write_file(dir, name, source)}
  end

  defp write_file(dir, rel, source) do
    path = Path.join(dir, rel)
    File.mkdir_p!(Path.dirname(path))
    File.write!(path, source)
    path
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_rust_rt_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
