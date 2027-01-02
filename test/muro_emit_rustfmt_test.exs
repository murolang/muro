defmodule Muro.EmitRustfmtTest do
  use ExUnit.Case, async: false

  @rustfmt_skip (
                  path =
                    System.find_executable("rustfmt") ||
                      Path.join(System.user_home!(), ".cargo/bin/rustfmt")

                  ok? =
                    is_binary(path) and File.regular?(path) and
                      match?({_, 0}, System.cmd(path, ["--version"], stderr_to_stdout: true))

                  if(ok?, do: false, else: "rustfmt is not available")
                )

  @box_book """
  def volume : run Π (width : U64) → Π (depth : U64) → Π (height : U64) → U64 :=
    λ (width : U64) → λ (depth : U64) → λ (height : U64) → muli (muli width depth) height

  def big-box : evidence
    {volume (toU64 1000) (toU64 2000) (toU64 3000) ≡ toU64 6000000000 : U64} := refl
  """

  @torture_book """
  def sum10 : run Π (a : U64) → Π (b : U64) → Π (c : U64) → Π (d : U64) → Π (e : U64) → Π (f : U64) → Π (g : U64) → Π (h : U64) → Π (i : U64) → Π (j : U64) → U64 :=
    λ (a : U64) → λ (b : U64) → λ (c : U64) → λ (d : U64) → λ (e : U64) → λ (f : U64) → λ (g : U64) → λ (h : U64) → λ (i : U64) → λ (j : U64) → a

  def sum10-ok : evidence
    {sum10 (toU64 1000) (toU64 2000) (toU64 3000) (toU64 4000) (toU64 5000) (toU64 6000) (toU64 7000) (toU64 8000) (toU64 9000) (toU64 10000) ≡ toU64 1000 : U64} := refl

  def neg4 : run Π (a : I64) → Π (b : I64) → Π (c : I64) → Π (d : I64) → I64 :=
    λ (a : I64) → λ (b : I64) → λ (c : I64) → λ (d : I64) → a

  def neg4-ok : evidence
    {neg4 (subi (toI64 0) (toI64 1)) (subi (toI64 0) (toI64 2)) (subi (toI64 0) (toI64 3)) (subi (toI64 0) (toI64 4)) ≡ subi (toI64 0) (toI64 1) : I64} := refl

  def id-str : run Π (s : String) → String := λ (s : String) → s
  def str50 : evidence {id-str "#{String.duplicate("a", 50)}" ≡ "#{String.duplicate("a", 50)}" : String} := refl
  def str120 : evidence {id-str "#{String.duplicate("b", 120)}" ≡ "#{String.duplicate("b", 120)}" : String} := refl

  def id-bytes : run Π (b : Bytes) → Bytes := λ (b : Bytes) → b
  def bytes13 : evidence {id-bytes b"0123456789abc" ≡ b"0123456789abc" : Bytes} := refl
  def bytes40 : evidence {id-bytes b"0123456789abcdefghijklmnopqrstuvwxyzABCD" ≡ b"0123456789abcdefghijklmnopqrstuvwxyzABCD" : Bytes} := refl

  data PairBox : Type where
    mk-pair : Nat → Nat → PairBox

  def opt-pair : run Opt PairBox := wsome (mk-pair 1 2)
  def opt-pair-ok : evidence {opt-pair ≡ wsome (mk-pair 1 2) : Opt PairBox} := refl

  def nested-pair : run Nat × (Nat × Nat) := (1, (2, 3))
  def nested-pair-ok : evidence {nested-pair ≡ (1, (2, 3)) : Nat × (Nat × Nat)} := refl

  def wrap-nat : run Π (n : Nat) → Nat := λ (n : Nat) → n
  def wrap-big : evidence {wrap-nat 12345678901234567890 ≡ 12345678901234567890 : Nat} := refl
  """

  test "issue #605 box.muro rust-test wraps assert_eq! in default rustfmt layout" do
    dir = tmp_dir()
    path = Path.join(dir, "box.muro")
    File.write!(path, @box_book)

    assert {:ok, %{source: source, tests: 1, skips: []}} =
             Muro.emit_rust_test(path, root: dir, book: "box.muro", impl: "crate::volume_impl")

    assert source =~ """
           #[test]
           fn big_box() {
               assert_eq!(
                   crate::volume_impl::volume(1000u64, 2000u64, 3000u64),
                   6000000000u64,
                   "box.muro:4 big-box"
               );
           }
           """

    refute source =~ "#[rustfmt::skip]"
  end

  @band_book """
  def sum11 : run Π (a : U64) → Π (b : U64) → Π (c : U64) → Π (d : U64) → Π (e : U64) → Π (f : U64) → Π (g : U64) → Π (h : U64) → Π (i : U64) → Π (j : U64) → Π (k : U64) → U64 :=
    λ (a : U64) → λ (b : U64) → λ (c : U64) → λ (d : U64) → λ (e : U64) → λ (f : U64) → λ (g : U64) → λ (h : U64) → λ (i : U64) → λ (j : U64) → λ (k : U64) → a

  def sum11-ok : evidence
    {sum11 (toU64 1) (toU64 2) (toU64 3) (toU64 4) (toU64 5) (toU64 6) (toU64 7) (toU64 8) (toU64 9) (toU64 10) (toU64 11) ≡ toU64 1 : U64} := refl

  def all12 : run Π (a : WBool) → Π (b : WBool) → Π (c : WBool) → Π (d : WBool) → Π (e : WBool) → Π (f : WBool) → Π (g : WBool) → Π (h : WBool) → Π (i : WBool) → Π (j : WBool) → Π (k : WBool) → Π (l : WBool) → WBool :=
    λ (a : WBool) → λ (b : WBool) → λ (c : WBool) → λ (d : WBool) → λ (e : WBool) → λ (f : WBool) → λ (g : WBool) → λ (h : WBool) → λ (i : WBool) → λ (j : WBool) → λ (k : WBool) → λ (l : WBool) → a

  def all12-ok : evidence
    {all12 wtrue wtrue wtrue wtrue wtrue wtrue wtrue wtrue wtrue wtrue wtrue wtrue ≡ wtrue : WBool} := refl

  def u8s : run Π (a : U8) → Π (b : U8) → Π (c : U8) → Π (d : U8) → Π (e : U8) → Π (f : U8) → Π (g : U8) → Π (h : U8) → Π (i : U8) → Π (j : U8) → Π (k : U8) → Π (l : U8) → Π (m : U8) → U8 :=
    λ (a : U8) → λ (b : U8) → λ (c : U8) → λ (d : U8) → λ (e : U8) → λ (f : U8) → λ (g : U8) → λ (h : U8) → λ (i : U8) → λ (j : U8) → λ (k : U8) → λ (l : U8) → λ (m : U8) → a

  def u8s-ok : evidence
    {u8s (toU8 1) (toU8 1) (toU8 1) (toU8 1) (toU8 1) (toU8 1) (toU8 1) (toU8 1) (toU8 1) (toU8 1) (toU8 1) (toU8 1) (toU8 1) ≡ toU8 1 : U8} := refl
  """

  test "rust-test hoists calls in the 61-100 column band out of assert_eq!" do
    dir = tmp_dir()
    path = Path.join(dir, "band.muro")
    File.write!(path, @band_book)

    assert {:ok, %{source: source, tests: 3, skips: []}} =
             Muro.emit_rust_test(path, root: dir, book: "band.muro", impl: "m")

    assert source =~ """
           #[test]
           fn sum11_ok() {
               let muro__call_0 = m::sum11(
                   1u64, 2u64, 3u64, 4u64, 5u64, 6u64, 7u64, 8u64, 9u64, 10u64, 11u64,
               );
               assert_eq!(muro__call_0, 1u64, "band.muro:4 sum11-ok");
           }
           """

    assert source =~ """
           #[test]
           fn all12_ok() {
               let muro__call_0 = m::all12(
                   true, true, true, true, true, true, true, true, true, true, true, true,
               );
               assert_eq!(muro__call_0, true, "band.muro:10 all12-ok");
           }
           """

    assert source =~ """
           #[test]
           fn u8s_ok() {
               let muro__call_0 = m::u8s(
                   1u8, 1u8, 1u8, 1u8, 1u8, 1u8, 1u8, 1u8, 1u8, 1u8, 1u8, 1u8, 1u8,
               );
               assert_eq!(muro__call_0, 1u8, "band.muro:16 u8s-ok");
           }
           """

    refute source =~ "#[rustfmt::skip]"
  end

  @tag skip: @rustfmt_skip
  test "61-100 column rust-test calls stay rustfmt-clean across editions 2015, 2021, and 2024" do
    dir = tmp_dir()
    path = Path.join(dir, "band.muro")
    File.write!(path, @band_book)

    for opts <- [
          [impl: "m"],
          [impl: "crate::very_long_namespace::sub_module::volume_impl"]
        ] do
      assert {:ok, %{source: source, skips: []}} =
               Muro.emit_rust_test(path, [root: dir, book: "band.muro"] ++ opts)

      refute source =~ "#[rustfmt::skip]"

      for ed <- ["2015", "2021", "2024"] do
        assert_rustfmt_clean!(source, ed, "band.muro #{inspect(opts)}")
      end
    end

    if rustc = find_rustc() do
      assert {:ok, [_rs]} = Muro.emit_rust(path)

      assert {:ok, %{source: test_src}} =
               Muro.emit_rust_test(path, root: dir, book: "band.muro")

      test_file = Path.join(dir, "band_test.rs")
      File.write!(test_file, test_src)

      bin = Path.join(dir, "band_bin")

      {out, code} =
        System.cmd(
          rustc,
          ["--edition", "2021", "--test", "-D", "warnings", test_file, "-o", bin],
          cd: dir,
          stderr_to_stdout: true
        )

      assert code == 0, out
      {ran, rcode} = System.cmd(bin, [], stderr_to_stdout: true)
      assert rcode == 0, ran
      assert ran =~ "3 passed"
    end
  end

  test "short rust-test assert_eq! stays on one line" do
    dir = tmp_dir()
    path = Path.join(dir, "id.muro")

    File.write!(path, """
    def f : run Π (n : U64) → U64 := λ (n : U64) → n
    def ok : evidence {f (toU64 1) ≡ toU64 1 : U64} := refl
    """)

    assert {:ok, %{source: source, tests: 1, skips: []}} =
             Muro.emit_rust_test(path, root: dir, book: "id.muro", impl: "m")

    assert source =~ ~s|    assert_eq!(m::f(1u64), 1u64, "id.muro:2 ok");\n|
  end

  @tag skip: @rustfmt_skip
  test "muro gen on rust, rust-runtime, and rust-test stays clean after rustfmt and passes gen --check" do
    dir = tmp_dir()
    File.mkdir_p!(Path.join(dir, "src"))
    File.write!(Path.join(dir, "box.muro"), @box_book)
    version = Mix.Tasks.Muro.version()

    manifest_toml = """
    muro = "#{version}"

    [[modules]]
    book = "box.muro"
    target = "src/muro_rt.rs"
    backend = "rust-runtime"

    [[modules]]
    book = "box.muro"
    target = "src/box_muro.rs"
    backend = "rust"
    runtime = "crate::muro_rt"

    [[modules]]
    book = "box.muro"
    target = "src/box_muro_test.rs"
    backend = "rust-test"
    impl = "crate::box_muro"
    """

    File.write!(Path.join(dir, "muro.toml"), manifest_toml)

    assert {:ok, manifest} = Muro.Manifest.load(dir)
    assert {:ok, _} = Muro.Gen.generate(manifest, dir, version)

    targets = [
      Path.join(dir, "src/muro_rt.rs"),
      Path.join(dir, "src/box_muro.rs"),
      Path.join(dir, "src/box_muro_test.rs")
    ]

    for ed <- ["2021", "2024"], file <- targets do
      assert_rustfmt_clean!(File.read!(file), ed, file)
    end

    # Running rustfmt in place must leave every generated target intact so
    # `muro gen --check` still passes.
    rustfmt = rustfmt_bin!()

    for file <- targets do
      {out, code} = System.cmd(rustfmt, ["--edition", "2021", file], stderr_to_stdout: true)
      assert code == 0, "#{file}: #{out}"
    end

    assert :ok == Muro.Gen.check(manifest, dir, version)

    for file <- targets do
      {out, code} = System.cmd(rustfmt, ["--edition", "2024", file], stderr_to_stdout: true)
      assert code == 0, "#{file}: #{out}"
    end

    assert :ok == Muro.Gen.check(manifest, dir, version)
  end

  @tag skip: @rustfmt_skip
  test "rust-test torture cases stay rustfmt-clean across editions 2015, 2021, and 2024 and compile" do
    dir = tmp_dir()
    path = Path.join(dir, "torture.muro")
    File.write!(path, @torture_book)

    for opts <- [
          [],
          [impl: "crate::torture_impl"],
          [impl: "crate::very_long_namespace::sub_module::volume_impl"]
        ] do
      assert {:ok, %{source: source, skips: []}} =
               Muro.emit_rust_test(path, [root: dir, book: "torture.muro"] ++ opts)

      refute source =~ "#[rustfmt::skip]"

      for ed <- ["2015", "2021", "2024"] do
        assert_rustfmt_clean!(source, ed, "torture.muro #{inspect(opts)}")
      end
    end

    if rustc = find_rustc() do
      assert {:ok, [rs]} = Muro.emit_rust(path)

      assert {:ok, %{source: test_src}} =
               Muro.emit_rust_test(path, root: dir, book: "torture.muro")

      test_file = Path.join(dir, "torture_test.rs")
      File.write!(test_file, test_src)
      assert_rustfmt_clean!(File.read!(rs), "2021", rs)
      assert_rustfmt_clean!(File.read!(rs), "2024", rs)

      bin = Path.join(dir, "torture_bin")

      {out, code} =
        System.cmd(
          rustc,
          ["--edition", "2021", "--test", "-D", "warnings", test_file, "-o", bin],
          cd: dir,
          stderr_to_stdout: true
        )

      assert code == 0, out
      {ran, rcode} = System.cmd(bin, [], stderr_to_stdout: true)
      assert rcode == 0, ran
      assert ran =~ "9 passed"
    end
  end

  @tag skip: @rustfmt_skip
  test "emitted rust-test fixtures across examples are rustfmt-clean in editions 2015, 2021, and 2024" do
    books = [
      "examples/half_ok.muro",
      "examples/even_odd.muro",
      "examples/fnv.muro",
      "examples/fnv_slice.muro",
      "examples/tree.muro",
      "examples/pair.muro",
      "examples/unboxed.muro",
      "examples/word_kind.muro",
      "examples/gpu_kernel_logic.muro",
      "examples/lower-rust/point.muro",
      "examples/lower-rust/tree.muro",
      "examples/lower-rust/lookup.muro",
      "examples/cshrl/envs/synth_bit.muro"
    ]

    for path <- books do
      {:ok, book} = Muro.Load.file(path, params: :open)
      erased = Muro.Grade.erase_book(book)

      for opts <- [[book: path], [book: path, impl: "crate::muro_impl"]] do
        assert {:ok, %{source: src}} = Muro.Emit.RustTest.render(path, erased, opts)

        for ed <- ["2015", "2021", "2024"] do
          assert_rustfmt_clean!(src, ed, "#{path} #{inspect(opts)}")
        end
      end
    end
  end

  @tag skip: @rustfmt_skip
  test "emitted rust and rust-runtime fixtures across examples are rustfmt-clean in editions 2021 and 2024" do
    rt = Muro.Emit.Rust.runtime_source()

    for ed <- ["2021", "2024"] do
      assert_rustfmt_clean!(rt, ed, "runtime_source/0")
    end

    books = [
      "examples/half_ok.muro",
      "examples/ping.muro",
      "examples/bytes.muro",
      "examples/fnv_slice.muro",
      "examples/string.muro",
      "examples/bounded-split.muro",
      "examples/tsort.muro",
      "examples/session-calls.muro",
      "examples/two-phase-commit.muro",
      "examples/word_match.muro"
    ]

    for path <- books do
      {:ok, book} = Muro.Load.file(path, [])
      erased = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
      stem = Path.basename(path, ".muro")

      for opts <- [[], [runtime: "crate::muro_rt"]] do
        assert {:ok, src} = Muro.Emit.Rust.render(erased, stem, opts)

        for ed <- ["2021", "2024"] do
          assert_rustfmt_clean!(src, ed, "#{path} #{inspect(opts)}")
        end
      end
    end

    # Also check a scalar F32 book whose Rust output includes the F32 helpers and emitted bump run.
    dir = tmp_dir()
    f32_path = Path.join(dir, "carried_f32.muro")

    File.write!(f32_path, """
    data Tag : Type where
      tag : Tag

    def bump : run Π (x : F32) → F32 := λ (x : F32) → fadd x (f32 1.0)
    def keep : run Tag := tag
    """)

    {:ok, f32_book} = Muro.Load.file(f32_path, [])
    f32_erased = f32_book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    assert {:ok, f32_src} = Muro.Emit.Rust.render(f32_erased, "carried_f32")
    assert f32_src =~ "pub fn bump(x: f32) -> f32"
    assert f32_src =~ "fn muro__f32_add("

    for ed <- ["2021", "2024"] do
      assert_rustfmt_clean!(f32_src, ed, "carried_f32.muro")
    end
  end

  defp assert_rustfmt_clean!(src, edition, label) do
    tmp = Path.join(System.tmp_dir!(), "muro_rfmt_test_#{System.unique_integer([:positive])}.rs")
    File.write!(tmp, src)

    try do
      # Read via stdin so `#[path = "..."] mod foo;` sibling declarations do not
      # require the sibling file to exist on disk when checking rust-test alone.
      {formatted, code} =
        System.cmd(
          "sh",
          ["-c", ~s|"$1" --edition "$2" < "$3"|, "--", rustfmt_bin!(), edition, tmp],
          stderr_to_stdout: true
        )

      assert code == 0, "rustfmt (#{edition}) failed on #{label}:\n#{formatted}"

      assert formatted == src,
             "rustfmt (#{edition}) changed #{label}:\n" <> line_diff(src, formatted)
    after
      File.rm(tmp)
    end
  end

  defp line_diff(left, right) do
    List.myers_difference(String.split(left, "\n"), String.split(right, "\n"))
    |> Enum.flat_map(fn
      {:eq, _} -> []
      {:del, xs} -> Enum.map(xs, &("- " <> &1))
      {:ins, xs} -> Enum.map(xs, &("+ " <> &1))
    end)
    |> Enum.take(40)
    |> Enum.join("\n")
  end

  defp rustfmt_bin! do
    path =
      System.find_executable("rustfmt") ||
        Path.join(System.user_home!(), ".cargo/bin/rustfmt")

    if is_binary(path) and File.regular?(path) do
      path
    else
      flunk("rustfmt executable not found")
    end
  end

  defp find_rustc do
    path =
      System.find_executable("rustc") ||
        Path.join(System.user_home!(), ".cargo/bin/rustc")

    if is_binary(path) and File.regular?(path), do: path, else: nil
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro-rustfmt-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf(dir) end)
    dir
  end
end
