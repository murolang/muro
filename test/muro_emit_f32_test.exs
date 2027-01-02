defmodule Muro.EmitF32Test do
  use ExUnit.Case, async: false

  # The operator sits inside the lambda passed to gzip. A backend that
  # elaborates first reports that lambda and never names fadd.
  @pure """
  import "std:gpu.muro"

  def saxpy : run Π (+a : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
    λ (+a : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
      gzip F32 F32 F32 n xs (λ (x : F32) → λ (y : F32) → fadd (fmul a x) y) ys
  """

  @mixed """
  session ping := recv Nat (send Nat end)

  def add1 : run Π (x : F32) → F32 :=
    λ (x : F32) → fadd x (f32 1.0)
  """

  setup_all do
    {pure_path, pure} = write!("pure.muro", @pure)
    {mixed_path, mixed} = write!("mixed.muro", @mixed)
    %{pure: pure, pure_path: pure_path, mixed: mixed, mixed_path: mixed_path}
  end

  test "the source scan names fadd before elaboration", %{pure: book} do
    line = "c:machine in saxpy (fadd)"
    assert {:error, ^line} = Muro.Emit.F32Refuse.prepare(book, :c)
    assert {:error, ^line} = Muro.Emit.F32Refuse.prepare(book, :rust)
    assert {:error, ^line} = Muro.Emit.F32Refuse.prepare(book, :zig)
    assert {:error, ^line} = Muro.Emit.F32Refuse.prepare(book, :js)
    assert {:error, ^line} = Muro.Emit.F32Refuse.prepare(book, :nif)
    assert {:error, "go: machine in saxpy (fadd)"} = Muro.Emit.F32Refuse.prepare(book, :go)
    assert {:error, "lean: machine in saxpy (fadd)"} = Muro.Emit.F32Refuse.prepare(book, :lean)
    assert {:error, "v: machine in saxpy (fadd)"} = Muro.Emit.F32Refuse.prepare(book, :v)

    assert {:error, "haskell: machine in saxpy (fadd)"} =
             Muro.Emit.F32Refuse.prepare(book, :haskell)

    assert {:ok, _kept, notes} = Muro.Emit.F32Refuse.prepare(book, :asm)
    assert {"saxpy", "fadd"} in notes
    refute Muro.Emit.F32Refuse.carry?(book)
    assert {:ok, _kept, _notes} = Muro.Emit.F32Refuse.prepare(book, :elixir)
  end

  test "a run that only names the type F32 is not an operator refusal" do
    {:ok, book} = Muro.Load.file("examples/real_proj.muro")
    assert {:ok, ^book, []} = Muro.Emit.F32Refuse.prepare(book, :c)
  end

  test "a type-only F32 run emits on C, Rust, and Cortex-M4F, and keeps refusal on non-FPU and other backends" do
    {:ok, loaded} = Muro.Load.file("examples/real_proj.muro")
    book = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    path = "examples/real_proj.muro"

    assert {:ok, h, c, _} = Muro.Emit.C.prepare(book, "real_proj")
    assert h =~ "float hold(float f);"
    assert c =~ "float hold(float f)"
    assert {:ok, rs} = Muro.Emit.Rust.render(book, "real_proj")
    assert rs =~ "pub fn hold(f: f32) -> f32"
    assert {:ok, asm_m4f} = Muro.Emit.Asm.render(book, "real_proj", cpu: :cortex_m4f)
    assert asm_m4f =~ ".global hold"

    assert {:error,
            "asm:scope: run hold: parameter f has layout F32 (target cortex-m0 has no FPU; use --asm-cpu cortex-m4f or cortex-m7)"} =
             Muro.Emit.Asm.render(book, "real_proj")

    assert {:error, "c:machine: run hold"} = Muro.Emit.Zig.render(book, "real_proj")

    assert {:error, "c:machine in hold (F32)"} =
             Muro.Emit.JS.render(book, "real_proj", path: path)

    assert {:error, "go: machine in hold"} = Muro.Emit.Go.render(book, path, [])
    assert {:error, "lean: machine in hold"} = Muro.Emit.Lean.render(book, path, [])
    assert {:error, "haskell: machine in hold"} = Muro.Emit.Haskell.render(book, path, [])
  end

  test "haskell still emits a U32 kernel book that imports ggatherf" do
    {:ok, loaded} = Muro.Load.file("examples/gpu_kernels.muro")
    book = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    assert {:ok, src} = Muro.Emit.Haskell.render(book, "examples/gpu_kernels.muro", [])
    assert src =~ "saxpy"
    refute src =~ "ggatherf"
    refute src =~ "opaque"
  end

  test "a U32 kernel book keeps the lambda refusal", %{pure: _book} do
    {:ok, book} = Muro.Load.file("examples/gpu_kernels.muro")
    assert {:ok, ^book, []} = Muro.Emit.F32Refuse.prepare(book, :c)
    assert {:error, "c:lambda: run saxpy"} = Muro.Emit.C.prepare(book, "gpu_kernels")
  end

  test "gpu lambda F32 book refuses with lambda on c and rust, and names the operator on zig and js",
       %{pure: book} do
    assert {:error, "c:lambda: run saxpy"} = Muro.Emit.C.render(book, "pure")
    assert {:error, "c:lambda: run saxpy"} = Muro.Emit.Rust.render(book, "pure")
    assert {:error, "c:lambda: run saxpy"} = Muro.Emit.C.outline(book, "pure")
    assert {:error, "c:lambda: run saxpy"} = Muro.Emit.Rust.outline(book, "pure")

    line = "c:machine in saxpy (fadd)"
    assert {:error, ^line} = Muro.Emit.Zig.render(book, "pure")
    assert {:error, ^line} = Muro.Emit.Zig.outline(book, "pure")
    assert {:error, ^line} = Muro.Emit.JS.outline(book, "pure")
  end

  test "javascript names the operator and the definition", %{pure: book} do
    assert {:error, "c:machine in saxpy (fadd)"} = Muro.Emit.JS.render(book, "pure")
  end

  test "go, lean, v, and haskell name the operator", %{pure: book, pure_path: path} do
    assert {:error, "go: machine in saxpy (fadd)"} = Muro.Emit.Go.render(book, path, [])
    assert {:error, "lean: machine in saxpy (fadd)"} = Muro.Emit.Lean.render(book, path, [])
    assert {:error, "v: machine in saxpy (fadd)"} = Muro.Emit.V.render(book, path, [])
    assert {:error, "haskell: machine in saxpy (fadd)"} = Muro.Emit.Haskell.render(book, path, [])
    assert {:error, "go: machine in saxpy (fadd)"} = Muro.Emit.Go.Pure.outline(book)
  end

  test "assembly refuses the unapplied lambda in a gpu kernel book", %{pure: book} do
    assert {:error, "c:lambda: run saxpy"} = Muro.Emit.Asm.render(book, "pure")
    assert {:error, "c:lambda: run saxpy"} = Muro.Emit.Asm.render(book, "pure", cpu: :cortex_m4f)
  end

  test "elixir omits the run", %{pure: book} do
    src = Muro.Emit.emit_module(MuroF32Pure, book)
    assert src =~ "# c:machine in saxpy (fadd)"
    refute_float(src)
  end

  test "mbi names the operator", %{pure: book} do
    result = book |> Muro.Prelude.for_emit() |> Muro.Emit.Mbi.render()
    blob = flatten(result)
    assert blob =~ "mbi:machine in saxpy (fadd)"
    refute_float(blob)
  end

  test "a session in the same file is still emitted", %{mixed: book, mixed_path: path} do
    # C, Rust, and Cortex-M4F emit both the scalar F32 run and the session.
    assert {:ok, header, source, _sigs} = Muro.Emit.C.prepare(book, "mixed", path: path)
    assert header =~ "float add1(float x);"
    assert source =~ "muro__sess_ping"

    assert {:ok, rust} = Muro.Emit.Rust.render(book, "mixed")
    assert rust =~ "pub fn add1(x: f32) -> f32"
    assert rust =~ "ping"

    assert {:ok, asm_m4f} = Muro.Emit.Asm.render(book, "mixed", cpu: :cortex_m4f)
    assert asm_m4f =~ ".global add1"
    assert asm_m4f =~ "muro_sess_ping_init"

    # Cortex-M0 refuses add1 (no FPU); skipping the only run in the book reports nothing to emit.
    assert {:error, "asm:scope: run add1:" <> _} = Muro.Emit.Asm.render(book, "mixed")

    assert {:error, "asm: nothing to emit"} =
             Muro.Emit.Asm.render(book, "mixed", skip_unsupported: true)

    # Zig emits runs and not sessions. The operator is a comment, and
    # the session does not become an error.
    assert {:ok, zig} = Muro.Emit.Zig.render(book, "mixed")
    assert zig =~ "// c:machine in add1 (fadd)"
    refute_float(zig)

    assert {:ok, mjs, _dts} = Muro.Emit.JS.render(book, "mixed", path: path)
    assert_kept(mjs, "// c:machine in add1 (fadd)")

    assert {:ok, go} = Muro.Emit.Go.render(book, path, [])
    assert_kept(go, "// go: machine in add1 (fadd)")

    assert {:ok, lean} = Muro.Emit.Lean.render(book, path, [])
    assert_kept(lean, "-- lean: machine in add1 (fadd)")

    assert {:ok, haskell} = Muro.Emit.Haskell.render(book, path, [])
    assert_kept(haskell, "-- haskell: machine in add1 (fadd)")

    assert {:ok, v} = Muro.Emit.V.render(book, path, [])
    assert_kept(v, "// v: machine in add1 (fadd)")
  end

  test "elixir still returns a module when a session is present", %{mixed: book} do
    src = Muro.Emit.emit_module(MuroF32Mixed, book)
    assert src =~ "# c:machine in add1 (fadd)"
    refute_float(src)
  end

  test "session and equation backends do not execute the operator", %{
    pure: pure,
    pure_path: pure_path,
    mixed: mixed,
    mixed_path: mixed_path
  } do
    assert_quiet(Muro.Emit.emit_module(MuroF32Pure, pure, path: pure_path))
    assert_quiet(Muro.Emit.Otp.render(pure, "pure"))
    assert_quiet(Muro.Emit.Node.render(pure, "pure", :a))
    assert_quiet(Muro.Emit.FamilyOutline.json(pure))
    assert_quiet(Muro.Emit.FamilyOutline.mermaid(pure))
    assert_quiet(Muro.Emit.Pytest.render(pure_path, pure))
    assert_quiet(Muro.Emit.RustTest.render(pure_path, pure))
    assert_quiet(Muro.Emit.CSharpTest.render(pure_path, pure))
    assert_quiet(Muro.Emit.ExUnitSuite.render(pure_path, MuroF32PureTest, pure))

    elx = Muro.Emit.emit_module(MuroF32Mixed, mixed, path: mixed_path)
    assert elx =~ "ping"
    assert_quiet(elx)

    # A session with no conformance is the generic server. The operator
    # is not a step.
    assert_quiet(Muro.Emit.Otp.render(mixed, "mixed"))
  end

  test "wgsl still emits the element kernel", %{pure_path: path} do
    assert {:ok, text} = Muro.emit_wgsl(path)
    assert text =~ "array<f32>"
  end

  test "an imported data declaration does not carry the entry operator" do
    dir = tmp_dir!()

    write_src!(dir, "lib.muro", """
    data Tag : Type where
      tag : Tag

    def widen : run Π (x : F32) → F32 :=
      λ (x : F32) → fadd x (f32 1.0)
    """)

    path =
      write_src!(dir, "entry.muro", """
      import "lib.muro"

      def scale : run Π (x : F32) → F32 :=
        λ (x : F32) → fmul x (f32 2.0)
      """)

    book = load!(path)
    assert {:error, "c:machine in scale (fmul)"} = Muro.Emit.F32Refuse.prepare(book, :c)
    refute Muro.Emit.F32Refuse.carry?(book)
  end

  test "a carried operator run beside an imported uncarried one keeps the kept runs" do
    dir = tmp_dir!()

    write_src!(dir, "lib.muro", """
    def widen : run Π (x : F32) → F32 :=
      λ (x : F32) → fadd x (f32 1.0)
    """)

    path =
      write_src!(dir, "entry.muro", """
      import "lib.muro"

      session ping := recv Nat (send Nat end)

      def add1 : run Π (x : F32) → F32 :=
        λ (x : F32) → fadd x (f32 1.0)

      def keepme : run Π (x : Nat) → Nat :=
        λ (x : Nat) → suc x
      """)

    book = load!(path)
    refute Muro.Emit.F32Refuse.carry?(book)
    assert Muro.Emit.F32Refuse.any_carried?(book)

    # C, Rust, and Cortex-M4F emit both scalar F32 runs alongside keepme and ping.
    assert {:ok, {h, _c}} = Muro.Emit.C.render(book, "entry")
    assert h =~ "float add1(float x);"
    assert h =~ "float widen(float x);"
    assert {:ok, rs} = Muro.Emit.Rust.render(book, "entry")
    assert rs =~ "pub fn add1(x: f32) -> f32"
    assert rs =~ "pub fn widen(x: f32) -> f32"
    assert {:ok, asm_m4f} = Muro.Emit.Asm.render(book, "entry", cpu: :cortex_m4f)
    assert asm_m4f =~ ".global add1"
    assert asm_m4f =~ ".global widen"
    assert asm_m4f =~ ".global keepme"
    assert asm_m4f =~ "muro_sess_ping_init"

    # Cortex-M0 with skip_unsupported skips the F32 runs and emits keepme and the session.
    assert {:ok, asm} = Muro.Emit.Asm.render(book, "entry", skip_unsupported: true)
    assert asm =~ "@ skipped: widen:"
    assert asm =~ "@ skipped: add1:"
    assert asm =~ ".global keepme"
    assert asm =~ "muro_sess_ping_init"

    # The backends that refuse an uncarried run name the imported one.
    assert {:error, "c:machine in widen (fadd)"} = Muro.Emit.Zig.render(book, "entry")
    assert {:error, "c:machine in widen (fadd)"} = Muro.Emit.JS.render(book, "entry", path: path)
    assert {:error, "go: machine in widen (fadd)"} = Muro.Emit.Go.render(book, path, [])
    assert {:error, "lean: machine in widen (fadd)"} = Muro.Emit.Lean.render(book, path, [])
    assert {:error, "v: machine in widen (fadd)"} = Muro.Emit.V.render(book, path, [])
    assert {:error, "haskell: machine in widen (fadd)"} = Muro.Emit.Haskell.render(book, path, [])

    # Elixir omits the operator runs and keeps the other run.
    assert {:ok, elixir} = Muro.emit_file(path, MuroF32Partial)
    assert elixir =~ "# c:machine in add1 (fadd)"
    assert elixir =~ "# c:machine in widen (fadd)"
    assert elixir =~ "def keepme"
  end

  test "a kept caller of an imported uncarried operator is refused by assembly" do
    dir = tmp_dir!()

    write_src!(dir, "lib.muro", """
    def widen : run Π (x : F32) → F32 :=
      λ (x : F32) → fadd x (f32 1.0)
    """)

    path =
      write_src!(dir, "entry.muro", """
      import "lib.muro"

      session ping := recv Nat (send Nat end)

      def add1 : run Π (x : F32) → F32 :=
        λ (x : F32) → fadd x (f32 1.0)

      def caller : run Π (x : F32) → F32 :=
        λ (x : F32) → widen x
      """)

    book = load!(path)
    refute Muro.Emit.F32Refuse.carry?(book)
    assert Muro.Emit.F32Refuse.any_carried?(book)

    # F32Refuse keeps its asm caller refusal; Cortex-M0 refuses with asm:scope (no FPU),
    # while Cortex-M4F emits the scalar caller.
    assert {:error, "asm: machine in caller (fadd)"} = Muro.Emit.F32Refuse.prepare(book, :asm)
    assert {:error, "asm:scope: run add1:" <> _} = Muro.Emit.Asm.render(book, "entry")
    assert {:ok, asm_m4f} = Muro.Emit.Asm.render(book, "entry", cpu: :cortex_m4f)
    assert asm_m4f =~ ".global caller"

    # Elixir names the caller too.
    assert {:error, "c:machine in caller (fadd)"} = Muro.emit_file(path, MuroF32PartialCaller)

    # The backends that refuse an uncarried run name the imported operator.
    assert {:error, "c:machine in widen (fadd)"} = Muro.Emit.F32Refuse.prepare(book, :c)
  end

  test "a caller of a dropped operator run is refused by name" do
    dir = tmp_dir!()

    path =
      write_src!(dir, "call.muro", """
      data Tag : Type where
        tag : Tag

      def add1 : run Π (x : F32) → F32 :=
        λ (x : F32) → fadd x (f32 1.0)

      def use : run Π (x : F32) → F32 :=
        λ (x : F32) → add1 x
      """)

    book = load!(path)
    assert Muro.Emit.F32Refuse.carry?(book)
    assert {:error, "c:machine in use (fadd)"} = Muro.Emit.F32Refuse.prepare(book, :c)
    assert {:error, "c:machine in use (fadd)"} = Muro.emit_file(path, MuroF32Use)
    assert {:error, "asm:scope: run add1:" <> _} = Muro.Emit.Asm.render(book, "call")
    assert {:ok, asm_m4f} = Muro.Emit.Asm.render(book, "call", cpu: :cortex_m4f)
    assert asm_m4f =~ ".global use"

    src = Muro.Emit.emit_module(MuroF32Use, book)
    assert src =~ "# c:machine in use (fadd)"
    refute src =~ "def use"
    refute src =~ "add1("

    assert {:error, "mbi:machine in add1 (fadd)\nmbi:machine in use (fadd)"} =
             Muro.Emit.Mbi.render(book)
  end

  test "an uncarried caller is refused at the operator, and elixir names the caller" do
    dir = tmp_dir!()

    path =
      write_src!(dir, "open.muro", """
      def add1 : run Π (x : F32) → F32 :=
        λ (x : F32) → fadd x (f32 1.0)

      def use : run Π (x : F32) → F32 :=
        λ (x : F32) → add1 x
      """)

    book = load!(path)
    refute Muro.Emit.F32Refuse.carry?(book)
    assert {:error, "c:machine in add1 (fadd)"} = Muro.Emit.F32Refuse.prepare(book, :c)
    assert {:error, "c:machine in use (fadd)"} = Muro.Emit.F32Refuse.prepare(book, :elixir)

    assert {:error, "asm:scope: run add1:" <> _} = Muro.Emit.Asm.render(book, "open")
    assert {:ok, src} = Muro.Emit.Asm.render(book, "open", cpu: :cortex_m4f)
    assert src =~ ".global use"
  end

  test "a missing file is not the same file as another missing file" do
    book = [
      %{
        mode: :run,
        name: "add1",
        body: {:f32, :fadd, [{:var, "x"}]},
        type: :f32ty
      },
      %{kind: :data, name: "Tag"}
    ]

    refute Muro.Emit.F32Refuse.carry?(book)
    assert {:error, "c:machine in add1 (fadd)"} = Muro.Emit.F32Refuse.prepare(book, :c)

    filed = [
      %{
        mode: :run,
        name: "add1",
        file: "a.muro",
        body: {:f32, :fadd, []},
        type: :f32ty
      },
      %{kind: :data, name: "Tag", file: nil}
    ]

    refute Muro.Emit.F32Refuse.carry?(filed)
    refute Muro.Emit.F32Refuse.carry?([%{kind: :data, name: "Tag", file: "a.muro"}])
  end

  test "one exported operator run is the mbi line" do
    dir = tmp_dir!()

    path =
      write_src!(dir, "one.muro", """
      def saxpy : run Π (x : F32) → F32 :=
        λ (x : F32) → fadd x (f32 1.0)
      """)

    book = load!(path)
    assert {:error, "mbi:machine in saxpy (fadd)"} = Muro.Emit.Mbi.render(book)
  end

  test "deepen opens a redex under fadd and does not step the operator" do
    term =
      {:f32, :fadd,
       [
         {:app, {:lam, :affine, :nat, "n", {:su, {:var, 0}}}, {:nat, 0}},
         {:f32, {:flit, 0}, []}
       ]}

    assert {:ok, {:f32, :fadd, [{:su, {:nat, 0}}, {:f32, {:flit, 0}, []}]}} =
             Muro.Check.normalize([], term, 20)
  end

  test "a checked greduce of F32 is refused by name" do
    path = "test/fixtures/f32_greduce.muro"
    assert {:ok, text} = Muro.emit_wgsl(path)
    assert text =~ "// refused sumf: greduce is outside the F32 fragment"
    refute text =~ "bitcast<f32>"
  end

  defp assert_kept(src, mark) do
    assert src =~ "ping"
    assert src =~ mark
    refute_float(src)
  end

  defp assert_quiet(result) do
    blob = flatten(result)
    refute_float(blob)
    refute blob =~ "fadd("
    refute blob =~ "f32::"
  end

  # A book hash is hex, so a bare "f64" matches inside it. A float
  # token is still refused.
  defp refute_float(src) do
    refute src =~ "float32"
    refute src =~ "float64"
    # A book hash is 64 hex digits. The letters f64 inside that digest are not a float type.
    refute src =~ ~r/(?<![A-Za-z0-9_])f64(?![A-Za-z0-9_])/
    refute src =~ "f32::"
    refute src =~ "bitcast<f32>"
    refute src =~ ~r/(?<![A-Za-z0-9_])float(?![A-Za-z0-9_])/
  end

  defp flatten({:ok, %{source: src}}) when is_binary(src), do: src
  defp flatten({:ok, {a, b}}), do: flatten(a) <> flatten(b)
  defp flatten({:ok, a, b}) when is_binary(a) and is_binary(b), do: a <> b
  defp flatten({:ok, a, b, c}) when is_binary(a) and is_binary(b), do: a <> b <> flatten(c)
  defp flatten({:ok, src}) when is_binary(src), do: src
  defp flatten({:error, msg}) when is_binary(msg), do: msg
  defp flatten(other), do: inspect(other)

  defp write!(name, src) do
    dir = tmp_dir!()
    path = write_src!(dir, name, src)
    {path, load!(path)}
  end

  defp tmp_dir! do
    dir = Path.join(System.tmp_dir!(), "muro-f32-refuse-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    dir
  end

  defp write_src!(dir, name, src) do
    path = Path.join(dir, name)
    File.write!(path, src)
    path
  end

  defp load!(path) do
    case Muro.Load.file(path) do
      {:ok, book} -> book
      {:error, msg} -> flunk(msg)
    end
  end
end
