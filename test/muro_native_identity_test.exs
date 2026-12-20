defmodule Muro.NativeIdentityTest do
  use ExUnit.Case, async: true

  @books ~w(ping bytes half_ok fnv_slice)

  for stem <- @books do
    @stem stem

    # The C, Rust, Zig, Elixir, and JavaScript images are the recorded
    # bytes. Assembly may group a byte literal into its own COMDAT.
    test "#{stem} emit matches the recorded native image" do
      stem = @stem
      path = "examples/#{stem}.muro"
      dir = Path.join("test/fixtures/native-main", stem)
      {:ok, book} = Muro.Load.file(path)
      book = Muro.Prelude.for_emit(book)

      assert {:ok, header, source, _sigs} = Muro.Emit.C.prepare(book, stem, path: path)
      assert File.read!(Path.join(dir, stem <> ".h")) == header
      assert File.read!(Path.join(dir, stem <> ".c")) == source

      assert {:ok, rs} = Muro.Emit.Rust.render(book, stem)
      assert File.read!(Path.join(dir, stem <> ".rs")) == rs

      assert {:ok, zg} = Muro.Emit.Zig.render(book, stem)
      assert File.read!(Path.join(dir, stem <> ".zig")) == zg

      elixir = Muro.Emit.emit_module(Module.concat([Macro.camelize(stem)]), book, path: path)
      assert File.read!(Path.join(dir, stem <> ".ex.golden")) == elixir

      assert {:ok, js, dts} = Muro.Emit.JS.render(book, stem, path: path)
      assert File.read!(Path.join(dir, stem <> ".mjs")) == js
      assert File.read!(Path.join(dir, stem <> ".d.ts")) == dts
      assert File.read!(Path.join(dir, stem <> ".d.mts")) == dts

      case Muro.Emit.Asm.render(book, stem) do
        {:ok, s} ->
          assert File.read!(Path.join(dir, stem <> ".s")) == s

        {:error, "asm:scope" <> _} ->
          refute File.regular?(Path.join(dir, stem <> ".s"))

        other ->
          flunk(inspect(other))
      end
    end
  end
end
