defmodule Muro.EmitWordKindTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 180_000

  @words "test/fixtures/word_kind_435.muro"
  @params "test/fixtures/word_kind_params.muro"

  # Closed runs. Each one matches a constructor field and uses that
  # field as a word operand. The host answer is the integer the run
  # returns.
  @closed [
    yes64: 1,
    no64: 0,
    nadaL: 0,
    nadaR: 0,
    less8: 1,
    notLess8: 0,
    add8: 4,
    sub8: 4,
    mul8: 6,
    and8: 3,
    not8: 255,
    shl8: 2,
    shr8: 2,
    div8: 4,
    rem8: 2,
    cadd8: 4,
    le32: 1,
    gt32: 0,
    eqI: 1,
    neI: 0,
    gapYes: 1,
    gapNo: 0,
    mixEq: 1,
    optEq: 1,
    optNo: 0,
    optNone64: 1
  ]

  test "check accepts constructor-bound words, and Elixir runs them" do
    assert Muro.check_file(@words) == :ok
    mod = elixir!(@words, WordKind435)

    assert mod.mismo({:valor, 7}, {:valor, 7}) == true
    assert mod.mismo({:valor, 7}, {:valor, 8}) == false
    assert mod.mismo(:nada, {:valor, 1}) == false
    assert mod.mismo({:valor, 1}, :nada) == false

    for {name, want} <- @closed do
      assert apply(mod, name, []) == want, "#{name}"
    end
  end

  test "a parameter, an index, and a let-bound pair supply the word kind" do
    assert Muro.check_file(@params) == :ok
    mod = elixir!(@params, WordKindParams)

    assert mod.wrapYes() == 1
    assert mod.wrapNo() == 0
    assert mod.famYes() == 1
    assert mod.famNo() == 0
    assert mod.tokYes() == 1
    assert mod.tokNo() == 0
    assert mod.pairEq() == 1
    assert mod.pairNo() == 0
  end

  test "a word hidden by a spec alias is reported with its source position" do
    dir = tmp("alias")

    path = Path.join(dir, "alias.muro")

    File.write!(path, """
    def Width : spec Type := U64

    data Alias : Type where
      a : Π (+ x : Width) → Alias

    def bad : run Π (+ r : Alias) → WBool :=
      λ (+ r : Alias) →
        match r motive (λ _ → WBool)
          | a x => eqi x x
    """)

    assert Muro.check_file(path) == :ok

    assert {:error, "6:1: bad: eqi needs a fixed-width word"} =
             Muro.emit_file(path, WordKindAlias)
  end

  test "C runs the same closed answers" do
    dir = emit_copy!("c")
    assert {:ok, [h, c]} = Muro.emit_c(Path.join(dir, "words.muro"), nif: false)
    assert File.regular?(h)
    assert File.regular?(c)

    File.write!(Path.join(dir, "main.c"), c_main())
    assert :ok = gcc!(dir, "main.c", "main")
    assert run!(dir, "main") == "OK\n"
  end

  test "Rust runs the same closed answers" do
    dir = emit_copy!("rs")
    assert {:ok, [rs]} = Muro.emit_rust(Path.join(dir, "words.muro"))
    assert File.regular?(rs)
    File.write!(Path.join(dir, "main.rs"), rust_main())
    assert :ok = rustc_lib!(dir, "words")
    assert :ok = rustc_bin!(dir, "main.rs", "main", ["words"])
    assert run!(dir, "main") == "OK\n"
  end

  test "Zig runs the same closed answers" do
    dir = emit_copy!("zig")
    assert {:ok, [zig]} = Muro.emit_zig(Path.join(dir, "words.muro"))
    assert File.regular?(zig)
    File.write!(Path.join(dir, "check.zig"), zig_main())
    assert :ok = zig_test!(dir)
  end

  defp elixir!(path, mod) do
    assert {:ok, src} = Muro.emit_file(path, mod)

    on_exit(fn ->
      :code.delete(mod)
      :code.purge(mod)
    end)

    [{^mod, _}] = Code.compile_string(src)
    mod
  end

  defp emit_copy!(tag) do
    dir = tmp(tag)
    File.cp!(@words, Path.join(dir, "words.muro"))
    dir
  end

  defp tmp(tag) do
    dir = Path.join(System.tmp_dir!(), "muro_wk_#{tag}_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end

  defp gcc!(dir, src, bin) do
    {out, status} =
      System.cmd("cc", ~w(-Wall -Wextra -Werror -std=c11) ++ [src, "-o", bin],
        cd: dir,
        stderr_to_stdout: true
      )

    if status == 0, do: :ok, else: flunk(out)
  end

  defp rustc_bin do
    path =
      System.find_executable("rustc") ||
        Path.join(System.user_home!(), ".cargo/bin/rustc")

    assert File.regular?(path)
    path
  end

  defp rustc_lib!(dir, name) do
    {out, status} =
      System.cmd(
        rustc_bin(),
        ~w(--edition 2021 --crate-type lib --crate-name) ++
          [name, "#{name}.rs", "-o", "lib#{name}.rlib"],
        cd: dir,
        stderr_to_stdout: true
      )

    cond do
      status != 0 -> flunk(out)
      out =~ "warning:" -> flunk(out)
      true -> :ok
    end
  end

  defp rustc_bin!(dir, src, bin, crates) do
    args =
      ~w(--edition 2021) ++
        [src, "-o", bin] ++
        Enum.flat_map(crates, fn name -> ["--extern", "#{name}=lib#{name}.rlib"] end)

    {out, status} = System.cmd(rustc_bin(), args, cd: dir, stderr_to_stdout: true)

    cond do
      status != 0 -> flunk(out)
      out =~ "warning:" -> flunk(out)
      true -> :ok
    end
  end

  defp zig_bin do
    path = System.find_executable("zig")
    assert is_binary(path)
    path
  end

  defp zig_test!(dir) do
    {out, status} = System.cmd(zig_bin(), ["test", "check.zig"], cd: dir, stderr_to_stdout: true)
    if status == 0, do: :ok, else: flunk(out)
  end

  defp run!(dir, bin) do
    {out, status} = System.cmd(Path.join(dir, bin), [], cd: dir, stderr_to_stdout: true)
    if status == 0, do: out, else: flunk(out)
  end

  defp checks do
    Enum.map_join(@closed, "\n", fn {name, want} ->
      ~s|  if (#{name}() != #{want}) return bad("#{name}", #{name}());|
    end)
  end

  defp c_main do
    """
    #include <stdio.h>
    #include <stdlib.h>
    #include <stdint.h>
    #define muro__ALLOC(n) malloc(n)
    #include "words.c"
    static int bad(const char *m, uint64_t g) {
      fprintf(stderr, "%s got %llu\\n", m, (unsigned long long)g);
      return 1;
    }
    int main(void) {
    #{checks()}
      printf("OK\\n");
      return 0;
    }
    """
  end

  defp rust_main do
    rows =
      Enum.map_join(@closed, "\n", fn {name, want} ->
        ~s|        ("#{name}", words::#{name}(), #{want}u64),|
      end)

    """
    fn main() {
        let vals = [
    #{rows}
        ];
        for (name, got, want) in vals {
            if got != want {
                panic!("{name} got {got} want {want}");
            }
        }
        println!("OK");
    }
    """
  end

  # A closed run that builds a value takes the allocator. A run Zig
  # folds to a constant does not.
  defp zig_main do
    """
    const std = @import("std");
    const words = @import("words.zig");

    test "constructor word fields" {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();

        try std.testing.expectEqual(@as(u64, 1), try words.yes64(a));
        try std.testing.expectEqual(@as(u64, 0), try words.no64(a));
        try std.testing.expectEqual(@as(u64, 0), words.nadaL());
        try std.testing.expectEqual(@as(u64, 0), try words.nadaR(a));
        try std.testing.expectEqual(@as(u64, 1), try words.less8(a));
        try std.testing.expectEqual(@as(u64, 0), try words.notLess8(a));
        try std.testing.expectEqual(@as(u64, 4), try words.add8(a));
        try std.testing.expectEqual(@as(u64, 4), try words.sub8(a));
        try std.testing.expectEqual(@as(u64, 6), try words.mul8(a));
        try std.testing.expectEqual(@as(u64, 3), try words.and8(a));
        try std.testing.expectEqual(@as(u64, 255), try words.not8(a));
        try std.testing.expectEqual(@as(u64, 2), try words.shl8(a));
        try std.testing.expectEqual(@as(u64, 2), try words.shr8(a));
        try std.testing.expectEqual(@as(u64, 4), try words.div8(a));
        try std.testing.expectEqual(@as(u64, 2), try words.rem8(a));
        try std.testing.expectEqual(@as(u64, 4), try words.cadd8(a));
        try std.testing.expectEqual(@as(u64, 1), try words.le32(a));
        try std.testing.expectEqual(@as(u64, 0), try words.gt32(a));
        try std.testing.expectEqual(@as(u64, 1), try words.eqI(a));
        try std.testing.expectEqual(@as(u64, 0), try words.neI(a));
        try std.testing.expectEqual(@as(u64, 1), try words.gapYes(a));
        try std.testing.expectEqual(@as(u64, 0), try words.gapNo(a));
        try std.testing.expectEqual(@as(u64, 1), try words.mixEq(a));
        try std.testing.expectEqual(@as(u64, 1), try words.optEq(a));
        try std.testing.expectEqual(@as(u64, 0), words.optNo());
        try std.testing.expectEqual(@as(u64, 1), words.optNone64());
    }
    """
  end
end
