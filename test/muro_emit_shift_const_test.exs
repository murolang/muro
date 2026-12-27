defmodule Muro.EmitShiftConstTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 120_000

  @src """
  def shl31 : run Π (x : U32) → U32 :=
    λ (x : U32) → shli x 31

  def shr7 : run Π (x : U8) → U8 :=
    λ (x : U8) → shri x 7

  def shr1 : run Π (x : I64) → I64 :=
    λ (x : I64) → shri x 1

  def shr63 : run Π (x : I64) → I64 :=
    λ (x : I64) → shri x 63

  def shlI : run Π (x : I64) → I64 :=
    λ (x : I64) → shli x 1

  def shr0 : run Π (x : I64) → I64 :=
    λ (x : I64) → shri x 0

  def bumpI : run Π (x : I64) → I64 :=
    λ (x : I64) → addi x (toI64 1)

  def shrCall : run Π (x : I64) → I64 :=
    λ (x : I64) → shri (bumpI x) 1

  def openSh : run Π (x : U32) → Π (n : Nat) → U32 :=
    λ (x : U32) → λ (n : Nat) → shli x n

  def oob32 : run Π (x : U32) → U32 :=
    λ (x : U32) → shli x 32

  def oobI : run Π (x : I64) → I64 :=
    λ (x : I64) → shri x 64
  """

  @const ~w(shl31 shr7 shr1 shr63 shlI shr0 shrCall)
  @tested ~w(openSh oob32 oobI)

  test "a closed shift below the width emits no width test" do
    dir = emit!(:c)
    src = File.read!(Path.join(dir, "shift.c"))

    for name <- @const do
      body = c_fun(src, name)
      refute body =~ "if", name
      refute body =~ "?", name
    end

    assert c_fun(src, "shr1") =~ "UINT64_C(0)"
    assert c_fun(src, "shr0") =~ "return (x);"
    assert length(String.split(c_fun(src, "shrCall"), "bumpI(")) == 2

    for name <- @tested do
      assert c_fun(src, name) =~ "if", name
    end
  end

  test "rust and zig keep the width test only for an open or saturated shift" do
    dir = emit!(:rust)
    src = File.read!(Path.join(dir, "shift.rs"))

    for name <- @const do
      refute rust_fun(src, name) =~ "if ", name
    end

    for name <- @tested do
      assert rust_fun(src, name) =~ "if ", name
    end

    dir = emit!(:zig)
    src = File.read!(Path.join(dir, "shift.zig"))

    for name <- @const do
      body = zig_fun(src, name)
      refute body =~ "if ", name
      refute body =~ "if(", name
    end

    for name <- @tested do
      assert zig_fun(src, name) =~ "if ", name
    end
  end

  test "c, rust, and zig agree on constant and saturated shifts" do
    assert c_run() == expected()
    assert rust_run() == :ok
    assert zig_run() == :ok
  end

  defp expected do
    """
    2147483648
    1
    -4
    -4611686018427387904
    -1
    0
    0
    -3
    8
    0
    -1
    0
    """
  end

  defp c_run do
    dir = emit!(:c)

    File.write!(Path.join(dir, "main.c"), """
    #include "shift.h"
    #include <stdio.h>
    #include <stdint.h>
    int main(void) {
      printf("%u\\n", shl31(1));
      printf("%u\\n", (unsigned)shr7(255));
      printf("%lld\\n", (long long)shr1(-8));
      printf("%lld\\n", (long long)shr1(INT64_MIN));
      printf("%lld\\n", (long long)shr63(-1));
      printf("%lld\\n", (long long)shr63(5));
      printf("%lld\\n", (long long)shlI(INT64_MIN));
      printf("%lld\\n", (long long)shr0(-3));
      printf("%u\\n", openSh(1, 3));
      printf("%u\\n", oob32(1));
      printf("%lld\\n", (long long)oobI(-5));
      printf("%lld\\n", (long long)oobI(5));
      return 0;
    }
    """)

    gcc!(dir, "shift.c", "shift.o")
    gcc!(dir, "main.c", "main.o")
    link!(dir, ~w(shift.o main.o), "shiftbin")
    run!(dir, "shiftbin")
  end

  defp rust_run do
    dir = emit!(:rust)

    File.write!(Path.join(dir, "main.rs"), """
    extern crate shift;
    fn main() {
        assert_eq!(shift::shl31(1), 2147483648u32);
        assert_eq!(shift::shr7(255), 1u8);
        assert_eq!(shift::shr1(-8), -4);
        assert_eq!(shift::shr1(i64::MIN), -4611686018427387904);
        assert_eq!(shift::shr63(-1), -1);
        assert_eq!(shift::shr63(5), 0);
        assert_eq!(shift::shlI(i64::MIN), 0);
        assert_eq!(shift::shr0(-3), -3);
        assert_eq!(shift::openSh(1, 3), 8);
        assert_eq!(shift::oob32(1), 0);
        assert_eq!(shift::oobI(-5), -1);
        assert_eq!(shift::oobI(5), 0);
        assert_eq!(shift::shl31(u32::MAX), 2147483648u32);
    }
    """)

    {lib, status} =
      System.cmd(
        rustc!(),
        ~w(--edition 2021 --crate-type lib --crate-name shift shift.rs -o libshift.rlib),
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, lib
    refute lib =~ "warning:", lib

    {bin, status} =
      System.cmd(rustc!(), ~w(--edition 2021 main.rs --extern shift=libshift.rlib -o shiftbin),
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, bin
    refute bin =~ "warning:", bin
    {ran, status} = System.cmd(Path.join(dir, "shiftbin"), [], stderr_to_stdout: true)
    assert status == 0, ran
    :ok
  end

  defp zig_run do
    dir = emit!(:zig)

    File.write!(Path.join(dir, "check.zig"), """
    const std = @import("std");
    const m = @import("shift.zig");

    test "shifts" {
        try std.testing.expectEqual(@as(u32, 2147483648), m.shl31(1));
        try std.testing.expectEqual(@as(u8, 1), m.shr7(255));
        try std.testing.expectEqual(@as(i64, -4), m.shr1(-8));
        try std.testing.expectEqual(@as(i64, -4611686018427387904), m.shr1(-9223372036854775808));
        try std.testing.expectEqual(@as(i64, -1), m.shr63(-1));
        try std.testing.expectEqual(@as(i64, 0), m.shr63(5));
        try std.testing.expectEqual(@as(i64, 0), m.shlI(-9223372036854775808));
        try std.testing.expectEqual(@as(i64, -3), m.shr0(-3));
        try std.testing.expectEqual(@as(u32, 8), m.openSh(1, 3));
        try std.testing.expectEqual(@as(u32, 0), m.oob32(1));
        try std.testing.expectEqual(@as(i64, -1), m.oobI(-5));
        try std.testing.expectEqual(@as(i64, 0), m.oobI(5));
        try std.testing.expectEqual(@as(u32, 2147483648), m.shl31(0xFFFFFFFF));
    }
    """)

    {out, status} = System.cmd(zig!(), ["test", "check.zig"], cd: dir, stderr_to_stdout: true)
    assert status == 0, out
    assert out =~ "All 1 tests passed."
    :ok
  end

  defp c_fun(src, name) do
    case Regex.run(~r/#{name}\([^;]*?\) \{\n(.*?)\n\}\n/s, src) do
      [_, body] -> body
      _ -> flunk("missing C function #{name}")
    end
  end

  defp rust_fun(src, name) do
    case Regex.run(~r/fn #{name}\([^)]*\)[^{]*\{\n(.*?)\n\}/s, src) do
      [_, body] -> body
      _ -> flunk("missing Rust function #{name}")
    end
  end

  defp zig_fun(src, name) do
    case Regex.run(~r/fn #{name}\([^)]*\)[^{]*\{\n(.*?)\n\}/s, src) do
      [_, body] -> body
      _ -> flunk("missing Zig function #{name}")
    end
  end

  defp emit!(backend) do
    dir = tmp(backend)
    path = Path.join(dir, "shift.muro")
    File.write!(path, @src)

    {:ok, files} =
      case backend do
        :c -> Muro.emit_c(path, nif: false)
        :rust -> Muro.emit_rust(path)
        :zig -> Muro.emit_zig(path)
      end

    assert Enum.all?(files, &File.regular?/1)
    dir
  end

  defp gcc!(dir, src, obj) do
    {out, status} =
      System.cmd("gcc", ~w(-Wall -Wextra -Werror -std=c11 -c) ++ [src, "-o", obj],
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
  end

  defp link!(dir, objs, bin) do
    {out, status} = System.cmd("gcc", objs ++ ["-o", bin], cd: dir, stderr_to_stdout: true)
    assert status == 0, out
  end

  defp run!(dir, bin) do
    {out, status} = System.cmd(Path.join(dir, bin), [], stderr_to_stdout: true)
    assert status == 0, out
    out
  end

  defp rustc! do
    path = System.find_executable("rustc") || Path.join(System.user_home!(), ".cargo/bin/rustc")
    assert File.regular?(path)
    path
  end

  defp zig! do
    path = System.find_executable("zig")
    assert is_binary(path)
    path
  end

  defp tmp(kind) do
    dir =
      Path.join(System.tmp_dir!(), "muro_shift_#{kind}_#{System.unique_integer([:positive])}")

    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
