defmodule Muro.EmitNatHostTest do
  use ExUnit.Case, async: false

  import Bitwise

  # Closed runs. The same integers are what Elixir returns and what the
  # C, Rust, and Zig images print. `pairv` is pred(1000000) + (2^63 - 1).
  @closed %{
    "million" => 1_000_000,
    "near" => 9_223_372_036_854_775_807,
    "top" => 18_446_744_073_709_551_615,
    "stepped" => 999_999,
    "summed" => 1_000_003,
    "pred0" => 0,
    "pred5" => 4,
    "bigger" => 1_000_000,
    "smaller" => 3,
    "gap" => 0,
    "diff" => 999_997,
    "low" => 0,
    "same" => 1,
    "high" => 2,
    "sh8" => 0,
    "shr7" => 1,
    "tou" => 1_000_000,
    "wrapped" => 1_000_000,
    "pairv" => 9_223_372_036_855_775_806,
    "twop63" => 9_223_372_036_854_775_808,
    "maxsum" => 18_446_744_073_709_551_615,
    "predtop" => 18_446_744_073_709_551_614,
    "minustop" => 18_446_744_073_709_551_614,
    "maxtop" => 18_446_744_073_709_551_615,
    "mintop" => 5,
    "cmptop" => 2,
    "boxed" => 1_000_001,
    "six" => 6
  }

  @book """
  import "std:ord.muro"

  data Box : Type where
    box : Nat → Box

  def million : run Nat := 1000000
  def near : run Nat := 9223372036854775807
  def top : run Nat := 18446744073709551615
  def stepped : run Nat :=
    match 1000000 motive (λ _ → Nat)
      | 0 => 0
      | suc k => k
  def summed : run Nat := plus 1000000 3
  def pred0 : run Nat := pred 0
  def pred5 : run Nat := pred 5
  def bigger : run Nat := max 3 1000000
  def smaller : run Nat := min 3 1000000
  def gap : run Nat := minus 3 1000000
  def diff : run Nat := minus 1000000 3
  def ctag : run Π (m : Nat) → Π (n : Nat) → Nat :=
    λ (m : Nat) → λ (n : Nat) →
      match (compare m n) motive (λ _ → Nat)
        | lt => 0
        | eq => 1
        | gt => 2
  def low : run Nat := ctag 3 9
  def same : run Nat := ctag 9 9
  def high : run Nat := ctag 9 3
  def sh8 : run U8 := shli (toU8 1) 8
  def shr7 : run U8 := shri (toU8 128) 7
  def tou : run U64 := toU64 1000000
  def wrapped : run Nat := toNat (toU64 million)
  def pairv : run Nat := let (x, y) = (million, near) in plus (pred x) y
  def packed : run Box := box million
  def boxed : run Nat :=
    match packed motive (λ _ → Nat)
      | box n => suc n
  def dbl : run Π (n : Nat) → Nat :=
    λ (n : Nat) →
      match n motive (λ _ → Nat)
        | 0 => 0
        | suc k => suc (suc (dbl k))
  def six : run Nat := dbl 3
  def addn : run Π (a : Nat) → Π (b : Nat) → Nat :=
    λ (a : Nat) → λ (b : Nat) → plus a b
  def twop63 : run Nat := addn 4611686018427387904 4611686018427387904
  def maxsum : run Nat := addn 9223372036854775807 9223372036854775808
  def predtop : run Nat := pred top
  def minustop : run Nat := minus top 1
  def maxtop : run Nat := max top 5
  def mintop : run Nat := min top 5
  def cmptop : run Nat := ctag top near
  def boom : run Π (w : U64) → Nat :=
    λ (w : U64) → suc (toNat w)
  def bump : run Π (n : Nat) → Nat :=
    λ (n : Nat) → plus n 1
  def back : run Π (w : U64) → Nat :=
    λ (w : U64) → toNat (asI64 w)
  """

  @top 18_446_744_073_709_551_615

  @tag timeout: 300_000
  test "C, Rust, and Zig agree with Elixir on large nats, and overflow traps" do
    dir = tmp_dir()
    path = Path.join(dir, "nat.muro")
    File.write!(path, @book)

    elixir = elixir_values!(path)
    assert elixir.closed == @closed
    assert elixir.back == @top
    assert elixir.boom == @top + 1
    assert elixir.bump == @top + 1
    assert elixir.halves == @top + 1
    assert elixir.maxes == 2 * @top

    c_ok!(dir, path)
    rust_ok!(dir)
    zig_ok!(dir)

    # `halves` is 2^63 + 2^63 and `maxes` is (2^64 - 1) + (2^64 - 1): a
    # sum that overflows with neither argument at the maximum, and one
    # that overflows with both.
    c = c_probe!(dir)
    rs = rust_probe!(dir)
    zg = zig_probe!(dir)

    for mode <- ["boom", "bump", "halves", "maxes"] do
      {_out, status} = c.(mode)
      assert status != 0, mode
      {out, status} = rs.(mode)
      assert status != 0 and out =~ "muro Nat overflow", mode
      {out, status} = zg.(mode)
      assert status != 0 and out =~ "muro Nat overflow", mode
    end

    # One below the overflow is a sum, not a trap.
    for mode <- ["below", "split"], probe <- [c, rs, zg] do
      assert {out, 0} = probe.(mode)
      assert String.trim(out) == Integer.to_string(@top), mode
    end
  end

  test "a numeral above 2^64 - 1 is refused by C, Rust, and Zig" do
    dir = tmp_dir()
    path = Path.join(dir, "wide.muro")
    File.write!(path, "def wide : run Nat := 18446744073709551616\n")
    reason = Muro.Emit.NatPrim.numeral_error()
    assert Muro.emit_c(path, nif: false) == {:error, reason}
    assert Muro.emit_rust(path) == {:error, reason}
    assert Muro.emit_zig(path) == {:error, reason}
  end

  test "assembly still builds a numeral as a Peano chain" do
    dir = tmp_dir()
    path = Path.join(dir, "two.muro")
    File.write!(path, "def two : run Nat := 2\n")
    assert {:ok, [s]} = Muro.emit_asm(path)
    asm = File.read!(s)
    assert asm =~ "  ldr r0, =muro_zero_obj\n  bl muro_suc\n  bl muro_suc"
    assert {:ok, [_h, c]} = Muro.emit_c(path, nif: false)
    source = File.read!(c)
    assert source =~ "(muro__nat)UINT64_C(2)"
    refute source =~ "muro__suc(muro__suc"
  end

  defp elixir_values!(path) do
    mod = Module.concat(NatHost, "N#{System.unique_integer([:positive])}")
    {:ok, source} = Muro.emit_file(path, mod)
    [{^mod, _bin}] = Code.compile_string(source)
    call = fn name, args -> apply(mod, name, args) end

    closed =
      Map.new(@closed, fn {name, _} ->
        {name, call.(String.to_atom(name), [])}
      end)

    %{
      closed: closed,
      back: call.(:back, [@top]),
      boom: call.(:boom, [@top]),
      bump: call.(:bump, [@top]),
      halves: call.(:addn, [1 <<< 63, 1 <<< 63]),
      maxes: call.(:addn, [@top, @top])
    }
  end

  defp c_ok!(dir, path) do
    assert {:ok, [_h, c]} = Muro.emit_c(path, nif: false)

    checks =
      Enum.map_join(@closed, "\n", fn {name, n} ->
        ~s|  check("#{name}", #{name}(), #{n}ull);|
      end)

    File.write!(Path.join(dir, "main.c"), """
    #include "nat.h"
    #include <stdint.h>
    #include <stdio.h>
    #include <string.h>
    #include <inttypes.h>

    static int fails;

    static void check(const char *name, uint64_t got, uint64_t want) {
      if (got != want) {
        fprintf(stderr, "FAIL %s: got %" PRIu64 " want %" PRIu64 "\\n", name, got, want);
        fails++;
      }
    }

    int main(void) {
    #{checks}
      check("back", back(UINT64_MAX), UINT64_MAX);
      check("back0", back(0), 0ull);
      if (fails) return 1;
      printf("OK\\n");
      return 0;
    }
    """)

    cc!(dir, ["-O2", "nat.c", "main.c", "-o", "nat_bin"])
    {out, status} = System.cmd(Path.join(dir, "nat_bin"), [], stderr_to_stdout: true)
    assert status == 0, out
    assert out == "OK\n"
    File.read!(c)
  end

  # One binary per backend runs a mode named on its command line: four
  # overflows, and two sums that stop one short of overflow.
  defp c_probe!(dir) do
    File.write!(Path.join(dir, "probe.c"), """
    #include "nat.h"
    #include <inttypes.h>
    #include <stdint.h>
    #include <stdio.h>
    #include <string.h>
    int main(int argc, char **argv) {
      const char *m = argc > 1 ? argv[1] : "";
      uint64_t half = UINT64_C(1) << 63;
      if (strcmp(m, "bump") == 0) (void)bump(UINT64_MAX);
      else if (strcmp(m, "boom") == 0) (void)boom(UINT64_MAX);
      else if (strcmp(m, "halves") == 0) (void)addn(half, half);
      else if (strcmp(m, "maxes") == 0) (void)addn(UINT64_MAX, UINT64_MAX);
      else if (strcmp(m, "below") == 0) printf("%" PRIu64 "\\n", (uint64_t)addn(UINT64_MAX - 1, 1));
      else if (strcmp(m, "split") == 0) printf("%" PRIu64 "\\n", (uint64_t)addn(half, half - 1));
      return 0;
    }
    """)

    cc!(dir, ["-O2", "nat.c", "probe.c", "-o", "probe_c"])
    fn mode -> System.cmd(Path.join(dir, "probe_c"), [mode], stderr_to_stdout: true) end
  end

  defp rust_probe!(dir) do
    File.write!(Path.join(dir, "probe.rs"), """
    #[path = "nat.rs"]
    mod nat;

    fn main() {
        let mode = std::env::args().nth(1).unwrap_or_default();
        let half: u64 = 1 << 63;
        match mode.as_str() {
            "bump" => { let _ = nat::bump(u64::MAX); }
            "boom" => { let _ = nat::boom(u64::MAX); }
            "halves" => { let _ = nat::addn(half, half); }
            "maxes" => { let _ = nat::addn(u64::MAX, u64::MAX); }
            "below" => println!("{}", nat::addn(u64::MAX - 1, 1)),
            "split" => println!("{}", nat::addn(half, half - 1)),
            _ => {}
        }
    }
    """)

    rustc!(dir, ["-O", "--edition", "2021", "-D", "warnings", "probe.rs", "-o", "probe_rs"])
    fn mode -> System.cmd(Path.join(dir, "probe_rs"), [mode], stderr_to_stdout: true) end
  end

  defp zig_probe!(dir) do
    File.write!(Path.join(dir, "probe.zig"), """
    const std = @import("std");
    const m = @import("nat.zig");

    pub fn main() !void {
        var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var args = std.process.args();
        _ = args.next();
        const mode = args.next() orelse "";
        const max = std.math.maxInt(u64);
        const half: u64 = @as(u64, 1) << 63;
        if (std.mem.eql(u8, mode, "bump")) {
            _ = try m.bump(a, max);
        } else if (std.mem.eql(u8, mode, "boom")) {
            _ = try m.boom(a, max);
        } else if (std.mem.eql(u8, mode, "halves")) {
            _ = try m.addn(a, half, half);
        } else if (std.mem.eql(u8, mode, "maxes")) {
            _ = try m.addn(a, max, max);
        } else if (std.mem.eql(u8, mode, "below")) {
            std.debug.print("{d}\\n", .{try m.addn(a, max - 1, 1)});
        } else if (std.mem.eql(u8, mode, "split")) {
            std.debug.print("{d}\\n", .{try m.addn(a, half, half - 1)});
        }
    }
    """)

    {compiled, status} =
      System.cmd(zig!(), ["build-exe", "-O", "ReleaseFast", "probe.zig", "-femit-bin=probe_zig"],
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, compiled
    fn mode -> System.cmd(Path.join(dir, "probe_zig"), [mode], stderr_to_stdout: true) end
  end

  defp rust_ok!(dir) do
    assert {:ok, [rs]} = Muro.emit_rust(Path.join(dir, "nat.muro"))

    checks =
      Enum.map_join(@closed, "\n", fn {name, n} ->
        cast = if name in ["sh8", "shr7"], do: " as u64", else: ""
        ~s|    check("#{name}", nat::#{name}()#{cast}, #{n});|
      end)

    File.write!(Path.join(dir, "main.rs"), """
    #[path = "nat.rs"]
    mod nat;

    fn check(name: &str, got: u64, want: u64) {
        if got != want {
            panic!("FAIL {name}: got {got} want {want}");
        }
    }

    fn main() {
    #{checks}
        check("back", nat::back(u64::MAX), u64::MAX);
        check("back0", nat::back(0), 0);
        println!("OK");
    }
    """)

    rustc!(dir, ["-O", "--edition", "2021", "-D", "warnings", "main.rs", "-o", "nat_rs"])
    {out, status} = System.cmd(Path.join(dir, "nat_rs"), [], stderr_to_stdout: true)
    assert status == 0, out
    assert out == "OK\n"
    File.read!(rs)
  end

  defp zig_ok!(dir) do
    assert {:ok, [zg]} = Muro.emit_zig(Path.join(dir, "nat.muro"))

    checks =
      Enum.map_join(@closed, "\n", fn {name, n} ->
        got =
          if name in ["sh8", "shr7"],
            do: "@as(u64, try m.#{name}(a))",
            else: "try m.#{name}(a)"

        ~s|    try check("#{name}", #{got}, #{n});|
      end)

    File.write!(Path.join(dir, "check.zig"), """
    const std = @import("std");
    const m = @import("nat.zig");

    fn check(name: []const u8, got: u64, want: u64) !void {
        if (got != want) {
            std.debug.print("FAIL {s}: got {d} want {d}\\n", .{ name, got, want });
            return error.Mismatch;
        }
    }

    test "nats" {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
    #{checks}
        try check("back", try m.back(a, std.math.maxInt(u64)), std.math.maxInt(u64));
        try check("back0", try m.back(a, 0), 0);
    }
    """)

    {out, status} = System.cmd(zig!(), ["test", "check.zig"], cd: dir, stderr_to_stdout: true)
    assert status == 0, out
    assert out =~ "All 1 tests passed."
    File.read!(zg)
  end

  defp cc!(dir, args) do
    {out, status} =
      System.cmd("cc", ~w(-Wall -Wextra -Werror -std=c11) ++ args,
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
  end

  defp rustc!(dir, args) do
    {out, status} = System.cmd(rustc_bin(), args, cd: dir, stderr_to_stdout: true)
    assert status == 0, out
    refute out =~ "warning:", out
  end

  defp rustc_bin do
    path =
      System.find_executable("rustc") ||
        Path.join(System.user_home!(), ".cargo/bin/rustc")

    assert File.regular?(path), "rustc not found"
    path
  end

  defp zig! do
    path = System.find_executable("zig")
    assert is_binary(path), "zig not found"
    path
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_nat_host_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
