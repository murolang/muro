defmodule Muro.EmitCtTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 300_000

  # Ordinary host ordering is the oracle. The scan reads emitted text.
  # The book states what that does not prove.

  @u32 [0, 1, 2, 7, 255, 256, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF]
  @u64 [
    0,
    1,
    2,
    0xFFFFFFFF,
    0x100000000,
    0x7FFFFFFFFFFFFFFF,
    0x8000000000000000,
    0xFFFFFFFFFFFFFFFF
  ]
  @i64 [0, 1, -1, 2, -2, 42, -42, 9_223_372_036_854_775_807, -9_223_372_036_854_775_808]
  @i64_min -9_223_372_036_854_775_808
  @i64_max 9_223_372_036_854_775_807
  @mask64 0xFFFFFFFFFFFFFFFF

  @vecs [
    {"s2", [9, 3]},
    {"s2", [3, 9]},
    {"s2", [4, 4]},
    {"s4", [3, 1, 4, 2]},
    {"s4", [5, 5, 5, 4]},
    {"s4", [0, 0xFFFFFFFF, 0x80000000, 1]},
    {"s8", [7, 6, 5, 4, 3, 2, 1, 0]},
    {"s8", [0xFFFFFFFF, 0, 1, 2, 3, 4, 5, 6]},
    {"s8", [5, 5, 5, 5, 5, 5, 5, 5]},
    {"s8", [8, 1, 7, 2, 6, 3, 5, 4]}
  ]

  @cond ~r/^[ \t]+(?:beq|bne|bhs|blo|bcs|bcc|bmi|bpl|bhi|bls|bge|blt|bgt|ble|cbz|cbnz|cmp)(?:\.n|\.w)?(?:\s|$)/m
  @bare ~r/^[ \t]+b(?:\.n|\.w)?[ \t]+\S/m

  @ct ~w(
    ctGtBitU8 ctMaskU8 ctSelectU8 ctMinU8 ctMaxU8 ctCswapU8
    ctGtBitU32 ctMaskU32 ctSelectU32 ctMinU32 ctMaxU32 ctCswapU32
    ctGtBitU64 ctMaskU64 ctSelectU64 ctMinU64 ctMaxU64 ctCswapU64
    ctGtBitI64 ctMaskI64 ctSelectI64 ctMinI64 ctMaxI64 ctCswapI64
  )

  @linker """
  ENTRY(Reset_Handler)

  MEMORY
  {
    FLASH (rx) : ORIGIN = 0x00000000, LENGTH = 256K
    RAM (rwx)  : ORIGIN = 0x20000000, LENGTH = 16K
  }

  SECTIONS
  {
    .text : {
      KEEP(*(.vectors))
      *(.text*)
      *(.rodata*)
      . = ALIGN(4);
    } > FLASH

    .bss : {
      . = ALIGN(4);
      __bss_start = .;
      *(.bss*)
      *(COMMON)
      . = ALIGN(4);
      __bss_end = .;
    } > RAM

    _stack_top = ORIGIN(RAM) + LENGTH(RAM);
  }
  """

  test "emitted compare-exchange has no data branch" do
    dir = emit!(~w(c rust zig asm))
    c = File.read!(Path.join(dir, "ct.c"))
    rs = File.read!(Path.join(dir, "ct.rs"))
    zig = File.read!(Path.join(dir, "ct.zig"))
    asm = File.read!(Path.join(dir, "ct.s"))

    for name <- @ct do
      body = fun_body(c, name)
      refute_compare(body, name)
      refute body =~ "switch", name
      refute body =~ "match", name
    end

    for name <- step_names(c, ~r/step[48]zu[0-9]+/) ++ ~w(sort2 sort4 sort8) do
      refute_compare(fun_body(c, name), name)
    end

    refute rs =~ " if "
    refute rs =~ "switch"

    for name <- @ct ++ step_names(rs, ~r/step[48]zu[0-9]+/) ++ ~w(sort2 sort4 sort8) do
      refute_compare(fun_body(rs, name), name)
    end

    assert Regex.scan(~r/\bif\b/, zig) == [["if"]]
    assert zig =~ "if (muro__s[1] != 0)"

    for name <- @ct do
      body = fun_body(zig, name)
      refute body =~ "if", name
      refute body =~ "switch", name
      refute_compare(body, name)
    end

    for name <- step_names(zig, ~r/step[48]zu[0-9]+/) ++ ~w(sort2 sort4 sort8) do
      body = fun_body(zig, name)
      refute body =~ "if", name
      refute_compare(body, name)
    end

    assert asm =~ "lsrs r0, r0, #31"
    assert asm =~ "bl ctCswapU32"
    refute Regex.match?(@cond, asm), "conditional branch in ct.s"
    refute Regex.match?(@bare, asm), "bare branch in ct.s"
  end

  test "c, rust, and zig agree with ordinary ordering" do
    dir = emit!(~w(c rust zig))
    want = expected()
    assert c_run(dir) == want
    assert rust_run(dir) == want
    assert zig_run(dir) == want
  end

  test "cortex-m0 assembly matches a sample of the same values" do
    dir = emit!(~w(asm))
    out = run_asm!(dir, qemu_main())
    assert String.replace(out, "\r", "") == qemu_expected()
  end

  defp expected do
    lines =
      [
        "u8 #{u8_sum()}",
        "u32 #{fold_pairs(@u32, &>/2, &mask(:u32, &1))}",
        "u64 #{fold_pairs(@u64, &>/2, &mask(:u64, &1))}",
        "i64 #{fold_pairs(@i64, &>/2, &mask(:i64, &1))}",
        "mask0 0 0 0 0",
        "mask1 255 4294967295 18446744073709551615 -1",
        "sort01 #{sort01_sum()}"
      ] ++ Enum.map(@vecs, &vec_line/1)

    Enum.join(lines, "\n") <> "\n"
  end

  defp qemu_expected do
    lines = [
      "00000001",
      "00000003",
      "00000000",
      "00000001",
      "00000009",
      "00000007",
      "00000001",
      "FFFFFFFF",
      "00000001",
      "00000003",
      "00000001",
      "00000002",
      "00000003",
      "00000004",
      "FFFFFFFF",
      "FFFFFFFF",
      "00000005",
      "00000000",
      "00000000",
      "80000000",
      "FFFFFFFF",
      "FFFFFFFF",
      "00000001",
      "00000000",
      "00000000",
      "00000000",
      "FFFFFFFF",
      "FFFFFFFF",
      "00000001",
      "00000000",
      "FFFFFFFF",
      "FFFFFFFF"
    ]

    Enum.join(lines, "\n") <> "\n"
  end

  defp u8_sum, do: fold_pairs(Enum.to_list(0..255), &>/2, &mask(:u8, &1))

  defp fold_pairs(values, compare, mask_of) do
    Enum.reduce(values, 0, fn a, s ->
      Enum.reduce(values, s, fn b, s ->
        gt = if compare.(a, b), do: 1, else: 0
        lo = if compare.(a, b), do: b, else: a
        hi = if compare.(a, b), do: a, else: b

        s
        |> mix(gt)
        |> mix(bits(lo))
        |> mix(bits(hi))
        |> mix(bits(lo))
        |> mix(bits(hi))
        |> mix(bits(hi))
        |> mix(mask_of.(gt))
      end)
    end)
  end

  defp sort01_sum do
    Enum.reduce([2, 4, 8], 0, fn n, s ->
      last = Bitwise.bsl(1, n) - 1

      Enum.reduce(0..last, s, fn m, s ->
        lanes = for i <- 0..(n - 1), do: Bitwise.band(Bitwise.bsr(m, i), 1)
        Enum.reduce(Enum.sort(lanes), mix(s, n), fn lane, s -> mix(s, lane) end)
      end)
    end)
  end

  defp mask(:u8, 1), do: 255
  defp mask(:u8, 0), do: 0
  defp mask(:u32, 1), do: 0xFFFFFFFF
  defp mask(:u32, 0), do: 0
  defp mask(:u64, 1), do: @mask64
  defp mask(:u64, 0), do: 0
  defp mask(:i64, 1), do: @mask64
  defp mask(:i64, 0), do: 0

  defp mix(s, v), do: Bitwise.band(s * 131 + v, @mask64)
  defp bits(n) when n < 0, do: Bitwise.band(n + Bitwise.bsl(1, 64), @mask64)
  defp bits(n), do: n

  defp vec_line({tag, xs}) do
    "#{tag} #{Enum.join(xs, " ")} = #{Enum.join(Enum.sort(xs), " ")}"
  end

  defp c_run(dir) do
    File.write!(Path.join(dir, "main.c"), c_driver())
    gcc!(dir, "ct.c", "ct.o")
    gcc!(dir, "main.c", "main.o")
    link!(dir, ~w(ct.o main.o), "ctbin")
    run!(dir, "ctbin")
  end

  defp rust_run(dir) do
    File.write!(Path.join(dir, "main.rs"), rust_driver())

    {lib, status} =
      System.cmd(
        rustc!(),
        ~w(--edition 2021 --crate-type lib --crate-name ct ct.rs -o libct.rlib),
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, lib
    refute lib =~ "warning:", lib

    {bin, status} =
      System.cmd(rustc!(), ~w(--edition 2021 -D warnings main.rs --extern ct=libct.rlib -o ctbin),
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, bin
    run!(dir, "ctbin")
  end

  defp zig_run(dir) do
    File.write!(Path.join(dir, "main.zig"), zig_driver())

    {compiled, status} =
      System.cmd(zig!(), ["build-exe", "main.zig", "-femit-bin=ctbin"],
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, compiled
    run!(dir, "ctbin")
  end

  defp c_driver do
    """
    #include "ct.h"
    #include <stdio.h>
    #include <stdint.h>

    static uint64_t mix(uint64_t s, uint64_t v) { return s * 131u + v; }

    static uint64_t u8_sum(void) {
      uint64_t s = 0;
      unsigned a, b;
      for (a = 0; a < 256; a++) {
        for (b = 0; b < 256; b++) {
          uint8_t ua = (uint8_t)a;
          uint8_t ub = (uint8_t)b;
          uint8_t gt = ctGtBitU8(ua, ub);
          uint8_t lo = ctMinU8(ua, ub);
          uint8_t hi = ctMaxU8(ua, ub);
          SwapU8 sw = ctCswapU8(ua, ub);
          uint8_t sel = ctSelectU8(gt, ua, ub);
          uint8_t mk = ctMaskU8(gt);
          s = mix(s, gt);
          s = mix(s, lo);
          s = mix(s, hi);
          s = mix(s, sw.muro__as.swapU8.muro__f_0);
          s = mix(s, sw.muro__as.swapU8.muro__f_1);
          s = mix(s, sel);
          s = mix(s, mk);
        }
      }
      return s;
    }

    static uint64_t u32_sum(void) {
      static const uint32_t xs[] = {#{Enum.map_join(@u32, ", ", &"#{&1}u")}};
      uint64_t s = 0;
      unsigned i, j;
      for (i = 0; i < sizeof(xs) / sizeof(xs[0]); i++) {
        for (j = 0; j < sizeof(xs) / sizeof(xs[0]); j++) {
          uint32_t a = xs[i], b = xs[j];
          uint32_t gt = ctGtBitU32(a, b);
          uint32_t lo = ctMinU32(a, b);
          uint32_t hi = ctMaxU32(a, b);
          SwapU32 sw = ctCswapU32(a, b);
          uint32_t sel = ctSelectU32(gt, a, b);
          uint32_t mk = ctMaskU32(gt);
          s = mix(s, gt);
          s = mix(s, lo);
          s = mix(s, hi);
          s = mix(s, sw.muro__as.swapU32.muro__f_0);
          s = mix(s, sw.muro__as.swapU32.muro__f_1);
          s = mix(s, sel);
          s = mix(s, mk);
        }
      }
      return s;
    }

    static uint64_t u64_sum(void) {
      static const uint64_t xs[] = {#{Enum.map_join(@u64, ", ", &"UINT64_C(#{&1})")}};
      uint64_t s = 0;
      unsigned i, j;
      for (i = 0; i < sizeof(xs) / sizeof(xs[0]); i++) {
        for (j = 0; j < sizeof(xs) / sizeof(xs[0]); j++) {
          uint64_t a = xs[i], b = xs[j];
          uint64_t gt = ctGtBitU64(a, b);
          uint64_t lo = ctMinU64(a, b);
          uint64_t hi = ctMaxU64(a, b);
          SwapU64 sw = ctCswapU64(a, b);
          uint64_t sel = ctSelectU64(gt, a, b);
          uint64_t mk = ctMaskU64(gt);
          s = mix(s, gt);
          s = mix(s, lo);
          s = mix(s, hi);
          s = mix(s, sw.muro__as.swapU64.muro__f_0);
          s = mix(s, sw.muro__as.swapU64.muro__f_1);
          s = mix(s, sel);
          s = mix(s, mk);
        }
      }
      return s;
    }

    static uint64_t i64_sum(void) {
      static const int64_t xs[] = {#{Enum.map_join(@i64, ", ", &c_i64/1)}};
      uint64_t s = 0;
      unsigned i, j;
      for (i = 0; i < sizeof(xs) / sizeof(xs[0]); i++) {
        for (j = 0; j < sizeof(xs) / sizeof(xs[0]); j++) {
          int64_t a = xs[i], b = xs[j];
          uint64_t gt = ctGtBitI64(a, b);
          int64_t lo = ctMinI64(a, b);
          int64_t hi = ctMaxI64(a, b);
          SwapI64 sw = ctCswapI64(a, b);
          int64_t sel = ctSelectI64(gt, a, b);
          int64_t mk = ctMaskI64(gt);
          s = mix(s, gt);
          s = mix(s, (uint64_t)lo);
          s = mix(s, (uint64_t)hi);
          s = mix(s, (uint64_t)sw.muro__as.swapI64.muro__f_0);
          s = mix(s, (uint64_t)sw.muro__as.swapI64.muro__f_1);
          s = mix(s, (uint64_t)sel);
          s = mix(s, (uint64_t)mk);
        }
      }
      return s;
    }

    static uint64_t sort01(void) {
      uint64_t s = 0;
      unsigned n, m, i;
      for (n = 2; n <= 8; n <<= 1) {
        unsigned lim = 1u << n;
        for (m = 0; m < lim; m++) {
          uint32_t lane[8] = {0, 0, 0, 0, 0, 0, 0, 0};
          for (i = 0; i < n; i++) lane[i] = (m >> i) & 1u;
          s = mix(s, n);
          if (n == 2) {
            SwapU32 r = sort2(lane[0], lane[1]);
            s = mix(s, r.muro__as.swapU32.muro__f_0);
            s = mix(s, r.muro__as.swapU32.muro__f_1);
          } else if (n == 4) {
            V4 r = sort4(lane[0], lane[1], lane[2], lane[3]);
            s = mix(s, r.muro__as.v4.muro__f_0);
            s = mix(s, r.muro__as.v4.muro__f_1);
            s = mix(s, r.muro__as.v4.muro__f_2);
            s = mix(s, r.muro__as.v4.muro__f_3);
          } else {
            V8 r = sort8(lane[0], lane[1], lane[2], lane[3], lane[4], lane[5], lane[6], lane[7]);
            s = mix(s, r.muro__as.v8.muro__f_0);
            s = mix(s, r.muro__as.v8.muro__f_1);
            s = mix(s, r.muro__as.v8.muro__f_2);
            s = mix(s, r.muro__as.v8.muro__f_3);
            s = mix(s, r.muro__as.v8.muro__f_4);
            s = mix(s, r.muro__as.v8.muro__f_5);
            s = mix(s, r.muro__as.v8.muro__f_6);
            s = mix(s, r.muro__as.v8.muro__f_7);
          }
        }
      }
      return s;
    }

    int main(void) {
      printf("u8 %llu\\n", (unsigned long long)u8_sum());
      printf("u32 %llu\\n", (unsigned long long)u32_sum());
      printf("u64 %llu\\n", (unsigned long long)u64_sum());
      printf("i64 %llu\\n", (unsigned long long)i64_sum());
      printf("mask0 %u %u %llu %lld\\n",
        (unsigned)ctMaskU8(0), ctMaskU32(0),
        (unsigned long long)ctMaskU64(0), (long long)ctMaskI64(0));
      printf("mask1 %u %u %llu %lld\\n",
        (unsigned)ctMaskU8(1), ctMaskU32(1),
        (unsigned long long)ctMaskU64(1), (long long)ctMaskI64(1));
      printf("sort01 %llu\\n", (unsigned long long)sort01());
    #{Enum.map_join(@vecs, "\n", &c_vec/1)}
      return 0;
    }
    """
  end

  defp c_vec({"s2", [a, b]}) do
    """
      {
        SwapU32 r = sort2(#{a}u, #{b}u);
        printf("s2 #{a} #{b} = %u %u\\n", r.muro__as.swapU32.muro__f_0, r.muro__as.swapU32.muro__f_1);
      }\
    """
  end

  defp c_vec({"s4", [a, b, c, d]}) do
    """
      {
        V4 r = sort4(#{a}u, #{b}u, #{c}u, #{d}u);
        printf("s4 #{a} #{b} #{c} #{d} = %u %u %u %u\\n",
          r.muro__as.v4.muro__f_0, r.muro__as.v4.muro__f_1,
          r.muro__as.v4.muro__f_2, r.muro__as.v4.muro__f_3);
      }\
    """
  end

  defp c_vec({"s8", xs}) do
    [a, b, c, d, e, f, g, h] = xs

    """
      {
        V8 r = sort8(#{a}u, #{b}u, #{c}u, #{d}u, #{e}u, #{f}u, #{g}u, #{h}u);
        printf("s8 #{Enum.join(xs, " ")} = %u %u %u %u %u %u %u %u\\n",
          r.muro__as.v8.muro__f_0, r.muro__as.v8.muro__f_1,
          r.muro__as.v8.muro__f_2, r.muro__as.v8.muro__f_3,
          r.muro__as.v8.muro__f_4, r.muro__as.v8.muro__f_5,
          r.muro__as.v8.muro__f_6, r.muro__as.v8.muro__f_7);
      }\
    """
  end

  defp rust_driver do
    u32 = Enum.map_join(@u32, ", ", &"#{&1}u32")
    u64 = Enum.map_join(@u64, ", ", &"#{&1}u64")
    i64 = Enum.map_join(@i64, ", ", &rust_i64/1)

    """
    fn mix(s: u64, v: u64) -> u64 { s.wrapping_mul(131).wrapping_add(v) }

    fn u8_sum() -> u64 {
        let mut s = 0u64;
        for a in 0u32..256 {
            for b in 0u32..256 {
                let ua = a as u8;
                let ub = b as u8;
                let gt = ct::ctGtBitU8(ua, ub);
                let lo = ct::ctMinU8(ua, ub);
                let hi = ct::ctMaxU8(ua, ub);
                let sw = ct::ctCswapU8(ua, ub);
                let sel = ct::ctSelectU8(gt, ua, ub);
                let mk = ct::ctMaskU8(gt);
                let (x, y) = match sw { ct::SwapU8::swapU8(x, y) => (x, y) };
                s = mix(s, gt as u64);
                s = mix(s, lo as u64);
                s = mix(s, hi as u64);
                s = mix(s, x as u64);
                s = mix(s, y as u64);
                s = mix(s, sel as u64);
                s = mix(s, mk as u64);
            }
        }
        s
    }

    fn u32_sum() -> u64 {
        let xs: [u32; #{length(@u32)}] = [#{u32}];
        let mut s = 0u64;
        for a in xs {
            for b in xs {
                let gt = ct::ctGtBitU32(a, b);
                let lo = ct::ctMinU32(a, b);
                let hi = ct::ctMaxU32(a, b);
                let sw = ct::ctCswapU32(a, b);
                let sel = ct::ctSelectU32(gt, a, b);
                let mk = ct::ctMaskU32(gt);
                let (x, y) = match sw { ct::SwapU32::swapU32(x, y) => (x, y) };
                s = mix(s, gt as u64);
                s = mix(s, lo as u64);
                s = mix(s, hi as u64);
                s = mix(s, x as u64);
                s = mix(s, y as u64);
                s = mix(s, sel as u64);
                s = mix(s, mk as u64);
            }
        }
        s
    }

    fn u64_sum() -> u64 {
        let xs: [u64; #{length(@u64)}] = [#{u64}];
        let mut s = 0u64;
        for a in xs {
            for b in xs {
                let gt = ct::ctGtBitU64(a, b);
                let lo = ct::ctMinU64(a, b);
                let hi = ct::ctMaxU64(a, b);
                let sw = ct::ctCswapU64(a, b);
                let sel = ct::ctSelectU64(gt, a, b);
                let mk = ct::ctMaskU64(gt);
                let (x, y) = match sw { ct::SwapU64::swapU64(x, y) => (x, y) };
                s = mix(s, gt);
                s = mix(s, lo);
                s = mix(s, hi);
                s = mix(s, x);
                s = mix(s, y);
                s = mix(s, sel);
                s = mix(s, mk);
            }
        }
        s
    }

    fn i64_sum() -> u64 {
        let xs: [i64; #{length(@i64)}] = [#{i64}];
        let mut s = 0u64;
        for a in xs {
            for b in xs {
                let gt = ct::ctGtBitI64(a, b);
                let lo = ct::ctMinI64(a, b);
                let hi = ct::ctMaxI64(a, b);
                let sw = ct::ctCswapI64(a, b);
                let sel = ct::ctSelectI64(gt, a, b);
                let mk = ct::ctMaskI64(gt);
                let (x, y) = match sw { ct::SwapI64::swapI64(x, y) => (x, y) };
                s = mix(s, gt);
                s = mix(s, lo as u64);
                s = mix(s, hi as u64);
                s = mix(s, x as u64);
                s = mix(s, y as u64);
                s = mix(s, sel as u64);
                s = mix(s, mk as u64);
            }
        }
        s
    }

    fn sort01() -> u64 {
        let mut s = 0u64;
        for n in [2u32, 4, 8] {
            let lim = 1u32 << n;
            for m in 0..lim {
                let mut lane = [0u32; 8];
                for i in 0..n {
                    lane[i as usize] = (m >> i) & 1;
                }
                s = mix(s, n as u64);
                if n == 2 {
                    match ct::sort2(lane[0], lane[1]) {
                        ct::SwapU32::swapU32(x, y) => {
                            s = mix(s, x as u64);
                            s = mix(s, y as u64);
                        }
                    }
                } else if n == 4 {
                    match ct::sort4(lane[0], lane[1], lane[2], lane[3]) {
                        ct::V4::v4(a, b, c, d) => {
                            s = mix(s, a as u64);
                            s = mix(s, b as u64);
                            s = mix(s, c as u64);
                            s = mix(s, d as u64);
                        }
                    }
                } else {
                    match ct::sort8(lane[0], lane[1], lane[2], lane[3], lane[4], lane[5], lane[6], lane[7]) {
                        ct::V8::v8(a, b, c, d, e, f, g, h) => {
                            s = mix(s, a as u64);
                            s = mix(s, b as u64);
                            s = mix(s, c as u64);
                            s = mix(s, d as u64);
                            s = mix(s, e as u64);
                            s = mix(s, f as u64);
                            s = mix(s, g as u64);
                            s = mix(s, h as u64);
                        }
                    }
                }
            }
        }
        s
    }

    fn main() {
        println!("u8 {}", u8_sum());
        println!("u32 {}", u32_sum());
        println!("u64 {}", u64_sum());
        println!("i64 {}", i64_sum());
        println!("mask0 {} {} {} {}", ct::ctMaskU8(0), ct::ctMaskU32(0), ct::ctMaskU64(0), ct::ctMaskI64(0));
        println!("mask1 {} {} {} {}", ct::ctMaskU8(1), ct::ctMaskU32(1), ct::ctMaskU64(1), ct::ctMaskI64(1));
        println!("sort01 {}", sort01());
    #{Enum.map_join(@vecs, "\n", &rust_vec/1)}
    }
    """
  end

  defp rust_vec({"s2", [a, b]}) do
    """
        match ct::sort2(#{a}, #{b}) {
            ct::SwapU32::swapU32(x, y) => println!("s2 #{a} #{b} = {} {}", x, y),
        }\
    """
  end

  defp rust_vec({"s4", [a, b, c, d]}) do
    """
        match ct::sort4(#{a}, #{b}, #{c}, #{d}) {
            ct::V4::v4(p, q, r, t) => println!("s4 #{a} #{b} #{c} #{d} = {} {} {} {}", p, q, r, t),
        }\
    """
  end

  defp rust_vec({"s8", xs}) do
    [a, b, c, d, e, f, g, h] = xs

    """
        match ct::sort8(#{a}, #{b}, #{c}, #{d}, #{e}, #{f}, #{g}, #{h}) {
            ct::V8::v8(p, q, r, t, u, v, w, z) => println!("s8 #{Enum.join(xs, " ")} = {} {} {} {} {} {} {} {}", p, q, r, t, u, v, w, z),
        }\
    """
  end

  defp zig_driver do
    u32 = Enum.map_join(@u32, ", ", &Integer.to_string/1)
    u64 = Enum.map_join(@u64, ", ", &Integer.to_string/1)
    i64 = Enum.map_join(@i64, ", ", &zig_i64/1)

    """
    const std = @import("std");
    const ct = @import("ct.zig");

    fn mix(s: u64, v: u64) u64 {
        return s *% 131 +% v;
    }

    fn u8Sum() u64 {
        var s: u64 = 0;
        var a: u16 = 0;
        while (a < 256) : (a += 1) {
            var b: u16 = 0;
            while (b < 256) : (b += 1) {
                const ua: u8 = @intCast(a);
                const ub: u8 = @intCast(b);
                const gt = ct.ctGtBitU8(ua, ub);
                const lo = ct.ctMinU8(ua, ub);
                const hi = ct.ctMaxU8(ua, ub);
                const sw = ct.ctCswapU8(ua, ub);
                const sel = ct.ctSelectU8(gt, ua, ub);
                const mk = ct.ctMaskU8(gt);
                s = mix(s, gt);
                s = mix(s, lo);
                s = mix(s, hi);
                s = mix(s, sw.swapU8.muro__f_0);
                s = mix(s, sw.swapU8.muro__f_1);
                s = mix(s, sel);
                s = mix(s, mk);
            }
        }
        return s;
    }

    fn u32Sum() u64 {
        const xs = [_]u32{#{u32}};
        var s: u64 = 0;
        for (xs) |a| {
            for (xs) |b| {
                const gt = ct.ctGtBitU32(a, b);
                const lo = ct.ctMinU32(a, b);
                const hi = ct.ctMaxU32(a, b);
                const sw = ct.ctCswapU32(a, b);
                const sel = ct.ctSelectU32(gt, a, b);
                const mk = ct.ctMaskU32(gt);
                s = mix(s, gt);
                s = mix(s, lo);
                s = mix(s, hi);
                s = mix(s, sw.swapU32.muro__f_0);
                s = mix(s, sw.swapU32.muro__f_1);
                s = mix(s, sel);
                s = mix(s, mk);
            }
        }
        return s;
    }

    fn u64Sum() u64 {
        const xs = [_]u64{#{u64}};
        var s: u64 = 0;
        for (xs) |a| {
            for (xs) |b| {
                const gt = ct.ctGtBitU64(a, b);
                const lo = ct.ctMinU64(a, b);
                const hi = ct.ctMaxU64(a, b);
                const sw = ct.ctCswapU64(a, b);
                const sel = ct.ctSelectU64(gt, a, b);
                const mk = ct.ctMaskU64(gt);
                s = mix(s, gt);
                s = mix(s, lo);
                s = mix(s, hi);
                s = mix(s, sw.swapU64.muro__f_0);
                s = mix(s, sw.swapU64.muro__f_1);
                s = mix(s, sel);
                s = mix(s, mk);
            }
        }
        return s;
    }

    fn i64Sum() u64 {
        const xs = [_]i64{#{i64}};
        var s: u64 = 0;
        for (xs) |a| {
            for (xs) |b| {
                const gt = ct.ctGtBitI64(a, b);
                const lo = ct.ctMinI64(a, b);
                const hi = ct.ctMaxI64(a, b);
                const sw = ct.ctCswapI64(a, b);
                const sel = ct.ctSelectI64(gt, a, b);
                const mk = ct.ctMaskI64(gt);
                s = mix(s, gt);
                s = mix(s, @as(u64, @bitCast(lo)));
                s = mix(s, @as(u64, @bitCast(hi)));
                s = mix(s, @as(u64, @bitCast(sw.swapI64.muro__f_0)));
                s = mix(s, @as(u64, @bitCast(sw.swapI64.muro__f_1)));
                s = mix(s, @as(u64, @bitCast(sel)));
                s = mix(s, @as(u64, @bitCast(mk)));
            }
        }
        return s;
    }

    fn sort01() u64 {
        var s: u64 = 0;
        const ns = [_]u32{ 2, 4, 8 };
        for (ns) |n| {
            const lim: u32 = @as(u32, 1) << @as(u5, @intCast(n));
            var k: u32 = 0;
            while (k < lim) : (k += 1) {
                var lane = [_]u32{0} ** 8;
                var i: u32 = 0;
                while (i < n) : (i += 1) {
                    lane[@as(usize, @intCast(i))] = (k >> @as(u5, @intCast(i))) & 1;
                }
                s = mix(s, n);
                if (n == 2) {
                    const r = ct.sort2(lane[0], lane[1]);
                    s = mix(s, r.swapU32.muro__f_0);
                    s = mix(s, r.swapU32.muro__f_1);
                } else if (n == 4) {
                    const r = ct.sort4(lane[0], lane[1], lane[2], lane[3]);
                    s = mix(s, r.v4.muro__f_0);
                    s = mix(s, r.v4.muro__f_1);
                    s = mix(s, r.v4.muro__f_2);
                    s = mix(s, r.v4.muro__f_3);
                } else {
                    const r = ct.sort8(lane[0], lane[1], lane[2], lane[3], lane[4], lane[5], lane[6], lane[7]);
                    s = mix(s, r.v8.muro__f_0);
                    s = mix(s, r.v8.muro__f_1);
                    s = mix(s, r.v8.muro__f_2);
                    s = mix(s, r.v8.muro__f_3);
                    s = mix(s, r.v8.muro__f_4);
                    s = mix(s, r.v8.muro__f_5);
                    s = mix(s, r.v8.muro__f_6);
                    s = mix(s, r.v8.muro__f_7);
                }
            }
        }
        return s;
    }

    pub fn main() void {
        std.debug.print("u8 {d}\\n", .{u8Sum()});
        std.debug.print("u32 {d}\\n", .{u32Sum()});
        std.debug.print("u64 {d}\\n", .{u64Sum()});
        std.debug.print("i64 {d}\\n", .{i64Sum()});
        std.debug.print("mask0 {d} {d} {d} {d}\\n", .{ct.ctMaskU8(0), ct.ctMaskU32(0), ct.ctMaskU64(0), ct.ctMaskI64(0)});
        std.debug.print("mask1 {d} {d} {d} {d}\\n", .{ct.ctMaskU8(1), ct.ctMaskU32(1), ct.ctMaskU64(1), ct.ctMaskI64(1)});
        std.debug.print("sort01 {d}\\n", .{sort01()});
    #{Enum.map_join(@vecs, "\n", &zig_vec/1)}
    }
    """
  end

  defp zig_vec({"s2", [a, b]}) do
    """
        {
            const r = ct.sort2(#{a}, #{b});
            std.debug.print("s2 #{a} #{b} = {d} {d}\\n", .{r.swapU32.muro__f_0, r.swapU32.muro__f_1});
        }\
    """
  end

  defp zig_vec({"s4", [a, b, c, d]}) do
    """
        {
            const r = ct.sort4(#{a}, #{b}, #{c}, #{d});
            std.debug.print("s4 #{a} #{b} #{c} #{d} = {d} {d} {d} {d}\\n", .{r.v4.muro__f_0, r.v4.muro__f_1, r.v4.muro__f_2, r.v4.muro__f_3});
        }\
    """
  end

  defp zig_vec({"s8", xs}) do
    [a, b, c, d, e, f, g, h] = xs

    """
        {
            const r = ct.sort8(#{a}, #{b}, #{c}, #{d}, #{e}, #{f}, #{g}, #{h});
            std.debug.print("s8 #{Enum.join(xs, " ")} = {d} {d} {d} {d} {d} {d} {d} {d}\\n", .{r.v8.muro__f_0, r.v8.muro__f_1, r.v8.muro__f_2, r.v8.muro__f_3, r.v8.muro__f_4, r.v8.muro__f_5, r.v8.muro__f_6, r.v8.muro__f_7});
        }\
    """
  end

  defp c_i64(@i64_min), do: "INT64_MIN"
  defp c_i64(@i64_max), do: "INT64_MAX"
  defp c_i64(n), do: "#{n}LL"

  defp rust_i64(@i64_min), do: "i64::MIN"
  defp rust_i64(@i64_max), do: "i64::MAX"
  defp rust_i64(n), do: "#{n}i64"

  defp zig_i64(@i64_min), do: "std.math.minInt(i64)"
  defp zig_i64(@i64_max), do: "std.math.maxInt(i64)"
  defp zig_i64(n), do: Integer.to_string(n)

  defp refute_compare(body, name) do
    stripped =
      body
      |> String.replace("->", "")
      |> String.replace("=>", "")
      |> String.replace("<<", "")
      |> String.replace(">>", "")

    refute String.contains?(stripped, "<"), name
    refute String.contains?(stripped, ">"), name
    refute String.contains?(stripped, "?"), name
    refute Regex.match?(~r/\bif\b/, stripped), name
  end

  defp fun_body(src, name) do
    re = ~r/#{Regex.escape(name)}\([^)]*\)[^{;]*\{/

    case Regex.run(re, src, return: :index) do
      [{start, len}] -> slice_braces(src, start + len - 1)
      _ -> flunk("missing #{name}")
    end
  end

  defp slice_braces(src, brace) do
    {_rest, out} = scan(String.slice(src, (brace + 1)..-1//1), 1, [])
    IO.iodata_to_binary(out)
  end

  defp scan(<<"{", rest::binary>>, depth, acc), do: scan(rest, depth + 1, [acc, "{"])
  defp scan(<<"}", rest::binary>>, 1, acc), do: {rest, acc}
  defp scan(<<"}", rest::binary>>, depth, acc), do: scan(rest, depth - 1, [acc, "}"])
  defp scan(<<c::utf8, rest::binary>>, depth, acc), do: scan(rest, depth, [acc, <<c::utf8>>])
  defp scan(<<>>, _depth, acc), do: {"", acc}

  defp step_names(src, re) do
    Regex.scan(re, src) |> Enum.map(&hd/1) |> Enum.uniq()
  end

  defp emit!(kinds) do
    dir = Path.join(System.tmp_dir!(), "muro_ct_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    src = Path.join(dir, "ct.muro")
    File.cp!("lib/muro/std/ct.muro", src)

    for kind <- kinds do
      files =
        case kind do
          "c" -> Muro.emit_c(src, nif: false)
          "rust" -> Muro.emit_rust(src)
          "zig" -> Muro.emit_zig(src)
          "asm" -> Muro.emit_asm(src)
        end

      assert {:ok, paths} = files
      assert Enum.all?(paths, &File.regular?/1)
    end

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

  defp run_asm!(dir, main) do
    File.write!(Path.join(dir, "link.ld"), @linker)
    File.write!(Path.join(dir, "harness.s"), harness(main))
    assemble!(dir, "harness.s")
    assemble!(dir, "ct.s")

    {out, status} =
      System.cmd(
        tool!("arm-none-eabi-ld"),
        ~w(-T link.ld --nmagic -o prog.elf harness.o ct.o),
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
    {ran, status} = qemu!(dir)
    assert status == 0, ran
    ran
  end

  defp assemble!(dir, src) do
    obj = Path.basename(src, ".s") <> ".o"

    {out, status} =
      System.cmd(tool!("arm-none-eabi-as"), ["-mcpu=cortex-m0", "-mthumb", "-o", obj, src],
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
    assert out == "", out
  end

  defp qemu!(dir) do
    port =
      Port.open({:spawn_executable, tool!("qemu-system-arm")}, [
        :binary,
        :exit_status,
        :stderr_to_stdout,
        {:cd, dir},
        {:args,
         ~w(-M microbit -nographic -monitor none -semihosting-config enable=on,target=native -kernel prog.elf)}
      ])

    collect(port, "")
  end

  defp collect(port, acc) do
    receive do
      {^port, {:data, data}} ->
        collect(port, acc <> data)

      {^port, {:exit_status, status}} ->
        {acc, status}
    after
      20_000 ->
        case Port.info(port, :os_pid) do
          {:os_pid, pid} -> System.cmd("kill", ["-9", Integer.to_string(pid)])
          _ -> :ok
        end

        Port.close(port)
        flunk("qemu hung\n#{acc}")
    end
  end

  defp tool!(name) do
    path =
      System.find_executable(name) ||
        Enum.find_value(["/opt/homebrew/bin", "/usr/local/bin"], fn dir ->
          candidate = Path.join(dir, name)
          if File.regular?(candidate), do: candidate
        end)

    assert is_binary(path) and File.regular?(path), "#{name} not found"
    path
  end

  defp harness(main) do
    """
    .syntax unified
    .arch armv6-m
    .cpu cortex-m0
    .thumb

    .section .vectors, "a"
    .align 2
    .word _stack_top
    .word Reset_Handler

    .text
    .align 2
    .global Reset_Handler
    .type Reset_Handler, %function
    .thumb_func
    Reset_Handler:
      ldr r0, =_stack_top
      mov sp, r0
      ldr r0, =__bss_start
      ldr r1, =__bss_end
      movs r2, #0
    .Lzero:
      cmp r0, r1
      bhs .Lzero_done
      str r2, [r0]
      adds r0, #4
      b .Lzero
    .Lzero_done:
      bl main
      movs r0, #0x18
      ldr r1, =0x20026
      bkpt #0xAB
      b .
      .ltorg

    .align 2
    .global main
    .type main, %function
    .thumb_func
    main:
    #{main}
      .ltorg

    .align 2
    .type print_u32, %function
    .thumb_func
    print_u32:
      push {r4, r5, r6, lr}
      ldr r4, =msg
      movs r5, #8
      movs r6, r0
    .Lnyb:
      movs r0, r6
      lsrs r0, r0, #28
      cmp r0, #10
      blo .Ldig
      adds r0, #55
      b .Lput
    .Ldig:
      adds r0, #48
    .Lput:
      strb r0, [r4]
      adds r4, #1
      lsls r6, r6, #4
      subs r5, #1
      bne .Lnyb
      movs r0, #10
      strb r0, [r4]
      adds r4, #1
      movs r0, #0
      strb r0, [r4]
      ldr r1, =msg
      movs r0, #4
      bkpt #0xAB
      pop {r4, r5, r6, pc}
      .ltorg

    .section .bss
    .align 2
    msg:
      .space 16
    slot:
      .space 32
    """
  end

  defp qemu_main do
    """
      push {r4, lr}
      movs r0, #3
      movs r1, #1
      bl ctMinU32
      bl print_u32
      movs r0, #3
      movs r1, #1
      bl ctMaxU32
      bl print_u32
      movs r0, #5
      movs r1, #5
      bl ctGtBitU32
      bl print_u32
      movs r0, #4
      movs r1, #1
      bl ctGtBitU32
      bl print_u32
      movs r0, #0
      movs r1, #7
      movs r2, #9
      bl ctSelectU32
      bl print_u32
      movs r0, #1
      movs r1, #7
      movs r2, #9
      bl ctSelectU32
      bl print_u32
      ldr r0, =0xFFFFFFFF
      movs r1, #1
      bl ctMinU32
      bl print_u32
      ldr r0, =0xFFFFFFFF
      movs r1, #1
      bl ctMaxU32
      bl print_u32
      ldr r0, =slot
      movs r1, #3
      movs r2, #1
      bl ctCswapU32
      ldr r4, =slot
      ldr r0, [r4]
      bl print_u32
      ldr r4, =slot
      ldr r0, [r4, #4]
      bl print_u32
      ldr r0, =slot
      movs r1, #3
      movs r2, #1
      movs r3, #4
      movs r4, #2
      sub sp, #8
      str r4, [sp]
      bl sort4
      add sp, #8
      ldr r4, =slot
      ldr r0, [r4]
      bl print_u32
      ldr r0, [r4, #4]
      bl print_u32
      ldr r0, [r4, #8]
      bl print_u32
      ldr r0, [r4, #12]
      bl print_u32
      ldr r0, =0xFFFFFFFF
      ldr r1, =0xFFFFFFFF
      movs r2, #5
      movs r3, #0
      bl ctMinI64
      push {r1, r2}
      bl print_u32
      pop {r0, r2}
      bl print_u32
      ldr r0, =0xFFFFFFFF
      ldr r1, =0xFFFFFFFF
      movs r2, #5
      movs r3, #0
      bl ctMaxI64
      push {r1, r2}
      bl print_u32
      pop {r0, r2}
      bl print_u32
      movs r0, #0
      ldr r1, =0x80000000
      ldr r2, =0xFFFFFFFF
      ldr r3, =0xFFFFFFFF
      bl ctMinI64
      push {r1, r2}
      bl print_u32
      pop {r0, r2}
      bl print_u32
      movs r0, #0
      ldr r1, =0x80000000
      ldr r2, =0xFFFFFFFF
      ldr r3, =0xFFFFFFFF
      bl ctMaxI64
      push {r1, r2}
      bl print_u32
      pop {r0, r2}
      bl print_u32
      movs r0, #5
      movs r1, #0
      ldr r2, =0xFFFFFFFF
      ldr r3, =0xFFFFFFFF
      bl ctGtBitI64
      push {r1, r2}
      bl print_u32
      pop {r0, r2}
      bl print_u32
      movs r0, #0
      movs r1, #0
      bl ctMaskI64
      push {r1, r2}
      bl print_u32
      pop {r0, r2}
      bl print_u32
      movs r0, #1
      movs r1, #0
      bl ctMaskI64
      push {r1, r2}
      bl print_u32
      pop {r0, r2}
      bl print_u32
      movs r0, #1
      movs r1, #0
      ldr r2, =0xFFFFFFFF
      ldr r3, =0xFFFFFFFF
      bl ctMinU64
      push {r1, r2}
      bl print_u32
      pop {r0, r2}
      bl print_u32
      movs r0, #1
      movs r1, #0
      ldr r2, =0xFFFFFFFF
      ldr r3, =0xFFFFFFFF
      bl ctMaxU64
      push {r1, r2}
      bl print_u32
      pop {r0, r2}
      bl print_u32
      pop {r4, pc}
    """
  end
end
