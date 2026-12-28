defmodule Muro.EmitGfold2CpuTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 180_000

  @galaxy_src """
  import "std:gpu.muro"

  def sq : run internal Π (+x : F32) → F32 :=
    λ (+x : F32) → fmul x x

  def pullX : run Π (+g : F32) → Π (+eps : F32) → Π (-n : Nat) → Π (xs : Vec F32 n) → Π (ys : Vec F32 n) → Vec F32 n :=
    λ (+g : F32) → λ (+eps : F32) → λ (-n : Nat) → λ (xs : Vec F32 n) → λ (ys : Vec F32 n) →
      gfold2 n xs ys (λ (xi : F32) → λ (yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
        (λ (+dx : F32) →
          (λ (+dy : F32) →
            (λ (+inv : F32) →
              fadd acc (fmul g (fmul dx (fmul inv (fmul inv inv)))))
            (frsqrt (fadd (fadd (sq dx) (sq dy)) eps)))
          (fsub yj yi))
        (fsub xj xi)) (f32 0.0)

  def pairSum : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Π (+ys : Vec F32 n) → Vec F32 n :=
    λ (-n : Nat) → λ (+xs : Vec F32 n) → λ (+ys : Vec F32 n) →
      gfold2 n xs ys (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
        fadd acc (fadd (fsub xj xi) yj)) (f32 0.0)

  def sameXs : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
    λ (-n : Nat) → λ (+xs : Vec F32 n) →
      gfold2 n xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
        fadd acc (fadd xi xj)) (f32 0.0)

  def edgeOps : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Π (+ys : Vec F32 n) → Vec F32 n :=
    λ (-n : Nat) → λ (+xs : Vec F32 n) → λ (+ys : Vec F32 n) →
      gfold2 n xs ys (λ (xi : F32) → λ (yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
        let (p0, q0) = (fmin xj yj, fmax xi yi) in
        (λ (+p : F32) → λ (+q : F32) →
          match (flt p q) motive (λ _ → F32)
            | wtrue => fadd acc (fdiv (fneg p) (fadd (fmax q (f32 0.5)) (f32 1.0)))
            | wfalse =>
                match (fle q p) motive (λ _ → F32)
                  | wtrue => fmin acc p
                  | wfalse => fmax acc q) p0 q0) (f32 -0.0)

  def specialBits : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Π (+ys : Vec F32 n) → Vec F32 n :=
    λ (-n : Nat) → λ (+xs : Vec F32 n) → λ (+ys : Vec F32 n) →
      gfold2 n xs ys (λ (xi : F32) → λ (yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
        fmin (fmax (fadd acc (fdiv xj yj)) (frsqrt xi)) (fneg yi)) (f32 -0.0)

  def scopeLane : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Π (+ys : Vec F32 n) → Vec F32 n :=
    λ (-n : Nat) → λ (+xs : Vec F32 n) → λ (+ys : Vec F32 n) →
      gfold2 n xs ys (λ (a : F32) → λ (_b : F32) → λ (_c : F32) → λ (_d : F32) → λ (acc : F32) →
        fadd acc (((λ (+a : F32) → λ (+b : F32) → fadd a b) (f32 1.0)) a)) (f32 0.0)

  def doubleNat : run Π (+n : Nat) → Nat :=
    λ (+n : Nat) → plus n n
  """

  @carried_helper_src """
  import "std:gpu.muro"

  data Tag : Type where
    tag : Tag

  def sqPub : run Π (+x : F32) → F32 :=
    λ (+x : F32) → fmul x x

  def pullCarried : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Π (+ys : Vec F32 n) → Vec F32 n :=
    λ (-n : Nat) → λ (+xs : Vec F32 n) → λ (+ys : Vec F32 n) →
      gfold2 n xs ys (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
        fadd acc (sqPub (fsub xj xi))) (f32 0.0)
  """

  defp find_exe(name), do: System.find_executable(name)

  defp find_go do
    case System.find_executable("go") do
      exe when is_binary(exe) ->
        case System.cmd(exe, ["version"], stderr_to_stdout: true) do
          {out, 0} -> if String.contains?(out, "go version"), do: exe, else: nil
          _ -> nil
        end

      _ ->
        nil
    end
  end

  setup_all do
    dir = tmp_dir!("gfold2-cpu")
    path = Path.join(dir, "galaxy.muro")
    File.write!(path, @galaxy_src)
    {:ok, loaded} = Muro.Load.file(path)
    book = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, ir_funs} = Muro.IR.elaborate(book, closures: true, refuse_f32: false)

    # Exact F32 bit patterns for test cases.
    # Includes: few-body coordinates, non-associative 2^24 sum (order-sensitive),
    # signed zeros, infinities, NaN-producing inputs, empty and 1-element vectors.
    pull_xs = bits_list([0.0, 1.5, -2.25, 0.75])
    pull_ys = bits_list([0.0, -0.5, 1.25, 3.0])
    pull_g = f32_bits(6.5)
    pull_eps = f32_bits(0.25)

    # Non-associative sequence: ((0 + 2^24) + 1) + (-2^24) + 1 = 1.0 in j = 0..3 order,
    # whereas reversed order gives 2.0.
    order_xs = [0x00000000, 0x00000000, 0x00000000, 0x00000000]
    order_ys = bits_list([16_777_216.0, 1.0, -16_777_216.0, 1.0])

    # Signed zero, negative, and NaN-triggering cases (0/0, rsqrt(-1), rsqrt(-0.0), rsqrt(0.0)).
    edge_xs = [0x80000000, 0x00000000, 0xBF800000, 0x3FC00000]
    edge_ys = [0x00000000, 0x80000000, 0x3F800000, 0xC0000000]

    # `scopeLane` shadows the outer lane binder `a` inside a curried applied lambda.
    # Both `Muro.Emit.Gfold2` and WGSL evaluate the outer `a` capture-avoidingly
    # (whereas `Muro.IR.apply` does not alpha-rename nested `let`s), so its expected
    # reference is computed directly with `Muro.F32.fadd`.
    scope_ref =
      Enum.map(pull_xs, fn xi ->
        Enum.reduce(pull_xs, f32_bits(0.0), fn _xj, acc ->
          Muro.F32.add(acc, Muro.F32.add(f32_bits(1.0), xi))
        end)
      end)

    refs = %{
      pull_empty: eval_gfold2(ir_funs, "pullX", [pull_g, pull_eps], [], []),
      pull_one:
        eval_gfold2(ir_funs, "pullX", [pull_g, pull_eps], [f32_bits(1.25)], [f32_bits(-0.5)]),
      pull_4: eval_gfold2(ir_funs, "pullX", [pull_g, pull_eps], pull_xs, pull_ys),
      pair_order: eval_gfold2(ir_funs, "pairSum", [], order_xs, order_ys),
      same_xs: eval_gfold2_one(ir_funs, "sameXs", pull_xs),
      edge_4: eval_gfold2(ir_funs, "edgeOps", [], edge_xs, edge_ys),
      special_4: eval_gfold2(ir_funs, "specialBits", [], edge_xs, edge_ys),
      scope_4: scope_ref
    }

    # Confirm the order-sensitive case actually depends on j = 0..n-1 order (1.0, not 2.0).
    assert refs.pair_order == List.duplicate(f32_bits(1.0), 4)

    %{
      dir: dir,
      path: path,
      loaded: loaded,
      book: book,
      pull_g: pull_g,
      pull_eps: pull_eps,
      pull_xs: pull_xs,
      pull_ys: pull_ys,
      order_xs: order_xs,
      order_ys: order_ys,
      edge_xs: edge_xs,
      edge_ys: edge_ys,
      refs: refs
    }
  end

  test "wgsl backend behavior on a gfold2 book is unchanged", %{path: path} do
    assert {:ok, wgsl} = Muro.emit_wgsl(path)
    assert wgsl =~ "// kernel pullX"
    assert wgsl =~ "var muro_j: u32 = 0u;"
    assert wgsl =~ "if (muro_j >= params.n) { break; }"
    assert wgsl =~ "// kernel pairSum"
    assert wgsl =~ "// kernel sameXs"
  end

  test "rust lowers gfold2 to nested loops, compiles, and matches Muro.IR.Eval bit for bit",
       ctx do
    assert {:ok, rs} = Muro.Emit.Rust.render(ctx.book, "galaxy")
    assert rs =~ "for muro__i in 0..muro__n"
    assert rs =~ "for muro__j in 0..muro__n"
    assert rs =~ "pub fn pullX("
    assert rs =~ "pub fn pairSum("
    assert rs =~ "pub fn sameXs("
    assert rs =~ "pub fn doubleNat("
    refute rs =~ "fn sq("

    assert {:ok, outline} = Muro.Emit.Rust.outline(ctx.book, "galaxy")
    assert Enum.any?(outline.signatures, &(&1.source == "pullX" and &1.ret == "Vec"))
    assert Enum.any?(outline.signatures, &(&1.source == "doubleNat"))

    # Also verify shared runtime module mode emits and compiles cleanly.
    rt_dir = tmp_dir!("gfold2-rust-rt")
    rt_muro = Path.join(rt_dir, "galaxy.muro")
    File.write!(rt_muro, @galaxy_src)

    assert {:ok, [rs_path, rt_path]} =
             Muro.emit_rust(rt_muro, runtime: "crate::muro_rt", emit_runtime: true)

    assert File.exists?(rs_path)
    assert File.exists?(rt_path)

    if rustc = find_exe("rustc") do
      run_dir = tmp_dir!("gfold2-rust-run")

      harness =
        rs <>
          """

          fn test_mk_vec(bits: &[u32]) -> Vec {
              let mut res = vnil();
              for (k, &b) in bits.iter().rev().enumerate() {
                  res = vcons(k as u64, muro__erase(f32::from_bits(b)), res);
              }
              res
          }

          fn test_read_vec(v: &Vec) -> String {
              let mut cur = v;
              let mut out = ::std::vec::Vec::new();
              while let Some(node) = &cur.0 {
                  match &**node {
                      muro__node_Vec::vcons(_, elem, next) => {
                          let f: f32 = muro__try_reveal::<f32>(elem).unwrap();
                          out.push(format!("{:08X}", f.to_bits()));
                          cur = next;
                      }
                  }
              }
              out.join(",")
          }

          fn main() {
              let g = f32::from_bits(#{hex32(ctx.pull_g)}u32);
              let eps = f32::from_bits(#{hex32(ctx.pull_eps)}u32);
              println!("pull_empty={}", test_read_vec(&pullX(g, eps, test_mk_vec(&[]), test_mk_vec(&[]))));
              println!("pull_one={}", test_read_vec(&pullX(g, eps, test_mk_vec(&[#{hex32(f32_bits(1.25))}u32]), test_mk_vec(&[#{hex32(f32_bits(-0.5))}u32]))));
              println!("pull_4={}", test_read_vec(&pullX(g, eps, test_mk_vec(&[#{rust_u32_list(ctx.pull_xs)}]), test_mk_vec(&[#{rust_u32_list(ctx.pull_ys)}]))));
              println!("pair_order={}", test_read_vec(&pairSum(test_mk_vec(&[#{rust_u32_list(ctx.order_xs)}]), test_mk_vec(&[#{rust_u32_list(ctx.order_ys)}]))));
              println!("same_xs={}", test_read_vec(&sameXs(test_mk_vec(&[#{rust_u32_list(ctx.pull_xs)}]))));
              println!("edge_4={}", test_read_vec(&edgeOps(test_mk_vec(&[#{rust_u32_list(ctx.edge_xs)}]), test_mk_vec(&[#{rust_u32_list(ctx.edge_ys)}]))));
              println!("special_4={}", test_read_vec(&specialBits(test_mk_vec(&[#{rust_u32_list(ctx.edge_xs)}]), test_mk_vec(&[#{rust_u32_list(ctx.edge_ys)}]))));
              println!("scope_4={}", test_read_vec(&scopeLane(test_mk_vec(&[#{rust_u32_list(ctx.pull_xs)}]), test_mk_vec(&[#{rust_u32_list(ctx.pull_ys)}]))));
              println!("double_nat={}", doubleNat(7));
          }
          """

      File.write!(Path.join(run_dir, "main.rs"), harness)

      {cout, cstatus} =
        System.cmd(rustc, ["--edition", "2021", "-D", "warnings", "main.rs", "-o", "main"],
          cd: run_dir,
          stderr_to_stdout: true
        )

      assert cstatus == 0, cout
      {rout, rstatus} = System.cmd(Path.join(run_dir, "main"), [], stderr_to_stdout: true)
      assert rstatus == 0, rout
      assert_results_match!(parse_kv(rout), ctx.refs, "14")
    end
  end

  test "c lowers gfold2 to nested loops, compiles in strict C11 without -lm, and matches Muro.IR.Eval bit for bit",
       ctx do
    assert {:ok, {h, c}} = Muro.Emit.C.render(ctx.book, "galaxy", path: ctx.path)
    assert h =~ "Vec *pullX(float g, float eps, Vec *xs, Vec *ys);"
    assert h =~ "muro__nat doubleNat(muro__nat n);"
    assert c =~ "for (Vec *muro__rx ="
    assert c =~ "for (Vec *muro__jx ="
    refute c =~ "#include <math.h>"
    refute c =~ "float sq("

    assert {:ok, outline} = Muro.Emit.C.outline(ctx.book, "galaxy")
    assert Enum.any?(outline.signatures, &(&1.source == "pullX" and &1.ret == "Vec *"))

    if cc = find_exe("cc") do
      run_dir = tmp_dir!("gfold2-c-run")
      File.write!(Path.join(run_dir, "galaxy.h"), h)
      File.write!(Path.join(run_dir, "galaxy.c"), c)

      main_c = """
      #include <stdio.h>
      #include <stdlib.h>
      #include <string.h>
      #include "galaxy.h"

      static float u2f(uint32_t b) {
        float f;
        memcpy(&f, &b, 4);
        return f;
      }

      static Vec *mk_vec(const uint32_t *bits, size_t n) {
        Vec *res = (Vec *)malloc(sizeof(Vec));
        res->muro__field_tag = muro__tag_Vec_vnil;
        for (size_t k = 0; k < n; k++) {
          Vec *node = (Vec *)malloc(sizeof(Vec));
          node->muro__field_tag = muro__tag_Vec_vcons;
          node->muro__as.vcons.muro__f_0 = (muro__nat)k;
          node->muro__as.vcons.muro__f_1 = (muro__slot)bits[n - 1 - k];
          node->muro__as.vcons.muro__f_2 = res;
          res = node;
        }
        return res;
      }

      static void print_vec(const char *label, Vec *v) {
        printf("%s=", label);
        int first = 1;
        for (Vec *cur = v; cur->muro__field_tag == muro__tag_Vec_vcons; cur = cur->muro__as.vcons.muro__f_2) {
          if (!first) putchar(',');
          first = 0;
          printf("%08X", (uint32_t)cur->muro__as.vcons.muro__f_1);
        }
        putchar('\\n');
      }

      int main(void) {
        float g = u2f(#{hex32(ctx.pull_g)}u);
        float eps = u2f(#{hex32(ctx.pull_eps)}u);
        uint32_t one_x[] = {#{hex32(f32_bits(1.25))}u};
        uint32_t one_y[] = {#{hex32(f32_bits(-0.5))}u};
        uint32_t pull_xs[] = {#{c_u32_list(ctx.pull_xs)}};
        uint32_t pull_ys[] = {#{c_u32_list(ctx.pull_ys)}};
        uint32_t order_xs[] = {#{c_u32_list(ctx.order_xs)}};
        uint32_t order_ys[] = {#{c_u32_list(ctx.order_ys)}};
        uint32_t edge_xs[] = {#{c_u32_list(ctx.edge_xs)}};
        uint32_t edge_ys[] = {#{c_u32_list(ctx.edge_ys)}};

        print_vec("pull_empty", pullX(g, eps, mk_vec(NULL, 0), mk_vec(NULL, 0)));
        print_vec("pull_one", pullX(g, eps, mk_vec(one_x, 1), mk_vec(one_y, 1)));
        print_vec("pull_4", pullX(g, eps, mk_vec(pull_xs, 4), mk_vec(pull_ys, 4)));
        print_vec("pair_order", pairSum(mk_vec(order_xs, 4), mk_vec(order_ys, 4)));
        print_vec("same_xs", sameXs(mk_vec(pull_xs, 4)));
        print_vec("edge_4", edgeOps(mk_vec(edge_xs, 4), mk_vec(edge_ys, 4)));
        print_vec("special_4", specialBits(mk_vec(edge_xs, 4), mk_vec(edge_ys, 4)));
        print_vec("scope_4", scopeLane(mk_vec(pull_xs, 4), mk_vec(pull_ys, 4)));
        printf("double_nat=%llu\\n", (unsigned long long)doubleNat(7));
        return 0;
      }
      """

      File.write!(Path.join(run_dir, "main.c"), main_c)

      {cout, cstatus} =
        System.cmd(
          cc,
          ~w(-Wall -Wextra -Werror -std=c11 -Wpedantic galaxy.c main.c -o main),
          cd: run_dir,
          stderr_to_stdout: true
        )

      assert cstatus == 0, cout
      {rout, rstatus} = System.cmd(Path.join(run_dir, "main"), [], stderr_to_stdout: true)
      assert rstatus == 0, rout
      assert_results_match!(parse_kv(rout), ctx.refs, "14")
    end
  end

  test "zig lowers gfold2 to nested loops, runs, and matches Muro.IR.Eval bit for bit", ctx do
    assert {:ok, zig_src} = Muro.Emit.Zig.render(ctx.book, "galaxy")
    assert zig_src =~ "while (muro__i < muro__n) : (muro__i += 1)"
    assert zig_src =~ "while (muro__j < muro__n) : (muro__j += 1)"
    assert zig_src =~ "pub fn pullX("
    assert zig_src =~ "pub fn doubleNat("

    assert {:ok, outline} = Muro.Emit.Zig.outline(ctx.book, "galaxy")
    assert Enum.any?(outline.signatures, &(&1.source == "pullX" and &1.ret == "!*const Vec"))

    if zig = find_exe("zig") do
      run_dir = tmp_dir!("gfold2-zig-run")
      File.write!(Path.join(run_dir, "galaxy.zig"), zig_src)

      main_zig = """
      const std = @import("std");
      const g = @import("galaxy.zig");

      const vnil_val: g.Vec = .vnil;

      fn mkVec(alloc: std.mem.Allocator, bits: []const u32) !*const g.Vec {
          var res: *const g.Vec = &vnil_val;
          var k: usize = 0;
          while (k < bits.len) : (k += 1) {
              const f: f32 = @bitCast(bits[bits.len - 1 - k]);
              const b = try g.muro__box_f32(alloc, f);
              const node = try alloc.create(g.Vec);
              node.* = .{ .vcons = .{ .muro__f_0 = @as(u64, @intCast(k)), .muro__f_1 = g.muro__erase(b), .muro__f_2 = res } };
              res = node;
          }
          return res;
      }

      fn printVec(label: []const u8, v: *const g.Vec) void {
          std.debug.print("{s}=", .{label});
          var cur = v;
          var first = true;
          while (true) {
              switch (cur.*) {
                  .vnil => break,
                  .vcons => |p| {
                      if (!first) std.debug.print(",", .{});
                      first = false;
                      const f = g.muro__unbox_f32(p.muro__f_1);
                      std.debug.print("{X:0>8}", .{@as(u32, @bitCast(f))});
                      cur = p.muro__f_2;
                  },
              }
          }
          std.debug.print("\\n", .{});
      }

      pub fn main() !void {
          var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
          defer arena.deinit();
          const alloc = arena.allocator();
          const gf: f32 = @bitCast(@as(u32, #{hex32(ctx.pull_g)}));
          const epsf: f32 = @bitCast(@as(u32, #{hex32(ctx.pull_eps)}));
          const empty = [_]u32{};
          const one_x = [_]u32{#{hex32(f32_bits(1.25))}};
          const one_y = [_]u32{#{hex32(f32_bits(-0.5))}};
          const pull_xs = [_]u32{#{zig_u32_list(ctx.pull_xs)}};
          const pull_ys = [_]u32{#{zig_u32_list(ctx.pull_ys)}};
          const order_xs = [_]u32{#{zig_u32_list(ctx.order_xs)}};
          const order_ys = [_]u32{#{zig_u32_list(ctx.order_ys)}};
          const edge_xs = [_]u32{#{zig_u32_list(ctx.edge_xs)}};
          const edge_ys = [_]u32{#{zig_u32_list(ctx.edge_ys)}};

          printVec("pull_empty", try g.pullX(alloc, gf, epsf, try mkVec(alloc, &empty), try mkVec(alloc, &empty)));
          printVec("pull_one", try g.pullX(alloc, gf, epsf, try mkVec(alloc, &one_x), try mkVec(alloc, &one_y)));
          printVec("pull_4", try g.pullX(alloc, gf, epsf, try mkVec(alloc, &pull_xs), try mkVec(alloc, &pull_ys)));
          printVec("pair_order", try g.pairSum(alloc, try mkVec(alloc, &order_xs), try mkVec(alloc, &order_ys)));
          printVec("same_xs", try g.sameXs(alloc, try mkVec(alloc, &pull_xs)));
          printVec("edge_4", try g.edgeOps(alloc, try mkVec(alloc, &edge_xs), try mkVec(alloc, &edge_ys)));
          printVec("special_4", try g.specialBits(alloc, try mkVec(alloc, &edge_xs), try mkVec(alloc, &edge_ys)));
          printVec("scope_4", try g.scopeLane(alloc, try mkVec(alloc, &pull_xs), try mkVec(alloc, &pull_ys)));
          std.debug.print("double_nat={d}\\n", .{g.doubleNat(7)});
      }
      """

      File.write!(Path.join(run_dir, "main.zig"), main_zig)
      {rout, rstatus} = System.cmd(zig, ["run", "main.zig"], cd: run_dir, stderr_to_stdout: true)
      assert rstatus == 0, rout
      assert_results_match!(parse_kv(rout), ctx.refs, "14")
    end
  end

  test "javascript lowers gfold2 to nested loops, runs on node, and matches Muro.IR.Eval bit for bit",
       ctx do
    assert {:ok, mjs, dts} = Muro.Emit.JS.render(ctx.book, "galaxy", path: ctx.path)
    assert mjs =~ "for (let muro__i = 0; muro__i < muro__n; muro__i++)"
    assert mjs =~ "for (let muro__j = 0; muro__j < muro__n; muro__j++)"
    assert mjs =~ "export function pullX("
    assert dts =~ "export type F32 = number;"
    assert dts =~ "export function pullX(g: F32, eps: F32, xs: Vec<F32>, ys: Vec<F32>): Vec<F32>;"

    assert {:ok, outline} = Muro.Emit.JS.outline(ctx.book, "galaxy")
    assert Enum.any?(outline.signatures, &(&1.source == "pullX"))

    if node = find_exe("node") do
      run_dir = tmp_dir!("gfold2-js-run")
      File.write!(Path.join(run_dir, "galaxy.mjs"), mjs)

      run_mjs = """
      import { pullX, pairSum, sameXs, edgeOps, specialBits, scopeLane, doubleNat, muro__data } from "./galaxy.mjs";

      const buf = new ArrayBuffer(4);
      const f32 = new Float32Array(buf);
      const u32 = new Uint32Array(buf);
      function u2f(b) { u32[0] = b >>> 0; return f32[0]; }
      function f2hex(x) { f32[0] = x; return u32[0].toString(16).toUpperCase().padStart(8, "0"); }

      function mkVec(bits) {
        let res = muro__data("vnil");
        for (let k = 0; k < bits.length; k++) {
          res = muro__data("vcons", BigInt(k), u2f(bits[bits.length - 1 - k]), res);
        }
        return res;
      }

      function show(label, v) {
        const out = [];
        for (let cur = v; cur && cur.tag === "vcons"; cur = cur.fields[2]) {
          out.push(f2hex(cur.fields[1]));
        }
        console.log(`${label}=${out.join(",")}`);
      }

      const g = u2f(#{hex32(ctx.pull_g)});
      const eps = u2f(#{hex32(ctx.pull_eps)});
      show("pull_empty", pullX(g, eps, mkVec([]), mkVec([])));
      show("pull_one", pullX(g, eps, mkVec([#{hex32(f32_bits(1.25))}]), mkVec([#{hex32(f32_bits(-0.5))}])));
      show("pull_4", pullX(g, eps, mkVec([#{zig_u32_list(ctx.pull_xs)}]), mkVec([#{zig_u32_list(ctx.pull_ys)}])));
      show("pair_order", pairSum(mkVec([#{zig_u32_list(ctx.order_xs)}]), mkVec([#{zig_u32_list(ctx.order_ys)}])));
      show("same_xs", sameXs(mkVec([#{zig_u32_list(ctx.pull_xs)}])));
      show("edge_4", edgeOps(mkVec([#{zig_u32_list(ctx.edge_xs)}]), mkVec([#{zig_u32_list(ctx.edge_ys)}])));
      show("special_4", specialBits(mkVec([#{zig_u32_list(ctx.edge_xs)}]), mkVec([#{zig_u32_list(ctx.edge_ys)}])));
      show("scope_4", scopeLane(mkVec([#{zig_u32_list(ctx.pull_xs)}]), mkVec([#{zig_u32_list(ctx.pull_ys)}])));
      console.log(`double_nat=${doubleNat(7n).toString()}`);
      """

      File.write!(Path.join(run_dir, "run.mjs"), run_mjs)
      {rout, rstatus} = System.cmd(node, ["run.mjs"], cd: run_dir, stderr_to_stdout: true)
      assert rstatus == 0, rout
      assert_results_match!(parse_kv(rout), ctx.refs, "14")
    end
  end

  test "elixir lowers gfold2 to nested loops, compiles cleanly, and matches Muro.IR.Eval bit for bit",
       ctx do
    mod = MuroGfold2CpuElixirTestMod
    assert {:ok, ex_src} = Muro.emit_file(ctx.path, mod)
    assert ex_src =~ "def pullX("
    assert ex_src =~ "Enum.reduce(muro__pairs"
    assert ex_src =~ "Muro.F32.rsqrt("
    refute ex_src =~ "# c:machine in pullX"
    refute ex_src =~ "defp sq("

    assert {:ok, outline} = Muro.Emit.outline(:elixir, ctx.book, ctx.path)
    assert Enum.any?(outline.signatures, &(&1.source == "pullX"))

    on_exit(fn ->
      :code.purge(mod)
      :code.delete(mod)
    end)

    Code.compile_string(ex_src)

    got = %{
      pull_empty:
        read_ex_vec(apply(mod, :pullX, [ctx.pull_g, ctx.pull_eps, mk_ex_vec([]), mk_ex_vec([])])),
      pull_one:
        read_ex_vec(
          apply(mod, :pullX, [
            ctx.pull_g,
            ctx.pull_eps,
            mk_ex_vec([f32_bits(1.25)]),
            mk_ex_vec([f32_bits(-0.5)])
          ])
        ),
      pull_4:
        read_ex_vec(
          apply(mod, :pullX, [
            ctx.pull_g,
            ctx.pull_eps,
            mk_ex_vec(ctx.pull_xs),
            mk_ex_vec(ctx.pull_ys)
          ])
        ),
      pair_order:
        read_ex_vec(apply(mod, :pairSum, [mk_ex_vec(ctx.order_xs), mk_ex_vec(ctx.order_ys)])),
      same_xs: read_ex_vec(apply(mod, :sameXs, [mk_ex_vec(ctx.pull_xs)])),
      edge_4: read_ex_vec(apply(mod, :edgeOps, [mk_ex_vec(ctx.edge_xs), mk_ex_vec(ctx.edge_ys)])),
      special_4:
        read_ex_vec(apply(mod, :specialBits, [mk_ex_vec(ctx.edge_xs), mk_ex_vec(ctx.edge_ys)])),
      scope_4:
        read_ex_vec(apply(mod, :scopeLane, [mk_ex_vec(ctx.pull_xs), mk_ex_vec(ctx.pull_ys)]))
    }

    assert got == ctx.refs
    assert apply(mod, :doubleNat, [7]) == 14
  end

  test "go lowers gfold2 to nested loops and matches Muro.IR.Eval bit for bit when go is available",
       ctx do
    assert {:ok, go_src} = Muro.Emit.Go.render(ctx.book, ctx.path, package: "galaxy")
    assert go_src =~ "for muroI := 0; muroI < muroN; muroI++"
    assert go_src =~ "for muroJ := 0; muroJ < muroN; muroJ++"
    assert go_src =~ "func PullX("
    assert go_src =~ "func DoubleNat("
    assert go_src =~ "\"math\""

    assert {:ok, outline} = Muro.Emit.Go.Pure.outline(ctx.book)
    assert Enum.any?(outline, &(&1.name == "pullX" and &1.go == "PullX"))

    if go = find_go() do
      run_dir = tmp_dir!("gfold2-go-run")
      File.write!(Path.join(run_dir, "go.mod"), "module gfold2test\n\ngo 1.21\n")
      File.mkdir_p!(Path.join(run_dir, "galaxy"))
      File.write!(Path.join(run_dir, "galaxy/galaxy.go"), go_src)

      main_go = """
      package main

      import (
      \t"fmt"
      \t"math"
      \t"math/big"
      \t"strings"
      \t"gfold2test/galaxy"
      )

      func mkVec(bits []uint32) galaxy.Vec_2[float32] {
      \tvar res galaxy.Vec_2[float32] = galaxy.Vnil[float32]()
      \tfor k := 0; k < len(bits); k++ {
      \t\tres = galaxy.Vcons[float32](big.NewInt(int64(k)), math.Float32frombits(bits[len(bits)-1-k]), res)
      \t}
      \treturn res
      }

      func show(label string, v galaxy.Vec_2[float32], err error) {
      \tif err != nil {
      \t\tpanic(err)
      \t}
      \tvar out []string
      \tfor cur := v; ; {
      \t\tswitch node := cur.(type) {
      \t\tcase galaxy.Vec_2Vcons[float32]:
      \t\t\tout = append(out, fmt.Sprintf("%08X", math.Float32bits(node.F1)))
      \t\t\tcur = node.F2
      \t\tdefault:
      \t\t\tcur = nil
      \t\t}
      \t\tif cur == nil {
      \t\t\tbreak
      \t\t}
      \t}
      \tfmt.Printf("%s=%s\\n", label, strings.Join(out, ","))
      }

      func main() {
      \tg := math.Float32frombits(#{hex32(ctx.pull_g)})
      \teps := math.Float32frombits(#{hex32(ctx.pull_eps)})
      \tpullXS := []uint32{#{zig_u32_list(ctx.pull_xs)}}
      \tpullYS := []uint32{#{zig_u32_list(ctx.pull_ys)}}
      \torderXS := []uint32{#{zig_u32_list(ctx.order_xs)}}
      \torderYS := []uint32{#{zig_u32_list(ctx.order_ys)}}
      \tedgeXS := []uint32{#{zig_u32_list(ctx.edge_xs)}}
      \tedgeYS := []uint32{#{zig_u32_list(ctx.edge_ys)}}

      \tv0, e0 := galaxy.PullX(g, eps, mkVec(nil), mkVec(nil))
      \tshow("pull_empty", v0, e0)
      \tv1, e1 := galaxy.PullX(g, eps, mkVec([]uint32{#{hex32(f32_bits(1.25))}}), mkVec([]uint32{#{hex32(f32_bits(-0.5))}}))
      \tshow("pull_one", v1, e1)
      \tv2, e2 := galaxy.PullX(g, eps, mkVec(pullXS), mkVec(pullYS))
      \tshow("pull_4", v2, e2)
      \tv3, e3 := galaxy.PairSum(mkVec(orderXS), mkVec(orderYS))
      \tshow("pair_order", v3, e3)
      \tv4, e4 := galaxy.SameXs(mkVec(pullXS))
      \tshow("same_xs", v4, e4)
      \tv5, e5 := galaxy.EdgeOps(mkVec(edgeXS), mkVec(edgeYS))
      \tshow("edge_4", v5, e5)
      \tv6, e6 := galaxy.SpecialBits(mkVec(edgeXS), mkVec(edgeYS))
      \tshow("special_4", v6, e6)
      \tv7, e7 := galaxy.ScopeLane(mkVec(pullXS), mkVec(pullYS))
      \tshow("scope_4", v7, e7)
      \tdn, edn := galaxy.DoubleNat(big.NewInt(7))
      \tif edn != nil {
      \t\tpanic(edn)
      \t}
      \tfmt.Printf("double_nat=%s\\n", dn.String())
      }
      """

      File.write!(Path.join(run_dir, "main.go"), main_go)
      {rout, rstatus} = System.cmd(go, ["run", "."], cd: run_dir, stderr_to_stdout: true)
      assert rstatus == 0, rout
      assert_results_match!(parse_kv(rout), ctx.refs, "14")
    end
  end

  test "carried exported F32 helper stays commented while gfold2 still inlines it" do
    dir = tmp_dir!("gfold2-carried")
    path = Path.join(dir, "carried.muro")
    File.write!(path, @carried_helper_src)
    {:ok, loaded} = Muro.Load.file(path)
    book = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    assert {:ok, rs} = Muro.Emit.Rust.render(book, "carried")
    assert rs =~ "// c:machine in sqPub (fmul)"
    assert rs =~ "pub fn pullCarried("
    assert rs =~ "for muro__i in 0..muro__n"

    assert {:ok, {_h, c}} = Muro.Emit.C.render(book, "carried", path: path)
    assert c =~ "/* c:machine in sqPub (fmul) */"
    assert c =~ "pullCarried("

    assert {:ok, zig} = Muro.Emit.Zig.render(book, "carried")
    assert zig =~ "// c:machine in sqPub (fmul)"
    assert zig =~ "pub fn pullCarried("

    assert {:ok, mjs, _dts} = Muro.Emit.JS.render(book, "carried", path: path)
    assert mjs =~ "// c:machine in sqPub (fmul)"
    assert mjs =~ "export function pullCarried("

    assert {:ok, go} = Muro.Emit.Go.render(book, path, package: "carried")
    assert go =~ "// go: machine in sqPub (fmul)"
    assert go =~ "func PullCarried("

    assert {:ok, ex} = Muro.emit_file(path, MuroGfold2CarriedEx)
    assert ex =~ "# c:machine in sqPub (fmul)"
    assert ex =~ "def pullCarried("
  end

  test "backends without gfold2 lowering keep refusing with clear messages", ctx do
    assert {:error, "haskell: machine in sq (fmul)"} =
             Muro.Emit.Haskell.render(ctx.book, ctx.path, [])

    assert {:error, "v: machine in sq (fmul)"} = Muro.Emit.V.render(ctx.book, ctx.path, [])

    assert {:error, "lean: machine in sq (fmul)"} =
             Muro.Emit.Lean.render(ctx.book, ctx.path, [])

    assert {:error, "c:machine in sq (fmul)"} = Muro.Emit.Rattle.render(ctx.book, "galaxy")
    assert {:error, "cobol: machine in sq (fmul)"} = Muro.Emit.Cobol.render(ctx.book, ctx.path)
    assert {:error, "c:machine in sq (fmul)"} = Muro.Emit.F32Refuse.prepare(ctx.book, :nif)

    assert {:error, "c:session in device (session)"} =
             Muro.Emit.Python.render(ctx.book, "galaxy", path: ctx.path)

    assert {:error, "bend: session in device"} = Muro.Emit.Bend.render(ctx.book, "galaxy")

    assert {:ok, asm_src} = Muro.Emit.Asm.render(ctx.book, "galaxy")
    assert asm_src =~ "@ asm: machine in pullX (fadd)"

    {:ok, _mbi_img, mbi_notes} = Muro.Emit.Mbi.render(Muro.Prelude.for_emit(ctx.loaded))
    assert mbi_notes =~ "mbi:machine in pullX (fadd)"

    # A standalone gfold2 book with no helper names the gfold2 run itself.
    solo_path = Path.join(ctx.dir, "solo.muro")

    File.write!(solo_path, """
    import "std:gpu.muro"
    def pairSum : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Π (+ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+xs : Vec F32 n) → λ (+ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          fadd acc (fadd (fsub xj xi) yj)) (f32 0.0)
    """)

    {:ok, solo_loaded} = Muro.Load.file(solo_path)
    solo_book = solo_loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    assert {:error, "haskell: machine in pairSum (fadd)"} =
             Muro.Emit.Haskell.render(solo_book, solo_path, [])

    assert {:error, "v: machine in pairSum (fadd)"} = Muro.Emit.V.render(solo_book, solo_path, [])

    assert {:error, "lean: machine in pairSum (fadd)"} =
             Muro.Emit.Lean.render(solo_book, solo_path, [])

    assert {:error, "c:machine in pairSum (fadd)"} = Muro.Emit.Rattle.render(solo_book, "solo")

    assert {:error, "cobol: machine in pairSum (fadd)"} =
             Muro.Emit.Cobol.render(solo_book, solo_path)

    assert {:error, "c:machine in pairSum (fadd)"} =
             Muro.Emit.F32Refuse.prepare(solo_book, :nif)
  end

  test "non-gfold2 F32 element runs still refuse on CPU backends" do
    {:ok, loaded} = Muro.Load.file("examples/gpu_f32_kernels.muro")
    book = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    assert {:error, "c:machine in saxpy (fadd)"} = Muro.Emit.Rust.render(book, "gpu_f32_kernels")

    assert {:error, "c:machine in saxpy (fadd)"} =
             Muro.Emit.C.render(book, "gpu_f32_kernels", path: "examples/gpu_f32_kernels.muro")

    assert {:error, "c:machine in saxpy (fadd)"} = Muro.Emit.Zig.render(book, "gpu_f32_kernels")

    assert {:error, "c:machine in saxpy (fadd)"} =
             Muro.Emit.JS.render(book, "gpu_f32_kernels", path: "examples/gpu_f32_kernels.muro")

    assert {:error, "go: machine in saxpy (fadd)"} =
             Muro.Emit.Go.render(book, "examples/gpu_f32_kernels.muro", [])
  end

  # -- helpers ---------------------------------------------------------------

  defp assert_results_match!(kv, refs, expected_double_nat) do
    for {key, expected_bits} <- refs do
      k = Atom.to_string(key)
      expected_str = Enum.map_join(expected_bits, ",", &pad_hex/1)

      assert Map.fetch!(kv, k) == expected_str,
             "mismatch on #{k}: got #{kv[k]}, want #{expected_str}"
    end

    assert Map.fetch!(kv, "double_nat") == expected_double_nat
  end

  defp parse_kv(output) do
    output
    |> String.split("\n", trim: true)
    |> Map.new(fn line ->
      [k, v] = String.split(line, "=", parts: 2)
      {k, v}
    end)
  end

  defp f32_bits(f) when is_number(f) do
    <<b::32-big>> = <<f::float-32-big>>
    b
  end

  defp bits_list(fs), do: Enum.map(fs, &f32_bits/1)

  defp pad_hex(b), do: b |> Integer.to_string(16) |> String.pad_leading(8, "0")
  defp hex32(b), do: "0x" <> pad_hex(b)
  defp rust_u32_list(bs), do: Enum.map_join(bs, ", ", &"#{hex32(&1)}u32")
  defp c_u32_list(bs), do: Enum.map_join(bs, ", ", &"#{hex32(&1)}u")
  defp zig_u32_list(bs), do: Enum.map_join(bs, ", ", &hex32/1)

  defp mk_ir_vec(bits) do
    bits
    |> Enum.reverse()
    |> Enum.with_index()
    |> Enum.reduce({:con, "Vec", "vnil", []}, fn {b, idx}, tail ->
      {:con, "Vec", "vcons", [{:nat, idx}, {:f32, b}, tail]}
    end)
  end

  defp read_ir_vec(val) do
    Stream.unfold(val, fn
      {:con, "Vec", "vnil", []} -> nil
      {:con, "Vec", "vcons", [_, {:f32, b}, tail]} -> {b, tail}
    end)
    |> Enum.to_list()
  end

  defp eval_gfold2(funs, name, scalars, xs, ys) do
    args = Enum.map(scalars, &{:f32, &1}) ++ [mk_ir_vec(xs), mk_ir_vec(ys)]
    {:ok, res} = Muro.IR.Eval.call(funs, name, args)
    read_ir_vec(res)
  end

  defp eval_gfold2_one(funs, name, xs) do
    {:ok, res} = Muro.IR.Eval.call(funs, name, [mk_ir_vec(xs)])
    read_ir_vec(res)
  end

  defp mk_ex_vec(bits) do
    bits
    |> Enum.reverse()
    |> Enum.with_index()
    |> Enum.reduce(:vnil, fn {b, idx}, tail -> {:vcons, idx, b, tail} end)
  end

  defp read_ex_vec(val) do
    Stream.unfold(val, fn
      :vnil -> nil
      {:vcons, _, b, tail} -> {b, tail}
    end)
    |> Enum.to_list()
  end

  defp tmp_dir!(prefix) do
    dir = Path.join(System.tmp_dir!(), "muro-#{prefix}-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
