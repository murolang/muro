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
      File.write!(Path.join(rt_dir, "lib.rs"), "pub mod muro_rt;\npub mod galaxy;\n")

      {rt_out, rt_status} =
        System.cmd(
          rustc,
          ~w(--crate-type lib --edition 2021 -D warnings lib.rs -o libgalaxy_rt.rlib),
          cd: rt_dir,
          stderr_to_stdout: true
        )

      assert rt_status == 0, rt_out
    end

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
    assert c =~ "for (muro__nat muro__i = 0; muro__i < muro__n;"
    assert c =~ "for (muro__nat muro__j = 0; muro__j < muro__n;"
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

  test "IR passes (Share, Loop, Rep, Anf, Check) and all CPU backends handle non-gfold2 callers of gfold2" do
    src = """
    import "std:gpu.muro"

    def sameXs : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+xs : Vec F32 n) →
        gfold2 n xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          fadd acc (fadd xi xj)) (f32 0.0)

    def sameXsInt : run internal Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+xs : Vec F32 n) →
        gfold2 n xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          fadd acc (fsub xj xi)) (f32 0.0)

    def pairSum : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Π (+ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+xs : Vec F32 n) → λ (+ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          fadd acc (fadd (fsub xj xi) yj)) (f32 0.0)

    def chainSame : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+xs : Vec F32 n) →
        sameXs n (sameXs n xs)

    def wrapSame : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+xs : Vec F32 n) →
        sameXsInt n xs

    def pairTwice : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+xs : Vec F32 n) →
        pairSum n (sameXs n xs) (sameXs n xs)
    """

    dir = tmp_dir!("gfold2-callers")
    path = Path.join(dir, "callers.muro")
    File.write!(path, src)
    {:ok, loaded} = Muro.Load.file(path)
    book = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    # Verify IR passes handle {:gfold2, plan} bodies directly.
    plans = Muro.Emit.Gfold2.plans(book)
    filtered = Muro.Emit.Gfold2.filter_book(book, plans)
    assert {:ok, funs} = Muro.IR.elaborate(filtered, refuse_f32: true, gfold2: plans)
    shared = Muro.IR.Share.funs(funs)
    looped = Muro.IR.Loop.funs(shared, book: filtered)
    assert :ok == Muro.IR.Rep.check(shared, filtered)
    anf = Muro.IR.Anf.funs(shared, book: filtered)
    assert Muro.IR.Anf.anf?(anf)
    assert :ok == Muro.IR.Check.check(shared, book: filtered)
    assert :ok == Muro.IR.Check.check(looped, book: filtered)

    # Confirm Share hoisted the repeated sameXs call in pairTwice.
    pair_twice = Enum.find(shared, &(&1.name == "pairTwice"))
    assert match?({:let, _, {:data, "Vec"}, _, {:call, "sameXs", _}, _}, pair_twice.body)

    # Compute bit-exact references via Muro.IR.Eval.
    {:ok, eval_funs} = Muro.IR.elaborate(book, closures: true, refuse_f32: false)
    xs = bits_list([0.5, -1.25, 2.0, -0.25])

    refs = %{
      chain: eval_gfold2_one(eval_funs, "chainSame", xs),
      wrap: eval_gfold2_one(eval_funs, "wrapSame", xs),
      twice: eval_gfold2_one(eval_funs, "pairTwice", xs)
    }

    # C (-Wall -Wextra -Werror)
    assert {:ok, {h, c}} = Muro.Emit.C.render(book, "callers", path: path)

    if cc = find_exe("cc") do
      c_dir = tmp_dir!("gfold2-callers-c")
      File.write!(Path.join(c_dir, "callers.h"), h)
      File.write!(Path.join(c_dir, "callers.c"), c)

      File.write!(
        Path.join(c_dir, "main.c"),
        """
        #include <stdio.h>
        #include <stdlib.h>
        #include "callers.h"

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
          uint32_t xs[] = {#{c_u32_list(xs)}};
          print_vec("chain", chainSame(mk_vec(xs, 4)));
          print_vec("wrap", wrapSame(mk_vec(xs, 4)));
          print_vec("twice", pairTwice(mk_vec(xs, 4)));
          return 0;
        }
        """
      )

      {cout, cstatus} =
        System.cmd(
          cc,
          ~w(-Wall -Wextra -Werror -std=c11 -Wpedantic callers.c main.c -o main),
          cd: c_dir,
          stderr_to_stdout: true
        )

      assert cstatus == 0, cout
      {rout, rstatus} = System.cmd(Path.join(c_dir, "main"), [], stderr_to_stdout: true)
      assert rstatus == 0, rout
      assert_kv_bits!(parse_kv(rout), refs)
    end

    # Rust (-D warnings)
    assert {:ok, rs} = Muro.Emit.Rust.render(book, "callers")

    if rustc = find_exe("rustc") do
      rs_dir = tmp_dir!("gfold2-callers-rs")

      File.write!(
        Path.join(rs_dir, "main.rs"),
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
              loop {
                  match &*cur.0 {
                      muro__node_Vec::vnil => break,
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
              let xs = [#{rust_u32_list(xs)}];
              println!("chain={}", test_read_vec(&chainSame(test_mk_vec(&xs))));
              println!("wrap={}", test_read_vec(&wrapSame(test_mk_vec(&xs))));
              println!("twice={}", test_read_vec(&pairTwice(test_mk_vec(&xs))));
          }
          """
      )

      {cout, cstatus} =
        System.cmd(rustc, ~w(--edition 2021 -D warnings main.rs -o main),
          cd: rs_dir,
          stderr_to_stdout: true
        )

      assert cstatus == 0, cout
      {rout, rstatus} = System.cmd(Path.join(rs_dir, "main"), [], stderr_to_stdout: true)
      assert rstatus == 0, rout
      assert_kv_bits!(parse_kv(rout), refs)
    end

    # Zig
    assert {:ok, zig_src} = Muro.Emit.Zig.render(book, "callers")

    if zig = find_exe("zig") do
      z_dir = tmp_dir!("gfold2-callers-zig")
      File.write!(Path.join(z_dir, "callers.zig"), zig_src)

      File.write!(
        Path.join(z_dir, "main.zig"),
        """
        const std = @import("std");
        const g = @import("callers.zig");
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
            const xs = [_]u32{#{zig_u32_list(xs)}};
            printVec("chain", try g.chainSame(alloc, try mkVec(alloc, &xs)));
            printVec("wrap", try g.wrapSame(alloc, try mkVec(alloc, &xs)));
            printVec("twice", try g.pairTwice(alloc, try mkVec(alloc, &xs)));
        }
        """
      )

      {rout, rstatus} = System.cmd(zig, ["run", "main.zig"], cd: z_dir, stderr_to_stdout: true)
      assert rstatus == 0, rout
      assert_kv_bits!(parse_kv(rout), refs)
    end

    # JS
    assert {:ok, mjs, _dts} = Muro.Emit.JS.render(book, "callers", path: path)

    if node = find_exe("node") do
      js_dir = tmp_dir!("gfold2-callers-js")
      File.write!(Path.join(js_dir, "callers.mjs"), mjs)

      File.write!(
        Path.join(js_dir, "run.mjs"),
        """
        import { chainSame, wrapSame, pairTwice, muro__data } from "./callers.mjs";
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
          for (let cur = v; cur && cur.tag === "vcons"; cur = cur.fields[2]) out.push(f2hex(cur.fields[1]));
          console.log(`${label}=${out.join(",")}`);
        }
        const xs = [#{zig_u32_list(xs)}];
        show("chain", chainSame(mkVec(xs)));
        show("wrap", wrapSame(mkVec(xs)));
        show("twice", pairTwice(mkVec(xs)));
        """
      )

      {rout, rstatus} = System.cmd(node, ["run.mjs"], cd: js_dir, stderr_to_stdout: true)
      assert rstatus == 0, rout
      assert_kv_bits!(parse_kv(rout), refs)
    end

    # Go
    assert {:ok, go_src} = Muro.Emit.Go.render(book, path, package: "callers")

    if go = find_go() do
      go_dir = tmp_dir!("gfold2-callers-go")
      File.write!(Path.join(go_dir, "go.mod"), "module callerstest\n\ngo 1.21\n")
      File.mkdir_p!(Path.join(go_dir, "callers"))
      File.write!(Path.join(go_dir, "callers/callers.go"), go_src)

      File.write!(
        Path.join(go_dir, "main.go"),
        """
        package main

        import (
        \t"fmt"
        \t"math"
        \t"math/big"
        \t"strings"
        \t"callerstest/callers"
        )

        func mkVec(bits []uint32) callers.Vec_2[float32] {
        \tvar res callers.Vec_2[float32] = callers.Vnil[float32]()
        \tfor k := 0; k < len(bits); k++ {
        \t\tres = callers.Vcons[float32](big.NewInt(int64(k)), math.Float32frombits(bits[len(bits)-1-k]), res)
        \t}
        \treturn res
        }

        func show(label string, v callers.Vec_2[float32], err error) {
        \tif err != nil {
        \t\tpanic(err)
        \t}
        \tvar out []string
        \tfor cur := v; ; {
        \t\tswitch node := cur.(type) {
        \t\tcase callers.Vec_2Vcons[float32]:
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
        \txs := []uint32{#{zig_u32_list(xs)}}
        \tv0, e0 := callers.ChainSame(mkVec(xs))
        \tshow("chain", v0, e0)
        \tv1, e1 := callers.WrapSame(mkVec(xs))
        \tshow("wrap", v1, e1)
        \tv2, e2 := callers.PairTwice(mkVec(xs))
        \tshow("twice", v2, e2)
        }
        """
      )

      {rout, rstatus} = System.cmd(go, ["run", "."], cd: go_dir, stderr_to_stdout: true)
      assert rstatus == 0, rout
      assert_kv_bits!(parse_kv(rout), refs)
    end

    # Elixir (zero compiler warnings)
    mod = MuroGfold2CallersElixirTestMod
    assert {:ok, ex_src} = Muro.emit_file(path, mod)

    on_exit(fn ->
      :code.purge(mod)
      :code.delete(mod)
    end)

    warnings =
      ExUnit.CaptureIO.capture_io(:stderr, fn ->
        Code.compile_string(ex_src)
      end)

    assert warnings == "", "unexpected Elixir warnings: #{warnings}"

    assert %{
             chain: read_ex_vec(apply(mod, :chainSame, [mk_ex_vec(xs)])),
             wrap: read_ex_vec(apply(mod, :wrapSame, [mk_ex_vec(xs)])),
             twice: read_ex_vec(apply(mod, :pairTwice, [mk_ex_vec(xs)]))
           } == refs
  end

  test "type-only F32 runs (hold, mkVec1, firstF) beside gfold2 stay refused on C, Rust, Zig, JS, and Go" do
    base = """
    import "std:gpu.muro"

    def sameXs : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+xs : Vec F32 n) →
        gfold2 n xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          fadd acc (fadd xi xj)) (f32 0.0)
    """

    cases = [
      {"hold", "def hold : run Π (x : F32) → F32 := λ (x : F32) → x"},
      {"mkVec1", "def mkVec1 : run Π (x : F32) → Vec F32 1 := λ (x : F32) → vcons 0 x vnil"},
      {"firstF",
       "def firstF : run Π (-n : Nat) → Π (xs : Vec F32 (suc n)) → F32 := λ (-n : Nat) → λ (xs : Vec F32 (suc n)) → vhead F32 n xs"}
    ]

    dir = tmp_dir!("gfold2-type-only-f32")

    for {name, decl} <- cases do
      path = Path.join(dir, "with_#{name}.muro")
      File.write!(path, base <> "\n" <> decl <> "\n")
      {:ok, loaded} = Muro.Load.file(path)
      book = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

      c_err = "c:machine: run #{name}"
      js_err = "c:machine in #{name} (F32)"
      go_err = "go: machine in #{name}"

      assert {:error, ^c_err} = Muro.Emit.C.render(book, "with_#{name}", path: path)
      assert {:error, ^c_err} = Muro.Emit.C.outline(book, "with_#{name}")
      assert {:error, ^c_err} = Muro.Emit.Rust.render(book, "with_#{name}")
      assert {:error, ^c_err} = Muro.Emit.Rust.outline(book, "with_#{name}")
      assert {:error, ^c_err} = Muro.Emit.Zig.render(book, "with_#{name}")
      assert {:error, ^c_err} = Muro.Emit.Zig.outline(book, "with_#{name}")
      assert {:error, ^js_err} = Muro.Emit.JS.render(book, "with_#{name}", path: path)
      assert {:error, ^js_err} = Muro.Emit.JS.outline(book, "with_#{name}")
      assert {:error, ^go_err} = Muro.Emit.Go.render(book, path, [])
      assert {:error, ^go_err} = Muro.Emit.Go.Pure.outline(book)
    end

    # A non-gfold2 run extracting an F32 from a Vec and passing it to a gfold2 scalar F32 param
    # is also refused rather than emitting broken opaque-to-float code.
    call_pull_path = Path.join(dir, "call_pull.muro")

    File.write!(
      call_pull_path,
      """
      import "std:gpu.muro"

      def scaleXs : run Π (+g : F32) → Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
        λ (+g : F32) → λ (-n : Nat) → λ (+xs : Vec F32 n) →
          gfold2 n xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
            fadd acc (fmul g (fadd xi xj))) (f32 0.0)

      def badPass : run Π (-n : Nat) → Π (+xs : Vec F32 (suc n)) → Vec F32 (suc n) :=
        λ (-n : Nat) → λ (+xs : Vec F32 (suc n)) →
          scaleXs (vhead F32 n xs) (suc n) xs
      """
    )

    {:ok, cp_loaded} = Muro.Load.file(call_pull_path)
    cp_book = cp_loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    assert {:error, "c:machine: run badPass"} = Muro.Emit.C.render(cp_book, "call_pull")
    assert {:error, "c:machine: run badPass"} = Muro.Emit.Rust.render(cp_book, "call_pull")
    assert {:error, "c:machine: run badPass"} = Muro.Emit.Zig.render(cp_book, "call_pull")

    assert {:error, "c:machine in badPass (F32)"} =
             Muro.Emit.JS.render(cp_book, "call_pull", path: call_pull_path)

    assert {:error, "go: machine in badPass"} = Muro.Emit.Go.render(cp_book, call_pull_path, [])
  end

  test "word types/ops, high-bit I64 literals, OOB shifts, unused let/dupShadow, let/if in zero, named step, and fneg(NaN) match Muro.IR.Eval bit for bit" do
    src = """
    import "std:gpu.muro"

    def step5 : run internal Π (xi : F32) → Π (yi : F32) → Π (xj : F32) → Π (yj : F32) → Π (acc : F32) → F32 :=
      λ (xi : F32) → λ (yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
        fadd acc (fsub (fmul xi yj) (fmul yi xj))

    def namedStepRun : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Π (+ys : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+xs : Vec F32 n) → λ (+ys : Vec F32 n) →
        gfold2 n xs ys step5 (f32 0.0)

    def initLetIf : run Π (+b : WBool) → Π (+a : F32) → Π (-n : Nat) → Π (+xs : Vec F32 n) → Π (+ys : Vec F32 n) → Vec F32 n :=
      λ (+b : WBool) → λ (+a : F32) → λ (-n : Nat) → λ (+xs : Vec F32 n) → λ (+ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          fadd acc (fadd xi (fsub xj yj)))
          ((λ (+z0 : F32) →
            match b motive (λ _ → F32)
              | wtrue => fadd z0 (f32 2.0)
              | wfalse => fsub z0 (f32 3.0)) (fmul a (f32 0.5)))

    def negNanDirect : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+xs : Vec F32 n) →
        gfold2 n xs xs (λ (_xi : F32) → λ (_yi : F32) → λ (_xj : F32) → λ (_yj : F32) → λ (_acc : F32) →
          fneg (fdiv (f32 0.0) (f32 0.0))) (fneg (fdiv (f32 0.0) (f32 0.0)))

    def dupShadow : run Π (+unusedP : F32) → Π (-n : Nat) → Π (+xs : Vec F32 n) → Π (+ys : Vec F32 n) → Vec F32 n :=
      λ (+unusedP : F32) → λ (-n : Nat) → λ (+xs : Vec F32 n) → λ (+ys : Vec F32 n) →
        gfold2 n xs ys (λ (xi : F32) → λ (yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          (λ (+lx : F32) →
            let (u, u) = (lx, xj) in
            let (w, w) = (yi, yj) in
            (λ (+_drop1 : F32) → (λ (+_drop2 : F32) → fadd (fadd acc u) (fadd lx w)) unusedP) lx) xi) (f32 0.0)

    def oobDrop : run Π (+u64p : U64) → Π (+flag : WBool) → Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (+u64p : U64) → λ (+flag : WBool) → λ (-n : Nat) → λ (+xs : Vec F32 n) →
        gfold2 n xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          (λ (+v : U64) →
            match (eqi (shli u64p 64) (shri v 64)) motive (λ _ → F32)
              | wtrue =>
                  (match (eqi (shli (match flag motive (λ _ → U64) | wtrue => toU64 7 | wfalse => toU64 9) 64) (toU64 0)) motive (λ _ → F32)
                    | wtrue => fadd acc (fadd xi xj)
                    | wfalse => acc)
              | wfalse => acc) (addi (toU64 1) (toU64 2))) (f32 0.0)

    def wordOps : run Π (+b : WBool) → Π (+u8v : U8) → Π (+u32v : U32) → Π (+u64v : U64) → Π (+i64v : I64) → Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (+b : WBool) → λ (+u8v : U8) → λ (+u32v : U32) → λ (+u64v : U64) → λ (+i64v : I64) → λ (-n : Nat) → λ (+xs : Vec F32 n) →
        gfold2 n xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          (λ (+a8 : U8) →
            (λ (+a32 : U32) →
              (λ (+a64 : U64) →
                (λ (+ai : I64) →
                  (λ (+c0 : WBool) →
                    (λ (+c1 : WBool) →
                      (λ (+c2 : WBool) →
                        (λ (+c3 : WBool) →
                          (λ (+c4 : WBool) →
                            match c0 motive (λ _ → F32)
                              | wtrue =>
                                  (match c1 motive (λ _ → F32)
                                    | wtrue =>
                                        (match c2 motive (λ _ → F32)
                                          | wtrue =>
                                              (match c3 motive (λ _ → F32)
                                                | wtrue =>
                                                    (match c4 motive (λ _ → F32)
                                                      | wtrue => fadd acc (fadd xi xj)
                                                      | wfalse => fadd acc (fsub xi xj))
                                                | wfalse => fadd acc (fmul xi (f32 2.0)))
                                          | wfalse => fadd acc (fmul xj (f32 3.0)))
                                    | wfalse => fadd acc (f32 5.0))
                              | wfalse =>
                                  (match b motive (λ _ → F32)
                                    | wtrue => fadd acc (f32 7.0)
                                    | wfalse => fadd acc (f32 11.0)))
                            (lei (shri (addi ai (toI64 9223372036854775808)) 64) (shri (subi ai (toI64 18446744073709551615)) 3)))
                          (lti (shli ai 64) (shri (toI64 18446744073709551615) 64)))
                        (lti (shri a64 64) (ori (shli a64 1) (toU64 1))))
                      (lti (shri a32 32) (addi (shli a32 1) (toU32 1))))
                    (lei (shli a8 8) (shri a8 0)))
                  (xori (ori (andi (noti i64v) (shli (toI64 18446744073709551615) 2)) (muli i64v (toI64 3))) (shli i64v 2)))
                (xori (ori (andi (noti u64v) (toU64 255)) (subi (addi u64v (toU64 9)) (muli u64v (toU64 2)))) (shri u64v 3)))
              (xori (ori (andi (noti u32v) (toU32 255)) (subi (addi u32v (toU32 7)) (muli u32v (toU32 3)))) (shri u32v 2)))
            (xori (ori (andi (noti u8v) (addi (toU8 200) (toU8 100))) (subi (addi u8v (toU8 5)) (muli u8v (toU8 3)))) (shri (shli u8v 1) 1))) (f32 0.0)
    """

    dir = tmp_dir!("gfold2-words")
    path = Path.join(dir, "words.muro")
    File.write!(path, src)
    {:ok, loaded} = Muro.Load.file(path)
    book = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    {:ok, eval_funs} = Muro.IR.elaborate(book, closures: true, refuse_f32: false)
    xs = bits_list([1.0, -2.5, 0.75])
    ys = bits_list([-0.5, 1.25, 3.0])
    i64_neg = 18_446_744_073_709_551_611
    i64_pos = 42

    eval_word_ops = fn b, u8v, u32v, u64v, i64v ->
      {:ok, res} =
        Muro.IR.Eval.call(eval_funs, "wordOps", [
          b,
          {:word, :u8, u8v},
          {:word, :u32, u32v},
          {:word, :u64, u64v},
          {:word, :i64, i64v},
          mk_ir_vec(xs)
        ])

      read_ir_vec(res)
    end

    {:ok, z_true} =
      Muro.IR.Eval.call(eval_funs, "initLetIf", [
        true,
        {:f32, f32_bits(4.0)},
        mk_ir_vec(xs),
        mk_ir_vec(ys)
      ])

    {:ok, z_false} =
      Muro.IR.Eval.call(eval_funs, "initLetIf", [
        false,
        {:f32, f32_bits(4.0)},
        mk_ir_vec(xs),
        mk_ir_vec(ys)
      ])

    {:ok, oob_res} =
      Muro.IR.Eval.call(eval_funs, "oobDrop", [{:word, :u64, 99}, true, mk_ir_vec(xs)])

    {:ok, dup_res} =
      Muro.IR.Eval.call(eval_funs, "dupShadow", [
        {:f32, f32_bits(9.0)},
        mk_ir_vec(xs),
        mk_ir_vec(ys)
      ])

    refs = %{
      named: eval_gfold2(eval_funs, "namedStepRun", [], xs, ys),
      zero_t: read_ir_vec(z_true),
      zero_f: read_ir_vec(z_false),
      neg_nan: eval_gfold2_one(eval_funs, "negNanDirect", xs),
      dup: read_ir_vec(dup_res),
      oob: read_ir_vec(oob_res),
      w_neg: eval_word_ops.(true, 200, 1_000_000, 123_456_789, i64_neg),
      w_pos: eval_word_ops.(false, 7, 13, 29, i64_pos)
    }

    assert refs.neg_nan == List.duplicate(0xFFC00000, 3)

    # C (-Wall -Wextra -Werror -std=c11 -Wpedantic; verifies GCC 16 -Werror=type-limits too)
    assert {:ok, {h, c}} = Muro.Emit.C.render(book, "words", path: path)

    if cc = find_exe("cc") do
      c_dir = tmp_dir!("gfold2-words-c")
      File.write!(Path.join(c_dir, "words.h"), h)
      File.write!(Path.join(c_dir, "words.c"), c)

      File.write!(
        Path.join(c_dir, "main.c"),
        """
        #include <stdio.h>
        #include <stdlib.h>
        #include <string.h>
        #include "words.h"

        static float u2f(uint32_t b) { float f; memcpy(&f, &b, 4); return f; }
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
          uint32_t xs[] = {#{c_u32_list(xs)}};
          uint32_t ys[] = {#{c_u32_list(ys)}};
          print_vec("named", namedStepRun(mk_vec(xs, 3), mk_vec(ys, 3)));
          print_vec("zero_t", initLetIf(1, u2f(#{hex32(f32_bits(4.0))}u), mk_vec(xs, 3), mk_vec(ys, 3)));
          print_vec("zero_f", initLetIf(0, u2f(#{hex32(f32_bits(4.0))}u), mk_vec(xs, 3), mk_vec(ys, 3)));
          print_vec("neg_nan", negNanDirect(mk_vec(xs, 3)));
          print_vec("dup", dupShadow(u2f(#{hex32(f32_bits(9.0))}u), mk_vec(xs, 3), mk_vec(ys, 3)));
          print_vec("oob", oobDrop(99ULL, 1, mk_vec(xs, 3)));
          print_vec("w_neg", wordOps(1, 200, 1000000u, 123456789ULL, -5LL, mk_vec(xs, 3)));
          print_vec("w_pos", wordOps(0, 7, 13u, 29ULL, 42LL, mk_vec(xs, 3)));
          return 0;
        }
        """
      )

      {cout, cstatus} =
        System.cmd(
          cc,
          ~w(-Wall -Wextra -Werror -std=c11 -Wpedantic words.c main.c -o main),
          cd: c_dir,
          stderr_to_stdout: true
        )

      assert cstatus == 0, cout
      {rout, rstatus} = System.cmd(Path.join(c_dir, "main"), [], stderr_to_stdout: true)
      assert rstatus == 0, rout
      assert_kv_bits!(parse_kv(rout), refs)
    end

    # Rust (-D warnings)
    assert {:ok, rs} = Muro.Emit.Rust.render(book, "words")

    if rustc = find_exe("rustc") do
      rs_dir = tmp_dir!("gfold2-words-rs")

      File.write!(
        Path.join(rs_dir, "main.rs"),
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
              let xs = [#{rust_u32_list(xs)}];
              let ys = [#{rust_u32_list(ys)}];
              println!("named={}", test_read_vec(&namedStepRun(test_mk_vec(&xs), test_mk_vec(&ys))));
              println!("zero_t={}", test_read_vec(&initLetIf(true, f32::from_bits(#{hex32(f32_bits(4.0))}u32), test_mk_vec(&xs), test_mk_vec(&ys))));
              println!("zero_f={}", test_read_vec(&initLetIf(false, f32::from_bits(#{hex32(f32_bits(4.0))}u32), test_mk_vec(&xs), test_mk_vec(&ys))));
              println!("neg_nan={}", test_read_vec(&negNanDirect(test_mk_vec(&xs))));
              println!("dup={}", test_read_vec(&dupShadow(f32::from_bits(#{hex32(f32_bits(9.0))}u32), test_mk_vec(&xs), test_mk_vec(&ys))));
              println!("oob={}", test_read_vec(&oobDrop(99u64, true, test_mk_vec(&xs))));
              println!("w_neg={}", test_read_vec(&wordOps(true, 200u8, 1_000_000u32, 123_456_789u64, -5i64, test_mk_vec(&xs))));
              println!("w_pos={}", test_read_vec(&wordOps(false, 7u8, 13u32, 29u64, 42i64, test_mk_vec(&xs))));
          }
          """
      )

      {cout, cstatus} =
        System.cmd(rustc, ~w(--edition 2021 -D warnings main.rs -o main),
          cd: rs_dir,
          stderr_to_stdout: true
        )

      assert cstatus == 0, cout
      {rout, rstatus} = System.cmd(Path.join(rs_dir, "main"), [], stderr_to_stdout: true)
      assert rstatus == 0, rout
      assert_kv_bits!(parse_kv(rout), refs)
    end

    # Zig (catches unused params/locals and pointless discards on Zig 0.15)
    assert {:ok, zig_src} = Muro.Emit.Zig.render(book, "words")

    if zig = find_exe("zig") do
      z_dir = tmp_dir!("gfold2-words-zig")
      File.write!(Path.join(z_dir, "words.zig"), zig_src)

      File.write!(
        Path.join(z_dir, "main.zig"),
        """
        const std = @import("std");
        const g = @import("words.zig");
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
            const xs = [_]u32{#{zig_u32_list(xs)}};
            const ys = [_]u32{#{zig_u32_list(ys)}};
            const f4: f32 = @bitCast(@as(u32, #{hex32(f32_bits(4.0))}));
            const f9: f32 = @bitCast(@as(u32, #{hex32(f32_bits(9.0))}));
            printVec("named", try g.namedStepRun(alloc, try mkVec(alloc, &xs), try mkVec(alloc, &ys)));
            printVec("zero_t", try g.initLetIf(alloc, 1, f4, try mkVec(alloc, &xs), try mkVec(alloc, &ys)));
            printVec("zero_f", try g.initLetIf(alloc, 0, f4, try mkVec(alloc, &xs), try mkVec(alloc, &ys)));
            printVec("neg_nan", try g.negNanDirect(alloc, try mkVec(alloc, &xs)));
            printVec("dup", try g.dupShadow(alloc, f9, try mkVec(alloc, &xs), try mkVec(alloc, &ys)));
            printVec("oob", try g.oobDrop(alloc, 99, 1, try mkVec(alloc, &xs)));
            printVec("w_neg", try g.wordOps(alloc, 1, 200, 1_000_000, 123_456_789, -5, try mkVec(alloc, &xs)));
            printVec("w_pos", try g.wordOps(alloc, 0, 7, 13, 29, 42, try mkVec(alloc, &xs)));
        }
        """
      )

      {rout, rstatus} = System.cmd(zig, ["run", "main.zig"], cd: z_dir, stderr_to_stdout: true)
      assert rstatus == 0, rout
      assert_kv_bits!(parse_kv(rout), refs)
    end

    # JS
    assert {:ok, mjs, _dts} = Muro.Emit.JS.render(book, "words", path: path)

    if node = find_exe("node") do
      js_dir = tmp_dir!("gfold2-words-js")
      File.write!(Path.join(js_dir, "words.mjs"), mjs)

      File.write!(
        Path.join(js_dir, "run.mjs"),
        """
        import { namedStepRun, initLetIf, negNanDirect, dupShadow, oobDrop, wordOps, muro__data } from "./words.mjs";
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
          for (let cur = v; cur && cur.tag === "vcons"; cur = cur.fields[2]) out.push(f2hex(cur.fields[1]));
          console.log(`${label}=${out.join(",")}`);
        }
        const xs = [#{zig_u32_list(xs)}];
        const ys = [#{zig_u32_list(ys)}];
        show("named", namedStepRun(mkVec(xs), mkVec(ys)));
        show("zero_t", initLetIf(true, u2f(#{hex32(f32_bits(4.0))}), mkVec(xs), mkVec(ys)));
        show("zero_f", initLetIf(false, u2f(#{hex32(f32_bits(4.0))}), mkVec(xs), mkVec(ys)));
        show("neg_nan", negNanDirect(mkVec(xs)));
        show("dup", dupShadow(u2f(#{hex32(f32_bits(9.0))}), mkVec(xs), mkVec(ys)));
        show("oob", oobDrop(99n, true, mkVec(xs)));
        show("w_neg", wordOps(true, 200n, 1000000n, 123456789n, -5n, mkVec(xs)));
        show("w_pos", wordOps(false, 7n, 13n, 29n, 42n, mkVec(xs)));
        """
      )

      {rout, rstatus} = System.cmd(node, ["run.mjs"], cd: js_dir, stderr_to_stdout: true)
      assert rstatus == 0, rout
      assert_kv_bits!(parse_kv(rout), refs)
    end

    # Go (verifies high-bit I64 literals and OOB shifts without declared-and-not-used)
    assert {:ok, go_src} = Muro.Emit.Go.render(book, path, package: "words")
    refute go_src =~ ~r/int64\(uint64\(\d+\)\)/
    assert go_src =~ "int64(-1)"
    assert go_src =~ "int64(-9223372036854775808)"

    if go = find_go() do
      go_dir = tmp_dir!("gfold2-words-go")
      File.write!(Path.join(go_dir, "go.mod"), "module wordstest\n\ngo 1.21\n")
      File.mkdir_p!(Path.join(go_dir, "words"))
      File.write!(Path.join(go_dir, "words/words.go"), go_src)

      File.write!(
        Path.join(go_dir, "main.go"),
        """
        package main

        import (
        \t"fmt"
        \t"math"
        \t"math/big"
        \t"strings"
        \t"wordstest/words"
        )

        func mkVec(bits []uint32) words.Vec_2[float32] {
        \tvar res words.Vec_2[float32] = words.Vnil[float32]()
        \tfor k := 0; k < len(bits); k++ {
        \t\tres = words.Vcons[float32](big.NewInt(int64(k)), math.Float32frombits(bits[len(bits)-1-k]), res)
        \t}
        \treturn res
        }

        func show(label string, v words.Vec_2[float32], err error) {
        \tif err != nil {
        \t\tpanic(err)
        \t}
        \tvar out []string
        \tfor cur := v; ; {
        \t\tswitch node := cur.(type) {
        \t\tcase words.Vec_2Vcons[float32]:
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
        \txs := []uint32{#{zig_u32_list(xs)}}
        \tys := []uint32{#{zig_u32_list(ys)}}
        \tf4 := math.Float32frombits(#{hex32(f32_bits(4.0))})
        \tf9 := math.Float32frombits(#{hex32(f32_bits(9.0))})
        \tv0, e0 := words.NamedStepRun(mkVec(xs), mkVec(ys))
        \tshow("named", v0, e0)
        \tv1, e1 := words.InitLetIf(true, f4, mkVec(xs), mkVec(ys))
        \tshow("zero_t", v1, e1)
        \tv2, e2 := words.InitLetIf(false, f4, mkVec(xs), mkVec(ys))
        \tshow("zero_f", v2, e2)
        \tv3, e3 := words.NegNanDirect(mkVec(xs))
        \tshow("neg_nan", v3, e3)
        \tv4, e4 := words.DupShadow(f9, mkVec(xs), mkVec(ys))
        \tshow("dup", v4, e4)
        \tv5, e5 := words.OobDrop(99, true, mkVec(xs))
        \tshow("oob", v5, e5)
        \tv6, e6 := words.WordOps(true, 200, 1000000, 123456789, -5, mkVec(xs))
        \tshow("w_neg", v6, e6)
        \tv7, e7 := words.WordOps(false, 7, 13, 29, 42, mkVec(xs))
        \tshow("w_pos", v7, e7)
        }
        """
      )

      {rout, rstatus} = System.cmd(go, ["run", "."], cd: go_dir, stderr_to_stdout: true)
      assert rstatus == 0, rout
      assert_kv_bits!(parse_kv(rout), refs)
    end

    # Elixir (zero compiler warnings, single-eval I64 case helper)
    mod = MuroGfold2WordsElixirTestMod
    assert {:ok, ex_src} = Muro.emit_file(path, mod)

    assert ex_src =~
             "muro__s when muro__s >= 9223372036854775808 -> muro__s - 18446744073709551616"

    refute ex_src =~ ~r/, do: [^,]+ - 18446744073709551616/

    on_exit(fn ->
      :code.purge(mod)
      :code.delete(mod)
    end)

    warnings =
      ExUnit.CaptureIO.capture_io(:stderr, fn ->
        Code.compile_string(ex_src)
      end)

    assert warnings == "", "unexpected Elixir warnings: #{warnings}"

    assert %{
             named: read_ex_vec(apply(mod, :namedStepRun, [mk_ex_vec(xs), mk_ex_vec(ys)])),
             zero_t:
               read_ex_vec(
                 apply(mod, :initLetIf, [true, f32_bits(4.0), mk_ex_vec(xs), mk_ex_vec(ys)])
               ),
             zero_f:
               read_ex_vec(
                 apply(mod, :initLetIf, [false, f32_bits(4.0), mk_ex_vec(xs), mk_ex_vec(ys)])
               ),
             neg_nan: read_ex_vec(apply(mod, :negNanDirect, [mk_ex_vec(xs)])),
             dup:
               read_ex_vec(apply(mod, :dupShadow, [f32_bits(9.0), mk_ex_vec(xs), mk_ex_vec(ys)])),
             oob: read_ex_vec(apply(mod, :oobDrop, [99, true, mk_ex_vec(xs)])),
             w_neg:
               read_ex_vec(
                 apply(mod, :wordOps, [true, 200, 1_000_000, 123_456_789, i64_neg, mk_ex_vec(xs)])
               ),
             w_pos: read_ex_vec(apply(mod, :wordOps, [false, 7, 13, 29, i64_pos, mk_ex_vec(xs)]))
           } == refs
  end

  test "underscore parameter and muro* identifier collisions compile and run cleanly across backends" do
    src = """
    import "std:gpu.muro"

    def f32Add : run internal Π (+x : Nat) → Nat :=
      λ (+x : Nat) → plus x 1

    def useF32Add : run Π (+x : Nat) → Nat :=
      λ (+x : Nat) → f32Add x

    def muro__f32_add : run Π (+x : Nat) → Nat :=
      λ (+x : Nat) → plus x 2

    def underRef : run Π (+_ : F32) → Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (+_ : F32) → λ (-n : Nat) → λ (+xs : Vec F32 n) →
        gfold2 n xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          fadd acc (fadd _ (fadd xi xj))) (f32 0.0)

    def jsCollide : run Π (+muro__n : F32) → Π (+muro__i : F32) → Π (+muro__gf_5 : F32) → Π (+muro__gft_0 : F32) → Π (-n : Nat) → Π (+muro__xs : Vec F32 n) → Π (+muro__ys : Vec F32 n) → Vec F32 n :=
      λ (+muro__n : F32) → λ (+muro__i : F32) → λ (+muro__gf_5 : F32) → λ (+muro__gft_0 : F32) → λ (-n : Nat) → λ (+muro__xs : Vec F32 n) → λ (+muro__ys : Vec F32 n) →
        gfold2 n muro__xs muro__ys (λ (xi : F32) → λ (yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          (λ (+s : F32) →
            match (flt xi xj) motive (λ _ → F32)
              | wtrue => fadd acc (fadd s (fadd muro__n muro__i))
              | wfalse => fadd acc (fadd s (fadd muro__gf_5 muro__gft_0)))
            (fadd yi yj)) (f32 0.0)

    def goCollide : run Π (+muroI : F32) → Π (+muroN : F32) → Π (+muroF32Add : F32) → Π (+math : F32) → Π (+big : F32) → Π (-n : Nat) → Π (+muroXS : Vec F32 n) → Π (+muroYS : Vec F32 n) → Vec F32 n :=
      λ (+muroI : F32) → λ (+muroN : F32) → λ (+muroF32Add : F32) → λ (+math : F32) → λ (+big : F32) → λ (-n : Nat) → λ (+muroXS : Vec F32 n) → λ (+muroYS : Vec F32 n) →
        gfold2 n muroXS muroYS (λ (xi : F32) → λ (yi : F32) → λ (xj : F32) → λ (yj : F32) → λ (acc : F32) →
          (λ (+s : F32) →
            match (flt xi xj) motive (λ _ → F32)
              | wtrue => fadd acc (fadd s (fadd muroI (fadd muroN muroF32Add)))
              | wfalse => fadd acc (fadd s (fadd math big)))
            (fadd yi yj)) (f32 0.0)
    """

    dir = tmp_dir!("gfold2-names")
    path = Path.join(dir, "names.muro")
    File.write!(path, src)
    {:ok, loaded} = Muro.Load.file(path)
    book = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    {:ok, eval_funs} = Muro.IR.elaborate(book, closures: true, refuse_f32: false)
    xs = bits_list([1.0, -0.5, 2.25])
    ys = bits_list([0.25, 1.5, -1.0])
    f1 = f32_bits(1.5)
    f2 = f32_bits(2.0)
    f3 = f32_bits(-0.75)
    f4 = f32_bits(0.5)
    f5 = f32_bits(3.0)

    {:ok, under_res} = Muro.IR.Eval.call(eval_funs, "underRef", [{:f32, f1}, mk_ir_vec(xs)])

    refs = %{
      under: read_ir_vec(under_res),
      js_col: eval_gfold2(eval_funs, "jsCollide", [f1, f2, f3, f4], xs, ys),
      go_col: eval_gfold2(eval_funs, "goCollide", [f1, f2, f3, f4, f5], xs, ys)
    }

    # JS (checks syntax and execution with node)
    assert {:ok, mjs, _dts} = Muro.Emit.JS.render(book, "names", path: path)

    if node = find_exe("node") do
      js_dir = tmp_dir!("gfold2-names-js")
      File.write!(Path.join(js_dir, "names.mjs"), mjs)

      File.write!(
        Path.join(js_dir, "run.mjs"),
        """
        import * as m from "./names.mjs";
        const buf = new ArrayBuffer(4);
        const f32 = new Float32Array(buf);
        const u32 = new Uint32Array(buf);
        function u2f(b) { u32[0] = b >>> 0; return f32[0]; }
        function f2hex(x) { f32[0] = x; return u32[0].toString(16).toUpperCase().padStart(8, "0"); }
        function mkVec(bits) {
          let res = m.muro__data("vnil");
          for (let k = 0; k < bits.length; k++) {
            res = m.muro__data("vcons", BigInt(k), u2f(bits[bits.length - 1 - k]), res);
          }
          return res;
        }
        function show(label, v) {
          const out = [];
          for (let cur = v; cur && cur.tag === "vcons"; cur = cur.fields[2]) out.push(f2hex(cur.fields[1]));
          console.log(`${label}=${out.join(",")}`);
        }
        const xs = [#{zig_u32_list(xs)}];
        const ys = [#{zig_u32_list(ys)}];
        show("under", m.underRef(u2f(#{hex32(f1)}), mkVec(xs)));
        show("js_col", m.jsCollide(u2f(#{hex32(f1)}), u2f(#{hex32(f2)}), u2f(#{hex32(f3)}), u2f(#{hex32(f4)}), mkVec(xs), mkVec(ys)));
        show("go_col", m.goCollide(u2f(#{hex32(f1)}), u2f(#{hex32(f2)}), u2f(#{hex32(f3)}), u2f(#{hex32(f4)}), u2f(#{hex32(f5)}), mkVec(xs), mkVec(ys)));
        console.log(`u=${m.useF32Add(5n)}`);
        """
      )

      {rout, rstatus} = System.cmd(node, ["run.mjs"], cd: js_dir, stderr_to_stdout: true)
      assert rstatus == 0, rout
      kv = parse_kv(rout)
      assert_kv_bits!(kv, refs)
      assert kv["u"] == "6"
    end

    # Go (verifies _ parameter, muroXS/muroI/muroF32Add/math/big params, and run internal f32Add)
    assert {:ok, go_src} = Muro.Emit.Go.render(book, path, package: "names")

    if go = find_go() do
      go_dir = tmp_dir!("gfold2-names-go")
      File.write!(Path.join(go_dir, "go.mod"), "module namestest\n\ngo 1.21\n")
      File.mkdir_p!(Path.join(go_dir, "names"))
      File.write!(Path.join(go_dir, "names/names.go"), go_src)

      File.write!(
        Path.join(go_dir, "main.go"),
        """
        package main

        import (
        \t"fmt"
        \t"math"
        \t"math/big"
        \t"strings"
        \t"namestest/names"
        )

        func mkVec(bits []uint32) names.Vec_2[float32] {
        \tvar res names.Vec_2[float32] = names.Vnil[float32]()
        \tfor k := 0; k < len(bits); k++ {
        \t\tres = names.Vcons[float32](big.NewInt(int64(k)), math.Float32frombits(bits[len(bits)-1-k]), res)
        \t}
        \treturn res
        }

        func show(label string, v names.Vec_2[float32], err error) {
        \tif err != nil {
        \t\tpanic(err)
        \t}
        \tvar out []string
        \tfor cur := v; ; {
        \t\tswitch node := cur.(type) {
        \t\tcase names.Vec_2Vcons[float32]:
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
        \txs := []uint32{#{zig_u32_list(xs)}}
        \tys := []uint32{#{zig_u32_list(ys)}}
        \tf1 := math.Float32frombits(#{hex32(f1)})
        \tf2 := math.Float32frombits(#{hex32(f2)})
        \tf3 := math.Float32frombits(#{hex32(f3)})
        \tf4 := math.Float32frombits(#{hex32(f4)})
        \tf5 := math.Float32frombits(#{hex32(f5)})
        \tv0, e0 := names.UnderRef(f1, mkVec(xs))
        \tshow("under", v0, e0)
        \tv1, e1 := names.JsCollide(f1, f2, f3, f4, mkVec(xs), mkVec(ys))
        \tshow("js_col", v1, e1)
        \tv2, e2 := names.GoCollide(f1, f2, f3, f4, f5, mkVec(xs), mkVec(ys))
        \tshow("go_col", v2, e2)
        \tu, eu := names.UseF32Add(big.NewInt(5))
        \tif eu != nil {
        \t\tpanic(eu)
        \t}
        \tfmt.Printf("u=%s\\n", u.String())
        }
        """
      )

      {rout, rstatus} = System.cmd(go, ["run", "."], cd: go_dir, stderr_to_stdout: true)
      assert rstatus == 0, rout
      kv = parse_kv(rout)
      assert_kv_bits!(kv, refs)
      assert kv["u"] == "6"
    end

    # Also verify C, Rust, Zig, and Elixir compile cleanly on the same book.
    assert {:ok, {h, c}} = Muro.Emit.C.render(book, "names", path: path)

    if cc = find_exe("cc") do
      c_dir = tmp_dir!("gfold2-names-c")
      File.write!(Path.join(c_dir, "names.h"), h)
      File.write!(Path.join(c_dir, "names.c"), c)

      {cout, cstatus} =
        System.cmd(cc, ~w(-Wall -Wextra -Werror -std=c11 -Wpedantic -c names.c -o names.o),
          cd: c_dir,
          stderr_to_stdout: true
        )

      assert cstatus == 0, cout
    end

    assert {:ok, rs} = Muro.Emit.Rust.render(book, "names")

    if rustc = find_exe("rustc") do
      rs_dir = tmp_dir!("gfold2-names-rs")
      File.write!(Path.join(rs_dir, "names.rs"), rs)

      {cout, cstatus} =
        System.cmd(
          rustc,
          ~w(--crate-type lib --edition 2021 -D warnings names.rs -o libnames.rlib),
          cd: rs_dir,
          stderr_to_stdout: true
        )

      assert cstatus == 0, cout
    end

    assert {:ok, zig_src} = Muro.Emit.Zig.render(book, "names")

    if zig = find_exe("zig") do
      z_dir = tmp_dir!("gfold2-names-zig")
      File.write!(Path.join(z_dir, "names.zig"), zig_src)

      File.write!(
        Path.join(z_dir, "check.zig"),
        """
        const g = @import("names.zig");
        pub fn main() void {
            _ = &g.underRef;
            _ = &g.jsCollide;
            _ = &g.goCollide;
            _ = &g.useF32Add;
        }
        """
      )

      {zout, zstatus} = System.cmd(zig, ["run", "check.zig"], cd: z_dir, stderr_to_stdout: true)
      assert zstatus == 0, zout
    end

    mod = MuroGfold2NamesElixirTestMod
    assert {:ok, ex_src} = Muro.emit_file(path, mod)

    on_exit(fn ->
      :code.purge(mod)
      :code.delete(mod)
    end)

    warnings =
      ExUnit.CaptureIO.capture_io(:stderr, fn ->
        Code.compile_string(ex_src)
      end)

    assert warnings == "", "unexpected Elixir warnings: #{warnings}"

    assert %{
             under: read_ex_vec(apply(mod, :underRef, [f1, mk_ex_vec(xs)])),
             js_col:
               read_ex_vec(apply(mod, :jsCollide, [f1, f2, f3, f4, mk_ex_vec(xs), mk_ex_vec(ys)])),
             go_col:
               read_ex_vec(
                 apply(mod, :goCollide, [f1, f2, f3, f4, f5, mk_ex_vec(xs), mk_ex_vec(ys)])
               )
           } == refs
  end

  test "c backend handles unequal host lengths consistently and supports --prefix", ctx do
    assert {:ok, {h, c}} = Muro.Emit.C.render(ctx.book, "galaxy", path: ctx.path, c_prefix: "gf_")
    assert h =~ "gf_Vec *gf_pullX("
    assert h =~ "gf_Vec *gf_pairSum("
    assert c =~ "gf_muro__tag_Vec_vcons"

    {:ok, eval_funs} = Muro.IR.elaborate(ctx.book, closures: true, refuse_f32: false)
    xs2 = Enum.take(ctx.pull_xs, 2)
    ys2 = Enum.take(ctx.pull_ys, 2)
    expected_min2 = eval_gfold2(eval_funs, "pairSum", [], xs2, ys2)

    if cc = find_exe("cc") do
      c_dir = tmp_dir!("gfold2-c-prefix")
      File.write!(Path.join(c_dir, "galaxy.h"), h)
      File.write!(Path.join(c_dir, "galaxy.c"), c)

      File.write!(
        Path.join(c_dir, "main.c"),
        """
        #include <stdio.h>
        #include <stdlib.h>
        #include <string.h>
        #include "galaxy.h"

        static float u2f(uint32_t b) { float f; memcpy(&f, &b, 4); return f; }
        static gf_Vec *mk_vec(const uint32_t *bits, size_t n) {
          gf_Vec *res = (gf_Vec *)malloc(sizeof(gf_Vec));
          res->muro__field_tag = gf_muro__tag_Vec_vnil;
          for (size_t k = 0; k < n; k++) {
            gf_Vec *node = (gf_Vec *)malloc(sizeof(gf_Vec));
            node->muro__field_tag = gf_muro__tag_Vec_vcons;
            node->muro__as.vcons.muro__f_0 = (muro__nat)k;
            node->muro__as.vcons.muro__f_1 = (muro__slot)bits[n - 1 - k];
            node->muro__as.vcons.muro__f_2 = res;
            res = node;
          }
          return res;
        }
        static void print_vec_and_tags(const char *label, gf_Vec *v) {
          printf("%s=", label);
          int first = 1;
          for (gf_Vec *cur = v; cur->muro__field_tag == gf_muro__tag_Vec_vcons; cur = cur->muro__as.vcons.muro__f_2) {
            if (!first) putchar(',');
            first = 0;
            printf("%08X", (uint32_t)cur->muro__as.vcons.muro__f_1);
          }
          printf("\\n%s_tags=", label);
          first = 1;
          for (gf_Vec *cur = v; cur->muro__field_tag == gf_muro__tag_Vec_vcons; cur = cur->muro__as.vcons.muro__f_2) {
            if (!first) putchar(',');
            first = 0;
            printf("%llu", (unsigned long long)cur->muro__as.vcons.muro__f_0);
          }
          putchar('\\n');
        }
        int main(void) {
          uint32_t pull_xs[] = {#{c_u32_list(ctx.pull_xs)}};
          uint32_t pull_ys[] = {#{c_u32_list(ctx.pull_ys)}};
          float g = u2f(#{hex32(ctx.pull_g)}u);
          float eps = u2f(#{hex32(ctx.pull_eps)}u);
          print_vec_and_tags("pull_4", gf_pullX(g, eps, mk_vec(pull_xs, 4), mk_vec(pull_ys, 4)));
          print_vec_and_tags("unequal", gf_pairSum(mk_vec(pull_xs, 4), mk_vec(pull_ys, 2)));
          return 0;
        }
        """
      )

      {cout, cstatus} =
        System.cmd(
          cc,
          ~w(-Wall -Wextra -Werror -std=c11 -Wpedantic galaxy.c main.c -o main),
          cd: c_dir,
          stderr_to_stdout: true
        )

      assert cstatus == 0, cout
      {rout, rstatus} = System.cmd(Path.join(c_dir, "main"), [], stderr_to_stdout: true)
      assert rstatus == 0, rout
      kv = parse_kv(rout)
      assert_kv_bits!(kv, %{pull_4: ctx.refs.pull_4, unequal: expected_min2})
      assert kv["pull_4_tags"] == "3,2,1,0"
      assert kv["unequal_tags"] == "1,0"
    end
  end

  test "js reserves Float32Array, ArrayBuffer, and Uint32Array for parameters and top-level definitions" do
    src = """
    import "std:gpu.muro"

    def Float32Array : run Π (n : Nat) → Nat :=
      λ (n : Nat) → n

    def ArrayBuffer : run Π (n : Nat) → Nat :=
      λ (n : Nat) → n

    def Uint32Array : run Π (n : Nat) → Nat :=
      λ (n : Nat) → n

    def collParam : run Π (+Float32Array : U32) → Π (+ArrayBuffer : U32) → Π (+Uint32Array : U32) → Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (+Float32Array : U32) → λ (+ArrayBuffer : U32) → λ (+Uint32Array : U32) → λ (-n : Nat) → λ (+xs : Vec F32 n) →
        gfold2 n xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          match (eqi (addi Float32Array ArrayBuffer) Uint32Array) motive (λ _ → F32)
            | wtrue => fadd acc (fadd xi xj)
            | wfalse => fadd acc xi) (f32 0.0)

    def sumFold : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+xs : Vec F32 n) →
        gfold2 n xs xs (λ (_xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          fadd acc xj) (f32 0.0)
    """

    dir = tmp_dir!("gfold2-js-typed-arrays")
    path = Path.join(dir, "typed_arrays.muro")
    File.write!(path, src)
    {:ok, loaded} = Muro.Load.file(path)
    book = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    assert {:ok, mjs, _dts} = Muro.Emit.JS.render(book, "typed_arrays", path: path)
    refute mjs =~ "export function Float32Array("
    refute mjs =~ "export function ArrayBuffer("
    refute mjs =~ "export function Uint32Array("
    assert mjs =~ "export function Float32Array_k("
    assert mjs =~ "export function ArrayBuffer_k("
    assert mjs =~ "export function Uint32Array_k("

    {:ok, eval_funs} = Muro.IR.elaborate(book, closures: true, refuse_f32: false)
    xs_one = bits_list([1.5])
    xs_two = bits_list([1.5, -0.25])

    {:ok, cp_val} =
      Muro.IR.Eval.call(eval_funs, "collParam", [
        {:word, :u32, 2},
        {:word, :u32, 3},
        {:word, :u32, 5},
        mk_ir_vec(xs_two)
      ])

    refs = %{
      sum_one: eval_gfold2_one(eval_funs, "sumFold", xs_one),
      coll_param: read_ir_vec(cp_val)
    }

    assert refs.sum_one == [f32_bits(1.5)]

    if node = find_exe("node") do
      js_dir = tmp_dir!("gfold2-js-typed-arrays-run")
      File.write!(Path.join(js_dir, "typed_arrays.mjs"), mjs)

      File.write!(
        Path.join(js_dir, "run.mjs"),
        """
        import * as m from "./typed_arrays.mjs";
        const buf = new ArrayBuffer(4);
        const f32 = new Float32Array(buf);
        const u32 = new Uint32Array(buf);
        function u2f(b) { u32[0] = b >>> 0; return f32[0]; }
        function f2hex(x) { f32[0] = x; return u32[0].toString(16).toUpperCase().padStart(8, "0"); }
        function mkVec(bits) {
          let res = m.muro__data("vnil");
          for (let k = 0; k < bits.length; k++) {
            res = m.muro__data("vcons", BigInt(k), u2f(bits[bits.length - 1 - k]), res);
          }
          return res;
        }
        function show(label, v) {
          const out = [];
          for (let cur = v; cur && cur.tag === "vcons"; cur = cur.fields[2]) out.push(f2hex(cur.fields[1]));
          console.log(`${label}=${out.join(",")}`);
        }
        show("sum_one", m.sumFold(mkVec([#{zig_u32_list(xs_one)}])));
        show("coll_param", m.collParam(2n, 3n, 5n, mkVec([#{zig_u32_list(xs_two)}])));
        console.log(`fns=${m.Float32Array_k(5n)},${m.ArrayBuffer_k(7n)},${m.Uint32Array_k(9n)}`);
        """
      )

      {rout, rstatus} = System.cmd(node, ["run.mjs"], cd: js_dir, stderr_to_stdout: true)
      assert rstatus == 0, rout
      kv = parse_kv(rout)
      assert_kv_bits!(kv, refs)
      assert kv["fns"] == "5,7,9"
    end
  end

  test "spec alias for F32 refuses non-gfold2 callers and type-only runs while preserving standalone gfold2 and Vec Scalar callers" do
    base = """
    import "std:gpu.muro"

    def Scalar : spec Type := F32
    def Scalar2 : spec Type := Scalar

    def foldAlias : run Π (-n : Nat) → Π (+eps : Scalar) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+eps : Scalar) → λ (+xs : Vec F32 n) →
        gfold2 n xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          fadd acc (fmul eps (fadd xi xj))) (f32 0.0)
    """

    refused_cases = [
      {"callAlias", "c:machine in callAlias (F32)",
       """
       def callAlias : run Π (-n : Nat) → Π (+xs : Vec F32 (suc n)) → Vec F32 (suc n) :=
         λ (-n : Nat) → λ (+xs : Vec F32 (suc n)) →
           foldAlias (suc n) (vhead F32 n xs) xs
       """},
      {"callAliasDirect", "c:machine in callAliasDirect (F32)",
       """
       def callAliasDirect : run Π (-n : Nat) → Π (+eps : Scalar) → Π (+xs : Vec F32 n) → Vec F32 n :=
         λ (-n : Nat) → λ (+eps : Scalar) → λ (+xs : Vec F32 n) →
           foldAlias n eps xs
       """},
      {"holdAlias", "c:machine in holdAlias",
       """
       def holdAlias : run Π (+x : Scalar2) → Scalar2 :=
         λ (+x : Scalar2) → x
       """}
    ]

    dir = tmp_dir!("gfold2-spec-alias-f32")

    for {name, js_err, decl} <- refused_cases do
      path = Path.join(dir, "#{name}.muro")
      File.write!(path, base <> "\n" <> decl <> "\n")
      {:ok, loaded} = Muro.Load.file(path)
      book = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

      c_err = "c:machine: run #{name}"
      go_err = "go: machine in #{name}"

      assert {:error, ^c_err} = Muro.Emit.C.render(book, name, path: path)
      assert {:error, ^c_err} = Muro.Emit.C.outline(book, name)
      assert {:error, ^c_err} = Muro.Emit.Rust.render(book, name)
      assert {:error, ^c_err} = Muro.Emit.Rust.outline(book, name)
      assert {:error, ^c_err} = Muro.Emit.Zig.render(book, name)
      assert {:error, ^c_err} = Muro.Emit.Zig.outline(book, name)
      assert {:error, ^js_err} = Muro.Emit.JS.render(book, name, path: path)
      assert {:error, ^js_err} = Muro.Emit.JS.outline(book, name)
      assert {:error, ^go_err} = Muro.Emit.Go.render(book, path, [])
      assert {:error, ^go_err} = Muro.Emit.Go.Pure.outline(book)
    end

    # Partial application of a gfold2 run with an aliased F32 parameter is also refused on closure backends.
    partial_path = Path.join(dir, "partial_alias.muro")

    File.write!(
      partial_path,
      base <>
        """

        def partialAlias : run Π (-n : Nat) → Π (+eps : Scalar) → Π (+xs : Vec F32 n) → Vec F32 n :=
          λ (-n : Nat) → foldAlias n
        """
    )

    {:ok, p_loaded} = Muro.Load.file(partial_path)
    p_book = p_loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    assert {:error, "c:machine in partialAlias (F32)"} =
             Muro.Emit.JS.render(p_book, "partial_alias", path: partial_path)

    assert {:error, "go: machine in partialAlias"} =
             Muro.Emit.Go.render(p_book, partial_path, [])

    # Standalone foldAlias + Vec Scalar caller (no scalar F32 param) + binder shadowing Scalar stay accepted.
    ok_path = Path.join(dir, "alias_ok.muro")

    File.write!(
      ok_path,
      base <>
        """

        def foldVecAlias : run Π (-n : Nat) → Π (+xs : Vec Scalar n) → Vec Scalar n :=
          λ (-n : Nat) → λ (+xs : Vec Scalar n) →
            gfold2 n xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
              fadd acc (fadd xi xj)) (f32 0.0)

        def callVecAlias : run Π (-n : Nat) → Π (+xs : Vec Scalar n) → Vec Scalar n :=
          λ (-n : Nat) → λ (+xs : Vec Scalar n) →
            foldVecAlias n xs

        def idShadow : run Π (-Scalar : Type) → Π (x : Scalar) → Scalar :=
          λ (-Scalar : Type) → λ (x : Scalar) → x
        """
    )

    {:ok, ok_loaded} = Muro.Load.file(ok_path)
    ok_book = ok_loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    assert {:ok, {h, c}} = Muro.Emit.C.render(ok_book, "alias_ok", path: ok_path)
    assert {:ok, rs} = Muro.Emit.Rust.render(ok_book, "alias_ok")
    assert {:ok, zig_src} = Muro.Emit.Zig.render(ok_book, "alias_ok")
    assert {:ok, _mjs, _dts} = Muro.Emit.JS.render(ok_book, "alias_ok", path: ok_path)
    assert {:ok, go_src} = Muro.Emit.Go.render(ok_book, ok_path, package: "aliasok")

    if cc = find_exe("cc") do
      c_dir = tmp_dir!("gfold2-alias-ok-c")
      File.write!(Path.join(c_dir, "alias_ok.h"), h)
      File.write!(Path.join(c_dir, "alias_ok.c"), c)

      {out, status} =
        System.cmd(cc, ~w(-Wall -Wextra -Werror -std=c11 -Wpedantic -c alias_ok.c -o alias_ok.o),
          cd: c_dir,
          stderr_to_stdout: true
        )

      assert status == 0, out
    end

    if rustc = find_exe("rustc") do
      rs_dir = tmp_dir!("gfold2-alias-ok-rs")
      File.write!(Path.join(rs_dir, "alias_ok.rs"), rs)

      {out, status} =
        System.cmd(rustc, ~w(--crate-type lib --edition 2021 -D warnings alias_ok.rs),
          cd: rs_dir,
          stderr_to_stdout: true
        )

      assert status == 0, out
    end

    if go = find_go() do
      go_dir = tmp_dir!("gfold2-alias-ok-go")
      File.write!(Path.join(go_dir, "go.mod"), "module aliasoktest\n\ngo 1.21\n")
      File.mkdir_p!(Path.join(go_dir, "aliasok"))
      File.write!(Path.join(go_dir, "aliasok/alias_ok.go"), go_src)

      {out, status} = System.cmd(go, ["build", "./..."], cd: go_dir, stderr_to_stdout: true)
      assert status == 0, out
    end

    if zig = find_exe("zig") do
      zig_dir = tmp_dir!("gfold2-alias-ok-zig")
      File.write!(Path.join(zig_dir, "alias_ok.zig"), zig_src)

      File.write!(
        Path.join(zig_dir, "main.zig"),
        """
        const m = @import("alias_ok.zig");
        const std = @import("std");
        pub fn main() !void {
            var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
            defer arena.deinit();
            const a = arena.allocator();
            const nil = try a.create(m.Vec);
            nil.* = .vnil;
            _ = try m.foldAlias(a, 1.0, nil);
            _ = try m.callVecAlias(a, nil);
        }
        """
      )

      {out, status} = System.cmd(zig, ~w(run main.zig), cd: zig_dir, stderr_to_stdout: true)
      assert status == 0, out
    end
  end

  test "legal %1 linear gfold2 parameter dropped by OOB shift passes Muro.IR.Check across all IR passes" do
    src = """
    import "std:gpu.muro"

    def linOob : run Π (%1 k : U32) → Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (%1 k : U32) → λ (-n : Nat) → λ (+xs : Vec F32 n) →
        gfold2 n xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          fadd acc (fadd xi xj))
          (match (eqi (shli k 32) (toU32 0)) motive (λ _ → F32)
            | wtrue => f32 1.0
            | wfalse => f32 2.0)

    def linKeep : run Π (%1 m : U32) → Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (%1 m : U32) → λ (-n : Nat) → λ (+xs : Vec F32 n) →
        gfold2 n xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          fadd acc (fadd xi xj))
          (match (eqi (shli m 1) (toU32 2)) motive (λ _ → F32)
            | wtrue => f32 1.0
            | wfalse => f32 2.0)
    """

    dir = tmp_dir!("gfold2-linear-oob")
    path = Path.join(dir, "lin_oob.muro")
    File.write!(path, src)
    {:ok, loaded} = Muro.Load.file(path)
    book = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    plans = Muro.Emit.Gfold2.plans(book)
    filtered = Muro.Emit.Gfold2.filter_book(book, plans)

    for closures? <- [false, true] do
      assert {:ok, funs} =
               Muro.IR.elaborate(filtered,
                 closures: closures?,
                 refuse_f32: true,
                 gfold2: plans
               )

      lin_oob = Enum.find(funs, &(&1.name == "linOob"))
      lin_keep = Enum.find(funs, &(&1.name == "linKeep"))
      assert [{"k", :u32, :affine}, {"xs", _, :reuse}] = lin_oob.params
      assert [{"m", :u32, :linear}, {"xs", _, :reuse}] = lin_keep.params

      assert :ok == Muro.IR.Check.check(funs, book: filtered, closures: closures?)

      if not closures? do
        shared = Muro.IR.Share.funs(funs)
        looped = Muro.IR.Loop.funs(shared, book: filtered)
        anf = Muro.IR.Anf.funs(shared, book: filtered)
        assert :ok == Muro.IR.Check.check(shared, book: filtered)
        assert :ok == Muro.IR.Check.check(looped, book: filtered)
        assert :ok == Muro.IR.Check.check(anf, book: filtered)
        assert :ok == Muro.IR.Rep.check(shared, filtered)

        # Share also relaxes a hand-built {:gfold2, plan} with an unused :linear param.
        raw_linear = %{lin_oob | params: [{"k", :u32, :linear} | tl(lin_oob.params)]}
        assert :ok == Muro.IR.Check.check(Muro.IR.Share.funs([raw_linear]), book: filtered)
      end
    end
  end

  test "Muro.IR.elaborate_partial/2 threads gfold2 plans while keeping skipped runs" do
    src = """
    import "std:gpu.muro"

    def sumFold : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (-n : Nat) → λ (+xs : Vec F32 n) →
        gfold2 n xs xs (λ (_xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          fadd acc xj) (f32 0.0)

    def hold : run Π (x : F32) → F32 :=
      λ (x : F32) → x
    """

    dir = tmp_dir!("gfold2-elab-partial")
    path = Path.join(dir, "partial.muro")
    File.write!(path, src)
    {:ok, loaded} = Muro.Load.file(path)
    book = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    plans = Muro.Emit.Gfold2.plans(book)
    filtered = Muro.Emit.Gfold2.filter_book(book, plans)

    assert {:ok, funs, skipped} =
             Muro.IR.elaborate_partial(filtered, refuse_f32: true, gfold2: plans)

    assert Enum.any?(funs, &match?(%{name: "sumFold", body: {:gfold2, _}}, &1))
    assert {"hold", "c:machine: run hold"} in skipped
    refute Enum.any?(skipped, &(elem(&1, 0) == "sumFold"))

    assert {:ok, cfuns, cskipped} =
             Muro.IR.elaborate_partial(filtered,
               closures: true,
               refuse_f32: true,
               gfold2: plans
             )

    assert Enum.any?(cfuns, &match?(%{name: "sumFold", body: {:gfold2, _}}, &1))
    assert {"hold", "c:machine"} in cskipped
    refute Enum.any?(cskipped, &(elem(&1, 0) == "sumFold"))
  end

  test "Muro.IR shadows top-level F32 spec aliases at function, data, constructor, and local binders" do
    dir = tmp_dir!("gfold2-ir-spec-shadow")

    # std:list.muro + def A : spec Type := F32 across IR-based backends
    list_base = """
    def mkList : run List Nat := cons (suc 0) nil

    def lenNat : run Π (xs : List Nat) → Nat :=
      λ (xs : List Nat) →
        match xs motive (λ _ → Nat)
          | nil => 0
          | cons _ rest => suc (lenNat rest)
    """

    plain_list_path = Path.join(dir, "list_plain.muro")
    File.write!(plain_list_path, "import \"std:list.muro\"\n" <> list_base)
    {:ok, plain_loaded} = Muro.Load.file(plain_list_path)
    plain_book = plain_loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    shadow_list_path = Path.join(dir, "list_shadow.muro")

    File.write!(
      shadow_list_path,
      "import \"std:list.muro\"\ndef A : spec Type := F32\n" <> list_base
    )

    {:ok, shadow_loaded} = Muro.Load.file(shadow_list_path)
    shadow_book = shadow_loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    assert {:ok, {_, _}} = Muro.Emit.C.render(shadow_book, "list_shadow", path: shadow_list_path)
    assert {:ok, _} = Muro.Emit.Rust.render(shadow_book, "list_shadow")
    assert {:ok, _} = Muro.Emit.Zig.render(shadow_book, "list_shadow")
    assert {:ok, _, _} = Muro.Emit.JS.render(shadow_book, "list_shadow", path: shadow_list_path)
    assert {:ok, _} = Muro.Emit.Go.render(shadow_book, shadow_list_path, package: "listshadow")
    assert {:ok, _} = Muro.Emit.Haskell.render(shadow_book, "ListShadow")
    assert {:ok, _} = Muro.Emit.V.render(shadow_book, "list_shadow")
    assert {:ok, _, _} = Muro.Emit.Python.render(shadow_book, "list_shadow")
    assert {:ok, _} = Muro.Emit.Bend.render(shadow_book, "list_shadow")

    # Lean refuses polymorphic std:list runs as opaque, never as F32/machine.
    assert Muro.Emit.Lean.render(shadow_book, "ListShadow") ==
             Muro.Emit.Lean.render(plain_book, "ListShadow")

    # std:maybe.muro, std:gpu.muro Vec Nat, custom Box (Scalar : Type), and constructor Pi binder
    detail_path = Path.join(dir, "detail_shadow.muro")

    File.write!(
      detail_path,
      """
      import "std:maybe.muro"
      import "std:gpu.muro"

      def A : spec Type := F32
      def Scalar : spec Type := F32

      data Box (Scalar : Type) : Type where
        box : Scalar → Box Scalar

      data Exist : Type where
        pack : Π (-Scalar : Nat) → Nat → Exist

      def mkJust : run Maybe Nat := just (suc 0)

      def unJustNat : run Π (m : Maybe Nat) → Nat :=
        λ (m : Maybe Nat) →
          match m motive (λ _ → Nat)
            | nothing => 0
            | just x => x

      def mkVecNat : run Vec Nat 1 := vcons 0 (suc 0) vnil
      def mkBox : run Box Nat := box 0

      def unBox : run Π (b : Box Nat) → Nat :=
        λ (b : Box Nat) →
          match b motive (λ _ → Nat)
            | box x => x

      def mkExist : run Exist := pack 0 (suc 0)

      def unExist : run Π (e : Exist) → Nat :=
        λ (e : Exist) →
          match e motive (λ _ → Nat)
            | pack _ n => n

      def useFromMaybe : run Nat := fromMaybe Nat 0 mkJust
      """
    )

    {:ok, detail_loaded} = Muro.Load.file(detail_path)

    detail_book =
      detail_loaded
      |> Muro.Prelude.for_emit()
      |> Muro.Grade.erase_book()
      |> Enum.reject(&(Map.get(&1, :file) == "std:gpu.muro" and Map.get(&1, :mode) == :run))

    assert {:ok, _} = Muro.IR.elaborate(detail_book, refuse_f32: true)
    assert {:ok, _} = Muro.IR.elaborate(detail_book, closures: true, refuse_f32: true)

    assert {:ok, _} =
             Muro.IR.elaborate(detail_book, closures: true, type_params: true, refuse_f32: true)

    # Local lambda and closure binders shadowing Scalar := F32, plus partial polymorphic call
    local_path = Path.join(dir, "local_shadow.muro")

    File.write!(
      local_path,
      """
      def Scalar : spec Type := F32

      def localShadow : run Π (+n : Nat) → Nat :=
        λ (+n : Nat) → (λ (-Scalar : Type) → λ (x : Scalar) → n) Nat n
      """
    )

    {:ok, local_loaded} = Muro.Load.file(local_path)
    local_book = local_loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    assert {:ok, {_, _}} = Muro.Emit.C.render(local_book, "local_shadow", path: local_path)
    assert {:ok, _} = Muro.Emit.Rust.render(local_book, "local_shadow")
    assert {:ok, _} = Muro.Emit.Zig.render(local_book, "local_shadow")
    assert {:ok, _, _} = Muro.Emit.JS.render(local_book, "local_shadow", path: local_path)
    assert {:ok, _} = Muro.Emit.Go.render(local_book, local_path, package: "localshadow")

    closure_path = Path.join(dir, "closure_shadow.muro")

    File.write!(
      closure_path,
      """
      def Scalar : spec Type := F32

      def applyHO : run Π (f : Π (-Scalar : Type) → Π (x : Scalar) → Scalar) → Nat :=
        λ (f : Π (-Scalar : Type) → Π (x : Scalar) → Scalar) → f Nat (suc 0)

      def applyId : run Nat :=
        applyHO (λ (-Scalar : Type) → λ (x : Scalar) → x)

      def id2 : run Π (-Scalar : Type) → Π (x : Scalar) → Π (y : Scalar) → Scalar :=
        λ (-Scalar : Type) → λ (x : Scalar) → λ (y : Scalar) → y

      def partialId2 : run Π (y : Nat) → Nat :=
        id2 Nat 0
      """
    )

    {:ok, closure_loaded} = Muro.Load.file(closure_path)
    closure_book = closure_loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    assert {:ok, _} = Muro.IR.elaborate(closure_book, closures: true, refuse_f32: true)
    assert {:ok, _, _} = Muro.Emit.JS.render(closure_book, "closure_shadow", path: closure_path)

    # Real unshadowed F32 spec aliases (composite Opt/Pair, monomorphic ctor, top-level callee) stay refused.
    for {cname, src} <- [
          {"opt_alias",
           """
           def S1 : spec Type := F32
           def OptS : spec Type := Opt S1
           def holdOpt : run Π (o : OptS) → Nat := λ (o : OptS) → 0
           """},
          {"pair_alias",
           """
           def S1 : spec Type := F32
           def PairS : spec Type := Nat × S1
           def holdPair : run Π (p : PairS) → Nat := λ (p : PairS) → fst p
           """},
          {"ctor_alias",
           """
           def S1 : spec Type := F32
           data Pair : Type where
             mkPair : S1 → Nat → Pair
           def matchPair : run Π (p : Pair) → Nat :=
             λ (p : Pair) → match p motive (λ _ → Nat) | mkPair _ n => n
           """},
          {"shadow_calls_top",
           """
           def S1 : spec Type := F32
           def takesS1 : run Π (x : S1) → Nat := λ (x : S1) → 0
           def leak : run Π (-S1 : Type) → Π (y : F32) → Nat :=
             λ (-S1 : Type) → λ (y : F32) → takesS1 y
           """}
        ] do
      p = Path.join(dir, "#{cname}.muro")
      File.write!(p, src)
      {:ok, loaded} = Muro.Load.file(p)
      b = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
      assert {:error, err} = Muro.IR.elaborate(b, refuse_f32: true)
      assert err =~ "c:machine"
    end
  end

  test "non-F32 spec aliases in gfold2 agree with Muro.IR layout and compile and run across CPU backends" do
    src = """
    import "std:gpu.muro"

    def Word32 : spec Type := U32
    def Word32b : spec Type := Word32
    def V3 : spec Type := Vec F32 3
    def Scalar : spec Type := F32
    def V3S : spec Type := Vec Scalar 3
    def VecF32 : spec Π (n : Nat) → Type := Vec F32
    def MyU8 : spec Type := U8
    def MyU64 : spec Type := U64
    def MyI64 : spec Type := I64
    def Flag : spec Type := WBool
    def MyNat : spec Type := Nat

    def foldW : run Π (+k : Word32b) → Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (+k : Word32b) → λ (-n : Nat) → λ (+xs : Vec F32 n) →
        gfold2 n xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          match (eqi k (toU32 0)) motive (λ _ → F32)
            | wtrue => fadd acc xi
            | wfalse => fadd acc xj) (f32 0.0)

    def callW : run Π (+k : Word32b) → Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (+k : Word32b) → λ (-n : Nat) → λ (+xs : Vec F32 n) →
        foldW k n xs

    def foldV3 : run Π (+xs : V3) → V3 :=
      λ (+xs : V3) →
        gfold2 3 xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          fadd acc (fadd xi xj)) (f32 0.0)

    def callV3 : run Π (+xs : V3) → V3 :=
      λ (+xs : V3) → foldV3 xs

    def foldV3S : run Π (+xs : V3S) → V3S :=
      λ (+xs : V3S) →
        gfold2 3 xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          fadd acc (fadd xi xj)) (f32 0.0)

    def callV3S : run Π (+xs : V3S) → V3S :=
      λ (+xs : V3S) → foldV3S xs

    def foldVF : run Π (-n : Nat) → Π (+xs : VecF32 n) → VecF32 n :=
      λ (-n : Nat) → λ (+xs : VecF32 n) →
        gfold2 n xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          fadd acc (fadd xi xj)) (f32 0.0)

    def callVF : run Π (-n : Nat) → Π (+xs : VecF32 n) → VecF32 n :=
      λ (-n : Nat) → λ (+xs : VecF32 n) → foldVF n xs

    def foldAll : run Π (+a : MyU8) → Π (+b : Word32) → Π (+c : MyU64) → Π (+d : MyI64) → Π (+f : Flag) → Π (+m : MyNat) → Π (+xs : V3) → V3 :=
      λ (+a : MyU8) → λ (+b : Word32) → λ (+c : MyU64) → λ (+d : MyI64) → λ (+f : Flag) → λ (+m : MyNat) → λ (+xs : V3) →
        gfold2 3 xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          match f motive (λ _ → F32)
            | wtrue =>
              (match (eqi a (toU8 1)) motive (λ _ → F32)
                | wtrue =>
                  (match (eqi b (toU32 2)) motive (λ _ → F32)
                    | wtrue =>
                      (match (eqi c (toU64 3)) motive (λ _ → F32)
                        | wtrue =>
                          (match (eqi d (toI64 4)) motive (λ _ → F32)
                            | wtrue => fadd acc (fadd xi xj)
                            | wfalse => acc)
                        | wfalse => acc)
                    | wfalse => acc)
                | wfalse => acc)
            | wfalse => acc) (f32 0.0)

    def callAll : run Π (+a : MyU8) → Π (+b : Word32) → Π (+c : MyU64) → Π (+d : MyI64) → Π (+f : Flag) → Π (+m : MyNat) → Π (+xs : V3) → V3 :=
      λ (+a : MyU8) → λ (+b : Word32) → λ (+c : MyU64) → λ (+d : MyI64) → λ (+f : Flag) → λ (+m : MyNat) → λ (+xs : V3) →
        foldAll a b c d f m xs
    """

    dir = tmp_dir!("gfold2-spec-alias-non-f32")
    path = Path.join(dir, "non_f32_alias.muro")
    File.write!(path, src)
    {:ok, loaded} = Muro.Load.file(path)
    book = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    plans = Muro.Emit.Gfold2.plans(book)
    filtered = Muro.Emit.Gfold2.filter_book(book, plans)

    for closures? <- [false, true] do
      assert {:ok, funs} =
               Muro.IR.elaborate(filtered,
                 closures: closures?,
                 refuse_f32: true,
                 gfold2: plans
               )

      assert :ok == Muro.IR.Check.check(funs, book: filtered, closures: closures?)

      vec_lay = if closures?, do: {:data, "Vec", [:f32, :opaque]}, else: {:data, "Vec"}
      call_w = Enum.find(funs, &(&1.name == "callW"))
      call_v3 = Enum.find(funs, &(&1.name == "callV3"))
      call_vf = Enum.find(funs, &(&1.name == "callVF"))
      assert [{"k", :u32, :reuse}, {"xs", ^vec_lay, :reuse}] = call_w.params
      assert [{"xs", ^vec_lay, :reuse}] = call_v3.params
      assert call_v3.ret == vec_lay
      assert [{"xs", ^vec_lay, :reuse}] = call_vf.params
      assert call_vf.ret == vec_lay
    end

    {:ok, eval_funs} = Muro.IR.elaborate(book, closures: true, refuse_f32: false)
    xs = bits_list([1.0, -2.5, 0.25])

    {:ok, rw0} = Muro.IR.Eval.call(eval_funs, "callW", [{:word, :u32, 0}, mk_ir_vec(xs)])
    {:ok, rw1} = Muro.IR.Eval.call(eval_funs, "callW", [{:word, :u32, 1}, mk_ir_vec(xs)])
    {:ok, rv3} = Muro.IR.Eval.call(eval_funs, "callV3", [mk_ir_vec(xs)])
    {:ok, rv3s} = Muro.IR.Eval.call(eval_funs, "callV3S", [mk_ir_vec(xs)])
    {:ok, rvf} = Muro.IR.Eval.call(eval_funs, "callVF", [mk_ir_vec(xs)])

    {:ok, rall} =
      Muro.IR.Eval.call(eval_funs, "callAll", [
        {:word, :u8, 1},
        {:word, :u32, 2},
        {:word, :u64, 3},
        {:word, :i64, 4},
        true,
        {:nat, 0},
        mk_ir_vec(xs)
      ])

    refs = %{
      call_w0: read_ir_vec(rw0),
      call_w1: read_ir_vec(rw1),
      call_v3: read_ir_vec(rv3),
      call_v3s: read_ir_vec(rv3s),
      call_vf: read_ir_vec(rvf),
      call_all: read_ir_vec(rall)
    }

    assert {:ok, {h, c}} = Muro.Emit.C.render(book, "non_f32_alias", path: path)
    assert {:ok, rs} = Muro.Emit.Rust.render(book, "non_f32_alias")
    assert {:ok, zig_src} = Muro.Emit.Zig.render(book, "non_f32_alias")
    assert {:ok, mjs, _dts} = Muro.Emit.JS.render(book, "non_f32_alias", path: path)
    assert {:ok, go_src} = Muro.Emit.Go.render(book, path, package: "nonf32alias")
    mod = MuroGfold2NonF32AliasElixir
    assert {:ok, ex_src} = Muro.emit_file(path, mod)

    # Elixir execution
    compiled = Code.compile_string(ex_src)

    on_exit(fn ->
      for {m, _} <- compiled do
        :code.purge(m)
        :code.delete(m)
      end
    end)

    ex_xs = mk_ex_vec(xs)
    assert read_ex_vec(apply(mod, :callW, [0, ex_xs])) == refs.call_w0
    assert read_ex_vec(apply(mod, :callW, [1, ex_xs])) == refs.call_w1
    assert read_ex_vec(apply(mod, :callV3, [ex_xs])) == refs.call_v3
    assert read_ex_vec(apply(mod, :callV3S, [ex_xs])) == refs.call_v3s
    assert read_ex_vec(apply(mod, :callVF, [ex_xs])) == refs.call_vf
    assert read_ex_vec(apply(mod, :callAll, [1, 2, 3, 4, true, 0, ex_xs])) == refs.call_all

    if cc = find_exe("cc") do
      c_dir = tmp_dir!("gfold2-nonf32-c")
      File.write!(Path.join(c_dir, "non_f32_alias.h"), h)
      File.write!(Path.join(c_dir, "non_f32_alias.c"), c)

      File.write!(
        Path.join(c_dir, "main.c"),
        """
        #include "non_f32_alias.h"
        #include <stdio.h>
        #include <stdlib.h>
        #include <stdint.h>
        static Vec *mk(const uint32_t *bs, size_t n) {
          Vec *acc = (Vec *)malloc(sizeof(Vec));
          acc->muro__field_tag = muro__tag_Vec_vnil;
          for (size_t k = 0; k < n; k++) {
            Vec *node = (Vec *)malloc(sizeof(Vec));
            node->muro__field_tag = muro__tag_Vec_vcons;
            node->muro__as.vcons.muro__f_0 = (muro__nat)k;
            node->muro__as.vcons.muro__f_1 = (muro__slot)bs[n - 1 - k];
            node->muro__as.vcons.muro__f_2 = acc;
            acc = node;
          }
          return acc;
        }
        static void show(const char *label, Vec *v) {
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
          uint32_t xs_b[] = { #{c_u32_list(xs)} };
          Vec *xs = mk(xs_b, 3);
          show("call_w0", callW(0u, xs));
          show("call_w1", callW(1u, xs));
          show("call_v3", callV3(xs));
          show("call_v3s", callV3S(xs));
          show("call_vf", callVF(xs));
          show("call_all", callAll(1u, 2u, 3ull, 4ll, 1u, 0ull, xs));
          return 0;
        }
        """
      )

      {out, status} =
        System.cmd(
          cc,
          ~w(-Wall -Wextra -Werror -std=c11 -Wpedantic non_f32_alias.c main.c -o run_c),
          cd: c_dir,
          stderr_to_stdout: true
        )

      assert status == 0, out
      {rout, 0} = System.cmd(Path.join(c_dir, "run_c"), [], stderr_to_stdout: true)
      assert_kv_bits!(parse_kv(rout), refs)
    end

    if rustc = find_exe("rustc") do
      rs_dir = tmp_dir!("gfold2-nonf32-rs")

      File.write!(
        Path.join(rs_dir, "main.rs"),
        rs <>
          """

          fn test_mk_vec(bs: &[u32]) -> Vec {
              let mut acc = vnil();
              for (k, &b) in bs.iter().rev().enumerate() {
                  acc = vcons(k as u64, muro__erase(f32::from_bits(b)), acc);
              }
              acc
          }
          fn test_show(label: &str, v: &Vec) {
              let mut out = ::std::vec::Vec::new();
              let mut cur = v;
              while let Some(node) = &cur.0 {
                  match &**node {
                      muro__node_Vec::vcons(_, elem, next) => {
                          let f: f32 = muro__try_reveal::<f32>(elem).unwrap();
                          out.push(format!("{:08X}", f.to_bits()));
                          cur = next;
                      }
                  }
              }
              println!("{}={}", label, out.join(","));
          }
          fn main() {
              let bs = [#{rust_u32_list(xs)}];
              test_show("call_w0", &callW(0, test_mk_vec(&bs)));
              test_show("call_w1", &callW(1, test_mk_vec(&bs)));
              test_show("call_v3", &callV3(test_mk_vec(&bs)));
              test_show("call_v3s", &callV3S(test_mk_vec(&bs)));
              test_show("call_vf", &callVF(test_mk_vec(&bs)));
              test_show("call_all", &callAll(1, 2, 3, 4, true, 0, test_mk_vec(&bs)));
          }
          """
      )

      {out, status} =
        System.cmd(rustc, ~w(--edition 2021 -D warnings main.rs -o run_rs),
          cd: rs_dir,
          stderr_to_stdout: true
        )

      assert status == 0, out
      {rout, 0} = System.cmd(Path.join(rs_dir, "run_rs"), [], stderr_to_stdout: true)
      assert_kv_bits!(parse_kv(rout), refs)
    end

    if go = find_go() do
      go_dir = tmp_dir!("gfold2-nonf32-go")
      File.write!(Path.join(go_dir, "go.mod"), "module nonf32test\n\ngo 1.21\n")
      File.mkdir_p!(Path.join(go_dir, "nonf32alias"))
      File.write!(Path.join(go_dir, "nonf32alias/non_f32_alias.go"), go_src)

      File.write!(
        Path.join(go_dir, "main.go"),
        """
        package main
        import (
            "fmt"
            "math"
            "math/big"
            "strings"
            m "nonf32test/nonf32alias"
        )
        func mk(bs []uint32) m.Vec_2[float32] {
            var acc m.Vec_2[float32] = m.Vnil[float32]()
            for k := 0; k < len(bs); k++ {
                b := bs[len(bs)-1-k]
                acc = m.Vcons[float32](big.NewInt(int64(k)), math.Float32frombits(b), acc)
            }
            return acc
        }
        func show(label string, v m.Vec_2[float32], err error) {
            if err != nil { panic(err) }
            var out []string
            for cur := v; ; {
                c, ok := cur.(m.Vec_2Vcons[float32])
                if !ok { break }
                out = append(out, fmt.Sprintf("%08X", math.Float32bits(c.F1)))
                cur = c.F2
            }
            fmt.Printf("%s=%s\\n", label, strings.Join(out, ","))
        }
        func main() {
            xs := mk([]uint32{#{zig_u32_list(xs)}})
            r0, e0 := m.CallW(0, xs); show("call_w0", r0, e0)
            r1, e1 := m.CallW(1, xs); show("call_w1", r1, e1)
            r2, e2 := m.CallV3(xs); show("call_v3", r2, e2)
            r3, e3 := m.CallV3S(xs); show("call_v3s", r3, e3)
            r4, e4 := m.CallVF(xs); show("call_vf", r4, e4)
            r5, e5 := m.CallAll(1, 2, 3, 4, true, big.NewInt(0), xs); show("call_all", r5, e5)
        }
        """
      )

      {rout, status} = System.cmd(go, ~w(run main.go), cd: go_dir, stderr_to_stdout: true)
      assert status == 0, rout
      assert_kv_bits!(parse_kv(rout), refs)
    end

    if zig = find_exe("zig") do
      zig_dir = tmp_dir!("gfold2-nonf32-zig")
      File.write!(Path.join(zig_dir, "non_f32_alias.zig"), zig_src)

      File.write!(
        Path.join(zig_dir, "main.zig"),
        """
        const m = @import("non_f32_alias.zig");
        const std = @import("std");
        const vnil_val: m.Vec = .vnil;
        fn mk(a: std.mem.Allocator, bs: []const u32) !*const m.Vec {
            var acc: *const m.Vec = &vnil_val;
            var k: usize = 0;
            while (k < bs.len) : (k += 1) {
                const fv: f32 = @bitCast(bs[bs.len - 1 - k]);
                const boxed = try m.muro__box_f32(a, fv);
                const node = try a.create(m.Vec);
                node.* = .{ .vcons = .{ .muro__f_0 = @as(u64, @intCast(k)), .muro__f_1 = m.muro__erase(boxed), .muro__f_2 = acc } };
                acc = node;
            }
            return acc;
        }
        fn show(label: []const u8, v: *const m.Vec) void {
            std.debug.print("{s}=", .{label});
            var cur = v;
            var first = true;
            while (true) {
                switch (cur.*) {
                    .vnil => break,
                    .vcons => |c| {
                        if (!first) std.debug.print(",", .{});
                        first = false;
                        const fv = m.muro__unbox_f32(c.muro__f_1);
                        std.debug.print("{X:0>8}", .{@as(u32, @bitCast(fv))});
                        cur = c.muro__f_2;
                    },
                }
            }
            std.debug.print("\\n", .{});
        }
        pub fn main() !void {
            var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
            defer arena.deinit();
            const a = arena.allocator();
            const bs = [_]u32{ #{zig_u32_list(xs)} };
            const xs = try mk(a, &bs);
            show("call_w0", try m.callW(a, 0, xs));
            show("call_w1", try m.callW(a, 1, xs));
            show("call_v3", try m.callV3(a, xs));
            show("call_v3s", try m.callV3S(a, xs));
            show("call_vf", try m.callVF(a, xs));
            show("call_all", try m.callAll(a, 1, 2, 3, 4, 1, 0, xs));
        }
        """
      )

      {rout, status} = System.cmd(zig, ~w(run main.zig), cd: zig_dir, stderr_to_stdout: true)
      assert status == 0, rout
      assert_kv_bits!(parse_kv(rout), refs)
    end

    if node = find_exe("node") do
      js_dir = tmp_dir!("gfold2-nonf32-js")
      File.write!(Path.join(js_dir, "non_f32_alias.mjs"), mjs)

      File.write!(
        Path.join(js_dir, "run.mjs"),
        """
        import * as m from "./non_f32_alias.mjs";
        const buf = new ArrayBuffer(4);
        const f32 = new Float32Array(buf);
        const u32 = new Uint32Array(buf);
        function u2f(b) { u32[0] = b >>> 0; return f32[0]; }
        function f2hex(x) { f32[0] = x; return u32[0].toString(16).toUpperCase().padStart(8, "0"); }
        function mkVec(bits) {
          let res = m.muro__data("vnil");
          for (let k = 0; k < bits.length; k++) {
            res = m.muro__data("vcons", BigInt(k), u2f(bits[bits.length - 1 - k]), res);
          }
          return res;
        }
        function show(label, v) {
          const out = [];
          for (let cur = v; cur && cur.tag === "vcons"; cur = cur.fields[2]) out.push(f2hex(cur.fields[1]));
          console.log(`${label}=${out.join(",")}`);
        }
        const xs = mkVec([#{zig_u32_list(xs)}]);
        show("call_w0", m.callW(0n, xs));
        show("call_w1", m.callW(1n, xs));
        show("call_v3", m.callV3(xs));
        show("call_v3s", m.callV3S(xs));
        show("call_vf", m.callVF(xs));
        show("call_all", m.callAll(1n, 2n, 3n, 4n, true, 0n, xs));
        """
      )

      {rout, status} = System.cmd(node, ["run.mjs"], cd: js_dir, stderr_to_stdout: true)
      assert status == 0, rout
      assert_kv_bits!(parse_kv(rout), refs)
    end
  end

  test "Muro.Emit.Gfold2 removes shadowed Pi binders from specs in peel_run and peel_def_args" do
    dir = tmp_dir!("gfold2-peel-shadow")

    # Shadowed U32 alias (Rust SIGABRT and C/Go/Zig compile error repro)
    u32_path = Path.join(dir, "shadow_u32.muro")

    File.write!(
      u32_path,
      """
      import "std:gpu.muro"

      def MyU32 : spec Type := U32

      def shadowU32 : run Π (-MyU32 : Type) → Π (x : MyU32) → Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
        λ (-MyU32 : Type) → λ (x : MyU32) → λ (-n : Nat) → λ (+xs : Vec F32 n) →
          gfold2 n xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
            fadd acc (fadd xi xj)) (f32 0.0)

      def callShadowVec : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
        λ (-n : Nat) → λ (+xs : Vec F32 n) →
          shadowU32 (Vec Nat 0) vnil n xs
      """
    )

    {:ok, u32_loaded} = Muro.Load.file(u32_path)
    u32_book = u32_loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    assert Muro.Emit.Gfold2.plans(u32_book) == %{}

    assert {:error, "c:machine in shadowU32 (fadd)"} =
             Muro.Emit.C.render(u32_book, "shadow_u32", path: u32_path)

    assert {:error, "c:machine in shadowU32 (fadd)"} =
             Muro.Emit.Rust.render(u32_book, "shadow_u32")

    assert {:error, "c:machine in shadowU32 (fadd)"} =
             Muro.Emit.Zig.render(u32_book, "shadow_u32")

    assert {:error, "c:machine in shadowU32 (fadd)"} =
             Muro.Emit.JS.render(u32_book, "shadow_u32", path: u32_path)

    assert {:error, "go: machine in shadowU32 (fadd)"} =
             Muro.Emit.Go.render(u32_book, u32_path, package: "shadowu32")

    # Shadowed F32 alias (wrong standalone signature and false refusal of callShadowGfold)
    f32_path = Path.join(dir, "shadow_f32.muro")

    File.write!(
      f32_path,
      """
      import "std:gpu.muro"

      def Scalar : spec Type := F32

      def shadowGfold : run Π (-Scalar : Type) → Π (x : Scalar) → Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
        λ (-Scalar : Type) → λ (x : Scalar) → λ (-n : Nat) → λ (+xs : Vec F32 n) →
          gfold2 n xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
            fadd acc (fadd xi xj)) (f32 0.0)

      def callShadowGfold : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
        λ (-n : Nat) → λ (+xs : Vec F32 n) →
          shadowGfold Nat 0 n xs
      """
    )

    {:ok, f32_loaded} = Muro.Load.file(f32_path)
    f32_book = f32_loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    assert Muro.Emit.Gfold2.plans(f32_book) == %{}

    assert {:error, "c:machine in shadowGfold (fadd)"} =
             Muro.Emit.C.render(f32_book, "shadow_f32", path: f32_path)

    assert {:error, "c:machine in shadowGfold (fadd)"} =
             Muro.Emit.Rust.render(f32_book, "shadow_f32")

    assert {:error, "c:machine in shadowGfold (fadd)"} =
             Muro.Emit.Zig.render(f32_book, "shadow_f32")

    assert {:error, "c:machine in shadowGfold (fadd)"} =
             Muro.Emit.JS.render(f32_book, "shadow_f32", path: f32_path)

    assert {:error, "go: machine in shadowGfold (fadd)"} =
             Muro.Emit.Go.render(f32_book, f32_path, package: "shadowf32")

    # Erased shadowed Scalar in gfold2 and shadowed spec Pi alias in an inlined helper both succeed
    ok_path = Path.join(dir, "shadow_erased_and_helper.muro")

    File.write!(
      ok_path,
      """
      import "std:gpu.muro"

      def Scalar : spec Type := F32
      def BadAlias : spec Type := Π (+a : F32) → F32

      def h : run internal Π (-BadAlias : Type) → Π (+x : F32) → Π (-y : BadAlias) → F32 :=
        λ (-BadAlias : Type) → λ (+x : F32) → λ (-y : BadAlias) → fadd x x

      def shadowGfoldErased : run Π (-Scalar : Type) → Π (-x : Scalar) → Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
        λ (-Scalar : Type) → λ (-x : Scalar) → λ (-n : Nat) → λ (+xs : Vec F32 n) →
          gfold2 n xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
            fadd acc (h Nat (fadd xi xj) 0)) (f32 0.0)

      def callShadowGfoldErased : run Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
        λ (-n : Nat) → λ (+xs : Vec F32 n) →
          shadowGfoldErased Nat 0 n xs
      """
    )

    {:ok, ok_loaded} = Muro.Load.file(ok_path)
    ok_book = ok_loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    plans = Muro.Emit.Gfold2.plans(ok_book)
    assert Map.has_key?(plans, "shadowGfoldErased")
    assert [%{name: "xs", lay: {:vec, :f32}}] = plans["shadowGfoldErased"].params

    assert {:ok, {_, _}} = Muro.Emit.C.render(ok_book, "shadow_ok", path: ok_path)
    assert {:ok, _} = Muro.Emit.Rust.render(ok_book, "shadow_ok")
    assert {:ok, _} = Muro.Emit.Zig.render(ok_book, "shadow_ok")
    assert {:ok, _, _} = Muro.Emit.JS.render(ok_book, "shadow_ok", path: ok_path)
    assert {:ok, _} = Muro.Emit.Go.render(ok_book, ok_path, package: "shadowok")
  end

  test "Muro.IR.Share relaxes linear gfold2 parameters by position via used_param_ids" do
    src = """
    import "std:gpu.muro"

    def linOob : run Π (%1 k : U32) → Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (%1 k : U32) → λ (-n : Nat) → λ (+xs : Vec F32 n) →
        gfold2 n xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          fadd acc (fadd xi xj))
          (match (eqi (shli k 32) (toU32 0)) motive (λ _ → F32)
            | wtrue => f32 1.0
            | wfalse => f32 2.0)

    def linKeep : run Π (%1 m : U32) → Π (-n : Nat) → Π (+xs : Vec F32 n) → Vec F32 n :=
      λ (%1 m : U32) → λ (-n : Nat) → λ (+xs : Vec F32 n) →
        gfold2 n xs xs (λ (xi : F32) → λ (_yi : F32) → λ (xj : F32) → λ (_yj : F32) → λ (acc : F32) →
          fadd acc (fadd xi xj))
          (match (eqi (shli m 1) (toU32 2)) motive (λ _ → F32)
            | wtrue => f32 1.0
            | wfalse => f32 2.0)
    """

    dir = tmp_dir!("gfold2-share-positional")
    path = Path.join(dir, "share_pos.muro")
    File.write!(path, src)
    {:ok, loaded} = Muro.Load.file(path)
    book = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    plans = Muro.Emit.Gfold2.plans(book)
    oob_plan = Map.fetch!(plans, "linOob")
    keep_plan = Map.fetch!(plans, "linKeep")

    # Rename the IR parameter so positional matching by plan param id decides, not source name.
    oob_fun = %{
      name: "linOob",
      export: true,
      params: [{"renamed_k", :u32, :linear}, {"xs", {:data, "Vec"}, :reuse}],
      ret: {:data, "Vec"},
      body: {:gfold2, oob_plan}
    }

    keep_fun = %{
      name: "linKeep",
      export: true,
      params: [{"renamed_m", :u32, :linear}, {"xs", {:data, "Vec"}, :reuse}],
      ret: {:data, "Vec"},
      body: {:gfold2, keep_plan}
    }

    [oob_shared, keep_shared] = Muro.IR.Share.funs([oob_fun, keep_fun])
    assert [{"renamed_k", :u32, :affine}, {"xs", {:data, "Vec"}, :reuse}] = oob_shared.params
    assert [{"renamed_m", :u32, :linear}, {"xs", {:data, "Vec"}, :reuse}] = keep_shared.params
  end

  # -- helpers ---------------------------------------------------------------

  defp assert_kv_bits!(kv, refs) do
    for {key, expected_bits} <- refs do
      k = Atom.to_string(key)
      expected_str = Enum.map_join(expected_bits, ",", &pad_hex/1)

      assert Map.fetch!(kv, k) == expected_str,
             "mismatch on #{k}: got #{kv[k]}, want #{expected_str}"
    end
  end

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
