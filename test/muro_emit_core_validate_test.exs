defmodule Muro.EmitCoreValidateTest do
  use ExUnit.Case, async: false

  import Bitwise, only: [<<<: 2]
  import ExUnit.CaptureIO

  alias Muro.{Ast, Check, Grade, IR, Load, Prelude}
  alias Muro.Emit.Core
  alias Muro.Emit.Core.{Cert, Scope}
  alias Muro.IR.Eval
  alias Muro.IR.Eval.Ref

  @moduletag timeout: 600_000

  # -- Helpers -----------------------------------------------------------------

  defp tmp_dir do
    dir =
      Path.join(
        System.tmp_dir!(),
        "muro_core_validate_#{System.unique_integer([:positive])}"
      )

    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end

  defp cli(argv) do
    parent = self()

    stdout =
      capture_io(fn ->
        stderr =
          capture_io(:stderr, fn ->
            send(parent, {:code, Muro.CLI.main(argv)})
          end)

        send(parent, {:stderr, stderr})
      end)

    assert_received {:stderr, stderr}
    assert_received {:code, code}
    {stdout, stderr, code}
  end

  defp contains_hole?({:hole, _}), do: true
  defp contains_hole?(:hole), do: true

  defp contains_hole?(t) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.any?(&contains_hole?/1)

  defp contains_hole?(l) when is_list(l), do: Enum.any?(l, &contains_hole?/1)

  defp contains_hole?(m) when is_map(m),
    do: m |> Map.values() |> Enum.any?(&contains_hole?/1)

  defp contains_hole?(_), do: false

  # Compile a .core source string to BEAM under a unique atom so tests
  # never collide on global module names, and purge on exit.
  defp compile_and_load_core!(core_source, orig_stem) do
    uniq_mod =
      String.to_atom("muro_core_m1_#{orig_stem}_#{System.unique_integer([:positive])}")

    uniq_name = Atom.to_string(uniq_mod)

    rewritten =
      core_source
      |> String.replace("module '#{orig_stem}' ", "module '#{uniq_name}' ", global: false)
      |> String.replace(
        "'get_module_info'('#{orig_stem}'",
        "'get_module_info'('#{uniq_name}'"
      )

    assert {:ok, tokens, _} = :core_scan.string(String.to_charlist(rewritten))
    assert {:ok, cerl_mod} = :core_parse.parse(tokens)
    assert {:ok, _lint_warnings} = :core_lint.module(cerl_mod)

    assert {:ok, ^uniq_mod, beam_bin, []} =
             :compile.forms(cerl_mod, [
               :from_core,
               :binary,
               :return_errors,
               :return_warnings
             ])

    assert {:module, ^uniq_mod} =
             :code.load_binary(uniq_mod, ~c"#{orig_stem}.core", beam_bin)

    on_exit(fn ->
      :code.purge(uniq_mod)
      :code.delete(uniq_mod)
    end)

    uniq_mod
  end

  # ValRel mapping from Muro.IR.Eval values to live BEAM values.
  defp ir_to_beam({:nat, n}) when is_integer(n) and n >= 0, do: n
  defp ir_to_beam(:tt), do: :tt
  defp ir_to_beam(true), do: true
  defp ir_to_beam(false), do: false
  defp ir_to_beam({:pair, a, b}), do: {ir_to_beam(a), ir_to_beam(b)}
  defp ir_to_beam(:none), do: :none
  defp ir_to_beam({:some, v}), do: {:some, ir_to_beam(v)}
  defp ir_to_beam({:con, "Atom", name, []}), do: String.to_atom(name)
  defp ir_to_beam({:con, _data, cname, []}), do: String.to_atom(cname)

  defp ir_to_beam({:con, _data, cname, fields}) when is_list(fields) do
    List.to_tuple([String.to_atom(cname) | Enum.map(fields, &ir_to_beam/1)])
  end

  defp prepare_three_way(book_path, core_source, stem) do
    assert {:ok, raw_book} = Load.file(book_path)

    scope_book =
      raw_book
      |> Prelude.for_check()
      |> Enum.map(fn d ->
        d = Map.drop(d, [:body_span, :type_span])

        if Map.get(d, :kind) in [nil, :def] and Map.get(d, :mode) == :evidence do
          %{d | body: :typ, type: :typ}
        else
          d
        end
      end)

    assert {:ok, db_book} = Ast.book_to_db(scope_book)

    emit_book =
      raw_book
      |> Prelude.for_emit()
      |> Grade.erase_book()

    analysis = Scope.analyze(raw_book)

    ir_funs =
      case IR.elaborate(emit_book, closures: false, refuse_f32: true) do
        {:ok, funs} ->
          funs

        {:error, _} ->
          for(f <- analysis.funs, f.ir_fun != nil, do: f.ir_fun) ++ analysis.steps
      end

    beam_mod = compile_and_load_core!(core_source, stem)

    %{
      raw_book: raw_book,
      emit_book: emit_book,
      db_book: db_book,
      ir_funs: ir_funs,
      analysis: analysis,
      beam_mod: beam_mod
    }
  end

  defp assert_three_way_agrees(ctx, fun_name, ir_args, opts \\ []) do
    norm_fuel = Keyword.get(opts, :norm_fuel, 20_000)
    eval_fuel = Keyword.get(opts, :eval_fuel, 100_000)

    info = Enum.find(ctx.analysis.funs, &(&1.name == fun_name))
    assert info != nil, "unknown run #{fun_name}"

    beam_args = Enum.map(ir_args, &ir_to_beam/1)
    beam_val = apply(ctx.beam_mod, String.to_atom(info.ce_name), beam_args)

    assert {:ok, ir_val} = Eval.call(ctx.ir_funs, fun_name, ir_args, fuel: eval_fuel)
    assert beam_val == ir_to_beam(ir_val)

    # Build closed de Bruijn application spine for Muro.Check.normalize/3,
    # supplying filler terms for erased parameters (such as type parameters).
    decl = Enum.find(ctx.emit_book, &(Map.get(&1, :name) == fun_name))
    full_terms = build_norm_args(ctx.emit_book, decl.type, Map.get(decl, :body), ir_args)
    app_db = Enum.reduce(full_terms, {:def, fun_name}, fn a, acc -> {:app, acc, a} end)

    assert {:ok, nf} = Check.normalize(ctx.db_book, app_db, norm_fuel)
    assert {:ok, norm_ir_val} = Ref.of_normal(ctx.emit_book, nf)
    assert norm_ir_val == ir_val
    assert ir_to_beam(norm_ir_val) == beam_val
    beam_val
  end

  defp assert_beam_and_norm_agree(ctx, fun_name, ir_args, opts \\ []) do
    norm_fuel = Keyword.get(opts, :norm_fuel, 20_000)

    info = Enum.find(ctx.analysis.funs, &(&1.name == fun_name))
    assert info != nil, "unknown run #{fun_name}"

    beam_args = Enum.map(ir_args, &ir_to_beam/1)
    beam_val = apply(ctx.beam_mod, String.to_atom(info.ce_name), beam_args)

    decl = Enum.find(ctx.emit_book, &(Map.get(&1, :name) == fun_name))
    full_terms = build_norm_args(ctx.emit_book, decl.type, Map.get(decl, :body), ir_args)
    app_db = Enum.reduce(full_terms, {:def, fun_name}, fn a, acc -> {:app, acc, a} end)

    assert {:ok, nf} = Check.normalize(ctx.db_book, app_db, norm_fuel)
    assert {:ok, norm_ir_val} = Ref.of_normal(ctx.emit_book, nf)
    assert ir_to_beam(norm_ir_val) == beam_val
    beam_val
  end

  defp build_norm_args(book, {:pi, q, a, _x, b}, body, live_args) do
    {q2, body2} =
      case body do
        {:lam, q2, _dom, _n, inner} -> {q2, inner}
        _ -> {nil, nil}
      end

    if a == :typ or IR.erased_qty?(q) or (q2 != nil and IR.erased_qty?(q2)) do
      filler = if a == :typ, do: :nat, else: :one
      [filler | build_norm_args(book, b, body2, live_args)]
    else
      [v | rest] = live_args
      {:ok, term} = Ref.to_term(book, v)
      [term | build_norm_args(book, b, body2, rest)]
    end
  end

  defp build_norm_args(_book, _type, _body, []), do: []

  # -- Exit Criterion 1: Standalone validation library & kernel ----------------

  describe "exit criterion 1: validation library and kernel check with zero axioms and zero holes" do
    test "core-erlang/kernel.muro, core-erlang/validate.muro, and core-erlang/book.muro check at default fuel" do
      assert Check.default_fuel() == 2000

      for path <- [
            "core-erlang/kernel.muro",
            "core-erlang/validate.muro",
            "core-erlang/semantics.muro",
            "core-erlang/book.muro"
          ] do
        assert Muro.check_file(path) == :ok
        assert Check.axiom_lines() == []
        assert {:ok, book} = Load.file(path)
        refute Enum.any?(book, &(Map.get(&1, :kind) == :axiom)), "#{path} declared an axiom"
        refute contains_hole?(book), "#{path} contains a hole"
      end

      assert {:ok, val_book} = Load.file("core-erlang/validate.muro")
      names = MapSet.new(Enum.map(val_book, & &1.name))

      for required <- ~w(
            ceval_mono
            ValRel BothOutRel
            ir_eval ir_eval_call
            SimFwd SimTargetMono SimFwdAnyFinish SimNoSpurious SimNoRuntimeErr SimDivergenceEq
            CallObsEq FunCorrect FunCorrectAssuming
            fwd_and_mono_imply_any_finish
            no_spurious_and_fwd_imply_no_err
            fwd_and_no_spurious_imply_divergence_eq
            pack_call_obs_eq
            nat_prim_sim_at nat_prim_sim_all
            check_fun_sim check_fun_sim_assuming
            check_fun_sim_sound check_fun_sim_assuming_sound
          ) do
        assert MapSet.member?(names, required),
               "core-erlang/validate.muro is missing #{required}"
      end
    end

    test "ValRel and check_fun_sim are non-vacuous: errors and mismatched values are rejected" do
      dir = tmp_dir()
      nonvac_path = Path.join(dir, "nonvacuous.muro")

      File.write!(nonvac_path, """
      import "core-erlang:validate.muro"

      def is_zero_cval : spec CVal → Type :=
        λ (cv : CVal) →
          match cv motive (λ _ → Type)
            | cv_int ci =>
              (match ci motive (λ _ → Type)
                | ci_pos k =>
                  (match k motive (λ _ → Type)
                    | 0 => Unit
                    | suc _ => Empty)
                | ci_neg1 _ => Empty)
            | cv_atom _ => Empty
            | cv_ref _ => Empty
            | cv_pid _ _ => Empty
            | cv_nil => Empty
            | cv_cons _ _ => Empty
            | cv_tuple _ => Empty
            | cv_map _ => Empty
            | cv_kv _ _ _ => Empty

      def err_never_rel_nat : evidence Π (reason : String) → Π (n : Nat) →
          (BothOutRel de_nil irl_nat (iro_val (irv_nat n)) (co_err reason) → Empty) :=
        λ (reason : String) → λ (n : Nat) →
        λ (h : BothOutRel de_nil irl_nat (iro_val (irv_nat n)) (co_err reason)) →
          h

      def nat_not_rel_wbool : evidence
          (ValRel (irv_nat 0) de_nil irl_wbool (cv_atom "true") → Empty) :=
        λ (h : ValRel (irv_nat 0) de_nil irl_wbool (cv_atom "true")) →
          h

      def diff_nat_not_rel : evidence
          (ValRel (irv_nat 0) de_nil irl_nat (cv_int (ci_pos 1)) → Empty) :=
        λ (h : ValRel (irv_nat 0) de_nil irl_nat (cv_int (ci_pos 1))) →
          rewrite h motive (λ z → is_zero_cval z) in tt

      def bad_ir : run IRProg :=
        irp_prog (irfs_cons
          (irf_fun "f" "f" 0 (irl_cons irl_nat irl_nil) irl_nat (irt_nat 0))
          irfs_nil)

      def bad_hint : run CertHint :=
        cert_hint 0 (ch_cons (fh_expr 0 eh_wtrue) ch_nil)

      def bad_sim_is_wfalse : evidence {check_fun_sim de_nil bad_ir "f" bad_hint ≡ wfalse : WBool} :=
        refl
      """)

      assert Muro.check_file(nonvac_path) == :ok
    end
  end

  # -- Exit Criteria 2 & 3: Emit, verify certificates, compile & run on BEAM ---

  describe "exit criteria 2 and 3: example books, mutual recursion, and Milestone 1 features" do
    test "half_ok, result, list, pair, tree, and mutual recursion emit .core + certificate, verify at default fuel, and agree on BEAM" do
      dir = tmp_dir()

      mutual_src = """
      import "std:word.muro"

      def isEven : run Nat → WBool :=
        λ (n : Nat) →
          match n motive (λ _ → WBool)
            | 0 => wtrue
            | suc k => isOdd k

      def isOdd : run Nat → WBool :=
        λ (n : Nat) →
          match n motive (λ _ → WBool)
            | 0 => wfalse
            | suc k => isEven k

      def parityCount : run Π (+ n : Nat) → Nat :=
        λ (+ n : Nat) →
          match isEven n motive (λ _ → Nat)
            | wtrue => plus n 10
            | wfalse => pred n
      """

      books = [
        {"half_ok", File.read!("examples/half_ok.muro")},
        {"result", File.read!("examples/result.muro")},
        {"list", File.read!("examples/list.muro")},
        {"pair", File.read!("examples/pair.muro")},
        {"tree", File.read!("examples/tree.muro")},
        {"mutual_even_odd", mutual_src}
      ]

      for {stem, src} <- books do
        book_path = Path.join(dir, "#{stem}.muro")
        File.write!(book_path, src)

        # Unvalidated emit first, to confirm byte-for-byte identical .core output.
        {out_plain, err_plain, code_plain} =
          cli(["emit", book_path, "--backend", "core"])

        assert code_plain == 0, "plain emit failed for #{stem}: #{err_plain}"
        assert err_plain == ""
        core_path = Path.join(dir, "#{stem}.core")
        cert_path = core_path <> ".cert.muro"
        assert String.trim(out_plain) == core_path
        plain_bytes = File.read!(core_path)
        refute File.exists?(cert_path)

        # Validated emit via CLI.
        {out_val, err_val, code_val} =
          cli(["emit", book_path, "--backend", "core", "--validate"])

        assert code_val == 0, "validated emit failed for #{stem}: #{err_val}"
        assert out_val == "#{core_path}\n#{cert_path}\n"
        assert err_val =~ "core: coverage:"
        refute err_val =~ "tested_only"
        refute err_val =~ "validated_conditional"
        assert File.read!(core_path) == plain_bytes

        # Standalone kernel check of the erasable certificate sidecar at default fuel 2000.
        {out_standalone, err_standalone, code_standalone} = cli(["check", cert_path])
        assert code_standalone == 0, "standalone check failed for #{stem}: #{err_standalone}"
        assert err_standalone == ""
        assert out_standalone =~ "All terms check. Design rule: evidence never becomes a run."

        # Anti-spoofing boundary audit via `muro check --certificate` at default fuel 2000.
        {out_audit, err_audit, code_audit} =
          cli(["check", "--certificate", book_path, core_path, cert_path])

        assert code_audit == 0, "certificate audit failed for #{stem}: #{err_audit}"
        assert err_audit == ""
        assert out_audit =~ "certificate verified: #{cert_path}"
        assert out_audit =~ "0 validated_conditional, 0 tested_only"
        assert out_audit =~ "All terms check. Design rule: evidence never becomes a run."

        # Compile on-disk .core to .beam via OTP :compile.file with :from_core.
        beam_out_dir = Path.join(dir, "beam_#{stem}")
        File.mkdir_p!(beam_out_dir)
        stem_atom = String.to_atom(stem)

        assert {:ok, ^stem_atom, []} =
                 :compile.file(String.to_charlist(core_path), [
                   :from_core,
                   {:outdir, String.to_charlist(beam_out_dir)},
                   :return_errors,
                   :return_warnings
                 ])

        assert File.regular?(Path.join(beam_out_dir, "#{stem}.beam"))

        # Load under a unique module atom and run 3-way differential checks on BEAM.
        ctx = prepare_three_way(book_path, plain_bytes, stem)
        run_book_differential_cases(stem, ctx)
      end
    end

    test "sort.muro and local polymorphic zero-arg constructors validate and agree on BEAM" do
      dir = tmp_dir()
      sort_path = Path.join(dir, "sort.muro")
      File.write!(sort_path, File.read!("examples/sort.muro"))

      {out_s, err_s, code_s} = cli(["emit", sort_path, "--backend", "core", "--validate"])
      assert code_s == 0, "sort.muro emit failed: #{err_s}"
      sort_core = Path.join(dir, "sort.core")
      sort_cert = sort_core <> ".cert.muro"
      assert out_s == "#{sort_core}\n#{sort_cert}\n"
      refute err_s =~ "tested_only"
      assert {:ok, _} = Muro.verify_certificate(sort_path, sort_core, sort_cert)

      sort_ctx = prepare_three_way(sort_path, File.read!(sort_core), "sort")
      nil_l = {:con, "List", "nil", []}

      in_l =
        {:con, "List", "cons",
         [
           {:nat, 3},
           {:con, "List", "cons", [{:nat, 1}, {:con, "List", "cons", [{:nat, 2}, nil_l]}]}
         ]}

      assert assert_three_way_agrees(sort_ctx, "sort", [{:con, "Atom", "asc", []}, in_l]) ==
               {:cons, 1, {:cons, 2, {:cons, 3, nil}}}

      assert assert_three_way_agrees(sort_ctx, "sort", [{:con, "Atom", "desc", []}, in_l]) ==
               {:cons, 3, {:cons, 2, {:cons, 1, nil}}}

      poly_path = Path.join(dir, "poly_local.muro")

      File.write!(poly_path, """
      import "std:list.muro"
      import "std:word.muro"

      def sumList : run List Nat → Nat :=
        λ (xs : List Nat) →
          match xs motive (λ _ → Nat)
            | nil => 0
            | cons h t => plus h (sumList t)

      def localEmptyAndOpt : run Nat → Nat :=
        λ (n : Nat) →
          plus
            ((λ (xs : List Nat) → sumList xs) nil)
            (match ((λ (m : Opt Nat) → m) wnone) motive (λ _ → Nat)
              | wsome x => plus x 1
              | wnone =>
                match ((λ (ys : List Nat) → ys) nil) motive (λ _ → Nat)
                  | nil => n
                  | cons h _ => plus h 1)
      """)

      {_out_p, err_p, code_p} = cli(["emit", poly_path, "--backend", "core", "--validate"])
      assert code_p == 0, "poly_local emit failed: #{err_p}"
      poly_core = Path.join(dir, "poly_local.core")
      poly_cert = poly_core <> ".cert.muro"
      refute err_p =~ "tested_only"
      assert {:ok, _} = Muro.verify_certificate(poly_path, poly_core, poly_cert)

      poly_ctx = prepare_three_way(poly_path, File.read!(poly_core), "poly_local")
      assert assert_three_way_agrees(poly_ctx, "localEmptyAndOpt", [{:nat, 19}]) == 19

      # Post-merge quotient_algebra.muro (Form A & Form B surface quotients with
      # erased quotient_raw carrier) validates cleanly with zero tested_only runs.
      quot_path = Path.join(dir, "quotient_algebra.muro")
      File.write!(quot_path, File.read!("examples/quotient_algebra.muro"))
      {_out_q, err_q, code_q} = cli(["emit", quot_path, "--backend", "core", "--validate"])
      assert code_q == 0, "quotient_algebra emit failed: #{err_q}"
      quot_core = Path.join(dir, "quotient_algebra.core")
      quot_cert = quot_core <> ".cert.muro"
      refute err_q =~ "tested_only"
      assert {:ok, _} = Muro.verify_certificate(quot_path, quot_core, quot_cert)
    end

    test "all 9 pinned Nat primitives, > 2^64 bignums, division by zero, Opt, Unit, WBool, Atom, erased fields, and Abort" do
      dir = tmp_dir()
      book_path = Path.join(dir, "m1_features.muro")

      File.write!(book_path, """
      import "std:ord.muro"
      import "std:word.muro"

      data ErasedBox (A : Type) : Type where
        ebox : Π (- tag : Nat) → A → ErasedBox A

      def unboxNat : run ErasedBox Nat → Nat :=
        λ (b : ErasedBox Nat) →
          match b motive (λ _ → Nat)
            | ebox tag x =>
              (λ (- _ghost : Nat) → x) tag

      def makeBox : run Nat → ErasedBox Nat :=
        λ (n : Nat) → ebox 99 n

      def unreachableAbort : run Empty → Nat :=
        λ (e : Empty) →
          matchEmpty e motive (λ _ → Nat)

      def optOrDefault : run Opt Nat → Nat → Nat :=
        λ (m : Opt Nat) → λ (d : Nat) →
          match m motive (λ _ → Nat)
            | wsome x => x
            | wnone => d

      def optWrapNonZero : run Π (+ n : Nat) → Opt Nat :=
        λ (+ n : Nat) →
          match n motive (λ _ → Opt Nat)
            | 0 => wnone
            | suc _ => wsome n

      def unitAndAtom : run Unit → Atom :=
        λ (u : Unit) →
          (λ (_u2 : Unit) → :ready) u

      def ordToCode : run Ordering → Nat :=
        λ (o : Ordering) →
          match o motive (λ _ → Nat)
            | lt => 10
            | eq => 20
            | gt => 30

      def callPred : run Nat → Nat := λ (a : Nat) → pred a
      def callPlus : run Nat → Nat → Nat := λ (a : Nat) → λ (b : Nat) → plus a b
      def callMinus : run Nat → Nat → Nat := λ (a : Nat) → λ (b : Nat) → minus a b
      def callMax : run Nat → Nat → Nat := λ (a : Nat) → λ (b : Nat) → max a b
      def callMin : run Nat → Nat → Nat := λ (a : Nat) → λ (b : Nat) → min a b
      def callCompare : run Nat → Nat → Ordering := λ (a : Nat) → λ (b : Nat) → compare a b
      def callTimes : run Nat → Nat → Nat := λ (a : Nat) → λ (b : Nat) → times a b
      def callQuot : run Nat → Nat → Nat := λ (a : Nat) → λ (b : Nat) → quot a b
      def callRem : run Nat → Nat → Nat := λ (a : Nat) → λ (b : Nat) → rem a b
      """)

      {out, err, code} = cli(["emit", book_path, "--backend", "core", "--validate"])
      assert code == 0, "emit failed: #{err}"
      core_path = Path.join(dir, "m1_features.core")
      cert_path = core_path <> ".cert.muro"
      assert out == "#{core_path}\n#{cert_path}\n"
      refute err =~ "tested_only"
      refute err =~ "validated_conditional"

      assert {:ok, summary} = Muro.verify_certificate(book_path, core_path, cert_path)
      assert summary.tested_only == 0
      assert summary.validated_conditional == 0
      assert summary.validated >= 16

      core_bytes = File.read!(core_path)
      ctx = prepare_three_way(book_path, core_bytes, "m1_features")

      big = (1 <<< 200) + 123_456_789_012_345_678_901
      big_div = (1 <<< 198) + 7
      two64 = 1 <<< 64

      # Pred, including 0 and > 2^64 (all 3 evaluators run in O(1))
      assert assert_three_way_agrees(ctx, "callPred", [{:nat, 0}]) == 0
      assert assert_three_way_agrees(ctx, "callPred", [{:nat, 1}]) == 0
      assert assert_three_way_agrees(ctx, "callPred", [{:nat, two64}]) == two64 - 1
      assert assert_three_way_agrees(ctx, "callPred", [{:nat, big}]) == big - 1

      # Plus, including > 2^64 (small left arg so Peano Check.normalize is O(1))
      assert assert_three_way_agrees(ctx, "callPlus", [{:nat, 0}, {:nat, big}]) == big
      assert assert_three_way_agrees(ctx, "callPlus", [{:nat, 5}, {:nat, big}]) == big + 5
      assert assert_three_way_agrees(ctx, "callPlus", [{:nat, 7}, {:nat, two64 - 3}]) == two64 + 4

      # Minus (truncated at 0), including > 2^64
      assert assert_three_way_agrees(ctx, "callMinus", [{:nat, big}, {:nat, 4}]) == big - 4
      assert assert_three_way_agrees(ctx, "callMinus", [{:nat, 4}, {:nat, big}]) == 0
      assert assert_three_way_agrees(ctx, "callMinus", [{:nat, 9}, {:nat, 9}]) == 0

      # Max, Min, Compare
      for {a, b} <- [{0, 0}, {0, 5}, {5, 0}, {7, 12}, {12, 7}, {3, big}, {big, 3}] do
        assert assert_three_way_agrees(ctx, "callMax", [{:nat, a}, {:nat, b}]) == max(a, b)
        assert assert_three_way_agrees(ctx, "callMin", [{:nat, a}, {:nat, b}]) == min(a, b)

        expected_ord =
          cond do
            a < b -> :lt
            a == b -> :eq
            true -> :gt
          end

        assert assert_three_way_agrees(ctx, "callCompare", [{:nat, a}, {:nat, b}]) == expected_ord
      end

      # Also test BEAM vs IR.Eval when BOTH arguments are > 2^64
      big_b = (1 <<< 200) + 999
      assert apply(ctx.beam_mod, :compare, [big, big_b]) == :gt
      assert apply(ctx.beam_mod, :compare, [big, big]) == :eq
      assert apply(ctx.beam_mod, :compare, [big_b, big]) == :lt
      assert apply(ctx.beam_mod, :max, [big, big_b]) == big
      assert apply(ctx.beam_mod, :min, [big, big_b]) == big_b
      assert apply(ctx.beam_mod, :minus, [big_b, big]) == 0
      assert apply(ctx.beam_mod, :minus, [big, big_b]) == big - big_b
      assert apply(ctx.beam_mod, :callTimes, [big, big_b]) == big * big_b
      assert apply(ctx.beam_mod, :callQuot, [big * 17 + 5, big]) == 17
      assert apply(ctx.beam_mod, :callRem, [big * 17 + 5, big]) == 5

      # Times: 3-way with IR.Eval where Peano recursion finishes within fuel,
      # plus BEAM vs Check.normalize on > 2^64 bignums
      assert assert_three_way_agrees(ctx, "callTimes", [{:nat, big}, {:nat, 0}]) == 0
      assert assert_three_way_agrees(ctx, "callTimes", [{:nat, 0}, {:nat, 9}]) == 0
      assert assert_three_way_agrees(ctx, "callTimes", [{:nat, 13}, {:nat, 19}]) == 247
      assert assert_beam_and_norm_agree(ctx, "callTimes", [{:nat, 0}, {:nat, big}]) == 0
      assert assert_beam_and_norm_agree(ctx, "callTimes", [{:nat, 3}, {:nat, big}]) == 3 * big

      assert assert_beam_and_norm_agree(ctx, "callTimes", [{:nat, big}, {:nat, big_b}]) ==
               big * big_b

      # Quot and Rem: division by zero returns 0 (no badarith!) in all 3 evaluators
      # even for > 2^64 dividends, plus non-zero divisors including > 2^64
      assert assert_three_way_agrees(ctx, "callQuot", [{:nat, 0}, {:nat, 0}]) == 0
      assert assert_three_way_agrees(ctx, "callQuot", [{:nat, 42}, {:nat, 0}]) == 0
      assert assert_three_way_agrees(ctx, "callQuot", [{:nat, big}, {:nat, 0}]) == 0
      assert assert_three_way_agrees(ctx, "callRem", [{:nat, 0}, {:nat, 0}]) == 0
      assert assert_three_way_agrees(ctx, "callRem", [{:nat, 42}, {:nat, 0}]) == 0
      assert assert_three_way_agrees(ctx, "callRem", [{:nat, big}, {:nat, 0}]) == 0

      assert assert_three_way_agrees(ctx, "callQuot", [{:nat, 17}, {:nat, 5}]) == 3
      assert assert_three_way_agrees(ctx, "callRem", [{:nat, 17}, {:nat, 5}]) == 2

      assert assert_beam_and_norm_agree(ctx, "callQuot", [{:nat, big}, {:nat, big_div}]) ==
               div(big, big_div)

      assert assert_beam_and_norm_agree(ctx, "callRem", [{:nat, big}, {:nat, big_div}]) ==
               rem(big, big_div)

      # Opt, Unit, Atom, Ordering, ErasedBox with > 2^64 payload
      assert assert_three_way_agrees(ctx, "optWrapNonZero", [{:nat, 0}]) == :none
      assert assert_three_way_agrees(ctx, "optWrapNonZero", [{:nat, big}]) == {:some, big}

      assert assert_three_way_agrees(ctx, "optOrDefault", [:none, {:nat, big}]) == big

      assert assert_three_way_agrees(ctx, "optOrDefault", [{:some, {:nat, big}}, {:nat, 0}]) ==
               big

      assert assert_three_way_agrees(ctx, "unitAndAtom", [:tt]) == :ready
      assert assert_three_way_agrees(ctx, "ordToCode", [{:con, "Ordering", "lt", []}]) == 10
      assert assert_three_way_agrees(ctx, "ordToCode", [{:con, "Ordering", "eq", []}]) == 20
      assert assert_three_way_agrees(ctx, "ordToCode", [{:con, "Ordering", "gt", []}]) == 30

      boxed = assert_three_way_agrees(ctx, "makeBox", [{:nat, big}])
      assert boxed == {:ebox, big}

      assert assert_three_way_agrees(ctx, "unboxNat", [{:con, "ErasedBox", "ebox", [{:nat, big}]}]) ==
               big
    end

    test "muro gen and muro gen --check write and verify .core and .core.cert.muro, even under --skip-check" do
      dir = tmp_dir()
      version = Mix.Tasks.Muro.version()
      File.write!(Path.join(dir, "book.muro"), File.read!("examples/pair.muro"))

      File.write!(Path.join(dir, "muro.toml"), """
      muro = "#{version}"
      backend = "core"

      [[modules]]
      book = "book.muro"
      target = "gen/pair.core"
      validate = true
      """)

      {out_gen, err_gen, code_gen} = File.cd!(dir, fn -> cli(["gen"]) end)
      assert code_gen == 0, "muro gen failed: #{err_gen}"
      assert out_gen =~ "written gen/pair.core\n"
      assert out_gen =~ "written gen/pair.core.cert.muro\n"

      core_path = Path.join(dir, "gen/pair.core")
      cert_path = Path.join(dir, "gen/pair.core.cert.muro")
      assert File.regular?(core_path)
      assert File.regular?(cert_path)

      {out_chk, err_chk, code_chk} = File.cd!(dir, fn -> cli(["gen", "--check"]) end)
      assert code_chk == 0, "muro gen --check failed: #{err_chk}"
      assert out_chk == "ok\n"

      # Tampering with the certificate MUST fail `muro gen --check --skip-check`.
      orig_cert = File.read!(cert_path)
      tampered_cert = String.replace(orig_cert, "(irt_var 0)", "(irt_nat 99)", global: false)
      assert tampered_cert != orig_cert
      File.write!(cert_path, tampered_cert)

      {_out_bad, err_bad, code_bad} =
        File.cd!(dir, fn -> cli(["gen", "--check", "--skip-check"]) end)

      assert code_bad == 1
      assert err_bad =~ "certificate verification failed"
    end
  end

  defp run_book_differential_cases("half_ok", ctx) do
    for n <- [0, 1, 2, 3, 7, 16, 25] do
      assert assert_three_way_agrees(ctx, "half", [{:nat, n}]) == div(n, 2)
    end

    big = (1 <<< 200) + 77
    assert assert_three_way_agrees(ctx, "plus", [{:nat, 6}, {:nat, big}]) == big + 6
  end

  defp run_book_differential_cases("result", ctx) do
    big = (1 <<< 200) + 42

    assert assert_three_way_agrees(ctx, "orZero", [
             {:con, "Result", "ok", [{:nat, big}]}
           ]) == big

    assert assert_three_way_agrees(ctx, "orZero", [
             {:con, "Result", "error", [:tt]}
           ]) == 0
  end

  defp run_book_differential_cases("list", ctx) do
    big = (1 <<< 190) + 5
    nil_list = {:con, "List", "nil", []}
    list2 = {:con, "List", "cons", [{:nat, big}, {:con, "List", "cons", [{:nat, 9}, nil_list]}]}

    assert assert_three_way_agrees(ctx, "ones2", []) == {:cons, 1, {:cons, 1, nil}}
    assert assert_three_way_agrees(ctx, "length", [nil_list]) == 0
    assert assert_three_way_agrees(ctx, "length", [list2]) == 2
    assert assert_three_way_agrees(ctx, "lookup", [{:nat, 0}, list2]) == {:just, big}
    assert assert_three_way_agrees(ctx, "lookup", [{:nat, 1}, list2]) == {:just, 9}
    assert assert_three_way_agrees(ctx, "lookup", [{:nat, 2}, list2]) == :nothing

    assert assert_three_way_agrees(ctx, "fromMaybe", [
             {:nat, 0},
             {:con, "Maybe", "just", [{:nat, big}]}
           ]) == big

    assert assert_three_way_agrees(ctx, "fromMaybe", [
             {:nat, big},
             {:con, "Maybe", "nothing", []}
           ]) == big
  end

  defp run_book_differential_cases("pair", ctx) do
    big1 = (1 <<< 200) + 11
    big2 = (1 <<< 150) + 22
    assert assert_three_way_agrees(ctx, "three", []) == 3

    assert assert_three_way_agrees(ctx, "swap", [{:pair, {:nat, big1}, {:nat, big2}}]) ==
             {big2, big1}

    assert assert_three_way_agrees(ctx, "addPair", [{:pair, {:nat, 5}, {:nat, big1}}]) ==
             big1 + 5
  end

  defp run_book_differential_cases("tree", ctx) do
    leaf = {:con, "Tree", "leaf", []}
    t1 = {:con, "Tree", "node", [leaf, leaf]}
    t2 = {:con, "Tree", "node", [leaf, t1]}
    assert assert_three_way_agrees(ctx, "t2", []) == {:node, :leaf, {:node, :leaf, :leaf}}
    assert assert_three_way_agrees(ctx, "size", [leaf]) == 0
    assert assert_three_way_agrees(ctx, "size", [t2]) == 2
  end

  defp run_book_differential_cases("mutual_even_odd", ctx) do
    for n <- [0, 1, 2, 3, 8, 11] do
      even? = rem(n, 2) == 0
      assert assert_three_way_agrees(ctx, "isEven", [{:nat, n}]) == even?
      assert assert_three_way_agrees(ctx, "isOdd", [{:nat, n}]) == not even?

      expected_count = if even?, do: n + 10, else: max(n - 1, 0)
      assert assert_three_way_agrees(ctx, "parityCount", [{:nat, n}]) == expected_count
    end
  end

  # -- Exit Criterion 4: Mutation tests fail closed with no output written -----

  describe "exit criterion 4: emitter mutations fail validation and write no output" do
    test "off-by-one predecessor, swapped constructor fields, wrong variable slot, and dropped div-zero guard each fail with no output written" do
      dir = tmp_dir()
      book_path = Path.join(dir, "mut_target.muro")

      File.write!(book_path, """
      import "std:ord.muro"
      import "std:word.muro"

      data PairBox : Type where
        pbox : Nat → Nat → PairBox

      def makePairBox : run Nat → Nat → PairBox :=
        λ (a : Nat) → λ (b : Nat) → pbox a b

      def stepDown : run Nat → Nat :=
        λ (n : Nat) →
          match n motive (λ _ → Nat)
            | 0 => 0
            | suc k => plus k 1

      def divSafe : run Nat → Nat → Nat :=
        λ (a : Nat) → λ (b : Nat) → quot a b
      """)

      # Baseline check: without mutation, validated emission succeeds cleanly.
      base_dir = Path.join(dir, "baseline")
      File.mkdir_p!(base_dir)
      base_book = Path.join(base_dir, "mut_target.muro")
      File.cp!(book_path, base_book)
      assert {:ok, [base_core, base_cert]} = Muro.emit_core(base_book, validate: true)
      assert File.regular?(base_core)
      assert File.regular?(base_cert)

      # Each of the 4 required mutations must return {:error, msg} and write NEITHER file.
      for mutation <- [
            :off_by_one_pred,
            :swap_ctor_fields,
            :wrong_var_slot,
            :drop_div_zero_guard
          ] do
        mut_dir = Path.join(dir, Atom.to_string(mutation))
        File.mkdir_p!(mut_dir)
        mut_book = Path.join(mut_dir, "mut_target.muro")
        File.cp!(book_path, mut_book)
        mut_core = Path.join(mut_dir, "mut_target.core")
        mut_cert = mut_core <> ".cert.muro"

        # Confirm the mutated Core Erlang really differs from the unmutated output.
        {:ok, raw_book} = Load.file(mut_book)
        {:ok, unmut_rendered} = Core.render(raw_book, "mut_target")
        {:ok, mut_rendered} = Core.render(raw_book, "mut_target", _test_mutate: mutation)

        assert mut_rendered.source != unmut_rendered.source,
               "mutation #{inspect(mutation)} did not alter emitted Core Erlang"

        # Confirm Muro.emit_core(..., validate: true) fails closed and writes NO output!
        assert {:error, msg} =
                 Muro.emit_core(mut_book, validate: true, _test_mutate: mutation)

        assert msg =~ "core:validate:",
               "unexpected error for #{inspect(mutation)}: #{msg}"

        refute File.exists?(mut_core),
               "mutation #{inspect(mutation)} wrote #{mut_core} despite validation failure"

        refute File.exists?(mut_cert),
               "mutation #{inspect(mutation)} wrote #{mut_cert} despite validation failure"
      end
    end
  end

  # -- Exit Criterion 5: Tampering with certificate or hashes fails audit ------

  describe "exit criterion 5: tampering with quoted IR, quoted target, hashes, axioms, or holes fails certificate verification" do
    test "every tamper mode makes muro check --certificate fail with non-zero exit" do
      dir = tmp_dir()
      book_path = Path.join(dir, "half_ok.muro")
      File.cp!("examples/half_ok.muro", book_path)

      assert {:ok, [core_path, cert_path]} = Muro.emit_core(book_path, validate: true)
      orig_cert = File.read!(cert_path)
      orig_core = File.read!(core_path)
      orig_book = File.read!(book_path)

      assert {:ok, _} = Cert.verify(book_path, core_path, cert_path)

      bad_hex = String.duplicate("0", 64)

      tamper_cases = [
        {"tampered cert_ir",
         String.replace(orig_cert, "(irt_var 0)", "(irt_nat 0)", global: false)},
        {"tampered cert_ce",
         String.replace(orig_cert, "(ce_int (ci_pos 0))", "(ce_int (ci_pos 7))", global: false)},
        {"tampered source-sha256 header",
         Regex.replace(
           ~r/-- source-sha256: [0-9a-f]{64}/,
           orig_cert,
           "-- source-sha256: #{bad_hex}"
         )},
        {"tampered book-sha256 header",
         Regex.replace(~r/-- book-sha256: [0-9a-f]{64}/, orig_cert, "-- book-sha256: #{bad_hex}")},
        {"tampered target-sha256 header",
         Regex.replace(
           ~r/-- target-sha256: [0-9a-f]{64}/,
           orig_cert,
           "-- target-sha256: #{bad_hex}"
         )},
        {"injected axiom in certificate", orig_cert <> "\naxiom fake_ax : evidence Unit\n"},
        {"injected hole in certificate", orig_cert <> "\ndef unfinished : run Nat := ?\n"},
        {"shadowed FunCorrect theorem type",
         String.replace(orig_cert, "FunCorrect cert_data cert_ir cert_ce \"half\"", "Unit",
           global: false
         )}
      ]

      for {label, tampered_cert} <- tamper_cases do
        assert tampered_cert != orig_cert, "tamper setup did not change cert: #{label}"
        File.write!(cert_path, tampered_cert)

        {_out, err, code} =
          cli(["check", "--certificate", book_path, core_path, cert_path])

        assert code == 1, "expected tamper case '#{label}' to fail, but it exited 0"
        assert err != ""
      end

      # Restore valid cert, then tamper with on-disk .core and on-disk .muro book.
      File.write!(cert_path, orig_cert)
      File.write!(core_path, orig_core <> "% trailing edit\n")

      {_out, err_core, code_core} =
        cli(["check", "--certificate", book_path, core_path, cert_path])

      assert code_core == 1
      assert err_core =~ "target-sha256"

      File.write!(core_path, orig_core)
      File.write!(book_path, orig_book <> "\n-- trailing comment\n")

      {_out, err_book, code_book} =
        cli(["check", "--certificate", book_path, core_path, cert_path])

      assert code_book == 1
      assert err_book =~ "source-sha256"
    end
  end

  # -- Exit Criterion 6: Three-state coverage on mixed books -------------------

  describe "exit criterion 6: coverage reports validated, validated_conditional, and tested_only accurately" do
    test "mixed book reports all three states, verifies certificate, and executes on BEAM" do
      dir = tmp_dir()
      book_path = Path.join(dir, "mixed.muro")

      File.write!(book_path, """
      import "std:word.muro"

      def pureInc : run Nat → Nat :=
        λ (n : Nat) → suc n

      def pureDouble : run Π (+ n : Nat) → Nat :=
        λ (+ n : Nat) → plus (pureInc n) n

      def wordCheck : run Nat → WBool :=
        λ (n : Nat) → eqi (toU32 n) (toU32 0)

      def wordBonus : run Nat → Nat :=
        λ (n : Nat) → toNat (addi (toU32 n) (toU32 1))

      def condBranch : run Π (+ n : Nat) → Nat :=
        λ (+ n : Nat) →
          match wordCheck n motive (λ _ → Nat)
            | wtrue => 0
            | wfalse => plus (pureDouble n) (wordBonus n)

      def condCaller : run Nat → Nat :=
        λ (n : Nat) → plus (condBranch n) 1

      def wordFlag : run U32 → WBool :=
        λ (w : U32) → eqi w (toU32 0)

      def wordZero : run U32 :=
        toU32 0

      def boundaryCross : run Nat → Nat :=
        λ (n : Nat) →
          match wordFlag wordZero motive (λ _ → Nat)
            | wtrue => pureDouble n
            | wfalse => 0

      def boundaryCaller : run Nat → Nat :=
        λ (n : Nat) → plus (boundaryCross n) 1

      def higherOrder : run (Nat → Nat) → Nat → Nat :=
        λ (f : Nat → Nat) → λ (x : Nat) → f x

      def greeting : run String :=
        "hello"
      """)

      {out, err, code} = cli(["emit", book_path, "--backend", "core", "--validate"])
      assert code == 0, "mixed book emit failed: #{err}"
      core_path = Path.join(dir, "mixed.core")
      cert_path = core_path <> ".cert.muro"
      assert out == "#{core_path}\n#{cert_path}\n"

      # Check exact per-function coverage lines on stderr
      assert err =~ "core: coverage: plus: validated\n"
      assert err =~ "core: coverage: pureInc: validated\n"
      assert err =~ "core: coverage: pureDouble: validated\n"
      assert err =~ "core: coverage: wordCheck: tested_only (core:scope: run wordCheck:"
      assert err =~ "core: coverage: wordBonus: tested_only (core:scope: run wordBonus:"

      assert err =~
               "core: coverage: condBranch: validated_conditional (depends on tested_only: wordCheck, wordBonus)\n"

      assert err =~
               "core: coverage: condCaller: validated_conditional (depends on tested_only: wordCheck, wordBonus)\n"

      assert err =~ "core: coverage: wordFlag: tested_only (core:scope: run wordFlag:"
      assert err =~ "core: coverage: wordZero: tested_only (core:scope: run wordZero:"
      assert err =~ "core: coverage: boundaryCross: tested_only (core:scope: run boundaryCross:"

      assert err =~
               "core: coverage: boundaryCaller: validated_conditional (depends on tested_only: boundaryCross)\n"

      assert err =~ "core: coverage: higherOrder: tested_only (core:scope: run higherOrder:"
      assert err =~ "core: coverage: greeting: tested_only (core:scope: run greeting:"

      # Audit via `muro check --certificate`
      {out_chk, err_chk, code_chk} =
        cli(["check", "--certificate", book_path, core_path, cert_path])

      assert code_chk == 0, "mixed book cert audit failed: #{err_chk}"
      assert out_chk =~ "(11 validated, 3 validated_conditional, 7 tested_only)"

      # Compile and execute the mixed module on BEAM!
      beam_mod = compile_and_load_core!(File.read!(core_path), "mixed")
      assert apply(beam_mod, :pureInc, [41]) == 42
      assert apply(beam_mod, :pureDouble, [10]) == 21
      assert apply(beam_mod, :condBranch, [10]) == 32
      assert apply(beam_mod, :condCaller, [10]) == 33
      assert apply(beam_mod, :boundaryCross, [10]) == 21
      assert apply(beam_mod, :boundaryCaller, [10]) == 22
      assert apply(beam_mod, :greeting, []) == "hello"
      assert apply(beam_mod, :higherOrder, [fn x -> x + 5 end, 7]) == 12
    end

    test "deterministic scope check classifies streams, bytes/slices, F32, and tensors as tested_only with core:scope reasons" do
      for {label, src, fn_name} <- [
            {"stream", File.read!("examples/nats.muro"), "natsFrom"},
            {"bytes/slice",
             """
             import "std:word.muro"
             def rawBytes : run Bytes := b"abc"
             def rawLen : run Slice → U64 := λ (s : Slice) → sliceLen s
             """, "rawBytes"},
            {"F32",
             """
             def halfFloat : run Π (+ x : F32) → F32 := λ (+ x : F32) → fadd x x
             """, "halfFloat"},
            {"tensor", File.read!("examples/nx_add.muro"), "addT"},
            {"indexed_data", File.read!("examples/vec.muro"), "vhead"}
          ] do
        assert {:ok, _parsed} = Muro.Parser.parse(src)
        # Check through Load when self-contained or directly via Load on temp file
        dir = tmp_dir()
        p = Path.join(dir, "scope_#{String.replace(label, "/", "_")}.muro")
        File.write!(p, src)
        assert {:ok, checked_book} = Load.file(p)
        analysis = Scope.analyze(checked_book)
        entry = Enum.find(analysis.coverage, &(&1.name == fn_name))
        assert entry != nil, "missing #{fn_name} in #{label}"
        assert entry.status == :tested_only
        assert entry.reason =~ "core:scope: run #{fn_name}:"
      end
    end

    test "existing backends produce unchanged output and refuse --validate" do
      {_out, err, code} =
        cli(["emit", "examples/half_ok.muro", "--backend", "elixir", "--validate"])

      assert code == 1
      assert err =~ "--validate is only valid with --backend core"

      assert {:ok, ex_src} = Muro.emit_file("examples/half_ok.muro", HalfOkCheck)
      assert ex_src =~ "defmodule HalfOkCheck do"
    end
  end

  # -- Review regression tests -------------------------------------------------

  describe "review regressions: uniqueness, exports, binders, collisions, nested match, and --module" do
    test "duplicate {name, arity} definitions, tampered exports, and tampered coverage headers fail closed across all verification paths" do
      dir = tmp_dir()
      book_path = Path.join(dir, "half_ok.muro")
      File.write!(book_path, File.read!("examples/half_ok.muro"))

      {_out, err, code} = cli(["emit", book_path, "--backend", "core", "--validate"])
      assert code == 0, err
      core_path = Path.join(dir, "half_ok.core")
      cert_path = core_path <> ".cert.muro"
      orig_core = File.read!(core_path)
      orig_cert = File.read!(cert_path)

      # 1. Duplicate {name, arity} in .core is rejected by Parser and verify_certificate
      dup_core =
        String.replace(
          orig_core,
          "\nend\n",
          "\n\n'half'/1 =\n  fun (_P0) ->\n    999\nend\n"
        )

      assert {:error, dup_msg} = Muro.Emit.Core.Parser.parse_string(dup_core)
      assert dup_msg =~ "duplicate Core Erlang function definition half/1"

      dup_sha = Muro.Hash.sha256(dup_core)

      dup_sha_cert =
        Regex.replace(
          ~r/-- target-sha256: [0-9a-f]{64}/,
          orig_cert,
          "-- target-sha256: #{dup_sha}"
        )

      File.write!(core_path, dup_core)
      File.write!(cert_path, dup_sha_cert)
      assert {:error, verify_dup_msg} = Muro.verify_certificate(book_path, core_path, cert_path)
      assert verify_dup_msg =~ "duplicate Core Erlang function definition half/1"

      # 2. Standalone `muro check <cert>` ALSO rejects duplicate {name, arity} in cert_ce
      spoofed_cert_ce =
        String.replace(
          orig_cert,
          "(cfs_cons (c_fun \"module_info\" 1",
          "(cfs_cons (c_fun \"half\" 1 (ce_int (ci_pos 999))) (cfs_cons (c_fun \"module_info\" 1",
          global: false
        )
        |> then(fn s ->
          # Close the extra cfs_cons paren right before the end of cert_ce
          String.replace(s, "cfs_nil)))))\n\ndef hint_", "cfs_nil))))))\n\ndef hint_",
            global: false
          )
        end)

      assert spoofed_cert_ce != orig_cert
      File.write!(core_path, orig_core)
      File.write!(cert_path, spoofed_cert_ce)
      {_out_sc, err_sc, code_sc} = cli(["check", cert_path])
      assert code_sc == 1
      assert err_sc =~ "valid_1_half"
      assert err_sc =~ "cannot convert wfalse"

      # 3. Stripped module export in .core (with matching target-sha256) is rejected
      stripped_core =
        String.replace(
          orig_core,
          "'half'/1, ",
          "",
          global: false
        )

      assert stripped_core != orig_core
      stripped_sha = Muro.Hash.sha256(stripped_core)

      stripped_cert =
        Regex.replace(
          ~r/-- target-sha256: [0-9a-f]{64}/,
          orig_cert,
          "-- target-sha256: #{stripped_sha}"
        )

      File.write!(core_path, stripped_core)
      File.write!(cert_path, stripped_cert)
      assert {:error, exp_msg} = Muro.verify_certificate(book_path, core_path, cert_path)
      assert exp_msg =~ "missing expected export half/1"

      # 4. Tampered `-- coverage:` header comment is rejected
      File.write!(core_path, orig_core)

      tampered_cov_cert =
        String.replace(
          orig_cert,
          "-- coverage: half: validated",
          "-- coverage: half: tested_only (fake)",
          global: false
        )

      assert tampered_cov_cert != orig_cert
      File.write!(cert_path, tampered_cov_cert)
      assert {:error, cov_msg} = Muro.verify_certificate(book_path, core_path, cert_path)
      assert cov_msg =~ "coverage header mismatch"

      stray_cov_cert = orig_cert <> "\n-- coverage: half: tested_only (fake)\n"
      File.write!(cert_path, stray_cov_cert)
      assert {:error, stray_msg} = Muro.verify_certificate(book_path, core_path, cert_path)
      assert stray_msg =~ "coverage comment outside header block"
    end

    test "Core Erlang parser enforces binder uniqueness and handles _ as a bindable shadowing variable" do
      for {label, bad_core, expected_err} <- [
            {"duplicate top-level fun_vars",
             "module 'm' ['f'/2] attributes [] 'f'/2 = fun (_X, _X) -> _X end",
             "duplicate binder variable"},
            {"duplicate top-level _ fun_vars",
             "module 'm' ['f'/2] attributes [] 'f'/2 = fun (_, _) -> 0 end",
             "duplicate binder variable"},
            {"duplicate nested fun_vars",
             "module 'm' ['f'/0] attributes [] 'f'/0 = fun () -> fun (_X, _X) -> _X end",
             "duplicate binder variable"},
            {"duplicate let_vars",
             "module 'm' ['f'/1] attributes [] 'f'/1 = fun (_X) -> let <_Y, _Y> = <_X, _X> in _Y end",
             "duplicate binder variable"},
            {"duplicate _ let_vars",
             "module 'm' ['f'/1] attributes [] 'f'/1 = fun (_X) -> let <_, _> = <_X, _X> in 0 end",
             "duplicate binder variable"},
            {"duplicate _ in pattern",
             "module 'm' ['f'/1] attributes [] 'f'/1 = fun (_X) -> case _X of <{_, _}> when 'true' -> 0 end end",
             "duplicate pattern variable"},
            {"duplicate export",
             "module 'm' ['f'/1, 'f'/1] attributes [] 'f'/1 = fun (_X) -> _X end",
             "duplicate Core Erlang export f/1"},
            {"undefined export",
             "module 'm' ['f'/1, 'ghost'/0] attributes [] 'f'/1 = fun (_X) -> _X end",
             "exported Core Erlang function ghost/0 is not defined"}
          ] do
        assert {:error, msg} = Muro.Emit.Core.Parser.parse_string(bad_core),
               "expected #{label} to fail"

        assert msg =~ expected_err, "#{label}: #{msg}"
      end

      # In Core Erlang, `_` is an ordinary variable that binds and shadows outer `_`.
      shadow_core = """
      module 'u_shadow' ['f'/2, 'module_info'/0, 'module_info'/1]
        attributes []

      'f'/2 =
        fun (_A, _B) ->
          let <_> = _A in
          case _B of
            <_> when 'true' ->
              _
          end

      'module_info'/0 =
        fun () ->
          call 'erlang':'get_module_info'('u_shadow')

      'module_info'/1 =
        fun (_P0) ->
          call 'erlang':'get_module_info'('u_shadow', _P0)
      end
      """

      assert {:ok, {:c_mod, "u_shadow", [{:c_fun, "f", 2, body} | _]}} =
               Muro.Emit.Core.Parser.parse_string(shadow_core)

      assert {:ce_let, {:ce_var, 1},
              {:ce_case, {:ce_var, 1}, [{:c_clause, [:cp_var], _, {:ce_var, 0}}]}} =
               body

      beam_mod = compile_and_load_core!(shadow_core, "u_shadow")
      assert apply(beam_mod, :f, [10, 20]) == 20
    end

    test "honest book with module_info, muro__module_info, and internal helper names emits without collisions" do
      dir = tmp_dir()
      book_path = Path.join(dir, "collide_ok.muro")

      File.write!(book_path, """
      import "std:word.muro"

      ν Stream (A : Type) : Type where
        uncons : Stream A → A × Stream A

      def module_info : run Nat → Nat :=
        λ (n : Nat) → suc n

      def muro__module_info : run Nat → Nat :=
        λ (n : Nat) → toNat (addi (toU32 n) (toU32 2))

      def muro__bfold : run Nat → Nat → Nat → Nat :=
        λ (a : Nat) → λ (b : Nat) → λ (c : Nat) → plus a (plus b c)

      def muro__stream_uncons : run Nat → Nat :=
        λ (n : Nat) → plus n 5

      def muro__step__step0 : run Nat → Nat :=
        λ (n : Nat) → plus n 7

      def sumBytes : run Slice → U64 :=
        λ (s : Slice) →
          sliceFold U64 (toU64 0) (λ (b : U8) → λ (_rest : Slice) → λ (acc : U64) → addi acc (asU64 b)) s

      def countFrom : run Π (n : Nat) → Stream Nat :=
        λ (n : Nat) →
          unfold n (λ (+ k : Nat) → (k, suc k))

      def headStream : run Nat → Nat :=
        λ (n : Nat) →
          let (h, _t) = uncons (countFrom n) in
          h
      """)

      {out, err, code} = cli(["emit", book_path, "--backend", "core", "--validate"])
      assert code == 0, "collide_ok emit failed: #{err}"
      core_path = Path.join(dir, "collide_ok.core")
      cert_path = core_path <> ".cert.muro"
      assert out == "#{core_path}\n#{cert_path}\n"
      assert err =~ "core: coverage: module_info: validated\n"
      assert err =~ "core: coverage: muro__module_info: tested_only"

      {_out_chk, err_chk, code_chk} =
        cli(["check", "--certificate", book_path, core_path, cert_path])

      assert code_chk == 0, "collide_ok cert audit failed: #{err_chk}"

      beam_mod = compile_and_load_core!(File.read!(core_path), "collide_ok")
      assert apply(beam_mod, :muro__module_info_2, [41]) == 42
      assert apply(beam_mod, :muro__module_info, [40]) == 42
      assert apply(beam_mod, :muro__bfold, [1, 2, 3]) == 6
      assert apply(beam_mod, :muro__stream_uncons, [10]) == 15
      assert apply(beam_mod, :muro__step__step0, [10]) == 17
      assert apply(beam_mod, :sumBytes, [<<10, 20, 12>>]) == 42
      assert apply(beam_mod, :headStream, [99]) == 99
    end

    test "nested match and letp over data, Atom, Opt, and polymorphic Box emit, validate, and agree on BEAM" do
      dir = tmp_dir()
      book_path = Path.join(dir, "nested_match.muro")

      File.write!(book_path, """
      data Color : Type where
        red : Color
        blue : Color

      data Box (A : Type) : Type where
        mkBox : A → Box A

      def pickColor : run Nat → Nat :=
        λ (n : Nat) →
          match (match n motive (λ _ → Color) | 0 => red | suc _ => blue) motive (λ _ → Nat)
            | red => 1
            | blue => 2

      def pickPair : run Nat → Nat :=
        λ (n : Nat) →
          let (c, _) =
            (match n motive (λ _ → Color × Nat)
              | 0 => (red, 0)
              | suc k => (blue, k)) in
          match c motive (λ _ → Nat)
            | red => 1
            | blue => 2

      def pickAtom : run Nat → Nat :=
        λ (n : Nat) →
          match (match n motive (λ _ → Atom) | 0 => :ok | suc _ => :err) motive (λ _ → Nat)
            | :ok => 1
            | :err => 0

      def pickOptColor : run Nat → Nat :=
        λ (n : Nat) →
          match (match n motive (λ _ → Opt Color) | 0 => wnone | suc _ => wsome red)
            motive (λ _ → Nat)
            | wsome c =>
              (match c motive (λ _ → Nat)
                | red => 7
                | blue => 8)
            | wnone => 9

      def pickBoxColor : run Nat → Nat :=
        λ (n : Nat) →
          match (match n motive (λ _ → Box Color) | 0 => mkBox red | suc _ => mkBox blue)
            motive (λ _ → Nat)
            | mkBox c =>
              (match c motive (λ _ → Nat)
                | red => 11
                | blue => 22)
      """)

      {_out, err, code} = cli(["emit", book_path, "--backend", "core", "--validate"])
      assert code == 0, "nested_match emit failed: #{err}"
      assert err =~ "core: coverage: pickColor: validated\n"
      assert err =~ "core: coverage: pickPair: validated\n"
      assert err =~ "core: coverage: pickAtom: validated\n"
      assert err =~ "core: coverage: pickOptColor: validated\n"
      assert err =~ "core: coverage: pickBoxColor: validated\n"

      core_path = Path.join(dir, "nested_match.core")
      cert_path = core_path <> ".cert.muro"

      {_out_chk, err_chk, code_chk} =
        cli(["check", "--certificate", book_path, core_path, cert_path])

      assert code_chk == 0, "nested_match cert audit failed: #{err_chk}"

      ctx = prepare_three_way(book_path, File.read!(core_path), "nested_match")

      for {fname, inputs, expected} <- [
            {"pickColor", [0, 1, 5], [1, 2, 2]},
            {"pickPair", [0, 1, 5], [1, 2, 2]},
            {"pickAtom", [0, 1, 5], [1, 0, 0]},
            {"pickOptColor", [0, 1, 5], [9, 7, 7]},
            {"pickBoxColor", [0, 1, 5], [11, 22, 22]}
          ] do
        for {n, exp} <- Enum.zip(inputs, expected) do
          assert assert_three_way_agrees(ctx, fname, [{:nat, n}]) == exp
        end
      end
    end

    test "Core Erlang module overrides reject every control character" do
      controls = Enum.concat(0..31, 127..159)

      for cp <- controls do
        name = "bad" <> <<cp::utf8>> <> "module"

        assert Core.check_module_name(name) ==
                 {:error, "Core Erlang module name cannot contain control characters"}
      end

      assert Core.check_module_name(:"bad\tmodule") ==
               {:error, "Core Erlang module name cannot contain control characters"}

      for name <- [
            "custom_module",
            "module with spaces",
            "m" <> <<0xF3::utf8>> <> "dulo",
            "~",
            <<0xA0::utf8>>
          ] do
        assert Core.check_module_name(name) == :ok
      end
    end

    test "--module CLI flag and :core manifest module overrides work and validate inputs" do
      dir = tmp_dir()
      book_path = Path.join(dir, "half_ok.muro")
      File.write!(book_path, File.read!("examples/half_ok.muro"))

      # 1. CLI --module refusals on invalid backend and empty module name
      {_out, err_be, code_be} =
        cli(["emit", book_path, "--backend", "elixir", "--module", "custom_mod"])

      assert code_be == 1
      assert err_be =~ "--module is only valid with --backend core"

      {_out, err_empty, code_empty} =
        cli(["emit", book_path, "--backend", "core", "--module", ""])

      assert code_empty == 1
      assert err_empty =~ "Core Erlang module name cannot be empty"

      # 2. CLI --module NAME with --validate
      {_out, err_ok, code_ok} =
        cli(["emit", book_path, "--backend", "core", "--module", "custom_cli_half", "--validate"])

      assert code_ok == 0, err_ok
      core_path = Path.join(dir, "half_ok.core")
      cert_path = core_path <> ".cert.muro"
      core_src = File.read!(core_path)
      assert core_src =~ "module 'custom_cli_half'"

      {_out_chk, err_chk, code_chk} =
        cli(["check", "--certificate", book_path, core_path, cert_path])

      assert code_chk == 0, err_chk
      assert {:ok, toks, _} = :core_scan.string(String.to_charlist(core_src))
      assert {:ok, cerl_mod} = :core_parse.parse(toks)

      assert {:ok, :custom_cli_half, _bin, []} =
               :compile.forms(cerl_mod, [:from_core, :binary, :return_errors, :return_warnings])

      beam_mod = compile_and_load_core!(core_src, "custom_cli_half")
      assert apply(beam_mod, :half, [14]) == 7

      # 3. muro.exs manifest with atom, alias atom, and string module overrides on kind: :core
      exs_dir = tmp_dir()
      File.mkdir_p!(Path.join(exs_dir, "books"))
      File.write!(Path.join(exs_dir, "books/half_ok.muro"), File.read!("examples/half_ok.muro"))
      vsn = Mix.Project.config()[:version]

      File.write!(Path.join(exs_dir, "muro.exs"), """
      [
        muro: #{inspect(vsn)},
        modules: [
          {"books/half_ok.muro", :atom_half_core, "gen/a.core", kind: :core, validate: true},
          {"books/half_ok.muro", Demo.AliasHalfCore, "gen/b.core", kind: :core},
          {"books/half_ok.muro", "str_half_core", "gen/c.core", kind: :core}
        ]
      ]
      """)

      assert {:ok, exs_manifest} = Muro.Manifest.load(exs_dir)
      assert {:ok, _lines} = Muro.Gen.generate(exs_manifest, exs_dir, vsn)
      assert :ok = Muro.Gen.check(exs_manifest, exs_dir, vsn)
      assert File.read!(Path.join(exs_dir, "gen/a.core")) =~ "module 'atom_half_core'"
      assert File.exists?(Path.join(exs_dir, "gen/a.core.cert.muro"))
      assert File.read!(Path.join(exs_dir, "gen/b.core")) =~ "module 'Elixir.Demo.AliasHalfCore'"
      assert File.read!(Path.join(exs_dir, "gen/c.core")) =~ "module 'str_half_core'"

      # Invalid empty string in muro.exs is rejected
      bad_exs_dir = tmp_dir()
      File.mkdir_p!(Path.join(bad_exs_dir, "books"))

      File.write!(
        Path.join(bad_exs_dir, "books/half_ok.muro"),
        File.read!("examples/half_ok.muro")
      )

      File.write!(Path.join(bad_exs_dir, "muro.exs"), """
      [
        muro: #{inspect(vsn)},
        modules: [
          {"books/half_ok.muro", "", "gen/bad.core", kind: :core}
        ]
      ]
      """)

      assert {:error, bad_exs_err} = Muro.Manifest.load(bad_exs_dir)
      assert Enum.join(List.wrap(bad_exs_err), "\n") =~ "Core Erlang module name cannot be empty"

      # 4. muro.toml manifest with module = "..." on kind = "core"
      toml_dir = tmp_dir()
      File.mkdir_p!(Path.join(toml_dir, "books"))
      File.write!(Path.join(toml_dir, "books/half_ok.muro"), File.read!("examples/half_ok.muro"))

      File.write!(Path.join(toml_dir, "muro.toml"), """
      muro = #{inspect(vsn)}
      backend = "core"

      [[modules]]
      book = "books/half_ok.muro"
      target = "gen/toml_half.core"
      module = "toml_custom_half"
      validate = true
      """)

      assert {:ok, toml_manifest} = Muro.Manifest.load(toml_dir)
      assert {:ok, _lines} = Muro.Gen.generate(toml_manifest, toml_dir, vsn)
      assert :ok = Muro.Gen.check(toml_manifest, toml_dir, vsn)
      assert File.read!(Path.join(toml_dir, "gen/toml_half.core")) =~ "module 'toml_custom_half'"
      assert File.exists?(Path.join(toml_dir, "gen/toml_half.core.cert.muro"))
    end
  end
end
