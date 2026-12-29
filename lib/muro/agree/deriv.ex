defmodule Muro.Agree.Deriv do
  @moduledoc false

  # Cross-check `Muro.Deriv` (and `Muro.Prefix.judge/2`) against the
  # compiled Agda reference (`Muro.Agree.Deriv` and `Muro.Agree.DerivRec`
  # in `agda/_build/agree/Main`).
  #
  # Finite protocols are cross-checked against `Muro.Deriv.δ*` (comparing
  # both acceptance and exact canonical residual protocols). Guarded
  # recursive protocols are cross-checked against `Muro.DerivRec.loadS`
  # and `Muro.DerivRec.δ*` (comparing ill-formedness, the entire compiled
  # slot table, acceptance, and the residual node index).

  alias Muro.{Check, Deriv, Parser}

  @piece_ty {:dat, "Piece", []}
  @empty_ty {:dat, "Empty", []}
  @maybe_nat_ty {:dat, "Maybe", [:nat]}
  @req_ty {:dat, "Req", []}
  @pair_ty {:pair, :nat, :bit}
  @rec_ty {:rec, [{"x", :nat}, {"y", :bit}]}
  @vec2_ty {:vec, :nat, {:lit, 2}}
  @vec1_ty {:vec, :nat, {:lit, 1}}
  @vecn_ty {:vec, :nat, {:var, "n"}}

  @doc false
  def standard_decls do
    %{
      "Piece" => %{
        np: 0,
        order: ["chunk", "req"],
        ctors: %{"chunk" => [], "req" => []}
      },
      "Empty" => %{
        np: 0,
        order: [],
        ctors: %{}
      },
      "Maybe" => %{
        np: 1,
        order: ["nothing", "just"],
        ctors: %{"nothing" => [], "just" => [{:par, 0}]}
      },
      "Req" => %{
        np: 0,
        order: ["req"],
        ctors: %{"req" => [{:bnat, 1}]}
      }
    }
  end

  @doc false
  def run(opts \\ []) when is_list(opts) do
    root = Keyword.get(opts, :root, File.cwd!())
    checker = expand_opt(root, opts, :checker, Path.join(root, "agda/_build/agree/Main"))

    if not File.regular?(checker) do
      {:error, "compile the checker with make agda-agree\n"}
    else
      decls = standard_decls()
      finite_cases = finite_cases()
      rec_cases = recursive_cases()
      surface_cases = surface_cases()

      with {:ok, finite_stats} <- check_finite(checker, finite_cases, decls),
           {:ok, rec_stats} <- check_recursive(checker, rec_cases, decls),
           {:ok, surface_stats} <- check_surface(checker, surface_cases, decls) do
        {:ok, format_report(finite_stats, rec_stats, surface_stats)}
      end
    end
  end

  defp expand_opt(root, opts, key, default) do
    Path.expand(Keyword.get(opts, key, default), root)
  end

  # ------------------------------------------------------------------------
  # Batch execution against the compiled Agda reference
  # ------------------------------------------------------------------------

  defp check_finite(checker, cases, decls) do
    lines =
      Enum.map(cases, fn {proto, moves} ->
        enc_finite_query(proto, moves, decls)
      end)

    expected =
      Enum.map(cases, fn {proto, moves} ->
        elixir_finite_answer(proto, moves, decls)
      end)

    case run_batch(checker, "--deriv", lines) do
      {:error, msg} ->
        {:error, msg}

      {:ok, actual} ->
        compare_batch("finite", cases, lines, expected, actual, decls, :finite)
    end
  end

  defp check_recursive(checker, cases, decls) do
    lines =
      Enum.map(cases, fn {sexp, moves} ->
        enc_rec_query(sexp, moves, decls)
      end)

    expected =
      Enum.map(cases, fn {sexp, moves} ->
        elixir_rec_answer(sexp, moves, decls)
      end)

    case run_batch(checker, "--deriv-rec", lines) do
      {:error, msg} ->
        {:error, msg}

      {:ok, actual} ->
        compare_batch("recursive", cases, lines, expected, actual, decls, :recursive)
    end
  end

  # Cross-check `Muro.Prefix.judge/2` on parsed `.muro` books against both
  # `Muro.Deriv` and the compiled Agda reference.
  defp check_surface(checker, cases, decls) do
    {fin_cases, rec_cases} = Enum.split_with(cases, fn c -> c.kind == :finite end)

    fin_lines = Enum.map(fin_cases, &enc_finite_query(&1.proto, &1.agda_moves, decls))
    rec_lines = Enum.map(rec_cases, &enc_rec_query(&1.proto, &1.agda_moves, decls))

    with {:ok, fin_agda} <- run_batch(checker, "--deriv", fin_lines),
         {:ok, rec_agda} <- run_batch(checker, "--deriv-rec", rec_lines) do
      all_pairs = Enum.zip(fin_cases, fin_agda) ++ Enum.zip(rec_cases, rec_agda)
      verify_surface_pairs(all_pairs)
    end
  end

  defp verify_surface_pairs(pairs) do
    results =
      Enum.map(pairs, fn {spec, agda_out} ->
        agda_ok? = String.starts_with?(agda_out, "ok ")
        agda_bad? = agda_out == "bad" or String.starts_with?(agda_out, "bad ")

        cond do
          agda_bad? ->
            {:bad, spec.label, "agda returned bad"}

          true ->
            case Parser.parse(spec.source) do
              {:ok, book} ->
                elixir_ok? = Check.check_sig(book) == :ok

                if elixir_ok? == agda_ok? do
                  if agda_ok?, do: :accept, else: :refuse
                else
                  {:mismatch, spec.label, elixir_ok?, agda_ok?, agda_out}
                end

              {:error, msg} ->
                {:bad, spec.label, "parse error: #{msg}"}
            end
        end
      end)

    mismatches = Enum.filter(results, &match?({:mismatch, _, _, _, _}, &1))
    bads = Enum.filter(results, &match?({:bad, _, _}, &1))

    if mismatches == [] and bads == [] do
      {:ok,
       %{
         total: length(results),
         accept: Enum.count(results, &(&1 == :accept)),
         refuse: Enum.count(results, &(&1 == :refuse))
       }}
    else
      details =
        Enum.map(mismatches, fn {:mismatch, label, e, a, out} ->
          "surface mismatch #{label}: elixir=#{e} agda=#{a} (#{out})"
        end) ++
          Enum.map(bads, fn {:bad, label, msg} ->
            "surface bad #{label}: #{msg}"
          end)

      {:error, Enum.join(details, "\n") <> "\n"}
    end
  end

  defp compare_batch(kind, cases, lines, expected, actual, decls, mode) do
    if length(actual) != length(expected) do
      {:error, "#{kind}: line count mismatch: sent #{length(expected)}, got #{length(actual)}\n"}
    else
      acc =
        Enum.zip([cases, lines, expected, actual])
        |> Enum.with_index(1)
        |> Enum.reduce(
          %{total: 0, ok: 0, none: 0, ill: 0, mismatches: [], bads: []},
          fn {{{proto, moves}, query, exp, act}, idx}, st ->
            st = %{st | total: st.total + 1}

            cond do
              act == "bad" or String.starts_with?(act, "bad ") ->
                %{st | bads: [{idx, query, act} | st.bads]}

              exp != act ->
                %{st | mismatches: [{idx, query, exp, act} | st.mismatches]}

              true ->
                case check_side_invariants(mode, proto, moves, exp, decls) do
                  :ok -> count_outcome(st, exp)
                  {:error, msg} -> %{st | mismatches: [{idx, query, exp, msg} | st.mismatches]}
                end
            end
          end
        )

      if acc.mismatches == [] and acc.bads == [] do
        {:ok, acc}
      else
        lines_out =
          acc.bads
          |> Enum.reverse()
          |> Enum.take(10)
          |> Enum.map(fn {idx, q, act} -> "#{kind} bad ##{idx}: #{act}\n  query: #{q}" end)

        mm_out =
          acc.mismatches
          |> Enum.reverse()
          |> Enum.take(10)
          |> Enum.map(fn {idx, q, exp, act} ->
            "#{kind} mismatch ##{idx}:\n  query:  #{q}\n  elixir: #{exp}\n  agda:   #{act}"
          end)

        {:error, Enum.join(lines_out ++ mm_out, "\n") <> "\n"}
      end
    end
  end

  defp check_side_invariants(:finite, proto, moves, exp, decls) do
    accepted? = Deriv.accept?(moves, proto, decls)
    exp_ok? = String.starts_with?(exp, "ok ")

    if accepted? == exp_ok? do
      :ok
    else
      {:error, "accept? invariant failed: accept?=#{accepted?}, delta_star=#{exp}"}
    end
  end

  defp check_side_invariants(:recursive, sexp, moves, exp, decls) do
    case Deriv.load_s(sexp) do
      :none ->
        if exp == "ill-formed", do: :ok, else: {:error, "expected ill-formed"}

      {:ok, {table, entry}} ->
        accepted? = Deriv.accept_rec?(table, moves, entry, decls)
        exp_ok? = String.starts_with?(exp, "ok ")

        cond do
          accepted? != exp_ok? ->
            {:error, "accept_rec? invariant failed: accept_rec?=#{accepted?}, output=#{exp}"}

          exp_ok? ->
            {:ok, j} = Deriv.delta_rec_star(table, moves, entry, decls)

            if j in Deriv.closure_rec(table) do
              :ok
            else
              {:error, "closure invariant failed: #{j} not in closure of length #{length(table)}"}
            end

          true ->
            :ok
        end
    end
  end

  defp count_outcome(st, "ill-formed"), do: %{st | ill: st.ill + 1}

  defp count_outcome(st, out) do
    if String.starts_with?(out, "ok ") do
      %{st | ok: st.ok + 1}
    else
      %{st | none: st.none + 1}
    end
  end

  defp run_batch(_checker, _flag, []), do: {:ok, []}

  defp run_batch(checker, flag, lines) do
    path = batch_path(flag)
    File.write!(path, Enum.join(lines, "\n") <> "\n")

    try do
      {out, status} = System.cmd(checker, [flag, path], stderr_to_stdout: true)

      if status != 0 do
        {:error, "agda checker #{flag} exited #{status}: #{String.trim(out)}\n"}
      else
        parsed =
          out
          |> String.split("\n")
          |> Enum.map(&String.trim_trailing(&1, "\r"))
          |> Enum.reject(&(&1 == ""))

        {:ok, parsed}
      end
    rescue
      e -> {:error, "agda checker #{flag} failed: #{Exception.message(e)}\n"}
    after
      File.rm(path)
    end
  end

  defp batch_path(flag) do
    tag = String.trim_leading(flag, "--")
    name = "muro-deriv-agree-#{tag}-#{System.pid()}-#{System.unique_integer([:positive])}.sexp"
    Path.join(System.tmp_dir!(), name)
  end

  defp format_report(fin, rec, surf) do
    [
      "deriv finite: #{fin.total} queries (#{fin.ok} ok, #{fin.none} none), 0 mismatch, 0 bad",
      "deriv recursive: #{rec.total} queries (#{rec.ok} ok, #{rec.none} none, #{rec.ill} ill-formed), 0 mismatch, 0 bad",
      "deriv surface: #{surf.total} books (#{surf.accept} accept, #{surf.refuse} refuse), 0 mismatch, 0 bad",
      "all #{fin.total + rec.total + surf.total} protocol derivative checks agree with Agda"
    ]
    |> Enum.join("\n")
    |> Kernel.<>("\n")
  end

  # ------------------------------------------------------------------------
  # Elixir reference formatting (matches Muro.Agree.Deriv / DerivRec)
  # ------------------------------------------------------------------------

  @doc false
  def elixir_finite_answer(proto, moves, decls \\ standard_decls()) do
    case Deriv.delta_star(moves, proto, decls) do
      {:ok, res} -> "ok " <> enc_proto(res, decls)
      :none -> "none"
    end
  end

  @doc false
  def elixir_rec_answer(sexp, moves, decls \\ standard_decls()) do
    case Deriv.load_s(sexp) do
      :none ->
        "ill-formed"

      {:ok, {table, entry}} ->
        t_str = enc_table(table, decls)

        case Deriv.delta_rec_star(table, moves, entry, decls) do
          {:ok, j} -> "ok #{j} #{t_str}"
          :none -> "none #{t_str}"
        end
    end
  end

  # ------------------------------------------------------------------------
  # Exhaustive finite protocol enumeration
  # ------------------------------------------------------------------------

  @doc false
  def finite_cases do
    # 1. Exhaustive enumeration of all core finite protocols (end, send, recv,
    #    choose, branch over nat and bit) up to size 4 (111 protocols).
    core_s4 = enum_core_finite(4, [:nat, :bit])
    core_s3 = enum_core_finite(3, [:nat, :bit])

    core_1step_moves = [
      {:say, :send, :nat, {:nat, 0}},
      {:say, :recv, :nat, {:nat, 1}},
      {:say, :send, :bit, :b0},
      {:say, :recv, :bit, :b1},
      {:say, :send, :unit, :tt},
      {:sel, :send, :b0},
      {:sel, :send, :b1},
      {:sel, :recv, :b0},
      {:sel, :recv, :b1}
    ]

    core_word_moves = [
      {:say, :send, :nat, {:nat, 0}},
      {:say, :recv, :bit, :b0},
      {:sel, :send, :b0},
      {:sel, :send, :b1},
      {:sel, :recv, :b1}
    ]

    core_single =
      for s <- core_s4, m <- [[]] ++ Enum.map(core_1step_moves, &[&1]) do
        {s, m}
      end

    # Multi-step words of length 2 and 3 over all size <= 3 core protocols,
    # exercising both legal multi-step paths and illegal continuations.
    core_words =
      for s <- core_s3,
          w <-
            for(m1 <- core_word_moves, m2 <- core_word_moves, do: [m1, m2]) ++
              for(
                m1 <- Enum.take(core_word_moves, 3),
                m2 <- Enum.take(core_word_moves, 3),
                m3 <- Enum.take(core_word_moves, 3),
                do: [m1, m2, m3]
              ) do
        {s, w}
      end

    # 2. Exhaustive coverage of all 12 Proto constructors (dsend, drecv,
    #    esend, erecv, isend, irecv, pcase, plus pair, rec, vec, dat).
    extended = extended_finite_cases()

    # 3. Duality cross-check on extended cases and all size <= 3 core protocols.
    dual_extended =
      for {s, ms} <- extended do
        {Deriv.dual(s), Enum.map(ms, &Deriv.flip/1)}
      end

    (core_single ++ core_words ++ extended ++ dual_extended)
    |> Enum.uniq()
  end

  @doc false
  def enum_core_finite(max_size, tys) when max_size >= 1 do
    by_size =
      Enum.reduce(1..max_size, %{}, fn sz, acc ->
        protos = build_core_finite(sz, tys, acc)
        Map.put(acc, sz, protos)
      end)

    Enum.flat_map(1..max_size, &Map.fetch!(by_size, &1))
  end

  defp build_core_finite(1, _tys, _acc), do: [:end]

  defp build_core_finite(sz, tys, acc) when sz > 1 do
    unary_conts = Map.fetch!(acc, sz - 1)

    unary =
      for ty <- tys, s <- unary_conts, tag <- [:send, :recv] do
        {tag, ty, s}
      end

    binary =
      if sz >= 3 do
        for left_sz <- 1..(sz - 2),
            right_sz = sz - 1 - left_sz,
            right_sz >= 1,
            l <- Map.fetch!(acc, left_sz),
            r <- Map.fetch!(acc, right_sz),
            tag <- [:choose, :branch] do
          {tag, l, r}
        end
      else
        []
      end

    unary ++ binary
  end

  defp extended_finite_cases do
    # Exhaustive 2-level combinations across dependent, evidence, indexed,
    # case, and composite payload constructors.
    pay_cases = payload_value_cases()
    dep_cases = dependent_and_evidence_cases()
    idx_cases = indexed_bit_cases()
    pcase_cases = pcase_resolution_cases()
    shadow_cases = lexical_shadowing_cases()

    pay_cases ++ dep_cases ++ idx_cases ++ pcase_cases ++ shadow_cases
  end

  defp payload_value_cases do
    # Good and bad values across every Ty constructor, including bounded
    # fields, polymorphic Maybe, Empty (unknown ctor), and ill-typed spine.
    typed_vals = [
      {:nat, {:nat, 0}},
      {:nat, {:nat, 2}},
      {:bit, :b0},
      {:bit, :b1},
      {:unit, :tt},
      {@pair_ty, {:tup, {:nat, 1}, :b0}},
      {@rec_ty, {:rec, [{"x", {:nat, 2}}, {"y", :b1}]}},
      {@vec2_ty, {:rep, {:nat, 0}}},
      {@vec1_ty, {:rep, {:nat, 1}}},
      {@piece_ty, {:con, "chunk", []}},
      {@piece_ty, {:con, "req", []}},
      {@piece_ty, {:con, "nope", []}},
      {@empty_ty, {:con, "nope", []}},
      {@maybe_nat_ty, {:con, "nothing", []}},
      {@maybe_nat_ty, {:con, "just", [{:typed, :nat, {:nat, 1}}]}},
      {@maybe_nat_ty, {:con, "just", [{:typed, :bit, :b0}]}},
      {@maybe_nat_ty, {:con, "just", []}},
      {@req_ty, {:con, "req", [{:typed, :nat, {:nat, 0}}]}},
      {@req_ty, {:con, "req", [{:typed, :nat, {:nat, 1}}]}},
      {@req_ty, {:con, "req", [{:typed, :nat, {:nat, 2}}]}},
      {@req_ty, {:con, "req", [{:typed, :bit, :b0}]}}
    ]

    all_tys = [
      :nat,
      :bit,
      :unit,
      @pair_ty,
      @rec_ty,
      @vec2_ty,
      @piece_ty,
      @empty_ty,
      @maybe_nat_ty,
      @req_ty
    ]

    for ty <- all_tys,
        tag <- [:send, :recv, :dsend, :drecv],
        {vty, v} <- typed_vals,
        dir <- [:send, :recv] do
      proto =
        case tag do
          :send -> {:send, ty, :end}
          :recv -> {:recv, ty, :end}
          :dsend -> {:dsend, "x", ty, :end}
          :drecv -> {:drecv, "x", ty, :end}
        end

      {proto, [{:say, dir, vty, v}]}
    end
  end

  defp dependent_and_evidence_cases do
    # Dependent Nat instantiating Vec length and evidence bounds, both
    # send/recv directions, legal and illegal bounds, and free bounds.
    sized_r = {:drecv, "n", :nat, {:send, @vecn_ty, :end}}
    sized_s = {:dsend, "n", :nat, {:recv, @vecn_ty, :end}}
    win_r = {:drecv, "n", :nat, {:esend, "d", {:var, "n"}, {:send, :unit, :end}}}
    win_s = {:dsend, "n", :nat, {:erecv, "d", {:var, "n"}, {:recv, :unit, :end}}}
    lit_es = {:esend, "d", {:lit, 1}, {:send, :bit, :end}}
    lit_er = {:erecv, "d", {:lit, 1}, {:recv, :bit, :end}}
    free_es = {:esend, "d", {:var, "n"}, :end}
    free_er = {:erecv, "d", {:var, "n"}, :end}

    # Evidence binder does NOT shadow outer dependent Nat binder of same name!
    # In Agda: `subProto ρ (esend y e S) = esend y (subN ρ e) (subProto ρ S)`.
    ev_no_shadow =
      {:drecv, "n", :nat, {:esend, "n", {:var, "n"}, {:esend, "d", {:var, "n"}, :end}}}

    # Dependent non-Nat does NOT instantiate Nat variables.
    dep_non_nat = {:drecv, "n", :bit, {:esend, "d", {:var, "n"}, :end}}

    [
      {sized_r, []},
      {sized_r, [{:say, :recv, :nat, {:nat, 2}}]},
      {sized_r, [{:say, :recv, :nat, {:nat, 2}}, {:say, :send, @vec2_ty, {:rep, {:nat, 0}}}]},
      {sized_r, [{:say, :recv, :nat, {:nat, 1}}, {:say, :send, @vec2_ty, {:rep, {:nat, 0}}}]},
      {sized_r, [{:say, :recv, :nat, {:nat, 2}}, {:say, :send, @vecn_ty, {:rep, {:nat, 0}}}]},
      {sized_s, [{:say, :send, :nat, {:nat, 1}}, {:say, :recv, @vec1_ty, {:rep, {:nat, 0}}}]},
      {sized_s, [{:say, :send, :nat, {:nat, 2}}, {:say, :recv, @vec1_ty, {:rep, {:nat, 0}}}]},
      {win_r, [{:say, :recv, :nat, {:nat, 2}}]},
      {win_r, [{:say, :recv, :nat, {:nat, 2}}, {:say, :send, :nat, {:nat, 0}}]},
      {win_r, [{:say, :recv, :nat, {:nat, 2}}, {:say, :send, :nat, {:nat, 2}}]},
      {win_r,
       [
         {:say, :recv, :nat, {:nat, 2}},
         {:say, :send, :nat, {:nat, 1}},
         {:say, :send, :unit, :tt}
       ]},
      {win_r, [{:say, :recv, :nat, {:nat, 1}}, {:say, :send, :nat, {:nat, 2}}]},
      {win_r, [{:say, :recv, :nat, {:nat, 1}}, {:say, :recv, :nat, {:nat, 0}}]},
      {win_r, [{:say, :recv, :nat, {:nat, 1}}, {:say, :send, :bit, :b0}]},
      {win_s, [{:say, :send, :nat, {:nat, 0}}, {:say, :recv, :nat, {:nat, 0}}]},
      {win_s, [{:say, :send, :nat, {:nat, 0}}, {:say, :recv, :nat, {:nat, 1}}]},
      {lit_es, []},
      {lit_es, [{:say, :send, :nat, {:nat, 0}}]},
      {lit_es, [{:say, :send, :nat, {:nat, 1}}, {:say, :send, :bit, :b0}]},
      {lit_es, [{:say, :send, :nat, {:nat, 2}}]},
      {lit_es, [{:say, :recv, :nat, {:nat, 0}}]},
      {lit_es, [{:say, :send, :bit, :b0}]},
      {lit_es, [{:sel, :send, :b0}]},
      {lit_er, [{:say, :recv, :nat, {:nat, 1}}, {:say, :recv, :bit, :b1}]},
      {lit_er, [{:say, :recv, :nat, {:nat, 2}}]},
      {free_es, []},
      {free_es, [{:say, :send, :nat, {:nat, 0}}]},
      {free_er, []},
      {free_er, [{:say, :recv, :nat, {:nat, 0}}]},
      {ev_no_shadow,
       [
         {:say, :recv, :nat, {:nat, 2}},
         {:say, :send, :nat, {:nat, 0}},
         {:say, :send, :nat, {:nat, 2}}
       ]},
      {ev_no_shadow,
       [
         {:say, :recv, :nat, {:nat, 1}},
         {:say, :send, :nat, {:nat, 0}},
         {:say, :send, :nat, {:nat, 2}}
       ]},
      {dep_non_nat, [{:say, :recv, :bit, :b0}]},
      {dep_non_nat, [{:say, :recv, :bit, :b0}, {:say, :send, :nat, {:nat, 0}}]}
    ]
  end

  defp indexed_bit_cases do
    is = {:isend, "b", {:recv, :unit, :end}, {:send, :nat, :end}}
    ir = {:irecv, "b", {:send, :unit, :end}, {:recv, :nat, :end}}

    moves = [
      [],
      [{:say, :send, :bit, :b0}],
      [{:say, :send, :bit, :b1}],
      [{:say, :recv, :bit, :b0}],
      [{:say, :recv, :bit, :b1}],
      [{:sel, :send, :b0}],
      [{:sel, :recv, :b0}],
      [{:say, :send, :nat, {:nat, 0}}],
      [{:say, :send, :bit, :b0}, {:say, :recv, :unit, :tt}],
      [{:say, :send, :bit, :b0}, {:say, :send, :nat, {:nat, 0}}],
      [{:say, :send, :bit, :b1}, {:say, :send, :nat, {:nat, 0}}],
      [{:say, :send, :bit, :b1}, {:say, :recv, :unit, :tt}],
      [{:say, :recv, :bit, :b0}, {:say, :send, :unit, :tt}],
      [{:say, :recv, :bit, :b1}, {:say, :recv, :nat, {:nat, 1}}]
    ]

    for p <- [is, ir], ms <- moves, do: {p, ms}
  end

  defp pcase_resolution_cases do
    # 1. Data payload with byVal (hit, miss arm, wrong name, empty arms)
    case_piece =
      {:drecv, "p", @piece_ty,
       {:case, {:name, "p"}, [{"chunk", :end}, {"req", {:send, :bit, :end}}]}}

    case_missing_arm =
      {:drecv, "p", @piece_ty, {:case, {:name, "p"}, [{"chunk", {:send, :unit, :end}}]}}

    case_wrong_name =
      {:drecv, "p", @piece_ty, {:case, {:name, "q"}, [{"chunk", :end}, {"req", :end}]}}

    case_empty_arms = {:drecv, "p", @piece_ty, {:case, {:name, "p"}, []}}

    # 2. Bit payload with byVal
    case_bit =
      {:dsend, "b", :bit, {:case, {:name, "b"}, [{"b0", {:send, :nat, :end}}, {"b1", :end}]}}

    # 3. Evidence-bounded Nat with byVal (hit, miss arm, wrong name)
    case_ev =
      {:erecv, "d", {:lit, 1}, {:case, {:name, "d"}, [{"0", :end}, {"1", {:send, :unit, :end}}]}}

    case_ev_miss =
      {:erecv, "d", {:lit, 2}, {:case, {:name, "d"}, [{"0", :end}, {"1", :end}]}}

    # 4. Dependent Nat followed by byVal (unbounded Nat: valCtor = nothing, rests!)
    case_unbounded_nat =
      {:drecv, "n", :nat, {:case, {:name, "n"}, [{"0", {:send, :unit, :end}}]}}

    # 5. Dependent Nat instantiating variables INSIDE pcase arms
    case_subst_arms =
      {:drecv, "n", :nat,
       {:drecv, "p", @piece_ty,
        {:case, {:name, "p"},
         [{"chunk", {:esend, "d", {:var, "n"}, :end}}, {"req", {:send, @vecn_ty, :end}}]}}}

    # 6. byRun and bySplit rest on step, allow [], refuse further moves
    case_run =
      {:drecv, "p", @piece_ty,
       {:case, {:run, "classify", "p", @piece_ty},
        [{"chunk", {:send, :bit, :end}}, {"req", :end}]}}

    case_split =
      {:drecv, "p", @piece_ty,
       {:case,
        {:split, "mix", [{:tag_nat, "d", 1}, {:tag_bit, "b"}, {:tag_dat, "p", ["chunk", "req"]}],
         @piece_ty}, [{"chunk", {:send, :bit, :end}}, {"req", :end}]}}

    # 7. Bare pcase at top level
    bare_case = {:case, {:name, "p"}, [{"chunk", :end}]}

    [
      {case_piece, []},
      {case_piece, [{:say, :recv, @piece_ty, {:con, "chunk", []}}]},
      {case_piece, [{:say, :recv, @piece_ty, {:con, "chunk", []}}, {:say, :send, :bit, :b0}]},
      {case_piece, [{:say, :recv, @piece_ty, {:con, "req", []}}]},
      {case_piece, [{:say, :recv, @piece_ty, {:con, "req", []}}, {:say, :send, :bit, :b1}]},
      {case_piece, [{:say, :recv, @piece_ty, {:con, "nope", []}}]},
      {case_missing_arm,
       [{:say, :recv, @piece_ty, {:con, "chunk", []}}, {:say, :send, :unit, :tt}]},
      {case_missing_arm, [{:say, :recv, @piece_ty, {:con, "req", []}}]},
      {case_missing_arm,
       [{:say, :recv, @piece_ty, {:con, "req", []}}, {:say, :send, :unit, :tt}]},
      {case_wrong_name, [{:say, :recv, @piece_ty, {:con, "chunk", []}}]},
      {case_wrong_name,
       [{:say, :recv, @piece_ty, {:con, "chunk", []}}, {:say, :send, :unit, :tt}]},
      {case_empty_arms, [{:say, :recv, @piece_ty, {:con, "chunk", []}}]},
      {case_empty_arms,
       [{:say, :recv, @piece_ty, {:con, "chunk", []}}, {:say, :send, :unit, :tt}]},
      {case_bit, [{:say, :send, :bit, :b0}, {:say, :send, :nat, {:nat, 0}}]},
      {case_bit, [{:say, :send, :bit, :b1}]},
      {case_bit, [{:say, :send, :bit, :b1}, {:say, :send, :nat, {:nat, 0}}]},
      {case_ev, [{:say, :recv, :nat, {:nat, 0}}]},
      {case_ev, [{:say, :recv, :nat, {:nat, 0}}, {:say, :send, :unit, :tt}]},
      {case_ev, [{:say, :recv, :nat, {:nat, 1}}]},
      {case_ev, [{:say, :recv, :nat, {:nat, 1}}, {:say, :send, :unit, :tt}]},
      {case_ev, [{:say, :recv, :nat, {:nat, 2}}]},
      {case_ev_miss, [{:say, :recv, :nat, {:nat, 2}}]},
      {case_ev_miss, [{:say, :recv, :nat, {:nat, 2}}, {:say, :send, :unit, :tt}]},
      {case_unbounded_nat, [{:say, :recv, :nat, {:nat, 0}}]},
      {case_unbounded_nat, [{:say, :recv, :nat, {:nat, 0}}, {:say, :send, :unit, :tt}]},
      {case_subst_arms,
       [
         {:say, :recv, :nat, {:nat, 2}},
         {:say, :recv, @piece_ty, {:con, "chunk", []}},
         {:say, :send, :nat, {:nat, 2}}
       ]},
      {case_subst_arms,
       [
         {:say, :recv, :nat, {:nat, 2}},
         {:say, :recv, @piece_ty, {:con, "req", []}},
         {:say, :send, @vec2_ty, {:rep, {:nat, 0}}}
       ]},
      {case_subst_arms,
       [
         {:say, :recv, :nat, {:nat, 1}},
         {:say, :recv, @piece_ty, {:con, "req", []}},
         {:say, :send, @vec2_ty, {:rep, {:nat, 0}}}
       ]},
      {case_run, [{:say, :recv, @piece_ty, {:con, "chunk", []}}]},
      {case_run, [{:say, :recv, @piece_ty, {:con, "chunk", []}}, {:say, :send, :bit, :b0}]},
      {case_split, [{:say, :recv, @piece_ty, {:con, "chunk", []}}]},
      {case_split, [{:say, :recv, @piece_ty, {:con, "chunk", []}}, {:say, :send, :bit, :b0}]},
      {bare_case, []},
      {bare_case, [{:say, :send, :bit, :b0}]},
      {bare_case, [{:sel, :send, :b0}]}
    ]
  end

  defp lexical_shadowing_cases do
    # Shadowing under drecv/dsend: outer n=2, inner n=1 (or inner bit n)
    sh_nat = {:drecv, "n", :nat, {:drecv, "n", :nat, {:esend, "d", {:var, "n"}, :end}}}
    sh_bit = {:drecv, "n", :nat, {:drecv, "n", :bit, {:esend, "d", {:var, "n"}, :end}}}
    sh_idx = {:drecv, "n", :nat, {:isend, "n", {:esend, "d", {:var, "n"}, :end}, :end}}

    # Outer n is STILL substituted into the inner binder's OWN payload type!
    sh_own_ty = {:drecv, "n", :nat, {:dsend, "n", @vecn_ty, {:send, @vecn_ty, :end}}}

    [
      {sh_nat, [{:say, :recv, :nat, {:nat, 2}}, {:say, :recv, :nat, {:nat, 1}}]},
      {sh_nat,
       [
         {:say, :recv, :nat, {:nat, 2}},
         {:say, :recv, :nat, {:nat, 1}},
         {:say, :send, :nat, {:nat, 1}}
       ]},
      {sh_nat,
       [
         {:say, :recv, :nat, {:nat, 2}},
         {:say, :recv, :nat, {:nat, 1}},
         {:say, :send, :nat, {:nat, 2}}
       ]},
      {sh_bit, [{:say, :recv, :nat, {:nat, 2}}, {:say, :recv, :bit, :b0}]},
      {sh_bit,
       [
         {:say, :recv, :nat, {:nat, 2}},
         {:say, :recv, :bit, :b0},
         {:say, :send, :nat, {:nat, 0}}
       ]},
      {sh_idx, [{:say, :recv, :nat, {:nat, 2}}, {:say, :send, :bit, :b0}]},
      {sh_idx,
       [
         {:say, :recv, :nat, {:nat, 2}},
         {:say, :send, :bit, :b0},
         {:say, :send, :nat, {:nat, 0}}
       ]},
      {sh_own_ty,
       [
         {:say, :recv, :nat, {:nat, 2}},
         {:say, :send, @vec2_ty, {:rep, {:nat, 0}}}
       ]},
      {sh_own_ty,
       [
         {:say, :recv, :nat, {:nat, 2}},
         {:say, :send, @vec2_ty, {:rep, {:nat, 0}}},
         {:say, :send, @vec2_ty, {:rep, {:nat, 0}}}
       ]}
    ]
  end

  # ------------------------------------------------------------------------
  # Exhaustive bounded recursive protocol enumeration (`Muro.DerivRec`)
  # ------------------------------------------------------------------------

  @doc false
  def recursive_cases do
    # 1. Exhaustive enumeration of SExp up to size 3 over
    #    {end, send nat, recv bit, choose, branch, svar X, svar Y, mu X, mu Y}
    #    (both well-formed and ill-formed: unguarded recs and free vars)
    #    plus size 4 rooted at mu "X" (1- and 2-variable guarded/unguarded loops).
    rec_s3 = enum_sexp(3)
    rec_s4_mu = enum_sexp_mu4()

    rec_moves = [
      {:say, :send, :nat, {:nat, 0}},
      {:say, :recv, :bit, :b0},
      {:say, :send, :bit, :b0},
      {:sel, :send, :b0},
      {:sel, :send, :b1},
      {:sel, :recv, :b0},
      {:sel, :recv, :b1}
    ]

    # Single-step legal & illegal moves on all size <= 3 SExps + empty word.
    enum_single =
      for s <- rec_s3, m <- [[]] ++ Enum.map(rec_moves, &[&1]) do
        {s, m}
      end

    # Empty word + 1- and 2-step moves on size-4 mu-rooted SExps.
    s4_words = [
      [],
      [{:say, :send, :nat, {:nat, 0}}],
      [{:say, :recv, :bit, :b0}],
      [{:sel, :send, :b0}],
      [{:sel, :send, :b1}],
      [{:sel, :recv, :b0}],
      [{:say, :send, :nat, {:nat, 0}}, {:say, :send, :nat, {:nat, 1}}],
      [{:say, :send, :nat, {:nat, 0}}, {:say, :recv, :bit, :b0}],
      [{:sel, :send, :b0}, {:say, :send, :nat, {:nat, 0}}],
      [{:sel, :send, :b1}, {:say, :recv, :bit, :b1}]
    ]

    enum_s4 =
      for s <- rec_s4_mu, w <- s4_words do
        {s, w}
      end

    # 2. Multi-round looping, binder shadowing, inert slots, and complex
    #    payloads under `Muro.DerivRec` (including all 6 worked protocols
    #    from `Muro.DerivAdeq`).
    worked = worked_recursive_cases()

    (enum_single ++ enum_s4 ++ worked)
    |> Enum.uniq()
  end

  @doc false
  def enum_sexp(max_size) when max_size >= 1 do
    by_size =
      Enum.reduce(1..max_size, %{}, fn sz, acc ->
        Map.put(acc, sz, build_sexp(sz, acc))
      end)

    Enum.flat_map(1..max_size, &Map.fetch!(by_size, &1))
  end

  defp build_sexp(1, _acc), do: [:end, {:svar, "X"}, {:svar, "Y"}]

  defp build_sexp(sz, acc) when sz > 1 do
    prev = Map.fetch!(acc, sz - 1)

    unary =
      Enum.flat_map(prev, fn s ->
        [
          {:send, :nat, s},
          {:recv, :bit, s},
          {:rec, "X", s},
          {:rec, "Y", s}
        ]
      end)

    binary =
      if sz >= 3 do
        for left_sz <- 1..(sz - 2),
            right_sz = sz - 1 - left_sz,
            right_sz >= 1,
            l <- Map.fetch!(acc, left_sz),
            r <- Map.fetch!(acc, right_sz),
            tag <- [:choose, :branch] do
          {tag, l, r}
        end
      else
        []
      end

    unary ++ binary
  end

  # Size-4 SExps of the form `mu "X" body` where body has size 3.
  defp enum_sexp_mu4 do
    by_size =
      Enum.reduce(1..3, %{}, fn sz, acc ->
        Map.put(acc, sz, build_sexp(sz, acc))
      end)

    for body <- Map.fetch!(by_size, 3) do
      {:rec, "X", body}
    end
  end

  defp worked_recursive_cases do
    loop_s = {:rec, "X", {:send, :nat, {:svar, "X"}}}
    end_s = {:rec, "X", {:send, :nat, {:recv, :bit, :end}}}
    ch_s = {:rec, "X", {:choose, {:send, :nat, {:svar, "X"}}, :end}}
    flat_s = {:rec, "X", {:rec, "Y", {:send, :nat, {:svar, "X"}}}}
    nest_s = {:rec, "X", {:send, :nat, {:rec, "Y", {:recv, :nat, {:svar, "X"}}}}}

    shadow_s =
      {:rec, "Z",
       {:rec, "Y",
        {:choose, {:recv, :bit, {:svar, "Y"}}, {:rec, "Y", {:send, :nat, {:svar, "Z"}}}}}}

    lex_s =
      {:rec, "Y",
       {:send, :nat,
        {:rec, "Z",
         {:choose, {:recv, :bit, {:svar, "Y"}}, {:rec, "Y", {:send, :bit, {:svar, "Z"}}}}}}}

    vacuous_mu = {:rec, "X", {:send, :nat, {:rec, "Y", {:svar, "X"}}}}
    bad_inner = {:rec, "X", {:send, :nat, {:rec, "X", {:svar, "X"}}}}

    # Inert slots under Muro.DerivRec
    inert_list = [
      {:dsend, "n", :nat, :end},
      {:drecv, "n", :nat, :end},
      {:esend, "d", {:lit, 1}, :end},
      {:erecv, "d", {:lit, 1}, :end},
      {:isend, "b", :end, :end},
      {:irecv, "b", :end, :end},
      {:case, {:name, "p"}, [{"chunk", :end}]},
      {:rec, "X", {:send, :nat, {:dsend, "n", :nat, {:svar, "X"}}}},
      {:rec, "X", {:case, {:name, "b"}, [{"b0", {:svar, "X"}}]}}
    ]

    # Complex payloads inside guarded rec
    rec_data = {:rec, "X", {:choose, {:send, @req_ty, {:svar, "X"}}, {:recv, @empty_ty, :end}}}

    m_sn0 = {:say, :send, :nat, {:nat, 0}}
    m_sn1 = {:say, :send, :nat, {:nat, 1}}
    m_rn0 = {:say, :recv, :nat, {:nat, 0}}
    m_sb0 = {:say, :send, :bit, :b0}
    m_rb0 = {:say, :recv, :bit, :b0}
    m_rb1 = {:say, :recv, :bit, :b1}
    m_c0 = {:sel, :send, :b0}
    m_c1 = {:sel, :send, :b1}

    base = [
      {loop_s, [m_sn0, m_sn1, m_sn0, m_sn1]},
      {loop_s, [m_sn0, m_rb0]},
      {end_s, [m_sn0, m_rb0]},
      {end_s, [m_sn0, m_rb0, m_sn0]},
      {ch_s, [m_c0, m_sn0, m_c0, m_sn1, m_c1]},
      {ch_s, [m_c0, m_sn0, m_c1, m_sn0]},
      {flat_s, [m_sn0, m_sn1, m_sn0]},
      {nest_s, [m_sn0, m_rn0, m_sn1, m_rn0, m_sn0]},
      {nest_s, [m_sn0, m_sn0]},
      {shadow_s, [m_c1, m_sn0, m_c0, m_rb0, m_c0, m_rb1]},
      {shadow_s, [m_c1, m_sn0, m_sn1]},
      {shadow_s, [m_c1, m_sn0, m_c0, m_rb0, m_sn1]},
      {lex_s, [m_sn0, m_c1, m_sb0, m_c0, m_rb0, m_sn1]},
      {lex_s, [m_sn0, m_c1, m_sb0, m_c0, m_rb0, m_sb0]},
      {vacuous_mu, [m_sn0, m_sn1, m_sn0]},
      {bad_inner, []},
      {bad_inner, [m_sn0]},
      {rec_data,
       [m_c0, {:say, :send, @req_ty, {:con, "req", [{:typed, :nat, {:nat, 1}}]}}, m_c0]},
      {rec_data, [m_c0, {:say, :send, @req_ty, {:con, "req", [{:typed, :nat, {:nat, 2}}]}}]},
      {rec_data, [m_c1, {:say, :recv, @empty_ty, {:con, "nope", []}}]}
    ]

    inert_cases =
      for s <- inert_list, ms <- [[], [m_sn0], [m_sn0, m_sn0]] do
        {s, ms}
      end

    # Also test dualS of the worked protocols
    dual_worked =
      for {s, ms} <- base do
        {Deriv.dual(s), Enum.map(ms, &Deriv.flip/1)}
      end

    base ++ inert_cases ++ dual_worked
  end

  # ------------------------------------------------------------------------
  # End-to-end surface Muro.Prefix.judge/2 cross-check cases
  # ------------------------------------------------------------------------

  defp surface_cases do
    piece_data = """
    data Piece : Type where
      chunk : Piece
      req : Piece
    """

    [
      %{
        label: "window-ok",
        kind: :finite,
        proto: {:drecv, "w", :nat, {:esend, "d", {:var, "w"}, :end}},
        agda_moves: [{:say, :recv, :nat, {:nat, 2}}, {:say, :send, :nat, {:nat, 1}}],
        source: """
        session s := recv (w : Nat) (send (d : Nat) {d ≤ w} end)
        prefix p : s :=
          recv 2
          send 1
        """
      },
      %{
        label: "window-over",
        kind: :finite,
        proto: {:drecv, "w", :nat, {:esend, "d", {:var, "w"}, :end}},
        agda_moves: [{:say, :recv, :nat, {:nat, 1}}, {:say, :send, :nat, {:nat, 2}}],
        source: """
        session s := recv (w : Nat) (send (d : Nat) {d ≤ w} end)
        prefix p : s :=
          recv 1
          send 2
        """
      },
      %{
        label: "sized-ok",
        kind: :finite,
        proto: {:drecv, "n", :nat, {:send, @vecn_ty, :end}},
        agda_moves: [
          {:say, :recv, :nat, {:nat, 2}},
          {:say, :send, @vec2_ty, {:rep, {:nat, 0}}}
        ],
        source: """
        session s := recv (n : Nat) (send (Vec Nat n) end)
        prefix p : s :=
          recv 2
          send (rep 2 0)
        """
      },
      %{
        label: "sized-bad-len",
        kind: :finite,
        proto: {:drecv, "n", :nat, {:send, @vecn_ty, :end}},
        agda_moves: [
          {:say, :recv, :nat, {:nat, 1}},
          {:say, :send, @vec2_ty, {:rep, {:nat, 0}}}
        ],
        source: """
        session s := recv (n : Nat) (send (Vec Nat n) end)
        prefix p : s :=
          recv 1
          send (rep 2 0)
        """
      },
      %{
        label: "case-piece-req",
        kind: :finite,
        proto:
          {:drecv, "p", @piece_ty,
           {:case, {:name, "p"}, [{"chunk", :end}, {"req", {:send, :bit, :end}}]}},
        agda_moves: [{:say, :recv, @piece_ty, {:con, "req", []}}, {:say, :send, :bit, :b1}],
        source:
          piece_data <>
            """
            session s := recv (p : Piece) (case p | chunk => end | req => send Bit end)
            prefix p : s :=
              recv req
              send b1
            """
      },
      %{
        label: "case-bit-b0",
        kind: :finite,
        proto:
          {:drecv, "b", :bit, {:case, {:name, "b"}, [{"b0", {:send, :nat, :end}}, {"b1", :end}]}},
        agda_moves: [{:say, :recv, :bit, :b0}, {:say, :send, :nat, {:nat, 0}}],
        source: """
        session s := recv (b : Bit) (case b | b0 => send Nat end | b1 => end)
        prefix p : s :=
          recv b0
          send 0
        """
      },
      %{
        label: "evcase-one",
        kind: :finite,
        proto:
          {:erecv, "d", {:lit, 1},
           {:case, {:name, "d"}, [{"0", :end}, {"1", {:send, :unit, :end}}]}},
        agda_moves: [{:say, :recv, :nat, {:nat, 1}}, {:say, :send, :unit, :tt}],
        source: """
        session s := recv (d : Nat) {d ≤ 1} (case d | 0 => end | 1 => send Unit end)
        prefix p : s :=
          recv 1
          send tt
        """
      },
      %{
        label: "idx-right",
        kind: :finite,
        proto: {:isend, "b", {:recv, :unit, :end}, {:send, :nat, :end}},
        agda_moves: [{:say, :send, :bit, :b1}, {:say, :send, :nat, {:nat, 0}}],
        source: """
        session s := send (b : Bit) on (recv Unit end) (send Nat end)
        prefix p : s :=
          send b1
          send 0
        """
      },
      %{
        label: "rec-shadow-ok",
        kind: :recursive,
        proto:
          {:rec, "Z",
           {:rec, "Y",
            {:choose, {:recv, :bit, {:svar, "Y"}}, {:rec, "Y", {:send, :nat, {:svar, "Z"}}}}}},
        agda_moves: [
          {:sel, :send, :b1},
          {:say, :send, :nat, {:nat, 0}},
          {:sel, :send, :b0},
          {:say, :recv, :bit, :b0},
          {:sel, :send, :b0},
          {:say, :recv, :bit, :b1}
        ],
        source: """
        session s := rec Z. rec Y. choose (recv Bit Y) (rec Y. send Nat Z)
        prefix p : s :=
          send pick b1
          send 0
          send pick b0
          recv b0
          send pick b0
          recv b1
        """
      },
      %{
        label: "rec-lex-ok",
        kind: :recursive,
        proto:
          {:rec, "Y",
           {:send, :nat,
            {:rec, "Z",
             {:choose, {:recv, :bit, {:svar, "Y"}}, {:rec, "Y", {:send, :bit, {:svar, "Z"}}}}}}},
        agda_moves: [
          {:say, :send, :nat, {:nat, 0}},
          {:sel, :send, :b1},
          {:say, :send, :bit, :b0},
          {:sel, :send, :b0},
          {:say, :recv, :bit, :b0},
          {:say, :send, :nat, {:nat, 1}}
        ],
        source: """
        session s := rec Y. send Nat (rec Z. choose (recv Bit Y) (rec Y. send Bit Z))
        prefix p : s :=
          send 0
          send pick b1
          send b0
          send pick b0
          recv b0
          send 1
        """
      },
      %{
        label: "rec-lex-bad",
        kind: :recursive,
        proto:
          {:rec, "Y",
           {:send, :nat,
            {:rec, "Z",
             {:choose, {:recv, :bit, {:svar, "Y"}}, {:rec, "Y", {:send, :bit, {:svar, "Z"}}}}}}},
        agda_moves: [
          {:say, :send, :nat, {:nat, 0}},
          {:sel, :send, :b1},
          {:say, :send, :bit, :b0},
          {:sel, :send, :b0},
          {:say, :recv, :bit, :b0},
          {:say, :send, :bit, :b0}
        ],
        source: """
        session s := rec Y. send Nat (rec Z. choose (recv Bit Y) (rec Y. send Bit Z))
        prefix p : s :=
          send 0
          send pick b1
          send b0
          send pick b0
          recv b0
          send b0
        """
      }
    ]
  end

  # ------------------------------------------------------------------------
  # Canonical S-expression encoding matching Muro.Agree.Deriv / DerivRec
  # ------------------------------------------------------------------------

  @doc false
  def enc_finite_query(proto, moves, decls \\ standard_decls()) do
    "(deriv #{enc_proto(proto, decls)} (#{Enum.map_join(moves, " ", &enc_move(&1, decls))}))"
  end

  @doc false
  def enc_rec_query(sexp, moves, decls \\ standard_decls()) do
    "(deriv-rec #{enc_proto(sexp, decls)} (#{Enum.map_join(moves, " ", &enc_move(&1, decls))}))"
  end

  @doc false
  def enc_proto(:end, _decls), do: "end"
  def enc_proto({:send, a, s}, decls), do: "(send #{enc_ty(a, decls)} #{enc_proto(s, decls)})"
  def enc_proto({:recv, a, s}, decls), do: "(recv #{enc_ty(a, decls)} #{enc_proto(s, decls)})"

  def enc_proto({:dsend, x, a, s}, decls) do
    "(dsend #{quote_str(x)} #{enc_ty(a, decls)} #{enc_proto(s, decls)})"
  end

  def enc_proto({:drecv, x, a, s}, decls) do
    "(drecv #{quote_str(x)} #{enc_ty(a, decls)} #{enc_proto(s, decls)})"
  end

  def enc_proto({:esend, x, e, s}, decls) do
    "(esend #{quote_str(x)} #{enc_nexp(e)} #{enc_proto(s, decls)})"
  end

  def enc_proto({:erecv, x, e, s}, decls) do
    "(erecv #{quote_str(x)} #{enc_nexp(e)} #{enc_proto(s, decls)})"
  end

  def enc_proto({:isend, x, s, t}, decls) do
    "(isend #{quote_str(x)} #{enc_proto(s, decls)} #{enc_proto(t, decls)})"
  end

  def enc_proto({:irecv, x, s, t}, decls) do
    "(irecv #{quote_str(x)} #{enc_proto(s, decls)} #{enc_proto(t, decls)})"
  end

  def enc_proto({:choose, s, t}, decls) do
    "(choose #{enc_proto(s, decls)} #{enc_proto(t, decls)})"
  end

  def enc_proto({:branch, s, t}, decls) do
    "(branch #{enc_proto(s, decls)} #{enc_proto(t, decls)})"
  end

  def enc_proto({:case, sc, arms}, decls) do
    inner = Enum.map_join(arms, " ", fn {c, p} -> "(#{quote_str(c)} #{enc_proto(p, decls)})" end)
    "(pcase #{enc_scrut(sc, decls)} (#{inner}))"
  end

  def enc_proto({:svar, x}, _decls), do: "(svar #{quote_str(x)})"
  def enc_proto({:rec, x, s}, decls), do: "(mu #{quote_str(x)} #{enc_proto(s, decls)})"

  @doc false
  def enc_table(table, decls \\ standard_decls()) do
    "(" <> Enum.map_join(table, " ", &enc_slot(&1, decls)) <> ")"
  end

  defp enc_slot(:s_end, _decls), do: "s-end"
  defp enc_slot({:s_send, a, j}, decls), do: "(s-send #{enc_ty(a, decls)} #{j})"
  defp enc_slot({:s_recv, a, j}, decls), do: "(s-recv #{enc_ty(a, decls)} #{j})"
  defp enc_slot({:s_choose, j, k}, _decls), do: "(s-choose #{j} #{k})"
  defp enc_slot({:s_branch, j, k}, _decls), do: "(s-branch #{j} #{k})"
  defp enc_slot(:s_inert, _decls), do: "s-inert"

  defp enc_move(move, decls) do
    case Deriv.normalize_move(move) do
      {:say, :send, a, v} -> "(say out #{enc_ty(a, decls)} #{enc_val(a, v, decls)})"
      {:say, :recv, a, v} -> "(say inn #{enc_ty(a, decls)} #{enc_val(a, v, decls)})"
      {:sel, :send, :b0} -> "(sel out b0)"
      {:sel, :send, :b1} -> "(sel out b1)"
      {:sel, :recv, :b0} -> "(sel inn b0)"
      {:sel, :recv, :b1} -> "(sel inn b1)"
    end
  end

  defp enc_nexp({:lit, n}), do: "(nlit #{n})"
  defp enc_nexp({:var, x}), do: "(nvar #{quote_str(x)})"

  defp enc_ty(:nat, _decls), do: "nat"
  defp enc_ty(:bit, _decls), do: "bit"
  defp enc_ty(:unit, _decls), do: "unit"
  defp enc_ty({:pair, a, b}, decls), do: "(pair #{enc_ty(a, decls)} #{enc_ty(b, decls)})"

  defp enc_ty({:rec, fields}, decls) do
    inner =
      Enum.map_join(fields, " ", fn {nm, a} -> "(field #{quote_str(nm)} #{enc_ty(a, decls)})" end)

    "(rec (#{inner}))"
  end

  defp enc_ty({:vec, a, e}, decls), do: "(vec #{enc_ty(a, decls)} #{enc_nexp(e)})"

  defp enc_ty({:dat, dname, as}, decls) do
    decl = Map.fetch!(decls, to_string(dname))
    args = Enum.map_join(as, " ", &enc_ty(&1, decls))
    "(dat #{enc_decl(to_string(dname), decl, decls)} (#{args}))"
  end

  defp enc_decl(name, %{np: np, order: order, ctors: ctors}, decls) do
    cs =
      Enum.map_join(order, " ", fn c ->
        fs = Enum.map_join(Map.fetch!(ctors, c), " ", &enc_fld(&1, decls))
        "(ctor #{quote_str(c)} (#{fs}))"
      end)

    "(decl #{quote_str(name)} #{np} (#{cs}))"
  end

  defp enc_fld(:nat, _decls), do: "fnat"
  defp enc_fld({:bnat, w}, _decls), do: "(fbound #{w})"
  defp enc_fld(:bit, _decls), do: "fbit"
  defp enc_fld(:unit, _decls), do: "funit"
  defp enc_fld({:pair, a, b}, decls), do: "(fpair #{enc_fld(a, decls)} #{enc_fld(b, decls)})"
  defp enc_fld({:par, i}, _decls), do: "(fpar #{i})"
  defp enc_fld({:self, fs}, decls), do: "(fself (#{Enum.map_join(fs, " ", &enc_fld(&1, decls))}))"

  defp enc_fld({:dat, ename, fs}, decls) do
    decl = Map.fetch!(decls, to_string(ename))

    "(fdat #{enc_decl(to_string(ename), decl, decls)} (#{Enum.map_join(fs, " ", &enc_fld(&1, decls))}))"
  end

  defp enc_val(:nat, {:nat, n}, _decls), do: Integer.to_string(n)
  defp enc_val(:bit, :b0, _decls), do: "b0"
  defp enc_val(:bit, :b1, _decls), do: "b1"
  defp enc_val(:unit, :tt, _decls), do: "tt"

  defp enc_val({:pair, a, b}, {:tup, va, vb}, decls) do
    "(tup #{enc_val(a, va, decls)} #{enc_val(b, vb, decls)})"
  end

  defp enc_val({:rec, fields}, {:rec, vals}, decls) do
    inner =
      Enum.zip(fields, vals)
      |> Enum.map_join(" ", fn {{_fn, fty}, {_vn, v}} -> enc_val(fty, v, decls) end)

    "(row (#{inner}))"
  end

  defp enc_val({:vec, a, _e}, {:rep, v}, decls), do: "(rep #{enc_val(a, v, decls)})"

  defp enc_val({:dat, _dname, _as}, {:con, c, args}, decls) do
    sp =
      Enum.map_join(args, " ", fn {:typed, b, v} ->
        "(arg #{enc_ty(b, decls)} #{enc_val(b, v, decls)})"
      end)

    "(con #{quote_str(c)} (#{sp}))"
  end

  defp enc_tag({:tag_nat, x, w}), do: "(tagNat #{quote_str(x)} #{w})"
  defp enc_tag({:tag_bit, x}), do: "(tagBit #{quote_str(x)})"

  defp enc_tag({:tag_dat, x, cs}) do
    "(tagDat #{quote_str(x)} (#{Enum.map_join(cs, " ", &quote_str/1)}))"
  end

  defp enc_scrut({:name, x}, _decls), do: "(byVal #{quote_str(x)})"

  defp enc_scrut({:run, f, x, ty}, decls) do
    "(byRun #{quote_str(f)} #{quote_str(x)} #{enc_ty(ty, decls)})"
  end

  defp enc_scrut({:split, f, tags, ty}, decls) do
    ts = Enum.map_join(tags, " ", &enc_tag/1)
    "(bySplit #{quote_str(f)} (#{ts}) #{enc_ty(ty, decls)})"
  end

  defp quote_str(s) do
    escaped =
      s
      |> to_string()
      |> String.replace("\\", "\\\\")
      |> String.replace("\"", "\\\"")

    "\"" <> escaped <> "\""
  end
end
