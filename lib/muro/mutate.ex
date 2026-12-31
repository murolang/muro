defmodule Muro.Mutate do
  @moduledoc """
  Mutation of `run` definitions and model/specification `evidence` definitions.

  `report/2` builds type-preserving mutants of each selected definition, in a
  fixed deterministic order, and classifies them with `Muro.Check`. A mutant
  the checker rejects is `discarded` (split into `type` and `termination`).
  One that converts with the original body is `equivalent`. One that makes a
  depending definition fail is `killed`. Running out of fuel is `out_of_fuel`,
  and exceeding the per-mutant wall-clock limit is `timeout`; neither counts as
  a kill or a survivor. Anything else is `surviving`.

  By default only `run` definitions are mutated. Pass `evidence: true`
  (`--evidence`) to mutate `evidence` definitions that act as computational
  models or specifications (excluding propositional theorems and proofs), and
  to report per-definition theorem survival and breakage.

  The manual page is `manual/mutate.md`.
  """

  alias Muro.{Ast, Check, Load, Prelude, Print}

  @default_max 100
  @default_max_run 200
  @default_timeout_ms 30_000
  @i64_half 9_223_372_036_854_775_808
  @i64_mod 18_446_744_073_709_551_616
  @i64_min -9_223_372_036_854_775_808
  @i64_max 9_223_372_036_854_775_807
  @operators [
    "swap_arms",
    "replace_ctor",
    "replace_var",
    "replace_call",
    "replace_rec_arm",
    "swap_args"
  ]
  @extended_operators [
    "swap_arms",
    "replace_ctor",
    "replace_var",
    "replace_call",
    "replace_rec_arm",
    "swap_args",
    "perturb_num",
    "redirect_target"
  ]
  @termination [
    "recursive call does not descend on a smaller argument",
    "unguarded recursive call",
    "recursive definition must be applied to its arguments",
    "unfold body must be a pair",
    "ν value calls its own block outside an unfold",
    "not strictly positive",
    "ν body is not a product",
    "bare ν is not a stream"
  ]

  @doc "Default of `--max-mutants-per-def`."
  def default_max_mutants, do: @default_max

  @doc "Default of `--max-mutants` when `--evidence` is enabled."
  def default_max_mutants_per_run, do: @default_max_run

  @doc "Default of `--timeout-ms` when `--evidence` is enabled."
  def default_timeout_ms, do: @default_timeout_ms

  @doc """
  Mutate `path`. Options:

    * `:only` - a name or a list of names. Without `:evidence`, only `run`
      definitions are accepted. With `:evidence`, `run` definitions and
      model/specification `evidence` definitions are accepted.
    * `:evidence` - boolean (default `false`). When `true`, mutates
      model/specification `evidence` definitions in the entry file (or the
      definitions named by `:only`), enables numeric perturbation and
      transition-target redirection, and reports per-definition theorem
      survival and breakage.
    * `:max_mutants_per_def` - cap per definition (default #{@default_max}).
    * `:max_mutants` - cap across the whole run (default #{@default_max_run}
      when `:evidence` is `true`, unlimited otherwise). Selection is
      deterministic and truncation is reported.
    * `:timeout_ms` - per-mutant wall-clock timeout in milliseconds (default
      #{@default_timeout_ms} when `:evidence` is `true`, unlimited otherwise).
    * `:max_survivors` - `nil` (default) does not limit survivors.
    * `:fuel` - the checker's fuel (default `Muro.Check.default_fuel/0`).
      The equivalence probe uses a quarter of it (at least 1, and less
      than `:fuel` when `:fuel` is greater than 1). The re-check uses
      `:fuel`.
    * `:concurrency` - how many mutants are classified at once.
    * `:on_mutant` - called with each classified mutant, in enumeration
      order. The default does nothing.
    * `:root` - passed to `Muro.Load.file/2`.

  `{:ok, report}` when the book checks and survivors are within the limit.
  `{:error, :book, message}` when the book does not check.
  `{:error, :only, message}` when a named definition is not eligible.
  `{:error, :survivors, report}` when survivors exceed `:max_survivors`.
  The report is the same shape either way.
  """
  def report(path, opts \\ []) when is_binary(path) and is_list(opts) do
    fuel = Keyword.get(opts, :fuel, Check.default_fuel())
    evidence? = Keyword.get(opts, :evidence, false)
    max_m = Keyword.get(opts, :max_mutants_per_def, @default_max)
    explicit_max_run = Keyword.get(opts, :max_mutants)

    max_run =
      if explicit_max_run != nil,
        do: explicit_max_run,
        else: if(evidence?, do: @default_max_run, else: nil)

    explicit_timeout = Keyword.get(opts, :timeout_ms)

    timeout_ms =
      if explicit_timeout != nil,
        do: explicit_timeout,
        else: if(evidence?, do: @default_timeout_ms, else: nil)

    max_s = Keyword.get(opts, :max_survivors)
    conc = Keyword.get(opts, :concurrency, System.schedulers_online())
    only = opts |> Keyword.get_values(:only) |> List.flatten()
    extended? = evidence? or explicit_max_run != nil or explicit_timeout != nil

    with {:ok, user} <- load(path, fuel, opts),
         check = Prelude.for_check(user),
         {:ok, db} <- to_db_book(check),
         ctx = build_ctx(path, check, db, fuel),
         :ok <- check_only(user, only, evidence?, ctx) do
      targets = target_defs(user, only, evidence?, ctx)

      {buckets, defs} =
        Enum.map_reduce(targets, [], fn d, infos ->
          {cands, total_cands, info} =
            mutants_of(d, check, db, fuel, max_m, evidence?, extended?, ctx)

          {[{d.name, cands, total_cands}], infos ++ [info]}
        end)

      buckets = List.flatten(buckets)
      {selected, truncation} = select_mutants(buckets, max_m, max_run, evidence?)
      materialized = materialize_mutants(selected, ctx.scope)

      on_mutant = Keyword.get(opts, :on_mutant, fn _ -> :ok end)
      judged = judge_all(materialized, db, fuel, conc, timeout_ms, on_mutant)

      report =
        pack(path, judged, defs, truncation, %{
          evidence: evidence?,
          extended: extended?
        })

      if is_integer(max_s) and report.summary.surviving > max_s do
        {:error, :survivors, report}
      else
        {:ok, report}
      end
    end
  end

  @doc "The text report. A trailing newline closes the last line."
  def render(report) do
    evidence? = Map.get(report, :evidence, false)
    extended? = Map.get(report, :extended, false)
    trunc = Map.get(report, :truncation, %{truncated: false})
    has_timeout? = Map.has_key?(report.summary, :timeout)

    head =
      [
        "Muro v#{report.version}",
        report.book
      ] ++
        if(extended?, do: truncation_lines(trunc), else: []) ++
        Enum.flat_map(report.defs, fn d ->
          def_header_lines(d, report, evidence?)
        end)

    {type_n, term_n} = discard_split(report.mutants)

    counts =
      [
        "killed: #{report.summary.killed}",
        "surviving: #{report.summary.surviving}",
        "equivalent: #{report.summary.equivalent}",
        "out_of_fuel: #{report.summary.out_of_fuel}"
      ] ++
        if(has_timeout?, do: ["timeout: #{report.summary.timeout}"], else: []) ++
        [
          "discarded: #{report.summary.discarded} (type #{type_n}, termination #{term_n})"
        ]

    ops_to_show = operators_for_report(report.mutants, evidence?)

    ops =
      Enum.map(ops_to_show, fn op ->
        {t, r} = discard_split(Enum.filter(report.mutants, &(&1.operator == op)))
        "#{op}: discarded type #{t}, termination #{r}"
      end)

    lines = head ++ counts ++ ops ++ Enum.flat_map(report.mutants, &mutant_lines/1)
    Enum.join(lines, "\n") <> "\n"
  end

  @doc "The JSON report, keys in the documented order, ending with a newline."
  def render_json(report) do
    if Map.get(report, :extended, false) do
      render_extended_json(report)
    else
      json_object([
        {"book", {:str, report.book}},
        {"version", {:str, report.version}},
        {"summary",
         {:obj,
          [
            {"killed", {:int, report.summary.killed}},
            {"surviving", {:int, report.summary.surviving}},
            {"equivalent", {:int, report.summary.equivalent}},
            {"out_of_fuel", {:int, report.summary.out_of_fuel}},
            {"discarded", {:int, report.summary.discarded}}
          ]}},
        {"mutants", {:arr, Enum.map(report.mutants, &mutant_json(&1, false))}}
      ]) <> "\n"
    end
  end

  defp render_extended_json(report) do
    trunc = Map.get(report, :truncation, %{})
    theorems_by_def = Map.new(Map.get(report, :theorems, []), &{&1.def, &1})

    summary_fields =
      [
        {"killed", {:int, report.summary.killed}},
        {"surviving", {:int, report.summary.surviving}},
        {"equivalent", {:int, report.summary.equivalent}},
        {"out_of_fuel", {:int, report.summary.out_of_fuel}}
      ] ++
        if(Map.has_key?(report.summary, :timeout),
          do: [{"timeout", {:int, report.summary.timeout}}],
          else: []
        ) ++
        [{"discarded", {:int, report.summary.discarded}}]

    trunc_fields = [
      {"truncated", {:bool, Map.get(trunc, :truncated, false)}},
      {"total_candidates", {:int, Map.get(trunc, :total_candidates, length(report.mutants))}},
      {"selected_candidates",
       {:int, Map.get(trunc, :selected_candidates, length(report.mutants))}},
      {"max_mutants", maybe_int_json(Map.get(trunc, :max_mutants))},
      {"max_mutants_per_def", {:int, Map.get(trunc, :max_mutants_per_def, @default_max)}}
    ]

    defs_json =
      Enum.map(report.defs, fn d ->
        t = Map.get(theorems_by_def, d.name, %{})
        by_def = Enum.find(Map.get(trunc, :by_def, []), &(&1.def == d.name)) || %{}

        {:obj,
         [
           {"name", {:str, d.name}},
           {"mode", {:str, Atom.to_string(Map.get(t, :mode, :run))}},
           {"rechecked", {:int, d.rechecked}},
           {"evidence", {:int, d.evidence}},
           {"theorems_rechecked", {:int, Map.get(t, :theorems_rechecked, 0)}},
           {"truncated", {:bool, Map.get(by_def, :truncated, false)}},
           {"total_candidates", {:int, Map.get(by_def, :total, 0)}},
           {"selected_candidates", {:int, Map.get(by_def, :selected, 0)}},
           {"broken_directly",
            {:arr,
             Enum.map(Map.get(t, :broken_directly, []), fn b ->
               {:obj,
                [
                  {"name", {:str, b.name}},
                  {"location", {:str, b.location}},
                  {"kills", {:int, b.kills}}
                ]}
             end)}},
           {"broken_via",
            {:arr,
             Enum.map(Map.get(t, :broken_via, []), fn b ->
               {:obj,
                [
                  {"name", {:str, b.name}},
                  {"location", {:str, b.location}},
                  {"via", {:arr, Enum.map(b.via, &{:str, &1})}},
                  {"kills", {:int, b.kills}}
                ]}
             end)}},
           {"surviving_theorems",
            {:arr,
             Enum.map(Map.get(t, :surviving_theorems, []), fn s ->
               {:obj, [{"name", {:str, s.name}}, {"location", {:str, s.location}}]}
             end)}},
           {"uncertain_theorems",
            {:arr,
             Enum.map(Map.get(t, :uncertain_theorems, []), fn u ->
               {:obj, [{"name", {:str, u.name}}, {"location", {:str, u.location}}]}
             end)}},
           {"untested_theorems",
            {:arr,
             Enum.map(Map.get(t, :untested_theorems, []), fn u ->
               {:obj, [{"name", {:str, u.name}}, {"location", {:str, u.location}}]}
             end)}}
         ]}
      end)

    json_object([
      {"book", {:str, report.book}},
      {"version", {:str, report.version}},
      {"summary", {:obj, summary_fields}},
      {"truncation", {:obj, trunc_fields}},
      {"defs", {:arr, defs_json}},
      {"mutants", {:arr, Enum.map(report.mutants, &mutant_json(&1, true))}}
    ]) <> "\n"
  end

  defp truncation_lines(%{truncated: true} = trunc) do
    caps =
      []
      |> add_if(
        is_integer(trunc.max_mutants),
        "--max-mutants #{trunc.max_mutants}"
      )
      |> add_if(true, "--max-mutants-per-def #{trunc.max_mutants_per_def}")

    [
      "truncated: selected #{trunc.selected_candidates} of #{trunc.total_candidates} candidates (cap: #{Enum.join(caps, ", ")}; deterministic selection)"
    ]
  end

  defp truncation_lines(_), do: []

  defp def_header_lines(d, _report, false) do
    ["#{d.name}: re-checked #{d.rechecked} of #{d.evidence} evidence definitions"]
  end

  defp def_header_lines(d, report, true) do
    t = Enum.find(Map.get(report, :theorems, []), &(&1.def == d.name))
    trunc_info = Enum.find(get_in(report, [:truncation, :by_def]) || [], &(&1.def == d.name))

    if is_nil(t) do
      ["#{d.name}: re-checked #{d.rechecked} of #{d.evidence} evidence definitions"]
    else
      mode_s = Atom.to_string(t.mode)

      sel_s =
        if trunc_info && trunc_info.truncated do
          "#{trunc_info.selected} selected of #{trunc_info.total} (truncated)"
        else
          "#{t.total_mutants} selected of #{t.total_mutants}"
        end

      direct_s =
        case t.broken_directly do
          [] ->
            "none"

          xs ->
            Enum.map_join(xs, ", ", fn b -> "#{b.name} (#{b.kills}/#{t.valid_mutants})" end)
        end

      via_s =
        case t.broken_via do
          [] ->
            "none"

          xs ->
            Enum.map_join(xs, ", ", fn b ->
              "#{b.name} (via #{Enum.join(b.via, ", ")}, #{b.kills}/#{t.valid_mutants})"
            end)
        end

      surv_s =
        case t.surviving_theorems do
          [] -> "none"
          xs -> Enum.map_join(xs, ", ", & &1.name)
        end

      lines = [
        "#{d.name} (#{mode_s}): re-checked #{d.rechecked} of #{d.evidence} evidence definitions (#{t.theorems_rechecked} theorems)",
        "  mutants: #{sel_s}, valid #{t.valid_mutants} (killed #{t.killed_mutants}, surviving #{t.surviving_mutants}), equivalent #{t.equivalent_mutants}, invalid #{t.invalid_mutants} (type #{t.invalid_type}, termination #{t.invalid_termination}), out_of_fuel #{t.out_of_fuel_mutants}, timeout #{t.timeout_mutants}",
        "  theorems broken directly (#{length(t.broken_directly)}): #{direct_s}",
        "  theorems broken transitively (#{length(t.broken_via)}): #{via_s}",
        "  theorems still checking (#{length(t.surviving_theorems)}#{if t.surviving_theorems != [], do: ", potential vacuity", else: ""}): #{surv_s}"
      ]

      lines =
        if t.uncertain_theorems != [] do
          unc_s = Enum.map_join(t.uncertain_theorems, ", ", & &1.name)
          lines ++ ["  theorems uncertain (#{length(t.uncertain_theorems)}): #{unc_s}"]
        else
          lines
        end

      if t.untested_theorems != [] do
        unt_s = Enum.map_join(t.untested_theorems, ", ", & &1.name)
        lines ++ ["  theorems untested (#{length(t.untested_theorems)}): #{unt_s}"]
      else
        lines
      end
    end
  end

  defp operators_for_report(_mutants, true), do: @extended_operators
  defp operators_for_report(_mutants, false), do: @operators

  # -- book -------------------------------------------------------------------

  defp load(path, fuel, opts) do
    load_opts = [fuel: fuel, root: Keyword.get(opts, :root)]

    case Load.file(path, load_opts) do
      {:ok, book} -> {:ok, book}
      {:error, msg} -> {:error, :book, msg}
    end
  end

  defp to_db_book(check) do
    case Ast.book_to_db(check) do
      {:ok, db} -> {:ok, db}
      {:error, msg} -> {:error, :book, msg}
    end
  end

  defp build_ctx(path, check, db, fuel) do
    entry_file = Path.expand(path)
    mentions = Enum.map(db, &collect_defs/1)
    names = Enum.map(db, &Map.get(&1, :name))
    data_map = for d <- db, Map.get(d, :kind) == :data, into: %{}, do: {d.name, d}
    data_names = MapSet.new(Map.keys(data_map))

    spec_aliases =
      for d <- check,
          Map.get(d, :mode) == :spec,
          Map.get(d, :kind, :def) == :def,
          spec_type_def?(d.type),
          not match_body?(d.body),
          into: %{} do
        {d.name, d.body}
      end

    type_fuel = min(fuel, 200)
    prop_datas = compute_prop_datas(db, data_map, type_fuel)
    value_datas = MapSet.difference(data_names, prop_datas)

    model_ev_names =
      for d <- db,
          evidence_def?(d),
          value_type?(
            peel_db_pi(d.type, db, type_fuel),
            db,
            value_datas,
            prop_datas,
            data_map,
            type_fuel
          ),
          into: MapSet.new() do
        d.name
      end

    ev_indexes = evidence_indexes(db)
    scope = Ast.book_scope(check)

    %{
      entry_file: entry_file,
      mentions: mentions,
      names: names,
      data_names: data_names,
      value_datas: value_datas,
      prop_datas: prop_datas,
      spec_aliases: spec_aliases,
      model_ev_names: model_ev_names,
      ev_indexes: ev_indexes,
      scope: scope
    }
  end

  defp spec_type_def?(:typ), do: true
  defp spec_type_def?({:pi, _, _, _, b}), do: spec_type_def?(b)
  defp spec_type_def?(_), do: false

  defp match_body?({:lam, _, _, _, b}), do: match_body?(b)
  defp match_body?(t), do: match_form?(t)

  defp compute_prop_datas(db, data_map, fuel) do
    datas = Enum.filter(db, &(Map.get(&1, :kind) == :data))
    close_prop_datas(datas, db, MapSet.new(), data_map, fuel)
  end

  defp close_prop_datas(datas, db, prop_datas, data_map, fuel) do
    next =
      Enum.reduce(datas, prop_datas, fn d, acc ->
        if d.name in acc do
          acc
        else
          if data_is_prop?(d, db, acc, data_map, fuel) do
            MapSet.put(acc, d.name)
          else
            acc
          end
        end
      end)

    if MapSet.size(next) > MapSet.size(prop_datas) do
      close_prop_datas(datas, db, next, data_map, fuel)
    else
      next
    end
  end

  defp data_is_prop?(%{ctors: []}, _db, _prop_datas, _data_map, _fuel), do: true

  defp data_is_prop?(d, db, prop_datas, data_map, fuel) do
    data_carries_prop?(d, db, prop_datas, data_map, fuel) or
      indexed_predicate_data?(d, db, prop_datas, data_map, fuel)
  end

  defp data_carries_prop?(%{params: params, ctors: ctors}, db, prop_datas, data_map, fuel) do
    num_params = length(params)

    Enum.any?(ctors, fn c ->
      {fields, _ret} = peel_ctor_fields(c.type, num_params)
      Enum.any?(fields, &prop_type?(&1, db, prop_datas, data_map, fuel))
    end)
  end

  defp data_carries_prop?(_, _, _, _, _), do: false

  defp indexed_predicate_data?(%{indices: []}, _db, _prop_datas, _data_map, _fuel), do: false

  defp indexed_predicate_data?(
         %{name: dname, params: params, ctors: ctors},
         db,
         prop_datas,
         data_map,
         fuel
       ) do
    num_params = length(params)

    no_payload? =
      Enum.all?(ctors, fn c ->
        {fields, ret} = peel_ctor_fields(c.type, num_params)
        {head, ret_args} = db_spine(ret)
        index_args = if head == {:def, dname}, do: Enum.drop(ret_args, num_params), else: []
        index_vars = MapSet.new(free_db_vars_order(index_args))
        m = length(fields)

        fields
        |> Enum.with_index()
        |> Enum.all?(fn {dom, k} ->
          var_in_ret = m - 1 - k

          var_in_ret in index_vars or
            recursive_ctor_field?(dom, dname, db, fuel) or
            prop_type?(dom, db, prop_datas, data_map, fuel)
        end)
      end)

    no_payload? and not fin_like_data?(dname, num_params, ctors, db, fuel)
  end

  defp indexed_predicate_data?(_, _, _, _, _), do: false

  # Finite ordinals such as Fin (fzero : Fin (suc n), fsuc : Fin n -> Fin (suc n))
  # have multiple constructors targeting the exact same parametric index pattern
  # with both base and recursive cases, giving n distinct value inhabitants.
  defp fin_like_data?(_dname, _num_params, ctors, _db, _fuel) when length(ctors) < 2, do: false

  defp fin_like_data?(dname, num_params, ctors, db, fuel) do
    shapes =
      Enum.map(ctors, fn c ->
        {fields, ret} = peel_ctor_fields(c.type, num_params)
        {head, ret_args} = db_spine(ret)
        index_args = if head == {:def, dname}, do: Enum.drop(ret_args, num_params), else: []
        free = free_db_vars_order(index_args)
        norm = canonicalize_db_terms(index_args, free)
        has_rec? = Enum.any?(fields, &recursive_ctor_field?(&1, dname, db, fuel))
        {norm, free != [], has_rec?}
      end)

    [{first_norm, first_has_vars?, _} | _] = shapes

    first_has_vars? and
      Enum.all?(shapes, fn {norm, _, _} -> norm == first_norm end) and
      Enum.any?(shapes, fn {_, _, has_rec?} -> not has_rec? end) and
      Enum.any?(shapes, fn {_, _, has_rec?} -> has_rec? end)
  end

  defp canonicalize_db_terms(terms, free_order) do
    mapping = free_order |> Enum.with_index() |> Map.new()
    rho = fn i -> Map.get(mapping, i, i) end
    Enum.map(terms, &Muro.Subst.ren(rho, &1))
  end

  defp free_db_vars_order(terms) do
    key = {__MODULE__, :free_vars, make_ref()}
    Process.put(key, [])

    try do
      Enum.each(terms, fn t ->
        Muro.Subst.ren(
          fn i ->
            seen = Process.get(key)
            if i not in seen, do: Process.put(key, [i | seen])
            i
          end,
          t
        )
      end)

      key |> Process.get() |> Enum.reverse()
    after
      Process.delete(key)
    end
  end

  defp recursive_ctor_field?(dom, dname, db, fuel) do
    cod = peel_db_pi(dom, db, fuel)

    case Check.reduce(db, cod, fuel) do
      {:ok, r} -> elem(db_spine(r), 0) == {:def, dname}
      _ -> elem(db_spine(cod), 0) == {:def, dname}
    end
  end

  defp peel_ctor_fields(ty, 0), do: peel_db_pi_doms(ty)
  defp peel_ctor_fields({:pi, _, _, _, b}, n) when n > 0, do: peel_ctor_fields(b, n - 1)
  defp peel_ctor_fields(ty, _n), do: peel_db_pi_doms(ty)

  defp peel_db_pi_doms(t), do: peel_db_pi_doms(t, [])
  defp peel_db_pi_doms({:pi, _, a, _, b}, acc), do: peel_db_pi_doms(b, acc ++ [a])
  defp peel_db_pi_doms(t, acc), do: {acc, t}

  defp peel_db_pi({:pi, _, _, _, b}, db, fuel), do: peel_db_pi(b, db, fuel)

  defp peel_db_pi(t, db, fuel) do
    case t do
      {:stream, _} ->
        t

      {:nu, {:prod, _, {:var, 0}}} ->
        t

      {:prod, _, _} ->
        t

      _ ->
        case Check.reduce(db, t, fuel) do
          {:ok, {:pi, _, _, _, b}} -> peel_db_pi(b, db, fuel)
          {:ok, _} -> t
          _ -> t
        end
    end
  end

  defp value_type?({:stream, a}, db, value_datas, prop_datas, data_map, fuel) do
    value_type?(a, db, value_datas, prop_datas, data_map, fuel)
  end

  defp value_type?({:nu, {:prod, a, {:var, 0}}}, db, value_datas, prop_datas, data_map, fuel) do
    value_type?(a, db, value_datas, prop_datas, data_map, fuel)
  end

  defp value_type?({:prod, a, b}, db, value_datas, prop_datas, data_map, fuel) do
    value_type?(a, db, value_datas, prop_datas, data_map, fuel) and
      value_type?(b, db, value_datas, prop_datas, data_map, fuel)
  end

  defp value_type?(t, db, value_datas, prop_datas, data_map, fuel) do
    case Check.reduce(db, t, fuel) do
      {:ok, r} ->
        case r do
          :nat ->
            true

          :atom ->
            true

          :string ->
            true

          :bytes ->
            true

          :slice ->
            true

          :i64 ->
            true

          :f32ty ->
            true

          {:word, {:ty, _}, []} ->
            true

          {:word, :bool, []} ->
            true

          {:word, :opt, [a]} ->
            value_type?(a, db, value_datas, prop_datas, data_map, fuel)

          {:word, {:optk, _}, []} ->
            true

          {:tensor, _, _} ->
            true

          {:stream, a} ->
            value_type?(a, db, value_datas, prop_datas, data_map, fuel)

          {:nu, {:prod, a, {:var, 0}}} ->
            value_type?(a, db, value_datas, prop_datas, data_map, fuel)

          {:prod, a, b} ->
            value_type?(a, db, value_datas, prop_datas, data_map, fuel) and
              value_type?(b, db, value_datas, prop_datas, data_map, fuel)

          _ ->
            case db_spine(r) do
              {{:def, n}, args} ->
                n in value_datas and
                  Enum.all?(
                    type_param_args(Map.fetch!(data_map, n), args, db, fuel),
                    fn a -> not prop_type?(a, db, prop_datas, data_map, fuel) end
                  )

              _ ->
                false
            end
        end

      _ ->
        false
    end
  end

  defp prop_type?(t, db, prop_datas, data_map, fuel) do
    prop_type?(t, db, prop_datas, data_map, fuel, MapSet.new(), 0)
  end

  defp prop_type?(_t, _db, _prop_datas, _data_map, _fuel, _seen, depth) when depth >= 16 do
    false
  end

  defp prop_type?(t, db, prop_datas, data_map, fuel, seen, depth) do
    case Check.reduce(db, t, fuel) do
      {:ok, r} ->
        if MapSet.member?(seen, r) do
          false
        else
          prop_reduced?(r, db, prop_datas, data_map, fuel, MapSet.put(seen, r), depth + 1)
        end

      _ ->
        false
    end
  end

  defp prop_reduced?({:idt, _, _, _}, _, _, _, _, _, _), do: true
  defp prop_reduced?({:pathp, _, _, _, _}, _, _, _, _, _, _), do: true
  defp prop_reduced?({:bisim, _, _}, _, _, _, _, _, _), do: true
  defp prop_reduced?({:always, _, _, _}, _, _, _, _, _, _), do: true
  defp prop_reduced?({:trunc, _}, _, _, _, _, _, _), do: true
  defp prop_reduced?(:empty, _, _, _, _, _, _), do: true
  defp prop_reduced?(:unit, _, _, _, _, _, _), do: true

  defp prop_reduced?({:prod, a, b}, db, prop_datas, data_map, fuel, seen, depth) do
    prop_type?(a, db, prop_datas, data_map, fuel, seen, depth) or
      prop_type?(b, db, prop_datas, data_map, fuel, seen, depth)
  end

  defp prop_reduced?({:pi, _, _, _, b}, db, prop_datas, data_map, fuel, seen, depth) do
    prop_type?(b, db, prop_datas, data_map, fuel, seen, depth)
  end

  defp prop_reduced?({:stream, a}, db, prop_datas, data_map, fuel, seen, depth) do
    prop_type?(a, db, prop_datas, data_map, fuel, seen, depth)
  end

  defp prop_reduced?(
         {:nu, {:prod, a, {:var, 0}}},
         db,
         prop_datas,
         data_map,
         fuel,
         seen,
         depth
       ) do
    prop_type?(a, db, prop_datas, data_map, fuel, seen, depth)
  end

  defp prop_reduced?({:word, :opt, [a]}, db, prop_datas, data_map, fuel, seen, depth) do
    prop_type?(a, db, prop_datas, data_map, fuel, seen, depth)
  end

  defp prop_reduced?({:mnat, _, p, z, s}, db, prop_datas, data_map, fuel, seen, depth) do
    motive_is_type?(p, db, fuel) and
      Enum.any?([z, s], &prop_type?(&1, db, prop_datas, data_map, fuel, seen, depth))
  end

  defp prop_reduced?({tag, _, p, bs}, db, prop_datas, data_map, fuel, seen, depth)
       when tag in [:mdata, :mwbool, :mopt] do
    motive_is_type?(p, db, fuel) and
      Enum.any?(bs, fn {_, _, body} ->
        prop_type?(body, db, prop_datas, data_map, fuel, seen, depth)
      end)
  end

  defp prop_reduced?({:matom, _, p, bs}, db, prop_datas, data_map, fuel, seen, depth) do
    motive_is_type?(p, db, fuel) and
      Enum.any?(bs, fn {_, body} ->
        prop_type?(body, db, prop_datas, data_map, fuel, seen, depth)
      end)
  end

  defp prop_reduced?({:munit, _, p, u}, db, prop_datas, data_map, fuel, seen, depth) do
    motive_is_type?(p, db, fuel) and
      prop_type?(u, db, prop_datas, data_map, fuel, seen, depth)
  end

  defp prop_reduced?(r, db, prop_datas, data_map, fuel, seen, depth) do
    case db_spine(r) do
      {{:def, n}, args} ->
        cond do
          n in prop_datas ->
            true

          Map.has_key?(data_map, n) ->
            data = Map.fetch!(data_map, n)

            data
            |> type_param_args(args, db, fuel)
            |> Enum.any?(&prop_type?(&1, db, prop_datas, data_map, fuel, seen, depth))

          true ->
            false
        end

      _ ->
        false
    end
  end

  defp motive_is_type?(p, db, fuel) do
    case Check.reduce(db, p, fuel) do
      {:ok, :typ} -> true
      {:ok, {:lam, _, _, _, b}} -> motive_is_type?(b, db, fuel)
      {:ok, {:pi, _, _, _, b}} -> motive_is_type?(b, db, fuel)
      _ -> false
    end
  end

  defp type_param_args(%{params: params}, args, db, fuel) do
    params
    |> Enum.zip(args)
    |> Enum.flat_map(fn {{_q, _x, pty}, arg} ->
      if motive_is_type?(pty, db, fuel), do: [arg], else: []
    end)
  end

  defp type_param_args(_, _, _, _), do: []

  defp db_spine(t), do: db_spine(t, [])
  defp db_spine({:app, f, a}, acc), do: db_spine(f, [a | acc])
  defp db_spine(h, acc), do: {h, acc}

  defp check_only(_user, [], _evidence?, _ctx), do: :ok

  defp check_only(user, [name | rest], false, ctx) do
    case Enum.find(user, &(Map.get(&1, :name) == name)) do
      d when not is_nil(d) ->
        if run_def?(d),
          do: check_only(user, rest, false, ctx),
          else: {:error, :only, not_run(name)}

      nil ->
        {:error, :only, not_run(name)}
    end
  end

  defp check_only(user, [name | rest], true, ctx) do
    case Enum.find(user, &(Map.get(&1, :name) == name)) do
      d when not is_nil(d) ->
        cond do
          run_def?(d) or model_evidence_def?(d, ctx) ->
            check_only(user, rest, true, ctx)

          evidence_def?(d) ->
            {:error, :only,
             "--only #{name} is a theorem/proof evidence definition, not a model or run definition"}

          true ->
            {:error, :only, "--only #{name} is not a run or model evidence definition"}
        end

      nil ->
        {:error, :only, "--only #{name} is not a run or model evidence definition"}
    end
  end

  defp not_run(name), do: "--only #{name} is not a run definition"

  defp target_defs(user, [], false, _ctx), do: Enum.filter(user, &run_def?/1)

  defp target_defs(user, [], true, ctx) do
    Enum.filter(user, fn d ->
      model_evidence_def?(d, ctx) and Map.get(d, :file) == ctx.entry_file
    end)
  end

  defp target_defs(user, only, false, _ctx) do
    wanted = MapSet.new(only)
    Enum.filter(user, fn d -> run_def?(d) and d.name in wanted end)
  end

  defp target_defs(user, only, true, ctx) do
    wanted = MapSet.new(only)

    Enum.filter(user, fn d ->
      (run_def?(d) or model_evidence_def?(d, ctx)) and d.name in wanted
    end)
  end

  defp run_def?(%{mode: :run} = d), do: Map.get(d, :kind, :def) == :def
  defp run_def?(_), do: false

  defp evidence_def?(%{mode: :evidence} = d), do: Map.get(d, :kind, :def) == :def
  defp evidence_def?(_), do: false

  defp model_evidence_def?(d, ctx), do: evidence_def?(d) and d.name in ctx.model_ev_names

  defp theorem_evidence_def?(d, ctx), do: evidence_def?(d) and d.name not in ctx.model_ev_names

  defp mutants_of(d, check, db, fuel, max_m, evidence?, extended?, ctx) do
    mode = d.mode
    index = self_index(db, d.name, mode)
    deps = dep_records(check, db, d.name, mode, ctx)
    ev = ctx.ev_indexes

    ev_deps =
      Enum.filter(deps, fn dep ->
        Enum.at(db, dep.index) |> Map.get(:mode) == :evidence
      end)

    theorem_deps =
      Enum.filter(deps, fn dep ->
        theorem_evidence_def?(Enum.at(db, dep.index), ctx)
      end)

    dep_upstreams = build_dep_upstreams(deps, ctx.mentions)

    info = %{
      name: d.name,
      mode: mode,
      rechecked: length(ev_deps),
      evidence: length(ev),
      evidence_names: Enum.map(ev_deps, & &1.name),
      theorem_deps: theorem_deps,
      dep_upstreams: dep_upstreams
    }

    collect_cap = if extended?, do: :infinity, else: max_m

    st = %{
      root: d.body,
      path: [],
      env: [],
      result: true,
      under_app: false,
      expected: d.type,
      fuel: fuel,
      db: db,
      named: check,
      scope: ctx.scope,
      spec_aliases: ctx.spec_aliases,
      earlier: earlier_defs(check, d, ctx),
      block: mutual_block(db, d.name, mode),
      fallback: line_col(Map.get(d, :loc)),
      file: Map.get(d, :file),
      max: collect_cap,
      def_name: d.name,
      def_mode: mode,
      evidence: evidence?,
      index: index,
      deps: deps,
      dep_upstreams: dep_upstreams
    }

    {rev_cands, total_seen, _seen_bodies} =
      walk(d.body, Map.get(d, :body_span), st, {[], 0, MapSet.new()})

    {Enum.reverse(rev_cands), total_seen, info}
  end

  defp earlier_defs(check, %{mode: :run, name: def_name}, _ctx) do
    prelude =
      for d <- check, run_def?(d) and not Map.has_key?(d, :file) do
        %{name: d.name, type: d.type}
      end

    user = for d <- check, run_def?(d) and Map.has_key?(d, :file), do: d
    before = Enum.take_while(user, &(&1.name != def_name))
    prelude ++ Enum.map(before, &%{name: &1.name, type: &1.type})
  end

  defp earlier_defs(check, %{mode: :evidence, name: def_name}, ctx) do
    eligible = fn d -> run_def?(d) or model_evidence_def?(d, ctx) end

    prelude =
      for d <- check, eligible.(d) and not Map.has_key?(d, :file) do
        %{name: d.name, type: d.type}
      end

    user = for d <- check, eligible.(d) and Map.has_key?(d, :file), do: d
    before = Enum.take_while(user, &(&1.name != def_name))
    prelude ++ Enum.map(before, &%{name: &1.name, type: &1.type})
  end

  # Definitions that mention `name`, then definitions that mention those, in
  # book order. `name` itself is not in the list: its mutant is checked apart.
  defp dep_records(check, db, name, mode, ctx) do
    mentions = ctx.mentions
    self = self_index(db, name, mode)
    names = ctx.names
    direct = for {ms, i} <- Enum.with_index(mentions), i != self, name in ms, do: i

    direct
    |> close_deps(mentions, names, MapSet.new(direct), self)
    |> Enum.map(fn i ->
      %{index: i, name: Enum.at(names, i) || "def", location: show_loc(Enum.at(check, i))}
    end)
  end

  # For each dep in `deps`, the set of other dep names in `deps` that it
  # transitively mentions (closed to a fixed point so mutual blocks are handled).
  defp build_dep_upstreams(deps, mentions) do
    dep_names = MapSet.new(deps, & &1.name)

    direct_map =
      Map.new(deps, fn dep ->
        direct =
          mentions
          |> Enum.at(dep.index, MapSet.new())
          |> MapSet.intersection(dep_names)
          |> MapSet.delete(dep.name)

        {dep.name, direct}
      end)

    close_upstreams(direct_map)
  end

  defp close_upstreams(map) do
    {next, changed?} =
      Enum.reduce(map, {%{}, false}, fn {name, set}, {acc, changed?} ->
        expanded =
          Enum.reduce(set, set, fn parent, s ->
            MapSet.union(s, Map.get(map, parent, MapSet.new()))
          end)
          |> MapSet.delete(name)

        {Map.put(acc, name, expanded), changed? or MapSet.size(expanded) > MapSet.size(set)}
      end)

    if changed?, do: close_upstreams(next), else: next
  end

  defp close_deps(known, mentions, names, seen, self) do
    known_names =
      names
      |> Enum.with_index()
      |> Enum.flat_map(fn {n, i} -> if i in known and n != nil, do: [n], else: [] end)
      |> MapSet.new()

    more =
      for {ms, i} <- Enum.with_index(mentions),
          i != self,
          i not in seen,
          Enum.any?(known_names, &(&1 in ms)),
          do: i

    case more do
      [] -> Enum.sort(known)
      _ -> close_deps(known ++ more, mentions, names, MapSet.union(seen, MapSet.new(more)), self)
    end
  end

  defp self_index(db, name, mode) do
    Enum.find_index(
      db,
      &(Map.get(&1, :name) == name and Map.get(&1, :mode) == mode and
          Map.get(&1, :kind, :def) == :def)
    )
  end

  defp evidence_indexes(db) do
    for {d, i} <- Enum.with_index(db), Map.get(d, :mode) == :evidence, do: i
  end

  defp collect_defs(d), do: collect_defs(d, MapSet.new()) |> MapSet.delete(nil)

  defp collect_defs({:def, n}, acc), do: MapSet.put(acc, n)

  defp collect_defs(t, acc) when is_map(t) do
    Enum.reduce(Map.values(t), acc, &collect_defs/2)
  end

  defp collect_defs(t, acc) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(acc, &collect_defs/2)
  end

  defp collect_defs(t, acc) when is_list(t), do: Enum.reduce(t, acc, &collect_defs/2)
  defp collect_defs(_, acc), do: acc

  defp mutual_block(db, name, mode) do
    defs_in_mode =
      for %{mode: ^mode, name: n, body: b} = d <- db,
          Map.get(d, :kind, :def) == :def,
          into: %{} do
        {n, b |> collect_defs() |> MapSet.delete(nil)}
      end

    edges =
      Map.new(defs_in_mode, fn {n, ms} ->
        {n, MapSet.intersection(ms, MapSet.new(Map.keys(defs_in_mode)))}
      end)

    edges
    |> Map.keys()
    |> Enum.filter(fn j -> reaches?(edges, name, j) and reaches?(edges, j, name) end)
    |> MapSet.new()
  end

  defp reaches?(_edges, src, tgt) when src == tgt, do: true

  defp reaches?(edges, src, tgt), do: reaches?(edges, src, tgt, MapSet.new())

  defp reaches?(edges, cur, tgt, vis) do
    if cur in vis do
      false
    else
      vis = MapSet.put(vis, cur)
      edges |> Map.get(cur, MapSet.new()) |> Enum.any?(&reaches?(edges, &1, tgt, vis))
    end
  end

  # -- deterministic cap selection --------------------------------------------

  defp select_mutants(buckets, max_m, max_run, evidence?) do
    # Step 1: compute each definition's available count under `max_m`, then
    # distribute `max_run` across definitions via deterministic round-robin
    # before stratifying each definition to its final quota.
    capacities =
      Enum.map(buckets, fn {_name, cands, _total_seen} ->
        min(length(cands), max_m)
      end)

    total_candidates =
      Enum.reduce(buckets, 0, fn {_name, cands, total_seen}, acc ->
        acc + max(total_seen, length(cands))
      end)

    {quotas, run_truncated?} =
      case max_run do
        cap when is_integer(cap) ->
          after_def_total = Enum.sum(capacities)

          if after_def_total <= cap do
            {capacities, false}
          else
            {round_robin_quotas(capacities, cap), true}
          end

        _ ->
          {capacities, false}
      end

    final_per_def =
      buckets
      |> Enum.zip(quotas)
      |> Enum.map(fn {{name, cands, total_seen}, quota} ->
        selected =
          cond do
            quota <= 0 -> []
            length(cands) <= quota -> cands
            evidence? -> stratify_by_operator(cands, quota)
            true -> Enum.take(cands, quota)
          end

        total = max(total_seen, length(cands))
        {name, selected, total}
      end)

    by_def =
      Enum.map(final_per_def, fn {name, sel, total} ->
        %{def: name, total: total, selected: length(sel), truncated: length(sel) < total}
      end)

    any_truncated? = run_truncated? or Enum.any?(by_def, & &1.truncated)

    selected =
      Enum.flat_map(final_per_def, fn {name, sel, _total} ->
        sel
        |> Enum.with_index(1)
        |> Enum.map(fn {m, idx} -> %{m | id: "#{name}##{idx}"} end)
      end)

    truncation = %{
      truncated: any_truncated?,
      total_candidates: total_candidates,
      selected_candidates: length(selected),
      max_mutants: max_run,
      max_mutants_per_def: max_m,
      by_def: by_def
    }

    {selected, truncation}
  end

  defp round_robin_quotas([], _cap), do: []
  defp round_robin_quotas(capacities, 0), do: List.duplicate(0, length(capacities))

  defp round_robin_quotas(capacities, cap) do
    indexed = capacities |> Enum.with_index() |> Enum.filter(fn {c, _i} -> c > 0 end)
    quotas_map = distribute_rr(indexed, cap, %{})
    Enum.map(0..(length(capacities) - 1), &Map.get(quotas_map, &1, 0))
  end

  defp distribute_rr(_caps, 0, quotas), do: quotas
  defp distribute_rr([], _rem, quotas), do: quotas

  defp distribute_rr(caps, rem, quotas) do
    {next_rev, rem, quotas} =
      Enum.reduce(caps, {[], rem, quotas}, fn
        {_c, _i}, {cs, 0, qs} ->
          {cs, 0, qs}

        {c, i}, {cs, r, qs} ->
          qs1 = Map.update(qs, i, 1, &(&1 + 1))
          cs1 = if c > 1, do: [{c - 1, i} | cs], else: cs
          {cs1, r - 1, qs1}
      end)

    distribute_rr(Enum.reverse(next_rev), rem, quotas)
  end

  defp stratify_by_operator(_cands, 0), do: []

  defp stratify_by_operator(cands, cap) do
    indexed = Enum.with_index(cands)

    # Two-level deterministic round-robin: interleave across operators, and
    # within each operator interleave across distinct source locations in order
    # of first appearance so every branch/site is represented before duplicates
    # at any single site fill the cap.
    queues =
      @extended_operators
      |> Enum.map(fn op ->
        op_items = Enum.filter(indexed, fn {m, _} -> m.operator == op end)
        interleave_by_location(op_items)
      end)
      |> Enum.reject(&(&1 == []))

    queues
    |> rr_pick(cap, [])
    |> Enum.sort_by(fn {_m, idx} -> idx end)
    |> Enum.map(fn {m, _idx} -> m end)
  end

  defp interleave_by_location([]), do: []

  defp interleave_by_location(items) do
    loc_order =
      items
      |> Enum.map(fn {m, _} -> m.location end)
      |> Enum.uniq()

    grouped = Enum.group_by(items, fn {m, _} -> m.location end)
    loc_queues = Enum.map(loc_order, &Map.fetch!(grouped, &1))
    rr_pick(loc_queues, length(items), [])
  end

  defp rr_pick(_queues, 0, acc), do: Enum.reverse(acc)
  defp rr_pick([], _rem, acc), do: Enum.reverse(acc)

  defp rr_pick(queues, rem, acc) do
    {next_rev, rem, acc} =
      Enum.reduce(queues, {[], rem, acc}, fn
        [], state ->
          state

        _q, {qs, 0, acc} ->
          {qs, 0, acc}

        [head | tail], {qs, r, acc} ->
          qs = if tail == [], do: qs, else: [tail | qs]
          {qs, r - 1, [head | acc]}
      end)

    rr_pick(Enum.reverse(next_rev), rem, acc)
  end

  # -- walk -------------------------------------------------------------------

  defp walk(_t, _span, %{max: max} = _st, {_rev, count, _seen} = acc)
       when is_integer(max) and count >= max,
       do: acc

  defp walk({:lam, _q, a, x, b}, span, st, acc) do
    spans = child_spans(span, 2)
    env = [{x, a} | st.env]
    expected = open_pi(st.expected, x, st)
    st1 = %{st | env: env, expected: expected, path: st.path ++ [1]}
    walk(b, Enum.at(spans, 1), st1, acc)
  end

  defp walk({:app, _, _} = t, span, st, acc) do
    acc =
      if st.under_app do
        acc
      else
        acc
        |> add_replace_ctor(t, span, st)
        |> add_redirect_result(t, span, st)
        |> add_replace_call(t, span, st)
        |> add_swap_args(t, span, st)
      end

    if st.evidence and st.result and not st.under_app and ctor_form?(t, st) do
      walk_ctor_app_args(t, span, st, acc)
    else
      spans = child_spans(span, 2)
      acc = walk(elem_child(t, 0), Enum.at(spans, 0), app_child(st, 0, true), acc)
      walk(elem_child(t, 1), Enum.at(spans, 1), app_child(st, 1, false), acc)
    end
  end

  defp walk({:su, t} = term, span, st, acc) do
    acc = add_replace_ctor(acc, term, span, st)
    spans = child_spans(span, 1)
    walk(t, Enum.at(spans, 0), plain_child(st, 0, false), acc)
  end

  defp walk(:ze = term, span, st, acc) do
    acc = add_replace_ctor(acc, term, span, st)

    if st.evidence and not st.result do
      add_perturb_num(acc, term, span, st)
    else
      acc
    end
  end

  defp walk({:nat, _} = term, span, st, acc) do
    if st.evidence, do: add_perturb_num(acc, term, span, st), else: acc
  end

  defp walk({:word, {:lit, _, _}, []} = term, span, st, acc) do
    if st.evidence, do: add_perturb_num(acc, term, span, st), else: acc
  end

  defp walk({:f32, {:flit, _}, []} = term, span, st, acc) do
    if st.evidence, do: add_perturb_num(acc, term, span, st), else: acc
  end

  defp walk({:pair, a, b}, span, st, acc) do
    spans = child_spans(span, 2)

    if st.evidence and st.result do
      {ta, tb} = pair_expected(st.expected, st)
      acc = walk(a, Enum.at(spans, 0), arm_child(st, 0, ta), acc)
      walk(b, Enum.at(spans, 1), arm_child(st, 1, tb), acc)
    else
      acc = walk(a, Enum.at(spans, 0), plain_child(st, 0, false), acc)
      walk(b, Enum.at(spans, 1), plain_child(st, 1, false), acc)
    end
  end

  defp walk({:unf, seed, step_fn}, span, st, acc) do
    spans = child_spans(span, 2)
    acc = walk(seed, Enum.at(spans, 0), plain_child(st, 0, false), acc)

    if st.evidence do
      case step_fn do
        {:lam, _q, seed_ty, _x, _body} ->
          elem_ty = stream_elem_expected(st.expected, st)
          step_ty = {:pi, :affine, seed_ty, "_", {:prod, elem_ty, seed_ty}}
          walk(step_fn, Enum.at(spans, 1), arm_child(st, 1, step_ty), acc)

        _ ->
          walk(step_fn, Enum.at(spans, 1), plain_child(st, 1, false), acc)
      end
    else
      walk(step_fn, Enum.at(spans, 1), plain_child(st, 1, false), acc)
    end
  end

  defp walk({:var, _} = t, span, st, acc) do
    acc =
      if st.under_app do
        add_replace_var(acc, t, span, st)
      else
        acc
        |> add_replace_ctor(t, span, st)
        |> add_redirect_result(t, span, st)
        |> add_replace_var(t, span, st)
        |> add_replace_call(t, span, st)
      end

    acc
  end

  defp walk({:mnat, e, x, p, z, y, s} = t, span, st, acc) do
    spans = child_spans(span, 4)

    acc =
      acc
      |> add_swap_arms(t, span, st)
      |> add_redirect_arms(t, spans, st)
      |> add_replace_rec(t, span, st)

    acc = walk(e, Enum.at(spans, 0), plain_child(st, 0, false), acc)
    acc = walk(z, Enum.at(spans, 2), arm_child(st, 2, motive_type(p, x, :ze)), acc)
    env = [{y, :nat} | st.env]

    walk(
      s,
      Enum.at(spans, 3),
      arm_child(%{st | env: env}, 3, motive_type(p, x, {:su, {:var, y}})),
      acc
    )
  end

  defp walk({tag, e, x, p, bs} = t, span, st, acc) when tag in [:mwbool, :mopt] do
    spans = child_spans(span, 2 + length(bs))

    acc =
      acc
      |> add_swap_arms(t, span, st)
      |> add_redirect_arms(t, spans, st)
      |> add_replace_rec(t, span, st)

    acc = walk(e, Enum.at(spans, 0), plain_child(st, 0, false), acc)

    Enum.with_index(bs)
    |> Enum.reduce(acc, fn {{cname, binders, body}, i}, acc ->
      env = word_arm_env(st, cname, binders)
      expected = motive_type(p, x, word_ctor(cname, binders))
      st1 = arm_child(%{st | env: env}, i + 2, expected)
      walk(body, Enum.at(spans, i + 2), st1, acc)
    end)
  end

  defp walk({:mdata, e, x, p, bs} = t, span, st, acc) do
    spans = child_spans(span, 2 + length(bs))

    acc =
      acc
      |> add_swap_arms(t, span, st)
      |> add_redirect_arms(t, spans, st)
      |> add_replace_rec(t, span, st)

    acc = walk(e, Enum.at(spans, 0), plain_child(st, 0, false), acc)
    scrut = resolve_alias(st.spec_aliases, scrut_type(e, st.env))

    Enum.with_index(bs)
    |> Enum.reduce(acc, fn {{cname, binders, body}, i}, acc ->
      ctor = ctor_term(cname, binders)
      env = arm_env(st, cname, binders, scrut)
      expected = motive_type(p, x, ctor)
      st1 = arm_child(%{st | env: env}, i + 2, expected)
      walk(body, Enum.at(spans, i + 2), st1, acc)
    end)
  end

  defp walk({:matom, e, x, p, bs} = t, span, st, acc) do
    spans = child_spans(span, 2 + length(bs))

    acc =
      acc
      |> add_swap_arms(t, span, st)
      |> add_redirect_arms(t, spans, st)
      |> add_replace_rec(t, span, st)

    acc = walk(e, Enum.at(spans, 0), plain_child(st, 0, false), acc)

    Enum.with_index(bs)
    |> Enum.reduce(acc, fn {{name, body}, i}, acc ->
      expected = motive_type(p, x, {:atom, name})
      walk(body, Enum.at(spans, i + 2), arm_child(st, i + 2, expected), acc)
    end)
  end

  defp walk({:memp, e, _, _}, span, st, acc) do
    spans = child_spans(span, 2)
    walk(e, Enum.at(spans, 0), plain_child(st, 0, false), acc)
  end

  defp walk({:rwt, e, _, _, t}, span, st, acc) do
    spans = child_spans(span, 3)
    acc = walk(e, Enum.at(spans, 0), plain_child(st, 0, false), acc)
    walk(t, Enum.at(spans, 2), %{plain_child(st, 2, false) | result: st.result}, acc)
  end

  defp walk({:letp, e, a, b, t}, span, st, acc) do
    spans = child_spans(span, 2)
    acc = walk(e, Enum.at(spans, 0), plain_child(st, 0, false), acc)
    env = [{b, :unknown}, {a, :unknown} | st.env]

    walk(
      t,
      Enum.at(spans, 1),
      %{plain_child(%{st | env: env}, 1, false) | result: st.result},
      acc
    )
  end

  defp walk({:idt, _, a, b}, span, st, acc) do
    spans = child_spans(span, 3)
    acc = walk(a, Enum.at(spans, 1), plain_child(st, 1, false), acc)
    walk(b, Enum.at(spans, 2), plain_child(st, 2, false), acc)
  end

  defp walk({:pathp, _, _, a, b}, span, st, acc) do
    spans = child_spans(span, 3)
    acc = walk(a, Enum.at(spans, 1), plain_child(st, 1, false), acc)
    walk(b, Enum.at(spans, 2), plain_child(st, 2, false), acc)
  end

  defp walk({:plam, x, t}, span, st, acc) do
    spans = child_spans(span, 1)
    walk(t, Enum.at(spans, 0), plain_child(%{st | env: [{x, :unknown} | st.env]}, 0, false), acc)
  end

  defp walk({:coe, r, s, _, _a, e}, span, st, acc) do
    spans = child_spans(span, 4)
    acc = walk(r, Enum.at(spans, 0), plain_child(st, 0, false), acc)
    acc = walk(s, Enum.at(spans, 1), plain_child(st, 1, false), acc)
    walk(e, Enum.at(spans, 3), plain_child(st, 3, false), acc)
  end

  defp walk({:hcom, r, s, _, _a, x, k0, u0, k1, u1, jc, c}, span, st, acc) do
    spans = child_spans(span, 7)
    acc = walk(r, Enum.at(spans, 0), plain_child(st, 0, false), acc)
    acc = walk(s, Enum.at(spans, 1), plain_child(st, 1, false), acc)
    acc = walk(x, Enum.at(spans, 3), plain_child(st, 3, false), acc)

    acc =
      walk(
        u0,
        Enum.at(spans, 4),
        plain_child(%{st | env: [{k0, :unknown} | st.env]}, 4, false),
        acc
      )

    acc =
      walk(
        u1,
        Enum.at(spans, 5),
        plain_child(%{st | env: [{k1, :unknown} | st.env]}, 5, false),
        acc
      )

    walk(
      c,
      Enum.at(spans, 6),
      plain_child(%{st | env: [{jc, :unknown} | st.env]}, 6, false),
      acc
    )
  end

  defp walk({:pi, _, _, _, _}, _span, _st, acc), do: acc
  defp walk({:prod, _, _}, _span, _st, acc), do: acc
  defp walk({:stream, _}, _span, _st, acc), do: acc
  defp walk({:trunc, _}, _span, _st, acc), do: acc
  defp walk({:quot, _, _}, _span, _st, acc), do: acc

  defp walk({:trec, _a, _b, h, f, e}, span, st, acc) do
    spans = child_spans(span, 5)
    acc = walk(h, Enum.at(spans, 2), plain_child(st, 2, false), acc)
    acc = walk(f, Enum.at(spans, 3), plain_child(st, 3, false), acc)
    walk(e, Enum.at(spans, 4), plain_child(st, 4, false), acc)
  end

  defp walk({:qind, _a, _r, _b, h, f, resp, e}, span, st, acc) do
    spans = child_spans(span, 7)
    acc = walk(h, Enum.at(spans, 3), plain_child(st, 3, false), acc)
    acc = walk(f, Enum.at(spans, 4), plain_child(st, 4, false), acc)
    acc = walk(resp, Enum.at(spans, 5), plain_child(st, 5, false), acc)
    walk(e, Enum.at(spans, 6), plain_child(st, 6, false), acc)
  end

  defp walk(t, span, st, acc) do
    kids = Ast.children(t)
    spans = child_spans(span, length(kids))

    Enum.with_index(kids)
    |> Enum.reduce(acc, fn {k, i}, acc ->
      walk(k, Enum.at(spans, i), plain_child(st, i, false), acc)
    end)
  end

  defp elem_child({:app, f, _}, 0), do: f
  defp elem_child({:app, _, a}, 1), do: a

  defp app_child(st, i, under) do
    %{st | path: st.path ++ [i], result: false, under_app: under}
  end

  defp plain_child(st, i, _result?) do
    %{st | path: st.path ++ [i], result: false, under_app: false}
  end

  defp arm_child(st, i, expected) do
    %{st | path: st.path ++ [i], result: true, under_app: false, expected: expected}
  end

  defp open_pi(ty, x, st) do
    case resolve_alias(st.spec_aliases, ty) do
      {:pi, _, _, px, b} ->
        if px != "_" and px != x, do: subst_name(b, px, {:var, x}), else: b

      _ ->
        :unknown
    end
  end

  defp pair_expected(ty, st) do
    case resolve_alias(st.spec_aliases, ty) do
      {:prod, ta, tb} -> {ta, tb}
      _ -> {:unknown, :unknown}
    end
  end

  defp stream_elem_expected(ty, st) do
    case resolve_alias(st.spec_aliases, ty) do
      {:stream, elem_ty} -> elem_ty
      _ -> :unknown
    end
  end

  defp walk_ctor_app_args(t, span, st, acc) do
    {{:var, cname}, args} = named_spine(t)
    expected = resolve_alias(st.spec_aliases, st.expected)

    case ctor_field_types(st.named, cname, expected) do
      {:ok, field_tys} when length(field_tys) == length(args) ->
        arg_items = extract_app_spine(t, span, st.path)

        arg_items
        |> Enum.zip(field_tys)
        |> Enum.reduce(acc, fn {{arg, arg_span, arg_path}, fty}, acc ->
          st1 = %{st | path: arg_path, result: true, under_app: false, expected: fty}
          walk(arg, arg_span, st1, acc)
        end)

      _ ->
        spans = child_spans(span, 2)
        acc = walk(elem_child(t, 0), Enum.at(spans, 0), app_child(st, 0, true), acc)
        walk(elem_child(t, 1), Enum.at(spans, 1), app_child(st, 1, false), acc)
    end
  end

  defp extract_app_spine(t, span, path), do: extract_app_spine(t, span, path, [])

  defp extract_app_spine({:app, f, a}, span, path, acc) do
    spans = child_spans(span, 2)

    extract_app_spine(f, Enum.at(spans, 0), path ++ [0], [
      {a, Enum.at(spans, 1), path ++ [1]} | acc
    ])
  end

  defp extract_app_spine(_head, _span, _path, acc), do: acc

  defp child_spans({_loc, kids}, n) when length(kids) == n, do: kids
  defp child_spans(_, n), do: List.duplicate(nil, n)

  # -- operators --------------------------------------------------------------

  defp add_swap_arms(acc, {:mnat, _e, x, p, z, y, s} = t, span, st) do
    swap_pairs(acc, t, span, st, x, p, [{:ze, z}, {{:su, {:var, y}}, s}])
  end

  defp add_swap_arms(acc, {tag, _, x, p, bs} = t, span, st) when tag in [:mwbool, :mopt] do
    arms = Enum.map(bs, fn {c, binders, body} -> {word_ctor(c, binders), body} end)
    swap_pairs(acc, t, span, st, x, p, arms)
  end

  defp add_swap_arms(acc, {:mdata, _, x, p, bs} = t, span, st) do
    arms = Enum.map(bs, fn {c, binders, body} -> {ctor_term(c, binders), body} end)
    swap_pairs(acc, t, span, st, x, p, arms)
  end

  defp add_swap_arms(acc, {:matom, _, x, p, bs} = t, span, st) do
    arms = Enum.map(bs, fn {name, body} -> {{:atom, name}, body} end)
    swap_pairs(acc, t, span, st, x, p, arms)
  end

  # Bodies move; constructor names and binders stay. A pair is emitted when
  # the motive, instantiated at each constructor, converts. Fuel on that
  # comparison skips the pair.
  defp swap_pairs(acc, term, span, st, x, p, arms) do
    n = length(arms)

    pair_list =
      if st.evidence and n > 4 do
        adjacent_first_pairs(n)
      else
        pairs(n)
      end

    motive_types = Enum.map(arms, fn {ci, _} -> subst_name(p, x, ci) end)

    Enum.reduce(pair_list, acc, fn {i, j}, acc ->
      {_ci, bi} = Enum.at(arms, i)
      {_cj, bj} = Enum.at(arms, j)

      if bi == bj do
        acc
      else
        case types_conv?(Enum.at(motive_types, i), Enum.at(motive_types, j), st) do
          :yes ->
            swapped = swap_term(term, i, j)
            push(acc, st, span, "swap_arms", term, swapped, replace_at(st.root, st.path, swapped))

          _ ->
            acc
        end
      end
    end)
  end

  defp adjacent_first_pairs(n) when n < 2, do: []

  defp adjacent_first_pairs(n) do
    adj = for i <- 0..(n - 2), do: {i, i + 1}
    rest = for i <- 0..(n - 2), j <- (i + 1)..(n - 1), j != i + 1, do: {i, j}
    adj ++ rest
  end

  defp add_redirect_arms(acc, _term, _spans, %{evidence: false}), do: acc

  defp add_redirect_arms(acc, {:mnat, _e, x, p, z, y, s} = term, spans, st) do
    arms = [
      {:ze, [], z, st.env, Enum.at(spans, 2)},
      {{:su, {:var, y}}, [y], s, [{y, :nat} | st.env], Enum.at(spans, 3)}
    ]

    redirect_arm_pairs(acc, term, st, x, p, arms)
  end

  defp add_redirect_arms(acc, {tag, _e, x, p, bs} = term, spans, st)
       when tag in [:mwbool, :mopt] do
    arms =
      bs
      |> Enum.with_index()
      |> Enum.map(fn {{c, binders, body}, i} ->
        {word_ctor(c, binders), binders, body, word_arm_env(st, c, binders),
         Enum.at(spans, i + 2)}
      end)

    redirect_arm_pairs(acc, term, st, x, p, arms)
  end

  defp add_redirect_arms(acc, {:mdata, e, x, p, bs} = term, spans, st) do
    scrut = resolve_alias(st.spec_aliases, scrut_type(e, st.env))

    arms =
      bs
      |> Enum.with_index()
      |> Enum.map(fn {{c, binders, body}, i} ->
        {ctor_term(c, binders), binders, body, arm_env(st, c, binders, scrut),
         Enum.at(spans, i + 2)}
      end)

    redirect_arm_pairs(acc, term, st, x, p, arms)
  end

  defp add_redirect_arms(acc, {:matom, _e, x, p, bs} = term, spans, st) do
    arms =
      bs
      |> Enum.with_index()
      |> Enum.map(fn {{name, body}, i} ->
        {{:atom, name}, [], body, st.env, Enum.at(spans, i + 2)}
      end)

    redirect_arm_pairs(acc, term, st, x, p, arms)
  end

  defp redirect_arm_pairs(acc, term, st, x, p, arms) do
    n = length(arms)

    if n < 2 do
      acc
    else
      # Redirect arm i's target to another arm j's direct target (not a nested
      # match), keeping arm j intact. Only emits when arm j's body does not
      # depend on pattern binders absent from arm i.
      motive_types = Enum.map(arms, fn {ci, _, _, _, _} -> subst_name(p, x, ci) end)

      donors =
        arms
        |> Enum.with_index()
        |> Enum.reject(fn {{_, _, body_j, _, _}, _} -> match_form?(body_j) end)

      Enum.reduce(Enum.with_index(arms), acc, fn {{_ci, bi_binders, body_i, env_i, span_i}, i},
                                                 acc ->
        mi = Enum.at(motive_types, i)

        Enum.reduce(donors, acc, fn {{_cj, bj_binders, body_j, _env_j, _span_j}, j}, acc ->
          if i == j or body_i == body_j do
            acc
          else
            extra_binders = MapSet.new(bj_binders -- bi_binders)

            if MapSet.size(extra_binders) > 0 and mentions_any?(body_j, extra_binders) do
              acc
            else
              case types_conv?(mi, Enum.at(motive_types, j), st) do
                :yes ->
                  redirected = put_arm(term, i, body_j)

                  push_with_env(
                    acc,
                    st,
                    env_i,
                    span_i,
                    "redirect_target",
                    body_i,
                    body_j,
                    replace_at(st.root, st.path, redirected)
                  )

                _ ->
                  acc
              end
            end
          end
        end)
      end)
    end
  end

  defp add_redirect_result(acc, _term, _span, %{evidence: false}), do: acc

  defp add_redirect_result(acc, term, span, st) do
    if st.result and not ctor_form?(term, st) and not match_form?(term) and not pair_form?(term) and
         st.expected not in [:unknown, nil] do
      expected = resolve_alias(st.spec_aliases, st.expected)

      state_vars =
        st.env
        |> Enum.reverse()
        |> Enum.flat_map(fn
          {_n, :unknown} ->
            []

          {n, nty} ->
            if {:var, n} != term and
                 types_conv?(expected, resolve_alias(st.spec_aliases, nty), st) == :yes do
              [{:var, n}]
            else
              []
            end
        end)

      if state_vars == [] do
        acc
      else
        data_nullaries =
          if data_type?(expected, st.named) do
            Enum.filter(nullaries(expected, st), &(&1 != term))
          else
            []
          end

        Enum.reduce(state_vars ++ data_nullaries, acc, fn alt, acc ->
          push(
            acc,
            st,
            span,
            "redirect_target",
            term,
            alt,
            replace_at(st.root, st.path, alt)
          )
        end)
      end
    else
      acc
    end
  end

  defp add_perturb_num(acc, :ze = term, span, st) do
    push(acc, st, span, "perturb_num", term, {:nat, 1}, replace_at(st.root, st.path, {:nat, 1}))
  end

  defp add_perturb_num(acc, {:nat, n} = term, span, st) when is_integer(n) and n >= 0 do
    alts =
      cond do
        n == 0 -> [{:nat, 1}]
        n == 1 -> [:ze, {:nat, 2}]
        true -> [{:nat, n - 1}, {:nat, n + 1}, :ze]
      end

    Enum.reduce(alts, acc, fn alt, acc ->
      push(acc, st, span, "perturb_num", term, alt, replace_at(st.root, st.path, alt))
    end)
  end

  defp add_perturb_num(acc, {:word, {:lit, kind, n}, []} = term, span, st) do
    Enum.reduce(word_lit_perturbations(kind, n), acc, fn alt, acc ->
      push(acc, st, span, "perturb_num", term, alt, replace_at(st.root, st.path, alt))
    end)
  end

  defp add_perturb_num(acc, {:f32, {:flit, bits}, []} = term, span, st) do
    alts =
      []
      |> add_if(bits != 0, {:f32, {:flit, 0}, []})
      |> add_if(bits != 0x3F800000, {:f32, {:flit, 0x3F800000}, []})

    Enum.reduce(alts, acc, fn alt, acc ->
      push(acc, st, span, "perturb_num", term, alt, replace_at(st.root, st.path, alt))
    end)
  end

  @doc false
  def word_lit_perturbations(:i64, r) do
    r = Muro.Word.residue(:i64, r)
    z = if r < @i64_half, do: r, else: r - @i64_mod

    []
    |> add_if(z > @i64_min, Muro.Word.lit(:i64, z - 1))
    |> add_if(z < @i64_max, Muro.Word.lit(:i64, z + 1))
    |> add_if(z not in [-1, 0, 1], Muro.Word.lit(:i64, 0))
  end

  def word_lit_perturbations(kind, n) do
    max_w = word_max(kind)

    []
    |> add_if(n > 0, {:word, {:lit, kind, n - 1}, []})
    |> add_if(n < max_w, {:word, {:lit, kind, n + 1}, []})
    |> add_if(n > 1, {:word, {:lit, kind, 0}, []})
  end

  defp word_max(:u8), do: 255
  defp word_max(:u32), do: 4_294_967_295
  defp word_max(:u64), do: 18_446_744_073_709_551_615

  defp match_form?({tag, _, _, _, _}) when tag in [:mdata, :mwbool, :mopt, :matom, :munit],
    do: true

  defp match_form?({:mnat, _, _, _, _, _, _}), do: true
  defp match_form?({:memp, _, _, _}), do: true
  defp match_form?(_), do: false

  defp pair_form?({:pair, _, _}), do: true
  defp pair_form?(_), do: false

  defp data_type?(ty, book) do
    case elem(named_spine(ty), 0) do
      {:var, n} -> Enum.any?(book, &(Map.get(&1, :kind) == :data and Map.get(&1, :name) == n))
      _ -> false
    end
  end

  defp resolve_alias(aliases, ty), do: resolve_alias(aliases, ty, MapSet.new())

  defp resolve_alias(aliases, {:var, n}, seen) do
    if n in seen do
      {:var, n}
    else
      case Map.fetch(aliases, n) do
        {:ok, target} when target != {:var, n} ->
          resolve_alias(aliases, target, MapSet.put(seen, n))

        _ ->
          {:var, n}
      end
    end
  end

  defp resolve_alias(aliases, {:app, _, _} = ty, seen) do
    case named_spine(ty) do
      {{:var, n}, args} ->
        if n in seen do
          ty
        else
          case Map.fetch(aliases, n) do
            {:ok, target} ->
              case beta_apply_alias(target, args) do
                {:ok, expanded} -> resolve_alias(aliases, expanded, MapSet.put(seen, n))
                :no -> ty
              end

            :error ->
              ty
          end
        end

      _ ->
        ty
    end
  end

  defp resolve_alias(_aliases, ty, _seen), do: ty

  defp beta_apply_alias({:lam, _, _, x, body}, [arg | rest]) do
    substituted = if x == "_", do: body, else: subst_name(body, x, arg)
    beta_apply_alias_rest(substituted, rest)
  end

  defp beta_apply_alias(_, _), do: :no

  defp beta_apply_alias_rest(term, []), do: {:ok, term}

  defp beta_apply_alias_rest({:lam, _, _, x, body}, [arg | rest]) do
    substituted = if x == "_", do: body, else: subst_name(body, x, arg)
    beta_apply_alias_rest(substituted, rest)
  end

  defp beta_apply_alias_rest(term, args), do: {:ok, apply_head(term, args)}

  defp pairs(n) when n < 2, do: []

  defp pairs(n) do
    for i <- 0..(n - 2), j <- (i + 1)..(n - 1), do: {i, j}
  end

  defp swap_term({:mnat, e, x, p, z, y, s}, 0, 1), do: {:mnat, e, x, p, s, y, z}

  defp swap_term({tag, e, x, p, bs}, i, j) when tag in [:mwbool, :mopt] do
    {tag, e, x, p, swap_branch_bodies(bs, i, j)}
  end

  defp swap_term({:mdata, e, x, p, bs}, i, j) do
    {:mdata, e, x, p, swap_branch_bodies(bs, i, j)}
  end

  defp swap_term({:matom, e, x, p, bs}, i, j) do
    {:matom, e, x, p, swap_branch_bodies(bs, i, j)}
  end

  defp swap_branch_bodies(bs, i, j) do
    bi = Enum.at(bs, i)
    bj = Enum.at(bs, j)

    bs
    |> List.replace_at(i, put_body(bi, body_of(bj)))
    |> List.replace_at(j, put_body(bj, body_of(bi)))
  end

  defp body_of({_, body}), do: body
  defp body_of({_, _, body}), do: body
  defp put_body({n, _}, body), do: {n, body}
  defp put_body({n, binders, _}, body), do: {n, binders, body}

  defp add_replace_rec(acc, {:mnat, _, _, _, z, _, s} = t, span, st) do
    rec_on(acc, t, span, st, [z, s])
  end

  defp add_replace_rec(acc, {tag, _, _, _, bs} = t, span, st) when tag in [:mwbool, :mopt] do
    rec_on(acc, t, span, st, Enum.map(bs, fn {_, _, body} -> body end))
  end

  defp add_replace_rec(acc, {:mdata, _, _, _, bs} = t, span, st) do
    rec_on(acc, t, span, st, Enum.map(bs, fn {_, _, body} -> body end))
  end

  defp add_replace_rec(acc, {:matom, _, _, _, bs} = t, span, st) do
    rec_on(acc, t, span, st, Enum.map(bs, fn {_, body} -> body end))
  end

  defp rec_on(acc, term, span, st, bodies) do
    base = Enum.find_index(bodies, fn b -> not mentions_any?(b, st.block) end)

    if base == nil do
      acc
    else
      base_body = Enum.at(bodies, base)

      Enum.with_index(bodies)
      |> Enum.reduce(acc, fn {body, i}, acc ->
        if i != base and mentions_any?(body, st.block) and body != base_body do
          swapped = put_arm(term, i, base_body)

          push(
            acc,
            st,
            span,
            "replace_rec_arm",
            term,
            swapped,
            replace_at(st.root, st.path, swapped)
          )
        else
          acc
        end
      end)
    end
  end

  defp put_arm({:mnat, e, x, p, _z, y, s}, 0, body), do: {:mnat, e, x, p, body, y, s}
  defp put_arm({:mnat, e, x, p, z, y, _}, 1, body), do: {:mnat, e, x, p, z, y, body}

  defp put_arm({tag, e, x, p, bs}, i, body) when tag in [:mwbool, :mopt] do
    {tag, e, x, p, List.update_at(bs, i, fn {c, binders, _} -> {c, binders, body} end)}
  end

  defp put_arm({:mdata, e, x, p, bs}, i, body) do
    {:mdata, e, x, p, List.update_at(bs, i, fn {c, binders, _} -> {c, binders, body} end)}
  end

  defp put_arm({:matom, e, x, p, bs}, i, body) do
    {:matom, e, x, p, List.update_at(bs, i, fn {n, _} -> {n, body} end)}
  end

  defp add_replace_ctor(acc, term, span, st) do
    if st.result and ctor_form?(term, st) do
      term
      |> other_ctors(st)
      |> Enum.reduce(acc, fn built, acc ->
        if built == term do
          acc
        else
          push(acc, st, span, "replace_ctor", term, built, replace_at(st.root, st.path, built))
        end
      end)
    else
      acc
    end
  end

  defp ctor_form?(:ze, _st), do: true
  defp ctor_form?({:su, _}, _st), do: true

  defp ctor_form?(term, st) do
    {head, _} = named_spine(term)

    case head do
      {:var, n} -> ctor?(st.named, n) and not local?(st.env, n)
      _ -> false
    end
  end

  defp other_ctors(:ze, st), do: suc_fills(st)
  defp other_ctors({:su, _}, _st), do: [:ze]

  defp other_ctors(term, st) do
    {{:var, name}, _} = named_spine(term)

    case ctor_entry(st.named, name) do
      nil ->
        []

      {data, _} ->
        case unify_expected(data, term, st) do
          {:ok, subst} ->
            data.ctors
            |> Enum.reject(&(&1.name == name))
            |> Enum.flat_map(&fills_for(&1, subst, st))

          :no ->
            []
        end
    end
  end

  defp suc_fills(st) do
    for filler <- fillers(:nat, st), do: {:su, filler}
  end

  defp fills_for(ctor, subst, st) do
    {doms, _} = peel_pi(ctor.type)
    doms = Enum.map(doms, &apply_subst(&1, subst))

    case fill_product(doms, st) do
      [] ->
        []

      combos ->
        Enum.map(combos, &apply_ctor(ctor.name, &1))
    end
  end

  defp fill_product([], _st), do: [[]]

  defp fill_product([ty | rest], st) do
    fs = fillers(ty, st)

    if fs == [] do
      []
    else
      for f <- fs, tail <- fill_product(rest, st), do: [f | tail]
    end
  end

  defp apply_ctor(name, []), do: {:var, name}

  defp apply_ctor(name, [a | as]),
    do: Enum.reduce(as, {:app, {:var, name}, a}, fn x, f -> {:app, f, x} end)

  defp add_replace_var(acc, {:var, name} = term, span, st) do
    case lookup_ty(st.env, name) do
      :unknown ->
        acc

      nil ->
        acc

      ty ->
        alts = var_alts(name, ty, st)

        Enum.reduce(alts, acc, fn alt, acc ->
          push(acc, st, span, "replace_var", term, alt, replace_at(st.root, st.path, alt))
        end)
    end
  end

  defp var_alts(name, ty, st) do
    vars =
      st.env
      |> Enum.reverse()
      |> Enum.flat_map(fn
        {^name, _} ->
          []

        {_n, :unknown} ->
          []

        {n, nty} ->
          if types_conv?(ty, nty, st) == :yes, do: [{:var, n}], else: []
      end)

    vars ++ Enum.filter(nullaries(ty, st), &(&1 != {:var, name}))
  end

  defp add_replace_call(acc, term, span, st) do
    {head, args} = named_spine(term)

    case call_head(head, st) do
      {:def, name} ->
        case declared_type(st.named, name, st.def_mode) do
          nil ->
            acc

          ty ->
            st.earlier
            |> Enum.reduce(acc, fn g, acc ->
              if g.name != name and types_conv?(ty, g.type, %{st | env: []}) == :yes do
                built = apply_ctor(g.name, args)

                push(
                  acc,
                  st,
                  span,
                  "replace_call",
                  term,
                  built,
                  replace_at(st.root, st.path, built)
                )
              else
                acc
              end
            end)
        end

      _ ->
        acc
    end
  end

  defp add_swap_args(acc, term, span, st) do
    {head, args} = named_spine(term)

    if length(args) < 2 or call_head(head, st) in [:ctor, :other] do
      acc
    else
      case head_type(head, st) do
        nil ->
          acc

        :fuel ->
          acc

        ty ->
          Enum.reduce(pairs(length(args)), acc, fn {i, j}, acc ->
            swap_one(acc, term, span, st, args, ty, i, j)
          end)
      end
    end
  end

  defp swap_one(acc, term, span, st, args, ty, i, j) do
    ai = Enum.at(args, i)
    aj = Enum.at(args, j)

    if ai == aj do
      acc
    else
      case {pure_domain(ty, i, st), pure_domain(ty, j, st)} do
        {{:ok, di}, {:ok, dj}} ->
          if Check.conv(st.db, di, dj, st.fuel) == :ok do
            swapped = apply_head(elem(named_spine(term), 0), swap_at(args, i, j))
            push(acc, st, span, "swap_args", term, swapped, replace_at(st.root, st.path, swapped))
          else
            acc
          end

        _ ->
          acc
      end
    end
  end

  defp swap_at(args, i, j) do
    ai = Enum.at(args, i)
    aj = Enum.at(args, j)

    args
    |> List.replace_at(i, aj)
    |> List.replace_at(j, ai)
  end

  defp apply_head(head, []), do: head

  defp apply_head(head, [a | as]),
    do: Enum.reduce(as, {:app, head, a}, fn x, f -> {:app, f, x} end)

  defp call_head({:var, n}, st) do
    cond do
      local?(st.env, n) -> {:local, n}
      ctor?(st.named, n) -> :ctor
      true -> {:def, n}
    end
  end

  defp call_head(_, _), do: :other

  defp head_type(head, st) do
    case call_head(head, st) do
      {:local, n} ->
        case lookup_ty(st.env, n) do
          nil -> nil
          :unknown -> nil
          ty -> ty
        end

      {:def, n} ->
        declared_type(st.named, n, st.def_mode)

      _ ->
        nil
    end
  end

  # The domain of argument `index`, shifted back to the call's context.
  # A domain that mentions an earlier argument is not swappable.
  defp pure_domain(named_ty, index, st) do
    with {:ok, dbty} <- Ast.to_db(named_ty, env_names(st.env), st.scope),
         {:ok, dom} <- peel_domain(dbty, index, st.db, st.fuel) do
      if depends_on_earlier?(dom, index), do: :no, else: {:ok, shift_down(dom, index)}
    else
      {:error, msg} -> if Check.out_of_fuel?(msg), do: :fuel, else: :no
      :no -> :no
      _ -> :no
    end
  end

  defp depends_on_earlier?(_term, 0), do: false

  defp depends_on_earlier?(term, n) when n > 0 do
    try do
      Muro.Subst.ren(fn i -> if i < n, do: throw(:hit), else: i end, term)
      false
    catch
      :hit -> true
    end
  end

  defp shift_down(term, 0), do: term

  defp shift_down(term, n) when n > 0 do
    Muro.Subst.ren(fn i -> i - n end, term)
  end

  defp peel_domain(ty, 0, book, fuel) do
    case Check.reduce(book, ty, fuel) do
      {:ok, {:pi, _, a, _, _}} -> {:ok, a}
      {:ok, _} -> :no
      {:error, _} = err -> err
    end
  end

  defp peel_domain(ty, n, book, fuel) when n > 0 do
    case Check.reduce(book, ty, fuel) do
      {:ok, {:pi, _, _, _, b}} -> peel_domain(b, n - 1, book, fuel)
      {:ok, _} -> :no
      {:error, _} = err -> err
    end
  end

  # -- types, ctors, fillers --------------------------------------------------

  defp fillers(ty, st) do
    vars =
      st.env
      |> Enum.reverse()
      |> Enum.flat_map(fn
        {_n, :unknown} -> []
        {n, nty} -> if types_conv?(ty, nty, st) == :yes, do: [{:var, n}], else: []
      end)

    vars ++ nullaries(ty, st)
  end

  defp nullaries(ty, st) do
    base =
      []
      |> add_if(types_conv?(ty, :nat, st) == :yes, :ze)
      |> add_if(types_conv?(ty, :unit, st) == :yes, :one)

    ctors =
      for %{kind: :data, ctors: cs} = data <- st.named,
          c <- cs,
          {doms, result} = peel_pi(c.type),
          doms == [],
          types_conv?(ty, result, st) == :yes do
        _ = data
        {:var, c.name}
      end

    base ++ ctors
  end

  defp add_if(list, true, item), do: list ++ [item]
  defp add_if(list, false, _), do: list

  defp types_conv?(a, a, _st), do: :yes

  defp types_conv?(a, b, st) do
    with {:ok, da} <- Ast.to_db(a, env_names(st.env), st.scope),
         {:ok, db} <- Ast.to_db(b, env_names(st.env), st.scope) do
      case Check.conv(st.db, da, db, st.fuel) do
        :ok -> :yes
        {:error, msg} -> if Check.out_of_fuel?(msg), do: :fuel, else: :no
      end
    else
      _ -> :no
    end
  end

  defp unify_expected(data, term, st) do
    if st.expected in [:unknown, nil] do
      :no
    else
      expected = resolve_alias(st.spec_aliases, st.expected)
      {_, result} = peel_pi(ctor_type_of(term, data))
      unify_app(result, expected, %{})
    end
  end

  defp ctor_type_of(term, data) do
    {:var, name} = elem(named_spine(term), 0)
    Enum.find(data.ctors, &(&1.name == name)).type
  end

  defp unify_app(a, b, subst) do
    {h1, args1} = named_spine(a)
    {h2, args2} = named_spine(b)

    if h1 == h2 and length(args1) == length(args2) do
      Enum.reduce_while(Enum.zip(args1, args2), subst, fn {x, y}, subst ->
        case bind_arg(x, y, subst) do
          {:ok, subst} -> {:cont, subst}
          :no -> {:halt, :no}
        end
      end)
      |> case do
        :no -> :no
        subst -> {:ok, subst}
      end
    else
      :no
    end
  end

  defp bind_arg({:var, n}, y, subst) do
    case Map.fetch(subst, n) do
      {:ok, ^y} -> {:ok, subst}
      {:ok, _} -> :no
      :error -> {:ok, Map.put(subst, n, y)}
    end
  end

  defp bind_arg(x, y, subst) when x == y, do: {:ok, subst}

  defp bind_arg(x, y, subst) do
    {h1, a1} = named_spine(x)
    {h2, a2} = named_spine(y)

    if h1 == h2 and a1 != [] and length(a1) == length(a2) do
      unify_app(x, y, subst)
    else
      :no
    end
  end

  defp ctor_field_types(book, cname, scrut) do
    case ctor_entry(book, cname) do
      nil ->
        :no

      {_data, ctor} ->
        if scrut in [:unknown, nil] do
          :no
        else
          {doms, result} = peel_pi(ctor.type)

          case unify_app(result, scrut, %{}) do
            {:ok, subst} -> {:ok, Enum.map(doms, &apply_subst(&1, subst))}
            :no -> :no
          end
        end
    end
  end

  defp word_ctor("wtrue", _), do: {:word, true, []}
  defp word_ctor("wfalse", _), do: {:word, false, []}
  defp word_ctor("wnone", _), do: {:word, :none, []}
  defp word_ctor("wsome", [n]), do: {:word, :some, [{:var, n}]}
  defp word_ctor(name, binders), do: ctor_term(name, binders)

  defp word_arm_env(st, "wsome", [n]) do
    [{n, :unknown} | st.env]
  end

  defp word_arm_env(st, _cname, _binders), do: st.env

  defp arm_env(st, cname, binders, scrut) do
    types =
      case ctor_field_types(st.named, cname, scrut) do
        {:ok, ts} when length(ts) == length(binders) -> ts
        _ -> List.duplicate(:unknown, length(binders))
      end

    extra = binders |> Enum.zip(types) |> Enum.reverse()
    extra ++ st.env
  end

  defp peel_pi(t), do: peel_pi(t, [])
  defp peel_pi({:pi, _, a, _, b}, acc), do: peel_pi(b, acc ++ [a])
  defp peel_pi(t, acc), do: {acc, t}

  defp apply_subst(t, subst), do: apply_subst(t, subst, MapSet.new())

  defp apply_subst({:var, n}, subst, bound) do
    if n in bound, do: {:var, n}, else: Map.get(subst, n, {:var, n})
  end

  defp apply_subst({:lam, q, a, x, b}, subst, bound) do
    {:lam, q, apply_subst(a, subst, bound), x, apply_subst(b, subst, MapSet.put(bound, x))}
  end

  defp apply_subst({:pi, q, a, x, b}, subst, bound) do
    {:pi, q, apply_subst(a, subst, bound), x, apply_subst(b, subst, MapSet.put(bound, x))}
  end

  defp apply_subst({:pathp, x, ty, a, b}, subst, bound) do
    {:pathp, x, apply_subst(ty, subst, MapSet.put(bound, x)), apply_subst(a, subst, bound),
     apply_subst(b, subst, bound)}
  end

  defp apply_subst({:plam, x, t}, subst, bound) do
    {:plam, x, apply_subst(t, subst, MapSet.put(bound, x))}
  end

  defp apply_subst({:coe, r, s, i, a, e}, subst, bound) do
    {:coe, apply_subst(r, subst, bound), apply_subst(s, subst, bound), i,
     apply_subst(a, subst, MapSet.put(bound, i)), apply_subst(e, subst, bound)}
  end

  defp apply_subst({:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, subst, bound) do
    {:hcom, apply_subst(r, subst, bound), apply_subst(s, subst, bound), j,
     apply_subst(a, subst, MapSet.put(bound, j)), apply_subst(x, subst, bound), k0,
     apply_subst(u0, subst, MapSet.put(bound, k0)), k1,
     apply_subst(u1, subst, MapSet.put(bound, k1)), jc,
     apply_subst(c, subst, MapSet.put(bound, jc))}
  end

  defp apply_subst({:letp, e, a, b, t}, subst, bound) do
    {:letp, apply_subst(e, subst, bound), a, b,
     apply_subst(t, subst, bound |> MapSet.put(a) |> MapSet.put(b))}
  end

  defp apply_subst({:rwt, eq, x, p, t}, subst, bound) do
    {:rwt, apply_subst(eq, subst, bound), x, apply_subst(p, subst, MapSet.put(bound, x)),
     apply_subst(t, subst, bound)}
  end

  defp apply_subst(t, subst, bound) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&apply_subst(&1, subst, bound)) |> List.to_tuple()
  end

  defp apply_subst(t, subst, bound) when is_list(t),
    do: Enum.map(t, &apply_subst(&1, subst, bound))

  defp apply_subst(t, _, _), do: t

  defp motive_type(p, x, arg), do: subst_name(p, x, arg)

  defp subst_name(t, name, rep), do: subst_name(t, name, rep, MapSet.new())

  defp subst_name({:var, n}, n, rep, bound) do
    if n in bound, do: {:var, n}, else: rep
  end

  defp subst_name({:lam, q, a, x, b}, name, rep, bound) do
    {:lam, q, subst_name(a, name, rep, bound), x, subst_name(b, name, rep, MapSet.put(bound, x))}
  end

  defp subst_name({:pi, q, a, x, b}, name, rep, bound) do
    {:pi, q, subst_name(a, name, rep, bound), x, subst_name(b, name, rep, MapSet.put(bound, x))}
  end

  defp subst_name({tag, e, x, p, bs}, name, rep, bound) when tag in [:mwbool, :mopt] do
    {tag, subst_name(e, name, rep, bound), x, subst_name(p, name, rep, MapSet.put(bound, x)),
     Enum.map(bs, fn
       {c, binders, body} when is_list(binders) ->
         bbound = Enum.reduce(binders, bound, &MapSet.put(&2, &1))
         {c, binders, subst_name(body, name, rep, bbound)}

       {c, ar, body} ->
         {c, ar, subst_name(body, name, rep, bound)}
     end)}
  end

  defp subst_name({:mnat, e, x, p, z, y, s}, name, rep, bound) do
    {:mnat, subst_name(e, name, rep, bound), x, subst_name(p, name, rep, MapSet.put(bound, x)),
     subst_name(z, name, rep, bound), y, subst_name(s, name, rep, MapSet.put(bound, y))}
  end

  defp subst_name({:mdata, e, x, p, bs}, name, rep, bound) do
    {:mdata, subst_name(e, name, rep, bound), x, subst_name(p, name, rep, MapSet.put(bound, x)),
     Enum.map(bs, fn {c, binders, body} ->
       bbound = Enum.reduce(binders, bound, &MapSet.put(&2, &1))
       {c, binders, subst_name(body, name, rep, bbound)}
     end)}
  end

  defp subst_name({:matom, e, x, p, bs}, name, rep, bound) do
    {:matom, subst_name(e, name, rep, bound), x, subst_name(p, name, rep, MapSet.put(bound, x)),
     Enum.map(bs, fn {aname, body} -> {aname, subst_name(body, name, rep, bound)} end)}
  end

  defp subst_name({:munit, e, x, p, u}, name, rep, bound) do
    {:munit, subst_name(e, name, rep, bound), x, subst_name(p, name, rep, MapSet.put(bound, x)),
     subst_name(u, name, rep, bound)}
  end

  defp subst_name({:memp, e, x, p}, name, rep, bound) do
    {:memp, subst_name(e, name, rep, bound), x, subst_name(p, name, rep, MapSet.put(bound, x))}
  end

  defp subst_name({:letp, e, a, b, t}, name, rep, bound) do
    {:letp, subst_name(e, name, rep, bound), a, b,
     subst_name(t, name, rep, bound |> MapSet.put(a) |> MapSet.put(b))}
  end

  defp subst_name({:rwt, eq, x, p, t}, name, rep, bound) do
    {:rwt, subst_name(eq, name, rep, bound), x, subst_name(p, name, rep, MapSet.put(bound, x)),
     subst_name(t, name, rep, bound)}
  end

  defp subst_name({:pathp, x, ty, a, b}, name, rep, bound) do
    {:pathp, x, subst_name(ty, name, rep, MapSet.put(bound, x)), subst_name(a, name, rep, bound),
     subst_name(b, name, rep, bound)}
  end

  defp subst_name({:plam, x, t}, name, rep, bound) do
    {:plam, x, subst_name(t, name, rep, MapSet.put(bound, x))}
  end

  defp subst_name({:coe, r, s, i, a, e}, name, rep, bound) do
    {:coe, subst_name(r, name, rep, bound), subst_name(s, name, rep, bound), i,
     subst_name(a, name, rep, MapSet.put(bound, i)), subst_name(e, name, rep, bound)}
  end

  defp subst_name({:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, name, rep, bound) do
    {:hcom, subst_name(r, name, rep, bound), subst_name(s, name, rep, bound), j,
     subst_name(a, name, rep, MapSet.put(bound, j)), subst_name(x, name, rep, bound), k0,
     subst_name(u0, name, rep, MapSet.put(bound, k0)), k1,
     subst_name(u1, name, rep, MapSet.put(bound, k1)), jc,
     subst_name(c, name, rep, MapSet.put(bound, jc))}
  end

  defp subst_name(t, name, rep, bound) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&subst_name(&1, name, rep, bound)) |> List.to_tuple()
  end

  defp subst_name(t, name, rep, bound) when is_list(t) do
    Enum.map(t, &subst_name(&1, name, rep, bound))
  end

  defp subst_name(t, _, _, _), do: t

  defp mentions_any?(term, names), do: mentions_any?(term, names, MapSet.new())

  defp mentions_any?({:var, n}, names, bound), do: n in names and n not in bound

  defp mentions_any?({:lam, _, a, x, b}, names, bound) do
    mentions_any?(a, names, bound) or mentions_any?(b, names, MapSet.put(bound, x))
  end

  defp mentions_any?({:pi, _, a, x, b}, names, bound) do
    mentions_any?(a, names, bound) or mentions_any?(b, names, MapSet.put(bound, x))
  end

  defp mentions_any?({:mnat, e, x, p, z, y, s}, names, bound) do
    mentions_any?(e, names, bound) or mentions_any?(p, names, MapSet.put(bound, x)) or
      mentions_any?(z, names, bound) or mentions_any?(s, names, MapSet.put(bound, y))
  end

  defp mentions_any?({tag, e, x, p, bs}, names, bound) when tag in [:mwbool, :mopt] do
    mentions_any?(e, names, bound) or mentions_any?(p, names, MapSet.put(bound, x)) or
      Enum.any?(bs, fn
        {_, binders, body} when is_list(binders) ->
          bound = Enum.reduce(binders, bound, &MapSet.put(&2, &1))
          mentions_any?(body, names, bound)

        {_, _, body} ->
          mentions_any?(body, names, bound)
      end)
  end

  defp mentions_any?({:mdata, e, x, p, bs}, names, bound) do
    mentions_any?(e, names, bound) or mentions_any?(p, names, MapSet.put(bound, x)) or
      Enum.any?(bs, fn {_, binders, body} ->
        bound = Enum.reduce(binders, bound, &MapSet.put(&2, &1))
        mentions_any?(body, names, bound)
      end)
  end

  defp mentions_any?({:matom, e, x, p, bs}, names, bound) do
    mentions_any?(e, names, bound) or mentions_any?(p, names, MapSet.put(bound, x)) or
      Enum.any?(bs, fn {_, body} -> mentions_any?(body, names, bound) end)
  end

  defp mentions_any?({:munit, e, x, p, u}, names, bound) do
    mentions_any?(e, names, bound) or mentions_any?(p, names, MapSet.put(bound, x)) or
      mentions_any?(u, names, bound)
  end

  defp mentions_any?({:memp, e, x, p}, names, bound) do
    mentions_any?(e, names, bound) or mentions_any?(p, names, MapSet.put(bound, x))
  end

  defp mentions_any?({:letp, e, a, b, t}, names, bound) do
    mentions_any?(e, names, bound) or
      mentions_any?(t, names, bound |> MapSet.put(a) |> MapSet.put(b))
  end

  defp mentions_any?({:rwt, eq, x, p, t}, names, bound) do
    mentions_any?(eq, names, bound) or mentions_any?(p, names, MapSet.put(bound, x)) or
      mentions_any?(t, names, bound)
  end

  defp mentions_any?({:pathp, x, ty, a, b}, names, bound) do
    mentions_any?(ty, names, MapSet.put(bound, x)) or mentions_any?(a, names, bound) or
      mentions_any?(b, names, bound)
  end

  defp mentions_any?({:plam, x, t}, names, bound) do
    mentions_any?(t, names, MapSet.put(bound, x))
  end

  defp mentions_any?({:coe, r, s, i, a, e}, names, bound) do
    mentions_any?(r, names, bound) or mentions_any?(s, names, bound) or
      mentions_any?(a, names, MapSet.put(bound, i)) or mentions_any?(e, names, bound)
  end

  defp mentions_any?({:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, names, bound) do
    mentions_any?(r, names, bound) or mentions_any?(s, names, bound) or
      mentions_any?(a, names, MapSet.put(bound, j)) or mentions_any?(x, names, bound) or
      mentions_any?(u0, names, MapSet.put(bound, k0)) or
      mentions_any?(u1, names, MapSet.put(bound, k1)) or
      mentions_any?(c, names, MapSet.put(bound, jc))
  end

  defp mentions_any?(t, names, bound) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.any?(&mentions_any?(&1, names, bound))
  end

  defp mentions_any?(t, names, bound) when is_list(t) do
    Enum.any?(t, &mentions_any?(&1, names, bound))
  end

  defp mentions_any?(_, _, _), do: false

  defp local?(env, n), do: Enum.any?(env, fn {name, _} -> name == n end)

  defp lookup_ty(env, n) do
    case Enum.find(env, fn {name, _} -> name == n end) do
      {_, ty} -> ty
      nil -> nil
    end
  end

  defp declared_type(book, name, :run) do
    case Enum.find(book, &(Map.get(&1, :name) == name and run_def?(&1))) do
      nil -> nil
      d -> d.type
    end
  end

  defp declared_type(book, name, :evidence) do
    case Enum.find(book, &(Map.get(&1, :name) == name and (run_def?(&1) or evidence_def?(&1)))) do
      nil -> nil
      d -> d.type
    end
  end

  defp ctor?(book, name), do: ctor_entry(book, name) != nil

  defp ctor_entry(book, name) do
    Enum.find_value(book, fn
      %{kind: :data, ctors: ctors} = data ->
        case Enum.find(ctors, &(&1.name == name)) do
          nil -> nil
          c -> {data, c}
        end

      _ ->
        nil
    end)
  end

  defp ctor_term(name, []), do: {:var, name}

  defp ctor_term(name, binders) do
    Enum.reduce(binders, {:var, name}, fn b, f -> {:app, f, {:var, b}} end)
  end

  defp scrut_type({:var, n}, env) do
    case lookup_ty(env, n) do
      nil -> :unknown
      ty -> ty
    end
  end

  defp scrut_type(:ze, _), do: :nat
  defp scrut_type({:su, _}, _), do: :nat
  defp scrut_type(_, _), do: :unknown

  defp named_spine(t), do: named_spine(t, [])
  defp named_spine({:app, f, a}, acc), do: named_spine(f, [a | acc])
  defp named_spine(h, acc), do: {h, acc}

  defp env_names(env), do: Enum.map(env, &elem(&1, 0))

  # -- emit a candidate -------------------------------------------------------

  defp push(acc, st, span, op, before, later, new_body) do
    push_with_env(acc, st, st.env, span, op, before, later, new_body)
  end

  defp push_with_env(
         {_rev, count, _seen} = acc,
         %{max: max} = _st,
         _env,
         _span,
         _op,
         _before,
         _after,
         _body
       )
       when is_integer(max) and count >= max do
    acc
  end

  defp push_with_env(
         {rev, count, seen} = acc,
         st,
         env,
         span,
         op,
         before,
         later,
         new_body
       ) do
    loc = loc_text(st.file, focus_loc(span, st.fallback))

    cond do
      before == later or new_body == st.root ->
        acc

      st.evidence and new_body in seen ->
        acc

      true ->
        next_count = count + 1

        mutant = %{
          id: "#{st.def_name}##{next_count}",
          def: st.def_name,
          operator: op,
          location: loc,
          before_named: before,
          after_named: later,
          show_env: env,
          named_body: new_body,
          index: st.index,
          deps: st.deps,
          dep_upstreams: st.dep_upstreams,
          discard: nil,
          killed_by: []
        }

        seen1 = if st.evidence, do: MapSet.put(seen, new_body), else: seen
        {[mutant | rev], next_count, seen1}
    end
  end

  defp materialize_mutants(mutants, scope) do
    Enum.map(mutants, fn m ->
      db_body =
        case Ast.to_db(m.named_body, [], scope) do
          {:ok, t} -> t
          _ -> :error
        end

      m
      |> Map.put(:before, show_term(m.before_named, m.show_env, scope))
      |> Map.put(:after, show_term(m.after_named, m.show_env, scope))
      |> Map.put(:db_body, db_body)
      |> Map.drop([:before_named, :after_named, :show_env, :named_body])
    end)
  end

  defp focus_loc({loc, _}, _fallback) when is_tuple(loc), do: line_col(loc)
  defp focus_loc(_, fallback), do: fallback

  defp show_term(named, env, scope) do
    names = env_names(env)

    case Ast.to_db(named, names, scope) do
      {:ok, db} -> db |> Print.term(names) |> String.replace(~r/[\r\n]+/, " ")
      _ -> "?"
    end
  end

  defp replace_at(_term, [], new), do: new

  defp replace_at(term, [i | is], new) do
    kids = Ast.children(term)
    kids = List.replace_at(kids, i, replace_at(Enum.at(kids, i), is, new))
    rebuild(term, kids)
  end

  defp rebuild({:su, _}, [a]), do: {:su, a}
  defp rebuild({:stream, _}, [a]), do: {:stream, a}
  defp rebuild({:always, _, _, _}, [a, p, s]), do: {:always, a, p, s}
  defp rebuild({:bisim, _, _}, [a, b]), do: {:bisim, a, b}
  defp rebuild({:unf, _, _}, [a, b]), do: {:unf, a, b}
  defp rebuild({:ucons, _}, [a]), do: {:ucons, a}
  defp rebuild({:pi, q, _, x, _}, [a, b]), do: {:pi, q, a, x, b}
  defp rebuild({:lam, q, _, x, _}, [a, b]), do: {:lam, q, a, x, b}
  defp rebuild({:app, _, _}, [a, b]), do: {:app, a, b}
  defp rebuild({:prod, _, _}, [a, b]), do: {:prod, a, b}
  defp rebuild({:pair, _, _}, [a, b]), do: {:pair, a, b}
  defp rebuild({:letp, _, x, y, _}, [e, b]), do: {:letp, e, x, y, b}
  defp rebuild({:idt, _, _, _}, [ty, a, b]), do: {:idt, ty, a, b}
  defp rebuild({:rwt, _, x, _, _}, [e, p, t]), do: {:rwt, e, x, p, t}
  defp rebuild({:pathp, x, _, _, _}, [ty, a, b]), do: {:pathp, x, ty, a, b}
  defp rebuild({:plam, x, _}, [t]), do: {:plam, x, t}
  defp rebuild({:papp, _, _}, [p, r]), do: {:papp, p, r}
  defp rebuild({:coe, _, _, i, _, _}, [r, s, a, e]), do: {:coe, r, s, i, a, e}

  defp rebuild({:hcom, _, _, j, _, _, k0, _, k1, _, jc, _}, [r, s, a, x, u0, u1, c]),
    do: {:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}

  defp rebuild({:trunc, _}, [a]), do: {:trunc, a}
  defp rebuild({:tinc, _}, [a]), do: {:tinc, a}
  defp rebuild({:tsquash, _, _, _}, [x, y, r]), do: {:tsquash, x, y, r}
  defp rebuild({:trec, _, _, _, _, _}, [a, b, h, f, e]), do: {:trec, a, b, h, f, e}
  defp rebuild({:quot, _, _}, [a, r]), do: {:quot, a, r}
  defp rebuild({:qcls, _}, [a]), do: {:qcls, a}
  defp rebuild({:qeq, _, _, _, _}, [a, b, rel, r]), do: {:qeq, a, b, rel, r}
  defp rebuild({:qsquash, _, _, _}, [p, q, r]), do: {:qsquash, p, q, r}

  defp rebuild({:qind, _, _, _, _, _, _, _}, [a, r, b, h, f, resp, e]),
    do: {:qind, a, r, b, h, f, resp, e}

  defp rebuild({:ann, _, _}, [e, a]), do: {:ann, e, a}
  defp rebuild({:mnat, _, x, _, _, y, _}, [e, p, z, s]), do: {:mnat, e, x, p, z, y, s}
  defp rebuild({:memp, _, x, _}, [e, p]), do: {:memp, e, x, p}
  defp rebuild({:munit, _, x, _, _}, [e, p, u]), do: {:munit, e, x, p, u}

  defp rebuild({:matom, _, x, _, bs}, kids) do
    [e, p | bodies] = kids
    bs = Enum.zip(bs, bodies) |> Enum.map(fn {{n, _}, b} -> {n, b} end)
    {:matom, e, x, p, bs}
  end

  defp rebuild({tag, _, x, _, bs}, kids) when tag in [:mwbool, :mopt] do
    [e, p | bodies] = kids
    bs = Enum.zip(bs, bodies) |> Enum.map(fn {{c, bind, _}, b} -> {c, bind, b} end)
    {tag, e, x, p, bs}
  end

  defp rebuild({:mdata, _, x, _, bs}, kids) do
    [e, p | bodies] = kids
    bs = Enum.zip(bs, bodies) |> Enum.map(fn {{c, bind, _}, b} -> {c, bind, b} end)
    {:mdata, e, x, p, bs}
  end

  defp rebuild({:tensor, _, _}, [a, b]), do: {:tensor, a, b}
  defp rebuild({:addi, _, _}, [a, b]), do: {:addi, a, b}
  defp rebuild({:muli, _, _}, [a, b]), do: {:muli, a, b}
  defp rebuild({:addt, _, _}, [a, b]), do: {:addt, a, b}
  defp rebuild({:toi64, _}, [a]), do: {:toi64, a}
  defp rebuild({:packi, _, _}, [a, b]), do: {:packi, a, b}
  defp rebuild({:word, op, _}, args), do: {:word, op, args}
  defp rebuild({:f32, op, _}, args), do: {:f32, op, args}
  defp rebuild({:nu, x, _}, [f]), do: {:nu, x, f}
  defp rebuild({:scat, _, _}, [a, b]), do: {:scat, a, b}
  defp rebuild({:slen, _}, [a]), do: {:slen, a}
  defp rebuild({:seq, _, _}, [a, b]), do: {:seq, a, b}
  defp rebuild({:bcat, _, _}, [a, b]), do: {:bcat, a, b}
  defp rebuild({:blen, _}, [a]), do: {:blen, a}
  defp rebuild({:beq, _, _}, [a, b]), do: {:beq, a, b}
  defp rebuild({:xlen, _}, [a]), do: {:xlen, a}
  defp rebuild({:xeq, _, _}, [a, b]), do: {:xeq, a, b}
  defp rebuild({:bsub, _, _, _}, [a, b, c]), do: {:bsub, a, b, c}
  defp rebuild({:bget, _, _}, [a, b]), do: {:bget, a, b}
  defp rebuild({:aget, _, _}, [a, b]), do: {:aget, a, b}
  defp rebuild({:bunc, _}, [a]), do: {:bunc, a}
  defp rebuild({:bfold, _, _, _, _}, [ty, z, f, s]), do: {:bfold, ty, z, f, s}
  defp rebuild({:afold, _, _, _, _}, [ty, z, f, s]), do: {:afold, ty, z, f, s}
  defp rebuild({:sbytes, _}, [a]), do: {:sbytes, a}
  defp rebuild({:btil, _, _}, [a, b]), do: {:btil, a, b}
  defp rebuild({:baft, _, _}, [a, b]), do: {:baft, a, b}
  defp rebuild({:bufty, _}, [e]), do: {:bufty, e}
  defp rebuild({:withbuf, _, _, _, _, _}, [e, n, init, r, f]), do: {:withbuf, e, n, init, r, f}
  defp rebuild({:buflen, _}, [b]), do: {:buflen, b}
  defp rebuild({:bufget, _, _}, [b, i]), do: {:bufget, b, i}
  defp rebuild({:bufset, _, _, _}, [b, i, v]), do: {:bufset, b, i, v}
  defp rebuild({:bufswap, _, _, _}, [b, i, v]), do: {:bufswap, b, i, v}

  # -- classify ---------------------------------------------------------------

  defp judge_all(mutants, db, fuel, conc, timeout_ms, on_mutant) do
    stream_opts =
      [
        ordered: true,
        timeout: timeout_ms || :infinity,
        max_concurrency: max(conc, 1)
      ] ++ if(is_integer(timeout_ms), do: [on_timeout: :kill_task], else: [])

    stream = Task.async_stream(mutants, &classify(&1, db, fuel), stream_opts)

    Stream.zip(mutants, stream)
    |> Enum.map(fn
      {_raw, {:ok, {m, meta}}} ->
        on_mutant.(m)
        {m, meta}

      {raw, {:exit, :timeout}} ->
        m = finish(raw, "timeout", nil, [])
        on_mutant.(m)
        {m, %{outcome: "timeout", direct_failed: MapSet.new(), direct_oof: MapSet.new()}}

      {_raw, {:exit, reason}} ->
        exit(reason)
    end)
  end

  defp classify(%{db_body: :error} = m, _db, _fuel) do
    {finish(m, "discarded", :type, []),
     %{outcome: "discarded", direct_failed: MapSet.new(), direct_oof: MapSet.new()}}
  end

  defp classify(m, db, fuel) do
    orig = Enum.at(db, m.index)
    mutant_def = %{orig | body: m.db_body}
    book = List.replace_at(db, m.index, mutant_def)

    checked =
      case Check.check_def(book, mutant_def, fuel) do
        {:graph, _, _, _} -> :ok
        other -> other
      end

    case checked do
      {:error, msg} ->
        cond do
          Check.out_of_fuel?(msg) ->
            {finish(m, "out_of_fuel", nil, []),
             %{outcome: "out_of_fuel", direct_failed: MapSet.new(), direct_oof: MapSet.new()}}

          termination?(msg) ->
            {finish(m, "discarded", :termination, []),
             %{outcome: "discarded", direct_failed: MapSet.new(), direct_oof: MapSet.new()}}

          true ->
            {finish(m, "discarded", :type, []),
             %{outcome: "discarded", direct_failed: MapSet.new(), direct_oof: MapSet.new()}}
        end

      :ok ->
        # The probe is a fraction of the re-check fuel. Out of fuel here is
        # not equivalence, so the mutant is re-checked at the full fuel.
        if equivalent?(db, orig.body, m.db_body, probe_fuel(fuel)) do
          {finish(m, "equivalent", nil, []),
           %{outcome: "equivalent", direct_failed: MapSet.new(), direct_oof: MapSet.new()}}
        else
          recheck(m, book, fuel)
        end
    end
  end

  defp recheck(m, book, fuel) do
    fails =
      Enum.flat_map(m.deps, fn dep ->
        d = Enum.at(book, dep.index)

        case Check.check_def(book, d, fuel) do
          :ok -> []
          {:graph, _, _, _} -> []
          {:error, msg} -> [{dep, msg}]
        end
      end)

    {oof, real} = Enum.split_with(fails, fn {_, msg} -> Check.out_of_fuel?(msg) end)
    direct_failed = MapSet.new(real, fn {dep, _} -> dep.name end)
    direct_oof = MapSet.new(oof, fn {dep, _} -> dep.name end)

    cond do
      real != [] ->
        killed = Enum.map(real, fn {dep, _} -> %{name: dep.name, location: dep.location} end)

        {finish(m, "killed", nil, killed),
         %{outcome: "killed", direct_failed: direct_failed, direct_oof: direct_oof}}

      oof != [] ->
        {finish(m, "out_of_fuel", nil, []),
         %{outcome: "out_of_fuel", direct_failed: direct_failed, direct_oof: direct_oof}}

      true ->
        {finish(m, "surviving", nil, []),
         %{outcome: "surviving", direct_failed: direct_failed, direct_oof: direct_oof}}
    end
  end

  # A quarter of the re-check fuel, and at least 1. Strictly smaller whenever
  # the re-check has room to be.
  defp probe_fuel(fuel) when fuel <= 1, do: fuel
  defp probe_fuel(fuel), do: max(div(fuel, 4), 1)

  # Stock conversion treats match branches by constructor position. When that
  # fails for a reason other than fuel, pair branches by constructor and ask
  # conversion again on the bodies. Fuel on the first comparison is not
  # equivalence.
  defp equivalent?(book, orig, mut, fuel) do
    case Check.conv(book, orig, mut, fuel) do
      :ok ->
        true

      {:error, msg} ->
        if Check.out_of_fuel?(msg), do: false, else: perm_eq?(book, orig, mut, fuel)
    end
  end

  defp perm_eq?(book, a, b, fuel) do
    case Check.conv(book, a, b, fuel) do
      :ok -> true
      {:error, msg} -> if Check.out_of_fuel?(msg), do: false, else: perm_struct?(book, a, b, fuel)
    end
  end

  defp perm_struct?(book, {:su, a}, {:su, b}, fuel), do: perm_eq?(book, a, b, fuel)

  defp perm_struct?(book, {:lam, q, a, _, t}, {:lam, q, a1, _, t1}, fuel) do
    perm_eq?(book, a, a1, fuel) and perm_eq?(book, t, t1, fuel)
  end

  defp perm_struct?(book, {:pi, q, a, _, t}, {:pi, q, a1, _, t1}, fuel) do
    perm_eq?(book, a, a1, fuel) and perm_eq?(book, t, t1, fuel)
  end

  defp perm_struct?(book, {:app, f, a}, {:app, g, b}, fuel) do
    perm_eq?(book, f, g, fuel) and perm_eq?(book, a, b, fuel)
  end

  defp perm_struct?(book, {:mnat, e, p, z, s}, {:mnat, e1, p1, z1, s1}, fuel) do
    perm_eq?(book, e, e1, fuel) and perm_eq?(book, p, p1, fuel) and perm_eq?(book, z, z1, fuel) and
      perm_eq?(book, s, s1, fuel)
  end

  defp perm_struct?(book, {tag, e, p, bs}, {tag, e1, p1, bs1}, fuel)
       when tag in [:mwbool, :mopt] do
    perm_eq?(book, e, e1, fuel) and perm_eq?(book, p, p1, fuel) and
      perm_branches?(book, bs, bs1, fuel)
  end

  defp perm_struct?(book, {:mdata, e, p, bs}, {:mdata, e1, p1, bs1}, fuel) do
    perm_eq?(book, e, e1, fuel) and perm_eq?(book, p, p1, fuel) and
      perm_branches?(book, bs, bs1, fuel)
  end

  defp perm_struct?(book, {:matom, e, p, bs}, {:matom, e1, p1, bs1}, fuel) do
    perm_eq?(book, e, e1, fuel) and perm_eq?(book, p, p1, fuel) and
      perm_atom_branches?(book, bs, bs1, fuel)
  end

  defp perm_struct?(book, {:pair, a, b}, {:pair, a1, b1}, fuel) do
    perm_eq?(book, a, a1, fuel) and perm_eq?(book, b, b1, fuel)
  end

  defp perm_struct?(_, _, _, _), do: false

  defp perm_branches?(book, bs, bs1, fuel) do
    length(bs) == length(bs1) and
      Enum.all?(bs, fn {n, ar, b} ->
        case Enum.find(bs1, fn {n1, ar1, _} -> n1 == n and ar1 == ar end) do
          {_, _, b1} -> perm_eq?(book, b, b1, fuel)
          nil -> false
        end
      end)
  end

  defp perm_atom_branches?(book, bs, bs1, fuel) do
    length(bs) == length(bs1) and
      Enum.all?(bs, fn {n, b} ->
        case Enum.find(bs1, fn {n1, _} -> n1 == n end) do
          {_, b1} -> perm_eq?(book, b, b1, fuel)
          nil -> false
        end
      end)
  end

  defp termination?(msg), do: Enum.any?(@termination, &String.contains?(msg, &1))

  defp finish(m, outcome, discard, killed_by) do
    m
    |> Map.put(:outcome, outcome)
    |> Map.put(:discard, discard)
    |> Map.put(:killed_by, killed_by)
    |> Map.drop([:db_body, :index, :deps, :dep_upstreams])
  end

  # -- report -----------------------------------------------------------------

  defp pack(path, judged, raw_defs, truncation, flags) do
    mutants = Enum.map(judged, fn {m, _meta} -> m end)
    timeout_n = count(mutants, "timeout")

    base_summary = %{
      killed: count(mutants, "killed"),
      surviving: count(mutants, "surviving"),
      equivalent: count(mutants, "equivalent"),
      out_of_fuel: count(mutants, "out_of_fuel"),
      discarded: count(mutants, "discarded")
    }

    summary =
      if flags.extended or timeout_n > 0 do
        Map.put(base_summary, :timeout, timeout_n)
      else
        base_summary
      end

    defs =
      Enum.map(raw_defs, fn d ->
        %{
          name: d.name,
          rechecked: d.rechecked,
          evidence: d.evidence,
          evidence_names: d.evidence_names
        }
      end)

    base = %{
      book: path,
      version: app_version(),
      summary: summary,
      defs: defs,
      mutants: mutants
    }

    if flags.extended do
      theorems = Enum.map(raw_defs, &summarize_def_theorems(&1, judged))

      Map.merge(base, %{
        theorems: theorems,
        truncation: truncation,
        evidence: flags.evidence,
        extended: true
      })
    else
      base
    end
  end

  defp summarize_def_theorems(def_info, judged) do
    pairs = Enum.filter(judged, fn {m, _meta} -> m.def == def_info.name end)
    mutants = Enum.map(pairs, &elem(&1, 0))
    valid_pairs = Enum.filter(pairs, fn {m, _} -> m.outcome in ["killed", "surviving"] end)
    oof_n = count(mutants, "out_of_fuel")
    timeout_n = count(mutants, "timeout")
    {type_n, term_n} = discard_split(mutants)

    upstreams = def_info.dep_upstreams

    per_theorem =
      Enum.map(def_info.theorem_deps, fn thm ->
        thm_up = Map.get(upstreams, thm.name, MapSet.new())

        stats =
          Enum.reduce(
            valid_pairs,
            %{direct: 0, via: 0, via_names: MapSet.new(), survived: 0, uncertain: 0},
            fn {_m, meta}, acc ->
              cond do
                thm.name in meta.direct_failed ->
                  %{acc | direct: acc.direct + 1}

                not MapSet.disjoint?(thm_up, meta.direct_failed) ->
                  hit = MapSet.intersection(thm_up, meta.direct_failed)

                  %{
                    acc
                    | via: acc.via + 1,
                      via_names: MapSet.union(acc.via_names, hit)
                  }

                thm.name in meta.direct_oof or not MapSet.disjoint?(thm_up, meta.direct_oof) ->
                  %{acc | uncertain: acc.uncertain + 1}

                true ->
                  %{acc | survived: acc.survived + 1}
              end
            end
          )

        {thm, stats}
      end)

    broken_directly =
      for {thm, st} <- per_theorem, st.direct > 0 do
        %{name: thm.name, location: thm.location, kills: st.direct}
      end

    broken_via =
      for {thm, st} <- per_theorem, st.direct == 0 and st.via > 0 do
        %{
          name: thm.name,
          location: thm.location,
          via: st.via_names |> MapSet.to_list() |> Enum.sort(),
          kills: st.via
        }
      end

    surviving_theorems =
      for {thm, st} <- per_theorem,
          st.direct == 0 and st.via == 0 and st.survived > 0 and st.uncertain == 0 and
            oof_n == 0 and timeout_n == 0 do
        %{name: thm.name, location: thm.location}
      end

    uncertain_theorems =
      for {thm, st} <- per_theorem,
          st.direct == 0 and st.via == 0 and
            (st.uncertain > 0 or
               ((oof_n > 0 or timeout_n > 0) and (st.survived > 0 or valid_pairs == []))) do
        %{name: thm.name, location: thm.location}
      end

    untested_theorems =
      for {thm, st} <- per_theorem,
          st.direct == 0 and st.via == 0 and st.survived == 0 and st.uncertain == 0 and
            oof_n == 0 and timeout_n == 0 do
        %{name: thm.name, location: thm.location}
      end

    %{
      def: def_info.name,
      mode: def_info.mode,
      theorems_rechecked: length(def_info.theorem_deps),
      total_mutants: length(mutants),
      valid_mutants: length(valid_pairs),
      killed_mutants: count(mutants, "killed"),
      surviving_mutants: count(mutants, "surviving"),
      equivalent_mutants: count(mutants, "equivalent"),
      invalid_mutants: type_n + term_n,
      invalid_type: type_n,
      invalid_termination: term_n,
      out_of_fuel_mutants: oof_n,
      timeout_mutants: timeout_n,
      broken_directly: broken_directly,
      broken_via: broken_via,
      surviving_theorems: surviving_theorems,
      uncertain_theorems: uncertain_theorems,
      untested_theorems: untested_theorems
    }
  end

  defp count(mutants, outcome), do: Enum.count(mutants, &(&1.outcome == outcome))

  defp discard_split(mutants) do
    type_n = Enum.count(mutants, &(&1.outcome == "discarded" and &1.discard == :type))
    term_n = Enum.count(mutants, &(&1.outcome == "discarded" and &1.discard == :termination))
    {type_n, term_n}
  end

  defp mutant_lines(m) do
    tag =
      case m.discard do
        :type -> "discarded type"
        :termination -> "discarded termination"
        _ -> m.outcome
      end

    by =
      Enum.map(m.killed_by, fn k ->
        "  by #{k.name} at #{k.location}"
      end)

    ["#{m.id} #{m.operator} #{m.location} #{tag}"] ++
      by ++ ["  before: #{m.before}", "  after: #{Map.fetch!(m, :after)}"]
  end

  defp app_version do
    case Application.spec(:muro, :vsn) do
      v when is_list(v) -> List.to_string(v)
      _ -> "0.0.0"
    end
  end

  defp show_loc(d) do
    case Map.get(d, :loc) do
      {line, col} when is_integer(line) and is_integer(col) ->
        case Map.get(d, :file) do
          path when is_binary(path) -> loc_text(path, {line, col})
          _ -> "#{line}:#{col}"
        end

      {file, line, col} when is_binary(file) ->
        "#{file}:#{line}:#{col}"

      _ ->
        "1:1"
    end
  end

  defp loc_text(nil, {line, col}), do: "#{line}:#{col}"

  defp loc_text(file, {line, col}) do
    "#{cwd_rel(file)}:#{line}:#{col}"
  end

  defp line_col({line, col}) when is_integer(line) and is_integer(col), do: {line, col}
  defp line_col({_file, line, col}), do: {line, col}
  defp line_col(_), do: {1, 1}

  defp cwd_rel(path) do
    case Path.relative_to_cwd(path) do
      ^path -> path
      rel -> rel
    end
  end

  # -- json -------------------------------------------------------------------

  defp mutant_json(m, extended?) do
    base = [
      {"id", {:str, m.id}},
      {"def", {:str, m.def}},
      {"operator", {:str, m.operator}},
      {"location", {:str, m.location}},
      {"before", {:str, m.before}},
      {"after", {:str, Map.fetch!(m, :after)}},
      {"outcome", {:str, m.outcome}},
      {"killed_by",
       {:arr,
        Enum.map(m.killed_by, fn k ->
          {:obj, [{"name", {:str, k.name}}, {"location", {:str, k.location}}]}
        end)}}
    ]

    fields =
      if extended? and m.discard != nil do
        base ++ [{"discard_reason", {:str, Atom.to_string(m.discard)}}]
      else
        base
      end

    {:obj, fields}
  end

  defp maybe_int_json(n) when is_integer(n), do: {:int, n}
  defp maybe_int_json(_), do: :null

  defp json_object(pairs) do
    inner = Enum.map_join(pairs, ",", fn {k, v} -> json_string(k) <> ":" <> json_value(v) end)
    "{" <> inner <> "}"
  end

  defp json_value({:str, s}), do: json_string(s)
  defp json_value({:int, n}) when is_integer(n), do: Integer.to_string(n)
  defp json_value({:bool, true}), do: "true"
  defp json_value({:bool, false}), do: "false"
  defp json_value(:null), do: "null"
  defp json_value({:obj, pairs}), do: json_object(pairs)
  defp json_value({:arr, xs}), do: "[" <> Enum.map_join(xs, ",", &json_value/1) <> "]"

  defp json_string(s) do
    "\"" <> escape(s) <> "\""
  end

  defp escape(s) do
    s
    |> String.replace("\\", "\\\\")
    |> String.replace("\"", "\\\"")
    |> String.replace("\n", "\\n")
    |> String.replace("\r", "\\r")
    |> String.replace("\t", "\\t")
  end
end
