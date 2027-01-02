defmodule Muro.Emit.WordKindError do
  @moduledoc false
  defexception [:message]
end

defmodule Muro.Emit do
  @moduledoc """
  Emit run definitions to Elixir. Specs and evidence erase.
  In the judgment, `no-spec-def-in-evid` forbids a spec definition in evidence
  and `no-evid-def-in-run` forbids an evidence definition in a run.
  `no-spec-head-⇒` and `no-spec-head-⇐` say a non-spec derivation has no
  spec-headed subject. Emit's omission of
  spec and evidence is by construction and tests, trusted rather than proved.

  A checked run Stream is emitted as `Stream.unfold/2`. The pair in an
  unfold body is `{head, next_seed}`. `uncons` is two replayable views
  (`Enum.take/2` + `Stream.drop/2`); affinity was already checked.

  A byte fold `Muro.Emit.FoldFast` can prove is a string scan, or a
  search for one, two or three bytes, is emitted as `:binary.match`.
  When that fold's stop test says later bytes leave the accumulator
  unchanged, the search returns there. A fold whose step is three
  λs, or a run applied to variables and literals (`fold_step/2`), is
  emitted as `muro_fold_N`, a tail-recursive helper that walks one
  byte at a time. Any other fold stays the closure.

  A `repr` is emitted as `decode_<type>/1`, `decode_<type>/2`, and
  `encode_<type>/2` by `Muro.Repr`, from the same analysis the checker
  used. Decode returns `{:ok, value, table}`. Encode takes that table.
  A book with no `repr` emits the same module text as before.

  When the book has a session, a choreography, a choreography family,
  or a keyed family that `Muro.Emit.Fsm.prepare/3` can build, the same
  module carries those order checks beside the runs and `repr` codecs.
  Public order-check functions are `init/2`, `step/4`, `down/3`,
  `done?/2`, `expected/2`, `trace/4`, `g_*`, and `cf_*`; runs keep
  their names and colliding order-check names take `_2`, `_3`, ...
  deterministically. Private order-check helpers use the `muro_order_`
  prefix. Books without emittable protocols keep their run-only output.
  """

  alias Muro.Ast
  alias Muro.Emit.Name

  # Words the Elixir parser rejects as function names (`syntax error before: do`).
  @elixir_reserved ~w(
    true false nil
    when and or not in
    fn do end catch rescue after else
  ) |> MapSet.new()

  @doc """
  Run definitions in book order. Data, spec, and evidence are omitted.
  A temporal declaration has mode evidence, so it is omitted here and in
  every backend that reads this list, including Zig. A family is spec,
  so it is omitted from this list; Elixir emit emits a dispatcher child
  for a family that checks beside the runs.
  `run internal` stays in the list; its `export` flag is false.
  """
  def run_defs(book) when is_list(book) do
    Enum.filter(book, fn d ->
      Map.get(d, :kind, :def) not in [:data, :axiom] and Map.get(d, :mode) == :run
    end)
  end

  @doc """
  `{:error, "c:unboxed: run <name>: Opt of unboxed data"}` when a run
  carries `Opt` of unboxed data, or the type form when only a data
  field does. The option struct is emitted before the data structs,
  so C and Zig refuse it. Rust, Elixir, and JavaScript do not call this.
  The rule is `Muro.IR.Rep.refuse_unboxed_opt/2`.
  """
  def refuse_unboxed_opt(book, funs) when is_list(book) and is_list(funs),
    do: Muro.IR.Rep.refuse_unboxed_opt(book, funs)

  @doc """
  `{:error, "c:mayfail\\n..."}` when a meeting marks a party that may fail.

  C, Rust, Zig, JavaScript, assembly, the node image, ExUnit,
  rust-test, csharp-test, and fsharp-test call this. ExUnit,
  rust-test, csharp-test, and fsharp-test share the call through
  `Muro.Emit.Equations.collect/3`.
  Elixir emit (when order checks prepare), OTP, and pytest emit the mark
  (`down`). The
  declaration is not erased.
  """
  def refuse_may_fail(book) when is_list(book), do: Muro.Fail.refuse_emit(book)

  @doc false
  def refuse_elixir_may_fail(book, path, opts \\ []) when is_list(book) and is_binary(path) do
    if Enum.any?(book, &Muro.Fail.marked?/1) do
      case Muro.Emit.Fsm.prepare(book, path, Keyword.take(opts, [:root, :book])) do
        {:ok, _st} -> :ok
        {:error, _} -> refuse_may_fail(book)
      end
    else
      :ok
    end
  end

  @doc """
  Group each elaborated run with the unfold steps it closed.

  A generated step has `generated: true`. It follows the run that
  closed it. A source name, including `step0`, and a parameter list
  that matches the step are still that run. The two are not told
  apart by spelling. A run with no elaborated function, such as a
  folded `run internal` closed word, is skipped.
  """
  def partition_funs(funs, runs) when is_list(funs) and is_list(runs) do
    # `Muro.IR.elaborate/2` drops a `run internal` closed word once
    # every call to it is substituted. That run has no elaborated
    # function, so it has no group.
    present = MapSet.new(funs, & &1.name)
    partition_funs(funs, Enum.filter(runs, &MapSet.member?(present, &1.name)), [], %{})
  end

  defp partition_funs([], [], groups, map), do: {:ok, Enum.reverse(groups), map}

  defp partition_funs([%{generated: true} | _], _runs, _groups, _map),
    do: {:error, "c:unsupported"}

  defp partition_funs([%{name: name} = fun | rest], [%{name: name} | ds], groups, map) do
    {steps, rest} = take_generated(rest)
    map = Enum.reduce(steps, map, &Map.put(&2, &1.name, &1))
    partition_funs(rest, ds, [{fun, steps} | groups], map)
  end

  defp partition_funs(_funs, _runs, _groups, _map), do: {:error, "c:unsupported"}

  defp take_generated([%{generated: true} = fun | rest]) do
    {more, rest} = take_generated(rest)
    {[fun | more], rest}
  end

  defp take_generated(funs), do: {[], funs}

  @doc """
  Source name to emitted name for each run definition, in book order.

  `spell` turns a source name into the backend's base spelling. The first
  definition to claim a spelling keeps it. A later one takes `base_2`,
  then `base_3`, and so on. `taken` is spellings already used by the
  backend (a constructor function, the Nat helper). `reserved?` marks a
  spelling the backend writes itself, so the run takes the `_2` form.
  """
  def def_names(book, spell, taken \\ MapSet.new(), reserved? \\ fn _ -> false end)
      when is_function(spell, 1) and is_function(reserved?, 1) do
    {map, _} =
      Enum.reduce(run_defs(book), {%{}, taken}, fn %{name: name}, {map, used} ->
        base = spell.(name)
        used = if reserved?.(base), do: MapSet.put(used, base), else: used
        {emitted, used} = claim(base, used)
        {Map.put(map, name, emitted), used}
      end)

    map
  end

  @doc """
  Module name `mix muro.emit` gives a file: the stem, hyphens turned
  into underscores, then camelized. `rounding.muro` is `Rounding`.
  `half_ok.muro` is `HalfOk`.
  """
  def elixir_module(path) when is_binary(path) do
    path
    |> elixir_stem()
    |> List.wrap()
    |> Module.concat()
  end

  @doc """
  Test module `mix muro.emit --backend exunit` prints for `path`.
  The stem module plus `Test`: `rounding.muro` is `RoundingTest`.
  The implementation under test stays `elixir_module/1`, so the two
  modules can be compiled together.
  """
  def exunit_module(path) when is_binary(path) do
    Module.concat([elixir_stem(path) <> "Test"])
  end

  defp elixir_stem(path) do
    path
    |> Path.basename(".muro")
    |> String.replace("-", "_")
    |> Macro.camelize()
  end

  @doc """
  Source name to Elixir function name for every `run` definition.

  The spelling is `elixir_base/1`. Every run is claimed, in book order,
  before a backend drops internal or non-`Nat` runs. `taken` is the
  host functions that share a module with those runs: the NIF loader,
  the order-check helpers, and the repr helpers.
  Elixir, NIF, OTP, and ExUnit all read this map.
  """
  def elixir_names(book) when is_list(book) do
    def_names(
      book,
      &elixir_base/1,
      Muro.Emit.Helpers.runs(),
      &Muro.Emit.Helpers.class_span?/1
    )
  end

  @doc """
  The outline of one backend. `:c`, `:rust`, `:zig`, `:js`, `:python`,
  and `:otp` take a stem. `:elixir` takes the book path and uses
  `elixir_module/1`. The result is `{:ok, outline}` or `{:error, reason}`.
  An outline names the signatures, layouts, and clause heads that backend
  emits. It does not write source.
  """
  def outline(:otp, book, stem), do: Muro.Emit.Otp.outline(book, stem)
  def outline(:c, book, stem), do: Muro.Emit.C.outline(book, stem)
  def outline(:rust, book, stem), do: Muro.Emit.Rust.outline(book, stem)
  def outline(:zig, book, stem), do: Muro.Emit.Zig.outline(book, stem)
  def outline(:js, book, stem), do: Muro.Emit.JS.outline(book, stem)
  def outline(:python, book, stem), do: Muro.Emit.Python.outline(book, stem)

  def outline(:elixir, book, path) when is_list(book) and is_binary(path) do
    with :ok <- refuse_elixir_may_fail(book, path),
         :ok <- Muro.Emit.BufRefuse.prepare(book, :elixir) do
      erased = Muro.Grade.erase_book(book)

      case Muro.Emit.F32Refuse.prepare(erased, :elixir) do
        {:error, msg} ->
          {:error, msg}

        {:ok, _kept, _notes} ->
          {:ok, elixir_outline(elixir_module(path), erased, path)}
      end
    end
  end

  defp elixir_outline(module, book, path) do
    reset_produce()
    ctx = elixir_emit_context(module, book, path: path)

    %{
      names: names,
      gfold2_plans: gfold2_plans,
      codec: codec,
      extras: extras,
      class_block: class_block,
      emitted: emitted,
      fsm: fsm
    } = ctx

    run_sigs =
      Enum.map(emitted, fn {d, _src} ->
        params =
          case Map.fetch(gfold2_plans, d.name) do
            {:ok, gf_plan} ->
              gf_plan.params
              |> Enum.with_index()
              |> Enum.map(fn {_p, i} -> "x#{i}" end)

            :error ->
              {:ok, ty_db} = Ast.to_db(d.type)
              {erased, arity} = telescope(ty_db, 0, [])

              0..(arity - 1)//1
              |> Enum.reject(&(&1 in erased))
              |> Enum.map(&"x#{&1}")
          end

        %{
          source: d.name,
          name: Map.fetch!(names, d.name),
          layout: :run,
          param_layouts: [],
          params: params,
          ret: :run,
          export: Map.get(d, :export, true)
        }
      end)

    run_clauses =
      emitted
      |> Enum.map(fn {_d, src} -> src |> String.split("\n", parts: 2) |> hd() end)
      |> Enum.reject(&String.starts_with?(&1, "#"))

    codec_clauses =
      codec
      |> String.split("\n")
      |> Enum.map(&String.trim/1)
      |> Enum.filter(&String.starts_with?(&1, "def "))

    order =
      case fsm do
        {:ok, st} ->
          used =
            names
            |> Map.values()
            |> MapSet.new()
            |> MapSet.union(Muro.Emit.Helpers.runs())
            |> MapSet.union(Muro.Emit.Helpers.Scan.names_in(codec))
            |> MapSet.union(Muro.Emit.Helpers.Scan.names_in(extras))
            |> MapSet.union(Muro.Emit.Helpers.Scan.names_in(class_block))

          api = Muro.Emit.Fsm.order_api(book, st, used)
          Muro.Emit.Fsm.order_outline(module, book, st, api)

        _ ->
          nil
      end

    base_names = [inspect(module) | Enum.map(run_sigs, & &1.name)]

    case order do
      nil ->
        %{
          names: Enum.uniq(base_names),
          elixir: names,
          signatures: run_sigs,
          layouts: [],
          clauses: ["defmodule #{inspect(module)} do" | run_clauses ++ codec_clauses]
        }

      ord ->
        %{
          names: Enum.uniq(base_names ++ ord.names),
          elixir: names,
          signatures: run_sigs ++ ord.signatures,
          layouts: ord.layouts,
          clauses: [
            "defmodule #{inspect(module)} do" | run_clauses ++ codec_clauses ++ ord.clauses
          ]
        }
    end
  after
    clear_extras()
  end

  @doc """
  Module alias of each source name, claimed in list order.

  `Macro.camelize/1` is not injective (`a_1b` and `a1b` both become
  `A1b`). The later name takes `_2`.
  """
  def elixir_modules(names) when is_list(names) do
    {map, _} =
      Enum.reduce(names, {%{}, MapSet.new()}, fn name, {map, used} ->
        {mod, used} = Name.claim(elixir_alias(name), used)
        {Map.put(map, name, mod), used}
      end)

    map
  end

  @doc """
  Quantities of the Π binders of a named type, outer binder first.
  `emit_module/2` drops the `:erased` ones from the Elixir arity.
  """
  def binder_qtys(type) do
    case Ast.to_db(type) do
      {:ok, ty} -> qty_spine(ty)
      {:error, _message} -> []
    end
  end

  @doc """
  Render a closed de Bruijn value as the Elixir literal `emit_module/2`
  builds: a non-negative integer for a `Nat`, `:tt`, an atom, a
  constructor tuple, or a pair.

  `book` is the named book, so declared constructors are recognized.
  Returns `{:ok, source}` or `{:error, reason}` where `reason` is
  `:function`, `:stream`, `:machine`, `:open`, or `:shape`.

  Host data goes through a `repr`; this function prints the emitted
  shapes only.
  """
  def emit_closed(term, book) when is_list(book) do
    reset_produce()

    case value_kind(term, book) do
      :value ->
        try do
          {:ok, emit_db(term, 0, book, %{})}
        rescue
          e in [Muro.Emit.WordKindError] -> {:error, Exception.message(e)}
        end

      reason ->
        {:error, reason}
    end
  end

  def emit_module(module, book, opts \\ []) when is_atom(module) and is_list(opts) do
    reset_produce()
    clear_extras()
    book = Muro.Grade.erase_book(book)

    case Muro.Emit.BufRefuse.prepare(book, :elixir) do
      {:error, msg} ->
        buf_module(module, msg)

      :ok ->
        case Muro.Emit.F32Refuse.prepare(book, :elixir) do
          {:error, msg} ->
            buf_module(module, msg)

          {:ok, _kept, _notes} ->
            emit_module_body(module, book, opts)
        end
    end
  after
    clear_extras()
  end

  # A book that mentions `Buf`, and an F32 book this backend does not
  # carry, still produce a module. The comment is the refusal. The
  # module defines no run.
  defp buf_module(module, msg) do
    """
    defmodule #{inspect(module)} do
      # Generated by Muro. Evidence never becomes a run.
      # #{msg}
    end
    """
  end

  # The outline and the module read one picture: the same active class
  # plans, the same load-time pattern helpers, and the same runs after
  # folded-away internals are dropped.
  defp elixir_emit_context(module, book, opts) do
    names = elixir_names(book)
    plans = Muro.Emit.FoldFast.plans(book, names)
    gfold2_plans = Muro.Emit.Gfold2.plans(book)
    drop_internal = Muro.Emit.Gfold2.internal_only_helpers(book, gfold2_plans)
    book = Muro.Emit.Gfold2.unfold_plan_types(book, gfold2_plans)
    reset_extras()
    put_plans(plans)
    fsm = prepare_protocol(module, book, opts)

    runs =
      book
      |> run_defs()
      |> Enum.reject(&MapSet.member?(drop_internal, &1.name))
      |> called_runs(book, names, plans, gfold2_plans, fsm)

    emitted = Enum.map(runs, &{&1, emit_def(&1, book, names, plans, gfold2_plans)})
    class_plans = active_class_plans(plans, runs)

    class_block =
      case class_attr_block(class_plans) do
        "" -> ""
        src -> indent(src, 2) <> "\n"
      end

    extras_raw = extras_source(class_plans)

    extras =
      case extras_raw do
        "" -> ""
        src -> "\n" <> indent(src, 2) <> "\n"
      end

    clashes = kernel_clashes(runs, names)
    codec = Muro.Repr.elixir(book, names)
    checks = order_checks(module, book, fsm, names, clashes, codec, extras, class_block)
    emitted = drop_folded_internals(emitted, names, extras_raw, codec, checks)

    %{
      names: names,
      plans: plans,
      gfold2_plans: gfold2_plans,
      book: book,
      clashes: clashes,
      class_block: class_block,
      extras: extras,
      codec: codec,
      checks: checks,
      emitted: emitted,
      fsm: fsm
    }
  end

  defp emit_module_body(module, book, opts) do
    ctx = elixir_emit_context(module, book, opts)
    %{names: names, plans: plans, clashes: clashes, emitted: emitted} = ctx
    %{class_block: class_block, extras: extras, codec: codec, checks: checks} = ctx

    except =
      case clashes do
        [] -> ""
        clashes -> "  import Kernel, except: #{inspect(clashes, limit: :infinity)}\n"
      end

    funs = emitted |> Enum.map(&elem(&1, 1)) |> Enum.join("\n\n")
    inline = inline_attr(emitted, ctx.book, names, plans)

    source = """
    defmodule #{inspect(module)} do
      # Generated by Muro. Evidence never becomes a run.
    #{except}#{class_block}#{inline}
    #{indent(funs, 2)}
    #{extras}
    end
    """

    source =
      case codec do
        "" ->
          source

        codec ->
          String.replace_suffix(source, "end\n", indent(codec, 2) <> "\nend\n")
      end

    case checks do
      "" ->
        source

      checks ->
        head = source |> String.replace_suffix("end\n", "") |> String.trim_trailing()
        head <> "\n\n" <> indent(checks, 2) <> "\nend\n"
    end
  end

  defp prepare_protocol(module, book, opts) do
    if has_protocol?(book) do
      path = Keyword.get(opts, :path) || default_book_path(module)
      Muro.Emit.Fsm.prepare(book, path, Keyword.take(opts, [:root, :book]))
    else
      :none
    end
  end

  defp order_checks(module, book, fsm, names, clashes, codec, extras, class_block) do
    case fsm do
      {:ok, st} ->
        used =
          names
          |> Map.values()
          |> MapSet.new()
          |> MapSet.union(Muro.Emit.Helpers.runs())
          |> MapSet.union(Muro.Emit.Helpers.Scan.names_in(codec))
          |> MapSet.union(Muro.Emit.Helpers.Scan.names_in(extras))
          |> MapSet.union(Muro.Emit.Helpers.Scan.names_in(class_block))

        Muro.Emit.Fsm.order_checks(module, book, st, names,
          used: used,
          kernel_clashes: clashes
        )

      _ ->
        ""
    end
  end

  defp has_protocol?(book) do
    Enum.any?(book, &(Map.get(&1, :kind) in [:session, :choreography]))
  end

  # Elixir warns on a private function nothing calls, so an internal run
  # is written only when the text of an exported run, a run called by
  # the order checks of a session or choreography, or an internal run
  # already kept names it. The emitted text decides, not the Muro body:
  # `rem` written as a host operation no longer calls `remGo`.
  defp called_runs(runs, book, names, plans, gfold2_plans, fsm) do
    proto_calls =
      case fsm do
        {:ok, %{results: results}} -> results
        _ -> %{}
      end

    {roots, internal} =
      Enum.split_with(runs, fn r ->
        Map.get(r, :export, true) or Map.has_key?(proto_calls, r.name)
      end)

    if internal == [] do
      runs
    else
      texts = Map.new(runs, &{&1.name, run_text(&1, book, names, plans, gfold2_plans)})
      reset_extras()
      called = roots |> grow_called(internal, texts, names) |> MapSet.new(& &1.name)
      Enum.filter(runs, &MapSet.member?(called, &1.name))
    end
  end

  # The run and the module helpers it brings, such as a fold loop.
  defp run_text(d, book, names, plans, gfold2_plans) do
    reset_extras()
    emit_def(d, book, names, plans, gfold2_plans) <> "\n" <> extras_source()
  end

  defp grow_called(called, waiting, texts, names) do
    text = Enum.map_join(called, "\n", &Map.fetch!(texts, &1.name))
    {more, waiting} = Enum.split_with(waiting, &names_run?(text, Map.fetch!(names, &1.name)))

    case more do
      [] -> called
      _ -> called ++ grow_called(more, waiting, texts, names)
    end
  end

  # `Kernel.rem(`, `:rem`, and `@rem` do not name the run `rem`.
  defp names_run?(text, fun) do
    Regex.match?(~r/(?<![A-Za-z0-9_.:@])#{Regex.escape(fun)}(?![A-Za-z0-9_?!])/, text)
  end

  defp default_book_path(module) when is_atom(module) do
    raw =
      case Atom.to_string(module) do
        "Elixir." <> rest -> rest |> String.split(".") |> List.last()
        other -> other
      end

    Macro.underscore(raw) <> ".muro"
  end

  defp emit_def(%{name: name} = d, book, names, plans, gfold2_plans) do
    case Map.fetch(gfold2_plans, name) do
      {:ok, gf_plan} ->
        emit_gfold2_elixir(d, Map.fetch!(names, name), gf_plan)

      :error ->
        case Muro.Emit.F32Refuse.note(d) do
          {_name, op} ->
            "# " <> Muro.Emit.F32Refuse.line(:elixir, {name, op})

          nil ->
            Process.put({__MODULE__, :f32_def}, name)

            try do
              case Muro.Emit.NatPrim.body(d, book) do
                {:ok, params, src} -> host_def(d, Map.fetch!(names, name), params, src)
                :error -> checked_def(d, book, names, plans)
              end
            after
              Process.delete({__MODULE__, :f32_def})
            end
        end
    end
  end

  defp emit_gfold2_elixir(d, fun, plan) do
    note_gfold2()
    kw = if Map.get(d, :export, true), do: "def", else: "defp"

    used_params = Muro.Emit.Gfold2.used_param_ids(plan)

    param_names =
      plan.params
      |> Enum.with_index()
      |> Enum.map(fn {_p, idx} ->
        if MapSet.member?(used_params, idx), do: "x#{idx}", else: "_x#{idx}"
      end)

    param_vars =
      param_names
      |> Enum.with_index()
      |> Map.new(fn {nm, idx} -> {idx, nm} end)

    xs_v = Map.fetch!(param_vars, plan.xs_idx)
    ys_v = Map.fetch!(param_vars, plan.ys_idx)
    same_vec? = plan.xs_idx == plan.ys_idx

    step_used = Muro.Emit.Gfold2.used_ids(plan.step)
    xi_p = elixir_gf_binder(plan.xi_id, step_used)
    yi_p = elixir_gf_binder(plan.yi_id, step_used)
    xj_p = elixir_gf_binder(plan.xj_id, step_used)
    yj_p = elixir_gf_binder(plan.yj_id, step_used)
    acc_p = elixir_gf_binder(plan.acc_id, step_used)

    zero_src = elixir_gf_expr(plan.zero, param_vars)
    step_src = elixir_gf_expr(plan.step, param_vars)

    pairs_lines =
      if same_vec? do
        [
          "muro__xs = muro_gfold2_vec(#{xs_v}, [])",
          "muro__pairs = Enum.map(muro__xs, &{&1, &1})"
        ]
      else
        [
          "muro__xs = muro_gfold2_vec(#{xs_v}, [])",
          "muro__ys = muro_gfold2_vec(#{ys_v}, [])",
          "muro__pairs = Enum.zip(muro__xs, muro__ys)"
        ]
      end

    body =
      (pairs_lines ++
         [
           "muro__out =",
           "  for {#{xi_p}, #{yi_p}} <- muro__pairs do",
           "    muro__z = #{zero_src}",
           "    Enum.reduce(muro__pairs, muro__z, fn {#{xj_p}, #{yj_p}}, #{acc_p} ->",
           "      #{step_src}",
           "    end)",
           "  end",
           "muro_gfold2_build(Enum.reverse(muro__out), 0, :vnil)"
         ])
      |> Enum.join("\n")

    "#{kw} #{fun}(#{Enum.join(param_names, ", ")}) do\n#{indent(body, 2)}\nend"
  end

  defp elixir_gf_binder(id, used) do
    if MapSet.member?(used, id), do: "muro__gf_#{id}", else: "_muro__gf_#{id}"
  end

  defp elixir_gf_var(id, pv) do
    case Map.fetch(pv, id) do
      {:ok, v} -> v
      :error -> "muro__gf_#{id}"
    end
  end

  defp elixir_gf_expr({:var, id, _ty}, pv), do: elixir_gf_var(id, pv)

  defp elixir_gf_expr({:flit, bits}, _pv) do
    "0x" <> (bits |> Integer.to_string(16) |> String.pad_leading(8, "0"))
  end

  defp elixir_gf_expr({:fop1, :fneg, a}, pv), do: "Muro.F32.neg(#{elixir_gf_expr(a, pv)})"
  defp elixir_gf_expr({:fop1, :frsqrt, a}, pv), do: "Muro.F32.rsqrt(#{elixir_gf_expr(a, pv)})"

  defp elixir_gf_expr({:fop2, op, a, b}, pv) do
    fn_name =
      case op do
        :fadd -> "Muro.F32.add"
        :fsub -> "Muro.F32.sub"
        :fmul -> "Muro.F32.mul"
        :fdiv -> "Muro.F32.div"
        :fmin -> "Muro.F32.min"
        :fmax -> "Muro.F32.max"
      end

    "#{fn_name}(#{elixir_gf_expr(a, pv)}, #{elixir_gf_expr(b, pv)})"
  end

  defp elixir_gf_expr({:fcmp, :flt, a, b}, pv),
    do: "Muro.F32.lt(#{elixir_gf_expr(a, pv)}, #{elixir_gf_expr(b, pv)})"

  defp elixir_gf_expr({:fcmp, :fle, a, b}, pv),
    do: "Muro.F32.le(#{elixir_gf_expr(a, pv)}, #{elixir_gf_expr(b, pv)})"

  defp elixir_gf_expr({:wbool, true}, _pv), do: "true"
  defp elixir_gf_expr({:wbool, false}, _pv), do: "false"
  defp elixir_gf_expr({:wlit, _k, n}, _pv), do: Integer.to_string(n)

  defp elixir_gf_expr({:wop1, k, :not, a}, pv) do
    "Bitwise.band(Bitwise.bnot(#{elixir_gf_expr(a, pv)}), #{elixir_gf_mask(k)})"
  end

  defp elixir_gf_expr({:wop2, k, op, a, b}, pv) when op in [:add, :sub, :mul] do
    sym = %{add: "+", sub: "-", mul: "*"}[op]

    "Bitwise.band((#{elixir_gf_expr(a, pv)}) #{sym} (#{elixir_gf_expr(b, pv)}), #{elixir_gf_mask(k)})"
  end

  defp elixir_gf_expr({:wop2, k, op, a, b}, pv) when op in [:and, :or, :xor] do
    fun = %{and: "band", or: "bor", xor: "bxor"}[op]

    "Bitwise.band(Bitwise.#{fun}(#{elixir_gf_expr(a, pv)}, #{elixir_gf_expr(b, pv)}), #{elixir_gf_mask(k)})"
  end

  defp elixir_gf_expr({:wcmp, k, op, a, b}, pv) do
    ea = elixir_gf_expr(a, pv)
    eb = elixir_gf_expr(b, pv)

    case {k, op} do
      {_, :eq} ->
        "((#{ea}) == (#{eb}))"

      {:i64, :lt} ->
        "(#{elixir_gf_signed64(ea)} < #{elixir_gf_signed64(eb)})"

      {:i64, :le} ->
        "(#{elixir_gf_signed64(ea)} <= #{elixir_gf_signed64(eb)})"

      {_, :lt} ->
        "((#{ea}) < (#{eb}))"

      {_, :le} ->
        "((#{ea}) <= (#{eb}))"
    end
  end

  defp elixir_gf_expr({:wshift, k, op, a, amt}, pv) do
    w = Muro.Emit.Gfold2.word_width(k)

    if amt >= w and not (op == :shr and k == :i64) do
      "0"
    else
      ea = elixir_gf_expr(a, pv)
      m = elixir_gf_mask(k)

      cond do
        amt == 0 ->
          "(#{ea})"

        amt < w and op == :shl ->
          "Bitwise.band(Bitwise.bsl(#{ea}, #{amt}), #{m})"

        amt < w and op == :shr and k == :i64 ->
          "Bitwise.band(Bitwise.bsr(#{elixir_gf_signed64(ea)}, #{amt}), #{m})"

        amt < w and op == :shr ->
          "Bitwise.bsr(#{ea}, #{amt})"

        true ->
          "(if (#{ea}) >= 9223372036854775808, do: #{m}, else: 0)"
      end
    end
  end

  defp elixir_gf_expr({:if, c, t, f, _ty}, pv) do
    "(if #{elixir_gf_expr(c, pv)}, do: #{elixir_gf_expr(t, pv)}, else: #{elixir_gf_expr(f, pv)})"
  end

  defp elixir_gf_expr({:let, id, _ty, rhs, body}, pv) do
    if MapSet.member?(Muro.Emit.Gfold2.used_ids(body), id) do
      "(muro__gf_#{id} = #{elixir_gf_expr(rhs, pv)}; #{elixir_gf_expr(body, pv)})"
    else
      elixir_gf_expr(body, pv)
    end
  end

  defp elixir_gf_signed64(expr) do
    "(case (#{expr}) do muro__s when muro__s >= 9223372036854775808 -> muro__s - 18446744073709551616; muro__s -> muro__s end)"
  end

  defp elixir_gf_mask(:u8), do: "255"
  defp elixir_gf_mask(:u32), do: "4294967295"
  defp elixir_gf_mask(_), do: "18446744073709551615"

  defp note_gfold2 do
    case Process.get({Muro.Emit, :extras}) do
      %{} = ex -> Process.put({Muro.Emit, :extras}, %{ex | gfold2: true})
      _ -> :ok
    end
  end

  defp active_class_plans(plans, runs) do
    active = MapSet.new(runs, & &1.name)

    plans
    |> Enum.flat_map(fn
      {name, {:class, %{complement: ks} = plan}} when is_list(ks) and ks != [] ->
        if MapSet.member?(active, name), do: [plan], else: []

      _ ->
        []
    end)
    |> Enum.sort_by(& &1.id)
  end

  defp class_guard(ranges) do
    Enum.map_join(ranges, " or ", fn
      {b, b} -> "muro__b == #{b}"
      {lo, hi} -> "(muro__b >= #{lo} and muro__b <= #{hi})"
    end)
  end

  # `:binary.compile_pattern/1` returns a VM-local NIF reference, which
  # cannot be serialized into a `.beam` literal pool or injected from a
  # module attribute. The attribute holds the octet list, `@on_load`
  # compiles each pattern once into `:persistent_term` when the module
  # loads, and the inlined helper reads it directly. Empty complement is
  # `byte_size` and needs no pattern.
  defp class_attr_block(class_plans) do
    class_plans
    |> Enum.map(fn %{id: id, stop: stop, complement: ks} ->
      bins = Enum.map_join(ks, ", ", &"<<#{&1}>>")
      ranges = Muro.Emit.FoldFast.class_ranges(ks)

      scan_fn =
        if ranges != [] and length(ranges) <= 12 do
          guard = class_guard(ranges)

          """

          defp muro_cls_scan_#{id}(<<muro__b, muro__r::binary>>, muro__i) when #{guard},
            do: muro_cls_scan_#{id}(muro__r, muro__i + 1)

          defp muro_cls_scan_#{id}(<<>>, muro__i), do: muro__i
          defp muro_cls_scan_#{id}(_, muro__i), do: Bitwise.bor(muro__i, #{stop})
          """
        else
          ""
        end

      """
      @muro_cls_#{id} [#{bins}]
      @compile {:inline, muro_cls_pat_#{id}: 0}
      defp muro_cls_pat_#{id} do
        :persistent_term.get({__MODULE__, #{id}})
      end
      #{scan_fn}
      """
      |> String.trim_trailing()
    end)
    |> Enum.join("\n\n")
  end

  # Drop a `run internal` nullary constant whose uses were all folded
  # away during emit, so the emitted module triggers no unused-defp warning.
  defp drop_folded_internals(emitted, names, extras_raw, codec, checks) do
    folded = folded_defs()

    if MapSet.size(folded) == 0 do
      emitted
    else
      external = extras_raw <> "\n" <> codec <> "\n" <> checks
      prune_folded(emitted, names, folded, external)
    end
  end

  defp prune_folded(emitted, names, folded, external) do
    kept =
      Enum.filter(emitted, fn {d, _src} ->
        if Map.get(d, :export, true) == false and MapSet.member?(folded, d.name) do
          fun = Map.fetch!(names, d.name)
          re = ~r/(?<![A-Za-z0-9_])#{Regex.escape(fun)}\(\)/

          Regex.match?(re, external) or
            Enum.any?(emitted, fn {other, src} ->
              other.name != d.name and Regex.match?(re, src)
            end)
        else
          true
        end
      end)

    if length(kept) == length(emitted) do
      kept
    else
      prune_folded(kept, names, folded, external)
    end
  end

  # A library Nat run, emitted as the integer operation it computes. The
  # guard admits only a Nat, so any other term raises `FunctionClauseError`.
  defp host_def(d, fun, params, src) do
    kw = if Map.get(d, :export, true), do: "def", else: "defp"
    guard = Enum.map_join(params, " and ", &"is_integer(#{&1}) and #{&1} >= 0")
    "#{kw} #{fun}(#{Enum.join(params, ", ")}) when #{guard} do\n#{indent(src, 2)}\nend"
  end

  defp checked_def(%{name: name, type: ty, body: body} = d, book, names, plans) do
    {:ok, ty_db} = Ast.to_db(ty)
    {:ok, body_db} = Ast.to_db(body)
    {erased, arity} = telescope(ty_db, 0, [])
    inner = eta_body(body_db, arity)
    spine = word_kind_spine(ty_db)
    Process.put({Muro.Emit, :word_kinds}, spine)
    Process.put({Muro.Emit, :word_ranges}, List.duplicate(nil, length(spine)))
    Process.put({Muro.Emit, :binder_types}, binder_type_spine(ty_db))
    Process.put({Muro.Emit, :here}, Map.get(d, :loc))
    Process.put({Muro.Emit, :here_name}, name)

    try do
      args =
        0..(arity - 1)//1
        |> Enum.reject(&(&1 in erased))
        |> Enum.map(&bound_name(inner, arity - 1 - &1, &1, book))

      # FoldFast writes its body at column 0. The ordinary emitter already
      # indents continuation lines for the `\n  ` prefix below, so only the
      # fast body is shifted. Shifting every body moves the 0.21.0 goldens.
      expr =
        case Map.get(plans, name) do
          nil ->
            emit_db(inner, arity, book, names)

          plan ->
            case Muro.Emit.FoldFast.render(plan, args, names) do
              src when is_binary(src) ->
                src |> String.trim_trailing("\n") |> String.replace("\n", "\n  ")

              _ ->
                emit_db(inner, arity, book, names)
            end
        end

      kw = if Map.get(d, :export, true), do: "def", else: "defp"
      fun = Map.fetch!(names, name)

      if args == [] do
        "#{kw} #{fun} do\n  #{expr}\nend"
      else
        "#{kw} #{fun}(#{Enum.join(args, ", ")}) do\n  #{expr}\nend"
      end
    after
      Process.delete({Muro.Emit, :word_kinds})
      Process.delete({Muro.Emit, :word_ranges})
      Process.delete({Muro.Emit, :binder_types})
      Process.delete({Muro.Emit, :here})
      Process.delete({Muro.Emit, :here_name})
    end
  end

  # A run definition named like a Kernel function or macro of the same
  # arity (`max/2`, `length/1`) would be ambiguous with the import.
  defp kernel_clashes(runs, names) do
    kernel = Kernel.__info__(:functions) ++ Kernel.__info__(:macros)

    runs
    |> Enum.map(fn %{name: name, type: ty} ->
      {:ok, ty_db} = Ast.to_db(ty)
      {erased, arity} = telescope(ty_db, 0, [])
      {String.to_atom(Map.fetch!(names, name)), arity - length(erased)}
    end)
    |> Enum.filter(&(&1 in kernel))
    |> Enum.uniq()
  end

  defp telescope({:pi, :erased, _, _, b}, i, er), do: telescope(b, i + 1, [i | er])
  defp telescope({:pi, _, _, _, b}, i, er), do: telescope(b, i + 1, er)
  defp telescope(_, i, er), do: {er, i}

  defp peel_lams({:lam, _, _, _, t}, n) when n > 0, do: peel_lams(t, n - 1)
  defp peel_lams(t, _), do: t

  # The body under `arity` binders. A body with fewer λs than its type
  # has Πs (`def f : run Π (n : Nat) → Stream Nat := natsFrom`) is
  # applied to the binders it does not name.
  defp eta_body(body, arity) do
    named = count_lams(body, arity)
    missing = arity - named
    inner = peel_lams(body, named)

    if missing == 0 do
      inner
    else
      shifted = Muro.Subst.ren(&(&1 + missing), inner)
      Enum.reduce((missing - 1)..0//-1, shifted, fn i, acc -> {:app, acc, {:var, i}} end)
    end
  end

  defp count_lams({:lam, _, _, _, t}, n) when n > 0, do: 1 + count_lams(t, n - 1)
  defp count_lams(_, _), do: 0

  # de Bruijn 0 is the nearest binder = last peeled λ = x#{depth-1}.
  defp emit_db({:var, i}, depth, _book, _names), do: "x#{depth - 1 - i}"
  defp emit_db(:ze, _, _book, _names), do: "0"
  defp emit_db(:one, _, _book, _names), do: ":tt"
  # A Nat is a non-negative host integer. `suc` adds one; a closed chain
  # of successors is that numeral.
  defp emit_db({:su, u} = t, d, book, names) do
    case closed_numeral(t) do
      {:ok, n} -> Integer.to_string(n)
      :error -> "(#{emit_db(u, d, book, names)} + 1)"
    end
  end

  defp emit_db({:nat, n}, _, _, _) when is_integer(n) and n >= 0, do: Integer.to_string(n)

  defp emit_db({:ann, e, _}, d, book, names), do: emit_db(e, d, book, names)
  defp emit_db(:rfl, _, _book, _names), do: ":refl"
  defp emit_db({:rwt, _, _, t}, d, book, names), do: emit_db(t, d, book, names)

  defp emit_db({:hole, _}, _, _, _), do: raise("emit: hole")

  defp emit_db({:atom, n}, _, _book, _names), do: elixir_atom(n)

  defp emit_db({:matom, e, _p, bs}, d, book, names) do
    clauses =
      Enum.map(bs, fn {name, b} ->
        "      #{elixir_atom(name)} -> #{emit_db(b, d, book, names)}"
      end)
      |> Enum.join("\n")

    """
    (case #{emit_scrut(e, d, book, names)} do
    #{clauses}
    end)
    """
    |> String.trim()
  end

  defp emit_db({:lam, :erased, a, _, t}, d, book, names) do
    with_typed([kind_of_annot(a)], [a], fn -> emit_db(t, d + 1, book, names) end)
  end

  defp emit_db({:lam, _, a, _, t}, d, book, names) do
    with_typed([kind_of_annot(a)], [a], fn ->
      "fn #{bound_name(t, 0, d, book)} -> #{emit_db(t, d + 1, book, names)} end"
    end)
  end

  defp emit_db({:mdata, e, _p, bs}, d, book, names) do
    bs = reachable_arms(e, bs, book)

    clauses =
      Enum.map(bs, fn {name, ar, b} ->
        pat = emit_ctor_pat(name, ar, d, b, book)
        {ks, tys} = ctor_binders(book, name, ar, e)

        body =
          with_typed(ks, tys, fn -> emit_db(b, d + ar, book, names) end)

        "      #{pat} -> #{body}"
      end)
      |> Enum.join("\n")

    """
    (case #{emit_scrut(e, d, book, names)} do
    #{clauses}
    end)
    """
    |> String.trim()
  end

  defp emit_db({:mwbool, e, _p, bs}, d, book, names) do
    t = word_arm(bs, "wtrue")
    f = word_arm(bs, "wfalse")

    """
    (case #{emit_scrut(e, d, book, names)} do
      true -> #{emit_db(t, d, book, names)}
      false -> #{emit_db(f, d, book, names)}
    end)
    """
    |> String.trim()
  end

  defp emit_db({:mopt, e, _p, bs}, d, book, names) do
    {_, _, s} = Enum.find(bs, fn {n, _, _} -> n == "wsome" end)
    n = word_arm(bs, "wnone")

    pay_ty = opt_inner(synth_type(e, book))

    pay =
      kind_of_annot(pay_ty) ||
        case term_kind(e, book) do
          {:opt, k} -> k
          _ -> nil
        end

    some =
      with_frame([pay], [opt_payload(word_range(e, book))], [pay_ty], fn ->
        emit_db(s, d + 1, book, names)
      end)

    """
    (case #{emit_scrut(e, d, book, names)} do
      {:some, #{bound_name(s, 0, d, book)}} -> #{some}
      :none -> #{emit_db(n, d, book, names)}
    end)
    """
    |> String.trim()
  end

  # The suc arm takes a positive integer and binds the predecessor: the
  # scrutinee is rebound to one less. A negative integer, a float, or any
  # other term matches neither arm and raises `CaseClauseError`.
  defp emit_db({:mnat, e, _p, z, s}, d, book, names) do
    suc = with_typed([nil], [:nat], fn -> emit_db(s, d + 1, book, names) end)
    x = "x#{d}"
    guard = "#{x} when is_integer(#{x}) and #{x} > 0"

    arm =
      case bound_name(s, 0, d, book) do
        "_" -> "#{guard} -> #{suc}"
        ^x -> "#{guard} -> (#{x} = #{x} - 1; #{suc})"
      end

    """
    case #{emit_scrut(e, d, book, names)} do
      0 -> #{emit_db(z, d, book, names)}
      #{arm}
    end
    """
    |> String.trim()
  end

  defp emit_db({:memp, _, _}, _, _book, _names), do: "raise \"Empty\""

  defp emit_db({:munit, e, _, u}, d, book, names) do
    "(#{emit_db(e, d, book, names)}; #{emit_db(u, d, book, names)})"
  end

  defp emit_db({:pair, a, b}, d, book, names),
    do: "{#{emit_db(a, d, book, names)}, #{emit_db(b, d, book, names)}}"

  # let (a, b) = e in t: a is de Bruijn 1 (x#{d}), b is de Bruijn 0 (x#{d + 1}).
  defp emit_db({:letp, e, t}, d, book, names) do
    a = bound_name(t, 1, d, book)
    b = bound_name(t, 0, d + 1, book)
    {ks, tys} = let_binders(e, book)
    body = with_typed(ks, tys, fn -> emit_db(t, d + 2, book, names) end)
    "({#{a}, #{b}} = #{emit_db(e, d, book, names)}; #{body})"
  end

  defp emit_db({:unf, seed, f}, d, book, names) do
    "Stream.unfold(#{emit_db(seed, d, book, names)}, #{emit_db(f, d, book, names)})"
  end

  defp emit_db({:ucons, s}, d, book, names) do
    "(fn s -> {s |> Enum.take(1) |> hd(), Stream.drop(s, 1)} end).(#{emit_db(s, d, book, names)})"
  end

  defp emit_db({:addi, x, y}, d, book, names) do
    "Nx.add(#{emit_db(x, d, book, names)}, #{emit_db(y, d, book, names)})"
  end

  defp emit_db({:muli, x, y}, d, book, names) do
    "Nx.multiply(#{emit_db(x, d, book, names)}, #{emit_db(y, d, book, names)})"
  end

  defp emit_db({:addt, t, u}, d, book, names) do
    "Nx.add(#{emit_db(t, d, book, names)}, #{emit_db(u, d, book, names)})"
  end

  defp emit_db({:toi64, t}, d, book, names) do
    "Nx.tensor(#{emit_db(t, d, book, names)}, type: :s64)"
  end

  defp emit_db({:packi, x, y}, d, book, names) do
    "Nx.stack([#{emit_db(x, d, book, names)}, #{emit_db(y, d, book, names)}])"
  end

  defp emit_db({:app, _, _} = t, d, book, names) do
    {h, args} = spine(t, [])

    case h do
      {:def, n} ->
        emit_ref(n, args, d, book, names)

      _ ->
        live_args = drop_erased_head_args(h, args, book)
        apply_rest(emit_db(h, d, book, names), live_args, d, book, names)
    end
  end

  defp emit_db({:def, n}, d, book, names), do: emit_ref(n, [], d, book, names)

  defp emit_db({:word, op, args}, d, book, names), do: emit_word(op, args, d, book, names)

  defp emit_db({:slit, bin}, _, _book, _names) when is_binary(bin),
    do: inspect_full(bin)

  defp emit_db({:scat, a, b}, d, book, names) do
    "(#{emit_db(a, d, book, names)}) <> (#{emit_db(b, d, book, names)})"
  end

  defp emit_db({:slen, a}, d, book, names) do
    ":erlang.length(:unicode.characters_to_list(#{emit_db(a, d, book, names)}))"
  end

  defp emit_db({:seq, a, b}, d, book, names) do
    "(#{emit_db(a, d, book, names)}) == (#{emit_db(b, d, book, names)})"
  end

  defp emit_db({:blit, bin}, _, _book, _names) when is_binary(bin),
    do: inspect_full(bin)

  defp emit_db({:bcat, a, b}, d, book, names) do
    "(#{emit_db(a, d, book, names)}) <> (#{emit_db(b, d, book, names)})"
  end

  defp emit_db({:blen, a}, d, book, names), do: byte_size_of(emit_db(a, d, book, names))
  defp emit_db({:xlen, a}, d, book, names), do: byte_size_of(emit_db(a, d, book, names))

  defp emit_db({:beq, a, b}, d, book, names),
    do: bytes_eq(emit_db(a, d, book, names), emit_db(b, d, book, names))

  defp emit_db({:xeq, a, b}, d, book, names),
    do: bytes_eq(emit_db(a, d, book, names), emit_db(b, d, book, names))

  defp emit_db({:bsub, s, off, len}, d, book, names) do
    bytes_sub(
      emit_db(s, d, book, names),
      emit_db(off, d, book, names),
      emit_db(len, d, book, names)
    )
  end

  defp emit_db({:bget, s, i}, d, book, names),
    do: bytes_get(emit_db(s, d, book, names), emit_db(i, d, book, names))

  defp emit_db({:aget, s, i}, d, book, names),
    do: bytes_get(emit_db(s, d, book, names), emit_db(i, d, book, names))

  defp emit_db({:bunc, s}, d, book, names), do: bytes_uncons(emit_db(s, d, book, names))
  defp emit_db({:sbytes, s}, d, book, names), do: emit_db(s, d, book, names)

  defp emit_db({:btil, s, b}, d, book, names),
    do: bytes_until(emit_db(s, d, book, names), emit_db(b, d, book, names))

  defp emit_db({:baft, s, b}, d, book, names),
    do: bytes_after(emit_db(s, d, book, names), emit_db(b, d, book, names))

  defp emit_db({tag, _ty, z, f, s}, d, book, names) when tag in [:bfold, :afold] do
    with %{} <- Process.get({Muro.Emit, :extras}),
         {:ok, kinds, tys, body} <- fold_step(f, book) do
      lift_fold(kinds, tys, body, z, s, d, book, names)
    else
      _ ->
        bytes_fold(
          emit_db(f, d, book, names),
          emit_db(z, d, book, names),
          emit_db(s, d, book, names)
        )
    end
  end

  defp emit_db({:f32, op, _}, _, _, _) do
    name = Process.get({__MODULE__, :f32_def}) || "run"
    "raise " <> inspect(Muro.Emit.F32Refuse.line(:elixir, {name, op}))
  end

  defp emit_db(_, _, _book, _names), do: "raise \"erased term\""

  # A match on zero and suc is the one match printed without parentheses,
  # and Elixir does not parse `case case … end do`.
  defp emit_scrut(e, d, book, names), do: paren_scrut(emit_db(e, d, book, names))

  defp paren_scrut("case " <> _ = src), do: "(#{src})"
  defp paren_scrut(src), do: src

  defp closed_numeral(:ze), do: {:ok, 0}
  defp closed_numeral({:nat, n}), do: {:ok, n}

  defp closed_numeral({:su, u}) do
    with {:ok, n} <- closed_numeral(u), do: {:ok, n + 1}
  end

  defp closed_numeral(_), do: :error

  defp word_arm(bs, name) do
    {_, _, body} = Enum.find(bs, fn {n, _, _} -> n == name end)
    body
  end

  defp inspect_full(term), do: inspect(term, limit: :infinity, printable_limit: :infinity)

  defp byte_size_of(s), do: "byte_size(#{s})"
  defp bytes_eq(a, b), do: "(#{a}) == (#{b})"

  # Inside `emit_module/2` a bytes primitive is a call to a module
  # helper (`bytes_source/1`): one-byte searches scan the head of the
  # binary by pattern matching, and slices are `binary_part/3`. Outside
  # it the primitive stays the closure applied in place.
  defp bytes_sub(s, off, len) do
    if note_bytes(:bsub) do
      "muro_bsub(#{s}, #{off}, #{len})"
    else
      "(fn s, off, len -> n = byte_size(s); if off < 0 or len < 0 or off > n or len > n - off, do: <<>>, else: :binary.part(s, off, len) end).(#{s}, #{off}, #{len})"
    end
  end

  defp bytes_get(s, i) do
    if note_bytes(:bget) do
      "muro_bget(#{s}, #{i})"
    else
      "(fn s, i -> if i >= 0 and i < byte_size(s), do: {:some, :binary.at(s, i)}, else: :none end).(#{s}, #{i})"
    end
  end

  defp bytes_uncons(s) do
    "(fn s -> case s do <<>> -> :nothing; <<b, rest::binary>> -> {:just, {b, rest}} end end).(#{s})"
  end

  defp bytes_until(s, b) do
    if note_bytes(:btil) do
      "muro_btil(#{s}, #{b})"
    else
      "(fn s, b -> case :binary.match(s, <<b>>) do :nomatch -> s; {pos, _} -> :binary.part(s, 0, pos) end end).(#{s}, #{b})"
    end
  end

  defp bytes_after(s, b) do
    if note_bytes(:baft) do
      "muro_baft(#{s}, #{b})"
    else
      "(fn s, b -> case :binary.match(s, <<b>>) do :nomatch -> <<>>; {pos, 1} -> :binary.part(s, pos + 1, byte_size(s) - pos - 1) end end).(#{s}, #{b})"
    end
  end

  defp bytes_fold(f, z, s) do
    "(fn f, z, s -> recur = fn recur, acc, cur -> case cur do <<>> -> acc; <<b, rest::binary>> -> recur.(recur, f.(b).(rest).(acc), rest) end end; recur.(recur, z, s) end).(#{f}, #{z}, #{s})"
  end

  # A definition applied to `args`. With as many arguments as its type
  # has Πs it is a direct call. With more, the result is a function value
  # and the rest are applied with `.()`. With fewer it is a curried
  # closure over the remaining live arguments, the given ones evaluated
  # once; erased binders take no argument, as for an anonymous λ. A
  # constructor is always fully applied (the checker asks for it).
  defp emit_ref(n, args, d, book, names) do
    cond do
      ctor_name?(book, n) ->
        emit_ctor(n, args, d, book, names)

      qtys = ref_qtys(book, n) ->
        emit_ref(n, qtys, args, d, book, names)

      true ->
        "#{ename(names, n)}(#{Enum.join(Enum.map(args, &emit_db(&1, d, book, names)), ", ")})"
    end
  end

  defp emit_ref(n, qtys, args, d, book, names) do
    arity = length(qtys)
    {now, rest} = Enum.split(args, arity)

    cond do
      length(args) >= arity ->
        apply_rest(full_call(n, now, d, book, names), rest, d, book, names)

      true ->
        live_given =
          for {a, q} <- Enum.zip(now, qtys), q != :erased, do: emit_db(a, d, book, names)

        missing = Enum.drop(qtys, length(now))
        as = for {_, i} <- Enum.with_index(live_given), do: "a#{d}_#{i}"
        ys = for {q, i} <- Enum.with_index(missing), q != :erased, do: "y#{d}_#{i}"
        call = "#{ename(names, n)}(#{Enum.join(as ++ ys, ", ")})"
        closure = Enum.reduce(Enum.reverse(ys), call, fn y, acc -> "fn #{y} -> #{acc} end" end)

        if as == [],
          do: closure,
          else: "(fn #{Enum.join(as, ", ")} -> #{closure} end).(#{Enum.join(live_given, ", ")})"
    end
  end

  defp full_call(n, args, d, book, names) do
    case ieq_literal_call(n, args, d, book, names) do
      {:ok, inline} ->
        inline

      :no ->
        "#{ename(names, n)}(#{Enum.join(live_args(book, n, args, d, names), ", ")})"
    end
  end

  defp ieq_literal_call(n, args, d, book, names) do
    with %{^n => {:ieq, _}} <- Process.get({Muro.Emit, :plans}),
         [a0, a1] <- live_arg_terms(book, n, args) do
      case {unwrap_ann(a0), unwrap_ann(a1)} do
        {other, {:blit, lit}} when is_binary(lit) and byte_size(lit) <= 32 ->
          {:ok, emit_ieq_literal(emit_db(other, d, book, names), lit)}

        {{:blit, lit}, other} when is_binary(lit) and byte_size(lit) <= 32 ->
          {:ok, emit_ieq_literal(emit_db(other, d, book, names), lit)}

        _ ->
          :no
      end
    else
      _ -> :no
    end
  end

  defp live_arg_terms(book, name, args) do
    case Enum.find(
           book,
           &(Map.get(&1, :kind, :def) not in [:data, :repr] and Map.get(&1, :name) == name)
         ) do
      nil ->
        args

      dfn ->
        {:ok, ty} = Ast.to_db(dfn.type)
        qtys = qty_spine(ty)

        args
        |> Enum.zip(qtys ++ List.duplicate(:affine, length(args)))
        |> Enum.reject(fn {_, q} -> q == :erased end)
        |> Enum.map(&elem(&1, 0))
    end
  end

  defp unwrap_ann({:ann, t, _}), do: unwrap_ann(t)
  defp unwrap_ann(t), do: t

  defp emit_ieq_literal(expr, <<>>), do: "(#{expr}) == <<>>"

  defp emit_ieq_literal(expr, lit) do
    bytes = :binary.bin_to_list(lit)

    {pats, guards} =
      bytes
      |> Enum.with_index()
      |> Enum.map_reduce([], fn {c, i}, gs ->
        if (c >= ?a and c <= ?z) or (c >= ?A and c <= ?Z) do
          var = "muro__c#{i}"
          low = Bitwise.bor(c, 32)
          {var, ["Bitwise.bor(#{var}, 32) == #{low}" | gs]}
        else
          {Integer.to_string(c), gs}
        end
      end)

    pat = "<<" <> Enum.join(pats, ", ") <> ">>"

    head =
      case Enum.reverse(guards) do
        [] -> pat
        gs -> "#{pat} when #{Enum.join(gs, " and ")}"
      end

    """
    (case #{paren_scrut(expr)} do
      #{head} -> true
      _ -> false
    end)
    """
    |> String.trim()
  end

  defp apply_rest(head, [], _d, _book, _names), do: head

  defp apply_rest(head, args, d, book, names) do
    Enum.reduce(args, callable(head), fn a, acc -> "#{acc}.(#{emit_db(a, d, book, names)})" end)
  end

  defp drop_erased_head_args(h, args, book) do
    case head_qtys(h, book) do
      nil -> args
      qtys -> drop_by_qtys(args, qtys)
    end
  end

  defp drop_by_qtys([], _qtys), do: []
  defp drop_by_qtys(args, []), do: args
  defp drop_by_qtys([_ | rest], [:erased | qrest]), do: drop_by_qtys(rest, qrest)
  defp drop_by_qtys([a | rest], [_ | qrest]), do: [a | drop_by_qtys(rest, qrest)]

  defp head_qtys({:mdata, _e, p, _bs}, _book), do: qty_spine(p)
  defp head_qtys({:mnat, _e, p, _z, _s}, _book), do: qty_spine(p)
  defp head_qtys({:matom, _e, p, _bs}, _book), do: qty_spine(p)
  defp head_qtys({:memp, _e, p}, _book), do: qty_spine(p)
  defp head_qtys({:munit, _e, p, _u}, _book), do: qty_spine(p)
  defp head_qtys({:mwbool, _e, p, _bs}, _book), do: qty_spine(p)
  defp head_qtys({:mopt, _e, p, _bs}, _book), do: qty_spine(p)
  defp head_qtys({:lam, q, _, _, b}, book), do: [q | head_qtys(b, book) || []]
  defp head_qtys({:ann, t, _}, book), do: head_qtys(t, book)

  defp head_qtys(h, book) do
    case synth_type(h, book) do
      nil -> nil
      ty -> qty_spine(ty)
    end
  end

  # `case … end.(x)` does not parse; a head that is not a name or a call
  # is parenthesized before it is applied.
  defp callable(head) do
    if String.match?(head, ~r/\A[A-Za-z_][A-Za-z0-9_]*(\(.*\))?\z/s) and
         not String.contains?(head, "\n"),
       do: head,
       else: "(#{head})"
  end

  # Quantities of the Πs of a definition's type; nil for a name the book
  # does not define.
  defp ref_qtys(book, name) do
    case Enum.find(
           book,
           &(Map.get(&1, :kind, :def) not in [:data, :repr] and Map.get(&1, :name) == name)
         ) do
      nil ->
        nil

      dfn ->
        {:ok, ty} = Ast.to_db(dfn.type)
        qty_spine(ty)
    end
  end

  # An erased constructor field is not a host value. A proof is not a
  # run, so emitting it looks the name up in the run map and raises.
  # The pattern drops the same positions. The arm body stays at depth
  # `d + ar`, and a live binder keeps `x#{d + i}` for its original
  # index, so the value and the pattern still meet.
  defp emit_ctor(name, args, d, book, names) do
    xs =
      args
      |> Enum.zip(ctor_field_qtys(book, name, length(args)))
      |> Enum.reject(fn {_a, q} -> q == :erased end)
      |> Enum.map(fn {a, _q} -> emit_db(a, d, book, names) end)

    case xs do
      [] -> elixir_atom(name)
      _ -> "{#{elixir_atom(name)}, #{Enum.join(xs, ", ")}}"
    end
  end

  defp emit_ctor_pat(name, 0, _d, _body, _book), do: elixir_atom(name)

  defp emit_ctor_pat(name, ar, d, body, book) do
    vars =
      0..(ar - 1)
      |> Enum.zip(ctor_field_qtys(book, name, ar))
      |> Enum.reject(fn {_i, q} -> q == :erased end)
      |> Enum.map(fn {i, _q} -> bound_name(body, ar - 1 - i, d + i, book) end)

    case vars do
      [] -> elixir_atom(name)
      _ -> "{#{elixir_atom(name)}, #{Enum.join(vars, ", ")}}"
    end
  end

  # Quantities of one constructor's fields, padded so a missing or
  # shorter telescope keeps every argument. A book with no erased
  # constructor field stays byte-identical.
  defp ctor_field_qtys(book, name, n) do
    live = List.duplicate(:affine, n)

    case ctor_decl(book, name) do
      %{type: ty} ->
        case Ast.to_db(ty) do
          {:ok, db} -> Enum.take(qty_spine(db) ++ live, n)
          _ -> live
        end

      _ ->
        live
    end
  end

  defp ctor_decl(book, name) do
    Enum.find_value(book, fn
      %{kind: :data, ctors: cs} -> Enum.find(cs, &(&1.name == name))
      _ -> nil
    end)
  end

  # A binder the emitted term never mentions is `_`, so eval does not warn.
  defp bound_name(body, idx, slot, book) do
    if emitted_occurs?(idx, body, book), do: "x#{slot}", else: "_"
  end

  defp emitted_occurs?(i, {:var, j}, _), do: i == j
  defp emitted_occurs?(i, {:lam, _, _, _, t}, book), do: emitted_occurs?(i + 1, t, book)
  defp emitted_occurs?(i, {:su, t}, book), do: emitted_occurs?(i, t, book)
  defp emitted_occurs?(i, {:ann, e, _}, book), do: emitted_occurs?(i, e, book)
  defp emitted_occurs?(i, {:rwt, _, _, t}, book), do: emitted_occurs?(i, t, book)

  defp emitted_occurs?(i, {:pair, a, b}, book),
    do: emitted_occurs?(i, a, book) or emitted_occurs?(i, b, book)

  defp emitted_occurs?(i, {:letp, e, t}, book),
    do: emitted_occurs?(i, e, book) or emitted_occurs?(i + 2, t, book)

  defp emitted_occurs?(i, {:mnat, e, _, z, s}, book),
    do:
      emitted_occurs?(i, e, book) or emitted_occurs?(i, z, book) or
        emitted_occurs?(i + 1, s, book)

  defp emitted_occurs?(i, {:mdata, e, _, bs}, book) do
    emitted_occurs?(i, e, book) or
      Enum.any?(bs, fn {_, ar, b} -> emitted_occurs?(i + ar, b, book) end)
  end

  defp emitted_occurs?(i, {tag, e, _, bs}, book) when tag in [:mwbool, :mopt] do
    emitted_occurs?(i, e, book) or
      Enum.any?(bs, fn {_, ar, b} -> emitted_occurs?(i + ar, b, book) end)
  end

  defp emitted_occurs?(i, {:matom, e, _, bs}, book) do
    emitted_occurs?(i, e, book) or
      Enum.any?(bs, fn {_, b} -> emitted_occurs?(i, b, book) end)
  end

  defp emitted_occurs?(i, {:munit, e, _, u}, book),
    do: emitted_occurs?(i, e, book) or emitted_occurs?(i, u, book)

  defp emitted_occurs?(i, {:unf, s, f}, book),
    do: emitted_occurs?(i, s, book) or emitted_occurs?(i, f, book)

  defp emitted_occurs?(i, {:ucons, s}, book), do: emitted_occurs?(i, s, book)

  defp emitted_occurs?(i, {:addi, a, b}, book),
    do: emitted_occurs?(i, a, book) or emitted_occurs?(i, b, book)

  defp emitted_occurs?(i, {:muli, a, b}, book),
    do: emitted_occurs?(i, a, book) or emitted_occurs?(i, b, book)

  defp emitted_occurs?(i, {:addt, a, b}, book),
    do: emitted_occurs?(i, a, book) or emitted_occurs?(i, b, book)

  defp emitted_occurs?(i, {:toi64, t}, book), do: emitted_occurs?(i, t, book)

  defp emitted_occurs?(i, {:packi, a, b}, book),
    do: emitted_occurs?(i, a, book) or emitted_occurs?(i, b, book)

  defp emitted_occurs?(i, {:word, _, args}, book),
    do: Enum.any?(args, &emitted_occurs?(i, &1, book))

  defp emitted_occurs?(i, {:scat, a, b}, book),
    do: emitted_occurs?(i, a, book) or emitted_occurs?(i, b, book)

  defp emitted_occurs?(i, {:slen, a}, book), do: emitted_occurs?(i, a, book)

  defp emitted_occurs?(i, {:seq, a, b}, book),
    do: emitted_occurs?(i, a, book) or emitted_occurs?(i, b, book)

  defp emitted_occurs?(i, {:bcat, a, b}, book),
    do: emitted_occurs?(i, a, book) or emitted_occurs?(i, b, book)

  defp emitted_occurs?(i, {:blen, a}, book), do: emitted_occurs?(i, a, book)
  defp emitted_occurs?(i, {:xlen, a}, book), do: emitted_occurs?(i, a, book)

  defp emitted_occurs?(i, {:beq, a, b}, book),
    do: emitted_occurs?(i, a, book) or emitted_occurs?(i, b, book)

  defp emitted_occurs?(i, {:xeq, a, b}, book),
    do: emitted_occurs?(i, a, book) or emitted_occurs?(i, b, book)

  defp emitted_occurs?(i, {:bget, a, b}, book),
    do: emitted_occurs?(i, a, book) or emitted_occurs?(i, b, book)

  defp emitted_occurs?(i, {:aget, a, b}, book),
    do: emitted_occurs?(i, a, book) or emitted_occurs?(i, b, book)

  defp emitted_occurs?(i, {:btil, a, b}, book),
    do: emitted_occurs?(i, a, book) or emitted_occurs?(i, b, book)

  defp emitted_occurs?(i, {:baft, a, b}, book),
    do: emitted_occurs?(i, a, book) or emitted_occurs?(i, b, book)

  defp emitted_occurs?(i, {:bunc, a}, book), do: emitted_occurs?(i, a, book)
  defp emitted_occurs?(i, {:sbytes, a}, book), do: emitted_occurs?(i, a, book)

  defp emitted_occurs?(i, {:bsub, a, b, c}, book),
    do: emitted_occurs?(i, a, book) or emitted_occurs?(i, b, book) or emitted_occurs?(i, c, book)

  defp emitted_occurs?(i, {tag, ty, z, f, s}, book) when tag in [:bfold, :afold],
    do:
      emitted_occurs?(i, ty, book) or emitted_occurs?(i, z, book) or emitted_occurs?(i, f, book) or
        emitted_occurs?(i, s, book)

  defp emitted_occurs?(i, {:app, _, _} = t, book) do
    {h, args} = spine(t, [])

    case h do
      {:def, n} ->
        if ctor_name?(book, n) do
          args
          |> Enum.zip(ctor_field_qtys(book, n, length(args)))
          |> Enum.reject(fn {_a, q} -> q == :erased end)
          |> Enum.any?(fn {a, _q} -> emitted_occurs?(i, a, book) end)
        else
          args
          |> Enum.zip(arg_qtys(book, n, length(args)))
          |> Enum.reject(fn {_, q} -> q == :erased end)
          |> Enum.any?(fn {a, _} -> emitted_occurs?(i, a, book) end)
        end

      other ->
        emitted_occurs?(i, other, book) or Enum.any?(args, &emitted_occurs?(i, &1, book))
    end
  end

  defp emitted_occurs?(_, _, _), do: false

  defp arg_qtys(book, name, n) do
    case Enum.find(
           book,
           &(Map.get(&1, :kind, :def) not in [:data, :repr] and Map.get(&1, :name) == name)
         ) do
      nil ->
        List.duplicate(:affine, n)

      dfn ->
        {:ok, ty} = Ast.to_db(dfn.type)
        qtys = qty_spine(ty)
        qtys ++ List.duplicate(:affine, max(n - length(qtys), 0))
    end
  end

  defp ctor_name?(book, name) do
    Enum.any?(book, fn
      %{kind: :data, ctors: cs} -> Enum.any?(cs, &(&1.name == name))
      _ -> false
    end)
  end

  # Drop a data clause only when the scrutinee's over-approx is one
  # data type and does not include that constructor. `:any` keeps the
  # book's clauses. An empty intersection keeps them too: a wrong
  # empty set must not become an empty case.
  defp reachable_arms(e, bs, book) do
    case produced(e, book, MapSet.new()) do
      {:ctors, data, set} ->
        kept = Enum.filter(bs, &arm_kept?(&1, data, set, book))
        if kept == [], do: bs, else: kept

      _ ->
        bs
    end
  end

  defp arm_kept?({name, _, _}, data, set, book) do
    case ctor_datas(book, name) do
      [^data] -> MapSet.member?(set, name)
      _ -> true
    end
  end

  defp reset_produce do
    Process.put({__MODULE__, :produce}, %{})
    Process.delete({Muro.Emit, :def_const})
  end

  defp produce_get(name) do
    case Process.get({__MODULE__, :produce}) do
      %{^name => value} -> {:ok, value}
      _ -> :error
    end
  end

  defp produce_put(name, value) do
    map = Process.get({__MODULE__, :produce}) || %{}
    Process.put({__MODULE__, :produce}, Map.put(map, name, value))
    value
  end

  # Constructors a term can return. Unknowns are `:any`, which drops
  # nothing. A match contributes every arm, including an arm the
  # scrutinee cannot reach, so a dead arm cannot hide a constructor.
  defp produced(term, book, seen) do
    case peel_marks(term) do
      {:app, _, _} = t ->
        {head, args} = spine(t, [])
        produced_head(head, args, book, seen)

      {:def, n} ->
        produced_head({:def, n}, [], book, seen)

      {:mdata, _e, _, bs} ->
        union_bodies(bs, book, seen)

      {:mwbool, _e, _, bs} ->
        union_bodies(bs, book, seen)

      {:mopt, _e, _, bs} ->
        union_bodies(bs, book, seen)

      {:matom, _e, _, bs} ->
        union_bodies(bs, book, seen)

      {:mnat, _e, _, z, s} ->
        union_prod(produced(z, book, seen), produced(s, book, seen)) |> empty_any()

      {:munit, _e, _, u} ->
        produced(u, book, seen)

      {:letp, _e, t} ->
        produced(t, book, seen)

      _ ->
        :any
    end
  end

  defp produced_head({:def, n}, args, book, seen) do
    cond do
      ctor_name?(book, n) ->
        case ctor_data_arity(book, n) do
          {:ok, data, arity} when length(args) == arity ->
            {:ctors, data, MapSet.new([n])}

          _ ->
            :any
        end

      true ->
        case run_arity(book, n) do
          {:ok, arity} when length(args) == arity -> def_produced(n, book, seen)
          _ -> :any
        end
    end
  end

  defp produced_head(_, _, _, _), do: :any

  defp def_produced(name, book, seen) do
    if MapSet.member?(seen, name) do
      :any
    else
      case produce_get(name) do
        {:ok, value} ->
          value

        :error ->
          value =
            case Enum.find(run_defs(book), &(&1.name == name)) do
              nil ->
                :any

              %{type: ty, body: body} ->
                with {:ok, arity} <- type_arity(ty),
                     {:ok, body_db} <- Ast.to_db(body) do
                  produced(eta_body(body_db, arity), book, MapSet.put(seen, name))
                else
                  _ -> :any
                end
            end

          produce_put(name, value)
      end
    end
  end

  defp union_bodies(bs, book, seen) do
    Enum.reduce(bs, :empty, fn arm, acc ->
      body =
        case arm do
          {_, _, b} -> b
          {_, b} -> b
        end

      union_prod(acc, produced(body, book, seen))
    end)
    |> empty_any()
  end

  defp union_prod(:empty, other), do: other
  defp union_prod(other, :empty), do: other
  defp union_prod(:any, _), do: :any
  defp union_prod(_, :any), do: :any
  defp union_prod({:ctors, data, a}, {:ctors, data, b}), do: {:ctors, data, MapSet.union(a, b)}
  defp union_prod({:ctors, _, _}, {:ctors, _, _}), do: :any

  defp empty_any(:empty), do: :any
  defp empty_any(other), do: other

  defp peel_marks({:ann, e, _}), do: peel_marks(e)
  defp peel_marks({:rwt, _, _, t}), do: peel_marks(t)
  defp peel_marks(term), do: term

  defp ctor_datas(book, name) do
    for %{kind: :data, name: data, ctors: cs} <- book,
        Enum.any?(cs, &(&1.name == name)),
        do: data
  end

  defp ctor_data_arity(book, name) do
    hits =
      for %{kind: :data, name: data, ctors: cs} <- book,
          ctor <- cs,
          ctor.name == name,
          do: {data, ctor}

    case hits do
      [{data, ctor}] ->
        case type_arity(ctor.type) do
          {:ok, n} -> {:ok, data, n}
          :error -> :error
        end

      _ ->
        :error
    end
  end

  defp run_arity(book, name) do
    case Enum.find(run_defs(book), &(&1.name == name)) do
      nil -> :error
      %{type: ty} -> type_arity(ty)
    end
  end

  defp type_arity(type) do
    case Ast.to_db(type) do
      {:ok, db} ->
        {_erased, n} = telescope(db, 0, [])
        {:ok, n}

      _ ->
        :error
    end
  end

  # A value the suite can pass to `==`. Anything else is a skip reason.
  # `repr` (#131) replaces this classification.
  defp value_kind(:ze, _book), do: :value
  # A numeral literal (`3`, `plus 2 1` after normalizing) is a Nat, as a
  # chain of `suc` over `0` is (#299).
  defp value_kind({:nat, n}, _book) when is_integer(n) and n >= 0, do: :value
  defp value_kind(:one, _book), do: :value
  defp value_kind({:atom, _name}, _book), do: :value
  defp value_kind({:slit, bin}, _book) when is_binary(bin), do: :value
  defp value_kind({:blit, bin}, _book) when is_binary(bin), do: :value

  defp value_kind({:bcat, a, b}, book) do
    case value_kind(a, book) do
      :value -> value_kind(b, book)
      reason -> reason
    end
  end

  defp value_kind({:sbytes, a}, book), do: value_kind(a, book)

  defp value_kind({:scat, a, b}, book) do
    case value_kind(a, book) do
      :value -> value_kind(b, book)
      reason -> reason
    end
  end

  defp value_kind({:slen, a}, book), do: value_kind(a, book)

  defp value_kind({:seq, a, b}, book) do
    case value_kind(a, book) do
      :value -> value_kind(b, book)
      reason -> reason
    end
  end

  defp value_kind({:su, t}, book), do: value_kind(t, book)
  defp value_kind({:ann, e, _ty}, book), do: value_kind(e, book)
  defp value_kind({:rwt, _a, _b, t}, book), do: value_kind(t, book)

  defp value_kind({:pair, a, b}, book) do
    case value_kind(a, book) do
      :value -> value_kind(b, book)
      reason -> reason
    end
  end

  defp value_kind({:var, _i}, _book), do: :open

  defp value_kind({:def, name}, book) do
    if ctor_name?(book, name), do: :value, else: :open
  end

  defp value_kind({:lam, _q, _a, _x, _t}, _book), do: :function
  defp value_kind({:unf, _s, _f}, _book), do: :stream
  defp value_kind({:ucons, _s}, _book), do: :stream
  defp value_kind({:nu, _f}, _book), do: :stream
  defp value_kind({:bisim, _s, _t}, _book), do: :stream
  defp value_kind({:toi64, _t}, _book), do: :machine
  defp value_kind({:addi, _x, _y}, _book), do: :machine
  defp value_kind({:muli, _x, _y}, _book), do: :machine
  defp value_kind({:addt, _t, _u}, _book), do: :machine
  defp value_kind({:packi, _x, _y}, _book), do: :machine
  defp value_kind({:tensor, _d, _s}, _book), do: :machine
  defp value_kind(:i64, _book), do: :machine
  defp value_kind({:word, _, _}, _book), do: :machine
  defp value_kind(:f32ty, _book), do: :machine
  defp value_kind({:f32, _, _}, _book), do: :machine

  defp value_kind({:app, _, _} = term, book) do
    {head, args} = spine(term, [])

    case head do
      {:def, name} ->
        if ctor_name?(book, name) do
          value_args(args, book)
        else
          :shape
        end

      _other ->
        :shape
    end
  end

  defp value_kind(_other, _book), do: :shape

  defp value_args([], _book), do: :value

  defp value_args([arg | rest], book) do
    case value_kind(arg, book) do
      :value -> value_args(rest, book)
      reason -> reason
    end
  end

  defp live_args(book, name, args, d, names) do
    case Enum.find(
           book,
           &(Map.get(&1, :kind, :def) not in [:data, :repr] and Map.get(&1, :name) == name)
         ) do
      nil ->
        Enum.map(args, &emit_db(&1, d, book, names))

      dfn ->
        {:ok, ty} = Ast.to_db(dfn.type)
        qtys = qty_spine(ty)

        args
        |> Enum.zip(qtys ++ List.duplicate(:affine, length(args)))
        |> Enum.reject(fn {_, q} -> q == :erased end)
        |> Enum.map(fn {a, _} -> emit_db(a, d, book, names) end)
    end
  end

  defp qty_spine({:pi, q, _, _, b}), do: [q | qty_spine(b)]
  defp qty_spine(_), do: []

  defp spine({:app, f, a}, acc), do: spine(f, [a | acc])
  defp spine(h, acc), do: {h, acc}

  defp elixir_atom(name), do: ":" <> elixir_atom_name(name)

  # The host spelling of one source identifier. A hyphen folds to `_`.
  # If that fold is already a function name (`^[a-z_][A-Za-z0-9_]*$`, no
  # `__`, not reserved), the fold is the spelling: `golden-silence` is
  # `golden_silence`. A name that is already that shape stays itself.
  # Everything else is `muro__` plus `Name.encode/1` of the source name
  # (`Bit`, `and`, `?`, `!`, a scalar outside the alphabet). The escape
  # contains `__` only as that prefix. Two source names that reach one
  # spelling are refused by `elixir_clash/1`; within a book the map is
  # injective. `?` and `!` are not kept: a claim suffix would follow
  # them (`foo?_2`), which Elixir rejects.
  @elixir_spelling "0.20.17"

  @doc """
  Elixir function name of one source identifier.

  A hyphen folds to `_`. `foo_bar`, `fromMaybe`, `muro_and`, and
  `golden-silence` (as `golden_silence`) stay or become that fold when
  it is already a function name. An uppercase first letter, a leading
  digit, `?` or `!`, a reserved word, a fold that contains `__`, or a
  scalar outside the alphabet becomes `muro__` plus
  `Muro.Emit.Name.encode/1` of the source name.
  """
  def elixir_base(name) when is_binary(name) do
    folded = String.replace(name, "-", "_")

    if kept_function?(folded) and not MapSet.member?(@elixir_reserved, folded) do
      folded
    else
      "muro__" <> Name.encode(name)
    end
  end

  @doc """
  The Muro version that introduced the current Elixir host spelling.

  A committed module whose header names an older version may still
  carry the 0.20.4 `muro__` spelling of a hyphenated run.
  `mix muro.gen` prints the host names that changed in that case.
  """
  def elixir_spelling, do: @elixir_spelling

  @doc """
  `:ok` when every run and every meeting in `book` has a distinct
  `elixir_base/1` spelling. `{:error, message}` names both source
  names when two of them reach one Elixir function.
  """
  def elixir_clash(book) when is_list(book) do
    book
    |> elixir_host_entries()
    |> elixir_clash_seen(%{})
  end

  defp elixir_host_entries(book) do
    Enum.filter(book, fn d ->
      Map.get(d, :kind, :def) not in [:data, :repr] and
        (Map.get(d, :mode) == :run or Map.get(d, :kind) == :meet)
    end)
  end

  defp elixir_clash_seen([], _seen), do: :ok

  defp elixir_clash_seen([d | rest], seen) do
    host = elixir_base(d.name)

    case Map.fetch(seen, host) do
      {:ok, prev} ->
        {:error,
         "#{Muro.Print.loc_prefix(Map.get(prev, :loc))}#{prev.name} and #{d.name} spell one Elixir function\n" <>
           "#{Muro.Print.loc_prefix(Map.get(d, :loc))}#{prev.name} and #{d.name} spell one Elixir function"}

      :error ->
        elixir_clash_seen(rest, Map.put(seen, host, d))
    end
  end

  @doc """
  Host function names in `old_body` that this spelling rewrites.

  Each pair is `{old, new}`: a `muro__` spelling whose source folds to
  a name present in `new_body`. Used when a committed module's header
  is older than `elixir_spelling/0`.
  """
  def elixir_host_renames(old_body, new_body)
      when is_binary(old_body) and is_binary(new_body) do
    new = MapSet.new(elixir_def_names(new_body))

    old_body
    |> elixir_def_names()
    |> Enum.flat_map(fn name ->
      case elixir_source(name) do
        {:ok, source} ->
          folded = elixir_base(source)

          if folded != name and MapSet.member?(new, folded) do
            [{name, folded}]
          else
            []
          end

        :error ->
          []
      end
    end)
    |> Enum.uniq()
  end

  defp elixir_def_names(body) do
    Regex.scan(~r/^[ \t]*defp? ([A-Za-z_][A-Za-z0-9_]*)/m, body)
    |> Enum.map(fn [_all, name] -> name end)
  end

  @doc """
  Atom spelling of a source constructor or tag.

  A valid unquoted atom with no `__` stays itself, so `:true`, `:Bit`,
  `:just`, and `:nil` stay. Anything else uses `elixir_base/1`. That
  image contains `__`, which a kept atom does not, so the two branches
  are disjoint. A function still uses `elixir_base/1` only: the atom
  `:and` and the function `muro__and` are different spellings.
  """
  def elixir_atom_name(name) when is_binary(name) do
    if String.match?(name, ~r/^[A-Za-z_][A-Za-z0-9_]*[?!]?$/) and not String.contains?(name, "__") do
      name
    else
      elixir_base(name)
    end
  end

  @doc """
  Inverse of the `muro__` escape, and of a spelling that was kept.

  A spelling that begins with `muro__` is `Name.decode/1` of the rest.
  Any other spelling is itself. `Name.encode/1` writes no underscore, so
  the prefix splits in one place. A hyphenated source whose fold is a
  function name is not recovered: `elixir_source("golden_silence")` is
  `{:ok, "golden_silence"}`. `source_ctor/2` is the book-aware inverse
  for constructors.

  This is the spelling inverse, not a lookup among one declaration's
  constructors. `elixir_source("muro__iszdon")` is `{:ok, "is-on"}` even
  when a constructor is named `muro__iszdon`. `source_ctor/2` is that
  lookup, and it is the only place a host label becomes a constructor.
  """
  def elixir_source("muro__" <> rest), do: Name.decode(rest)
  def elixir_source(spelling) when is_binary(spelling), do: {:ok, spelling}

  @doc """
  Source constructor named by a host label, or `:error`.

  `names` are the source constructors of one declaration. A label equal
  to `elixir_atom_name/1` of one of them is that constructor. A label
  that is itself one of those names is that constructor. When both
  apply, the host atom wins: the label `is_on` is `is-on` when that
  declaration has `is-on`. A constructor named `muro__iszdon` stays
  that source name as a label. Callers do not decode it again.
  """
  def source_ctor(names, label) when is_binary(label) do
    set = if is_struct(names, MapSet), do: names, else: MapSet.new(names)

    case Enum.find(set, fn name -> elixir_atom_name(name) == label end) do
      name when is_binary(name) ->
        {:ok, name}

      nil ->
        if MapSet.member?(set, label), do: {:ok, label}, else: :error
    end
  end

  @doc """
  Module alias of one source name.

  A snake name matching `^[a-z][a-z0-9]*(_[a-z0-9]+)*$` is camelized, so
  `pong` is `Pong`, `foo_bar` is `FooBar`, and `grant-end` is `GrantEnd`.
  Every other spelling is `M` plus `elixir_base/1`. Camelizing an escape
  would collide: `muro__and` and `muro_and` both become `MuroAnd`, and
  `_foo` becomes `Foo`.
  """
  def elixir_alias(name) when is_binary(name) do
    base = elixir_base(name)

    if String.match?(base, ~r/^[a-z][a-z0-9]*(_[a-z0-9]+)*$/) do
      Macro.camelize(base)
    else
      "M" <> base
    end
  end

  defp kept_function?(name) do
    String.match?(name, ~r/^[a-z_][A-Za-z0-9_]*$/) and not String.contains?(name, "__")
  end

  defp ename(names, name), do: Map.fetch!(names, name)

  # Same suffix as the C, Rust, and Zig emitters. Elixir spellings are
  # not in those two spaces; only the numeric tail is shared.
  defp claim(base, used), do: Name.claim(base, used)

  # Index 0 is the innermost binder (de Bruijn 0).
  defp word_kind_spine(ty), do: word_kind_spine(ty, [])
  defp word_kind_spine({:pi, _, a, _, b}, acc), do: word_kind_spine(b, [kind_of_annot(a) | acc])
  defp word_kind_spine(_, acc), do: acc

  # Domain of each Π, innermost first. A domain is stored as it is written:
  # its free indices name the binders outside that domain, not the domain's
  # own binder. `synth_type/2` shifts by the lookup index plus one.
  defp binder_type_spine(ty), do: binder_type_spine(ty, [])
  defp binder_type_spine({:pi, _, a, _, b}, acc), do: binder_type_spine(b, [a | acc])
  defp binder_type_spine(_, acc), do: acc

  defp kind_of_annot(:i64), do: :i64
  defp kind_of_annot({:word, {:ty, k}, []}), do: k
  defp kind_of_annot({:word, {:optk, k}, []}), do: {:opt, k}

  defp kind_of_annot({:word, :opt, [a]}) do
    case kind_of_annot(a) do
      nil -> nil
      k -> {:opt, k}
    end
  end

  defp kind_of_annot({:word, :bool, []}), do: :bool
  defp kind_of_annot({:ann, _, a}), do: kind_of_annot(a)
  defp kind_of_annot(_), do: nil

  # Kinds and types of one match arm, innermost first, length `ar`.
  # Erased fields stay in the list: the arm body is still under `ar`
  # de Bruijn binders, and the host pattern drops those positions.
  # A field type is the constructor's domain, with data parameters and
  # indices taken from the scrutinee and with an index that is a previous
  # field substituted from the scrutinee's index.
  defp ctor_binders(book, name, ar, scrut) do
    blank = List.duplicate(nil, ar)

    with %{type: ty} <- ctor_decl(book, name),
         data when not is_nil(data) <- data_of_ctor(book, name),
         {:ok, db} <- Ast.to_db(ty) do
      scrut_ty = synth_type(scrut, book)
      nmap = param_map(data, scrut_ty, book)
      {fields, ret} = open_fields(db, 0, nmap, [])
      vals = index_vals(data, ret, length(fields), scrut_ty, book)

      types =
        fields
        |> Enum.with_index()
        |> Enum.map(fn {{_q, field_ty}, i} -> apply_field_vals(field_ty, vals, i) end)

      pack_binders(types, ar)
    else
      _ -> {blank, blank}
    end
  end

  defp pack_binders(types, ar) do
    padded = Enum.take(types ++ List.duplicate(nil, ar), ar)
    rev = Enum.reverse(padded)
    {Enum.map(rev, &kind_of_annot/1), rev}
  end

  defp data_of_ctor(book, name) do
    Enum.find_value(book, fn
      %{kind: :data, ctors: cs} = data ->
        if Enum.any?(cs, &(&1.name == name)), do: data

      _ ->
        nil
    end)
  end

  defp open_fields({:ann, t, _}, depth, nmap, acc), do: open_fields(t, depth, nmap, acc)

  defp open_fields({:pi, _q, a, _, b}, depth, nmap, acc) do
    open_fields(b, depth + 1, nmap, [{nil, subst_names(a, nmap, depth)} | acc])
  end

  defp open_fields(ret, depth, nmap, acc) do
    {Enum.reverse(acc), subst_names(ret, nmap, depth)}
  end

  defp param_map(_data, nil, _book), do: %{}

  defp param_map(data, ty, book) do
    case data_spine(ty, book) do
      {n, args} when n == data.name ->
        names = for {_, x, _} <- data.params ++ Map.get(data, :indices, []), do: x
        Map.new(Enum.zip(names, args))

      _ ->
        %{}
    end
  end

  defp index_vals(_data, _ret, _nfields, nil, _book), do: %{}

  defp index_vals(data, ret, nfields, scrut_ty, book) do
    case data_spine(scrut_ty, book) do
      {n, args} when n == data.name ->
        np = length(data.params)
        scrut_idx = Enum.drop(args, np)
        {_h, cargs} = spine(ret, [])
        ctor_idx = Enum.drop(cargs, np)

        Enum.zip(ctor_idx, scrut_idx)
        |> Enum.reduce(%{}, fn {c, s}, acc -> match_index(c, s, nfields, acc) end)

      _ ->
        %{}
    end
  end

  defp data_spine({:ann, t, _}, book), do: data_spine(t, book)

  defp data_spine(ty, book) do
    {h, args} = spine(ty, [])

    case h do
      {:def, n} -> if data_decl(book, n), do: {n, args}, else: nil
      _ -> nil
    end
  end

  defp data_decl(book, name) do
    Enum.find(book, &(Map.get(&1, :kind) == :data and &1.name == name))
  end

  # A constructor index that is a field variable is that field's value.
  # `j` is the field counted from the outside.
  defp match_index({:var, i}, scrut, nfields, acc) when is_integer(i) and i < nfields do
    Map.put(acc, nfields - 1 - i, scrut)
  end

  defp match_index({:ann, c, _}, s, nfields, acc), do: match_index(c, s, nfields, acc)
  defp match_index(c, {:ann, s, _}, nfields, acc), do: match_index(c, s, nfields, acc)

  defp match_index({:app, fc, ac}, {:app, fs, as}, nfields, acc) do
    acc = match_index(fc, fs, nfields, acc)
    match_index(ac, as, nfields, acc)
  end

  defp match_index({:su, c}, {:su, s}, nfields, acc), do: match_index(c, s, nfields, acc)

  defp match_index({:word, op, cs}, {:word, op, ss}, nfields, acc)
       when length(cs) == length(ss) do
    Enum.reduce(Enum.zip(cs, ss), acc, fn {c, s}, a -> match_index(c, s, nfields, a) end)
  end

  defp match_index(_, _, _, acc), do: acc

  defp apply_field_vals(ty, vals, _depth) when map_size(vals) == 0, do: ty

  defp apply_field_vals(ty, vals, depth) do
    Muro.Subst.sub(
      fn i ->
        if i < depth do
          case Map.get(vals, depth - 1 - i) do
            nil -> {:var, i}
            term -> Muro.Subst.ren(&(&1 + depth), term)
          end
        else
          {:var, i}
        end
      end,
      ty
    )
  end

  defp subst_names({:var, _} = t, _map, _depth), do: t

  defp subst_names({:def, n}, map, depth) do
    case Map.fetch(map, n) do
      {:ok, term} -> Muro.Subst.ren(&(&1 + depth), term)
      :error -> {:def, n}
    end
  end

  defp subst_names({:pi, q, a, x, b}, map, depth) do
    {:pi, q, subst_names(a, map, depth), x, subst_names(b, map, depth + 1)}
  end

  defp subst_names({:lam, q, a, x, t}, map, depth) do
    {:lam, q, subst_names(a, map, depth), x, subst_names(t, map, depth + 1)}
  end

  defp subst_names({:app, f, a}, map, depth) do
    {:app, subst_names(f, map, depth), subst_names(a, map, depth)}
  end

  defp subst_names({:ann, t, a}, map, depth) do
    {:ann, subst_names(t, map, depth), subst_names(a, map, depth)}
  end

  defp subst_names({:word, op, args}, map, depth) do
    {:word, op, Enum.map(args, &subst_names(&1, map, depth))}
  end

  defp subst_names({:prod, a, b}, map, depth) do
    {:prod, subst_names(a, map, depth), subst_names(b, map, depth)}
  end

  defp subst_names({:stream, a}, map, depth), do: {:stream, subst_names(a, map, depth)}
  defp subst_names({:su, t}, map, depth), do: {:su, subst_names(t, map, depth)}
  defp subst_names(t, _map, _depth), do: t

  # Type of a term in the current context, when the binder stack or the
  # term's own shape names one. Used to instantiate constructor fields.
  defp synth_type({:var, i}, _book) do
    case Enum.at(Process.get({Muro.Emit, :binder_types}) || [], i) do
      nil -> nil
      ty -> Muro.Subst.ren(&(&1 + i + 1), ty)
    end
  end

  defp synth_type({:ann, e, a}, book), do: synth_type(e, book) || a
  defp synth_type({:word, {:lit, k, _}, _}, _book), do: word_type(k)
  defp synth_type({:word, {:of, k}, _}, _book), do: word_type(k)
  defp synth_type({:word, {:cast, k}, _}, _book), do: word_type(k)
  defp synth_type({:word, {:ty, k}, []}, _book), do: word_type(k)
  defp synth_type({:word, :bool, []}, _book), do: {:word, :bool, []}
  defp synth_type({:word, {:optk, k}, []}, _book), do: {:word, {:optk, k}, []}
  defp synth_type(:i64, _book), do: :i64
  defp synth_type(:typ, _book), do: :typ
  defp synth_type(:nat, _book), do: :nat

  defp synth_type({:word, :some, [t]}, book) do
    case synth_type(t, book) do
      nil -> nil
      a -> {:word, :opt, [a]}
    end
  end

  defp synth_type({:word, :none, _}, _book), do: {:word, :opt, [:typ]}

  defp synth_type({:pair, a, b}, book) do
    ta = synth_type(a, book)
    tb = synth_type(b, book)
    if ta == nil and tb == nil, do: nil, else: {:prod, ta, tb}
  end

  defp synth_type({:app, _, _} = t, book) do
    {h, args} = spine(t, [])

    case h do
      {:def, n} -> synth_app(n, args, book)
      _ -> nil
    end
  end

  defp synth_type(_, _), do: nil

  defp synth_app(n, args, book) do
    cond do
      data_decl(book, n) ->
        nil

      ctor = ctor_decl(book, n) ->
        case Ast.to_db(ctor.type) do
          {:ok, db} -> inst_ctor(db, args, param_names(book, n), book)
          _ -> nil
        end

      true ->
        case Enum.find(book, &(Map.get(&1, :name) == n and Map.get(&1, :kind, :def) == :def)) do
          %{type: ty} ->
            case Ast.to_db(ty) do
              {:ok, db} -> inst_telescope(db, args)
              _ -> nil
            end

          _ ->
            nil
        end
    end
  end

  defp inst_telescope(ty, []), do: ty
  defp inst_telescope({:pi, _, _, _, b}, [a | as]), do: inst_telescope(Muro.Subst.inst(b, a), as)
  defp inst_telescope(_, _), do: nil

  # A data parameter is a free name on the constructor, not a binder of
  # the telescope. An argument whose domain is that name solves it, so
  # `w (toU8 2) (toU64 6)` has result `Wrap U64` and the field `x : A` is U64.
  defp inst_ctor(ty, args, params, book) do
    case inst_ctor_go(ty, args, %{}, params, book) do
      {:ok, ret} -> ret
      :error -> nil
    end
  end

  defp inst_ctor_go({:ann, t, _}, args, solved, params, book),
    do: inst_ctor_go(t, args, solved, params, book)

  defp inst_ctor_go(ty, [], solved, _params, _book), do: {:ok, subst_names(ty, solved, 0)}

  defp inst_ctor_go({:pi, _, a, _, b}, [arg | as], solved, params, book) do
    domain = subst_names(a, solved, 0)
    solved = bind_param(domain, synth_type(arg, book), solved, params)
    inst_ctor_go(Muro.Subst.inst(b, arg), as, solved, params, book)
  end

  defp inst_ctor_go(_, _, _, _, _), do: :error

  defp bind_param({:def, n}, ty, solved, params) when is_binary(n) and not is_nil(ty) do
    if n in params, do: Map.put_new(solved, n, ty), else: solved
  end

  defp bind_param(_, _, solved, _), do: solved

  defp param_names(book, ctor) do
    case data_of_ctor(book, ctor) do
      %{params: ps} -> Enum.map(ps, fn {_, x, _} -> x end)
      _ -> []
    end
  end

  defp opt_inner({:word, :opt, [a]}), do: a
  defp opt_inner({:word, {:optk, k}, []}), do: word_type(k)
  defp opt_inner(_), do: nil

  defp word_type(:i64), do: :i64
  defp word_type(k) when k in [:u8, :u32, :u64], do: {:word, {:ty, k}, []}
  defp word_type(_), do: nil

  # `b` is de Bruijn 0. Its type is weakened under `a`.
  defp let_binders(e, book) do
    case synth_type(e, book) do
      {:prod, a, b} ->
        {[kind_of_annot(b), kind_of_annot(a)], [wk_type(b), a]}

      _ ->
        {[nil, nil], [nil, nil]}
    end
  end

  defp wk_type(nil), do: nil
  defp wk_type(t), do: Muro.Subst.wk(t)

  defp with_kinds(ks, fun), do: with_frame(ks, List.duplicate(nil, length(ks)), nils(ks), fun)

  defp with_typed(ks, tys, fun), do: with_frame(ks, List.duplicate(nil, length(ks)), tys, fun)

  defp with_frame(ks, rs, tys, fun) do
    push_frame(ks, rs, tys)

    try do
      fun.()
    after
      pop_kinds(length(ks))
    end
  end

  defp push_frame(ks, rs, tys) do
    Process.put({Muro.Emit, :word_kinds}, ks ++ (Process.get({Muro.Emit, :word_kinds}) || []))
    Process.put({Muro.Emit, :word_ranges}, rs ++ (Process.get({Muro.Emit, :word_ranges}) || []))

    Process.put(
      {Muro.Emit, :binder_types},
      tys ++ (Process.get({Muro.Emit, :binder_types}) || [])
    )
  end

  defp nils(ks), do: List.duplicate(nil, length(ks))

  defp pop_kinds(n) do
    Process.put(
      {Muro.Emit, :word_kinds},
      Enum.drop(Process.get({Muro.Emit, :word_kinds}) || [], n)
    )

    Process.put(
      {Muro.Emit, :word_ranges},
      Enum.drop(Process.get({Muro.Emit, :word_ranges}) || [], n)
    )

    Process.put(
      {Muro.Emit, :binder_types},
      Enum.drop(Process.get({Muro.Emit, :binder_types}) || [], n)
    )
  end

  defp emit_word({:lit, k, n}, [], _d, _book, _names) do
    Integer.to_string(Muro.Word.residue(k, n))
  end

  defp emit_word(true, [], _d, _book, _names), do: "true"
  defp emit_word(false, [], _d, _book, _names), do: "false"
  defp emit_word(:none, [], _d, _book, _names), do: ":none"

  defp emit_word({:of, k}, [{:nat, n}], _d, _book, _names) when is_integer(n) and n >= 0 do
    Integer.to_string(Muro.Word.residue(k, n))
  end

  defp emit_word({:of, k}, [t], d, book, names) do
    if k in [:u8, :u32, :u64] do
      case const_nat(t, book) do
        {:ok, n, used} ->
          note_folded(used)
          Integer.to_string(Muro.Word.residue(k, n))

        :error ->
          unsigned_box(k, t, emit_db(t, d, book, names), book)
      end
    else
      "Muro.Word.of(#{inspect(k)}, #{emit_db(t, d, book, names)})"
    end
  end

  # A residue is a non-negative integer, so it is already that Nat.
  defp emit_word(:ton, [t], d, book, names), do: emit_db(t, d, book, names)

  defp emit_word(op, [x, y], d, book, names) when op in [:add, :sub, :mul] do
    case const_word({:word, op, [x, y]}, book) do
      {:ok, _k, v, used} ->
        note_folded(used)
        Integer.to_string(v)

      :error ->
        fun = %{add: "add", sub: "sub", mul: "mul"}
        word_bin(fun[op], x, y, d, book, names, op)
    end
  end

  defp emit_word(op, [x, y], d, book, names) when op in [:and, :or, :xor] do
    case const_word({:word, op, [x, y]}, book) do
      {:ok, _k, v, used} ->
        note_folded(used)
        Integer.to_string(v)

      :error ->
        fun = %{and: "band", or: "bor", xor: "bxor"}
        word_bin(fun[op], x, y, d, book, names, op)
    end
  end

  defp emit_word(:not, [x], d, book, names) do
    case const_word({:word, :not, [x]}, book) do
      {:ok, _k, v, used} ->
        note_folded(used)
        Integer.to_string(v)

      :error ->
        k = need_kind(x, book, :not)
        src = emit_db(x, d, book, names)

        if k in [:u8, :u32, :u64] do
          "Bitwise.bxor(#{operand(k, {x, src}, book)}, #{unsigned_mask(k)})"
        else
          "Muro.Word.bnot(#{inspect(k)}, #{src})"
        end
    end
  end

  defp emit_word(op, [x, y], d, book, names) when op in [:eq, :lt, :le] do
    case const_cmp(op, x, y, book) do
      {:ok, b, used} ->
        note_folded(used)
        if b, do: "true", else: "false"

      :error ->
        fun = %{eq: "eq?", lt: "lt?", le: "le?"}
        word_bin(fun[op], x, y, d, book, names, op)
    end
  end

  defp emit_word(op, [x, y], d, book, names) when op in [:cadd, :csub, :cmul] do
    case const_opt(op, x, y, book) do
      {:ok, res, used} ->
        note_folded(used)
        emit_const_opt(res)

      :error ->
        fun = %{cadd: "checked_add", csub: "checked_sub", cmul: "checked_mul"}
        word_bin(fun[op], x, y, d, book, names, op)
    end
  end

  defp emit_word(:div, [x, y], d, book, names) do
    case const_opt(:div, x, y, book) do
      {:ok, res, used} ->
        note_folded(used)
        emit_const_opt(res)

      :error ->
        word_bin("divide", x, y, d, book, names, :div)
    end
  end

  defp emit_word(:rem, [x, y], d, book, names) do
    case const_opt(:rem, x, y, book) do
      {:ok, res, used} ->
        note_folded(used)
        emit_const_opt(res)

      :error ->
        word_bin("remainder", x, y, d, book, names, :rem)
    end
  end

  defp emit_word(op, [x, amt], d, book, names) when op in [:shl, :shr] do
    case const_word({:word, op, [x, amt]}, book) do
      {:ok, _k, v, used} ->
        note_folded(used)
        Integer.to_string(v)

      :error ->
        k = need_kind(x, book, op)
        xs = emit_db(x, d, book, names)
        emit_shift(op, k, {x, xs}, amt, d, book, names)
    end
  end

  defp emit_word({:cast, k}, [x], d, book, names) do
    if k in [:u8, :u32, :u64] do
      case const_word({:word, {:cast, k}, [x]}, book) do
        {:ok, _k, v, used} ->
          note_folded(used)
          Integer.to_string(v)

        :error ->
          unsigned_box(k, x, emit_db(x, d, book, names), book)
      end
    else
      "Muro.Word.cast(#{inspect(k)}, #{emit_db(x, d, book, names)})"
    end
  end

  defp emit_word(:some, [x], d, book, names) do
    "{:some, #{emit_db(x, d, book, names)}}"
  end

  defp emit_word(_op, _args, _d, _book, _names), do: "raise \"erased term\""

  defp emit_const_opt(:none), do: ":none"
  defp emit_const_opt({:some, n}), do: "{:some, #{n}}"

  defp emit_shift(op, k, {x, xs}, amt, d, book, names) when k in [:u8, :u32, :u64] do
    case const_nat(amt, book) do
      {:ok, 0, used} ->
        note_folded(used)
        operand(k, {x, xs}, book)

      {:ok, n, used} when n > 0 ->
        if n < Muro.Word.bits(k) do
          note_folded(used)
          op_x = operand(k, {x, xs}, book)

          case op do
            :shr ->
              "Bitwise.bsr(#{op_x}, #{n})"

            :shl ->
              r = shl_range(residue_range(k, word_range(x, book)), n)
              box_range(k, r, "Bitwise.bsl(#{op_x}, #{n})")
          end
        else
          fun = if op == :shl, do: "shl", else: "shr"
          "Muro.Word.#{fun}(#{inspect(k)}, #{xs}, #{emit_db(amt, d, book, names)})"
        end

      :error ->
        fun = if op == :shl, do: "shl", else: "shr"
        "Muro.Word.#{fun}(#{inspect(k)}, #{xs}, #{emit_db(amt, d, book, names)})"
    end
  end

  defp emit_shift(op, k, {_x, xs}, amt, d, book, names) do
    fun = if op == :shl, do: "shl", else: "shr"
    "Muro.Word.#{fun}(#{inspect(k)}, #{xs}, #{emit_db(amt, d, book, names)})"
  end

  # ---- constant folding for unsigned words -------------------------------
  #
  # Closed unsigned word expressions (and nullary constant run definitions)
  # evaluate with exact `Muro.Word` semantics at emit time, avoiding runtime
  # bitwise/arithmetic calls on constants such as `noti leadStop`. Signed
  # words stay on `Muro.Word`.

  defp const_word(t, book), do: const_word(t, book, MapSet.new())

  defp const_word({:ann, e, _}, book, seen), do: const_word(e, book, seen)
  defp const_word({:rwt, _, _, u}, book, seen), do: const_word(u, book, seen)

  defp const_word({:word, {:lit, k, n}, []}, _book, _seen)
       when k in [:u8, :u32, :u64] and is_integer(n) do
    {:ok, k, Muro.Word.residue(k, n), []}
  end

  defp const_word({:word, {:of, k}, [t]}, book, seen) when k in [:u8, :u32, :u64] do
    case const_nat(t, book, seen) do
      {:ok, n, used} -> {:ok, k, Muro.Word.of(k, n), used}
      :error -> :error
    end
  end

  defp const_word({:word, {:cast, k}, [x]}, book, seen) when k in [:u8, :u32, :u64] do
    case const_word(x, book, seen) do
      {:ok, _k0, v, used} -> {:ok, k, Muro.Word.cast(k, v), used}
      :error -> :error
    end
  end

  defp const_word({:word, :not, [x]}, book, seen) do
    case const_word(x, book, seen) do
      {:ok, k, v, used} -> {:ok, k, Muro.Word.bnot(k, v), used}
      :error -> :error
    end
  end

  defp const_word({:word, op, [x, y]}, book, seen)
       when op in [:add, :sub, :mul, :and, :or, :xor] do
    with {:ok, k, vx, ux} <- const_word(x, book, seen),
         {:ok, ^k, vy, uy} <- const_word(y, book, seen) do
      {:ok, k, apply_const_bin(op, k, vx, vy), ux ++ uy}
    else
      _ -> :error
    end
  end

  defp const_word({:word, op, [x, amt]}, book, seen) when op in [:shl, :shr] do
    with {:ok, k, vx, ux} <- const_word(x, book, seen),
         {:ok, n, ua} <- const_nat(amt, book, seen) do
      v = if op == :shl, do: Muro.Word.shl(k, vx, n), else: Muro.Word.shr(k, vx, n)
      {:ok, k, v, ux ++ ua}
    else
      _ -> :error
    end
  end

  defp const_word({:def, n}, book, seen) when is_binary(n) do
    def_const(:word, n, book, seen)
  end

  defp const_word(_, _book, _seen), do: :error

  defp const_nat(t, book), do: const_nat(t, book, MapSet.new())

  defp const_nat(:ze, _book, _seen), do: {:ok, 0, []}
  defp const_nat({:nat, n}, _book, _seen) when is_integer(n) and n >= 0, do: {:ok, n, []}
  defp const_nat({:ann, e, _}, book, seen), do: const_nat(e, book, seen)
  defp const_nat({:rwt, _, _, u}, book, seen), do: const_nat(u, book, seen)

  defp const_nat({:su, u}, book, seen) do
    case const_nat(u, book, seen) do
      {:ok, n, used} -> {:ok, n + 1, used}
      :error -> :error
    end
  end

  defp const_nat({:word, :ton, [w]}, book, seen) do
    case const_word(w, book, seen) do
      {:ok, _k, v, used} -> {:ok, v, used}
      :error -> :error
    end
  end

  defp const_nat({:def, n}, book, seen) when is_binary(n) do
    def_const(:nat, n, book, seen)
  end

  defp const_nat(_, _book, _seen), do: :error

  defp const_cmp(op, x, y, book) do
    with {:ok, k, vx, ux} <- const_word(x, book),
         {:ok, ^k, vy, uy} <- const_word(y, book) do
      b =
        case op do
          :eq -> Muro.Word.eq?(k, vx, vy)
          :lt -> Muro.Word.lt?(k, vx, vy)
          :le -> Muro.Word.le?(k, vx, vy)
        end

      {:ok, b, ux ++ uy}
    else
      _ -> :error
    end
  end

  defp const_opt(op, x, y, book) do
    with {:ok, k, vx, ux} <- const_word(x, book),
         {:ok, ^k, vy, uy} <- const_word(y, book) do
      res =
        case op do
          :cadd -> Muro.Word.checked_add(k, vx, vy)
          :csub -> Muro.Word.checked_sub(k, vx, vy)
          :cmul -> Muro.Word.checked_mul(k, vx, vy)
          :div -> Muro.Word.divide(k, vx, vy)
          :rem -> Muro.Word.remainder(k, vx, vy)
        end

      {:ok, res, ux ++ uy}
    else
      _ -> :error
    end
  end

  defp apply_const_bin(:add, k, x, y), do: Muro.Word.add(k, x, y)
  defp apply_const_bin(:sub, k, x, y), do: Muro.Word.sub(k, x, y)
  defp apply_const_bin(:mul, k, x, y), do: Muro.Word.mul(k, x, y)
  defp apply_const_bin(:and, k, x, y), do: Muro.Word.band(k, x, y)
  defp apply_const_bin(:or, k, x, y), do: Muro.Word.bor(k, x, y)
  defp apply_const_bin(:xor, k, x, y), do: Muro.Word.bxor(k, x, y)

  defp def_const(kind, n, book, seen) do
    if MapSet.member?(seen, n) do
      :error
    else
      key = {Muro.Emit, :def_const}
      memo = Process.get(key) || %{}
      entry = {kind, n}

      case memo do
        %{^entry => res} ->
          res

        _ ->
          res =
            case nullary_run_body(n, book) do
              {:ok, body_db} ->
                seen2 = MapSet.put(seen, n)

                case kind do
                  :word ->
                    case const_word(body_db, book, seen2) do
                      {:ok, k, v, used} -> {:ok, k, v, [n | used]}
                      :error -> :error
                    end

                  :nat ->
                    case const_nat(body_db, book, seen2) do
                      {:ok, v, used} -> {:ok, v, [n | used]}
                      :error -> :error
                    end
                end

              :error ->
                :error
            end

          Process.put(key, Map.put(Process.get(key) || %{}, entry, res))
          res
      end
    end
  end

  defp nullary_run_body(n, book) do
    plans = Process.get({Muro.Emit, :plans}) || %{}

    with false <- Map.has_key?(plans, n),
         %{type: ty, body: body} = d <- Enum.find(run_defs(book), &(&1.name == n)),
         nil <- Muro.Emit.F32Refuse.note(d),
         :error <- Muro.Emit.NatPrim.body(d, book),
         {:ok, ty_db} <- Ast.to_db(ty),
         {[], 0} <- telescope(ty_db, 0, []),
         {:ok, body_db} <- Ast.to_db(body) do
      {:ok, body_db}
    else
      _ -> :error
    end
  end

  # An unsigned residue is the low bits of the integer, including a
  # negative one (two's complement). `Bitwise.band` compiles to the
  # `band` bif, so a per-byte word op is not a `Muro.Word` call.
  # Signed words stay on `Muro.Word`.
  #
  # A mask is dropped when `word_range/2` proves the operand is already
  # in `[0, 2^w - 1]`; `band` of such an integer with the mask is that
  # integer. A U64 mask that stays is `muro_u64/1`: `2^64 - 1` is not a
  # small integer on a 64-bit BEAM, so `Bitwise.band` with it is a
  # bignum operation. `muro_u64/1` returns a small non-negative integer
  # as itself and calls the same `Bitwise.band` on anything else.
  # The guard is strict `< 2^59 - 1`. The helper is inlined, and a
  # later use turns `<= 2^59 - 1` around into `>= 2^59`, a bignum, so
  # the test leaves the small-integer path. `<` keeps both forms on
  # small integers. `2^59 - 1` falls through to `Bitwise.band`, which
  # returns it unchanged.
  defp word_bin(fun, x, y, d, book, names, op) do
    k = operand_kind(x, y, book, op)
    xs = emit_db(x, d, book, names)
    ys = emit_db(y, d, book, names)

    if k in [:u8, :u32, :u64] do
      unsigned_word(fun, k, {x, xs}, {y, ys}, book)
    else
      "Muro.Word.#{fun}(#{inspect(k)}, #{xs}, #{ys})"
    end
  end

  @u64_mask 18_446_744_073_709_551_615

  defp unsigned_mask(k), do: Muro.Word.modulus(k) - 1

  # The residue of `src`, an integer whose range is `range`.
  defp box_range(k, range, src) do
    if within?(range, unsigned_mask(k)), do: paren(src), else: masked(k, src)
  end

  defp unsigned_box(k, t, src, book), do: box_range(k, word_range(t, book), src)

  defp masked(:u64, src) do
    if note_extra(:u64), do: "muro_u64(#{src})", else: "Bitwise.band((#{src}), #{@u64_mask})"
  end

  defp masked(k, src), do: "Bitwise.band((#{src}), #{unsigned_mask(k)})"

  defp operand(k, {t, src}, book), do: unsigned_box(k, t, src, book)

  defp paren(src) do
    if String.match?(src, ~r/\A[A-Za-z0-9_]+\z/), do: src, else: "(#{src})"
  end

  defp unsigned_word(op, k, {x, xs}, {y, ys}, book) when op in ["add", "sub", "mul"] do
    sym = %{"add" => "+", "sub" => "-", "mul" => "*"}[op]
    r = arith_range(op, word_range(x, book), word_range(y, book))
    box_range(k, r, "(#{xs}) #{sym} (#{ys})")
  end

  # In two's complement, `band(x, y)` only needs at least one operand in
  # `[0, 2^w - 1]` to clear all bits at or above `w` for any integer on the
  # other side.
  defp unsigned_word("band", k, {x, xs}, {y, ys}, book) do
    m = unsigned_mask(k)

    if within?(word_range(x, book), m) or within?(word_range(y, book), m) do
      "Bitwise.band(#{paren(xs)}, #{paren(ys)})"
    else
      "Bitwise.band(#{masked(k, xs)}, #{paren(ys)})"
    end
  end

  defp unsigned_word(fun, k, x, y, book) when fun in ["bor", "bxor"] do
    "Bitwise.#{fun}(#{operand(k, x, book)}, #{operand(k, y, book)})"
  end

  defp unsigned_word("eq?", k, x, y, book),
    do: "#{operand(k, x, book)} == #{operand(k, y, book)}"

  defp unsigned_word("lt?", k, x, y, book),
    do: "#{operand(k, x, book)} < #{operand(k, y, book)}"

  defp unsigned_word("le?", k, x, y, book),
    do: "#{operand(k, x, book)} <= #{operand(k, y, book)}"

  defp unsigned_word("divide", k, x, y, book) do
    "(case #{operand(k, y, book)} do\n  0 -> :none\n  muro__d -> {:some, div(#{operand(k, x, book)}, muro__d)}\nend)"
  end

  defp unsigned_word("remainder", k, x, y, book) do
    "(case #{operand(k, y, book)} do\n  0 -> :none\n  muro__d -> {:some, rem(#{operand(k, x, book)}, muro__d)}\nend)"
  end

  defp unsigned_word(fun, k, {_, xs}, {_, ys}, _book) do
    "Muro.Word.#{fun}(#{inspect(k)}, #{xs}, #{ys})"
  end

  # ---- integer ranges ---------------------------------------------------
  #
  # `word_range/2` over-approximates the integer a term evaluates to, as
  # emitted: `{lo, hi}` with `0 <= lo <= hi`, `{:opt, r}` for an `Opt`
  # whose payload is in `r`, `:bot` for a term that never returns, or
  # nil for unknown. A parameter is unknown: the host may pass any
  # integer, including a negative one, so its masks stay. A binder
  # carries the range its emitted pattern gives it (a fold byte, a
  # `{:some, b}` of `bget`).

  defp within?(:bot, _m), do: true
  defp within?({lo, hi}, m) when is_integer(lo) and is_integer(hi), do: lo >= 0 and hi <= m
  defp within?(_, _m), do: false

  defp arith_range("add", {a, b}, {c, e}) when is_integer(a) and is_integer(c), do: {a + c, b + e}
  defp arith_range("sub", {a, b}, {c, e}) when is_integer(a) and is_integer(c), do: {a - e, b - c}
  defp arith_range("mul", {a, b}, {c, e}) when is_integer(a) and is_integer(c), do: {a * c, b * e}
  defp arith_range(_, _, _), do: nil

  defp shl_range({a, b}, n) when is_integer(a) and is_integer(b) and is_integer(n) and n >= 0 do
    {Bitwise.bsl(a, n), Bitwise.bsl(b, n)}
  end

  defp shl_range(_, _), do: nil

  # The range of the residue the emitter returns for an op whose exact
  # value is in `r`.
  defp residue_range(k, r) do
    m = unsigned_mask(k)
    if within?(r, m), do: r, else: {0, m}
  end

  defp opt_payload({:opt, r}), do: r
  defp opt_payload(_), do: nil

  defp join(:bot, r), do: r
  defp join(r, :bot), do: r
  defp join(nil, _), do: nil
  defp join(_, nil), do: nil
  defp join({a, b}, {c, e}) when is_integer(a) and is_integer(c), do: {min(a, c), max(b, e)}
  defp join({:opt, a}, {:opt, b}), do: {:opt, join(a, b)}
  defp join(_, _), do: nil

  defp joins(rs), do: Enum.reduce(rs, :bot, &join(&2, &1))

  defp bit_hull(hi) when hi >= 0, do: Bitwise.bsl(1, bit_len(hi)) - 1
  defp bit_len(0), do: 0
  defp bit_len(n), do: 1 + bit_len(Bitwise.bsr(n, 1))

  @doc false
  def word_range(t, book) do
    case t do
      :ze ->
        {0, 0}

      {:nat, n} when is_integer(n) and n >= 0 ->
        {n, n}

      {:su, u} ->
        case word_range(u, book) do
          {a, b} when is_integer(a) -> {a + 1, b + 1}
          _ -> nil
        end

      {:ann, e, _} ->
        word_range(e, book)

      {:rwt, _, _, u} ->
        word_range(u, book)

      {:var, i} ->
        Enum.at(Process.get({Muro.Emit, :word_ranges}) || [], i)

      {:word, {:lit, k, n}, []} when k in [:u8, :u32, :u64] ->
        r = Muro.Word.residue(k, n)
        {r, r}

      {:word, {tag, k}, [a]} when tag in [:of, :cast] and k in [:u8, :u32, :u64] ->
        case const_word(t, book) do
          {:ok, _k, v, _} -> {v, v}
          :error -> residue_range(k, word_range(a, book))
        end

      {:word, :ton, [a]} ->
        word_range(a, book)

      {:word, :some, [a]} ->
        {:opt, word_range(a, book)}

      {:word, :none, []} ->
        {:opt, :bot}

      {:word, op, [x, y]} when op in [:add, :sub, :mul, :and, :or, :xor] ->
        case const_word(t, book) do
          {:ok, _k, v, _} ->
            {v, v}

          :error ->
            case either_word_kind(x, y, book) do
              k when k in [:u8, :u32, :u64] -> binop_range(op, k, x, y, book)
              _ -> nil
            end
        end

      {:word, op, [x, y]} when op in [:div, :rem, :cadd, :csub, :cmul] ->
        case const_opt(op, x, y, book) do
          {:ok, {:some, v}, _} ->
            {:opt, {v, v}}

          {:ok, :none, _} ->
            {:opt, :bot}

          :error ->
            case either_word_kind(x, y, book) do
              k when k in [:u8, :u32, :u64] -> {:opt, {0, unsigned_mask(k)}}
              _ -> nil
            end
        end

      {:word, :shr, [x, amt]} ->
        case const_word(t, book) do
          {:ok, _k, v, _} ->
            {v, v}

          :error ->
            case term_kind(x, book) do
              k when k in [:u8, :u32, :u64] ->
                m = unsigned_mask(k)
                bits = Muro.Word.bits(k)

                case const_nat(amt, book) do
                  {:ok, n, _} when n < bits ->
                    case residue_range(k, word_range(x, book)) do
                      {lo, hi} when is_integer(lo) and is_integer(hi) ->
                        {Bitwise.bsr(lo, n), Bitwise.bsr(hi, n)}

                      _ ->
                        {0, Bitwise.bsr(m, n)}
                    end

                  {:ok, _n, _} ->
                    {0, 0}

                  :error ->
                    {0, m}
                end

              _ ->
                nil
            end
        end

      {:word, :shl, [x, amt]} ->
        case const_word(t, book) do
          {:ok, _k, v, _} ->
            {v, v}

          :error ->
            case term_kind(x, book) do
              k when k in [:u8, :u32, :u64] ->
                m = unsigned_mask(k)
                bits = Muro.Word.bits(k)

                case const_nat(amt, book) do
                  {:ok, n, _} when n < bits ->
                    residue_range(k, shl_range(residue_range(k, word_range(x, book)), n))

                  {:ok, _n, _} ->
                    {0, 0}

                  :error ->
                    {0, m}
                end

              _ ->
                nil
            end
        end

      {:word, :not, [x]} ->
        case const_word(t, book) do
          {:ok, _k, v, _} -> {v, v}
          :error -> unsigned_full(x, book)
        end

      {tag, _} when tag in [:blen, :xlen] ->
        {0, @u64_mask}

      {tag, _, _} when tag in [:bget, :aget] ->
        {:opt, {0, 255}}

      {:mwbool, _e, _p, bs} ->
        bs |> Enum.map(fn {_, _, b} -> word_range(b, book) end) |> joins()

      {:mopt, e, _p, bs} ->
        pay = opt_payload(word_range(e, book))
        pay_ty = opt_inner(synth_type(e, book))

        pay_k =
          kind_of_annot(pay_ty) ||
            case term_kind(e, book) do
              {:opt, k} -> k
              _ -> nil
            end

        bs
        |> Enum.map(fn
          {"wsome", ar, b} ->
            with_frame(
              List.duplicate(pay_k, ar),
              List.duplicate(pay, ar),
              List.duplicate(pay_ty, ar),
              fn -> word_range(b, book) end
            )

          {_, ar, b} ->
            with_kinds(List.duplicate(nil, ar), fn -> word_range(b, book) end)
        end)
        |> joins()

      {:mdata, e, _p, bs} ->
        bs
        |> Enum.map(fn {name, ar, b} ->
          {ks, tys} = ctor_binders(book, name, ar, e)
          with_typed(ks, tys, fn -> word_range(b, book) end)
        end)
        |> joins()

      {:matom, _e, _p, bs} ->
        bs |> Enum.map(fn {_, b} -> word_range(b, book) end) |> joins()

      {:mnat, _e, _p, z, s} ->
        join(word_range(z, book), with_typed([nil], [:nat], fn -> word_range(s, book) end))

      {:munit, _e, _p, u} ->
        word_range(u, book)

      {:letp, e, u} ->
        {ks, tys} = let_binders(e, book)
        with_typed(ks, tys, fn -> word_range(u, book) end)

      {:memp, _, _} ->
        :bot

      {tag, _ty, z, f, _s} when tag in [:bfold, :afold] ->
        case fold_step(f, book) do
          {:ok, kinds, tys, body} ->
            step =
              with_frame(kinds, [nil, nil, {0, 255}], tys, fn -> word_range(body, book) end)

            case join(word_range(z, book), step) do
              nil -> fold_acc_range(kinds, tys, z, body, book)
              r -> r
            end

          :error ->
            nil
        end

      {:app, _, _} ->
        {h, args} = spine(t, [])
        call_range(h, length(args), book)

      {:def, _} ->
        call_range(t, 0, book)

      _ ->
        nil
    end
  end

  defp unsigned_full(x, book) do
    case term_kind(x, book) do
      k when k in [:u8, :u32, :u64] -> {0, unsigned_mask(k)}
      _ -> nil
    end
  end

  # If a fold starts in `[0, m]` and one step preserves `[0, m]` for any
  # accumulator in `[0, m]` and byte in `[0, 255]`, then by induction on
  # the binary length both the running accumulator and the final result
  # stay in `[0, m]`.
  defp fold_acc_range([acc_k | _] = kinds, tys, z, body, book)
       when acc_k in [:u8, :u32, :u64] do
    m = unsigned_mask(acc_k)

    if within?(word_range(z, book), m) do
      step =
        with_frame(kinds, [{0, m}, nil, {0, 255}], tys, fn -> word_range(body, book) end)

      if within?(step, m), do: {0, m}, else: nil
    else
      nil
    end
  end

  defp fold_acc_range(_kinds, _tys, _z, _body, _book), do: nil

  # Mirrors `unsigned_word/5`: the emitted value, mask or no mask.
  defp binop_range(op, k, x, y, book) when op in [:add, :sub, :mul] do
    fun = %{add: "add", sub: "sub", mul: "mul"}[op]
    residue_range(k, arith_range(fun, word_range(x, book), word_range(y, book)))
  end

  defp binop_range(:and, k, x, y, book) do
    m = unsigned_mask(k)
    {0, min(band_hi(word_range(x, book), m), band_hi(word_range(y, book), m))}
  end

  defp binop_range(_or_xor, k, x, y, book) do
    m = unsigned_mask(k)
    rx = residue_range(k, word_range(x, book))
    ry = residue_range(k, word_range(y, book))

    case {rx, ry} do
      {{_, a}, {_, b}} when is_integer(a) and is_integer(b) -> {0, min(m, bit_hull(max(a, b)))}
      _ -> {0, m}
    end
  end

  defp band_hi({lo, hi}, m) when is_integer(lo) and is_integer(hi) and lo >= 0 and hi <= m,
    do: hi

  defp band_hi(_, m), do: m

  # The result of a run applied to all of its binders (erased ones too).
  defp call_range({:def, n}, nargs, book) do
    case run_arity(book, n) do
      {:ok, ^nargs} -> def_range(n, book)
      _ -> nil
    end
  end

  defp call_range(_, _, _), do: nil

  defp def_range(n, book) do
    key = {Muro.Emit, :def_range}
    memo = Process.get(key) || %{}

    case memo do
      %{^n => r} ->
        r

      _ ->
        Process.put(key, Map.put(memo, n, nil))
        r = compute_def_range(n, book)
        Process.put(key, Map.put(Process.get(key) || %{}, n, r))
        r
    end
  end

  defp compute_def_range(n, book) do
    plans = Process.get({Muro.Emit, :plans}) || %{}

    case Map.fetch(plans, n) do
      {:ok, {:needle, _}} ->
        {0, @u64_mask}

      {:ok, {:class, _}} ->
        {0, @u64_mask}

      {:ok, _other_plan} ->
        nil

      :error ->
        compute_def_range_body(n, book)
    end
  end

  defp compute_def_range_body(n, book) do
    with %{type: ty, body: body} = d <- Enum.find(run_defs(book), &(&1.name == n)),
         :error <- Muro.Emit.NatPrim.body(d, book),
         {:ok, ty_db} <- Ast.to_db(ty),
         {:ok, body_db} <- Ast.to_db(body) do
      {_erased, arity} = telescope(ty_db, 0, [])
      inner = eta_body(body_db, arity)
      spine = word_kind_spine(ty_db)
      kinds = Process.get({Muro.Emit, :word_kinds})
      ranges = Process.get({Muro.Emit, :word_ranges})
      types = Process.get({Muro.Emit, :binder_types})
      Process.put({Muro.Emit, :word_kinds}, spine)
      Process.put({Muro.Emit, :word_ranges}, List.duplicate(nil, length(spine)))
      Process.put({Muro.Emit, :binder_types}, binder_type_spine(ty_db))

      try do
        word_range(inner, book)
      after
        restore({Muro.Emit, :word_kinds}, kinds)
        restore({Muro.Emit, :word_ranges}, ranges)
        restore({Muro.Emit, :binder_types}, types)
      end
    else
      _ -> nil
    end
  end

  defp restore(key, nil), do: Process.delete(key)
  defp restore(key, value), do: Process.put(key, value)

  # ---- module extras ----------------------------------------------------
  #
  # Helpers a module needs because of what its runs emitted: the U64
  # residue, a lifted byte fold, a compiled search pattern. They are
  # collected while the runs are emitted and written after them.

  defp reset_extras do
    Process.put({Muro.Emit, :extras}, %{
      u64: false,
      gfold2: false,
      bytes: MapSet.new(),
      folds: [],
      pats: %{},
      needles: %{},
      folded: MapSet.new(),
      n: 0
    })

    Process.delete({Muro.Emit, :def_range})
    Process.delete({Muro.Emit, :def_const})
  end

  defp clear_extras do
    Process.delete({Muro.Emit, :extras})
    Process.delete({Muro.Emit, :def_range})
    Process.delete({Muro.Emit, :def_const})
    Process.delete({Muro.Emit, :plans})
  end

  defp put_plans(plans), do: Process.put({Muro.Emit, :plans}, plans)

  defp note_folded([]), do: :ok

  defp note_folded(names) when is_list(names) do
    case Process.get({Muro.Emit, :extras}) do
      nil ->
        :ok

      ex ->
        Process.put(
          {Muro.Emit, :extras},
          %{ex | folded: Enum.reduce(names, ex.folded, &MapSet.put(&2, &1))}
        )

        :ok
    end
  end

  defp folded_defs do
    case Process.get({Muro.Emit, :extras}) do
      %{folded: folded} -> folded
      _ -> MapSet.new()
    end
  end

  # True when a module registry is open, so the helper will be written.
  defp note_extra(:u64) do
    case Process.get({Muro.Emit, :extras}) do
      nil ->
        false

      ex ->
        Process.put({Muro.Emit, :extras}, %{ex | u64: true})
        true
    end
  end

  # True when a module registry is open, so the bytes helper `kind` will
  # be written.
  defp note_bytes(kind) do
    case Process.get({Muro.Emit, :extras}) do
      nil ->
        false

      ex ->
        Process.put({Muro.Emit, :extras}, %{ex | bytes: MapSet.put(ex.bytes, kind)})
        true
    end
  end

  @doc false
  # The compiled pattern for the octets `ks`, as an expression. Inside
  # `emit_module/2` it is a module helper that compiles once at load;
  # outside it the pattern is compiled where it is used.
  def hot_pattern(ks) when is_list(ks) do
    case Process.get({Muro.Emit, :extras}) do
      nil ->
        ":binary.compile_pattern([#{Enum.map_join(ks, ", ", &"<<#{&1}>>")}])"

      %{pats: pats} = ex ->
        case Map.fetch(pats, ks) do
          {:ok, id} ->
            "muro_hot_pat_#{id}()"

          :error ->
            id = map_size(pats)
            Process.put({Muro.Emit, :extras}, %{ex | pats: Map.put(pats, ks, id)})
            "muro_hot_pat_#{id}()"
        end
    end
  end

  @doc false
  # The compiled single-needle pattern for `bytes`, as an expression.
  # Inside `emit_module/2` it is a module helper compiled once at load;
  # outside it the raw binary literal stays inline.
  def needle_pattern(bytes) when is_list(bytes) do
    case Process.get({Muro.Emit, :extras}) do
      nil ->
        "<<#{Enum.join(bytes, ", ")}>>"

      %{needles: needles} = ex ->
        case Map.fetch(needles, bytes) do
          {:ok, id} ->
            "muro_needle_pat_#{id}()"

          :error ->
            id = map_size(needles)
            Process.put({Muro.Emit, :extras}, %{ex | needles: Map.put(needles, bytes, id)})
            "muro_needle_pat_#{id}()"
        end
    end
  end

  @doc false
  def ieq_call(a0, a1) do
    if note_bytes(:ieq) do
      "muro_ieq(#{a0}, #{a1})"
    else
      "(String.downcase(#{a0}, :ascii) == String.downcase(#{a1}, :ascii))"
    end
  end

  @doc false
  def lift_hot_loop(arg, pat, z, args, stop, body, bind_rest) do
    case Process.get({Muro.Emit, :extras}) do
      nil ->
        nil

      ex ->
        id = ex.n
        fun = "muro_hot_loop_#{id}"
        refs = body <> " " <> (stop || "")

        live_args =
          args
          |> Enum.filter(fn a ->
            is_binary(a) and a != "_" and
              Regex.match?(~r/(?<![A-Za-z0-9_])#{Regex.escape(a)}(?![A-Za-z0-9_])/, refs)
          end)
          |> Enum.uniq()

        fv = Enum.map_join(live_args, "", &(", " <> &1))
        blank = Enum.map_join(live_args, "", fn _ -> ", _" end)

        {match_pat, next_cur} =
          if bind_rest do
            {"<<_::binary-size(^muro__rel), muro__b, muro__r::binary>> = muro__cur", "muro__r"}
          else
            {"<<_::binary-size(^muro__rel), muro__b, muro__next::binary>> = muro__cur",
             "muro__next"}
          end

        body_block =
          """
          case :binary.match(muro__cur, muro__pat) do
            :nomatch ->
              muro__acc

            {muro__rel, 1} ->
              #{match_pat}
              muro__acc2 = #{body}
              #{fun}(#{next_cur}, muro__pat, muro__acc2#{fv})
          end
          """
          |> String.trim()

        clause_body =
          if stop do
            """
            if (#{stop}) == 1 do
              muro__acc
            else
              #{body_block}
            end
            """
            |> String.trim()
          else
            body_block
          end

        helper = """
        defp #{fun}(<<>>, _muro__pat, muro__acc#{blank}), do: muro__acc

        defp #{fun}(muro__cur, muro__pat, muro__acc#{fv}) do
          #{indent_tail(clause_body, 2)}
        end
        """

        Process.put({Muro.Emit, :extras}, %{ex | n: id + 1, folds: [helper | ex.folds]})
        "#{fun}(#{arg}, #{pat}, #{z}#{fv})"
    end
  end

  defp extras_source(class_plans \\ []) do
    case Process.get({Muro.Emit, :extras}) do
      nil ->
        ""

      %{u64: u64, gfold2: gfold2, bytes: bytes, folds: folds, pats: pats, needles: needles} ->
        gfold2_src =
          if gfold2 do
            [
              """
              defp muro_gfold2_vec(:vnil, muro__acc), do: Enum.reverse(muro__acc)

              defp muro_gfold2_vec({:vcons, _muro__m, muro__v, muro__rest}, muro__acc),
                do: muro_gfold2_vec(muro__rest, [muro__v | muro__acc])

              defp muro_gfold2_build([], _muro__k, muro__acc), do: muro__acc

              defp muro_gfold2_build([muro__v | muro__rest], muro__k, muro__acc),
                do: muro_gfold2_build(muro__rest, muro__k + 1, {:vcons, muro__k, muro__v, muro__acc})
              """
            ]
          else
            []
          end

        u64_src =
          if u64 do
            [
              """
              @compile {:inline, muro_u64: 1}
              defp muro_u64(muro__x)
                   when is_integer(muro__x) and muro__x >= 0 and muro__x < 576_460_752_303_423_487,
                   do: muro__x

              defp muro_u64(muro__x), do: Bitwise.band(muro__x, 18_446_744_073_709_551_615)
              """
            ]
          else
            []
          end

        needle_list = Enum.sort_by(needles, fn {_, id} -> id end)

        needle_src =
          Enum.map(needle_list, fn {_bytes, id} ->
            """
            @compile {:inline, muro_needle_pat_#{id}: 0}
            defp muro_needle_pat_#{id} do
              :persistent_term.get({__MODULE__, :muro_needle, #{id}})
            end
            """
          end)

        hot_list = Enum.sort_by(pats, fn {_, id} -> id end)

        pat_src =
          Enum.map(hot_list, fn {_ks, id} ->
            """
            @compile {:inline, muro_hot_pat_#{id}: 0}
            defp muro_hot_pat_#{id} do
              :persistent_term.get({__MODULE__, :muro_hot, #{id}})
            end
            """
          end)

        init_lines =
          Enum.map(class_plans, fn %{id: id} ->
            "  :persistent_term.put({__MODULE__, #{id}}, :binary.compile_pattern(@muro_cls_#{id}))"
          end) ++
            Enum.map(needle_list, fn {bytes, id} ->
              lit = Enum.join(bytes, ", ")

              "  :persistent_term.put({__MODULE__, :muro_needle, #{id}}, :binary.compile_pattern(<<#{lit}>>))"
            end) ++
            Enum.map(hot_list, fn {ks, id} ->
              bins = Enum.map_join(ks, ", ", &"<<#{&1}>>")

              "  :persistent_term.put({__MODULE__, :muro_hot, #{id}}, :binary.compile_pattern([#{bins}]))"
            end)

        init_src =
          if init_lines == [] do
            []
          else
            [
              """
              @on_load :muro_init_pats
              defp muro_init_pats do
              #{Enum.join(init_lines, "\n")}
                :ok
              end
              """
            ]
          end

        (u64_src ++
           gfold2_src ++
           bytes_source(bytes) ++ Enum.reverse(folds) ++ needle_src ++ pat_src ++ init_src)
        |> Enum.map(&String.trim_trailing/1)
        |> Enum.join("\n\n")
    end
  end

  # The bytes helpers the runs called, in a fixed order. They keep the
  # closures' results: a one-byte search matches `b` modulo 256, as
  # `<<b>>` does. The first 16 bytes are scanned by pattern matching,
  # which beats a `:binary.match/2` call for a near hit; a longer search
  # goes on with `:binary.match/2` from there.
  defp bytes_source(bytes) do
    pos =
      if MapSet.member?(bytes, :btil) or MapSet.member?(bytes, :baft) do
        [
          """
          defp muro_bpos(<<muro__c, muro__r::binary>>, muro__b, muro__i) when muro__i < 16 do
            if muro__c == muro__b,
              do: muro__i,
              else: muro_bpos(muro__r, muro__b, muro__i + 1)
          end

          defp muro_bpos(<<>>, _muro__b, _muro__i), do: :nomatch

          defp muro_bpos(muro__r, muro__b, muro__i) do
            case :binary.match(muro__r, <<muro__b>>) do
              :nomatch -> :nomatch
              {muro__p, _} -> muro__i + muro__p
            end
          end
          """
        ]
      else
        []
      end

    helpers =
      [
        btil: """
        @compile {:inline, muro_btil: 2}
        defp muro_btil(muro__s, muro__b) do
          case muro_bpos(muro__s, Bitwise.band(muro__b, 255), 0) do
            :nomatch -> muro__s
            muro__p -> binary_part(muro__s, 0, muro__p)
          end
        end
        """,
        baft: """
        @compile {:inline, muro_baft: 2}
        defp muro_baft(muro__s, muro__b) do
          case muro_bpos(muro__s, Bitwise.band(muro__b, 255), 0) do
            :nomatch -> <<>>
            muro__p -> binary_part(muro__s, muro__p + 1, byte_size(muro__s) - muro__p - 1)
          end
        end
        """,
        bsub: """
        @compile {:inline, muro_bsub: 3}
        defp muro_bsub(muro__s, muro__o, muro__l) do
          muro__n = byte_size(muro__s)

          if muro__o < 0 or muro__l < 0 or muro__o > muro__n or muro__l > muro__n - muro__o,
            do: <<>>,
            else: binary_part(muro__s, muro__o, muro__l)
        end
        """,
        bget: """
        @compile {:inline, muro_bget: 2}
        defp muro_bget(muro__s, muro__i) do
          if muro__i >= 0 and muro__i < byte_size(muro__s) do
            <<muro__x>> = binary_part(muro__s, muro__i, 1)
            {:some, muro__x}
          else
            :none
          end
        end
        """,
        ieq: """
        defp muro_ieq(<<muro__a, muro__ra::binary>>, <<muro__b, muro__rb::binary>>)
             when muro__a == muro__b or
                    (muro__a >= 65 and muro__a <= 90 and muro__a + 32 == muro__b) or
                    (muro__b >= 65 and muro__b <= 90 and muro__b + 32 == muro__a),
             do: muro_ieq(muro__ra, muro__rb)

        defp muro_ieq(<<>>, <<>>), do: true
        defp muro_ieq(_, _), do: false
        """
      ]
      |> Enum.filter(fn {k, _} -> MapSet.member?(bytes, k) end)
      |> Enum.map(&elem(&1, 1))

    pos ++ helpers
  end

  # ---- byte folds -------------------------------------------------------
  #
  # A fold whose step is three λs (byte, rest, accumulator), or a run
  # applied to variables and literals, is lifted to a module function
  # that walks the binary: one local tail call per byte, no closure per
  # byte. The step body is emitted in place, under the same binders, so
  # the free variables it reads are passed as arguments. Any other step
  # stays the closure.

  # `{:ok, kinds, types, body}`: `body` under three binders, kinds and
  # types innermost first (accumulator, rest, byte).
  defp fold_step({:lam, q1, a1, _, {:lam, q2, a2, _, {:lam, q3, a3, _, body}}}, _book)
       when q1 != :erased and q2 != :erased and q3 != :erased do
    {:ok, [kind_of_annot(a3), kind_of_annot(a2), kind_of_annot(a1)], [a3, a2, a1], body}
  end

  defp fold_step({:app, _, _} = f, book) do
    {h, args} = spine(f, [])

    with {:def, n} <- h,
         false <- ctor_name?(book, n),
         true <- Enum.all?(args, &simple_arg?/1) do
      shifted = Muro.Subst.ren(&(&1 + 3), f)

      {:ok, [nil, nil, nil], [nil, nil, nil],
       {:app, {:app, {:app, shifted, {:var, 2}}, {:var, 1}}, {:var, 0}}}
    else
      _ -> :error
    end
  end

  defp fold_step({:def, n} = f, book) do
    if ctor_name?(book, n) do
      :error
    else
      {:ok, [nil, nil, nil], [nil, nil, nil],
       {:app, {:app, {:app, f, {:var, 2}}, {:var, 1}}, {:var, 0}}}
    end
  end

  defp fold_step(_, _book), do: :error

  defp simple_arg?({:var, _}), do: true
  defp simple_arg?({:nat, _}), do: true
  defp simple_arg?(:ze), do: true
  defp simple_arg?({:word, {:lit, _, _}, []}), do: true
  defp simple_arg?({:ann, e, _}), do: simple_arg?(e)
  defp simple_arg?(_), do: false

  defp lift_fold(kinds, tys, body, z, s, d, book, names) do
    case try_unboxed_fold(tys, body, z, s, d, book, names) do
      {:ok, call_src} ->
        call_src

      :no ->
        lift_fold_boxed(kinds, tys, body, z, s, d, book, names)
    end
  end

  defp try_unboxed_fold([acc_ty | _], body, z, s, d, book, names) do
    with {data_name, _} <- data_spine(acc_ty, book),
         %{kind: :data, unboxed: true, ctors: [%{name: ctor_name} = ctor]} <-
           data_decl(book, data_name),
         {:ok, ctor_ty} <- Ast.to_db(ctor.type),
         qtys = qty_spine(ctor_ty),
         k when k >= 2 <- length(qtys),
         true <- Enum.all?(qtys, &(&1 != :erased)),
         false <- emitted_occurs?(1, body, book),
         {:ok, step_name, acc_first?} <- unboxed_step_call(body),
         %{body: step_raw, type: step_ty_raw} <- find_run_def(book, step_name),
         {:ok, step_db} <- Ast.to_db(step_raw),
         {:ok, step_ty} <- Ast.to_db(step_ty_raw),
         [q0, q1] when q0 != :erased and q1 != :erased <- qty_spine(step_ty),
         {:lam, _, _, _, {:lam, _, _, _, step_inner}} <- step_db,
         acc_var_idx = if(acc_first?, do: 1, else: 0),
         {:mdata, {:var, ^acc_var_idx}, _motive, [{^ctor_name, ^k, arm_body}]} <-
           unwrap_ann(step_inner) do
      ex = Process.get({Muro.Emit, :extras})
      id = ex.n
      Process.put({Muro.Emit, :extras}, %{ex | n: id + 1})

      zs = emit_db(z, d, book, names)
      ss = emit_db(s, d, book, names)
      fun = "muro_fold_#{id}"
      tag = elixir_atom(ctor_name)

      byte_var = if acc_first?, do: "x1", else: "x0"
      field_vars = for i <- 0..(k - 1), do: "x#{2 + i}"
      field_list = Enum.join(field_vars, ", ")

      param_pats =
        for {v, i} <- Enum.with_index(field_vars) do
          if emitted_occurs?(k - 1 - i, arm_body, book) or
               emitted_occurs?(acc_var_idx + k, arm_body, book) do
            v
          else
            "_" <> v
          end
        end

      byte_pat =
        if emitted_occurs?(if(acc_first?, do: 0, else: 1) + k, arm_body, book),
          do: byte_var,
          else: "_"

      ctx = %{
        fun: fun,
        tag: tag,
        ctor_name: ctor_name,
        data_name: data_name,
        k: k,
        field_vars: field_vars,
        acc_var_db: acc_var_idx + k,
        book: book,
        names: names,
        seen: MapSet.new([step_name]),
        depth: 0
      }

      {step_ks, step_tys} = pi_param_binders(step_ty, 2)

      tail_src =
        with_typed(step_ks, step_tys, fn ->
          {ctor_ks, ctor_tys} = ctor_binders(book, ctor_name, k, {:var, acc_var_idx})

          with_typed(ctor_ks, ctor_tys, fn ->
            emit_unboxed_tail(arm_body, 2 + k, ctx)
          end)
        end)

      blanks = Enum.map_join(1..k, ", ", fn _ -> "_" end)
      zvars = Enum.map_join(0..(k - 1), ", ", &"muro__z#{&1}")

      helper = """
      defp #{fun}(#{Enum.join(param_pats, ", ")}, <<#{byte_pat}, muro__rest::binary>>) do
        #{indent_tail(tail_src, 2)}
      end

      defp #{fun}(#{field_list}, <<>>), do: {#{tag}, #{field_list}}
      defp #{fun}(#{blanks}, muro__cur), do: raise(CaseClauseError, term: muro__cur)
      """

      ex = Process.get({Muro.Emit, :extras})
      Process.put({Muro.Emit, :extras}, %{ex | folds: [helper | ex.folds]})
      {:ok, "(fn {#{tag}, #{zvars}} -> #{fun}(#{zvars}, #{ss}) end).(#{zs})"}
    else
      _ -> :no
    end
  end

  defp try_unboxed_fold(_, _, _, _, _, _, _), do: :no

  defp unboxed_step_call({:app, {:app, {:def, name}, {:var, 0}}, {:var, 2}}),
    do: {:ok, name, true}

  defp unboxed_step_call({:app, {:app, {:def, name}, {:var, 2}}, {:var, 0}}),
    do: {:ok, name, false}

  defp unboxed_step_call({:ann, t, _}), do: unboxed_step_call(t)
  defp unboxed_step_call(_), do: :no

  defp find_run_def(book, name) do
    Enum.find(book, fn d ->
      Map.get(d, :kind, :def) == :def and Map.get(d, :name) == name and
        Map.get(d, :phase, :run) == :run
    end)
  end

  defp ast_size({:app, f, a}), do: 1 + ast_size(f) + ast_size(a)
  defp ast_size({:lam, _, _, _, b}), do: 1 + ast_size(b)
  defp ast_size({:ann, e, _}), do: ast_size(e)

  defp ast_size({:mdata, e, _, bs}),
    do: 1 + ast_size(e) + Enum.sum(Enum.map(bs, fn {_, _, b} -> ast_size(b) end))

  defp ast_size({tag, e, _, bs}) when tag in [:mwbool, :mopt],
    do: 1 + ast_size(e) + Enum.sum(Enum.map(bs, fn {_, _, b} -> ast_size(b) end))

  defp ast_size({:mnat, e, _, z, s}), do: 1 + ast_size(e) + ast_size(z) + ast_size(s)
  defp ast_size({:word, _, as}), do: 1 + Enum.sum(Enum.map(as, &ast_size/1))
  defp ast_size(_), do: 1

  defp emit_unboxed_tail({:ann, e, _}, d, ctx), do: emit_unboxed_tail(e, d, ctx)

  defp emit_unboxed_tail({:var, i}, _d, ctx) when i == ctx.acc_var_db and ctx.depth == 0 do
    "#{ctx.fun}(#{Enum.join(ctx.field_vars, ", ")}, muro__rest)"
  end

  defp emit_unboxed_tail({:mwbool, e, _p, bs}, d, ctx) do
    t = word_arm(bs, "wtrue")
    f = word_arm(bs, "wfalse")

    """
    case #{emit_scrut(e, d, ctx.book, ctx.names)} do
      true -> #{indent_tail(emit_unboxed_tail(t, d, ctx), 2)}
      false -> #{indent_tail(emit_unboxed_tail(f, d, ctx), 2)}
    end
    """
    |> String.trim()
  end

  defp emit_unboxed_tail({:mdata, e, _p, bs}, d, ctx) do
    clauses =
      Enum.map_join(bs, "
", fn {name, ar, body} ->
        pat = emit_ctor_pat(name, ar, d, body, ctx.book)

        {ks, tys} = ctor_binders(ctx.book, name, ar, e)

        arm =
          with_typed(ks, tys, fn ->
            next_ctx = %{ctx | acc_var_db: ctx.acc_var_db + ar}
            emit_unboxed_tail(body, d + ar, next_ctx)
          end)

        "  #{pat} -> #{indent_tail(arm, 4)}"
      end)

    """
    case #{emit_scrut(e, d, ctx.book, ctx.names)} do
    #{clauses}
    end
    """
    |> String.trim()
  end

  defp emit_unboxed_tail({:app, _, _} = term, d, ctx) do
    {h, args} = spine(term, [])

    case h do
      {:def, name} when name == ctx.ctor_name and length(args) == ctx.k ->
        vals = Enum.map_join(args, ", ", &emit_db(&1, d, ctx.book, ctx.names))
        "#{ctx.fun}(#{vals}, muro__rest)"

      {:def, helper_name} ->
        case inline_unboxed_helper(helper_name, args, d, ctx) do
          {:ok, src} -> src
          :no -> emit_unboxed_fallback(term, d, ctx)
        end

      _ ->
        emit_unboxed_fallback(term, d, ctx)
    end
  end

  defp emit_unboxed_tail({:def, helper_name} = term, d, ctx) do
    case inline_unboxed_helper(helper_name, [], d, ctx) do
      {:ok, src} -> src
      :no -> emit_unboxed_fallback(term, d, ctx)
    end
  end

  defp emit_unboxed_tail(term, d, ctx), do: emit_unboxed_fallback(term, d, ctx)

  defp emit_unboxed_fallback(term, d, ctx) do
    nvars = Enum.map_join(0..(ctx.k - 1), ", ", &"muro__n#{&1}")
    expr = emit_db(term, d, ctx.book, ctx.names)

    """
    {#{ctx.tag}, #{nvars}} = #{expr}
    #{ctx.fun}(#{nvars}, muro__rest)
    """
    |> String.trim()
  end

  defp inline_unboxed_helper(name, args, d, ctx) do
    with true <- ctx.depth < 2,
         false <- MapSet.member?(ctx.seen, name),
         %{body: raw_body, type: raw_ty} <- find_run_def(ctx.book, name),
         {:ok, db_body} <- Ast.to_db(raw_body),
         {:ok, db_ty} <- Ast.to_db(raw_ty),
         qtys = qty_spine(db_ty),
         true <- length(qtys) == length(args),
         true <- Enum.all?(qtys, &(&1 != :erased)),
         {ret_data, _} when ret_data == ctx.data_name <- data_spine(return_type(db_ty), ctx.book),
         {:ok, inner} <- strip_lams(db_body, length(args)),
         true <- ast_size(inner) <= 80 do
      n = length(args)
      arg_srcs = Enum.map(args, &emit_db(&1, d, ctx.book, ctx.names))

      binds =
        arg_srcs
        |> Enum.with_index()
        |> Enum.map(fn {s, i} ->
          v = "x#{d + i}"
          if emitted_occurs?(n - 1 - i, inner, ctx.book), do: "#{v} = #{s}", else: "_ = #{s}"
        end)

      next_ctx = %{
        ctx
        | depth: ctx.depth + 1,
          seen: MapSet.put(ctx.seen, name),
          acc_var_db: -1
      }

      {helper_ks, helper_tys} = pi_param_binders(db_ty, n)

      body_src =
        with_typed(helper_ks, helper_tys, fn ->
          emit_unboxed_tail(inner, d + n, next_ctx)
        end)

      case binds do
        [] -> {:ok, body_src}
        _ -> {:ok, Enum.join(binds, "
") <> "
" <> body_src}
      end
    else
      _ -> :no
    end
  end

  defp pi_param_binders(t, n), do: pi_param_binders(t, n, [], [])
  defp pi_param_binders(_t, 0, ks, tys), do: {ks, tys}
  defp pi_param_binders({:ann, t, _}, n, ks, tys), do: pi_param_binders(t, n, ks, tys)

  defp pi_param_binders({:pi, _, a, _, b}, n, ks, tys) when n > 0 do
    pi_param_binders(b, n - 1, [kind_of_annot(a) | ks], [a | tys])
  end

  defp pi_param_binders(_, n, ks, tys) do
    {List.duplicate(nil, n) ++ ks, List.duplicate(nil, n) ++ tys}
  end

  defp return_type({:pi, _, _, _, b}), do: return_type(b)
  defp return_type(t), do: t

  defp strip_lams(t, 0), do: {:ok, t}
  defp strip_lams({:lam, _, _, _, b}, n) when n > 0, do: strip_lams(b, n - 1)
  defp strip_lams({:ann, t, _}, n), do: strip_lams(t, n)
  defp strip_lams(_, _), do: :no

  defp lift_fold_boxed(kinds, tys, body, z, s, d, book, names) do
    ex = Process.get({Muro.Emit, :extras})
    id = ex.n
    Process.put({Muro.Emit, :extras}, %{ex | n: id + 1})

    zs = emit_db(z, d, book, names)
    ss = emit_db(s, d, book, names)

    # Outer binders the step reads, outermost first.
    free =
      for j <- (d - 1)..0//-1,
          emitted_occurs?(j + 3, body, book),
          do: "x#{d - 1 - j}"

    byte = if emitted_occurs?(2, body, book), do: "x#{d}", else: "_"
    rest = if emitted_occurs?(1, body, book), do: "x#{d + 1}", else: "muro__rest"
    acc = if emitted_occurs?(0, body, book), do: "x#{d + 2}", else: "_"

    acc_range = fold_acc_range(kinds, tys, z, body, book)

    src =
      with_frame(kinds, [acc_range, nil, {0, 255}], tys, fn ->
        emit_db(body, d + 3, book, names)
      end)

    fun = "muro_fold_#{id}"
    fv = Enum.map(free, &(", " <> &1)) |> Enum.join()
    blank = Enum.map(free, fn _ -> ", _" end) |> Enum.join()

    helper = """
    defp #{fun}(#{acc}, <<#{byte}, #{rest}::binary>>#{fv}) do
      #{fun}(#{indent_tail(src, 2)}, #{rest}#{fv})
    end

    defp #{fun}(muro__acc, <<>>#{blank}), do: muro__acc
    defp #{fun}(_, muro__cur#{blank}), do: raise(CaseClauseError, term: muro__cur)
    """

    ex = Process.get({Muro.Emit, :extras})
    Process.put({Muro.Emit, :extras}, %{ex | folds: [helper | ex.folds]})
    "#{fun}(#{zs}, #{ss}#{fv})"
  end

  defp indent_tail(src, n), do: String.replace(src, "\n", "\n" <> String.duplicate(" ", n))

  # ---- inlining ---------------------------------------------------------
  #
  # A small run that is in no call cycle is listed in
  # `@compile {:inline, ...}`. The Erlang compiler then sees through the
  # word helpers (`same/2`, `isNil/1`) at each call site.

  @inline_max 240

  defp inline_attr(emitted, book, names, plans) do
    graph = call_graph(book)

    # Only a run another run calls gains from it.
    called = graph |> Map.values() |> Enum.reduce(MapSet.new(), &MapSet.union/2)

    list =
      for {d, text} <- emitted,
          not Map.has_key?(plans, d.name),
          MapSet.member?(called, d.name),
          small?(text),
          not cyclic?(d.name, graph),
          do: {String.to_atom(Map.fetch!(names, d.name)), live_arity(d)}

    case list do
      [] -> ""
      _ -> "  @compile {:inline, #{inspect(list, limit: :infinity)}}\n"
    end
  end

  defp small?(text) do
    body =
      case String.split(text, "\n", parts: 2) do
        [_head, rest] -> rest
        [one] -> one
      end

    byte_size(String.replace(body, ~r/\s+/, "")) <= @inline_max
  end

  defp live_arity(%{type: ty}) do
    {:ok, ty_db} = Ast.to_db(ty)
    {erased, arity} = telescope(ty_db, 0, [])
    arity - length(erased)
  end

  defp call_graph(book) do
    runs = run_defs(book)
    known = MapSet.new(runs, & &1.name)

    Map.new(runs, fn %{name: n, body: body} ->
      callees =
        case Ast.to_db(body) do
          {:ok, db} ->
            db |> def_refs([]) |> Enum.filter(&MapSet.member?(known, &1)) |> MapSet.new()

          _ ->
            known
        end

      {n, callees}
    end)
  end

  defp def_refs({:def, n}, acc) when is_binary(n), do: [n | acc]
  defp def_refs(t, acc) when is_tuple(t), do: t |> Tuple.to_list() |> def_refs(acc)
  defp def_refs([h | t], acc), do: def_refs(t, def_refs(h, acc))
  defp def_refs(_, acc), do: acc

  defp cyclic?(n, graph),
    do: reaches?(Map.get(graph, n, MapSet.new()) |> MapSet.to_list(), n, graph, MapSet.new())

  defp reaches?([], _target, _graph, _seen), do: false

  defp reaches?([x | rest], target, graph, seen) do
    cond do
      x == target ->
        true

      MapSet.member?(seen, x) ->
        reaches?(rest, target, graph, seen)

      true ->
        next = graph |> Map.get(x, MapSet.new()) |> MapSet.to_list()
        reaches?(next ++ rest, target, graph, MapSet.put(seen, x))
    end
  end

  defp operand_kind(x, y, book, op) do
    case term_kind(x, book) || term_kind(y, book) do
      k when k in [:u8, :u32, :u64, :i64] -> k
      _ -> missing_word(op)
    end
  end

  defp need_kind(t, book, op) do
    case term_kind(t, book) do
      k when k in [:u8, :u32, :u64, :i64] -> k
      _ -> missing_word(op)
    end
  end

  defp missing_word(op) do
    loc = Muro.Print.loc_prefix(Process.get({Muro.Emit, :here}))
    name = Process.get({Muro.Emit, :here_name}) || "term"

    raise Muro.Emit.WordKindError,
      message: "#{loc}#{name}: #{word_op_name(op)} needs a fixed-width word"
  end

  defp word_op_name(:add), do: "addi"
  defp word_op_name(:sub), do: "subi"
  defp word_op_name(:mul), do: "muli"
  defp word_op_name(:and), do: "andi"
  defp word_op_name(:or), do: "ori"
  defp word_op_name(:xor), do: "xori"
  defp word_op_name(:eq), do: "eqi"
  defp word_op_name(:lt), do: "lti"
  defp word_op_name(:le), do: "lei"
  defp word_op_name(:not), do: "noti"
  defp word_op_name(:shl), do: "shli"
  defp word_op_name(:shr), do: "shri"
  defp word_op_name(:cadd), do: "addc"
  defp word_op_name(:csub), do: "subc"
  defp word_op_name(:cmul), do: "mulc"
  defp word_op_name(:div), do: "divi"
  defp word_op_name(:rem), do: "remi"
  defp word_op_name(op), do: to_string(op)

  defp term_kind({:var, i}, _book) do
    Enum.at(Process.get({Muro.Emit, :word_kinds}) || [], i)
  end

  defp term_kind({:ann, e, a}, book), do: term_kind(e, book) || kind_of_annot(a)
  defp term_kind({:word, {:lit, k, _}, _}, _book), do: k
  defp term_kind({:word, {:of, k}, _}, _book), do: k
  defp term_kind({:word, {:cast, k}, _}, _book), do: k
  defp term_kind({:word, true, _}, _book), do: :bool
  defp term_kind({:word, false, _}, _book), do: :bool
  defp term_kind({:word, :none, _}, _book), do: {:opt, nil}
  defp term_kind({:word, :some, [t]}, book), do: {:opt, term_kind(t, book)}
  defp term_kind({:word, op, [_x, _]}, _book) when op in [:eq, :lt, :le], do: :bool

  # Both operands are words. A literal on either side is enough: the
  # checker already requires one width. A shift's amount is a Nat.
  defp term_kind({:word, op, [x, y]}, book) when op in [:cadd, :csub, :cmul, :div, :rem],
    do: {:opt, either_word_kind(x, y, book)}

  defp term_kind({:word, op, [x, y]}, book) when op in [:add, :sub, :mul, :and, :or, :xor],
    do: either_word_kind(x, y, book)

  defp term_kind({:word, op, [x, _]}, book) when op in [:shl, :shr], do: term_kind(x, book)

  defp term_kind({:word, :not, [x]}, book), do: term_kind(x, book)
  defp term_kind({:beq, _, _}, _book), do: :bool
  defp term_kind({:xeq, _, _}, _book), do: :bool
  defp term_kind({:seq, _, _}, _book), do: :bool
  defp term_kind({:bget, _, _}, _book), do: {:opt, :u8}
  defp term_kind({:aget, _, _}, _book), do: {:opt, :u8}
  defp term_kind({:blen, _}, _book), do: :u64
  defp term_kind({:xlen, _}, _book), do: :u64
  defp term_kind({:def, n}, book), do: def_word_kind(n, book)

  # `to_db` drops the motive binder. Each arm is `{name, count, body}`.
  # A kind is kept when every arm that has one names that same kind.
  defp term_kind({:mwbool, _e, _p, bs}, book), do: agreed_kind(arm_kinds(bs, book, nil, nil))

  defp term_kind({:mopt, e, _p, bs}, book) do
    pay_ty = opt_inner(synth_type(e, book))

    pay =
      kind_of_annot(pay_ty) ||
        case term_kind(e, book) do
          {:opt, k} -> k
          _ -> nil
        end

    agreed_kind(arm_kinds(bs, book, pay, pay_ty))
  end

  defp term_kind({:mdata, e, _p, bs}, book) do
    kinds =
      Enum.map(bs, fn {name, ar, body} ->
        {ks, tys} = ctor_binders(book, name, ar, e)
        with_typed(ks, tys, fn -> term_kind(body, book) end)
      end)

    agreed_kind(kinds)
  end

  defp term_kind({:app, _, _} = t, book) do
    {h, args} = spine(t, [])

    case h do
      {:def, n} ->
        case Enum.find(book, &(Map.get(&1, :name) == n and Map.get(&1, :kind, :def) == :def)) do
          nil ->
            nil

          dfn ->
            {:ok, ty} = Ast.to_db(dfn.type)
            result_kind(ty, length(args))
        end

      _ ->
        nil
    end
  end

  defp term_kind(_, _book), do: nil

  defp arm_kinds(bs, book, some_kind, some_ty) do
    Enum.map(bs, fn {name, ar, body} ->
      {ks, tys} =
        if name == "wsome" do
          {List.duplicate(some_kind, ar), List.duplicate(some_ty, ar)}
        else
          {List.duplicate(nil, ar), List.duplicate(nil, ar)}
        end

      with_typed(ks, tys, fn -> term_kind(body, book) end)
    end)
  end

  defp agreed_kind(kinds) do
    case kinds |> Enum.reject(&is_nil/1) |> Enum.uniq() do
      [k] -> k
      _ -> nil
    end
  end

  defp result_kind(ty, 0), do: kind_of_annot(ty)
  defp result_kind({:pi, _, _, _, b}, n) when n > 0, do: result_kind(b, n - 1)
  defp result_kind(_, _), do: nil

  defp either_word_kind(x, y, book) do
    case term_kind(x, book) || term_kind(y, book) do
      k when k in [:u8, :u32, :u64, :i64] -> k
      _ -> nil
    end
  end

  # A nullary name carries the kind of its type, then of its body.
  # The seen set stops a body that mentions its own name.
  defp def_word_kind(n, book) do
    key = {Muro.Emit, :word_kind_seen}
    seen = Process.get(key) || MapSet.new()

    if MapSet.member?(seen, n) do
      nil
    else
      Process.put(key, MapSet.put(seen, n))

      try do
        case Enum.find(book, &(Map.get(&1, :name) == n and Map.get(&1, :kind, :def) == :def)) do
          nil ->
            nil

          dfn ->
            kind_of_annot(dfn.type) || term_kind(dfn.body, book)
        end
      after
        Process.put(key, seen)
      end
    end
  end

  defp indent(s, n) do
    pad = String.duplicate(" ", n)

    s
    |> String.split("\n")
    |> Enum.map(&(pad <> &1))
    |> Enum.join("\n")
  end
end
