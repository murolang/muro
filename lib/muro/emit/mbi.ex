defmodule Muro.Emit.Mbi do
  @moduledoc """
  Erase one exported run to an .mbi image.

  The rules for one term are `agda/Muro/Beam.agda`. A grade pair and
  the `%1` mark are not constructors of `Tm`, so this module reads
  them. A run the entry reaches is a closed definition in the image.
  `GTm` has no `gref`; the index is written here. Success is exactly
  one exported run. The image is text. muro-beam loads it and checks
  the term again. The file is not Erlang BEAM bytecode. Writing the
  image is not that check. See [MBI images](manual/mbi.md).
  """

  alias Muro.{Ast, Check, Grade, Subst}

  @format_version 1
  @format_defs 2
  @boundary_version 1

  @type point :: non_neg_integer() | :w
  @type grade :: point() | {:iv, point(), point()}
  @type gtm ::
          {:gvar, non_neg_integer()}
          | {:gtyp, non_neg_integer()}
          | {:glam, grade(), grade(), gtm()}
          | {:gpi, grade(), grade(), gtm()}
          | {:gapp, gtm(), gtm()}
          | :gze
          | {:gsu, gtm()}
          | {:gmatch, gtm(), gtm(), gtm()}
          | {:gref, non_neg_integer()}

  @doc """
  The image of `book`, including the trailing newline, and the refusals
  of every other exported run.

  `{:ok, image, ""}` is exactly one exported run, and that body erased.
  `Muro.emit_mbi/2` writes that image.
  `{:ok, _image, message}` is the first body that erased, and `message`
  names every other exported run. `Muro.emit_mbi/2` does not write that
  image. It returns `{:error, message}` and leaves a previous file byte
  for byte.
  `{:error, "mbi:entry"}` is a book with no exported run.
  `{:error, message}` is a book whose exported runs all failed.
  This function does not write. On either error, `Muro.emit_mbi/2`
  writes nothing and leaves a previous file byte for byte.
  """
  def render(book, opts \\ []) when is_list(book) and is_list(opts) do
    fuel = Keyword.get(opts, :fuel, Check.default_fuel())
    defs_db = build_defs_db(book)

    case Enum.filter(book, &entry?/1) do
      [] ->
        {:error, "mbi:entry"}

      entries ->
        case choose(Enum.map(entries, &classify(book, defs_db, fuel, &1))) do
          {:ok, defs, gtm, []} ->
            {:ok, show_image(defs, gtm) <> "\n", ""}

          {:ok, defs, gtm, reasons} ->
            {:ok, show_image(defs, gtm) <> "\n", Enum.join(reasons, "\n")}

          {:error, reasons} ->
            {:error, Enum.join(reasons, "\n")}
        end
    end
  end

  @doc """
  Erase one de Bruijn term. `{:error, reason}` is the bare tag, without
  the `mbi:` prefix and without a definition name.

  A `{:def, name}` is `def`. The book emitter resolves a run before
  this function sees it, and writes `(gref n)` for that index. An
  application whose head synthesizes an erased `Π` type erases its
  unread argument to `:gze`, mirroring `Muro.Beam.eraseIn`.
  """
  def erase(term), do: erase(term, %{})

  def erase(term, env) when is_map(env) do
    erase_in_db(Check.default_fuel(), %{}, [], term, env)
  end

  @doc """
  Type-directed erasure of one de Bruijn term under `fuel`, `book`, and
  de Bruijn context `gamma` (`[{qty, db_type}, ...]`, nearest binder
  first), mirroring `Muro.Beam.eraseIn`.
  """
  def erase_in(fuel, book, gamma, term, env \\ %{})
      when is_integer(fuel) and fuel >= 0 and is_list(book) and is_list(gamma) and is_map(env) do
    erase_in_db(fuel, build_defs_db(book), gamma, term, env)
  end

  defp erase_in_db(fuel, defs_db, gamma, term, env) do
    case erase_typed(fuel, defs_db, gamma, term, env) do
      {:ok, gtm, _ty} -> {:ok, gtm}
      {:error, _} = err -> err
    end
  end

  defp erase_typed(_fuel, _defs_db, gamma, {:var, i}, _env) when is_integer(i) and i >= 0 do
    {:ok, {:gvar, i}, var_ty(gamma, i)}
  end

  # The domain is dropped in GTm, and recorded in `gamma` so an erased
  # application inside the body sees the binder's Π type.
  defp erase_typed(fuel, defs_db, gamma, {:lam, q, dom, name, body}, env) do
    with {:ok, c, t} <- grades(q),
         {:ok, gbody, b_ty} <-
           erase_typed(fuel, defs_db, ext_gamma(gamma, q, dom), body, env) do
      res_ty = if is_nil(dom) or is_nil(b_ty), do: nil, else: {:pi, q, dom, name, b_ty}
      {:ok, {:glam, c, t, gbody}, res_ty}
    end
  end

  # The domain is dropped. `gpi` opens one binder, the same way.
  defp erase_typed(fuel, defs_db, gamma, {:pi, q, dom, _name, body}, env) do
    with {:ok, c, t} <- grades(q),
         {:ok, gbody, _} <-
           erase_typed(fuel, defs_db, ext_gamma(gamma, q, dom), body, env) do
      {:ok, {:gpi, c, t, gbody}, :typ}
    end
  end

  defp erase_typed(fuel, defs_db, gamma, {:app, f, a}, env) do
    with {:ok, gf, ft} <- erase_typed(fuel, defs_db, gamma, f, env) do
      case view_pi_ty(fuel, defs_db, ft) do
        {:just, {q, _dom, b}} ->
          if erased_qty?(q) do
            {:ok, {:gapp, gf, :gze}, safe_inst(b, a)}
          else
            with {:ok, ga, _} <- erase_typed(fuel, defs_db, gamma, a, env) do
              {:ok, {:gapp, gf, ga}, safe_inst(b, a)}
            end
          end

        :nothing ->
          with {:ok, ga, _} <- erase_typed(fuel, defs_db, gamma, a, env) do
            {:ok, {:gapp, gf, ga}, ft}
          end
      end
    end
  end

  defp erase_typed(_fuel, _defs_db, _gamma, :ze, _env), do: {:ok, :gze, :nat}

  defp erase_typed(fuel, defs_db, gamma, {:su, t}, env) do
    with {:ok, gt, _} <- erase_typed(fuel, defs_db, gamma, t, env) do
      {:ok, {:gsu, gt}, :nat}
    end
  end

  defp erase_typed(_fuel, _defs_db, _gamma, {:nat, n}, _env) when is_integer(n) and n >= 0,
    do: {:ok, peano(n), :nat}

  defp erase_typed(_fuel, _defs_db, _gamma, {:nat, _}, _env), do: {:error, "numeral"}

  defp erase_typed(fuel, defs_db, gamma, {:mnat, e, motive, z, s}, env) do
    gamma_s = ext_gamma(gamma, pred_qty(gamma, e), :nat)

    with {:ok, ge, _} <- erase_typed(fuel, defs_db, gamma, e, env),
         {:ok, gz, _} <- erase_typed(fuel, defs_db, gamma, z, env),
         {:ok, gs, _} <- erase_typed(fuel, defs_db, gamma_s, s, env) do
      {:ok, {:gmatch, ge, gz, gs}, safe_inst(motive, e)}
    end
  end

  defp erase_typed(fuel, defs_db, gamma, {:ann, e, ty}, env) do
    with {:ok, ge, _} <- erase_typed(fuel, defs_db, gamma, e, env) do
      {:ok, ge, ty}
    end
  end

  defp erase_typed(_fuel, defs_db, _gamma, {:def, name}, env) do
    with {:ok, gref} <- gref(name, env) do
      {:ok, gref, def_type(defs_db, name)}
    end
  end

  defp erase_typed(_fuel, _defs_db, _gamma, term, _env), do: erase_refusal(term)

  defp erase_refusal(:typ), do: {:error, "typ"}
  defp erase_refusal(:nat), do: {:error, "nat"}
  defp erase_refusal(:unit), do: {:error, "unit"}
  defp erase_refusal(:one), do: {:error, "unit"}
  defp erase_refusal({:munit, _, _, _}), do: {:error, "unit"}
  defp erase_refusal(:empty), do: {:error, "empty"}
  defp erase_refusal({:memp, _, _}), do: {:error, "empty"}
  defp erase_refusal({:mdata, _, _, _}), do: {:error, "data"}
  defp erase_refusal({:mwbool, _, _, _}), do: {:error, "data"}
  defp erase_refusal({:mopt, _, _, _}), do: {:error, "data"}
  defp erase_refusal({:idt, _, _, _}), do: {:error, "id"}
  defp erase_refusal(:rfl), do: {:error, "id"}
  defp erase_refusal({:rwt, _, _, _}), do: {:error, "id"}
  defp erase_refusal({:prod, _, _}), do: {:error, "pair"}
  defp erase_refusal({:pair, _, _}), do: {:error, "pair"}
  defp erase_refusal({:letp, _, _}), do: {:error, "pair"}
  defp erase_refusal({:nu, _}), do: {:error, "stream"}
  defp erase_refusal({:unf, _, _}), do: {:error, "stream"}
  defp erase_refusal({:ucons, _}), do: {:error, "stream"}
  defp erase_refusal({:bisim, _, _}), do: {:error, "stream"}
  defp erase_refusal({:stream, _}), do: {:error, "stream"}
  defp erase_refusal({:always, _, _, _}), do: {:error, "stream"}
  defp erase_refusal(:i64), do: {:error, "machine"}
  defp erase_refusal(:f32ty), do: {:error, "machine"}
  defp erase_refusal({:f32, _op, _}), do: {:error, "machine"}
  defp erase_refusal({:tensor, _, _}), do: {:error, "machine"}
  defp erase_refusal({:addi, _, _}), do: {:error, "machine"}
  defp erase_refusal({:muli, _, _}), do: {:error, "machine"}
  defp erase_refusal({:addt, _, _}), do: {:error, "machine"}
  defp erase_refusal({:toi64, _}), do: {:error, "machine"}
  defp erase_refusal({:packi, _, _}), do: {:error, "machine"}
  defp erase_refusal({:word, _, _}), do: {:error, "word"}
  defp erase_refusal(:string), do: {:error, "string"}
  defp erase_refusal({:slit, _}), do: {:error, "string"}
  defp erase_refusal({:scat, _, _}), do: {:error, "string"}
  defp erase_refusal({:slen, _}), do: {:error, "string"}
  defp erase_refusal({:seq, _, _}), do: {:error, "string"}
  defp erase_refusal(:bytes), do: {:error, "bytes"}
  defp erase_refusal(:slice), do: {:error, "bytes"}
  defp erase_refusal({:blit, _}), do: {:error, "bytes"}
  defp erase_refusal({:bcat, _, _}), do: {:error, "bytes"}
  defp erase_refusal({:blen, _}), do: {:error, "bytes"}
  defp erase_refusal({:beq, _, _}), do: {:error, "bytes"}
  defp erase_refusal({:xlen, _}), do: {:error, "bytes"}
  defp erase_refusal({:xeq, _, _}), do: {:error, "bytes"}
  defp erase_refusal({:bsub, _, _, _}), do: {:error, "bytes"}
  defp erase_refusal({:bget, _, _}), do: {:error, "bytes"}
  defp erase_refusal({:aget, _, _}), do: {:error, "bytes"}
  defp erase_refusal({:bunc, _}), do: {:error, "bytes"}
  defp erase_refusal({:bfold, _, _, _, _}), do: {:error, "bytes"}
  defp erase_refusal({:afold, _, _, _, _}), do: {:error, "bytes"}
  defp erase_refusal({:sbytes, _}), do: {:error, "bytes"}
  defp erase_refusal({:btil, _, _}), do: {:error, "bytes"}
  defp erase_refusal({:baft, _, _}), do: {:error, "bytes"}
  defp erase_refusal(:atom), do: {:error, "atom"}
  defp erase_refusal({:atom, _}), do: {:error, "atom"}
  defp erase_refusal({:matom, _, _, _}), do: {:error, "atom"}
  defp erase_refusal({:hole, _}), do: {:error, "hole"}
  defp erase_refusal(_), do: {:error, "term"}

  @doc "One line, no trailing newline. The file writer adds the newline."
  def show_pure(gtm) do
    "(muro-beam-image #{@format_version} (boundary #{@boundary_version}) (entry (seq " <>
      show_gtm(gtm) <> " (done))))"
  end

  @doc """
  One line, no trailing newline.

  An empty definition list is version 1, with no `(defs)` section. An
  empty nest is junk to the loader. A non-empty list is version 2.
  Definition `i` may mention itself or an earlier index. The entry may
  mention any definition.
  """
  def show_image([], gtm), do: show_pure(gtm)

  def show_image(defs, gtm) when is_list(defs) do
    body = Enum.map_join(defs, " ", &show_gtm/1)

    "(muro-beam-image #{@format_defs} (boundary #{@boundary_version}) (defs " <>
      body <> ") (entry (seq " <> show_gtm(gtm) <> " (done))))"
  end

  @doc "The term, without the image wrapper."
  def show_gtm({:gvar, n}), do: "(gvar " <> nat(n) <> ")"
  def show_gtm({:gtyp, n}), do: "(gtyp " <> nat(n) <> ")"
  def show_gtm({:glam, c, t, b}), do: "(glam " <> pair(c, t) <> " " <> show_gtm(b) <> ")"
  def show_gtm({:gpi, c, t, b}), do: "(gpi " <> pair(c, t) <> " " <> show_gtm(b) <> ")"
  def show_gtm({:gapp, f, a}), do: "(gapp " <> show_gtm(f) <> " " <> show_gtm(a) <> ")"
  def show_gtm(:gze), do: "gze"
  def show_gtm({:gsu, e}), do: "(gsu " <> show_gtm(e) <> ")"

  def show_gtm({:gmatch, e, z, s}) do
    "(gmatch " <> show_gtm(e) <> " " <> show_gtm(z) <> " " <> show_gtm(s) <> ")"
  end

  def show_gtm({:gref, n}), do: "(gref " <> nat(n) <> ")"

  @doc "A grade the way the image spells it. `ω` is `w`."
  def show_grade(n) when is_integer(n) and n >= 0, do: Integer.to_string(n)
  def show_grade(:w), do: "w"

  def show_grade({:iv, a, b}) do
    "(iv " <> show_grade(a) <> " " <> show_grade(b) <> ")"
  end

  defp entry?(%{mode: :run, type: _, body: _, export: false}), do: false
  defp entry?(%{mode: :run, type: _, body: _}), do: true
  defp entry?(_), do: false

  defp classify(book, defs_db, fuel, %{name: name, body: body}) do
    case Ast.to_db(body) do
      {:ok, db} ->
        case Muro.Emit.F32Refuse.operator(db) do
          nil -> classify_db(book, defs_db, fuel, name, db)
          op -> {:error, name, {:line, Muro.Emit.F32Refuse.line(:mbi, {name, op})}}
        end

      {:error, _} ->
        {:error, name, "term"}
    end
  end

  defp classify_db(book, defs_db, fuel, name, db) do
    case plan(book, defs_db, fuel, db) do
      {:ok, defs, gtm} ->
        {:ok, name, defs, gtm}

      # `{:def, name}` is a definition, a data type, or a constructor.
      # Agda splits those three. A data type and a constructor are `data`.
      {:error, "def"} ->
        {:error, name, def_tag(book, defs_db, fuel, db)}

      {:error, {:f32, op}} ->
        {:error, name, {:line, Muro.Emit.F32Refuse.line(:mbi, {name, op})}}

      {:error, reason} ->
        {:error, name, reason}
    end
  end

  # The run definitions the entry reaches, in an order where each one
  # mentions itself or an earlier index. A cycle that is not a
  # self-call has no such order. That is `forward-def`, not a later
  # index written anyway.
  defp plan(book, defs_db, fuel, entry) do
    case probe_typed(entry, fuel, defs_db, [], book, empty_reach()) do
      {:error, reason} ->
        {:error, reason}

      {:ok, reach, _ty} ->
        names = Map.keys(reach.defs)

        case topo(book, names, reach.edges) do
          :cycle ->
            {:error, "forward-def"}

          {:ok, order} ->
            env = Map.new(Enum.with_index(order), fn {name, i} -> {name, i} end)

            with {:ok, defs} <- erase_defs(order, reach.defs, fuel, defs_db, env),
                 {:ok, gtm} <- erase_in_db(fuel, defs_db, [], entry, env),
                 :ok <- guard_refs(defs, gtm) do
              {:ok, defs, gtm}
            end
        end
    end
  end

  defp erase_defs(order, defs, fuel, defs_db, env) do
    Enum.reduce_while(order, {:ok, []}, fn name, {:ok, acc} ->
      case erase_in_db(fuel, defs_db, [], Map.fetch!(defs, name), env) do
        {:ok, gtm} -> {:cont, {:ok, acc ++ [gtm]}}
        {:error, reason} -> {:halt, {:error, reason}}
      end
    end)
  end

  defp guard_refs(defs, entry) do
    later? =
      Enum.with_index(defs)
      |> Enum.any?(fn {gtm, i} -> gref_later?(gtm, i) end)

    cond do
      later? -> {:error, "forward-def"}
      gref_oob?(entry, length(defs)) -> {:error, "def"}
      true -> :ok
    end
  end

  defp gref_later?({:gref, n}, i), do: n > i
  defp gref_later?({:glam, _, _, b}, i), do: gref_later?(b, i)
  defp gref_later?({:gpi, _, _, b}, i), do: gref_later?(b, i)
  defp gref_later?({:gapp, f, a}, i), do: gref_later?(f, i) or gref_later?(a, i)
  defp gref_later?({:gsu, e}, i), do: gref_later?(e, i)

  defp gref_later?({:gmatch, e, z, s}, i) do
    gref_later?(e, i) or gref_later?(z, i) or gref_later?(s, i)
  end

  defp gref_later?(_, _), do: false

  defp gref_oob?({:gref, n}, bound), do: n >= bound
  defp gref_oob?({:glam, _, _, b}, bound), do: gref_oob?(b, bound)
  defp gref_oob?({:gpi, _, _, b}, bound), do: gref_oob?(b, bound)
  defp gref_oob?({:gapp, f, a}, bound), do: gref_oob?(f, bound) or gref_oob?(a, bound)
  defp gref_oob?({:gsu, e}, bound), do: gref_oob?(e, bound)

  defp gref_oob?({:gmatch, e, z, s}, bound) do
    gref_oob?(e, bound) or gref_oob?(z, bound) or gref_oob?(s, bound)
  end

  defp gref_oob?(_, _), do: false

  defp empty_reach, do: %{current: nil, seen: MapSet.new(), edges: %{}, defs: %{}}

  defp probe_typed({:var, i}, _fuel, _defs_db, gamma, _book, reach)
       when is_integer(i) and i >= 0 do
    {:ok, reach, var_ty(gamma, i)}
  end

  defp probe_typed({:lam, q, dom, name, body}, fuel, defs_db, gamma, book, reach) do
    case grades(q) do
      {:ok, _, _} ->
        with {:ok, reach, b_ty} <-
               probe_typed(body, fuel, defs_db, ext_gamma(gamma, q, dom), book, reach) do
          res_ty = if is_nil(dom) or is_nil(b_ty), do: nil, else: {:pi, q, dom, name, b_ty}
          {:ok, reach, res_ty}
        end

      {:error, _} = err ->
        err
    end
  end

  defp probe_typed({:pi, q, dom, _name, body}, fuel, defs_db, gamma, book, reach) do
    case grades(q) do
      {:ok, _, _} ->
        with {:ok, reach, _} <-
               probe_typed(body, fuel, defs_db, ext_gamma(gamma, q, dom), book, reach) do
          {:ok, reach, :typ}
        end

      {:error, _} = err ->
        err
    end
  end

  defp probe_typed({:app, f, a}, fuel, defs_db, gamma, book, reach) do
    with {:ok, reach, ft} <- probe_typed(f, fuel, defs_db, gamma, book, reach) do
      case view_pi_ty(fuel, defs_db, ft) do
        {:just, {q, _dom, b}} ->
          if erased_qty?(q) do
            {:ok, reach, safe_inst(b, a)}
          else
            with {:ok, reach, _} <- probe_typed(a, fuel, defs_db, gamma, book, reach) do
              {:ok, reach, safe_inst(b, a)}
            end
          end

        :nothing ->
          with {:ok, reach, _} <- probe_typed(a, fuel, defs_db, gamma, book, reach) do
            {:ok, reach, ft}
          end
      end
    end
  end

  defp probe_typed(:ze, _fuel, _defs_db, _gamma, _book, reach), do: {:ok, reach, :nat}

  defp probe_typed({:su, t}, fuel, defs_db, gamma, book, reach) do
    with {:ok, reach, _} <- probe_typed(t, fuel, defs_db, gamma, book, reach) do
      {:ok, reach, :nat}
    end
  end

  defp probe_typed({:nat, n}, _fuel, _defs_db, _gamma, _book, reach)
       when is_integer(n) and n >= 0,
       do: {:ok, reach, :nat}

  defp probe_typed({:nat, _}, _fuel, _defs_db, _gamma, _book, _reach), do: {:error, "numeral"}

  defp probe_typed({:mnat, e, motive, z, s}, fuel, defs_db, gamma, book, reach) do
    gamma_s = ext_gamma(gamma, pred_qty(gamma, e), :nat)

    with {:ok, reach, _} <- probe_typed(e, fuel, defs_db, gamma, book, reach),
         {:ok, reach, _} <- probe_typed(z, fuel, defs_db, gamma, book, reach),
         {:ok, reach, _} <- probe_typed(s, fuel, defs_db, gamma_s, book, reach) do
      {:ok, reach, safe_inst(motive, e)}
    end
  end

  defp probe_typed({:ann, e, ty}, fuel, defs_db, gamma, book, reach) do
    with {:ok, reach, _} <- probe_typed(e, fuel, defs_db, gamma, book, reach) do
      {:ok, reach, ty}
    end
  end

  defp probe_typed({:def, name}, fuel, defs_db, _gamma, book, reach) do
    probe_def(name, fuel, defs_db, book, reach)
  end

  defp probe_typed({:f32, op, _}, _fuel, _defs_db, _gamma, _book, _reach),
    do: {:error, {:f32, Muro.Emit.F32Refuse.op_name(op)}}

  defp probe_typed(term, _fuel, _defs_db, _gamma, _book, _reach), do: erase_refusal(term)

  defp probe_def(name, fuel, defs_db, book, reach) do
    cond do
      data_ref?(book, name) ->
        {:error, "data"}

      defn = run_def(book, name) ->
        with {:ok, reach} <- follow(name, defn, fuel, defs_db, book, reach) do
          {:ok, reach, def_type(defs_db, name)}
        end

      true ->
        {:error, "def"}
    end
  end

  defp follow(name, defn, fuel, defs_db, book, reach) do
    reach = add_edge(reach, name)

    if MapSet.member?(reach.seen, name) do
      {:ok, reach}
    else
      case Ast.to_db(defn.body) do
        {:error, _} ->
          {:error, "term"}

        {:ok, db} ->
          parent = reach.current

          reach = %{
            reach
            | current: name,
              seen: MapSet.put(reach.seen, name),
              defs: Map.put(reach.defs, name, db)
          }

          case probe_typed(db, fuel, defs_db, [], book, reach) do
            {:ok, reach, _ty} -> {:ok, %{reach | current: parent}}
            {:error, _} = err -> err
          end
      end
    end
  end

  defp add_edge(%{current: nil} = reach, _name), do: reach

  defp add_edge(reach, name) do
    edges =
      Map.update(reach.edges, reach.current, MapSet.new([name]), &MapSet.put(&1, name))

    %{reach | edges: edges}
  end

  defp run_def(book, name) when is_binary(name) do
    Enum.find(book, fn
      %{mode: :run, name: ^name, body: body} when not is_nil(body) -> true
      _ -> false
    end)
  end

  defp run_def(_book, _name), do: nil

  defp topo(book, names, edges) do
    pos = book_positions(book)

    deps =
      Map.new(names, fn name ->
        {name, edges |> Map.get(name, MapSet.new()) |> MapSet.delete(name)}
      end)

    indeg = Map.new(deps, fn {name, ds} -> {name, MapSet.size(ds)} end)

    rev =
      Enum.reduce(deps, %{}, fn {name, ds}, acc ->
        Enum.reduce(ds, acc, fn dep, acc ->
          Map.update(acc, dep, [name], &[name | &1])
        end)
      end)

    ready =
      names
      |> Enum.filter(&(Map.get(indeg, &1) == 0))
      |> Enum.sort_by(&Map.fetch!(pos, &1))

    case drain(ready, indeg, rev, pos, []) do
      order when length(order) == length(names) -> {:ok, order}
      _ -> :cycle
    end
  end

  defp drain([], _indeg, _rev, _pos, acc), do: Enum.reverse(acc)

  defp drain([name | ready], indeg, rev, pos, acc) do
    {ready, indeg} =
      Enum.reduce(Map.get(rev, name, []), {ready, indeg}, fn user, {ready, indeg} ->
        left = indeg[user] - 1
        indeg = Map.put(indeg, user, left)
        ready = if left == 0, do: insert_ready(ready, user, pos), else: ready
        {ready, indeg}
      end)

    drain(ready, indeg, rev, pos, [name | acc])
  end

  defp insert_ready(ready, name, pos) do
    {pre, post} = Enum.split_while(ready, &(pos[&1] < pos[name]))
    pre ++ [name | post]
  end

  defp book_positions(book) do
    book
    |> Enum.with_index()
    |> Enum.reduce(%{}, fn
      {%{name: name}, i}, acc -> Map.put_new(acc, name, i)
      _, acc -> acc
    end)
  end

  # A name the book placed in the image. An unknown name stays `def`.
  defp gref(name, env) do
    case Map.get(env, name) do
      i when is_integer(i) and i >= 0 -> {:ok, {:gref, i}}
      _ -> {:error, "def"}
    end
  end

  defp def_tag(book, defs_db, fuel, term) do
    case first_def_typed(term, fuel, defs_db, []) do
      {:hit, name} -> if data_ref?(book, name), do: "data", else: "def"
      {:none, _} -> "def"
    end
  end

  # The first `{:def, _}` `erase_in` would refuse. The walk follows only
  # the constructors `erase_typed` enters, skipping unread erased-Π
  # arguments in the same way.
  defp first_def_typed({:def, name}, _fuel, _defs_db, _gamma), do: {:hit, name}

  defp first_def_typed({:var, i}, _fuel, _defs_db, gamma) when is_integer(i) and i >= 0 do
    {:none, var_ty(gamma, i)}
  end

  defp first_def_typed({:lam, q, dom, name, body}, fuel, defs_db, gamma) do
    case grades(q) do
      {:ok, _, _} ->
        case first_def_typed(body, fuel, defs_db, ext_gamma(gamma, q, dom)) do
          {:hit, _} = hit ->
            hit

          {:none, b_ty} ->
            res_ty = if is_nil(dom) or is_nil(b_ty), do: nil, else: {:pi, q, dom, name, b_ty}
            {:none, res_ty}
        end

      _ ->
        {:none, nil}
    end
  end

  defp first_def_typed({:pi, q, dom, _name, body}, fuel, defs_db, gamma) do
    case grades(q) do
      {:ok, _, _} ->
        case first_def_typed(body, fuel, defs_db, ext_gamma(gamma, q, dom)) do
          {:hit, _} = hit -> hit
          {:none, _} -> {:none, :typ}
        end

      _ ->
        {:none, nil}
    end
  end

  defp first_def_typed({:app, f, a}, fuel, defs_db, gamma) do
    case first_def_typed(f, fuel, defs_db, gamma) do
      {:hit, _} = hit ->
        hit

      {:none, ft} ->
        case view_pi_ty(fuel, defs_db, ft) do
          {:just, {q, _dom, b}} ->
            if erased_qty?(q) do
              {:none, safe_inst(b, a)}
            else
              case first_def_typed(a, fuel, defs_db, gamma) do
                {:hit, _} = hit -> hit
                {:none, _} -> {:none, safe_inst(b, a)}
              end
            end

          :nothing ->
            case first_def_typed(a, fuel, defs_db, gamma) do
              {:hit, _} = hit -> hit
              {:none, _} -> {:none, ft}
            end
        end
    end
  end

  defp first_def_typed(:ze, _fuel, _defs_db, _gamma), do: {:none, :nat}

  defp first_def_typed({:nat, n}, _fuel, _defs_db, _gamma) when is_integer(n) and n >= 0,
    do: {:none, :nat}

  defp first_def_typed({:su, t}, fuel, defs_db, gamma) do
    case first_def_typed(t, fuel, defs_db, gamma) do
      {:hit, _} = hit -> hit
      {:none, _} -> {:none, :nat}
    end
  end

  defp first_def_typed({:mnat, e, motive, z, s}, fuel, defs_db, gamma) do
    gamma_s = ext_gamma(gamma, pred_qty(gamma, e), :nat)

    with {:none, _} <- first_def_typed(e, fuel, defs_db, gamma),
         {:none, _} <- first_def_typed(z, fuel, defs_db, gamma),
         {:none, _} <- first_def_typed(s, fuel, defs_db, gamma_s) do
      {:none, safe_inst(motive, e)}
    end
  end

  defp first_def_typed({:ann, e, ty}, fuel, defs_db, gamma) do
    case first_def_typed(e, fuel, defs_db, gamma) do
      {:hit, _} = hit -> hit
      {:none, _} -> {:none, ty}
    end
  end

  defp first_def_typed(_, _fuel, _defs_db, _gamma), do: {:none, nil}

  # -- Type weak-head reduction (mirrors `Muro.Beam.stepTy` / `whnfTy` / `viewPiTy`) --

  @non_term_kinds [
    :data,
    :session,
    :conform,
    :place,
    :scheme,
    :move,
    :endpoint,
    :read,
    :meet,
    :temporal,
    :family,
    :contract,
    :talk,
    :choreography,
    :repr,
    :seat,
    :link,
    :relay,
    :import,
    :param,
    :axiom,
    :doc,
    :prefix
  ]

  defp build_defs_db(book) do
    Enum.reduce(book, %{}, fn d, acc ->
      name = Map.get(d, :name)
      mode = Map.get(d, :mode)
      kind = Map.get(d, :kind, :def)

      if is_binary(name) and mode in [:run, :spec, :evidence] and kind not in @non_term_kinds and
           not Map.has_key?(acc, name) do
        Map.put(acc, name, %{
          mode: mode,
          type: maybe_to_db(Map.get(d, :type)),
          body: maybe_to_db(Map.get(d, :body))
        })
      else
        acc
      end
    end)
  end

  defp maybe_to_db(nil), do: nil

  defp maybe_to_db(term) do
    case Ast.to_db(term) do
      {:ok, db} -> db
      {:error, _} -> nil
    end
  end

  defp def_type(defs_db, name) when is_binary(name) do
    case Map.get(defs_db, name) do
      %{type: ty} -> ty
      _ -> nil
    end
  end

  defp def_type(_defs_db, _name), do: nil

  defp erased_qty?(q), do: Grade.kernel_qty(q) == :erased

  defp ext_gamma(gamma, q, dom) do
    [{q, safe_wk(dom)} | Enum.map(gamma, fn {q1, t1} -> {q1, safe_wk(t1)} end)]
  end

  defp var_ty(gamma, i) do
    case Enum.at(gamma, i) do
      {_q, ty} -> ty
      _ -> nil
    end
  end

  defp pred_qty(gamma, {:var, x}) when is_integer(x) and x >= 0 do
    case Enum.at(gamma, x) do
      {q, _} -> if Grade.kernel_qty(q) == :reuse, do: :reuse, else: :affine
      _ -> :affine
    end
  end

  defp pred_qty(_gamma, _e), do: :affine

  defp safe_wk(nil), do: nil

  defp safe_wk(ty) do
    Subst.wk(ty)
  rescue
    _ -> nil
  end

  defp safe_inst(nil, _a), do: nil

  defp safe_inst(b, a) do
    Subst.inst(b, a)
  rescue
    _ -> nil
  end

  defp step_ty(defs_db, {:def, name}) when is_binary(name) do
    case Map.get(defs_db, name) do
      %{body: body} when not is_nil(body) -> {:just, body}
      _ -> :nothing
    end
  end

  defp step_ty(_defs_db, {:ann, e, _ty}), do: {:just, e}

  defp step_ty(_defs_db, {:app, {:lam, _q, _dom, _x, b}, a}) do
    case safe_inst(b, a) do
      nil -> :nothing
      t -> {:just, t}
    end
  end

  defp step_ty(defs_db, {:app, f, a}) do
    case step_ty(defs_db, f) do
      {:just, f1} -> {:just, {:app, f1, a}}
      :nothing -> :nothing
    end
  end

  defp step_ty(defs_db, {:mnat, e, p, z, s}) do
    case nat_ctor_ty(e) do
      :ze ->
        {:just, z}

      {:su, u} ->
        case safe_inst(s, u) do
          nil -> :nothing
          t -> {:just, t}
        end

      :other ->
        case step_ty(defs_db, e) do
          {:just, e1} -> {:just, {:mnat, e1, p, z, s}}
          :nothing -> :nothing
        end
    end
  end

  defp step_ty(_defs_db, _), do: :nothing

  defp nat_ctor_ty(:ze), do: :ze
  defp nat_ctor_ty({:nat, 0}), do: :ze
  defp nat_ctor_ty({:su, u}), do: {:su, u}
  defp nat_ctor_ty({:nat, n}) when is_integer(n) and n > 0, do: {:su, {:nat, n - 1}}
  defp nat_ctor_ty(_), do: :other

  defp whnf_ty(_fuel, _defs_db, nil), do: nil
  defp whnf_ty(0, _defs_db, ty), do: ty

  defp whnf_ty(k, defs_db, ty) when is_integer(k) and k > 0 do
    case step_ty(defs_db, ty) do
      {:just, ty1} -> whnf_ty(k - 1, defs_db, ty1)
      :nothing -> ty
    end
  end

  defp view_pi_ty(fuel, defs_db, ty) do
    case whnf_ty(fuel, defs_db, ty) do
      {:pi, q, dom, _x, b} -> {:just, {q, dom, b}}
      _ -> :nothing
    end
  end

  defp data_ref?(book, name) when is_binary(name) do
    Enum.any?(book, fn
      %{kind: :data, name: ^name} ->
        true

      %{kind: :data, ctors: ctors} when is_list(ctors) ->
        Enum.any?(ctors, &match?(%{name: ^name}, &1))

      _ ->
        false
    end)
  end

  defp data_ref?(_book, _name), do: false

  defp choose(rows), do: choose(rows, [])

  defp choose([{:error, name, tag} | rest], failed) do
    choose(rest, failed ++ [named(name, tag)])
  end

  defp choose([{:ok, _name, defs, gtm} | rest], failed) do
    {:ok, defs, gtm, failed ++ Enum.map(rest, &rest_reason/1)}
  end

  defp choose([], failed), do: {:error, failed}

  defp rest_reason({:ok, name, _defs, _gtm}), do: "mbi:entry in #{name}"
  defp rest_reason({:error, name, tag}), do: named(name, tag)

  defp named(_name, {:line, line}) when is_binary(line), do: line
  defp named(name, tag), do: "mbi:#{tag} in #{name}"

  # A quantity atom. The type grade is 0. A written pair is kept.
  # An unknown quantity is refused.
  defp grades(:affine), do: {:ok, {:iv, 0, 1}, 0}
  defp grades(:reuse), do: {:ok, :w, 0}
  defp grades(:erased), do: {:ok, 0, 0}
  defp grades(:linear), do: {:ok, 1, 0}

  defp grades({:grade, c, t}) do
    with {:ok, c} <- grade(c),
         {:ok, t} <- grade(t) do
      {:ok, c, t}
    end
  end

  defp grades(_), do: {:error, "grade"}

  defp grade(n) when is_integer(n) and n >= 0, do: {:ok, n}
  defp grade(:w), do: {:ok, :w}

  defp grade({:iv, a, b}) do
    with {:ok, a} <- point(a),
         {:ok, b} <- point(b) do
      {:ok, {:iv, a, b}}
    end
  end

  defp grade(_), do: {:error, "grade"}

  defp point(n) when is_integer(n) and n >= 0, do: {:ok, n}
  defp point(:w), do: {:ok, :w}
  defp point(_), do: {:error, "grade"}

  defp peano(n) when is_integer(n) and n >= 0, do: peano(n, :gze)
  defp peano(0, acc), do: acc
  defp peano(n, acc), do: peano(n - 1, {:gsu, acc})

  defp pair(c, t), do: "(" <> show_grade(c) <> " " <> show_grade(t) <> ")"
  defp nat(n) when is_integer(n) and n >= 0, do: Integer.to_string(n)
end
