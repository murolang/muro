defmodule Muro.Emit.PytestOrder do
  @moduledoc """
  Order checker for the pytest backend.

  Sessions, choreography monitors, and keyed families come from
  `Muro.Emit.Fsm.prepare/3`. The text is that graph plus one
  interpreter. It calls nothing in Muro at run time. A step out of
  order is a returned value. Spec and evidence are omitted.
  """

  alias Muro.Emit
  alias Muro.Emit.Fsm
  alias Muro.Emit.Name
  alias Muro.Emit.PytestOrderTerm
  alias Muro.Session

  @template_path Path.join(__DIR__, "pytest_order.py")
  @external_resource @template_path
  @template File.read!(@template_path)
  @marker "# __MURO_TABLES__\n"

  @doc """
  Python source for the sessions, monitors, and families of `book`.

  `path` is the book that was loaded. `opts` accepts `book:` (the
  label printed in a step) and `root:` (how an imported session's
  file is shown), the same options `Muro.Emit.Fsm.prepare/3` takes.
  """
  def render(book, path, opts \\ []) when is_list(book) and is_binary(path) and is_list(opts) do
    case Fsm.prepare(book, path, opts) do
      {:ok, st} ->
        case refuse(book, st) do
          :ok ->
            case encode(book, st) do
              {:ok, src} -> {:ok, src, protocols(book, st)}
              {:error, _} = err -> err
            end

          {:error, _} = err ->
            err
        end

      {:error, _} = err ->
        err
    end
  end

  # Book order. A session with parameters is in the checker and has no test.
  defp protocols(book, st) do
    sessions = MapSet.new(Enum.map(st.sessions, & &1.name))
    globals = MapSet.new(Enum.map(st.globals, & &1.name))
    cfams = MapSet.new(Enum.map(st.cfams, & &1.name))
    fams = MapSet.new(Enum.map(st.families, & &1.name))

    Enum.flat_map(book, fn
      %{kind: :session, name: name, params: []} ->
        if MapSet.member?(sessions, name), do: [{:session, name}], else: []

      %{kind: :choreography, name: name} ->
        if MapSet.member?(globals, name), do: [{:choreography, name}], else: []

      %{kind: :family, name: name, key: nil} ->
        if MapSet.member?(cfams, name), do: [{:cfam, name}], else: []

      %{kind: :family, name: name, key: key} when not is_nil(key) ->
        if MapSet.member?(fams, name), do: [{:family, name}], else: []

      _other ->
        []
    end)
  end

  defp refuse(book, st) do
    cond do
      st.results != %{} ->
        {:error, "pytest: case on a run"}

      Enum.any?(book, &(Map.get(&1, :kind) == :repr)) ->
        {:error, "pytest: repr payload"}

      true ->
        refuse_families(st.families)
    end
  end

  defp refuse_families([]), do: :ok

  defp refuse_families([fam | rest]) do
    cond do
      Map.get(fam, :revert, false) == true ->
        {:error, "pytest: may revert in #{fam.name}"}

      Enum.any?(fam.rules, &match?(%{hold: {:once, _}}, &1)) ->
        {:error, "pytest: for every key in #{fam.name}"}

      contract?(fam) ->
        {:error, "pytest: family contract in #{fam.name}"}

      true ->
        refuse_families(rest)
    end
  end

  defp contract?(fam) do
    not is_nil(Map.get(fam, :waiver)) or not is_nil(Map.get(fam, :in_order)) or
      not is_nil(Map.get(fam, :dense))
  end

  defp encode(book, st) do
    tables =
      [
        assign("_TEMPLATES", templates(st)),
        assign("_ENDS", ends(st)),
        assign("_GLOBALS", globals(st)),
        assign("_G_ENDS", g_ends(st)),
        assign("_CFAMS", cfams(st)),
        "_FAMILIES: dict[str, Any] = " <> families_literal(st),
        assign("_FAILS", Fsm.failure_table(book, st)),
        assign("_DUALS", Fsm.dual_table(st)),
        assign(
          "_DECLS",
          book |> Muro.Emit.QuotientRaw.prune(funs: []) |> Session.payload_decls()
        ),
        assign("_SAFE_TO_SOURCE", safe_from(book)),
        assign("_SOURCE_TO_SAFE", safe_to(book)),
        assign("_FINISH", finish_table(st)),
        "_MARKED: bool = " <> if(marked?(book), do: "True", else: "False")
      ]
      |> Enum.join("\n")

    {:ok, splice(tables <> "\n")}
  rescue
    error in ArgumentError -> {:error, Exception.message(error)}
  end

  defp assign(name, term) do
    name <> ": dict[str, Any] = " <> PytestOrderTerm.emit(term)
  end

  defp splice(tables) do
    case String.split(@template, @marker, parts: 2) do
      [head, tail] -> head <> tables <> tail
      _ -> raise ArgumentError, "pytest: runtime marker missing"
    end
  end

  defp templates(st) do
    Map.new(st.sessions, fn sess ->
      entry = Map.fetch!(st.opened, sess.name)
      {sess.name, {entry.params, entry.proto}}
    end)
  end

  defp ends(st) do
    Map.new(st.sessions, fn sess ->
      {sess.name, Map.fetch!(st.opened, sess.name).end_step}
    end)
  end

  defp globals(st), do: Map.new(st.globals, &{&1.name, &1.tree})
  defp g_ends(st), do: Map.new(st.globals, &{&1.name, &1.end_step})

  defp cfams(st) do
    Map.new(st.cfams, fn cfam -> {cfam.name, {cfam.plan, cfam.preamble}} end)
  end

  defp families_literal(st) do
    inner =
      Enum.map_join(st.families, ", ", fn fam ->
        PytestOrderTerm.emit(fam.name) <> ": " <> family_literal(st, fam)
      end)

    "{" <> inner <> "}"
  end

  defp family_literal(st, fam) do
    parties = parties(st, fam)

    rules =
      Map.new(fam.rules, fn %{ctor: ctor, hold: hold} ->
        {Emit.elixir_atom_name(ctor), hold_term(hold)}
      end)

    sessions =
      parties
      |> Enum.map(fn {_party, session, _arity} -> session end)
      |> Enum.uniq()

    party_map = Map.new(parties, fn {party, session, arity} -> {party, {session, arity}} end)

    [
      "{\"until\": ",
      if(until?(fam), do: "True", else: "False"),
      ", \"records\": ",
      PytestOrderTerm.emit(record_kinds(fam)),
      ", \"rules\": ",
      PytestOrderTerm.emit(rules),
      ", \"parties\": ",
      PytestOrderTerm.emit(party_map),
      ", \"sessions\": ",
      PytestOrderTerm.emit(sessions),
      "}"
    ]
    |> IO.iodata_to_binary()
  end

  defp hold_term(:never), do: "never"
  defp hold_term(:earlier), do: "earlier"
  defp hold_term(:any), do: "any"

  defp hold_term({:named, %{while: while, until: until}})
       when is_list(while) and is_list(until) do
    {"named", names_tuple(while), names_tuple(until)}
  end

  defp hold_term(other), do: raise(ArgumentError, "pytest: hold #{inspect(other)}")

  defp names_tuple(names) do
    names
    |> Enum.map(fn name when is_binary(name) -> Emit.elixir_atom_name(name) end)
    |> List.to_tuple()
  end

  defp record_kinds(fam) do
    fam.rules
    |> Enum.flat_map(fn
      %{hold: {:named, %{until: until}}} -> until
      _ -> []
    end)
    |> Enum.uniq()
    |> names_tuple()
  end

  defp until?(fam) do
    Enum.any?(fam.rules, fn
      %{hold: {:named, %{until: until}}} -> until != []
      _ -> false
    end)
  end

  defp parties(st, %{meeting: meeting}) do
    case Enum.find(st.book, &match?(%{kind: :meet, name: ^meeting}, &1)) do
      %{left: left, right: right} ->
        [left, right]
        |> Enum.flat_map(&party_of(st, &1))
        |> Enum.uniq_by(&elem(&1, 0))

      _ ->
        []
    end
  end

  defp party_of(st, conform) when is_binary(conform) do
    case Enum.find(st.book, &match?(%{kind: :conform, name: ^conform}, &1)) do
      %{session: session} ->
        case session_name(session) do
          nil ->
            []

          name ->
            case st.opened[name] do
              %{params: params} when is_list(params) ->
                [{Emit.elixir_atom_name(conform), name, length(params)}]

              _ ->
                []
            end
        end

      _ ->
        []
    end
  end

  defp party_of(_st, _conform), do: []

  defp session_name(name) when is_binary(name), do: name
  defp session_name({:sess, name, _args}) when is_binary(name), do: name
  defp session_name(_session), do: nil

  defp finish_table(st) do
    camels = family_camels(st)

    Enum.reduce(st.families, %{}, fn fam, acc ->
      camel = Map.fetch!(camels, fam.name)

      Enum.reduce(parties(st, fam), acc, fn {_party, session, _arity}, acc ->
        Map.update(acc, session, %{families: [fam.name], names: [camel]}, fn info ->
          if camel in info.names do
            info
          else
            %{families: info.families ++ [fam.name], names: info.names ++ [camel]}
          end
        end)
      end)
    end)
  end

  defp family_camels(st) do
    used =
      st.sessions
      |> Enum.map(& &1.name)
      |> Emit.elixir_modules()
      |> Map.values()
      |> MapSet.new()

    {pairs, _} =
      Enum.map_reduce(st.families, used, fn fam, used ->
        {camel, used} = Name.claim(Emit.elixir_alias(fam.name), used)
        {{fam.name, camel}, used}
      end)

    Map.new(pairs)
  end

  defp safe_pairs(book) do
    book
    |> Muro.Emit.QuotientRaw.prune(funs: [])
    |> Session.payload_decls()
    |> Enum.flat_map(fn {_name, %{ctors: ctors}} ->
      Enum.flat_map(ctors, fn {ctor, _fields} ->
        safe = Emit.elixir_atom_name(ctor)
        if safe == ctor, do: [], else: [{ctor, safe}]
      end)
    end)
  end

  # Host atom spelling to the source constructor. Equal spellings are
  # absent: the runtime treats a missing key as the identity.
  defp safe_from(book) do
    Map.new(safe_pairs(book), fn {ctor, safe} -> {safe, ctor} end)
  end

  defp safe_to(book), do: Map.new(safe_pairs(book))

  defp marked?(book), do: Enum.any?(book, &Muro.Fail.marked?/1)
end
