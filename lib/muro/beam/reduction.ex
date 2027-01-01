defmodule Muro.Beam.Reduction do
  @moduledoc """
  Sound state-space reduction helpers for `Muro.Beam.Explorer` and
  `Muro.Beam.World`.

  Implements:
  - Symmetry reduction between clients with identical scripts when client
    identity cannot be observed by any server callback, signal, monitor, link,
    or predicate. Whenever client identity may be observable (for example any
    server uses `handle_call/3`'s `From` argument, any client sends an
    `exit_signal`, or any spec literal, pattern, or predicate contains an opaque
    `:muro_pid` or `:muro_ref` tuple), symmetry reduction falls back to full
    exploration.
  - Mode selection (`:auto`, `:symmetry`, `:por`, `:none`) shared by the
    explorer API and CLI (`--reduction`).
  """

  @type mode :: :auto | :symmetry | :por | :none

  @doc "Parse a `:reduction` option atom or CLI string."
  def parse_mode(nil), do: {:ok, :auto}
  def parse_mode(:auto), do: {:ok, :auto}
  def parse_mode(:symmetry), do: {:ok, :symmetry}
  def parse_mode(:por), do: {:ok, :por}
  def parse_mode(:none), do: {:ok, :none}
  def parse_mode("auto"), do: {:ok, :auto}
  def parse_mode("symmetry"), do: {:ok, :symmetry}
  def parse_mode("por"), do: {:ok, :por}
  def parse_mode("none"), do: {:ok, :none}

  def parse_mode(_other) do
    {:error, "--reduction must be auto, symmetry, por, or none"}
  end

  @doc "True when symmetry reduction is requested by `mode`."
  def use_symmetry?(mode), do: mode in [:auto, :symmetry]

  @doc "True when partial-order reduction is requested by `mode`."
  def use_por?(mode), do: mode in [:auto, :por]

  @doc "Format the reduction tag for a passing report."
  def report_tag(true, true), do: :symmetry_por
  def report_tag(true, false), do: :symmetry
  def report_tag(false, true), do: :por
  def report_tag(false, false), do: :none

  @doc "Human-readable suffix for `Explorer.format_ok/1`."
  def format_suffix(:symmetry_por), do: " (symmetry and partial-order reduced)"
  def format_suffix(:symmetry), do: " (symmetry-reduced)"
  def format_suffix(:por), do: " (partial-order-reduced)"
  def format_suffix(_), do: ""

  @doc """
  Compute sound client symmetry groups for `spec` and lowered server `books`.

  Returns `%{groups: [[idx, ...], ...], active?: boolean(), fallback: atom() | nil}`.
  Only groups of size >= 2 are included. If client identity might be observable,
  returns `groups: []` so the explorer falls back to full search.
  """
  def client_symmetry_groups(spec, books) when is_map(spec) do
    book_list = normalize_books(books)

    cond do
      Enum.any?(book_list, &Map.get(&1, :uses_from?, false)) ->
        %{groups: [], active?: false, fallback: :uses_from}

      spec_has_exit_signal?(spec) ->
        %{groups: [], active?: false, fallback: :exit_signal}

      spec_has_opaque_literal?(spec) ->
        %{groups: [], active?: false, fallback: :opaque_literal}

      true ->
        groups = identical_client_groups(Map.get(spec, :clients, []))
        %{groups: groups, active?: groups != [], fallback: nil}
    end
  end

  @doc """
  Canonicalize an `Explorer` configuration `{phase, state, mailbox, clients}`
  modulo client permutations within each symmetry group.

  Returns `{canon_conf, permuted?}` where `permuted?` is `true` when a
  non-identity permutation was applied.
  """
  def canon_explorer(conf, []), do: {conf, false}

  def canon_explorer({phase, state, mailbox, clients} = conf, groups) do
    mb_occ = explorer_mb_occ(mailbox)

    perm =
      Enum.reduce(groups, %{}, fn slots, acc ->
        sorted_old =
          Enum.sort_by(slots, fn idx ->
            {elem(clients, idx), Map.get(mb_occ, idx, [])}
          end)

        Enum.zip(sorted_old, slots)
        |> Enum.reduce(acc, fn {old_idx, new_slot}, p -> Map.put(p, old_idx, new_slot) end)
      end)

    if identity_perm?(perm) do
      {conf, false}
    else
      new_clients =
        Enum.reduce(perm, clients, fn {old_idx, new_slot}, acc ->
          put_elem(acc, new_slot, elem(clients, old_idx))
        end)

      new_mb =
        Enum.map(mailbox, fn {kind, idx, msg} ->
          {kind, Map.get(perm, idx, idx), msg}
        end)

      {{phase, state, new_mb, new_clients}, true}
    end
  end

  @doc """
  Select one concrete representative among ready clients in each symmetry group
  whose orbit signature in `conf` is identical (identical client state and no
  queued messages). Swapping two such clients fixes `conf`, so expanding only
  the first representative preserves all reachable orbits and shortest violations.

  Returns `{indices, pruned?}` where `indices` are the ready client indices to
  expand and `pruned?` is `true` if at least one ready symmetric client was
  skipped.
  """
  def expandable_clients_explorer({_phase, _state, _mailbox, clients}, []) do
    ready =
      for idx <- 0..(tuple_size(clients) - 1)//1,
          match?({:ready, [_ | _], _}, elem(clients, idx)),
          do: idx

    {ready, false}
  end

  def expandable_clients_explorer({_phase, _state, mailbox, clients}, groups) do
    mb_occ = explorer_mb_occ(mailbox)
    group_of = index_groups(groups)
    count = tuple_size(clients)

    {kept_rev, _seen, pruned?} =
      Enum.reduce(0..(count - 1)//1, {[], MapSet.new(), false}, fn idx, {acc, seen, pruned?} ->
        case elem(clients, idx) do
          {:ready, [_ | _], _} = cstate ->
            case Map.get(group_of, idx) do
              nil ->
                {[idx | acc], seen, pruned?}

              gid ->
                sig = {gid, cstate, Map.get(mb_occ, idx, [])}

                if MapSet.member?(seen, sig) do
                  {acc, seen, true}
                else
                  {[idx | acc], MapSet.put(seen, sig), pruned?}
                end
            end

          _ ->
            {acc, seen, pruned?}
        end
      end)

    {Enum.reverse(kept_rev), pruned?}
  end

  @doc """
  Canonicalize a `World` configuration modulo client permutations within each
  symmetry group, simultaneously remapping `conf.clients`, every server's
  mailbox sender indices, and every server's `:wait`/`:resume` `from` client
  indices.

  Returns `{canon_conf, permuted?}`.
  """
  def canon_world(conf, _order, []), do: {conf, false}

  def canon_world(conf, order, groups) do
    {mb_occ, status_occ} = world_client_occ(conf, order)

    perm =
      Enum.reduce(groups, %{}, fn slots, acc ->
        sorted_old =
          Enum.sort_by(slots, fn idx ->
            {elem(conf.clients, idx), Map.get(mb_occ, idx, []), Map.get(status_occ, idx, [])}
          end)

        Enum.zip(sorted_old, slots)
        |> Enum.reduce(acc, fn {old_idx, new_slot}, p -> Map.put(p, old_idx, new_slot) end)
      end)

    if identity_perm?(perm) do
      {conf, false}
    else
      new_clients =
        Enum.reduce(perm, conf.clients, fn {old_idx, new_slot}, acc ->
          put_elem(acc, new_slot, elem(conf.clients, old_idx))
        end)

      new_srvs =
        Map.new(conf.srvs, fn {sname, srv} ->
          {sname, remap_world_srv(srv, perm)}
        end)

      {%{conf | srvs: new_srvs, clients: new_clients}, true}
    end
  end

  @doc """
  Select concrete ready client representatives to expand in `World`.

  Returns `{indices, pruned?}`.
  """
  def expandable_clients_world(conf, _order, []) do
    ready =
      for idx <- 0..(tuple_size(conf.clients) - 1)//1,
          match?({:ready, [_ | _], _}, elem(conf.clients, idx)),
          do: idx

    {ready, false}
  end

  def expandable_clients_world(conf, order, groups) do
    {mb_occ, status_occ} = world_client_occ(conf, order)
    group_of = index_groups(groups)
    count = tuple_size(conf.clients)

    {kept_rev, _seen, pruned?} =
      Enum.reduce(0..(count - 1)//1, {[], MapSet.new(), false}, fn idx, {acc, seen, pruned?} ->
        case elem(conf.clients, idx) do
          {:ready, [_ | _], _} = cstate ->
            case Map.get(group_of, idx) do
              nil ->
                {[idx | acc], seen, pruned?}

              gid ->
                sig = {gid, cstate, Map.get(mb_occ, idx, []), Map.get(status_occ, idx, [])}

                if MapSet.member?(seen, sig) do
                  {acc, seen, true}
                else
                  {[idx | acc], MapSet.put(seen, sig), pruned?}
                end
            end

          _ ->
            {acc, seen, pruned?}
        end
      end)

    {Enum.reverse(kept_rev), pruned?}
  end

  # -- Private helpers --------------------------------------------------------

  defp normalize_books(books) when is_map(books) do
    if Map.has_key?(books, :module) and Map.has_key?(books, :db_book) do
      [books]
    else
      books |> Map.values() |> Enum.reject(&is_nil/1)
    end
  end

  defp normalize_books(books) when is_list(books) do
    Enum.reject(books, &is_nil/1)
  end

  defp identical_client_groups(clients) do
    clients
    |> Enum.with_index()
    |> Enum.reduce(%{}, fn {%{steps: steps}, idx}, acc ->
      Map.update(acc, steps, [idx], &[idx | &1])
    end)
    |> Map.values()
    |> Enum.filter(&(length(&1) >= 2))
    |> Enum.map(&Enum.reverse/1)
    |> Enum.sort_by(&hd/1)
  end

  defp index_groups(groups) do
    groups
    |> Enum.with_index()
    |> Enum.reduce(%{}, fn {slots, gid}, acc ->
      Enum.reduce(slots, acc, fn idx, m -> Map.put(m, idx, gid) end)
    end)
  end

  defp identity_perm?(perm) do
    Enum.all?(perm, fn {k, v} -> k == v end)
  end

  defp explorer_mb_occ(mailbox) do
    mailbox
    |> Enum.with_index()
    |> Enum.reduce(%{}, fn {{_kind, idx, _msg}, pos}, acc ->
      Map.update(acc, idx, [pos], &[pos | &1])
    end)
    |> Map.new(fn {idx, rev_pos} -> {idx, Enum.reverse(rev_pos)} end)
  end

  defp world_client_occ(conf, order) do
    {mb_rev, st_rev} =
      Enum.reduce(order, {%{}, %{}}, fn sname, {mb_acc, st_acc} ->
        srv = conf.srvs[sname]

        mb_acc1 =
          srv.mb
          |> Enum.with_index()
          |> Enum.reduce(mb_acc, fn
            {{_kind, {:client, idx}, _msg}, pos}, acc ->
              Map.update(acc, idx, [{sname, pos}], &[{sname, pos} | &1])

            _, acc ->
              acc
          end)

        st_acc1 =
          case srv.status do
            {tag, %{from: {:client, idx}}} when tag in [:wait, :resume] ->
              Map.update(st_acc, idx, [sname], &[sname | &1])

            _ ->
              st_acc
          end

        {mb_acc1, st_acc1}
      end)

    mb_occ = Map.new(mb_rev, fn {idx, rev} -> {idx, Enum.reverse(rev)} end)
    status_occ = Map.new(st_rev, fn {idx, rev} -> {idx, Enum.reverse(rev)} end)
    {mb_occ, status_occ}
  end

  defp remap_world_srv(srv, perm) do
    mb1 =
      Enum.map(srv.mb, fn
        {kind, {:client, idx}, msg} -> {kind, {:client, Map.get(perm, idx, idx)}, msg}
        other -> other
      end)

    status1 =
      case srv.status do
        {tag, %{from: {:client, idx}} = w} when tag in [:wait, :resume] ->
          {tag, %{w | from: {:client, Map.get(perm, idx, idx)}}}

        other ->
          other
      end

    %{srv | mb: mb1, status: status1}
  end

  defp spec_has_exit_signal?(spec) do
    Enum.any?(Map.get(spec, :clients, []), fn %{steps: steps} ->
      steps_have_exit_signal?(steps)
    end)
  end

  defp steps_have_exit_signal?(steps) when is_list(steps) do
    Enum.any?(steps, &step_has_exit_signal?/1)
  end

  defp step_has_exit_signal?({:exit_signal, _}), do: true
  defp step_has_exit_signal?({:exit_signal, _, _}), do: true

  defp step_has_exit_signal?({:branch, l, r}),
    do: steps_have_exit_signal?(l) or steps_have_exit_signal?(r)

  defp step_has_exit_signal?({:if_reply, _, _, t, e}),
    do: steps_have_exit_signal?(t) or steps_have_exit_signal?(e)

  defp step_has_exit_signal?({:case_reply, clauses}),
    do: Enum.any?(clauses, fn {_, _, s} -> steps_have_exit_signal?(s) end)

  defp step_has_exit_signal?({:repeat, body}), do: steps_have_exit_signal?(body)
  defp step_has_exit_signal?({:loop, body}), do: steps_have_exit_signal?(body)
  defp step_has_exit_signal?(_), do: false

  defp spec_has_opaque_literal?(spec) do
    contains_opaque?(Map.get(spec, :init)) or
      contains_opaque?(Map.get(spec, :servers)) or
      contains_opaque?(Map.get(spec, :upgrade)) or
      contains_opaque?(Map.get(spec, :clients)) or
      contains_opaque?(Map.get(spec, :invariant)) or
      contains_opaque?(Map.get(spec, :ensures))
  end

  defp contains_opaque?({:muro_pid, _}), do: true
  defp contains_opaque?({:muro_ref, _}), do: true
  defp contains_opaque?({:tuple, [{:lit, tag}, _]}) when tag in [:muro_pid, :muro_ref], do: true
  defp contains_opaque?([]), do: false
  defp contains_opaque?([h | t]), do: contains_opaque?(h) or contains_opaque?(t)

  defp contains_opaque?(t) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.any?(&contains_opaque?/1)

  defp contains_opaque?(m) when is_map(m),
    do:
      m |> Map.to_list() |> Enum.any?(fn {k, v} -> contains_opaque?(k) or contains_opaque?(v) end)

  defp contains_opaque?(_), do: false
end
