defmodule Muro.IR.Session.Migrate do
  @moduledoc """
  Validated checkpointing and cross-implementation migration for Muro sessions.

  Bridges three concrete protocol execution engines sharing one abstract
  session semantics (`agda/Muro/Tower/Migrate.agda` and
  `agda/Muro/Tower/Protocol.agda`):

    * `:elixir` - the protocol stepper emitted into Elixir modules by
      `Muro.Emit` (`%{k: name, p: proto, e: env, r: rec, s: step}`),
    * `:machine` - the compiled `Muro.IR.Session.Machine` state-table
      automaton (`%{kind: :machine, session: name, pos: pos, env: env, moves: moves}`),
    * `:micro` - a two-phase fetch/commit automaton over `Machine` with
      explicit non-safe `:latch` intermediate states mirroring
      `ZeroHeapMicroSys` (`observe_micro/1` commits any pending latch in at
      most 1 step before checkpointing).

  Checkpoints (`schema: "muro.session.checkpoint/v1"`) are validated against
  the checked `Muro.IR.Session.Machine` state table, incoming binder scopes,
  payload types, and dependent evidence bounds on both export and resume, so
  unreachable state ids, tampered step labels, ill-typed bindings, and
  already-spent one-shot transitions are refused.
  """

  alias Muro.Emit.Fsm
  alias Muro.IR.Session, as: IRSession
  alias Muro.IR.Session.Machine

  @schema "muro.session.checkpoint/v1"
  @targets [:elixir, :machine, :micro]
  @max_bound_profiles 64

  defstruct path: nil,
            sessions: %{},
            refused: %{},
            decls: %{},
            reprs: [],
            safe_to_source: %{},
            source_to_safe: %{},
            wire_atoms: %{}

  @type target :: :elixir | :machine | :micro
  @type t :: %__MODULE__{}

  @doc "Portable checkpoint schema identifier."
  def schema, do: @schema

  @doc """
  Prepare a checked migration world from a loaded `book` and its `path`.
  """
  def prepare(book, path, opts \\ []) when is_list(book) and is_binary(path) do
    with {:ok, plan_st} <- Fsm.prepare(book, path, opts),
         {:ok, ir} <- IRSession.lower(book, path, opts) do
      templates = IRSession.protocols(ir)
      duals = ir.duals
      decls = ir.decls
      reprs = ir.reprs
      {safe_to_source, source_to_safe, wire_atoms} = ctor_maps(decls)

      {sessions, refused, first_err} =
        Enum.reduce(ir.sessions, {%{}, %{}, nil}, fn sess, {ok_acc, ref_acc, first} ->
          opened = Map.fetch!(plan_st.opened, sess.name)

          case compile_entry(sess, opened, templates, duals, decls, reprs, plan_st) do
            {:ok, compiled} ->
              {Map.put(ok_acc, sess.name, compiled), ref_acc, first}

            {:error, reason} ->
              {ok_acc, Map.put(ref_acc, sess.name, reason), first || {:error, reason}}
          end
        end)

      if map_size(sessions) == 0 and first_err != nil do
        first_err
      else
        {:ok,
         %__MODULE__{
           path: path,
           sessions: sessions,
           refused: refused,
           decls: decls,
           reprs: reprs,
           safe_to_source: safe_to_source,
           source_to_safe: source_to_safe,
           wire_atoms: wire_atoms
         }}
      end
    end
  end

  @doc """
  Prepare a checked migration world directly from a `.muro` file path.
  """
  def prepare_file(path, opts \\ []) when is_binary(path) do
    fuel = Keyword.get(opts, :fuel, Muro.Check.default_fuel())

    with {:ok, book} <- Muro.Load.file(path, fuel: fuel) do
      prepare(book, path, opts)
    end
  end

  # ---------------------------------------------------------------------------
  # Compiled `Muro.IR.Session.Machine` stepper
  # ---------------------------------------------------------------------------

  @doc """
  Start session `name` on the compiled `Muro.IR.Session.Machine` table.
  """
  def init_machine(%__MODULE__{} = world, name, args \\ [])
      when is_binary(name) and is_list(args) do
    with {:ok, entry} <- fetch_session(world, name),
         :ok <- validate_nat_args(name, entry.machine.params, args) do
      env = Map.new(Enum.zip(entry.machine.params, args))

      case follow_transition(world, entry, entry.machine.entry, env) do
        {:error, :stuck} ->
          {:error, {:stuck, name}}

        {:ok, pos, env2} ->
          {:ok,
           %{
             kind: :machine,
             session: name,
             pos: pos,
             env: env2,
             moves: []
           }}

        {:error, _} = err ->
          err
      end
    end
  end

  @doc "True when a `Machine` state has reached `:done`."
  def done_machine?(%{kind: :machine, pos: :done}), do: true
  def done_machine?(%{kind: :machine}), do: false

  @doc "Expected next action on a `Machine` state, matching `:elixir` shape."
  def expected_machine(%__MODULE__{} = world, %{kind: :machine, session: name, pos: pos, env: env}) do
    case fetch_session(world, name) do
      {:ok, entry} -> expected_at(world, entry, pos, env)
      {:error, _} -> :done
    end
  end

  @doc """
  Execute one `:send` or `:recv` transition on a `Machine` state.
  """
  def step_machine(%__MODULE__{} = world, %{kind: :machine} = st, dir, value)
      when dir in [:send, :recv] do
    with {:ok, entry} <- fetch_session(world, st.session),
         {:ok, next_pos, next_env, move} <-
           compute_transition(world, entry, st.pos, st.env, dir, value) do
      {:ok, %{st | pos: next_pos, env: next_env, moves: st.moves ++ [move]}}
    end
  end

  # ---------------------------------------------------------------------------
  # Two-phase fetch/commit stepper (`ZeroHeapMicroSys` mirror)
  # ---------------------------------------------------------------------------

  @doc """
  Start session `name` on the two-phase `:ready` / `{:latch, ...}` engine.
  """
  def init_micro(%__MODULE__{} = world, name, args \\ [])
      when is_binary(name) and is_list(args) do
    with {:ok, mach} <- init_machine(world, name, args) do
      {:ok,
       %{
         kind: :micro,
         phase: :ready,
         session: name,
         pos: mach.pos,
         env: mach.env,
         moves: []
       }}
    end
  end

  @doc """
  Phase 1 (`zhFetch`): validate the transition from a `:ready` micro-state
  and enter a non-safe `{:latch, pending}` intermediate state.
  """
  def fetch_micro(%__MODULE__{} = world, %{kind: :micro, phase: :ready} = st, dir, value)
      when dir in [:send, :recv] do
    with {:ok, entry} <- fetch_session(world, st.session),
         {:ok, next_pos, next_env, move} <-
           compute_transition(world, entry, st.pos, st.env, dir, value) do
      {:ok, %{st | phase: {:latch, next_pos, next_env, move}}}
    end
  end

  def fetch_micro(%__MODULE__{}, %{kind: :micro, phase: {:latch, _, _, _}}, _dir, _value) do
    {:error, :already_latched}
  end

  @doc """
  Phase 2 (`zhCommit`): commit a latched transition to its `:ready` safe point.
  """
  def commit_micro(%{kind: :micro, phase: {:latch, next_pos, next_env, move}} = st) do
    {:ok,
     %{
       st
       | phase: :ready,
         pos: next_pos,
         env: next_env,
         moves: st.moves ++ [move]
     }}
  end

  def commit_micro(%{kind: :micro, phase: :ready}), do: {:error, :not_latched}

  @doc """
  Full 2-step micro transition (`fetch_micro` followed by `commit_micro`).
  """
  def step_micro(%__MODULE__{} = world, %{kind: :micro} = st, dir, value)
      when dir in [:send, :recv] do
    with {:ok, latched} <- fetch_micro(world, st, dir, value) do
      commit_micro(latched)
    end
  end

  @doc """
  `Observable` recovery on a `:micro` state: 0 steps if `:ready`, 1 commit
  step if `{:latch, ...}` (`pathLen pRec <= 1`, `zhToMach-recBound`).
  """
  def observe_micro(%{kind: :micro, phase: :ready} = st), do: {:ok, st, 0}

  def observe_micro(%{kind: :micro, phase: {:latch, _, _, _}} = st) do
    {:ok, ready} = commit_micro(st)
    {:ok, ready, 1}
  end

  def done_micro?(%{kind: :micro} = st) do
    {:ok, ready, _} = observe_micro(st)
    ready.pos == :done
  end

  # ---------------------------------------------------------------------------
  # Portable, reachability-validated checkpointing & migration
  # ---------------------------------------------------------------------------

  @doc """
  Climb `source_state` (`:elixir`, `:machine`, or `:micro`) to a safe point,
  validate its position, step label, incoming scope, and dependent bounds,
  and export a portable checkpoint map.
  """
  def checkpoint(%__MODULE__{} = world, name, source_state) when is_binary(name) do
    with {:ok, entry} <- fetch_session(world, name),
         {:ok, pos, env_str, rec_steps} <- extract_safe_state(world, entry, name, source_state),
         {:ok, step_str} <- validate_safe_point(world, entry, pos, env_str) do
      {:ok,
       %{
         schema: @schema,
         session: name,
         position: encode_pos(pos),
         step: step_str,
         done: pos == :done,
         env: env_str,
         recovery_steps: rec_steps
       }}
    end
  end

  @doc """
  Validate `checkpoint` against `world` and construct the coherent `:elixir`,
  `:machine`, or `:micro` resume state.
  """
  def resume(%__MODULE__{} = world, checkpoint, target) when target in @targets do
    with {:ok, name, pos, step_str, done_flag, env_str} <- read_checkpoint_shape(checkpoint),
         {:ok, entry} <- fetch_session(world, name),
         {:ok, expected_step} <- validate_safe_point(world, entry, pos, env_str),
         :ok <- check_step_agreement(step_str, expected_step, done_flag, pos) do
      instantiate_target(entry, name, pos, expected_step, env_str, target)
    end
  end

  def resume(%__MODULE__{}, _checkpoint, target) do
    {:error, {:unsupported_target, target}}
  end

  @doc """
  Interrupt `source_state` (`:elixir`, `:machine`, or `:micro`), recover a
  validated checkpoint, and seed `target` (`:elixir`, `:machine`, or `:micro`).
  Returns `{:ok, target_state, checkpoint}`.
  """
  def migrate(%__MODULE__{} = world, name, source_state, target)
      when is_binary(name) and target in @targets do
    with {:ok, cp} <- checkpoint(world, name, source_state),
         {:ok, resumed} <- resume(world, cp, target) do
      {:ok, resumed, cp}
    end
  end

  # ---------------------------------------------------------------------------
  # Compilation & bidirectional AST <-> Machine node table
  # ---------------------------------------------------------------------------

  defp compile_entry(sess, opened, templates, duals, decls, reprs, plan_st) do
    opts = [
      prefix: "migrate",
      key: :node,
      jumps: :templates,
      scrut: :named,
      templates: templates,
      duals: duals
    ]

    machine_res =
      case IRSession.machine(sess, opts) do
        {:error, "migrate: run case"} ->
          {:error, "migrate: case on a run in session #{sess.name} is not supported"}

        other ->
          other
      end

    with {:ok, %Machine{} = machine} <- machine_res,
         :ok <- check_no_repr_payloads(sess.name, machine, decls, reprs),
         {:ok, scopes, bound_types, evidence_bounds} <-
           analyze_scopes(sess, templates, duals, machine),
         {:ok, id_to_elixir, proto_to_id} <-
           index_elixir_nodes(opened.proto, opened.end_step, plan_st, machine) do
      state_map = Map.new(machine.states, &{&1.id, &1})
      known_binders = collect_known_binders(sess, templates, duals, machine)

      {:ok,
       %{
         name: sess.name,
         atom_params: opened.params,
         elixir_proto: opened.proto,
         end_step: opened.end_step,
         machine: machine,
         state_map: state_map,
         scopes: scopes,
         bound_types: bound_types,
         evidence_bounds: evidence_bounds,
         known_binders: known_binders,
         id_to_elixir: id_to_elixir,
         proto_to_id: proto_to_id
       }}
    end
  end

  defp check_no_repr_payloads(_sess_name, _machine, _decls, []), do: :ok

  defp check_no_repr_payloads(sess_name, %Machine{} = machine, decls, reprs) do
    err = {:error, "migrate: repr payload in session #{sess_name} is not supported"}

    Enum.reduce_while(machine.states, :ok, fn st, :ok ->
      res =
        cond do
          st.kind in [:send, :recv, :dsend, :drecv] ->
            if repr_in_ty?(st.ty, decls, reprs, MapSet.new()), do: err, else: :ok

          st.kind in [:esend, :erecv] ->
            if "Nat" in reprs, do: err, else: :ok

          true ->
            :ok
        end

      case res do
        :ok -> {:cont, :ok}
        {:error, _} = e -> {:halt, e}
      end
    end)
  end

  defp repr_in_ty?(:nat, _decls, reprs, _seen), do: "Nat" in reprs

  defp repr_in_ty?({:pair, a, b}, decls, reprs, seen) do
    repr_in_ty?(a, decls, reprs, seen) or repr_in_ty?(b, decls, reprs, seen)
  end

  defp repr_in_ty?({:rec, fields}, decls, reprs, seen) when is_list(fields) do
    Enum.any?(fields, fn {_fname, fty} -> repr_in_ty?(fty, decls, reprs, seen) end)
  end

  defp repr_in_ty?({:vec, elem, _ix}, decls, reprs, seen) do
    repr_in_ty?(elem, decls, reprs, seen)
  end

  defp repr_in_ty?({:dat, dname, args}, decls, reprs, seen)
       when is_binary(dname) and is_list(args) do
    cond do
      dname in reprs ->
        true

      Enum.any?(args, &repr_in_ty?(&1, decls, reprs, seen)) ->
        true

      MapSet.member?(seen, {dname, args}) ->
        false

      true ->
        seen2 = MapSet.put(seen, {dname, args})

        case Map.get(decls, dname) do
          %{ctors: ctors} when is_map(ctors) ->
            Enum.any?(ctors, fn {_ctor, tmpl} ->
              Enum.any?(tmpl, fn fty ->
                repr_in_ty?(inst_field_ty(fty, dname, args), decls, reprs, seen2)
              end)
            end)

          _ ->
            false
        end
    end
  end

  defp repr_in_ty?(_, _decls, _reprs, _seen), do: false

  # Walk the exact opened protocol alongside the lowered `Machine` transitions
  # so every `Machine` state id has its canonical `(proto, rec_env)` pair for
  # `:elixir` resume, and every exposed `:elixir` protocol node maps back to
  # its `Machine` state id for `:elixir` checkpointing.
  defp index_elixir_nodes(root_proto, end_step, plan_st, %Machine{} = machine) do
    proto_templates =
      Map.new(plan_st.sessions, fn s ->
        e = Map.fetch!(plan_st.opened, s.name)
        {s.name, {e.params, e.proto}}
      end)

    proto_duals = Fsm.dual_table(plan_st)
    state_map = Map.new(machine.states, &{&1.id, &1})

    init_acc = %{
      id_to_elixir: %{},
      proto_to_id: %{{:end, end_step} => :done},
      visited: MapSet.new(),
      proto_templates: proto_templates,
      proto_duals: proto_duals,
      state_map: state_map
    }

    acc = walk_pair(root_proto, %{}, machine.entry, init_acc)

    missing =
      Enum.reject(machine.states, fn st -> Map.has_key?(acc.id_to_elixir, st.id) end)

    if missing == [] do
      {:ok, acc.id_to_elixir, acc.proto_to_id}
    else
      {:error, "migrate: unindexed machine state in #{machine.name}"}
    end
  end

  defp walk_pair(proto, rec_env, trans, acc) do
    case expose_elixir_proto(proto, rec_env, acc.proto_templates, acc.proto_duals, []) do
      {:end, _} = end_node ->
        %{acc | proto_to_id: Map.put(acc.proto_to_id, end_node, :done)}

      {:stuck, _} ->
        acc

      {:case, _scrut, arms, rec2} ->
        case trans do
          {:case, _mscrut, marms, _jumps} ->
            Enum.reduce(marms, acc, fn {tag, mdest}, acc_in ->
              case Enum.find(arms, fn {atag, _} -> to_string(atag) == tag end) do
                {_, arm_proto} -> walk_pair(arm_proto, rec2, mdest, acc_in)
                nil -> acc_in
              end
            end)

          _ ->
            acc
        end

      {exposed_node, rec2} ->
        case trans do
          {:at, id, _jumps} ->
            acc =
              acc
              |> Map.update!(:id_to_elixir, &Map.put_new(&1, id, {exposed_node, rec2}))
              |> Map.update!(:proto_to_id, &Map.put_new(&1, exposed_node, {:at, id}))

            if MapSet.member?(acc.visited, id) do
              acc
            else
              acc = %{acc | visited: MapSet.put(acc.visited, id)}
              st = Map.fetch!(acc.state_map, id)
              walk_children(exposed_node, rec2, st, acc)
            end

          _ ->
            acc
        end
    end
  end

  defp walk_children({tag, _step, _ty, cont}, rec, %{dest: dest}, acc)
       when tag in [:send, :recv] do
    walk_pair(cont, rec, dest, acc)
  end

  defp walk_children({tag, _step, _name, _arg, cont}, rec, %{dest: dest}, acc)
       when tag in [:dsend, :drecv, :esend, :erecv] do
    walk_pair(cont, rec, dest, acc)
  end

  defp walk_children({tag, _step, _name, l, r}, rec, %{left: ld, right: rd}, acc)
       when tag in [:isend, :irecv] do
    acc = walk_pair(l, rec, ld, acc)
    walk_pair(r, rec, rd, acc)
  end

  defp walk_children({tag, _step, l, r}, rec, %{left: ld, right: rd}, acc)
       when tag in [:choose, :branch] do
    acc = walk_pair(l, rec, ld, acc)
    walk_pair(r, rec, rd, acc)
  end

  defp walk_children(_, _rec, _st, acc), do: acc

  defp expose_elixir_proto({:rec, name, body}, rec, tmpls, duals, seen) do
    if {:rec, name} in seen do
      {:stuck, ""}
    else
      expose_elixir_proto(body, Map.put(rec, name, body), tmpls, duals, [{:rec, name} | seen])
    end
  end

  defp expose_elixir_proto({:svar, name}, rec, tmpls, duals, seen) do
    if {:svar, name} in seen do
      {:stuck, ""}
    else
      case Map.get(rec, name) do
        nil -> {:stuck, ""}
        body -> expose_elixir_proto(body, rec, tmpls, duals, [{:svar, name} | seen])
      end
    end
  end

  defp expose_elixir_proto({:sjump, target, _args} = node, _rec, tmpls, duals, seen) do
    if node in seen do
      {:stuck, ""}
    else
      lookup =
        case target do
          {:dual, n} -> Map.get(duals, to_string(n))
          n when is_binary(n) or is_atom(n) -> Map.get(tmpls, to_string(n))
          _ -> nil
        end

      case lookup do
        {_params, proto} -> expose_elixir_proto(proto, %{}, tmpls, duals, [node | seen])
        nil -> {:stuck, ""}
      end
    end
  end

  defp expose_elixir_proto({:end, _} = e, _rec, _tmpls, _duals, _seen), do: e

  defp expose_elixir_proto({:case, scrut, arms}, rec, _tmpls, _duals, _seen),
    do: {:case, scrut, arms, rec}

  defp expose_elixir_proto(node, rec, _tmpls, _duals, _seen), do: {node, rec}

  defp collect_known_binders(sess, templates, duals, %Machine{} = machine) do
    tmpl_params =
      Enum.flat_map(Map.values(templates) ++ Map.values(duals), fn {ps, _} -> ps end)

    state_binders =
      for st <- machine.states,
          is_binary(st.binder) and st.binder != "_",
          do: st.binder

    (Enum.map(sess.params, &to_string/1) ++
       Enum.map(tmpl_params, &to_string/1) ++
       state_binders)
    |> Enum.uniq()
    |> Map.new(&{&1, String.to_atom(&1)})
  end

  # Compute incoming variable scopes (intersection across incoming paths,
  # matching `Muro.IR.Session.Check`), variable payload types (weakening
  # `Vec` length indices whose binder is later shadowed or out of scope),
  # and disjunctive per-path `esend`/`erecv` upper-bound profiles at each
  # resting position.
  defp analyze_scopes(sess, _templates, _duals, %Machine{} = machine) do
    state_map = Map.new(machine.states, &{&1.id, &1})
    init_params = Enum.map(sess.params, &to_string/1)
    init_scope = MapSet.new(init_params)
    init_types = Map.new(init_params, &{&1, {:ok, :nat}})

    {scopes, types, ebounds} =
      propagate_transition(
        machine.entry,
        init_scope,
        init_types,
        MapSet.new([%{}]),
        state_map,
        %{},
        %{},
        %{}
      )

    {:ok, scopes, types, ebounds}
  end

  defp propagate_transition(
         {:done, jumps},
         scope,
         types,
         ebounds,
         _state_map,
         sc_acc,
         ty_acc,
         eb_acc
       ) do
    case apply_scope_jumps(jumps, scope, types, ebounds) do
      {:ok, scope2, types2, ebounds2} ->
        sc_acc = merge_scope(sc_acc, :done, scope2)
        kept_scope = Map.fetch!(sc_acc, :done)
        ty_acc = merge_types(ty_acc, :done, types2, kept_scope)
        eb_acc = merge_ebounds(eb_acc, :done, ebounds2, kept_scope)
        {sc_acc, ty_acc, eb_acc}

      :error ->
        {sc_acc, ty_acc, eb_acc}
    end
  end

  defp propagate_transition(
         {:stuck, _},
         _scope,
         _types,
         _ebounds,
         _state_map,
         sc_acc,
         ty_acc,
         eb_acc
       ) do
    {sc_acc, ty_acc, eb_acc}
  end

  defp propagate_transition(
         {:case, _scrut, arms, jumps},
         scope,
         types,
         ebounds,
         state_map,
         sc_acc,
         ty_acc,
         eb_acc
       ) do
    case apply_scope_jumps(jumps, scope, types, ebounds) do
      {:ok, scope2, types2, ebounds2} ->
        Enum.reduce(arms, {sc_acc, ty_acc, eb_acc}, fn {_tag, dest}, {sc, ty, eb} ->
          propagate_transition(dest, scope2, types2, ebounds2, state_map, sc, ty, eb)
        end)

      :error ->
        {sc_acc, ty_acc, eb_acc}
    end
  end

  defp propagate_transition(
         {:at, id, jumps},
         scope,
         types,
         ebounds,
         state_map,
         sc_acc,
         ty_acc,
         eb_acc
       ) do
    case apply_scope_jumps(jumps, scope, types, ebounds) do
      {:ok, scope2, types2, ebounds2} ->
        prev_scope = Map.get(sc_acc, {:at, id})
        prev_types = Map.get(ty_acc, {:at, id})
        prev_eb = Map.get(eb_acc, {:at, id})

        sc_acc = merge_scope(sc_acc, {:at, id}, scope2)
        new_scope = Map.fetch!(sc_acc, {:at, id})
        ty_acc = merge_types(ty_acc, {:at, id}, types2, new_scope)
        new_types = Map.fetch!(ty_acc, {:at, id})
        eb_acc = merge_ebounds(eb_acc, {:at, id}, ebounds2, new_scope)
        new_eb = Map.fetch!(eb_acc, {:at, id})

        if prev_scope != nil and
             MapSet.equal?(prev_scope, new_scope) and
             prev_types == new_types and
             MapSet.equal?(prev_eb, new_eb) do
          {sc_acc, ty_acc, eb_acc}
        else
          st = Map.fetch!(state_map, id)
          cur_types = new_types
          cur_eb = new_eb

          case st.kind do
            k when k in [:send, :recv] ->
              propagate_transition(
                st.dest,
                new_scope,
                cur_types,
                cur_eb,
                state_map,
                sc_acc,
                ty_acc,
                eb_acc
              )

            k when k in [:dsend, :drecv] ->
              b = st.binder
              ns = if b in [nil, "_"], do: new_scope, else: MapSet.put(new_scope, b)

              nt =
                if b in [nil, "_"] do
                  cur_types
                else
                  cur_types
                  |> weaken_invalidated_types(b)
                  |> Map.put(b, {:ok, weaken_ty_var(st.ty, b)})
                end

              ne = if b in [nil, "_"], do: cur_eb, else: drop_invalidated_profiles(cur_eb, b)
              propagate_transition(st.dest, ns, nt, ne, state_map, sc_acc, ty_acc, eb_acc)

            k when k in [:esend, :erecv] ->
              b = st.binder
              ns = if b in [nil, "_"], do: new_scope, else: MapSet.put(new_scope, b)

              nt =
                if b in [nil, "_"] do
                  cur_types
                else
                  cur_types
                  |> weaken_invalidated_types(b)
                  |> Map.put(b, {:ok, :nat})
                end

              ne =
                if b in [nil, "_"] do
                  cur_eb
                else
                  cur_eb
                  |> drop_invalidated_profiles(b)
                  |> maybe_put_ebound_profiles(b, st.bound)
                end

              propagate_transition(st.dest, ns, nt, ne, state_map, sc_acc, ty_acc, eb_acc)

            k when k in [:isend, :irecv] ->
              b = st.binder
              ns = if b in [nil, "_"], do: new_scope, else: MapSet.put(new_scope, b)

              nt =
                if b in [nil, "_"] do
                  cur_types
                else
                  cur_types
                  |> weaken_invalidated_types(b)
                  |> Map.put(b, {:ok, :bit})
                end

              ne = if b in [nil, "_"], do: cur_eb, else: drop_invalidated_profiles(cur_eb, b)

              {sc1, ty1, eb1} =
                propagate_transition(st.left, ns, nt, ne, state_map, sc_acc, ty_acc, eb_acc)

              propagate_transition(st.right, ns, nt, ne, state_map, sc1, ty1, eb1)

            k when k in [:choose, :branch] ->
              {sc1, ty1, eb1} =
                propagate_transition(
                  st.left,
                  new_scope,
                  cur_types,
                  cur_eb,
                  state_map,
                  sc_acc,
                  ty_acc,
                  eb_acc
                )

              propagate_transition(
                st.right,
                new_scope,
                cur_types,
                cur_eb,
                state_map,
                sc1,
                ty1,
                eb1
              )
          end
        end

      :error ->
        {sc_acc, ty_acc, eb_acc}
    end
  end

  defp maybe_put_ebound_profiles(profiles, b, bound) do
    profiles
    |> Enum.map(&maybe_put_ebound(&1, b, bound))
    |> prune_subsumed_profiles()
  end

  defp drop_invalidated_profiles(profiles, rebinding) do
    profiles
    |> Enum.map(&drop_invalidated_bounds(&1, rebinding))
    |> prune_subsumed_profiles()
  end

  defp maybe_put_ebound(eb, b, bound) do
    if bound_mentions?(bound, b), do: eb, else: Map.put(eb, b, MapSet.new([bound]))
  end

  defp drop_invalidated_bounds(eb, rebinding) do
    eb
    |> Map.delete(rebinding)
    |> Enum.reduce(%{}, fn {var, bset}, acc ->
      kept =
        bset
        |> Enum.reject(&bound_mentions?(&1, rebinding))
        |> MapSet.new()

      if MapSet.size(kept) == 0, do: acc, else: Map.put(acc, var, kept)
    end)
  end

  defp weaken_invalidated_types(types, rebinding) do
    Map.new(types, fn
      {var, {:ok, ty}} -> {var, {:ok, weaken_ty_var(ty, rebinding)}}
      {var, other} -> {var, other}
    end)
  end

  defp weaken_ty_var({:pair, a, b}, name),
    do: {:pair, weaken_ty_var(a, name), weaken_ty_var(b, name)}

  defp weaken_ty_var({:rec, fields}, name) when is_list(fields),
    do: {:rec, Enum.map(fields, fn {f, t} -> {f, weaken_ty_var(t, name)} end)}

  defp weaken_ty_var({:vec, elem, ix}, name) do
    ix2 = if bound_mentions?(ix, name), do: :any, else: ix
    {:vec, weaken_ty_var(elem, name), ix2}
  end

  defp weaken_ty_var({:dat, dname, args}, name) when is_list(args),
    do: {:dat, dname, Enum.map(args, &weaken_ty_var(&1, name))}

  defp weaken_ty_var(ty, _name), do: ty

  defp restrict_ty({:pair, a, b}, scope),
    do: {:pair, restrict_ty(a, scope), restrict_ty(b, scope)}

  defp restrict_ty({:rec, fields}, scope) when is_list(fields),
    do: {:rec, Enum.map(fields, fn {f, t} -> {f, restrict_ty(t, scope)} end)}

  defp restrict_ty({:vec, elem, :any}, scope),
    do: {:vec, restrict_ty(elem, scope), :any}

  defp restrict_ty({:vec, elem, ix}, scope) do
    ix2 = if bound_in_scope?(ix, scope), do: ix, else: :any
    {:vec, restrict_ty(elem, scope), ix2}
  end

  defp restrict_ty({:dat, dname, args}, scope) when is_list(args),
    do: {:dat, dname, Enum.map(args, &restrict_ty(&1, scope))}

  defp restrict_ty(ty, _scope), do: ty

  defp bound_mentions?({:var, v}, name), do: to_string(v) == name
  defp bound_mentions?({:suc, inner}, name), do: bound_mentions?(inner, name)
  defp bound_mentions?(_, _), do: false

  defp bound_in_scope?({:lit, _}, _scope), do: true
  defp bound_in_scope?({:var, v}, scope), do: MapSet.member?(scope, to_string(v))
  defp bound_in_scope?({:suc, inner}, scope), do: bound_in_scope?(inner, scope)
  defp bound_in_scope?(_, _), do: false

  defp apply_scope_jumps([], scope, types, ebounds), do: {:ok, scope, types, ebounds}

  defp apply_scope_jumps([{params, args} | rest], _scope, _types, _ebounds)
       when length(params) == length(args) do
    pstrs = Enum.map(params, &to_string/1)
    s = MapSet.new(pstrs)
    t = Map.new(pstrs, &{&1, {:ok, :nat}})
    apply_scope_jumps(rest, s, t, MapSet.new([%{}]))
  end

  defp apply_scope_jumps([_ | _], _scope, _types, _ebounds), do: :error

  defp merge_scope(acc, key, scope) do
    case Map.fetch(acc, key) do
      :error -> Map.put(acc, key, scope)
      {:ok, old} -> Map.put(acc, key, MapSet.intersection(old, scope))
    end
  end

  defp merge_types(acc, key, incoming, kept_scope) do
    keys = MapSet.to_list(kept_scope)

    merged =
      case Map.fetch(acc, key) do
        :error ->
          Map.new(keys, fn k ->
            {k, restrict_type_entry(Map.get(incoming, k, :conflict), kept_scope)}
          end)

        {:ok, old} ->
          Map.new(keys, fn k ->
            old_t = restrict_type_entry(Map.get(old, k, :conflict), kept_scope)
            inc_t = restrict_type_entry(Map.get(incoming, k, :conflict), kept_scope)
            {k, join_type_entry(old_t, inc_t)}
          end)
      end

    Map.put(acc, key, merged)
  end

  defp restrict_type_entry({:ok, ty}, scope), do: {:ok, restrict_ty(ty, scope)}
  defp restrict_type_entry(other, _scope), do: other

  defp join_type_entry({:ok, t1}, {:ok, t2}), do: join_ty(t1, t2)
  defp join_type_entry(_, _), do: :conflict

  defp join_ty(t, t), do: {:ok, t}

  defp join_ty({:vec, e1, _ix1}, {:vec, e2, _ix2}) do
    with {:ok, e} <- join_ty(e1, e2), do: {:ok, {:vec, e, :any}}
  end

  defp join_ty({:pair, a1, b1}, {:pair, a2, b2}) do
    with {:ok, a} <- join_ty(a1, a2),
         {:ok, b} <- join_ty(b1, b2) do
      {:ok, {:pair, a, b}}
    end
  end

  defp join_ty({:rec, f1}, {:rec, f2})
       when is_list(f1) and is_list(f2) and length(f1) == length(f2) do
    Enum.zip(f1, f2)
    |> Enum.reduce_while({:ok, []}, fn
      {{n, t1}, {n, t2}}, {:ok, acc} ->
        case join_ty(t1, t2) do
          {:ok, t} -> {:cont, {:ok, [{n, t} | acc]}}
          :conflict -> {:halt, :conflict}
        end

      _, _ ->
        {:halt, :conflict}
    end)
    |> case do
      {:ok, rev} -> {:ok, {:rec, Enum.reverse(rev)}}
      :conflict -> :conflict
    end
  end

  defp join_ty({:dat, d, args1}, {:dat, d, args2})
       when is_list(args1) and is_list(args2) and length(args1) == length(args2) do
    Enum.zip(args1, args2)
    |> Enum.reduce_while({:ok, []}, fn {a1, a2}, {:ok, acc} ->
      case join_ty(a1, a2) do
        {:ok, a} -> {:cont, {:ok, [a | acc]}}
        :conflict -> {:halt, :conflict}
      end
    end)
    |> case do
      {:ok, rev} -> {:ok, {:dat, d, Enum.reverse(rev)}}
      :conflict -> :conflict
    end
  end

  defp join_ty(_, _), do: :conflict

  defp merge_ebounds(acc, key, incoming_profiles, kept_scope) do
    inc_restricted = Enum.map(incoming_profiles, &restrict_profile(&1, kept_scope))

    merged =
      case Map.fetch(acc, key) do
        :error ->
          prune_subsumed_profiles(inc_restricted)

        {:ok, old_profiles} ->
          old_restricted = Enum.map(old_profiles, &restrict_profile(&1, kept_scope))
          prune_subsumed_profiles(old_restricted ++ inc_restricted)
      end

    Map.put(acc, key, merged)
  end

  defp restrict_profile(profile, kept_scope) do
    Enum.reduce(profile, %{}, fn {var, bset}, acc ->
      if MapSet.member?(kept_scope, var) do
        kept =
          bset
          |> Enum.filter(&bound_in_scope?(&1, kept_scope))
          |> MapSet.new()

        if MapSet.size(kept) == 0, do: acc, else: Map.put(acc, var, kept)
      else
        acc
      end
    end)
  end

  defp prune_subsumed_profiles(profiles) do
    uniq = Enum.uniq(profiles)

    kept =
      Enum.reject(uniq, fn p ->
        Enum.any?(uniq, fn other ->
          other != p and profile_subsumes?(other, p)
        end)
      end)

    if length(kept) > @max_bound_profiles do
      MapSet.new([common_profile_bounds(kept)])
    else
      MapSet.new(kept)
    end
  end

  defp profile_subsumes?(weaker, stronger) do
    Enum.all?(weaker, fn {var, wbset} ->
      case Map.fetch(stronger, var) do
        {:ok, sbset} -> MapSet.subset?(wbset, sbset)
        :error -> false
      end
    end)
  end

  defp common_profile_bounds([first | rest]) do
    Enum.reduce(first, %{}, fn {var, bset}, acc ->
      shared =
        Enum.reduce(rest, bset, fn other, s ->
          MapSet.intersection(s, Map.get(other, var, MapSet.new()))
        end)

      if MapSet.size(shared) == 0, do: acc, else: Map.put(acc, var, shared)
    end)
  end

  # ---------------------------------------------------------------------------
  # Machine transition evaluation & payload validation
  # ---------------------------------------------------------------------------

  defp compute_transition(_world, entry, :done, _env, _dir, value) do
    {:error, {:unexpected, entry.end_step, :done, value}}
  end

  defp compute_transition(_world, entry, :stuck, _env, _dir, value) do
    {:error, {:unexpected, entry.end_step, :done, value}}
  end

  defp compute_transition(world, entry, {:at, id}, env, dir, value) do
    st = Map.fetch!(entry.state_map, id)
    expected = expected_for_state(world, st, env)

    cond do
      st.dir != dir ->
        {:error, {:unexpected, st.step, expected, value}}

      st.kind in [:send, :recv, :dsend, :drecv] ->
        case admit_host_payload(world, st.ty, value, env) do
          {:ok, wire} ->
            env2 = bind_var(env, st.binder, wire)

            case_ctx =
              if st.binder in [nil, "_"] do
                nil
              else
                {st.binder, subst_ty(st.ty, env)}
              end

            case follow_transition(world, entry, st.dest, env2, case_ctx) do
              {:ok, next_pos, env3} -> {:ok, next_pos, env3, {dir, wire}}
              {:error, _} -> {:error, {:unexpected, st.step, expected, value}}
            end

          :error ->
            {:error, {:unexpected, st.step, expected, value}}
        end

      st.kind in [:esend, :erecv] ->
        with {:ok, n} <- admit_host_payload(world, :nat, value, env),
             {:ok, max} <- eval_ix(st.bound, env),
             true <- n <= max,
             env2 = bind_var(env, st.binder, n),
             {:ok, next_pos, env3} <- follow_transition(world, entry, st.dest, env2) do
          {:ok, next_pos, env3, {dir, n}}
        else
          _ -> {:error, {:unexpected, st.step, expected, value}}
        end

      st.kind in [:isend, :irecv] ->
        case value do
          bit when bit in [:b0, :b1] ->
            env2 = bind_var(env, st.binder, bit)
            branch = if bit == :b0, do: st.left, else: st.right

            case follow_transition(world, entry, branch, env2) do
              {:ok, next_pos, env3} -> {:ok, next_pos, env3, {dir, value}}
              {:error, _} -> {:error, {:unexpected, st.step, expected, value}}
            end

          _ ->
            {:error, {:unexpected, st.step, expected, value}}
        end

      st.kind in [:choose, :branch] ->
        case value do
          {:pick, bit} when bit in [:b0, :b1] ->
            branch = if bit == :b0, do: st.left, else: st.right

            case follow_transition(world, entry, branch, env) do
              {:ok, next_pos, env2} -> {:ok, next_pos, env2, {dir, value}}
              {:error, _} -> {:error, {:unexpected, st.step, expected, value}}
            end

          _ ->
            {:error, {:unexpected, st.step, expected, value}}
        end
    end
  end

  defp bind_var(env, nil, _val), do: env
  defp bind_var(env, "_", _val), do: env
  defp bind_var(env, name, val) when is_binary(name), do: Map.put(env, name, val)

  defp follow_transition(world, entry, trans, env, case_ctx \\ nil)

  defp follow_transition(_world, _entry, {:at, id, jumps}, env, _case_ctx) do
    case eval_jumps(jumps, env) do
      {:ok, env2} -> {:ok, {:at, id}, env2}
      :error -> {:error, :bad_jump}
    end
  end

  defp follow_transition(_world, _entry, {:done, jumps}, env, _case_ctx) do
    case eval_jumps(jumps, env) do
      {:ok, env2} -> {:ok, :done, env2}
      :error -> {:error, :bad_jump}
    end
  end

  defp follow_transition(_world, _entry, {:stuck, _jumps}, _env, _case_ctx) do
    {:error, :stuck}
  end

  defp follow_transition(_world, _entry, {:case, _scrut_name, _arms, _jumps}, _env, nil) do
    {:error, :stuck}
  end

  defp follow_transition(
         world,
         entry,
         {:case, scrut_name, arms, jumps},
         env,
         {bound_name, bound_ty}
       )
       when is_binary(scrut_name) do
    with true <- scrut_name == bound_name,
         {:ok, env2} <- eval_jumps(jumps, env),
         {:ok, scrut_val} <- Map.fetch(env2, scrut_name),
         tag when is_binary(tag) <- result_tag(world, scrut_val, bound_ty),
         {^tag, dest} <- Enum.find(arms, fn {t, _} -> t == tag end) do
      follow_transition(world, entry, dest, env2, nil)
    else
      _ -> {:error, :bad_case}
    end
  end

  defp eval_jumps([], env), do: {:ok, env}

  defp eval_jumps([{params, args} | rest], env) do
    params_str = Enum.map(params, &to_string/1)

    if length(params_str) != length(args) do
      :error
    else
      vals_res =
        Enum.reduce_while(args, {:ok, []}, fn arg, {:ok, acc} ->
          case eval_ix(arg, env) do
            {:ok, n} -> {:cont, {:ok, acc ++ [n]}}
            :error -> {:halt, :error}
          end
        end)

      case vals_res do
        {:ok, vals} -> eval_jumps(rest, Map.new(Enum.zip(params_str, vals)))
        :error -> :error
      end
    end
  end

  defp eval_ix({:lit, n}, _env) when is_integer(n) and n >= 0, do: {:ok, n}

  defp eval_ix({:var, name}, env) do
    case Map.get(env, to_string(name)) do
      n when is_integer(n) and n >= 0 -> {:ok, n}
      _ -> :error
    end
  end

  defp eval_ix({:suc, inner}, env) do
    with {:ok, n} <- eval_ix(inner, env), do: {:ok, n + 1}
  end

  defp eval_ix(_, _), do: :error

  # Stored environment values already hold canonical source wire tags;
  # do not run `safe_to_source` a second time.
  defp result_tag(world, val, {:dat, dname, _args}) when is_binary(dname) do
    case Map.get(world.decls, dname) do
      %{ctors: ctors} when is_map(ctors) -> wire_tag(ctors, val)
      _ -> nil
    end
  end

  defp result_tag(_world, bit, :bit) when bit in [:b0, :b1], do: Atom.to_string(bit)
  defp result_tag(_world, _val, _ty), do: nil

  # Host-boundary payload admission: decodes escaped host constructor tags
  # once via `safe_to_source` into canonical wire tags, then checks the
  # resulting wire value against the substituted type.
  defp admit_host_payload(world, ty, value, env) do
    ty2 = subst_ty(ty, env)

    with {:ok, wire} <- admit_host_ty(world, ty2, value),
         true <- wire_ty_ok?(world, ty2, wire) do
      {:ok, wire}
    else
      _ -> :error
    end
  end

  defp admit_host_ty(_world, :nat, v) when is_integer(v) and v >= 0, do: {:ok, v}

  defp admit_host_ty(_world, {:bnat, max}, v)
       when is_integer(v) and v >= 0 and v <= max,
       do: {:ok, v}

  defp admit_host_ty(_world, :bit, bit) when bit in [:b0, :b1], do: {:ok, bit}
  defp admit_host_ty(_world, :unit, :tt), do: {:ok, :tt}

  defp admit_host_ty(world, {:pair, a, b}, {va, vb}) do
    with {:ok, wa} <- admit_host_ty(world, a, va),
         {:ok, wb} <- admit_host_ty(world, b, vb) do
      {:ok, {wa, wb}}
    end
  end

  defp admit_host_ty(world, {:rec, fields}, map) when is_list(fields) and is_map(map) do
    names = Enum.map(fields, fn {fname, _} -> fname end)

    if Enum.sort(Map.keys(map)) == Enum.sort(names) do
      Enum.reduce_while(fields, {:ok, %{}}, fn {fname, fty}, {:ok, acc} ->
        case admit_host_ty(world, fty, Map.fetch!(map, fname)) do
          {:ok, wire} -> {:cont, {:ok, Map.put(acc, fname, wire)}}
          :error -> {:halt, :error}
        end
      end)
    else
      :error
    end
  end

  defp admit_host_ty(world, {:vec, elem, {:lit, n}}, list)
       when is_list(list) and is_integer(n) and n >= 0 and length(list) == n do
    list
    |> Enum.reduce_while({:ok, []}, fn item, {:ok, acc} ->
      case admit_host_ty(world, elem, item) do
        {:ok, wire} -> {:cont, {:ok, [wire | acc]}}
        :error -> {:halt, :error}
      end
    end)
    |> case do
      {:ok, rev} -> {:ok, Enum.reverse(rev)}
      :error -> :error
    end
  end

  defp admit_host_ty(world, {:dat, dname, args}, value)
       when is_binary(dname) and is_list(args) do
    case Map.get(world.decls, dname) do
      %{np: np, ctors: ctors} when length(args) == np ->
        tag = source_tag(world, ctors, value)
        fields = wire_fields(value)

        case tag && Map.get(ctors, tag) do
          tmpl when is_list(tmpl) and length(tmpl) == length(fields) ->
            Enum.zip(tmpl, fields)
            |> Enum.reduce_while({:ok, []}, fn {fty, fval}, {:ok, acc} ->
              case admit_host_ty(world, inst_field_ty(fty, dname, args), fval) do
                {:ok, wfield} -> {:cont, {:ok, [wfield | acc]}}
                :error -> {:halt, :error}
              end
            end)
            |> case do
              {:ok, rev} -> {:ok, pack_wire(world, tag, Enum.reverse(rev))}
              :error -> :error
            end

          _ ->
            :error
        end

      _ ->
        :error
    end
  end

  defp admit_host_ty(_world, _ty, _value), do: :error

  # Stored wire payload validation (`checkpoint` and `resume` environments):
  # checks wire tags directly against `ctors` without applying `safe_to_source`.
  defp wire_payload_ok?(world, ty, value, env) do
    wire_ty_ok?(world, subst_ty(ty, env), value)
  end

  defp wire_ty_ok?(_world, :nat, v), do: is_integer(v) and v >= 0
  defp wire_ty_ok?(_world, {:bnat, max}, v), do: is_integer(v) and v >= 0 and v <= max
  defp wire_ty_ok?(_world, :bit, v), do: v in [:b0, :b1]
  defp wire_ty_ok?(_world, :unit, v), do: v == :tt

  defp wire_ty_ok?(world, {:pair, a, b}, {va, vb}) do
    wire_ty_ok?(world, a, va) and wire_ty_ok?(world, b, vb)
  end

  defp wire_ty_ok?(world, {:rec, fields}, map) when is_list(fields) and is_map(map) do
    names = Enum.map(fields, fn {fname, _} -> fname end)

    Enum.sort(Map.keys(map)) == Enum.sort(names) and
      Enum.all?(fields, fn {fname, fty} ->
        wire_ty_ok?(world, fty, Map.fetch!(map, fname))
      end)
  end

  defp wire_ty_ok?(world, {:vec, elem, :any}, list) when is_list(list) do
    Enum.all?(list, &wire_ty_ok?(world, elem, &1))
  end

  defp wire_ty_ok?(world, {:vec, elem, {:lit, n}}, list)
       when is_list(list) and is_integer(n) and n >= 0 do
    length(list) == n and Enum.all?(list, &wire_ty_ok?(world, elem, &1))
  end

  defp wire_ty_ok?(world, {:dat, dname, args}, value)
       when is_binary(dname) and is_list(args) do
    case Map.get(world.decls, dname) do
      %{np: np, ctors: ctors} when length(args) == np ->
        wire_dat_ok?(world, ctors, dname, args, value)

      _ ->
        false
    end
  end

  defp wire_ty_ok?(_, _, _), do: false

  defp wire_dat_ok?(_world, ctors, _dname, _args, value) when is_atom(value) do
    case wire_tag(ctors, value) do
      nil -> false
      tag -> Map.get(ctors, tag) == []
    end
  end

  defp wire_dat_ok?(world, ctors, dname, args, value)
       when is_tuple(value) and tuple_size(value) >= 2 do
    fields = wire_fields(value)

    case wire_tag(ctors, value) do
      nil ->
        false

      tag ->
        case Map.get(ctors, tag) do
          tmpl when is_list(tmpl) and length(tmpl) == length(fields) ->
            Enum.zip(tmpl, fields)
            |> Enum.all?(fn {fty, fval} ->
              wire_ty_ok?(world, inst_field_ty(fty, dname, args), fval)
            end)

          _ ->
            false
        end
    end
  end

  defp wire_dat_ok?(_, _, _, _, _), do: false

  defp raw_tag(value) when is_atom(value), do: Atom.to_string(value)

  defp raw_tag(value)
       when is_tuple(value) and tuple_size(value) >= 1 and is_atom(elem(value, 0)) do
    Atom.to_string(elem(value, 0))
  end

  defp raw_tag(_), do: nil

  defp wire_fields(value) when is_atom(value), do: []

  defp wire_fields(value) when is_tuple(value) and tuple_size(value) >= 1 do
    [_tag | fields] = Tuple.to_list(value)
    fields
  end

  defp wire_fields(_), do: []

  defp source_tag(world, ctors, value) when is_map(ctors) do
    case raw_tag(value) do
      nil ->
        nil

      raw ->
        mapped = Map.get(world.safe_to_source, raw, raw)

        cond do
          Map.has_key?(ctors, mapped) -> mapped
          Map.has_key?(ctors, raw) -> raw
          true -> nil
        end
    end
  end

  defp wire_tag(ctors, value) when is_map(ctors) do
    case raw_tag(value) do
      nil -> nil
      raw -> if Map.has_key?(ctors, raw), do: raw, else: nil
    end
  end

  defp pack_wire(world, tag, []), do: Map.fetch!(world.wire_atoms, tag)

  defp pack_wire(world, tag, fields) when is_list(fields) do
    List.to_tuple([Map.fetch!(world.wire_atoms, tag) | fields])
  end

  defp inst_field_ty({:par, i}, _dname, args), do: Enum.at(args, i)

  defp inst_field_ty({:pair, a, b}, dname, args),
    do: {:pair, inst_field_ty(a, dname, args), inst_field_ty(b, dname, args)}

  defp inst_field_ty({:rec, fields}, dname, args),
    do: {:rec, Enum.map(fields, fn {f, t} -> {f, inst_field_ty(t, dname, args)} end)}

  defp inst_field_ty({:vec, elem, ix}, dname, args),
    do: {:vec, inst_field_ty(elem, dname, args), ix}

  defp inst_field_ty({:self, ts}, dname, args),
    do: {:dat, dname, Enum.map(ts, &inst_field_ty(&1, dname, args))}

  defp inst_field_ty({:dat, other, ts}, dname, args),
    do: {:dat, other, Enum.map(ts, &inst_field_ty(&1, dname, args))}

  defp inst_field_ty(ty, _dname, _args), do: ty

  defp subst_ty({:pair, a, b}, env), do: {:pair, subst_ty(a, env), subst_ty(b, env)}

  defp subst_ty({:rec, fields}, env) when is_list(fields),
    do: {:rec, Enum.map(fields, fn {n, t} -> {n, subst_ty(t, env)} end)}

  defp subst_ty({:vec, elem, ix}, env), do: {:vec, subst_ty(elem, env), subst_ix(ix, env)}
  defp subst_ty({:dat, name, args}, env), do: {:dat, name, Enum.map(args, &subst_ty(&1, env))}
  defp subst_ty(ty, _env), do: ty

  defp subst_ix({:var, name}, env) do
    case Map.get(env, to_string(name)) do
      n when is_integer(n) and n >= 0 -> {:lit, n}
      _ -> {:var, name}
    end
  end

  defp subst_ix({:suc, inner}, env) do
    case subst_ix(inner, env) do
      {:lit, n} -> {:lit, n + 1}
      other -> {:suc, other}
    end
  end

  defp subst_ix(ix, _env), do: ix

  defp expected_at(_world, _entry, :done, _env), do: :done
  defp expected_at(_world, _entry, :stuck, _env), do: :stuck

  defp expected_at(world, entry, {:at, id}, env) do
    st = Map.fetch!(entry.state_map, id)
    expected_for_state(world, st, env)
  end

  defp expected_for_state(world, st, env) do
    cond do
      st.kind in [:send, :dsend] ->
        {:send, describe_ty(world, subst_ty(st.ty, env))}

      st.kind in [:recv, :drecv] ->
        {:recv, describe_ty(world, subst_ty(st.ty, env))}

      st.kind == :esend ->
        {:send, describe_bound(world, st.bound, env)}

      st.kind == :erecv ->
        {:recv, describe_bound(world, st.bound, env)}

      st.kind == :isend ->
        {:send, :bit}

      st.kind == :irecv ->
        {:recv, :bit}

      st.kind == :choose ->
        {:send_pick, [:b0, :b1]}

      st.kind == :branch ->
        {:recv_pick, [:b0, :b1]}
    end
  end

  defp describe_bound(world, bound, env) do
    max =
      case eval_ix(bound, env) do
        {:ok, n} -> n
        :error -> 0
      end

    inner = {:nat_at_most, max}
    if "Nat" in world.reprs, do: {:repr, inner, "Nat"}, else: inner
  end

  defp describe_ty(world, :nat) do
    if "Nat" in world.reprs, do: {:repr, :nat, "Nat"}, else: :nat
  end

  defp describe_ty(_world, :bit), do: :bit
  defp describe_ty(_world, :unit), do: :unit

  defp describe_ty(world, {:pair, a, b}),
    do: {:pair, describe_ty(world, a), describe_ty(world, b)}

  defp describe_ty(world, {:rec, fields}) do
    {:record, Enum.map(fields, fn {n, t} -> {n, describe_ty(world, t)} end)}
  end

  defp describe_ty(world, {:vec, elem, {:lit, n}}) when is_integer(n),
    do: {:vec, describe_ty(world, elem), n}

  defp describe_ty(world, {:vec, elem, _}), do: {:vec, describe_ty(world, elem), 0}

  defp describe_ty(world, {:dat, name, []}) do
    shown = {:data, name, []}
    if name in world.reprs, do: {:repr, shown, name}, else: shown
  end

  defp describe_ty(world, {:dat, name, args}) do
    {:data, name, Enum.map(args, &describe_ty(world, &1))}
  end

  defp describe_ty(_world, other), do: other

  # ---------------------------------------------------------------------------
  # Checkpoint extraction, validation & target instantiation
  # ---------------------------------------------------------------------------

  defp extract_safe_state(
         _world,
         entry,
         name,
         %{kind: :machine, session: sname, pos: pos, env: env}
       ) do
    if sname == name do
      with {:ok, env_str} <- normalize_env(env) do
        {:ok, pos, trim_to_scope(entry, pos, env_str), 0}
      end
    else
      {:error, {:session_mismatch, name, sname}}
    end
  end

  defp extract_safe_state(
         _world,
         entry,
         name,
         %{kind: :micro, session: sname, phase: phase, pos: _, env: _, moves: moves} = st
       )
       when is_list(moves) and
              (phase == :ready or
                 (is_tuple(phase) and tuple_size(phase) == 4 and elem(phase, 0) == :latch)) do
    if sname == name do
      {:ok, ready, rec_steps} = observe_micro(st)

      with {:ok, env_str} <- normalize_env(ready.env) do
        {:ok, ready.pos, trim_to_scope(entry, ready.pos, env_str), rec_steps}
      end
    else
      {:error, {:session_mismatch, name, sname}}
    end
  end

  # Emitted `:elixir` session state map: `%{k: key, p: proto, e: env, r: rec, s: step}`.
  defp extract_safe_state(_world, entry, name, %{k: k, p: proto, e: env, r: rec, s: step})
       when is_map(env) and is_map(rec) and is_binary(step) do
    cond do
      k != name ->
        {:error, {:session_mismatch, name, k}}

      true ->
        case Map.fetch(entry.proto_to_id, proto) do
          {:ok, pos} ->
            expected_step =
              case {pos, proto} do
                {:done, {:end, end_s}} -> end_s
                {:done, _} -> entry.end_step
                {{:at, id}, _} -> Map.fetch!(entry.state_map, id).step
              end

            if step == expected_step do
              with {:ok, env_str} <- normalize_env(env) do
                {:ok, pos, trim_to_scope(entry, pos, env_str), 0}
              end
            else
              {:error, {:step_mismatch, expected_step, step}}
            end

          :error ->
            {:error, {:unrecognized_protocol_state, proto}}
        end
    end
  end

  defp extract_safe_state(_world, _entry, _name, other) do
    {:error, {:invalid_state, other}}
  end

  defp trim_to_scope(entry, pos, env_str) do
    case Map.fetch(entry.scopes, pos) do
      {:ok, scope} -> Map.take(env_str, MapSet.to_list(scope))
      :error -> env_str
    end
  end

  defp normalize_env(env) when is_map(env) do
    Enum.reduce_while(env, {:ok, %{}}, fn
      {k, v}, {:ok, acc} when is_binary(k) ->
        {:cont, {:ok, Map.put(acc, k, v)}}

      {k, v}, {:ok, acc} when is_atom(k) ->
        {:cont, {:ok, Map.put(acc, Atom.to_string(k), v)}}

      other, _ ->
        {:halt, {:error, {:invalid_env_entry, other}}}
    end)
  end

  defp normalize_env(_), do: {:error, :invalid_env}

  defp validate_safe_point(world, entry, :done, env_str) do
    if Map.has_key?(entry.scopes, :done) do
      with :ok <- validate_scope_env(world, entry, :done, env_str) do
        {:ok, entry.end_step}
      end
    else
      {:error, :unreachable_done}
    end
  end

  defp validate_safe_point(world, entry, {:at, id} = pos, env_str)
       when is_integer(id) and id >= 0 do
    case Map.fetch(entry.state_map, id) do
      {:ok, st} ->
        if Map.has_key?(entry.scopes, pos) do
          with :ok <- validate_scope_env(world, entry, pos, env_str) do
            {:ok, st.step}
          end
        else
          {:error, {:unreachable_state, id}}
        end

      :error ->
        {:error, {:unknown_state_id, id}}
    end
  end

  defp validate_safe_point(_world, _entry, pos, _env_str) do
    {:error, {:invalid_position, pos}}
  end

  defp validate_scope_env(world, entry, pos, env_str) do
    required = Map.get(entry.scopes, pos, MapSet.new())
    types = Map.get(entry.bound_types, pos, %{})
    ebounds = Map.get(entry.evidence_bounds, pos, MapSet.new([%{}]))

    env_keys = Enum.sort(Map.keys(env_str))
    req_keys = Enum.sort(MapSet.to_list(required))

    unknown = Enum.find(env_keys, &(not Map.has_key?(entry.known_binders, &1)))
    missing = Enum.find(req_keys, &(not Map.has_key?(env_str, &1)))
    out_of_scope = Enum.find(env_keys, &(not MapSet.member?(required, &1)))

    cond do
      unknown != nil ->
        {:error, {:unknown_binding, unknown}}

      missing != nil ->
        {:error, {:missing_binding, missing}}

      out_of_scope != nil ->
        {:error, {:out_of_scope_binding, out_of_scope}}

      true ->
        with :ok <- check_binding_types(world, req_keys, types, env_str) do
          check_evidence_bounds(ebounds, env_str)
        end
    end
  end

  defp check_binding_types(world, req_keys, types, env_str) do
    ordered =
      Enum.sort_by(req_keys, fn var ->
        case Map.get(types, var, :conflict) do
          :conflict -> {0, var}
          {:ok, ty} when ty in [:nat, :bit, :unit] -> {1, var}
          {:ok, _} -> {2, var}
        end
      end)

    Enum.reduce_while(ordered, :ok, fn var, :ok ->
      case Map.get(types, var, :conflict) do
        {:ok, ty} ->
          val = Map.fetch!(env_str, var)

          if wire_payload_ok?(world, ty, val, env_str) do
            {:cont, :ok}
          else
            {:halt, {:error, {:invalid_binding, var, ty, val}}}
          end

        :conflict ->
          {:halt, {:error, {:conflicting_binding_type, var}}}
      end
    end)
  end

  defp check_evidence_bounds(profiles, env_str) do
    profile_list = MapSet.to_list(profiles)

    if profile_list == [] do
      :ok
    else
      results = Enum.map(profile_list, &check_single_profile(&1, env_str))

      if Enum.any?(results, &(&1 == :ok)) do
        :ok
      else
        results
        |> Enum.map(fn {:error, reason} -> reason end)
        |> Enum.sort_by(fn
          {:bound_violation, var, _val, max} -> {0, var, -max}
          {:unresolved_bound, var, bound} -> {1, var, bound}
        end)
        |> hd()
        |> then(&{:error, &1})
      end
    end
  end

  defp check_single_profile(ebounds, env_str) do
    ebounds
    |> Enum.sort_by(fn {var, _} -> var end)
    |> Enum.reduce_while(:ok, fn {var, bounds}, :ok ->
      val = Map.fetch!(env_str, var)

      case eval_bound_set(bounds, env_str) do
        {:ok, max} when is_integer(val) and val >= 0 and val <= max ->
          {:cont, :ok}

        {:ok, max} ->
          {:halt, {:error, {:bound_violation, var, val, max}}}

        {:error, bound} ->
          {:halt, {:error, {:unresolved_bound, var, bound}}}
      end
    end)
  end

  defp eval_bound_set(bounds, env_str) do
    bounds
    |> Enum.sort()
    |> Enum.reduce_while({:ok, []}, fn bound, {:ok, acc} ->
      case eval_ix(bound, env_str) do
        {:ok, max} -> {:cont, {:ok, [max | acc]}}
        :error -> {:halt, {:error, bound}}
      end
    end)
    |> case do
      {:ok, maxes} -> {:ok, Enum.min(maxes)}
      {:error, _} = err -> err
    end
  end

  defp encode_pos(:done), do: "done"
  defp encode_pos({:at, id}) when is_integer(id), do: %{"state" => id}

  defp decode_pos("done"), do: {:ok, :done}
  defp decode_pos(:done), do: {:ok, :done}
  defp decode_pos(%{"state" => id}) when is_integer(id) and id >= 0, do: {:ok, {:at, id}}
  defp decode_pos(%{state: id}) when is_integer(id) and id >= 0, do: {:ok, {:at, id}}
  defp decode_pos({:at, id}) when is_integer(id) and id >= 0, do: {:ok, {:at, id}}
  defp decode_pos(other), do: {:error, {:invalid_position, other}}

  defp read_checkpoint_shape(cp) when is_map(cp) do
    schema = fetch_field(cp, :schema, "schema")
    name = fetch_field(cp, :session, "session")
    raw_pos = fetch_field(cp, :position, "position")
    step_str = fetch_field(cp, :step, "step")
    done_flag = fetch_field(cp, :done, "done")
    raw_env = fetch_field(cp, :env, "env")

    cond do
      schema != @schema ->
        {:error, {:invalid_schema, schema}}

      not is_binary(name) ->
        {:error, {:invalid_session, name}}

      not is_binary(step_str) ->
        {:error, {:invalid_step, step_str}}

      not is_boolean(done_flag) ->
        {:error, {:invalid_done_flag, done_flag}}

      not is_map(raw_env) ->
        {:error, :invalid_env}

      true ->
        with {:ok, pos} <- decode_pos(raw_pos),
             {:ok, env_str} <- normalize_env(raw_env) do
          {:ok, name, pos, step_str, done_flag, env_str}
        end
    end
  end

  defp read_checkpoint_shape(_), do: {:error, :invalid_checkpoint}

  defp fetch_field(map, atom_key, str_key) do
    cond do
      Map.has_key?(map, atom_key) -> Map.get(map, atom_key)
      Map.has_key?(map, str_key) -> Map.get(map, str_key)
      true -> nil
    end
  end

  defp check_step_agreement(step_str, expected_step, done_flag, pos) do
    cond do
      step_str != expected_step ->
        {:error, {:step_mismatch, expected_step, step_str}}

      done_flag != (pos == :done) ->
        {:error, {:done_mismatch, pos == :done, done_flag}}

      true ->
        :ok
    end
  end

  defp instantiate_target(_entry, name, pos, _step_str, env_str, :machine) do
    {:ok,
     %{
       kind: :machine,
       session: name,
       pos: pos,
       env: env_str,
       moves: []
     }}
  end

  defp instantiate_target(_entry, name, pos, _step_str, env_str, :micro) do
    {:ok,
     %{
       kind: :micro,
       phase: :ready,
       session: name,
       pos: pos,
       env: env_str,
       moves: []
     }}
  end

  defp instantiate_target(entry, name, :done, step_str, env_str, :elixir) do
    {:ok,
     %{
       k: name,
       p: {:end, entry.end_step},
       e: atomize_elixir_env(entry, env_str),
       r: %{},
       s: step_str
     }}
  end

  defp instantiate_target(entry, name, {:at, id}, step_str, env_str, :elixir) do
    {proto_node, rec_env} = Map.fetch!(entry.id_to_elixir, id)

    {:ok,
     %{
       k: name,
       p: proto_node,
       e: atomize_elixir_env(entry, env_str),
       r: rec_env,
       s: step_str
     }}
  end

  # Emitted Elixir session states store parameter and binder keys in `st.e` as atoms.
  defp atomize_elixir_env(entry, env_str) do
    Map.new(env_str, fn {k, v} -> {Map.fetch!(entry.known_binders, k), v} end)
  end

  # ---------------------------------------------------------------------------
  # Small helpers
  # ---------------------------------------------------------------------------

  defp fetch_session(%__MODULE__{sessions: sessions, refused: refused}, name) do
    case Map.fetch(sessions, name) do
      {:ok, entry} ->
        {:ok, entry}

      :error ->
        case Map.fetch(refused, name) do
          {:ok, reason} -> {:error, reason}
          :error -> {:error, {:unknown_session, name}}
        end
    end
  end

  defp validate_nat_args(name, params, args) do
    if length(params) != length(args) do
      {:error, "session #{name}: init requires #{length(params)} nat arguments"}
    else
      args
      |> Enum.with_index(1)
      |> Enum.reduce_while(:ok, fn {arg, idx}, :ok ->
        if is_integer(arg) and arg >= 0 do
          {:cont, :ok}
        else
          {:halt, {:error, "session #{name}: argument #{idx} is not a nat"}}
        end
      end)
    end
  end

  defp ctor_maps(decls) do
    all_ctors =
      for {_dname, %{ctors: ctors}} <- decls,
          ctor_name <- Map.keys(ctors),
          uniq: true,
          do: ctor_name

    wire_atoms = Map.new(all_ctors, &{&1, String.to_atom(&1)})

    safe_pairs =
      for ctor_name <- all_ctors,
          safe = Muro.Emit.elixir_atom_name(ctor_name),
          safe != ctor_name,
          do: {safe, ctor_name}

    {Map.new(safe_pairs), Map.new(safe_pairs, fn {s, c} -> {c, s} end), wire_atoms}
  end
end
