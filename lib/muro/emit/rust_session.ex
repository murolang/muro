defmodule Muro.Emit.Rust.Session do
  @moduledoc """
  Session machines for the Rust backend.

  The states are the ones `Muro.Emit.Fsm.image/3` lowers, the same image
  the C, Go, and JavaScript steppers read. Each resting position of an
  end is its own Rust type. A step consumes the state and returns the
  next one, so a state that was already stepped cannot be stepped again.
  A step the protocol may refuse returns `Result`; the refusal hands the
  unchanged state back. A step that cannot be refused returns the next
  state itself.

  The machines live in `pub mod muro__sessions`. A payload is a Rust
  value: `Nat` is `u64`, `Bit` is `Bit`, a pair is a tuple, a record is a
  struct, a vector is `Vec`, and a data type is an enum. A state holds only
  the nat environment, so every state is `Send`, `Sync`, and `'static`.
  The module has no `unsafe` and no `Rc`.

  A session the machine cannot represent is omitted with a comment that
  names the reason. The runs of the book are emitted either way.
  """

  alias Muro.Emit.Name
  alias Muro.Emit.Rust

  @rust_keywords ~w(
    as async await break const continue crate dyn else enum extern false
    fn for if impl in let loop match mod move mut pub ref return self Self
    static struct super trait true type unsafe use where while abstract
    become box do final macro override priv typeof unsized virtual yield try
    gen union
  )

  @primitives ~w(bool char str i8 i16 i32 i64 i128 isize u8 u16 u32 u64 u128 usize f16 f32 f64 f128)

  # Prelude names the module writes unqualified. Every other standard
  # item is written with its full path, so a payload type may be named
  # `Box`, `Sized`, or `Vec`.
  @prelude ~w(Ok Err)

  # Names the module itself spells.
  @own ~w(Bit Pick Refused Refusal Env)

  @reserved MapSet.new(
              @rust_keywords ++
                @primitives ++ @prelude ++ @own ++ Enum.map(0..31, &"P#{&1}")
            )

  @must_state "a session state is a step the protocol still owes"
  @must_end "a finished session is closed with finish()"

  @doc """
  The `muro__sessions` module for `book`, or `""` when the book has no
  session. `stem` names the book in step labels.
  """
  def render(book, stem) when is_list(book) and is_binary(stem) do
    declared =
      for %{kind: :session} = entry <- book, is_binary(Map.get(entry, :name)), do: entry.name

    if declared == [] do
      ""
    else
      {:ok, image} = Muro.Emit.JS.Session.prepare(book, stem <> ".muro", [])
      build(declared, image, stem)
    end
  end

  defp build(declared, nil, _stem) do
    declared
    |> Enum.uniq()
    |> Enum.map_join("\n", &omit_line(&1, "the state machine cannot represent it"))
  end

  defp build(declared, image, stem) do
    ctx = %{
      sessions: Map.new(image.sessions, &{&1.name, {&1.params, &1.proto}}),
      duals: image.duals,
      decls: image.decls
    }

    kept_names = MapSet.new(image.sessions, & &1.name)

    pruned =
      declared
      |> Enum.uniq()
      |> Enum.reject(&MapSet.member?(kept_names, &1))
      |> Enum.map(&{&1, "the state machine cannot represent it"})

    reg0 = %{data: [], records: [], vars: MapSet.new()}

    {machines, omitted, reg} =
      Enum.reduce(image.sessions, {[], [], reg0}, fn sess, {ms, om, reg} ->
        with {:ok, m} <- compile(sess, ctx),
             {:ok, reg} <- register(m, ctx, reg) do
          {ms ++ [m], om, reg}
        else
          {:error, why} -> {ms, om ++ [{sess.name, why}], reg}
        end
      end)

    omitted = pruned ++ omitted
    comments = Enum.map_join(omitted, "\n", fn {n, why} -> omit_line(n, why) end)

    if machines == [] do
      comments
    else
      body = module(machines, reg, ctx, stem)
      if comments == "", do: body, else: comments <> "\n\n" <> body
    end
  end

  defp omit_line(name, why) do
    "// session #{one_line(name)} is not emitted: #{one_line(why)}"
  end

  defp one_line(s), do: s |> to_string() |> String.replace(~r/\s+/, " ") |> String.trim()

  # ---------------------------------------------------------------------
  # Lowering. One state per action step, reached by `rec`, a named
  # continuation, or the session's own name. A jump carries the
  # parameters it rebinds and the indices it binds them to.
  # ---------------------------------------------------------------------

  @action ~w(send recv dsend drecv esend erecv isend irecv choose branch)a

  defp compile(sess, ctx) do
    acc = %{
      next: 0,
      states: %{},
      by_step: %{},
      recs: %{},
      counts: %{},
      error: nil,
      ctx: ctx
    }

    {start, acc} = land(sess.proto, acc, [], [])

    cond do
      acc.error != nil ->
        {:error, acc.error}

      match?({:error, _}, start) ->
        start

      true ->
        states = acc.states |> Map.values() |> Enum.sort_by(& &1.id)

        {:ok,
         %{
           name: sess.name,
           params: Enum.map(sess.params, &to_string/1),
           start: normalize(start),
           states: states
         }}
    end
  end

  defp normalize({:at, id, []}), do: {:at, id, []}
  defp normalize({:done, _}), do: {:done, []}
  defp normalize(_), do: {:stuck, []}

  defp fail(acc, msg), do: {{:error, msg}, %{acc | error: acc.error || msg}}

  defp land({:rec, name, body}, acc, seen, jumps) do
    if {:rec, name} in seen do
      {{:stuck, jumps}, acc}
    else
      acc =
        if will_alloc?(body),
          do: %{acc | recs: Map.put(acc.recs, name, {:pending, acc.next})},
          else: acc

      land(body, acc, [{:rec, name} | seen], jumps)
    end
  end

  defp land({:svar, name}, acc, seen, jumps) do
    if {:svar, name} in seen do
      {{:stuck, jumps}, acc}
    else
      case Map.get(acc.recs, name) do
        {_, id} -> {{:at, id, jumps}, acc}
        _ -> {{:stuck, jumps}, acc}
      end
    end
  end

  defp land({:sjump, target, args} = node, acc, seen, jumps) do
    found =
      case target do
        {:dual, name} -> Map.fetch(acc.ctx.duals, to_string(name))
        name when is_binary(name) or is_atom(name) -> Map.fetch(acc.ctx.sessions, to_string(name))
        _ -> :error
      end

    cond do
      node in seen ->
        {{:stuck, jumps}, acc}

      found == :error ->
        fail(acc, "rust: unsupported protocol")

      true ->
        {:ok, {params, proto}} = found
        params = Enum.map(params, &to_string/1)
        saved = acc.recs
        {dest, acc} = land(proto, %{acc | recs: %{}}, [node | seen], jumps ++ [{params, args}])
        {dest, %{acc | recs: saved}}
    end
  end

  defp land({:end, _}, acc, _seen, jumps), do: {{:done, jumps}, acc}

  defp land({:case, scrut, arms}, acc, _seen, jumps) do
    case scrut do
      {:name, n} when is_binary(n) or is_atom(n) ->
        {compiled, acc} =
          Enum.reduce(arms, {[], acc}, fn {tag, proto}, {got, acc} ->
            {dest, acc} = land(proto, acc, [], [])
            {got ++ [{to_string(tag), dest}], acc}
          end)

        {{:case, to_string(n), compiled, jumps}, acc}

      _ ->
        fail(acc, "rust: run case")
    end
  end

  defp land({:send, step, ty, cont}, acc, _s, jumps),
    do: payload(:send, step, ty, nil, nil, cont, acc, jumps)

  defp land({:recv, step, ty, cont}, acc, _s, jumps),
    do: payload(:recv, step, ty, nil, nil, cont, acc, jumps)

  defp land({:dsend, step, name, ty, cont}, acc, _s, jumps),
    do: payload(:dsend, step, ty, str(name), nil, cont, acc, jumps)

  defp land({:drecv, step, name, ty, cont}, acc, _s, jumps),
    do: payload(:drecv, step, ty, str(name), nil, cont, acc, jumps)

  defp land({:esend, step, name, bound, cont}, acc, _s, jumps),
    do: payload(:esend, step, :nat, str(name), bound, cont, acc, jumps)

  defp land({:erecv, step, name, bound, cont}, acc, _s, jumps),
    do: payload(:erecv, step, :nat, str(name), bound, cont, acc, jumps)

  defp land({:isend, step, name, l, r}, acc, _s, jumps),
    do: split(:isend, step, str(name), l, r, acc, jumps)

  defp land({:irecv, step, name, l, r}, acc, _s, jumps),
    do: split(:irecv, step, str(name), l, r, acc, jumps)

  defp land({:choose, step, l, r}, acc, _s, jumps),
    do: split(:choose, step, nil, l, r, acc, jumps)

  defp land({:branch, step, l, r}, acc, _s, jumps),
    do: split(:branch, step, nil, l, r, acc, jumps)

  defp land(_other, acc, _s, _jumps), do: fail(acc, "rust: unsupported protocol")

  # A state is keyed by its node, not its step label. A template and its
  # instance share the label, and the instance has its parameters
  # substituted: `stream 0` and `stream n` are two states.
  defp payload(kind, step, ty, binder, bound, cont, acc, jumps) do
    key = {kind, step, ty, binder, bound, cont}

    case acc.by_step[key] do
      id when is_integer(id) ->
        {{:at, id, jumps}, acc}

      nil ->
        {id, label, acc} = alloc(kind, acc)
        acc = %{acc | by_step: Map.put(acc.by_step, key, id)}
        {dest, acc} = land(cont, acc, [], [])

        st = %{
          id: id,
          label: label,
          kind: kind,
          step: step,
          ty: ty,
          binder: binder,
          bound: bound,
          dest: dest,
          left: nil,
          right: nil
        }

        {{:at, id, jumps}, put_in(acc.states[id], st)}
    end
  end

  defp split(kind, step, binder, left, right, acc, jumps) do
    key = {kind, step, binder, left, right}

    case acc.by_step[key] do
      id when is_integer(id) ->
        {{:at, id, jumps}, acc}

      nil ->
        {id, label, acc} = alloc(kind, acc)
        acc = %{acc | by_step: Map.put(acc.by_step, key, id)}
        {ld, acc} = land(left, acc, [], [])
        {rd, acc} = land(right, acc, [], [])
        ty = if kind in [:isend, :irecv], do: :bit, else: :pick

        st = %{
          id: id,
          label: label,
          kind: kind,
          step: step,
          ty: ty,
          binder: binder,
          bound: nil,
          dest: nil,
          left: ld,
          right: rd
        }

        {{:at, id, jumps}, put_in(acc.states[id], st)}
    end
  end

  defp alloc(kind, acc) do
    id = acc.next
    base = label_of(kind)
    n = Map.get(acc.counts, base, 0) + 1

    recs =
      Map.new(acc.recs, fn
        {name, {:pending, ^id}} -> {name, {:state, id}}
        pair -> pair
      end)

    {id, base <> Integer.to_string(n),
     %{acc | next: id + 1, counts: Map.put(acc.counts, base, n), recs: recs}}
  end

  defp label_of(k) when k in [:send, :dsend, :esend], do: "Send"
  defp label_of(k) when k in [:recv, :drecv, :erecv], do: "Recv"
  defp label_of(:isend), do: "SendBit"
  defp label_of(:irecv), do: "RecvBit"
  defp label_of(:choose), do: "Choose"
  defp label_of(:branch), do: "Branch"

  defp will_alloc?({:rec, _, body}), do: will_alloc?(body)

  defp will_alloc?(node) when is_tuple(node) and tuple_size(node) >= 1,
    do: elem(node, 0) in @action

  defp will_alloc?(_), do: false

  defp str(nil), do: nil
  defp str(name), do: to_string(name)

  # ---------------------------------------------------------------------
  # Payload types. A data type, a record, and every nat name the indices
  # read are registered once for the module. A session whose payload the
  # module cannot name is omitted, and the registry is left as it was.
  # ---------------------------------------------------------------------

  defp register(m, ctx, reg) do
    vars =
      Enum.reduce(m.states, MapSet.new(m.params), fn st, vars ->
        vars
        |> add_binder(st)
        |> add_ix_vars(st.bound)
        |> add_ty_vars(st.ty)
        |> add_dest_vars(st.dest)
        |> add_dest_vars(st.left)
        |> add_dest_vars(st.right)
      end)
      |> add_dest_vars(m.start)

    tys =
      m.states
      |> Enum.filter(&(&1.kind in [:send, :recv, :dsend, :drecv]))
      |> Enum.map(& &1.ty)

    with {:ok, reg} <- reduce_ok(tys, reg, &walk_ty(&1, ctx, &2)),
         :ok <- check_cases(m, ctx) do
      {:ok, %{reg | vars: MapSet.union(reg.vars, vars)}}
    end
  end

  defp add_binder(vars, %{binder: b, ty: ty, kind: k})
       when is_binary(b) and k in [:dsend, :drecv, :esend, :erecv] do
    if nat_ty?(ty), do: MapSet.put(vars, b), else: vars
  end

  defp add_binder(vars, _), do: vars

  defp nat_ty?(:nat), do: true
  defp nat_ty?({:bnat, _}), do: true
  defp nat_ty?(_), do: false

  defp add_ix_vars(vars, {:var, n}), do: MapSet.put(vars, to_string(n))
  defp add_ix_vars(vars, {:suc, i}), do: add_ix_vars(vars, i)
  defp add_ix_vars(vars, _), do: vars

  defp add_ty_vars(vars, {:vec, e, ix}), do: vars |> add_ix_vars(ix) |> add_ty_vars(e)
  defp add_ty_vars(vars, {:pair, a, b}), do: vars |> add_ty_vars(a) |> add_ty_vars(b)

  defp add_ty_vars(vars, {:rec, fs}) when is_list(fs),
    do: Enum.reduce(fs, vars, fn {_, t}, v -> add_ty_vars(v, t) end)

  defp add_ty_vars(vars, {:dat, _, args}) when is_list(args),
    do: Enum.reduce(args, vars, &add_ty_vars(&2, &1))

  defp add_ty_vars(vars, _), do: vars

  defp add_dest_vars(vars, {tag, _id, jumps}) when tag in [:at, :done, :stuck],
    do: add_jump_vars(vars, jumps)

  defp add_dest_vars(vars, {:case, _s, arms, jumps}) do
    vars = add_jump_vars(vars, jumps)
    Enum.reduce(arms, vars, fn {_, d}, v -> add_dest_vars(v, d) end)
  end

  defp add_dest_vars(vars, {tag, jumps}) when tag in [:done, :stuck],
    do: add_jump_vars(vars, jumps)

  defp add_dest_vars(vars, _), do: vars

  defp add_jump_vars(vars, jumps) do
    Enum.reduce(jumps, vars, fn {params, args}, vars ->
      vars = Enum.reduce(params, vars, &MapSet.put(&2, &1))
      Enum.reduce(List.wrap(args), vars, fn arg, v -> add_ix_vars(v, arg) end)
    end)
  end

  defp reduce_ok(list, acc, fun) do
    Enum.reduce_while(list, {:ok, acc}, fn x, {:ok, acc} ->
      case fun.(x, acc) do
        {:ok, acc} -> {:cont, {:ok, acc}}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp walk_ty(:nat, _ctx, reg), do: {:ok, reg}
  defp walk_ty(:bit, _ctx, reg), do: {:ok, reg}
  defp walk_ty(:unit, _ctx, reg), do: {:ok, reg}
  defp walk_ty({:bnat, n}, _ctx, reg) when is_integer(n) and n >= 0, do: {:ok, reg}

  defp walk_ty({:pair, a, b}, ctx, reg) do
    with {:ok, reg} <- walk_ty(a, ctx, reg), do: walk_ty(b, ctx, reg)
  end

  defp walk_ty({:vec, e, ix}, ctx, reg) do
    if ix_ok?(ix), do: walk_ty(e, ctx, reg), else: {:error, "rust: unsupported index"}
  end

  defp walk_ty({:rec, fields} = ty, ctx, reg) when is_list(fields) do
    key = rec_key(ty)

    cond do
      Enum.any?(fields, fn {_, t} -> open_ty?(t) end) ->
        {:error, "rust: unsupported payload"}

      key in reg.records ->
        {:ok, reg}

      true ->
        reg = %{reg | records: reg.records ++ [key]}
        reduce_ok(fields, reg, fn {_, t}, reg -> walk_ty(t, ctx, reg) end)
    end
  end

  defp walk_ty({:dat, name, args}, ctx, reg) when is_binary(name) and is_list(args) do
    case Map.fetch(ctx.decls, name) do
      {:ok, %{np: np}} when np == length(args) ->
        with {:ok, reg} <- walk_decl(name, ctx, reg) do
          reduce_ok(args, reg, &walk_ty(&1, ctx, &2))
        end

      _ ->
        {:error, "rust: unsupported payload"}
    end
  end

  defp walk_ty(_other, _ctx, _reg), do: {:error, "rust: unsupported payload"}

  defp walk_decl(name, ctx, reg) do
    if name in reg.data do
      {:ok, reg}
    else
      decl = Map.fetch!(ctx.decls, name)
      reg = %{reg | data: reg.data ++ [name]}

      fields = Enum.flat_map(decl.order, &Map.fetch!(decl.ctors, &1))
      reduce_ok(fields, reg, &walk_field(&1, ctx, &2))
    end
  end

  defp walk_field({:par, i}, _ctx, reg) when is_integer(i), do: {:ok, reg}

  defp walk_field({:self, ts}, ctx, reg) when is_list(ts),
    do: reduce_ok(ts, reg, &walk_field(&1, ctx, &2))

  defp walk_field({:dat, name, ts}, ctx, reg) when is_binary(name) and is_list(ts) do
    case Map.fetch(ctx.decls, name) do
      {:ok, %{np: np}} when np == length(ts) ->
        with {:ok, reg} <- walk_decl(name, ctx, reg) do
          reduce_ok(ts, reg, &walk_field(&1, ctx, &2))
        end

      _ ->
        {:error, "rust: unsupported payload"}
    end
  end

  defp walk_field({:pair, a, b}, ctx, reg) do
    with {:ok, reg} <- walk_field(a, ctx, reg), do: walk_field(b, ctx, reg)
  end

  defp walk_field({:vec, e, ix}, ctx, reg) do
    if ix_ok?(ix), do: walk_field(e, ctx, reg), else: {:error, "rust: unsupported index"}
  end

  defp walk_field(ty, ctx, reg), do: walk_ty(ty, ctx, reg)

  defp open_ty?({:par, _}), do: true
  defp open_ty?({:self, _}), do: true
  defp open_ty?({:pair, a, b}), do: open_ty?(a) or open_ty?(b)
  defp open_ty?({:vec, e, _}), do: open_ty?(e)
  defp open_ty?({:rec, fs}) when is_list(fs), do: Enum.any?(fs, fn {_, t} -> open_ty?(t) end)
  defp open_ty?({:dat, _, ts}) when is_list(ts), do: Enum.any?(ts, &open_ty?/1)
  defp open_ty?(_), do: false

  defp ix_ok?({:lit, n}) when is_integer(n) and n >= 0, do: true
  defp ix_ok?({:var, n}) when is_binary(n) or is_atom(n), do: true
  defp ix_ok?({:suc, i}), do: ix_ok?(i)
  defp ix_ok?(_), do: false

  defp rec_key({:rec, fields}), do: {:rec, Enum.sort_by(fields, fn {n, _} -> to_string(n) end)}

  # Every `case` reads the value just exchanged, a bit, a nat, or a
  # constructor of its data type. Every index is a literal, a name, or a
  # successor.
  defp check_cases(m, ctx) do
    Enum.reduce_while(m.states, :ok, fn st, :ok ->
      result =
        with :ok <- bound_ok(st.bound),
             :ok <- dest_ok(st.dest, st, ctx),
             :ok <- side_ok(st.left, st, "b0"),
             :ok <- side_ok(st.right, st, "b1") do
          :ok
        end

      if result == :ok, do: {:cont, :ok}, else: {:halt, result}
    end)
  end

  defp bound_ok(nil), do: :ok
  defp bound_ok(ix), do: if(ix_ok?(ix), do: :ok, else: {:error, "rust: unsupported index"})

  defp dest_ok(nil, _st, _ctx), do: :ok

  defp dest_ok({:case, scrut, arms, jumps}, st, ctx) do
    cond do
      scrut != st.binder ->
        {:error, "rust: unsupported case"}

      not jumps_ok?(jumps) ->
        {:error, "rust: unsupported index"}

      Enum.any?(arms, fn {_, d} -> match?({:case, _, _, _}, d) end) ->
        {:error, "rust: unsupported case"}

      Enum.any?(arms, fn {_, d} -> not jumps_ok?(jumps_of(d)) end) ->
        {:error, "rust: unsupported index"}

      case_kind(st.ty, ctx) == :other ->
        {:error, "rust: unsupported case"}

      not Enum.all?(arms, fn {tag, _} -> tag_ok?(tag, st.ty, ctx) end) ->
        {:error, "rust: unsupported case"}

      true ->
        :ok
    end
  end

  defp dest_ok(dest, _st, _ctx),
    do: if(jumps_ok?(jumps_of(dest)), do: :ok, else: {:error, "rust: unsupported index"})

  defp side_ok(nil, _st, _tag), do: :ok

  defp side_ok({:case, _, _, _} = d, st, tag) do
    case resolve_side(d, st, tag) do
      {:ok, dest} ->
        if jumps_ok?(jumps_of(dest)), do: :ok, else: {:error, "rust: unsupported index"}

      :error ->
        {:error, "rust: unsupported case"}
    end
  end

  defp side_ok(dest, _st, _tag),
    do: if(jumps_ok?(jumps_of(dest)), do: :ok, else: {:error, "rust: unsupported index"})

  # After a bit is exchanged, a `case` on that bit is already decided.
  defp resolve_side({:case, scrut, arms, jumps}, %{binder: b}, tag)
       when is_binary(b) and scrut == b do
    case List.keyfind(arms, tag, 0) do
      {_, {kind, id, more}} when kind == :at -> {:ok, {:at, id, jumps ++ more}}
      {_, {kind, more}} when kind in [:done, :stuck] -> {:ok, {kind, jumps ++ more}}
      _ -> :error
    end
  end

  defp resolve_side({:case, _, _, _}, _st, _tag), do: :error
  defp resolve_side(dest, _st, _tag), do: {:ok, dest}

  defp jumps_of({:at, _, jumps}), do: jumps
  defp jumps_of({tag, jumps}) when tag in [:done, :stuck], do: jumps
  defp jumps_of(_), do: []

  defp jumps_ok?(jumps) do
    Enum.all?(jumps, fn {_params, args} -> Enum.all?(List.wrap(args), &ix_ok?/1) end)
  end

  defp case_kind(:bit, _ctx), do: :bit
  defp case_kind(:nat, _ctx), do: :nat
  defp case_kind({:bnat, _}, _ctx), do: :nat

  defp case_kind({:dat, name, _}, ctx),
    do: if(Map.has_key?(ctx.decls, name), do: :dat, else: :other)

  defp case_kind(_, _ctx), do: :other

  defp tag_ok?(tag, ty, ctx) do
    case case_kind(ty, ctx) do
      :bit -> tag in ["b0", "b1"]
      :nat -> tag =~ ~r/^(0|[1-9][0-9]*)$/
      :dat -> Map.has_key?(Map.fetch!(ctx.decls, elem(ty, 1)).ctors, tag)
      :other -> false
    end
  end

  # ---------------------------------------------------------------------
  # Names. Inside `muro__sessions` the namespace is the module's own: the
  # Rust keywords, the primitives, the prelude names the module spells,
  # and its own helpers are reserved. Data types are claimed first, then
  # records, then each session and its states, in book order.
  # ---------------------------------------------------------------------

  @doc false
  def camel(source) when is_binary(source) do
    parts =
      source
      |> String.split(~r/[^0-9A-Za-z]+/, trim: true)
      |> Enum.map(fn part ->
        {first, rest} = String.split_at(part, 1)
        String.upcase(first) <> rest
      end)

    base = if parts == [], do: "X", else: Enum.join(parts)
    if base =~ ~r/^[0-9]/, do: "N" <> base, else: base
  end

  defp names(machines, reg, ctx) do
    used = @reserved

    {data, used} =
      Enum.map_reduce(reg.data, used, fn name, used ->
        {rn, used} = Name.claim(camel(name), used)
        {{name, rn}, used}
      end)

    {records, used} =
      Enum.map_reduce(reg.records, used, fn {:rec, fields} = key, used ->
        base = "Record" <> Enum.map_join(fields, "", fn {n, _} -> camel(to_string(n)) end)
        {rn, used} = Name.claim(base, used)
        {{key, rn}, used}
      end)

    {sessions, _used} =
      Enum.map_reduce(machines, used, fn m, used ->
        base = camel(m.name)
        {ty, used} = Name.claim(base, used)

        {states, used} =
          Enum.map_reduce(m.states, used, fn st, used ->
            {sn, used} = Name.claim(ty <> st.label, used)
            {{st.id, sn}, used}
          end)

        {done, used} = Name.claim(ty <> "Done", used)
        {stuck, used} = Name.claim(ty <> "Stuck", used)

        {nexts, used} =
          Enum.map_reduce(m.states, used, fn st, used ->
            if branches?(st) do
              {nn, used} = Name.claim(Map.new(states)[st.id] <> "Next", used)
              {{st.id, nn}, used}
            else
              {{st.id, nil}, used}
            end
          end)

        {{m.name,
          %{
            type: ty,
            states: Map.new(states),
            done: done,
            stuck: stuck,
            nexts: Map.new(nexts)
          }}, used}
      end)

    variants =
      Map.new(reg.data, fn name ->
        decl = Map.fetch!(ctx.decls, name)

        {vs, _} =
          Enum.map_reduce(decl.order, MapSet.new(["Self"]), fn c, used ->
            {v, used} = Name.claim(camel(c), used)
            {{c, v}, used}
          end)

        {name, Map.new(vs)}
      end)

    fields =
      reg.vars
      |> Enum.sort()
      |> Map.new(fn v -> {v, Rust.source_id(v)} end)

    %{
      data: Map.new(data),
      records: Map.new(records),
      sessions: Map.new(sessions),
      variants: variants,
      fields: fields
    }
  end

  defp branches?(%{kind: k}) when k in [:isend, :irecv, :choose, :branch], do: true
  defp branches?(%{dest: {:case, _, _, _}}), do: true
  defp branches?(_), do: false

  # ---------------------------------------------------------------------
  # Types.
  # ---------------------------------------------------------------------

  defp used_params(ctx, data) do
    direct =
      Map.new(data, fn name ->
        decl = Map.fetch!(ctx.decls, name)
        fields = Enum.flat_map(decl.order, &Map.fetch!(decl.ctors, &1))
        {name, Enum.reduce(fields, MapSet.new(), &direct_pars/2)}
      end)

    fix_params(ctx, data, direct)
  end

  defp direct_pars({:par, i}, acc), do: MapSet.put(acc, i)
  defp direct_pars({:pair, a, b}, acc), do: direct_pars(b, direct_pars(a, acc))
  defp direct_pars({:vec, e, _}, acc), do: direct_pars(e, acc)

  defp direct_pars({:rec, fs}, acc) when is_list(fs),
    do: Enum.reduce(fs, acc, fn {_, t}, a -> direct_pars(t, a) end)

  defp direct_pars(_, acc), do: acc

  defp fix_params(ctx, data, used) do
    next =
      Map.new(data, fn name ->
        decl = Map.fetch!(ctx.decls, name)
        fields = Enum.flat_map(decl.order, &Map.fetch!(decl.ctors, &1))
        {name, Enum.reduce(fields, Map.fetch!(used, name), &through(&1, name, used, &2))}
      end)

    if next == used, do: used, else: fix_params(ctx, data, next)
  end

  defp through({:self, ts}, name, used, acc),
    do: through_args(ts, Map.fetch!(used, name), name, used, acc)

  defp through({:dat, other, ts}, name, used, acc),
    do: through_args(ts, Map.get(used, other, MapSet.new()), name, used, acc)

  defp through({:pair, a, b}, name, used, acc),
    do: through(b, name, used, through(a, name, used, acc))

  defp through({:vec, e, _}, name, used, acc), do: through(e, name, used, acc)

  defp through({:rec, fs}, name, used, acc) when is_list(fs),
    do: Enum.reduce(fs, acc, fn {_, t}, a -> through(t, name, used, a) end)

  defp through(_, _name, _used, acc), do: acc

  defp through_args(ts, live, name, used, acc) do
    ts
    |> Enum.with_index()
    |> Enum.reduce(acc, fn {t, j}, acc ->
      if MapSet.member?(live, j) do
        acc |> then(&direct_pars(t, &1)) |> then(&through(t, name, used, &1))
      else
        acc
      end
    end)
  end

  defp reach(ctx, data) do
    edges =
      Map.new(data, fn name ->
        decl = Map.fetch!(ctx.decls, name)
        fields = Enum.flat_map(decl.order, &Map.fetch!(decl.ctors, &1))
        {name, Enum.reduce(fields, MapSet.new(), &(refs(&1, name) |> MapSet.union(&2)))}
      end)

    Map.new(data, fn name -> {name, closure(edges, [name], MapSet.new())} end)
  end

  defp refs({:self, ts}, name),
    do: Enum.reduce(ts, MapSet.new([name]), &MapSet.union(refs(&1, name), &2))

  defp refs({:dat, other, ts}, name),
    do: Enum.reduce(ts, MapSet.new([other]), &MapSet.union(refs(&1, name), &2))

  defp refs({:pair, a, b}, name), do: MapSet.union(refs(a, name), refs(b, name))
  defp refs({:vec, e, _}, name), do: refs(e, name)

  defp refs({:rec, fs}, name) when is_list(fs),
    do: Enum.reduce(fs, MapSet.new(), fn {_, t}, a -> MapSet.union(refs(t, name), a) end)

  defp refs(_, _), do: MapSet.new()

  defp closure(_edges, [], seen), do: seen

  defp closure(edges, [x | rest], seen) do
    nexts = edges |> Map.get(x, MapSet.new()) |> Enum.reject(&MapSet.member?(seen, &1))
    closure(edges, rest ++ nexts, MapSet.union(seen, MapSet.new(nexts)))
  end

  # The Rust type of a closed payload type.
  defp rty(:nat, _t), do: "u64"
  defp rty({:bnat, _}, _t), do: "u64"
  defp rty(:bit, _t), do: "Bit"
  defp rty(:unit, _t), do: "()"
  defp rty({:pair, a, b}, t), do: "(#{rty(a, t)}, #{rty(b, t)})"
  defp rty({:vec, e, _}, t), do: "::std::vec::Vec<#{rty(e, t)}>"
  defp rty({:rec, _} = ty, t), do: Map.fetch!(t.names.records, rec_key(ty))
  defp rty({:dat, name, args}, t), do: dat_ty(name, Enum.map(args, &rty(&1, t)), t)

  defp dat_ty(name, args, t) do
    live = Map.fetch!(t.params, name)

    kept =
      args
      |> Enum.with_index()
      |> Enum.filter(fn {_, i} -> MapSet.member?(live, i) end)
      |> Enum.map(&elem(&1, 0))

    base = Map.fetch!(t.names.data, name)
    if kept == [], do: base, else: "#{base}<#{Enum.join(kept, ", ")}>"
  end

  # The Rust type of a constructor field of `owner`.
  defp fty({:par, i}, _owner, _t), do: "P#{i}"
  defp fty({:self, ts}, owner, t), do: arc(dat_ty(owner, Enum.map(ts, &fty(&1, owner, t)), t))

  defp fty({:dat, name, ts}, owner, t) do
    ty = dat_ty(name, Enum.map(ts, &fty(&1, owner, t)), t)
    if boxed?(name, owner, t), do: arc(ty), else: ty
  end

  defp fty({:pair, a, b}, owner, t), do: "(#{fty(a, owner, t)}, #{fty(b, owner, t)})"
  defp fty({:vec, e, _}, owner, t), do: "::std::vec::Vec<#{fty(e, owner, t)}>"
  defp fty(ty, _owner, t), do: rty(ty, t)

  defp arc(ty), do: "::std::sync::Arc<#{ty}>"

  defp boxed?(name, owner, t), do: MapSet.member?(Map.fetch!(t.reach, name), owner)

  defp field_boxed?({:self, _}, _owner, _t), do: true
  defp field_boxed?({:dat, name, _}, owner, t), do: boxed?(name, owner, t)
  defp field_boxed?(_, _owner, _t), do: false

  defp inst({:par, i}, _name, args), do: Enum.at(args, i)
  defp inst({:self, ts}, name, args), do: {:dat, name, Enum.map(ts, &inst(&1, name, args))}
  defp inst({:dat, n, ts}, name, args), do: {:dat, n, Enum.map(ts, &inst(&1, name, args))}
  defp inst({:pair, a, b}, name, args), do: {:pair, inst(a, name, args), inst(b, name, args)}

  defp inst({:rec, fields}, name, args),
    do: {:rec, Enum.map(fields, fn {f, ty} -> {f, inst(ty, name, args)} end)}

  defp inst({:vec, e, ix}, name, args), do: {:vec, inst(e, name, args), ix}
  defp inst(ty, _name, _args), do: ty

  # ---------------------------------------------------------------------
  # Payload checks. The type carries the shape. A bounded nat and a
  # vector length are checked at run time, against the nat environment.
  # ---------------------------------------------------------------------

  defp needs_check?(ty, t), do: needs_check?(ty, t, MapSet.new())

  defp needs_check?({:bnat, _}, _t, _seen), do: true
  defp needs_check?({:vec, _, _}, _t, _seen), do: true

  defp needs_check?({:pair, a, b}, t, seen),
    do: needs_check?(a, t, seen) or needs_check?(b, t, seen)

  defp needs_check?({:rec, fs}, t, seen) when is_list(fs),
    do: Enum.any?(fs, fn {_, ty} -> needs_check?(ty, t, seen) end)

  defp needs_check?({:dat, name, args} = ty, t, seen) do
    if MapSet.member?(seen, ty) do
      false
    else
      seen = MapSet.put(seen, ty)
      decl = Map.fetch!(t.ctx.decls, name)

      decl.order
      |> Enum.flat_map(&Map.fetch!(decl.ctors, &1))
      |> Enum.any?(&needs_check?(inst(&1, name, args), t, seen))
    end
  end

  defp needs_check?(_, _t, _seen), do: false

  # `v` is an expression of type `&T`. `envref` is an expression of type
  # `&Env`. Returns `{expr | nil, checks}`; nil is "always".
  defp check_expr(ty, v, envref, t, checks, depth) do
    if needs_check?(ty, t) do
      check_expr1(ty, v, envref, t, checks, depth)
    else
      {nil, checks}
    end
  end

  defp check_expr1({:bnat, n}, v, _envref, _t, checks, _depth), do: {"*#{v} <= #{n}u64", checks}

  defp check_expr1({:pair, a, b}, v, envref, t, checks, depth) do
    {ea, checks} = check_expr(a, "&(#{v}).0", envref, t, checks, depth)
    {eb, checks} = check_expr(b, "&(#{v}).1", envref, t, checks, depth)
    {conj([ea, eb]), checks}
  end

  defp check_expr1({:rec, _} = ty, v, envref, t, checks, depth) do
    {:rec, sorted} = rec_key(ty)

    {parts, checks} =
      Enum.map_reduce(sorted, checks, fn {f, fty}, checks ->
        check_expr(fty, "&(#{v}).#{Rust.source_id(to_string(f))}", envref, t, checks, depth)
      end)

    {conj(parts), checks}
  end

  defp check_expr1({:vec, e, ix}, v, envref, t, checks, depth) do
    x = "x#{depth}"
    {ee, checks} = check_expr(e, x, envref, t, checks, depth + 1)
    len = "<u64 as ::core::convert::TryFrom<usize>>::try_from((#{v}).len()).ok()"
    head = "#{ix_opt(ix, envref)} == #{len}"
    all = if ee, do: " && (#{v}).iter().all(|#{x}| #{ee})", else: ""
    {"(#{head}#{all})", checks}
  end

  defp check_expr1({:dat, _, _} = ty, v, envref, t, checks, _depth) do
    {fname, checks} = check_fn(ty, t, checks)
    {"#{fname}(#{v}, #{envref})", checks}
  end

  defp conj(parts) do
    case Enum.reject(parts, &is_nil/1) do
      [] -> nil
      [one] -> one
      many -> Enum.map_join(many, " && ", &"(#{&1})")
    end
  end

  # One check function per closed data type that needs one. A recursive
  # type calls its own function.
  defp check_fn(ty, t, checks) do
    case List.keyfind(checks.order, ty, 0) do
      {_, fname} ->
        {fname, checks}

      nil ->
        fname = Name.gen("check", length(checks.order))
        checks = %{checks | order: checks.order ++ [{ty, fname}]}
        {body, checks} = check_body(ty, t, checks)
        src = "fn #{fname}(v: &#{rty(ty, t)}, env: &Env) -> bool {\n#{body}}\n"
        {fname, %{checks | src: Map.put(checks.src, fname, src)}}
    end
  end

  defp check_body({:dat, name, args}, t, checks) do
    decl = Map.fetch!(t.ctx.decls, name)
    tyname = Map.fetch!(t.names.data, name)
    variants = Map.fetch!(t.names.variants, name)

    {arms, checks} =
      Enum.map_reduce(decl.order, checks, fn c, checks ->
        fields = Map.fetch!(decl.ctors, c)

        {parts, checks} =
          fields
          |> Enum.with_index()
          |> Enum.map_reduce(checks, fn {f, i}, checks ->
            v = if field_boxed?(f, name, t), do: "&**f#{i}", else: "f#{i}"
            {e, checks} = check_expr(inst(f, name, args), v, "env", t, checks, 0)
            {{i, e}, checks}
          end)

        pat =
          case fields do
            [] ->
              "#{tyname}::#{Map.fetch!(variants, c)}"

            _ ->
              binds = Enum.map_join(parts, ", ", fn {i, e} -> if e, do: "f#{i}", else: "_" end)
              "#{tyname}::#{Map.fetch!(variants, c)}(#{binds})"
          end

        cond = conj(Enum.map(parts, &elem(&1, 1))) || "true"
        {"        #{pat} => #{cond},\n", checks}
      end)

    {"    match v {\n#{Enum.join(arms)}    }\n", checks}
  end

  # An index as `Option<u64>` read from the nat environment.
  defp ix_opt({:lit, n}, _envref), do: "::core::option::Option::Some(#{n}u64)"
  defp ix_opt({:var, n}, "env"), do: "env.#{Rust.source_id(to_string(n))}"
  defp ix_opt({:var, n}, envref), do: "(#{envref}).#{Rust.source_id(to_string(n))}"
  defp ix_opt({:suc, i}, envref), do: "#{ix_opt(i, envref)}.and_then(|k| k.checked_add(1))"

  # ---------------------------------------------------------------------
  # The module.
  # ---------------------------------------------------------------------

  defp module(machines, reg, ctx, stem) do
    names = names(machines, reg, ctx)

    t = %{
      ctx: ctx,
      names: names,
      params: used_params(ctx, reg.data),
      reach: reach(ctx, reg.data)
    }

    checks0 = %{order: [], src: %{}}

    {sessions, checks} =
      Enum.map_reduce(machines, checks0, fn m, checks -> session_src(m, t, checks) end)

    check_src = Enum.map_join(checks.order, "\n", fn {_, f} -> Map.fetch!(checks.src, f) end)

    parts =
      [
        runtime(),
        env_src(names),
        data_src(reg, t),
        record_src(reg, t),
        check_src
      ] ++ sessions

    inner =
      parts
      |> Enum.reject(&(&1 == ""))
      |> Enum.join("\n")
      |> indent()

    """
    /// Session machines of `#{one_line(stem)}`. Each resting position of an end is its own
    /// type. A step consumes the state and returns the next one, or hands the state
    /// back in `Refused` when the protocol does not allow the payload. Every state is
    /// `Send`, `Sync`, and `'static`. The host keeps the transport.
    pub mod #{Name.gen("sessions")} {
    #{inner}}
    """
    |> String.trim_trailing()
  end

  defp indent(text) do
    text
    |> String.split("\n")
    |> Enum.map_join("\n", fn
      "" -> ""
      line -> "    " <> line
    end)
    |> Kernel.<>("\n")
  end

  defp runtime do
    ~S"""
    /// A bit payload: `b0` or `b1`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
    pub enum Bit {
        B0,
        B1,
    }

    /// The arm of a `choose` or a `branch`: `pick0` or `pick1`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
    pub enum Pick {
        Pick0,
        Pick1,
    }

    /// Why a step was refused.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
    pub enum Refusal {
        /// The payload misses a bound or a length its type states.
        Payload,
        /// The nat misses the evidence bound of this step.
        Bound,
        /// An index of the protocol did not evaluate: a name with no nat, or an overflow.
        Index,
        /// No arm of the protocol's `case` names this value.
        Arm,
    }

    impl ::core::fmt::Display for Refusal {
        fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
            f.write_str(match self {
                Refusal::Payload => "the payload does not fit the step",
                Refusal::Bound => "the nat misses the bound of the step",
                Refusal::Index => "an index of the protocol did not evaluate",
                Refusal::Arm => "no arm of the protocol names the value",
            })
        }
    }

    /// A refused step. The state is unchanged and handed back.
    #[must_use = "a refused step hands the unchanged state back"]
    #[derive(Debug)]
    pub struct Refused<S> {
        state: S,
        reason: Refusal,
    }

    impl<S> Refused<S> {
        /// Why the step was refused.
        pub fn reason(&self) -> Refusal {
            self.reason
        }

        /// The state, unchanged.
        pub fn state(&self) -> &S {
            &self.state
        }

        /// The state, unchanged, to step again.
        pub fn into_state(self) -> S {
            self.state
        }
    }

    impl<S> ::core::fmt::Display for Refused<S> {
        fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
            write!(f, "session step refused: {}", self.reason)
        }
    }

    impl<S: ::core::fmt::Debug> ::std::error::Error for Refused<S> {}
    """
  end

  defp env_src(names) do
    fields =
      names.fields
      |> Enum.sort_by(fn {src, _} -> src end)
      |> Enum.map_join("", fn {_src, rn} ->
        "    #{rn}: ::core::option::Option<u64>,\n"
      end)

    """
    /// The nats a protocol has bound so far: its parameters, and each nat it named.
    #[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
    struct Env {
    #{fields}}
    """
  end

  defp data_src(reg, t) do
    Enum.map_join(reg.data, "\n", fn name ->
      decl = Map.fetch!(t.ctx.decls, name)
      tyname = Map.fetch!(t.names.data, name)
      live = t.params |> Map.fetch!(name) |> Enum.sort()
      generics = if live == [], do: "", else: "<" <> Enum.map_join(live, ", ", &"P#{&1}") <> ">"
      variants = Map.fetch!(t.names.variants, name)

      arms =
        Enum.map_join(decl.order, "", fn c ->
          fields = Map.fetch!(decl.ctors, c)
          v = Map.fetch!(variants, c)
          doc = "    /// `#{one_line(c)}`\n"

          case fields do
            [] -> doc <> "    #{v},\n"
            _ -> doc <> "    #{v}(#{Enum.map_join(fields, ", ", &fty(&1, name, t))}),\n"
          end
        end)

      """
      /// The payload type `#{one_line(name)}`.
      #[derive(Debug, Clone, PartialEq, Eq, Hash)]
      pub enum #{tyname}#{generics} {
      #{arms}}
      """
    end)
  end

  defp record_src(reg, t) do
    Enum.map_join(reg.records, "\n", fn {:rec, fields} = key ->
      tyname = Map.fetch!(t.names.records, key)

      body =
        Enum.map_join(fields, "", fn {f, ty} ->
          "    pub #{Rust.source_id(to_string(f))}: #{rty(ty, t)},\n"
        end)

      label = Enum.map_join(fields, ", ", fn {f, _} -> one_line(f) end)

      """
      /// The record payload `{#{label}}`.
      #[derive(Debug, Clone, PartialEq, Eq, Hash)]
      pub struct #{tyname} {
      #{body}}
      """
    end)
  end

  # ---------------------------------------------------------------------
  # One session.
  # ---------------------------------------------------------------------

  defp session_src(m, t, checks) do
    sn = Map.fetch!(t.names.sessions, m.name)
    t = Map.put(t, :s, sn)
    t = Map.put(t, :by_id, Map.new(m.states, &{&1.id, &1}))

    targets = all_targets(m, t)
    has_done = Enum.any?(targets, &match?({:done, _}, &1))
    has_stuck = Enum.any?(targets, &match?({:stuck, _}, &1))
    t = Map.merge(t, %{has_done: has_done, has_stuck: has_stuck})

    {state_srcs, checks} =
      Enum.map_reduce(m.states, checks, fn st, checks -> state_src(st, t, checks) end)

    enum_src = session_enum(m, t)
    start = start_src(m, t)
    ends = end_src(t)
    assert = assert_src(m, t)

    {Enum.join([enum_src, start] ++ state_srcs ++ [ends, assert], "\n"), checks}
  end

  defp all_targets(m, t) do
    from_states =
      Enum.flat_map(m.states, fn st ->
        cond do
          st.kind in [:isend, :irecv] ->
            Enum.map([{st.left, "b0"}, {st.right, "b1"}], fn {d, tag} ->
              {:ok, d} = resolve_side(d, st, tag)
              d
            end)

          st.kind in [:choose, :branch] ->
            [st.left, st.right]

          true ->
            case st.dest do
              {:case, _, arms, _} -> Enum.map(arms, &elem(&1, 1))
              d -> [d]
            end
        end
      end)

    [m.start | from_states] |> Enum.map(&target_of(&1, t))
  end

  # A destination as the state it lands on. A jump whose arity is not the
  # target's lands on stuck, as in the Go and C images.
  defp target_of({:at, id, jumps}, _t) do
    if Enum.all?(jumps, fn {params, args} -> length(params) == length(List.wrap(args)) end),
      do: {:at, id, jumps},
      else: {:stuck, []}
  end

  defp target_of({:done, _}, _t), do: {:done, []}
  defp target_of(_, _t), do: {:stuck, []}

  defp target_ty({:at, id, _}, t), do: Map.fetch!(t.s.states, id)
  defp target_ty({:done, _}, t), do: t.s.done
  defp target_ty({:stuck, _}, t), do: t.s.stuck

  defp target_fallible?({:at, _id, jumps}),
    do: Enum.any?(jumps, fn {_p, args} -> Enum.any?(List.wrap(args), &ix_fallible?/1) end)

  defp target_fallible?(_), do: false

  defp ix_fallible?({:lit, _}), do: false
  defp ix_fallible?(_), do: true

  # Lines that leave `env` at the target, and the target's value. `env` is
  # the environment after the payload was bound.
  defp target_code({:at, id, jumps}, t) do
    lines = Enum.flat_map(jumps, &jump_lines(&1, t))
    {lines, "#{Map.fetch!(t.s.states, id)} { env }"}
  end

  defp target_code({:done, _}, t), do: {[], "#{t.s.done} { _end: () }"}
  defp target_code({:stuck, _}, t), do: {[], "#{t.s.stuck} { _end: () }"}

  defp jump_lines({params, args}, t) do
    args = List.wrap(args)

    {binds, opts} =
      params
      |> Enum.zip(args)
      |> Enum.with_index()
      |> Enum.map_reduce([], fn {{p, arg}, i}, opts ->
        field = Map.fetch!(t.names.fields, p)

        case arg do
          {:lit, n} ->
            {"#{field}: ::core::option::Option::Some(#{n}u64)", opts}

          _ ->
            {"#{field}: ::core::option::Option::Some(a#{i})", opts ++ [{i, ix_opt(arg, "env")}]}
        end
      end)

    rest = if length(params) == map_size(t.names.fields), do: "", else: "..Env::default()"
    fields = Enum.join(binds ++ if(rest == "", do: [], else: [rest]), ", ")
    record = env_record(fields)

    case opts do
      [] ->
        ["let env = #{record};"]

      _ ->
        scrut = "(" <> Enum.map_join(opts, ", ", fn {_, e} -> e end) <> ",)"

        pat =
          "(" <>
            Enum.map_join(opts, ", ", fn {i, _} -> "::core::option::Option::Some(a#{i})" end) <>
            ",)"

        [
          "let env = match #{scrut} {",
          "    #{pat} => #{record},",
          "    _ => return Err(Refused { state: self, reason: Refusal::Index }),",
          "};"
        ]
    end
  end

  defp env_record(""), do: "Env {}"
  defp env_record("..Env::default()"), do: "Env::default()"
  defp env_record(fields), do: "Env { #{fields} }"

  # A `let env` no later line reads is dropped. Reading stops at a line
  # that rebinds `env` at the same depth without reading it, or at the end
  # of the enclosing block.
  defp prune_env(lines) do
    kept =
      lines
      |> Enum.with_index()
      |> Enum.reject(fn {line, i} ->
        trimmed = String.trim_leading(line)

        String.starts_with?(trimmed, "let env = ") and String.ends_with?(trimmed, ";") and
          not env_read_after?(Enum.drop(lines, i + 1), depth(line))
      end)
      |> Enum.map(&elem(&1, 0))

    if length(kept) == length(lines), do: kept, else: prune_env(kept)
  end

  defp depth(line), do: byte_size(line) - byte_size(String.trim_leading(line))

  defp env_read_after?(rest, d) do
    Enum.reduce_while(rest, false, fn line, _ ->
      trimmed = String.trim_leading(line)
      rebind = String.starts_with?(trimmed, "let env = ")
      rhs = if rebind, do: String.replace_prefix(trimmed, "let env = ", ""), else: trimmed

      cond do
        rhs =~ ~r/\benv\b/ -> {:halt, true}
        depth(line) < d -> {:halt, false}
        rebind and depth(line) == d -> {:halt, false}
        true -> {:cont, false}
      end
    end)
  end

  defp wrap(expr, true), do: "Ok(#{expr})"
  defp wrap(expr, false), do: expr

  defp ret_ty(ty, true), do: "::core::result::Result<#{ty}, Refused<Self>>"
  defp ret_ty(ty, false), do: ty

  defp state_src(st, t, checks) do
    ty = Map.fetch!(t.s.states, st.id)

    {methods, checks} =
      case st.kind do
        k when k in [:send, :recv, :dsend, :drecv, :esend, :erecv] ->
          payload_methods(st, t, checks)

        :isend ->
          {isend_methods(st, t), checks}

        :irecv ->
          {irecv_methods(st, t), checks}

        :choose ->
          {choose_methods(st, t), checks}

        :branch ->
          {branch_methods(st, t), checks}
      end

    next = next_enum(st, t)

    src = """
    /// `#{one_line(st.step)}`
    #[must_use = "#{@must_state}"]
    #[derive(Debug)]
    pub struct #{ty} {
        env: Env,
    }

    impl #{ty} {
    #{indent(methods |> Enum.map(&String.trim_trailing/1) |> Enum.join("\n\n"))}}
    """

    {if(next == "", do: src, else: src <> "\n" <> next), checks}
  end

  defp lines_src(lines, ind),
    do: Enum.map_join(lines, "", &(String.duplicate("    ", ind) <> &1 <> "\n"))

  defp payload_methods(st, t, checks) do
    word = if st.kind in [:send, :dsend, :esend], do: "send", else: "recv"
    vty = rty(st.ty, t)
    {chk, checks} = check_expr(st.ty, "value", "&env", t, checks, 0)

    bound =
      case st.bound do
        nil -> nil
        {:lit, n} -> {:lit, n}
        ix -> {:opt, ix_opt(ix, "env")}
      end

    bind =
      if is_binary(st.binder) and nat_ty?(st.ty) and Map.has_key?(t.names.fields, st.binder) do
        field = Map.fetch!(t.names.fields, st.binder)
        "let env = Env { #{field}: ::core::option::Option::Some(*value), ..env };"
      end

    {dest_lines, out_ty, fallible_dest} = payload_dest(st, t)
    fallible = chk != nil or bound != nil or fallible_dest

    pre =
      ["let env = self.env;"] ++
        if(chk,
          do: [
            "if !(#{chk}) {",
            "    return Err(Refused { state: self, reason: Refusal::Payload });",
            "}"
          ],
          else: []
        ) ++
        case bound do
          nil ->
            []

          {:lit, n} ->
            [
              "if *value > #{n}u64 {",
              "    return Err(Refused { state: self, reason: Refusal::Bound });",
              "}"
            ]

          {:opt, e} ->
            [
              "match #{e} {",
              "    ::core::option::Option::Some(b) if *value <= b => {}",
              "    _ => return Err(Refused { state: self, reason: Refusal::Bound }),",
              "}"
            ]
        end ++ if(bind, do: [bind], else: [])

    body = lines_src(prune_env(pre ++ dest_lines.(fallible)), 1)

    doc = "/// #{doc_of(st)}\n"

    src =
      doc <>
        "pub fn #{word}(self, value: &#{vty}) -> #{ret_ty(out_ty, fallible)} {\n" <> body <> "}\n"

    {[src], checks}
  end

  defp doc_of(st) do
    case st.kind do
      k when k in [:send, :dsend, :esend] ->
        "Send the payload. The host writes it on its transport."

      _ ->
        "Take the payload the host read from its transport."
    end
  end

  # Returns a function from "is the method fallible" to lines, the result
  # type, and whether the destination itself may refuse.
  defp payload_dest(%{dest: {:case, _scrut, arms, jumps}} = st, t) do
    next = Map.fetch!(t.s.nexts, st.id)
    kind = case_kind(st.ty, t.ctx)
    arms = Enum.map(arms, fn {tag, d} -> {tag, target_of(d, t)} end)
    variants = arm_variants(Enum.map(arms, &elem(&1, 0)))
    covered = covered?(kind, st.ty, arms, t)

    fallible =
      not covered or
        Enum.any?(jumps, fn {_p, args} -> Enum.any?(List.wrap(args), &ix_fallible?/1) end) or
        Enum.any?(arms, fn {_, d} -> target_fallible?(d) end)

    fun = fn fall ->
      jl = Enum.flat_map(jumps, &jump_lines(&1, t))

      scrut =
        case kind do
          :nat -> "*value"
          _ -> "value"
        end

      arm_lines =
        Enum.flat_map(arms, fn {tag, d} ->
          {lines, expr} = target_code(d, t)
          v = Map.fetch!(variants, tag)
          pat = case_pattern(kind, tag, st.ty, t)

          ["    #{pat} => {"] ++
            Enum.map(lines, &("        " <> &1)) ++
            ["        #{wrap("#{next}::#{v}(#{expr})", fall)}", "    }"]
        end)

      tail =
        if covered,
          do: [],
          else: ["    _ => Err(Refused { state: self, reason: Refusal::Arm }),"]

      jl ++ ["match #{scrut} {"] ++ arm_lines ++ tail ++ ["}"]
    end

    {fun, next, fallible}
  end

  defp payload_dest(st, t) do
    d = target_of(st.dest, t)

    fun = fn fall ->
      {lines, expr} = target_code(d, t)
      lines ++ [wrap(expr, fall)]
    end

    {fun, target_ty(d, t), target_fallible?(d)}
  end

  defp covered?(:bit, _ty, arms, _t),
    do: MapSet.new(arms, &elem(&1, 0)) == MapSet.new(["b0", "b1"])

  defp covered?(:nat, _ty, _arms, _t), do: false

  defp covered?(:dat, {:dat, name, _}, arms, t) do
    decl = Map.fetch!(t.ctx.decls, name)
    MapSet.subset?(MapSet.new(decl.order), MapSet.new(arms, &elem(&1, 0)))
  end

  defp case_pattern(:bit, "b0", _ty, _t), do: "Bit::B0"
  defp case_pattern(:bit, "b1", _ty, _t), do: "Bit::B1"
  defp case_pattern(:nat, tag, _ty, _t), do: "#{tag}u64"

  defp case_pattern(:dat, tag, {:dat, name, _}, t) do
    decl = Map.fetch!(t.ctx.decls, name)
    tyname = Map.fetch!(t.names.data, name)
    v = t.names.variants |> Map.fetch!(name) |> Map.fetch!(tag)
    if Map.fetch!(decl.ctors, tag) == [], do: "#{tyname}::#{v}", else: "#{tyname}::#{v}(..)"
  end

  defp arm_variants(tags) do
    {pairs, _} =
      Enum.map_reduce(tags, MapSet.new(["Self"]), fn tag, used ->
        base = if tag =~ ~r/^[0-9]/, do: "N" <> tag, else: camel(tag)
        {v, used} = Name.claim(base, used)
        {{tag, v}, used}
      end)

    Map.new(pairs)
  end

  # Side `tag` of a bit or a pick as a target.
  defp side(st, :left, t) do
    {:ok, d} = resolve_side(st.left, st, "b0")
    target_of(d, t)
  end

  defp side(st, :right, t) do
    {:ok, d} = resolve_side(st.right, st, "b1")
    target_of(d, t)
  end

  defp side_method(name, doc, d, t) do
    fall = target_fallible?(d)
    {lines, expr} = target_code(d, t)
    body = lines_src(prune_env(["let env = self.env;"] ++ lines ++ [wrap(expr, fall)]), 1)

    "/// #{doc}\npub fn #{name}(self) -> #{ret_ty(target_ty(d, t), fall)} {\n" <> body <> "}\n"
  end

  defp delegate_method(name, doc, arg, aty, next, {pat0, m0, v0, d0}, {pat1, m1, v1, d1}) do
    f0 = target_fallible?(d0)
    f1 = target_fallible?(d1)
    fall = f0 or f1

    arm = fn pat, m, v, f ->
      cond do
        f -> "        #{pat} => self.#{m}().map(#{next}::#{v}),\n"
        fall -> "        #{pat} => Ok(#{next}::#{v}(self.#{m}())),\n"
        true -> "        #{pat} => #{next}::#{v}(self.#{m}()),\n"
      end
    end

    "/// #{doc}\npub fn #{name}(self, #{arg}: #{aty}) -> #{ret_ty(next, fall)} {\n" <>
      "    match #{arg} {\n" <>
      arm.(pat0, m0, v0, f0) <> arm.(pat1, m1, v1, f1) <> "    }\n}\n"
  end

  defp inline_split(name, doc, arg, aty, next, {pat0, v0, d0}, {pat1, v1, d1}, t) do
    fall = target_fallible?(d0) or target_fallible?(d1)

    arm = fn pat, v, d ->
      {lines, expr} = target_code(d, t)

      ["    #{pat} => {"] ++
        Enum.map(lines, &("        " <> &1)) ++
        ["        #{wrap("#{next}::#{v}(#{expr})", fall)}", "    }"]
    end

    body =
      lines_src(
        prune_env(
          ["let env = self.env;", "match #{arg} {"] ++
            arm.(pat0, v0, d0) ++ arm.(pat1, v1, d1) ++ ["}"]
        ),
        1
      )

    "/// #{doc}\npub fn #{name}(self, #{arg}: #{aty}) -> #{ret_ty(next, fall)} {\n" <>
      body <> "}\n"
  end

  defp isend_methods(st, t) do
    next = Map.fetch!(t.s.nexts, st.id)
    l = side(st, :left, t)
    r = side(st, :right, t)

    [
      side_method("b0", "Send the bit `b0`.", l, t),
      side_method("b1", "Send the bit `b1`.", r, t),
      delegate_method(
        "send",
        "Send a bit. The host writes it on its transport.",
        "bit",
        "Bit",
        next,
        {"Bit::B0", "b0", "B0", l},
        {"Bit::B1", "b1", "B1", r}
      )
    ]
  end

  defp irecv_methods(st, t) do
    next = Map.fetch!(t.s.nexts, st.id)

    [
      inline_split(
        "recv",
        "Take the bit the host read from its transport.",
        "bit",
        "Bit",
        next,
        {"Bit::B0", "B0", side(st, :left, t)},
        {"Bit::B1", "B1", side(st, :right, t)},
        t
      )
    ]
  end

  defp choose_methods(st, t) do
    next = Map.fetch!(t.s.nexts, st.id)
    l = side(st, :left, t)
    r = side(st, :right, t)

    [
      side_method("pick0", "Choose the first arm.", l, t),
      side_method("pick1", "Choose the second arm.", r, t),
      delegate_method(
        "choose",
        "Choose an arm. The host writes the pick on its transport.",
        "pick",
        "Pick",
        next,
        {"Pick::Pick0", "pick0", "Pick0", l},
        {"Pick::Pick1", "pick1", "Pick1", r}
      )
    ]
  end

  defp branch_methods(st, t) do
    next = Map.fetch!(t.s.nexts, st.id)

    [
      inline_split(
        "branch",
        "Take the arm the peer chose, as the host read it from its transport.",
        "pick",
        "Pick",
        next,
        {"Pick::Pick0", "Pick0", side(st, :left, t)},
        {"Pick::Pick1", "Pick1", side(st, :right, t)},
        t
      )
    ]
  end

  defp next_enum(st, t) do
    case Map.fetch!(t.s.nexts, st.id) do
      nil ->
        ""

      next ->
        rows =
          case st.kind do
            k when k in [:isend, :irecv] ->
              [{"B0", "b0", side(st, :left, t)}, {"B1", "b1", side(st, :right, t)}]

            k when k in [:choose, :branch] ->
              [{"Pick0", "pick0", side(st, :left, t)}, {"Pick1", "pick1", side(st, :right, t)}]

            _ ->
              {:case, _, arms, _} = st.dest
              vs = arm_variants(Enum.map(arms, &elem(&1, 0)))
              Enum.map(arms, fn {tag, d} -> {Map.fetch!(vs, tag), tag, target_of(d, t)} end)
          end

        variants =
          Enum.map_join(rows, "", fn {v, tag, d} ->
            "    /// `#{one_line(tag)}`\n    #{v}(#{target_ty(d, t)}),\n"
          end)

        froms =
          Enum.map_join(rows, "", fn {v, _tag, _d} ->
            "            #{next}::#{v}(s) => ::core::convert::From::from(s),\n"
          end)

        """
        /// Where `#{Map.fetch!(t.s.states, st.id)}` steps to.
        #[must_use = "#{@must_state}"]
        #[derive(Debug)]
        pub enum #{next} {
        #{variants}}

        impl ::core::convert::From<#{next}> for #{t.s.type} {
            fn from(next: #{next}) -> Self {
                match next {
        #{froms}        }
            }
        }
        """
    end
  end

  defp session_enum(m, t) do
    s = t.s

    rows =
      Enum.map(m.states, fn st -> {st.label, Map.fetch!(s.states, st.id), expected(st.kind)} end) ++
        if(t.has_done, do: [{"Done", s.done, "done"}], else: []) ++
        if(t.has_stuck, do: [{"Stuck", s.stuck, "stuck"}], else: [])

    variants = Enum.map_join(rows, "", fn {v, ty, _} -> "    #{v}(#{ty}),\n" end)

    exp =
      Enum.map_join(rows, "", fn {v, _, e} -> "            #{s.type}::#{v}(_) => \"#{e}\",\n" end)

    froms =
      Enum.map_join(rows, "\n", fn {v, ty, _} ->
        """
        impl ::core::convert::From<#{ty}> for #{s.type} {
            fn from(state: #{ty}) -> Self {
                #{s.type}::#{v}(state)
            }
        }
        """
      end)

    done =
      if t.has_done,
        do: "::core::matches!(self, #{s.type}::Done(_))",
        else: "false"

    """
    /// Session `#{one_line(m.name)}`: one end, at any of its resting positions. A host that keeps
    /// the end in a field stores this enum and matches on it to take the next step.
    #[must_use = "#{@must_state}"]
    #[derive(Debug)]
    pub enum #{s.type} {
    #{variants}}

    impl #{s.type} {
        /// The next event: `send`, `recv`, `choose`, `branch`, `done`, or `stuck`.
        pub fn expected(&self) -> &'static str {
            match self {
    #{exp}        }
        }

        /// Whether the session has reached `end`.
        pub fn is_done(&self) -> bool {
            #{done}
        }
    }

    #{String.trim_trailing(froms)}
    """
  end

  defp expected(k) when k in [:send, :dsend, :esend, :isend], do: "send"
  defp expected(k) when k in [:recv, :drecv, :erecv, :irecv], do: "recv"
  defp expected(:choose), do: "choose"
  defp expected(:branch), do: "branch"

  defp start_src(m, t) do
    s = t.s

    {args, binds} =
      Enum.reduce(m.params, {[], []}, fn p, {args, binds} ->
        field = Map.fetch!(t.names.fields, p)
        {args ++ ["#{field}: u64"], binds ++ ["#{field}: ::core::option::Option::Some(#{field})"]}
      end)

    rest = if length(m.params) == map_size(t.names.fields), do: [], else: ["..Env::default()"]
    fields = Enum.join(binds ++ rest, ", ")
    env = env_record(fields)
    d = target_of(m.start, t)
    {lines, expr} = target_code(d, t)
    # A start with a jump is stuck in the image (`normalize/1`).
    ty = target_ty(d, t)
    body = lines_src(prune_env(["let env = #{env};"] ++ lines ++ [expr]), 2)

    """
    impl #{s.type} {
        /// Start this end at its first step.
        pub fn start(#{Enum.join(args, ", ")}) -> #{ty} {
    #{body}    }
    }
    """
  end

  defp end_src(t) do
    s = t.s

    done =
      if t.has_done do
        """
        /// The session reached `end`.
        #[must_use = "#{@must_end}"]
        #[derive(Debug)]
        pub struct #{s.done} {
            _end: (),
        }

        impl #{s.done} {
            /// Close the finished session.
            pub fn finish(self) {}
        }
        """
      else
        ""
      end

    stuck =
      if t.has_stuck do
        """
        /// A protocol position with no step.
        #[must_use = "#{@must_end}"]
        #[derive(Debug)]
        pub struct #{s.stuck} {
            _end: (),
        }

        impl #{s.stuck} {
            /// Close the session.
            pub fn finish(self) {}
        }
        """
      else
        ""
      end

    Enum.join(Enum.reject([done, stuck], &(&1 == "")), "\n")
  end

  defp assert_src(m, t) do
    s = t.s

    tys =
      [s.type | Enum.map(m.states, &Map.fetch!(s.states, &1.id))] ++
        if(t.has_done, do: [s.done], else: []) ++ if(t.has_stuck, do: [s.stuck], else: [])

    nexts = m.states |> Enum.map(&Map.fetch!(s.nexts, &1.id)) |> Enum.reject(&is_nil/1)
    calls = Enum.map_join(tys ++ nexts, "", &"    #{Name.gen("send_sync")}::<#{&1}>();\n")

    """
    const _: fn() = || {
        fn #{Name.gen("send_sync")}<T: ::core::marker::Send + ::core::marker::Sync + 'static>() {}
    #{calls}};
    """
  end
end
