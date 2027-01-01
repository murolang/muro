defmodule Muro.Beam.Lower do
  @moduledoc """
  Lower a validated Core Erlang `gen_server` / `GenServer` module
  (`Muro.Beam.Reader`) into Muro terms (`Muro.Ast`), verify the resulting book
  with `Muro.Check.check_sig/2`, evaluate lowered transitions with
  `Muro.Check.normalize/3`, and print the lowered book as `.muro` source.
  """

  alias Muro.{Ast, Check, Parser, Print, Word}
  alias Muro.Beam.Reader

  @external_resource Path.join(__DIR__, "runtime.muro")
  @runtime_nat_prelude """
  -- Pinned library Nat primitives matching Muro.Emit.NatPrim so Muro.Check
  -- reduces closed arithmetic and comparisons in host arbitrary-precision
  -- integer arithmetic rather than unary Peano recursion.

  data Ordering : Type where
    lt : Ordering
    eq : Ordering
    gt : Ordering

  def pred : run internal Π (n : Nat) → Nat :=
    λ (n : Nat) →
      match n motive (λ _ → Nat)
        | 0 => 0
        | suc m => m

  def plus : run internal Π (n : Nat) → Π (m : Nat) → Nat :=
    λ (n : Nat) → λ (m : Nat) →
      match n motive (λ _ → Nat)
        | 0 => m
        | suc np => suc(plus np m)

  def minus : run internal Π (m : Nat) → Π (n : Nat) → Nat :=
    λ (m : Nat) → λ (n : Nat) →
      match n motive (λ _ → Nat)
        | 0 => m
        | suc q =>
            (match m motive (λ _ → Nat)
              | 0 => 0
              | suc p => minus p q)

  def compare : run internal Π (m : Nat) → Π (n : Nat) → Ordering :=
    λ (m : Nat) → λ (n : Nat) →
      match m motive (λ _ → Ordering)
        | 0 =>
            (match n motive (λ _ → Ordering)
              | 0 => eq
              | suc _ => lt)
        | suc p =>
            (match n motive (λ _ → Ordering)
              | 0 => gt
              | suc q => compare p q)

  def times : run internal Π (+n : Nat) → Π (m : Nat) → Nat :=
    λ (+n : Nat) → λ (m : Nat) →
      match m motive (λ _ → Nat)
        | 0 => 0
        | suc mp => plus n (times n mp)

  def quotGo : run internal Π (k : Nat) → Π (+m : Nat) → Π (n : Nat) → Π (j : Nat) → Nat :=
    λ (k : Nat) → λ (+m : Nat) → λ (n : Nat) → λ (j : Nat) →
      match n motive (λ _ → Nat)
        | 0 => k
        | suc n1 =>
            (match j motive (λ _ → Nat)
              | 0 => quotGo (suc k) m n1 m
              | suc j1 => quotGo k m n1 j1)

  def remGo : run internal Π (k : Nat) → Π (+m : Nat) → Π (n : Nat) → Π (j : Nat) → Nat :=
    λ (k : Nat) → λ (+m : Nat) → λ (n : Nat) → λ (j : Nat) →
      match n motive (λ _ → Nat)
        | 0 => k
        | suc n1 =>
            (match j motive (λ _ → Nat)
              | 0 => remGo 0 m n1 m
              | suc j1 => remGo (suc k) m n1 j1)

  def quot : run internal Π (n : Nat) → Π (+d : Nat) → Nat :=
    λ (n : Nat) → λ (+d : Nat) →
      match d motive (λ _ → Nat)
        | 0 => 0
        | suc d1 => quotGo 0 d1 n d1

  def rem : run internal Π (n : Nat) → Π (+d : Nat) → Nat :=
    λ (n : Nat) → λ (+d : Nat) →
      match d motive (λ _ → Nat)
        | 0 => 0
        | suc d1 => remGo 0 d1 n d1
  """
  @runtime_source Path.join(__DIR__, "runtime.muro")
                  |> File.read!()
                  |> String.replace(
                    "import \"std:ord.muro\"\nimport \"std:word.muro\"\n",
                    @runtime_nat_prelude
                  )
  if String.contains?(@runtime_source, "import \"") do
    raise "beam runtime.muro imports were not inlined into standalone runtime_source"
  end

  @runtime_key {__MODULE__, :runtime_book}

  @i64_half 9_223_372_036_854_775_808
  @i64_mod 18_446_744_073_709_551_616

  @bval_ctors [
    {"b_int", 1},
    {"b_atom", 1},
    {"b_ref", 1},
    {"b_pid", 2},
    {"b_nil", 0},
    {"b_cons", 2},
    {"b_tuple", 1},
    {"b_map", 1},
    {"b_kv", 3},
    {"b_err", 1}
  ]

  @world_ops [
    :monitor,
    :demonitor,
    :link,
    :unlink,
    :process_flag,
    :exit2,
    :whereis,
    :process_whereis,
    :is_process_alive
  ]

  @bval_ty {:def, "BVal"}
  @bstep_ty {:def, "BStep"}
  @unit_ty :unit

  @doc "Default fuel for checking and normalizing lowered BEAM transitions."
  def default_fuel, do: 20_000

  @doc """
  True when the explorer must interpret mailbox effects (`Muro.Beam.World`).

  Pure `init` / `handle_call` / `handle_cast` modules stay on the single-server
  explorer. `handle_info/2`, `self/0`, sends, casts, calls, timers, and
  timeout or stop returns do not.
  """
  def needs_world?(lowered) when is_map(lowered) do
    Map.get(lowered, :uses_effects?, false) or
      Map.get(lowered, :suspends?, false) or
      Map.get(lowered, :uses_ops?, false) or
      Map.get(lowered, :uses_from?, false) or
      Map.get(lowered, :passes_self?, false) or
      Map.get(lowered, :may_extended?, false) or
      Map.get(lowered, :has_handle_info?, false) or
      Map.get(lowered, :has_terminate?, false)
  end

  @doc "The embedded Muro runtime source for BEAM values."
  def runtime_source, do: @runtime_source

  @doc "The parsed Muro runtime book (cached in `:persistent_term`)."
  def runtime_book do
    case :persistent_term.get(@runtime_key, :none) do
      :none ->
        case Parser.parse(@runtime_source) do
          {:ok, book} ->
            :persistent_term.put(@runtime_key, book)
            book

          {:error, msg} ->
            raise "beam runtime.muro parse failed: #{msg}"
        end

      book ->
        book
    end
  end

  @doc """
  Lower a validated Core Erlang module map (from `Muro.Beam.Reader`) into a
  checked Muro book and clause-location table.

  Options:
  - `:fuel` - fuel bound for `Muro.Check.check_sig/2` (default `#{20_000}`).
  - `:upgrade_target` - when `true`, lowers `default_code_change` if no
    user-defined `code_change/3` is present and refuses modules that do not
    export `code_change/3`.
  """
  def lower(mod_ir, opts \\ []) when is_map(mod_ir) do
    fuel = Keyword.get(opts, :fuel, default_fuel())
    upgrade_target? = Keyword.get(opts, :upgrade_target, false)

    cc_ir =
      Map.get(mod_ir, :code_change) ||
        if(upgrade_target?, do: Map.get(mod_ir, :default_code_change), else: nil)

    if upgrade_target? and (is_nil(cc_ir) or not Map.get(mod_ir, :code_change_exported?, false)) do
      {:error,
       "#{mod_ir.file}:1: #{Reader.format_module(mod_ir.module)}: upgrade target must export code_change/3"}
    else
      try do
        build_lowered(mod_ir, cc_ir, fuel)
      catch
        {:beam_refuse, msg} ->
          {:error, msg}

        {:beam_sync_cycle, name, arity, loc, op_desc} ->
          {:error,
           "#{format_ir_loc(loc)}: #{op_desc} inside recursive local helper #{name}/#{arity} is not supported"}
      after
        Process.delete(:muro_beam_step_k)
        Process.delete(:muro_beam_step_pending)
        Process.delete(:muro_beam_conts)
        Process.delete(:muro_beam_helpers)
        Process.delete(:muro_beam_clause)
        Process.delete(:muro_beam_cont_id)
      end
    end
  end

  @doc """
  Evaluate `beam_init(init_arg)` through `Muro.Check.normalize/3`.
  """
  def eval_init(lowered, init_arg, fuel \\ default_fuel(), self_name \\ nil) do
    with {:ok, arg_db} <- encode_val(init_arg),
         {:ok, term} <- cb_term(lowered, "beam_init", [arg_db], :init, self_name) do
      eval_step(lowered, :init, term, fuel)
    end
  end

  @doc """
  Evaluate `beam_handle_call(req, state)` (or `beam_handle_call(req, caller_pid, state)`
  when `handle_call/3` uses `From`) through `Muro.Check.normalize/3`.
  """
  def eval_call(
        lowered,
        req,
        state,
        fuel \\ default_fuel(),
        self_name \\ nil,
        caller_pid \\ nil
      ) do
    with {:ok, req_db} <- encode_val(req),
         {:ok, state_db} <- encode_val(state),
         {:ok, args_db} <- call_args_db(lowered, req_db, state_db, caller_pid),
         {:ok, term} <-
           cb_term(lowered, "beam_handle_call", args_db, :handle_call, self_name) do
      eval_step(lowered, :handle_call, term, fuel)
    end
  end

  defp call_args_db(lowered, req_db, state_db, caller_pid) do
    if Map.get(lowered, :uses_from?, false) do
      pid = caller_pid || {:muro_pid, {:client, :caller}}

      with {:ok, pid_db} <- encode_val(pid) do
        {:ok, [req_db, pid_db, state_db]}
      end
    else
      {:ok, [req_db, state_db]}
    end
  end

  @doc """
  Evaluate `beam_handle_cast(msg, state)` through `Muro.Check.normalize/3`.
  """
  def eval_cast(lowered, msg, state, fuel \\ default_fuel(), self_name \\ nil) do
    with {:ok, msg_db} <- encode_val(msg),
         {:ok, state_db} <- encode_val(state),
         {:ok, term} <-
           cb_term(lowered, "beam_handle_cast", [msg_db, state_db], :handle_cast, self_name) do
      eval_step(lowered, :handle_cast, term, fuel)
    end
  end

  @doc """
  Evaluate `beam_code_change(old_vsn, state, extra)` through `Muro.Check.normalize/3`.
  """
  def eval_code_change(lowered, old_vsn, state, extra, fuel \\ default_fuel(), self_name \\ nil) do
    if not Map.get(lowered, :has_code_change?, false) do
      {:error,
       "#{lowered.file}:1: #{Reader.format_module(lowered.module)}: upgrade target must export code_change/3"}
    else
      with {:ok, vsn_db} <- encode_val(old_vsn),
           {:ok, state_db} <- encode_val(state),
           {:ok, extra_db} <- encode_val(extra),
           {:ok, term} <-
             cb_term(
               lowered,
               "beam_code_change",
               [vsn_db, state_db, extra_db],
               :code_change,
               self_name
             ) do
        eval_step(lowered, :code_change, term, fuel)
      end
    end
  end

  @doc """
  Evaluate `beam_handle_info(msg, state)` through `Muro.Check.normalize/3`.
  """
  def eval_info(lowered, msg, state, fuel \\ default_fuel(), self_name \\ nil) do
    if not Map.get(lowered, :has_handle_info?, false) do
      {:error, "#{lowered.file}:1: #{Reader.format_module(lowered.module)}: no handle_info/2"}
    else
      with {:ok, msg_db} <- encode_val(msg),
           {:ok, state_db} <- encode_val(state),
           {:ok, term} <-
             cb_term(lowered, "beam_handle_info", [msg_db, state_db], :handle_info, self_name) do
        eval_step(lowered, :handle_info, term, fuel)
      end
    end
  end

  @doc """
  Evaluate `beam_terminate(reason, state)` through `Muro.Check.normalize/3`.
  """
  def eval_terminate(lowered, reason, state, fuel \\ default_fuel(), self_name \\ nil) do
    if not Map.get(lowered, :has_terminate?, false) do
      {:error, "#{lowered.file}:1: #{Reader.format_module(lowered.module)}: no terminate/2"}
    else
      with {:ok, reason_db} <- encode_val(reason),
           {:ok, state_db} <- encode_val(state),
           {:ok, term} <-
             cb_term(lowered, "beam_terminate", [reason_db, state_db], :terminate, self_name) do
        eval_step(lowered, :terminate, term, fuel)
      end
    end
  end

  @doc """
  Evaluate a continuation suspended at `GenServer.call/2`. `callback` is the
  outer callback whose clause index the continuation reports.
  """
  def eval_cont(lowered, callback, cont_id, reply, locals, fuel \\ default_fuel()) do
    with {:ok, reply_db} <- encode_val(reply),
         {:ok, locals_db} <- encode_val(locals) do
      term = {:app, {:app, {:def, "beam_cont_#{cont_id}"}, reply_db}, locals_db}
      eval_step(lowered, callback, term, fuel)
    end
  end

  @doc """
  Format a lowered BEAM module as valid `.muro` source text.
  """
  def format_muro(lowered) when is_map(lowered) do
    header =
      [
        "-- Lowered from BEAM module #{Reader.format_module(lowered.module)} (#{lowered.file}) via Core Erlang (core_v1)",
        format_clause_comments(lowered.clauses),
        ""
      ]
      |> Enum.reject(&(&1 == nil))
      |> Enum.join("\n")

    defs_text = Enum.map_join(lowered.user_defs, "\n\n", &format_def/1)

    header <> "\n" <> String.trim_trailing(@runtime_source) <> "\n\n" <> defs_text <> "\n"
  end

  @doc """
  Encode a BEAM/Elixir data value in the supported subset into a de Bruijn
  `BVal` term for `Muro.Check.normalize/3`.
  """
  def encode_val(n) when is_integer(n) and n >= 0 do
    {:ok, {:app, {:def, "b_int"}, {:app, {:def, "bi_pos"}, encode_nat(n)}}}
  end

  def encode_val(n) when is_integer(n) and n < 0 do
    {:ok, {:app, {:def, "b_int"}, {:app, {:def, "bi_neg"}, encode_nat(-n)}}}
  end

  def encode_val(a) when is_atom(a) do
    {:ok, {:app, {:def, "b_atom"}, {:slit, Atom.to_string(a)}}}
  end

  def encode_val([]), do: {:ok, {:def, "b_nil"}}

  def encode_val([h | t]) do
    with {:ok, h_db} <- encode_val(h),
         {:ok, t_db} <- encode_val(t) do
      {:ok, {:app, {:app, {:def, "b_cons"}, h_db}, t_db}}
    end
  end

  def encode_val({:muro_ref, id}) when is_integer(id) do
    if id >= -@i64_half and id < @i64_half do
      {:ok, {:app, {:def, "b_ref"}, {:word, {:lit, :i64, Word.residue(:i64, id)}, []}}}
    else
      {:error, "reference id #{id} is outside signed 64-bit range"}
    end
  end

  def encode_val({:muro_pid, name}) when is_atom(name) do
    {:ok, {:app, {:app, {:def, "b_pid"}, {:slit, "server"}}, {:slit, Atom.to_string(name)}}}
  end

  def encode_val({:muro_pid, {:client, name}}) when is_atom(name) do
    {:ok, {:app, {:app, {:def, "b_pid"}, {:slit, "client"}}, {:slit, Atom.to_string(name)}}}
  end

  def encode_val({:muro_pid, {:client, name}}) when is_binary(name) do
    {:ok, {:app, {:app, {:def, "b_pid"}, {:slit, "client_s"}}, {:slit, name}}}
  end

  def encode_val(tup) when is_tuple(tup) do
    with {:ok, list_db} <- encode_val(Tuple.to_list(tup)) do
      {:ok, {:app, {:def, "b_tuple"}, list_db}}
    end
  end

  def encode_val(map) when is_map(map) do
    entries =
      map
      |> Map.to_list()
      |> Enum.sort_by(fn {k, _v} -> k end, &erlang_term_le?/2)

    with {:ok, kv_db} <- encode_kv_list(entries) do
      {:ok, {:app, {:def, "b_map"}, kv_db}}
    end
  end

  def encode_val(other) do
    {:error, "unsupported BEAM value #{inspect(other)}"}
  end

  @doc """
  Decode a normalized de Bruijn `BVal` term back into an Elixir/BEAM value
  (or `{:beam_error, reason}` when the term reduced to `b_err`).
  """
  def decode_val({:app, {:def, "b_int"}, {:app, {:def, "bi_pos"}, nat_tm}}) do
    decode_nat(nat_tm)
  end

  def decode_val({:app, {:def, "b_int"}, {:app, {:def, "bi_neg"}, nat_tm}}) do
    with {:ok, n} <- decode_nat(nat_tm), do: {:ok, -n}
  end

  def decode_val({:app, {:def, "b_atom"}, {:slit, s}}) when is_binary(s) do
    {:ok, String.to_atom(s)}
  end

  def decode_val({:app, {:def, "b_ref"}, {:word, {:lit, :i64, r}, []}}) do
    {:ok, {:muro_ref, decode_i64(r)}}
  end

  def decode_val({:app, {:app, {:def, "b_pid"}, {:slit, "server"}}, {:slit, s}})
      when is_binary(s) do
    {:ok, {:muro_pid, String.to_atom(s)}}
  end

  def decode_val({:app, {:app, {:def, "b_pid"}, {:slit, "client"}}, {:slit, s}})
      when is_binary(s) do
    {:ok, {:muro_pid, {:client, String.to_atom(s)}}}
  end

  def decode_val({:app, {:app, {:def, "b_pid"}, {:slit, "client_s"}}, {:slit, s}})
      when is_binary(s) do
    {:ok, {:muro_pid, {:client, s}}}
  end

  def decode_val({:def, "b_nil"}), do: {:ok, []}

  def decode_val({:app, {:app, {:def, "b_cons"}, h}, t}) do
    with {:ok, hv} <- decode_val(h),
         {:ok, tv} <- decode_val(t) do
      {:ok, [hv | tv]}
    end
  end

  def decode_val({:app, {:def, "b_tuple"}, xs}) do
    with {:ok, list} <- decode_val(xs),
         true <- is_list(list) do
      {:ok, List.to_tuple(list)}
    else
      _ -> {:error, "malformed b_tuple value"}
    end
  end

  def decode_val({:app, {:def, "b_map"}, es}) do
    with {:ok, pairs} <- decode_kv(es) do
      {:ok, Map.new(pairs)}
    end
  end

  def decode_val({:app, {:def, "b_err"}, {:slit, msg}}) when is_binary(msg) do
    {:ok, {:beam_error, msg}}
  end

  def decode_val(other) do
    {:error, "unreduced or unexpected BVal term: #{Print.term(other)}"}
  end

  # -- Private: evaluation ----------------------------------------------------

  defp eval_step(lowered, callback, term, fuel) do
    case Check.normalize(lowered.db_book, term, fuel) do
      {:ok, norm} ->
        decode_step(lowered, callback, norm)

      {:error, msg} ->
        {:error, "callback #{callback} evaluation failed: #{msg}"}
    end
  end

  defp decode_step(lowered, callback, norm) do
    case db_spine(norm) do
      {{:def, "b_step"}, [clause_nat, val_db]} ->
        decode_step_value(lowered, callback, clause_nat, val_db, {:def, "b_nil"}, nil)

      {{:def, "b_step_fx"}, [clause_nat, val_db, fx_db]} ->
        decode_step_value(lowered, callback, clause_nat, val_db, fx_db, nil)

      {{:def, "b_suspend"}, [clause_nat, fx_db, target_db, msg_db, cont_nat, locals_db]} ->
        with {:ok, clause_idx} <- decode_nat(clause_nat),
             {:ok, effects} <- decode_effects(fx_db),
             {:ok, target} <- decode_val(target_db),
             {:ok, msg} <- decode_val(msg_db),
             {:ok, cont} <- decode_nat(cont_nat),
             {:ok, locals} <- decode_val(locals_db) do
          clause_info = Map.get(lowered.clauses, {callback, clause_idx})

          {:ok,
           %{
             clause_index: clause_idx,
             clause: clause_info,
             value: :suspend,
             raw_val: nil,
             effects: effects,
             suspend: %{target: target, msg: msg, cont: cont, locals: locals},
             op: nil
           }}
        end

      {{:def, "b_op"}, [clause_nat, fx_db, {:slit, op_name}, args_db, cont_nat, locals_db]} ->
        with {:ok, clause_idx} <- decode_nat(clause_nat),
             {:ok, effects} <- decode_effects(fx_db),
             {:ok, args} <- decode_val(args_db),
             true <- is_list(args),
             {:ok, cont} <- decode_nat(cont_nat),
             {:ok, locals} <- decode_val(locals_db) do
          clause_info = Map.get(lowered.clauses, {callback, clause_idx})

          {:ok,
           %{
             clause_index: clause_idx,
             clause: clause_info,
             value: :op,
             raw_val: nil,
             effects: effects,
             suspend: nil,
             op: %{name: op_name, args: args, cont: cont, locals: locals}
           }}
        end

      _ ->
        {:error, "callback #{callback} did not normalize to a BStep: #{Print.term(norm)}"}
    end
  end

  defp decode_step_value(lowered, callback, clause_nat, val_db, fx_db, suspend) do
    with {:ok, clause_idx} <- decode_nat(clause_nat),
         {:ok, val} <- decode_val(val_db),
         {:ok, effects} <- decode_effects(fx_db) do
      clause_info = Map.get(lowered.clauses, {callback, clause_idx})

      {:ok,
       %{
         clause_index: clause_idx,
         clause: clause_info,
         value: val,
         raw_val: val_db,
         effects: effects,
         suspend: suspend,
         op: nil
       }}
    end
  end

  defp decode_effects(db) do
    case decode_val(db) do
      {:ok, list} when is_list(list) -> decode_fx_list(list)
      {:ok, other} -> {:error, "effect list is not a list: #{inspect(other)}"}
      {:error, _} = err -> err
    end
  end

  defp decode_fx_list([]), do: {:ok, []}

  defp decode_fx_list([{:muro_fx, kind, a, b} | rest]) when kind in [:cast, :call, :send] do
    with {:ok, tail} <- decode_fx_list(rest), do: {:ok, [{kind, a, b} | tail]}
  end

  defp decode_fx_list([{:muro_fx, :send_after, dest, msg, time} | rest]) do
    with {:ok, tail} <- decode_fx_list(rest), do: {:ok, [{:send_after, dest, msg, time} | tail]}
  end

  defp decode_fx_list([other | _]) do
    {:error, "unsupported effect #{inspect(other)}"}
  end

  defp db_spine(term), do: db_spine(term, [])
  defp db_spine({:app, f, a}, acc), do: db_spine(f, [a | acc])
  defp db_spine(head, acc), do: {head, acc}

  defp cb_term(lowered, def_name, arg_dbs, callback, self_name) do
    with {:ok, args} <- prepend_self(lowered, callback, arg_dbs, self_name) do
      {:ok, Enum.reduce(args, {:def, def_name}, fn a, f -> {:app, f, a} end)}
    end
  end

  defp prepend_self(lowered, callback, arg_dbs, self_name) do
    if self_param?(lowered, callback) do
      name = self_name || lowered.module

      case encode_val({:muro_pid, name}) do
        {:ok, self_db} -> {:ok, [self_db | arg_dbs]}
        {:error, _} = err -> err
      end
    else
      {:ok, arg_dbs}
    end
  end

  defp self_param?(lowered, callback) do
    lowered |> Map.get(:self_params, %{}) |> Map.get(callback, false)
  end

  defp encode_nat(0), do: :ze
  defp encode_nat(n) when is_integer(n) and n > 0, do: {:nat, n}

  defp decode_nat(:ze), do: {:ok, 0}
  defp decode_nat({:nat, n}) when is_integer(n) and n >= 0, do: {:ok, n}

  defp decode_nat({:su, t}) do
    with {:ok, n} <- decode_nat(t), do: {:ok, n + 1}
  end

  defp decode_nat(other), do: {:error, "expected Nat clause id, got #{Print.term(other)}"}

  defp decode_i64(r) when r < @i64_half, do: r
  defp decode_i64(r), do: r - @i64_mod

  defp encode_kv_list([]), do: {:ok, {:def, "b_nil"}}

  defp encode_kv_list([{k, v} | rest]) do
    with {:ok, k_db} <- encode_val(k),
         {:ok, v_db} <- encode_val(v),
         {:ok, r_db} <- encode_kv_list(rest) do
      {:ok, {:app, {:app, {:app, {:def, "b_kv"}, k_db}, v_db}, r_db}}
    end
  end

  defp decode_kv({:def, "b_nil"}), do: {:ok, []}

  defp decode_kv({:app, {:app, {:app, {:def, "b_kv"}, k}, v}, r}) do
    with {:ok, kv} <- decode_val(k),
         {:ok, vv} <- decode_val(v),
         {:ok, rv} <- decode_kv(r) do
      {:ok, [{kv, vv} | rv]}
    end
  end

  defp decode_kv(other), do: {:error, "malformed b_kv chain: #{Print.term(other)}"}

  defp erlang_term_le?(a, b), do: beam_term_cmp(a, b) <= 0

  @doc """
  Compare two BEAM/Elixir terms in Erlang term order (`b_cmp` in `runtime.muro`):
  `int < atom < reference < pid < tuple < map < nil < list < binary`.
  Returns `-1`, `0`, or `1`.
  """
  def beam_term_cmp(a, b) do
    ra = term_rank(a)
    rb = term_rank(b)

    cond do
      ra < rb -> -1
      ra > rb -> 1
      true -> cmp_same_rank(ra, a, b)
    end
  end

  defp term_rank(x) when is_integer(x), do: 0
  defp term_rank(x) when is_atom(x), do: 1
  defp term_rank({:muro_ref, _}), do: 2
  defp term_rank({:muro_pid, _}), do: 3
  defp term_rank(x) when is_tuple(x), do: 4
  defp term_rank(x) when is_map(x), do: 5
  defp term_rank([]), do: 6
  defp term_rank([_ | _]), do: 7
  defp term_rank(x) when is_binary(x), do: 8

  defp cmp_same_rank(0, a, b), do: cmp_ord(a, b)
  defp cmp_same_rank(1, a, b), do: cmp_ord(Atom.to_string(a), Atom.to_string(b))
  defp cmp_same_rank(2, {:muro_ref, a}, {:muro_ref, b}), do: cmp_ord(a, b)
  defp cmp_same_rank(3, {:muro_pid, a}, {:muro_pid, b}), do: cmp_ord(pid_parts(a), pid_parts(b))

  defp cmp_same_rank(4, a, b) do
    sa = tuple_size(a)
    sb = tuple_size(b)
    if sa != sb, do: cmp_ord(sa, sb), else: cmp_list_elems(Tuple.to_list(a), Tuple.to_list(b))
  end

  defp cmp_same_rank(5, a, b) do
    sa = map_size(a)
    sb = map_size(b)

    if sa != sb do
      cmp_ord(sa, sb)
    else
      ea = a |> Map.to_list() |> Enum.sort_by(fn {k, _} -> k end, &erlang_term_le?/2)
      eb = b |> Map.to_list() |> Enum.sort_by(fn {k, _} -> k end, &erlang_term_le?/2)

      case cmp_list_elems(Enum.map(ea, &elem(&1, 0)), Enum.map(eb, &elem(&1, 0))) do
        0 -> cmp_list_elems(Enum.map(ea, &elem(&1, 1)), Enum.map(eb, &elem(&1, 1)))
        ord -> ord
      end
    end
  end

  defp cmp_same_rank(6, [], []), do: 0

  defp cmp_same_rank(7, [h1 | t1], [h2 | t2]) do
    case beam_term_cmp(h1, h2) do
      0 -> beam_term_cmp(t1, t2)
      ord -> ord
    end
  end

  defp cmp_same_rank(8, a, b), do: cmp_ord(a, b)

  defp cmp_list_elems([], []), do: 0

  defp cmp_list_elems([a | as], [b | bs]) do
    case beam_term_cmp(a, b) do
      0 -> cmp_list_elems(as, bs)
      ord -> ord
    end
  end

  defp pid_parts(name) when is_atom(name), do: {"server", Atom.to_string(name)}
  defp pid_parts({:client, name}) when is_atom(name), do: {"client", Atom.to_string(name)}
  defp pid_parts({:client, name}) when is_binary(name), do: {"client_s", name}

  defp cmp_ord(a, b) when a < b, do: -1
  defp cmp_ord(a, b) when a > b, do: 1
  defp cmp_ord(_, _), do: 0

  # -- Private: checking & clause table ---------------------------------------

  defp check_lowered_book(mod_ir, named_book, fuel) do
    case Check.check_sig(named_book, fuel: fuel) do
      :ok ->
        :ok

      {:error, msg} ->
        {:error,
         "#{mod_ir.file}:1: #{Reader.format_module(mod_ir.module)}: lowered Muro book failed type-check: #{msg}"}
    end
  end

  defp build_clause_map(mod_ir, cc_ir) do
    info_ir = Map.get(mod_ir, :handle_info)
    term_ir = Map.get(mod_ir, :terminate)

    callbacks =
      [
        {:init, mod_ir.init},
        {:handle_call, mod_ir.handle_call},
        {:handle_cast, mod_ir.handle_cast}
      ] ++
        if(is_nil(info_ir), do: [], else: [{:handle_info, info_ir}]) ++
        if(is_nil(term_ir), do: [], else: [{:terminate, term_ir}]) ++
        if(is_nil(cc_ir), do: [], else: [{:code_change, cc_ir}])

    entries =
      for {cb, fn_ir} <- callbacks,
          clause <- fn_ir.clauses do
        {{cb, clause.index},
         %{
           module: mod_ir.module,
           callback: cb,
           arity: fn_ir.arity,
           clause_index: clause.index,
           file: clause.file,
           line: clause.line,
           col: clause.col
         }}
      end

    Map.new(entries)
  end

  # -- Private: lowering functions & callbacks --------------------------------

  defp lower_helper(fn_ir) do
    name = helper_def_name(fn_ir.name, fn_ir.arity)
    arg_vars = for i <- 0..(fn_ir.arity - 1)//1, do: "arg#{i}"
    init_env = Map.new(Enum.zip(fn_ir.params, arg_vars))

    {body, _ctr} =
      compile_clauses(
        fn_ir.clauses,
        arg_vars,
        init_env,
        @bval_ty,
        :helper,
        "function_clause",
        0
      )

    %{
      name: name,
      mode: :run,
      type: fun_type(arg_vars, @bval_ty),
      body: wrap_lams(arg_vars, body)
    }
  end

  defp lower_callback(fn_ir, def_name, lowered_arity) do
    arg_vars = for i <- 0..(lowered_arity - 1)//1, do: "arg#{i}"
    init_env = Map.new(Enum.zip(fn_ir.params, arg_vars))

    {body, _ctr} =
      compile_clauses(
        fn_ir.clauses,
        arg_vars,
        init_env,
        @bstep_ty,
        :callback,
        "function_clause",
        0
      )

    %{
      name: def_name,
      mode: :run,
      type: fun_type(arg_vars, @bstep_ty),
      body: wrap_lams(arg_vars, body)
    }
  end

  defp fun_type([], ret_ty), do: ret_ty

  defp fun_type([a | rest], ret_ty) do
    {:pi, :reuse, @bval_ty, a, fun_type(rest, ret_ty)}
  end

  defp wrap_lams([], body), do: body

  defp wrap_lams([a | rest], body) do
    {:lam, :reuse, @bval_ty, a, wrap_lams(rest, body)}
  end

  defp helper_def_name(name, arity) do
    "fn_" <> mangle_ident(Atom.to_string(name)) <> "_" <> Integer.to_string(arity)
  end

  defp mangle_ident(str) do
    str
    |> String.to_charlist()
    |> Enum.map_join(fn
      c when (c >= ?a and c <= ?z) or (c >= ?A and c <= ?Z) or (c >= ?0 and c <= ?9) or c == ?_ ->
        <<c>>

      c ->
        "_x" <> Integer.to_string(c, 16) <> "_"
    end)
  end

  # -- Private: clauses, patterns, guards -------------------------------------

  defp compile_clauses([], _arg_vars, _env, @bstep_ty, kind, default_err, ctr)
       when kind in [:callback, :callback_fx, :callback_step] do
    {step_term(0, err_term(default_err)), ctr}
  end

  defp compile_clauses([], _arg_vars, _env, @bstep_ty, :step, default_err, ctr) do
    {step_fx_term(clause_idx(), err_term(default_err), append_fx_term(step_pending())), ctr}
  end

  defp compile_clauses([], _arg_vars, _env, @bstep_ty, _kind, default_err, ctr) do
    {step_term(clause_idx(), err_term(default_err)), ctr}
  end

  defp compile_clauses([], _arg_vars, _env, @bval_ty, :fx, default_err, ctr) do
    {fx_pair(err_term(default_err), {:def, "b_nil"}), ctr}
  end

  defp compile_clauses([], _arg_vars, _env, @bval_ty, _kind, default_err, ctr) do
    {err_term(default_err), ctr}
  end

  defp compile_clauses([clause | rest], arg_vars, env, ret_ty, kind, default_err, ctr) do
    if rest == [] and unconditional_var_clause?(clause) do
      env1 =
        Enum.zip(clause.patterns, arg_vars)
        |> Enum.reduce(env, fn {{:var, _, name}, scrut}, acc -> Map.put(acc, name, scrut) end)

      finish_clause_body(kind, clause, env1, ctr)
    else
      {fallback, ctr} =
        compile_clauses(rest, arg_vars, env, ret_ty, kind, default_err, ctr)

      {next_var, ctr} = fresh("next", ctr)
      next_ty = {:pi, :affine, @unit_ty, "_", ret_ty}
      try_fn = if ret_ty == @bstep_ty, do: "b_try_step", else: "b_try_val"

      {attempt, ctr} =
        compile_pat_list(
          clause.patterns,
          arg_vars,
          env,
          next_var,
          ret_ty,
          ctr,
          fn env1, ctr1 ->
            compile_guard(
              clause.guard,
              env1,
              next_var,
              ret_ty,
              ctr1,
              fn ctr2 -> finish_clause_body(kind, clause, env1, ctr2) end,
              fn err_tm -> finish_clause_err(kind, clause, err_tm) end
            )
          end
        )

      term =
        app2(
          {:def, try_fn},
          {:lam, :affine, @unit_ty, "_u", fallback},
          {:lam, :reuse, next_ty, next_var, attempt}
        )

      {term, ctr}
    end
  end

  defp unconditional_var_clause?(%{patterns: pats, guard: {:atom, _, true}}) do
    Enum.all?(pats, &match?({:var, _, _}, &1))
  end

  defp unconditional_var_clause?(_), do: false

  defp compile_pat_list([], [], env, _next_var, _ret_ty, ctr, on_ok) do
    on_ok.(env, ctr)
  end

  defp compile_pat_list([p | ps], [v | vs], env, next_var, ret_ty, ctr, on_ok) do
    compile_pat(p, v, env, next_var, ret_ty, ctr, fn env1, ctr1 ->
      compile_pat_list(ps, vs, env1, next_var, ret_ty, ctr1, on_ok)
    end)
  end

  # In Core Erlang, every pattern variable introduces a fresh binding (shadowing
  # any outer binding); non-linear and pinned matches are already compiled into
  # `call 'erlang':'=:='` guards.
  defp compile_pat({:var, _, name}, scrut, env, _next_var, _ret_ty, ctr, on_ok) do
    on_ok.(Map.put(env, name, scrut), ctr)
  end

  defp compile_pat({:alias, _, v_pat, inner_pat}, scrut, env, next_var, ret_ty, ctr, on_ok) do
    compile_pat(v_pat, scrut, env, next_var, ret_ty, ctr, fn env1, ctr1 ->
      compile_pat(inner_pat, scrut, env1, next_var, ret_ty, ctr1, on_ok)
    end)
  end

  defp compile_pat({:integer, _, n}, scrut, env, next_var, ret_ty, ctr, on_ok) do
    {ok_tm, ctr1} = on_ok.(env, ctr)
    cond_tm = app2({:def, "b_eq"}, {:var, scrut}, int_term(n))
    {match_wbool(cond_tm, ret_ty, ok_tm, call_next(next_var)), ctr1}
  end

  defp compile_pat({:atom, _, a}, scrut, env, next_var, ret_ty, ctr, on_ok) do
    {ok_tm, ctr1} = on_ok.(env, ctr)
    cond_tm = app2({:def, "b_eq"}, {:var, scrut}, atom_term(a))
    {match_wbool(cond_tm, ret_ty, ok_tm, call_next(next_var)), ctr1}
  end

  defp compile_pat({nil, _}, scrut, env, next_var, ret_ty, ctr, on_ok) do
    {ok_tm, ctr1} = on_ok.(env, ctr)
    {match_bval_one({:var, scrut}, ret_ty, "b_nil", [], ok_tm, call_next(next_var)), ctr1}
  end

  defp compile_pat({:cons, _, hd_pat, tl_pat}, scrut, env, next_var, ret_ty, ctr, on_ok) do
    {h_var, ctr} = fresh("h", ctr)
    {t_var, ctr} = fresh("t", ctr)

    {inner, ctr} =
      compile_pat(hd_pat, h_var, env, next_var, ret_ty, ctr, fn env1, ctr1 ->
        compile_pat(tl_pat, t_var, env1, next_var, ret_ty, ctr1, on_ok)
      end)

    {match_bval_one({:var, scrut}, ret_ty, "b_cons", [h_var, t_var], inner, call_next(next_var)),
     ctr}
  end

  defp compile_pat({:tuple, _, elem_pats}, scrut, env, next_var, ret_ty, ctr, on_ok) do
    {xs_var, ctr} = fresh("xs", ctr)

    {inner, ctr} =
      compile_tuple_elems(elem_pats, xs_var, env, next_var, ret_ty, ctr, on_ok)

    {match_bval_one({:var, scrut}, ret_ty, "b_tuple", [xs_var], inner, call_next(next_var)), ctr}
  end

  defp compile_pat({:map, _, fields}, scrut, env, next_var, ret_ty, ctr, on_ok) do
    {es_var, ctr} = fresh("es", ctr)

    {inner, ctr} =
      compile_map_fields(fields, es_var, env, next_var, ret_ty, ctr, on_ok)

    {match_bval_one({:var, scrut}, ret_ty, "b_map", [es_var], inner, call_next(next_var)), ctr}
  end

  defp compile_tuple_elems([], xs_var, env, next_var, ret_ty, ctr, on_ok) do
    {ok_tm, ctr1} = on_ok.(env, ctr)
    {match_bval_one({:var, xs_var}, ret_ty, "b_nil", [], ok_tm, call_next(next_var)), ctr1}
  end

  defp compile_tuple_elems([p | ps], xs_var, env, next_var, ret_ty, ctr, on_ok) do
    {e_var, ctr} = fresh("e", ctr)
    {r_var, ctr} = fresh("r", ctr)

    {inner, ctr} =
      compile_pat(p, e_var, env, next_var, ret_ty, ctr, fn env1, ctr1 ->
        compile_tuple_elems(ps, r_var, env1, next_var, ret_ty, ctr1, on_ok)
      end)

    {match_bval_one(
       {:var, xs_var},
       ret_ty,
       "b_cons",
       [e_var, r_var],
       inner,
       call_next(next_var)
     ), ctr}
  end

  defp compile_map_fields([], _es_var, env, _next_var, _ret_ty, ctr, on_ok) do
    on_ok.(env, ctr)
  end

  defp compile_map_fields(
         [{:map_field_exact, _, key_lit, val_pat} | rest],
         es_var,
         env,
         next_var,
         ret_ty,
         ctr,
         on_ok
       ) do
    {key_tm, ctr} = lower_expr(key_lit, env, ctr)
    {v_var, ctr} = fresh("mv", ctr)

    {inner, ctr} =
      compile_pat(val_pat, v_var, env, next_var, ret_ty, ctr, fn env1, ctr1 ->
        compile_map_fields(rest, es_var, env1, next_var, ret_ty, ctr1, on_ok)
      end)

    lookup = app2({:def, "b_kv_find"}, {:var, es_var}, key_tm)

    term =
      {:mdata, lookup, "_", ret_ty,
       [
         {"b_none", [], call_next(next_var)},
         {"b_some", [v_var], inner}
       ]}

    {term, ctr}
  end

  defp compile_guard({:atom, _, true}, _env, _next_var, _ret_ty, ctr, on_ok, _on_err) do
    on_ok.(ctr)
  end

  # `b_is_true` returns `BGuard` (`b_pass` or `b_fail`; `b_abort` is matched for
  # exhaustiveness even though `BInt` has no integer overflow).
  # The match result has `ret_ty` (BVal or BStep). It is not wrapped in `b_bind`,
  # which can only return BVal.
  defp compile_guard(guard, env, next_var, ret_ty, ctr, on_ok, on_err) do
    refuse_effectful_guard(guard)
    {guard_val, ctr} = lower_expr(guard, env, ctr)
    classified = app1({:def, "b_is_true"}, guard_val)
    {e_var, ctr} = fresh("ge", ctr)
    {ok_tm, ctr} = on_ok.(ctr)
    err_val = app1({:def, "b_err"}, {:var, e_var})

    decision =
      {:mdata, classified, "_", ret_ty,
       [
         {"b_pass", [], ok_tm},
         {"b_fail", [], call_next(next_var)},
         {"b_abort", [e_var], on_err.(err_val)}
       ]}

    {decision, ctr}
  end

  # -- Private: Core Erlang expressions ---------------------------------------

  defp lower_expr({:var, _, name}, env, ctr) do
    case Map.fetch(env, name) do
      {:ok, mvar} -> {{:var, mvar}, ctr}
      :error -> {err_term("unbound_var_#{name}"), ctr}
    end
  end

  defp lower_expr({:integer, _, n}, _env, ctr), do: {int_term(n), ctr}
  defp lower_expr({:atom, _, a}, _env, ctr), do: {atom_term(a), ctr}
  defp lower_expr({nil, _}, _env, ctr), do: {{:def, "b_nil"}, ctr}
  defp lower_expr({:runtime_err, _, msg}, _env, ctr), do: {err_term(msg), ctr}

  defp lower_expr({:self, loc}, env, ctr) do
    case Map.fetch(env, :"$self") do
      {:ok, mvar} ->
        {{:var, mvar}, ctr}

      :error ->
        throw({:beam_refuse, "#{format_ir_loc(loc)}: self/0 is not supported in this callback"})
    end
  end

  defp lower_expr({:effect, loc, kind, _args}, _env, _ctr) do
    throw(
      {:beam_refuse,
       "#{format_ir_loc(loc)}: #{effect_label(kind)} in a pure expression is not supported"}
    )
  end

  defp lower_expr({:values, _, []}, _env, ctr), do: {{:def, "b_nil"}, ctr}
  defp lower_expr({:values, _, [single]}, env, ctr), do: lower_expr(single, env, ctr)

  defp lower_expr({:values, _, elems}, env, ctr) do
    {list_tm, ctr} = lower_list_spine(elems, env, ctr)
    {app1({:def, "b_mk_tuple"}, list_tm), ctr}
  end

  defp lower_expr({:cons, _, h, t}, env, ctr) do
    {h_tm, ctr} = lower_expr(h, env, ctr)
    {t_tm, ctr} = lower_expr(t, env, ctr)
    {app2({:def, "b_mk_cons"}, h_tm, t_tm), ctr}
  end

  defp lower_expr({:tuple, _, elems}, env, ctr) do
    {list_tm, ctr} = lower_list_spine(elems, env, ctr)
    {app1({:def, "b_mk_tuple"}, list_tm), ctr}
  end

  defp lower_expr({:map, _, fields}, env, ctr) do
    lower_map_updates(app1({:def, "b_map"}, {:def, "b_nil"}), fields, env, ctr)
  end

  defp lower_expr({:map, _, base, fields}, env, ctr) do
    {base_tm, ctr} = lower_expr(base, env, ctr)
    lower_map_updates(base_tm, fields, env, ctr)
  end

  defp lower_expr({:let, _, [v], {:var, _, src}, body}, env, ctr) do
    case Map.fetch(env, src) do
      {:ok, mvar} ->
        lower_expr(body, Map.put(env, v, mvar), ctr)

      :error ->
        {arg_tm, ctr} = {err_term("unbound_var_#{src}"), ctr}
        {mvar, ctr} = fresh("let", ctr)
        {body_tm, ctr} = lower_expr(body, Map.put(env, v, mvar), ctr)
        {bind_val(arg_tm, mvar, body_tm), ctr}
    end
  end

  defp lower_expr({:let, _, [v], arg, body}, env, ctr) do
    {arg_tm, ctr} = lower_expr(arg, env, ctr)
    {mvar, ctr} = fresh("let", ctr)
    {body_tm, ctr} = lower_expr(body, Map.put(env, v, mvar), ctr)
    {bind_val(arg_tm, mvar, body_tm), ctr}
  end

  defp lower_expr({:let, _, [], arg, body}, env, ctr) do
    {arg_tm, ctr} = lower_expr(arg, env, ctr)
    {unused, ctr} = fresh("let0", ctr)
    {body_tm, ctr} = lower_expr(body, env, ctr)
    {bind_val(arg_tm, unused, body_tm), ctr}
  end

  defp lower_expr({:let, loc, vars, arg, body}, env, ctr) when length(vars) >= 2 do
    {arg_tm, ctr} = lower_expr(arg, env, ctr)
    {pack_var, ctr} = fresh("mv", ctr)
    {fail_k, ctr} = fresh("mvf", ctr)
    fail_ty = {:pi, :affine, @unit_ty, "_", @bval_ty}

    tuple_pat = {:tuple, loc, Enum.map(vars, &{:var, loc, &1})}

    {cont_tm, ctr} =
      compile_pat(tuple_pat, pack_var, env, fail_k, @bval_ty, ctr, fn env1, ctr1 ->
        lower_expr(body, env1, ctr1)
      end)

    wrapped =
      app2(
        {:def, "b_try_val"},
        {:lam, :affine, @unit_ty, "_u", err_term("badmatch")},
        {:lam, :reuse, fail_ty, fail_k, cont_tm}
      )

    {bind_val(arg_tm, pack_var, wrapped), ctr}
  end

  defp lower_expr({:seq, _, e1, e2}, env, ctr) do
    {e1_tm, ctr} = lower_expr(e1, env, ctr)
    {unused, ctr} = fresh("seq", ctr)
    {e2_tm, ctr} = lower_expr(e2, env, ctr)
    {bind_val(e1_tm, unused, e2_tm), ctr}
  end

  defp lower_expr({:try_guard, _, inner}, env, ctr) do
    {inner_tm, ctr} = lower_expr(inner, env, ctr)
    {app1({:def, "b_catch_false"}, inner_tm), ctr}
  end

  defp lower_expr({tag, _, scruts, clauses}, env, ctr) when tag in [:case, :inline_case] do
    default_err = case_default_err(tag, scruts)

    bind_scruts(scruts, env, [], ctr, fn scrut_vars, ctr1 ->
      compile_clauses(clauses, scrut_vars, env, @bval_ty, :expr, default_err, ctr1)
    end)
  end

  defp lower_expr({:local_call, loc, name, args}, env, ctr) do
    {arg_tms, ctr} = lower_expr_list(args, env, ctr)
    arg_tms = append_self_arg(loc, name, length(args), arg_tms, env)
    call_strict(helper_def_name(name, length(args)), arg_tms, ctr)
  end

  defp lower_expr({:bif_call, _, mod, fun, args}, env, ctr) do
    lower_bif_call(mod, fun, args, env, ctr)
  end

  defp lower_expr({:ho_call, _, mod, fun, arity, data_args, fun_ir}, env, ctr) do
    {data_tms, ctr} = lower_expr_list(data_args, env, ctr)
    {fun_tm, ctr} = lower_ho_fun(fun_ir, env, ctr)
    {build_ho_call(mod, fun, arity, data_tms, fun_tm), ctr}
  end

  defp bind_scruts([], _env, acc, ctr, finish) do
    finish.(Enum.reverse(acc), ctr)
  end

  defp bind_scruts([{:var, _, name} | rest], env, acc, ctr, finish) do
    case Map.fetch(env, name) do
      {:ok, mvar} ->
        bind_scruts(rest, env, [mvar | acc], ctr, finish)

      :error ->
        {s_var, ctr} = fresh("cs", ctr)
        {body, ctr} = bind_scruts(rest, env, [s_var | acc], ctr, finish)
        {bind_val(err_term("unbound_var_#{name}"), s_var, body), ctr}
    end
  end

  defp bind_scruts([scrut | rest], env, acc, ctr, finish) do
    {scrut_tm, ctr} = lower_expr(scrut, env, ctr)
    {s_var, ctr} = fresh("cs", ctr)
    {body, ctr} = bind_scruts(rest, env, [s_var | acc], ctr, finish)
    {bind_val(scrut_tm, s_var, body), ctr}
  end

  defp lower_bif_call(:erlang, fun, args, env, ctr), do: lower_erlang_bif(fun, args, env, ctr)
  defp lower_bif_call(:maps, fun, args, env, ctr), do: lower_maps_bif(fun, args, env, ctr)
  defp lower_bif_call(Map, fun, args, env, ctr), do: lower_elixir_map_bif(fun, args, env, ctr)
  defp lower_bif_call(:lists, fun, args, env, ctr), do: lower_lists_bif(fun, args, env, ctr)
  defp lower_bif_call(Enum, fun, args, env, ctr), do: lower_elixir_enum_bif(fun, args, env, ctr)

  defp lower_erlang_bif(:+, [a], env, ctr), do: lower_unop("b_pos", a, env, ctr)
  defp lower_erlang_bif(:-, [a], env, ctr), do: lower_unop("b_neg", a, env, ctr)
  defp lower_erlang_bif(:not, [a], env, ctr), do: lower_unop("b_not", a, env, ctr)
  defp lower_erlang_bif(:abs, [a], env, ctr), do: lower_unop("b_abs", a, env, ctr)
  defp lower_erlang_bif(:+, [a, b], env, ctr), do: lower_binop("b_add", a, b, env, ctr)
  defp lower_erlang_bif(:-, [a, b], env, ctr), do: lower_binop("b_sub", a, b, env, ctr)
  defp lower_erlang_bif(:*, [a, b], env, ctr), do: lower_binop("b_mul", a, b, env, ctr)
  defp lower_erlang_bif(:div, [a, b], env, ctr), do: lower_binop("b_div", a, b, env, ctr)
  defp lower_erlang_bif(:rem, [a, b], env, ctr), do: lower_binop("b_rem", a, b, env, ctr)
  defp lower_erlang_bif(:min, [a, b], env, ctr), do: lower_binop("b_min", a, b, env, ctr)
  defp lower_erlang_bif(:max, [a, b], env, ctr), do: lower_binop("b_max", a, b, env, ctr)
  defp lower_erlang_bif(:and, [a, b], env, ctr), do: lower_binop("b_and", a, b, env, ctr)
  defp lower_erlang_bif(:or, [a, b], env, ctr), do: lower_binop("b_or", a, b, env, ctr)
  defp lower_erlang_bif(:xor, [a, b], env, ctr), do: lower_binop("b_xor", a, b, env, ctr)
  defp lower_erlang_bif(:==, [a, b], env, ctr), do: lower_binop("b_op_eq", a, b, env, ctr)
  defp lower_erlang_bif(:"=:=", [a, b], env, ctr), do: lower_binop("b_op_eq", a, b, env, ctr)
  defp lower_erlang_bif(:"/=", [a, b], env, ctr), do: lower_binop("b_op_neq", a, b, env, ctr)
  defp lower_erlang_bif(:"=/=", [a, b], env, ctr), do: lower_binop("b_op_neq", a, b, env, ctr)
  defp lower_erlang_bif(:<, [a, b], env, ctr), do: lower_binop("b_op_lt", a, b, env, ctr)
  defp lower_erlang_bif(:"=<", [a, b], env, ctr), do: lower_binop("b_op_le", a, b, env, ctr)
  defp lower_erlang_bif(:>, [a, b], env, ctr), do: lower_binop("b_op_gt", a, b, env, ctr)
  defp lower_erlang_bif(:>=, [a, b], env, ctr), do: lower_binop("b_op_ge", a, b, env, ctr)
  defp lower_erlang_bif(:is_integer, [a], env, ctr), do: lower_unop("b_is_int", a, env, ctr)
  defp lower_erlang_bif(:is_number, [a], env, ctr), do: lower_unop("b_is_int", a, env, ctr)
  defp lower_erlang_bif(:is_atom, [a], env, ctr), do: lower_unop("b_is_atom", a, env, ctr)
  defp lower_erlang_bif(:is_boolean, [a], env, ctr), do: lower_unop("b_is_bool", a, env, ctr)
  defp lower_erlang_bif(:is_pid, [a], env, ctr), do: lower_unop("b_is_pid", a, env, ctr)
  defp lower_erlang_bif(:is_reference, [a], env, ctr), do: lower_unop("b_is_ref", a, env, ctr)
  defp lower_erlang_bif(:is_tuple, [a], env, ctr), do: lower_unop("b_is_tuple", a, env, ctr)

  defp lower_erlang_bif(:is_record, [t, tag], env, ctr),
    do: lower_binop("b_is_record2", t, tag, env, ctr)

  defp lower_erlang_bif(:is_record, [t, tag, size], env, ctr),
    do: lower_triop("b_is_record3", t, tag, size, env, ctr)

  defp lower_erlang_bif(:is_list, [a], env, ctr), do: lower_unop("b_is_list", a, env, ctr)
  defp lower_erlang_bif(:is_map, [a], env, ctr), do: lower_unop("b_is_map", a, env, ctr)
  defp lower_erlang_bif(:tuple_size, [a], env, ctr), do: lower_unop("b_tuple_size", a, env, ctr)
  defp lower_erlang_bif(:length, [a], env, ctr), do: lower_unop("b_length", a, env, ctr)
  defp lower_erlang_bif(:hd, [a], env, ctr), do: lower_unop("b_hd", a, env, ctr)
  defp lower_erlang_bif(:tl, [a], env, ctr), do: lower_unop("b_tl", a, env, ctr)
  defp lower_erlang_bif(:map_size, [a], env, ctr), do: lower_unop("b_map_size", a, env, ctr)
  defp lower_erlang_bif(:element, [i, t], env, ctr), do: lower_binop("b_element", i, t, env, ctr)

  defp lower_erlang_bif(:setelement, [i, t, v], env, ctr) do
    lower_triop("b_setelement", i, t, v, env, ctr)
  end

  defp lower_erlang_bif(:is_map_key, [k, m], env, ctr),
    do: lower_binop("b_map_is_key", k, m, env, ctr)

  defp lower_erlang_bif(:map_get, [k, m], env, ctr),
    do: lower_binop("b_map_get2", k, m, env, ctr)

  defp lower_erlang_bif(:++, [a, b], env, ctr),
    do: lower_binop("b_list_append", a, b, env, ctr)

  defp lower_erlang_bif(:--, [a, b], env, ctr),
    do: lower_binop("b_list_subtract", a, b, env, ctr)

  defp lower_lists_bif(:reverse, [xs], env, ctr),
    do: lower_unop("b_lists_reverse1", xs, env, ctr)

  defp lower_lists_bif(:reverse, [xs, rest], env, ctr),
    do: lower_binop("b_lists_reverse2", xs, rest, env, ctr)

  defp lower_lists_bif(:member, [elem, xs], env, ctr),
    do: lower_binop("b_lists_member", elem, xs, env, ctr)

  defp lower_lists_bif(:append, [a, b], env, ctr),
    do: lower_binop("b_list_append", a, b, env, ctr)

  defp lower_lists_bif(:sum, [xs], env, ctr),
    do: lower_unop("b_lists_sum", xs, env, ctr)

  defp lower_lists_bif(:last, [xs], env, ctr),
    do: lower_unop("b_lists_last", xs, env, ctr)

  defp lower_lists_bif(:nth, [idx, xs], env, ctr),
    do: lower_binop("b_lists_nth", idx, xs, env, ctr)

  defp lower_lists_bif(:max, [xs], env, ctr),
    do: lower_unop("b_lists_max", xs, env, ctr)

  defp lower_lists_bif(:min, [xs], env, ctr),
    do: lower_unop("b_lists_min", xs, env, ctr)

  defp lower_lists_bif(:delete, [elem, xs], env, ctr),
    do: lower_binop("b_lists_delete", elem, xs, env, ctr)

  defp lower_elixir_enum_bif(:sum, [xs], env, ctr),
    do: lower_unop("b_enum_sum", xs, env, ctr)

  defp lower_elixir_enum_bif(:reverse, [xs], env, ctr),
    do: lower_unop("b_enum_reverse1", xs, env, ctr)

  defp lower_elixir_enum_bif(:reverse, [xs, rest], env, ctr),
    do: lower_binop("b_enum_reverse2", xs, rest, env, ctr)

  defp lower_elixir_enum_bif(:member?, [xs, elem], env, ctr),
    do: lower_binop("b_enum_member", xs, elem, env, ctr)

  defp lower_elixir_enum_bif(:__in__, [elem, xs], env, ctr),
    do: lower_binop("b_enum_in", elem, xs, env, ctr)

  defp lower_elixir_enum_bif(:count, [xs], env, ctr),
    do: lower_unop("b_enum_count1", xs, env, ctr)

  defp lower_elixir_enum_bif(:empty?, [xs], env, ctr),
    do: lower_unop("b_enum_empty", xs, env, ctr)

  defp lower_elixir_enum_bif(:min, [xs], env, ctr),
    do: lower_unop("b_enum_min", xs, env, ctr)

  defp lower_elixir_enum_bif(:max, [xs], env, ctr),
    do: lower_unop("b_enum_max", xs, env, ctr)

  defp lower_elixir_enum_bif(:concat, [a, b], env, ctr),
    do: lower_binop("b_enum_concat2", a, b, env, ctr)

  defp lower_elixir_enum_bif(:at, [xs, idx], env, ctr),
    do: lower_binop("b_enum_at2", xs, idx, env, ctr)

  defp lower_elixir_enum_bif(:at, [xs, idx, defv], env, ctr),
    do: lower_triop("b_enum_at3", xs, idx, defv, env, ctr)

  defp lower_elixir_enum_bif(:any?, [xs], env, ctr),
    do: lower_unop("b_enum_any1", xs, env, ctr)

  defp lower_elixir_enum_bif(:all?, [xs], env, ctr),
    do: lower_unop("b_enum_all1", xs, env, ctr)

  defp lower_ho_fun({:ho_local, loc, name, arity}, env, ctr) do
    {params, ctr} = fresh_list("hp", arity, ctr)
    arg_tms = append_self_arg(loc, name, arity, Enum.map(params, &{:var, &1}), env)

    call_tm =
      Enum.reduce(arg_tms, {:def, helper_def_name(name, arity)}, fn a, f -> {:app, f, a} end)

    {wrap_lams(params, call_tm), ctr}
  end

  defp lower_ho_fun({:ho_bif, _loc, mod, fun, arity}, env, ctr) do
    {params, ctr} = fresh_list("hb", arity, ctr)
    fake_args = Enum.map(params, &{:var, nil, String.to_atom(&1)})
    env2 = Map.merge(env, Map.new(params, &{String.to_atom(&1), &1}))
    {body_tm, ctr} = lower_bif_call(mod, fun, fake_args, env2, ctr)
    {wrap_lams(params, body_tm), ctr}
  end

  defp lower_ho_fun({:ho_anon, _loc, param_names, body_ir}, env, ctr) do
    {params, ctr} = fresh_list("ha", length(param_names), ctr)
    env2 = Map.merge(env, Map.new(Enum.zip(param_names, params)))
    {body_tm, ctr} = lower_expr(body_ir, env2, ctr)
    {wrap_lams(params, body_tm), ctr}
  end

  defp fresh_list(prefix, n, ctr) do
    Enum.map_reduce(1..n//1, ctr, fn _, c -> fresh(prefix, c) end)
  end

  defp build_ho_call(:lists, :foldl, 3, [acc, xs], f),
    do: app3({:def, "b_lists_foldl"}, f, acc, xs)

  defp build_ho_call(:lists, :foldr, 3, [acc, xs], f),
    do: app3({:def, "b_lists_foldr"}, f, acc, xs)

  defp build_ho_call(:lists, :map, 2, [xs], f),
    do: app2({:def, "b_lists_map"}, f, xs)

  defp build_ho_call(:lists, :filter, 2, [xs], f),
    do: app2({:def, "b_lists_filter"}, f, xs)

  defp build_ho_call(:lists, :any, 2, [xs], f),
    do: app2({:def, "b_lists_any"}, f, xs)

  defp build_ho_call(:lists, :all, 2, [xs], f),
    do: app2({:def, "b_lists_all"}, f, xs)

  defp build_ho_call(Enum, :map, 2, [xs], f),
    do: app2({:def, "b_enum_map"}, xs, f)

  defp build_ho_call(Enum, :filter, 2, [xs], f),
    do: app2({:def, "b_enum_filter"}, xs, f)

  defp build_ho_call(Enum, :reject, 2, [xs], f),
    do: app2({:def, "b_enum_reject"}, xs, f)

  defp build_ho_call(Enum, :reduce, 3, [xs, acc], f),
    do: app3({:def, "b_enum_reduce3"}, xs, acc, f)

  defp build_ho_call(Enum, :reduce, 2, [xs], f),
    do: app2({:def, "b_enum_reduce2"}, xs, f)

  defp build_ho_call(Enum, :any?, 2, [xs], f),
    do: app2({:def, "b_enum_any2"}, xs, f)

  defp build_ho_call(Enum, :all?, 2, [xs], f),
    do: app2({:def, "b_enum_all2"}, xs, f)

  defp build_ho_call(Enum, :count, 2, [xs], f),
    do: app2({:def, "b_enum_count2"}, xs, f)

  defp build_ho_call(Enum, :find, 2, [xs], f),
    do: app2({:def, "b_enum_find2"}, xs, f)

  defp build_ho_call(Enum, :find, 3, [xs, defv], f),
    do: app3({:def, "b_enum_find3"}, xs, defv, f)

  defp lower_maps_bif(:get, [k, m], env, ctr), do: lower_binop("b_map_get2", k, m, env, ctr)
  defp lower_maps_bif(:get, [k, m, d], env, ctr), do: lower_triop("b_map_get3", k, m, d, env, ctr)
  defp lower_maps_bif(:put, [k, v, m], env, ctr), do: lower_triop("b_map_put", k, v, m, env, ctr)
  defp lower_maps_bif(:is_key, [k, m], env, ctr), do: lower_binop("b_map_is_key", k, m, env, ctr)
  defp lower_maps_bif(:remove, [k, m], env, ctr), do: lower_binop("b_map_remove", k, m, env, ctr)
  defp lower_maps_bif(:size, [m], env, ctr), do: lower_unop("b_map_size", m, env, ctr)

  # Elixir Map module takes map as its first argument.
  defp lower_elixir_map_bif(:get, [m, k], env, ctr) do
    lower_triop("b_map_get3", k, m, {:atom, 0, nil}, env, ctr)
  end

  defp lower_elixir_map_bif(:get, [m, k, d], env, ctr) do
    lower_triop("b_map_get3", k, m, d, env, ctr)
  end

  defp lower_elixir_map_bif(:put, [m, k, v], env, ctr) do
    lower_triop("b_map_put", k, v, m, env, ctr)
  end

  defp lower_elixir_map_bif(:has_key?, [m, k], env, ctr) do
    lower_binop("b_map_is_key", k, m, env, ctr)
  end

  defp lower_elixir_map_bif(:delete, [m, k], env, ctr) do
    lower_binop("b_map_remove", k, m, env, ctr)
  end

  defp lower_unop(fn_name, a, env, ctr) do
    {a_tm, ctr} = lower_expr(a, env, ctr)
    {app1({:def, fn_name}, a_tm), ctr}
  end

  defp lower_binop(fn_name, a, b, env, ctr) do
    {a_tm, ctr} = lower_expr(a, env, ctr)
    {b_tm, ctr} = lower_expr(b, env, ctr)
    {app2({:def, fn_name}, a_tm, b_tm), ctr}
  end

  defp lower_triop(fn_name, a, b, c, env, ctr) do
    {a_tm, ctr} = lower_expr(a, env, ctr)
    {b_tm, ctr} = lower_expr(b, env, ctr)
    {c_tm, ctr} = lower_expr(c, env, ctr)
    {app3({:def, fn_name}, a_tm, b_tm, c_tm), ctr}
  end

  defp lower_expr_list(exprs, env, ctr) do
    Enum.map_reduce(exprs, ctr, fn e, c -> lower_expr(e, env, c) end)
  end

  defp lower_list_spine([], _env, ctr), do: {{:def, "b_nil"}, ctr}

  defp lower_list_spine([e | rest], env, ctr) do
    {h_tm, ctr} = lower_expr(e, env, ctr)
    {t_tm, ctr} = lower_list_spine(rest, env, ctr)
    {app2({:def, "b_mk_cons"}, h_tm, t_tm), ctr}
  end

  defp lower_map_updates(map_tm, [], _env, ctr), do: {map_tm, ctr}

  defp lower_map_updates(map_tm, [{tag, _, k, v} | rest], env, ctr) do
    {k_tm, ctr} = lower_expr(k, env, ctr)
    {v_tm, ctr} = lower_expr(v, env, ctr)
    helper = if tag == :map_field_exact, do: "b_map_update_exact", else: "b_map_put"
    updated = app3({:def, helper}, k_tm, v_tm, map_tm)
    lower_map_updates(updated, rest, env, ctr)
  end

  # For local calls, pass arguments that are already variables directly (so Muro's
  # structural recursion checker sees smaller variables), and strictly evaluate
  # non-variable arguments via b_bind to propagate b_err left-to-right.
  defp call_strict(def_name, arg_tms, ctr) do
    bind_non_var_args(arg_tms, [], ctr, fn final_args ->
      Enum.reduce(final_args, {:def, def_name}, fn a, f -> {:app, f, a} end)
    end)
  end

  defp bind_non_var_args([], acc, ctr, finish) do
    {finish.(Enum.reverse(acc)), ctr}
  end

  defp bind_non_var_args([{:var, _} = v | rest], acc, ctr, finish) do
    bind_non_var_args(rest, [v | acc], ctr, finish)
  end

  defp bind_non_var_args([arg | rest], acc, ctr, finish) do
    {av, ctr} = fresh("ca", ctr)
    {inner, ctr} = bind_non_var_args(rest, [{:var, av} | acc], ctr, finish)
    {bind_val(arg, av, inner), ctr}
  end

  # -- Private: Muro AST builders ---------------------------------------------

  defp int_term(n) when is_integer(n) and n >= 0 do
    app1({:def, "b_int"}, app1({:def, "bi_pos"}, encode_nat(n)))
  end

  defp int_term(n) when is_integer(n) and n < 0 do
    app1({:def, "b_int"}, app1({:def, "bi_neg"}, encode_nat(-n)))
  end

  defp atom_term(a), do: app1({:def, "b_atom"}, {:slit, Atom.to_string(a)})
  defp err_term(msg), do: app1({:def, "b_err"}, {:slit, msg})
  defp step_term(idx, val), do: app2({:def, "b_step"}, {:nat, idx}, val)
  defp call_next(next_var), do: {:app, {:var, next_var}, :one}

  defp bind_val(val_tm, var_name, body_tm) do
    app2({:def, "b_bind"}, val_tm, {:lam, :reuse, @bval_ty, var_name, body_tm})
  end

  defp match_wbool(cond_tm, ret_ty, true_tm, false_tm) do
    {:mwbool, cond_tm, "_", ret_ty, [{"wtrue", [], true_tm}, {"wfalse", [], false_tm}]}
  end

  defp match_bval_one(scrut_tm, ret_ty, hit_ctor, hit_binders, hit_tm, miss_tm) do
    branches =
      Enum.map(@bval_ctors, fn {cname, ar} ->
        if cname == hit_ctor do
          {cname, hit_binders, hit_tm}
        else
          {cname, List.duplicate("_", ar), miss_tm}
        end
      end)

    {:mdata, scrut_tm, "_", ret_ty, branches}
  end

  defp app1(f, a), do: {:app, f, a}
  defp app2(f, a, b), do: {:app, {:app, f, a}, b}
  defp app3(f, a, b, c), do: {:app, {:app, {:app, f, a}, b}, c}

  defp fresh(prefix, ctr), do: {"v_#{prefix}_#{ctr}", ctr + 1}

  # -- Private: surface Muro formatter for --print-muro -----------------------

  defp format_clause_comments(clauses) do
    clauses
    |> Enum.sort_by(fn {{cb, idx}, _} -> {cb_order(cb), idx} end)
    |> Enum.map_join("\n", fn {{cb, idx}, info} ->
      "-- #{cb}/#{info.arity} clause #{idx}: #{info.file}:#{info.line}"
    end)
  end

  defp cb_order(:init), do: 0
  defp cb_order(:handle_call), do: 1
  defp cb_order(:handle_cast), do: 2
  defp cb_order(:handle_info), do: 3
  defp cb_order(:terminate), do: 4
  defp cb_order(:code_change), do: 5

  defp format_def(%{name: name, mode: mode, type: ty, body: body}) do
    "def #{name} : #{mode} #{fmt_named(ty, :none)} :=\n  #{fmt_named(body, :none)}"
  end

  defp fmt_named(:typ, _), do: "Type"
  defp fmt_named(:nat, _), do: "Nat"
  defp fmt_named(:ze, _), do: "0"
  defp fmt_named({:nat, n}, _), do: Integer.to_string(n)
  defp fmt_named(:unit, _), do: "Unit"
  defp fmt_named(:one, _), do: "tt"
  defp fmt_named(:empty, _), do: "Empty"
  defp fmt_named(:string, _), do: "String"
  defp fmt_named({:slit, bin}, _), do: Print.quote_string(bin)
  defp fmt_named(:i64, _), do: "I64"
  defp fmt_named({:var, x}, _), do: x
  defp fmt_named({:def, n}, _), do: n

  defp fmt_named({:word, :bool, []}, _), do: "WBool"
  defp fmt_named({:word, true, []}, _), do: "wtrue"
  defp fmt_named({:word, false, []}, _), do: "wfalse"

  defp fmt_named({:word, {:of, :i64}, [arg]}, prec) do
    wrap(prec, :app, "toI64 #{fmt_named(arg, :app)}")
  end

  defp fmt_named({:pi, q, a, x, b}, prec) do
    wrap(
      prec,
      :arrow,
      "Π (#{qty_mark(q)}#{x} : #{fmt_named(a, :none)}) → #{fmt_named(b, :arrow)}"
    )
  end

  defp fmt_named({:lam, q, a, x, body}, prec) do
    wrap(
      prec,
      :arrow,
      "λ (#{qty_mark(q)}#{x} : #{fmt_named(a, :none)}) → #{fmt_named(body, :arrow)}"
    )
  end

  defp fmt_named({:app, f, a}, prec) do
    {h, args} = spine_named(f, [a])
    printed = Enum.map_join([h | args], " ", &fmt_named(&1, :app))
    wrap(prec, :app, printed)
  end

  defp fmt_named({tag, e, x, p, bs}, prec) when tag in [:mdata, :mwbool, :mopt] do
    arms =
      Enum.map_join(bs, " ", fn {cname, binders, body} ->
        bstr = if binders == [], do: "", else: " " <> Enum.join(binders, " ")
        "| #{cname}#{bstr} => #{fmt_named(body, :arm)}"
      end)

    motive = "(λ #{x} → #{fmt_named(p, :none)})"
    text = "match #{fmt_named(e, :app)} motive #{motive} #{arms}"
    wrap(prec, :match, text)
  end

  defp spine_named({:app, f, a}, acc), do: spine_named(f, [a | acc])
  defp spine_named(h, acc), do: {h, acc}

  defp qty_mark(:reuse), do: "+ "
  defp qty_mark(:erased), do: "- "
  defp qty_mark(:linear), do: "%1 "
  defp qty_mark(_), do: ""

  defp wrap(:none, _, s), do: s
  defp wrap(:arm, :match, s), do: "(#{s})"
  defp wrap(:arm, _, s), do: s
  defp wrap(:arrow, :arrow, s), do: s
  defp wrap(:arrow, :app, s), do: s
  defp wrap(:arrow, :match, s), do: "(#{s})"
  defp wrap(:app, _, s), do: "(#{s})"
  defp wrap(_, _, s), do: "(#{s})"

  # -- Effects, self, and suspending calls ------------------------------------
  #
  # Pure callbacks still lower through `lower_expr` and `b_step`. Sends, casts,
  # and timers become a list of `{:muro_fx, ...}` tuples beside the value.
  # `GenServer.call/2` splits the callback. Effects queued before the call ride
  # on `b_suspend`. The continuation is a separate definition: it receives the
  # reply and every other value it uses, and it does not mention effect-list
  # binders from outside that definition. The explorer resumes it as a later
  # transition. Nothing here performs a BEAM side effect.

  defp build_lowered(mod_ir, cc_ir, fuel) do
    info_ir = Map.get(mod_ir, :handle_info)
    term_ir = Map.get(mod_ir, :terminate)
    uses_from? = Map.get(mod_ir.handle_call, :uses_from?, false)
    call_arity = if uses_from?, do: 3, else: 2

    roles =
      [
        {:init, mod_ir.init, "beam_init", 1},
        {:handle_call, mod_ir.handle_call, "beam_handle_call", call_arity},
        {:handle_cast, mod_ir.handle_cast, "beam_handle_cast", 2}
      ] ++
        if(is_nil(info_ir), do: [], else: [{:handle_info, info_ir, "beam_handle_info", 2}]) ++
        if(is_nil(term_ir), do: [], else: [{:terminate, term_ir, "beam_terminate", 2}]) ++
        if(is_nil(cc_ir), do: [], else: [{:code_change, cc_ir, "beam_code_change", 3}])

    helpers0 = Map.new(mod_ir.helpers, &{{&1.name, &1.arity}, &1})
    metas0 = saturate(initial_metas(roles, helpers0))
    Enum.each(roles, fn {_, fn_ir, _, _} -> refuse_fn_guards(fn_ir, metas0) end)
    Enum.each(helpers0, fn {_, fn_ir} -> refuse_fn_guards(fn_ir, metas0) end)
    Enum.each(roles, fn {_, fn_ir, _, _} -> refuse_fn_effectful_ho(fn_ir, metas0) end)
    Enum.each(helpers0, fn {_, fn_ir} -> refuse_fn_effectful_ho(fn_ir, metas0) end)
    refuse_init_sync(mod_ir.init, metas0)
    if not is_nil(term_ir), do: refuse_terminate_sync(term_ir, metas0)

    helpers1 =
      Map.new(helpers0, fn {key, fn_ir} ->
        {key, inline_fn(fn_ir, helpers0, metas0, [key])}
      end)

    roles1 =
      Enum.map(roles, fn {role, fn_ir, def_name, arity} ->
        {role, inline_fn(fn_ir, helpers0, metas0, []), def_name, arity}
      end)

    metas1 = saturate(initial_metas(roles1, helpers1))
    Process.put(:muro_beam_helpers, metas1)
    Process.put(:muro_beam_conts, [])
    Process.put(:muro_beam_cont_id, 0)

    helper_defs =
      mod_ir.helpers
      |> Enum.map(fn h -> Map.fetch!(helpers1, {h.name, h.arity}) end)
      |> Enum.flat_map(fn h ->
        meta = Map.fetch!(metas1, {h.name, h.arity})

        cond do
          meta.sync? -> []
          meta.effect? -> [lower_helper_fx(h, meta.self?)]
          meta.self? -> [lower_helper_self(h)]
          true -> [lower_helper(h)]
        end
      end)

    cb_defs =
      Enum.map(roles1, fn {role, fn_ir, def_name, arity} ->
        emit_callback(fn_ir, def_name, arity, Map.fetch!(metas1, {:cb, role}))
      end)

    cont_defs = Enum.reverse(Process.get(:muro_beam_conts, []))
    user_defs = helper_defs ++ cb_defs ++ cont_defs
    named_book = runtime_book() ++ user_defs

    with :ok <- check_lowered_book(mod_ir, named_book, fuel),
         {:ok, db_book} <- Ast.book_to_db(named_book) do
      self_params =
        Map.new(roles1, fn {role, _, _, _} ->
          {role, Map.fetch!(metas1, {:cb, role}).self?}
        end)

      {:ok,
       %{
         module: mod_ir.module,
         file: mod_ir.file,
         input_format: Map.get(mod_ir, :input_format, :core_v1),
         input_ast: Map.get(mod_ir, :input_ast, :c_module),
         has_code_change?: not is_nil(cc_ir),
         code_change_exported?: Map.get(mod_ir, :code_change_exported?, false),
         has_handle_info?: not is_nil(info_ir),
         has_terminate?: not is_nil(term_ir),
         uses_from?: uses_from?,
         uses_effects?: Enum.any?(metas1, fn {_, meta} -> meta.effect? end),
         suspends?: Enum.any?(metas1, fn {_, meta} -> meta.call_sync? end),
         uses_ops?: Enum.any?(metas1, fn {_, meta} -> meta.op_sync? end),
         passes_self?: Enum.any?(self_params, fn {_, self?} -> self? end),
         may_extended?: any_extended?(roles1, helpers1),
         self_params: self_params,
         named_book: named_book,
         user_defs: user_defs,
         db_book: db_book,
         clauses: build_clause_map(mod_ir, cc_ir)
       }}
    end
  end

  defp emit_callback(fn_ir, def_name, arity, meta) do
    cond do
      meta.sync? -> lower_callback_cps(fn_ir, def_name, arity, meta.self?)
      meta.effect? -> lower_callback_fx(fn_ir, def_name, arity, meta.self?)
      meta.self? -> lower_callback_self(fn_ir, def_name, arity)
      true -> lower_callback(fn_ir, def_name, arity)
    end
  end

  defp callback_frame(fn_ir, arity, pass_self?) do
    arg_vars = for i <- 0..(arity - 1)//1, do: "arg#{i}"
    env = Map.new(Enum.zip(fn_ir.params, arg_vars))
    env = if pass_self?, do: Map.put(env, :"$self", "self"), else: env
    lams = if pass_self?, do: ["self" | arg_vars], else: arg_vars
    {arg_vars, env, lams}
  end

  defp lower_callback_self(fn_ir, def_name, arity) do
    {arg_vars, env, lams} = callback_frame(fn_ir, arity, true)

    {body, _} =
      compile_clauses(fn_ir.clauses, arg_vars, env, @bstep_ty, :callback, "function_clause", 0)

    %{
      name: def_name,
      mode: :run,
      type: fun_type(lams, @bstep_ty),
      body: wrap_lams(lams, body)
    }
  end

  defp lower_callback_fx(fn_ir, def_name, arity, pass_self?) do
    {arg_vars, env, lams} = callback_frame(fn_ir, arity, pass_self?)
    Process.put(:muro_beam_clause, 0)

    {body, _} =
      compile_clauses(
        fn_ir.clauses,
        arg_vars,
        env,
        @bstep_ty,
        :callback_fx,
        "function_clause",
        0
      )

    %{
      name: def_name,
      mode: :run,
      type: fun_type(lams, @bstep_ty),
      body: wrap_lams(lams, body)
    }
  end

  defp lower_callback_cps(fn_ir, def_name, arity, pass_self?) do
    {arg_vars, env, lams} = callback_frame(fn_ir, arity, pass_self?)
    Process.put(:muro_beam_clause, 0)

    {body, _} =
      compile_clauses(
        fn_ir.clauses,
        arg_vars,
        env,
        @bstep_ty,
        :callback_step,
        "function_clause",
        0
      )

    %{
      name: def_name,
      mode: :run,
      type: fun_type(lams, @bstep_ty),
      body: wrap_lams(lams, body)
    }
  end

  defp lower_helper_self(fn_ir) do
    arg_vars = for i <- 0..(fn_ir.arity - 1)//1, do: "arg#{i}"
    lams = arg_vars ++ ["self"]
    env = Map.new(Enum.zip(fn_ir.params, arg_vars)) |> Map.put(:"$self", "self")

    {body, _} =
      compile_clauses(fn_ir.clauses, arg_vars, env, @bval_ty, :helper, "function_clause", 0)

    %{
      name: helper_def_name(fn_ir.name, fn_ir.arity),
      mode: :run,
      type: fun_type(lams, @bval_ty),
      body: wrap_lams(lams, body)
    }
  end

  defp lower_helper_fx(fn_ir, pass_self?) do
    arg_vars = for i <- 0..(fn_ir.arity - 1)//1, do: "arg#{i}"
    lams = if pass_self?, do: arg_vars ++ ["self"], else: arg_vars
    env = Map.new(Enum.zip(fn_ir.params, arg_vars))
    env = if pass_self?, do: Map.put(env, :"$self", "self"), else: env

    {body, _} =
      compile_clauses(fn_ir.clauses, arg_vars, env, @bval_ty, :fx, "function_clause", 0)

    %{
      name: helper_def_name(fn_ir.name, fn_ir.arity),
      mode: :run,
      type: fun_type(lams, @bval_ty),
      body: wrap_lams(lams, body)
    }
  end

  defp finish_clause_body(:callback, clause, env, ctr) do
    {body_tm, ctr1} = lower_expr(clause.body, env, ctr)
    {step_term(clause.index, body_tm), ctr1}
  end

  defp finish_clause_body(kind, clause, env, ctr) when kind in [:helper, :expr] do
    lower_expr(clause.body, env, ctr)
  end

  defp finish_clause_body(:fx, clause, env, ctr) do
    lower_fx(clause.body, env, ctr)
  end

  defp finish_clause_body(:callback_fx, clause, env, ctr) do
    Process.put(:muro_beam_clause, clause.index)
    wrap_step_fx(clause.index, clause.body, env, ctr)
  end

  defp finish_clause_body(:callback_step, clause, env, ctr) do
    Process.put(:muro_beam_clause, clause.index)

    cps_expr(clause.body, env, [], ctr, fn v, f, ctr1 ->
      {step_fx_term(clause.index, {:var, v}, {:var, f}), ctr1}
    end)
  end

  defp finish_clause_body(:step, clause, env, ctr) do
    case Process.get(:muro_beam_step_k) do
      nil ->
        throw(
          {:beam_refuse,
           "#{clause.file}:#{clause.line}: internal error: missing case continuation"}
        )

      k ->
        cps_expr(clause.body, env, step_pending(), ctr, k)
    end
  end

  defp finish_clause_err(:callback, clause, err_tm), do: step_term(clause.index, err_tm)

  defp finish_clause_err(kind, clause, err_tm) when kind in [:callback_fx, :callback_step] do
    step_fx_term(clause.index, err_tm, {:def, "b_nil"})
  end

  defp finish_clause_err(:step, _clause, err_tm) do
    step_fx_term(clause_idx(), err_tm, append_fx_term(step_pending()))
  end

  defp finish_clause_err(:fx, _clause, err_tm), do: fx_pair(err_tm, {:def, "b_nil"})
  defp finish_clause_err(_kind, _clause, err_tm), do: err_tm

  defp wrap_step_fx(idx, body, env, ctr) do
    {pair, ctr} = lower_fx(body, env, ctr)
    {vv, ctr} = fresh("vv", ctr)
    {fv, ctr} = fresh("fv", ctr)

    term =
      unpair_step(
        idx,
        {:def, "b_nil"},
        pair,
        vv,
        fv,
        step_fx_term(idx, {:var, vv}, {:var, fv})
      )

    {term, ctr}
  end

  defp initial_metas(roles, helpers) do
    cbs = Map.new(roles, fn {role, fn_ir, _, _} -> {{:cb, role}, analyze_fn(fn_ir)} end)
    hs = Map.new(helpers, fn {key, fn_ir} -> {key, analyze_fn(fn_ir)} end)
    Map.merge(cbs, hs)
  end

  defp analyze_fn(fn_ir) do
    Enum.reduce(fn_ir.clauses, empty_flags(), fn clause, acc ->
      acc
      |> merge_flags(analyze_node(clause.guard, empty_flags()))
      |> merge_flags(analyze_node(clause.body, empty_flags()))
    end)
  end

  defp empty_flags,
    do: %{
      effect?: false,
      sync?: false,
      call_sync?: false,
      op_sync?: false,
      self?: false,
      calls: []
    }

  defp merge_flags(a, b) do
    call_sync? = a.call_sync? or b.call_sync?
    op_sync? = a.op_sync? or b.op_sync?

    %{
      effect?: a.effect? or b.effect?,
      call_sync?: call_sync?,
      op_sync?: op_sync?,
      sync?: call_sync? or op_sync?,
      self?: a.self? or b.self?,
      calls: b.calls ++ a.calls
    }
  end

  defp saturate(map), do: saturate(map, map)

  defp saturate(orig, cur) do
    next =
      Map.new(cur, fn {key, meta} ->
        extra =
          Enum.reduce(Map.fetch!(orig, key).calls, meta, fn call, acc ->
            case Map.get(cur, call) do
              nil ->
                acc

              other ->
                call_sync? = acc.call_sync? or other.call_sync?
                op_sync? = acc.op_sync? or other.op_sync?

                %{
                  acc
                  | effect?: acc.effect? or other.effect?,
                    call_sync?: call_sync?,
                    op_sync?: op_sync?,
                    sync?: call_sync? or op_sync?,
                    self?: acc.self? or other.self?
                }
            end
          end)

        {key, extra}
      end)

    if next == cur, do: cur, else: saturate(orig, next)
  end

  defp analyze_node({:effect, _, :call, args}, acc) do
    %{walk_nodes(args, acc) | call_sync?: true, sync?: true}
  end

  defp analyze_node({:effect, _, kind, args}, acc)
       when kind in @world_ops or kind == :exit1 do
    %{walk_nodes(args, acc) | op_sync?: true, sync?: true}
  end

  defp analyze_node({:effect, _, _kind, args}, acc) do
    %{walk_nodes(args, acc) | effect?: true}
  end

  defp analyze_node({:self, _}, acc), do: %{acc | self?: true}

  defp analyze_node({:local_call, _, name, args}, acc) do
    acc = %{acc | calls: [{name, length(args)} | acc.calls]}
    walk_nodes(args, acc)
  end

  defp analyze_node({:ho_call, _, _mod, _fun, _arity, data_args, fun_ir}, acc) do
    acc = walk_nodes(data_args, acc)
    analyze_node(fun_ir, acc)
  end

  defp analyze_node({:ho_local, _, name, arity}, acc) do
    %{acc | calls: [{name, arity} | acc.calls]}
  end

  defp analyze_node({:ho_anon, _, _params, body}, acc) do
    analyze_node(body, acc)
  end

  defp analyze_node({:ho_bif, _, _mod, _fun, _arity}, acc), do: acc

  defp analyze_node({tag, _, scruts, clauses}, acc) when tag in [:case, :inline_case] do
    acc = walk_nodes(scruts, acc)

    Enum.reduce(clauses, acc, fn clause, acc ->
      acc
      |> then(&analyze_node(clause.guard, &1))
      |> then(&analyze_node(clause.body, &1))
    end)
  end

  defp analyze_node(node, acc) when is_tuple(node) do
    walk_nodes(Tuple.to_list(node), acc)
  end

  defp analyze_node(_, acc), do: acc

  defp walk_nodes(nodes, acc) when is_list(nodes) do
    Enum.reduce(nodes, acc, &walk_child/2)
  end

  defp walk_child(child, acc) when is_tuple(child), do: analyze_node(child, acc)
  defp walk_child(child, acc) when is_list(child), do: walk_nodes(child, acc)
  defp walk_child(_, acc), do: acc

  defp refuse_fn_guards(fn_ir, metas) do
    Enum.each(fn_ir.clauses, fn clause ->
      flags = analyze_node(clause.guard, empty_flags())

      bad_call =
        Enum.any?(flags.calls, fn key ->
          case Map.get(metas, key) do
            %{effect?: effect?, sync?: sync?, self?: self?} -> effect? or sync? or self?
            _ -> false
          end
        end)

      if flags.effect? or flags.sync? or flags.self? or bad_call do
        throw(
          {:beam_refuse,
           "#{clause.file}:#{clause.line}: effects and GenServer.call/2 inside a guard are not supported"}
        )
      end
    end)
  end

  defp refuse_effectful_guard(guard) do
    flags = analyze_node(guard, empty_flags())
    metas = Process.get(:muro_beam_helpers) || %{}

    bad_call =
      Enum.any?(flags.calls, fn key ->
        case Map.get(metas, key) do
          %{effect?: effect?, sync?: sync?, self?: self?} -> effect? or sync? or self?
          _ -> false
        end
      end)

    if flags.effect? or flags.sync? or flags.self? or bad_call do
      throw(
        {:beam_refuse,
         "#{format_ir_loc(node_loc(guard))}: GenServer.call/2 or send inside a guard is not supported"}
      )
    end
  end

  defp refuse_fn_effectful_ho(fn_ir, metas) do
    Enum.each(fn_ir.clauses, fn clause ->
      refuse_effectful_ho_node(clause.guard, metas)
      refuse_effectful_ho_node(clause.body, metas)
    end)
  end

  defp refuse_effectful_ho_node({:ho_call, _loc, mod, fun, arity, data_args, fun_ir}, metas) do
    ho_label = "#{Reader.format_module(mod)}:#{fun}/#{arity}"

    case fun_ir do
      {:ho_local, floc, name, a} ->
        case Map.get(metas, {name, a}) do
          %{effect?: effect?, sync?: sync?} when effect? or sync? ->
            throw(
              {:beam_refuse,
               "#{format_ir_loc(floc)}: effectful callback #{name}/#{a} in #{ho_label} is not supported"}
            )

          _ ->
            :ok
        end

      {:ho_anon, floc, _params, body} ->
        flags = analyze_node(body, empty_flags())

        bad_call? =
          Enum.any?(flags.calls, fn key ->
            case Map.get(metas, key) do
              %{effect?: effect?, sync?: sync?} -> effect? or sync?
              _ -> false
            end
          end)

        if flags.effect? or flags.sync? or bad_call? do
          throw(
            {:beam_refuse,
             "#{format_ir_loc(floc)}: effectful callback in #{ho_label} is not supported"}
          )
        end

        refuse_effectful_ho_node(body, metas)

      {:ho_bif, _, _, _, _} ->
        :ok
    end

    Enum.each(data_args, &refuse_effectful_ho_node(&1, metas))
  end

  defp refuse_effectful_ho_node({tag, _, scruts, clauses}, metas)
       when tag in [:case, :inline_case] do
    Enum.each(scruts, &refuse_effectful_ho_node(&1, metas))

    Enum.each(clauses, fn clause ->
      refuse_effectful_ho_node(clause.guard, metas)
      refuse_effectful_ho_node(clause.body, metas)
    end)
  end

  defp refuse_effectful_ho_node(node, metas) when is_tuple(node) do
    node |> Tuple.to_list() |> Enum.each(&refuse_effectful_ho_child(&1, metas))
  end

  defp refuse_effectful_ho_node(_, _metas), do: :ok

  defp refuse_effectful_ho_child(child, metas) when is_tuple(child),
    do: refuse_effectful_ho_node(child, metas)

  defp refuse_effectful_ho_child(child, metas) when is_list(child),
    do: Enum.each(child, &refuse_effectful_ho_child(&1, metas))

  defp refuse_effectful_ho_child(_, _metas), do: :ok

  defp refuse_init_sync(init_ir, metas) do
    if Map.fetch!(metas, {:cb, :init}).call_sync? do
      loc =
        Enum.find_value(init_ir.clauses, %{file: init_ir.file, line: init_ir.line}, fn clause ->
          find_sync_loc(clause.body, metas)
        end)

      throw(
        {:beam_refuse, "#{format_ir_loc(loc)}: GenServer.call/2 inside init/1 is not supported"}
      )
    end
  end

  defp refuse_terminate_sync(term_ir, metas) do
    if Map.fetch!(metas, {:cb, :terminate}).call_sync? do
      loc =
        Enum.find_value(term_ir.clauses, %{file: term_ir.file, line: term_ir.line}, fn clause ->
          find_sync_loc(clause.body, metas)
        end)

      throw(
        {:beam_refuse,
         "#{format_ir_loc(loc)}: GenServer.call/2 inside terminate/2 is not supported"}
      )
    end
  end

  defp find_sync_loc({:effect, loc, :call, _args}, _metas), do: loc

  defp find_sync_loc({:local_call, loc, name, args}, metas) do
    case Map.get(metas, {name, length(args)}) do
      %{call_sync?: true} -> loc
      _ -> find_sync_loc_list(args, metas)
    end
  end

  defp find_sync_loc({tag, _, scruts, clauses}, metas) when tag in [:case, :inline_case] do
    find_sync_loc_list(scruts, metas) ||
      Enum.find_value(clauses, fn clause ->
        find_sync_loc(clause.guard, metas) || find_sync_loc(clause.body, metas)
      end)
  end

  defp find_sync_loc(node, metas) when is_tuple(node) do
    find_sync_loc_list(Tuple.to_list(node), metas)
  end

  defp find_sync_loc(_, _metas), do: nil

  defp find_sync_loc_list(nodes, metas) when is_list(nodes) do
    Enum.find_value(nodes, fn
      child when is_tuple(child) -> find_sync_loc(child, metas)
      child when is_list(child) -> find_sync_loc_list(child, metas)
      _ -> nil
    end)
  end

  defp inline_fn(fn_ir, helpers, metas, stack) do
    %{
      fn_ir
      | clauses:
          Enum.map(fn_ir.clauses, fn clause ->
            %{
              clause
              | guard: inline_node(clause.guard, helpers, metas, stack),
                body: inline_node(clause.body, helpers, metas, stack)
            }
          end)
    }
  end

  defp inline_node({:local_call, loc, name, args}, helpers, metas, stack) do
    args = Enum.map(args, &inline_node(&1, helpers, metas, stack))
    key = {name, length(args)}

    case Map.get(metas, key) do
      %{sync?: true} = meta ->
        if key in stack do
          op_desc =
            if meta.call_sync?,
              do: "GenServer.call/2",
              else: "process primitive (monitor/link/exit/process_flag/whereis)"

          throw({:beam_sync_cycle, name, length(args), loc, op_desc})
        end

        helper = Map.fetch!(helpers, key)

        clauses =
          Enum.map(helper.clauses, fn clause ->
            %{
              clause
              | guard: inline_node(clause.guard, helpers, metas, [key | stack]),
                body: inline_node(clause.body, helpers, metas, [key | stack])
            }
          end)

        {:inline_case, loc, args, clauses}

      _ ->
        {:local_call, loc, name, args}
    end
  end

  defp inline_node({tag, loc, scruts, clauses}, helpers, metas, stack)
       when tag in [:case, :inline_case] do
    {tag, loc, Enum.map(scruts, &inline_node(&1, helpers, metas, stack)),
     Enum.map(clauses, fn clause ->
       %{
         clause
         | guard: inline_node(clause.guard, helpers, metas, stack),
           body: inline_node(clause.body, helpers, metas, stack)
       }
     end)}
  end

  defp inline_node(node, helpers, metas, stack) when is_tuple(node) do
    node
    |> Tuple.to_list()
    |> Enum.map(&inline_child(&1, helpers, metas, stack))
    |> List.to_tuple()
  end

  defp inline_node(other, _helpers, _metas, _stack), do: other

  defp inline_child(child, helpers, metas, stack) when is_tuple(child) do
    inline_node(child, helpers, metas, stack)
  end

  defp inline_child(child, helpers, metas, stack) when is_list(child) do
    Enum.map(child, &inline_child(&1, helpers, metas, stack))
  end

  defp inline_child(other, _helpers, _metas, _stack), do: other

  defp any_extended?(roles, helpers) do
    Enum.any?(roles, fn {role, fn_ir, _def_name, _arity} ->
      role != :terminate and
        Enum.any?(fn_ir.clauses, fn clause ->
          extended_tail?(clause.body, role, helpers, MapSet.new(), %{})
        end)
    end)
  end

  defp extended_tail?({:let, _loc, [v], rhs, body}, role, helpers, seen, let_env) do
    extended_tail?(body, role, helpers, seen, Map.put(let_env, v, rhs))
  end

  defp extended_tail?({:let, _loc, vars, _rhs, body}, role, helpers, seen, let_env) do
    extended_tail?(body, role, helpers, seen, Map.drop(let_env, vars))
  end

  defp extended_tail?({:seq, _loc, _e1, e2}, role, helpers, seen, let_env) do
    extended_tail?(e2, role, helpers, seen, let_env)
  end

  defp extended_tail?({:values, _loc, [single]}, role, helpers, seen, let_env) do
    extended_tail?(single, role, helpers, seen, let_env)
  end

  defp extended_tail?({tag, _loc, _scruts, clauses}, role, helpers, seen, let_env)
       when tag in [:case, :inline_case] do
    Enum.any?(clauses, fn clause ->
      case clause.body do
        {:runtime_err, _, _} ->
          false

        body ->
          bound = pat_var_names(clause.patterns)
          extended_tail?(body, role, helpers, seen, Map.drop(let_env, bound))
      end
    end)
  end

  defp extended_tail?({:local_call, _loc, name, args}, role, helpers, seen, _let_env) do
    key = {name, length(args)}

    if MapSet.member?(seen, key) do
      false
    else
      case Map.get(helpers, key) do
        nil ->
          false

        helper ->
          seen1 = MapSet.put(seen, key)

          Enum.any?(helper.clauses, fn clause ->
            extended_tail?(clause.body, role, helpers, seen1, %{})
          end)
      end
    end
  end

  defp extended_tail?({:var, _loc, v}, role, helpers, seen, let_env) do
    case Map.fetch(let_env, v) do
      {:ok, rhs} -> extended_tail?(rhs, role, helpers, seen, Map.delete(let_env, v))
      :error -> false
    end
  end

  defp extended_tail?({:tuple, _, [{:atom, _, :reply}, _, _, _]}, :handle_call, _, _, _),
    do: true

  defp extended_tail?({:tuple, _, [{:atom, _, :stop}, _, _, _]}, :handle_call, _, _, _),
    do: true

  defp extended_tail?({:tuple, _, [{:atom, _, :stop}, _, _]}, role, _, _, _)
       when role in [:handle_call, :handle_cast, :handle_info],
       do: true

  defp extended_tail?({:tuple, _, [{:atom, _, :noreply}, _, _]}, role, _, _, _)
       when role in [:handle_cast, :handle_info],
       do: true

  defp extended_tail?(_, _role, _helpers, _seen, _let_env), do: false

  defp pat_var_names(pats) when is_list(pats), do: Enum.flat_map(pats, &pat_var_names/1)
  defp pat_var_names({:var, _, name}), do: [name]
  defp pat_var_names({:alias, _, v, p}), do: pat_var_names(v) ++ pat_var_names(p)
  defp pat_var_names({:cons, _, h, t}), do: pat_var_names(h) ++ pat_var_names(t)
  defp pat_var_names({:tuple, _, es}), do: pat_var_names(es)

  defp pat_var_names({:map, _, fs}) do
    Enum.flat_map(fs, fn {:map_field_exact, _, _k, v} -> pat_var_names(v) end)
  end

  defp pat_var_names(_), do: []

  defp helper_meta(key) do
    case Process.get(:muro_beam_helpers) do
      nil -> nil
      map -> Map.get(map, key)
    end
  end

  defp needs_fx?(expr) do
    flags = analyze_node(expr, empty_flags())
    flags.effect? or Enum.any?(flags.calls, &helper_flag?(&1, :effect?))
  end

  defp has_sync?(expr) do
    flags = analyze_node(expr, empty_flags())
    flags.sync? or Enum.any?(flags.calls, &helper_flag?(&1, :sync?))
  end

  defp helper_flag?(key, flag) do
    case helper_meta(key) do
      nil -> false
      meta -> Map.get(meta, flag, false)
    end
  end

  defp append_self_arg(loc, name, arity, arg_tms, env) do
    case helper_meta({name, arity}) do
      %{self?: true, sync?: false} ->
        case Map.fetch(env, :"$self") do
          {:ok, mvar} ->
            arg_tms ++ [{:var, mvar}]

          :error ->
            throw(
              {:beam_refuse,
               "#{format_ir_loc(loc)}: self/0 is not available for #{name}/#{arity}"}
            )
        end

      _ ->
        arg_tms
    end
  end

  defp lower_fx(expr, env, ctr) do
    if needs_fx?(expr) do
      lower_fx_real(expr, env, ctr)
    else
      {tm, ctr} = lower_expr(expr, env, ctr)
      {fx_pair(tm, {:def, "b_nil"}), ctr}
    end
  end

  defp lower_fx_real({:effect, loc, :call, _args}, _env, _ctr) do
    throw({:beam_refuse, "#{format_ir_loc(loc)}: GenServer.call/2 must suspend the callback"})
  end

  defp lower_fx_real({:effect, loc, kind, _args}, _env, _ctr)
       when kind in @world_ops or kind == :exit1 do
    throw(
      {:beam_refuse,
       "#{format_ir_loc(loc)}: #{effect_label(kind)} must run in a callback continuation"}
    )
  end

  defp lower_fx_real({:effect, _loc, kind, args}, env, ctr) do
    chain_fx(args, env, ctr, fn vars, ctr ->
      val = effect_value(kind, vars)
      fx = app2({:def, "b_mk_cons"}, muro_fx_tuple(kind, vars), {:def, "b_nil"})
      {fx_pair(val, fx), ctr}
    end)
  end

  defp lower_fx_real({:let, _, [v], {:var, _, src}, body}, env, ctr) do
    case Map.fetch(env, src) do
      {:ok, mvar} -> lower_fx(body, Map.put(env, v, mvar), ctr)
      :error -> lower_fx(body, Map.put(env, v, "missing"), ctr)
    end
  end

  defp lower_fx_real({:let, _, [v], arg, body}, env, ctr) do
    {arg_pair, ctr} = lower_fx(arg, env, ctr)
    {vv, ctr} = fresh("let", ctr)
    {body_pair, ctr} = lower_fx(body, Map.put(env, v, vv), ctr)
    {seq_fx(arg_pair, vv, body_pair), ctr}
  end

  defp lower_fx_real({:let, _, [], arg, body}, env, ctr) do
    {arg_pair, ctr} = lower_fx(arg, env, ctr)
    {vv, ctr} = fresh("let0", ctr)
    {body_pair, ctr} = lower_fx(body, env, ctr)
    {seq_fx(arg_pair, vv, body_pair), ctr}
  end

  defp lower_fx_real({:let, loc, vars, arg, body}, env, ctr) when length(vars) >= 2 do
    {arg_pair, ctr} = lower_fx(arg, env, ctr)
    {pack, ctr} = fresh("mv", ctr)
    {fail_k, ctr} = fresh("mvf", ctr)
    fail_ty = {:pi, :affine, @unit_ty, "_", @bval_ty}
    tuple_pat = {:tuple, loc, Enum.map(vars, &{:var, loc, &1})}

    {cont, ctr} =
      compile_pat(tuple_pat, pack, env, fail_k, @bval_ty, ctr, fn env1, ctr1 ->
        lower_fx(body, env1, ctr1)
      end)

    wrapped =
      app2(
        {:def, "b_try_val"},
        {:lam, :affine, @unit_ty, "_u", fx_pair(err_term("badmatch"), {:def, "b_nil"})},
        {:lam, :reuse, fail_ty, fail_k, cont}
      )

    {seq_fx(arg_pair, pack, wrapped), ctr}
  end

  defp lower_fx_real({:seq, _, e1, e2}, env, ctr) do
    {p1, ctr} = lower_fx(e1, env, ctr)
    {unused, ctr} = fresh("seq", ctr)
    {p2, ctr} = lower_fx(e2, env, ctr)
    {seq_fx(p1, unused, p2), ctr}
  end

  defp lower_fx_real({:try_guard, _, inner}, env, ctr) do
    {pair, ctr} = lower_fx(inner, env, ctr)
    {vv, ctr} = fresh("tg", ctr)
    caught = fx_pair(app1({:def, "b_catch_false"}, {:var, vv}), {:def, "b_nil"})
    {seq_fx(pair, vv, caught), ctr}
  end

  defp lower_fx_real({tag, _, scruts, clauses}, env, ctr) when tag in [:case, :inline_case] do
    default_err = case_default_err(tag, scruts)

    chain_fx(scruts, env, ctr, fn vars, ctr ->
      compile_clauses(clauses, vars, env, @bval_ty, :fx, default_err, ctr)
    end)
  end

  defp lower_fx_real({:local_call, loc, name, args}, env, ctr) do
    key = {name, length(args)}
    meta = helper_meta(key)

    if meta && meta.sync? do
      throw(
        {:beam_refuse,
         "#{format_ir_loc(loc)}: GenServer.call/2 inside local helper #{name}/#{length(args)} was not inlined"}
      )
    end

    chain_fx(args, env, ctr, fn vars, ctr ->
      arg_tms = Enum.map(vars, &{:var, &1})
      arg_tms = append_self_arg(loc, name, length(args), arg_tms, env)
      {call, ctr} = call_strict(helper_def_name(name, length(args)), arg_tms, ctr)

      if meta && meta.effect? do
        {call, ctr}
      else
        {fx_pair(call, {:def, "b_nil"}), ctr}
      end
    end)
  end

  defp lower_fx_real({:tuple, _, elems}, env, ctr) do
    chain_fx(elems, env, ctr, fn vars, ctr ->
      val = app1({:def, "b_mk_tuple"}, spine_terms(Enum.map(vars, &{:var, &1})))
      {fx_pair(val, {:def, "b_nil"}), ctr}
    end)
  end

  defp lower_fx_real({:cons, _, h, t}, env, ctr) do
    chain_fx([h, t], env, ctr, fn [hv, tv], ctr ->
      val = app2({:def, "b_mk_cons"}, {:var, hv}, {:var, tv})
      {fx_pair(val, {:def, "b_nil"}), ctr}
    end)
  end

  defp lower_fx_real({:values, _, []}, _env, ctr) do
    {fx_pair({:def, "b_nil"}, {:def, "b_nil"}), ctr}
  end

  defp lower_fx_real({:values, _, [single]}, env, ctr), do: lower_fx(single, env, ctr)

  defp lower_fx_real({:values, _, elems}, env, ctr) do
    chain_fx(elems, env, ctr, fn vars, ctr ->
      val = app1({:def, "b_mk_tuple"}, spine_terms(Enum.map(vars, &{:var, &1})))
      {fx_pair(val, {:def, "b_nil"}), ctr}
    end)
  end

  defp lower_fx_real({:map, _, fields}, env, ctr) do
    lower_fx_map(app1({:def, "b_map"}, {:def, "b_nil"}), fields, env, ctr)
  end

  defp lower_fx_real({:map, _, base, fields}, env, ctr) do
    {base_pair, ctr} = lower_fx(base, env, ctr)
    {bv, ctr} = fresh("map", ctr)
    {rest, ctr} = lower_fx_map({:var, bv}, fields, env, ctr)
    {seq_fx(base_pair, bv, rest), ctr}
  end

  defp lower_fx_real({:bif_call, _, mod, fun, args}, env, ctr) do
    lower_fx_bif(args, env, ctr, fn fake, env2, ctr ->
      lower_bif_call(mod, fun, fake, env2, ctr)
    end)
  end

  defp lower_fx_real({:ho_call, _, mod, fun, arity, data_args, fun_ir}, env, ctr) do
    chain_fx(data_args, env, ctr, fn vars, ctr ->
      data_tms = Enum.map(vars, &{:var, &1})
      {fun_tm, ctr} = lower_ho_fun(fun_ir, env, ctr)
      {fx_pair(build_ho_call(mod, fun, arity, data_tms, fun_tm), {:def, "b_nil"}), ctr}
    end)
  end

  defp lower_fx_real(other, env, ctr) do
    if needs_fx?(other) do
      throw(
        {:beam_refuse,
         "#{format_ir_loc(node_loc(other))}: effects in this expression are not supported"}
      )
    else
      {tm, ctr} = lower_expr(other, env, ctr)
      {fx_pair(tm, {:def, "b_nil"}), ctr}
    end
  end

  defp lower_fx_map(map_tm, [], _env, ctr), do: {fx_pair(map_tm, {:def, "b_nil"}), ctr}

  defp lower_fx_map(map_tm, [{tag, _, key, val} | rest], env, ctr) do
    chain_fx([key, val], env, ctr, fn [kv, vv], ctr ->
      helper = if tag == :map_field_exact, do: "b_map_update_exact", else: "b_map_put"
      updated = app3({:def, helper}, {:var, kv}, {:var, vv}, map_tm)
      lower_fx_map(updated, rest, env, ctr)
    end)
  end

  defp lower_fx_bif(args, env, ctr, builder) do
    chain_fx(args, env, ctr, fn vars, ctr ->
      fake = Enum.map(vars, &{:var, nil, String.to_atom(&1)})
      env2 = Map.merge(env, Map.new(vars, &{String.to_atom(&1), &1}))
      {tm, ctr} = builder.(fake, env2, ctr)
      {fx_pair(tm, {:def, "b_nil"}), ctr}
    end)
  end

  defp chain_fx(exprs, env, ctr, produce), do: chain_fx(exprs, [], env, ctr, produce)

  defp chain_fx([], acc, _env, ctr, produce), do: produce.(Enum.reverse(acc), ctr)

  defp chain_fx([{:var, _, name} = expr | rest], acc, env, ctr, produce) do
    case Map.fetch(env, name) do
      {:ok, mvar} ->
        chain_fx(rest, [mvar | acc], env, ctr, produce)

      :error ->
        chain_fx_expr(expr, rest, acc, env, ctr, produce)
    end
  end

  defp chain_fx([expr | rest], acc, env, ctr, produce) do
    chain_fx_expr(expr, rest, acc, env, ctr, produce)
  end

  defp chain_fx_expr(expr, rest, acc, env, ctr, produce) do
    {pair, ctr} = lower_fx(expr, env, ctr)
    {vv, ctr} = fresh("vx", ctr)
    {body, ctr} = chain_fx(rest, [vv | acc], env, ctr, produce)
    {seq_fx(pair, vv, body), ctr}
  end

  defp effect_value(:send, [_dest, msg | _]), do: {:var, msg}
  defp effect_value(_kind, _vars), do: atom_term(:ok)

  # `pending` is a list of effect-list names already in scope. A normal result
  # prepends them to the effects passed to `k`. A suspend consumes them on
  # `b_suspend` and does not mention them in the continuation.
  defp cps_expr(expr, env, pending, ctr, k) do
    if has_sync?(expr) do
      cps_sync(expr, env, pending, ctr, k)
    else
      cps_value(expr, env, pending, ctr, k)
    end
  end

  defp cps_value(expr, env, pending, ctr, k) do
    idx = clause_idx()
    {pair, ctr} = lower_fx(expr, env, ctr)
    {vv, ctr} = fresh("vv", ctr)
    {cf, ctr} = fresh("cf", ctr)
    {inner, ctr} = k.(vv, cf, ctr)
    {unpair_step(idx, append_fx_term(pending), pair, vv, cf, inner), ctr}
  end

  defp cps_sync({:effect, loc, :call, args}, env, pending, ctr, k) do
    case args do
      [target, msg] ->
        cps_expr(target, env, pending, ctr, fn tv, tf, ctr ->
          cps_expr(msg, env, [tf], ctr, fn mv, mf, ctr ->
            suspend_call(tv, [mf], mv, ctr, k)
          end)
        end)

      _ ->
        throw(
          {:beam_refuse, "#{format_ir_loc(loc)}: GenServer.call/2 expects a target and a message"}
        )
    end
  end

  defp cps_sync({:effect, _loc, :exit1, [reason_expr]}, env, pending, ctr, _k) do
    cps_expr(reason_expr, env, pending, ctr, fn rv, rf, ctr ->
      idx = clause_idx()
      {af, ctr} = fresh("afx", ctr)
      args_tm = app2({:def, "b_mk_cons"}, {:var, rv}, {:def, "b_nil"})
      op_tm = op_term(idx, {:var, af}, "exit1", args_tm, 0, {:def, "b_nil"})
      {bind_step(idx, append_fx_term([rf]), af, op_tm), ctr}
    end)
  end

  defp cps_sync({:effect, _loc, op, args}, env, pending, ctr, k) when op in @world_ops do
    cps_list_vals(args, env, pending, ctr, fn vars, fxs, ctr ->
      suspend_op(Atom.to_string(op), vars, fxs, ctr, k)
    end)
  end

  defp cps_sync({:effect, _loc, kind, args}, env, pending, ctr, k) do
    cps_list_vals(args, env, pending, ctr, fn vars, fxs, ctr ->
      val = effect_value(kind, vars)
      extra = app2({:def, "b_mk_cons"}, muro_fx_tuple(kind, vars), {:def, "b_nil"})
      idx = clause_idx()
      {ev, ctr} = fresh("ev", ctr)
      {cf, ctr} = fresh("cf", ctr)
      {inner, ctr} = k.(ev, cf, ctr)

      term =
        bind_step(
          idx,
          val,
          ev,
          bind_step(idx, append_fx_term_with(fxs, extra), cf, inner)
        )

      {term, ctr}
    end)
  end

  defp cps_sync({:let, _, [v], {:var, _, src}, body}, env, pending, ctr, k) do
    case Map.fetch(env, src) do
      {:ok, mvar} -> cps_expr(body, Map.put(env, v, mvar), pending, ctr, k)
      :error -> cps_expr(body, env, pending, ctr, k)
    end
  end

  defp cps_sync({:let, _, [v], arg, body}, env, pending, ctr, k) do
    cps_expr(arg, env, pending, ctr, fn av, af, ctr ->
      cps_expr(body, Map.put(env, v, av), [af], ctr, fn bv, bf, ctr ->
        k.(bv, bf, ctr)
      end)
    end)
  end

  defp cps_sync({:let, _, [], arg, body}, env, pending, ctr, k) do
    cps_expr(arg, env, pending, ctr, fn _av, af, ctr ->
      cps_expr(body, env, [af], ctr, fn bv, bf, ctr ->
        k.(bv, bf, ctr)
      end)
    end)
  end

  defp cps_sync({:let, loc, vars, arg, body}, env, pending, ctr, k) when length(vars) >= 2 do
    cps_expr(arg, env, pending, ctr, fn av, af, ctr ->
      {fail_k, ctr} = fresh("mvf", ctr)
      fail_ty = {:pi, :affine, @unit_ty, "_", @bstep_ty}
      tuple_pat = {:tuple, loc, Enum.map(vars, &{:var, loc, &1})}
      idx = clause_idx()

      {cont, ctr} =
        compile_pat(tuple_pat, av, env, fail_k, @bstep_ty, ctr, fn env1, ctr1 ->
          cps_expr(body, env1, [af], ctr1, fn bv, bf, ctr2 ->
            k.(bv, bf, ctr2)
          end)
        end)

      wrapped =
        app2(
          {:def, "b_try_step"},
          {:lam, :affine, @unit_ty, "_u", step_fx_term(idx, err_term("badmatch"), {:var, af})},
          {:lam, :reuse, fail_ty, fail_k, cont}
        )

      {wrapped, ctr}
    end)
  end

  defp cps_sync({:seq, _, e1, e2}, env, pending, ctr, k) do
    cps_expr(e1, env, pending, ctr, fn _v, f1, ctr ->
      cps_expr(e2, env, [f1], ctr, fn v2, f2, ctr ->
        k.(v2, f2, ctr)
      end)
    end)
  end

  defp cps_sync({tag, _, scruts, clauses}, env, pending, ctr, k)
       when tag in [:case, :inline_case] do
    default_err = case_default_err(tag, scruts)

    cps_list_vals(scruts, env, pending, ctr, fn vars, fxs, ctr ->
      with_step_pending(fxs, fn ->
        with_step_k(
          fn v, f, ctr2 -> k.(v, f, ctr2) end,
          fn -> compile_clauses(clauses, vars, env, @bstep_ty, :step, default_err, ctr) end
        )
      end)
    end)
  end

  defp cps_sync({:local_call, loc, name, args}, env, pending, ctr, k) do
    meta = helper_meta({name, length(args)})

    if meta && meta.sync? do
      throw(
        {:beam_refuse,
         "#{format_ir_loc(loc)}: GenServer.call/2 inside local helper #{name}/#{length(args)} was not inlined"}
      )
    end

    cps_list_vals(args, env, pending, ctr, fn vars, fxs, ctr ->
      arg_tms = append_self_arg(loc, name, length(args), Enum.map(vars, &{:var, &1}), env)
      {call, ctr} = call_strict(helper_def_name(name, length(args)), arg_tms, ctr)

      if meta && meta.effect? do
        cps_unpair(call, fxs, ctr, k)
      else
        cps_inject(call, fxs, ctr, k)
      end
    end)
  end

  defp cps_sync({:tuple, _, elems}, env, pending, ctr, k) do
    cps_list_vals(elems, env, pending, ctr, fn vars, fxs, ctr ->
      val = app1({:def, "b_mk_tuple"}, spine_terms(Enum.map(vars, &{:var, &1})))
      cps_inject(val, fxs, ctr, k)
    end)
  end

  defp cps_sync({:cons, _, h, t}, env, pending, ctr, k) do
    cps_list_vals([h, t], env, pending, ctr, fn [hv, tv], fxs, ctr ->
      val = app2({:def, "b_mk_cons"}, {:var, hv}, {:var, tv})
      cps_inject(val, fxs, ctr, k)
    end)
  end

  defp cps_sync({:values, _, elems}, env, pending, ctr, k) do
    cps_list_vals(elems, env, pending, ctr, fn vars, fxs, ctr ->
      val =
        case vars do
          [] -> {:def, "b_nil"}
          [one] -> {:var, one}
          _ -> app1({:def, "b_mk_tuple"}, spine_terms(Enum.map(vars, &{:var, &1})))
        end

      cps_inject(val, fxs, ctr, k)
    end)
  end

  defp cps_sync({:try_guard, _, inner}, env, pending, ctr, k) do
    cps_expr(inner, env, pending, ctr, fn v, f, ctr ->
      cps_inject(app1({:def, "b_catch_false"}, {:var, v}), [f], ctr, k)
    end)
  end

  defp cps_sync({:bif_call, _, mod, fun, args}, env, pending, ctr, k) do
    cps_call_bif(args, env, pending, ctr, k, fn fake, env2, ctr ->
      lower_bif_call(mod, fun, fake, env2, ctr)
    end)
  end

  defp cps_sync({:ho_call, _, mod, fun, arity, data_args, fun_ir}, env, pending, ctr, k) do
    cps_list_vals(data_args, env, pending, ctr, fn vars, fxs, ctr ->
      data_tms = Enum.map(vars, &{:var, &1})
      {fun_tm, ctr} = lower_ho_fun(fun_ir, env, ctr)
      cps_inject(build_ho_call(mod, fun, arity, data_tms, fun_tm), fxs, ctr, k)
    end)
  end

  defp cps_sync({:map, _, fields}, env, pending, ctr, k) do
    cps_map(app1({:def, "b_map"}, {:def, "b_nil"}), fields, pending, env, ctr, k)
  end

  defp cps_sync({:map, _, base, fields}, env, pending, ctr, k) do
    cps_expr(base, env, pending, ctr, fn bv, bf, ctr ->
      cps_map({:var, bv}, fields, [bf], env, ctr, k)
    end)
  end

  defp cps_sync(other, env, pending, ctr, k) do
    if has_sync?(other) do
      throw(
        {:beam_refuse,
         "#{format_ir_loc(node_loc(other))}: GenServer.call/2 in this expression is not supported"}
      )
    else
      cps_value(other, env, pending, ctr, k)
    end
  end

  defp case_default_err(:inline_case, _scruts), do: "function_clause"
  defp case_default_err(:case, []), do: "if_clause"
  defp case_default_err(:case, _scruts), do: "case_clause"

  defp cps_map(map_tm, [], fxs, _env, ctr, k), do: cps_inject(map_tm, fxs, ctr, k)

  defp cps_map(map_tm, [{tag, _, key, val} | rest], pending, env, ctr, k) do
    cps_list_vals([key, val], env, pending, ctr, fn [kv, vv], fxs, ctr ->
      helper = if tag == :map_field_exact, do: "b_map_update_exact", else: "b_map_put"
      updated = app3({:def, helper}, {:var, kv}, {:var, vv}, map_tm)
      cps_map(updated, rest, fxs, env, ctr, k)
    end)
  end

  defp cps_call_bif(args, env, pending, ctr, k, builder) do
    cps_list_vals(args, env, pending, ctr, fn vars, fxs, ctr ->
      fake = Enum.map(vars, &{:var, nil, String.to_atom(&1)})
      env2 = Map.merge(env, Map.new(vars, &{String.to_atom(&1), &1}))
      {tm, ctr} = builder.(fake, env2, ctr)
      cps_inject(tm, fxs, ctr, k)
    end)
  end

  # Each expression's effect name includes `pending`. The list passed to `k`
  # is that accumulator (or the original `pending` when `exprs` is empty), so
  # a suspend inside a later expression does not close over earlier names.
  defp cps_list_vals(exprs, env, pending, ctr, k),
    do: cps_list_go(exprs, [], env, pending, ctr, k)

  defp cps_list_go([], vs, _env, pending, ctr, k),
    do: k.(Enum.reverse(vs), pending, ctr)

  defp cps_list_go([expr | rest], vs, env, pending, ctr, k) do
    cps_expr(expr, env, pending, ctr, fn v, f, ctr ->
      cps_list_go(rest, [v | vs], env, [f], ctr, k)
    end)
  end

  defp cps_inject(val_tm, fx_names, ctr, k) do
    idx = clause_idx()
    {vv, ctr} = fresh("cv", ctr)
    {cf, ctr} = fresh("cf", ctr)
    {inner, ctr} = k.(vv, cf, ctr)

    term =
      bind_step(
        idx,
        append_fx_term(fx_names),
        cf,
        bind_step_fx(idx, {:var, cf}, val_tm, vv, inner)
      )

    {term, ctr}
  end

  defp cps_unpair(pair_tm, fx_names, ctr, k) do
    idx = clause_idx()
    {vv, ctr} = fresh("vv", ctr)
    {cf, ctr} = fresh("cf", ctr)
    {inner, ctr} = k.(vv, cf, ctr)
    {unpair_step(idx, append_fx_term(fx_names), pair_tm, vv, cf, inner), ctr}
  end

  # `fx_names` are applied on this suspend and are not free in the continuation.
  # The continuation starts from an empty effect list (`post`). Any other value
  # it mentions is packed into the locals tuple and unpacked as a parameter.
  defp suspend_call(target_var, fx_names, msg_var, ctr, k) do
    idx = clause_idx()
    id = next_cont_id()
    # A fresh reply name so a nested continuation does not shadow the reply
    # parameter of the continuation it is built inside.
    {reply_param, ctr} = fresh("reply", ctr)
    {post, ctr} = fresh("post", ctr)
    {cont_body, ctr} = k.(reply_param, post, ctr)
    scoped = bind_step(idx, {:def, "b_nil"}, post, cont_body)

    captured =
      scoped
      |> free_var_set()
      |> MapSet.delete(reply_param)
      |> Enum.sort()

    locals_param = fresh_param("beam_locals", [reply_param | captured])
    unpacked = unpack_locals(captured, locals_param, idx, scoped)

    push_cont(%{
      name: "beam_cont_#{id}",
      mode: :run,
      type: fun_type([reply_param, locals_param], @bstep_ty),
      body: wrap_lams([reply_param, locals_param], unpacked)
    })

    {af, ctr} = fresh("afx", ctr)

    suspend =
      suspend_term(
        idx,
        {:var, af},
        {:var, target_var},
        {:var, msg_var},
        id,
        pack_locals(captured)
      )

    {bind_step(idx, append_fx_term(fx_names), af, suspend), ctr}
  end

  defp suspend_op(op_name, arg_vars, fx_names, ctr, k) do
    idx = clause_idx()
    id = next_cont_id()
    {reply_param, ctr} = fresh("reply", ctr)
    {post, ctr} = fresh("post", ctr)
    {cont_body, ctr} = k.(reply_param, post, ctr)
    scoped = bind_step(idx, {:def, "b_nil"}, post, cont_body)

    captured =
      scoped
      |> free_var_set()
      |> MapSet.delete(reply_param)
      |> Enum.sort()

    locals_param = fresh_param("beam_locals", [reply_param | captured])
    unpacked = unpack_locals(captured, locals_param, idx, scoped)

    push_cont(%{
      name: "beam_cont_#{id}",
      mode: :run,
      type: fun_type([reply_param, locals_param], @bstep_ty),
      body: wrap_lams([reply_param, locals_param], unpacked)
    })

    {af, ctr} = fresh("afx", ctr)
    args_tm = spine_terms(Enum.map(arg_vars, &{:var, &1}))
    op_tm = op_term(idx, {:var, af}, op_name, args_tm, id, pack_locals(captured))
    {bind_step(idx, append_fx_term(fx_names), af, op_tm), ctr}
  end

  defp free_var_set(term), do: fv_set(term, MapSet.new())

  defp fv_set({:var, name}, bound) when is_binary(name) do
    if MapSet.member?(bound, name), do: MapSet.new(), else: MapSet.new([name])
  end

  defp fv_set({:lam, _qty, ty, var, body}, bound) when is_binary(var) do
    MapSet.union(fv_set(ty, bound), fv_set(body, MapSet.put(bound, var)))
  end

  defp fv_set({:pi, _qty, ty, var, body}, bound) when is_binary(var) do
    MapSet.union(fv_set(ty, bound), fv_set(body, MapSet.put(bound, var)))
  end

  defp fv_set({:app, f, a}, bound), do: MapSet.union(fv_set(f, bound), fv_set(a, bound))

  defp fv_set({tag, scrut, motive, ty, branches}, bound)
       when tag in [:mdata, :mwbool, :mopt] and is_binary(motive) and is_list(branches) do
    acc =
      scrut
      |> fv_set(bound)
      |> MapSet.union(fv_set(ty, MapSet.put(bound, motive)))

    Enum.reduce(branches, acc, fn {_ctor, binders, body}, acc ->
      arm_bound = Enum.reduce(binders, bound, fn name, set -> MapSet.put(set, name) end)
      MapSet.union(acc, fv_set(body, arm_bound))
    end)
  end

  defp fv_set({:word, head, parts}, bound) when is_list(parts) do
    MapSet.union(fv_set(head, bound), fv_list(parts, bound))
  end

  defp fv_set({:of, _}, _bound), do: MapSet.new()
  defp fv_set({:lit, _, _}, _bound), do: MapSet.new()
  defp fv_set({:nat, _}, _bound), do: MapSet.new()
  defp fv_set({:slit, _}, _bound), do: MapSet.new()
  defp fv_set({:def, _}, _bound), do: MapSet.new()
  defp fv_set(list, bound) when is_list(list), do: fv_list(list, bound)
  defp fv_set(other, _bound) when is_atom(other) or is_number(other), do: MapSet.new()

  defp fv_set(other, _bound) do
    raise "free_vars: unhandled term #{inspect(other, limit: 4)}"
  end

  defp fv_list(list, bound) do
    Enum.reduce(list, MapSet.new(), fn el, acc -> MapSet.union(acc, fv_set(el, bound)) end)
  end

  defp unpack_locals(names, locals_param, idx, inner) do
    names
    |> Enum.with_index(1)
    |> Enum.reduce(inner, fn {name, i}, body ->
      elem = app2({:def, "b_element"}, int_term(i), {:var, locals_param})
      bind_step(idx, elem, name, body)
    end)
  end

  defp pack_locals(names) do
    app1({:def, "b_mk_tuple"}, spine_terms(Enum.map(names, &{:var, &1})))
  end

  defp with_step_k(k, fun) do
    old = Process.get(:muro_beam_step_k)
    Process.put(:muro_beam_step_k, k)

    try do
      fun.()
    after
      if is_nil(old),
        do: Process.delete(:muro_beam_step_k),
        else: Process.put(:muro_beam_step_k, old)
    end
  end

  defp with_step_pending(pending, fun) do
    old = Process.get(:muro_beam_step_pending)
    Process.put(:muro_beam_step_pending, pending)

    try do
      fun.()
    after
      if is_nil(old),
        do: Process.delete(:muro_beam_step_pending),
        else: Process.put(:muro_beam_step_pending, old)
    end
  end

  defp step_pending do
    Process.get(:muro_beam_step_pending) || []
  end

  defp next_cont_id do
    id = Process.get(:muro_beam_cont_id, 0)
    Process.put(:muro_beam_cont_id, id + 1)
    id
  end

  defp push_cont(def) do
    Process.put(:muro_beam_conts, [def | Process.get(:muro_beam_conts, [])])
  end

  defp clause_idx, do: Process.get(:muro_beam_clause, 0)

  defp fresh_param(base, taken) do
    if base in taken, do: fresh_param(base <> "_", taken), else: base
  end

  defp muro_fx_tuple(kind, arg_vars) do
    parts = [atom_term(:muro_fx), atom_term(kind) | Enum.map(arg_vars, &{:var, &1})]
    app1({:def, "b_mk_tuple"}, spine_terms(parts))
  end

  defp spine_terms(terms) do
    Enum.reduce(Enum.reverse(terms), {:def, "b_nil"}, fn term, acc ->
      app2({:def, "b_mk_cons"}, term, acc)
    end)
  end

  defp append_fx_term(names) do
    Enum.reduce(names, {:def, "b_nil"}, fn name, acc ->
      app2({:def, "b_fx_append"}, acc, {:var, name})
    end)
  end

  defp append_fx_term_with(names, extra) do
    app2({:def, "b_fx_append"}, append_fx_term(names), extra)
  end

  defp fx_pair(val, fx), do: app2({:def, "b_fx_pair"}, val, fx)

  defp seq_fx(pair, var, body),
    do: app2({:def, "b_seq_fx"}, pair, {:lam, :reuse, @bval_ty, var, body})

  defp step_fx_term(idx, val, fx), do: app3({:def, "b_step_fx"}, {:nat, idx}, val, fx)

  defp suspend_term(idx, fx, target, msg, cont_id, locals) do
    appn({:def, "b_suspend"}, [{:nat, idx}, fx, target, msg, {:nat, cont_id}, locals])
  end

  defp op_term(idx, fx, op_name, args_tm, cont_id, locals) do
    appn({:def, "b_op"}, [{:nat, idx}, fx, {:slit, op_name}, args_tm, {:nat, cont_id}, locals])
  end

  defp bind_step(idx, val, var, body) do
    app3({:def, "b_bind_step"}, {:nat, idx}, val, {:lam, :reuse, @bval_ty, var, body})
  end

  defp bind_step_fx(idx, fx_tm, val, var, body) do
    appn({:def, "b_bind_step_fx"}, [
      {:nat, idx},
      fx_tm,
      val,
      {:lam, :reuse, @bval_ty, var, body}
    ])
  end

  defp unpair_step(idx, pending_tm, pair_tm, val_var, fx_var, body) do
    appn({:def, "b_unpair_step"}, [
      {:nat, idx},
      pending_tm,
      pair_tm,
      {:lam, :reuse, @bval_ty, val_var, {:lam, :reuse, @bval_ty, fx_var, body}}
    ])
  end

  defp appn(f, args), do: Enum.reduce(args, f, fn arg, acc -> {:app, acc, arg} end)

  defp effect_label(:call), do: "GenServer.call/2"
  defp effect_label(:cast), do: "GenServer.cast/2"
  defp effect_label(:send), do: "send"
  defp effect_label(:send_after), do: "send_after"
  defp effect_label(:monitor), do: "monitor/2"
  defp effect_label(:demonitor), do: "demonitor"
  defp effect_label(:link), do: "link/1"
  defp effect_label(:unlink), do: "unlink/1"
  defp effect_label(:process_flag), do: "process_flag/2"
  defp effect_label(:exit1), do: "exit/1"
  defp effect_label(:exit2), do: "exit/2"
  defp effect_label(:whereis), do: "whereis/1"
  defp effect_label(:process_whereis), do: "Process.whereis/1"
  defp effect_label(:is_process_alive), do: "is_process_alive/1"
  defp effect_label(other), do: to_string(other)

  defp format_ir_loc(%{file: file, line: line}), do: "#{file}:#{line}"
  defp format_ir_loc(_), do: "?:0"

  defp node_loc(node) when is_tuple(node) and tuple_size(node) >= 2 do
    case elem(node, 1) do
      %{file: _, line: _} = loc -> loc
      _ -> %{file: "?", line: 0}
    end
  end

  defp node_loc(_), do: %{file: "?", line: 0}
end
