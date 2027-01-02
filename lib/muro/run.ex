defmodule Muro.Run do
  @moduledoc """
  Evaluate a checked public `run` definition on literal arguments and format
  its value.

  The book is type-checked first (`Muro.Load.file/2`). If it does not check,
  evaluation stops and returns the checker's diagnostics. Otherwise the
  requested `run` and its transitive dependencies are emitted to Elixir
  (`Muro.Emit.emit_module/2`), compiled in-process so pinned `Nat` operations
  run as native arbitrary-precision integer arithmetic, invoked on the parsed
  literal arguments, and unloaded.

  Rationals (`Rq`, `Q`) print as reduced `p/q` (or `p` when the denominator is
  1) and intervals (`Iv`) print as `[lo, hi]`. With `decimal: n`, rationals
  format to `n` decimal places (round half to even) and intervals round
  outward (lower bound down toward `-∞`, upper bound up toward `+∞`) using
  exact host integer arithmetic.
  """

  alias Muro.{Ast, Bytes, Check, Emit, Grade, Load, Prelude, Print, Subst, Word}

  @i64_min -9_223_372_036_854_775_808
  @i64_max 9_223_372_036_854_775_807
  @i64_half 9_223_372_036_854_775_808
  @i64_mod 18_446_744_073_709_551_616

  @non_def_kinds [
    :data,
    :axiom,
    :repr,
    :session,
    :conform,
    :prefix,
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
    :seat,
    :link,
    :nu,
    :relay,
    :doc
  ]

  @doc """
  Check `path`, evaluate the public `run` definition `name` applied to literal
  `args`, and return `{:ok, formatted}` or `{:error, message}`.

  Options:
    * `:fuel` - positive integer checker fuel (default `Muro.Check.default_fuel/0`)
    * `:decimal` - non-negative integer decimal places for rational or interval
      results (default `nil`)
  """
  @spec eval(String.t(), String.t(), [String.t()], keyword()) ::
          {:ok, String.t()} | {:error, String.t()}
  def eval(path, name, args \\ [], opts \\ [])
      when is_binary(path) and is_binary(name) and is_list(args) and is_list(opts) do
    fuel = Keyword.get(opts, :fuel, Check.default_fuel())
    decimal = Keyword.get(opts, :decimal)

    with :ok <- validate_opts(fuel, decimal),
         {:ok, book} <- Load.file(path, fuel: fuel),
         {:ok, decl} <- find_run_def(book, name),
         emitted_book <- book |> Prelude.for_emit() |> Grade.erase_book(),
         scoped_book <- scope_book(emitted_book, name),
         :ok <- check_f32(scoped_book, name),
         :ok <- check_buf(scoped_book),
         env <- build_type_env(book),
         {:ok, plan} <- prepare_call(decl, name, args, env, decimal) do
      run_and_format(scoped_book, name, plan, env, decimal)
    end
  end

  @doc """
  Format the exact rational `num / den` (`den > 0`) to `places` decimal places.

  `rounding` is `:nearest_even`, `:down` (toward `-∞`), or `:up` (toward `+∞`).
  """
  @spec format_decimal(integer(), pos_integer(), non_neg_integer(), :nearest_even | :down | :up) ::
          String.t()
  def format_decimal(num, den, places, rounding)
      when is_integer(num) and is_integer(den) and den > 0 and is_integer(places) and
             places >= 0 and rounding in [:nearest_even, :down, :up] do
    scale = Integer.pow(10, places)
    scaled_num = num * scale

    scaled =
      case rounding do
        :down -> floor_div(scaled_num, den)
        :up -> ceil_div(scaled_num, den)
        :nearest_even -> round_half_even_div(scaled_num, den)
      end

    format_scaled(scaled, places, scale)
  end

  # -- option validation ------------------------------------------------------

  defp validate_opts(fuel, decimal) do
    cond do
      not (is_integer(fuel) and fuel >= 1) ->
        {:error, "--fuel must be a positive integer"}

      not (is_nil(decimal) or (is_integer(decimal) and decimal >= 0)) ->
        {:error, "--decimal must be a non-negative integer"}

      true ->
        :ok
    end
  end

  # -- definition lookup ------------------------------------------------------

  defp find_run_def(book, name) do
    case Enum.find(book, &(Map.get(&1, :name) == name)) do
      nil ->
        find_missing(book, name)

      %{kind: :data} ->
        {:error, "#{name} is a data type, not a run definition"}

      %{kind: :axiom} ->
        {:error, "#{name} is an axiom, not a run definition"}

      %{kind: kind} when kind not in [nil, :def] ->
        {:error, "#{name} is #{kind}, not a run definition"}

      %{mode: :spec} ->
        {:error, "#{name} is spec, not a run definition"}

      %{mode: :evidence} ->
        {:error, "#{name} is evidence, not a run definition"}

      %{mode: :run, export: false} ->
        {:error, "#{name} is run internal; only public run definitions can be run"}

      %{mode: :run} = decl ->
        {:ok, decl}

      _other ->
        {:error, "#{name} is not a run definition"}
    end
  end

  defp find_missing(book, name) do
    cond do
      ctor_in_book?(book, name) ->
        {:error, "#{name} is a constructor, not a run definition"}

      prelude = Enum.find(Prelude.for_check(book), &(Map.get(&1, :name) == name)) ->
        case prelude do
          %{mode: :run, export: false} ->
            {:error, "#{name} is run internal; only public run definitions can be run"}

          %{mode: mode} ->
            {:error, "#{name} is #{mode}, not a run definition"}

          _ ->
            {:error, "unknown definition: #{name}"}
        end

      true ->
        {:error, "unknown definition: #{name}"}
    end
  end

  defp ctor_in_book?(book, name) do
    Enum.any?(book, fn
      %{kind: :data, ctors: ctors} -> Enum.any?(ctors, &(&1.name == name))
      _ -> false
    end)
  end

  defp scope_book(emitted_book, root) do
    runs_by_name =
      Enum.reduce(Emit.run_defs(emitted_book), %{}, fn d, acc ->
        Map.put_new(acc, d.name, d)
      end)

    needed = reachable_runs([root], MapSet.new([root]), runs_by_name)

    Enum.filter(emitted_book, fn d ->
      kind = Map.get(d, :kind)

      cond do
        kind in [:data, :axiom] -> true
        kind not in [nil, :def] -> false
        Map.get(d, :mode) == :run -> MapSet.member?(needed, d.name)
        true -> true
      end
    end)
  end

  defp reachable_runs([], seen, _runs_by_name), do: seen

  defp reachable_runs([name | rest], seen, runs_by_name) do
    case Map.fetch(runs_by_name, name) do
      {:ok, decl} ->
        {queue, seen} =
          Enum.reduce(Emit.F32Refuse.refs(decl), {rest, seen}, fn ref, {q, s} ->
            if Map.has_key?(runs_by_name, ref) and not MapSet.member?(s, ref) do
              {[ref | q], MapSet.put(s, ref)}
            else
              {q, s}
            end
          end)

        reachable_runs(queue, seen, runs_by_name)

      :error ->
        reachable_runs(rest, seen, runs_by_name)
    end
  end

  defp check_f32(scoped_book, name) do
    case Enum.find(Emit.run_defs(scoped_book), &(&1.name == name)) do
      nil ->
        :ok

      target ->
        case Emit.F32Refuse.note(target) do
          nil ->
            case Emit.F32Refuse.prepare(scoped_book, :elixir) do
              {:error, msg} -> {:error, msg}
              {:ok, _kept, []} -> :ok
              {:ok, _kept, [note | _]} -> {:error, Emit.F32Refuse.line(:elixir, note)}
            end

          note ->
            {:error, Emit.F32Refuse.line(:elixir, note)}
        end
    end
  end

  defp check_buf(scoped_book) do
    Emit.BufRefuse.prepare(scoped_book, :elixir)
  end

  # -- type environment & unfolding -------------------------------------------

  defp build_type_env(book) do
    full = book |> Prelude.for_check() |> Grade.erase_book()

    specs =
      Enum.reduce(full, %{}, fn d, acc ->
        kind = Map.get(d, :kind, :def)

        if kind not in @non_def_kinds and Map.get(d, :mode) == :spec and Map.has_key?(d, :body) do
          case Ast.to_db(d.body) do
            {:ok, db} -> Map.put_new(acc, d.name, db)
            _ -> acc
          end
        else
          acc
        end
      end)

    data =
      Enum.reduce(full, %{}, fn
        %{kind: :data} = d, acc ->
          case Ast.data_to_db(d) do
            {:ok, db_d} -> Map.put_new(acc, d.name, db_d)
            _ -> acc
          end

        _, acc ->
          acc
      end)

    atoms = MapSet.new(Ast.atoms(full))
    %{specs: specs, data: data, atoms: atoms}
  end

  defp unfold_type(ty, env), do: unfold_type(ty, env, 200)

  defp unfold_type(ty, _env, 0), do: ty

  defp unfold_type({:ann, t, _}, env, fuel), do: unfold_type(t, env, fuel - 1)

  defp unfold_type({:def, name} = ty, env, fuel) do
    case Map.fetch(env.specs, name) do
      {:ok, body} -> unfold_type(body, env, fuel - 1)
      :error -> ty
    end
  end

  defp unfold_type({:app, f, a}, env, fuel) do
    case unfold_type(f, env, fuel - 1) do
      {:lam, _, _, _, body} ->
        unfold_type(Subst.inst(body, a), env, fuel - 1)

      f1 ->
        {:app, f1, a}
    end
  end

  defp unfold_type({:word, :opt, [inner]}, env, fuel) do
    inner1 = unfold_type(inner, env, fuel - 1)

    case Word.step(:opt, [inner1]) do
      {:ok, opt_ty} -> opt_ty
      :stuck -> {:word, :opt, [inner1]}
    end
  end

  defp unfold_type({:mnat, scrut, _p, z, s} = term, env, fuel) do
    case Word.nat_closed(scrut) do
      {:ok, 0} -> unfold_type(z, env, fuel - 1)
      {:ok, n} when n > 0 -> unfold_type(Subst.inst(s, {:nat, n - 1}), env, fuel - 1)
      :error -> term
    end
  end

  defp unfold_type({:munit, scrut, _p, u} = term, env, fuel) do
    case unfold_type(scrut, env, fuel - 1) do
      :one -> unfold_type(u, env, fuel - 1)
      _ -> term
    end
  end

  defp unfold_type({:mdata, scrut, _p, arms} = term, env, fuel) do
    {head, args} = spine(scrut, [])

    with {:def, cname} <- head,
         {^cname, ar, body} <- Enum.find(arms, fn {c, _, _} -> c == cname end),
         true <- length(args) == ar do
      reduced = Subst.inst_n(body, args)

      unfold_type(reduced, env, fuel - 1)
    else
      _ -> term
    end
  end

  defp unfold_type({:mwbool, {:word, true, []}, _p, arms}, env, fuel) do
    {_, _, body} = Enum.find(arms, fn {c, _, _} -> c == "wtrue" end)
    unfold_type(body, env, fuel - 1)
  end

  defp unfold_type({:mwbool, {:word, false, []}, _p, arms}, env, fuel) do
    {_, _, body} = Enum.find(arms, fn {c, _, _} -> c == "wfalse" end)
    unfold_type(body, env, fuel - 1)
  end

  defp unfold_type({:mopt, scrut, _p, arms} = term, env, fuel) do
    case unfold_type(scrut, env, fuel - 1) do
      {:word, :some, [a]} ->
        case Enum.find(arms, fn {c, _, _} -> c == "wsome" end) do
          {"wsome", 1, body} -> unfold_type(Subst.inst(body, a), env, fuel - 1)
          _ -> term
        end

      {:word, :none, []} ->
        case Enum.find(arms, fn {c, _, _} -> c == "wnone" end) do
          {"wnone", 0, body} -> unfold_type(body, env, fuel - 1)
          _ -> term
        end

      _ ->
        term
    end
  end

  defp unfold_type({:prod, a, b}, env, fuel) do
    {:prod, unfold_type(a, env, fuel - 1), unfold_type(b, env, fuel - 1)}
  end

  defp unfold_type(ty, _env, _fuel), do: ty

  # -- call preparation & argument parsing ------------------------------------

  defp prepare_call(decl, name, raw_args, env, decimal) do
    erased_decl = Grade.erase(decl)

    with {:ok, ty_db} <- Ast.to_db(erased_decl.type),
         {:ok, syn_arity} <- syntactic_arity(ty_db, name),
         {:ok, total_arity} <- check_unfolded_arity(ty_db, name, env),
         :ok <- check_arg_count(name, total_arity, length(raw_args), ty_db, env),
         {:ok, host_args, extra_atoms, ret_ty} <-
           parse_args(ty_db, name, raw_args, 1, [], [], env),
         ret_ty <- unfold_type(ret_ty, env),
         :ok <- check_return_not_pi(ret_ty, name, length(raw_args), env),
         :ok <- check_decimal_applicable(decimal, ret_ty, env),
         :ok <- check_printable_return_type(ret_ty, name) do
      {:ok,
       %{
         syntactic_arity: syn_arity,
         host_args: host_args,
         extra_atoms: extra_atoms,
         ret_ty: ret_ty
       }}
    end
  end

  defp syntactic_arity(ty, name), do: syntactic_arity(ty, name, 0)

  defp syntactic_arity({:pi, :erased, _, _, _}, name, _n),
    do: {:error, "#{name} takes an erased argument and cannot be run directly"}

  defp syntactic_arity({:pi, _, _, _, cod}, name, n), do: syntactic_arity(cod, name, n + 1)
  defp syntactic_arity(_, _name, n), do: {:ok, n}

  defp check_unfolded_arity(ty, name, env), do: check_unfolded_arity(ty, name, env, 0)

  defp check_unfolded_arity(ty, name, env, n) do
    case unfold_type(ty, env) do
      {:pi, :erased, _, _, _} ->
        {:error, "#{name} takes an erased argument and cannot be run directly"}

      {:pi, _, _, _, cod} ->
        check_unfolded_arity(cod, name, env, n + 1)

      _ ->
        {:ok, n}
    end
  end

  defp check_arg_count(_name, expected, given, _ty, _env) when expected == given, do: :ok

  defp check_arg_count(name, expected, given, _ty, _env) when given < expected do
    {:error, "#{name} expects #{plural_args(expected)}, got #{given}"}
  end

  # When `given > expected`, allow proceeding only if the return type might
  # compute to another Π after substituting the first `expected` args; if it
  # does not, `parse_args` reports the exact arity error.
  defp check_arg_count(name, expected, given, ty, env) when given > expected do
    if dependent_codomain?(ty, env) do
      :ok
    else
      {:error, "#{name} expects #{plural_args(expected)}, got #{given}"}
    end
  end

  defp dependent_codomain?(ty, env) do
    case unfold_type(ty, env) do
      {:pi, _, _, _, cod} -> dependent_codomain?(cod, env)
      {:mdata, _, _, _} -> true
      {:mnat, _, _, _, _} -> true
      {:munit, _, _, _} -> true
      {:mwbool, _, _, _} -> true
      {:mopt, _, _, _} -> true
      {:app, _, _} -> true
      _ -> false
    end
  end

  defp parse_args(ty, _name, [], _idx, acc, atoms, _env) do
    {:ok, Enum.reverse(acc), atoms, ty}
  end

  defp parse_args(ty, name, [raw | rest], idx, acc, atoms, env) do
    case unfold_type(ty, env) do
      {:pi, :erased, _, _, _} ->
        {:error, "#{name} takes an erased argument and cannot be run directly"}

      {:pi, _q, dom, _x, cod} ->
        dom1 = unfold_type(dom, env)

        with {:ok, host_val, db_term} <- parse_literal(raw, dom1, name, idx, env) do
          atoms = collect_atoms(db_term, atoms)
          next_ty = Subst.inst(cod, db_term)
          parse_args(next_ty, name, rest, idx + 1, [host_val | acc], atoms, env)
        end

      _other ->
        expected = idx - 1
        given = expected + 1 + length(rest)
        {:error, "#{name} expects #{plural_args(expected)}, got #{given}"}
    end
  end

  defp check_return_not_pi(ret_ty, name, given, env) do
    case check_unfolded_arity(ret_ty, name, env) do
      {:error, _} = err ->
        err

      {:ok, 0} ->
        :ok

      {:ok, extra} ->
        {:error, "#{name} expects #{plural_args(given + extra)}, got #{given}"}
    end
  end

  defp check_decimal_applicable(nil, _ret_ty, _env), do: :ok

  defp check_decimal_applicable(_places, ret_ty, env) do
    case rational_or_interval_kind(ret_ty, env) do
      {:ok, _kind} ->
        :ok

      :error ->
        {:error,
         "--decimal applies only to rational or interval values, got #{Print.term(ret_ty)}"}
    end
  end

  defp check_printable_return_type({:nu, _}, name),
    do: {:error, "#{name} returns a stream, which cannot be printed"}

  defp check_printable_return_type({:stream, _}, name),
    do: {:error, "#{name} returns a stream, which cannot be printed"}

  defp check_printable_return_type(_ret_ty, _name), do: :ok

  defp plural_args(1), do: "1 argument"
  defp plural_args(n), do: "#{n} arguments"

  # -- literal parsing --------------------------------------------------------

  defp parse_literal(raw, :nat, name, idx, _env) do
    if String.match?(raw, ~r/\A[0-9]+\z/) do
      n = String.to_integer(raw)
      {:ok, n, {:nat, n}}
    else
      {:error, "argument #{idx} of #{name}: expected Nat literal, got #{inspect(raw)}"}
    end
  end

  defp parse_literal(raw, {:word, {:ty, k}, []}, name, idx, _env) when k in [:u8, :u32, :u64] do
    label = word_label(k)
    prefix = label <> "#"
    digits = String.replace_prefix(raw, prefix, "")
    limit = Word.modulus(k)

    if String.match?(digits, ~r/\A[0-9]+\z/) do
      n = String.to_integer(digits)

      if n < limit do
        {:ok, n, {:word, {:lit, k, n}, []}}
      else
        {:error,
         "argument #{idx} of #{name}: #{label} literal out of range (0..#{limit - 1}), got #{inspect(raw)}"}
      end
    else
      {:error, "argument #{idx} of #{name}: expected #{label} literal, got #{inspect(raw)}"}
    end
  end

  defp parse_literal(raw, :i64, name, idx, _env) do
    digits = String.replace_prefix(raw, "I64#", "")
    parse_i64_digits(raw, digits, name, idx)
  end

  defp parse_literal(raw, {:word, :bool, []}, name, idx, _env) do
    case raw do
      "wtrue" ->
        {:ok, true, {:word, true, []}}

      "wfalse" ->
        {:ok, false, {:word, false, []}}

      _ ->
        {:error,
         "argument #{idx} of #{name}: expected WBool literal (wtrue or wfalse), got #{inspect(raw)}"}
    end
  end

  defp parse_literal(raw, {:word, {:optk, k}, []} = ty, name, idx, env) do
    parse_opt_literal(raw, Word.word_ty(k), ty, name, idx, env)
  end

  defp parse_literal(raw, {:word, :opt, [inner]} = ty, name, idx, env) do
    parse_opt_literal(raw, unfold_type(inner, env), ty, name, idx, env)
  end

  defp parse_literal(raw, :unit, name, idx, _env) do
    if raw == "tt" do
      {:ok, :tt, :one}
    else
      {:error, "argument #{idx} of #{name}: expected Unit literal (tt), got #{inspect(raw)}"}
    end
  end

  defp parse_literal(raw, :atom, name, idx, _env) do
    case raw do
      ":" <> atom_name ->
        if String.match?(atom_name, ~r/\A[A-Za-z_][A-Za-z0-9_-]*\z/) do
          atom = String.to_atom(Emit.elixir_atom_name(atom_name))
          {:ok, atom, {:atom, atom_name}}
        else
          {:error,
           "argument #{idx} of #{name}: expected Atom literal (:name), got #{inspect(raw)}"}
        end

      _ ->
        {:error, "argument #{idx} of #{name}: expected Atom literal (:name), got #{inspect(raw)}"}
    end
  end

  defp parse_literal(raw, :string, name, idx, _env) do
    if String.valid?(raw) do
      {:ok, raw, {:slit, raw}}
    else
      {:error, "argument #{idx} of #{name}: expected valid UTF-8 String, got #{inspect(raw)}"}
    end
  end

  defp parse_literal(raw, ty, name, idx, _env) when ty in [:bytes, :slice] do
    label = if ty == :bytes, do: "Bytes", else: "Slice"

    case parse_bytes_literal(raw) do
      {:ok, bin} ->
        {:ok, bin, {:blit, bin}}

      :error ->
        {:error,
         "argument #{idx} of #{name}: expected #{label} literal (b\"...\"), got #{inspect(raw)}"}
    end
  end

  defp parse_literal(raw, ty, name, idx, env) do
    {head, ty_args} = spine(ty, [])

    case head do
      {:def, data_name} ->
        cond do
          ty_args == [] and rq_shape?(data_name, env) ->
            parse_rq_literal(raw, name, idx)

          ty_args == [] and iv_shape?(data_name, env) ->
            parse_iv_literal(raw, name, idx)

          Map.has_key?(env.data, data_name) ->
            parse_data_literal(raw, data_name, ty_args, ty, name, idx, env)

          true ->
            {:error,
             "argument #{idx} of #{name}: unsupported literal argument for type #{Print.term(ty)}"}
        end

      _ ->
        {:error,
         "argument #{idx} of #{name}: unsupported literal argument for type #{Print.term(ty)}"}
    end
  end

  defp parse_opt_literal(raw, inner_ty, opt_ty, name, idx, env) do
    case split_opt_literal(raw, inner_ty) do
      :wnone ->
        {:ok, :none, {:word, :none, []}}

      :missing_arg ->
        {:error,
         "argument #{idx} of #{name}: expected literal after wsome for #{format_opt_type(opt_ty)}, got #{inspect(raw)}"}

      {:wsome, payload} ->
        inner_raw = if inner_ty == :string, do: payload, else: unwrap_parens(payload)

        if inner_raw == "" and inner_ty != :string do
          {:error,
           "argument #{idx} of #{name}: expected literal after wsome for #{format_opt_type(opt_ty)}, got #{inspect(raw)}"}
        else
          with {:ok, host_val, db_term} <- parse_literal(inner_raw, inner_ty, name, idx, env) do
            {:ok, {:some, host_val}, {:word, :some, [db_term]}}
          end
        end

      :invalid ->
        {:error,
         "argument #{idx} of #{name}: expected #{format_opt_type(opt_ty)} literal (wnone or wsome <literal>), got #{inspect(raw)}"}
    end
  end

  defp split_opt_literal(raw, inner_ty) do
    trimmed = String.trim(raw)

    cond do
      trimmed == "wnone" ->
        :wnone

      trimmed == "wsome" ->
        :missing_arg

      true ->
        source = if inner_ty == :string, do: String.trim_leading(raw), else: trimmed

        case Regex.run(~r/\Awsome[ \t\r\n]+(.*)\z/s, source) do
          [_, payload] -> {:wsome, payload}
          nil -> :invalid
        end
    end
  end

  defp unwrap_parens(str) do
    trimmed = String.trim(str)

    if balanced_wrapped?(trimmed) do
      trimmed
      |> binary_part(1, byte_size(trimmed) - 2)
      |> unwrap_parens()
    else
      trimmed
    end
  end

  defp balanced_wrapped?(<<"(", rest::binary>>) when byte_size(rest) >= 1 do
    balanced_wrapped_scan(rest, 1, false)
  end

  defp balanced_wrapped?(_), do: false

  defp balanced_wrapped_scan(<<")">>, 1, false), do: true
  defp balanced_wrapped_scan(<<")", _::binary>>, 1, false), do: false

  defp balanced_wrapped_scan(<<"\\", _escaped, rest::binary>>, depth, true) do
    balanced_wrapped_scan(rest, depth, true)
  end

  defp balanced_wrapped_scan(<<"\"", rest::binary>>, depth, true) do
    balanced_wrapped_scan(rest, depth, false)
  end

  defp balanced_wrapped_scan(<<_, rest::binary>>, depth, true) do
    balanced_wrapped_scan(rest, depth, true)
  end

  defp balanced_wrapped_scan(<<"\"", rest::binary>>, depth, false) do
    balanced_wrapped_scan(rest, depth, true)
  end

  defp balanced_wrapped_scan(<<"(", rest::binary>>, depth, false) do
    balanced_wrapped_scan(rest, depth + 1, false)
  end

  defp balanced_wrapped_scan(<<")", rest::binary>>, depth, false) when depth > 1 do
    balanced_wrapped_scan(rest, depth - 1, false)
  end

  defp balanced_wrapped_scan(<<_, rest::binary>>, depth, false) do
    balanced_wrapped_scan(rest, depth, false)
  end

  defp balanced_wrapped_scan(<<>>, _depth, _in_quote), do: false

  defp format_opt_type({:word, {:optk, k}, []}), do: "Opt #{word_label(k)}"

  defp format_opt_type({:word, :opt, [inner]}) do
    case inner do
      {:word, :opt, [_]} -> "Opt (#{format_opt_type(inner)})"
      {:word, {:optk, _}, []} -> "Opt (#{format_opt_type(inner)})"
      {:app, _, _} -> "Opt (#{Print.term(inner)})"
      {:pi, _, _, _, _} -> "Opt (#{Print.term(inner)})"
      {:prod, _, _} -> "Opt (#{Print.term(inner)})"
      _ -> "Opt #{Print.term(inner)}"
    end
  end

  defp collect_atoms({:atom, aname}, acc), do: [aname | acc]
  defp collect_atoms({:word, :some, [inner]}, acc), do: collect_atoms(inner, acc)
  defp collect_atoms(_term, acc), do: acc

  defp parse_i64_digits(raw, digits, name, idx) do
    if String.match?(digits, ~r/\A[+-]?[0-9]+\z/) do
      z = String.to_integer(digits)

      if z >= @i64_min and z <= @i64_max do
        r = Word.residue(:i64, z)
        {:ok, r, {:word, {:lit, :i64, r}, []}}
      else
        {:error,
         "argument #{idx} of #{name}: I64 literal out of range (#{@i64_min}..#{@i64_max}), got #{inspect(raw)}"}
      end
    else
      {:error, "argument #{idx} of #{name}: expected I64 literal, got #{inspect(raw)}"}
    end
  end

  defp parse_rq_literal(raw, name, idx) do
    case parse_rational_text(String.trim(raw)) do
      {:ok, sign_atom, num, den} ->
        sign_name = Atom.to_string(sign_atom)
        host = {:rq, sign_atom, num, den - 1}
        db = {:app, {:app, {:app, {:def, "rq"}, {:def, sign_name}}, {:nat, num}}, {:nat, den - 1}}
        {:ok, host, db}

      {:error, :zero_den} ->
        {:error,
         "argument #{idx} of #{name}: rational denominator cannot be zero, got #{inspect(raw)}"}

      :error ->
        {:error,
         "argument #{idx} of #{name}: expected rational literal (e.g. 3/4, -1, 1.5), got #{inspect(raw)}"}
    end
  end

  defp parse_iv_literal(raw, name, idx) do
    trimmed = String.trim(raw)

    if String.starts_with?(trimmed, "[") and String.ends_with?(trimmed, "]") do
      inner = trimmed |> String.slice(1..-2//1)

      case String.split(inner, ",") do
        [lo_s, hi_s] ->
          with {:ok, lo_sign, lo_n, lo_d} <- parse_rational_text(String.trim(lo_s)),
               {:ok, hi_sign, hi_n, hi_d} <- parse_rational_text(String.trim(hi_s)) do
            lo_host = {:rq, lo_sign, lo_n, lo_d - 1}
            hi_host = {:rq, hi_sign, hi_n, hi_d - 1}

            lo_db =
              {:app, {:app, {:app, {:def, "rq"}, {:def, Atom.to_string(lo_sign)}}, {:nat, lo_n}},
               {:nat, lo_d - 1}}

            hi_db =
              {:app, {:app, {:app, {:def, "rq"}, {:def, Atom.to_string(hi_sign)}}, {:nat, hi_n}},
               {:nat, hi_d - 1}}

            {:ok, {:iv, lo_host, hi_host}, {:app, {:app, {:def, "iv"}, lo_db}, hi_db}}
          else
            {:error, :zero_den} ->
              {:error,
               "argument #{idx} of #{name}: rational denominator cannot be zero, got #{inspect(raw)}"}

            :error ->
              {:error,
               "argument #{idx} of #{name}: expected interval literal ([lo, hi] or rational), got #{inspect(raw)}"}
          end

        _ ->
          {:error,
           "argument #{idx} of #{name}: expected interval literal ([lo, hi] or rational), got #{inspect(raw)}"}
      end
    else
      case parse_rational_text(trimmed) do
        {:ok, sign, num, den} ->
          r_host = {:rq, sign, num, den - 1}

          r_db =
            {:app, {:app, {:app, {:def, "rq"}, {:def, Atom.to_string(sign)}}, {:nat, num}},
             {:nat, den - 1}}

          {:ok, {:pt, r_host}, {:app, {:def, "pt"}, r_db}}

        {:error, :zero_den} ->
          {:error,
           "argument #{idx} of #{name}: rational denominator cannot be zero, got #{inspect(raw)}"}

        :error ->
          {:error,
           "argument #{idx} of #{name}: expected interval literal ([lo, hi] or rational), got #{inspect(raw)}"}
      end
    end
  end

  defp parse_rational_text(s) do
    cond do
      match = Regex.run(~r/\A([+-]?)([0-9]+)\z/, s) ->
        [_, sign, digits] = match
        num = String.to_integer(digits)
        {:ok, rq_sign(sign, num), num, 1}

      match = Regex.run(~r/\A([+-]?)([0-9]+)\/([0-9]+)\z/, s) ->
        [_, sign, num_s, den_s] = match
        num = String.to_integer(num_s)
        den = String.to_integer(den_s)

        if den == 0 do
          {:error, :zero_den}
        else
          {:ok, rq_sign(sign, num), num, den}
        end

      match = Regex.run(~r/\A([+-]?)([0-9]+)\.([0-9]+)\z/, s) ->
        [_, sign, int_s, frac_s] = match
        scale = Integer.pow(10, byte_size(frac_s))
        num0 = String.to_integer(int_s) * scale + String.to_integer(frac_s)
        g = Integer.gcd(num0, scale)
        num = div(num0, g)
        den = div(scale, g)
        {:ok, rq_sign(sign, num), num, den}

      true ->
        :error
    end
  end

  defp rq_sign("-", num) when num > 0, do: :negS
  defp rq_sign(_sign, _num), do: :posS

  defp parse_data_literal(raw, data_name, ty_args, ty, name, idx, env) do
    d = Map.fetch!(env.data, data_name)
    param_count = length(d.params)
    index_count = length(Map.get(d, :indices, []))

    nullaries =
      if index_count == 0 do
        Enum.filter(d.ctors, fn c ->
          ctor_field_specs(c.type, param_count, Enum.take(ty_args, param_count), env) == []
        end)
      else
        []
      end

    list_nil? = list_shape?(data_name, env) and raw == "[]"

    matched =
      cond do
        list_nil? -> Enum.find(nullaries, &(&1.name == "nil"))
        true -> Enum.find(nullaries, &(&1.name == raw))
      end

    case matched do
      %{name: cname} ->
        atom = String.to_atom(Emit.elixir_atom_name(cname))
        {:ok, atom, {:def, cname}}

      nil ->
        case nullaries do
          [] ->
            {:error,
             "argument #{idx} of #{name}: unsupported literal argument for type #{Print.term(ty)}"}

          cs ->
            if length(cs) == length(d.ctors) do
              choices = Enum.map_join(cs, ", ", & &1.name)

              {:error,
               "argument #{idx} of #{name}: expected #{data_name} literal (#{choices}), got #{inspect(raw)}"}
            else
              choices =
                if list_shape?(data_name, env),
                  do: "[] or nil",
                  else: Enum.map_join(cs, ", ", & &1.name)

              {:error,
               "argument #{idx} of #{name}: expected #{Print.term(ty)} literal (#{choices}), got #{inspect(raw)}"}
            end
        end
    end
  end

  defp parse_bytes_literal("b\"" <> rest), do: read_bytes_lit(rest, [])
  defp parse_bytes_literal(_), do: :error

  defp read_bytes_lit("\"", acc), do: {:ok, IO.iodata_to_binary(Enum.reverse(acc))}
  defp read_bytes_lit("\"" <> _trailing, _acc), do: :error
  defp read_bytes_lit("\n" <> _, _acc), do: :error
  defp read_bytes_lit("", _acc), do: :error
  defp read_bytes_lit("\\\\" <> rest, acc), do: read_bytes_lit(rest, ["\\" | acc])
  defp read_bytes_lit("\\\"" <> rest, acc), do: read_bytes_lit(rest, ["\"" | acc])
  defp read_bytes_lit("\\n" <> rest, acc), do: read_bytes_lit(rest, ["\n" | acc])
  defp read_bytes_lit("\\r" <> rest, acc), do: read_bytes_lit(rest, ["\r" | acc])
  defp read_bytes_lit("\\t" <> rest, acc), do: read_bytes_lit(rest, ["\t" | acc])

  defp read_bytes_lit(<<"\\x", a, b, rest::binary>>, acc) do
    with {:ok, hi} <- hex_digit(a),
         {:ok, lo} <- hex_digit(b) do
      read_bytes_lit(rest, [<<hi * 16 + lo>> | acc])
    else
      _ -> :error
    end
  end

  defp read_bytes_lit("\\" <> _, _acc), do: :error
  defp read_bytes_lit(<<byte, rest::binary>>, acc), do: read_bytes_lit(rest, [<<byte>> | acc])

  defp hex_digit(c) when c in ?0..?9, do: {:ok, c - ?0}
  defp hex_digit(c) when c in ?a..?f, do: {:ok, c - ?a + 10}
  defp hex_digit(c) when c in ?A..?F, do: {:ok, c - ?A + 10}
  defp hex_digit(_), do: :error

  # -- evaluation -------------------------------------------------------------

  defp run_and_format(emitted_book, name, plan, env, decimal) do
    module = Module.concat(Muro.Run.Eval, "M#{System.unique_integer([:positive])}")
    names = Emit.elixir_names(emitted_book)

    try do
      src = Emit.emit_module(module, emitted_book)
      compile_and_eval(module, src, names, name, plan, env, decimal)
    rescue
      e in [Emit.WordKindError] ->
        {:error, Exception.message(e)}

      e ->
        {:error, "evaluation failed: #{Exception.message(e)}"}
    end
  end

  defp compile_and_eval(module, src, names, name, plan, env, decimal) do
    try do
      {compiled, _diagnostics} =
        Code.with_diagnostics(fn ->
          Code.compile_string(src)
        end)

      eval_compiled(module, compiled, names, name, plan, env, decimal)
    after
      unload_loaded_under(module)
      Code.purge_compiler_modules()
    end
  end

  defp eval_compiled(module, compiled, names, name, plan, env, decimal) do
    try do
      case List.keyfind(compiled, module, 0) do
        {^module, _bytecode} ->
          invoke_and_format(module, names, name, plan, env, decimal)

        _ ->
          {:error, "failed to compile emitted module for #{name}"}
      end
    after
      unload_compiled(compiled, module)
    end
  end

  defp invoke_and_format(module, names, name, plan, env, decimal) do
    fun = String.to_atom(Map.fetch!(names, name))
    {direct_args, extra_args} = Enum.split(plan.host_args, plan.syntactic_arity)
    raw_val = apply(module, fun, direct_args)
    val = Enum.reduce(extra_args, raw_val, fn arg, f -> f.(arg) end)
    env = %{env | atoms: MapSet.union(env.atoms, MapSet.new(plan.extra_atoms))}
    format_result(val, plan.ret_ty, env, decimal)
  end

  defp unload_compiled(compiled, parent) do
    compiled
    |> Enum.map(&elem(&1, 0))
    |> Enum.uniq()
    |> then(fn mods -> List.delete(mods, parent) ++ [parent] end)
    |> Enum.each(&unload_module/1)
  end

  defp unload_loaded_under(parent) do
    prefix = Atom.to_string(parent) <> "."

    for {mod, _file} <- :code.all_loaded(),
        mod == parent or String.starts_with?(Atom.to_string(mod), prefix) do
      mod
    end
    |> Enum.sort_by(fn mod ->
      name = Atom.to_string(mod)
      {mod == parent, -byte_size(name), name}
    end)
    |> Enum.each(&unload_module/1)
  end

  defp unload_module(mod) do
    :code.purge(mod)
    :code.delete(mod)
    :code.purge(mod)
    :ok
  end

  # -- value formatting -------------------------------------------------------

  defp format_result(val, ret_ty, env, decimal) do
    case decimal do
      nil ->
        {:ok, fmt_value(val, ret_ty, env, :none)}

      places when is_integer(places) and places >= 0 ->
        format_result_decimal(val, ret_ty, env, places)
    end
  catch
    {:unprintable, msg} -> {:error, msg}
  end

  defp format_result_decimal(val, ret_ty, env, places) do
    case rational_or_interval_kind(ret_ty, env) do
      {:ok, :rq} ->
        {num, den} = decode_rq!(val)
        {:ok, format_decimal(num, den, places, :nearest_even)}

      {:ok, :q} ->
        {num, den} = decode_q!(val)
        {:ok, format_decimal(num, den, places, :nearest_even)}

      {:ok, :iv} ->
        {{lo_n, lo_d}, {hi_n, hi_d}} = decode_iv!(val)
        lo_str = format_decimal(lo_n, lo_d, places, :down)
        hi_str = format_decimal(hi_n, hi_d, places, :up)
        {:ok, "[#{lo_str}, #{hi_str}]"}

      :error ->
        {:error,
         "--decimal applies only to rational or interval values, got #{Print.term(ret_ty)}"}
    end
  end

  defp fmt_value(val, ty, env, prec) do
    ty = unfold_type(ty, env)

    case ty do
      :nat when is_integer(val) and val >= 0 ->
        Integer.to_string(val)

      {:word, {:ty, k}, []} when k in [:u8, :u32, :u64] and is_integer(val) ->
        Integer.to_string(Word.residue(k, val))

      :i64 when is_integer(val) ->
        Integer.to_string(i64_signed(val))

      {:word, :bool, []} when val in [true, false] ->
        if val, do: "wtrue", else: "wfalse"

      {:word, {:optk, k}, []} ->
        fmt_opt(val, Word.word_ty(k), env, prec)

      {:word, :opt, [inner]} ->
        fmt_opt(val, inner, env, prec)

      :unit when val == :tt ->
        "tt"

      :atom when is_atom(val) ->
        ":#{decode_atom_name(val, env.atoms)}"

      :string when is_binary(val) ->
        Print.quote_string(val)

      b when b in [:bytes, :slice] and is_binary(val) ->
        Bytes.quote_bytes(val)

      {:prod, a_ty, b_ty} when is_tuple(val) and tuple_size(val) == 2 ->
        {va, vb} = val
        "(#{fmt_value(va, a_ty, env, :none)}, #{fmt_value(vb, b_ty, env, :none)})"

      {:nu, _} ->
        throw({:unprintable, "cannot print stream value"})

      {:stream, _} ->
        throw({:unprintable, "cannot print stream value"})

      {:pi, _, _, _, _} ->
        throw({:unprintable, "cannot print function value"})

      _ ->
        fmt_compound(val, ty, env, prec)
    end
  end

  defp fmt_opt(:none, _inner_ty, _env, _prec), do: "wnone"

  defp fmt_opt({:some, inner}, inner_ty, env, prec) do
    s = "wsome #{fmt_value(inner, inner_ty, env, :app)}"
    wrap(prec, s)
  end

  defp fmt_compound(val, ty, env, prec) do
    cond do
      is_function(val) ->
        throw({:unprintable, "cannot print function value"})

      is_struct(val, Stream) ->
        throw({:unprintable, "cannot print stream value"})

      true ->
        {head, ty_args} = spine(ty, [])

        case head do
          {:def, data_name} ->
            fmt_data(val, data_name, ty_args, env, prec)

          _ ->
            fmt_dynamic(val, prec)
        end
    end
  end

  defp fmt_data(val, data_name, ty_args, env, prec) do
    cond do
      ty_args == [] and rq_shape?(data_name, env) ->
        {num, den} = decode_rq!(val)
        fmt_rational_fraction(num, den)

      ty_args == [] and q_shape?(data_name, env) ->
        {num, den} = decode_q!(val)
        fmt_rational_fraction(num, den)

      ty_args == [] and iv_shape?(data_name, env) ->
        {{lo_n, lo_d}, {hi_n, hi_d}} = decode_iv!(val)
        "[#{fmt_rational_fraction(lo_n, lo_d)}, #{fmt_rational_fraction(hi_n, hi_d)}]"

      list_shape?(data_name, env) and length(ty_args) == 1 ->
        [elem_ty] = ty_args
        elems = decode_list!(val)
        "[" <> Enum.map_join(elems, ", ", &fmt_value(&1, elem_ty, env, :none)) <> "]"

      Map.has_key?(env.data, data_name) ->
        fmt_ctor(val, Map.fetch!(env.data, data_name), ty_args, env, prec)

      true ->
        fmt_dynamic(val, prec)
    end
  end

  defp fmt_ctor(val, data_decl, ty_args, env, prec) do
    param_args = Enum.take(ty_args, length(data_decl.params))

    {host_atom, fields} =
      cond do
        is_atom(val) ->
          {val, []}

        is_tuple(val) and tuple_size(val) >= 2 and is_atom(elem(val, 0)) ->
          [tag | rest] = Tuple.to_list(val)
          {tag, rest}

        true ->
          {nil, nil}
      end

    if host_atom == nil do
      fmt_dynamic(val, prec)
    else
      label = Atom.to_string(host_atom)
      ctor_names = Enum.map(data_decl.ctors, & &1.name)

      case Emit.source_ctor(ctor_names, label) do
        {:ok, source_name} ->
          ctor = Enum.find(data_decl.ctors, &(&1.name == source_name))
          specs = ctor_field_specs(ctor.type, length(data_decl.params), param_args, env)
          live_types = for {:live, fty} <- specs, do: fty

          if length(live_types) == length(fields) do
            case fields do
              [] ->
                source_name

              _ ->
                rendered =
                  fields
                  |> Enum.zip(live_types)
                  |> Enum.map_join(" ", fn {fv, fty} -> fmt_value(fv, fty, env, :app) end)

                wrap(prec, "#{source_name} #{rendered}")
            end
          else
            fmt_dynamic(val, prec)
          end

        :error ->
          fmt_dynamic(val, prec)
      end
    end
  end

  defp fmt_dynamic(val, _prec) when is_integer(val), do: Integer.to_string(val)
  defp fmt_dynamic(:tt, _prec), do: "tt"
  defp fmt_dynamic(val, _prec) when is_atom(val), do: decode_atom_name(val)
  defp fmt_dynamic(val, _prec) when is_binary(val), do: Print.quote_string(val)

  defp fmt_dynamic(val, prec)
       when is_tuple(val) and tuple_size(val) >= 2 and is_atom(elem(val, 0)) do
    [tag | rest] = Tuple.to_list(val)
    head = decode_atom_name(tag)
    rendered = Enum.map_join(rest, " ", &fmt_dynamic(&1, :app))
    wrap(prec, "#{head} #{rendered}")
  end

  defp fmt_dynamic({a, b}, _prec),
    do: "(#{fmt_dynamic(a, :none)}, #{fmt_dynamic(b, :none)})"

  defp fmt_dynamic(val, _prec), do: inspect(val)

  defp decode_atom_name(atom, known \\ MapSet.new()) when is_atom(atom) do
    s = Atom.to_string(atom)

    case Emit.source_ctor(known, s) do
      {:ok, source} ->
        source

      :error ->
        case Emit.elixir_source(s) do
          {:ok, decoded} -> decoded
          _ -> s
        end
    end
  end

  defp wrap(:app, text), do: "(" <> text <> ")"
  defp wrap(:none, text), do: text

  defp i64_signed(n) do
    r = Word.residue(:i64, n)
    if r < @i64_half, do: r, else: r - @i64_mod
  end

  defp decode_list!(nil), do: []
  defp decode_list!({:cons, h, t}), do: [h | decode_list!(t)]
  defp decode_list!(other), do: throw({:unprintable, "unexpected list shape: #{inspect(other)}"})

  # -- rational & interval recognition and arithmetic -------------------------

  defp rational_or_interval_kind(ty, env) do
    case spine(unfold_type(ty, env), []) do
      {{:def, name}, []} ->
        cond do
          rq_shape?(name, env) -> {:ok, :rq}
          iv_shape?(name, env) -> {:ok, :iv}
          q_shape?(name, env) -> {:ok, :q}
          true -> :error
        end

      _ ->
        :error
    end
  end

  defp sign_shape?(name, env) do
    case Map.fetch(env.data, name) do
      {:ok, %{params: [], indices: [], ctors: ctors}} ->
        names = ctors |> Enum.map(& &1.name) |> Enum.sort()

        names == ["negS", "posS"] and
          Enum.all?(ctors, fn c -> ctor_field_specs(c.type, 0, [], env) == [] end)

      _ ->
        false
    end
  end

  defp rq_shape?(name, env) do
    case Map.fetch(env.data, name) do
      {:ok, %{params: [], indices: [], ctors: [%{name: "rq", type: ty}]}} ->
        case ctor_field_specs(ty, 0, [], env) do
          [{:live, {:def, sign_name}}, {:live, :nat}, {:live, :nat}] ->
            sign_shape?(sign_name, env)

          _ ->
            false
        end

      _ ->
        false
    end
  end

  defp iv_shape?(name, env) do
    case Map.fetch(env.data, name) do
      {:ok, %{params: [], indices: [], ctors: ctors}} when length(ctors) == 2 ->
        pt = Enum.find(ctors, &(&1.name == "pt"))
        iv = Enum.find(ctors, &(&1.name == "iv"))

        with %{type: pt_ty} <- pt,
             %{type: iv_ty} <- iv,
             [{:live, {:def, rq1}}] <- ctor_field_specs(pt_ty, 0, [], env),
             [{:live, {:def, rq2}}, {:live, {:def, rq3}}] <- ctor_field_specs(iv_ty, 0, [], env),
             true <- rq1 == rq2 and rq2 == rq3 do
          rq_shape?(rq1, env)
        else
          _ -> false
        end

      _ ->
        false
    end
  end

  defp q_shape?(name, env) do
    case Map.fetch(env.data, name) do
      {:ok, %{params: [], indices: [], ctors: [%{name: "dyad", type: ty}]}} ->
        ctor_field_specs(ty, 0, [], env) == [{:live, :nat}, {:live, :nat}]

      _ ->
        false
    end
  end

  defp list_shape?(name, env) do
    case Map.fetch(env.data, name) do
      {:ok, %{params: [_], indices: [], ctors: ctors}}
      when name == "List" and length(ctors) == 2 ->
        nil_c = Enum.find(ctors, &(&1.name == "nil"))
        cons_c = Enum.find(ctors, &(&1.name == "cons"))

        with %{type: nil_ty} <- nil_c,
             %{type: cons_ty} <- cons_c,
             [] <- ctor_field_specs(nil_ty, 1, [{:def, "__elem__"}], env),
             [{:live, {:def, "__elem__"}}, {:live, {:app, {:def, "List"}, {:def, "__elem__"}}}] <-
               ctor_field_specs(cons_ty, 1, [{:def, "__elem__"}], env) do
          true
        else
          _ -> false
        end

      _ ->
        false
    end
  end

  defp decode_rq!({:rq, :posS, n, d}) when is_integer(n) and n >= 0 and is_integer(d) and d >= 0,
    do: {n, d + 1}

  defp decode_rq!({:rq, :negS, n, d}) when is_integer(n) and n >= 0 and is_integer(d) and d >= 0,
    do: {-n, d + 1}

  defp decode_rq!(other),
    do: throw({:unprintable, "unexpected rational shape: #{inspect(other)}"})

  defp decode_q!({:dyad, n, e}) when is_integer(n) and n >= 0 and is_integer(e) and e >= 0 do
    {n, Bitwise.bsl(1, e)}
  end

  defp decode_q!(other),
    do: throw({:unprintable, "unexpected dyadic shape: #{inspect(other)}"})

  defp decode_iv!({:pt, r}) do
    q = decode_rq!(r)
    {q, q}
  end

  defp decode_iv!({:iv, lo, hi}) do
    {decode_rq!(lo), decode_rq!(hi)}
  end

  defp decode_iv!(other),
    do: throw({:unprintable, "unexpected interval shape: #{inspect(other)}"})

  defp fmt_rational_fraction(0, _den), do: "0"

  defp fmt_rational_fraction(num, den) when den > 0 do
    g = Integer.gcd(abs(num), den)
    p = div(num, g)
    q = div(den, g)

    if q == 1 do
      Integer.to_string(p)
    else
      "#{p}/#{q}"
    end
  end

  # Exact floor(num / den) for any integer num and positive integer den.
  defp floor_div(num, den) when den > 0 do
    q = div(num, den)
    r = rem(num, den)
    if r < 0, do: q - 1, else: q
  end

  # Exact ceil(num / den) for any integer num and positive integer den.
  defp ceil_div(num, den) when den > 0 do
    -floor_div(-num, den)
  end

  # Exact round-half-to-even(num / den) for any integer num and positive den.
  defp round_half_even_div(num, den) when den > 0 do
    sign = if num < 0, do: -1, else: 1
    mag = abs(num)
    q = div(mag, den)
    r = rem(mag, den)
    twice_r = 2 * r

    rounded_mag =
      cond do
        twice_r < den -> q
        twice_r > den -> q + 1
        rem(q, 2) == 0 -> q
        true -> q + 1
      end

    sign * rounded_mag
  end

  defp format_scaled(0, 0, _scale), do: "0"

  defp format_scaled(0, places, _scale) do
    "0." <> String.duplicate("0", places)
  end

  defp format_scaled(scaled, 0, _scale), do: Integer.to_string(scaled)

  defp format_scaled(scaled, places, scale) do
    sign = if scaled < 0, do: "-", else: ""
    mag = abs(scaled)
    int_part = div(mag, scale)
    frac_part = rem(mag, scale)
    frac_str = frac_part |> Integer.to_string() |> String.pad_leading(places, "0")
    "#{sign}#{int_part}.#{frac_str}"
  end

  # -- constructor field inspection -------------------------------------------

  defp ctor_field_specs(ctor_ty, param_count, param_args, env) do
    instantiated = instantiate_params(ctor_ty, param_count, param_args)
    peel_ctor_fields(instantiated, env, [])
  end

  defp instantiate_params(ty, 0, _args), do: ty

  defp instantiate_params({:pi, _q, _dom, _x, cod}, n, [arg | rest]) when n > 0 do
    instantiate_params(Subst.inst(cod, arg), n - 1, rest)
  end

  defp instantiate_params({:pi, _q, _dom, _x, cod}, n, []) when n > 0 do
    instantiate_params(Subst.inst(cod, {:def, "__unknown_param__"}), n - 1, [])
  end

  defp instantiate_params(ty, _n, _args), do: ty

  defp peel_ctor_fields({:pi, :erased, dom, _x, cod}, env, acc) do
    peel_ctor_fields(
      Subst.inst(cod, {:def, "__erased_field__"}),
      env,
      [{:erased, unfold_type(dom, env)} | acc]
    )
  end

  defp peel_ctor_fields({:pi, _q, dom, _x, cod}, env, acc) do
    peel_ctor_fields(
      Subst.inst(cod, {:def, "__live_field__"}),
      env,
      [{:live, unfold_type(dom, env)} | acc]
    )
  end

  defp peel_ctor_fields(_ty, _env, acc), do: Enum.reverse(acc)

  defp spine({:app, f, a}, acc), do: spine(f, [a | acc])
  defp spine(head, acc), do: {head, acc}

  defp word_label(:u8), do: "U8"
  defp word_label(:u32), do: "U32"
  defp word_label(:u64), do: "U64"
  defp word_label(:i64), do: "I64"
end
