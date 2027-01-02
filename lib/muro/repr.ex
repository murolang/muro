defmodule Muro.Repr do
  @moduledoc """
  Host representations.

  A `repr` is a spec-side, host-side declaration. It is not a kernel term,
  it has no Agda rule, and it never enters a run image. `check_entry/2` is
  the contract `mix muro.check` enforces. `elixir/2` emits `decode_<type>/1`,
  `decode_<type>/2`, and `encode_<type>/2` from the same analysis.

  Decode is total and strict: the result is `{:ok, value, table}` or
  `{:error, {path, reason}}`. The table is the interned-name table, empty
  when the book has no `interned string`. Encode takes that table. A term
  that is not a value of the type raises `FunctionClauseError`. An index
  the table does not have, a name a sibling constructor reserved, and a
  duplicate map key raise `ArgumentError`. An open map refuses a key that
  names a declared key in the other host form (`{:ambiguous_key, key}`).

  An ambiguous repr is refused here, at check time, and the message names
  both constructors. A `Nat` is a non-negative integer on both sides, so
  `integer` decodes to the same integer. `timestamp`, `timestamp minutes`,
  and `integer string` are the other `Nat` shapes. `@muro_repr_nat_max`
  (1_000_000) bounds how many interned names a table may hold. It does not
  bound `timestamp`, and it does not bound `integer` or `integer string`.
  `integer wide`, `integer to N`, `decimal`, `decimal rounded`, and `signed`
  carry their own bound. That bound is 1_000_000 unless the shape says
  `wide` or `to N`.

  A constructor field of type `Le a b` from `std:le.muro`, where `a` and
  `b` are numerals or earlier `Nat` fields of that constructor, binds no
  host key. A numeral is a closed `0`, a closed decimal, or a closed
  chain of `suc` over a numeral. A chain of `suc` over an earlier `Nat`
  field is that field plus one for each `suc`. Decode computes the
  inequality and refuses the value when it does not hold. Encode drops
  the field.
  """

  alias Muro.{Emit, Print, Std}

  @shape_words ~w(boolean integer string nil list optional nullable tuple map open interned map_of else timestamp minutes decimal signed)
  @nat_max 1_000_000
  @decimal_scale_max 18

  @helper_names %{
    nat: ~w(muro_repr_decode_nat muro_repr_encode_nat),
    str: ~w(muro_repr_decode_str muro_repr_encode_str),
    bool: ~w(muro_repr_decode_bool muro_repr_encode_bool),
    fetch: ~w(muro_repr_fetch),
    tag: ~w(muro_repr_tag),
    expect: ~w(muro_repr_expect),
    extra: ~w(muro_repr_no_extra),
    ambiguous: ~w(muro_repr_ambiguous muro_repr_atom_index muro_repr_ambiguous_key),
    optional:
      ~w(muro_repr_decode_optional muro_repr_optional_present muro_repr_optional_value muro_repr_put_optional),
    nullable: ~w(muro_repr_decode_nullable muro_repr_encode_nullable),
    list: ~w(muro_repr_list_decode muro_repr_list_walk muro_repr_list_pack muro_repr_list_encode),
    table:
      ~w(muro_repr_table_new muro_repr_table_names muro_repr_table_check muro_repr_table_from),
    interned:
      ~w(muro_repr_decode_interned muro_repr_intern_index muro_repr_encode_interned muro_repr_name_term muro_repr_name_index),
    bin:
      ~w(muro_repr_bin_from muro_repr_bin_digits muro_repr_bin_build muro_repr_bin_index muro_repr_bin_collect muro_repr_bin_fold),
    map_of:
      ~w(muro_repr_map_of_decode muro_repr_map_of_walk muro_repr_map_pack muro_repr_map_of_encode muro_repr_map_of_walk_enc muro_repr_map_put muro_repr_wire_order),
    fallback: ~w(muro_repr_else),
    timestamp:
      ~w(muro_repr_decode_timestamp muro_repr_encode_timestamp muro_repr_parse_timestamp muro_repr_timestamp_parts muro_repr_format_timestamp muro_repr_exact_fraction? muro_repr_offset_seconds muro_repr_civil_seconds muro_repr_pad),
    timestamp_minutes: ~w(muro_repr_decode_timestamp_minutes muro_repr_encode_timestamp_minutes),
    integer_string:
      ~w(muro_repr_decode_integer_string muro_repr_encode_integer_string muro_repr_digits? muro_repr_digits_rest?),
    number:
      ~w(muro_repr_decode_num muro_repr_encode_num muro_repr_take muro_repr_take_int muro_repr_take_int_string muro_repr_take_dec muro_repr_take_float muro_repr_split_sign muro_repr_sign_of muro_repr_num_digits? muro_repr_user_dec muro_repr_dec_body muro_repr_take_digits muro_repr_scaled muro_repr_pow10 muro_repr_host_dec muro_repr_parse_host muro_repr_split_exp muro_repr_exp_int muro_repr_shift_point muro_repr_trim_dec muro_repr_exact_dec? muro_repr_norm_text muro_repr_shortest_text muro_repr_fixed_text muro_repr_signed_int muro_repr_signed_text),
    round:
      ~w(muro_repr_decode_rounded muro_repr_round_float muro_repr_float_ratio muro_repr_float_sign muro_repr_half_even muro_repr_finish_rounded muro_repr_encode_rounded),
    signed_round: ~w(muro_repr_encode_signed_rounded),
    signed_num: ~w(muro_repr_encode_signed_value),
    le: ~w(muro_repr_le),
    constraint: ~w(muro_repr_constraint),
    check_le: ~w(muro_repr_check_le)
  }

  @doc """
  Check one `repr` of a book (named or de Bruijn). `:ok` or `{:error, msg}`.
  The message starts with `line:col`.
  """
  def check_entry(book, %{kind: :repr, name: name} = d) when is_list(book) do
    same = Enum.filter(book, &(Map.get(&1, :kind) == :repr and &1.name == name))

    case same do
      [first, _ | _] when d == first ->
        {:error, dup_msg(same)}

      [_, _ | _] ->
        :ok

      _ ->
        case compile_repr(d, book) do
          {:ok, codec} -> collide(d, codec, book, run_names(book))
          {:error, _} = err -> err
        end
    end
  end

  @doc """
  Elixir source for every `repr` in `book`, in book order.
  `names` is `Muro.Emit.def_names/3` for the runs. `""` when the book has
  no repr. Raises when a repr does not check: emit runs after the check.
  """
  def elixir(book, names) when is_list(book) and is_map(names) do
    reprs = Enum.filter(book, &(Map.get(&1, :kind) == :repr))

    case reprs do
      [] ->
        ""

      _ ->
        case compile_all(reprs, book, names) do
          {:ok, plans} ->
            render(plans)

          {:error, msg} ->
            raise "repr emit: #{msg}"
        end
    end
  end

  @doc false
  # The same plans `elixir/2` renders. `[]` when the book has no repr.
  # `{:error, msg}` when a repr does not check. Does not render Elixir.
  def plans(book, names) when is_list(book) and is_map(names) do
    reprs = Enum.filter(book, &(Map.get(&1, :kind) == :repr))

    case reprs do
      [] -> {:ok, []}
      _ -> compile_all(reprs, book, names)
    end
  end

  defp compile_all(reprs, book, names) do
    case duplicate_group(reprs) do
      nil ->
        Enum.reduce_while(reprs, {:ok, []}, fn d, {:ok, acc} ->
          case compile_repr(d, book) do
            {:ok, codec} ->
              case collide(d, codec, book, names) do
                :ok -> {:cont, {:ok, acc ++ [{d, codec}]}}
                {:error, msg} -> {:halt, {:error, msg}}
              end

            {:error, msg} ->
              {:halt, {:error, msg}}
          end
        end)

      same ->
        {:error, dup_msg(same)}
    end
  end

  defp duplicate_group(reprs) do
    reprs
    |> Enum.group_by(& &1.name)
    |> Enum.find_value(fn {_name, group} -> if length(group) > 1, do: group end)
  end

  defp dup_msg(same) do
    Enum.map_join(same, "\n", fn d ->
      blame(d, "duplicate repr")
    end)
  end

  defp collide(d, codec, book, runs) do
    fun = snake(d.name)
    dec = "decode_" <> fun
    enc = "encode_" <> fun
    feats = features(codec, MapSet.new())

    other =
      Enum.find(book, fn e ->
        Map.get(e, :kind) == :repr and Map.get(e, :name) != d.name and
          snake(Map.get(e, :name, "")) == fun
      end)

    hosts = le_host_names(codec, dec, enc)

    hit = Enum.find(runs, fn {_src, em} -> em == dec or em == enc or em in hosts end)
    helper = helper_hit(feats, runs)

    cond do
      other != nil ->
        {:error, blame(d, "#{dec} collides with repr #{other.name}")}

      is_tuple(hit) ->
        {src, em} = hit
        {:error, blame(d, "#{em} collides with run #{src}")}

      is_tuple(helper) ->
        {src, em} = helper
        {:error, blame(d, "#{em} collides with run #{src}")}

      true ->
        :ok
    end
  end

  defp helper_hit(feats, runs) do
    names =
      feats
      |> Enum.flat_map(fn feat -> Map.get(@helper_names, feat, []) end)
      |> Kernel.++(@helper_names.table)
      |> MapSet.new()

    Enum.find(runs, fn {_src, em} -> MapSet.member?(names, em) end)
  end

  defp run_names(book), do: Emit.elixir_names(book)

  # -- compile ---------------------------------------------------------------

  defp compile_repr(d, book) do
    ctx = %{
      book: book,
      entry: d,
      form: book_form(book),
      reprs: repr_map(book),
      in_map: false,
      ctor: nil,
      data: nil
    }

    case subject(book, d.name) do
      :missing ->
        {:error, blame(d, "unknown type #{d.name}")}

      {:params, _} ->
        {:error, blame(d, "#{d.name} has parameters")}

      {:indices, _} ->
        {:error, blame(d, "#{d.name} has indices")}

      :nat ->
        case d.body do
          {:integer} -> {:ok, {:nat}}
          {:timestamp} -> {:ok, {:timestamp}}
          {:timestamp_minutes} -> {:ok, {:timestamp_minutes}}
          {:integer_string} -> {:ok, {:integer_string}}
          {:signed, _} -> {:error, blame(d, signed_only_msg())}
          other -> compile_nat_number(other, d)
        end

      :string ->
        case d.body do
          {:text} -> {:ok, {:str}}
          {:ref, "String"} -> {:ok, {:str}}
          _ -> {:error, blame(d, "String is represented by string")}
        end

      {:data, data} ->
        ctx = Map.put(ctx, :data, data)

        with {:ok, codec} <- compile_body(d.body, data, ctx),
             :ok <- consume_ok(d, ctx) do
          {:ok, codec}
        end
    end
  end

  # A reference cycle is fine when each step matches a host class first
  # (a map, a list, a tuple, a literal). A cycle that never does, such as
  # `repr Loop := Loop`, would decode the same term forever.
  defp consume_ok(d, ctx) do
    if consumes?(d.body, ctx, MapSet.new([d.name])) do
      :ok
    else
      {:error,
       blame(
         d,
         "decoding would not terminate; the repr must match nil, a boolean, an integer, a literal, a list, a tuple, or a map before it refers to itself"
       )}
    end
  end

  defp consumes?({:boolean}, _ctx, _seen), do: true
  defp consumes?({:text}, _ctx, _seen), do: true
  defp consumes?({:integer}, _ctx, _seen), do: true
  defp consumes?({:timestamp}, _ctx, _seen), do: true
  defp consumes?({:timestamp_minutes}, _ctx, _seen), do: true
  defp consumes?({:integer_string}, _ctx, _seen), do: true
  defp consumes?({:integer, _}, _ctx, _seen), do: true
  defp consumes?({:integer_string, _}, _ctx, _seen), do: true
  defp consumes?({:decimal, _, _}, _ctx, _seen), do: true
  defp consumes?({:decimal_rounded, _, _}, _ctx, _seen), do: true
  defp consumes?({:decimal_string, _, _}, _ctx, _seen), do: true
  defp consumes?({:signed, _}, _ctx, _seen), do: true
  defp consumes?({nil}, _ctx, _seen), do: true
  defp consumes?({:atom, _}, _ctx, _seen), do: true
  defp consumes?({:string, _}, _ctx, _seen), do: true
  defp consumes?({:interned}, _ctx, _seen), do: true
  defp consumes?({:list, _}, _ctx, _seen), do: true
  defp consumes?({:tuple, _}, _ctx, _seen), do: true
  defp consumes?({:map, _, _}, _ctx, _seen), do: true
  defp consumes?({:map_of, _, _}, _ctx, _seen), do: true
  defp consumes?({:nullable, inner}, ctx, seen), do: consumes?(inner, ctx, seen)
  defp consumes?({:optional, inner}, ctx, seen), do: consumes?(inner, ctx, seen)
  defp consumes?({:else, inner, _}, ctx, seen), do: consumes?(inner, ctx, seen)

  defp consumes?({:choice, variants}, ctx, seen) do
    Enum.all?(variants, fn {_, shape} -> consumes?(shape, ctx, seen) end)
  end

  defp consumes?({:ref, "Nat"}, _ctx, _seen), do: true
  defp consumes?({:ref, "String"}, _ctx, _seen), do: true

  defp consumes?({:ref, name}, ctx, seen) do
    cond do
      MapSet.member?(seen, name) ->
        false

      # A missing repr is reported by the field check. Do not hide it.
      not Map.has_key?(ctx.reprs, name) ->
        true

      true ->
        consumes?(ctx.reprs[name].body, ctx, MapSet.put(seen, name))
    end
  end

  defp consumes?(_shape, _ctx, _seen), do: true

  defp compile_body({:signed, inner}, data, ctx) do
    case sign_data(data, ctx) do
      {:ok, neg, pos} ->
        case num_shape(inner) do
          {:ok, codec} -> {:ok, {:signed_num, neg, pos, codec}}
          {:error, msg} -> {:error, blame(ctx, msg)}
          :no -> {:error, blame(ctx, "signed is followed by integer or decimal")}
        end

      :no ->
        {:error, blame(ctx, signed_only_msg())}
    end
  end

  defp compile_body({:boolean}, data, ctx) do
    if bool_data?(data, ctx) do
      {:ok, {:bool}}
    else
      {:error,
       blame(
         ctx,
         "boolean is only for a type with nullary constructors true and false; write a choice such as on => :true | off => :false"
       )}
    end
  end

  defp compile_body({:else, _, _}, _data, ctx) do
    {:error, blame(ctx, "else is a component of a shape; it is not the whole repr")}
  end

  defp compile_body({:interned}, data, ctx) do
    case data.ctors do
      [ctor] ->
        compile_single(ctor, {:interned}, ctx)

      ctors ->
        {:error, blame(ctx, interned_body_msg(data.name, length(ctors)))}
    end
  end

  defp compile_body({:choice, variants}, data, ctx) do
    known = Map.new(data.ctors, &{&1.name, &1})
    listed = Enum.map(variants, &elem(&1, 0))

    cond do
      unknown = Enum.find(listed, &(not Map.has_key?(known, &1))) ->
        {:error, blame(ctx, "unknown constructor #{unknown}")}

      repeated = repeated_name(listed) ->
        {:error, blame(ctx, "repeated constructor #{repeated}")}

      missing = Enum.find(data.ctors, &(&1.name not in listed)) ->
        {:error, blame(ctx, "missing constructor #{missing.name}")}

      true ->
        ordered = Enum.map(data.ctors, fn c -> {c, variant_shape(variants, c.name)} end)

        with {:ok, arms} <- compile_arms(ordered, ctx),
             :ok <- disjoint_arms(ordered, ctx) do
          reserved = for {_, {:string, text}} <- variants, do: text
          {:ok, {:choice, Enum.map(arms, &reserve_arm(&1, reserved))}}
        end
    end
  end

  defp compile_body(shape, data, ctx) do
    case data.ctors do
      [ctor] ->
        compile_single(ctor, shape, ctx)

      ctors ->
        {:error, blame(ctx, "#{data.name} has #{length(ctors)} constructors; write a choice")}
    end
  end

  defp compile_arms(ordered, ctx) do
    Enum.reduce_while(ordered, {:ok, []}, fn {ctor, shape}, {:ok, acc} ->
      case compile_ctor_shape(ctor, shape, ctx, :choice) do
        {:ok, arm} -> {:cont, {:ok, acc ++ [arm]}}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp reserve_arm({:unwrap, ctor, {:interned, kind, _}}, reserved) do
    {:unwrap, ctor, {:interned, kind, reserved}}
  end

  defp reserve_arm({:with_le, inner, layout}, reserved) do
    {:with_le, reserve_arm(inner, reserved), layout}
  end

  defp reserve_arm(arm, _reserved), do: arm

  defp interned_body_msg(name, n) do
    "#{name} has #{n} constructors; interned string names a field, not the type. A name is Nat or a binary numeral type (a nullary constructor and two constructors that each take one field of the type itself)"
  end

  defp variant_shape(variants, name) do
    Enum.find_value(variants, fn
      {^name, shape} -> shape
      _ -> nil
    end)
  end

  defp repeated_name(names) do
    names
    |> Enum.frequencies()
    |> Enum.find_value(fn {name, n} -> if n > 1, do: name end)
  end

  defp compile_single(ctor, shape, ctx) do
    case field_layout(ctx.data, ctor, ctx) do
      {:error, _} = err ->
        err

      {:ok, host, layout} ->
        result =
          cond do
            match?({:tuple, _}, shape) or match?({:map, _, _}, shape) ->
              compile_ctor_shape(ctor, shape, ctx, :single)

            host == [] ->
              compile_const_ctor(ctor, shape, ctx)

            length(host) == 1 and not const_shape?(shape) ->
              {ty, idx} = hd(host)

              case compile_field(shape, ty, idx, %{ctx | in_map: false, ctor: ctor.name}) do
                {:ok, inner} -> {:ok, {:wrap, ctor_atom(ctor.name), inner}}
                {:error, _} = err -> err
              end

            true ->
              {:error, count_msg(ctx, ctor.name, length(host), bind_count(components_of(shape)))}
          end

        attach_le(result, layout, ctor, ctx)
    end
  end

  defp compile_ctor_shape(ctor, {:else, _, _}, ctx, _where) do
    {:error,
     blame(
       ctx,
       "constructor #{ctor.name}: else is a component of a shape; it is not the whole arm"
     )}
  end

  defp compile_ctor_shape(ctor, shape, ctx, where) do
    case field_layout(ctx.data, ctor, ctx) do
      {:error, _} = err ->
        err

      {:ok, host, layout} ->
        ctx = %{ctx | ctor: ctor.name, in_map: false}

        result =
          cond do
            match?({:tuple, _}, shape) or match?({:map, _, _}, shape) ->
              compile_wrap(ctor, shape, host, ctx)

            host == [] ->
              compile_const_ctor(ctor, shape, ctx)

            length(host) == 1 and not const_shape?(shape) ->
              {ty, idx} = hd(host)

              case compile_field(shape, ty, idx, ctx) do
                {:ok, inner} -> {:ok, {:unwrap, ctor_atom(ctor.name), inner}}
                {:error, _} = err -> err
              end

            true ->
              {:error, count_msg(ctx, ctor.name, length(host), bind_count(components_of(shape)))}
          end

        # `compile_single` attaches the evidence once. A choice arm attaches
        # its own. Doing both would wrap the codec twice.
        if where == :choice, do: attach_le(result, layout, ctor, ctx), else: result
    end
  end

  defp compile_const_ctor(ctor, shape, ctx) do
    case shape do
      {nil} ->
        {:ok, {:const, nil, ctor_atom(ctor.name)}}

      {:atom, name} ->
        {:ok, {:const, String.to_atom(name), ctor_atom(ctor.name)}}

      {:string, text} ->
        {:ok, {:const, text, ctor_atom(ctor.name)}}

      _ ->
        {:error,
         blame(
           ctx,
           "constructor #{ctor.name} has no fields; the shape must be nil, an atom literal, or a string literal"
         )}
    end
  end

  defp compile_wrap(ctor, {:tuple, shapes}, fields, ctx) do
    case bind_components(shapes, fields, ctor.name, ctx) do
      {:ok, comps} -> {:ok, {:tuple, ctor_atom(ctor.name), comps}}
      {:error, _} = err -> err
    end
  end

  defp compile_wrap(ctor, {:map, open?, entries}, fields, ctx) do
    case bind_map(entries, fields, ctor.name, ctx) do
      {:ok, bound} -> {:ok, {:map, open?, ctor_atom(ctor.name), bound}}
      {:error, _} = err -> err
    end
  end

  defp bind_components(shapes, fields, ctor, ctx) do
    got = bind_count(shapes)

    if got != length(fields) do
      {:error, count_msg(ctx, ctor, length(fields), got)}
    else
      bind_comp(shapes, fields, [], %{ctx | ctor: ctor, in_map: false})
    end
  end

  defp bind_comp([], [], acc, _ctx), do: {:ok, Enum.reverse(acc)}

  defp bind_comp([shape | shapes], fields, acc, ctx) do
    if const_shape?(shape) do
      bind_comp(shapes, fields, [{:tag, const_literal(shape)} | acc], ctx)
    else
      [{ty, idx} | rest] = fields

      case compile_field(shape, ty, idx, ctx) do
        {:ok, codec} -> bind_comp(shapes, rest, [{:field, codec} | acc], ctx)
        {:error, _} = err -> err
      end
    end
  end

  defp duplicate_key(entries) do
    entries
    |> Enum.map(&elem(&1, 0))
    |> Enum.frequencies()
    |> Enum.find_value(fn {key, n} -> if n > 1, do: key end)
  end

  defp bind_map(entries, fields, ctor, ctx) do
    case duplicate_key(entries) do
      nil ->
        shapes = Enum.map(entries, &elem(&1, 1))
        got = bind_count(shapes)

        if got != length(fields) do
          {:error, count_msg(ctx, ctor, length(fields), got)}
        else
          bind_map_entries(entries, fields, [], %{ctx | ctor: ctor})
        end

      key ->
        {:error, blame(ctx, "duplicate map key #{inspect(key)}")}
    end
  end

  defp bind_map_entries([], [], acc, _ctx), do: {:ok, Enum.reverse(acc)}

  defp bind_map_entries([{key, shape} | entries], fields, acc, ctx) do
    cond do
      const_shape?(shape) ->
        bind_map_entries(entries, fields, [{:tag, key, const_literal(shape)} | acc], ctx)

      match?({:optional, _}, shape) ->
        [{ty, idx} | rest] = fields

        case compile_field(shape, ty, idx, %{ctx | in_map: true}) do
          {:ok, codec} ->
            bind_map_entries(entries, rest, [put_key(codec, key) | acc], ctx)

          {:error, _} = err ->
            err
        end

      true ->
        [{ty, idx} | rest] = fields

        case compile_field(shape, ty, idx, %{ctx | in_map: false}) do
          {:ok, codec} ->
            bind_map_entries(entries, rest, [{:field, key, codec} | acc], ctx)

          {:error, _} = err ->
            err
        end
    end
  end

  # `compile_field` of an optional returns `{:opt, nothing, just, inner, mode}`
  # without the key. The map entry adds the key.
  defp put_key({:opt, nothing, just, inner, mode}, key),
    do: {:opt, key, nothing, just, inner, mode}

  defp compile_field(shape, ty, index, ctx) do
    cond do
      match?({:tuple, _}, shape) or match?({:map, _, _}, shape) or match?({:choice, _}, shape) ->
        {:error, blame(ctx, nest_msg(ctx.ctor, index, shape))}

      match?({:optional, _}, shape) and not ctx.in_map ->
        {:error, blame(ctx, "optional is only a map entry; use nullable")}

      true ->
        suit(shape, ty, index, ctx)
    end
  end

  defp suit({:integer}, :nat, _i, _ctx), do: {:ok, {:nat}}
  defp suit({:integer}, ty, i, ctx), do: outside(ctx, i, ty, "integer")

  defp suit({:text}, :string, _i, _ctx), do: {:ok, {:str}}
  defp suit({:text}, ty, i, ctx), do: outside(ctx, i, ty, "string")

  defp suit({:timestamp}, :nat, _i, _ctx), do: {:ok, {:timestamp}}
  defp suit({:timestamp}, ty, i, ctx), do: outside(ctx, i, ty, "timestamp")

  defp suit({:timestamp_minutes}, :nat, _i, _ctx), do: {:ok, {:timestamp_minutes}}
  defp suit({:timestamp_minutes}, ty, i, ctx), do: outside(ctx, i, ty, "timestamp minutes")

  defp suit({:integer_string}, :nat, _i, _ctx), do: {:ok, {:integer_string}}
  defp suit({:integer_string}, ty, i, ctx), do: outside(ctx, i, ty, "integer string")

  defp suit({:integer, _} = shape, :nat, _i, ctx) do
    case num_shape(shape) do
      {:ok, codec} -> {:ok, codec}
      {:error, msg} -> {:error, blame(ctx, msg)}
    end
  end

  defp suit({:integer, _} = shape, ty, i, ctx),
    do: outside(ctx, i, ty, describe(shape, ctx, MapSet.new()))

  defp suit({:integer_string, _} = shape, :nat, _i, ctx) do
    case num_shape(shape) do
      {:ok, codec} -> {:ok, codec}
      {:error, msg} -> {:error, blame(ctx, msg)}
    end
  end

  defp suit({:integer_string, _} = shape, ty, i, ctx),
    do: outside(ctx, i, ty, describe(shape, ctx, MapSet.new()))

  defp suit({:decimal, _, _} = shape, :nat, _i, ctx), do: suit_number(shape, ctx)

  defp suit({:decimal, _, _} = shape, ty, i, ctx),
    do: outside(ctx, i, ty, describe(shape, ctx, MapSet.new()))

  defp suit({:decimal_rounded, _, _} = shape, :nat, _i, ctx), do: suit_number(shape, ctx)

  defp suit({:decimal_rounded, _, _} = shape, ty, i, ctx),
    do: outside(ctx, i, ty, describe(shape, ctx, MapSet.new()))

  defp suit({:decimal_string, _, _} = shape, :nat, _i, ctx), do: suit_number(shape, ctx)

  defp suit({:decimal_string, _, _} = shape, ty, i, ctx),
    do: outside(ctx, i, ty, describe(shape, ctx, MapSet.new()))

  defp suit({:signed, inner}, ty, i, ctx) do
    case sign_view(ty, ctx) do
      {:ok, neg, pos} ->
        case num_shape(inner) do
          {:ok, codec} ->
            {:ok, {:signed_num, neg, pos, codec}}

          {:error, msg} ->
            {:error, blame(ctx, field_prefix(ctx, i) <> msg)}

          :no ->
            {:error,
             blame(ctx, field_prefix(ctx, i) <> "signed is followed by integer or decimal")}
        end

      :no ->
        {:error, blame(ctx, signed_field_msg(ctx, i, ty))}
    end
  end

  defp suit({:interned}, ty, i, ctx) do
    cond do
      ty == :nat ->
        {:ok, {:interned, :nat, []}}

      bin = binary_numeral(ty, ctx) ->
        {:ok, {:interned, bin, []}}

      true ->
        {:error, blame(ctx, interned_field_msg(ctx, i, ty))}
    end
  end

  defp suit({:map_of, key, val}, ty, i, ctx) do
    case list_view(ty, ctx) do
      {:ok, elem, nil_c, cons_c} ->
        suit_map_of(key, val, elem, nil_c, cons_c, ty, i, ctx)

      :no ->
        {:error, blame(ctx, map_of_msg(ctx, i, ty))}
    end
  end

  defp suit({:else, inner, fallback}, ty, i, ctx) do
    if else_inner?(inner) do
      with {:ok, codec} <- suit(inner, ty, i, ctx),
           {:ok, term} <- fallback_term(fallback, ty, i, ctx) do
        {:ok, {:else, codec, term}}
      end
    else
      {:error, blame(ctx, else_pos_msg(ctx, i, inner))}
    end
  end

  defp suit({:boolean}, ty, i, ctx) do
    if bare_bool?(ty, ctx), do: {:ok, {:bool}}, else: outside(ctx, i, ty, "boolean")
  end

  defp suit({:ref, name}, ty, i, ctx) do
    cond do
      name in @shape_words ->
        {:error, blame(ctx, "#{name} is a shape word and cannot name a type")}

      name == "Nat" ->
        if ty == :nat, do: {:ok, {:nat}}, else: {:error, suit_msg(ctx, i, ty, "Nat")}

      name == "String" ->
        if ty == :string, do: {:ok, {:str}}, else: {:error, suit_msg(ctx, i, ty, "String")}

      not Map.has_key?(ctx.reprs, name) ->
        {:error, blame(ctx, "#{name} has no repr")}

      type_name(ty) == name and bare_type?(ty) ->
        {:ok, {:call, snake(name)}}

      true ->
        outside(ctx, i, ty, name)
    end
  end

  defp suit({:list, inner}, ty, i, ctx) do
    case list_view(ty, ctx) do
      {:ok, elem, nil_c, cons_c} ->
        case compile_field(inner, elem, i, %{ctx | in_map: false}) do
          {:ok, el} -> {:ok, {:list, nil_c, cons_c, el}}
          {:error, _} = err -> err
        end

      :no ->
        outside(ctx, i, ty, "list")
    end
  end

  defp suit({:nullable, inner}, ty, i, ctx) do
    case maybe_view(ty, ctx) do
      {:ok, elem, nothing, just} ->
        with {:ok, el} <- compile_field(inner, elem, i, %{ctx | in_map: false}),
             :ok <- nil_clash(inner, nothing_name(ty, ctx), ctx) do
          {:ok, {:nullable, nothing, just, el}}
        end

      :no ->
        outside(ctx, i, ty, "nullable")
    end
  end

  defp suit({:optional, {:nullable, inner}}, ty, i, ctx) do
    case maybe_view(ty, ctx) do
      {:ok, elem, nothing, just} ->
        with {:ok, el} <- compile_field(inner, elem, i, %{ctx | in_map: false}),
             :ok <- nil_clash(inner, nothing_name(ty, ctx), ctx) do
          {:ok, {:opt, nothing, just, el, nil}}
        end

      :no ->
        outside(ctx, i, ty, "optional")
    end
  end

  defp suit({:optional, inner}, ty, i, ctx) do
    case maybe_view(ty, ctx) do
      {:ok, elem, nothing, just} ->
        with {:ok, el} <- compile_field(inner, elem, i, %{ctx | in_map: false}),
             :ok <- nil_clash(inner, nothing_name(ty, ctx), ctx) do
          {:ok, {:opt, nothing, just, el, opt_mode(el, :drop)}}
        end

      :no ->
        outside(ctx, i, ty, "optional")
    end
  end

  defp suit(shape, ty, i, ctx) do
    outside(ctx, i, ty, describe(shape, ctx, MapSet.new()))
  end

  defp outside(ctx, i, ty, what) do
    cond do
      ty == :atom ->
        {:error,
         blame(
           ctx,
           "constructor #{ctx.ctor} field #{i} has type Atom; model the closed set as a type and give it a repr, or intern a name as Nat or a binary numeral"
         )}

      vocabulary?(ty, ctx) ->
        {:error, suit_msg(ctx, i, ty, what)}

      true ->
        {:error,
         blame(
           ctx,
           "constructor #{ctx.ctor} field #{i} has type #{show_ty(ty)}, which this version does not support"
         )}
    end
  end

  defp vocabulary?(ty, ctx) do
    ty == :nat or ty == :string or bare_bool?(ty, ctx) or bare_type?(ty) or
      list_view(ty, ctx) != :no or maybe_view(ty, ctx) != :no or sign_view(ty, ctx) != :no
  end

  defp suit_msg(ctx, i, ty, what) do
    blame(
      ctx,
      "constructor #{ctx.ctor} field #{i} has type #{show_ty(ty)}, which does not suit #{what}"
    )
  end

  defp nest_msg(ctor, index, {:map, _, _}),
    do: "constructor #{ctor} field #{index} nests a map; name a type with its own repr"

  defp nest_msg(ctor, index, {:tuple, _}),
    do: "constructor #{ctor} field #{index} nests a tuple; name a type with its own repr"

  defp nest_msg(ctor, index, {:choice, _}),
    do: "constructor #{ctor} field #{index} nests a choice; name a type with its own repr"

  defp count_msg(ctx, ctor, need, got) do
    blame(ctx, "constructor #{ctor} has #{need} #{fields_word(need)} but the shape binds #{got}")
  end

  defp fields_word(1), do: "field"
  defp fields_word(_), do: "fields"

  defp nothing_name(ty, ctx) do
    case maybe_view(ty, ctx) do
      {:ok, _, nothing, _} -> Atom.to_string(nothing)
      :no -> "nothing"
    end
  end

  defp nil_clash(shape, nothing, ctx) do
    if accepts_nil?(shape, ctx, MapSet.new()) do
      other = nil_witness(shape, ctx, MapSet.new())
      {:error, blame(ctx, "constructors #{nothing} and #{other} share a host shape (nil)")}
    else
      :ok
    end
  end

  defp opt_mode({:else, _, _}, :drop), do: :pass
  defp opt_mode(_el, mode), do: mode

  defp else_inner?({:boolean}), do: true
  defp else_inner?({:integer}), do: true
  defp else_inner?({:ref, _}), do: true
  defp else_inner?(_), do: false

  defp else_pos_msg(ctx, i, inner) do
    "constructor #{ctx.ctor} field #{i}: else follows boolean, integer, or a type with its own repr, not #{else_what(inner)}"
  end

  defp else_what({:list, _}), do: "list"
  defp else_what({:optional, _}), do: "optional"
  defp else_what({:nullable, _}), do: "nullable"
  defp else_what({:tuple, _}), do: "tuple"
  defp else_what({:map, _, _}), do: "map"
  defp else_what({:map_of, _, _}), do: "map_of"
  defp else_what({:interned}), do: "interned string"
  defp else_what({:text}), do: "string"
  defp else_what({:timestamp}), do: "timestamp"
  defp else_what({:timestamp_minutes}), do: "timestamp minutes"
  defp else_what({:integer_string}), do: "integer string"
  defp else_what({:integer, :wide}), do: "integer wide"
  defp else_what({:integer, {:to, n}}), do: "integer to #{n}"
  defp else_what({:integer_string, :wide}), do: "integer string wide"
  defp else_what({:integer_string, {:to, n}}), do: "integer string to #{n}"
  defp else_what({:decimal, _, _}), do: "decimal"
  defp else_what({:decimal_rounded, _, _}), do: "decimal rounded"
  defp else_what({:decimal_string, _, _}), do: "decimal string"
  defp else_what({:signed, _}), do: "signed"
  defp else_what({:choice, _}), do: "a choice"
  defp else_what({:else, _, _}), do: "else"
  defp else_what(_), do: "that shape"

  defp interned_field_msg(ctx, i, ty) do
    "constructor #{ctx.ctor} field #{i} has type #{show_ty(ty)}, which does not suit interned string; a name is Nat or a binary numeral type (a nullary constructor and two constructors that each take one field of the type itself)"
  end

  defp map_of_msg(ctx, i, ty) do
    "constructor #{ctx.ctor} field #{i} has type #{show_ty(ty)}, which does not suit map_of; map_of decodes a list of pairs or of a two-field record"
  end

  defp map_of_elem_msg(ctx, i, ty) do
    "constructor #{ctx.ctor} field #{i} has type #{show_ty(ty)}; map_of needs a list of pairs or of a single-constructor record with two fields"
  end

  defp suit_map_of(key, val, elem, nil_c, cons_c, ty, i, ctx) do
    case pair_view(elem, ctx) do
      {:pair, kty, vty} ->
        with {:ok, kc} <- compile_field(key, kty, i, %{ctx | in_map: false}),
             {:ok, vc} <- compile_field(val, vty, i, %{ctx | in_map: false}) do
          {:ok, {:map_of, kc, vc, {:pair, nil_c, cons_c}}}
        end

      {:record, ctor, kty, vty} ->
        with {:ok, kc} <- compile_field(key, kty, i, %{ctx | in_map: false}),
             {:ok, vc} <- compile_field(val, vty, i, %{ctx | in_map: false}) do
          {:ok, {:map_of, kc, vc, {:record, ctor, nil_c, cons_c}}}
        end

      :no ->
        {:error, blame(ctx, map_of_elem_msg(ctx, i, ty))}
    end
  end

  defp pair_view({:prod, k, v}, _ctx), do: {:pair, k, v}

  defp pair_view({:ty, name}, ctx) do
    case find_data(ctx.book, name) do
      %{params: [], ctors: [ctor]} = data ->
        if Map.get(data, :indices, []) == [] do
          case ctor_fields(data, ctor, ctx) do
            [k, v] -> {:record, ctor_atom(ctor.name), k, v}
            _ -> :no
          end
        else
          :no
        end

      _ ->
        :no
    end
  end

  defp pair_view(_, _), do: :no

  defp binary_numeral({:ty, name}, ctx) do
    case find_data(ctx.book, name) do
      %{params: [], ctors: [_, _, _] = ctors} = data ->
        if Map.get(data, :indices, []) == [] do
          classify_bin(data, ctors, ctx)
        else
          nil
        end

      _ ->
        nil
    end
  end

  defp binary_numeral(_, _), do: nil

  defp classify_bin(data, ctors, ctx) do
    self = {:ty, data.name}

    {nullary, rest} =
      Enum.split_with(ctors, fn c -> ctor_fields(data, c, ctx) == [] end)

    case {nullary, rest} do
      {[%{name: z}], [%{name: d1}, %{name: d2}]} ->
        if ctor_fields(data, d1_ctor(ctors, d1), ctx) == [self] and
             ctor_fields(data, d1_ctor(ctors, d2), ctx) == [self] do
          {:bin, ctor_atom(z), ctor_atom(d1), ctor_atom(d2)}
        else
          nil
        end

      _ ->
        nil
    end
  end

  defp d1_ctor(ctors, name), do: Enum.find(ctors, &(&1.name == name))

  defp fallback_term({:numeral, n}, :nat, _i, _ctx) when is_integer(n) and n >= 0 do
    {:ok, {:num, n}}
  end

  defp fallback_term({:numeral, _n}, ty, i, ctx) do
    {:error,
     blame(
       ctx,
       "constructor #{ctx.ctor} field #{i}: a numeral is a fallback for Nat, and this field has type #{show_ty(ty)}; nullary constructors are #{nullary_list(ty, ctx)}"
     )}
  end

  defp fallback_term({:ctor, name}, ty, i, ctx) do
    case find_fallback_ctor(ty, name, ctx) do
      {:nullary, atom} ->
        {:ok, {:atom, atom}}

      :fields ->
        {:error,
         blame(
           ctx,
           "constructor #{ctx.ctor} field #{i}: #{name} takes fields; a fallback is a nullary constructor of #{show_ty(ty)} (#{nullary_list(ty, ctx)})"
         )}

      :missing ->
        {:error,
         blame(
           ctx,
           "constructor #{ctx.ctor} field #{i}: #{name} is not a nullary constructor of #{show_ty(ty)}; nullary constructors are #{nullary_list(ty, ctx)}"
         )}
    end
  end

  defp find_fallback_ctor(:nat, _name, _ctx), do: :missing

  defp find_fallback_ctor({:ty, name}, ctor_name, ctx) do
    case find_data(ctx.book, name) do
      nil ->
        :missing

      data ->
        case Enum.find(ctor_infos(data, ctx), &(&1.name == ctor_name)) do
          %{fields: []} -> {:nullary, ctor_atom(ctor_name)}
          %{fields: _} -> :fields
          nil -> :missing
        end
    end
  end

  defp find_fallback_ctor(_, _, _), do: :missing

  defp nullary_list(:nat, _ctx), do: "0"

  defp nullary_list({:ty, name}, ctx) do
    case find_data(ctx.book, name) do
      nil ->
        "none"

      data ->
        names =
          data
          |> ctor_infos(ctx)
          |> Enum.filter(&(&1.fields == []))
          |> Enum.map(& &1.name)

        case names do
          [] -> "none"
          _ -> Enum.join(names, ", ")
        end
    end
  end

  defp nullary_list(_, _), do: "none"

  defp list_view({:app, {:ty, name}, elem}, ctx) do
    case find_data(ctx.book, name) do
      nil ->
        :no

      data ->
        if list_like?(data, ctx) do
          {nil_c, cons_c} = list_ctors(data, ctx)
          {:ok, elem, nil_c, cons_c}
        else
          :no
        end
    end
  end

  defp list_view(_, _), do: :no

  defp maybe_view({:app, {:ty, name}, elem}, ctx) do
    case find_data(ctx.book, name) do
      nil ->
        :no

      data ->
        if maybe_like?(data, ctx) do
          {nothing, just} = maybe_ctors(data, ctx)
          {:ok, elem, nothing, just}
        else
          :no
        end
    end
  end

  defp maybe_view(_, _), do: :no

  defp list_like?(data, ctx) do
    case data.params do
      [{_, pname, _}] ->
        case ctor_infos(data, ctx) do
          [%{fields: []}, %{name: _, fields: [a, b]}] -> list_fields?(a, b, data.name, pname)
          [%{fields: [a, b]}, %{fields: []}] -> list_fields?(a, b, data.name, pname)
          _ -> false
        end

      _ ->
        false
    end
  end

  defp list_fields?({:param, p}, {:app, {:ty, name}, {:param, p}}, name, p), do: true
  defp list_fields?(_, _, _, _), do: false

  defp maybe_like?(data, ctx) do
    case data.params do
      [{_, pname, _}] ->
        case ctor_infos(data, ctx) do
          [%{fields: []}, %{fields: [a]}] -> a == {:param, pname}
          [%{fields: [a]}, %{fields: []}] -> a == {:param, pname}
          _ -> false
        end

      _ ->
        false
    end
  end

  defp list_ctors(data, ctx) do
    [a, b] = ctor_infos(data, ctx)

    if a.fields == [] do
      {ctor_atom(a.name), ctor_atom(b.name)}
    else
      {ctor_atom(b.name), ctor_atom(a.name)}
    end
  end

  defp maybe_ctors(data, ctx) do
    [a, b] = ctor_infos(data, ctx)

    if a.fields == [] do
      {ctor_atom(a.name), ctor_atom(b.name)}
    else
      {ctor_atom(b.name), ctor_atom(a.name)}
    end
  end

  defp ctor_infos(data, ctx) do
    Enum.map(data.ctors, fn c ->
      %{name: c.name, fields: ctor_fields(data, c, ctx)}
    end)
  end

  # Two constructors, declaration order, each with one host Nat field.
  # The first is negative and the second is non-negative. An erased
  # field is not a host field. A parameter or an index is not this shape.
  defp sign_data(data, ctx) do
    if data.params == [] and Map.get(data, :indices, []) == [] and length(data.ctors) == 2 do
      case ctor_infos(data, ctx) do
        [%{name: neg, fields: [:nat]}, %{name: pos, fields: [:nat]}] ->
          {:ok, ctor_atom(neg), ctor_atom(pos)}

        _ ->
          :no
      end
    else
      :no
    end
  end

  defp sign_view({:ty, name}, ctx) do
    case find_data(ctx.book, name) do
      nil -> :no
      data -> sign_data(data, ctx)
    end
  end

  defp sign_view(_, _), do: :no

  defp signed_only_msg do
    "signed is only for a type with two constructors that each take one Nat; the first is negative and the second is non-negative"
  end

  defp signed_field_msg(ctx, i, ty) do
    field_prefix(ctx, i) <>
      "has type #{show_ty(ty)}, which does not suit signed; " <> signed_only_msg()
  end

  defp field_prefix(ctx, i), do: "constructor #{ctx.ctor} field #{i} "

  defp compile_nat_number(shape, d) do
    case num_shape(shape) do
      {:ok, codec} -> {:ok, codec}
      {:error, msg} -> {:error, blame(d, msg)}
      :no -> {:error, blame(d, "Nat is represented by integer")}
    end
  end

  defp suit_number(shape, ctx) do
    case num_shape(shape) do
      {:ok, codec} -> {:ok, codec}
      {:error, msg} -> {:error, blame(ctx, msg)}
    end
  end

  # Plain `integer` and `integer string` are not this codec. They keep
  # the shapes the hosts already emit. A new number shape carries the
  # bound every host applies: 1_000_000, `wide`, or `to N`.
  defp num_shape({:integer}), do: {:ok, {:num, :int, 0, @nat_max}}
  defp num_shape({:integer_string}), do: {:ok, {:num, :str, 0, @nat_max}}
  defp num_shape({:integer, bound}), do: bound_num(:int, 0, bound)
  defp num_shape({:integer_string, bound}), do: bound_num(:str, 0, bound)
  defp num_shape({:decimal, scale, bound}), do: scale_num(:dec, scale, bound)
  defp num_shape({:decimal_rounded, scale, bound}), do: scale_num(:dec_round, scale, bound)
  defp num_shape({:decimal_string, scale, bound}), do: scale_num(:dec_str, scale, bound)
  defp num_shape(_), do: :no

  defp scale_num(wire, scale, bound)
       when is_integer(scale) and scale >= 1 and scale <= @decimal_scale_max do
    case bound do
      :cap -> {:ok, {:num, wire, scale, @nat_max}}
      other -> bound_num(wire, scale, other)
    end
  end

  defp scale_num(_wire, 0, _bound), do: {:error, "decimal scale is 0; a whole number is integer"}

  defp scale_num(_wire, scale, _bound),
    do: {:error, "decimal scale is #{scale}; the scale is 1 through #{@decimal_scale_max}"}

  defp bound_num(wire, scale, :wide), do: {:ok, {:num, wire, scale, :wide}}

  defp bound_num(wire, scale, {:to, n}) when is_integer(n) and n >= 1,
    do: {:ok, {:num, wire, scale, n}}

  defp bound_num(_wire, _scale, {:to, n}), do: {:error, "bound is #{n}; the bound is at least 1"}

  defp bool_data?(data, ctx) do
    names = data.ctors |> Enum.map(& &1.name) |> Enum.sort()

    data.params == [] and Map.get(data, :indices, []) == [] and names == ["false", "true"] and
      Enum.all?(data.ctors, fn c -> ctor_fields(data, c, ctx) == [] end)
  end

  defp bare_bool?(ty, ctx) do
    case ty do
      {:ty, name} ->
        case find_data(ctx.book, name) do
          nil -> false
          data -> bool_data?(data, ctx)
        end

      _ ->
        false
    end
  end

  # -- ambiguity -------------------------------------------------------------

  defp disjoint_arms(ordered, ctx) do
    # An interned arm is every string except the literals sibling arms name.
    reserved = for {_ctor, {:string, text}} <- ordered, do: text

    case first_overlap(ordered, ctx, reserved) do
      nil ->
        :ok

      {n1, s1, n2} ->
        {:error,
         blame(
           ctx,
           "constructors #{n1} and #{n2} share a host shape (#{describe(s1, ctx, MapSet.new())})"
         )}
    end
  end

  defp first_overlap([], _ctx, _reserved), do: nil
  defp first_overlap([_], _ctx, _reserved), do: nil

  defp first_overlap([{c1, s1} | rest], ctx, reserved) do
    case Enum.find(rest, fn {_c2, s2} -> not arm_disjoint?(s1, s2, ctx, reserved) end) do
      nil -> first_overlap(rest, ctx, reserved)
      {c2, _} -> {c1.name, s1, c2.name}
    end
  end

  # Only a direct `interned string` arm loses the sibling literals. A name
  # reached through a reference keeps the conservative overlap.
  defp arm_disjoint?(s1, s2, ctx, reserved) do
    disjoint?(reserve_shape(s1, reserved), reserve_shape(s2, reserved), ctx, MapSet.new())
  end

  defp reserve_shape({:interned}, reserved), do: {:interned, reserved}
  defp reserve_shape(other, _reserved), do: other

  defp disjoint?(s1, s2, ctx, seen) do
    case {alts(s1, ctx, seen), alts(s2, ctx, seen)} do
      {:unknown, _} ->
        false

      {_, :unknown} ->
        false

      {{:ok, as, seen1}, {:ok, bs, seen2}} ->
        seen = MapSet.union(seen1, seen2)
        Enum.all?(as, fn a -> Enum.all?(bs, &alt_disj?(a, &1, ctx, seen)) end)
    end
  end

  defp alt_disj?(a, b, ctx, seen) do
    case {nilish(a), nilish(b)} do
      {nil, nil} ->
        false

      {nil, _} ->
        true

      {_, nil} ->
        true

      {{:atom, x}, {:atom, y}} ->
        x != y

      {{:string, x}, {:string, y}} ->
        x != y

      {:integer, :integer} ->
        false

      {:list, :list} ->
        false

      {{:tuple, xs}, {:tuple, ys}} ->
        length(xs) != length(ys) or
          Enum.any?(Enum.zip(xs, ys), fn {x, y} -> disjoint?(x, y, ctx, seen) end)

      {{:map, true, _}, {:map, true, _}} ->
        false

      {{:map, _, r1}, {:map, _, r2}} ->
        Enum.any?(r1, fn {k, s1} ->
          case List.keyfind(r2, k, 0) do
            {_, s2} -> disjoint?(s1, s2, ctx, seen)
            nil -> false
          end
        end)

      {{:interned, reserved}, {:string, s}} ->
        s in reserved

      {{:string, s}, {:interned, reserved}} ->
        s in reserved

      {{:interned, _}, {:interned, _}} ->
        false

      {x, y} ->
        alt_class(x) != alt_class(y)
    end
  end

  defp nilish({:atom, "nil"}), do: nil
  defp nilish(other), do: other

  defp alt_class({:atom, _}), do: :atom
  defp alt_class({:string, _}), do: :string
  defp alt_class(:text), do: :string
  defp alt_class({:interned, _}), do: :string
  defp alt_class(:timestamp), do: :string
  defp alt_class(:timestamp_minutes), do: :string
  defp alt_class(:integer_string), do: :string
  defp alt_class(:decimal_text), do: :string
  defp alt_class(:integer), do: :integer
  defp alt_class(:list), do: :list
  defp alt_class({:tuple, _}), do: :tuple
  defp alt_class({:map, _, _}), do: :map
  defp alt_class(:map_of), do: :map
  defp alt_class(_), do: :other

  defp alts({:boolean}, _ctx, seen), do: {:ok, [{:atom, "true"}, {:atom, "false"}], seen}
  defp alts({:text}, _ctx, seen), do: {:ok, [:text], seen}
  defp alts({:integer}, _ctx, seen), do: {:ok, [:integer], seen}
  defp alts({:timestamp}, _ctx, seen), do: {:ok, [:timestamp], seen}
  defp alts({:timestamp_minutes}, _ctx, seen), do: {:ok, [:timestamp_minutes], seen}
  defp alts({:integer_string}, _ctx, seen), do: {:ok, [:integer_string], seen}
  defp alts({:integer, _}, _ctx, seen), do: {:ok, [:integer], seen}
  defp alts({:integer_string, _}, _ctx, seen), do: {:ok, [:integer_string], seen}
  # A decimal number is an integer or a decimal string, so it overlaps both classes.
  defp alts({:decimal, _, _}, _ctx, seen), do: {:ok, [:integer, :decimal_text], seen}
  defp alts({:decimal_rounded, _, _}, _ctx, seen), do: {:ok, [:integer, :decimal_text], seen}
  defp alts({:decimal_string, _, _}, _ctx, seen), do: {:ok, [:decimal_text], seen}
  defp alts({:signed, inner}, ctx, seen), do: alts(inner, ctx, seen)
  defp alts({nil}, _ctx, seen), do: {:ok, [nil], seen}
  defp alts({:atom, n}, _ctx, seen), do: {:ok, [{:atom, n}], seen}
  defp alts({:string, s}, _ctx, seen), do: {:ok, [{:string, s}], seen}
  defp alts({:list, _}, _ctx, seen), do: {:ok, [:list], seen}
  defp alts({:interned}, _ctx, seen), do: {:ok, [{:interned, []}], seen}
  defp alts({:interned, reserved}, _ctx, seen), do: {:ok, [{:interned, reserved}], seen}
  defp alts({:map_of, _, _}, _ctx, seen), do: {:ok, [:map_of], seen}
  defp alts({:else, inner, _}, ctx, seen), do: alts(inner, ctx, seen)
  defp alts({:tuple, ss}, _ctx, seen), do: {:ok, [{:tuple, ss}], seen}

  defp alts({:map, open?, entries}, _ctx, seen) do
    reqs =
      for {key, shape} <- entries, not match?({:optional, _}, shape) do
        {key, shape}
      end

    {:ok, [{:map, open?, reqs}], seen}
  end

  defp alts({:nullable, s}, ctx, seen) do
    case alts(s, ctx, seen) do
      :unknown -> :unknown
      {:ok, as, seen1} -> {:ok, [nil | as], seen1}
    end
  end

  defp alts({:optional, s}, ctx, seen), do: alts(s, ctx, seen)

  defp alts({:choice, vs}, ctx, seen) do
    reserved = for {_, {:string, text}} <- vs, do: text

    Enum.reduce_while(vs, {:ok, [], seen}, fn {_, shape}, {:ok, acc, seen1} ->
      case alts(shape, ctx, seen1) do
        :unknown ->
          {:halt, :unknown}

        {:ok, more, seen2} ->
          more = if shape == {:interned}, do: tag_interned(more, reserved), else: more
          {:cont, {:ok, acc ++ more, seen2}}
      end
    end)
  end

  defp alts({:ref, "Nat"}, _ctx, seen), do: {:ok, [:integer], seen}
  defp alts({:ref, "String"}, _ctx, seen), do: {:ok, [:text], seen}

  defp alts({:ref, name}, ctx, seen) do
    cond do
      MapSet.member?(seen, name) ->
        :unknown

      not Map.has_key?(ctx.reprs, name) ->
        :unknown

      true ->
        alts(ctx.reprs[name].body, ctx, MapSet.put(seen, name))
    end
  end

  defp alts(_, _ctx, _seen), do: :unknown

  defp tag_interned(alts, reserved) do
    Enum.map(alts, fn
      {:interned, _} -> {:interned, reserved}
      other -> other
    end)
  end

  defp accepts_nil?(shape, ctx, seen) do
    case alts(shape, ctx, seen) do
      :unknown -> true
      {:ok, as, _} -> Enum.any?(as, &nil_alt?/1)
    end
  end

  defp nil_alt?(nil), do: true
  defp nil_alt?({:atom, "nil"}), do: true
  defp nil_alt?(_), do: false

  defp nil_witness({:ref, name}, ctx, seen) do
    cond do
      MapSet.member?(seen, name) or name == "Nat" or not Map.has_key?(ctx.reprs, name) ->
        "nil"

      true ->
        body = ctx.reprs[name].body
        seen = MapSet.put(seen, name)

        case body do
          {:choice, vs} ->
            Enum.find_value(vs, "nil", fn {cname, shape} ->
              if accepts_nil?(shape, ctx, seen), do: cname
            end)

          _ ->
            case find_data(ctx.book, name) do
              %{ctors: [ctor]} -> ctor.name
              _ -> nil_witness(body, ctx, seen)
            end
        end
    end
  end

  defp nil_witness({:choice, vs}, ctx, seen) do
    Enum.find_value(vs, "nil", fn {cname, shape} ->
      if accepts_nil?(shape, ctx, seen), do: cname
    end)
  end

  defp nil_witness(_, _ctx, _seen), do: "nil"

  defp describe(shape, ctx, seen) do
    case shape do
      {nil} ->
        "nil"

      {:integer} ->
        "integer"

      {:timestamp} ->
        "timestamp"

      {:timestamp_minutes} ->
        "timestamp minutes"

      {:integer_string} ->
        "integer string"

      {:integer, :wide} ->
        "integer wide"

      {:integer, {:to, n}} ->
        "integer to #{n}"

      {:integer_string, :wide} ->
        "integer string wide"

      {:integer_string, {:to, n}} ->
        "integer string to #{n}"

      {:decimal, scale, bound} ->
        decimal_name("decimal", scale, bound, :exact)

      {:decimal_rounded, scale, bound} ->
        decimal_name("decimal", scale, bound, :rounded)

      {:decimal_string, scale, bound} ->
        decimal_name("decimal string", scale, bound, :exact)

      {:signed, inner} ->
        signed_name(inner)

      {:boolean} ->
        "boolean"

      {:text} ->
        "string"

      {:interned} ->
        "interned string"

      {:map_of, _, _} ->
        "map"

      {:else, inner, _} ->
        describe(inner, ctx, seen)

      {:atom, n} ->
        ":" <> n

      {:string, s} ->
        inspect(s)

      {:list, _} ->
        "list"

      {:tuple, _} ->
        "tuple"

      {:nullable, _} ->
        "nil"

      {:ref, "Nat"} ->
        "integer"

      {:ref, "String"} ->
        "string"

      {:ref, name} ->
        cond do
          MapSet.member?(seen, name) -> name
          not Map.has_key?(ctx.reprs, name) -> name
          true -> describe(ctx.reprs[name].body, ctx, MapSet.put(seen, name))
        end

      {:choice, [{_, shape} | _]} ->
        describe(shape, ctx, seen)

      {:map, _, entries} ->
        case Enum.find(entries, fn {_, sh} -> const_shape?(sh) end) do
          {key, sh} -> "map with #{inspect(key)} => #{describe(sh, ctx, seen)}"
          nil -> "map"
        end

      _ ->
        "shape"
    end
  end

  # -- types -----------------------------------------------------------------

  defp subject(book, "Nat") do
    case find_data(book, "Nat") do
      nil -> :nat
      data -> subject_data(data)
    end
  end

  defp subject(book, "String") do
    case find_data(book, "String") do
      nil -> :string
      data -> subject_data(data)
    end
  end

  defp subject(book, name) do
    case find_data(book, name) do
      nil -> :missing
      data -> subject_data(data)
    end
  end

  defp subject_data(data) do
    cond do
      data.params != [] -> {:params, data}
      Map.get(data, :indices, []) != [] -> {:indices, data}
      true -> {:data, data}
    end
  end

  defp find_data(book, name) do
    Enum.find(book, &(Map.get(&1, :kind) == :data and &1.name == name))
  end

  defp repr_map(book) do
    Map.new(for %{kind: :repr, name: name} = d <- book, do: {name, d})
  end

  defp book_form(book) do
    Enum.find_value(book, :named, fn
      %{kind: :data, ctors: ctors} ->
        if Enum.any?(ctors, &db_type?(&1.type)), do: :db, else: nil

      _ ->
        nil
    end)
  end

  defp db_type?(t) when is_tuple(t),
    do: db_node?(t) or t |> Tuple.to_list() |> Enum.any?(&db_type?/1)

  defp db_type?(t) when is_list(t), do: Enum.any?(t, &db_type?/1)
  defp db_type?(_), do: false

  defp db_node?({:def, name}) when is_binary(name), do: true
  defp db_node?({:var, i}) when is_integer(i), do: true
  defp db_node?(_), do: false

  defp ctor_fields(data, ctor, ctx) do
    Enum.map(ctor_slots(data, ctor, ctx), fn {_name, ty} -> ty end)
  end

  defp ctor_slots(data, ctor, ctx) do
    for {q, name, ty} <- ctor_all_slots(data, ctor, ctx), q != :erased, do: {name, ty}
  end

  # `{qty, binder, type}` in telescope order, keeping `:erased` fields so
  # `field_layout/3` can check erased evidence constraints while omitting
  # them from runtime constructor slots.
  defp ctor_all_slots(data, ctor, ctx) do
    case ctx.form do
      :db ->
        n = length(data.params)
        ty = drop_pi(ctor.type, n)
        env = data.params |> Enum.map(fn {_, x, _} -> {:param, x} end) |> Enum.reverse()
        {fields, _} = split_db(ty, env)
        fields

      :named ->
        pnames = Enum.map(data.params, fn {_, x, _} -> x end)
        {fields, _} = split_named(ctor.type, pnames, [])
        fields
    end
  end

  # Host fields are what the shape binds. Decidable evidence fields (such as
  # `Le`, constructor `match`, `Or`/`Either` disjunctions, and string length /
  # equality / prefix constraints, whether erased or non-erased) bind no host
  # key and are checked after host fields decode. Unchecked erased fields stay
  # skipped and take no slot or index. A `match` whose scrutinee is a
  # constructor value this repr can tell apart, but whose arms are not a
  # constraint, is an error that names the field. A `match` on `Nat`,
  # including a nested `match` on a `Nat` payload binder, is refused the same
  # way. A field typed by a local definition named `Le` is not a constraint,
  # and keeps the treatment it had before: a host field, or skipped when erased.
  defp field_layout(data, ctor, ctx) do
    ctor_all_slots(data, ctor, ctx)
    |> Enum.reduce_while({:ok, [], [], %{}, 0}, fn {q, name, ty},
                                                   {:ok, host, layout, env, field_idx} ->
      erased? = q == :erased

      case top_constraint_of(ty, env, ctx) do
        {:ok, constraint} ->
          env = if is_binary(name), do: Map.delete(env, name), else: env

          {:cont,
           {:ok, host, layout ++ [{:check, field_idx, clean_name(name), erased?, constraint}],
            env, field_idx + 1}}

        {:unsupported_match} ->
          {:halt, {:error, blame(ctx, match_unsupported_msg(ctor, name))}}

        :no ->
          if erased? do
            env = if is_binary(name), do: Map.delete(env, name), else: env
            {:cont, {:ok, host, layout, env, field_idx}}
          else
            i = length(host)
            env = put_host_env(env, name, i, ty, ctx)

            {:cont, {:ok, host ++ [{ty, field_idx}], layout ++ [{:host, i}], env, field_idx + 1}}
          end
      end
    end)
    |> case do
      {:ok, host, layout, _env, _idx} -> {:ok, host, layout}
      {:error, _} = err -> err
    end
  end

  defp match_unsupported_msg(ctor, name) do
    label = if is_binary(name) and name != "_", do: "field #{name}", else: "field"
    "constructor #{ctor.name} #{label}: a match evidence field is not supported"
  end

  defp clean_name(name) when is_binary(name) and name != "_", do: name
  defp clean_name(_), do: nil

  defp put_host_env(env, name, _i, _ty, _ctx) when not is_binary(name), do: env

  defp put_host_env(env, name, i, :nat, _ctx), do: Map.put(env, name, {:nat, {:host, i}})
  defp put_host_env(env, name, i, :string, _ctx), do: Map.put(env, name, {:str, {:host, i}})

  defp put_host_env(env, name, i, ty, ctx) do
    ref = {:host, i}

    case maybe_view(ty, ctx) do
      {:ok, :nat, nothing, just} ->
        Map.put(env, name, {:maybe, ref, :nat, nothing, just})

      {:ok, :string, nothing, just} ->
        Map.put(env, name, {:maybe, ref, :str, nothing, just})

      {:ok, elem, nothing, just} ->
        kind =
          case payload_kind(elem, ctx, MapSet.new()) do
            {:ok, k} -> k
            :undisc -> :opaque
          end

        Map.put(env, name, {:ctors, ref, [{nothing, []}, {just, [kind]}]})

      :no ->
        case discr_view(ty, ctx, MapSet.new()) do
          {:ok, specs} -> Map.put(env, name, {:ctors, ref, specs})
          :undisc -> Map.put(env, name, {:undisc, ref})
          :no -> Map.delete(env, name)
        end
    end
  end

  # `{:ok, specs}` is a constructor view: each spec is `{ctor_atom, [kind]}`
  # and `kind` is `:nat`, `:str`, `{:ctors, specs}`, or `:opaque`. `:undisc`
  # is a data value whose decoded form this repr will not case on (recursive,
  # indexed, parameterised and not maybe-like, or carrying an erased field).
  # `:no` is not a data type.
  defp discr_view(ty, ctx, seen) do
    case data_head(ty) do
      {:ty, name} ->
        cond do
          MapSet.member?(seen, name) ->
            :undisc

          true ->
            case find_data(ctx.book, name) do
              nil ->
                :no

              data ->
                if data.params != [] or Map.get(data, :indices, []) != [] or
                     erased_ctor_field?(data, ctx) do
                  :undisc
                else
                  specs_of(data, ctx, MapSet.put(seen, name))
                end
            end
        end

      :no ->
        :no
    end
  end

  defp data_head({:ty, name}), do: {:ty, name}
  defp data_head({:app, f, _}), do: data_head(f)
  defp data_head(_), do: :no

  defp erased_ctor_field?(data, ctx) do
    Enum.any?(data.ctors, fn c ->
      Enum.any?(ctor_all_slots(data, c, ctx), fn {q, _, _} -> q == :erased end)
    end)
  end

  defp specs_of(data, ctx, seen) do
    Enum.reduce_while(data.ctors, {:ok, []}, fn c, {:ok, acc} ->
      case field_kinds(ctor_fields(data, c, ctx), ctx, seen) do
        {:ok, kinds} -> {:cont, {:ok, acc ++ [{ctor_atom(c.name), kinds}]}}
        :undisc -> {:halt, :undisc}
      end
    end)
  end

  defp field_kinds(types, ctx, seen) do
    Enum.reduce_while(types, {:ok, []}, fn ty, {:ok, acc} ->
      case payload_kind(ty, ctx, seen) do
        {:ok, kind} -> {:cont, {:ok, acc ++ [kind]}}
        :undisc -> {:halt, :undisc}
      end
    end)
  end

  defp payload_kind(:nat, _ctx, _seen), do: {:ok, :nat}
  defp payload_kind(:string, _ctx, _seen), do: {:ok, :str}

  defp payload_kind(ty, ctx, seen) do
    case maybe_view(ty, ctx) do
      {:ok, elem, nothing, just} ->
        kind =
          case payload_kind(elem, ctx, seen) do
            {:ok, k} -> k
            :undisc -> :opaque
          end

        {:ok, {:ctors, [{nothing, []}, {just, [kind]}]}}

      :no ->
        case discr_view(ty, ctx, seen) do
          {:ok, specs} -> {:ok, {:ctors, specs}}
          :undisc -> :undisc
          :no -> {:ok, :opaque}
        end
    end
  end

  defp top_constraint_of(ty, env, ctx) do
    case parse_constraint(ty, env, ctx, 64, 0, false) do
      {:ok, constraint, _next_id} -> {:ok, constraint}
      {:unsupported_match} -> {:unsupported_match}
      :no -> :no
    end
  end

  defp parse_constraint(:unit, _env, _ctx, _fuel, next_id, true), do: {:ok, :unit, next_id}
  defp parse_constraint(:empty, _env, _ctx, _fuel, next_id, true), do: {:ok, :empty, next_id}

  defp parse_constraint({:app, {:app, {:ty, "Le"}, a}, b}, env, ctx, _fuel, next_id, _allow_const) do
    parse_std_le(a, b, env, ctx, next_id)
  end

  defp parse_constraint({:idt, :string, a, b}, env, _ctx, _fuel, next_id, _allow_const) do
    with {:ok, sa} <- str_end(a, env),
         {:ok, sb} <- str_end(b, env) do
      {:ok, {:str_eq, sa, sb, true}, next_id}
    else
      _ -> :no
    end
  end

  defp parse_constraint({:idt, {:word, :bool, []}, a, b}, env, _ctx, _fuel, next_id, _allow_const) do
    case {wbool_end(a), wbool_end(b)} do
      {:no, {:ok, expect}} -> parse_wbool_pred(a, expect, env, next_id)
      {{:ok, expect}, :no} -> parse_wbool_pred(b, expect, env, next_id)
      _ -> :no
    end
  end

  # A `match` on `Nat` is `mnat`, not `mdata`. `Nat` has no constructors the
  # decoder tells apart, so a match on a `Nat` field, or on the `Nat` payload
  # binder opened by an outer `match`, is a match evidence field the repr
  # cannot check. It is refused by name instead of counted as a host field.
  defp parse_constraint({:mnat, _, _, _, _}, _env, _ctx, _fuel, _next_id, _allow_const),
    do: {:unsupported_match}

  defp parse_constraint({:mnat, _, _, _, _, _, _}, _env, _ctx, _fuel, _next_id, _allow_const),
    do: {:unsupported_match}

  defp parse_constraint({:munit, _, _}, _env, _ctx, _fuel, _next_id, _allow_const),
    do: {:unsupported_match}

  defp parse_constraint({:munit, _, _, _}, _env, _ctx, _fuel, _next_id, _allow_const),
    do: {:unsupported_match}

  defp parse_constraint({:munit, _, _, _, _}, _env, _ctx, _fuel, _next_id, _allow_const),
    do: {:unsupported_match}

  defp parse_constraint({:mdata, scrut, arms}, env, ctx, fuel, next_id, allow_const)
       when fuel > 0 do
    case scrut do
      {:binder, name} ->
        case Map.fetch(env, name) do
          {:ok, {:maybe, host_ref, elem_kind, nothing_atom, just_atom}} ->
            parse_maybe_arms(
              arms,
              host_ref,
              elem_kind,
              nothing_atom,
              just_atom,
              env,
              ctx,
              fuel - 1,
              next_id
            )

          {:ok, {:ctors, ref, specs}} ->
            parse_ctor_arms(arms, ref, specs, env, ctx, fuel - 1, next_id)

          {:ok, {:undisc, _}} ->
            {:unsupported_match}

          {:ok, {:opaque, _}} ->
            {:unsupported_match}

          _ ->
            :no
        end

      _ ->
        case reduce_mdata(scrut, arms, ctx) do
          {:ok, reduced} -> parse_constraint(reduced, env, ctx, fuel - 1, next_id, allow_const)
          :no -> :no
        end
    end
  end

  defp parse_constraint(ty, env, ctx, fuel, next_id, allow_const) when fuel > 0 do
    case either_view(ty, ctx) do
      {:ok, a, b, left_ctor, right_ctor} ->
        with {:ok, ca, id1} <- parse_constraint(a, env, ctx, fuel - 1, next_id, true),
             {:ok, cb, id2} <- parse_constraint(b, env, ctx, fuel - 1, id1, true) do
          {:ok, {:or, left_ctor, right_ctor, ca, cb}, id2}
        else
          {:unsupported_match} = err -> err
          _ -> :no
        end

      :no ->
        case unfold_spec_app(ty, ctx) do
          {:ok, unfolded} -> parse_constraint(unfolded, env, ctx, fuel - 1, next_id, allow_const)
          :no -> :no
        end
    end
  end

  defp parse_constraint(_, _, _, _, _, _), do: :no

  defp parse_maybe_arms(
         arms,
         host_ref,
         elem_kind,
         nothing_atom,
         just_atom,
         env,
         ctx,
         fuel,
         next_id
       ) do
    # Arms are found by the same name rule as `parse_ctor_arms`, so a
    # hyphenated constructor of a custom maybe-like type, whose atom spelling
    # differs from the source name, still finds its arm. The nothing arm binds
    # nothing and the just arm binds exactly one name.
    with {_, [], n_body} <-
           Enum.find(arms, fn {c, bs, _} ->
             arm_matches?(c, nothing_atom) and bs == []
           end),
         {_, [j_var], j_body} <-
           Enum.find(arms, fn {c, bs, _} ->
             arm_matches?(c, just_atom) and length(bs) == 1
           end),
         {:ok, cn, id1} <- parse_constraint(n_body, env, ctx, fuel, next_id, true),
         local_id = id1,
         env_j = Map.put(env, j_var, {elem_kind, {:local, local_id}}),
         {:ok, cj, id2} <- parse_constraint(j_body, env_j, ctx, fuel, local_id + 1, true) do
      {:ok, {:maybe, host_ref, nothing_atom, just_atom, local_id, cn, cj}, id2}
    else
      # The scrutinee is a `Maybe Nat` or `Maybe String` field, so this is a
      # match evidence field. An arm that is not a constraint, or a missing
      # arm, makes it a match the repr cannot check, refused by name whether
      # the evidence field is erased or not, as for the other match paths.
      _ -> {:unsupported_match}
    end
  end

  defp parse_ctor_arms(arms, ref, specs, env, ctx, fuel, next_id) do
    parse_ctor_specs(specs, arms, ref, env, ctx, fuel, next_id, [])
  end

  defp parse_ctor_specs([], _arms, ref, _env, _ctx, _fuel, next_id, acc) do
    {:ok, {:cases, ref, Enum.reverse(acc)}, next_id}
  end

  defp parse_ctor_specs([{ctor, kinds} | rest], arms, ref, env, ctx, fuel, next_id, acc) do
    case Enum.find(arms, fn {c, bs, _} ->
           arm_matches?(c, ctor) and length(bs) == length(kinds)
         end) do
      {_, bnames, body} ->
        {binders, env1, next_id1} = bind_arm(bnames, kinds, env, next_id)

        case parse_constraint(body, env1, ctx, fuel, next_id1, true) do
          {:ok, parsed, id2} ->
            parse_ctor_specs(
              rest,
              arms,
              ref,
              env,
              ctx,
              fuel,
              id2,
              [{ctor, binders, parsed} | acc]
            )

          {:unsupported_match} ->
            {:unsupported_match}

          :no ->
            {:unsupported_match}
        end

      nil ->
        {:unsupported_match}
    end
  end

  defp arm_matches?(arm, ctor) when is_binary(arm) and is_atom(ctor) do
    label = Atom.to_string(ctor)
    arm == label or Emit.elixir_atom_name(arm) == label
  end

  defp arm_matches?(_, _), do: false

  defp bind_arm(names, kinds, env, next_id) do
    Enum.reduce(Enum.zip(names, kinds), {[], env, next_id}, fn {name, kind}, {bs, env, id} ->
      ref = {:local, id}

      env1 =
        if is_binary(name) and name != "_", do: Map.put(env, name, kind_env(kind, ref)), else: env

      {bs ++ [{id, kind}], env1, id + 1}
    end)
  end

  defp kind_env(:nat, ref), do: {:nat, ref}
  defp kind_env(:str, ref), do: {:str, ref}
  defp kind_env({:ctors, specs}, ref), do: {:ctors, ref, specs}
  defp kind_env(:opaque, ref), do: {:opaque, ref}
  defp kind_env(:undisc, ref), do: {:undisc, ref}

  defp parse_wbool_pred({:seq, a, b}, expect, env, next_id) do
    with {:ok, sa} <- str_end(a, env),
         {:ok, sb} <- str_end(b, env) do
      {:ok, {:str_eq, sa, sb, expect}, next_id}
    else
      _ -> :no
    end
  end

  defp parse_wbool_pred({tag, a, b}, expect, env, next_id) when tag in [:xeq, :beq] do
    case {prefix_slice(a, env), bytes_lit(b)} do
      {{:ok, ref, len}, {:ok, pfx}} when len == byte_size(pfx) ->
        {:ok, {:str_prefix, ref, pfx, expect}, next_id}

      _ ->
        case {bytes_lit(a), prefix_slice(b, env)} do
          {{:ok, pfx}, {:ok, ref, len}} when len == byte_size(pfx) ->
            {:ok, {:str_prefix, ref, pfx, expect}, next_id}

          _ ->
            :no
        end
    end
  end

  defp parse_wbool_pred(_, _, _, _), do: :no

  defp prefix_slice({:bsub, {:sbytes, s}, off, len}, env) do
    with {:ok, {:v, ref}} <- str_end(s, env),
         {:ok, 0} <- u64_lit(off),
         {:ok, n} <- u64_lit(len) do
      {:ok, ref, n}
    else
      _ -> :no
    end
  end

  defp prefix_slice(_, _), do: :no

  defp u64_lit({:word, {:lit, :u64, n}, []}) when is_integer(n) and n >= 0, do: {:ok, n}

  defp u64_lit({:word, {kind, :u64}, [arg]}) when kind in [:of, :cast] do
    case nat_spine(arg, %{}, 0) do
      {:ok, {:n, n}} -> {:ok, n}
      _ -> :no
    end
  end

  defp u64_lit(_), do: :no

  defp bytes_lit({:blit, bin}) when is_binary(bin), do: {:ok, bin}
  defp bytes_lit({:sbytes, {:slit, bin}}) when is_binary(bin), do: {:ok, bin}
  defp bytes_lit(_), do: :no

  defp wbool_end({:word, true, []}), do: {:ok, true}
  defp wbool_end({:word, false, []}), do: {:ok, false}
  defp wbool_end(_), do: :no

  defp str_end({:slit, bin}, _env) when is_binary(bin), do: {:ok, {:lit, bin}}

  defp str_end({:binder, name}, env) when is_binary(name) do
    case Map.fetch(env, name) do
      {:ok, {:str, ref}} -> {:ok, {:v, ref}}
      _ -> :no
    end
  end

  defp str_end(_, _), do: :no

  # Recognise any two-parameter, two-constructor sum type (`Or`, `Either`,
  # `⊎`, etc.) by shape, the way `maybe_view` and `list_view` do.
  defp either_view({:app, {:app, {:ty, name}, a}, b}, ctx) do
    case find_data(ctx.book, name) do
      nil ->
        :no

      data ->
        case data.params do
          [{_, p1, _}, {_, p2, _}] when length(data.ctors) == 2 ->
            case ctor_infos(data, ctx) do
              [%{name: c1, fields: [{:param, ^p1}]}, %{name: c2, fields: [{:param, ^p2}]}] ->
                {:ok, a, b, ctor_atom(c1), ctor_atom(c2)}

              [%{name: c1, fields: [{:param, ^p2}]}, %{name: c2, fields: [{:param, ^p1}]}] ->
                {:ok, a, b, ctor_atom(c2), ctor_atom(c1)}

              _ ->
                :no
            end

          _ ->
            :no
        end
    end
  end

  defp either_view(_, _), do: :no

  defp unfold_spec_app(ty, ctx) do
    case app_spine(ty, []) do
      {{:ty, name}, args} ->
        if name == "Le" and std_le?(ctx.book) do
          :no
        else
          case find_spec_def(ctx.book, name) do
            nil -> :no
            d -> apply_spec_def(d, args, ctx)
          end
        end

      _ ->
        :no
    end
  end

  defp app_spine({:app, f, a}, args), do: app_spine(f, [a | args])
  defp app_spine(head, args), do: {head, args}

  defp find_spec_def(book, name) do
    Enum.find(book, fn d ->
      Map.get(d, :kind, :def) == :def and Map.get(d, :name) == name and Map.get(d, :mode) == :spec and
        Map.has_key?(d, :body)
    end)
  end

  defp apply_spec_def(d, args, ctx) do
    case ctx.form do
      :db ->
        case peel_lams_db(d.body, length(args)) do
          {:ok, body} ->
            env = Enum.reverse(args)
            {:ok, norm_db(body, env)}

          :no ->
            :no
        end

      :named ->
        case peel_lams_named(d.body, args, %{}) do
          {:ok, body, subst} ->
            {:ok, norm_named_subst(body, subst)}

          :no ->
            :no
        end
    end
  end

  defp peel_lams_db({:ann, t, _}, n), do: peel_lams_db(t, n)
  defp peel_lams_db(body, 0), do: {:ok, body}
  defp peel_lams_db({:lam, _, _, _, b}, n) when n > 0, do: peel_lams_db(b, n - 1)
  defp peel_lams_db(_, _), do: :no

  defp peel_lams_named({:ann, t, _}, args, subst), do: peel_lams_named(t, args, subst)
  defp peel_lams_named(body, [], subst), do: {:ok, body, subst}

  defp peel_lams_named({:lam, _, _, x, b}, [a | rest], subst) do
    peel_lams_named(b, rest, Map.put(subst, x, a))
  end

  defp peel_lams_named(_, _, _), do: :no

  defp reduce_mdata(scrut, arms, ctx) do
    case app_spine(scrut, []) do
      {{:ty, cname}, cargs} ->
        if data_ctor?(ctx.book, cname) do
          case Enum.find(arms, fn {c, bs, _} -> c == cname and length(bs) == length(cargs) end) do
            {_, bs, body} ->
              subst = Enum.zip(bs, cargs) |> Map.new()
              {:ok, subst_norm(body, subst)}

            nil ->
              :no
          end
        else
          :no
        end

      _ ->
        :no
    end
  end

  defp data_ctor?(book, cname) do
    Enum.any?(book, fn
      %{kind: :data, ctors: ctors} -> Enum.any?(ctors, &(&1.name == cname))
      _ -> false
    end)
  end

  defp subst_norm({:binder, x} = term, subst), do: Map.get(subst, x, term)
  defp subst_norm({:app, f, a}, subst), do: {:app, subst_norm(f, subst), subst_norm(a, subst)}
  defp subst_norm({:su, t}, subst), do: {:su, subst_norm(t, subst)}

  defp subst_norm({:idt, a, x, y}, subst),
    do: {:idt, subst_norm(a, subst), subst_norm(x, subst), subst_norm(y, subst)}

  defp subst_norm({:pathp, i, a, x, y}, subst),
    do:
      {:pathp, i, subst_norm(a, Map.delete(subst, i)), subst_norm(x, subst), subst_norm(y, subst)}

  defp subst_norm({:plam, i, t}, subst), do: {:plam, i, subst_norm(t, Map.delete(subst, i))}
  defp subst_norm({:papp, p, r}, subst), do: {:papp, subst_norm(p, subst), subst_norm(r, subst)}

  defp subst_norm({:coe, r, s, i, a, e}, subst),
    do:
      {:coe, subst_norm(r, subst), subst_norm(s, subst), i, subst_norm(a, Map.delete(subst, i)),
       subst_norm(e, subst)}

  defp subst_norm({:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, subst) do
    {:hcom, subst_norm(r, subst), subst_norm(s, subst), j, subst_norm(a, Map.delete(subst, j)),
     subst_norm(x, subst), k0, subst_norm(u0, Map.delete(subst, k0)), k1,
     subst_norm(u1, Map.delete(subst, k1)), jc, subst_norm(c, Map.delete(subst, jc))}
  end

  defp subst_norm({:trunc, a}, subst), do: {:trunc, subst_norm(a, subst)}
  defp subst_norm({:tinc, a}, subst), do: {:tinc, subst_norm(a, subst)}

  defp subst_norm({:tsquash, x, y, r}, subst),
    do: {:tsquash, subst_norm(x, subst), subst_norm(y, subst), subst_norm(r, subst)}

  defp subst_norm({:trec, a, b, h, f, e}, subst) do
    {:trec, subst_norm(a, subst), subst_norm(b, subst), subst_norm(h, subst),
     subst_norm(f, subst), subst_norm(e, subst)}
  end

  defp subst_norm({:quot, a, r}, subst),
    do: {:quot, subst_norm(a, subst), subst_norm(r, subst)}

  defp subst_norm({:qcls, a}, subst), do: {:qcls, subst_norm(a, subst)}

  defp subst_norm({:qeq, a, b, rel, r}, subst) do
    {:qeq, subst_norm(a, subst), subst_norm(b, subst), subst_norm(rel, subst),
     subst_norm(r, subst)}
  end

  defp subst_norm({:qsquash, p, q, r}, subst),
    do: {:qsquash, subst_norm(p, subst), subst_norm(q, subst), subst_norm(r, subst)}

  defp subst_norm({:qind, a, r, b, h, f, resp, e}, subst) do
    {:qind, subst_norm(a, subst), subst_norm(r, subst), subst_norm(b, subst),
     subst_norm(h, subst), subst_norm(f, subst), subst_norm(resp, subst), subst_norm(e, subst)}
  end

  defp subst_norm({:pdiscr, b, p}, subst),
    do: {:pdiscr, subst_norm(b, subst), subst_norm(p, subst)}

  defp subst_norm({:slen, a}, subst), do: {:slen, subst_norm(a, subst)}
  defp subst_norm({:seq, a, b}, subst), do: {:seq, subst_norm(a, subst), subst_norm(b, subst)}
  defp subst_norm({:sbytes, a}, subst), do: {:sbytes, subst_norm(a, subst)}

  defp subst_norm({:bsub, s, o, n}, subst),
    do: {:bsub, subst_norm(s, subst), subst_norm(o, subst), subst_norm(n, subst)}

  defp subst_norm({:xeq, a, b}, subst), do: {:xeq, subst_norm(a, subst), subst_norm(b, subst)}
  defp subst_norm({:beq, a, b}, subst), do: {:beq, subst_norm(a, subst), subst_norm(b, subst)}

  defp subst_norm({:word, op, args}, subst),
    do: {:word, op, Enum.map(args, &subst_norm(&1, subst))}

  defp subst_norm({:mdata, e, arms}, subst) do
    arms1 =
      Enum.map(arms, fn {c, bs, b} ->
        s1 = Map.drop(subst, bs)
        {c, bs, subst_norm(b, s1)}
      end)

    {:mdata, subst_norm(e, subst), arms1}
  end

  defp subst_norm({:munit, e, u}, subst),
    do: {:munit, subst_norm(e, subst), subst_norm(u, subst)}

  defp subst_norm(other, _subst), do: other

  defp parse_std_le(a, b, env, ctx, next_id) do
    if std_le?(ctx.book) do
      with {:ok, left} <- nat_end(a, env),
           {:ok, right} <- nat_end(b, env) do
        {:ok, {:le, left, right}, next_id}
      else
        _ -> :no
      end
    else
      :no
    end
  end

  defp std_le?(book) when is_list(book) do
    file = Std.id("le.muro")

    Enum.any?(book, fn d ->
      Map.get(d, :name) == "Le" and Map.get(d, :mode) == :spec and Map.get(d, :file) == file
    end)
  end

  # A closed `0` is `:ze`. A closed decimal is `{:nat, n}`. A closed
  # chain of `suc` over either is that value plus one per `suc`. The
  # same chain over an earlier `Nat` field, an unwrapped `Maybe Nat`,
  # or `strLen` of an earlier `String` field is that value plus `k`.
  defp nat_end(t, env), do: nat_spine(t, env, 0)

  defp nat_spine({:su, t}, env, k), do: nat_spine(t, env, k + 1)
  defp nat_spine(:ze, _env, k), do: {:ok, {:n, k}}

  defp nat_spine({:nat, n}, _env, k) when is_integer(n) and n >= 0, do: {:ok, {:n, n + k}}

  defp nat_spine({:binder, name}, env, k) when is_binary(name) do
    case Map.fetch(env, name) do
      {:ok, {:nat, ref}} -> {:ok, var_end(ref, k)}
      _ -> :no
    end
  end

  defp nat_spine({:slen, {:binder, name}}, env, k) when is_binary(name) do
    case Map.fetch(env, name) do
      {:ok, {:str, ref}} -> {:ok, slen_end(ref, k)}
      _ -> :no
    end
  end

  defp nat_spine(_, _, _), do: :no

  defp var_end(ref, 0), do: {:v, ref}
  defp var_end(ref, k) when is_integer(k) and k > 0, do: {:v, ref, k}

  defp slen_end(ref, 0), do: {:slen, ref}
  defp slen_end(ref, k) when is_integer(k) and k > 0, do: {:slen, ref, k}

  defp attach_le({:ok, codec}, layout, ctor, ctx) do
    if Enum.any?(layout, &match?({:check, _, _, _, _}, &1)) do
      with :ok <- check_constraint_scales(codec, layout, ctor, ctx) do
        {:ok, {:with_le, codec, layout}}
      end
    else
      {:ok, codec}
    end
  end

  defp attach_le(other, _layout, _ctor, _ctx), do: other

  defp check_constraint_scales(inner_codec, layout, ctor, ctx) do
    units = host_field_units(inner_codec, ctx)

    Enum.reduce_while(layout, :ok, fn
      {:check, idx, name, _erased?, constraint}, :ok ->
        case check_scale_in(constraint, units, %{}) do
          :ok ->
            {:cont, :ok}

          {:mismatch, u1, u2} ->
            {:halt, {:error, blame(ctx, scale_mismatch_msg(ctor.name, idx, name, u1, u2))}}
        end

      _, :ok ->
        {:cont, :ok}
    end)
  end

  defp host_field_units(codec, ctx) do
    codecs =
      case codec do
        {:const, _, _} ->
          []

        {:wrap, _, c} ->
          [c]

        {:unwrap, _, c} ->
          [c]

        {:tuple, _, comps} ->
          for {:field, c} <- comps, do: c

        {:map, _, _, entries} ->
          Enum.flat_map(entries, fn
            {:field, _, c} -> [c]
            {:opt, _, _, _, c, _} -> [c]
            _ -> []
          end)

        _ ->
          []
      end

    codecs
    |> Enum.with_index()
    |> Map.new(fn {c, i} -> {i, codec_unit(c, ctx, MapSet.new())} end)
  end

  defp codec_unit({:num, wire, scale, _}, _ctx, _seen) when wire in [:dec, :dec_round, :dec_str],
    do: {:decimal, scale}

  defp codec_unit({:timestamp}, _ctx, _seen), do: :timestamp
  defp codec_unit({:timestamp_minutes}, _ctx, _seen), do: :timestamp_minutes
  defp codec_unit({:nat}, _ctx, _seen), do: :integer
  defp codec_unit({:integer_string}, _ctx, _seen), do: :integer
  defp codec_unit({:num, _, 0, _}, _ctx, _seen), do: :integer
  defp codec_unit({:nullable, _, _, inner}, ctx, seen), do: codec_unit(inner, ctx, seen)
  defp codec_unit({:signed_num, _, _, inner}, ctx, seen), do: codec_unit(inner, ctx, seen)
  defp codec_unit({:else, inner, _}, ctx, seen), do: codec_unit(inner, ctx, seen)

  # A single-constructor newtype is the value of its one field, so a match on
  # it binds that field with the field's unit.
  defp codec_unit({:wrap, _, inner}, ctx, seen), do: codec_unit(inner, ctx, seen)
  defp codec_unit({:unwrap, _, inner}, ctx, seen), do: codec_unit(inner, ctx, seen)
  defp codec_unit({:with_le, inner, _}, ctx, seen), do: codec_unit(inner, ctx, seen)

  # A named type compiles to a call of its own codec. Resolve the call to that
  # codec, and stop at a cycle such as `repr Loop := Loop`.
  defp codec_unit({:call, fun}, ctx, seen) do
    if MapSet.member?(seen, fun) do
      :other
    else
      case named_repr(fun, ctx) do
        {:ok, d} -> repr_unit(d, ctx, MapSet.put(seen, fun))
        :error -> :other
      end
    end
  end

  defp codec_unit(_, _ctx, _seen), do: :other

  # A named type is resolved from its parsed repr body, never by compiling it
  # again: compiling runs the constraint scale check, which resolves named
  # types, so a recursive type would compile itself forever. `seen` holds the
  # named codecs already on the path, so a cycle stops at `:other`.
  defp named_repr(fun, ctx) do
    found =
      Enum.find(ctx.reprs, fn {_name, d} -> snake(Map.get(d, :name, "")) == fun end)

    case found do
      {_name, d} -> {:ok, d}
      nil -> :error
    end
  end

  # The unit of a named type. A bare shape is a newtype, a number, or an alias,
  # and its unit is the shape's unit. A tuple or map is one constructor whose
  # payloads are its binding components, and a choice gives each constructor
  # the payloads of its arm. A choice of constants only (an enum) has no
  # numeric payload and stays `:other`.
  defp repr_unit(d, ctx, seen) do
    case Map.get(d, :body) do
      {:tuple, shapes} ->
        single_ctor_unit(d, ctx, component_units(shapes, ctx, seen))

      {:map, _, entries} ->
        units = component_units(Enum.map(entries, fn {_key, shape} -> shape end), ctx, seen)
        single_ctor_unit(d, ctx, units)

      {:choice, variants} ->
        ctors =
          Map.new(variants, fn {name, shape} ->
            {ctor_atom(name), arm_units(shape, ctx, seen)}
          end)

        if Enum.all?(ctors, fn {_ctor, units} -> units == [] end),
          do: :other,
          else: {:ctors, ctors}

      body ->
        shape_unit(body, ctx, seen)
    end
  end

  defp single_ctor_unit(d, ctx, units) do
    case find_data(ctx.book, d.name) do
      %{ctors: [ctor]} -> {:ctors, %{ctor_atom(ctor.name) => units}}
      _ -> :other
    end
  end

  defp arm_units({:tuple, shapes}, ctx, seen), do: component_units(shapes, ctx, seen)

  defp arm_units({:map, _, entries}, ctx, seen),
    do: component_units(Enum.map(entries, fn {_key, shape} -> shape end), ctx, seen)

  defp arm_units(shape, ctx, seen) do
    if const_shape?(shape), do: [], else: [shape_unit(shape, ctx, seen)]
  end

  # Binding components take the constructor's fields in declaration order.
  # Constant components are tags and bind no field.
  defp component_units(shapes, ctx, seen) do
    for shape <- shapes, not const_shape?(shape), do: shape_unit(shape, ctx, seen)
  end

  defp shape_unit({:decimal, scale, _}, _ctx, _seen), do: {:decimal, scale}
  defp shape_unit({:decimal_rounded, scale, _}, _ctx, _seen), do: {:decimal, scale}
  defp shape_unit({:decimal_string, scale, _}, _ctx, _seen), do: {:decimal, scale}
  defp shape_unit({:integer}, _ctx, _seen), do: :integer
  defp shape_unit({:integer, _}, _ctx, _seen), do: :integer
  defp shape_unit({:integer_string}, _ctx, _seen), do: :integer
  defp shape_unit({:integer_string, _}, _ctx, _seen), do: :integer
  defp shape_unit({:timestamp}, _ctx, _seen), do: :timestamp
  defp shape_unit({:timestamp_minutes}, _ctx, _seen), do: :timestamp_minutes
  defp shape_unit({:signed, inner}, ctx, seen), do: shape_unit(inner, ctx, seen)
  defp shape_unit({:nullable, inner}, ctx, seen), do: shape_unit(inner, ctx, seen)
  defp shape_unit({:optional, inner}, ctx, seen), do: shape_unit(inner, ctx, seen)
  defp shape_unit({:else, inner, _}, ctx, seen), do: shape_unit(inner, ctx, seen)
  defp shape_unit({:ref, "Nat"}, _ctx, _seen), do: :integer

  defp shape_unit({:ref, name}, ctx, seen) do
    fun = snake(name)

    cond do
      MapSet.member?(seen, fun) ->
        :other

      true ->
        case Map.fetch(ctx.reprs, name) do
          {:ok, d} -> repr_unit(d, ctx, MapSet.put(seen, fun))
          :error -> :other
        end
    end
  end

  defp shape_unit(_, _ctx, _seen), do: :other

  defp check_scale_in({:le, a, b}, host_units, local_units) do
    ua = end_unit(a, host_units, local_units)
    ub = end_unit(b, host_units, local_units)

    if ua != :none and ub != :none and ua != ub and (scaled_unit?(ua) or scaled_unit?(ub)) do
      {:mismatch, ua, ub}
    else
      :ok
    end
  end

  defp check_scale_in({:maybe, {:host, hi}, _, _, local_id, cn, cj}, host_units, local_units) do
    with :ok <- check_scale_in(cn, host_units, local_units) do
      u = Map.get(host_units, hi, :other)
      check_scale_in(cj, host_units, Map.put(local_units, local_id, u))
    end
  end

  defp check_scale_in({:or, _, _, ca, cb}, host_units, local_units) do
    with :ok <- check_scale_in(ca, host_units, local_units) do
      check_scale_in(cb, host_units, local_units)
    end
  end

  defp check_scale_in({:cases, ref, arms}, host_units, local_units) do
    unit = scrut_unit(ref, host_units, local_units)

    Enum.reduce_while(arms, :ok, fn {ctor, binders, body}, :ok ->
      locals =
        binders
        |> Enum.with_index()
        |> Enum.reduce(local_units, fn {{id, kind}, i}, acc ->
          Map.put(acc, id, binder_unit(kind, payload_unit(unit, ctor, i)))
        end)

      case check_scale_in(body, host_units, locals) do
        :ok -> {:cont, :ok}
        other -> {:halt, other}
      end
    end)
  end

  defp check_scale_in(_, _, _), do: :ok

  defp scrut_unit({:host, i}, host_units, _local_units), do: Map.get(host_units, i, :other)
  defp scrut_unit({:local, id}, _host_units, local_units), do: Map.get(local_units, id, :other)

  # The unit of payload binder `i` of arm `ctor`. A scalar scrutinee (a signed
  # magnitude, a newtype's one field) gives every binder its own unit. A
  # structured scrutinee gives binder `i` the unit of field `i` of that
  # constructor. A constructor the structured unit does not name is a wrapper
  # around the value itself, such as `just` of `Maybe Pair` or the constructor
  # of a newtype `repr Wrap := Pair`. Its one payload is that value, so the
  # binder keeps the structured unit and a nested match reads it.
  defp payload_unit({:ctors, ctors} = unit, ctor, i) do
    case Map.fetch(ctors, ctor) do
      {:ok, units} -> Enum.at(units, i, :other)
      :error -> unit
    end
  end

  defp payload_unit(unit, _ctor, _i), do: unit

  # The magnitude of a signed number, and the payload of a nested constructor,
  # carry the scrutinee's unit. A string or an opaque payload does not.
  defp binder_unit(:nat, unit), do: scalar_unit(unit)
  defp binder_unit({:ctors, _}, unit), do: unit
  defp binder_unit(_, _), do: :other

  defp scalar_unit({:ctors, _}), do: :other
  defp scalar_unit(unit), do: unit

  defp end_unit({:v, {:host, i}}, host_units, _local_units), do: Map.get(host_units, i, :none)
  defp end_unit({:v, {:host, i}, _}, host_units, _local_units), do: Map.get(host_units, i, :none)
  defp end_unit({:v, {:local, id}}, _host_units, local_units), do: Map.get(local_units, id, :none)

  defp end_unit({:v, {:local, id}, _}, _host_units, local_units),
    do: Map.get(local_units, id, :none)

  defp end_unit(_, _, _), do: :none

  defp scaled_unit?({:decimal, _}), do: true
  defp scaled_unit?(:timestamp), do: true
  defp scaled_unit?(:timestamp_minutes), do: true
  defp scaled_unit?(_), do: false

  defp scale_mismatch_msg(ctor, idx, name, u1, u2) do
    label = if is_binary(name), do: "field #{name}", else: "field #{idx}"

    "constructor #{ctor} #{label} compares #{unit_name(u1)} and #{unit_name(u2)} fields; use the same scale on both fields"
  end

  defp unit_name({:decimal, s}), do: "decimal #{s}"
  defp unit_name(:integer), do: "integer"
  defp unit_name(:timestamp), do: "timestamp"
  defp unit_name(:timestamp_minutes), do: "timestamp minutes"
  defp unit_name(_), do: "incompatible"

  defp le_host_names(codec, dec, enc) do
    codec
    |> le_ctors([])
    |> Enum.flat_map(fn ctor ->
      suffix = Atom.to_string(ctor)
      ["muro_repr_host_#{dec}_#{suffix}", "muro_repr_host_#{enc}_value_#{suffix}"]
    end)
  end

  defp le_ctors({:with_le, inner, _}, acc), do: [codec_ctor(inner) | acc]
  defp le_ctors({:choice, arms}, acc), do: Enum.reduce(arms, acc, &le_ctors/2)
  defp le_ctors(_, acc), do: acc

  defp drop_pi(ty, 0), do: ty
  defp drop_pi({:pi, _, _, _, b}, n) when n > 0, do: drop_pi(b, n - 1)
  defp drop_pi({:ann, t, _}, n), do: drop_pi(t, n)
  defp drop_pi(ty, _), do: ty

  defp split_db({:ann, t, _}, env), do: split_db(t, env)

  # An erased field is not a host value. The binder stays in `env` so a
  # later field's type still names it. Emit drops the same `:erased`
  # positions (`q == :erased`). A grade pair is affine by the time a
  # value is built, so it stays a field.
  defp split_db({:pi, q, a, x, b}, env) do
    a1 = norm_db(a, env)
    {fs, ret} = split_db(b, [{:binder, x} | env])
    {[{q, binder_name(x), a1} | fs], ret}
  end

  defp split_db(ret, env), do: {[], norm_db(ret, env)}

  defp split_named({:ann, t, _}, pnames, binders), do: split_named(t, pnames, binders)

  defp split_named({:pi, q, a, x, b}, pnames, binders) do
    a1 = norm_named(a, pnames, binders)
    {fs, ret} = split_named(b, pnames, [x | binders])
    {[{q, binder_name(x), a1} | fs], ret}
  end

  defp split_named(ret, pnames, binders), do: {[], norm_named(ret, pnames, binders)}

  defp binder_name(name) when is_binary(name), do: name
  defp binder_name(_), do: nil

  defp norm_db({:var, i}, env) when is_integer(i) do
    case Enum.at(env, i) do
      nil -> {:binder, "?"}
      val -> val
    end
  end

  defp norm_db({:def, n}, _env), do: {:ty, n}
  defp norm_db({:app, f, a}, env), do: {:app, norm_db(f, env), norm_db(a, env)}
  defp norm_db({:prod, a, b}, env), do: {:prod, norm_db(a, env), norm_db(b, env)}
  defp norm_db({:stream, a}, env), do: {:stream, norm_db(a, env)}
  defp norm_db({:bufty, a}, env), do: {:bufty, norm_db(a, env)}
  defp norm_db({:tensor, a, b}, env), do: {:tensor, norm_db(a, env), norm_db(b, env)}

  defp norm_db({:pi, q, a, x, b}, env),
    do: {:pi, q, norm_db(a, env), x, norm_db(b, [{:binder, x} | env])}

  defp norm_db({:ann, t, _}, env), do: norm_db(t, env)
  defp norm_db({:su, t}, env), do: {:su, norm_db(t, env)}

  defp norm_db({:idt, a, x, y}, env),
    do: {:idt, norm_db(a, env), norm_db(x, env), norm_db(y, env)}

  defp norm_db({:pathp, i, a, x, y}, env),
    do: {:pathp, i, norm_db(a, [{:binder, i} | env]), norm_db(x, env), norm_db(y, env)}

  defp norm_db({:plam, i, t}, env), do: {:plam, i, norm_db(t, [{:binder, i} | env])}
  defp norm_db({:papp, p, r}, env), do: {:papp, norm_db(p, env), norm_db(r, env)}

  defp norm_db({:coe, r, s, i, a, e}, env),
    do:
      {:coe, norm_db(r, env), norm_db(s, env), i, norm_db(a, [{:binder, i} | env]),
       norm_db(e, env)}

  defp norm_db({:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, env) do
    {:hcom, norm_db(r, env), norm_db(s, env), j, norm_db(a, [{:binder, j} | env]),
     norm_db(x, env), k0, norm_db(u0, [{:binder, k0} | env]), k1,
     norm_db(u1, [{:binder, k1} | env]), jc, norm_db(c, [{:binder, jc} | env])}
  end

  defp norm_db({:trunc, a}, env), do: {:trunc, norm_db(a, env)}
  defp norm_db({:tinc, a}, env), do: {:tinc, norm_db(a, env)}

  defp norm_db({:tsquash, x, y, r}, env),
    do: {:tsquash, norm_db(x, env), norm_db(y, env), norm_db(r, env)}

  defp norm_db({:trec, a, b, h, f, e}, env) do
    {:trec, norm_db(a, env), norm_db(b, env), norm_db(h, env), norm_db(f, env), norm_db(e, env)}
  end

  defp norm_db({:quot, a, r}, env), do: {:quot, norm_db(a, env), norm_db(r, env)}
  defp norm_db({:qcls, a}, env), do: {:qcls, norm_db(a, env)}

  defp norm_db({:qeq, a, b, rel, r}, env),
    do: {:qeq, norm_db(a, env), norm_db(b, env), norm_db(rel, env), norm_db(r, env)}

  defp norm_db({:qsquash, p, q, r}, env),
    do: {:qsquash, norm_db(p, env), norm_db(q, env), norm_db(r, env)}

  defp norm_db({:qind, a, r, b, h, f, resp, e}, env) do
    {:qind, norm_db(a, env), norm_db(r, env), norm_db(b, env), norm_db(h, env), norm_db(f, env),
     norm_db(resp, env), norm_db(e, env)}
  end

  defp norm_db({:pdiscr, b, p}, env),
    do: {:pdiscr, norm_db(b, env), norm_db(p, env)}

  defp norm_db({:slen, a}, env), do: {:slen, norm_db(a, env)}
  defp norm_db({:seq, a, b}, env), do: {:seq, norm_db(a, env), norm_db(b, env)}
  defp norm_db({:sbytes, a}, env), do: {:sbytes, norm_db(a, env)}

  defp norm_db({:bsub, s, o, n}, env),
    do: {:bsub, norm_db(s, env), norm_db(o, env), norm_db(n, env)}

  defp norm_db({:xeq, a, b}, env), do: {:xeq, norm_db(a, env), norm_db(b, env)}
  defp norm_db({:beq, a, b}, env), do: {:beq, norm_db(a, env), norm_db(b, env)}
  defp norm_db({:word, op, args}, env), do: {:word, op, Enum.map(args, &norm_db(&1, env))}

  defp norm_db({:mdata, e, _p, bs}, env) do
    arms =
      Enum.map(bs, fn {cname, ar, body} ->
        bnames =
          if ar == 0 do
            []
          else
            Enum.map(0..(ar - 1), &"__m#{length(env)}_#{&1}")
          end

        env1 = (bnames |> Enum.map(&{:binder, &1}) |> Enum.reverse()) ++ env
        {cname, bnames, norm_db(body, env1)}
      end)

    {:mdata, norm_db(e, env), arms}
  end

  defp norm_db({:munit, e, _p, u}, env), do: {:munit, norm_db(e, env), norm_db(u, env)}

  defp norm_db(other, _env), do: other

  defp norm_named({:var, n}, pnames, binders) when is_binary(n) do
    cond do
      n in binders -> {:binder, n}
      n in pnames -> {:param, n}
      true -> {:ty, n}
    end
  end

  defp norm_named({:app, f, a}, pnames, binders),
    do: {:app, norm_named(f, pnames, binders), norm_named(a, pnames, binders)}

  defp norm_named({:prod, a, b}, pnames, binders),
    do: {:prod, norm_named(a, pnames, binders), norm_named(b, pnames, binders)}

  defp norm_named({:stream, a}, pnames, binders), do: {:stream, norm_named(a, pnames, binders)}
  defp norm_named({:bufty, a}, pnames, binders), do: {:bufty, norm_named(a, pnames, binders)}

  defp norm_named({:tensor, a, b}, pnames, binders),
    do: {:tensor, norm_named(a, pnames, binders), norm_named(b, pnames, binders)}

  defp norm_named({:pi, q, a, x, b}, pnames, binders),
    do: {:pi, q, norm_named(a, pnames, binders), x, norm_named(b, pnames, [x | binders])}

  defp norm_named({:ann, t, _}, pnames, binders), do: norm_named(t, pnames, binders)
  defp norm_named({:su, t}, pnames, binders), do: {:su, norm_named(t, pnames, binders)}

  defp norm_named({:idt, a, x, y}, pnames, binders),
    do:
      {:idt, norm_named(a, pnames, binders), norm_named(x, pnames, binders),
       norm_named(y, pnames, binders)}

  defp norm_named({:pathp, i, a, x, y}, pnames, binders),
    do:
      {:pathp, i, norm_named(a, pnames, [i | binders]), norm_named(x, pnames, binders),
       norm_named(y, pnames, binders)}

  defp norm_named({:plam, i, t}, pnames, binders),
    do: {:plam, i, norm_named(t, pnames, [i | binders])}

  defp norm_named({:papp, p, r}, pnames, binders),
    do: {:papp, norm_named(p, pnames, binders), norm_named(r, pnames, binders)}

  defp norm_named({:coe, r, s, i, a, e}, pnames, binders) do
    {:coe, norm_named(r, pnames, binders), norm_named(s, pnames, binders), i,
     norm_named(a, pnames, [i | binders]), norm_named(e, pnames, binders)}
  end

  defp norm_named({:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, pnames, binders) do
    {:hcom, norm_named(r, pnames, binders), norm_named(s, pnames, binders), j,
     norm_named(a, pnames, [j | binders]), norm_named(x, pnames, binders), k0,
     norm_named(u0, pnames, [k0 | binders]), k1, norm_named(u1, pnames, [k1 | binders]), jc,
     norm_named(c, pnames, [jc | binders])}
  end

  defp norm_named({:trunc, a}, pnames, binders), do: {:trunc, norm_named(a, pnames, binders)}
  defp norm_named({:tinc, a}, pnames, binders), do: {:tinc, norm_named(a, pnames, binders)}

  defp norm_named({:tsquash, x, y, r}, pnames, binders) do
    {:tsquash, norm_named(x, pnames, binders), norm_named(y, pnames, binders),
     norm_named(r, pnames, binders)}
  end

  defp norm_named({:trec, a, b, h, f, e}, pnames, binders) do
    {:trec, norm_named(a, pnames, binders), norm_named(b, pnames, binders),
     norm_named(h, pnames, binders), norm_named(f, pnames, binders),
     norm_named(e, pnames, binders)}
  end

  defp norm_named({:quot, a, r}, pnames, binders),
    do: {:quot, norm_named(a, pnames, binders), norm_named(r, pnames, binders)}

  defp norm_named({:qcls, a}, pnames, binders), do: {:qcls, norm_named(a, pnames, binders)}

  defp norm_named({:qeq, a, b, rel, r}, pnames, binders) do
    {:qeq, norm_named(a, pnames, binders), norm_named(b, pnames, binders),
     norm_named(rel, pnames, binders), norm_named(r, pnames, binders)}
  end

  defp norm_named({:qsquash, p, q, r}, pnames, binders) do
    {:qsquash, norm_named(p, pnames, binders), norm_named(q, pnames, binders),
     norm_named(r, pnames, binders)}
  end

  defp norm_named({:qind, a, r, b, h, f, resp, e}, pnames, binders) do
    {:qind, norm_named(a, pnames, binders), norm_named(r, pnames, binders),
     norm_named(b, pnames, binders), norm_named(h, pnames, binders),
     norm_named(f, pnames, binders), norm_named(resp, pnames, binders),
     norm_named(e, pnames, binders)}
  end

  defp norm_named({:pdiscr, b, p}, pnames, binders),
    do: {:pdiscr, norm_named(b, pnames, binders), norm_named(p, pnames, binders)}

  defp norm_named({:slen, a}, pnames, binders), do: {:slen, norm_named(a, pnames, binders)}

  defp norm_named({:seq, a, b}, pnames, binders),
    do: {:seq, norm_named(a, pnames, binders), norm_named(b, pnames, binders)}

  defp norm_named({:sbytes, a}, pnames, binders), do: {:sbytes, norm_named(a, pnames, binders)}

  defp norm_named({:bsub, s, o, n}, pnames, binders),
    do:
      {:bsub, norm_named(s, pnames, binders), norm_named(o, pnames, binders),
       norm_named(n, pnames, binders)}

  defp norm_named({:xeq, a, b}, pnames, binders),
    do: {:xeq, norm_named(a, pnames, binders), norm_named(b, pnames, binders)}

  defp norm_named({:beq, a, b}, pnames, binders),
    do: {:beq, norm_named(a, pnames, binders), norm_named(b, pnames, binders)}

  defp norm_named({:word, op, args}, pnames, binders),
    do: {:word, op, Enum.map(args, &norm_named(&1, pnames, binders))}

  defp norm_named({:mdata, e, _x, _p, bs}, pnames, binders) do
    arms =
      Enum.map(bs, fn {cname, bnames, body} ->
        {cname, bnames, norm_named(body, pnames, Enum.reverse(bnames) ++ binders)}
      end)

    {:mdata, norm_named(e, pnames, binders), arms}
  end

  defp norm_named({:munit, e, _x, _p, u}, pnames, binders),
    do: {:munit, norm_named(e, pnames, binders), norm_named(u, pnames, binders)}

  defp norm_named(other, _pnames, _binders), do: other

  defp norm_named_subst({:var, n}, subst) when is_binary(n) do
    case Map.fetch(subst, n) do
      {:ok, val} -> val
      :error -> {:ty, n}
    end
  end

  defp norm_named_subst({:app, f, a}, subst),
    do: {:app, norm_named_subst(f, subst), norm_named_subst(a, subst)}

  defp norm_named_subst({:ann, t, _}, subst), do: norm_named_subst(t, subst)
  defp norm_named_subst({:su, t}, subst), do: {:su, norm_named_subst(t, subst)}

  defp norm_named_subst({:idt, a, x, y}, subst),
    do: {:idt, norm_named_subst(a, subst), norm_named_subst(x, subst), norm_named_subst(y, subst)}

  defp norm_named_subst({:pathp, i, a, x, y}, subst),
    do:
      {:pathp, i, norm_named_subst(a, Map.delete(subst, i)), norm_named_subst(x, subst),
       norm_named_subst(y, subst)}

  defp norm_named_subst({:plam, i, t}, subst),
    do: {:plam, i, norm_named_subst(t, Map.delete(subst, i))}

  defp norm_named_subst({:papp, p, r}, subst),
    do: {:papp, norm_named_subst(p, subst), norm_named_subst(r, subst)}

  defp norm_named_subst({:coe, r, s, i, a, e}, subst) do
    {:coe, norm_named_subst(r, subst), norm_named_subst(s, subst), i,
     norm_named_subst(a, Map.delete(subst, i)), norm_named_subst(e, subst)}
  end

  defp norm_named_subst({:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, subst) do
    {:hcom, norm_named_subst(r, subst), norm_named_subst(s, subst), j,
     norm_named_subst(a, Map.delete(subst, j)), norm_named_subst(x, subst), k0,
     norm_named_subst(u0, Map.delete(subst, k0)), k1, norm_named_subst(u1, Map.delete(subst, k1)),
     jc, norm_named_subst(c, Map.delete(subst, jc))}
  end

  defp norm_named_subst({:trunc, a}, subst), do: {:trunc, norm_named_subst(a, subst)}
  defp norm_named_subst({:tinc, a}, subst), do: {:tinc, norm_named_subst(a, subst)}

  defp norm_named_subst({:tsquash, x, y, r}, subst) do
    {:tsquash, norm_named_subst(x, subst), norm_named_subst(y, subst), norm_named_subst(r, subst)}
  end

  defp norm_named_subst({:trec, a, b, h, f, e}, subst) do
    {:trec, norm_named_subst(a, subst), norm_named_subst(b, subst), norm_named_subst(h, subst),
     norm_named_subst(f, subst), norm_named_subst(e, subst)}
  end

  defp norm_named_subst({:quot, a, r}, subst),
    do: {:quot, norm_named_subst(a, subst), norm_named_subst(r, subst)}

  defp norm_named_subst({:qcls, a}, subst), do: {:qcls, norm_named_subst(a, subst)}

  defp norm_named_subst({:qeq, a, b, rel, r}, subst) do
    {:qeq, norm_named_subst(a, subst), norm_named_subst(b, subst), norm_named_subst(rel, subst),
     norm_named_subst(r, subst)}
  end

  defp norm_named_subst({:qsquash, p, q, r}, subst) do
    {:qsquash, norm_named_subst(p, subst), norm_named_subst(q, subst), norm_named_subst(r, subst)}
  end

  defp norm_named_subst({:qind, a, r, b, h, f, resp, e}, subst) do
    {:qind, norm_named_subst(a, subst), norm_named_subst(r, subst), norm_named_subst(b, subst),
     norm_named_subst(h, subst), norm_named_subst(f, subst), norm_named_subst(resp, subst),
     norm_named_subst(e, subst)}
  end

  defp norm_named_subst({:pdiscr, b, p}, subst),
    do: {:pdiscr, norm_named_subst(b, subst), norm_named_subst(p, subst)}

  defp norm_named_subst({:slen, a}, subst), do: {:slen, norm_named_subst(a, subst)}

  defp norm_named_subst({:seq, a, b}, subst),
    do: {:seq, norm_named_subst(a, subst), norm_named_subst(b, subst)}

  defp norm_named_subst({:sbytes, a}, subst), do: {:sbytes, norm_named_subst(a, subst)}

  defp norm_named_subst({:bsub, s, o, n}, subst),
    do:
      {:bsub, norm_named_subst(s, subst), norm_named_subst(o, subst), norm_named_subst(n, subst)}

  defp norm_named_subst({:xeq, a, b}, subst),
    do: {:xeq, norm_named_subst(a, subst), norm_named_subst(b, subst)}

  defp norm_named_subst({:beq, a, b}, subst),
    do: {:beq, norm_named_subst(a, subst), norm_named_subst(b, subst)}

  defp norm_named_subst({:word, op, args}, subst),
    do: {:word, op, Enum.map(args, &norm_named_subst(&1, subst))}

  defp norm_named_subst({:mdata, e, _x, _p, bs}, subst) do
    arms =
      Enum.map(bs, fn {cname, bnames, body} ->
        s1 = Enum.reduce(bnames, subst, fn b, acc -> Map.put(acc, b, {:binder, b}) end)
        {cname, bnames, norm_named_subst(body, s1)}
      end)

    {:mdata, norm_named_subst(e, subst), arms}
  end

  defp norm_named_subst({:munit, e, _x, _p, u}, subst),
    do: {:munit, norm_named_subst(e, subst), norm_named_subst(u, subst)}

  defp norm_named_subst(other, _subst), do: other

  defp type_name({:ty, name}), do: name
  defp type_name(_), do: nil

  defp bare_type?({:ty, _}), do: true
  defp bare_type?(:nat), do: true
  defp bare_type?(:string), do: true
  defp bare_type?(_), do: false

  defp show_ty(:nat), do: "Nat"
  defp show_ty(:string), do: "String"
  defp show_ty(:atom), do: "Atom"
  defp show_ty(:unit), do: "Unit"
  defp show_ty(:empty), do: "Empty"
  defp show_ty(:i64), do: "I64"
  defp show_ty({:word, {:ty, :u8}, []}), do: "U8"
  defp show_ty({:word, {:ty, :u32}, []}), do: "U32"
  defp show_ty({:word, {:ty, :u64}, []}), do: "U64"
  defp show_ty(:f32ty), do: "F32"
  defp show_ty(:typ), do: "Type"
  defp show_ty({:param, n}), do: n
  defp show_ty({:ty, n}), do: n
  defp show_ty({:binder, n}), do: n
  defp show_ty({:prod, a, b}), do: "(#{show_ty(a)} × #{show_ty(b)})"
  defp show_ty({:stream, a}), do: "Stream #{show_ty(a)}"
  defp show_ty({:bufty, a}), do: "Buf #{show_ty(a)}"
  defp show_ty({:tensor, _, _}), do: "Tensor"
  defp show_ty({:pi, _, a, _, b}), do: "(#{show_ty(a)} → #{show_ty(b)})"

  defp show_ty({:app, f, a}) do
    arg = show_ty(a)

    arg =
      if match?({:app, _, _}, a) or match?({:prod, _, _}, a) or match?({:pi, _, _, _, _}, a),
        do: "(#{arg})",
        else: arg

    "#{show_ty(f)} #{arg}"
  end

  defp show_ty(other), do: inspect(other)

  defp decimal_name(word, scale, :cap, :exact), do: "#{word} #{scale}"
  defp decimal_name(word, scale, :wide, :exact), do: "#{word} #{scale} wide"
  defp decimal_name(word, scale, {:to, n}, :exact), do: "#{word} #{scale} to #{n}"
  defp decimal_name(word, scale, :cap, :rounded), do: "#{word} #{scale} rounded"
  defp decimal_name(word, scale, :wide, :rounded), do: "#{word} #{scale} rounded wide"

  defp decimal_name(word, scale, {:to, n}, :rounded),
    do: "#{word} #{scale} rounded to #{n}"

  defp signed_name({:integer}), do: "signed"
  defp signed_name({:integer, :wide}), do: "signed wide"
  defp signed_name({:integer, {:to, n}}), do: "signed to #{n}"
  defp signed_name({:integer_string}), do: "signed string"
  defp signed_name({:integer_string, :wide}), do: "signed string wide"
  defp signed_name({:integer_string, {:to, n}}), do: "signed string to #{n}"

  defp signed_name({:decimal, scale, bound}),
    do: "signed " <> decimal_name("decimal", scale, bound, :exact)

  defp signed_name({:decimal_rounded, scale, bound}),
    do: "signed " <> decimal_name("decimal", scale, bound, :rounded)

  defp signed_name({:decimal_string, scale, bound}),
    do: "signed " <> decimal_name("decimal string", scale, bound, :exact)

  defp signed_name(_), do: "signed"

  # -- shapes ----------------------------------------------------------------

  defp const_shape?({nil}), do: true
  defp const_shape?({:atom, _}), do: true
  defp const_shape?({:string, _}), do: true
  defp const_shape?(_), do: false

  defp const_literal({nil}), do: nil
  defp const_literal({:atom, n}), do: String.to_atom(n)
  defp const_literal({:string, s}), do: s

  defp components_of(shape), do: [shape]

  defp bind_count(shapes), do: Enum.count(shapes, &(not const_shape?(&1)))

  defp ctor_atom(name), do: String.to_atom(Emit.elixir_atom_name(name))

  # `Entry` stays `entry`, so `decode_entry` stays. Two types that still
  # snake together keep colliding in `collide/4`. A suffix that would be
  # an invalid function name, or that contains `__`, uses `elixir_base/1`.
  @doc false
  def snake_ident(name) when is_binary(name) do
    raw =
      name
      |> String.replace("-", "_")
      |> String.replace("'", "_")
      |> String.replace(~r/([a-z0-9])([A-Z])/, "\\1_\\2")
      |> String.downcase()

    fun = "decode_" <> raw

    if String.match?(fun, ~r/^[a-z_][A-Za-z0-9_]*$/) and not String.contains?(fun, "__") do
      raw
    else
      Emit.elixir_base(name)
    end
  end

  defp snake(name), do: snake_ident(name)

  defp blame(%{entry: d}, msg), do: blame(d, msg)

  defp blame(d, msg) do
    "#{Print.loc_prefix(Map.get(d, :loc))}repr #{d.name}: #{msg}"
  end

  defp features(codec, acc) do
    case codec do
      {:nat} ->
        acc |> MapSet.put(:nat) |> MapSet.put(:decode_nat)

      {:str} ->
        MapSet.put(acc, :str)

      {:timestamp} ->
        MapSet.put(acc, :timestamp)

      {:timestamp_minutes} ->
        acc |> MapSet.put(:timestamp) |> MapSet.put(:timestamp_minutes)

      {:integer_string} ->
        MapSet.put(acc, :integer_string)

      {:num, :dec_round, _, _} ->
        acc |> MapSet.put(:number) |> MapSet.put(:round)

      {:num, _, _, _} ->
        MapSet.put(acc, :number)

      {:signed_num, _, _, {:num, :dec_round, _, _} = inner} ->
        features(inner, MapSet.put(acc, :signed_round))

      {:signed_num, _, _, inner} ->
        features(inner, MapSet.put(acc, :signed_num))

      {:with_le, inner, layout} ->
        acc1 =
          Enum.reduce(layout, acc, fn
            {:check, _, _, _, {:le, _, _}}, a ->
              MapSet.put(a, :le)

            {:check, _, _, _, c}, a ->
              a = MapSet.put(a, :constraint)
              if has_nested_le?(c), do: MapSet.put(a, :check_le), else: a

            _, a ->
              a
          end)

        features(inner, acc1)

      {:bool} ->
        MapSet.put(acc, :bool)

      {:const, _, _} ->
        acc

      {:call, _} ->
        acc

      {:list, _, _, el} ->
        features(el, MapSet.put(acc, :list))

      {:nullable, _, _, el} ->
        features(el, MapSet.put(acc, :nullable))

      {:wrap, _, el} ->
        features(el, acc)

      {:unwrap, _, el} ->
        features(el, acc)

      {:opt, _, _, _, el, _} ->
        features(el, MapSet.put(acc, :optional))

      {:interned, :nat, _} ->
        acc |> MapSet.put(:nat) |> MapSet.put(:interned) |> MapSet.put(:interned_nat)

      {:interned, {:bin, _, _, _}, _} ->
        acc |> MapSet.put(:interned) |> MapSet.put(:bin)

      {:map_of, key, val, _} ->
        features(key, features(val, MapSet.put(acc, :map_of)))

      {:else, inner, {:num, _}} ->
        features(
          inner,
          MapSet.put(acc, :fallback)
        )

      {:else, inner, _} ->
        features(inner, MapSet.put(acc, :fallback))

      {:tuple, _, comps} ->
        Enum.reduce(comps, acc, fn
          {:tag, _}, a -> MapSet.put(a, :expect)
          {:field, c}, a -> features(c, a)
        end)

      {:map, open?, _, entries} ->
        acc =
          cond do
            open? and entries != [] -> MapSet.put(acc, :ambiguous)
            not open? -> MapSet.put(acc, :extra)
            true -> acc
          end

        Enum.reduce(entries, acc, fn
          {:tag, _, _}, a -> MapSet.put(a, :tag)
          {:field, _, c}, a -> features(c, MapSet.put(a, :fetch))
          {:opt, _, _, _, c, _}, a -> features(c, MapSet.put(a, :optional))
        end)

      {:choice, arms} ->
        Enum.reduce(arms, acc, &features(&1, &2))
    end
  end

  # -- render ----------------------------------------------------------------

  defp render(plans) do
    by_fun = Map.new(plans, fn {d, codec} -> {snake(d.name), codec} end)
    funs = Enum.map_join(plans, "\n\n", fn {d, codec} -> render_pair(d, codec, by_fun) end)
    feats = Enum.reduce(plans, MapSet.new(), fn {_, codec}, acc -> features(codec, acc) end)
    helpers = render_helpers(feats)
    source = String.trim(funs <> "\n\n" <> helpers) <> "\n"
    preformat(source)
  end

  # Format the codec on its own, then drop the dummy module wrapper.
  # `emit_module/2` indents the result by two spaces. A book with no
  # repr never reaches this function, so its module text stays as it was.
  defp preformat(source) do
    wrapped = "defmodule MuroReprTmp do\n" <> indent_block(source, 2) <> "end\n"

    formatted =
      wrapped
      |> Code.format_string!()
      |> IO.iodata_to_binary()
      |> String.trim_trailing("\n")

    formatted
    |> String.split("\n")
    |> Enum.drop(1)
    |> Enum.drop(-1)
    |> Enum.map(fn
      "  " <> rest -> rest
      "" -> ""
      other -> other
    end)
    |> Enum.join("\n")
    |> Kernel.<>("\n")
  end

  defp render_pair(d, codec, plans) do
    fun = snake(d.name)
    dec = "decode_" <> fun
    enc = "encode_" <> fun
    priv = enc <> "_value"

    """
    def #{dec}(value), do: #{dec}(value, muro_repr_table_new())

    def #{dec}(value, table) do
      table = muro_repr_table_check(table, #{inspect(dec)})
      #{dec}(value, [], table)
    end

    #{render_decode(dec, codec, plans)}

    def #{enc}(value, table) do
      table = muro_repr_table_check(table, #{inspect(enc)})
      #{priv}(value, table)
    end

    #{render_encode(priv, codec, enc)}
    """
    |> String.trim()
  end

  defp render_decode(name, {:bool}, _plans) do
    "defp #{name}(value, path, table), do: muro_repr_decode_bool(value, path, table)"
  end

  defp render_decode(name, {:nat}, _plans) do
    "defp #{name}(value, path, table), do: muro_repr_decode_nat(value, path, table)"
  end

  defp render_decode(name, {:str}, _plans) do
    "defp #{name}(value, path, table), do: muro_repr_decode_str(value, path, table)"
  end

  defp render_decode(name, {:timestamp}, _plans) do
    "defp #{name}(value, path, table), do: muro_repr_decode_timestamp(value, path, table)"
  end

  defp render_decode(name, {:timestamp_minutes}, _plans) do
    "defp #{name}(value, path, table), do: muro_repr_decode_timestamp_minutes(value, path, table)"
  end

  defp render_decode(name, {:integer_string}, _plans) do
    "defp #{name}(value, path, table), do: muro_repr_decode_integer_string(value, path, table)"
  end

  defp render_decode(name, {:num, :dec_round, scale, max}, _plans) do
    "defp #{name}(value, path, table), do: muro_repr_decode_rounded(value, path, table, #{scale}, #{max_src(max)}, false)"
  end

  defp render_decode(name, {:signed_num, neg, pos, {:num, :dec_round, scale, max}}, _plans) do
    signed_round_decode(name, neg, pos, scale, max)
  end

  defp render_decode(name, {:num, wire, scale, max}, _plans) do
    "defp #{name}(value, path, table), do: muro_repr_decode_num(value, path, table, #{inspect(wire)}, #{scale}, #{max_src(max)}, false)"
  end

  defp render_decode(name, {:signed_num, neg, pos, {:num, wire, scale, max}}, _plans) do
    """
    defp #{name}(value, path, table) do
      case muro_repr_decode_num(value, path, table, #{inspect(wire)}, #{scale}, #{max_src(max)}, true) do
        {:ok, :neg, mag, table} -> {:ok, {#{atom_src(neg)}, mag}, table}
        {:ok, :pos, mag, table} -> {:ok, {#{atom_src(pos)}, mag}, table}
        {:error, _} = err -> err
      end
    end
    """
    |> String.trim()
  end

  defp render_decode(name, {:with_le, inner, layout}, plans) do
    host = le_host(name, inner)

    """
    #{render_decode(host, inner, plans)}

    defp #{name}(value, path, table) do
      case #{host}(value, path, table) do
        {:ok, got, table} ->
          #{le_case(inner, layout)}
        {:error, _} = err ->
          err
      end
    end
    """
    |> String.trim()
  end

  defp render_decode(name, {:const, lit, ctor}, _plans) do
    """
    defp #{name}(#{inspect(lit)}, _path, table), do: {:ok, #{atom_src(ctor)}, table}
    defp #{name}(value, path, _table), do: {:error, {path, {:expected, #{inspect(lit)}, value}}}
    """
    |> String.trim()
  end

  defp render_decode(name, {:wrap, ctor, inner}, plans) do
    """
    defp #{name}(value, path, table) do
      case #{dec_expr(inner, "value", "path", "table", plans)} do
        {:ok, got, table} -> {:ok, {#{atom_src(ctor)}, got}, table}
        {:error, _} = err -> err
      end
    end
    """
    |> String.trim()
  end

  defp render_decode(name, {:tuple, ctor, comps}, plans) do
    n = length(comps)

    """
    defp #{name}(value, path, table) when is_tuple(value) and tuple_size(value) == #{n} do
      #{with_block(tuple_lines(comps, plans), ctor_term(ctor, comps))}
    end

    defp #{name}(value, path, _table) when is_tuple(value) do
      {:error, {path, {:wrong_tuple_size, #{n}, value}}}
    end

    defp #{name}(value, path, _table), do: {:error, {path, {:not_tuple, value}}}
    """
    |> String.trim()
  end

  defp render_decode(name, {:map, open?, ctor, entries}, plans) do
    """
    defp #{name}(value, path, table) when is_map(value) do
      #{with_block(map_lines(entries, open?, plans), ctor_term(ctor, entries))}
    end

    defp #{name}(value, path, _table), do: {:error, {path, {:not_map, value}}}
    """
    |> String.trim()
  end

  defp render_decode(name, {:choice, arms}, plans) do
    clauses =
      Enum.map_join(arms, "\n\n", fn arm ->
        guard = arm_guard(arm, plans, MapSet.new())
        body = arm_body(arm, plans)
        "#{guard} ->\n#{indent_block(body, 2)}"
      end)

    names = Enum.map_join(arms, ", ", fn arm -> atom_src(arm_ctor(arm)) end)

    """
    defp #{name}(value, path, table) do
      cond do
        #{clauses}

        true ->
          {:error, {path, {:no_variant, [#{names}], value}}}
      end
    end
    """
    |> String.trim()
  end

  defp arm_body({:const, _lit, ctor}, _plans), do: "{:ok, #{atom_src(ctor)}, table}"

  defp arm_body({:unwrap, ctor, inner}, plans) do
    """
    case #{dec_expr(inner, "value", "path", "table", plans)} do
      {:ok, got, table} -> {:ok, {#{atom_src(ctor)}, got}, table}
      {:error, _} = err -> err
    end
    """
    |> String.trim()
  end

  defp arm_body({:tuple, ctor, comps}, plans) do
    with_block(tuple_lines(comps, plans), ctor_term(ctor, comps))
  end

  defp arm_body({:map, open?, ctor, entries}, plans) do
    with_block(map_lines(entries, open?, plans), ctor_term(ctor, entries))
  end

  defp arm_body({:with_le, inner, layout}, plans) do
    """
    case (#{arm_body(inner, plans)}) do
      {:ok, got, table} ->
        #{le_case(inner, layout)}
      {:error, _} = err ->
        err
    end
    """
    |> String.trim()
  end

  defp arm_guard(arm, plans, seen), do: class_guard(arm, plans, seen)

  defp class_guard(codec, plans, seen) do
    case codec do
      {:bool} ->
        "(value == true or value == false)"

      {:nat} ->
        "is_integer(value)"

      {:str} ->
        "is_binary(value)"

      {:timestamp} ->
        "is_binary(value)"

      {:timestamp_minutes} ->
        "is_binary(value)"

      {:integer_string} ->
        "is_binary(value)"

      {:num, wire, _, _} ->
        num_guard(wire)

      {:signed_num, _, _, inner} ->
        class_guard(inner, plans, seen)

      {:with_le, inner, _} ->
        class_guard(inner, plans, seen)

      {:const, lit, _} ->
        "value == #{inspect(lit)}"

      {:interned, _, reserved} ->
        interned_guard(reserved)

      {:map_of, _, _, _} ->
        "is_map(value)"

      {:else, inner, _} ->
        class_guard(inner, plans, seen)

      {:call, fun} ->
        if MapSet.member?(seen, fun) do
          "true"
        else
          class_guard(Map.fetch!(plans, fun), plans, MapSet.put(seen, fun))
        end

      {:list, _, _, _} ->
        "is_list(value)"

      {:nullable, _, _, inner} ->
        # `or` is looser than `and`. Without the inner parentheses,
        # `value == nil or is_map(value) and Map.fetch(...)` fetches on nil.
        "(value == nil or (#{class_guard(inner, plans, seen)}))"

      {:wrap, _, inner} ->
        class_guard(inner, plans, seen)

      {:unwrap, _, inner} ->
        class_guard(inner, plans, seen)

      {:tuple, _, comps} ->
        tuple_guard(comps)

      {:map, _, _, entries} ->
        map_guard(entries)

      {:choice, arms} ->
        Enum.map_join(arms, " or ", fn arm -> "(" <> class_guard(arm, plans, seen) <> ")" end)
    end
  end

  defp interned_guard(reserved) do
    Enum.reduce(reserved, "is_binary(value)", fn lit, acc ->
      acc <> " and value != #{inspect(lit)}"
    end)
  end

  defp tuple_guard(comps) do
    base = "is_tuple(value) and tuple_size(value) == #{length(comps)}"

    comps
    |> Enum.with_index()
    |> Enum.reduce(base, fn
      {{:tag, lit}, i}, acc -> acc <> " and elem(value, #{i}) == #{inspect(lit)}"
      _, acc -> acc
    end)
  end

  defp map_guard(entries) do
    Enum.reduce(entries, "is_map(value)", fn
      {:tag, key, lit}, acc ->
        acc <> " and match?({:ok, #{inspect(lit)}}, Map.fetch(value, #{inspect(key)}))"

      _, acc ->
        acc
    end)
  end

  defp tuple_lines(comps, plans) do
    {lines, _fi} =
      Enum.reduce(Enum.with_index(comps), {[], 0}, fn
        {{:tag, lit}, idx}, {lines, fi} ->
          line = ":ok <- muro_repr_expect(elem(value, #{idx}), path ++ [#{idx}], #{inspect(lit)})"
          {[line | lines], fi}

        {{:field, codec}, idx}, {lines, fi} ->
          line =
            "{:ok, f#{fi}, table} <- #{dec_expr(codec, "elem(value, #{idx})", "path ++ [#{idx}]", "table", plans)}"

          {[line | lines], fi + 1}
      end)

    Enum.reverse(lines)
  end

  defp map_lines(entries, open?, plans) do
    {lines, keys, _fi} =
      Enum.reduce(entries, {[], [], 0}, fn
        {:tag, key, lit}, {lines, keys, fi} ->
          line = ":ok <- muro_repr_tag(value, path, #{inspect(key)}, #{inspect(lit)})"
          {[line | lines], [key | keys], fi}

        {:field, key, codec}, {lines, keys, fi} ->
          fetch = "{:ok, g#{fi}} <- muro_repr_fetch(value, path, #{inspect(key)})"

          dec =
            "{:ok, f#{fi}, table} <- #{dec_expr(codec, "g#{fi}", "path ++ [#{inspect(key)}]", "table", plans)}"

          {[dec, fetch | lines], [key | keys], fi + 1}

        {:opt, key, nothing, just, codec, mode}, {lines, keys, fi} ->
          line =
            "{:ok, f#{fi}, table} <- muro_repr_decode_optional(value, path, table, #{inspect(key)}, #{fun3(codec, plans)}, #{atom_src(nothing)}, #{atom_src(just)}, #{nil_mode_src(mode)})"

          {[line | lines], [key | keys], fi + 1}
      end)

    lines = Enum.reverse(lines)
    keys = Enum.reverse(keys)

    # Ambiguous keys are decided before any field runs, so a bad field
    # cannot hide a collision and map iteration cannot choose the error.
    if open? do
      case keys do
        [] -> lines
        _ -> [ambiguous_call(keys) | lines]
      end
    else
      key_list = Enum.map_join(keys, ", ", &inspect/1)
      lines ++ [":ok <- muro_repr_no_extra(value, path, [#{key_list}])"]
    end
  end

  defp ambiguous_call(keys) do
    key_list = Enum.map_join(keys, ", ", &inspect/1)
    ":ok <- muro_repr_ambiguous(value, path, [#{key_list}])"
  end

  defp ctor_term(ctor, parts) do
    n = field_slots(parts)

    if n == 0 do
      atom_src(ctor)
    else
      vars = Enum.map_join(0..(n - 1), ", ", &"f#{&1}")
      "{#{atom_src(ctor)}, #{vars}}"
    end
  end

  defp field_slots(parts) do
    Enum.count(parts, fn
      {:field, _} -> true
      {:field, _, _} -> true
      {:opt, _, _, _, _, _} -> true
      _ -> false
    end)
  end

  defp with_block([], term), do: "{:ok, #{term}, table}"

  defp with_block(lines, term) do
    body = Enum.map_join(lines, ",\n", & &1)

    """
    with #{indent_rest(body)} do
      {:ok, #{term}, table}
    end
    """
    |> String.trim()
  end

  defp indent_rest(body) do
    lines = String.split(body, "\n")
    [h | t] = lines
    Enum.join([h | Enum.map(t, &("  " <> &1))], "\n")
  end

  defp dec_expr({:nat}, src, path, table, _plans),
    do: "muro_repr_decode_nat(#{src}, #{path}, #{table})"

  defp dec_expr({:str}, src, path, table, _plans),
    do: "muro_repr_decode_str(#{src}, #{path}, #{table})"

  defp dec_expr({:timestamp}, src, path, table, _plans),
    do: "muro_repr_decode_timestamp(#{src}, #{path}, #{table})"

  defp dec_expr({:timestamp_minutes}, src, path, table, _plans),
    do: "muro_repr_decode_timestamp_minutes(#{src}, #{path}, #{table})"

  defp dec_expr({:integer_string}, src, path, table, _plans),
    do: "muro_repr_decode_integer_string(#{src}, #{path}, #{table})"

  defp dec_expr({:num, :dec_round, scale, max}, src, path, table, _plans) do
    "muro_repr_decode_rounded(#{src}, #{path}, #{table}, #{scale}, #{max_src(max)}, false)"
  end

  defp dec_expr({:signed_num, neg, pos, {:num, :dec_round, scale, max}}, src, path, table, _plans) do
    signed_round_expr(neg, pos, src, path, table, scale, max)
  end

  defp dec_expr({:num, wire, scale, max}, src, path, table, _plans) do
    "muro_repr_decode_num(#{src}, #{path}, #{table}, #{inspect(wire)}, #{scale}, #{max_src(max)}, false)"
  end

  defp dec_expr({:signed_num, neg, pos, {:num, wire, scale, max}}, src, path, table, _plans) do
    """
    (case muro_repr_decode_num(#{src}, #{path}, #{table}, #{inspect(wire)}, #{scale}, #{max_src(max)}, true) do
      {:ok, :neg, mag, table} -> {:ok, {#{atom_src(neg)}, mag}, table}
      {:ok, :pos, mag, table} -> {:ok, {#{atom_src(pos)}, mag}, table}
      {:error, _} = err -> err
    end)
    """
    |> String.trim()
  end

  defp dec_expr({:bool}, src, path, table, _plans),
    do: "muro_repr_decode_bool(#{src}, #{path}, #{table})"

  defp dec_expr({:call, fun}, src, path, table, _plans),
    do: "decode_#{fun}(#{src}, #{path}, #{table})"

  defp dec_expr({:list, nil_c, cons, el}, src, path, table, plans) do
    "muro_repr_list_decode(#{src}, #{path}, #{table}, #{fun3(el, plans)}, #{atom_src(nil_c)}, #{atom_src(cons)})"
  end

  defp dec_expr({:nullable, nothing, just, inner}, src, path, table, plans) do
    "muro_repr_decode_nullable(#{src}, #{path}, #{table}, #{atom_src(nothing)}, #{atom_src(just)}, #{fun3(inner, plans)})"
  end

  defp dec_expr({:interned, kind, reserved}, src, path, table, _plans) do
    "muro_repr_decode_interned(#{src}, #{path}, #{table}, #{kind_src(kind)}, #{inspect(reserved)})"
  end

  defp dec_expr({:map_of, key, val, mode}, src, path, table, plans) do
    "muro_repr_map_of_decode(#{src}, #{path}, #{table}, #{fun3(key, plans)}, #{fun3(val, plans)}, #{map_pack_src(mode)})"
  end

  defp dec_expr({:else, inner, fb}, src, path, table, plans) do
    "muro_repr_else(#{dec_expr(inner, src, path, table, plans)}, #{path}, #{table}, #{fallback_src(fb)})"
  end

  defp dec_expr({:wrap, ctor, inner}, src, path, table, plans) do
    "case #{dec_expr(inner, src, path, table, plans)} do {:ok, got, table} -> {:ok, {#{atom_src(ctor)}, got}, table}; {:error, _} = err -> err end"
  end

  defp fun3(codec, plans) do
    case codec do
      {:nat} -> "&muro_repr_decode_nat/3"
      {:str} -> "&muro_repr_decode_str/3"
      {:timestamp} -> "&muro_repr_decode_timestamp/3"
      {:timestamp_minutes} -> "&muro_repr_decode_timestamp_minutes/3"
      {:integer_string} -> "&muro_repr_decode_integer_string/3"
      {:bool} -> "&muro_repr_decode_bool/3"
      {:call, fun} -> "&decode_#{fun}/3"
      _ -> "fn el, p, t -> #{dec_expr(codec, "el", "p", "t", plans)} end"
    end
  end

  defp kind_src(:nat), do: ":nat"

  defp kind_src({:bin, z, d1, d2}) do
    "{#{atom_src(z)}, #{atom_src(d1)}, #{atom_src(d2)}}"
  end

  # The element builder is a closure, so a book that only uses pairs does not
  # carry an unreachable record clause (and the other way round).
  defp map_pack_src({:pair, nil_c, cons_c}) do
    "fn k, v -> {k, v} end, #{atom_src(nil_c)}, #{atom_src(cons_c)}"
  end

  defp map_pack_src({:record, ctor, nil_c, cons_c}) do
    "fn k, v -> {#{atom_src(ctor)}, k, v} end, #{atom_src(nil_c)}, #{atom_src(cons_c)}"
  end

  defp map_split_src({:pair, nil_c, cons_c}) do
    "fn {k, v} -> {k, v} end, #{atom_src(nil_c)}, #{atom_src(cons_c)}"
  end

  defp map_split_src({:record, ctor, nil_c, cons_c}) do
    "fn {#{atom_src(ctor)}, k, v} -> {k, v} end, #{atom_src(nil_c)}, #{atom_src(cons_c)}"
  end

  defp fallback_src({:atom, atom}), do: atom_src(atom)
  defp fallback_src({:num, n}), do: Integer.to_string(n)

  defp nil_mode_src(nil), do: ":nothing"
  defp nil_mode_src(:drop), do: ":error"
  defp nil_mode_src(:pass), do: ":pass"

  defp render_encode(name, {:bool}, _pub) do
    "defp #{name}(value, _table), do: muro_repr_encode_bool(value)"
  end

  defp render_encode(name, {:nat}, _pub) do
    "defp #{name}(value, _table), do: muro_repr_encode_nat(value)"
  end

  defp render_encode(name, {:str}, _pub) do
    "defp #{name}(value, _table), do: muro_repr_encode_str(value)"
  end

  defp render_encode(name, {:timestamp}, _pub) do
    "defp #{name}(value, _table), do: muro_repr_encode_timestamp(value)"
  end

  defp render_encode(name, {:timestamp_minutes}, _pub) do
    "defp #{name}(value, _table), do: muro_repr_encode_timestamp_minutes(value)"
  end

  defp render_encode(name, {:integer_string}, _pub) do
    "defp #{name}(value, _table), do: muro_repr_encode_integer_string(value)"
  end

  defp render_encode(name, {:num, :dec_round, scale, _max}, _pub) do
    "defp #{name}(value, _table) when is_integer(value) and value >= 0, do: muro_repr_encode_rounded(:pos, value, #{scale})"
  end

  defp render_encode(name, {:num, wire, scale, _max}, _pub) do
    "defp #{name}(value, _table) when is_integer(value) and value >= 0, do: muro_repr_encode_num(:pos, value, #{inspect(encode_wire(wire))}, #{scale})"
  end

  defp render_encode(name, {:signed_num, neg, pos, {:num, :dec_round, scale, _max}}, _pub) do
    """
    defp #{name}({#{atom_src(neg)}, mag}, _table) when is_integer(mag) and mag >= 0 do
      muro_repr_encode_signed_rounded({#{atom_src(neg)}, mag}, #{atom_src(neg)}, #{atom_src(pos)}, #{scale})
    end

    defp #{name}({#{atom_src(pos)}, mag}, _table) when is_integer(mag) and mag >= 0 do
      muro_repr_encode_signed_rounded({#{atom_src(pos)}, mag}, #{atom_src(neg)}, #{atom_src(pos)}, #{scale})
    end
    """
    |> String.trim()
  end

  defp render_encode(name, {:signed_num, neg, pos, {:num, wire, scale, _max}}, _pub) do
    """
    defp #{name}({#{atom_src(neg)}, mag}, _table) when is_integer(mag) and mag >= 0 do
      muro_repr_encode_signed_value({#{atom_src(neg)}, mag}, #{atom_src(neg)}, #{atom_src(pos)}, #{inspect(encode_wire(wire))}, #{scale})
    end

    defp #{name}({#{atom_src(pos)}, mag}, _table) when is_integer(mag) and mag >= 0 do
      muro_repr_encode_signed_value({#{atom_src(pos)}, mag}, #{atom_src(neg)}, #{atom_src(pos)}, #{inspect(encode_wire(wire))}, #{scale})
    end
    """
    |> String.trim()
  end

  defp render_encode(name, {:with_le, inner, layout}, pub) do
    host = le_host(name, inner)

    """
    #{render_encode(host, inner, pub)}

    defp #{name}(#{le_head(inner, layout)}, table), do: #{host}(#{host_call(inner, layout)}, table)
    """
    |> String.trim()
  end

  defp render_encode(name, {:const, lit, ctor}, _pub) do
    "defp #{name}(#{atom_src(ctor)}, _table), do: #{inspect(lit)}"
  end

  defp render_encode(name, {:wrap, ctor, inner}, pub) do
    "defp #{name}({#{atom_src(ctor)}, f0}, #{table_var(inner)}), do: #{enc_expr(inner, "f0", pub)}"
  end

  defp render_encode(name, {:unwrap, ctor, inner}, pub) do
    "defp #{name}({#{atom_src(ctor)}, f0}, #{table_var(inner)}), do: #{enc_expr(inner, "f0", pub)}"
  end

  defp render_encode(name, {:tuple, ctor, comps}, pub) do
    head = encode_head(ctor, field_slots(comps))
    body = "{" <> Enum.map_join(tuple_enc(comps, pub), ", ", & &1) <> "}"
    "defp #{name}(#{head}, #{table_var({:tuple, ctor, comps})}), do: #{body}"
  end

  defp render_encode(name, {:map, _open, ctor, entries}, pub) do
    head = encode_head(ctor, field_slots(entries))

    "defp #{name}(#{head}, #{table_var({:map, false, ctor, entries})}) do\n#{indent_block(map_enc(entries, pub), 2)}\nend"
  end

  defp render_encode(name, {:choice, arms}, pub) do
    extras =
      arms
      |> Enum.map(&encode_extra(&1, name, pub))
      |> Enum.reject(&(&1 == ""))
      |> Enum.join("\n\n")

    clauses = Enum.map_join(arms, "\n\n", &render_encode_arm(name, &1, pub))
    if extras == "", do: clauses, else: extras <> "\n\n" <> clauses
  end

  defp render_encode_arm(name, {:const, lit, ctor}, _pub) do
    "defp #{name}(#{atom_src(ctor)}, _table), do: #{inspect(lit)}"
  end

  defp render_encode_arm(name, {:unwrap, ctor, inner}, pub) do
    "defp #{name}({#{atom_src(ctor)}, f0}, #{table_var(inner)}), do: #{enc_expr(inner, "f0", pub)}"
  end

  defp render_encode_arm(name, {:tuple, ctor, comps}, pub) do
    render_encode(name, {:tuple, ctor, comps}, pub)
  end

  defp render_encode_arm(name, {:map, open?, ctor, entries}, pub) do
    render_encode(name, {:map, open?, ctor, entries}, pub)
  end

  defp render_encode_arm(name, {:with_le, inner, layout}, _pub) do
    host = le_host(name, inner)

    "defp #{name}(#{le_head(inner, layout)}, table), do: #{host}(#{host_call(inner, layout)}, table)"
  end

  defp encode_extra({:with_le, inner, _}, name, pub) do
    render_encode(le_host(name, inner), inner, pub)
  end

  defp encode_extra(_, _, _), do: ""

  defp table_var(codec) do
    if reads_table?(codec), do: "table", else: "_table"
  end

  defp reads_table?({:interned, _, _}), do: true
  defp reads_table?({:call, _}), do: true
  defp reads_table?({:map_of, key, val, _}), do: reads_table?(key) or reads_table?(val)
  defp reads_table?({:list, _, _, el}), do: reads_table?(el)
  defp reads_table?({:nullable, _, _, el}), do: reads_table?(el)
  defp reads_table?({:else, inner, _}), do: reads_table?(inner)
  defp reads_table?({:wrap, _, el}), do: reads_table?(el)
  defp reads_table?({:unwrap, _, el}), do: reads_table?(el)
  defp reads_table?({:tuple, _, comps}), do: Enum.any?(comps, &reads_part?/1)
  defp reads_table?({:map, _, _, entries}), do: Enum.any?(entries, &reads_part?/1)
  defp reads_table?({:choice, arms}), do: Enum.any?(arms, &reads_table?/1)
  defp reads_table?({:with_le, inner, _}), do: reads_table?(inner)
  defp reads_table?(_), do: false

  defp reads_part?({:field, codec}), do: reads_table?(codec)
  defp reads_part?({:field, _, codec}), do: reads_table?(codec)
  defp reads_part?({:opt, _, _, _, codec, _}), do: reads_table?(codec)
  defp reads_part?(_), do: false

  defp encode_head(ctor, 0), do: atom_src(ctor)

  defp encode_head(ctor, n) do
    vars = Enum.map_join(0..(n - 1), ", ", &"f#{&1}")
    "{#{atom_src(ctor)}, #{vars}}"
  end

  defp tuple_enc(comps, pub) do
    {exprs, _fi} =
      Enum.map_reduce(comps, 0, fn
        {:tag, lit}, fi -> {inspect(lit), fi}
        {:field, codec}, fi -> {enc_expr(codec, "f#{fi}", pub), fi + 1}
      end)

    exprs
  end

  defp map_enc(entries, pub) do
    {base, opts, _fi} =
      Enum.reduce(entries, {[], [], 0}, fn
        {:tag, key, lit}, {base, opts, fi} ->
          {[{key, inspect(lit)} | base], opts, fi}

        {:field, key, codec}, {base, opts, fi} ->
          {[{key, enc_expr(codec, "f#{fi}", pub)} | base], opts, fi + 1}

        {:opt, key, nothing, just, codec, _mode}, {base, opts, fi} ->
          opt = {key, nothing, just, "f#{fi}", enc_fun1(codec, pub)}
          {base, [opt | opts], fi + 1}
      end)

    map =
      base
      |> Enum.reverse()
      |> Enum.map_join(", ", fn {k, v} -> "#{inspect(k)} => #{v}" end)

    acc = "%{#{map}}"

    case Enum.reverse(opts) do
      [] ->
        acc

      opts ->
        Enum.reduce(opts, acc, fn {key, nothing, just, var, fun}, acc ->
          "#{acc}\n|> muro_repr_put_optional(#{inspect(key)}, #{atom_src(nothing)}, #{atom_src(just)}, #{var}, #{fun})"
        end)
    end
  end

  defp enc_expr({:nat}, src, _pub), do: "muro_repr_encode_nat(#{src})"
  defp enc_expr({:str}, src, _pub), do: "muro_repr_encode_str(#{src})"
  defp enc_expr({:timestamp}, src, _pub), do: "muro_repr_encode_timestamp(#{src})"
  defp enc_expr({:timestamp_minutes}, src, _pub), do: "muro_repr_encode_timestamp_minutes(#{src})"
  defp enc_expr({:integer_string}, src, _pub), do: "muro_repr_encode_integer_string(#{src})"

  defp enc_expr({:num, :dec_round, scale, _max}, src, _pub),
    do: "muro_repr_encode_rounded(:pos, #{src}, #{scale})"

  defp enc_expr({:num, wire, scale, _max}, src, _pub),
    do: "muro_repr_encode_num(:pos, #{src}, #{inspect(encode_wire(wire))}, #{scale})"

  defp enc_expr({:signed_num, neg, pos, {:num, :dec_round, scale, _max}}, src, _pub) do
    "muro_repr_encode_signed_rounded(#{src}, #{atom_src(neg)}, #{atom_src(pos)}, #{scale})"
  end

  defp enc_expr({:signed_num, neg, pos, {:num, wire, scale, _max}}, src, _pub) do
    "muro_repr_encode_signed_value(#{src}, #{atom_src(neg)}, #{atom_src(pos)}, #{inspect(encode_wire(wire))}, #{scale})"
  end

  defp enc_expr({:bool}, src, _pub), do: "muro_repr_encode_bool(#{src})"
  defp enc_expr({:call, fun}, src, _pub), do: "encode_#{fun}(#{src}, table)"

  defp enc_expr({:list, nil_c, cons, el}, src, pub) do
    "muro_repr_list_encode(#{src}, #{atom_src(nil_c)}, #{atom_src(cons)}, #{enc_fun1(el, pub)})"
  end

  defp enc_expr({:nullable, nothing, just, inner}, src, pub) do
    "muro_repr_encode_nullable(#{atom_src(nothing)}, #{atom_src(just)}, #{src}, #{enc_fun1(inner, pub)})"
  end

  defp enc_expr({:interned, kind, reserved}, src, pub) do
    "muro_repr_encode_interned(#{src}, table, #{kind_src(kind)}, #{inspect(reserved)}, #{inspect(pub)})"
  end

  defp enc_expr({:map_of, key, val, mode}, src, pub) do
    "muro_repr_map_of_encode(#{src}, #{map_split_src(mode)}, #{enc_fun1(key, pub)}, #{enc_fun1(val, pub)}, #{inspect(pub)})"
  end

  # Encode ignores the fallback. The wire value is the value that was decoded,
  # not the unexpected host term the fallback replaced.
  defp enc_expr({:else, inner, _}, src, pub), do: enc_expr(inner, src, pub)

  # A nested newtype is refused before render.
  defp enc_expr({:wrap, _ctor, _inner}, _src, _pub) do
    raise "repr emit: nested newtype"
  end

  defp enc_fun1({:nat}, _pub), do: "&muro_repr_encode_nat/1"
  defp enc_fun1({:str}, _pub), do: "&muro_repr_encode_str/1"
  defp enc_fun1({:timestamp}, _pub), do: "&muro_repr_encode_timestamp/1"
  defp enc_fun1({:timestamp_minutes}, _pub), do: "&muro_repr_encode_timestamp_minutes/1"
  defp enc_fun1({:integer_string}, _pub), do: "&muro_repr_encode_integer_string/1"
  defp enc_fun1({:bool}, _pub), do: "&muro_repr_encode_bool/1"
  defp enc_fun1({:call, fun}, _pub), do: "fn el -> encode_#{fun}(el, table) end"
  defp enc_fun1(codec, pub), do: "fn el -> #{enc_expr(codec, "el", pub)} end"

  defp arm_ctor({:const, _, ctor}), do: ctor
  defp arm_ctor({:unwrap, ctor, _}), do: ctor
  defp arm_ctor({:wrap, ctor, _}), do: ctor
  defp arm_ctor({:tuple, ctor, _}), do: ctor
  defp arm_ctor({:map, _, ctor, _}), do: ctor
  defp arm_ctor({:with_le, inner, _}), do: arm_ctor(inner)

  defp codec_ctor(codec), do: arm_ctor(codec)

  defp le_host(fun, inner), do: "muro_repr_host_#{fun}_#{codec_ctor(inner)}"

  defp has_nested_le?({:le, _, _}), do: true
  defp has_nested_le?({:maybe, _, _, _, _, cn, cj}), do: has_nested_le?(cn) or has_nested_le?(cj)
  defp has_nested_le?({:or, _, _, ca, cb}), do: has_nested_le?(ca) or has_nested_le?(cb)

  defp has_nested_le?({:cases, _, arms}),
    do: Enum.any?(arms, fn {_, _, body} -> has_nested_le?(body) end)

  defp has_nested_le?(_), do: false

  defp runtime_layout(layout) do
    Enum.reject(layout, &match?({:check, _, _, true, _}, &1))
  end

  defp le_head(inner, layout) do
    ctor = codec_ctor(inner)
    rt = runtime_layout(layout)

    if rt == [] do
      atom_src(ctor)
    else
      slots =
        Enum.map(rt, fn
          {:host, i} -> "f#{i}"
          {:check, _, _, false, _} -> "_"
        end)

      "{#{atom_src(ctor)}, #{Enum.join(slots, ", ")}}"
    end
  end

  defp host_call(inner, layout) do
    ctor = codec_ctor(inner)
    n = Enum.count(layout, &match?({:host, _}, &1))

    if n == 0 do
      atom_src(ctor)
    else
      vars = Enum.map_join(0..(n - 1), ", ", &"f#{&1}")
      "{#{atom_src(ctor)}, #{vars}}"
    end
  end

  defp le_case(inner, layout) do
    ctor = codec_ctor(inner)
    n = Enum.count(layout, &match?({:host, _}, &1))

    pat =
      if n == 0 do
        atom_src(ctor)
      else
        vars = Enum.map_join(0..(n - 1), ", ", &"f#{&1}")
        "{#{atom_src(ctor)}, #{vars}}"
      end

    {checks, slot_vals, _ci} =
      Enum.reduce(layout, {[], [], 0}, fn
        {:host, i}, {ch, sl, ci} ->
          {ch, sl ++ ["f#{i}"], ci}

        {:check, idx, name, erased?, {:le, left, right}}, {ch, sl, ci} ->
          line =
            ":ok <- muro_repr_le(path, #{atom_src(ctor)}, #{idx}, #{nat_end_ex(left)}, #{nat_end_ex(right)}, #{inspect(name)})"

          sl1 = if erased?, do: sl, else: sl ++ [":tt"]
          {ch ++ [line], sl1, ci + 1}

        {:check, idx, name, erased?, constraint}, {ch, sl, ci} ->
          var = if erased?, do: "_", else: "c#{ci}"

          line =
            "{:ok, #{var}} <- muro_repr_constraint(path, #{atom_src(ctor)}, #{idx}, #{inspect(name)}, #{constraint_ex(constraint)})"

          sl1 = if erased?, do: sl, else: sl ++ ["c#{ci}"]
          {ch ++ [line], sl1, ci + 1}
      end)

    term =
      if slot_vals == [] do
        atom_src(ctor)
      else
        "{#{atom_src(ctor)}, #{Enum.join(slot_vals, ", ")}}"
      end

    """
    case got do
      #{pat} ->
        #{with_block(checks, term)}
    end
    """
    |> String.trim()
  end

  defp constraint_ex(:unit), do: "{:ok, :tt}"
  defp constraint_ex(:empty), do: ":error"

  defp constraint_ex({:le, left, right}) do
    "muro_repr_check_le(#{nat_end_ex(left)}, #{nat_end_ex(right)})"
  end

  defp constraint_ex({:str_eq, a, b, true}) do
    "(if #{str_end_ex(a)} == #{str_end_ex(b)}, do: {:ok, :refl}, else: :error)"
  end

  defp constraint_ex({:str_eq, a, b, false}) do
    "(if #{str_end_ex(a)} != #{str_end_ex(b)}, do: {:ok, :refl}, else: :error)"
  end

  defp constraint_ex({:str_prefix, ref, pfx, true}) do
    "(if String.starts_with?(#{ref_ex(ref)}, #{inspect(pfx)}), do: {:ok, :refl}, else: :error)"
  end

  defp constraint_ex({:str_prefix, ref, pfx, false}) do
    "(if not String.starts_with?(#{ref_ex(ref)}, #{inspect(pfx)}), do: {:ok, :refl}, else: :error)"
  end

  defp constraint_ex({:maybe, ref, nothing_c, just_c, local_id, cn, cj}) do
    binder = if uses_local?(cj, local_id), do: "l#{local_id}", else: "_"

    """
    (case #{ref_ex(ref)} do
      #{atom_src(nothing_c)} -> #{constraint_ex(cn)}
      {#{atom_src(just_c)}, #{binder}} -> #{constraint_ex(cj)}
    end)
    """
    |> String.trim()
  end

  defp constraint_ex({:or, lc, rc, ca, cb}) do
    """
    (case #{constraint_ex(ca)} do
      {:ok, p} -> {:ok, {#{atom_src(lc)}, p}}
      :error ->
        case #{constraint_ex(cb)} do
          {:ok, p} -> {:ok, {#{atom_src(rc)}, p}}
          :error -> :error
        end
    end)
    """
    |> String.trim()
  end

  defp constraint_ex({:cases, ref, arms}) do
    clauses =
      Enum.map_join(arms, "\n", fn {ctor, binders, body} ->
        "#{case_pat(ctor, binders, body)} -> #{constraint_ex(body)}"
      end)

    """
    (case #{ref_ex(ref)} do
    #{clauses}
    end)
    """
    |> String.trim()
  end

  defp case_pat(ctor, [], _body), do: atom_src(ctor)

  defp case_pat(ctor, binders, body) do
    slots =
      Enum.map_join(binders, ", ", fn {id, _kind} ->
        if uses_local?(body, id), do: "l#{id}", else: "_"
      end)

    "{#{atom_src(ctor)}, #{slots}}"
  end

  @doc false
  def uses_local?({:le, a, b}, id), do: end_uses_local?(a, id) or end_uses_local?(b, id)
  def uses_local?({:str_eq, a, b, _}, id), do: str_uses_local?(a, id) or str_uses_local?(b, id)
  def uses_local?({:str_prefix, {:local, id}, _, _}, id), do: true
  def uses_local?({:maybe, {:local, id}, _, _, _, _, _}, id), do: true

  def uses_local?({:maybe, _, _, _, _, cn, cj}, id),
    do: uses_local?(cn, id) or uses_local?(cj, id)

  def uses_local?({:or, _, _, ca, cb}, id), do: uses_local?(ca, id) or uses_local?(cb, id)
  def uses_local?({:cases, {:local, id}, _}, id), do: true

  def uses_local?({:cases, _, arms}, id),
    do: Enum.any?(arms, fn {_, _, body} -> uses_local?(body, id) end)

  def uses_local?(_, _), do: false

  defp end_uses_local?({:v, {:local, id}}, id), do: true
  defp end_uses_local?({:v, {:local, id}, _}, id), do: true
  defp end_uses_local?({:slen, {:local, id}}, id), do: true
  defp end_uses_local?({:slen, {:local, id}, _}, id), do: true
  defp end_uses_local?(_, _), do: false

  defp str_uses_local?({:v, {:local, id}}, id), do: true
  defp str_uses_local?(_, _), do: false

  defp ref_ex({:host, i}), do: "f#{i}"
  defp ref_ex({:local, id}), do: "l#{id}"

  defp nat_end_ex({:n, n}) when is_integer(n), do: Integer.to_string(n)
  defp nat_end_ex({:v, ref}), do: ref_ex(ref)
  defp nat_end_ex({:v, ref, k}) when is_integer(k) and k > 0, do: "(#{ref_ex(ref)} + #{k})"

  defp nat_end_ex({:slen, ref}),
    do: ":erlang.length(:unicode.characters_to_list(#{ref_ex(ref)}))"

  defp nat_end_ex({:slen, ref, k}) when is_integer(k) and k > 0,
    do: "(:erlang.length(:unicode.characters_to_list(#{ref_ex(ref)})) + #{k})"

  defp str_end_ex({:lit, bin}), do: inspect(bin)
  defp str_end_ex({:v, ref}), do: ref_ex(ref)

  defp atom_src(true), do: "true"
  defp atom_src(false), do: "false"
  defp atom_src(nil), do: "nil"

  defp atom_src(atom) when is_atom(atom) do
    name = Atom.to_string(atom)

    if name in ~w(do end catch rescue after else when and or not in fn) do
      ~s(:"#{name}")
    else
      ":" <> name
    end
  end

  defp max_src(:wide), do: ":wide"
  defp max_src(n) when is_integer(n), do: Integer.to_string(n)

  defp num_guard(:int), do: "(is_integer(value) or (is_float(value) and value == 0.0))"
  defp num_guard(:str), do: "is_binary(value)"

  defp num_guard(wire) when wire in [:dec, :dec_round],
    do: "(is_integer(value) or is_float(value) or is_binary(value))"

  defp num_guard(:dec_str), do: "is_binary(value)"

  # A rounded magnitude uses `muro_repr_encode_rounded`, which keeps a float
  # only when rounding that float returns the same magnitude.
  defp encode_wire(wire), do: wire

  defp signed_round_decode(name, neg, pos, scale, max) do
    """
    defp #{name}(value, path, table) do
      case muro_repr_decode_rounded(value, path, table, #{scale}, #{max_src(max)}, true) do
        {:ok, :neg, mag, table} -> {:ok, {#{atom_src(neg)}, mag}, table}
        {:ok, :pos, mag, table} -> {:ok, {#{atom_src(pos)}, mag}, table}
        {:error, _} = err -> err
      end
    end
    """
    |> String.trim()
  end

  defp signed_round_expr(neg, pos, src, path, table, scale, max) do
    """
    (case muro_repr_decode_rounded(#{src}, #{path}, #{table}, #{scale}, #{max_src(max)}, true) do
      {:ok, :neg, mag, table} -> {:ok, {#{atom_src(neg)}, mag}, table}
      {:ok, :pos, mag, table} -> {:ok, {#{atom_src(pos)}, mag}, table}
      {:error, _} = err -> err
    end)
    """
    |> String.trim()
  end

  defp indent_block(text, n) do
    pad = String.duplicate(" ", n)
    text |> String.split("\n") |> Enum.map_join("\n", &(pad <> &1))
  end

  defp render_helpers(feats) do
    parts =
      [table_helpers()]
      |> maybe_nat_max(feats)
      |> maybe(:decode_nat, feats, decode_nat_helpers())
      |> maybe(:nat, feats, nat_term_helpers())
      |> maybe(:str, feats, str_helpers())
      |> maybe(:bool, feats, bool_helpers())
      |> maybe(:fetch, feats, fetch_helper())
      |> maybe(:tag, feats, tag_helper())
      |> maybe(:expect, feats, expect_helper())
      |> maybe(:extra, feats, extra_helper())
      |> maybe(:ambiguous, feats, ambiguous_helper())
      |> maybe(:optional, feats, optional_helpers())
      |> maybe(:nullable, feats, nullable_helpers())
      |> maybe(:list, feats, list_helpers())
      |> maybe(:interned, feats, interned_helpers(feats))
      |> maybe(:bin, feats, bin_helpers())
      |> maybe(:map_of, feats, map_of_helpers())
      |> maybe(:fallback, feats, else_helpers())
      |> maybe(:timestamp, feats, timestamp_helpers())
      |> maybe(:timestamp_minutes, feats, timestamp_minutes_helpers())
      |> maybe(:integer_string, feats, integer_string_helpers())
      |> maybe(:number, feats, number_helpers())
      |> maybe(:round, feats, round_helpers())
      |> maybe(:signed_round, feats, signed_round_helpers())
      |> maybe(:signed_num, feats, signed_helpers())
      |> maybe(:le, feats, le_helpers())
      |> maybe(:constraint, feats, constraint_helpers())
      |> maybe(:check_le, feats, check_le_helpers())

    Enum.join(parts, "\n\n")
  end

  # The guard bounds an interned name table. A book without one must not
  # carry an unused attribute.
  defp maybe_nat_max(acc, feats) do
    if MapSet.member?(feats, :interned) do
      acc ++ [nat_max_attr()]
    else
      acc
    end
  end

  defp nat_max_attr do
    """
    @muro_repr_nat_max #{inspect(@nat_max)}
    """
    |> String.trim()
  end

  defp maybe(acc, feat, feats, src) do
    if MapSet.member?(feats, feat), do: acc ++ [String.trim(src)], else: acc
  end

  # 253402300799 is the second of 9999-12-31T23:59:59Z. A later instant, and
  # any instant before the Unix epoch, is refused. A fraction is kept only
  # when every digit is 0.
  defp timestamp_helpers do
    """
    @muro_repr_timestamp_max 253402300799

    defp muro_repr_decode_timestamp(value, path, table) when is_binary(value) do
      case muro_repr_parse_timestamp(value) do
        {:ok, n} -> {:ok, n, table}
        :error -> {:error, {path, {:not_timestamp, value}}}
      end
    end

    defp muro_repr_decode_timestamp(value, path, _table) do
      {:error, {path, {:not_timestamp, value}}}
    end

    defp muro_repr_encode_timestamp(n)
         when is_integer(n) and n >= 0 and n <= @muro_repr_timestamp_max do
      muro_repr_format_timestamp(n)
    end

    defp muro_repr_parse_timestamp(text) do
      case Regex.run(
             ~r/^(\\d{4})-(\\d{2})-(\\d{2})T(\\d{2}):(\\d{2}):(\\d{2})(\\.\\d+)?(Z|z|[+-]\\d{2}:\\d{2})$/,
             text
           ) do
        [_, y, m, d, h, min, s, frac, off] ->
          muro_repr_timestamp_parts(y, m, d, h, min, s, frac, off)

        _ ->
          :error
      end
    end

    defp muro_repr_timestamp_parts(ys, ms, ds, hs, mins, ss, frac, off) do
      y = String.to_integer(ys)
      m = String.to_integer(ms)
      d = String.to_integer(ds)
      h = String.to_integer(hs)
      min = String.to_integer(mins)
      s = String.to_integer(ss)

      with true <- muro_repr_exact_fraction?(frac),
           true <- h in 0..23 and min in 0..59 and s in 0..59,
           true <- :calendar.valid_date(y, m, d),
           {:ok, delta} <- muro_repr_offset_seconds(off),
           utc <- muro_repr_civil_seconds(y, m, d, h, min, s) - delta,
           true <- utc >= 0 and utc <= @muro_repr_timestamp_max do
        {:ok, utc}
      else
        _ -> :error
      end
    end

    defp muro_repr_exact_fraction?(""), do: true
    defp muro_repr_exact_fraction?(nil), do: true

    defp muro_repr_exact_fraction?(<<".", digits::binary>>) when digits != "" do
      String.trim(digits, "0") == ""
    end

    defp muro_repr_exact_fraction?(_), do: false

    defp muro_repr_offset_seconds("Z"), do: {:ok, 0}
    defp muro_repr_offset_seconds("z"), do: {:ok, 0}

    defp muro_repr_offset_seconds(<<sign, hh::binary-size(2), ":", mm::binary-size(2)>>)
         when sign in [?+, ?-] do
      h = String.to_integer(hh)
      m = String.to_integer(mm)

      if h in 0..23 and m in 0..59 do
        secs = h * 3600 + m * 60
        {:ok, if(sign == ?+, do: secs, else: -secs)}
      else
        :error
      end
    end

    defp muro_repr_offset_seconds(_), do: :error

    defp muro_repr_civil_seconds(y, m, d, h, min, s) do
      :calendar.datetime_to_gregorian_seconds({{y, m, d}, {h, min, s}}) -
        :calendar.datetime_to_gregorian_seconds({{1970, 1, 1}, {0, 0, 0}})
    end

    defp muro_repr_format_timestamp(utc) do
      epoch = :calendar.datetime_to_gregorian_seconds({{1970, 1, 1}, {0, 0, 0}})
      {{y, m, d}, {h, min, s}} = :calendar.gregorian_seconds_to_datetime(epoch + utc)

      muro_repr_pad(y, 4) <>
        "-" <>
        muro_repr_pad(m, 2) <>
        "-" <>
        muro_repr_pad(d, 2) <>
        "T" <>
        muro_repr_pad(h, 2) <>
        ":" <>
        muro_repr_pad(min, 2) <>
        ":" <>
        muro_repr_pad(s, 2) <>
        "Z"
    end

    defp muro_repr_pad(n, w), do: n |> Integer.to_string() |> String.pad_leading(w, "0")
    """
  end

  # `Kernel.div` and `Kernel.rem` are written out in every helper: a run
  # named `div` or `rem` takes the bare name in the emitted module, and a
  # guard cannot call a run.
  defp timestamp_minutes_helpers do
    """
    defp muro_repr_decode_timestamp_minutes(value, path, table) do
      case muro_repr_decode_timestamp(value, path, table) do
        {:ok, n, table} when Kernel.rem(n, 60) == 0 -> {:ok, Kernel.div(n, 60), table}
        {:ok, _, _} -> {:error, {path, {:not_timestamp, value}}}
        {:error, _} = err -> err
      end
    end

    defp muro_repr_encode_timestamp_minutes(n) when is_integer(n) and n >= 0 do
      muro_repr_encode_timestamp(n * 60)
    end
    """
  end

  # Host numbers round half to even. A decimal string stays on the exact
  # reader. Encode writes a float only when that float rounds back to the
  # same magnitude.
  defp round_helpers do
    """
    defp muro_repr_decode_rounded(value, path, table, scale, maxn, signed) when is_float(value) do
      case muro_repr_round_float(value, scale) do
        {:ok, sign, mag} ->
          muro_repr_finish_rounded(sign, mag, value, path, table, maxn, signed)

        {:error, reason} ->
          {:error, {path, {reason, value}}}
      end
    end

    defp muro_repr_decode_rounded(value, path, table, scale, maxn, signed) do
      muro_repr_decode_num(value, path, table, :dec, scale, maxn, signed)
    end

    defp muro_repr_finish_rounded(sign, mag, value, path, table, maxn, signed) do
      cond do
        sign == :neg and not signed ->
          {:error, {path, {:negative_integer, value}}}

        maxn != :wide and mag > maxn ->
          {:error, {path, {:nat_too_large, value}}}

        signed ->
          {:ok, sign, mag, table}

        true ->
          {:ok, mag, table}
      end
    end

    defp muro_repr_round_float(f, _scale) when f != f, do: {:error, :not_decimal}

    defp muro_repr_round_float(f, scale) do
      <<sign::1, exp::11, frac::52>> = <<f::float-64>>

      cond do
        exp == 2047 ->
          {:error, :not_decimal}

        exp == 0 and frac == 0 ->
          {:ok, :pos, 0}

        true ->
          {numer, denom} = muro_repr_float_ratio(exp, frac)
          mag = muro_repr_half_even(numer * muro_repr_pow10(scale), denom)
          {:ok, muro_repr_float_sign(sign, mag), mag}
      end
    end

    defp muro_repr_float_ratio(0, frac), do: {frac, Bitwise.bsl(1, 1074)}

    defp muro_repr_float_ratio(exp, frac) do
      mant = Bitwise.bsl(1, 52) + frac
      e = exp - 1075

      if e >= 0 do
        {Bitwise.bsl(mant, e), 1}
      else
        {mant, Bitwise.bsl(1, -e)}
      end
    end

    defp muro_repr_float_sign(1, mag) when mag != 0, do: :neg
    defp muro_repr_float_sign(_sign, _mag), do: :pos

    defp muro_repr_encode_rounded(sign, mag, scale) when is_integer(mag) and mag >= 0 do
      wire = muro_repr_encode_num(sign, mag, :dec, scale)

      if is_float(wire) do
        case muro_repr_round_float(wire, scale) do
          {:ok, _sign, rounded} when rounded == mag -> wire
          _ -> raise ArgumentError, "not_exact_decimal"
        end
      else
        wire
      end
    end

    defp muro_repr_half_even(numer, denom) when numer >= 0 and denom > 0 do
      q = Kernel.div(numer, denom)
      twice = Kernel.rem(numer, denom) * 2

      cond do
        twice < denom -> q
        twice > denom -> q + 1
        Kernel.rem(q, 2) == 0 -> q
        true -> q + 1
      end
    end
    """
  end

  # Only a signed rounded shape encodes through this, and Elixir warns on
  # a private function nothing calls.
  defp signed_round_helpers do
    """
    defp muro_repr_encode_signed_rounded({ctor, mag}, neg, _pos, scale)
         when ctor == neg and is_integer(mag) and mag >= 0 do
      muro_repr_encode_rounded(:neg, mag, scale)
    end

    defp muro_repr_encode_signed_rounded({ctor, mag}, _neg, pos, scale)
         when ctor == pos and is_integer(mag) and mag >= 0 do
      muro_repr_encode_rounded(:pos, mag, scale)
    end
    """
  end

  defp number_helpers do
    """
    defp muro_repr_decode_num(value, path, table, wire, scale, maxn, signed) do
      case muro_repr_take(value, wire, scale) do
        {:ok, sign, mag} ->
          cond do
            sign == :neg and not signed ->
              {:error, {path, {:negative_integer, value}}}

            maxn != :wide and mag > maxn ->
              {:error, {path, {:nat_too_large, value}}}

            wire == :dec and not muro_repr_exact_dec?(mag, scale) ->
              {:error, {path, {:not_exact_decimal, value}}}

            signed ->
              {:ok, sign, mag, table}

            true ->
              {:ok, mag, table}
          end

        {:error, reason} ->
          {:error, {path, {reason, value}}}
      end
    end

    defp muro_repr_encode_num(sign, mag, wire, scale) when is_integer(mag) and mag >= 0 do
      sign = if mag == 0, do: :pos, else: sign

      case wire do
        :int ->
          muro_repr_signed_int(sign, mag)

        :str ->
          muro_repr_signed_text(sign, Integer.to_string(mag))

        :dec_str ->
          muro_repr_signed_text(sign, muro_repr_fixed_text(mag, scale))

        :dec ->
          text = muro_repr_shortest_text(mag, scale)

          if String.contains?(text, ".") do
            if muro_repr_exact_dec?(mag, scale) do
              {f, ""} = Float.parse(muro_repr_signed_text(sign, text))
              f
            else
              raise ArgumentError, "not_exact_decimal"
            end
          else
            muro_repr_signed_int(sign, String.to_integer(text))
          end
      end
    end

    defp muro_repr_take(value, :int, 0), do: muro_repr_take_int(value)
    defp muro_repr_take(value, :str, 0), do: muro_repr_take_int_string(value)

    defp muro_repr_take(value, wire, scale) when wire in [:dec, :dec_str] do
      muro_repr_take_dec(value, wire, scale)
    end

    defp muro_repr_take_int(value) when is_integer(value) and value < 0, do: {:ok, :neg, -value}
    defp muro_repr_take_int(value) when is_integer(value), do: {:ok, :pos, value}
    defp muro_repr_take_int(value) when is_float(value) and value == 0.0, do: {:ok, :pos, 0}
    defp muro_repr_take_int(_value), do: {:error, :not_integer}

    defp muro_repr_take_int_string(value) when is_binary(value) do
      case muro_repr_split_sign(value) do
        {:ok, sign, digits} ->
          if digits != "" and muro_repr_num_digits?(digits) do
            mag = String.to_integer(digits)
            {:ok, muro_repr_sign_of(sign, mag), mag}
          else
            {:error, :not_integer_string}
          end

        :error ->
          {:error, :not_integer_string}
      end
    end

    defp muro_repr_take_int_string(_value), do: {:error, :not_integer_string}

    defp muro_repr_take_dec(value, _wire, scale) when is_binary(value) do
      muro_repr_user_dec(value, scale)
    end

    defp muro_repr_take_dec(value, :dec, scale) when is_integer(value) do
      sign = if value < 0, do: :neg, else: :pos
      mag = abs(value) * muro_repr_pow10(scale)
      {:ok, muro_repr_sign_of(sign, mag), mag}
    end

    defp muro_repr_take_dec(value, :dec, scale) when is_float(value) do
      muro_repr_take_float(value, scale)
    end

    defp muro_repr_take_dec(_value, _wire, _scale), do: {:error, :not_decimal}

    defp muro_repr_take_float(f, scale) do
      if f != f do
        {:error, :not_decimal}
      else
        text = :erlang.float_to_binary(f, [:short])

        case muro_repr_host_dec(text, scale) do
          {:ok, _, _} = ok -> ok
          {:error, reason} -> {:error, reason}
          :error -> {:error, :not_decimal}
        end
      end
    end

    defp muro_repr_split_sign("-"), do: :error
    defp muro_repr_split_sign(<<"-", rest::binary>>), do: {:ok, :neg, rest}
    defp muro_repr_split_sign(<<"+", _rest::binary>>), do: :error
    defp muro_repr_split_sign(""), do: :error
    defp muro_repr_split_sign(text), do: {:ok, :pos, text}

    defp muro_repr_sign_of(_sign, 0), do: :pos
    defp muro_repr_sign_of(:neg, _mag), do: :neg
    defp muro_repr_sign_of(:pos, _mag), do: :pos

    defp muro_repr_num_digits?(<<c, rest::binary>>) when c in ?0..?9, do: muro_repr_num_digits?(rest)
    defp muro_repr_num_digits?(<<>>), do: true
    defp muro_repr_num_digits?(_text), do: false

    defp muro_repr_user_dec(text, scale) do
      case muro_repr_split_sign(text) do
        {:ok, sign, body} ->
          case muro_repr_dec_body(body) do
            {:ok, int_digits, frac_digits} ->
              if byte_size(frac_digits) > scale do
                {:error, :too_many_decimal_places}
              else
                mag = muro_repr_scaled(int_digits, frac_digits, scale)
                {:ok, muro_repr_sign_of(sign, mag), mag}
              end

            :error ->
              {:error, :not_decimal}
          end

        :error ->
          {:error, :not_decimal}
      end
    end

    defp muro_repr_dec_body(body) do
      case muro_repr_take_digits(body, "") do
        {:ok, int_digits, rest} when int_digits != "" ->
          case rest do
            "" ->
              {:ok, int_digits, ""}

            <<".", frac::binary>> ->
              case muro_repr_take_digits(frac, "") do
                {:ok, frac_digits, ""} when frac_digits != "" -> {:ok, int_digits, frac_digits}
                _ -> :error
              end

            _ ->
              :error
          end

        _ ->
          :error
      end
    end

    defp muro_repr_take_digits(<<c, rest::binary>>, acc) when c in ?0..?9 do
      muro_repr_take_digits(rest, acc <> <<c>>)
    end

    defp muro_repr_take_digits(rest, acc), do: {:ok, acc, rest}

    defp muro_repr_scaled(int_digits, frac_digits, scale) do
      pad = scale - byte_size(frac_digits)
      String.to_integer(int_digits <> frac_digits <> String.duplicate("0", pad))
    end

    defp muro_repr_pow10(0), do: 1
    defp muro_repr_pow10(n) when n > 0, do: 10 * muro_repr_pow10(n - 1)

    defp muro_repr_host_dec(text, scale) do
      case muro_repr_parse_host(text) do
        {:ok, sign, int_digits, frac_digits} ->
          if byte_size(frac_digits) > scale do
            {:error, :too_many_decimal_places}
          else
            mag = muro_repr_scaled(int_digits, frac_digits, scale)
            {:ok, muro_repr_sign_of(sign, mag), mag}
          end

        :error ->
          :error
      end
    end

    defp muro_repr_parse_host(text) do
      case muro_repr_split_sign(text) do
        {:ok, sign, body} ->
          {sig, exp} = muro_repr_split_exp(body)

          with {:ok, int_digits, frac_digits} <- muro_repr_dec_body(sig),
               {:ok, expn} <- muro_repr_exp_int(exp) do
            {int2, frac2} = muro_repr_shift_point(int_digits, frac_digits, expn)
            {int3, frac3} = muro_repr_trim_dec(int2, frac2)
            sign = if int3 == "0" and frac3 == "", do: :pos, else: sign
            {:ok, sign, int3, frac3}
          else
            _ -> :error
          end

        :error ->
          :error
      end
    end

    defp muro_repr_split_exp(body) do
      case :binary.match(body, ["e", "E"]) do
        :nomatch ->
          {body, ""}

        {index, 1} ->
          {sig, rest} = String.split_at(body, index)
          {_, exp} = String.split_at(rest, 1)
          {sig, exp}
      end
    end

    defp muro_repr_exp_int(""), do: {:ok, 0}

    defp muro_repr_exp_int(<<sign, rest::binary>>) when sign in [?+, ?-] do
      if rest != "" and muro_repr_num_digits?(rest) do
        n = String.to_integer(rest)
        {:ok, if(sign == ?-, do: -n, else: n)}
      else
        :error
      end
    end

    defp muro_repr_exp_int(rest) do
      if rest != "" and muro_repr_num_digits?(rest), do: {:ok, String.to_integer(rest)}, else: :error
    end

    defp muro_repr_shift_point(int_digits, frac_digits, expn) do
      digits = int_digits <> frac_digits
      point = byte_size(int_digits) + expn

      cond do
        point >= byte_size(digits) ->
          {digits <> String.duplicate("0", point - byte_size(digits)), ""}

        point <= 0 ->
          {"0", String.duplicate("0", -point) <> digits}

        true ->
          String.split_at(digits, point)
      end
    end

    defp muro_repr_trim_dec(int_digits, frac_digits) do
      int_digits = String.trim_leading(int_digits, "0")
      int_digits = if int_digits == "", do: "0", else: int_digits
      {int_digits, String.trim_trailing(frac_digits, "0")}
    end

    defp muro_repr_exact_dec?(mag, scale) do
      text = muro_repr_shortest_text(mag, scale)

      if String.contains?(text, ".") do
        case Float.parse(text) do
          {f, ""} ->
            short = :erlang.float_to_binary(f, [:short])
            muro_repr_norm_text(text) == muro_repr_norm_text(short)

          _ ->
            false
        end
      else
        true
      end
    end

    defp muro_repr_norm_text(text) do
      case muro_repr_parse_host(text) do
        {:ok, _sign, int_digits, ""} -> int_digits
        {:ok, _sign, int_digits, frac_digits} -> int_digits <> "." <> frac_digits
        :error -> text
      end
    end

    defp muro_repr_shortest_text(mag, 0), do: Integer.to_string(mag)

    defp muro_repr_shortest_text(mag, scale) do
      [int_digits, frac_digits] = String.split(muro_repr_fixed_text(mag, scale), ".")
      frac_digits = String.trim_trailing(frac_digits, "0")
      if frac_digits == "", do: int_digits, else: int_digits <> "." <> frac_digits
    end

    defp muro_repr_fixed_text(mag, scale) do
      digits = mag |> Integer.to_string() |> String.pad_leading(scale + 1, "0")
      {int_digits, frac_digits} = String.split_at(digits, -scale)
      int_digits <> "." <> frac_digits
    end

    defp muro_repr_signed_int(:neg, mag), do: -mag
    defp muro_repr_signed_int(:pos, mag), do: mag

    defp muro_repr_signed_text(:neg, text), do: "-" <> text
    defp muro_repr_signed_text(:pos, text), do: text
    """
  end

  defp signed_helpers do
    """
    defp muro_repr_encode_signed_value({ctor, mag}, neg, _pos, wire, scale)
         when ctor == neg and is_integer(mag) and mag >= 0 do
      muro_repr_encode_num(:neg, mag, wire, scale)
    end

    defp muro_repr_encode_signed_value({ctor, mag}, _neg, pos, wire, scale)
         when ctor == pos and is_integer(mag) and mag >= 0 do
      muro_repr_encode_num(:pos, mag, wire, scale)
    end
    """
  end

  defp integer_string_helpers do
    """
    defp muro_repr_decode_integer_string(value, path, table) when is_binary(value) do
      if muro_repr_digits?(value) do
        {:ok, String.to_integer(value), table}
      else
        {:error, {path, {:not_integer_string, value}}}
      end
    end

    defp muro_repr_decode_integer_string(value, path, _table) do
      {:error, {path, {:not_integer_string, value}}}
    end

    defp muro_repr_encode_integer_string(n) when is_integer(n) and n >= 0 do
      Integer.to_string(n)
    end

    defp muro_repr_digits?(<<c, rest::binary>>) when c in ?0..?9, do: muro_repr_digits_rest?(rest)
    defp muro_repr_digits?(_), do: false
    defp muro_repr_digits_rest?(<<>>), do: true
    defp muro_repr_digits_rest?(<<c, rest::binary>>) when c in ?0..?9, do: muro_repr_digits_rest?(rest)
    defp muro_repr_digits_rest?(_), do: false
    """
  end

  # The comparison stays in this function. A constant `5 <= 3` in the caller
  # would be a warning, and the guard here is on the arguments.
  defp le_helpers do
    """
    defp muro_repr_le(_path, _ctor, _index, a, b, _name)
         when is_integer(a) and is_integer(b) and a <= b,
         do: :ok

    defp muro_repr_le(path, ctor, index, _, _, name) do
      {:error, {path, {:constraint, ctor, index, name}}}
    end
    """
  end

  defp constraint_helpers do
    """
    defp muro_repr_constraint(_path, _ctor, _index, _name, {:ok, proof}), do: {:ok, proof}

    defp muro_repr_constraint(path, ctor, index, name, :error) do
      {:error, {path, {:constraint, ctor, index, name}}}
    end
    """
  end

  defp check_le_helpers do
    """
    defp muro_repr_check_le(a, b) when is_integer(a) and is_integer(b) and a <= b, do: {:ok, :tt}
    defp muro_repr_check_le(_, _), do: :error
    """
  end

  defp str_helpers do
    """
    defp muro_repr_decode_str(value, path, table) when is_binary(value) do
      if String.valid?(value), do: {:ok, value, table}, else: {:error, {path, {:not_string, value}}}
    end

    defp muro_repr_decode_str(value, path, _table), do: {:error, {path, {:not_string, value}}}
    defp muro_repr_encode_str(value) when is_binary(value), do: value
    """
  end

  defp table_helpers do
    """
    def muro_repr_table_new, do: %{by_name: %{}, by_index: %{}}

    def muro_repr_table_new(names) when is_list(names) do
      muro_repr_table_from(names, 0, %{}, %{})
    end

    def muro_repr_table_new(other) do
      raise ArgumentError, "muro_repr_table_new expects a list of binaries, got: " <> inspect(other)
    end

    defp muro_repr_table_from([], _i, by_name, by_index) do
      %{by_name: by_name, by_index: by_index}
    end

    defp muro_repr_table_from([name | rest], i, by_name, by_index) when is_binary(name) do
      if Map.has_key?(by_name, name) do
        raise ArgumentError, "muro_repr_table_new duplicate name " <> inspect(name)
      else
        muro_repr_table_from(rest, i + 1, Map.put(by_name, name, i), Map.put(by_index, i, name))
      end
    end

    defp muro_repr_table_from([other | _rest], _i, _by_name, _by_index) do
      raise ArgumentError, "muro_repr_table_new expects a binary, got: " <> inspect(other)
    end

    def muro_repr_table_names(table) do
      table = muro_repr_table_check(table, "muro_repr_table_names")
      by_index = :erlang.map_get(:by_index, table)
      by_index |> Map.keys() |> Enum.sort() |> Enum.map(&Map.fetch!(by_index, &1))
    end

    defp muro_repr_table_check(table, fun)
         when is_map(table) and map_size(table) == 2 and is_map_key(table, :by_name) and
                is_map_key(table, :by_index) do
      by_name = :erlang.map_get(:by_name, table)
      by_index = :erlang.map_get(:by_index, table)

      if is_map(by_name) and is_map(by_index) do
        table
      else
        raise ArgumentError, fun <> " table must be %{by_name: %{}, by_index: %{}}"
      end
    end

    defp muro_repr_table_check(_table, fun) do
      raise ArgumentError, fun <> " table must be %{by_name: %{}, by_index: %{}}"
    end
    """
  end

  # `decode_nat` exists only where an integer shape is decoded. An interned
  # name still needs `encode_nat`, and must not carry the
  # unused decoder.
  defp decode_nat_helpers do
    """
    defp muro_repr_decode_nat(value, _path, table) when is_integer(value) and value >= 0 do
      {:ok, value, table}
    end

    defp muro_repr_decode_nat(value, path, _table) when is_integer(value) do
      {:error, {path, {:negative_integer, value}}}
    end

    defp muro_repr_decode_nat(value, path, _table), do: {:error, {path, {:not_integer, value}}}
    """
  end

  defp nat_term_helpers do
    """
    defp muro_repr_encode_nat(value) when is_integer(value) and value >= 0, do: value
    """
  end

  defp bool_helpers do
    """
    defp muro_repr_decode_bool(true, _path, table), do: {:ok, true, table}
    defp muro_repr_decode_bool(false, _path, table), do: {:ok, false, table}
    defp muro_repr_decode_bool(value, path, _table), do: {:error, {path, {:not_boolean, value}}}

    defp muro_repr_encode_bool(true), do: true
    defp muro_repr_encode_bool(false), do: false
    """
  end

  defp fetch_helper do
    """
    defp muro_repr_fetch(value, path, key) do
      case Map.fetch(value, key) do
        {:ok, got} -> {:ok, got}
        :error -> {:error, {path, {:missing_key, key}}}
      end
    end
    """
  end

  defp tag_helper do
    """
    defp muro_repr_tag(value, path, key, literal) do
      case Map.fetch(value, key) do
        :error -> {:error, {path, {:missing_key, key}}}
        {:ok, got} when got == literal -> :ok
        {:ok, got} -> {:error, {path ++ [key], {:expected, literal, got}}}
      end
    end
    """
  end

  defp expect_helper do
    """
    defp muro_repr_expect(literal, _path, literal), do: :ok
    defp muro_repr_expect(value, path, literal), do: {:error, {path, {:expected, literal, value}}}
    """
  end

  defp extra_helper do
    """
    defp muro_repr_no_extra(value, path, keys) do
      extra = value |> Map.keys() |> Enum.reject(&(&1 in keys)) |> Enum.sort()

      case extra do
        [] -> :ok
        [key | _] -> {:error, {path, {:unexpected_key, key}}}
      end
    end
    """
  end

  # Declaration order, not map order. Atom names are compared with
  # Atom.to_string. The host key is never turned into an atom.
  defp ambiguous_helper do
    """
    defp muro_repr_ambiguous(value, path, keys) do
      atoms = muro_repr_atom_index(Map.keys(value), %{})

      case muro_repr_ambiguous_key(keys, atoms, value, keys) do
        nil -> :ok
        key -> {:error, {path, {:ambiguous_key, key}}}
      end
    end

    defp muro_repr_atom_index([], acc), do: acc

    defp muro_repr_atom_index([key | rest], acc) when is_atom(key) do
      muro_repr_atom_index(rest, Map.put(acc, Atom.to_string(key), key))
    end

    defp muro_repr_atom_index([_key | rest], acc) do
      muro_repr_atom_index(rest, acc)
    end

    defp muro_repr_ambiguous_key([], _atoms, _value, _keys), do: nil

    defp muro_repr_ambiguous_key([key | rest], atoms, value, keys) when is_binary(key) do
      case Map.fetch(atoms, key) do
        {:ok, atom} ->
          if atom in keys do
            muro_repr_ambiguous_key(rest, atoms, value, keys)
          else
            atom
          end

        :error ->
          muro_repr_ambiguous_key(rest, atoms, value, keys)
      end
    end

    defp muro_repr_ambiguous_key([key | rest], atoms, value, keys) when is_atom(key) do
      name = Atom.to_string(key)

      if Map.has_key?(value, name) and name not in keys do
        name
      else
        muro_repr_ambiguous_key(rest, atoms, value, keys)
      end
    end
    """
  end

  defp optional_helpers do
    """
    defp muro_repr_decode_optional(value, path, table, key, fun, nothing, just, mode) do
      case Map.fetch(value, key) do
        :error ->
          {:ok, nothing, table}

        {:ok, got} ->
          muro_repr_optional_present(got, mode, fun, path, key, table, nothing, just)
      end
    end

    # A present nil is `nothing` for `optional nullable`, an error for a plain
    # `optional`, and a value of the inner shape when that shape has a fallback.
    # The mode is a runtime atom, so the three answers stay in one body: a book
    # that uses only one of them must not grow an unreachable clause.
    defp muro_repr_optional_present(nil, mode, fun, path, key, table, nothing, just) do
      cond do
        mode == :nothing ->
          {:ok, nothing, table}

        mode == :error ->
          {:error, {path ++ [key], {:nil_not_allowed, nil}}}

        true ->
          muro_repr_optional_value(fun.(nil, path ++ [key], table), just)
      end
    end

    defp muro_repr_optional_present(got, _mode, fun, path, key, table, _nothing, just) do
      muro_repr_optional_value(fun.(got, path ++ [key], table), just)
    end

    defp muro_repr_optional_value({:ok, inner, table}, just), do: {:ok, {just, inner}, table}
    defp muro_repr_optional_value({:error, _} = err, _just), do: err

    defp muro_repr_put_optional(map, _key, nothing, _just, nothing, _fun), do: map

    defp muro_repr_put_optional(map, key, _nothing, just, {just, inner}, fun) do
      Map.put(map, key, fun.(inner))
    end
    """
  end

  defp nullable_helpers do
    """
    defp muro_repr_decode_nullable(nil, _path, table, nothing, _just, _fun), do: {:ok, nothing, table}

    defp muro_repr_decode_nullable(value, path, table, _nothing, just, fun) do
      case fun.(value, path, table) do
        {:ok, inner, table} -> {:ok, {just, inner}, table}
        {:error, _} = err -> err
      end
    end

    defp muro_repr_encode_nullable(nothing, _just, nothing, _fun), do: nil
    defp muro_repr_encode_nullable(_nothing, just, {just, inner}, fun), do: fun.(inner)
    """
  end

  defp list_helpers do
    """
    defp muro_repr_list_decode(value, path, table, fun, nil_ctor, cons) do
      case muro_repr_list_walk(value, path, 0, table, fun, []) do
        {:ok, acc, table} -> {:ok, muro_repr_list_pack(acc, nil_ctor, cons), table}
        :improper -> {:error, {path, {:not_list, value}}}
        {:error, _} = err -> err
      end
    end

    defp muro_repr_list_walk([], _path, _i, table, _fun, acc), do: {:ok, acc, table}

    defp muro_repr_list_walk([el | rest], path, i, table, fun, acc) do
      case fun.(el, path ++ [i], table) do
        {:ok, got, table} -> muro_repr_list_walk(rest, path, i + 1, table, fun, [got | acc])
        {:error, _} = err -> err
      end
    end

    defp muro_repr_list_walk(_value, _path, _i, _table, _fun, _acc), do: :improper

    defp muro_repr_list_pack(reversed, nil_ctor, cons) do
      Enum.reduce(reversed, nil_ctor, fn el, acc -> {cons, el, acc} end)
    end

    defp muro_repr_list_encode(value, nil_ctor, cons, fun) do
      muro_repr_list_encode(value, nil_ctor, cons, fun, [])
    end

    defp muro_repr_list_encode(nil_ctor, nil_ctor, _cons, _fun, acc), do: Enum.reverse(acc)

    defp muro_repr_list_encode({cons, el, rest}, nil_ctor, cons, fun, acc) do
      muro_repr_list_encode(rest, nil_ctor, cons, fun, [fun.(el) | acc])
    end
    """
  end

  # `name_term` / `name_index` grow a clause per numeral target the book uses.
  # A Nat-only book must not mention the binary helpers, and the other way round.
  defp name_term_nat do
    """
    defp muro_repr_name_term(i, :nat), do: i
    """
    |> String.trim()
  end

  defp name_term_bin do
    """
    defp muro_repr_name_term(i, {z, d1, d2}), do: muro_repr_bin_from(i, z, d1, d2)
    """
    |> String.trim()
  end

  defp name_index_nat do
    """
    defp muro_repr_name_index(term, :nat), do: muro_repr_encode_nat(term)
    """
    |> String.trim()
  end

  defp name_index_bin do
    """
    defp muro_repr_name_index(term, {z, d1, d2}), do: muro_repr_bin_index(term, z, d1, d2)
    """
    |> String.trim()
  end

  defp interned_helpers(feats) do
    nat? = MapSet.member?(feats, :interned_nat)
    bin? = MapSet.member?(feats, :bin)

    term =
      Enum.join(
        [
          if(nat?, do: name_term_nat()),
          if(bin?, do: name_term_bin())
        ]
        |> Enum.reject(&is_nil/1),
        "\n"
      )

    index =
      Enum.join(
        [
          if(nat?, do: name_index_nat()),
          if(bin?, do: name_index_bin())
        ]
        |> Enum.reject(&is_nil/1),
        "\n"
      )

    """
    defp muro_repr_decode_interned(value, path, table, kind, reserved) do
      if is_binary(value) and String.valid?(value) do
        if value in reserved do
          {:error, {path, {:not_string, value}}}
        else
          muro_repr_intern_index(value, path, table, kind)
        end
      else
        {:error, {path, {:not_string, value}}}
      end
    end

    defp muro_repr_intern_index(name, path, table, kind) do
      by_name = :erlang.map_get(:by_name, table)
      by_index = :erlang.map_get(:by_index, table)

      case Map.fetch(by_name, name) do
        {:ok, i} ->
          {:ok, muro_repr_name_term(i, kind), table}

        :error ->
          i = map_size(by_name)

          if i > @muro_repr_nat_max do
            {:error, {path, {:too_many_names, @muro_repr_nat_max}}}
          else
            table = %{
              by_name: Map.put(by_name, name, i),
              by_index: Map.put(by_index, i, name)
            }

            {:ok, muro_repr_name_term(i, kind), table}
          end
      end
    end

    #{term}

    #{index}

    defp muro_repr_encode_interned(term, table, kind, reserved, fun) do
      i = muro_repr_name_index(term, kind)
      by_index = :erlang.map_get(:by_index, table)

      case Map.fetch(by_index, i) do
        :error ->
          raise ArgumentError, fun <> ": no name for index " <> Integer.to_string(i)

        {:ok, name} ->
          if name in reserved do
            raise ArgumentError,
                  fun <> ": name " <> inspect(name) <> " is reserved by a sibling constructor"
          else
            name
          end
      end
    end
    """
  end

  defp bin_helpers do
    """
    defp muro_repr_bin_from(0, z, _d1, _d2), do: z

    defp muro_repr_bin_from(i, z, d1, d2) when i > 0 do
      # digits are innermost-first; build applies the head as the outer constructor.
      muro_repr_bin_build(Enum.reverse(muro_repr_bin_digits(i, [])), z, d1, d2)
    end

    defp muro_repr_bin_digits(0, acc), do: acc

    defp muro_repr_bin_digits(i, acc) when i > 0 and Kernel.rem(i, 2) == 1 do
      muro_repr_bin_digits(Kernel.div(i - 1, 2), [:d1 | acc])
    end

    defp muro_repr_bin_digits(i, acc) when i > 0 do
      muro_repr_bin_digits(Kernel.div(i - 2, 2), [:d2 | acc])
    end

    defp muro_repr_bin_build([], z, _d1, _d2), do: z
    defp muro_repr_bin_build([:d1 | rest], z, d1, d2), do: {d1, muro_repr_bin_build(rest, z, d1, d2)}
    defp muro_repr_bin_build([:d2 | rest], z, d1, d2), do: {d2, muro_repr_bin_build(rest, z, d1, d2)}

    defp muro_repr_bin_index(term, z, d1, d2) do
      muro_repr_bin_fold(muro_repr_bin_collect(term, z, d1, d2, []), 0)
    end

    defp muro_repr_bin_collect(z, z, _d1, _d2, acc), do: acc

    defp muro_repr_bin_collect({d1, inner}, z, d1, d2, acc) do
      muro_repr_bin_collect(inner, z, d1, d2, [:d1 | acc])
    end

    defp muro_repr_bin_collect({d2, inner}, z, d1, d2, acc) do
      muro_repr_bin_collect(inner, z, d1, d2, [:d2 | acc])
    end

    defp muro_repr_bin_fold([], acc), do: acc
    defp muro_repr_bin_fold([:d1 | rest], acc), do: muro_repr_bin_fold(rest, acc * 2 + 1)
    defp muro_repr_bin_fold([:d2 | rest], acc), do: muro_repr_bin_fold(rest, acc * 2 + 2)
    """
  end

  defp map_of_helpers do
    """
    defp muro_repr_map_of_decode(value, path, table, key_fun, val_fun, elem_fun, nil_ctor, cons)
         when is_map(value) do
      pairs = Enum.sort_by(Map.to_list(value), fn {k, _} -> {k, is_float(k)} end)

      case muro_repr_map_of_walk(pairs, path, table, key_fun, val_fun, elem_fun, %{}, []) do
        {:ok, reversed, table} -> {:ok, muro_repr_map_pack(reversed, nil_ctor, cons), table}
        {:error, _} = err -> err
      end
    end

    defp muro_repr_map_of_decode(value, path, _table, _key_fun, _val_fun, _elem_fun, _nil_ctor, _cons) do
      {:error, {path, {:not_map, value}}}
    end

    defp muro_repr_map_of_walk([], _path, table, _key_fun, _val_fun, _elem_fun, _seen, acc) do
      {:ok, acc, table}
    end

    defp muro_repr_map_of_walk([{wk, wv} | rest], path, table, key_fun, val_fun, elem_fun, seen, acc) do
      case key_fun.(wk, path ++ [{:key, wk}], table) do
        {:error, _} = err ->
          err

        {:ok, mk, table} ->
          case Map.fetch(seen, mk) do
            {:ok, prev} ->
              {a, b} = muro_repr_wire_order(prev, wk)
              {:error, {path, {:keys_collide, a, b}}}

            :error ->
              case val_fun.(wv, path ++ [wk], table) do
                {:error, _} = err ->
                  err

                {:ok, mv, table} ->
                  muro_repr_map_of_walk(
                    rest,
                    path,
                    table,
                    key_fun,
                    val_fun,
                    elem_fun,
                    Map.put(seen, mk, wk),
                    [elem_fun.(mk, mv) | acc]
                  )
              end
          end
      end
    end

    defp muro_repr_map_pack(reversed, nil_ctor, cons) do
      Enum.reduce(reversed, nil_ctor, fn el, acc -> {cons, el, acc} end)
    end

    defp muro_repr_wire_order(a, b) do
      if {a, is_float(a)} <= {b, is_float(b)}, do: {a, b}, else: {b, a}
    end

    defp muro_repr_map_of_encode(value, split, nil_ctor, cons, key_fun, val_fun, fun) do
      muro_repr_map_of_walk_enc(value, split, nil_ctor, cons, key_fun, val_fun, fun, %{})
    end

    defp muro_repr_map_of_walk_enc(nil_ctor, _split, nil_ctor, _cons, _key_fun, _val_fun, _fun, acc) do
      acc
    end

    defp muro_repr_map_of_walk_enc({cons, el, rest}, split, nil_ctor, cons, key_fun, val_fun, fun, acc) do
      {k, v} = split.(el)
      muro_repr_map_of_walk_enc(
        rest,
        split,
        nil_ctor,
        cons,
        key_fun,
        val_fun,
        fun,
        muro_repr_map_put(acc, key_fun.(k), val_fun.(v), fun)
      )
    end

    defp muro_repr_map_put(map, key, value, fun) do
      if Map.has_key?(map, key) do
        raise ArgumentError, fun <> ": duplicate map key " <> inspect(key)
      else
        Map.put(map, key, value)
      end
    end
    """
  end

  # One `{:error, {path, reason}}` clause. The reason is decided in the body.
  #
  # A head that matches only `{:ambiguous_key, _}` is unused when every call
  # site is a shape that cannot return it (`boolean else v`, `integer else v`),
  # and Elixir ≥ 1.19 reports that clause. An open map elsewhere in the book
  # does not make the head live: the domain is the call sites of this helper.
  # The manual rule stays a body decision, so the clause is not dead whatever
  # those fallbacks are.
  defp else_helpers do
    """
    defp muro_repr_else({:ok, got, table}, _path, _incoming, _fallback), do: {:ok, got, table}

    defp muro_repr_else({:error, {path, reason}} = err, at, incoming, fallback) do
      case reason do
        {:ambiguous_key, _} ->
          err

        _ ->
          if path === at, do: {:ok, fallback, incoming}, else: err
      end
    end
    """
  end
end
