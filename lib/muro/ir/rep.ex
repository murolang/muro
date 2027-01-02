defmodule Muro.IR.Rep do
  @moduledoc """
  The machine representation of each data type of a book.

  A data type is resolved once, from its declaration, to one of

    * `{:enum, ctors}` — every constructor has no live field. The value
      is the tag. An all-nullary `unboxed data` type is this enum too.
    * `{:value, [{ctor, fields}]}` — `unboxed data` with a live field:
      a struct passed by value, tag plus fields.
    * `{:boxed, [{ctor, fields}]}` — a heap object, tag plus fields.

  A field is `{name, layout, :live | :erased}`, in telescope order.
  `layout` is the `Muro.IR` layout of the field type (`type_layout/2`).
  An erased field keeps its place and its layout so a reader sees the
  whole telescope; only a `:live` field is stored.

  The C emitter reads its struct, enum, by-value, and pointer choices
  from here. `Muro.Emit.C` does not classify a data type itself.

  ## `c:unboxed`

  A by-value struct cannot sit in a `void *` word, and its option
  struct is printed before the struct is complete. The rules are here:

    * `value_lay?/2` — a pair half, a stream seed, or a stream capture
      of this layout is `c:unboxed`. The C emitter checks it where it
      emits the pair or the stream. Zig still makes its own pair and
      stream checks. Rust emits those values. The line is
      `c:unboxed: run <name>: unboxed value in a pair` or
      `c:unboxed: run <name>: unboxed value in a stream`.
    * `refuse_unboxed_opt/2` — any `Opt` of declared `unboxed data`,
      enum or not, in a run's layouts, body, or a data field, is
      `c:unboxed`. The line is `c:unboxed: run <name>: Opt of unboxed data`,
      or `c:unboxed: type <name>: Opt of unboxed data` when only a
      data field carries it. C and Zig refuse through it
      (`Muro.Emit.refuse_unboxed_opt/2` is this function). Rust does
      not call it.
    * `value_opt_payload?/2` — whether the C option typedef of a payload
      is a by-value struct. C reads it when it prints option typedefs;
      it refuses nothing.
    * `check/2` — `refuse_unboxed_opt/2`, then `value_lay?/2` on every
      pair half, stream seed, and stream capture of an image, without
      emitting.

  A field is erased when its quantity is exactly `:erased`, the
  quantity `Muro.Grade.erase_book/1` leaves on a book every emitter
  reads.
  """

  alias Muro.IR
  alias Muro.IR.Check

  @type layout :: term()
  @type field :: {String.t() | nil, layout(), :live | :erased}
  @type rep ::
          {:enum, [String.t()]}
          | {:value, [{String.t(), [field()]}]}
          | {:boxed, [{String.t(), [field()]}]}

  @doc "Every data type of `book`, by name, to its representation."
  @spec of_book(list()) :: %{String.t() => rep()}
  def of_book(book) when is_list(book) do
    book
    |> data_defs()
    |> Map.new(fn d -> {d.name, of_data(book, d)} end)
  end

  @doc "The representation of the data declaration `d` of `book`."
  @spec of_data(list(), map()) :: rep()
  def of_data(book, d) when is_list(book) and is_map(d) do
    cond do
      enum_data?(d) ->
        {:enum, Enum.map(d.ctors, & &1.name)}

      unboxed_data?(d) ->
        {:value, Enum.map(d.ctors, &{&1.name, fields(book, &1)})}

      true ->
        {:boxed, Enum.map(Map.get(d, :ctors, []), &{&1.name, fields(book, &1)})}
    end
  end

  @doc "The representation of the data type `name`, or `nil`."
  @spec data_rep(list(), term()) :: rep() | nil
  def data_rep(book, name) do
    case find_data(book, name) do
      nil -> nil
      d -> of_data(book, d)
    end
  end

  @doc "`:enum`, `:value`, or `:boxed`."
  def kind({k, _}) when k in [:enum, :value, :boxed], do: k

  @doc "The fields of a constructor, erased ones included, in order."
  @spec fields(list(), map()) :: [field()]
  def fields(book, ctor) do
    ctor.type
    |> telescope()
    |> Enum.map(fn {q, a, x} ->
      {x, type_layout(book, a), if(q == :erased, do: :erased, else: :live)}
    end)
  end

  @doc "The layouts of the live fields of a constructor, in order."
  def live_layouts(book, ctor) do
    for {_x, lay, :live} <- fields(book, ctor), do: lay
  end

  # -- classification -----------------------------------------------------

  @doc """
  True when every constructor of `d` has no live field. A type with a
  fieldful constructor is not, including when some of its constructors
  are fieldless. Only the constructor telescope is read, so the test
  cannot loop through a field of another data type.
  """
  def enum_data?(d) when is_map(d) do
    ctors = Map.get(d, :ctors, [])
    is_list(ctors) and ctors != [] and Enum.all?(ctors, &nullary_ctor?/1)
  end

  @doc "True when `d` is declared `unboxed data`."
  def unboxed_data?(%{unboxed: true}), do: true
  def unboxed_data?(_), do: false

  @doc "True when the data type `name` of `book` is `{:enum, _}`."
  def enum?(book, name) when is_list(book) and is_binary(name) do
    case find_data(book, name) do
      nil -> false
      d -> enum_data?(d)
    end
  end

  def enum?(_book, _name), do: false

  @doc "True when `lay` is `{:data, name}` of an enum type."
  def enum_lay?(book, {:data, name}), do: enum?(book, name)
  def enum_lay?(book, {:data, name, args}) when is_list(args), do: enum?(book, name)
  def enum_lay?(_book, _lay), do: false

  @doc "True when the data type `name` is declared `unboxed data` (enum or not)."
  def unboxed?(book, name) when is_binary(name) do
    case find_data(book, name) do
      %{unboxed: true} -> true
      _ -> false
    end
  end

  def unboxed?(_book, _name), do: false

  @doc "True when `name` is `{:value, _}`: declared unboxed and not an enum."
  def value?(book, name), do: unboxed?(book, name) and not enum?(book, name)

  @doc """
  True when `lay` is a by-value struct. Such a value cannot live in a
  pair, a stream seed, or a stream capture (`c:unboxed`).
  """
  def value_lay?(book, {:data, name}), do: value?(book, name)
  def value_lay?(book, {:data, name, args}) when is_list(args), do: value?(book, name)
  def value_lay?(_book, _lay), do: false

  @doc """
  True when the C option struct of `lay` (an `{:opt, _}`) would hold a
  by-value struct. Option structs are printed before data structs.
  """
  def value_opt_payload?(book, {:opt, {:data, name}}) when is_binary(name),
    do: value?(book, name)

  def value_opt_payload?(book, {:opt, {:data, name, args}})
      when is_binary(name) and is_list(args),
      do: value?(book, name)

  def value_opt_payload?(book, {:opt, {:opt, _} = inner}), do: value_opt_payload?(book, inner)
  def value_opt_payload?(_book, _lay), do: false

  @doc """
  The by-value data types a by-value field of `d` embeds, so their
  struct bodies come first. `d` itself is not one.
  """
  def value_deps(book, d) do
    d.ctors
    |> Enum.flat_map(fn ctor ->
      Enum.flat_map(fields(book, ctor), fn
        {_x, _lay, :erased} ->
          []

        {_x, {:data, name}, :live} ->
          if name != d.name and value?(book, name), do: [name], else: []

        {_x, {:data, name, _args}, :live} ->
          if name != d.name and value?(book, name), do: [name], else: []

        _ ->
          []
      end)
    end)
    |> Enum.uniq()
  end

  # -- layouts ------------------------------------------------------------

  @doc """
  The `Muro.IR` layout of a field or parameter type, as the C emitter
  stores it. A name that is not a data type is `:opaque`.
  """
  def type_layout(_book, :bytes), do: :slice
  def type_layout(_book, :slice), do: :slice
  def type_layout(_book, :string), do: :string
  def type_layout(_book, :nat), do: :nat
  def type_layout(_book, :unit), do: :unit
  def type_layout(_book, :atom), do: {:data, "Atom"}
  def type_layout(book, {:stream, a}), do: {:stream, type_layout(book, a)}

  def type_layout(book, {:nu, x, {:prod, a, {:var, x}}}),
    do: {:stream, type_layout(book, a)}

  def type_layout(book, {:var, name}) do
    if data?(book, name) do
      {:data, name}
    else
      case IR.buf_alias_layout_in(book, {:var, name}) do
        {:ok, lay} -> lay
        :none -> :opaque
      end
    end
  end

  def type_layout(book, {:def, name}), do: type_layout(book, {:var, name})

  # `List Nat` stays `{:data, "List"}`. An application keeps its arguments
  # only when one of them mentions a buffer, so `Box (Buf U32)` is not
  # the same layout as an uninstantiated `Box`.
  def type_layout(book, {:app, _, _} = t) do
    {head, args} = app_spine(t, [])

    case head do
      {tag, name} when tag in [:var, :def] and is_binary(name) ->
        if data?(book, name) do
          arg_lays = Enum.map(args, &type_layout(book, &1))

          if Enum.any?(arg_lays, &Check.contains_buf_lay?(&1, %{book: book})) do
            {:data, name, arg_lays}
          else
            {:data, name}
          end
        else
          case IR.buf_alias_layout_in(book, t) do
            {:ok, lay} -> lay
            :none -> :opaque
          end
        end

      _ ->
        case IR.buf_alias_layout_in(book, t) do
          {:ok, lay} -> lay
          :none -> :opaque
        end
    end
  end

  def type_layout(book, {:prod, a, b}) do
    {:pair, type_layout(book, a), type_layout(book, b)}
  end

  def type_layout(book, {:ann, e, _}), do: type_layout(book, e)
  def type_layout(_book, :i64), do: :i64
  def type_layout(_book, {:word, {:ty, :u8}, []}), do: :u8
  def type_layout(_book, {:word, {:ty, :u32}, []}), do: :u32
  def type_layout(_book, {:word, {:ty, :u64}, []}), do: :u64
  def type_layout(_book, {:word, :bool, []}), do: :wbool
  def type_layout(_book, {:word, {:optk, :u8}, []}), do: {:opt, :u8}
  def type_layout(_book, {:word, {:optk, :u32}, []}), do: {:opt, :u32}
  def type_layout(_book, {:word, {:optk, :u64}, []}), do: {:opt, :u64}
  def type_layout(_book, {:word, {:optk, :i64}, []}), do: {:opt, :i64}
  def type_layout(book, {:word, :opt, [a]}), do: {:opt, type_layout(book, a)}

  def type_layout(book, {:bufty, _} = t) do
    case IR.buf_alias_layout_in(book, t) do
      {:ok, lay} -> lay
      :none -> :opaque
    end
  end

  def type_layout(_book, _), do: :opaque

  # -- c:unboxed ------------------------------------------------------------

  @doc """
  `{:error, "c:unboxed: run <name>: Opt of unboxed data"}` when a run
  carries `Opt` of unboxed data, or
  `{:error, "c:unboxed: type <name>: Opt of unboxed data"}` when only a
  data field does. The option struct is emitted before the data structs,
  so C and Zig refuse it. Rust, Elixir, and JavaScript do not call this.
  The first such run, in image order, is the one named. A data field is
  named only when no run carries the option.
  """
  def refuse_unboxed_opt(book, funs) when is_list(book) and is_list(funs) do
    case opt_fault(book, funs) do
      nil -> :ok
      msg -> {:error, msg}
    end
  end

  @doc """
  Every `c:unboxed` rule over the image `funs` of `book`, without
  emitting: an unboxed `Opt` (`refuse_unboxed_opt/2`), a by-value
  struct as a pair half, and a by-value struct as a stream seed or a
  stream capture. `:ok`, or `{:error, msg}` where `msg` names the first
  run in image order and the rule that failed. Layouts are the ones
  `Muro.IR.Check` infers.
  """
  def check(funs, book) when is_list(funs) and is_list(book) do
    funs = Enum.map(funs, &IR.normalize_fun/1)

    case opt_fault(book, funs) || value_fault(funs, book) do
      nil -> :ok
      msg -> {:error, msg}
    end
  end

  defp opt_fault(book, funs) do
    Enum.find_value(funs, fn fun ->
      cond do
        contains_unboxed_opt?(book, fun.ret) or contains_unboxed_opt?(book, fun.params) or
            contains_unboxed_opt?(book, fun.body) ->
          IR.attach_run("c:unboxed: Opt of unboxed data", fun.name)

        contains_buf_opt?(fun.ret) or contains_buf_opt?(fun.params) or
            contains_buf_opt?(fun.body) ->
          IR.attach_run("c:unboxed: Opt of buffer", fun.name)

        true ->
          nil
      end
    end) || data_opt_fault(book)
  end

  defp data_opt_fault(book) do
    Enum.find_value(book, fn
      %{kind: :data, name: name} = decl ->
        cond do
          unboxed_opt_fields?(book, decl) -> "c:unboxed: type #{name}: Opt of unboxed data"
          buf_opt_fields?(book, decl) -> "c:unboxed: type #{name}: Opt of buffer"
          true -> nil
        end

      _ ->
        nil
    end)
  end

  defp value_fault(funs, book) do
    ctx = Check.layout_ctx(funs, book: book)

    Enum.find_value(funs, fn fun ->
      case fun_fault(fun, book, ctx) do
        nil -> nil
        detail -> IR.attach_run("c:unboxed: #{detail}", fun.name)
      end
    end)
  end

  defp fun_fault(fun, book, ctx) do
    sig_lays = [fun.ret | Enum.map(fun.params, &IR.param_lay/1)]

    cond do
      Enum.any?(sig_lays, &pair_with_buf?(&1, book, ctx)) ->
        "buffer in a pair"

      Enum.any?(sig_lays, &pair_with_value?(&1, book)) ->
        "unboxed value in a pair"

      Enum.any?(sig_lays, &stream_with_buf?(&1, ctx)) ->
        "buffer in a stream"

      true ->
        env =
          Map.new(fun.params, fn p ->
            {IR.param_name(p), %{grade: IR.param_grade(p), lay: IR.param_lay(p)}}
          end)

        fault(fun.body, env, book, ctx)
    end
  end

  defp fault({:pair, a, b} = t, env, book, ctx) do
    la = Check.infer_layout(a, env, ctx)
    lb = Check.infer_layout(b, env, ctx)

    cond do
      buf_pair_half?(la, book, ctx) or buf_pair_half?(lb, book, ctx) ->
        "buffer in a pair"

      value_lay?(book, la) or value_lay?(book, lb) ->
        "unboxed value in a pair"

      true ->
        children_fault(t, env, book, ctx)
    end
  end

  defp fault({:stream, seed, caps, step} = t, env, book, ctx) do
    cap_lays =
      case Map.fetch(ctx.steps_by_name, step) do
        {:ok, f} -> f.params |> Enum.take(length(caps)) |> Enum.map(&IR.param_lay/1)
        :error -> []
      end

    lays = [Check.infer_layout(seed, env, ctx) | cap_lays]

    cond do
      Enum.any?(lays, &(buf_lay?(&1) or Check.contains_buf_lay?(&1, ctx))) ->
        "buffer in a stream"

      Enum.any?(lays, &value_lay?(book, &1)) ->
        "unboxed value in a stream"

      true ->
        children_fault(t, env, book, ctx)
    end
  end

  defp fault({:let, x, lay, g, v, b}, env, book, ctx) do
    pair_fault(lay, book, ctx) ||
      fault(v, env, book, ctx) ||
      fault(b, Map.put(env, x, %{grade: g, lay: lay}), book, ctx)
  end

  defp fault({:letp, a, b, {:buf_len, buf}, body}, env, book, ctx) do
    blay = Check.infer_layout(buf, env, ctx)

    env1 =
      env |> Map.put(a, %{grade: :affine, lay: :u64}) |> Map.put(b, %{grade: :affine, lay: blay})

    fault(buf, env, book, ctx) || fault(body, env1, book, ctx)
  end

  defp fault({:letp, a, b, {:buf_get, buf, idx}, body}, env, book, ctx) do
    blay = Check.infer_layout(buf, env, ctx)

    olay =
      case blay do
        {:buf, ek} -> {:opt, ek}
        _ -> {:opt, :unknown}
      end

    env1 =
      env |> Map.put(a, %{grade: :affine, lay: olay}) |> Map.put(b, %{grade: :affine, lay: blay})

    fault(buf, env, book, ctx) || fault(idx, env, book, ctx) || fault(body, env1, book, ctx)
  end

  defp fault({:letp, a, b, {:buf_swap, buf, idx, val}, body}, env, book, ctx) do
    blay = Check.infer_layout(buf, env, ctx)

    olay =
      case blay do
        {:buf, ek} -> {:opt, ek}
        _ -> {:opt, :unknown}
      end

    env1 =
      env |> Map.put(a, %{grade: :affine, lay: olay}) |> Map.put(b, %{grade: :affine, lay: blay})

    fault(buf, env, book, ctx) || fault(idx, env, book, ctx) || fault(val, env, book, ctx) ||
      fault(body, env1, book, ctx)
  end

  defp fault({:letp, a, b, e, body}, env, book, ctx) do
    elay = Check.infer_layout(e, env, ctx)

    case pair_fault(elay, book, ctx) do
      msg when is_binary(msg) ->
        msg

      nil ->
        {la, lb} =
          case elay do
            {:pair, x, y} -> {x, y}
            _ -> {:unknown, :unknown}
          end

        env1 =
          env |> Map.put(a, %{grade: :affine, lay: la}) |> Map.put(b, %{grade: :affine, lay: lb})

        fault(e, env, book, ctx) || fault(body, env1, book, ctx)
    end
  end

  defp fault({:buf_len, _}, _env, _book, _ctx), do: "buffer in a pair"
  defp fault({:buf_get, _, _}, _env, _book, _ctx), do: "buffer in a pair"
  defp fault({:buf_swap, _, _, _}, _env, _book, _ctx), do: "buffer in a pair"

  defp fault({:with_buf, elem, len, init, bname, bgrade, body}, env, book, ctx)
       when is_binary(bname) do
    fault(len, env, book, ctx) || fault(init, env, book, ctx) ||
      fault(body, Map.put(env, bname, %{grade: bgrade, lay: {:buf, elem}}), book, ctx)
  end

  defp fault({:loop, caps, octet, rest, acc, z, s, stop, body}, env, book, ctx) do
    benv =
      (Enum.map(caps, fn {n, lay, g, _tm} -> {n, lay, g} end) ++ [octet, rest, acc])
      |> Map.new(fn {n, lay, g} -> {n, %{grade: g, lay: lay}} end)

    stop_fault =
      case stop do
        {v, test} ->
          {_an, alay, _ag} = acc
          fault(test, %{v => %{grade: :reuse, lay: alay}}, book, ctx)

        _ ->
          nil
      end

    Enum.find_value(caps, fn {_, _, _, tm} -> fault(tm, env, book, ctx) end) ||
      fault(z, env, book, ctx) ||
      fault(s, env, book, ctx) ||
      stop_fault ||
      fault(body, benv, book, ctx)
  end

  defp fault({:lam, x, lay, g, body}, env, book, ctx) when is_binary(x) do
    pair_fault(lay, book, ctx) ||
      fault(body, Map.put(env, x, %{grade: g, lay: lay}), book, ctx)
  end

  defp fault({:match, s, arms}, env, book, ctx) when is_list(arms),
    do: match_fault(s, Check.infer_layout(s, env, ctx), arms, env, book, ctx)

  defp fault({:match, s, lay, arms}, env, book, ctx) when is_list(arms),
    do: match_fault(s, lay, arms, env, book, ctx)

  defp fault({:gfold2, _}, _env, _book, _ctx), do: nil
  defp fault(t, env, book, ctx) when is_tuple(t), do: children_fault(t, env, book, ctx)
  defp fault(_t, _env, _book, _ctx), do: nil

  defp match_fault(s, slay, arms, env, book, ctx) do
    fault(s, env, book, ctx) ||
      Enum.find_value(arms, fn {:arm, _tag, _names, tm} = arm ->
        fault(tm, Check.arm_env(s, slay, arm, env, ctx), book, ctx)
      end)
  end

  defp children_fault(t, env, book, ctx) do
    t |> IR.Anf.operands() |> Enum.find_value(&fault(&1, env, book, ctx))
  end

  # -- helpers --------------------------------------------------------------

  defp unboxed_opt_fields?(book, %{kind: :data, ctors: ctors}) do
    Enum.any?(ctors, fn ctor -> unboxed_opt_type?(book, ctor.type) end)
  end

  defp unboxed_opt_fields?(_book, _decl), do: false

  defp unboxed_opt_type?(book, {:pi, q, a, _, b}) do
    if Muro.Grade.kernel_qty(q) == :erased do
      unboxed_opt_type?(book, b)
    else
      type_is_unboxed_opt?(book, a) or contains_unboxed_opt?(book, type_layout(book, a)) or
        unboxed_opt_type?(book, b)
    end
  end

  defp unboxed_opt_type?(_book, _ty), do: false

  defp type_is_unboxed_opt?(book, {:word, :opt, [a]}) do
    unboxed_type_name?(book, a) or type_is_unboxed_opt?(book, a)
  end

  defp type_is_unboxed_opt?(book, {:ann, e, _}), do: type_is_unboxed_opt?(book, e)
  defp type_is_unboxed_opt?(_book, _ty), do: false

  defp unboxed_type_name?(book, {:def, name}), do: unboxed_decl?(book, name)
  defp unboxed_type_name?(book, {:var, name}) when is_binary(name), do: unboxed_decl?(book, name)
  defp unboxed_type_name?(book, {:app, f, _}), do: unboxed_type_name?(book, f)
  defp unboxed_type_name?(book, {:ann, e, _}), do: unboxed_type_name?(book, e)
  defp unboxed_type_name?(_book, _ty), do: false

  defp unboxed_decl?(book, name) do
    Enum.any?(book, fn
      %{kind: :data, name: ^name, unboxed: true} -> true
      _ -> false
    end)
  end

  defp contains_unboxed_opt?(book, {:opt, pay}) do
    unboxed_payload?(book, pay) or contains_unboxed_opt?(book, pay)
  end

  defp contains_unboxed_opt?(_book, {:gfold2, _}), do: false

  defp contains_unboxed_opt?(book, t) when is_tuple(t) do
    Enum.any?(Tuple.to_list(t), &contains_unboxed_opt?(book, &1))
  end

  defp contains_unboxed_opt?(book, t) when is_list(t) do
    Enum.any?(t, &contains_unboxed_opt?(book, &1))
  end

  defp contains_unboxed_opt?(_book, _t), do: false

  defp unboxed_payload?(book, {:data, name}) when is_binary(name), do: unboxed_decl?(book, name)

  defp unboxed_payload?(book, {:data, name, args}) when is_binary(name) and is_list(args),
    do: unboxed_decl?(book, name)

  defp unboxed_payload?(book, {:opt, pay}), do: unboxed_payload?(book, pay)
  defp unboxed_payload?(_book, _pay), do: false

  defp buf_lay?({:buf, _}), do: true
  defp buf_lay?(_), do: false

  defp buf_pair_half?(lay, book, ctx) do
    buf_lay?(lay) or (value_lay?(book, lay) and Check.contains_buf_lay?(lay, ctx))
  end

  defp pair_fault(lay, book, ctx) do
    cond do
      pair_with_buf?(lay, book, ctx) -> "buffer in a pair"
      pair_with_value?(lay, book) -> "unboxed value in a pair"
      true -> nil
    end
  end

  defp pair_with_buf?({:pair, a, b}, book, ctx) do
    buf_pair_half?(a, book, ctx) or buf_pair_half?(b, book, ctx) or
      pair_with_buf?(a, book, ctx) or pair_with_buf?(b, book, ctx)
  end

  defp pair_with_buf?({:opt, a}, book, ctx), do: pair_with_buf?(a, book, ctx)
  defp pair_with_buf?({:stream, a}, book, ctx), do: pair_with_buf?(a, book, ctx)

  defp pair_with_buf?({:data, _, args}, book, ctx) when is_list(args),
    do: Enum.any?(args, &pair_with_buf?(&1, book, ctx))

  defp pair_with_buf?({:fn, a, b}, book, ctx),
    do: pair_with_buf?(a, book, ctx) or pair_with_buf?(b, book, ctx)

  defp pair_with_buf?(_, _book, _ctx), do: false

  defp pair_with_value?({:pair, a, b}, book) do
    value_lay?(book, a) or value_lay?(book, b) or
      pair_with_value?(a, book) or pair_with_value?(b, book)
  end

  defp pair_with_value?({:opt, a}, book), do: pair_with_value?(a, book)
  defp pair_with_value?({:stream, a}, book), do: pair_with_value?(a, book)

  defp pair_with_value?({:data, _, args}, book) when is_list(args),
    do: Enum.any?(args, &pair_with_value?(&1, book))

  defp pair_with_value?({:fn, a, b}, book),
    do: pair_with_value?(a, book) or pair_with_value?(b, book)

  defp pair_with_value?(_, _book), do: false

  defp stream_with_buf?({:stream, a}, ctx), do: buf_lay?(a) or Check.contains_buf_lay?(a, ctx)

  defp stream_with_buf?({:pair, a, b}, ctx),
    do: stream_with_buf?(a, ctx) or stream_with_buf?(b, ctx)

  defp stream_with_buf?({:opt, a}, ctx), do: stream_with_buf?(a, ctx)

  defp stream_with_buf?({:data, _, args}, ctx) when is_list(args),
    do: Enum.any?(args, &stream_with_buf?(&1, ctx))

  defp stream_with_buf?({:fn, a, b}, ctx),
    do: stream_with_buf?(a, ctx) or stream_with_buf?(b, ctx)

  defp stream_with_buf?(_, _ctx), do: false

  defp buf_opt_fields?(book, %{kind: :data, ctors: ctors}) do
    Enum.any?(ctors, fn ctor -> buf_opt_type?(book, ctor.type) end)
  end

  defp buf_opt_fields?(_book, _), do: false

  defp buf_opt_type?(book, {:pi, q, a, _, b}) do
    if Muro.Grade.kernel_qty(q) == :erased do
      buf_opt_type?(book, b)
    else
      contains_buf_opt?(type_layout(book, a)) or buf_opt_type?(book, b)
    end
  end

  defp buf_opt_type?(_book, _), do: false

  defp contains_buf_opt?({:opt, {:buf, _}}), do: true
  defp contains_buf_opt?({:opt, pay}), do: contains_buf_opt?(pay)

  defp contains_buf_opt?(t) when is_tuple(t),
    do: Enum.any?(Tuple.to_list(t), &contains_buf_opt?/1)

  defp contains_buf_opt?(t) when is_list(t), do: Enum.any?(t, &contains_buf_opt?/1)
  defp contains_buf_opt?(_), do: false

  defp nullary_ctor?(ctor) do
    ctor.type |> telescope() |> Enum.all?(fn {q, _, _} -> q == :erased end)
  end

  defp telescope(t), do: telescope(t, [])
  defp telescope({:pi, q, a, x, b}, acc), do: telescope(b, [{q, a, x} | acc])
  defp telescope(_ret, acc), do: Enum.reverse(acc)

  defp data_defs(book), do: Enum.filter(book, &(Map.get(&1, :kind) == :data))

  defp find_data(book, name) when is_list(book) do
    Enum.find(book, &(Map.get(&1, :kind) == :data and &1.name == name))
  end

  defp find_data(_book, _name), do: nil

  defp app_spine({:app, f, a}, acc), do: app_spine(f, [a | acc])
  defp app_spine(head, acc), do: {head, acc}

  defp data?(book, name) when is_list(book) do
    Enum.any?(book, &(Map.get(&1, :kind) == :data and &1.name == name))
  end

  defp data?(_book, _name), do: false
end
