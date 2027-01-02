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
    all_specs = IR.spec_defs(book)

    book
    |> data_defs()
    |> Map.new(fn d -> {d.name, of_data(book, d, all_specs)} end)
  end

  @doc "The representation of the data declaration `d` of `book`."
  @spec of_data(list(), map()) :: rep()
  def of_data(book, d) when is_list(book) and is_map(d) do
    of_data(book, d, IR.spec_defs(book))
  end

  defp of_data(book, d, all_specs) do
    env0 = data_param_env(d)

    cond do
      enum_data?(d) ->
        {:enum, Enum.map(d.ctors, & &1.name)}

      unboxed_data?(d) ->
        {:value, Enum.map(d.ctors, &{&1.name, fields_in(book, &1, env0, all_specs)})}

      true ->
        {:boxed,
         Enum.map(Map.get(d, :ctors, []), &{&1.name, fields_in(book, &1, env0, all_specs)})}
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
    fields_in(book, ctor, owner_param_env(book, ctor), IR.spec_defs(book))
  end

  defp fields_in(book, ctor, env0, all_specs) do
    {rev, _env} =
      ctor.type
      |> telescope()
      |> Enum.reduce({[], env0}, fn {q, a, x}, {acc, env} ->
        field =
          {x, type_layout(book, a, env, all_specs), if(q == :erased, do: :erased, else: :live)}

        next_env = if is_binary(x) and x != "_", do: Map.put(env, x, :opaque), else: env
        {[field | acc], next_env}
      end)

    Enum.reverse(rev)
  end

  @doc "The layouts of the live fields of a constructor, in order."
  def live_layouts(book, ctor) do
    for {_x, lay, :live} <- fields(book, ctor), do: lay
  end

  @doc false
  def data_param_env(d) when is_map(d) do
    d
    |> Map.get(:params, [])
    |> Enum.reduce(%{}, fn
      {_q, name, _ty}, acc when is_binary(name) and name != "_" -> Map.put(acc, name, :opaque)
      _, acc -> acc
    end)
  end

  @doc false
  def owner_param_env(book, %{name: cname}) when is_list(book) and is_binary(cname) do
    case Enum.find(book, fn
           %{kind: :data, ctors: cs} -> Enum.any?(cs, &(&1.name == cname))
           _ -> false
         end) do
      nil -> %{}
      d -> data_param_env(d)
    end
  end

  def owner_param_env(_book, _ctor), do: %{}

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
  def value_lay?(_book, _lay), do: false

  @doc """
  True when the C option struct of `lay` (an `{:opt, _}`) would hold a
  by-value struct. Option structs are printed before data structs.
  """
  def value_opt_payload?(book, {:opt, {:data, name}}) when is_binary(name),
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

        _ ->
          []
      end)
    end)
    |> Enum.uniq()
  end

  # -- layouts ------------------------------------------------------------

  @doc """
  The `Muro.IR` layout of a field or parameter type, as the C emitter
  stores it. A name that is not a data type or an `F32` spec alias is
  `:opaque`.
  """
  def type_layout(book, term, env \\ %{}, all_specs \\ nil)

  def type_layout(_book, :bytes, _env, _all_specs), do: :slice
  def type_layout(_book, :slice, _env, _all_specs), do: :slice
  def type_layout(_book, :string, _env, _all_specs), do: :string
  def type_layout(_book, :nat, _env, _all_specs), do: :nat
  def type_layout(_book, :unit, _env, _all_specs), do: :unit
  def type_layout(_book, :atom, _env, _all_specs), do: {:data, "Atom"}

  def type_layout(book, {:stream, a}, env, all_specs),
    do: {:stream, type_layout(book, a, env, all_specs)}

  def type_layout(book, {:var, name}, env, all_specs) do
    cond do
      Map.has_key?(env, name) -> :opaque
      data?(book, name) -> {:data, name}
      f32_alias?(book, {:var, name}, env, all_specs) -> :f32
      true -> :opaque
    end
  end

  def type_layout(book, {:def, name}, env, all_specs) do
    cond do
      data?(book, name) -> {:data, name}
      f32_alias?(book, {:def, name}, env, all_specs) -> :f32
      true -> :opaque
    end
  end

  def type_layout(book, {:app, f, _} = t, env, all_specs) do
    case type_layout(book, f, env, all_specs) do
      :opaque -> if f32_alias?(book, t, env, all_specs), do: :f32, else: :opaque
      other -> other
    end
  end

  def type_layout(book, {:prod, a, b}, env, all_specs) do
    {:pair, type_layout(book, a, env, all_specs), type_layout(book, b, env, all_specs)}
  end

  def type_layout(book, {:ann, e, _}, env, all_specs), do: type_layout(book, e, env, all_specs)

  def type_layout(book, {:rwt, _, _, _, e}, env, all_specs),
    do: type_layout(book, e, env, all_specs)

  def type_layout(book, {:rwt, _, _, e}, env, all_specs), do: type_layout(book, e, env, all_specs)
  def type_layout(_book, :i64, _env, _all_specs), do: :i64
  def type_layout(_book, :f32ty, _env, _all_specs), do: :f32
  def type_layout(_book, {:word, {:ty, :u8}, []}, _env, _all_specs), do: :u8
  def type_layout(_book, {:word, {:ty, :u32}, []}, _env, _all_specs), do: :u32
  def type_layout(_book, {:word, {:ty, :u64}, []}, _env, _all_specs), do: :u64
  def type_layout(_book, {:word, :bool, []}, _env, _all_specs), do: :wbool
  def type_layout(_book, {:word, {:optk, :u8}, []}, _env, _all_specs), do: {:opt, :u8}
  def type_layout(_book, {:word, {:optk, :u32}, []}, _env, _all_specs), do: {:opt, :u32}
  def type_layout(_book, {:word, {:optk, :u64}, []}, _env, _all_specs), do: {:opt, :u64}
  def type_layout(_book, {:word, {:optk, :i64}, []}, _env, _all_specs), do: {:opt, :i64}

  def type_layout(book, {:word, :opt, [a]}, env, all_specs),
    do: {:opt, type_layout(book, a, env, all_specs)}

  def type_layout(_book, _, _env, _all_specs), do: :opaque

  @doc false
  def f32_alias?(book, term, env \\ %{}, all_specs \\ nil) when is_list(book) do
    specs = all_specs || IR.spec_defs(book)

    if map_size(specs) == 0 do
      false
    else
      match?({:head, :f32ty, _env, [], _seen, _fuel}, IR.whnf_spec(term, env, specs))
    end
  end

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
      if contains_unboxed_opt?(book, fun.ret) or contains_unboxed_opt?(book, fun.params) or
           contains_unboxed_opt?(book, fun.body) do
        IR.attach_run("c:unboxed: Opt of unboxed data", fun.name)
      end
    end) || data_opt_fault(book)
  end

  defp data_opt_fault(book) do
    Enum.find_value(book, fn
      %{kind: :data, name: name} = decl ->
        if unboxed_opt_fields?(book, decl), do: "c:unboxed: type #{name}: Opt of unboxed data"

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
    env =
      Map.new(fun.params, fn p ->
        {IR.param_name(p), %{grade: IR.param_grade(p), lay: IR.param_lay(p)}}
      end)

    fault(fun.body, env, book, ctx)
  end

  defp fault({:pair, a, b} = t, env, book, ctx) do
    cond do
      value_lay?(book, Check.infer_layout(a, env, ctx)) or
          value_lay?(book, Check.infer_layout(b, env, ctx)) ->
        "unboxed value in a pair"

      true ->
        children_fault(t, env, book, ctx)
    end
  end

  defp fault({:stream, seed, caps, step} = t, env, book, ctx) do
    cap_lays =
      case Map.fetch(ctx.by_name, step) do
        {:ok, f} -> f.params |> Enum.take(length(caps)) |> Enum.map(&IR.param_lay/1)
        :error -> []
      end

    if Enum.any?([Check.infer_layout(seed, env, ctx) | cap_lays], &value_lay?(book, &1)) do
      "unboxed value in a stream"
    else
      children_fault(t, env, book, ctx)
    end
  end

  defp fault({:let, x, lay, g, v, b}, env, book, ctx) do
    fault(v, env, book, ctx) || fault(b, Map.put(env, x, %{grade: g, lay: lay}), book, ctx)
  end

  defp fault({:letp, a, b, e, body}, env, book, ctx) do
    {la, lb} =
      case Check.infer_layout(e, env, ctx) do
        {:pair, x, y} -> {x, y}
        _ -> {:unknown, :unknown}
      end

    env1 = env |> Map.put(a, %{grade: :affine, lay: la}) |> Map.put(b, %{grade: :affine, lay: lb})
    fault(e, env, book, ctx) || fault(body, env1, book, ctx)
  end

  defp fault({:lam, x, lay, g, body}, env, book, ctx) when is_binary(x),
    do: fault(body, Map.put(env, x, %{grade: g, lay: lay}), book, ctx)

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

  defp unboxed_opt_type?(book, {:pi, :erased, _, _, b}), do: unboxed_opt_type?(book, b)

  defp unboxed_opt_type?(book, {:pi, _, a, _, b}) do
    type_is_unboxed_opt?(book, a) or unboxed_opt_type?(book, b)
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
  defp unboxed_payload?(book, {:opt, pay}), do: unboxed_payload?(book, pay)
  defp unboxed_payload?(_book, _pay), do: false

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

  defp data?(book, name) when is_list(book) do
    Enum.any?(book, &(Map.get(&1, :kind) == :data and &1.name == name))
  end

  defp data?(_book, _name), do: false
end
