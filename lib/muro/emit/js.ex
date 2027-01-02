defmodule Muro.Emit.JS do
  @moduledoc """
  Emit a closed run book to JavaScript. Specs and evidence are omitted.
  Run bodies are the closure image from `Muro.IR` (`closures: true`).

  The text is an ES module. `node` runs the `.mjs`. A `.d.ts` and a
  `.d.mts` beside it name the host types. Both files carry the same
  declarations. `.d.mts` is what TypeScript attaches to an import of
  the `.mjs`. `.d.ts` is what an extensionless import reads.
  A self-tail call is a loop. Any other named
  recursion, including mutual recursion, is a trampoline, so a deep
  `Nat` does not grow the JavaScript stack. At the host boundary an
  `I64` is a signed bigint and an unsigned word is an unsigned bigint.
  Inside the module, `U8` and `U32` are unsigned `Number` residues,
  while `U64` and `I64` stay unsigned `BigInt` residues.
  A spec alias is reduced before that boundary, including a spec
  function, a beta redex, and a constructor field that aliases a data
  parameter. A global spec spelled like that parameter stays the global
  spec. A type that does not reduce stays a bigint.

  A refusal is `c:machine`, `c:stream`, `c:erased`, `c:session`,
  `c:host`, or `c:unsupported`, and it names the definition. When the
  refusal has a construct, the message names that too (`c:host in pong
  (read): unknown endpoint ping-home`, `c:session in use (session)`).
  A lambda is a
  closure, so `c:lambda` is not a refusal here. A string is
  `{ string: "…" }` and an atom stays a JavaScript string. A `Bytes`
  value and a `Slice` view are a `Uint8Array`. A view is a `subarray`.
  A `move cross` and a `read cross` are host effects. The module
  exports `create`. The host passes an object of those functions.
  A stay is not a call. A book with no cross is unchanged. A session
  endpoint the machine can represent
  is a synchronous stepper beside the runs. A session it cannot represent,
  and a session whose payload type has a `repr`, is omitted, and the runs
  are still written. The stepper uses the run image. A `repr` also emits
  `decode_<type>` and `encode_<type>` beside the runs. Decode returns
  `{ok: {value, table}}` or `{error: {path, reason}}` and does not throw.
  Encode takes the value and the name table. A book with no `repr` emits
  no codec. An exported run whose arguments and result this backend can
  name also emits `<name>__js`. That function takes and returns host
  values and calls the image export. A `repr` is the boundary for its
  type. The image export stays `<name>`. A signature that cannot be
  named, a session stepper, and an erased parameter are left out.
  A run that names a session is refused. Two source names
  that spell one JavaScript identifier are refused before any file is written.

  This is not `Muro.Emit.Node`. That file is the BEAM `--node` backend.

  A source name folds `-` to `_`. A result that is already a JavaScript
  identifier is kept (`zeros`, `fromMaybe`, `Bit`). A reserved word
  gains `_k`. Any other character is an injective `$` escape. C, Rust,
  and Zig keep `Muro.Emit.Name.spell/3`. A helper and a step are still
  generated there (`muro__`). A binder is claimed against the function
  names in the file. There is no verified compilation. After the proved fragment, tests and trust take over.
  """

  alias Muro.Emit
  alias Muro.Emit.JS.Host
  alias Muro.Emit.JS.Native
  alias Muro.Emit.JS.Repr
  alias Muro.Emit.JS.Session
  alias Muro.Emit.Name
  alias Muro.Emit.NatPrim
  alias Muro.IR

  @js_keywords ~w(
    await break case catch class const continue debugger default delete
    do else enum export extends false finally for function if import in
    instanceof let new null return super switch this throw true try typeof
    var void while with yield implements interface package private protected
    public static eval arguments
  ) |> MapSet.new()

  @host ~w(
    undefined NaN Infinity
    Array Object Promise Map Set Symbol BigInt
    ArrayBuffer Float32Array Uint32Array Uint8Array TextEncoder
    console globalThis window process module exports require
    Function Number String Boolean Date Math JSON Error Reflect Proxy
    WeakMap WeakSet parseInt parseFloat isNaN isFinite
    constructor prototype
    type namespace declare abstract keyof readonly infer asserts unique
    satisfies override accessor
  ) |> MapSet.new()

  @forbidden MapSet.union(@js_keywords, @host)

  # TypeScript rejects these as type-alias names. The aliases this image
  # exports are added in `type_forbidden/0`, scanned from the declaration
  # blocks, so a new `export type` is reserved with them.
  @ts_keywords ~w(
    string number boolean bigint symbol any unknown never object
    undefined null void this
  ) |> MapSet.new()

  # `$` inside the class is a literal dollar. The trailing `$` is the end.
  @ident ~r/^[A-Za-z_$][A-Za-z0-9_$]*$/

  @tags ~w(
    mod half abort suc pred data stream uncons canon
    res add sub mul band bnot bor bxor eq slt lt le
    shl ashr shr toZ fromZ inRange some none
    cadd csub cmul badDiv negBits absBits div rem
    of ton scrut pair
    shl8 shr8 shl32 shr32 cadd8 cmul8 cadd32 cmul32 csubu divu remu
    cast8 cast32 cast64
    scat slen seq qstr
    bcat blen beq bsub bget bunc btil baft sbytes qbyt
    bounce go hole ret stack
    f32_buf f32_f f32_u f32_to_bits f32_from_bits f32_canon f32_neg
    f32_add f32_sub f32_mul f32_div f32_min f32_max f32_rsqrt
  )

  @session_kinds ~w(session conform meet endpoint read choreography talk seat link relay)a

  @unsigned_words [:u8, :u32, :u64]

  # A layout that small_layout collapsed has no type to substitute.
  # The name cannot be a source identifier, so reduction does not unfold it.
  @stuck_ty " muro__stuck"
  @field_depth_key {__MODULE__, :field_depth}

  @refusal_codes ~w(c:unsupported c:machine c:stream c:erased c:session c:host c:lambda)

  @doc """
  Render `book` as an ES module and a declaration file for `stem`.

  `opts` may set `:path`, `:book`, and `:root`. Step strings use `:book`
  when it is given, and otherwise the path. An absolute path with no
  `:book` uses the file name. The default path is `stem` plus `.muro`.
  """
  def render(book, stem, opts \\ []) when is_list(book) and is_binary(stem) and is_list(opts) do
    case Muro.Emit.BufRefuse.prepare(book, :js) do
      {:error, msg} ->
        {:error, msg}

      :ok ->
        render_f32(book, stem, opts)
    end
  end

  defp render_f32(book, stem, opts) do
    gfold2_plans = Muro.Emit.Gfold2.plans(book)

    case Muro.Emit.F32Refuse.prepare(book, :js) do
      {:error, msg} ->
        {:error, msg}

      {:ok, book, notes} ->
        opts = Keyword.put_new(opts, :path, stem <> ".muro")

        case compile(book, opts, gfold2_plans) do
          {:ok, compiled, types, compiled_book, session, codec, native, host, conv_src, f32?} ->
            mjs = mjs(stem, compiled, session, codec, native, host, conv_src, f32?)
            banner = Muro.Emit.F32Refuse.banner(:js, notes)

            {:ok, banner <> mjs,
             dts(compiled, types, compiled_book, session, codec, native, host, f32?)}

          {:error, reason} ->
            {:error, reason}
        end
    end
  end

  @doc """
  Names, signatures, layouts, and clause heads of the module `render/3`
  writes. No source is written. Session exports are `export const` names.
  """
  def outline(book, stem) when is_list(book) and is_binary(stem) do
    case Muro.Emit.BufRefuse.prepare(book, :js) do
      {:error, msg} ->
        {:error, msg}

      :ok ->
        gfold2_plans = Muro.Emit.Gfold2.plans(book)

        case Muro.Emit.F32Refuse.prepare(book, :js) do
          {:error, msg} ->
            {:error, msg}

          {:ok, book, _notes} ->
            outline_kept(book, stem, gfold2_plans)
        end
    end
  end

  defp outline_kept(book, stem, gfold2_plans) do
    case compile(book, [path: stem <> ".muro"], gfold2_plans) do
      {:ok, compiled, _types, _book, session, codec, native, host, _conv_src, _f32?} ->
        user = Enum.reject(compiled, &generated?/1)
        extra_names = if session, do: Map.values(session.idents), else: []
        extra_clauses = if session, do: session.clauses, else: []
        codec_names = if codec, do: codec.names, else: []
        codec_clauses = if codec, do: codec.clauses, else: []
        native_names = if native, do: native.names, else: []
        native_clauses = if native, do: native.clauses, else: []
        host_names = if host, do: [host.factory | Enum.map(host.effects, & &1.ident)], else: []
        host_clauses = if host, do: ["export function #{host.factory}"], else: []

        {:ok,
         %{
           names:
             compiled
             |> Enum.flat_map(fn rec -> [rec.name | param_names(rec)] end)
             |> Enum.concat(extra_names)
             |> Enum.concat(codec_names)
             |> Enum.concat(native_names)
             |> Enum.concat(host_names)
             |> Enum.uniq(),
           elixir: Emit.elixir_names(book),
           signatures: Enum.map(user, &signature/1),
           layouts:
             Enum.map(user, fn rec ->
               %{
                 name: rec.fun.name,
                 layout: rec.fun.ret,
                 params: Enum.map(rec.fun.params, &Muro.IR.param_lay/1)
               }
             end),
           clauses:
             Enum.map(compiled, & &1.head) ++
               extra_clauses ++ codec_clauses ++ native_clauses ++ host_clauses
         }}

      {:error, reason} ->
        {:error, reason}
    end
  end

  @doc false
  def source_id(name) when is_binary(name), do: spell(name)

  defp compile(book, opts, gfold2_plans) do
    path = Keyword.get(opts, :path, "book.muro")

    book =
      book
      |> Muro.Emit.Gfold2.filter_book(gfold2_plans)
      |> Muro.Emit.Gfold2.drop_unreachable_std_gpu_f32()
      |> Muro.Emit.Gfold2.unfold_plan_types(gfold2_plans)

    with :ok <- Emit.refuse_may_fail(book),
         {:ok, crosses} <- Host.crosses(book),
         :ok <- refuse_run_session(book),
         {:ok, image} <- Session.prepare(book, path, opts),
         :ok <- clash_book(book, image, ignore_raw: true),
         {:ok, funs} <- elaborate_named(book, gfold2_plans),
         book = Muro.Emit.QuotientRaw.prune(book, funs: funs),
         :ok <- clash_book(book, image),
         {:ok, groups, _} <- Emit.partition_funs(funs, Emit.run_defs(book)) do
      h = helper_map()
      taken = MapSet.new(Map.values(h))

      {sess_var, taken} =
        if image do
          Name.claim(Name.gen("sess"), taken)
        else
          {nil, taken}
        end

      names = Emit.def_names(book, &spell/1, taken)
      steps = Enum.flat_map(groups, fn {_fun, ss} -> ss end)
      used = MapSet.union(taken, MapSet.new(Map.values(names)))

      {step_names, used} =
        Enum.reduce(steps, {%{}, used}, fn step, {map, used} ->
          {rn, used} = Name.claim(Name.gen("step", map_size(map)), used)
          {Map.put(map, step.name, rn), used}
        end)

      {idents, used} =
        if image do
          Enum.reduce(image.sessions, {%{}, used}, fn sess, {map, used} ->
            {ident, used} = Name.claim(spell(sess.name), used)
            {Map.put(map, sess.name, ident), used}
          end)
        else
          {%{}, used}
        end

      ordered = steps ++ Enum.map(groups, fn {fun, _} -> fun end)

      {conv_map, conv_src, used} = build_conv_helpers(ordered, book, used)
      conv_names = Map.values(conv_map)
      visible = Name.open(used)

      # A library Nat run is one bigint operation, so it is not a
      # trampoline. A caller uses the plain name. `plus__w` is not defined.
      rec =
        funs
        |> recursive_names()
        |> MapSet.reject(&host_nat?(&1, funs, book))

      st = %{
        h: h,
        names: names,
        steps: step_names,
        step_funs: Map.new(steps, &{&1.name, &1}),
        file_scope: visible,
        scope: visible,
        vars: %{},
        var_lays: %{},
        targets: build_targets(funs, names, step_names, rec, book),
        book: book,
        convs: conv_map,
        rec: rec,
        k: 0,
        self: nil,
        params: []
      }

      types = data_types(book)

      f32? = Muro.Emit.Gfold2.any_f32_in_funs?(funs)

      with {:ok, compiled} <- emit_all(ordered, st),
           {:ok, session} <- session_block(image, compiled, sess_var, idents),
           {:ok, codec} <- repr_codec(book, compiled, session, types, conv_names),
           {:ok, native} <- native_block(book, compiled, types, session, codec, conv_names) do
        host = Host.finish(crosses, host_taken(compiled, session, codec, native, conv_names))
        {:ok, compiled, types, book, session, codec, native, host, conv_src, f32?}
      end
    end
  end

  defp host_taken(compiled, session, codec, native, conv_names) do
    compiled
    |> Enum.map(& &1.name)
    |> MapSet.new()
    |> MapSet.union(MapSet.new(Map.values(helper_map())))
    |> MapSet.union(MapSet.new(conv_names))
    |> MapSet.union(MapSet.new(if session, do: Map.values(session.idents), else: []))
    |> MapSet.union(MapSet.new(if codec, do: codec.names, else: []))
    |> MapSet.union(MapSet.new(if native, do: native.names, else: []))
  end

  defp native_block(book, compiled, types, session, codec, conv_names) do
    taken =
      compiled
      |> Enum.map(& &1.name)
      |> MapSet.new()
      |> MapSet.union(MapSet.new(Map.values(helper_map())))
      |> MapSet.union(MapSet.new(conv_names))
      |> MapSet.union(MapSet.new(if session, do: Map.values(session.idents), else: []))
      |> MapSet.union(MapSet.new(if codec, do: codec.names, else: []))

    Native.render(book, compiled, types, taken)
  end

  defp repr_codec(book, compiled, session, types, conv_names) do
    taken =
      compiled
      |> Enum.map(& &1.name)
      |> MapSet.new()
      |> MapSet.union(MapSet.new(if session, do: Map.values(session.idents), else: []))
      |> MapSet.union(MapSet.new(Map.values(helper_map())))
      |> MapSet.union(MapSet.new(conv_names))

    Repr.render(book, taken, types)
  end

  defp session_block(nil, _compiled, _var, _idents), do: {:ok, nil}

  defp session_block(image, compiled, var, idents) do
    by_source = Map.new(compiled, fn rec -> {rec.fun.name, rec.name} end)

    runs =
      for name <- image.runs,
          ident = Map.get(by_source, name),
          not is_nil(ident),
          into: %{},
          do: {name, ident}

    case Session.script(image, %{var: var, runs: runs, idents: idents}) do
      {:ok, source} ->
        clauses =
          Enum.map(image.sessions, fn sess ->
            "export const #{Map.fetch!(idents, sess.name)}"
          end)

        {:ok,
         %{source: source, dts: Session.dts(image, idents), idents: idents, clauses: clauses}}

      {:error, _} = err ->
        err
    end
  end

  # A run that names a session, a conformance, a meeting, or another
  # session declaration cannot be emitted. A binder of that name is the
  # binder. Spec-only declarations are not a refusal: `prepare/3` omits
  # the ones that are not steppers.
  defp refuse_run_session(book) do
    index = session_index(book)

    if index == %{} do
      :ok
    else
      Enum.find_value(Emit.run_defs(book), :ok, fn dfn ->
        kind =
          session_use(Map.get(dfn, :type), index, MapSet.new()) ||
            session_use(Map.get(dfn, :body), index, MapSet.new())

        if kind do
          {:error, refusal("c:session", Map.get(dfn, :name), Atom.to_string(kind))}
        end
      end)
    end
  end

  defp session_index(book) do
    for entry <- book,
        kind = Map.get(entry, :kind),
        kind in @session_kinds,
        name = Map.get(entry, :name),
        is_binary(name),
        into: %{},
        do: {name, kind}
  end

  defp session_use({:var, name}, index, bound) do
    use_name(name, index, bound, :bound)
  end

  defp session_use({:def, name}, index, bound) do
    use_name(name, index, bound, :free)
  end

  defp session_use({:lam, _, dom, name, body}, index, bound) do
    session_use(dom, index, bound) || session_use(body, index, bind(bound, name))
  end

  defp session_use({:pi, _, dom, name, body}, index, bound) do
    session_use(dom, index, bound) || session_use(body, index, bind(bound, name))
  end

  defp session_use({:letp, scrut, a, b, body}, index, bound) do
    session_use(scrut, index, bound) ||
      session_use(body, index, bind(bind(bound, a), b))
  end

  defp session_use({:let, name, _, _, val, body}, index, bound) do
    session_use(val, index, bound) || session_use(body, index, bind(bound, name))
  end

  defp session_use({:mnat, scrut, x, motive, zero, y, suc}, index, bound) do
    session_use(scrut, index, bound) ||
      session_use(motive, index, bind(bound, x)) ||
      session_use(zero, index, bound) ||
      session_use(suc, index, bind(bound, y))
  end

  defp session_use({:matom, scrut, x, motive, branches}, index, bound) do
    session_use(scrut, index, bound) ||
      session_use(motive, index, bind(bound, x)) ||
      Enum.find_value(branches, fn {_atom, body} -> session_use(body, index, bound) end)
  end

  defp session_use({:mdata, scrut, x, motive, branches}, index, bound) do
    session_use(scrut, index, bound) ||
      session_use(motive, index, bind(bound, x)) ||
      Enum.find_value(branches, fn {_ctor, binders, body} ->
        session_use(body, index, Enum.reduce(List.wrap(binders), bound, &bind(&2, &1)))
      end)
  end

  defp session_use({tag, scrut, x, motive, branches}, index, bound)
       when tag in [:mwbool, :mopt] do
    session_use(scrut, index, bound) ||
      session_use(motive, index, bind(bound, x)) ||
      Enum.find_value(branches, fn {_ctor, binders, body} ->
        session_use(body, index, Enum.reduce(List.wrap(binders), bound, &bind(&2, &1)))
      end)
  end

  defp session_use({:memp, scrut, x, motive}, index, bound) do
    session_use(scrut, index, bound) || session_use(motive, index, bind(bound, x))
  end

  defp session_use({:munit, scrut, x, motive, body}, index, bound) do
    session_use(scrut, index, bound) ||
      session_use(motive, index, bind(bound, x)) ||
      session_use(body, index, bound)
  end

  defp session_use({:rwt, eq, x, motive, body}, index, bound) do
    session_use(eq, index, bound) ||
      session_use(motive, index, bind(bound, x)) ||
      session_use(body, index, bound)
  end

  defp session_use({:pathp, x, ty, a, b}, index, bound) do
    session_use(ty, index, bind(bound, x)) ||
      session_use(a, index, bound) ||
      session_use(b, index, bound)
  end

  defp session_use({:plam, x, body}, index, bound) do
    session_use(body, index, bind(bound, x))
  end

  defp session_use({:coe, r, s, i, a, e}, index, bound) do
    session_use(r, index, bound) ||
      session_use(s, index, bound) ||
      session_use(a, index, bind(bound, i)) ||
      session_use(e, index, bound)
  end

  defp session_use({:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, index, bound) do
    session_use(r, index, bound) ||
      session_use(s, index, bound) ||
      session_use(a, index, bind(bound, j)) ||
      session_use(x, index, bound) ||
      session_use(u0, index, bind(bound, k0)) ||
      session_use(u1, index, bind(bound, k1)) ||
      session_use(c, index, bind(bound, jc))
  end

  defp session_use({:nu, name, body}, index, bound) when is_binary(name) or is_atom(name) do
    session_use(body, index, bind(bound, name))
  end

  defp session_use({:rec, name, body}, index, bound) when is_binary(name) or is_atom(name) do
    session_use(body, index, bind(bound, name))
  end

  defp session_use(term, index, bound) when is_tuple(term) do
    term |> Tuple.to_list() |> Enum.find_value(&session_use(&1, index, bound))
  end

  defp session_use(term, index, bound) when is_list(term) do
    Enum.find_value(term, &session_use(&1, index, bound))
  end

  defp session_use(_term, _index, _bound), do: nil

  defp use_name(name, index, bound, mode) do
    key = name_key(name)

    cond do
      not is_binary(key) -> nil
      mode == :bound and MapSet.member?(bound, key) -> nil
      true -> Map.get(index, key)
    end
  end

  defp name_key(name) when is_binary(name), do: name
  defp name_key(name) when is_atom(name) and not is_nil(name), do: Atom.to_string(name)
  defp name_key(_name), do: nil

  defp bind(bound, name) do
    case name_key(name) do
      nil -> bound
      key -> MapSet.put(bound, key)
    end
  end

  defp elaborate_named(book, gfold2_plans) do
    case IR.elaborate(book,
           closures: true,
           refuse_f32: true,
           gfold2: gfold2_plans
         ) do
      {:ok, funs} ->
        {:ok, funs}

      {:error, {:named, reason, name}} ->
        {:error, refusal(reason, name, construct_of(book, name, reason))}

      {:error, reason} ->
        {:error, refusal(reason, nil, nil)}
    end
  end

  # The type is laid out before the body, so the first construct there
  # is the one that refused. A bare `c:unsupported` or `c:erased` has none.
  defp construct_of(book, name, reason)
       when reason in ["c:machine", "c:stream"] and is_binary(name) do
    case Enum.find(book, &(Map.get(&1, :name) == name and Map.has_key?(&1, :body))) do
      nil ->
        nil

      d ->
        form = if reason == "c:machine", do: &machine_form/1, else: &stream_form/1
        find_form(Map.get(d, :type), form) || find_form(Map.get(d, :body), form)
    end
  end

  defp construct_of(_book, _name, _reason), do: nil

  defp find_form(term, form) do
    case form.(term) do
      nil -> walk_form(term, form)
      hit -> hit
    end
  end

  defp walk_form(term, form) when is_tuple(term) do
    term |> Tuple.to_list() |> Enum.find_value(&find_form(&1, form))
  end

  defp walk_form(term, form) when is_list(term), do: Enum.find_value(term, &find_form(&1, form))
  defp walk_form(_term, _form), do: nil

  defp machine_form({:f32, op, _}), do: Muro.Emit.F32Refuse.op_name(op)
  defp machine_form(:f32ty), do: "F32"
  defp machine_form({:tensor, _, _}), do: "Tensor"
  defp machine_form({:packi, _, _}), do: "packI"
  defp machine_form({:addi, _, _}), do: "addi"
  defp machine_form({:muli, _, _}), do: "muli"
  defp machine_form({:addt, _, _}), do: "addt"
  defp machine_form({:toi64, _}), do: "toI64"
  defp machine_form(_), do: nil

  defp stream_form({:nu, _, _}), do: "ν"
  defp stream_form({:nu, _}), do: "ν"
  defp stream_form({:always, _, _, _}), do: "Always"
  defp stream_form({:always, _, _}), do: "Always"
  defp stream_form({:bisim, _, _}), do: "~"
  defp stream_form(_), do: nil

  defp refusal(reason, name, construct \\ nil)

  defp refusal(reason, name, construct) when is_binary(reason) do
    {code, detail} = split_refusal(reason)

    if code in @refusal_codes do
      built =
        cond do
          is_binary(construct) and construct != "" -> construct
          is_binary(detail) and detail != "" -> detail
          true -> nil
        end

      named = is_binary(name) and name != ""

      cond do
        named and built -> "#{code} in #{name} (#{built})"
        named -> "#{code} in #{name}"
        built -> "#{code} (#{built})"
        true -> code
      end
    else
      reason
    end
  end

  defp refusal(reason, _name, _construct), do: reason

  defp split_refusal(reason) do
    case String.split(reason, ": ", parts: 2) do
      [code, detail] -> {code, detail}
      [code] -> {code, nil}
    end
  end

  defp host_nat?(name, funs, book) do
    Enum.any?(funs, fn fun ->
      fun.name == name and not generated_fun?(fun) and
        match?({:ok, _}, NatPrim.op_of(fun.name, book))
    end)
  end

  defp recursive_names(funs) do
    graph = Map.new(funs, fn fun -> {fun.name, calls_of(fun.body)} end)

    Enum.reduce(Map.keys(graph), MapSet.new(), fn name, acc ->
      if reaches?(name, name, graph, MapSet.new()), do: MapSet.put(acc, name), else: acc
    end)
  end

  defp reaches?(origin, name, graph, seen) do
    Enum.any?(Map.get(graph, name, []), fn callee ->
      cond do
        callee == origin -> true
        MapSet.member?(seen, callee) -> false
        true -> reaches?(origin, callee, graph, MapSet.put(seen, callee))
      end
    end)
  end

  defp calls_of(tm), do: tm |> calls_acc([]) |> Enum.uniq()

  defp calls_acc({:call, name, args}, acc), do: Enum.reduce(args, [name | acc], &calls_acc/2)
  defp calls_acc({:lam, name, _, _, body}, acc) when is_binary(name), do: calls_acc(body, acc)
  defp calls_acc({:su, t}, acc), do: calls_acc(t, acc)
  defp calls_acc({:pair, a, b}, acc), do: calls_acc(b, calls_acc(a, acc))
  defp calls_acc({:con, _, _, args}, acc), do: Enum.reduce(args, acc, &calls_acc/2)
  defp calls_acc({:appv, f, a}, acc), do: calls_acc(a, calls_acc(f, acc))
  defp calls_acc({:let, _, _, _, val, body}, acc), do: calls_acc(body, calls_acc(val, acc))
  defp calls_acc({:letp, _, _, e, body}, acc), do: calls_acc(body, calls_acc(e, acc))
  defp calls_acc({:uncons, e}, acc), do: calls_acc(e, acc)

  defp calls_acc({:stream, seed, caps, _step}, acc) do
    Enum.reduce(caps, calls_acc(seed, acc), fn {_name, tm}, acc -> calls_acc(tm, acc) end)
  end

  defp calls_acc({:match, scrut, _, arms}, acc) do
    Enum.reduce(arms, calls_acc(scrut, acc), fn {:arm, _, _, body}, acc ->
      calls_acc(body, acc)
    end)
  end

  defp calls_acc({:wrd, _, _, args}, acc), do: Enum.reduce(args, acc, &calls_acc/2)
  defp calls_acc({:scat, a, b}, acc), do: calls_acc(b, calls_acc(a, acc))
  defp calls_acc({:slen, a}, acc), do: calls_acc(a, acc)
  defp calls_acc({:seq, a, b}, acc), do: calls_acc(b, calls_acc(a, acc))
  defp calls_acc({:bcat, a, b}, acc), do: calls_acc(b, calls_acc(a, acc))
  defp calls_acc({:blen, a}, acc), do: calls_acc(a, acc)
  defp calls_acc({:beq, a, b}, acc), do: calls_acc(b, calls_acc(a, acc))
  defp calls_acc({:bsub, s, off, len}, acc), do: calls_acc(len, calls_acc(off, calls_acc(s, acc)))
  defp calls_acc({:bget, s, i}, acc), do: calls_acc(i, calls_acc(s, acc))
  defp calls_acc({:btil, s, b}, acc), do: calls_acc(b, calls_acc(s, acc))
  defp calls_acc({:baft, s, b}, acc), do: calls_acc(b, calls_acc(s, acc))
  defp calls_acc({:sbytes, a}, acc), do: calls_acc(a, acc)
  defp calls_acc({:bunc, s}, acc), do: calls_acc(s, acc)

  defp calls_acc({:bfold, _step, caps, z, s}, acc) do
    acc = Enum.reduce(caps, acc, fn {_name, tm}, acc -> calls_acc(tm, acc) end)
    calls_acc(s, calls_acc(z, acc))
  end

  defp calls_acc({:byt, _}, acc), do: acc
  defp calls_acc(_tm, acc), do: acc

  defp build_targets(funs, names, step_names, rec, book) do
    Map.new(funs, fn fun ->
      js = js_name(fun, names, step_names)
      recursive = MapSet.member?(rec, fun.name)
      boundary = fun.export == true and boundary?(fun, book)
      call = if boundary, do: js <> "__r", else: js
      worker = if recursive, do: js <> "__w", else: nil

      {fun.name,
       %{
         js: js,
         recursive: recursive,
         boundary: boundary,
         call: call,
         worker: worker,
         arity: length(fun.params),
         ret: fun.ret
       }}
    end)
  end

  defp js_name(fun, names, step_names) do
    if generated_fun?(fun),
      do: Map.fetch!(step_names, fun.name),
      else: Map.fetch!(names, fun.name)
  end

  defp boundary?(fun, book) do
    {lays, ret} = boundary_parts(fun, book)
    converts?(ret, book) or Enum.any?(lays, &converts?(&1, book))
  end

  # A spec alias is opaque in the IR image. U8 and U32 aliases still have
  # to cross the host boundary as bigint, because the module stores them
  # as Number. The checker's weak-head form resolves those aliases,
  # including a spec function of any arity and a beta redex. U64, I64,
  # and Nat aliases are already bigint, so they keep the layout the image
  # gave them. A type that does not reduce keeps that bigint path.
  defp boundary_parts(fun, book) do
    ir_params = Enum.map(fun.params, &IR.param_lay/1)

    case find_run(book, fun.name) do
      nil ->
        {ir_params, fun.ret}

      d ->
        {src_params, {src_ret, ret_bound}} = src_boundary(d.type, d.body)

        if length(src_params) == length(ir_params) do
          lays =
            Enum.zip_with(ir_params, src_params, fn lay, {src, bound} ->
              refine_boundary(lay, src, book, MapSet.new(), bound)
            end)

          {lays, refine_boundary(fun.ret, src_ret, book, MapSet.new(), ret_bound)}
        else
          {ir_params, fun.ret}
        end
    end
  end

  defp src_boundary(ty, body), do: src_peel(strip_ty(ty), strip_ty(body), MapSet.new(), [])

  defp src_peel({:pi, q, a, x, b}, {:lam, q2, _dom, _name, lam_body}, bound, acc) do
    next_bound = put_bound(bound, x)

    if IR.erased_qty?(q) or IR.erased_qty?(q2) do
      src_peel(strip_ty(b), strip_ty(lam_body), next_bound, acc)
    else
      src_peel(strip_ty(b), strip_ty(lam_body), next_bound, acc ++ [{strip_ty(a), bound}])
    end
  end

  defp src_peel({:pi, q, a, x, b}, body, bound, acc) do
    next_bound = put_bound(bound, x)

    if IR.erased_qty?(q) do
      src_peel(strip_ty(b), body, next_bound, acc)
    else
      src_peel(strip_ty(b), body, next_bound, acc ++ [{strip_ty(a), bound}])
    end
  end

  defp src_peel(ty, _body, bound, acc), do: {acc, {ty, bound}}

  defp refine_boundary(:opaque, ty, book, seen, bound), do: opaque_reveal(ty, book, seen, bound)

  defp refine_boundary({:pair, a, b}, ty, book, seen, bound) do
    case prod_view(ty, book, seen, bound) do
      {sa, sb, next_bound} ->
        {:pair, refine_boundary(a, sa, book, seen, next_bound),
         refine_boundary(b, sb, book, seen, next_bound)}

      :none ->
        {:pair, a, b}
    end
  end

  defp refine_boundary({:opt, a}, ty, book, seen, bound) do
    case opt_view(ty, book, seen, bound) do
      {:ok, sa, next_bound} -> {:opt, refine_boundary(a, sa, book, seen, next_bound)}
      :none -> {:opt, a}
    end
  end

  defp refine_boundary({:fn, a, b}, ty, book, seen, bound) do
    case fn_view(ty, book, seen, bound) do
      {:ok, sa, a_bound, sb, b_bound} ->
        {:fn, refine_boundary(a, sa, book, seen, a_bound),
         refine_boundary(b, sb, book, seen, b_bound)}

      :none ->
        {:fn, a, b}
    end
  end

  defp refine_boundary({:stream, a}, ty, book, seen, bound) do
    case stream_view(ty, book, seen, bound) do
      {:ok, sa, next_bound} -> {:stream, refine_boundary(a, sa, book, seen, next_bound)}
      :none -> {:stream, a}
    end
  end

  defp refine_boundary({:data, name}, ty, book, seen, bound) when is_binary(name) do
    refine_data(name, [], ty, book, seen, bound)
  end

  defp refine_boundary({:data, name, args}, ty, book, seen, bound)
       when is_binary(name) and is_list(args) do
    refine_data(name, args, ty, book, seen, bound)
  end

  defp refine_boundary(lay, _ty, _book, _seen, _bound), do: lay

  defp refine_data(name, args, ty, book, seen, bound) do
    case data_app_view(ty, book, seen, bound) do
      {:ok, ^name, src_args, arg_bound} when length(src_args) == length(args) ->
        refined = Enum.zip_with(args, src_args, &refine_boundary(&1, &2, book, seen, arg_bound))
        if refined == [], do: {:data, name}, else: {:data, name, refined}

      _ ->
        if args == [], do: {:data, name}, else: {:data, name, args}
    end
  end

  defp opaque_reveal(ty, book, seen, bound) do
    lay = small_layout(ty, book, seen, bound)
    if has_small?(lay, book), do: lay, else: :opaque
  end

  defp prod_view(ty, book, seen, bound) do
    case expose_ty(ty, book, seen, bound) do
      {{:prod, a, b}, next_bound} -> {strip_ty(a), strip_ty(b), next_bound}
      _ -> :none
    end
  end

  defp opt_view(ty, book, seen, bound) do
    case expose_ty(ty, book, seen, bound) do
      {{:word, :opt, [a]}, next_bound} -> {:ok, strip_ty(a), next_bound}
      {{:word, {:optk, k}, []}, next_bound} -> {:ok, {:word, {:ty, k}, []}, next_bound}
      _ -> :none
    end
  end

  defp fn_view(ty, book, seen, bound) do
    case expose_ty(ty, book, seen, bound) do
      {{:pi, q, a, x, b}, next_bound} ->
        body_bound = put_bound(next_bound, x)

        if IR.erased_qty?(q) do
          fn_view(b, book, seen, body_bound)
        else
          {:ok, strip_ty(a), next_bound, strip_ty(b), body_bound}
        end

      _ ->
        :none
    end
  end

  defp stream_view(ty, book, seen, bound) do
    case expose_ty(ty, book, seen, bound) do
      {{:stream, a}, next_bound} ->
        {:ok, strip_ty(a), next_bound}

      {other, next_bound} ->
        case stream_nu_elem(other) do
          {:ok, a} -> {:ok, strip_ty(a), nu_bound(other, next_bound)}
          :error -> :none
        end
    end
  end

  # `to_db` writes `Stream A` as the 2-tuple `ν (wk A, 0)`. The binder is
  # the index. A named `ν` is a 3-tuple whose tail is that binder, as a
  # var or as a def of the same name. The layout walk, the field walk,
  # and the declaration walk all read these shapes.
  defp stream_nu_elem({:nu, {:prod, a, {:var, 0}}}), do: {:ok, a}
  defp stream_nu_elem({:nu, x, {:prod, a, {:var, y}}}) when x == y, do: {:ok, a}
  defp stream_nu_elem({:nu, x, {:prod, a, {:def, y}}}) when x == y, do: {:ok, a}
  defp stream_nu_elem(_), do: :error

  defp data_app_view(ty, book, seen, bound) do
    case unfold_app(ty, book, seen, bound) do
      {{:def, name}, args, arg_bound} ->
        if data_decl(book, name), do: {:ok, name, args, arg_bound}, else: :error

      _ ->
        :error
    end
  end

  defp unfold_app(ty, book, seen, bound) do
    {head, args} = spine(strip_ty(boundary_whnf(stuck_bound(ty, bound), book)), [])

    case strip_ty(head) do
      {:var, name} ->
        if MapSet.member?(bound, name),
          do: {{:var, name}, args, bound},
          else: unfold_alias_head(name, args, book, seen, bound)

      {:def, name} ->
        unfold_alias_head(name, args, book, seen, bound)

      other ->
        {other, args, bound}
    end
  end

  defp unfold_alias_head(name, args, book, seen, bound) do
    cond do
      MapSet.member?(seen, name) ->
        {{:def, name}, args, bound}

      body = spec_alias_body(book, name) ->
        seen = MapSet.put(seen, name)

        case args do
          [] ->
            unfold_app(body, book, seen, MapSet.new())

          _ ->
            case strip_ty(body) do
              {:var, n} -> unfold_alias_head(n, args, book, seen, bound)
              {:def, n} -> unfold_alias_head(n, args, book, seen, bound)
              _ -> {{:def, name}, args, bound}
            end
        end

      true ->
        {{:def, name}, args, bound}
    end
  end

  defp expose_ty(ty, book, seen, bound) do
    case strip_ty(boundary_whnf(stuck_bound(ty, bound), book)) do
      {:var, name} = var ->
        if MapSet.member?(bound, name) or MapSet.member?(seen, name) do
          {var, bound}
        else
          case spec_alias_body(book, name) do
            nil -> {var, bound}
            body -> expose_ty(body, book, MapSet.put(seen, name), MapSet.new())
          end
        end

      {:def, name} = d ->
        if MapSet.member?(seen, name) do
          {d, MapSet.new()}
        else
          case spec_alias_body(book, name) do
            nil -> {d, MapSet.new()}
            body -> expose_ty(body, book, MapSet.put(seen, name), MapSet.new())
          end
        end

      other ->
        {other, bound}
    end
  end

  defp put_bound(bound, x) when is_binary(x) and x != "_", do: MapSet.put(bound, x)
  defp put_bound(bound, _x), do: bound

  defp stuck_bound(ty, bound) do
    if MapSet.size(bound) == 0 or db_term?(ty) do
      ty
    else
      Muro.Ast.subst_named(ty, Map.new(bound, &{&1, {:var, @stuck_ty}}))
    end
  end

  # Layout of a type, keeping only structure that can hold a U8 or U32.
  # A data name is not walked here. The caller's seen set does that, so
  # an alias of a data type cannot loop back through its own fields.
  # `Muro.Check.reduce/3` is the checker's weak-head form (`:all` unfolds
  # spec definitions). The boundary agrees with that form: a spec function
  # of any arity, a beta redex, and an alias unwrap before the layout is
  # read. Out of fuel, a term that will not convert, or a book that will
  # not lower to de Bruijn keeps the original type, which stays on the
  # bigint path rather than a Number.
  # A product, a function, a stream, and a word are already weak-head
  # forms. Reducing them spends a walk over the book and does not change
  # the constructor. Their parts are reduced when the layout reads them.
  # A name, an application, a lambda, and a let still reduce. A term that
  # does not reduce stays on the bigint path.
  defp boundary_whnf(ty, book) do
    if needs_whnf?(strip_ty(ty)), do: boundary_whnf_go(ty, book), else: ty
  end

  defp needs_whnf?({:var, _}), do: true
  defp needs_whnf?({:def, _}), do: true
  defp needs_whnf?({:app, _, _}), do: true
  defp needs_whnf?({:lam, _, _, _, _}), do: true
  defp needs_whnf?({:plam, _, _}), do: true
  defp needs_whnf?({:letp, _, _}), do: true
  defp needs_whnf?({:letp, _, _, _, _}), do: true
  defp needs_whnf?({:mnat, _, _, _, _}), do: true
  defp needs_whnf?({:mnat, _, _, _, _, _, _}), do: true
  defp needs_whnf?({:munit, _, _, _}), do: true
  defp needs_whnf?({:munit, _, _, _, _}), do: true
  defp needs_whnf?({:memp, _, _}), do: true
  defp needs_whnf?({:memp, _, _, _}), do: true
  defp needs_whnf?({tag, _, _, _}) when tag in [:mdata, :mwbool, :mopt, :matom], do: true
  defp needs_whnf?({tag, _, _, _, _}) when tag in [:mdata, :mwbool, :mopt, :matom], do: true
  defp needs_whnf?({:papp, _, _}), do: true
  defp needs_whnf?({:coe, _, _, _, _, _}), do: true
  defp needs_whnf?({:hcom, _, _, _, _, _, _, _, _, _, _, _}), do: true
  defp needs_whnf?({:trec, _, _, _, _, _}), do: true
  defp needs_whnf?({:qind, _, _, _, _, _, _, _}), do: true
  defp needs_whnf?({:ann, t, _}), do: needs_whnf?(strip_ty(t))
  defp needs_whnf?({:rwt, _, _, _, t}), do: needs_whnf?(strip_ty(t))
  defp needs_whnf?({:rwt, _, _, t}), do: needs_whnf?(strip_ty(t))
  defp needs_whnf?(_), do: false

  defp boundary_whnf_go(ty, book) do
    case boundary_db(book) do
      nil ->
        ty

      {db_book, scope} ->
        case boundary_db_term(ty, scope) do
          {:ok, db} ->
            case Muro.Check.reduce(db_book, db) do
              {:ok, nf} -> nf
              {:error, _} -> ty
            end

          :error ->
            ty
        end
    end
  end

  # A named term lowers with the book scope. A term that is already de
  # Bruijn (a previous weak-head result) is reduced as it stands: running
  # `to_db` again would read a bound index as a definition name.
  defp boundary_db_term(ty, scope) do
    ty = strip_ty(ty)

    if db_term?(ty) do
      {:ok, ty}
    else
      case Muro.Ast.to_db(ty, [], scope) do
        {:ok, db} -> {:ok, db}
        {:error, _} -> :error
      end
    end
  end

  defp db_term?({:var, i}) when is_integer(i), do: true
  defp db_term?({:var, name}) when is_binary(name), do: false
  defp db_term?({:letp, _, _, _, _}), do: false
  defp db_term?({:rwt, _, _, _, _}), do: false
  defp db_term?({:mnat, _, _, _, _, _, _}), do: false
  defp db_term?({:memp, _, _, _}), do: false
  defp db_term?({:munit, _, _, _, _}), do: false
  defp db_term?({:nu, _, _}), do: false
  defp db_term?({:stream, _}), do: false
  defp db_term?({:always, _, _, _}), do: false
  defp db_term?({:lam, :affine, :ivl, _, _}), do: false
  defp db_term?({tag, _, _, _, _}) when tag in [:mdata, :mwbool, :mopt, :matom], do: false
  defp db_term?(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.all?(&db_term?/1)
  defp db_term?(t) when is_list(t), do: Enum.all?(t, &db_term?/1)
  defp db_term?(t) when is_atom(t) or is_integer(t) or is_binary(t), do: true
  defp db_term?(_), do: false

  # The same book term is the whole render. A pin match is then a
  # pointer check. Hashing the book on every type walked the file again.
  defp boundary_db(book) do
    key = {__MODULE__, :boundary_db}

    case Process.get(key) do
      {cached_book, cached} when cached_book == book ->
        cached

      _ ->
        cached =
          case Muro.Ast.book_to_db(book) do
            {:ok, db} -> {db, Muro.Ast.book_scope(book)}
            {:error, _} -> nil
          end

        Process.put(key, {book, cached})
        cached
    end
  end

  defp small_layout(ty, book, seen, bound \\ MapSet.new()) do
    small_layout_form(boundary_whnf(stuck_bound(ty, bound), book), book, seen, bound)
  end

  defp small_layout_form(ty, book, seen, bound) do
    ty = strip_ty(ty)

    case stream_nu_elem(ty) do
      {:ok, a} -> join_stream(small_layout(a, book, seen, nu_bound(ty, bound)))
      :error -> small_layout_head(ty, book, seen, bound)
    end
  end

  defp nu_bound({:nu, x, _}, bound) when is_binary(x) and x != "_", do: MapSet.put(bound, x)
  defp nu_bound(_ty, bound), do: bound

  defp small_layout_head(ty, book, seen, bound) do
    case ty do
      {:word, {:ty, k}, []} when k in [:u8, :u32] ->
        k

      {:word, {:optk, k}, []} when k in [:u8, :u32] ->
        {:opt, k}

      {:word, :opt, [a]} ->
        join_opt(small_layout(a, book, seen, bound))

      {:prod, a, b} ->
        join_pair(small_layout(a, book, seen, bound), small_layout(b, book, seen, bound))

      {:pi, q, a, x, b} ->
        next_bound = if is_binary(x) and x != "_", do: MapSet.put(bound, x), else: bound

        if IR.erased_qty?(q) do
          small_layout(b, book, seen, next_bound)
        else
          join_fn(small_layout(a, book, seen, bound), small_layout(b, book, seen, next_bound))
        end

      {:stream, a} ->
        join_stream(small_layout(a, book, seen, bound))

      {:app, _, _} = app ->
        {head, args} = spine(app, [])
        small_head(head, args, book, seen, bound)

      {:var, name} ->
        if MapSet.member?(bound, name), do: :opaque, else: small_name(name, [], book, seen, bound)

      {:def, name} ->
        small_name(name, [], book, seen, bound)

      _ ->
        :opaque
    end
  end

  # A head the field walk or the declaration walk does not name can still
  # be a shape `small_layout/3` reads. Use that layout when it carries a
  # `U8` or `U32`, so a new weak-head form keeps the host boundary.
  defp small_when_word(book, ty) do
    lay = small_layout(ty, book, MapSet.new())
    if has_small?(lay, book), do: lay, else: :opaque
  end

  defp small_head(head, args, book, seen, bound) do
    case strip_ty(head) do
      {:var, name} ->
        if MapSet.member?(bound, name),
          do: :opaque,
          else: small_name(name, args, book, seen, bound)

      {:def, name} ->
        small_name(name, args, book, seen, bound)

      {:ann, t, _} ->
        small_head(t, args, book, seen, bound)

      {:rwt, _, _, _, t} ->
        small_head(t, args, book, seen, bound)

      {:rwt, _, _, t} ->
        small_head(t, args, book, seen, bound)

      _ ->
        :opaque
    end
  end

  defp small_name(name, args, book, seen, bound) do
    cond do
      not is_binary(name) or MapSet.member?(seen, name) ->
        :opaque

      body = spec_alias_body(book, name) ->
        apply_alias(body, args, book, MapSet.put(seen, name), bound)

      data_decl(book, name) ->
        small_data(name, args, book, seen, bound)

      true ->
        :opaque
    end
  end

  defp apply_alias(body, [], book, seen, _bound), do: small_layout(body, book, seen)

  defp apply_alias(body, args, book, seen, bound) do
    case strip_ty(body) do
      {:var, name} -> small_name(name, args, book, seen, bound)
      {:def, name} -> small_name(name, args, book, seen, bound)
      _ -> :opaque
    end
  end

  defp small_data(name, [], _book, _seen, _bound), do: {:data, name}

  defp small_data(name, args, book, seen, bound) do
    {:data, name, Enum.map(args, &small_layout(&1, book, seen, bound))}
  end

  defp spec_alias_body(book, name) when is_binary(name) do
    Enum.find_value(book, fn
      %{name: ^name, mode: :spec, type: :typ, body: body} = d ->
        if Map.get(d, :kind) == :data, do: nil, else: body

      _ ->
        nil
    end)
  end

  defp spec_alias_body(_book, _name), do: nil

  defp join_opt(:opaque), do: :opaque
  defp join_opt(a), do: {:opt, a}
  defp join_stream(:opaque), do: :opaque
  defp join_stream(a), do: {:stream, a}
  defp join_pair(:opaque, :opaque), do: :opaque
  defp join_pair(a, b), do: {:pair, a, b}
  defp join_fn(:opaque, :opaque), do: :opaque
  defp join_fn(a, b), do: {:fn, a, b}

  defp strip_ty({:ann, t, _}), do: strip_ty(t)
  defp strip_ty({:rwt, _, _, _, t}), do: strip_ty(t)
  defp strip_ty({:rwt, _, _, t}), do: strip_ty(t)
  defp strip_ty(t), do: t

  defp converts?(:i64, _book), do: true
  defp converts?(kind, _book) when kind in @unsigned_words, do: true
  defp converts?({:opt, inner}, book), do: converts?(inner, book)
  defp converts?({:pair, a, b}, book), do: converts?(a, book) or converts?(b, book)
  defp converts?({:fn, a, b}, book), do: has_small?(a, book) or has_small?(b, book)
  defp converts?({:stream, inner}, book), do: has_small?(inner, book)
  defp converts?({:data, "Atom"}, _book), do: false
  defp converts?({:data, name}, book), do: data_has_small?(name, [], book, MapSet.new())
  defp converts?({:data, name, args}, book), do: data_has_small?(name, args, book, MapSet.new())
  defp converts?(_lay, _book), do: false

  defp converts_mode?(lay, :full, book), do: converts?(lay, book)
  defp converts_mode?(lay, :small, book), do: has_small?(lay, book)

  defp has_small?(lay, book), do: has_small?(lay, book, MapSet.new())
  defp has_small?(:u8, _book, _seen), do: true
  defp has_small?(:u32, _book, _seen), do: true
  defp has_small?({:opt, inner}, book, seen), do: has_small?(inner, book, seen)

  defp has_small?({:pair, a, b}, book, seen),
    do: has_small?(a, book, seen) or has_small?(b, book, seen)

  defp has_small?({:fn, a, b}, book, seen),
    do: has_small?(a, book, seen) or has_small?(b, book, seen)

  defp has_small?({:stream, inner}, book, seen), do: has_small?(inner, book, seen)
  defp has_small?({:data, "Atom"}, _book, _seen), do: false
  defp has_small?({:data, name}, book, seen), do: data_has_small?(name, [], book, seen)
  defp has_small?({:data, name, args}, book, seen), do: data_has_small?(name, args, book, seen)
  defp has_small?(_lay, _book, _seen), do: false

  defp data_has_small?(name, args, book, seen) do
    case data_decl(book, name) do
      nil ->
        false

      d ->
        key_args = data_key_args(d, args, book)
        key = {name, key_args}

        if MapSet.member?(seen, key) do
          false
        else
          subst = data_param_subst(d, key_args)
          seen2 = MapSet.put(seen, key)

          Enum.any?(d.ctors, fn c ->
            c.type
            |> ctor_field_lays(book, subst)
            |> Enum.any?(&has_small?(&1, book, seen2))
          end)
        end
    end
  end

  defp data_key_args(d, args, book) do
    d
    |> Map.get(:params, [])
    |> Enum.with_index()
    |> Enum.map(fn
      {{_q, _name, :typ}, i} -> args |> Enum.at(i, :opaque) |> norm_key_lay(book)
      _ -> :opaque
    end)
  end

  defp norm_key_lay({:opt, a}, book), do: {:opt, norm_key_lay(a, book)}

  defp norm_key_lay({:pair, a, b}, book),
    do: {:pair, norm_key_lay(a, book), norm_key_lay(b, book)}

  defp norm_key_lay({:fn, a, b}, book), do: {:fn, norm_key_lay(a, book), norm_key_lay(b, book)}
  defp norm_key_lay({:stream, a}, book), do: {:stream, norm_key_lay(a, book)}

  defp norm_key_lay({:data, name, args}, book) do
    case data_decl(book, name) do
      nil -> {:data, name, args}
      d -> {:data, name, data_key_args(d, args, book)}
    end
  end

  defp norm_key_lay(lay, _book), do: lay

  defp data_param_subst(d, key_args) do
    d
    |> Map.get(:params, [])
    |> Enum.zip(key_args)
    |> Enum.reduce(%{}, fn
      {{_q, name, :typ}, lay}, acc when is_binary(name) -> Map.put(acc, name, lay)
      _, acc -> acc
    end)
  end

  defp ctor_field_lays(ty, book, subst), do: ctor_field_lays(ty, book, subst, [])
  defp ctor_field_lays({:ann, t, _}, book, subst, acc), do: ctor_field_lays(t, book, subst, acc)

  defp ctor_field_lays({:pi, q, a, x, b}, book, subst, acc) do
    next_subst = shadow_field_subst(subst, x)

    if IR.erased_qty?(q) do
      ctor_field_lays(b, book, next_subst, acc)
    else
      lay = field_lay(book, a, subst)
      ctor_field_lays(b, book, next_subst, acc ++ [lay])
    end
  end

  defp ctor_field_lays(_ty, _book, _subst, acc), do: acc

  defp ctor_lays_for(book, {:data, name}, cname) when is_binary(name) do
    case data_decl(book, name) do
      %{params: [], ctors: ctors} ->
        case Enum.find(ctors, &(&1.name == cname)) do
          nil -> []
          c -> ctor_field_lays(c.type, book, %{})
        end

      _ ->
        []
    end
  end

  defp ctor_lays_for(book, {:data, name, args}, cname) when is_binary(name) and is_list(args) do
    case data_decl(book, name) do
      nil ->
        []

      d ->
        subst = data_param_subst(d, data_key_args(d, args, book))

        case Enum.find(d.ctors, &(&1.name == cname)) do
          nil -> []
          c -> ctor_field_lays(c.type, book, subst)
        end
    end
  end

  defp ctor_lays_for(_book, _kind, _cname), do: []

  defp field_lay(book, ty, subst) do
    case spine(ty, []) do
      {head, []} -> field_form(book, head, subst)
      {head, args} -> field_applied(book, head, args, subst)
    end
  end

  defp field_applied(book, {:ann, e, _}, args, subst), do: field_applied(book, e, args, subst)

  defp field_applied(book, {:rwt, _, _, _, t}, args, subst),
    do: field_applied(book, t, args, subst)

  defp field_applied(book, {:rwt, _, _, t}, args, subst),
    do: field_applied(book, t, args, subst)

  defp field_applied(book, {:var, name}, args, subst),
    do: field_var(book, :var, name, args, subst)

  defp field_applied(book, {:def, name}, args, subst),
    do: field_var(book, :def, name, args, subst)

  # A redex is an application whose head is a lambda. Reduce it, then
  # classify. `(λ B → Id B) A` at `U8` is `U8`.
  defp field_applied(book, head, args, subst),
    do: reduce_field(book, apply_head(head, args), subst)

  defp field_form(_book, :nat, _subst), do: :nat
  defp field_form(_book, :unit, _subst), do: :unit
  defp field_form(_book, :i64, _subst), do: :i64
  defp field_form(_book, :atom, _subst), do: {:data, "Atom"}
  defp field_form(_book, :string, _subst), do: :string
  defp field_form(_book, :bytes, _subst), do: :slice
  defp field_form(_book, :slice, _subst), do: :slice
  defp field_form(_book, {:word, {:ty, k}, []}, _subst) when k in [:u8, :u32, :u64], do: k
  defp field_form(_book, {:word, :bool, []}, _subst), do: :wbool
  defp field_form(_book, {:word, {:optk, k}, []}, _subst), do: {:opt, rough_word(k)}
  defp field_form(book, {:word, :opt, [a]}, subst), do: {:opt, field_lay(book, a, subst)}
  defp field_form(book, {:var, name}, subst), do: field_var(book, :var, name, [], subst)
  defp field_form(book, {:def, name}, subst), do: field_var(book, :def, name, [], subst)
  defp field_form(book, {:ann, e, _}, subst), do: field_lay(book, e, subst)
  defp field_form(book, {:rwt, _, _, _, t}, subst), do: field_lay(book, t, subst)
  defp field_form(book, {:rwt, _, _, t}, subst), do: field_lay(book, t, subst)

  defp field_form(book, {:prod, a, b}, subst) do
    {:pair, field_lay(book, a, subst), field_lay(book, b, subst)}
  end

  defp field_form(book, {:pi, q, a, x, b}, subst) do
    next_subst = shadow_field_subst(subst, x)

    if IR.erased_qty?(q) do
      field_lay(book, b, next_subst)
    else
      {:fn, field_lay(book, a, subst), field_lay(book, b, next_subst)}
    end
  end

  defp field_form(book, {:stream, a}, subst), do: {:stream, field_lay(book, a, subst)}

  defp field_form(book, ty, subst) do
    cond do
      reducible_form?(ty) ->
        reduce_field(book, ty, subst)

      match?({:ok, _}, stream_nu_elem(ty)) ->
        {:ok, a} = stream_nu_elem(ty)
        {:stream, field_lay(book, a, nu_field_subst(ty, subst))}

      true ->
        :opaque
    end
  end

  defp reducible_form?({:letp, _, _}), do: true
  defp reducible_form?({:letp, _, _, _, _}), do: true
  defp reducible_form?({:mnat, _, _, _, _}), do: true
  defp reducible_form?({:mnat, _, _, _, _, _, _}), do: true
  defp reducible_form?({:munit, _, _, _}), do: true
  defp reducible_form?({:munit, _, _, _, _}), do: true
  defp reducible_form?({:memp, _, _}), do: true
  defp reducible_form?({:memp, _, _, _}), do: true
  defp reducible_form?({tag, _, _, _}) when tag in [:mdata, :mwbool, :mopt, :matom], do: true
  defp reducible_form?({tag, _, _, _, _}) when tag in [:mdata, :mwbool, :mopt, :matom], do: true
  defp reducible_form?({:papp, _, _}), do: true
  defp reducible_form?({:coe, _, _, _, _, _}), do: true
  defp reducible_form?({:hcom, _, _, _, _, _, _, _, _, _, _, _}), do: true
  defp reducible_form?({:trec, _, _, _, _, _}), do: true
  defp reducible_form?({:qind, _, _, _, _, _, _, _}), do: true
  defp reducible_form?(_), do: false

  # A named binder shadows both data parameters and global declarations of the
  # same spelling. Binding it to `:opaque` prevents `field_var` and `subst_field`
  # from falling through to a global `data` or `def`. The de Bruijn 2-tuple `ν`
  # has no such name: its element is already weakened.
  defp shadow_field_subst(subst, x) when is_binary(x) and x != "_",
    do: Map.put(subst, x, :opaque)

  defp shadow_field_subst(subst, _x), do: subst

  defp nu_field_subst({:nu, x, _body}, subst), do: shadow_field_subst(subst, x)
  defp nu_field_subst(_ty, subst), do: subst

  # A named var in `subst` is the data parameter. A `{:def, name}` is
  # still here after that parameter was substituted, so it is the global
  # spec of the same spelling. Unfold the global. A name that reduction
  # leaves neutral still uses `subst` (`stuck_param/2`).
  defp field_var(_book, :var, i, _args, _subst) when is_integer(i), do: :opaque

  defp field_var(book, :var, name, [], subst) do
    case Map.fetch(subst, name) do
      {:ok, lay} -> lay
      :error -> field_global(book, :var, name, [], subst)
    end
  end

  defp field_var(book, :var, name, args, subst) do
    case Map.fetch(subst, name) do
      {:ok, _lay} -> reduce_field(book, apply_head({:var, name}, args), subst)
      :error -> field_global(book, :var, name, args, subst)
    end
  end

  defp field_var(book, :def, name, args, subst),
    do: field_global(book, :def, name, args, subst)

  defp field_global(book, kind, name, args, subst) do
    case data_decl(book, name) do
      nil ->
        reduce_field(book, apply_head({kind, name}, args), subst)

      _d ->
        if args == [] do
          {:data, name}
        else
          {:data, name, Enum.map(args, &field_lay(book, &1, subst))}
        end
    end
  end

  # Substitute data parameters, reduce spec aliases and beta redexes,
  # then classify. `Id A` at `Box U8` is `U8`. A parameter that reduction
  # leaves in place is the layout from `subst`. A `{:def, name}` left
  # after substitution is the global spec of that spelling. A term that
  # does not reduce stays opaque, which keeps the bigint path.
  #
  # Substitution runs on the named term only. The weak-head result is de
  # Bruijn, and `to_db` would read a bound index as a definition name.
  defp reduce_field(book, ty, subst) do
    case field_depth_enter() do
      :overflow ->
        :opaque

      :ok ->
        try do
          ty = strip_ty(ty)
          substituted = if db_term?(ty), do: ty, else: subst_field(ty, subst)
          reduced = strip_ty(boundary_whnf(substituted, book))

          if canon_ty(reduced) == canon_ty(substituted) do
            lay = small_layout(substituted, book, MapSet.new())
            if has_small?(lay, book), do: lay, else: stuck_param(reduced, subst)
          else
            # `field_lay` names a parameter inside a shape it knows, including
            # the 2-tuple `ν` of `Stream`. A head it calls opaque is a shape
            # `small_layout` may still read, and that layout keeps the
            # `U8` or `U32` boundary.
            reveal_reduced(field_lay(book, reduced, subst), reduced, book)
          end
        after
          field_depth_leave()
        end
    end
  end

  defp reveal_reduced(:opaque, ty, book), do: small_when_word(book, ty)
  defp reveal_reduced(lay, _ty, _book), do: lay

  defp stuck_param(ty, subst) do
    case spine(strip_ty(ty), []) do
      {{kind, name}, []} when kind in [:var, :def] and is_binary(name) ->
        Map.get(subst, name, :opaque)

      _ ->
        :opaque
    end
  end

  defp field_depth_enter do
    depth = Process.get(@field_depth_key, 0)

    if depth > 200 do
      :overflow
    else
      Process.put(@field_depth_key, depth + 1)
      :ok
    end
  end

  defp field_depth_leave do
    Process.put(@field_depth_key, max(Process.get(@field_depth_key, 1) - 1, 0))
  end

  defp subst_field(ty, subst) when map_size(subst) == 0, do: ty

  defp subst_field(ty, subst) do
    term_map = Map.new(subst, fn {name, lay} -> {name, lay_term(lay)} end)
    Muro.Ast.subst_named(ty, term_map)
  end

  # Rebuild a type term from a layout so reduction sees the instantiated
  # parameter. `:opaque` has no type. A stuck name keeps that component
  # off the `U8` and `U32` path.
  defp lay_term(:u8), do: {:word, {:ty, :u8}, []}
  defp lay_term(:u32), do: {:word, {:ty, :u32}, []}
  defp lay_term(:u64), do: {:word, {:ty, :u64}, []}
  defp lay_term(:i64), do: :i64
  defp lay_term(:nat), do: :nat
  defp lay_term(:unit), do: :unit
  defp lay_term(:string), do: :string
  defp lay_term(:bytes), do: :bytes
  defp lay_term(:slice), do: :slice
  defp lay_term(:wbool), do: {:word, :bool, []}
  defp lay_term({:data, "Atom"}), do: :atom
  defp lay_term({:opt, k}) when k in [:u8, :u32, :u64, :i64], do: {:word, {:optk, k}, []}
  defp lay_term({:opt, a}), do: {:word, :opt, [lay_term(a)]}
  defp lay_term({:pair, a, b}), do: {:prod, lay_term(a), lay_term(b)}
  defp lay_term({:fn, a, b}), do: {:pi, :many, lay_term(a), nil, lay_term(b)}
  defp lay_term({:stream, a}), do: {:stream, lay_term(a)}
  defp lay_term({:data, name}) when is_binary(name), do: {:var, name}

  defp lay_term({:data, name, args}) when is_binary(name) and is_list(args) do
    apply_head({:var, name}, Enum.map(args, &lay_term/1))
  end

  defp lay_term({:tyvar, name}) when is_binary(name), do: {:var, name}
  defp lay_term(:opaque), do: {:var, @stuck_ty}
  defp lay_term(_lay), do: {:var, @stuck_ty}

  defp canon_ty({:var, n}), do: {:nm, n}
  defp canon_ty({:def, n}), do: {:nm, n}

  defp canon_ty(t) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&canon_ty/1) |> List.to_tuple()
  end

  defp canon_ty(t) when is_list(t), do: Enum.map(t, &canon_ty/1)
  defp canon_ty(t), do: t

  defp build_conv_helpers(funs, book, used) do
    acc0 = {%{}, [], used, 0, 0}

    {conv_map, order, used, _in_i, _out_i} =
      Enum.reduce(funs, acc0, fn fun, acc ->
        if fun.export == true do
          {lays, ret} = boundary_parts(fun, book)

          acc =
            Enum.reduce(lays, acc, fn lay, acc ->
              collect_conv(:in, lay, book, acc)
            end)

          collect_conv(:out, ret, book, acc)
        else
          acc
        end
      end)

    src =
      order
      |> Enum.reverse()
      |> Enum.map_join("\n", fn {{dir, {name, key_args}}, fname} ->
        render_conv_helper(dir, name, key_args, fname, conv_map, book)
      end)

    {conv_map, src, used}
  end

  defp collect_conv(dir, {:opt, a}, book, acc), do: collect_conv(dir, a, book, acc)

  defp collect_conv(dir, {:pair, a, b}, book, acc) do
    acc = collect_conv(dir, a, book, acc)
    collect_conv(dir, b, book, acc)
  end

  defp collect_conv(dir, {:fn, a, b}, book, acc) do
    opp = if dir == :in, do: :out, else: :in
    acc = collect_conv(opp, a, book, acc)
    collect_conv(dir, b, book, acc)
  end

  defp collect_conv(dir, {:stream, a}, book, acc), do: collect_conv(dir, a, book, acc)
  defp collect_conv(_dir, {:data, "Atom"}, _book, acc), do: acc
  defp collect_conv(dir, {:data, name}, book, acc), do: collect_data(dir, name, [], book, acc)

  defp collect_conv(dir, {:data, name, args}, book, acc),
    do: collect_data(dir, name, args, book, acc)

  defp collect_conv(_dir, _lay, _book, acc), do: acc

  defp collect_data(dir, name, args, book, {conv_map, order, used, in_i, out_i} = acc) do
    case data_decl(book, name) do
      nil ->
        acc

      d ->
        if data_has_small?(name, args, book, MapSet.new()) do
          key_args = data_key_args(d, args, book)
          key = {dir, {name, key_args}}

          if Map.has_key?(conv_map, key) do
            acc
          else
            {fname, used, in_i, out_i} =
              if dir == :in do
                {rn, used} = Name.claim(Name.gen("in", in_i), used)
                {rn, used, in_i + 1, out_i}
              else
                {rn, used} = Name.claim(Name.gen("out", out_i), used)
                {rn, used, in_i, out_i + 1}
              end

            conv_map = Map.put(conv_map, key, fname)
            order = [{key, fname} | order]
            subst = data_param_subst(d, key_args)

            Enum.reduce(d.ctors, {conv_map, order, used, in_i, out_i}, fn c, acc ->
              c.type
              |> ctor_field_lays(book, subst)
              |> Enum.reduce(acc, fn flay, acc -> collect_conv(dir, flay, book, acc) end)
            end)
          end
        else
          acc
        end
    end
  end

  defp render_conv_helper(dir, name, key_args, fname, conv_map, book) do
    d = data_decl(book, name)
    subst = data_param_subst(d, key_args)

    cases =
      Enum.flat_map(d.ctors, fn c ->
        flays = ctor_field_lays(c.type, book, subst)

        if Enum.any?(flays, &has_small?(&1, book)) do
          fields =
            flays
            |> Enum.with_index()
            |> Enum.map_join(", ", fn {flay, i} ->
              conv_expr("v.fields[#{i}]", flay, dir, :small, conv_map, book, 0)
            end)

          [
            "  case #{js_str(c.name)}: return { tag: #{js_str(c.name)}, fields: [#{fields}] };"
          ]
        else
          []
        end
      end)

    lines =
      [
        "if (!v || typeof v !== \"object\") return v;",
        "switch (v.tag) {"
      ] ++
        cases ++
        [
          "  default: return v;",
          "}"
        ]

    block("function #{fname}(v)", lines)
  end

  defp emit_all(funs, st) do
    Enum.reduce_while(funs, {:ok, []}, fn fun, {:ok, acc} ->
      case emit_fun(fun, st) do
        {:ok, rec} -> {:cont, {:ok, acc ++ [rec]}}
        {:error, reason} -> {:halt, {:error, refusal(reason, Map.get(fun, :name))}}
      end
    end)
  end

  defp emit_fun(fun, st) do
    info = Map.fetch!(st.targets, fun.name)
    base = %{st | scope: st.file_scope, vars: %{}, var_lays: %{}, k: 0, self: nil, params: []}

    case js_nat_op(fun, st) do
      nil -> emit_fun_shape(fun, base, info)
      op -> emit_nat_fun(fun, base, info, op)
    end
  end

  defp emit_fun_shape(%{body: {:gfold2, plan}} = fun, base, info) do
    emit_gfold2_js(fun, plan, base, info)
  end

  defp emit_fun_shape(fun, base, info) do
    cond do
      info.recursive -> emit_worker(fun, base, info)
      info.boundary -> emit_boundary(fun, base, info)
      true -> emit_plain(fun, base)
    end
  end

  defp js_nat_op(fun, st) do
    if generated_fun?(fun) do
      nil
    else
      case NatPrim.op_of(fun.name, st.book) do
        {:ok, op} -> op
        :error -> nil
      end
    end
  end

  # Library Nat arithmetic is one bigint operation. The trampoline stays
  # for every other recursive run. A zero divisor is 0, which is what
  # `quot` and `rem` return.
  defp emit_nat_fun(fun, st, info, op) do
    {fst, name, kw, params} = open_fun(fun, st)
    names = Enum.map(params, fn {_src, rn, _lay} -> rn end)

    case js_nat_body(fst, op, names) do
      {:ok, expr} ->
        head = "#{kw} #{name}(#{arg_names(params)})"
        {:ok, compiled(fun, name, kw, params, head, block(head, ["return #{expr};"]))}

      :error ->
        emit_fun_shape(fun, st, info)
    end
  end

  defp js_nat_body(_st, :pred, [x]), do: {:ok, "(#{x} === 0n ? 0n : #{x} - 1n)"}
  defp js_nat_body(_st, :plus, [x, y]), do: {:ok, "(#{x} + #{y})"}
  defp js_nat_body(_st, :times, [x, y]), do: {:ok, "(#{x} * #{y})"}
  defp js_nat_body(_st, :max, [x, y]), do: {:ok, "(#{x} > #{y} ? #{x} : #{y})"}
  defp js_nat_body(_st, :min, [x, y]), do: {:ok, "(#{x} < #{y} ? #{x} : #{y})"}
  defp js_nat_body(_st, :minus, [x, y]), do: {:ok, "(#{x} > #{y} ? #{x} - #{y} : 0n)"}
  defp js_nat_body(_st, :quot, [x, y]), do: {:ok, "(#{y} === 0n ? 0n : #{x} / #{y})"}
  defp js_nat_body(_st, :rem, [x, y]), do: {:ok, "(#{y} === 0n ? 0n : #{x} % #{y})"}

  defp js_nat_body(st, :compare, [x, y]) do
    d = st.h.data

    {:ok, "(#{x} < #{y} ? #{d}(\"lt\") : #{x} === #{y} ? #{d}(\"eq\") : #{d}(\"gt\"))"}
  end

  defp js_nat_body(_st, _op, _names), do: :error

  defp emit_plain(fun, st) do
    {fst, name, kw, params} = open_fun(fun, st)
    fst = Map.put(fst, :f32_def, fun.name)

    with {:ok, body} <- emit_tm(fun.body, fst) do
      head = "#{kw} #{name}(#{arg_names(params)})"
      {:ok, compiled(fun, name, kw, params, head, block(head, ["return (#{body});"]))}
    end
  end

  defp emit_boundary(fun, st, info) do
    {fst, name, _kw, params} = open_fun(fun, st)
    fst = Map.put(fst, :f32_def, fun.name)

    with {:ok, body} <- emit_tm(fun.body, fst) do
      residue = block("function #{info.call}(#{arg_names(params)})", ["return (#{body});"])
      wrapper = wrapper_block(name, params, fun, info, fst)
      head = "export function #{name}(#{arg_names(params)})"
      {:ok, compiled(fun, name, "export function", params, head, residue <> "\n" <> wrapper)}
    end
  end

  defp emit_worker(fun, st, info) do
    {fst, name, kw, params} = open_fun(fun, st)
    fst = %{fst | self: fun.name, params: params} |> Map.put(:f32_def, fun.name)

    with {:ok, lines, _fst} <- cps(fun.body, fst, true) do
      args = arg_names(params)
      worker_args = call_args(Enum.map(params, fn {_src, rn, _lay} -> rn end), fst.h.stack)

      worker =
        block(
          "function #{info.worker}(#{worker_args})",
          ["while (true) {"] ++ indent(lines) ++ ["}"]
        )

      bounce_body = [
        "return #{fst.h.bounce}((#{fst.h.stack}) => #{info.worker}(#{pass_args(params, fst.h.stack)}));"
      ]

      bounce =
        if info.boundary do
          block("function #{info.call}(#{args})", bounce_body) <>
            "\n" <> wrapper_block(name, params, fun, info, fst)
        else
          block("#{kw} #{name}(#{args})", bounce_body)
        end

      head =
        if fun.export, do: "export function #{name}(#{args})", else: "function #{name}(#{args})"

      kw_out = if fun.export, do: "export function", else: "function"
      {:ok, compiled(fun, name, kw_out, params, head, worker <> "\n" <> bounce)}
    end
  end

  defp wrapper_block(host, params, fun, info, st) do
    {lays, ret} = boundary_parts(fun, st.book)

    lays =
      if length(lays) == length(params) do
        lays
      else
        Enum.map(params, fn {_src, _rn, lay} -> lay end)
      end

    ins =
      params
      |> Enum.zip(lays)
      |> Enum.map_join(", ", fn {{_src, rn, _lay}, lay} -> in_expr(rn, lay, st) end)

    retn = st.h.ret

    block("export function #{host}(#{arg_names(params)})", [
      "const #{retn} = #{info.call}(#{ins});",
      "return #{out_expr(retn, ret, st)};"
    ])
  end

  defp compiled(fun, name, kw, params, head, text) do
    %{fun: fun, name: name, kw: kw, params: params, head: head, text: text}
  end

  defp block(head, lines) do
    inner =
      Enum.map_join(lines, "\n", fn
        "" -> ""
        line -> "  " <> line
      end)

    head <> " {\n" <> inner <> "\n}"
  end

  defp indent(lines) do
    Enum.map(lines, fn
      "" -> ""
      line -> "  " <> line
    end)
  end

  defp arg_names(params), do: Enum.map_join(params, ", ", fn {_src, rn, _lay} -> rn end)

  defp pass_args(params, stack) do
    call_args(Enum.map(params, fn {_src, rn, _lay} -> rn end), stack)
  end

  defp call_args([], stack), do: stack
  defp call_args(es, stack), do: Enum.join(es, ", ") <> ", " <> stack

  defp cps(tm, st, tail?) do
    if contains_rec?(tm, st.rec) do
      cps_rec(tm, st, tail?)
    else
      with {:ok, expr} <- emit_tm(tm, st), do: {:ok, ["return (#{expr});"], st}
    end
  end

  defp cps_rec({:let, name, lay, g, val, body}, st, tail?) do
    if contains_rec?(val, st.rec) do
      cps_suspend(val, fn hole -> {:let, name, lay, g, hole, body} end, st)
    else
      cps_let_pure(name, lay, val, body, st, tail?)
    end
  end

  defp cps_rec({:letp, a, b, e, body}, st, tail?) do
    if contains_rec?(e, st.rec) do
      cps_suspend(e, fn hole -> {:letp, a, b, hole, body} end, st)
    else
      cps_letp_pure(a, b, e, body, st, tail?)
    end
  end

  defp cps_rec({:match, scrut, kind, arms}, st, tail?) do
    if contains_rec?(scrut, st.rec) do
      cps_suspend(scrut, fn hole -> {:match, hole, kind, arms} end, st)
    else
      cps_match(scrut, kind, arms, st, tail?)
    end
  end

  defp cps_rec({:call, name, args}, st, tail?) do
    if Enum.any?(args, &contains_rec?(&1, st.rec)) do
      cps_suspend({:call, name, args}, fn hole -> hole end, st)
    else
      cps_call(name, args, st, tail?)
    end
  end

  defp cps_rec(tm, st, _tail?), do: cps_suspend(tm, fn hole -> hole end, st)

  # An erased constructor field, marked `:erased`. The payload is ignored.
  defp cps_let_pure(name, :erased, _val, body, st, tail?) do
    {rn, scope} = bind_source(spell(name), st.scope)

    st2 = %{
      st
      | scope: scope,
        vars: Map.put(st.vars, name, rn),
        var_lays: Map.delete(st.var_lays, name)
    }

    with {:ok, lines, st3} <- cps(body, st2, tail?) do
      {:ok, ["const #{rn} = (undefined);" | lines], st3}
    end
  end

  defp cps_let_pure(name, lay, val, body, st, tail?) do
    with {:ok, ve} <- emit_tm(val, st) do
      {rn, scope} = bind_source(spell(name), st.scope)

      st2 = %{
        st
        | scope: scope,
          vars: Map.put(st.vars, name, rn),
          var_lays: Map.put(st.var_lays, name, lay)
      }

      with {:ok, lines, st3} <- cps(body, st2, tail?) do
        {:ok, ["const #{rn} = (#{ve});" | lines], st3}
      end
    end
  end

  defp cps_letp_pure(a, b, e, body, st, tail?) do
    with {:ok, ee} <- emit_tm(e, st) do
      {ra, scope} = bind_source(spell(a), st.scope)
      {rb, scope} = bind_source(spell(b), scope)
      {pn, st1} = fresh_name(%{st | scope: scope})
      vars = st.vars |> Map.put(a, ra) |> Map.put(b, rb)
      var_lays = st.var_lays |> Map.delete(a) |> Map.delete(b)
      st2 = %{st1 | vars: vars, var_lays: var_lays}

      with {:ok, lines, st3} <- cps(body, st2, tail?) do
        {:ok,
         [
           "const #{pn} = (#{ee});",
           "const #{ra} = #{pn}[0];",
           "const #{rb} = #{pn}[1];"
           | lines
         ], st3}
      end
    end
  end

  defp cps_match(scrut, :nat, arms, st, tail?) do
    with {:ok, se} <- emit_tm(scrut, st),
         {:arm, "zero", _, zbody} <- arm(arms, "zero"),
         {:arm, "suc", [y], sbody} <- arm(arms, "suc") do
      {scr, st1} = fresh_name(st)

      with {:ok, zlines, _} <- cps(zbody, st1, tail?),
           {:ok, slines, rn} <- cps_suc(y, sbody, st1, scr, tail?) do
        lines =
          ["const #{scr} = (#{se});", "if (#{scr} === 0n) {"] ++
            indent(zlines) ++
            ["} else {"] ++
            indent(["const #{rn} = #{st.h.pred}(#{scr});" | slines]) ++
            ["}"]

        {:ok, lines, st1}
      end
    else
      {:error, _} = err -> err
      _ -> {:error, "c:unsupported: match on Nat is not zero and suc"}
    end
  end

  defp cps_match(scrut, :wbool, arms, st, tail?) do
    with {:ok, se} <- emit_tm(scrut, st),
         {:arm, "wtrue", _, tbody} <- arm(arms, "wtrue"),
         {:arm, "wfalse", _, fbody} <- arm(arms, "wfalse") do
      {scr, st1} = fresh_name(st)

      with {:ok, tlines, _} <- cps(tbody, st1, tail?),
           {:ok, flines, _} <- cps(fbody, st1, tail?) do
        lines =
          ["const #{scr} = (#{se});", "if (#{scr}) {"] ++
            indent(tlines) ++
            ["} else {"] ++
            indent(flines) ++
            ["}"]

        {:ok, lines, st1}
      end
    else
      {:error, _} = err -> err
      _ -> {:error, "c:unsupported: match on WBool is not wtrue and wfalse"}
    end
  end

  defp cps_match(scrut, {:opt, pay}, arms, st, tail?) do
    with {:ok, se} <- emit_tm(scrut, st),
         {:arm, "wsome", [y], sbody} <- arm(arms, "wsome"),
         {:arm, "wnone", _, nbody} <- arm(arms, "wnone") do
      {scr, st1} = fresh_name(st)

      {bind, st_some} =
        if occurs_bind?(y, sbody) do
          {rn, scope} = bind_source(spell(y), st1.scope)

          {["const #{rn} = #{scr}.v;"],
           %{
             st1
             | scope: scope,
               vars: Map.put(st1.vars, y, rn),
               var_lays: Map.put(st1.var_lays, y, pay)
           }}
        else
          {[], st1}
        end

      with {:ok, slines, _} <- cps(sbody, st_some, tail?),
           {:ok, nlines, _} <- cps(nbody, st1, tail?) do
        lines =
          ["const #{scr} = (#{se});", "if (#{scr} && #{scr}.k === \"some\") {"] ++
            indent(bind ++ slines) ++
            ["} else {"] ++
            indent(nlines) ++
            ["}"]

        {:ok, lines, st1}
      end
    else
      {:error, _} = err -> err
      _ -> {:error, "c:unsupported: match on Opt is not wsome and wnone"}
    end
  end

  defp cps_match(scrut, kind, arms, st, tail?) when kind == :atom or is_tuple(kind) do
    with {:ok, se} <- emit_tm(scrut, st) do
      {scr, st1} = fresh_name(st)

      with {:ok, cases} <- cps_cases(arms, st1, kind, tail?, scr) do
        switch_on = if kind == :atom, do: scr, else: "#{scr}.tag"

        lines =
          ["const #{scr} = (#{se});", "switch (#{switch_on}) {"] ++
            cases ++
            ["  default: { return #{st.h.abort}(); }", "}"]

        {:ok, lines, st1}
      end
    end
  end

  defp cps_match(_scrut, _kind, _arms, _st, _tail?),
    do: {:error, "c:unsupported: match has no JavaScript lowering"}

  defp cps_suc(y, body, st, _scr, tail?) do
    {rn, scope} = bind_source(spell(y), st.scope)

    st2 = %{
      st
      | scope: scope,
        vars: Map.put(st.vars, y, rn),
        var_lays: Map.put(st.var_lays, y, :nat)
    }

    with {:ok, lines, _} <- cps(body, st2, tail?) do
      {:ok, lines, rn}
    end
  end

  defp cps_cases(arms, st, kind, tail?, scr) do
    Enum.reduce_while(arms, {:ok, []}, fn arm, {:ok, acc} ->
      case cps_one_case(arm, st, kind, tail?, scr) do
        {:ok, lines} -> {:cont, {:ok, acc ++ lines}}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp cps_one_case({:arm, cname, binders, body}, st, kind, tail?, scr) do
    {names, st2} =
      if kind == :atom,
        do: {[], st},
        else: bind_fields(binders, st, ctor_lays_for(st.book, kind, cname))

    with {:ok, lines, _} <- cps(body, st2, tail?) do
      consts =
        names
        |> Enum.with_index()
        |> Enum.map(fn {rn, i} -> "const #{rn} = #{scr}.fields[#{i}];" end)

      {:ok, ["  case #{js_str(cname)}: {"] ++ indent(indent(consts ++ lines)) ++ ["  }"]}
    end
  end

  defp cps_one_case(_arm, _st, _kind, _tail?, _scr),
    do: {:error, "c:unsupported: match arm is not a constructor"}

  defp cps_call(name, args, st, tail?) do
    with {:ok, info} <- target(st, name, length(args)),
         {:ok, es} <- emit_many(args, st) do
      cond do
        tail? and name == st.self ->
          {tmps, binds, st1} = bind_temps(es, st)
          assigns = assign_params(st.params, tmps)
          {:ok, binds ++ assigns ++ ["continue;"], st1}

        info.recursive ->
          {tmps, binds, st1} = bind_temps(es, st)

          {:ok,
           binds ++ ["return #{st.h.go}(() => #{info.worker}(#{call_args(tmps, st.h.stack)}));"],
           st1}

        true ->
          {:ok, ["return #{info.call}(#{Enum.join(es, ", ")});"], st}
      end
    end
  end

  defp cps_suspend(focus, wrap, st) do
    case lift(focus, st.rec) do
      {:ok, {:call, name, args}, rebuild} ->
        with {:ok, info} <- target(st, name, length(args)),
             true <- info.recursive,
             {:ok, es} <- emit_many(args, st) do
          {hole, st1} = fresh_name(st)
          whole = wrap.(rebuild.({:js, hole}))

          with {:ok, rest, st2} <- cps(whole, st1, false) do
            lines =
              ["#{st.h.stack}.push((#{hole}) => {"] ++
                indent(rest) ++
                [
                  "});",
                  "return #{st.h.go}(() => #{info.worker}(#{call_args(es, st.h.stack)}));"
                ]

            {:ok, lines, st2}
          end
        else
          false -> {:error, "c:unsupported: suspension is not a recursive call"}
          {:error, _} = err -> err
        end

      _ ->
        {:error, "c:unsupported: suspension has no JavaScript lowering"}
    end
  end

  defp target(st, name, arity) do
    case Map.fetch(st.targets, name) do
      {:ok, %{arity: ^arity} = info} -> {:ok, info}
      {:ok, _info} -> {:error, "c:unsupported: call has the wrong number of arguments"}
      :error -> {:error, "c:unsupported: call of an unknown run"}
    end
  end

  defp bind_temps(es, st) do
    {pairs, st} =
      Enum.map_reduce(es, st, fn expr, st ->
        {rn, st} = fresh_name(st)
        {{rn, "const #{rn} = (#{expr});"}, st}
      end)

    {Enum.map(pairs, &elem(&1, 0)), Enum.map(pairs, &elem(&1, 1)), st}
  end

  defp assign_params(params, tmps) do
    params
    |> Enum.zip(tmps)
    |> Enum.map(fn {{_src, rn, _lay}, tmp} -> "#{rn} = #{tmp};" end)
  end

  defp fresh_name(st) do
    {rn, scope} = Name.bind(st.h.hole <> Integer.to_string(st.k), st.scope)
    {rn, %{st | k: st.k + 1, scope: scope}}
  end

  defp contains_rec?({:call, name, args}, rec) do
    MapSet.member?(rec, name) or Enum.any?(args, &contains_rec?(&1, rec))
  end

  defp contains_rec?({:lam, name, _, _, _}, _rec) when is_binary(name), do: false
  defp contains_rec?({:js, _}, _rec), do: false
  defp contains_rec?({:su, t}, rec), do: contains_rec?(t, rec)
  defp contains_rec?({:pair, a, b}, rec), do: contains_rec?(a, rec) or contains_rec?(b, rec)
  defp contains_rec?({:con, _, _, args}, rec), do: Enum.any?(args, &contains_rec?(&1, rec))
  defp contains_rec?({:appv, f, a}, rec), do: contains_rec?(f, rec) or contains_rec?(a, rec)

  defp contains_rec?({:let, _, _, _, val, body}, rec),
    do: contains_rec?(val, rec) or contains_rec?(body, rec)

  defp contains_rec?({:letp, _, _, e, body}, rec),
    do: contains_rec?(e, rec) or contains_rec?(body, rec)

  defp contains_rec?({:uncons, e}, rec), do: contains_rec?(e, rec)

  defp contains_rec?({:stream, seed, caps, _step}, rec) do
    contains_rec?(seed, rec) or Enum.any?(caps, fn {_name, tm} -> contains_rec?(tm, rec) end)
  end

  defp contains_rec?({:match, scrut, _, arms}, rec) do
    contains_rec?(scrut, rec) or
      Enum.any?(arms, fn {:arm, _, _, body} -> contains_rec?(body, rec) end)
  end

  defp contains_rec?({:wrd, _, _, args}, rec), do: Enum.any?(args, &contains_rec?(&1, rec))
  defp contains_rec?({:scat, a, b}, rec), do: contains_rec?(a, rec) or contains_rec?(b, rec)
  defp contains_rec?({:slen, a}, rec), do: contains_rec?(a, rec)
  defp contains_rec?({:seq, a, b}, rec), do: contains_rec?(a, rec) or contains_rec?(b, rec)
  defp contains_rec?({:bcat, a, b}, rec), do: contains_rec?(a, rec) or contains_rec?(b, rec)
  defp contains_rec?({:blen, a}, rec), do: contains_rec?(a, rec)
  defp contains_rec?({:beq, a, b}, rec), do: contains_rec?(a, rec) or contains_rec?(b, rec)

  defp contains_rec?({:bsub, s, off, len}, rec) do
    contains_rec?(s, rec) or contains_rec?(off, rec) or contains_rec?(len, rec)
  end

  defp contains_rec?({:bget, s, i}, rec), do: contains_rec?(s, rec) or contains_rec?(i, rec)
  defp contains_rec?({:btil, s, b}, rec), do: contains_rec?(s, rec) or contains_rec?(b, rec)
  defp contains_rec?({:baft, s, b}, rec), do: contains_rec?(s, rec) or contains_rec?(b, rec)
  defp contains_rec?({:sbytes, a}, rec), do: contains_rec?(a, rec)
  defp contains_rec?({:bunc, s}, rec), do: contains_rec?(s, rec)

  defp contains_rec?({:bfold, _step, caps, z, s}, rec) do
    contains_rec?(z, rec) or contains_rec?(s, rec) or
      Enum.any?(caps, fn {_name, tm} -> contains_rec?(tm, rec) end)
  end

  defp contains_rec?({:byt, _}, _rec), do: false
  defp contains_rec?(_tm, _rec), do: false

  defp lift({:call, name, args} = tm, rec) do
    case lift_list(args, rec) do
      {:ok, index, call, rebuild} ->
        {:ok, call, fn hole -> {:call, name, List.replace_at(args, index, rebuild.(hole))} end}

      :none ->
        if MapSet.member?(rec, name), do: {:ok, tm, fn hole -> hole end}, else: :none
    end
  end

  defp lift({:lam, name, _, _, _}, _rec) when is_binary(name), do: :none
  defp lift({:js, _}, _rec), do: :none
  defp lift({:su, t}, rec), do: lift_one(t, rec, fn hole -> {:su, hole} end)

  defp lift({:pair, a, b}, rec) do
    case lift(a, rec) do
      {:ok, call, rebuild} -> {:ok, call, fn hole -> {:pair, rebuild.(hole), b} end}
      :none -> lift_one(b, rec, fn hole -> {:pair, a, hole} end)
    end
  end

  defp lift({:con, data, cname, args}, rec) do
    lift_kids(args, rec, fn args -> {:con, data, cname, args} end)
  end

  defp lift({:appv, f, a}, rec) do
    case lift(f, rec) do
      {:ok, call, rebuild} -> {:ok, call, fn hole -> {:appv, rebuild.(hole), a} end}
      :none -> lift_one(a, rec, fn hole -> {:appv, f, hole} end)
    end
  end

  defp lift({:let, name, lay, g, val, body}, rec) do
    case lift(val, rec) do
      {:ok, call, rebuild} ->
        {:ok, call, fn hole -> {:let, name, lay, g, rebuild.(hole), body} end}

      :none ->
        lift_one(body, rec, fn hole -> {:let, name, lay, g, val, hole} end)
    end
  end

  defp lift({:letp, a, b, e, body}, rec) do
    case lift(e, rec) do
      {:ok, call, rebuild} -> {:ok, call, fn hole -> {:letp, a, b, rebuild.(hole), body} end}
      :none -> lift_one(body, rec, fn hole -> {:letp, a, b, e, hole} end)
    end
  end

  defp lift({:uncons, e}, rec), do: lift_one(e, rec, fn hole -> {:uncons, hole} end)

  defp lift({:stream, seed, caps, step}, rec) do
    case lift(seed, rec) do
      {:ok, call, rebuild} ->
        {:ok, call, fn hole -> {:stream, rebuild.(hole), caps, step} end}

      :none ->
        lift_caps(caps, rec, fn caps -> {:stream, seed, caps, step} end)
    end
  end

  defp lift({:match, scrut, kind, arms}, rec) do
    case lift(scrut, rec) do
      {:ok, call, rebuild} ->
        {:ok, call, fn hole -> {:match, rebuild.(hole), kind, arms} end}

      :none ->
        lift_arms(arms, rec, fn arms -> {:match, scrut, kind, arms} end)
    end
  end

  defp lift({:wrd, k, op, args}, rec) do
    lift_kids(args, rec, fn args -> {:wrd, k, op, args} end)
  end

  defp lift({:scat, a, b}, rec) do
    case lift(a, rec) do
      {:ok, call, rebuild} -> {:ok, call, fn hole -> {:scat, rebuild.(hole), b} end}
      :none -> lift_one(b, rec, fn hole -> {:scat, a, hole} end)
    end
  end

  defp lift({:slen, a}, rec), do: lift_one(a, rec, fn hole -> {:slen, hole} end)

  defp lift({:seq, a, b}, rec) do
    case lift(a, rec) do
      {:ok, call, rebuild} -> {:ok, call, fn hole -> {:seq, rebuild.(hole), b} end}
      :none -> lift_one(b, rec, fn hole -> {:seq, a, hole} end)
    end
  end

  defp lift({:bcat, a, b}, rec) do
    case lift(a, rec) do
      {:ok, call, rebuild} -> {:ok, call, fn hole -> {:bcat, rebuild.(hole), b} end}
      :none -> lift_one(b, rec, fn hole -> {:bcat, a, hole} end)
    end
  end

  defp lift({:blen, a}, rec), do: lift_one(a, rec, fn hole -> {:blen, hole} end)

  defp lift({:beq, a, b}, rec) do
    case lift(a, rec) do
      {:ok, call, rebuild} -> {:ok, call, fn hole -> {:beq, rebuild.(hole), b} end}
      :none -> lift_one(b, rec, fn hole -> {:beq, a, hole} end)
    end
  end

  defp lift({:bsub, s, off, len}, rec) do
    lift_kids([s, off, len], rec, fn [s, off, len] -> {:bsub, s, off, len} end)
  end

  defp lift({:bget, s, i}, rec) do
    case lift(s, rec) do
      {:ok, call, rebuild} -> {:ok, call, fn hole -> {:bget, rebuild.(hole), i} end}
      :none -> lift_one(i, rec, fn hole -> {:bget, s, hole} end)
    end
  end

  defp lift({:btil, s, b}, rec) do
    case lift(s, rec) do
      {:ok, call, rebuild} -> {:ok, call, fn hole -> {:btil, rebuild.(hole), b} end}
      :none -> lift_one(b, rec, fn hole -> {:btil, s, hole} end)
    end
  end

  defp lift({:baft, s, b}, rec) do
    case lift(s, rec) do
      {:ok, call, rebuild} -> {:ok, call, fn hole -> {:baft, rebuild.(hole), b} end}
      :none -> lift_one(b, rec, fn hole -> {:baft, s, hole} end)
    end
  end

  defp lift({:sbytes, a}, rec), do: lift_one(a, rec, fn hole -> {:sbytes, hole} end)
  defp lift({:bunc, s}, rec), do: lift_one(s, rec, fn hole -> {:bunc, hole} end)

  defp lift({:bfold, step, caps, z, s}, rec) do
    case lift_caps(caps, rec, fn caps -> {:bfold, step, caps, z, s} end) do
      {:ok, call, rebuild} ->
        {:ok, call, rebuild}

      :none ->
        case lift(z, rec) do
          {:ok, call, rebuild} ->
            {:ok, call, fn hole -> {:bfold, step, caps, rebuild.(hole), s} end}

          :none ->
            lift_one(s, rec, fn hole -> {:bfold, step, caps, z, hole} end)
        end
    end
  end

  defp lift({:byt, _}, _rec), do: :none
  defp lift(_tm, _rec), do: :none

  defp lift_one(tm, rec, rebuild) do
    case lift(tm, rec) do
      {:ok, call, inner} -> {:ok, call, fn hole -> rebuild.(inner.(hole)) end}
      :none -> :none
    end
  end

  defp lift_kids(items, rec, rebuild) do
    case lift_list(items, rec) do
      {:ok, index, call, inner} ->
        {:ok, call, fn hole -> rebuild.(List.replace_at(items, index, inner.(hole))) end}

      :none ->
        :none
    end
  end

  defp lift_list(items, rec), do: lift_list(items, rec, 0)
  defp lift_list([], _rec, _index), do: :none

  defp lift_list([item | rest], rec, index) do
    case lift(item, rec) do
      {:ok, call, rebuild} -> {:ok, index, call, rebuild}
      :none -> lift_list(rest, rec, index + 1)
    end
  end

  defp lift_caps(caps, rec, rebuild) do
    case lift_list(Enum.map(caps, fn {_name, tm} -> tm end), rec) do
      {:ok, index, call, inner} ->
        {:ok, call,
         fn hole ->
           rebuild.(List.update_at(caps, index, fn {name, _tm} -> {name, inner.(hole)} end))
         end}

      :none ->
        :none
    end
  end

  defp lift_arms([], _rec, _rebuild), do: :none

  defp lift_arms([{:arm, cname, binders, body} | rest], rec, rebuild) do
    case lift(body, rec) do
      {:ok, call, inner} ->
        {:ok, call,
         fn hole ->
           rebuild.([{:arm, cname, binders, inner.(hole)} | rest])
         end}

      :none ->
        case lift_arms(rest, rec, fn arms -> arms end) do
          {:ok, call, inner} ->
            {:ok, call, fn hole -> rebuild.([{:arm, cname, binders, body} | inner.(hole)]) end}

          :none ->
            :none
        end
    end
  end

  defp lift_arms([_ | rest], rec, rebuild), do: lift_arms(rest, rec, rebuild)

  defp arm(arms, name) do
    case find_arm(arms, name) do
      {:arm, _, _, _} = found -> found
      _ -> {:error, "c:unsupported: match arm is missing"}
    end
  end

  defp in_expr(js, lay, st), do: conv_expr(js, lay, :in, :full, st.convs, st.book, 0)
  defp out_expr(js, lay, st), do: conv_expr(js, lay, :out, :full, st.convs, st.book, 0)

  defp conv_expr(js, :i64, :in, :full, _convs, _book, _d), do: "BigInt.asUintN(64, #{js})"
  defp conv_expr(js, :i64, :out, :full, _convs, _book, _d), do: "BigInt.asIntN(64, #{js})"
  defp conv_expr(js, :u64, _dir, :full, _convs, _book, _d), do: "BigInt.asUintN(64, #{js})"
  # A host bigint and an in-module Number both have to mask. The input
  # and the output of one U8 or U32 are the same residue either way, so a
  # wrapper that sees the other representation still pairs with its partner.
  defp conv_expr(js, :u8, :in, _mode, _convs, _book, _d) do
    "(typeof (#{js}) === \"bigint\" ? Number(BigInt.asUintN(8, #{js})) : ((#{js}) & 255))"
  end

  defp conv_expr(js, :u8, :out, _mode, _convs, _book, _d) do
    "(typeof (#{js}) === \"bigint\" ? BigInt.asUintN(8, #{js}) : BigInt((#{js}) & 255))"
  end

  defp conv_expr(js, :u32, :in, _mode, _convs, _book, _d) do
    "(typeof (#{js}) === \"bigint\" ? Number(BigInt.asUintN(32, #{js})) : ((#{js}) >>> 0))"
  end

  defp conv_expr(js, :u32, :out, _mode, _convs, _book, _d) do
    "(typeof (#{js}) === \"bigint\" ? BigInt.asUintN(32, #{js}) : BigInt((#{js}) >>> 0))"
  end

  defp conv_expr(js, {:opt, inner}, dir, mode, convs, book, d) do
    if converts_mode?(inner, mode, book) do
      "((#{js}) && (#{js}).k === \"some\" ? { k: \"some\", v: #{conv_expr("(#{js}).v", inner, dir, mode, convs, book, d)} } : (#{js}))"
    else
      js
    end
  end

  defp conv_expr(js, {:pair, a, b}, dir, mode, convs, book, d) do
    if converts_mode?(a, mode, book) or converts_mode?(b, mode, book) do
      "[#{conv_expr("(#{js})[0]", a, dir, mode, convs, book, d)}, #{conv_expr("(#{js})[1]", b, dir, mode, convs, book, d)}]"
    else
      js
    end
  end

  defp conv_expr(js, {:fn, a, b}, dir, _mode, convs, book, d) do
    if has_small?(a, book) or has_small?(b, book) do
      opp = if dir == :in, do: :out, else: :in
      arg = "muro__fa#{d}"
      in_a = conv_expr(arg, a, opp, :small, convs, book, d + 1)

      if has_small?(b, book) do
        res = "muro__fr#{d}"
        out_b = conv_expr(res, b, dir, :small, convs, book, d + 1)
        "((#{arg}) => { const #{res} = (#{js})(#{in_a}); return #{out_b}; })"
      else
        "((#{arg}) => (#{js})(#{in_a}))"
      end
    else
      js
    end
  end

  defp conv_expr(js, {:stream, inner}, dir, _mode, convs, book, d) do
    if has_small?(inner, book) do
      s = "muro__fs#{d}"
      p = "muro__fp#{d}"
      head = conv_expr("#{p}[0]", inner, dir, :small, convs, book, d + 1)

      "((#{s}) => ({ seed: #{s}.seed, env: #{s}.env, step: (env, seed) => { const #{p} = #{s}.step(env, seed); return [#{head}, #{p}[1]]; } }))(#{js})"
    else
      js
    end
  end

  defp conv_expr(js, {:data, name}, dir, _mode, convs, book, _d) when name != "Atom" do
    conv_data_expr(js, name, [], dir, convs, book)
  end

  defp conv_expr(js, {:data, name, args}, dir, _mode, convs, book, _d) do
    conv_data_expr(js, name, args, dir, convs, book)
  end

  defp conv_expr(js, _lay, _dir, _mode, _convs, _book, _d), do: js

  defp conv_data_expr(js, name, args, dir, convs, book) do
    case data_decl(book, name) do
      nil ->
        js

      d ->
        key = {dir, {name, data_key_args(d, args, book)}}

        case Map.fetch(convs, key) do
          {:ok, fname} -> "#{fname}(#{js})"
          :error -> js
        end
    end
  end

  defp open_fun(fun, st) do
    {params, scope} =
      Enum.map_reduce(fun.params, st.scope, fn {src, lay, _g}, scope ->
        {rn, scope} = bind_source(spell(src), scope)
        {{src, rn, lay}, scope}
      end)

    vars = Map.new(params, fn {src, rn, _lay} -> {src, rn} end)
    var_lays = Map.new(params, fn {src, _rn, lay} -> {src, lay} end)

    name =
      if generated_fun?(fun),
        do: Map.fetch!(st.steps, fun.name),
        else: Map.fetch!(st.names, fun.name)

    kw =
      cond do
        generated_fun?(fun) -> "function"
        fun.export -> "export function"
        true -> "function"
      end

    {%{st | scope: scope, vars: vars, var_lays: var_lays}, name, kw, params}
  end

  defp emit_tm({:var, name}, st) do
    case Map.fetch(st.vars, name) do
      {:ok, rn} -> {:ok, rn}
      :error -> {:error, "c:unsupported: unbound variable"}
    end
  end

  defp emit_tm(:ze, _st), do: {:ok, "0n"}
  defp emit_tm(:tt, _st), do: {:ok, "null"}
  defp emit_tm(:abort, st), do: {:ok, st.h.abort <> "()"}

  # Nat is a BigInt. A closed numeral is that literal, so a large
  # value does not build a call stack of muro__suc. A suc that is not a
  # closed numeral is still muro__suc.
  defp emit_tm({:nat, n}, _st) when is_integer(n) and n >= 0 do
    {:ok, "#{n}n"}
  end

  defp emit_tm({:su, t}, st) do
    with {:ok, e} <- emit_tm(t, st), do: {:ok, "#{st.h.suc}(#{e})"}
  end

  defp emit_tm({:pair, a, b}, st) do
    with {:ok, ea} <- emit_tm(a, st),
         {:ok, eb} <- emit_tm(b, st),
         do: {:ok, "[#{ea}, #{eb}]"}
  end

  defp emit_tm({:js, rn}, _st) when is_binary(rn), do: {:ok, rn}

  defp emit_tm({:call, name, args}, st) do
    with {:ok, info} <- target(st, name, length(args)),
         {:ok, es} <- emit_many(args, st) do
      {:ok, "#{info.call}(#{Enum.join(es, ", ")})"}
    end
  end

  defp emit_tm({:con, "Atom", name, []}, _st), do: {:ok, js_str(name)}

  defp emit_tm({:str, bin}, _st) when is_binary(bin), do: {:ok, "{ string: #{js_str(bin)} }"}

  defp emit_tm({:scat, a, b}, st) do
    with {:ok, ea} <- emit_tm(a, st),
         {:ok, eb} <- emit_tm(b, st),
         do: {:ok, "#{st.h.scat}(#{ea}, #{eb})"}
  end

  defp emit_tm({:slen, a}, st) do
    with {:ok, e} <- emit_tm(a, st), do: {:ok, "#{st.h.slen}(#{e})"}
  end

  defp emit_tm({:seq, a, b}, st) do
    with {:ok, ea} <- emit_tm(a, st),
         {:ok, eb} <- emit_tm(b, st),
         do: {:ok, "#{st.h.seq}(#{ea}, #{eb})"}
  end

  defp emit_tm({:con, _data, cname, args}, st) do
    with {:ok, es} <- emit_many(args, st) do
      {:ok, "#{st.h.data}(#{js_str(cname)}#{arg_tail(es)})"}
    end
  end

  # A definition is uncurried (`plus(n, m)`) and a function value is
  # curried (`f(n)(m)`). `(x) => f(x)` is `f` when `f` is already one
  # function of one argument and `x` does not occur in `f`: a unary
  # export or internal, or a function value in scope. `(m) => plus(n, m)`
  # stays an arrow. It closes over `n`, and `plus` takes both arguments
  # at once. `(n) => (m) => f(n)(m)` stays too: applying it once must not
  # run `f`.
  defp emit_tm({:lam, name, lay, _g, body}, st) do
    case contract_lam(name, body) do
      {:funref, fname} ->
        with {:ok, info} <- target(st, fname, 1), do: {:ok, info.call}

      {:var, _} = var ->
        emit_tm(var, st)

      {:lam, ename, elay, _, ebody} ->
        emit_arrow(ename, elay, ebody, st)

      :keep ->
        emit_arrow(name, lay, body, st)
    end
  end

  defp emit_tm({:appv, f, a}, st) do
    with {:ok, fe} <- emit_tm(f, st),
         {:ok, ae} <- emit_tm(a, st) do
      {:ok, "#{callee(fe)}(#{ae})"}
    end
  end

  # An erased constructor field, marked `:erased`. The payload is ignored.
  # A Nat zero under a spec alias keeps that argument's layout.
  defp emit_tm({:let, name, :erased, _g, _val, body}, st) do
    {rn, scope} = bind_source(spell(name), st.scope)

    st2 = %{
      st
      | scope: scope,
        vars: Map.put(st.vars, name, rn),
        var_lays: Map.delete(st.var_lays, name)
    }

    with {:ok, be} <- emit_tm(body, st2) do
      {:ok, js_fn(["const #{rn} = (undefined);", "return (#{be});"])}
    end
  end

  defp emit_tm({:let, name, lay, _g, val, body}, st) do
    with {:ok, ve} <- emit_tm(val, st) do
      {rn, scope} = bind_source(spell(name), st.scope)

      st2 = %{
        st
        | scope: scope,
          vars: Map.put(st.vars, name, rn),
          var_lays: Map.put(st.var_lays, name, lay)
      }

      with {:ok, be} <- emit_tm(body, st2) do
        {:ok, js_fn(["const #{rn} = (#{ve});", "return (#{be});"])}
      end
    end
  end

  defp emit_tm({:letp, a, b, e, body}, st) do
    with {:ok, ee} <- emit_tm(e, st) do
      {ra, scope} = bind_source(spell(a), st.scope)
      {rb, scope} = bind_source(spell(b), scope)
      vars = st.vars |> Map.put(a, ra) |> Map.put(b, rb)
      var_lays = st.var_lays |> Map.delete(a) |> Map.delete(b)
      st2 = %{st | scope: scope, vars: vars, var_lays: var_lays}
      p = st.h.pair

      with {:ok, be} <- emit_tm(body, st2) do
        {:ok,
         js_fn([
           "const #{p} = (#{ee});",
           "const #{ra} = #{p}[0];",
           "const #{rb} = #{p}[1];",
           "return (#{be});"
         ])}
      end
    end
  end

  defp emit_tm({:uncons, e}, st) do
    with {:ok, ee} <- emit_tm(e, st), do: {:ok, "#{st.h.uncons}(#{ee})"}
  end

  defp emit_tm({:stream, seed, caps, step}, st) do
    with {:ok, se} <- emit_tm(seed, st),
         {:ok, ces} <- emit_caps(caps, st),
         {:ok, sname} <- fetch_step(st, step) do
      step_fun = Map.fetch!(st.step_funs, step)
      n = length(caps)
      has_seed = length(step_fun.params) > n
      env_args = if n == 0, do: "", else: Enum.map_join(0..(n - 1), ", ", &"env[#{&1}]")

      call =
        cond do
          has_seed and env_args == "" -> "seed"
          has_seed -> env_args <> ", seed"
          true -> env_args
        end

      {:ok,
       "#{st.h.stream}((#{se}), [#{Enum.join(ces, ", ")}], (env, seed) => #{sname}(#{call}))"}
    end
  end

  defp emit_tm({:match, scrut, :nat, arms}, st) do
    with {:ok, se} <- emit_tm(scrut, st),
         {:arm, "zero", _, zbody} <- find_arm(arms, "zero"),
         {:arm, "suc", [y], sbody} <- find_arm(arms, "suc"),
         {:ok, ze} <- emit_tm(zbody, st) do
      {rn, scope} = bind_source(spell(y), st.scope)

      st2 = %{
        st
        | scope: scope,
          vars: Map.put(st.vars, y, rn),
          var_lays: Map.put(st.var_lays, y, :nat)
      }

      with {:ok, se_body} <- emit_tm(sbody, st2) do
        scr = st.h.scrut

        {:ok,
         js_fn([
           "const #{scr} = (#{se});",
           "if (#{scr} === 0n) {",
           "  return (#{ze});",
           "} else {",
           "  const #{rn} = #{st.h.pred}(#{scr});",
           "  return (#{se_body});",
           "}"
         ])}
      end
    else
      {:error, _} = err -> err
      _ -> {:error, "c:unsupported: match on Nat is not zero and suc"}
    end
  end

  defp emit_tm({:match, scrut, kind, arms}, st)
       when is_tuple(kind) and elem(kind, 0) == :data do
    with {:ok, se} <- emit_tm(scrut, st),
         {:ok, cases} <- arm_cases(arms, st, kind) do
      scr = st.h.scrut

      {:ok,
       js_fn([
         "const #{scr} = (#{se});",
         "switch (#{scr}.tag) {",
         cases,
         "  default: { return #{st.h.abort}(); }",
         "}"
       ])}
    end
  end

  defp emit_tm({:match, scrut, :wbool, arms}, st) do
    with {:ok, se} <- emit_tm(scrut, st),
         {:arm, "wtrue", _, tbody} <- find_arm(arms, "wtrue"),
         {:arm, "wfalse", _, fbody} <- find_arm(arms, "wfalse"),
         {:ok, te} <- emit_tm(tbody, st),
         {:ok, fe} <- emit_tm(fbody, st) do
      scr = st.h.scrut

      {:ok,
       js_fn([
         "const #{scr} = (#{se});",
         "if (#{scr}) {",
         "  return (#{te});",
         "} else {",
         "  return (#{fe});",
         "}"
       ])}
    else
      {:error, _} = err -> err
      _ -> {:error, "c:unsupported: match on WBool is not wtrue and wfalse"}
    end
  end

  defp emit_tm({:match, scrut, {:opt, pay}, arms}, st) do
    with {:ok, se} <- emit_tm(scrut, st),
         {:arm, "wsome", [y], sbody} <- find_arm(arms, "wsome"),
         {:arm, "wnone", _, nbody} <- find_arm(arms, "wnone"),
         {:ok, ne} <- emit_tm(nbody, st) do
      scr = st.h.scrut

      {bind, st_some} =
        if occurs_bind?(y, sbody) do
          {rn, scope} = bind_source(spell(y), st.scope)

          {["  const #{rn} = #{scr}.v;"],
           %{
             st
             | scope: scope,
               vars: Map.put(st.vars, y, rn),
               var_lays: Map.put(st.var_lays, y, pay)
           }}
        else
          {[], st}
        end

      with {:ok, some_e} <- emit_tm(sbody, st_some) do
        {:ok,
         js_fn(
           [
             "const #{scr} = (#{se});",
             "if (#{scr} && #{scr}.k === \"some\") {"
           ] ++
             bind ++
             [
               "  return (#{some_e});",
               "} else {",
               "  return (#{ne});",
               "}"
             ]
         )}
      end
    else
      {:error, _} = err -> err
      _ -> {:error, "c:unsupported: match on Opt is not wsome and wnone"}
    end
  end

  defp emit_tm({:match, scrut, :atom, arms}, st) do
    with {:ok, se} <- emit_tm(scrut, st),
         {:ok, cases} <- arm_cases(arms, st, :atom) do
      scr = st.h.scrut

      {:ok,
       js_fn([
         "const #{scr} = (#{se});",
         "switch (#{scr}) {",
         cases,
         "  default: { return #{st.h.abort}(); }",
         "}"
       ])}
    end
  end

  defp emit_tm({:wrd, k, op, args}, st), do: emit_wrd(k, op, args, st)

  defp emit_tm({:byt, bin}, _st) when is_binary(bin) do
    if bin == <<>> do
      {:ok, "new Uint8Array(0)"}
    else
      nums = bin |> :binary.bin_to_list() |> Enum.join(", ")
      {:ok, "new Uint8Array([#{nums}])"}
    end
  end

  defp emit_tm({:bcat, a, b}, st) do
    with {:ok, ea} <- emit_tm(a, st),
         {:ok, eb} <- emit_tm(b, st),
         do: {:ok, "#{st.h.bcat}(#{ea}, #{eb})"}
  end

  defp emit_tm({:blen, a}, st) do
    with {:ok, e} <- emit_tm(a, st), do: {:ok, "#{st.h.blen}(#{e})"}
  end

  defp emit_tm({:beq, a, b}, st) do
    with {:ok, ea} <- emit_tm(a, st),
         {:ok, eb} <- emit_tm(b, st),
         do: {:ok, "#{st.h.beq}(#{ea}, #{eb})"}
  end

  defp emit_tm({:bsub, s, off, len}, st) do
    with {:ok, es} <- emit_tm(s, st),
         {:ok, eo} <- emit_tm(off, st),
         {:ok, en} <- emit_tm(len, st),
         do: {:ok, "#{st.h.bsub}(#{es}, #{eo}, #{en})"}
  end

  defp emit_tm({:bget, s, i}, st) do
    with {:ok, es} <- emit_tm(s, st),
         {:ok, ei} <- emit_tm(i, st),
         do: {:ok, "#{st.h.bget}(#{es}, #{ei})"}
  end

  defp emit_tm({:btil, s, b}, st) do
    with {:ok, es} <- emit_tm(s, st),
         {:ok, eb} <- emit_tm(b, st),
         do: {:ok, "#{st.h.btil}(#{es}, #{eb})"}
  end

  defp emit_tm({:baft, s, b}, st) do
    with {:ok, es} <- emit_tm(s, st),
         {:ok, eb} <- emit_tm(b, st),
         do: {:ok, "#{st.h.baft}(#{es}, #{eb})"}
  end

  defp emit_tm({:sbytes, a}, st) do
    with {:ok, e} <- emit_tm(a, st), do: {:ok, "#{st.h.sbytes}(#{e})"}
  end

  defp emit_tm({:bunc, s}, st) do
    with {:ok, e} <- emit_tm(s, st), do: {:ok, "#{st.h.bunc}(#{e})"}
  end

  defp emit_tm({:f32, op, _}, st) do
    {:error, Muro.Emit.F32Refuse.line(:js, {Map.get(st, :f32_def, "run"), op})}
  end

  defp emit_tm({:bfold, step, caps, z, s}, st) do
    with {:ok, ces} <- emit_caps(caps, st),
         {:ok, ze} <- emit_tm(z, st),
         {:ok, se} <- emit_tm(s, st),
         {:ok, sname} <- fetch_step(st, step) do
      tag = Integer.to_string(:erlang.phash2({step, caps, z, s}))
      acc = "muro__ba" <> tag
      cur = "muro__bc" <> tag
      byte = "muro__bb" <> tag
      rest = "muro__br" <> tag
      args = Enum.join(ces ++ [byte, rest, acc], ", ")

      {:ok,
       js_fn([
         "let #{acc} = (#{ze});",
         "let #{cur} = (#{se});",
         "while (#{cur}.length > 0) {",
         "  const #{byte} = #{cur}[0];",
         "  const #{rest} = #{cur}.subarray(1);",
         "  #{acc} = #{sname}(#{args});",
         "  #{cur} = #{rest};",
         "}",
         "return #{acc};"
       ])}
    end
  end

  defp emit_tm(tm, _st), do: {:error, no_js(tm)}

  defp no_js(tm) when is_tuple(tm), do: "c:unsupported: #{elem(tm, 0)} has no JavaScript lowering"
  defp no_js(tm) when is_atom(tm), do: "c:unsupported: #{tm} has no JavaScript lowering"
  defp no_js(_tm), do: "c:unsupported: term has no JavaScript lowering"

  defp emit_arrow(name, lay, body, st) do
    {rn, scope} = bind_source(spell(name), st.scope)

    st2 = %{
      st
      | scope: scope,
        vars: Map.put(st.vars, name, rn),
        var_lays: Map.put(st.var_lays, name, lay)
    }

    with {:ok, be} <- emit_tm(body, st2) do
      {:ok, "(#{rn}) => (#{be})"}
    end
  end

  defp contract_lam(name, body) do
    case eta_callee(name, body) do
      {:ok, {:var, _} = var} ->
        var

      {:ok, {:funref, _} = ref} ->
        ref

      {:ok, {:lam, ename, _, _, ebody} = lam} ->
        case contract_lam(ename, ebody) do
          :keep -> lam
          other -> other
        end

      :no ->
        :keep
    end
  end

  defp eta_callee(name, {:appv, fun, {:var, name}}) do
    if occurs_bind?(name, fun) or not eta_value?(fun), do: :no, else: {:ok, fun}
  end

  defp eta_callee(name, {:call, fname, [{:var, name}]}), do: {:ok, {:funref, fname}}
  defp eta_callee(_name, _body), do: :no

  defp eta_value?({:var, _}), do: true
  defp eta_value?({:lam, name, _, _, _}) when is_binary(name), do: true
  defp eta_value?(_other), do: false

  defp occurs_bind?(name, {:var, name}), do: true
  defp occurs_bind?(_name, {:var, _}), do: false
  defp occurs_bind?(name, {:lam, n, _, _, body}) when is_binary(n), do: occurs_bind?(name, body)
  defp occurs_bind?(name, {:call, _, args}), do: Enum.any?(args, &occurs_bind?(name, &1))
  defp occurs_bind?(name, {:appv, f, a}), do: occurs_bind?(name, f) or occurs_bind?(name, a)
  defp occurs_bind?(name, {:su, t}), do: occurs_bind?(name, t)
  defp occurs_bind?(name, {:pair, a, b}), do: occurs_bind?(name, a) or occurs_bind?(name, b)
  defp occurs_bind?(name, {:con, _, _, args}), do: Enum.any?(args, &occurs_bind?(name, &1))

  defp occurs_bind?(name, {:let, _, _, _, val, body}),
    do: occurs_bind?(name, val) or occurs_bind?(name, body)

  defp occurs_bind?(name, {:letp, _, _, e, body}),
    do: occurs_bind?(name, e) or occurs_bind?(name, body)

  defp occurs_bind?(name, {:uncons, e}), do: occurs_bind?(name, e)

  defp occurs_bind?(name, {:stream, seed, caps, _step}) do
    occurs_bind?(name, seed) or Enum.any?(caps, fn {_cap, tm} -> occurs_bind?(name, tm) end)
  end

  defp occurs_bind?(name, {:match, scrut, _, arms}) do
    occurs_bind?(name, scrut) or
      Enum.any?(arms, fn
        {:arm, _, _, arm_body} -> occurs_bind?(name, arm_body)
        _other -> false
      end)
  end

  defp occurs_bind?(name, {:wrd, _, _, args}), do: Enum.any?(args, &occurs_bind?(name, &1))
  defp occurs_bind?(name, {:scat, a, b}), do: occurs_bind?(name, a) or occurs_bind?(name, b)
  defp occurs_bind?(name, {:slen, a}), do: occurs_bind?(name, a)
  defp occurs_bind?(name, {:seq, a, b}), do: occurs_bind?(name, a) or occurs_bind?(name, b)
  defp occurs_bind?(name, {:bcat, a, b}), do: occurs_bind?(name, a) or occurs_bind?(name, b)
  defp occurs_bind?(name, {:blen, a}), do: occurs_bind?(name, a)
  defp occurs_bind?(name, {:beq, a, b}), do: occurs_bind?(name, a) or occurs_bind?(name, b)

  defp occurs_bind?(name, {:bsub, s, off, len}) do
    occurs_bind?(name, s) or occurs_bind?(name, off) or occurs_bind?(name, len)
  end

  defp occurs_bind?(name, {:bget, s, i}), do: occurs_bind?(name, s) or occurs_bind?(name, i)
  defp occurs_bind?(name, {:btil, s, b}), do: occurs_bind?(name, s) or occurs_bind?(name, b)
  defp occurs_bind?(name, {:baft, s, b}), do: occurs_bind?(name, s) or occurs_bind?(name, b)
  defp occurs_bind?(name, {:sbytes, a}), do: occurs_bind?(name, a)
  defp occurs_bind?(name, {:bunc, s}), do: occurs_bind?(name, s)

  defp occurs_bind?(name, {:bfold, _step, caps, z, s}) do
    occurs_bind?(name, z) or occurs_bind?(name, s) or
      Enum.any?(caps, fn {_name, tm} -> occurs_bind?(name, tm) end)
  end

  defp occurs_bind?(_name, {:byt, _}), do: false
  defp occurs_bind?(_name, _other), do: false

  defp emit_wrd(k, op, args, st) do
    h = st.h

    with {:ok, es} <- emit_many(args, st) do
      text = emit_wrd_op(k, op, args, es, h, st)

      if text == :bad,
        do: {:error, "c:unsupported: word operation has no JavaScript lowering"},
        else: {:ok, text}
    end
  end

  defp emit_wrd_op(_k, true, _args, _es, _h, _st), do: "true"
  defp emit_wrd_op(_k, false, _args, _es, _h, _st), do: "false"
  defp emit_wrd_op(_k, :some, _args, [a], h, _st), do: "#{h.some}(#{a})"
  defp emit_wrd_op(_k, :none, _args, [], h, _st), do: "#{h.none}()"

  defp emit_wrd_op(_k, {:cast, dest}, [arg], [a], h, st) do
    src = expr_word_kind(arg, st)

    case {dest, src} do
      {:u8, :u8} -> a
      {:u8, :u32} -> "((#{a}) & 255)"
      {:u8, s} when s in [:u64, :i64] -> "Number(BigInt.asUintN(8, #{a}))"
      {:u8, _} -> "#{h.cast8}(#{a})"
      {:u32, s} when s in [:u8, :u32] -> a
      {:u32, s} when s in [:u64, :i64] -> "Number(BigInt.asUintN(32, #{a}))"
      {:u32, _} -> "#{h.cast32}(#{a})"
      {d, s} when d in [:u64, :i64] and s in [:u8, :u32] -> "BigInt(#{a})"
      {d, s} when d in [:u64, :i64] and s in [:u64, :i64] -> a
      {d, _} when d in [:u64, :i64] -> "#{h.cast64}(#{a})"
      _ -> :bad
    end
  end

  defp emit_wrd_op(:u8, {:lit, :u8, n}, _args, _es, _h, _st) do
    Integer.to_string(Muro.Word.residue(:u8, n))
  end

  defp emit_wrd_op(:u32, {:lit, :u32, n}, _args, _es, _h, _st) do
    Integer.to_string(Muro.Word.residue(:u32, n))
  end

  defp emit_wrd_op(:u8, {:of, :u8}, _args, [a], _h, _st), do: "Number(BigInt.asUintN(8, #{a}))"
  defp emit_wrd_op(:u32, {:of, :u32}, _args, [a], _h, _st), do: "Number(BigInt.asUintN(32, #{a}))"
  defp emit_wrd_op(k, :ton, _args, [a], _h, _st) when k in [:u8, :u32], do: "BigInt(#{a})"

  defp emit_wrd_op(:u8, :add, _args, [a, b], _h, _st), do: "(((#{a}) + (#{b})) & 255)"
  defp emit_wrd_op(:u8, :sub, _args, [a, b], _h, _st), do: "(((#{a}) - (#{b})) & 255)"
  defp emit_wrd_op(:u8, :mul, _args, [a, b], _h, _st), do: "(((#{a}) * (#{b})) & 255)"
  defp emit_wrd_op(:u8, :and, _args, [a, b], _h, _st), do: "((#{a}) & (#{b}))"
  defp emit_wrd_op(:u8, :or, _args, [a, b], _h, _st), do: "((#{a}) | (#{b}))"
  defp emit_wrd_op(:u8, :xor, _args, [a, b], _h, _st), do: "((#{a}) ^ (#{b}))"
  defp emit_wrd_op(:u8, :not, _args, [a], _h, _st), do: "((~(#{a})) & 255)"
  defp emit_wrd_op(:u8, :cadd, _args, [a, b], h, _st), do: "#{h.cadd8}(#{a}, #{b})"
  defp emit_wrd_op(:u8, :csub, _args, [a, b], h, _st), do: "#{h.csubu}(#{a}, #{b})"
  defp emit_wrd_op(:u8, :cmul, _args, [a, b], h, _st), do: "#{h.cmul8}(#{a}, #{b})"
  defp emit_wrd_op(:u8, :div, _args, [a, b], h, _st), do: "#{h.divu}(#{a}, #{b})"
  defp emit_wrd_op(:u8, :rem, _args, [a, b], h, _st), do: "#{h.remu}(#{a}, #{b})"
  defp emit_wrd_op(:u8, :eq, _args, [a, b], _h, _st), do: "((#{a}) === (#{b}))"
  defp emit_wrd_op(:u8, :lt, _args, [a, b], _h, _st), do: "((#{a}) < (#{b}))"
  defp emit_wrd_op(:u8, :le, _args, [a, b], _h, _st), do: "((#{a}) <= (#{b}))"

  defp emit_wrd_op(:u8, :shl, [_x, amt], [a, b], h, _st) do
    case Muro.Word.nat_closed(amt) do
      {:ok, n} when n >= 0 and n < 8 -> "(((#{a}) << #{n}) & 255)"
      _ -> "#{h.shl8}(#{a}, #{b})"
    end
  end

  defp emit_wrd_op(:u8, :shr, [_x, amt], [a, b], h, _st) do
    case Muro.Word.nat_closed(amt) do
      {:ok, n} when n >= 0 and n < 8 -> "((#{a}) >>> #{n})"
      _ -> "#{h.shr8}(#{a}, #{b})"
    end
  end

  defp emit_wrd_op(:u32, :add, _args, [a, b], _h, _st), do: "(((#{a}) + (#{b})) >>> 0)"
  defp emit_wrd_op(:u32, :sub, _args, [a, b], _h, _st), do: "(((#{a}) - (#{b})) >>> 0)"
  defp emit_wrd_op(:u32, :mul, _args, [a, b], _h, _st), do: "(Math.imul((#{a}), (#{b})) >>> 0)"
  defp emit_wrd_op(:u32, :and, _args, [a, b], _h, _st), do: "(((#{a}) & (#{b})) >>> 0)"
  defp emit_wrd_op(:u32, :or, _args, [a, b], _h, _st), do: "(((#{a}) | (#{b})) >>> 0)"
  defp emit_wrd_op(:u32, :xor, _args, [a, b], _h, _st), do: "(((#{a}) ^ (#{b})) >>> 0)"
  defp emit_wrd_op(:u32, :not, _args, [a], _h, _st), do: "((~(#{a})) >>> 0)"
  defp emit_wrd_op(:u32, :cadd, _args, [a, b], h, _st), do: "#{h.cadd32}(#{a}, #{b})"
  defp emit_wrd_op(:u32, :csub, _args, [a, b], h, _st), do: "#{h.csubu}(#{a}, #{b})"
  defp emit_wrd_op(:u32, :cmul, _args, [a, b], h, _st), do: "#{h.cmul32}(#{a}, #{b})"
  defp emit_wrd_op(:u32, :div, _args, [a, b], h, _st), do: "#{h.divu}(#{a}, #{b})"
  defp emit_wrd_op(:u32, :rem, _args, [a, b], h, _st), do: "#{h.remu}(#{a}, #{b})"
  defp emit_wrd_op(:u32, :eq, _args, [a, b], _h, _st), do: "((#{a}) === (#{b}))"
  defp emit_wrd_op(:u32, :lt, _args, [a, b], _h, _st), do: "((#{a}) < (#{b}))"
  defp emit_wrd_op(:u32, :le, _args, [a, b], _h, _st), do: "((#{a}) <= (#{b}))"

  defp emit_wrd_op(:u32, :shl, [_x, amt], [a, b], h, _st) do
    case Muro.Word.nat_closed(amt) do
      {:ok, n} when n >= 0 and n < 32 -> "(((#{a}) << #{n}) >>> 0)"
      _ -> "#{h.shl32}(#{a}, #{b})"
    end
  end

  defp emit_wrd_op(:u32, :shr, [_x, amt], [a, b], h, _st) do
    case Muro.Word.nat_closed(amt) do
      {:ok, n} when n >= 0 and n < 32 -> "((#{a}) >>> #{n})"
      _ -> "#{h.shr32}(#{a}, #{b})"
    end
  end

  defp emit_wrd_op(k, op, _args, es, h, _st) when k in [:u64, :i64] do
    ks = js_str(Atom.to_string(k))
    at = fn i -> Enum.at(es, i) end

    case op do
      {:lit, _, n} -> bigint(n)
      {:of, _} -> "#{h.of}(#{ks}, #{at.(0)})"
      :ton -> "#{h.ton}(#{ks}, #{at.(0)})"
      :add -> "#{h.add}(#{ks}, #{at.(0)}, #{at.(1)})"
      :sub -> "#{h.sub}(#{ks}, #{at.(0)}, #{at.(1)})"
      :mul -> "#{h.mul}(#{ks}, #{at.(0)}, #{at.(1)})"
      :and -> "#{h.band}(#{ks}, #{at.(0)}, #{at.(1)})"
      :or -> "#{h.bor}(#{ks}, #{at.(0)}, #{at.(1)})"
      :xor -> "#{h.bxor}(#{ks}, #{at.(0)}, #{at.(1)})"
      :not -> "#{h.bnot}(#{ks}, #{at.(0)})"
      :cadd -> "#{h.cadd}(#{ks}, #{at.(0)}, #{at.(1)})"
      :csub -> "#{h.csub}(#{ks}, #{at.(0)}, #{at.(1)})"
      :cmul -> "#{h.cmul}(#{ks}, #{at.(0)}, #{at.(1)})"
      :div -> "#{h.div}(#{ks}, #{at.(0)}, #{at.(1)})"
      :rem -> "#{h.rem}(#{ks}, #{at.(0)}, #{at.(1)})"
      :eq -> "#{h.eq}(#{ks}, #{at.(0)}, #{at.(1)})"
      :lt -> "#{h.lt}(#{ks}, #{at.(0)}, #{at.(1)})"
      :le -> "#{h.le}(#{ks}, #{at.(0)}, #{at.(1)})"
      :shl -> "#{h.shl}(#{ks}, #{at.(0)}, #{at.(1)})"
      :shr -> "#{h.shr}(#{ks}, #{at.(0)}, #{at.(1)})"
      _ -> :bad
    end
  end

  defp emit_wrd_op(_k, _op, _args, _es, _h, _st), do: :bad

  defp expr_word_kind({:var, name}, st) do
    case Map.get(st.var_lays, name) do
      k when k in [:u8, :u32, :u64, :i64] -> k
      _ -> nil
    end
  end

  defp expr_word_kind({:wrd, k, {:lit, k, _}, []}, _st) when k in [:u8, :u32, :u64, :i64], do: k
  defp expr_word_kind({:wrd, k, {:of, k}, _}, _st) when k in [:u8, :u32, :u64, :i64], do: k
  defp expr_word_kind({:wrd, k, {:cast, k}, _}, _st) when k in [:u8, :u32, :u64, :i64], do: k

  defp expr_word_kind({:wrd, k, op, _}, _st)
       when k in [:u8, :u32, :u64, :i64] and
              op in [:add, :sub, :mul, :and, :or, :xor, :not, :shl, :shr],
       do: k

  defp expr_word_kind({:blen, _}, _st), do: :u64

  defp expr_word_kind({:call, name, _}, st) do
    case Map.get(st.targets, name) do
      %{ret: k} when k in [:u8, :u32, :u64, :i64] -> k
      _ -> nil
    end
  end

  defp expr_word_kind(_tm, _st), do: nil

  defp arm_cases(arms, st, kind) do
    Enum.reduce_while(arms, {:ok, []}, fn arm, {:ok, acc} ->
      case one_case(arm, st, kind) do
        {:ok, text} -> {:cont, {:ok, acc ++ [text]}}
        {:error, _} = err -> {:halt, err}
      end
    end)
    |> case do
      {:ok, texts} -> {:ok, Enum.join(texts, "\n")}
      err -> err
    end
  end

  defp one_case({:arm, cname, binders, body}, st, kind) do
    flays = if kind == :atom, do: [], else: ctor_lays_for(st.book, kind, cname)
    {names, st2} = bind_fields(binders, st, flays)

    with {:ok, be} <- emit_tm(body, st2) do
      scr = st.h.scrut

      consts =
        case kind do
          :atom ->
            []

          _ ->
            names
            |> Enum.with_index()
            |> Enum.map(fn {rn, i} -> "    const #{rn} = #{scr}.fields[#{i}];" end)
        end

      lines =
        ["  case #{js_str(cname)}: {"] ++
          consts ++
          ["    return (#{be});", "  }"]

      {:ok, Enum.join(lines, "\n")}
    end
  end

  defp bind_fields(binders, st, flays) do
    binders
    |> Enum.with_index()
    |> Enum.map_reduce(st, fn {src, i}, st ->
      {rn, scope} = bind_source(spell(src), st.scope)

      var_lays =
        case Enum.at(flays, i) do
          nil -> Map.delete(st.var_lays, src)
          :opaque -> Map.delete(st.var_lays, src)
          lay -> Map.put(st.var_lays, src, lay)
        end

      {rn, %{st | scope: scope, vars: Map.put(st.vars, src, rn), var_lays: var_lays}}
    end)
  end

  defp find_arm(arms, name) do
    Enum.find(arms, fn
      {:arm, ^name, _, _} -> true
      _ -> false
    end)
  end

  defp emit_many(ts, st) do
    Enum.reduce_while(ts, {:ok, []}, fn t, {:ok, acc} ->
      case emit_tm(t, st) do
        {:ok, e} -> {:cont, {:ok, acc ++ [e]}}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp emit_caps(caps, st) do
    emit_many(Enum.map(caps, fn {_name, tm} -> tm end), st)
  end

  defp fetch_step(st, step) do
    case Map.fetch(st.steps, step) do
      {:ok, name} -> {:ok, name}
      :error -> {:error, "c:unsupported: fold step has no lowering"}
    end
  end

  defp arg_tail([]), do: ""
  defp arg_tail(es), do: ", " <> Enum.join(es, ", ")

  defp callee(fe) do
    if Regex.match?(~r/^[A-Za-z_$][A-Za-z0-9_$]*$/, fe), do: fe, else: "(#{fe})"
  end

  defp js_fn(lines) do
    body =
      Enum.map_join(lines, "\n", fn line ->
        line
        |> String.split("\n")
        |> Enum.map_join("\n", &("  " <> &1))
      end)

    "(() => {\n" <> body <> "\n})()"
  end

  defp bigint(n) when is_integer(n) and n >= 0, do: Integer.to_string(n) <> "n"
  defp bigint(n) when is_integer(n), do: "(" <> Integer.to_string(n) <> "n)"

  defp js_str(s) when is_binary(s) do
    body =
      s
      |> :unicode.characters_to_list()
      |> Enum.map_join(&js_scalar/1)

    "\"" <> body <> "\""
  end

  defp js_scalar(?\\), do: "\\\\"
  defp js_scalar(?"), do: "\\\""
  defp js_scalar(?\n), do: "\\n"
  defp js_scalar(?\r), do: "\\r"
  defp js_scalar(0x2028), do: "\\u2028"
  defp js_scalar(0x2029), do: "\\u2029"

  defp js_scalar(n) when n < 0x20 or n == 0x7F,
    do: "\\u{" <> Integer.to_string(n, 16) <> "}"

  defp js_scalar(n), do: <<n::utf8>>

  # A second binder `_` is `_2`. `Name.claim/2` would write `__2`,
  # because its suffix is `_` plus digits and the base is already `_`.
  defp bind_source("_", %Name.Scope{names: names} = scope) do
    chosen = if MapSet.member?(names, "_"), do: next_blank(2, names), else: "_"
    {chosen, %{scope | names: MapSet.put(names, chosen)}}
  end

  defp bind_source(base, scope), do: Name.bind(base, scope)

  defp next_blank(i, names) do
    candidate = "_" <> Integer.to_string(i)
    if MapSet.member?(names, candidate), do: next_blank(i + 1, names), else: candidate
  end

  # A hyphen folds to `_`. A result that is already a JavaScript
  # identifier is kept, and a reserved word gains `_k`. Anything else
  # is `$` plus a prefix code: a letter, digit, or `_` is itself, `$`
  # is `$$`, and every other scalar is `$` and six hex digits. Those
  # codes are prefix-free, so the escape is injective. A fold or a
  # `_k` that lands on another source name is refused by `clash_book/1`.
  defp spell(name), do: spell_with(name, @forbidden)
  defp type_spell(name), do: spell_with(name, type_forbidden())

  @doc false
  # TypeScript's reserved names, the JavaScript keywords, and every
  # `export type` alias the image can write. A book type of one of these
  # names is spelled with `_k`.
  def reserved_type_names, do: type_forbidden()

  defp type_forbidden do
    MapSet.union(@forbidden, MapSet.union(@ts_keywords, image_aliases()))
  end

  defp image_aliases do
    MapSet.new(
      ["F32"] ++
        Name.type_alias_names(dts_prelude()) ++
        Host.exported_type_names() ++
        Session.exported_type_names() ++
        Repr.exported_type_names()
    )
  end

  defp spell_with(name, forbidden) do
    folded = String.replace(name, "-", "_")

    cond do
      identifier?(folded) and MapSet.member?(forbidden, folded) -> folded <> "_k"
      identifier?(folded) -> folded
      true -> escape(folded)
    end
  end

  defp identifier?(name), do: Regex.match?(@ident, name)

  defp escape(folded) do
    body =
      folded
      |> String.to_charlist()
      |> Enum.map_join(&escape_char/1)

    "$" <> body
  end

  defp escape_char(c) when c in ?A..?Z or c in ?a..?z or c in ?0..?9 or c == ?_, do: <<c>>
  defp escape_char(?$), do: "$$"

  defp escape_char(c) when is_integer(c) and c >= 0 and c <= 0x10FFFF do
    hex = c |> Integer.to_string(16) |> String.downcase() |> String.pad_leading(6, "0")
    "$" <> hex
  end

  # An omitted session does not claim its spelling. A stepper does,
  # in book order, the same way a run does.
  defp clash_book(book, image, opts \\ []) do
    ignore_raw? = Keyword.get(opts, :ignore_raw, false)
    emitted = emitted_sessions(image)

    book
    |> Enum.flat_map(fn entry ->
      spell_entry(entry, ignore_raw?) ++ session_spell(entry, emitted)
    end)
    |> clash_seen(%{})
  end

  defp emitted_sessions(nil), do: MapSet.new()

  defp emitted_sessions(%{sessions: sessions}) do
    MapSet.new(sessions, & &1.name)
  end

  defp session_spell(%{kind: :session, name: name} = entry, emitted) when is_binary(name) do
    if MapSet.member?(emitted, name), do: [{entry, spell(name)}], else: []
  end

  defp session_spell(_entry, _emitted), do: []

  defp spell_entry(%{kind: :data, quotient_raw: true}, true), do: []

  defp spell_entry(%{kind: :data, name: name} = entry, _ignore_raw?) when is_binary(name) do
    [{entry, type_spell(name)}]
  end

  defp spell_entry(%{name: name} = entry, _ignore_raw?) when is_binary(name) do
    kind = Map.get(entry, :kind, :def)

    if kind == :def and Map.get(entry, :mode) == :run do
      [{entry, spell(name)}]
    else
      []
    end
  end

  defp spell_entry(_entry, _ignore_raw?), do: []

  defp clash_seen([], _seen), do: :ok

  defp clash_seen([{entry, host} | rest], seen) do
    case Map.fetch(seen, host) do
      {:ok, prev} ->
        {:error,
         "#{Muro.Print.loc_prefix(Map.get(prev, :loc))}#{prev.name} and #{entry.name} spell one JavaScript identifier\n" <>
           "#{Muro.Print.loc_prefix(Map.get(entry, :loc))}#{prev.name} and #{entry.name} spell one JavaScript identifier"}

      :error ->
        clash_seen(rest, Map.put(seen, host, entry))
    end
  end

  defp helper_map do
    Map.new(@tags, fn tag -> {String.to_atom(tag), Name.gen(tag)} end)
  end

  defp generated?(rec), do: generated_fun?(rec.fun)
  defp generated_fun?(fun), do: Map.get(fun, :generated, false) == true

  defp param_names(rec), do: Enum.map(rec.params, fn {_src, rn, _lay} -> rn end)

  defp signature(rec) do
    %{
      source: rec.fun.name,
      name: rec.name,
      layout: rec.fun.ret,
      param_layouts: Enum.map(rec.fun.params, &Muro.IR.param_lay/1),
      params: param_names(rec),
      export: rec.fun.export,
      head: rec.head
    }
  end

  defp mjs(stem, compiled, session, codec, native, host, conv_src, f32?) do
    h = helper_map()
    session_src = if session, do: session.source, else: ""
    codec_src = if codec, do: codec.source, else: ""
    native_src = if native, do: native.source, else: ""
    host_src = if host, do: host.source, else: ""
    f32_src = if f32?, do: f32_runtime_js(h), else: ""

    [
      "// generated by muro — do not edit",
      "// #{stem}",
      "// There is no verified compilation. After the proved fragment, tests and trust take over.",
      runtime(h),
      f32_src,
      conv_src,
      Enum.map_join(compiled, "\n\n", & &1.text),
      session_src,
      codec_src,
      native_src,
      host_src,
      ""
    ]
    |> Enum.reject(&(&1 == ""))
    |> Enum.join("\n\n")
  end

  defp f32_runtime_js(h) do
    """
    const #{h.f32_buf} = new ArrayBuffer(4);
    const #{h.f32_f} = new Float32Array(#{h.f32_buf});
    const #{h.f32_u} = new Uint32Array(#{h.f32_buf});
    function #{h.f32_to_bits}(a) { #{h.f32_f}[0] = a; return #{h.f32_u}[0]; }
    function #{h.f32_from_bits}(b) { #{h.f32_u}[0] = b >>> 0; return #{h.f32_f}[0]; }
    function #{h.f32_canon}(a) {
      const b = #{h.f32_to_bits}(a);
      return (b & 0x7FFFFFFF) > 0x7F800000 ? #{h.f32_from_bits}(0x7FC00000) : #{h.f32_from_bits}(b);
    }
    function #{h.f32_neg}(a) { return #{h.f32_from_bits}((#{h.f32_to_bits}(a) ^ 0x80000000) >>> 0); }
    function #{h.f32_add}(a, b) { return #{h.f32_canon}(Math.fround(a + b)); }
    function #{h.f32_sub}(a, b) { return #{h.f32_canon}(Math.fround(a - b)); }
    function #{h.f32_mul}(a, b) { return #{h.f32_canon}(Math.fround(a * b)); }
    function #{h.f32_div}(a, b) { return #{h.f32_canon}(Math.fround(a / b)); }
    function #{h.f32_min}(a, b) {
      const ab = #{h.f32_to_bits}(a), bb = #{h.f32_to_bits}(b);
      const an = (ab & 0x7FFFFFFF) > 0x7F800000, bn = (bb & 0x7FFFFFFF) > 0x7F800000;
      if (an && bn) return #{h.f32_from_bits}(0x7FC00000);
      if (an) return #{h.f32_from_bits}(bb);
      if (bn) return #{h.f32_from_bits}(ab);
      if (a < b) return #{h.f32_from_bits}(ab);
      if (b < a) return #{h.f32_from_bits}(bb);
      return (ab >>> 31) === 1 ? #{h.f32_from_bits}(ab) : #{h.f32_from_bits}(bb);
    }
    function #{h.f32_max}(a, b) {
      const ab = #{h.f32_to_bits}(a), bb = #{h.f32_to_bits}(b);
      const an = (ab & 0x7FFFFFFF) > 0x7F800000, bn = (bb & 0x7FFFFFFF) > 0x7F800000;
      if (an && bn) return #{h.f32_from_bits}(0x7FC00000);
      if (an) return #{h.f32_from_bits}(bb);
      if (bn) return #{h.f32_from_bits}(ab);
      if (a > b) return #{h.f32_from_bits}(ab);
      if (b > a) return #{h.f32_from_bits}(bb);
      return (ab >>> 31) === 0 ? #{h.f32_from_bits}(ab) : #{h.f32_from_bits}(bb);
    }
    function #{h.f32_rsqrt}(a) {
      const bits = #{h.f32_to_bits}(a);
      const mag = bits & 0x7FFFFFFF;
      if (mag > 0x7F800000) return #{h.f32_from_bits}(0x7FC00000);
      if (mag === 0) return #{h.f32_from_bits}((bits >>> 31) === 1 ? 0xFF800000 : 0x7F800000);
      if ((bits >>> 31) === 1) return #{h.f32_from_bits}(0x7FC00000);
      if (mag === 0x7F800000) return #{h.f32_from_bits}(0);
      return #{h.f32_canon}(Math.fround(1.0 / Math.sqrt(#{h.f32_from_bits}(bits))));
    }
    """
    |> String.trim()
  end

  defp emit_gfold2_js(fun, plan, st, info) do
    {fst, name, kw, params} = open_fun(fun, st)

    param_vars =
      params
      |> Enum.with_index()
      |> Map.new(fn {{_src, rn, lay}, idx} ->
        # Narrow incoming F32 scalar parameters to binary32 at each use site.
        if lay == :f32, do: {idx, "Math.fround(#{rn})"}, else: {idx, rn}
      end)

    xs_js = params |> Enum.at(plan.xs_idx) |> elem(1)
    ys_js = params |> Enum.at(plan.ys_idx) |> elem(1)
    same_vec? = plan.xs_idx == plan.ys_idx
    data_fn = fst.h.data

    scope = fst.scope
    {xs_arr, scope} = Name.bind(Name.gen("xs"), scope)
    {cx_v, scope} = Name.bind(Name.gen("c"), scope)

    {ys_arr, cy_v, scope} =
      if same_vec? do
        {xs_arr, nil, scope}
      else
        {ys_a, scope} = Name.bind(Name.gen("ys"), scope)
        {cy, scope} = Name.bind(Name.gen("c"), scope)
        {ys_a, cy, scope}
      end

    {n_v, scope} = Name.bind(Name.gen("n"), scope)
    {out_v, scope} = Name.bind(Name.gen("out"), scope)
    {i_v, scope} = Name.bind(Name.gen("i"), scope)
    {j_v, scope} = Name.bind(Name.gen("j"), scope)
    {k_v, scope} = Name.bind(Name.gen("k"), scope)
    {res_v, scope} = Name.bind(Name.gen("res"), scope)
    {xi_v, scope} = Name.bind(Name.gen("gf", plan.xi_id), scope)
    {yi_v, scope} = Name.bind(Name.gen("gf", plan.yi_id), scope)
    {xj_v, scope} = Name.bind(Name.gen("gf", plan.xj_id), scope)
    {yj_v, scope} = Name.bind(Name.gen("gf", plan.yj_id), scope)
    {acc_v, scope} = Name.bind(Name.gen("gf", plan.acc_id), scope)

    gf_vars =
      param_vars
      |> Map.put(plan.xi_id, xi_v)
      |> Map.put(plan.yi_id, yi_v)
      |> Map.put(plan.xj_id, xj_v)
      |> Map.put(plan.yj_id, yj_v)
      |> Map.put(plan.acc_id, acc_v)

    elem = Map.get(plan, :elem, :f32)

    push_expr =
      fn cur ->
        if elem == :f32, do: "Math.fround(#{cur}.fields[1])", else: "(#{cur}.fields[1] >>> 0)"
      end

    typed_array = if elem == :f32, do: "Float32Array", else: "Uint32Array"

    extract_xs = [
      "const #{xs_arr} = [];",
      "for (let #{cx_v} = #{xs_js}; #{cx_v} && #{cx_v}.tag === \"vcons\"; #{cx_v} = #{cx_v}.fields[2]) {",
      "  #{xs_arr}.push(#{push_expr.(cx_v)});",
      "}"
    ]

    extract_ys =
      if same_vec? do
        []
      else
        [
          "const #{ys_arr} = [];",
          "for (let #{cy_v} = #{ys_js}; #{cy_v} && #{cy_v}.tag === \"vcons\"; #{cy_v} = #{cy_v}.fields[2]) {",
          "  #{ys_arr}.push(#{push_expr.(cy_v)});",
          "}"
        ]
      end

    len_line =
      if same_vec?,
        do: "const #{n_v} = #{xs_arr}.length;",
        else: "const #{n_v} = Math.min(#{xs_arr}.length, #{ys_arr}.length);"

    {zero_stmts, zero_expr, scope, tmp0} = js_gf_emit(plan.zero, gf_vars, scope, 0, fst.h)
    {step_stmts, step_expr, _scope, _tmp1} = js_gf_emit(plan.step, gf_vars, scope, tmp0, fst.h)

    body_lines =
      extract_xs ++
        extract_ys ++
        [
          len_line,
          "const #{out_v} = new #{typed_array}(#{n_v});",
          "for (let #{i_v} = 0; #{i_v} < #{n_v}; #{i_v}++) {",
          "  const #{xi_v} = #{xs_arr}[#{i_v}];",
          "  const #{yi_v} = #{ys_arr}[#{i_v}];"
        ] ++
        Enum.map(zero_stmts, &("  " <> &1)) ++
        [
          "  let #{acc_v} = #{zero_expr};",
          "  for (let #{j_v} = 0; #{j_v} < #{n_v}; #{j_v}++) {",
          "    const #{xj_v} = #{xs_arr}[#{j_v}];",
          "    const #{yj_v} = #{ys_arr}[#{j_v}];"
        ] ++
        Enum.map(step_stmts, &("    " <> &1)) ++
        [
          "    #{acc_v} = #{step_expr};",
          "  }",
          "  #{out_v}[#{i_v}] = #{acc_v};",
          "}",
          "let #{res_v} = #{data_fn}(\"vnil\");",
          "for (let #{k_v} = 0; #{k_v} < #{n_v}; #{k_v}++) {",
          "  #{res_v} = #{data_fn}(\"vcons\", BigInt(#{k_v}), #{out_v}[#{n_v} - 1 - #{k_v}], #{res_v});",
          "}",
          "return #{res_v};"
        ]

    if info.boundary do
      residue = block("function #{info.call}(#{arg_names(params)})", body_lines)
      wrapper = wrapper_block(name, params, fun, info, fst)
      head = "export function #{name}(#{arg_names(params)})"
      {:ok, compiled(fun, name, "export function", params, head, residue <> "\n" <> wrapper)}
    else
      head = "#{kw} #{name}(#{arg_names(params)})"
      {:ok, compiled(fun, name, kw, params, head, block(head, body_lines))}
    end
  end

  defp js_gf_emit({:var, id, _ty}, vars, scope, tmp, _h),
    do: {[], Map.fetch!(vars, id), scope, tmp}

  defp js_gf_emit({:flit, bits}, _vars, scope, tmp, h) do
    hex = bits |> Integer.to_string(16) |> String.pad_leading(8, "0")
    {[], "#{h.f32_from_bits}(0x#{hex})", scope, tmp}
  end

  defp js_gf_emit({:fop1, op, a}, vars, scope, tmp, h) do
    {sa, ea, scope, tmp} = js_gf_emit(a, vars, scope, tmp, h)
    fn_name = if op == :fneg, do: h.f32_neg, else: h.f32_rsqrt
    {sa, "#{fn_name}(#{ea})", scope, tmp}
  end

  defp js_gf_emit({:fop2, op, a, b}, vars, scope, tmp, h) do
    {sa, ea, scope, tmp} = js_gf_emit(a, vars, scope, tmp, h)
    {sb, eb, scope, tmp} = js_gf_emit(b, vars, scope, tmp, h)

    fn_name =
      case op do
        :fadd -> h.f32_add
        :fsub -> h.f32_sub
        :fmul -> h.f32_mul
        :fdiv -> h.f32_div
        :fmin -> h.f32_min
        :fmax -> h.f32_max
      end

    {sa ++ sb, "#{fn_name}(#{ea}, #{eb})", scope, tmp}
  end

  defp js_gf_emit({:fcmp, op, a, b}, vars, scope, tmp, h) do
    {sa, ea, scope, tmp} = js_gf_emit(a, vars, scope, tmp, h)
    {sb, eb, scope, tmp} = js_gf_emit(b, vars, scope, tmp, h)
    sym = if op == :flt, do: "<", else: "<="
    {sa ++ sb, "((#{ea}) #{sym} (#{eb}))", scope, tmp}
  end

  defp js_gf_emit({:wbool, true}, _vars, scope, tmp, _h), do: {[], "true", scope, tmp}
  defp js_gf_emit({:wbool, false}, _vars, scope, tmp, _h), do: {[], "false", scope, tmp}

  defp js_gf_emit({:wlit, k, n}, _vars, scope, tmp, _h) when k in [:u8, :u32],
    do: {[], Integer.to_string(n), scope, tmp}

  defp js_gf_emit({:wlit, _k, n}, _vars, scope, tmp, _h), do: {[], "#{n}n", scope, tmp}

  defp js_gf_emit({:wop1, :u8, :not, a}, vars, scope, tmp, h) do
    {sa, ea, scope, tmp} = js_gf_emit(a, vars, scope, tmp, h)
    {sa, "((~(#{ea})) & 255)", scope, tmp}
  end

  defp js_gf_emit({:wop1, :u32, :not, a}, vars, scope, tmp, h) do
    {sa, ea, scope, tmp} = js_gf_emit(a, vars, scope, tmp, h)
    {sa, "((~(#{ea})) >>> 0)", scope, tmp}
  end

  defp js_gf_emit({:wop1, _k, :not, a}, vars, scope, tmp, h) do
    {sa, ea, scope, tmp} = js_gf_emit(a, vars, scope, tmp, h)
    {sa, "BigInt.asUintN(64, ~(#{ea}))", scope, tmp}
  end

  defp js_gf_emit({:wop2, k, op, a, b}, vars, scope, tmp, h) do
    {sa, ea, scope, tmp} = js_gf_emit(a, vars, scope, tmp, h)
    {sb, eb, scope, tmp} = js_gf_emit(b, vars, scope, tmp, h)
    sym = %{add: "+", sub: "-", mul: "*", and: "&", or: "|", xor: "^"}[op]

    expr =
      case {k, op} do
        {:u8, _} -> "(((#{ea}) #{sym} (#{eb})) & 255)"
        {:u32, :mul} -> "(Math.imul((#{ea}), (#{eb})) >>> 0)"
        {:u32, _} -> "(((#{ea}) #{sym} (#{eb})) >>> 0)"
        {_, _} -> "BigInt.asUintN(64, (#{ea}) #{sym} (#{eb}))"
      end

    {sa ++ sb, expr, scope, tmp}
  end

  defp js_gf_emit({:wcmp, k, op, a, b}, vars, scope, tmp, h) do
    {sa, ea, scope, tmp} = js_gf_emit(a, vars, scope, tmp, h)
    {sb, eb, scope, tmp} = js_gf_emit(b, vars, scope, tmp, h)

    expr =
      case {k, op} do
        {_, :eq} -> "((#{ea}) === (#{eb}))"
        {:i64, :lt} -> "(BigInt.asIntN(64, #{ea}) < BigInt.asIntN(64, #{eb}))"
        {:i64, :le} -> "(BigInt.asIntN(64, #{ea}) <= BigInt.asIntN(64, #{eb}))"
        {_, :lt} -> "((#{ea}) < (#{eb}))"
        {_, :le} -> "((#{ea}) <= (#{eb}))"
      end

    {sa ++ sb, expr, scope, tmp}
  end

  defp js_gf_emit({:wshift, k, op, a, amt}, vars, scope, tmp, h) do
    w = Muro.Emit.Gfold2.word_width(k)

    if amt >= w and not (op == :shr and k == :i64) do
      {[], if(k in [:u8, :u32], do: "0", else: "0n"), scope, tmp}
    else
      {sa, ea, scope, tmp} = js_gf_emit(a, vars, scope, tmp, h)

      expr =
        cond do
          amt == 0 ->
            "(#{ea})"

          amt < w and k == :u8 and op == :shl ->
            "(((#{ea}) << #{amt}) & 255)"

          amt < w and k == :u8 and op == :shr ->
            "((#{ea}) >>> #{amt})"

          amt < w and k == :u32 and op == :shl ->
            "(((#{ea}) << #{amt}) >>> 0)"

          amt < w and k == :u32 and op == :shr ->
            "((#{ea}) >>> #{amt})"

          amt < w and k == :u64 and op == :shl ->
            "BigInt.asUintN(64, (#{ea}) << #{amt}n)"

          amt < w and k == :u64 and op == :shr ->
            "((#{ea}) >> #{amt}n)"

          amt < w and k == :i64 and op == :shl ->
            "BigInt.asUintN(64, (#{ea}) << #{amt}n)"

          amt < w and k == :i64 and op == :shr ->
            "BigInt.asUintN(64, BigInt.asIntN(64, #{ea}) >> #{amt}n)"

          true ->
            "(BigInt.asIntN(64, #{ea}) < 0n ? 18446744073709551615n : 0n)"
        end

      {sa, expr, scope, tmp}
    end
  end

  defp js_gf_emit({:let, id, _ty, rhs, body}, vars, scope, tmp, h) do
    if MapSet.member?(Muro.Emit.Gfold2.used_ids(body), id) do
      {sr, er, scope, tmp} = js_gf_emit(rhs, vars, scope, tmp, h)
      {v, scope} = Name.bind(Name.gen("gf", id), scope)
      {sb, eb, scope, tmp} = js_gf_emit(body, Map.put(vars, id, v), scope, tmp, h)
      {sr ++ ["const #{v} = #{er};"] ++ sb, eb, scope, tmp}
    else
      js_gf_emit(body, vars, scope, tmp, h)
    end
  end

  defp js_gf_emit({:if, cond_e, then_e, else_e, _ty}, vars, scope, tmp, h) do
    {sc, ec, scope, tmp} = js_gf_emit(cond_e, vars, scope, tmp, h)
    {st_l, et, scope, tmp} = js_gf_emit(then_e, vars, scope, tmp, h)
    {sf_l, ef, scope, tmp} = js_gf_emit(else_e, vars, scope, tmp, h)
    {out, scope} = Name.bind(Name.gen("gft", tmp), scope)

    if_stmts =
      [
        "let #{out};",
        "if (#{ec}) {"
      ] ++
        Enum.map(st_l ++ ["#{out} = #{et};"], &("  " <> &1)) ++
        ["} else {"] ++
        Enum.map(sf_l ++ ["#{out} = #{ef};"], &("  " <> &1)) ++
        ["}"]

    {sc ++ if_stmts, out, scope, tmp + 1}
  end

  defp runtime(h) do
    h = Map.new(h, fn {k, v} -> {Atom.to_string(k), v} end)

    """
    const #{h["mod"]} = 18446744073709551616n;
    const #{h["half"]} = 9223372036854775808n;

    function #{h["abort"]}() { throw new Error("Empty"); }
    function #{h["go"]}(f) { return { #{h["go"]}: f }; }
    function #{h["bounce"]}(start) {
      const stack = [];
      let v = start(stack);
      while (true) {
        if (typeof v === "object" && v !== null && typeof v.#{h["go"]} === "function") {
          v = v.#{h["go"]}();
          continue;
        }
        if (stack.length === 0) return v;
        const k = stack.pop();
        v = k(v);
      }
    }
    function #{h["suc"]}(n) { return n + 1n; }
    function #{h["pred"]}(n) { return n === 0n ? 0n : n - 1n; }
    export function #{h["data"]}(tag, ...fields) { return { tag: tag, fields: fields }; }
    function #{h["stream"]}(seed, env, step) { return { seed: seed, env: env, step: step }; }
    export function #{h["uncons"]}(s) {
      const #{h["pair"]} = s.step(s.env, s.seed);
      return [#{h["pair"]}[0], { seed: #{h["pair"]}[1], env: s.env, step: s.step }];
    }
    function #{h["qstr"]}(s) {
      const bs = String.fromCharCode(92);
      const q = String.fromCharCode(34);
      let out = q;
      for (const ch of s) {
        const cp = ch.codePointAt(0);
        if (cp === 92) out += bs + bs;
        else if (cp === 34) out += bs + q;
        else if (cp === 10) out += bs + "n";
        else if (cp < 32 || cp === 127) out += bs + "u{" + cp.toString(16) + "}";
        else out += ch;
      }
      return out + q;
    }
    function #{h["scat"]}(a, b) { return { string: a.string + b.string }; }
    function #{h["slen"]}(a) { return BigInt(Array.from(a.string).length); }
    function #{h["seq"]}(a, b) { return a.string === b.string; }
    export function #{h["canon"]}(v) {
      if (typeof v === "bigint") return (v < 0n ? BigInt.asUintN(64, v) : v).toString();
      if (typeof v === "number") return String(v);
      if (v === null) return "tt";
      if (typeof v === "boolean") return v ? "true" : "false";
      if (typeof v === "string") return v;
      if (typeof v === "function") return "fn";
      if (Array.isArray(v)) return "(" + v.map(#{h["canon"]}).join(",") + ")";
      if (typeof Uint8Array === "function" && v instanceof Uint8Array) return #{h["qbyt"]}(v);
      if (v && typeof v === "object") {
        if (Object.keys(v).length === 1 && typeof v.string === "string") return #{h["qstr"]}(v.string);
        if (typeof v.tag === "string" && Array.isArray(v.fields)) {
          if (v.fields.length === 0) return v.tag;
          return v.tag + "(" + v.fields.map(#{h["canon"]}).join(",") + ")";
        }
        if (v.k === "none") return "none";
        if (v.k === "some") return "some(" + #{h["canon"]}(v.v) + ")";
        if (typeof v.step === "function") return "stream";
      }
      return "unknown";
    }
    function #{h["some"]}(v) { return { k: "some", v: v }; }
    function #{h["none"]}() { return { k: "none" }; }
    function #{h["shl8"]}(x, n) { return n < 0n || n >= 8n ? 0 : (x << Number(n)) & 255; }
    function #{h["shr8"]}(x, n) { return n < 0n || n >= 8n ? 0 : x >>> Number(n); }
    function #{h["shl32"]}(x, n) { return n < 0n || n >= 32n ? 0 : (x << Number(n)) >>> 0; }
    function #{h["shr32"]}(x, n) { return n < 0n || n >= 32n ? 0 : x >>> Number(n); }
    function #{h["cadd8"]}(x, y) { const s = x + y; return s < 256 ? #{h["some"]}(s) : #{h["none"]}(); }
    function #{h["cmul8"]}(x, y) { const s = x * y; return s < 256 ? #{h["some"]}(s) : #{h["none"]}(); }
    function #{h["cadd32"]}(x, y) { const s = x + y; return s < 4294967296 ? #{h["some"]}(s) : #{h["none"]}(); }
    function #{h["cmul32"]}(x, y) { const s = x * y; return s < 4294967296 ? #{h["some"]}(s) : #{h["none"]}(); }
    function #{h["csubu"]}(x, y) { return y <= x ? #{h["some"]}(x - y) : #{h["none"]}(); }
    function #{h["divu"]}(x, y) { return y === 0 ? #{h["none"]}() : #{h["some"]}((x / y) >>> 0); }
    function #{h["remu"]}(x, y) { return y === 0 ? #{h["none"]}() : #{h["some"]}(x % y); }
    function #{h["cast8"]}(x) { return typeof x === "bigint" ? Number(BigInt.asUintN(8, x)) : x & 255; }
    function #{h["cast32"]}(x) { return typeof x === "bigint" ? Number(BigInt.asUintN(32, x)) : x >>> 0; }
    function #{h["cast64"]}(x) { return typeof x === "bigint" ? BigInt.asUintN(64, x) : BigInt(x >>> 0); }
    function #{h["res"]}(k, n) { return BigInt.asUintN(64, n); }
    function #{h["add"]}(k, x, y) { return BigInt.asUintN(64, x + y); }
    function #{h["sub"]}(k, x, y) { return BigInt.asUintN(64, x - y); }
    function #{h["mul"]}(k, x, y) { return BigInt.asUintN(64, x * y); }
    function #{h["band"]}(k, x, y) { return BigInt.asUintN(64, x & y); }
    function #{h["bnot"]}(k, x) { return BigInt.asUintN(64, ~x); }
    function #{h["bor"]}(k, x, y) { return BigInt.asUintN(64, x | y); }
    function #{h["bxor"]}(k, x, y) { return BigInt.asUintN(64, x ^ y); }
    function #{h["eq"]}(k, x, y) { return BigInt.asUintN(64, x) === BigInt.asUintN(64, y); }
    function #{h["slt"]}(x, y) {
      const h = #{h["half"]};
      if (x < h && y < h) return x < y;
      if (x >= h && y >= h) return x < y;
      return x >= h;
    }
    function #{h["lt"]}(k, x, y) {
      x = BigInt.asUintN(64, x);
      y = BigInt.asUintN(64, y);
      return k === "i64" ? #{h["slt"]}(x, y) : x < y;
    }
    function #{h["le"]}(k, x, y) { return #{h["eq"]}(k, x, y) || #{h["lt"]}(k, x, y); }
    function #{h["shl"]}(k, x, n) {
      x = BigInt.asUintN(64, x);
      if (n < 0n || n >= 64n) return 0n;
      return BigInt.asUintN(64, x << n);
    }
    function #{h["ashr"]}(x, n) {
      if (n >= 64n) return x < #{h["half"]} ? 0n : #{h["mod"]} - 1n;
      return BigInt.asUintN(64, BigInt.asIntN(64, x) >> n);
    }
    function #{h["shr"]}(k, x, n) {
      x = BigInt.asUintN(64, x);
      if (n < 0n) return 0n;
      if (k === "i64") return #{h["ashr"]}(x, n);
      if (n >= 64n) return 0n;
      return x >> n;
    }
    function #{h["toZ"]}(n) { return BigInt.asIntN(64, n); }
    function #{h["fromZ"]}(z) { return BigInt.asUintN(64, z); }
    function #{h["inRange"]}(z) { return z >= -#{h["half"]} && z <= #{h["half"]} - 1n; }
    function #{h["cadd"]}(k, x, y) {
      if (k === "i64") {
        const z = #{h["toZ"]}(x) + #{h["toZ"]}(y);
        return #{h["inRange"]}(z) ? #{h["some"]}(#{h["fromZ"]}(z)) : #{h["none"]}();
      }
      const s = BigInt.asUintN(64, x) + BigInt.asUintN(64, y);
      return s < #{h["mod"]} ? #{h["some"]}(s) : #{h["none"]}();
    }
    function #{h["csub"]}(k, x, y) {
      if (k === "i64") {
        const z = #{h["toZ"]}(x) - #{h["toZ"]}(y);
        return #{h["inRange"]}(z) ? #{h["some"]}(#{h["fromZ"]}(z)) : #{h["none"]}();
      }
      x = BigInt.asUintN(64, x);
      y = BigInt.asUintN(64, y);
      return y <= x ? #{h["some"]}(x - y) : #{h["none"]}();
    }
    function #{h["cmul"]}(k, x, y) {
      if (k === "i64") {
        const z = #{h["toZ"]}(x) * #{h["toZ"]}(y);
        return #{h["inRange"]}(z) ? #{h["some"]}(#{h["fromZ"]}(z)) : #{h["none"]}();
      }
      const s = BigInt.asUintN(64, x) * BigInt.asUintN(64, y);
      return s < #{h["mod"]} ? #{h["some"]}(s) : #{h["none"]}();
    }
    function #{h["badDiv"]}(k, x, y) {
      y = BigInt.asUintN(64, y);
      if (k === "i64") {
        x = BigInt.asUintN(64, x);
        return y === 0n || (x === #{h["half"]} && y === #{h["mod"]} - 1n);
      }
      return y === 0n;
    }
    function #{h["negBits"]}(n) { return n === 0n ? 0n : #{h["mod"]} - n; }
    function #{h["absBits"]}(n) { return n < #{h["half"]} ? n : #{h["mod"]} - n; }
    function #{h["div"]}(k, x, y) {
      if (#{h["badDiv"]}(k, x, y)) return #{h["none"]}();
      if (k !== "i64") return #{h["some"]}(BigInt.asUintN(64, x) / BigInt.asUintN(64, y));
      x = BigInt.asUintN(64, x);
      y = BigInt.asUintN(64, y);
      const mag = #{h["absBits"]}(x) / #{h["absBits"]}(y);
      const neg = (x >= #{h["half"]}) !== (y >= #{h["half"]});
      return #{h["some"]}(neg ? #{h["negBits"]}(mag) : mag);
    }
    function #{h["rem"]}(k, x, y) {
      if (#{h["badDiv"]}(k, x, y)) return #{h["none"]}();
      if (k !== "i64") return #{h["some"]}(BigInt.asUintN(64, x) % BigInt.asUintN(64, y));
      x = BigInt.asUintN(64, x);
      y = BigInt.asUintN(64, y);
      const mag = #{h["absBits"]}(x) % #{h["absBits"]}(y);
      return #{h["some"]}(x >= #{h["half"]} ? #{h["negBits"]}(mag) : mag);
    }
    function #{h["of"]}(k, n) { return BigInt.asUintN(64, n); }
    function #{h["ton"]}(k, x) { return BigInt.asUintN(64, x); }
    """
    |> String.trim()
    |> Kernel.<>(bytes_runtime(h))
  end

  # A bytes value is a Uint8Array. A view is a subarray of the same
  # buffer. Out of range is a fresh empty array. An empty side of a
  # concatenation is returned as it is.
  defp bytes_runtime(h) do
    """

    function #{h["bcat"]}(a, b) {
      if (a.length === 0) return b;
      if (b.length === 0) return a;
      const out = new Uint8Array(a.length + b.length);
      out.set(a, 0);
      out.set(b, a.length);
      return out;
    }
    function #{h["blen"]}(a) { return BigInt(a.length); }
    function #{h["beq"]}(a, b) {
      if (a.length !== b.length) return false;
      for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
      return true;
    }
    function #{h["bsub"]}(s, off, len) {
      if (off < 0n || len < 0n || off > s.length) return new Uint8Array(0);
      const o = Number(off);
      if (len > s.length - o) return new Uint8Array(0);
      return s.subarray(o, o + Number(len));
    }
    function #{h["bget"]}(s, i) {
      if (i < 0n || i >= s.length) return #{h["none"]}();
      return #{h["some"]}(s[Number(i)]);
    }
    function #{h["btil"]}(s, b) {
      const i = s.indexOf(b);
      if (i < 0) return s;
      return s.subarray(0, i);
    }
    function #{h["baft"]}(s, b) {
      const i = s.indexOf(b);
      if (i < 0) return new Uint8Array(0);
      return s.subarray(i + 1);
    }
    function #{h["sbytes"]}(a) { return new TextEncoder().encode(a.string); }
    function #{h["bunc"]}(s) {
      if (s.length === 0) return #{h["data"]}("nothing");
      return #{h["data"]}("just", [s[0], s.subarray(1)]);
    }
    function #{h["qbyt"]}(a) {
      const bs = String.fromCharCode(92);
      const q = String.fromCharCode(34);
      let out = "b" + q;
      for (let i = 0; i < a.length; i++) {
        const b = a[i];
        if (b === 92) out += bs + bs;
        else if (b === 34) out += bs + q;
        else if (b === 10) out += bs + "n";
        else if (b === 13) out += bs + "r";
        else if (b === 9) out += bs + "t";
        else if (b >= 32 && b <= 126) out += String.fromCharCode(b);
        else out += bs + "x" + b.toString(16).padStart(2, "0");
      }
      return out + q;
    }
    """
  end

  defp dts(compiled, types, book, session, codec, native, host, f32?) do
    h = helper_map()
    ctx = %{types: types, tyvars: %{}}
    {funs, funs_f32?} = dts_funs(compiled, ctx, book)
    {data_dts, data_f32?} = dts_data(book, ctx)
    session_dts = if session, do: session.dts, else: ""
    codec_dts = if codec, do: codec.dts, else: ""
    native_dts = if native, do: native.dts, else: ""
    host_dts = if host, do: host.dts, else: ""
    f32_dts = if f32? or funs_f32? or data_f32?, do: "export type F32 = number;", else: ""

    [
      "// generated by muro — do not edit",
      "// Host image, differential-tested, not verified compilation. This is a host binding, not the book.",
      "// I64 at the host boundary is a signed bigint (BigInt.asIntN(64)).",
      "// -1n is I64 −1. The minimum is -(2n**63n).",
      "// Inside the module, word operations use the unsigned residue.",
      "// U8, U32, and U64 are unsigned (BigInt.asUintN).",
      "// Nat is a bigint. A host passes 4n, not 4.",
      dts_prelude(),
      f32_dts,
      data_dts,
      Enum.join(funs, "\n"),
      "export function #{h.data}(tag: string, ...fields: unknown[]): { readonly tag: string; readonly fields: readonly unknown[] };",
      "export function #{h.uncons}<A>(s: Stream<A>): readonly [A, Stream<A>];",
      "export function #{h.canon}(value: unknown): string;",
      session_dts,
      codec_dts,
      native_dts,
      host_dts,
      ""
    ]
    |> Enum.reject(&(&1 == ""))
    |> Enum.join("\n\n")
  end

  defp dts_prelude do
    """
    export type Nat = bigint;
    export type Unit = null;
    export type U8 = bigint;
    export type U32 = bigint;
    export type U64 = bigint;
    export type I64 = bigint;
    export type WordBool = boolean;
    export type Atom = string;
    export type String = { readonly string: string };
    export type Bytes = Uint8Array;
    export type Slice = Uint8Array;
    export type Opt<T> = { readonly k: "none" } | { readonly k: "some"; readonly v: T };
    export type Pair<A, B> = readonly [A, B];
    export type Stream<A> = {
      readonly seed: unknown;
      readonly env: readonly unknown[];
      readonly step: (env: readonly unknown[], seed: unknown) => readonly [A, unknown];
    };
    """
    |> String.trim()
  end

  defp dts_funs(compiled, ctx, book) do
    {rev, uses_f32?} =
      Enum.reduce(compiled, {[], false}, fn rec, {acc, f32_acc} ->
        case dts_fun(rec, ctx, book) do
          nil -> {acc, f32_acc}
          {line, line_f32?} -> {[line | acc], f32_acc or line_f32?}
        end
      end)

    {Enum.reverse(rev), uses_f32?}
  end

  defp dts_fun(rec, ctx, book) do
    if generated?(rec) or not rec.fun.export do
      nil
    else
      {lays, ret, tparams} =
        case rich_sig(book, rec.fun) do
          %{params: lays, ret: ret, tparams: tparams} ->
            {lays, ret, tparams}

          nil ->
            {
              Enum.map(rec.params, fn {_src, _rn, lay} -> ir_lay_for_dts(lay, ctx.types) end),
              ir_lay_for_dts(rec.fun.ret, ctx.types),
              []
            }
        end

      uses_f32? = Enum.any?([ret | lays], &lay_uses_f32?(&1, ctx.types))
      {write_sig(rec, ctx, lays, ret, tparams), uses_f32?}
    end
  end

  defp ir_lay_for_dts({:data, name, args}, types) when is_list(args) do
    case Map.get(types, name) do
      %{slots: []} ->
        {:data, name}

      %{slots: slots} ->
        picked =
          Enum.map(slots, fn i ->
            case Enum.at(args, i) do
              nil -> :opaque
              arg -> ir_lay_for_dts(arg, types)
            end
          end)

        {:data, name, picked}

      nil ->
        {:data, name}
    end
  end

  defp ir_lay_for_dts({:pair, a, b}, types),
    do: {:pair, ir_lay_for_dts(a, types), ir_lay_for_dts(b, types)}

  defp ir_lay_for_dts({:opt, a}, types), do: {:opt, ir_lay_for_dts(a, types)}
  defp ir_lay_for_dts({:stream, a}, types), do: {:stream, ir_lay_for_dts(a, types)}

  defp ir_lay_for_dts({:fn, a, b}, types),
    do: {:fn, ir_lay_for_dts(a, types), ir_lay_for_dts(b, types)}

  defp ir_lay_for_dts(lay, _types), do: lay

  defp lay_uses_f32?(:f32, _types), do: true
  defp lay_uses_f32?({:pair, a, b}, types), do: lay_uses_f32?(a, types) or lay_uses_f32?(b, types)
  defp lay_uses_f32?({:opt, a}, types), do: lay_uses_f32?(a, types)
  defp lay_uses_f32?({:stream, a}, types), do: lay_uses_f32?(a, types)
  defp lay_uses_f32?({:fn, a, b}, types), do: lay_uses_f32?(a, types) or lay_uses_f32?(b, types)

  defp lay_uses_f32?({:data, name, args}, types) when is_list(args) do
    case Map.get(types, name) do
      %{params: [_ | _] = ps} ->
        args |> Enum.take(length(ps)) |> Enum.any?(&lay_uses_f32?(&1, types))

      _ ->
        false
    end
  end

  defp lay_uses_f32?(_lay, _types), do: false

  # The module drops an erased type parameter. The declaration keeps it,
  # so `length` is `length<A>(xs: List<A>)` and the JavaScript is `length(xs)`.
  # `erased_value` is an erased parameter whose domain is a value. The image
  # drops it. A host wrapper is omitted, because the host has nothing to pass.
  defp rich_sig(book, fun) do
    case find_run(book, fun.name) do
      nil ->
        nil

      d ->
        {lays, ret, tparams, erased} =
          rich_peel(book, [], %{}, MapSet.new(), [], false, d.type, d.body)

        if length(lays) == length(fun.params) do
          %{params: lays, ret: ret, tparams: tparams, erased_value: erased}
        else
          nil
        end
    end
  end

  @doc false
  # Layouts of one exported run, with type parameters spelled the way the
  # image declaration spells them. `nil` when the declaration and the image
  # arity disagree.
  def host_sig(book, fun, types) when is_list(book) and is_map(fun) and is_map(types) do
    case rich_sig(book, fun) do
      nil ->
        nil

      %{params: lays, ret: ret, tparams: tparams, erased_value: erased} ->
        reserved = types |> Map.values() |> MapSet.new(& &1.spell)
        %{lays: lays, ret: ret, generics: spell_params(tparams, reserved), erased: erased}
    end
  end

  defp find_run(book, name) do
    Enum.find(book, fn d ->
      Map.get(d, :kind, :def) == :def and Map.get(d, :mode) == :run and d.name == name and
        Map.has_key?(d, :type) and Map.has_key?(d, :body)
    end)
  end

  defp rich_peel(
         book,
         declared,
         tscope,
         bound,
         acc,
         erased,
         {:pi, q, a, x, b},
         {:lam, q2, _, _, body}
       ) do
    if q == :erased or q2 == :erased do
      {next_declared, next_tscope, next_bound} = rich_bind(declared, tscope, bound, q, a, x)

      rich_peel(
        book,
        next_declared,
        next_tscope,
        next_bound,
        acc,
        erased or value_erasure?(q, a) or value_erasure?(q2, a),
        b,
        body
      )
    else
      lay = rough_lay_in_scope(book, a, tscope, bound)
      {next_tscope, next_bound} = rich_bind_non_generic(tscope, bound, x)
      rich_peel(book, declared, next_tscope, next_bound, acc ++ [lay], erased, b, body)
    end
  end

  defp rich_peel(book, declared, tscope, bound, acc, erased, {:pi, :erased, a, x, b}, body) do
    {next_declared, next_tscope, next_bound} = rich_bind(declared, tscope, bound, :erased, a, x)

    rich_peel(
      book,
      next_declared,
      next_tscope,
      next_bound,
      acc,
      erased or value_erasure?(:erased, a),
      b,
      body
    )
  end

  defp rich_peel(book, declared, tscope, bound, acc, erased, {:pi, _q, a, x, b}, body) do
    lay = rough_lay_in_scope(book, a, tscope, bound)
    {next_tscope, next_bound} = rich_bind_non_generic(tscope, bound, x)
    rich_peel(book, declared, next_tscope, next_bound, acc ++ [lay], erased, b, body)
  end

  defp rich_peel(book, declared, tscope, bound, acc, erased, ty, _body) do
    {acc, rough_lay_in_scope(book, ty, tscope, bound), declared, erased}
  end

  defp rough_lay_in_scope(book, ty, tscope, bound) do
    tyvars = MapSet.new(Map.keys(tscope))
    remap_tyvars(rough_lay(book, ty, tyvars, bound), tscope)
  end

  defp remap_tyvars({:tyvar, name}, tscope), do: {:tyvar, Map.get(tscope, name, name)}
  defp remap_tyvars({:opt, a}, tscope), do: {:opt, remap_tyvars(a, tscope)}

  defp remap_tyvars({:pair, a, b}, tscope),
    do: {:pair, remap_tyvars(a, tscope), remap_tyvars(b, tscope)}

  defp remap_tyvars({:fn, a, b}, tscope),
    do: {:fn, remap_tyvars(a, tscope), remap_tyvars(b, tscope)}

  defp remap_tyvars({:stream, a}, tscope), do: {:stream, remap_tyvars(a, tscope)}

  defp remap_tyvars({:data, name, args}, tscope),
    do: {:data, name, Enum.map(args, &remap_tyvars(&1, tscope))}

  defp remap_tyvars(lay, _tscope), do: lay

  defp value_erasure?(q, domain), do: q == :erased and domain != :typ

  defp rich_bind(declared, tscope, bound, :erased, :typ, name)
       when is_binary(name) and name != "_" do
    used = MapSet.new(declared, &elem(&1, 0))
    key = fresh_tparam_key(name, used)
    {declared ++ [{key, name}], Map.put(tscope, name, key), MapSet.delete(bound, name)}
  end

  defp rich_bind(declared, tscope, bound, _q, _ty, name) do
    {next_tscope, next_bound} = rich_bind_non_generic(tscope, bound, name)
    {declared, next_tscope, next_bound}
  end

  defp rich_bind_non_generic(tscope, bound, name) when is_binary(name) and name != "_" do
    {Map.delete(tscope, name), MapSet.put(bound, name)}
  end

  defp rich_bind_non_generic(tscope, bound, _name), do: {tscope, bound}

  defp fresh_tparam_key(name, used) do
    if MapSet.member?(used, name), do: fresh_tparam_key(name, 2, used), else: name
  end

  defp fresh_tparam_key(name, n, used) do
    cand = "#{name}##{n}"
    if MapSet.member?(used, cand), do: fresh_tparam_key(name, n + 1, used), else: cand
  end

  defp write_sig(rec, ctx, lays, ret, tparams) do
    pairs = spell_params(tparams, reserved_types(ctx))
    ctx = %{ctx | tyvars: Map.new(pairs)}

    params =
      rec.params
      |> Enum.zip(lays)
      |> Enum.map_join(", ", fn {{_src, rn, _lay}, lay} ->
        "#{rn}: #{render_lay(lay, ctx)}"
      end)

    "export function #{rec.name}#{angle_params(pairs)}(#{params}): #{render_lay(ret, ctx)};"
  end

  defp dts_data(book, ctx) do
    {decls, uses_f32?} =
      book
      |> Enum.filter(&(Map.get(&1, :kind) == :data))
      |> Enum.map_reduce(false, fn d, f32_acc ->
        info = Map.fetch!(ctx.types, d.name)
        pairs = spell_params(info.params, reserved_types(ctx))
        head = info.spell <> angle_params(pairs)
        field_ctx = %{ctx | tyvars: Map.new(pairs)}
        tparams = MapSet.new(info.params)

        if d.ctors == [] do
          {"export type #{head} = never;", f32_acc}
        else
          {ctors, ctor_f32?} =
            Enum.map_reduce(d.ctors, f32_acc, fn c, c_acc ->
              lays = field_lays(book, c.type, tparams)
              fields = Enum.map_join(lays, ", ", &render_lay(&1, field_ctx))
              has_f32? = c_acc or Enum.any?(lays, &lay_uses_f32?(&1, ctx.types))

              {"  | { readonly tag: #{js_str(c.name)}; readonly fields: readonly [#{fields}] }",
               has_f32?}
            end)

          {"export type #{head} =\n#{Enum.join(ctors, "\n")};", ctor_f32?}
        end
      end)

    {Enum.join(decls, "\n\n"), uses_f32?}
  end

  defp data_types(book) do
    book
    |> Enum.filter(&(Map.get(&1, :kind) == :data))
    |> Enum.reduce({%{}, MapSet.new()}, fn d, {map, used} ->
      {rn, used} = Name.claim(type_spell(d.name), used)
      info = %{spell: rn, params: type_param_names(d), slots: type_param_slots(d)}
      {Map.put(map, d.name, info), used}
    end)
    |> elem(0)
  end

  defp type_param_names(d) do
    d
    |> Map.get(:params, [])
    |> Enum.flat_map(fn
      {_q, name, :typ} when is_binary(name) -> [name]
      _ -> []
    end)
  end

  # A parameter spelling must not hide a data alias (`List` as a parameter
  # would capture the `List<…>` in that alias's body).
  defp spell_params(names, reserved) do
    {pairs, _used} =
      Enum.map_reduce(names, reserved, fn
        {key, name}, used ->
          {spelled, used} = Name.claim(type_spell(name), used)
          {{key, spelled}, used}

        name, used ->
          {spelled, used} = Name.claim(type_spell(name), used)
          {{name, spelled}, used}
      end)

    pairs
  end

  defp reserved_types(ctx) do
    ctx.types
    |> Map.values()
    |> MapSet.new(& &1.spell)
  end

  defp angle_params([]), do: ""
  defp angle_params(pairs), do: "<" <> Enum.map_join(pairs, ", ", &elem(&1, 1)) <> ">"

  defp field_lays(book, ty, tparams), do: field_lays(book, ty, tparams, MapSet.new(), [])

  defp field_lays(book, {:pi, q, a, x, b}, tparams, bound, acc) do
    {next_tparams, next_bound} = bind_rough(tparams, bound, x)

    if IR.erased_qty?(q) do
      field_lays(book, b, next_tparams, next_bound, acc)
    else
      field_lays(book, b, next_tparams, next_bound, acc ++ [rough_lay(book, a, tparams, bound)])
    end
  end

  defp field_lays(_book, _ty, _tparams, _bound, acc), do: acc

  defp rough_lay(book, ty, tparams, bound) do
    case spine(ty, []) do
      {head, []} -> rough_form(book, head, tparams, bound)
      {head, args} -> rough_applied(book, head, args, tparams, bound)
    end
  end

  defp spine({:app, f, a}, acc), do: spine(f, [a | acc])
  defp spine(head, acc), do: {head, acc}

  defp apply_head(head, args), do: Enum.reduce(args, head, fn a, f -> {:app, f, a} end)

  defp rough_applied(book, {:ann, e, _}, args, tparams, bound),
    do: rough_applied(book, e, args, tparams, bound)

  defp rough_applied(book, {:rwt, _, _, _, t}, args, tparams, bound),
    do: rough_applied(book, t, args, tparams, bound)

  defp rough_applied(book, {:rwt, _, _, t}, args, tparams, bound),
    do: rough_applied(book, t, args, tparams, bound)

  defp rough_applied(book, {:var, name}, args, tparams, bound),
    do: var_lay(book, :var, name, args, tparams, bound)

  defp rough_applied(book, {:def, name}, args, tparams, bound),
    do: var_lay(book, :def, name, args, tparams, bound)

  defp rough_applied(book, head, args, tparams, bound) do
    reduce_decl(book, apply_head(head, args), tparams, bound)
  end

  defp rough_form(_book, :nat, _tparams, _bound), do: :nat
  defp rough_form(_book, :unit, _tparams, _bound), do: :unit
  defp rough_form(_book, :i64, _tparams, _bound), do: :i64
  defp rough_form(_book, :f32ty, _tparams, _bound), do: :f32
  defp rough_form(_book, :atom, _tparams, _bound), do: {:data, "Atom"}
  defp rough_form(_book, :string, _tparams, _bound), do: :string
  defp rough_form(_book, :bytes, _tparams, _bound), do: :bytes
  defp rough_form(_book, :slice, _tparams, _bound), do: :slice

  defp rough_form(_book, {:word, {:ty, k}, []}, _tparams, _bound) when k in [:u8, :u32, :u64],
    do: k

  defp rough_form(_book, {:word, :bool, []}, _tparams, _bound), do: :wbool
  defp rough_form(_book, {:word, {:optk, k}, []}, _tparams, _bound), do: {:opt, rough_word(k)}

  defp rough_form(book, {:word, :opt, [a]}, tparams, bound),
    do: {:opt, rough_lay(book, a, tparams, bound)}

  defp rough_form(book, {:var, name}, tparams, bound),
    do: var_lay(book, :var, name, [], tparams, bound)

  defp rough_form(book, {:def, name}, tparams, bound),
    do: var_lay(book, :def, name, [], tparams, bound)

  defp rough_form(book, {:ann, e, _}, tparams, bound), do: rough_lay(book, e, tparams, bound)

  defp rough_form(book, {:rwt, _, _, _, t}, tparams, bound),
    do: rough_lay(book, t, tparams, bound)

  defp rough_form(book, {:rwt, _, _, t}, tparams, bound), do: rough_lay(book, t, tparams, bound)

  defp rough_form(book, {:prod, a, b}, tparams, bound) do
    {:pair, rough_lay(book, a, tparams, bound), rough_lay(book, b, tparams, bound)}
  end

  defp rough_form(book, {:pi, q, a, x, b}, tparams, bound) do
    {next_tparams, next_bound} = bind_rough(tparams, bound, x)

    if IR.erased_qty?(q) do
      rough_lay(book, b, next_tparams, next_bound)
    else
      {:fn, rough_lay(book, a, tparams, bound), rough_lay(book, b, next_tparams, next_bound)}
    end
  end

  defp rough_form(book, {:stream, a}, tparams, bound),
    do: {:stream, rough_lay(book, a, tparams, bound)}

  defp rough_form(book, ty, tparams, bound) do
    cond do
      reducible_form?(ty) ->
        reduce_decl(book, ty, tparams, bound)

      match?({:ok, _}, stream_nu_elem(ty)) ->
        {:ok, a} = stream_nu_elem(ty)
        {next_tparams, next_bound} = nu_rough_scope(ty, tparams, bound)
        {:stream, rough_lay(book, a, next_tparams, next_bound)}

      true ->
        :opaque
    end
  end

  defp bind_rough(tparams, bound, x) when is_binary(x) and x != "_" do
    {MapSet.delete(tparams, x), MapSet.put(bound, x)}
  end

  defp bind_rough(tparams, bound, _x), do: {tparams, bound}

  defp nu_rough_scope({:nu, x, _body}, tparams, bound), do: bind_rough(tparams, bound, x)
  defp nu_rough_scope(_ty, tparams, bound), do: {tparams, bound}

  # Not a source spelling. `to_db` keeps it as a def, and reduction does
  # not unfold it, so it stays distinct from a global spec.
  @param_mark " muro__param:"

  # A sort-Type parameter stays its name. An index is not a parameter:
  # `Vec A n` is `Vec<A>`, and `List Nat` is `List<Nat>`. A spec alias
  # of a parameter is reduced first, so `Id A` is that parameter.
  # A `{:def, name}` is a global spec. Reduction marks the parameter
  # first, so a def that shares the parameter's spelling is not that
  # parameter.
  defp var_lay(_book, kind, @param_mark <> orig, [], _tparams, _bound) when kind in [:var, :def],
    do: {:tyvar, orig}

  defp var_lay(_book, kind, @param_mark <> _orig, _args, _tparams, _bound)
       when kind in [:var, :def],
       do: :opaque

  defp var_lay(_book, :var, i, _args, _tparams, _bound) when is_integer(i), do: :opaque

  defp var_lay(book, :var, name, [], tparams, bound) do
    cond do
      MapSet.member?(bound, name) -> :opaque
      MapSet.member?(tparams, name) -> {:tyvar, name}
      true -> decl_global(book, :var, name, [], tparams, bound)
    end
  end

  defp var_lay(book, :var, name, args, tparams, bound) do
    if MapSet.member?(bound, name) or MapSet.member?(tparams, name) do
      reduce_decl(book, apply_head({:var, name}, args), tparams, bound)
    else
      decl_global(book, :var, name, args, tparams, bound)
    end
  end

  defp var_lay(book, :def, name, args, tparams, bound),
    do: decl_global(book, :def, name, args, tparams, bound)

  defp decl_global(book, kind, name, args, tparams, bound) do
    case data_decl(book, name) do
      nil ->
        reduce_decl(book, apply_head({kind, name}, args), tparams, bound)

      d ->
        apply_data(book, d, args, tparams, bound)
    end
  end

  # Name the reduced field. `Id A` on `Box A` is the parameter `A`, and
  # `Id U8` is `U8`. A term that does not reduce keeps a `U8` or `U32`
  # layout when it has one, and `unknown` otherwise.
  # The parameter is marked before `to_db`, which would otherwise write
  # both the parameter and a global spec of the same spelling as `{:def, name}`.
  defp reduce_decl(book, ty, tparams, bound) do
    case field_depth_enter() do
      :overflow ->
        :opaque

      :ok ->
        try do
          ty = strip_ty(ty)
          marked = if db_term?(ty), do: ty, else: mark_params(ty, tparams, bound)
          reduced = strip_ty(boundary_whnf(marked, book))

          if canon_ty(reduced) == canon_ty(marked) do
            lay = small_layout(marked, book, MapSet.new())

            if has_small?(lay, book),
              do: lay,
              else: decl_param(unmark_params(reduced, tparams), tparams)
          else
            restored = unmark_params(reduced, tparams)

            # Pass `reduced` (still marked) to `rough_lay` so reduced de Bruijn
            # binder hints (like `Π (-A : Type) → ...`) cannot shadow outer
            # `tparams`, while passing `restored` to `reveal_reduced`.
            reveal_reduced(
              seal_decl(rough_lay(book, reduced, tparams, bound), book),
              restored,
              book
            )
          end
        after
          field_depth_leave()
        end
    end
  end

  defp mark_params(ty, tparams, stuck) do
    if MapSet.size(tparams) == 0 and MapSet.size(stuck) == 0 do
      ty
    else
      tmap = Map.new(tparams, fn name -> {name, {:var, @param_mark <> name}} end)
      smap = Map.new(stuck, fn name -> {name, {:var, @stuck_ty}} end)
      Muro.Ast.subst_named(ty, Map.merge(tmap, smap))
    end
  end

  defp unmark_params(ty, tparams) do
    if MapSet.size(tparams) == 0, do: ty, else: unmark_free(ty, tparams)
  end

  defp unmark_free({:var, name}, tparams) when is_binary(name),
    do: restore_mark(:var, name, tparams)

  defp unmark_free({:def, name}, tparams) when is_binary(name),
    do: restore_mark(:def, name, tparams)

  defp unmark_free(t, tparams) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&unmark_free(&1, tparams)) |> List.to_tuple()
  end

  defp unmark_free(t, tparams) when is_list(t), do: Enum.map(t, &unmark_free(&1, tparams))
  defp unmark_free(t, _tparams), do: t

  # A marker is the parameter, whichever head reduction left. Any other
  # name keeps the head it arrived with, so a global def stays a def.
  defp restore_mark(kind, name, tparams) do
    if String.starts_with?(name, @param_mark) do
      orig = String.replace_prefix(name, @param_mark, "")
      if MapSet.member?(tparams, orig), do: {:var, orig}, else: {kind, name}
    else
      {kind, name}
    end
  end

  # A parameter and a `U8` or `U32` are named. `U64`, `I64`, `Nat`, and
  # `String` stay `unknown`: they are already host bigints, or the
  # declaration has no name for them. A pair keeps a component that is
  # named and drops one that is not, so `A × U32` is `Pair<A, U32>`.
  defp seal_decl(lay, book) do
    sealed = seal_lay(lay, book)
    if decl_visible?(sealed, book), do: sealed, else: :opaque
  end

  defp seal_lay(k, _book) when k in [:nat, :i64, :u64, :string, :unit, :bytes, :slice, :wbool],
    do: :opaque

  defp seal_lay({:data, "Atom"}, _book), do: :opaque
  defp seal_lay({:opt, a}, book), do: join_opt(seal_lay(a, book))
  defp seal_lay({:pair, a, b}, book), do: join_pair(seal_lay(a, book), seal_lay(b, book))
  defp seal_lay({:fn, a, b}, book), do: join_fn(seal_lay(a, book), seal_lay(b, book))
  defp seal_lay({:stream, a}, book), do: join_stream(seal_lay(a, book))

  defp seal_lay({:data, name, args}, book) when is_binary(name) and is_list(args) do
    {:data, name, Enum.map(args, &seal_lay(&1, book))}
  end

  defp seal_lay(lay, _book), do: lay

  defp decl_visible?(:u8, _book), do: true
  defp decl_visible?(:u32, _book), do: true
  defp decl_visible?({:tyvar, name}, _book) when is_binary(name), do: true
  defp decl_visible?({:opt, a}, book), do: decl_visible?(a, book)
  defp decl_visible?({:pair, a, b}, book), do: decl_visible?(a, book) or decl_visible?(b, book)
  defp decl_visible?({:fn, a, b}, book), do: decl_visible?(a, book) or decl_visible?(b, book)
  defp decl_visible?({:stream, a}, book), do: decl_visible?(a, book)

  defp decl_visible?({:data, name, args}, book) when is_binary(name) and is_list(args) do
    Enum.any?(args, &decl_visible?(&1, book)) or data_has_small?(name, args, book, MapSet.new())
  end

  defp decl_visible?({:data, name}, book) when is_binary(name) do
    data_has_small?(name, [], book, MapSet.new())
  end

  defp decl_visible?(_lay, _book), do: false

  # A var in `tparams` is the parameter. A def of that spelling is the
  # global spec, which reduction would have unfolded when it has a body.
  defp decl_param(ty, tparams) do
    case spine(strip_ty(ty), []) do
      {{:var, name}, []} when is_binary(name) ->
        if MapSet.member?(tparams, name), do: {:tyvar, name}, else: :opaque

      _ ->
        :opaque
    end
  end

  defp apply_data(book, d, args, tparams, bound) do
    slots = type_param_slots(d)

    if slots == [] do
      {:data, d.name}
    else
      lays =
        Enum.map(slots, fn i ->
          case Enum.at(args, i) do
            nil -> :opaque
            arg -> rough_lay(book, arg, tparams, bound)
          end
        end)

      {:data, d.name, lays}
    end
  end

  defp type_param_slots(d) do
    d
    |> Map.get(:params, [])
    |> Enum.with_index()
    |> Enum.flat_map(fn
      {{_q, _name, :typ}, i} -> [i]
      _ -> []
    end)
  end

  defp data_decl(book, name) do
    Enum.find(book, &(Map.get(&1, :kind) == :data and &1.name == name))
  end

  defp rough_word(k) when k in [:u8, :u32, :u64, :i64], do: k
  defp rough_word(_), do: :opaque

  defp render_lay(lay, ctx), do: render_lay(lay, ctx, false)

  defp render_lay(:nat, _ctx, _nested), do: "Nat"
  defp render_lay(:unit, _ctx, _nested), do: "Unit"
  defp render_lay(:u8, _ctx, _nested), do: "U8"
  defp render_lay(:u32, _ctx, _nested), do: "U32"
  defp render_lay(:u64, _ctx, _nested), do: "U64"
  defp render_lay(:i64, _ctx, _nested), do: "I64"
  defp render_lay(:f32, _ctx, _nested), do: "F32"
  defp render_lay(:wbool, _ctx, _nested), do: "WordBool"
  defp render_lay(:opaque, _ctx, _nested), do: "unknown"
  defp render_lay(:never, _ctx, _nested), do: "never"
  defp render_lay({:data, "Atom"}, _ctx, _nested), do: "Atom"
  defp render_lay(:string, _ctx, _nested), do: "String"
  defp render_lay(:bytes, _ctx, _nested), do: "Bytes"
  defp render_lay(:slice, _ctx, _nested), do: "Slice"
  defp render_lay({:tyvar, name}, ctx, _nested), do: Map.get(ctx.tyvars, name, type_spell(name))

  defp render_lay({:data, name, args}, ctx, _nested) do
    case Map.get(ctx.types, name) do
      %{spell: spell, params: []} ->
        spell

      %{spell: spell, params: ps} ->
        shown =
          args
          |> Enum.take(length(ps))
          |> then(fn xs -> xs ++ List.duplicate(:opaque, max(length(ps) - length(xs), 0)) end)

        inner = Enum.map_join(shown, ", ", &render_lay(&1, ctx, true))
        "#{spell}<#{inner}>"

      nil ->
        "unknown"
    end
  end

  defp render_lay({:data, name}, ctx, _nested) do
    case Map.get(ctx.types, name) do
      %{spell: spell, params: []} ->
        spell

      %{spell: spell, params: ps} ->
        "#{spell}<#{Enum.map_join(ps, ", ", fn _ -> "unknown" end)}>"

      nil ->
        "unknown"
    end
  end

  defp render_lay({:pair, a, b}, ctx, _nested) do
    "Pair<#{render_lay(a, ctx, true)}, #{render_lay(b, ctx, true)}>"
  end

  defp render_lay({:opt, a}, ctx, _nested), do: "Opt<#{render_lay(a, ctx, true)}>"
  defp render_lay({:stream, a}, ctx, _nested), do: "Stream<#{render_lay(a, ctx, true)}>"

  defp render_lay({:fn, a, b}, ctx, nested) do
    text = "(arg: #{render_lay(a, ctx, true)}) => #{render_lay(b, ctx, true)}"
    if nested, do: "(" <> text <> ")", else: text
  end

  defp render_lay(_lay, _ctx, _nested), do: "unknown"
end
