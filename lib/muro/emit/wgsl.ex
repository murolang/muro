defmodule Muro.Emit.Wgsl do
  @moduledoc """
  WGSL compute kernels for the scalar U32 and U8 fragment of `std:gpu`.

  A run whose body is `gmap`, `gzip`, `ggen`, `ggather`, `greduce`, or
  `gscan` of a scalar `U32` or `U8` expression becomes one compute
  shader. `gmap`, `gzip`, `ggen`, `ggatherf`, and `gfold2` do the same
  for a scalar `F32` expression: storage is `array<f32>`, and a literal
  is `bitcast<f32>` of the stored bits. `gfold2` is a sequential loop
  from `j = 0` to `n - 1`. A lambda applied to values in that step,
  including a fully applied curried lambda and a lambda under an
  operator, and a pair `let`, are WGSL lets, so the right hand side is
  computed once. Each argument of one curried spine is compiled in the
  environment outside those binders, and the body is compiled after the
  binders are installed. A later argument that mentions a name an earlier
  binder shadows reads the outer binding. Sibling lets take distinct
  names. A let that would hide a predeclared WGSL name is freshened.
  Element kernels still inline a pair `let`. Scalar uniform fields that
  would share a name are freshened in source order, and each scalar
  reads its own word.
  `greduce` and `gscan` of `F32` are refused. `gscan8`
  stays `U8`. The host crate (`Muro.Emit.WgslHost`) binds that shader
  to the `device` session. Anything outside the fragment is a comment
  that names the definition and the reason. It is not approximated.
  The emitted text is trusted generated code, covered by emit tests.
  There is no verified compilation.

  Workgroup size is 64. Reduce and scan are the tree schedules proved
  in `Muro.Gpu`: `op(left, right)`, right-padding with the monoid
  identity, Hillis-Steele inside a tile, then an exclusive prefix of
  the tile sums added on the left. The linear index is
  `muro_g * 64 + lid.x`, with `muro_g` rebuilt from a two-dimensional
  dispatch. The length guard is `muro_ix >= n`. A sub-32-bit monoid
  masks every combine. A shift at or past the width yields the guarded
  value, which WGSL's masked shift does not. Inlining gives every
  binder of a cloned callee a fresh name and rewrites only the uses
  that binder owns. A free name stays the definition it named where
  the helper was written.

  `emit_schedule_for_test/2` is the test entry for a non-commutative
  operator. It is not a language rule and not a kernel of any book.
  """

  alias Muro.Emit.Rust.Session
  alias Muro.Emit.WgslHost

  @wg 64
  @max_groups 65_535
  @capture_reason "capture is outside the U32 fragment"
  @combinators ~w(gmap gzip ggen ggather ggatherf gfold2 greduce gscan gscan8)
  # F32 is admitted only through these. greduce and gscan still refuse it by name.
  # gfold2 is sequential, so the order is the loop index, not a tree.
  @f32_forms ~w(gmap gzip ggen ggatherf gfold2 greduce gscan)

  @trust "// The WGSL backend is trusted generated code, covered by emit tests. There is no verified compilation."

  # Binders of `Muro.Ast` named FOAS. The domain of a lambda or a pi is
  # outside the binder. A new tuple tag in that type must be classified
  # in `binder_classes/0` or the capture test fails.
  @binder_tags ~w(lam pi letp nu mnat mdata mwbool mopt memp munit rwt matom pathp plam coe hcom)a

  @open_tags ~w(
    var nat su app idt papp def ann prod pair stream always bisim unf ucons
    trunc tinc tsquash trec quot qcls qeq qsquash qind pdiscr
    atom slit scat slen seq blit bcat blen beq xlen xeq bsub bget
    aget bunc bfold afold sbytes btil baft bufty withbuf buflen bufget
    bufset bufswap tensor addi muli addt toi64 packi word f32 hole
  )a

  @doc """
  The shader text of every run, refused runs as comments, then the
  Rust session image. `{:ok, text}`.
  """
  def render(book, stem) when is_list(book) and is_binary(stem) do
    body = book |> kernels() |> Enum.map_join("\n", &image/1)
    text = body <> "\n" <> Session.render(book, stem)
    {:ok, ensure_trust(text)}
  end

  @doc false
  def trust_line, do: @trust

  defp ensure_trust(text) do
    if String.contains?(text, @trust), do: text, else: @trust <> "\n" <> text
  end

  defp stamp(text), do: @trust <> "\n" <> text

  @doc """
  Write `DIR/kernels/<name>.wgsl` and a wgpu crate at `DIR`.
  Refused runs are comments in `src/lib.rs`, not shader files.
  """
  def write(book, stem, dir, opts \\ [])
      when is_list(book) and is_binary(stem) and is_binary(dir) and is_list(opts) do
    ks = kernels(book, opts)
    kdir = Path.join(dir, "kernels")
    File.mkdir_p!(kdir)
    src = Path.join(dir, "src")
    File.mkdir_p!(src)

    paths =
      for %{status: :ok, name: name, wgsl: wgsl} = k <- ks do
        path = Path.join(kdir, name <> ".wgsl")
        File.write!(path, wgsl)

        vm_wgsl_paths =
          case Map.get(k, :wgsl_vm) do
            vm_src when is_binary(vm_src) ->
              vm_path = Path.join(kdir, name <> "_vm.wgsl")
              File.write!(vm_path, vm_src)
              [vm_path]

            _ ->
              []
          end

        bc_paths =
          case Map.get(k, :vm_bc) do
            words when is_list(words) and words != [] ->
              bc_path = Path.join(kdir, name <> ".bc")
              bc_bytes = for w <- words, into: <<>>, do: <<w::little-unsigned-32>>
              File.write!(bc_path, bc_bytes)
              [bc_path]

            _ ->
              []
          end

        add_paths =
          case k.wgsl_add do
            nil ->
              []

            add ->
              extra = Path.join(kdir, name <> "_add.wgsl")
              File.write!(extra, add)
              [extra]
          end

        [path] ++ vm_wgsl_paths ++ bc_paths ++ add_paths
      end
      |> List.flatten()

    cargo = Path.join(dir, "Cargo.toml")
    lib = Path.join(src, "lib.rs")
    File.write!(cargo, WgslHost.cargo(stem))
    File.write!(lib, WgslHost.lib(book, stem, ks))
    {:ok, [cargo, lib | paths]}
  end

  @doc false
  # The reduce and scan shaders for an operator that is not a `wlaw`
  # monoid. `op_fn` is a WGSL function named `op`. `identity` is a u32
  # literal such as `0u`. Tests use this for argument order. It does
  # not extend the fragment.
  def emit_schedule_for_test(op_fn, identity)
      when is_binary(op_fn) and is_binary(identity) do
    unless identity =~ ~r/^[0-9]+u$/ do
      raise ArgumentError, "wgsl schedule identity must be a u32 literal such as 0u"
    end

    {tile, add} = scan_parts("schedule_test", op_fn, identity, :u32, %{shr: false, shl: false})

    %{
      reduce: reduce_shader("schedule_test", op_fn, identity, :u32, %{shr: false, shl: false}),
      scan: tile <> "\n" <> add,
      scan_tile: tile,
      scan_add: add
    }
  end

  @doc false
  # Tuple tags of `Muro.Ast` named, each `:binder` or `:open`.
  # `:binder` is capture-avoiding. `:open` is walked as a tuple.
  def binder_classes do
    Map.merge(
      Map.new(@binder_tags, &{&1, :binder}),
      Map.new(@open_tags, &{&1, :open})
    )
  end

  @doc false
  def subst_for_test(term, name, arg) when is_binary(name) do
    subst(term, name, arg)
  end

  @doc false
  def resolve_len_for_test(term, scope) when is_map(scope) do
    resolve_len(term, scope)
  end

  @doc false
  # `{:ok, term, env}`, `:error`, or `{:error, reason}`. One clone.
  def inline_for_test(body, args, env) when is_list(args) and is_map(env) do
    beta(body, args, env)
  end

  @doc false
  def kernels(book, opts \\ []) when is_list(book) and is_list(opts) do
    defs = Map.new(Muro.Emit.run_defs(book), &{&1.name, &1})

    book
    |> Muro.Emit.run_defs()
    |> Enum.map(&classify(&1, defs, book, opts))
  end

  defp image(%{status: :refused, name: name, reason: reason}) do
    "// refused #{one(name)}: #{one(reason)}"
  end

  defp image(%{status: :ok, name: name, wgsl: wgsl, wgsl_add: add} = k) do
    extra_add = if add, do: "\n" <> add, else: ""

    extra_vm =
      case Map.get(k, :wgsl_vm) do
        vm when is_binary(vm) -> "\n" <> vm
        _ -> ""
      end

    "// kernel #{one(name)}\n#{wgsl}#{extra_add}#{extra_vm}"
  end

  defp one(s), do: s |> to_string() |> String.replace(~r/\s+/, " ") |> String.trim()

  # ---------------------------------------------------------------------
  # One run.
  # ---------------------------------------------------------------------

  # Scalar F32 stays "F32 is outside the U32 fragment" unless the body is
  # an element combinator or gfold2. That path emits gmap, gzip, ggen,
  # ggatherf, and gfold2, and spec names the greduce and gscan refusals.
  # Tensor, addt, and the other machine forms are still refused here.
  # Element combinators (gmap, gzip, ggen) using U64/I64, divi/remi,
  # non-recursive data structs, or tail-recursive Nat loops fall through
  # to `Muro.Emit.Wgsl.Structured`.
  defp classify(defn, defs, book, opts) do
    name = defn.name
    reason = forbidden(defn.type) || forbidden(defn.body)
    force_vm? = Keyword.get(opts, :force_vm, false)

    cond do
      force_vm? and structured_candidate?(defn, defs) ->
        case Muro.Emit.Wgsl.Structured.build(defn, book, opts) do
          {:ok, kernel} -> kernel
          {:error, {:arena_error, msg}} -> refused(name, msg)
          {:error, msg} -> refused(name, msg)
        end

      reason == nil ->
        finish(defn, defs, book, opts)

      f32_pass?(defn, defs) ->
        finish(defn, defs, book, opts)

      structured_candidate?(defn, defs) ->
        case Muro.Emit.Wgsl.Structured.build(defn, book, opts) do
          {:ok, kernel} -> kernel
          {:error, {:arena_error, msg}} -> refused(name, msg)
          {:error, _} -> refused(name, reason)
        end

      true ->
        refused(name, reason)
    end
  end

  defp finish(defn, defs, book, opts) do
    case build(defn, defs) do
      {:ok, kernel} ->
        kernel

      {:error, reason} ->
        if structured_candidate?(defn, defs) do
          case Muro.Emit.Wgsl.Structured.build(defn, book, opts) do
            {:ok, kernel} -> kernel
            {:error, {:arena_error, msg}} -> refused(defn.name, msg)
            {:error, _} -> refused(defn.name, reason)
          end
        else
          refused(defn.name, reason)
        end
    end
  end

  defp structured_candidate?(defn, defs) do
    {_, body} = lams(defn.body)

    case root_form(body, defs, [defn.name]) do
      {:ok, comb, _} when comb in ~w(gmap gzip ggen) -> true
      _ -> false
    end
  end

  defp f32_pass?(defn, defs) do
    (forbidden(defn.type) || forbidden(defn.body)) == "F32 is outside the U32 fragment" and
      not hard_forbidden?(defn.type) and not hard_forbidden?(defn.body) and
      f32_combinator?(defn, defs)
  end

  defp f32_combinator?(defn, defs) do
    {_, body} = lams(defn.body)

    case root_form(body, defs, [defn.name]) do
      {:ok, name, _} -> name in @f32_forms
      _ -> false
    end
  end

  defp refused(name, reason), do: %{status: :refused, name: name, reason: reason, wgsl: nil}

  defp build(defn, defs) do
    {params, body} = lams(defn.body)

    case root_form(body, defs, [defn.name]) do
      {:ok, comb, args} ->
        assemble(defn.name, params, comb, args, defs)

      {:error, "recursion is outside the U32 fragment"} = err ->
        err

      {:error, _} ->
        if mentions?(defn.name, body) do
          {:error, "recursion is outside the U32 fragment"}
        else
          {:error, "not a combinator kernel"}
        end
    end
  end

  defp assemble(name, params, comb, args, defs) do
    with {:ok, spec} <- spec(comb, args, defs),
         {:ok, host} <- host_params(params, spec),
         {:ok, wgsl, wgsl_add} <- shader(name, spec, host, defs) do
      {:ok,
       Map.merge(host, %{
         status: :ok,
         name: name,
         reason: nil,
         wgsl: wgsl,
         wgsl_add: wgsl_add,
         spec: spec
       })}
    end
  end

  # ---------------------------------------------------------------------
  # Combinator spine.
  # ---------------------------------------------------------------------

  defp spec("gmap", [a, b, _n, f, xs], _defs) do
    with {:ok, ak} <- as_kind(a),
         {:ok, bk} <- as_kind(b),
         {:ok, x} <- var_name(xs),
         {:ok, pname, body} <- one_lam(f) do
      {:ok,
       %{
         form: :element,
         out: :vec,
         elem: bk,
         inputs: [{x, ak}],
         index: nil,
         fun: {:map, pname, body},
         monoid: nil
       }}
    else
      {:error, _} = err -> err
      :error -> {:error, "non-scalar body is outside the U32 fragment"}
    end
  end

  defp spec("gzip", [a, b, c, _n, xs, f, ys], _defs) do
    with {:ok, ak} <- as_kind(a),
         {:ok, bk} <- as_kind(b),
         {:ok, ck} <- as_kind(c),
         {:ok, x} <- var_name(xs),
         {:ok, y} <- var_name(ys),
         {:ok, px, py, body} <- two_lam(f) do
      {:ok,
       %{
         form: :element,
         out: :vec,
         elem: ck,
         inputs: [{x, ak}, {y, bk}],
         index: nil,
         fun: {:zip, px, py, body},
         monoid: nil
       }}
    else
      {:error, _} = err -> err
      :error -> {:error, "non-scalar body is outside the U32 fragment"}
    end
  end

  defp spec("ggen", [a, n, f], _defs) do
    with {:ok, ak} <- as_kind(a),
         {:ok, pname, body} <- one_lam(f) do
      {:ok,
       %{
         form: :element,
         out: :vec,
         elem: ak,
         inputs: [],
         index: pname,
         out_len: n,
         fun: {:gen, pname, body},
         monoid: nil
       }}
    else
      {:error, _} = err -> err
      :error -> {:error, "non-scalar body is outside the U32 fragment"}
    end
  end

  defp spec("ggather", [n, _m, xs, p], defs) do
    gather_spec(:u32, n, xs, p, defs)
  end

  defp spec("ggatherf", [n, _m, xs, p], defs) do
    gather_spec(:f32, n, xs, p, defs)
  end

  # Sequential per-lane fold. j runs from 0 to n-1. The step is
  # (lane x, lane y, other x, other y, acc) -> acc. Not a monoid.
  defp spec("gfold2", [_n, xs, ys, step, zero], _defs) do
    with {:ok, x} <- var_name(xs),
         {:ok, y} <- var_name(ys),
         {:ok, xi, yi, xj, yj, acc, body} <- five_lam(step) do
      {:ok,
       %{
         form: :element,
         out: :vec,
         elem: :f32,
         inputs: [{x, :f32}, {y, :f32}],
         index: nil,
         fun: {:fold, xi, yi, xj, yj, acc, body, zero},
         monoid: nil
       }}
    else
      :error -> {:error, "non-scalar body is outside the U32 fragment"}
    end
  end

  defp spec("greduce", [a, _n, monoid, xs], defs) do
    with {:ok, ak} <- as_kind(a),
         :ok <- not_f32_reduce(ak),
         {:ok, x} <- var_name(xs),
         {:ok, op, ident} <- monoid_of(monoid, defs) do
      {:ok,
       %{
         form: :reduce,
         out: :scalar,
         elem: ak,
         inputs: [{x, ak}],
         index: nil,
         fun: nil,
         monoid: {op, ident}
       }}
    else
      {:error, _} = err -> err
      :error -> {:error, "non-scalar body is outside the U32 fragment"}
    end
  end

  defp spec("gscan", [_n, monoid, _xs] = args, defs) do
    if f32_monoid?(monoid, defs) do
      {:error, "gscan is outside the F32 fragment"}
    else
      spec_scan("gscan", args, defs)
    end
  end

  defp spec("gscan8", [_n, _monoid, _xs] = args, defs), do: spec_scan("gscan8", args, defs)

  defp spec(_, _, _), do: {:error, "not a combinator kernel"}

  defp gather_spec(elem, n, xs, p, defs) do
    with {:ok, x} <- var_name(xs),
         {:ok, pname, body} <- one_lam(p),
         {:ok, ix} <- fin_expr(body, pname, defs, []) do
      {:ok,
       %{
         form: :element,
         out: :vec,
         elem: elem,
         inputs: [{x, elem}],
         index: ix,
         out_len: n,
         fun: :gather,
         monoid: nil
       }}
    else
      {:error, _} = err -> err
      :error -> {:error, "non-scalar body is outside the U32 fragment"}
    end
  end

  defp spec_scan(scan, [_n, monoid, xs], defs) do
    elem = if(scan == "gscan8", do: :u8, else: :u32)

    with {:ok, x} <- var_name(xs),
         {:ok, op, ident} <- monoid_of(monoid, defs) do
      {:ok,
       %{
         form: :scan,
         out: :vec,
         elem: elem,
         inputs: [{x, elem}],
         index: nil,
         fun: nil,
         monoid: {op, ident}
       }}
    else
      :error -> {:error, "non-scalar body is outside the U32 fragment"}
    end
  end

  defp not_f32_reduce(:f32), do: {:error, "greduce is outside the F32 fragment"}
  defp not_f32_reduce(_), do: :ok

  defp f32_monoid?(term, defs) do
    f32_mention?(term) or f32_mention?(chase(term, defs))
  end

  defp monoid_of(term, defs) do
    term = chase(term, defs)

    case spine(term) do
      {"monoid", [op, e | _]} ->
        with {:ok, n} <- word_const(e), do: {:ok, op, n}

      _ ->
        :error
    end
  end

  defp chase({:var, name}, defs) do
    case Map.get(defs, name) do
      %{body: body} -> chase(body, defs)
      _ -> {:var, name}
    end
  end

  defp chase(term, _), do: term

  defp host_params(params, spec) do
    {entries, final_scope} = index_params(params)
    live = Enum.reject(entries, &(&1.qty == :erased))

    {scalars, inputs, nats} =
      Enum.reduce(live, {[], [], []}, fn entry, {sc, inp, nat} ->
        cond do
          match?({:ok, _}, as_kind(entry.ty)) ->
            {:ok, k} = as_kind(entry.ty)
            {sc ++ [%{id: entry.id, name: entry.name, kind: k}], inp, nat}

          vec_elem(entry.ty) ->
            case as_kind(vec_elem(entry.ty)) do
              {:ok, k} ->
                {sc, inp ++ [%{id: entry.id, name: entry.name, kind: k, len_ref: entry.len_ref}],
                 nat}

              {:error, _} ->
                {sc, inp, nat}
            end

          entry.ty == :nat ->
            {sc, inp, nat ++ [%{id: entry.id, name: entry.name}]}

          true ->
            {sc, inp, nat}
        end
      end)

    spec_inputs = Enum.map(spec.inputs, &elem(&1, 0))
    host_names = Enum.map(inputs, & &1.name)
    inputs_by_id = Map.new(inputs, &{&1.id, &1})

    # Each unique combinator input resolves to the innermost parameter of
    # that spelling. It must be a live vector with a matching element kind.
    active_inputs =
      Enum.reduce_while(Enum.uniq_by(spec.inputs, &elem(&1, 0)), {:ok, %{}}, fn
        {name, kind}, {:ok, acc} ->
          with {:ok, id} <- Map.fetch(final_scope, name),
               %{kind: ^kind} <- Map.get(inputs_by_id, id) do
            {:cont, {:ok, Map.put(acc, name, id)}}
          else
            _ -> {:halt, :error}
          end
      end)

    active_scalar_ids =
      scalars
      |> Enum.filter(fn %{id: id, name: name} -> Map.get(final_scope, name) == id end)
      |> Enum.map(& &1.id)
      |> MapSet.new()

    # A repeated combinator argument (`gfold2 n xs xs`) is one host
    # vector. The shader binds it once. A name that is not a parameter
    # is still refused. Duplicate host parameter names are tracked by
    # position and freshened by the host emitter.
    cond do
      Enum.any?(live, fn %{ty: ty} -> not host_ty?(ty) end) ->
        {:error, "non-scalar body is outside the U32 fragment"}

      MapSet.new(spec_inputs) != MapSet.new(host_names) ->
        {:error, "not a combinator kernel"}

      active_inputs == :error ->
        {:error, "not a combinator kernel"}

      true ->
        {:ok, input_ids} = active_inputs
        dispatch = dispatch_of(spec, nats, inputs_by_id, input_ids, final_scope)

        if dispatch == :missing do
          {:error, "not a combinator kernel"}
        else
          # Omit a live nat referenced by an active uploaded vector's length
          # (never a dead shadowed vector's length, and never the dispatch nat).
          # Any other live nat stays in the host signature (and is freshened
          # if its spelling repeats).
          active_vecs =
            input_ids
            |> Map.values()
            |> Enum.uniq()
            |> Enum.map(&Map.fetch!(inputs_by_id, &1))

          length_ids = vec_len_param_ids(active_vecs)

          omitted_nat_ids =
            case dispatch do
              {:nat, disp_id} -> MapSet.delete(length_ids, disp_id)
              _ -> length_ids
            end

          host_nats = Enum.reject(nats, &MapSet.member?(omitted_nat_ids, &1.id))

          host_nat_ids =
            host_nats
            |> Enum.map(& &1.id)
            |> MapSet.new()

          {:ok,
           %{
             form: spec.form,
             out: spec.out,
             elem: spec.elem,
             scalars: Enum.map(scalars, fn %{name: name, kind: k} -> {name, k} end),
             scalar_entries: scalars,
             active_scalar_ids: active_scalar_ids,
             inputs: Enum.map(inputs, fn %{name: name, kind: k} -> {name, k} end),
             input_ids: input_ids,
             extra_nats: Enum.map(host_nats, & &1.name),
             sig: sig_of(live, omitted_nat_ids, host_nat_ids),
             identity: identity_of(spec),
             dispatch: dispatch
           }}
        end
    end
  end

  defp index_params(params) do
    {rev, scope} =
      params
      |> Enum.with_index()
      |> Enum.reduce({[], %{}}, fn {{qty, ty, name}, id}, {acc, scope} ->
        len_ref =
          case vec_len(ty) do
            nil -> nil
            len -> resolve_len(len, scope)
          end

        entry = %{id: id, qty: qty, ty: ty, name: name, len_ref: len_ref}
        {[entry | acc], Map.put(scope, name, id)}
      end)

    {Enum.reverse(rev), scope}
  end

  # Resolve free parameter references in a vector length expression by
  # positional id, stopping at local binders in @binder_tags so shadowed
  # names inside compound lengths stay distinct.
  @doc false
  def resolve_len(term, scope) when map_size(scope) == 0, do: term

  def resolve_len({:var, name}, scope) do
    case Map.fetch(scope, name) do
      {:ok, id} -> {:param, id}
      :error -> {:var, name}
    end
  end

  def resolve_len({:lam, q, ty, bname, body}, scope) do
    {:lam, q, resolve_len(ty, scope), bname, resolve_len(body, Map.delete(scope, bname))}
  end

  def resolve_len({:pi, q, ty, bname, body}, scope) do
    {:pi, q, resolve_len(ty, scope), bname, resolve_len(body, Map.delete(scope, bname))}
  end

  def resolve_len({:letp, e, a, b, body}, scope) do
    inner = scope |> Map.delete(a) |> Map.delete(b)
    {:letp, resolve_len(e, scope), a, b, resolve_len(body, inner)}
  end

  def resolve_len({:nu, bname, body}, scope) do
    {:nu, bname, resolve_len(body, Map.delete(scope, bname))}
  end

  def resolve_len({:mnat, e, x, p, z, y, s}, scope) do
    {:mnat, resolve_len(e, scope), x, resolve_len(p, Map.delete(scope, x)), resolve_len(z, scope),
     y, resolve_len(s, Map.delete(scope, y))}
  end

  def resolve_len({tag, e, x, p, bs}, scope) when tag in [:mdata, :mwbool, :mopt] do
    bs2 =
      Enum.map(bs, fn {ctor, binders, body} ->
        inner = if is_list(binders), do: Map.drop(scope, binders), else: scope
        {ctor, binders, resolve_len(body, inner)}
      end)

    {tag, resolve_len(e, scope), x, resolve_len(p, Map.delete(scope, x)), bs2}
  end

  def resolve_len({:memp, e, x, p}, scope) do
    {:memp, resolve_len(e, scope), x, resolve_len(p, Map.delete(scope, x))}
  end

  def resolve_len({:munit, e, x, p, u}, scope) do
    {:munit, resolve_len(e, scope), x, resolve_len(p, Map.delete(scope, x)),
     resolve_len(u, scope)}
  end

  def resolve_len({:rwt, e, x, p, t}, scope) do
    {:rwt, resolve_len(e, scope), x, resolve_len(p, Map.delete(scope, x)), resolve_len(t, scope)}
  end

  def resolve_len({:matom, e, x, p, bs}, scope) do
    bs2 = Enum.map(bs, fn {ctor, body} -> {ctor, resolve_len(body, scope)} end)
    {:matom, resolve_len(e, scope), x, resolve_len(p, Map.delete(scope, x)), bs2}
  end

  def resolve_len({:pathp, x, ty, a, b}, scope) do
    {:pathp, x, resolve_len(ty, Map.delete(scope, x)), resolve_len(a, scope),
     resolve_len(b, scope)}
  end

  def resolve_len({:plam, x, body}, scope) do
    {:plam, x, resolve_len(body, Map.delete(scope, x))}
  end

  def resolve_len({:coe, r, s, i, a, e}, scope) do
    {:coe, resolve_len(r, scope), resolve_len(s, scope), i, resolve_len(a, Map.delete(scope, i)),
     resolve_len(e, scope)}
  end

  def resolve_len({:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, scope) do
    {:hcom, resolve_len(r, scope), resolve_len(s, scope), j, resolve_len(a, Map.delete(scope, j)),
     resolve_len(x, scope), k0, resolve_len(u0, Map.delete(scope, k0)), k1,
     resolve_len(u1, Map.delete(scope, k1)), jc, resolve_len(c, Map.delete(scope, jc))}
  end

  def resolve_len(t, scope) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&resolve_len(&1, scope)) |> List.to_tuple()
  end

  def resolve_len(t, scope) when is_list(t), do: Enum.map(t, &resolve_len(&1, scope))
  def resolve_len(other, _scope), do: other

  defp vec_len_param_ids(vecs) do
    Enum.reduce(vecs, MapSet.new(), fn entry, acc ->
      collect_len_params(entry.len_ref, acc)
    end)
  end

  defp collect_len_params({:param, id}, acc), do: MapSet.put(acc, id)
  defp collect_len_params({:su, inner}, acc), do: collect_len_params(inner, acc)
  defp collect_len_params(_, acc), do: acc

  defp sig_of(live, length_ids, host_nat_ids) do
    Enum.flat_map(live, fn entry ->
      cond do
        match?({:ok, _}, as_kind(entry.ty)) ->
          {:ok, k} = as_kind(entry.ty)
          [%{id: entry.id, role: :word, name: entry.name, kind: k}]

        vec_elem(entry.ty) ->
          {:ok, k} = as_kind(vec_elem(entry.ty))
          [%{id: entry.id, role: :vec, name: entry.name, kind: k, len_ref: entry.len_ref}]

        entry.ty == :nat and
            (MapSet.member?(length_ids, entry.id) or not MapSet.member?(host_nat_ids, entry.id)) ->
          []

        entry.ty == :nat ->
          [%{id: entry.id, role: :nat, name: entry.name}]

        true ->
          []
      end
    end)
  end

  defp host_ty?(ty) do
    word? = match?({:ok, _}, as_kind(ty))

    vec? =
      case vec_elem(ty) do
        nil -> false
        elem -> match?({:ok, _}, as_kind(elem))
      end

    word? or vec? or ty == :nat
  end

  # Gather dispatches on the output length. When that length is the
  # input buffer's length, including `suc k` on both sides, the count is
  # the buffer. Otherwise the output length must be a live Nat parameter;
  # constant or growing output lengths that differ from the input length
  # are refused rather than dispatching on the input buffer.
  defp dispatch_of(
         %{fun: :gather, out_len: out, inputs: [{name, _} | _]},
         nats,
         inputs_by_id,
         input_ids,
         scope
       ) do
    active_id = Map.fetch!(input_ids, name)
    in_len = inputs_by_id[active_id].len_ref
    out_ref = resolve_len(out, scope)
    nat_ids = MapSet.new(Enum.map(nats, & &1.id))

    cond do
      in_len != nil and in_len == out_ref ->
        {:input, active_id}

      match?({:param, _}, out_ref) and MapSet.member?(nat_ids, elem(out_ref, 1)) ->
        {:nat, elem(out_ref, 1)}

      true ->
        :missing
    end
  end

  defp dispatch_of(%{fun: :gather}, _nats, _inputs_by_id, _input_ids, _scope), do: :missing

  defp dispatch_of(
         %{form: :element, inputs: [], out_len: out},
         nats,
         _inputs_by_id,
         _input_ids,
         scope
       ) do
    out_ref = resolve_len(out, scope)
    nat_ids = MapSet.new(Enum.map(nats, & &1.id))

    cond do
      match?({:param, _}, out_ref) and MapSet.member?(nat_ids, elem(out_ref, 1)) ->
        {:nat, elem(out_ref, 1)}

      nats != [] ->
        {:nat, hd(nats).id}

      true ->
        :missing
    end
  end

  defp dispatch_of(%{form: :element, inputs: []}, [n | _], _inputs_by_id, _input_ids, _scope),
    do: {:nat, n.id}

  defp dispatch_of(%{inputs: [{name, _} | _]}, _nats, _inputs_by_id, input_ids, _scope),
    do: {:input, Map.fetch!(input_ids, name)}

  defp dispatch_of(_, [n | _], _inputs_by_id, _input_ids, _scope), do: {:nat, n.id}
  defp dispatch_of(_, _, _, _, _), do: :missing

  defp identity_of(%{monoid: {_op, n}}), do: n
  defp identity_of(_), do: nil

  defp vec_elem({:app, {:app, {:var, "Vec"}, elem}, _}), do: elem
  defp vec_elem(_), do: nil

  defp vec_len({:app, {:app, {:var, "Vec"}, _}, len}), do: len
  defp vec_len(_), do: nil

  # ---------------------------------------------------------------------
  # Shaders.
  # ---------------------------------------------------------------------

  defp shader(name, spec, host, defs) do
    shifts = shift_uses(spec, defs)

    case spec.form do
      :element ->
        emit =
          case spec.fun do
            {:fold, _, _, _, _, _, _, _} -> fold_shader(name, spec, host, shifts, defs)
            _ -> element_shader(name, spec, host, shifts, defs)
          end

        case emit do
          {:ok, src} -> {:ok, src, nil}
          {:error, _} = err -> err
        end

      :reduce ->
        case op_src(spec, host, defs) do
          {:ok, src} ->
            {:ok, reduce_shader(name, src, ident_src(spec), spec.elem, shifts), nil}

          {:error, _} = err ->
            err
        end

      :scan ->
        case op_src(spec, host, defs) do
          {:ok, src} ->
            {tile, add} = scan_parts(name, src, ident_src(spec), spec.elem, shifts)
            {:ok, tile, add}

          {:error, _} = err ->
            err
        end
    end
  end

  defp op_src(%{monoid: {lam, _ident}, elem: elem}, host, defs) do
    with {:ok, px, py, body} <- two_lam(lam) do
      {xn, yn} = take_op_names(px, py)

      env =
        host
        |> scalar_env(defs)
        |> Map.put(px, {:word, xn, elem})
        |> Map.put(py, {:word, yn, elem})

      case compile(body, env) do
        {:ok, expr, ^elem} ->
          {:ok,
           """
           fn op(#{xn}: u32, #{yn}: u32) -> u32 {
               return #{mask(expr, elem)};
           }
           """}

        {:ok, _, _} ->
          {:error, "non-scalar body is outside the U32 fragment"}

        {:error, _} = err ->
          err
      end
    else
      :error -> {:error, "non-scalar body is outside the U32 fragment"}
    end
  end

  defp ident_src(%{monoid: {_, n}}), do: "#{n}u"

  defp element_shader(name, spec, host, shifts, defs) do
    env = host |> scalar_env(defs) |> bind_bufs(spec)

    with {:ok, expr, binds} <- element_expr(spec, env) do
      fields = param_fields(host, nil)
      input_bs = input_bindings(spec, 1)
      out_at = out_binding(spec)

      src = """
      // #{name}: element kernel. Workgroup 64. Guard: muro_ix >= n.
      #{shift_helpers(shifts)}
      #{groups_fn()}
      #{params_struct(fields)}
      @group(0) @binding(0) var<uniform> params: Params;
      #{input_decls(input_bs, env)}
      @group(0) @binding(#{out_at}) var<storage, read_write> out: #{array_ty(spec.elem)};

      @compute @workgroup_size(#{@wg})
      fn main(
          @builtin(workgroup_id) group: vec3<u32>,
          @builtin(local_invocation_id) lid: vec3<u32>,
      ) {
          let muro_g = group.y * #{@max_groups}u + group.x;
          if (muro_g >= muro_groups(params.n)) { return; }
          let muro_ix = muro_g * #{@wg}u + lid.x;
          if (muro_ix >= params.n) { return; }
      #{binds}
          out[muro_ix] = #{expr};
      }
      """

      {:ok, stamp(src)}
    end
  end

  # Same bindings as an element kernel. Each lane writes out[muro_ix]
  # once, after folding j from 0 to n-1. A pair let on this path is a
  # WGSL let. Element kernels do not use this function.
  defp fold_shader(name, spec, host, shifts, defs) do
    env = host |> scalar_env(defs) |> bind_bufs(spec)

    with {:ok, zero, lets, expr} <- fold_body(spec, env) do
      fields = param_fields(host, nil)
      input_bs = input_bindings(spec, 1)
      out_at = out_binding(spec)
      ty = wgsl_ty(spec.elem)

      src = """
      // #{name}: fold kernel. Workgroup 64. Guard: muro_ix >= n. Loop: muro_j < n.
      #{shift_helpers(shifts)}
      #{groups_fn()}
      #{params_struct(fields)}
      @group(0) @binding(0) var<uniform> params: Params;
      #{input_decls(input_bs, env)}
      @group(0) @binding(#{out_at}) var<storage, read_write> out: #{array_ty(spec.elem)};

      @compute @workgroup_size(#{@wg})
      fn main(
          @builtin(workgroup_id) group: vec3<u32>,
          @builtin(local_invocation_id) lid: vec3<u32>,
      ) {
          let muro_g = group.y * #{@max_groups}u + group.x;
          if (muro_g >= muro_groups(params.n)) { return; }
          let muro_ix = muro_g * #{@wg}u + lid.x;
          if (muro_ix >= params.n) { return; }
          var muro_acc: #{ty} = #{zero};
          var muro_j: u32 = 0u;
          loop {
              if (muro_j >= params.n) { break; }
              __FOLD_LETS__
              muro_acc = #{expr};
              muro_j = muro_j + 1u;
          }
          out[muro_ix] = muro_acc;
      }
      """

      {:ok, stamp(String.replace(src, ~r/[ ]*__FOLD_LETS__\n/, fold_let_block(lets)))}
    end
  end

  defp wgsl_ty(:f32), do: "f32"
  defp wgsl_ty(_), do: "u32"

  # The marker sits at the loop-body indent. An empty block removes the line.
  defp fold_let_block(""), do: ""

  defp fold_let_block(lets) do
    lets
    |> String.trim_trailing("\n")
    |> String.split("\n")
    |> Enum.map_join("\n", fn line -> "        #{line}" end)
    |> Kernel.<>("\n")
  end

  defp fold_body(
         %{fun: {:fold, xi, yi, xj, yj, acc, body, zero}, inputs: [{x, kx}, {y, ky}], elem: ek},
         env
       ) do
    with {:ok, zexpr, zk} <- compile(zero, env),
         :ok <- same(zk, ek) do
      env =
        env
        |> Map.put(xi, {:word, load_at(x, kx, "muro_ix", env), kx})
        |> Map.put(yi, {:word, load_at(y, ky, "muro_ix", env), ky})
        |> Map.put(xj, {:word, load_at(x, kx, "muro_j", env), kx})
        |> Map.put(yj, {:word, load_at(y, ky, "muro_j", env), ky})
        |> Map.put(acc, {:word, "muro_acc", ek})
        |> Map.put(:taken, fold_taken([buf_name(x, env), buf_name(y, env) | Map.keys(env)]))

      case fold_compile(body, env) do
        {:ok, lets, expr, rk, _taken} ->
          if accept_stored?(rk, ek) do
            {:ok, mask(zexpr, zk), lets, mask(expr, rk)}
          else
            {:error, "non-scalar body is outside the U32 fragment"}
          end

        {:error, _} = err ->
          err
      end
    else
      other -> other
    end
  end

  defp load_at(buf, :u8, ix, env), do: "(#{buf_name(buf, env)}[#{ix}] & 255u)"
  defp load_at(buf, _, ix, env), do: "#{buf_name(buf, env)}[#{ix}]"

  defp fold_taken(names) do
    names
    |> Enum.filter(&is_binary/1)
    |> Enum.reduce(decl_taken(), &MapSet.put(&2, &1))
  end

  # A lambda applied to values, including a fully applied curried
  # lambda, and a pair let, are WGSL lets anywhere in the step.
  # `:taken` threads through sibling subtrees and is the only binding
  # that escapes a subtree: a name introduced under an argument is not
  # in scope beside it. Each use reads the let that binder owns.
  # Arguments of one spine are compiled in the incoming environment.
  # The binders are installed after those arguments, and the body is
  # compiled in that extended environment. A later argument that names
  # a binder of this spine reads the outer binding.
  # Element kernels do not use this function. They inline.
  defp fold_compile({:app, _, _} = app, env) do
    case spine(app) do
      {"fin32", _} ->
        fold_leaf(app, env)

      {name, []} ->
        fold_compile({:var, name}, env)

      {name, args} when is_binary(name) ->
        fold_inline(name, args, env)

      _ ->
        case curry_binds(app) do
          {:ok, body, binds} -> fold_bound(binds, body, env)
          :error -> {:error, "non-scalar body is outside the U32 fragment"}
        end
    end
  end

  defp fold_compile({:letp, {:pair, a, b}, x, y, body}, env) do
    with {:ok, al, ae, ak, taken} <- fold_compile(a, env),
         {:ok, bl, be, bk, taken} <- fold_compile(b, Map.put(env, :taken, taken)) do
      {xn, env} = take_fold_name(x, Map.put(env, :taken, taken))
      {yn, env} = take_fold_name(y, env)

      env =
        env
        |> Map.put(x, {:word, xn, ak})
        |> Map.put(y, {:word, yn, bk})

      with {:ok, cl, expr, k, taken} <- fold_compile(body, env) do
        lets = al <> bl <> "let #{xn} = #{ae};\n" <> "let #{yn} = #{be};\n" <> cl
        {:ok, lets, expr, k, taken}
      end
    end
  end

  defp fold_compile(term, env) do
    case term do
      {:var, _} ->
        fold_leaf(term, env)

      {:open, name} ->
        fold_inline(name, [], env)

      {:def, name} ->
        fold_inline(name, [], env)

      {:word, {:of, k}, _} when k in [:u8, :u32, :u64, :i64] ->
        fold_leaf(term, env)

      {:word, :not, [x]} ->
        with {:ok, xl, xe, k, taken} <- fold_compile(x, env) do
          {:ok, xl, mask("(~#{xe})", k), k, taken}
        end

      {:word, op, [x, y]} when op in [:add, :sub, :mul, :and, :or, :xor] ->
        fold_pair(x, y, env, fn xe, kx, ye, ky ->
          case same(kx, ky) do
            :ok -> {:ok, mask("(#{xe} #{bin(op)} #{ye})", kx), kx}
            other -> other
          end
        end)

      {:word, op, [x, n]} when op in [:shl, :shr] ->
        with {:ok, xl, xe, k, taken} <- fold_compile(x, env),
             {:ok, amt} <- shift_amount(n) do
          width = if k == :u8, do: 8, else: 32
          stem = if op == :shl, do: "muro_shl", else: "muro_shr"
          {:ok, xl, mask("#{stem}_#{width}(#{xe}, #{amt})", k), k, taken}
        end

      {:word, op, [x, y]} when op in [:eq, :lt, :le] ->
        fold_pair(x, y, env, fn xe, kx, ye, ky ->
          case same(kx, ky) do
            :ok -> {:ok, "(#{xe} #{cmp(op)} #{ye})", :bool}
            other -> other
          end
        end)

      {:word, bool, []} when bool in [true, false] ->
        fold_leaf(term, env)

      {:f32, {:flit, bits}, []} when is_integer(bits) and bits >= 0 ->
        fold_leaf(term, env)

      {:f32, op, [x]} when op in [:fneg, :frsqrt] ->
        fold_f32_un(op, x, env)

      {:f32, op, [x, y]}
      when op in [:fadd, :fsub, :fmul, :fdiv, :fmin, :fmax, :flt, :fle] ->
        fold_pair(x, y, env, fn xe, kx, ye, ky ->
          if kx == :f32 and ky == :f32 do
            {:ok, f32_bin_src(op, xe, ye), f32_bin_kind(op)}
          else
            {:error, "non-scalar body is outside the U32 fragment"}
          end
        end)

      {:mwbool, scrut, _mv, _mot, branches} ->
        fold_match(scrut, branches, env)

      _ ->
        {:error, "non-scalar body is outside the U32 fragment"}
    end
  end

  defp fold_leaf(term, env) do
    case compile(term, env) do
      {:ok, expr, k} -> {:ok, "", expr, k, Map.get(env, :taken, MapSet.new())}
      other -> other
    end
  end

  # Lets of the left child are emitted before lets of the right child.
  # The right child sees the names the left child claimed, not its binders.
  defp fold_pair(x, y, env, build) do
    with {:ok, xl, xe, kx, taken} <- fold_compile(x, env),
         {:ok, yl, ye, ky, taken} <- fold_compile(y, Map.put(env, :taken, taken)),
         {:ok, expr, k} <- build.(xe, kx, ye, ky) do
      {:ok, xl <> yl, expr, k, taken}
    end
  end

  defp fold_f32_un(op, x, env) do
    case fold_compile(x, env) do
      {:ok, xl, xe, :f32, taken} ->
        {:ok, xl, f32_un_src(op, xe), :f32, taken}

      {:ok, _, _, _, _} ->
        {:error, "non-scalar body is outside the U32 fragment"}

      other ->
        other
    end
  end

  defp fold_match(scrut, branches, env) do
    with {:ok, sl, se, :bool, taken} <- fold_compile(scrut, env),
         {:ok, tl, te, tk, taken} <-
           fold_branch(branches, "wtrue", Map.put(env, :taken, taken)),
         {:ok, fl, fe, fk, taken} <-
           fold_branch(branches, "wfalse", Map.put(env, :taken, taken)),
         :ok <- same(tk, fk) do
      {:ok, sl <> tl <> fl, "select(#{fe}, #{te}, #{se})", tk, taken}
    else
      {:ok, _, _, _, _} -> {:error, "non-scalar body is outside the U32 fragment"}
      other -> other
    end
  end

  defp fold_branch(branches, ctor, env) do
    case Enum.find(branches, fn {c, _, _} -> c == ctor end) do
      {_, [], body} -> fold_compile(body, env)
      _ -> {:error, "non-scalar body is outside the U32 fragment"}
    end
  end

  # Left-associated applications of nested lambdas, outer binder first.
  # A partial application is not a scalar. The body compile reports that.
  defp curry_binds(app) do
    case collect_apps(app, []) do
      {{:lam, _, _, _, _} = lam, args} -> bind_lams(lam, args)
      _ -> :error
    end
  end

  defp collect_apps({:app, fun, arg}, acc), do: collect_apps(fun, [arg | acc])
  defp collect_apps(head, acc), do: {head, acc}

  defp bind_lams({:lam, _, _, name, body}, [arg | rest]) do
    case bind_lams(body, rest) do
      {:ok, inner, binds} -> {:ok, inner, [{name, arg} | binds]}
      :error -> :error
    end
  end

  defp bind_lams(body, []), do: {:ok, body, []}
  defp bind_lams(_, _), do: :error

  defp fold_bound([], body, env), do: fold_compile(body, env)

  # `(λ a → λ b → e) x y` binds `a` and `b` only in `e`. `x` and `y`
  # are compiled in the caller environment. `:taken` is threaded so
  # sibling lets stay distinct. The body then sees every binder.
  defp fold_bound(binds, body, env) do
    case compile_spine_args(binds, env, []) do
      {:ok, compiled, taken} ->
        {lets, env} = install_spine(compiled, Map.put(env, :taken, taken))

        case fold_compile(body, env) do
          {:ok, bl, expr, k, taken} ->
            {:ok, lets <> bl, expr, k, taken}

          other ->
            other
        end

      other ->
        other
    end
  end

  defp compile_spine_args([], env, acc) do
    {:ok, Enum.reverse(acc), Map.get(env, :taken, MapSet.new())}
  end

  defp compile_spine_args([{name, arg} | rest], env, acc) do
    case fold_compile(arg, env) do
      {:ok, al, ae, ak, taken} ->
        compile_spine_args(rest, Map.put(env, :taken, taken), [{name, al, ae, ak} | acc])

      other ->
        other
    end
  end

  defp install_spine(compiled, env) do
    Enum.reduce(compiled, {"", env}, fn {name, al, ae, ak}, {lets, env} ->
      {xn, env} = take_fold_name(name, env)
      env = Map.put(env, name, {:word, xn, ak})
      {lets <> al <> "let #{xn} = #{ae};\n", env}
    end)
  end

  defp fold_inline(name, args, env) do
    defs = Map.get(env, :defs, %{})
    stack = Map.get(env, :stack, [])

    cond do
      name in stack ->
        {:error, "recursion is outside the U32 fragment"}

      not is_map_key(defs, name) ->
        {:error, "non-scalar body is outside the U32 fragment"}

      true ->
        case beta(defs[name].body, args, env) do
          {:ok, body, env} ->
            fold_compile(body, Map.put(env, :stack, [name | stack]))

          {:error, reason} ->
            {:error, reason}

          :error ->
            {:error, "non-scalar body is outside the U32 fragment"}
        end
    end
  end

  defp take_fold_name(name, env) do
    taken = Map.get(env, :taken, MapSet.new())
    base0 = wgsl_ident(name, "fv")

    base =
      if base0 in ~w(muro_acc muro_j muro_ix muro_g params out group lid main),
        do: "fv",
        else: base0

    picked = fresh_fold(base, 0, taken)
    {picked, Map.put(env, :taken, MapSet.put(taken, picked))}
  end

  defp fresh_fold(base, 0, taken) do
    base =
      if base == "" or base == "_" or String.starts_with?(base, "__"), do: "fv", else: base

    if MapSet.member?(taken, base), do: fresh_fold(base, 1, taken), else: base
  end

  defp fresh_fold(base, i, taken) do
    cand = "#{base}_#{i}"
    if MapSet.member?(taken, cand), do: fresh_fold(base, i + 1, taken), else: cand
  end

  defp element_expr(%{fun: {:map, pname, body}, inputs: [{x, k}], elem: ek}, env) do
    src = load_named(buf_name(x, env), k)
    env = Map.put(env, pname, {:word, src, k})
    stored(compile(body, env), ek)
  end

  defp element_expr(%{fun: {:zip, px, py, body}, inputs: [{x, kx}, {y, ky}], elem: ek}, env) do
    env =
      env
      |> Map.put(px, {:word, load_named(buf_name(x, env), kx), kx})
      |> Map.put(py, {:word, load_named(buf_name(y, env), ky), ky})

    stored(compile(body, env), ek)
  end

  defp element_expr(%{fun: {:gen, pname, body}, elem: ek}, env) do
    env = Map.put(env, pname, :index)
    stored(compile(body, env), ek)
  end

  defp element_expr(%{fun: :gather, index: ix, inputs: [{x, _}]}, env) do
    {:ok, "#{buf_name(x, env)}[#{ix}]", ""}
  end

  defp element_expr(_, _), do: {:error, "non-scalar body is outside the U32 fragment"}

  defp stored({:ok, expr, rk}, ek) do
    if accept_stored?(rk, ek) do
      {:ok, mask(expr, rk), ""}
    else
      {:error, "non-scalar body is outside the U32 fragment"}
    end
  end

  defp stored({:error, _} = err, _ek), do: err
  defp stored(_, _ek), do: {:error, "non-scalar body is outside the U32 fragment"}

  # U8 and U32 share a u32 array. F32 is stored only as F32.
  defp accept_stored?(k, k) when k in [:u8, :u32, :f32], do: true
  defp accept_stored?(rk, ek) when rk in [:u8, :u32] and ek in [:u8, :u32], do: true
  defp accept_stored?(_, _), do: false

  defp array_ty(:f32), do: "array<f32>"
  defp array_ty(_), do: "array<u32>"

  defp reduce_shader(name, op_fn, ident, elem, shifts) do
    load = load_src("xs", elem)

    """
    // #{name}: tree reduction. Workgroup 64.
    // Pad with the identity. Thread lid writes op(smem[lid], smem[lid + offset]).
    // Offsets are 1, 2, 4, ... and double by multiplication, not by a shift.
    // A group past the length does not write partials.
    #{shift_helpers(shifts)}
    #{groups_fn()}
    #{op_fn}
    struct Params {
        n: u32,
        identity: u32,
        _pad0: u32,
        _pad1: u32,
    };

    @group(0) @binding(0) var<uniform> params: Params;
    @group(0) @binding(1) var<storage, read> xs: array<u32>;
    @group(0) @binding(2) var<storage, read_write> partials: array<u32>;
    var<workgroup> smem: array<u32, #{@wg}>;

    @compute @workgroup_size(#{@wg})
    fn reduce_tile(
        @builtin(local_invocation_id) lid: vec3<u32>,
        @builtin(workgroup_id) group: vec3<u32>,
    ) {
        let muro_g = group.y * #{@max_groups}u + group.x;
        if (muro_g >= muro_groups(params.n)) { return; }
        let muro_ix = muro_g * #{@wg}u + lid.x;
        var mine: u32 = params.identity;
        if (muro_ix < params.n) {
            mine = #{load};
        }
        smem[lid.x] = mine;
        workgroupBarrier();
        var offset: u32 = 1u;
        loop {
            if (offset >= #{@wg}u) { break; }
            if (lid.x % (offset * 2u) == 0u) {
                smem[lid.x] = op(smem[lid.x], smem[lid.x + offset]);
            }
            workgroupBarrier();
            offset = offset * 2u;
        }
        if (lid.x == 0u) {
            partials[muro_g] = smem[0];
        }
    }
    """
    |> put_identity(ident)
    |> stamp()
  end

  defp scan_parts(name, op_fn, ident, elem, shifts) do
    {scan_tile(name, op_fn, ident, elem, shifts), scan_add(name, op_fn, ident, shifts)}
  end

  defp scan_tile(name, op_fn, ident, elem, shifts) do
    load = load_src("xs", elem)

    """
    // #{name}: Hillis-Steele scan. Workgroup 64.
    // Each step writes op(earlier, here): the value offset lanes to the left,
    // then the lane's own value. Right padding is the identity.
    // Tile sums are lane 63. The add-back is op(prefix, element).
    #{shift_helpers(shifts)}
    #{groups_fn()}
    #{op_fn}
    struct Params {
        n: u32,
        identity: u32,
        _pad0: u32,
        _pad1: u32,
    };

    @group(0) @binding(0) var<uniform> params: Params;
    @group(0) @binding(1) var<storage, read> xs: array<u32>;
    @group(0) @binding(2) var<storage, read_write> out: array<u32>;
    @group(0) @binding(3) var<storage, read_write> sums: array<u32>;
    var<workgroup> a: array<u32, #{@wg}>;
    var<workgroup> b: array<u32, #{@wg}>;

    @compute @workgroup_size(#{@wg})
    fn scan_tile(
        @builtin(local_invocation_id) lid: vec3<u32>,
        @builtin(workgroup_id) group: vec3<u32>,
    ) {
        let muro_g = group.y * #{@max_groups}u + group.x;
        if (muro_g >= muro_groups(params.n)) { return; }
        let muro_ix = muro_g * #{@wg}u + lid.x;
        var mine: u32 = params.identity;
        if (muro_ix < params.n) {
            mine = #{load};
        }
        a[lid.x] = mine;
        workgroupBarrier();
        var offset: u32 = 1u;
        loop {
            if (offset >= #{@wg}u) { break; }
            if (lid.x >= offset) {
                b[lid.x] = op(a[lid.x - offset], a[lid.x]);
            } else {
                b[lid.x] = a[lid.x];
            }
            workgroupBarrier();
            a[lid.x] = b[lid.x];
            workgroupBarrier();
            offset = offset * 2u;
        }
        if (muro_ix < params.n) {
            out[muro_ix] = a[lid.x];
        }
        if (lid.x == 0u) {
            sums[muro_g] = a[#{@wg - 1}];
        }
    }
    """
    |> put_identity(ident)
    |> stamp()
  end

  defp scan_add(name, op_fn, ident, shifts) do
    """
    // #{name}: add the exclusive tile prefix on the left. op(prefix, element).
    #{shift_helpers(shifts)}
    #{groups_fn()}
    #{op_fn}
    struct Params {
        n: u32,
        identity: u32,
        _pad0: u32,
        _pad1: u32,
    };

    @group(0) @binding(0) var<uniform> params_add: Params;
    @group(0) @binding(1) var<storage, read> prefixes: array<u32>;
    @group(0) @binding(2) var<storage, read_write> vals: array<u32>;

    @compute @workgroup_size(#{@wg})
    fn scan_add(
        @builtin(workgroup_id) group: vec3<u32>,
        @builtin(local_invocation_id) lid: vec3<u32>,
    ) {
        let muro_g = group.y * #{@max_groups}u + group.x;
        if (muro_g >= muro_groups(params_add.n)) { return; }
        let muro_ix = muro_g * #{@wg}u + lid.x;
        if (muro_ix >= params_add.n) { return; }
        let tile: u32 = muro_g;
        var pref: u32 = params_add.identity;
        if (tile != 0u) {
            pref = prefixes[tile - 1u];
        }
        vals[muro_ix] = op(pref, vals[muro_ix]);
    }
    """
    |> put_identity(ident)
    |> stamp()
  end

  # Book kernels and the schedule probe both splice the identity literal.
  # The uniform field stays so the host layout does not move. A token that
  # is not a u32 literal is refused: the probe must not ignore it.
  defp put_identity(src, ident) when is_binary(ident) do
    if ident =~ ~r/^[0-9]+u$/ do
      src
      |> String.replace("params.identity", ident)
      |> String.replace("params_add.identity", ident)
    else
      raise ArgumentError, "wgsl schedule identity must be a u32 literal such as 0u"
    end
  end

  defp groups_fn do
    """
    fn muro_groups(n: u32) -> u32 {
        let q = n / #{@wg}u;
        if (n - q * #{@wg}u == 0u) { return q; }
        return q + 1u;
    }
    """
  end

  # Reduce and scan hardcode the binding name `xs`. Element and fold
  # loads go through `buf_name/2`, which is the freshened spelling.
  defp load_src(buf, kind), do: load_named(wgsl_buf_raw(buf), kind)

  defp load_named(name, :u8), do: "(#{name}[muro_ix] & 255u)"
  defp load_named(name, _), do: "#{name}[muro_ix]"

  defp params_struct(fields) do
    rows = Enum.map_join(fields, "\n", fn {n, _} -> "    #{n}: u32," end)
    "struct Params {\n#{rows}\n};"
  end

  defp param_fields(host, identity?) do
    base = [{"n", :n}]
    base = if identity?, do: base ++ [{"identity", :identity}], else: base

    scalars =
      host.scalars
      |> scalar_fields()
      |> Enum.map(fn {name, _kind, field} ->
        {field, {:scalar, name}}
      end)

    pad(base ++ scalars)
  end

  defp pad(fields) do
    extra = rem(4 - rem(length(fields), 4), 4)
    fields ++ Enum.map(0..(extra - 1)//1, fn i -> {"_pad#{i}", :pad} end)
  end

  # One source name is one binding, even when the combinator names it
  # twice. The output binding follows that unique list.
  defp storage_inputs(spec), do: Enum.uniq_by(spec.inputs, &elem(&1, 0))

  defp out_binding(spec), do: 1 + length(storage_inputs(spec))

  defp input_bindings(spec, start) do
    spec
    |> storage_inputs()
    |> Enum.with_index(start)
    |> Enum.map(fn {{name, k}, i} -> {i, name, k} end)
  end

  defp input_decls(bs, env) do
    Enum.map_join(bs, "\n", fn {i, name, k} ->
      "@group(0) @binding(#{i}) var<storage, read> #{buf_name(name, env)}: #{array_ty(k)};"
    end)
  end

  defp bind_bufs(env, spec) do
    names = Enum.map(storage_inputs(spec), &elem(&1, 0))
    Map.put(env, :bufs, buffer_renames(names))
  end

  defp scalar_env(host, defs) do
    entries =
      Map.get(
        host,
        :scalar_entries,
        Enum.with_index(host.scalars, fn {n, k}, i -> %{id: i, name: n, kind: k} end)
      )

    active = Map.get(host, :active_scalar_ids)

    entries
    |> Enum.zip(scalar_fields(host.scalars))
    |> Enum.reduce(%{}, fn {%{id: id}, {name, k, field}}, acc ->
      if active == nil or MapSet.member?(active, id) do
        slot = "params.#{field}"
        expr = if k == :f32, do: "bitcast<f32>(#{slot})", else: slot
        Map.put(acc, name, {:word, expr, k})
      else
        acc
      end
    end)
    |> Map.put(:defs, defs)
    |> Map.put(:stack, [])
    |> Map.put(:clone_counter, :counters.new(1, [:atomics]))
  end

  # One field per scalar occurrence, in source order. The host uploads
  # that order. `n`, `identity`, and the padding names stay reserved.
  # Repeated source names and scalars that fold to one WGSL spelling
  # each take a distinct field.
  defp scalar_fields(scalars) do
    taken = MapSet.new(~w(n identity _pad0 _pad1 _pad2))

    {entries, _} =
      Enum.map_reduce(scalars, taken, fn {name, kind}, acc ->
        field = fresh_fold("s_#{wgsl_ident(name, "s")}", 0, acc)
        {{name, kind, field}, MapSet.put(acc, field)}
      end)

    entries
  end

  defp shift_helpers(%{shr: shr, shl: shl}) do
    fns =
      []
      |> shift_pair(shr, "muro_shr", ">>")
      |> shift_pair(shl, "muro_shl", "<<")

    Enum.join(fns, "\n")
  end

  defp shift_pair(fns, false, _name, _op), do: fns

  defp shift_pair(fns, true, name, op),
    do: fns ++ [shift_fn(name <> "_8", op, 8), shift_fn(name <> "_32", op, 32)]

  defp shift_fn(name, op, width) do
    """
    fn #{name}(x: u32, amount: u32) -> u32 {
        if (amount >= #{width}u) { return 0u; }
        return x #{op} amount;
    }
    """
  end

  defp mask(expr, :u8), do: "(#{expr} & 255u)"
  defp mask(expr, _), do: expr

  # ---------------------------------------------------------------------
  # Scalar fragment.
  # ---------------------------------------------------------------------

  defp compile(term, env) do
    case term do
      {:var, name} ->
        case Map.get(env, name) do
          {:word, expr, k} -> {:ok, expr, k}
          :index -> {:ok, "muro_ix", :u32}
          _ -> {:error, "non-scalar body is outside the U32 fragment"}
        end

      # A free reference of an inlined helper. The caller env is not
      # consulted: the same spelling there is a different binding.
      {:open, name} ->
        inline(name, [], env)

      {:def, name} ->
        inline(name, [], env)

      {:word, {:of, k}, [n]} when k in [:u8, :u32] ->
        case nat_lit(n) do
          {:ok, v} -> {:ok, "#{rem(v, modulus(k))}u", k}
          :error -> {:error, "non-scalar body is outside the U32 fragment"}
        end

      {:word, {:of, :u64}, _} ->
        {:error, "U64 is outside the U32 fragment"}

      {:word, {:of, :i64}, _} ->
        {:error, "I64 is outside the U32 fragment"}

      {:word, :not, [x]} ->
        with {:ok, xe, k} <- compile(x, env), do: {:ok, mask("(~#{xe})", k), k}

      {:word, op, [x, y]} when op in [:add, :sub, :mul, :and, :or, :xor] ->
        with {:ok, xe, k} <- compile(x, env),
             {:ok, ye, k2} <- compile(y, env),
             :ok <- same(k, k2) do
          {:ok, mask("(#{xe} #{bin(op)} #{ye})", k), k}
        end

      {:word, op, [x, n]} when op in [:shl, :shr] ->
        with {:ok, xe, k} <- compile(x, env),
             {:ok, amt} <- shift_amount(n) do
          width = if k == :u8, do: 8, else: 32
          stem = if op == :shl, do: "muro_shl", else: "muro_shr"
          {:ok, mask("#{stem}_#{width}(#{xe}, #{amt})", k), k}
        end

      {:word, op, [x, y]} when op in [:eq, :lt, :le] ->
        with {:ok, xe, k} <- compile(x, env),
             {:ok, ye, k2} <- compile(y, env),
             :ok <- same(k, k2) do
          {:ok, "(#{xe} #{cmp(op)} #{ye})", :bool}
        end

      {:word, true, []} ->
        {:ok, "true", :bool}

      {:word, false, []} ->
        {:ok, "false", :bool}

      {:f32, {:flit, bits}, []} when is_integer(bits) and bits >= 0 ->
        {:ok, f32_bitcast(bits), :f32}

      {:f32, op, [x]} when op in [:fneg, :frsqrt] ->
        f32_un(op, x, env)

      {:f32, op, [x, y]}
      when op in [:fadd, :fsub, :fmul, :fdiv, :fmin, :fmax, :flt, :fle] ->
        f32_bin(op, x, y, env)

      {:mwbool, scrut, _mv, _mot, branches} ->
        with {:ok, se, :bool} <- compile(scrut, env),
             {:ok, te, tk} <- branch(branches, "wtrue", env),
             {:ok, fe, fk} <- branch(branches, "wfalse", env),
             :ok <- same(tk, fk) do
          {:ok, "select(#{fe}, #{te}, #{se})", tk}
        end

      {:letp, {:pair, a, b}, x, y, body} ->
        with {:ok, ae, ak} <- compile(a, env),
             {:ok, be, bk} <- compile(b, env) do
          env = env |> Map.put(x, {:word, ae, ak}) |> Map.put(y, {:word, be, bk})
          compile(body, env)
        end

      {:app, _, _} = app ->
        compile_app(app, env)

      _ ->
        {:error, "non-scalar body is outside the U32 fragment"}
    end
  end

  defp compile_app(app, env) do
    case spine(app) do
      {"fin32", [_n, i]} ->
        case fin_expr(i, index_name(env), Map.get(env, :defs, %{}), []) do
          {:ok, e} -> {:ok, e, :u32}
          :error -> {:error, "non-scalar body is outside the U32 fragment"}
        end

      {name, []} ->
        compile({:var, name}, env)

      {name, args} ->
        inline(name, args, env)

      _ ->
        {:error, "non-scalar body is outside the U32 fragment"}
    end
  end

  defp inline(name, args, env) do
    defs = Map.get(env, :defs, %{})
    stack = Map.get(env, :stack, [])

    cond do
      name in stack ->
        {:error, "recursion is outside the U32 fragment"}

      not is_map_key(defs, name) ->
        {:error, "non-scalar body is outside the U32 fragment"}

      true ->
        case beta(defs[name].body, args, env) do
          {:ok, body, env} -> compile(body, Map.put(env, :stack, [name | stack]))
          {:error, reason} -> {:error, reason}
          :error -> {:error, "non-scalar body is outside the U32 fragment"}
        end
    end
  end

  defp index_name(env) do
    Enum.find_value(env, fn
      {name, :index} -> name
      _ -> nil
    end)
  end

  defp branch(branches, ctor, env) do
    case Enum.find(branches, fn {c, _, _} -> c == ctor end) do
      {_, [], body} -> compile(body, env)
      _ -> {:error, "non-scalar body is outside the U32 fragment"}
    end
  end

  defp shift_amount(n) do
    case nat_lit(n) do
      {:ok, v} when v <= 0xFFFF_FFFF -> {:ok, "#{v}u"}
      {:ok, v} -> {:error, "Nat literal #{v} exceeds u32 in WGSL fragment"}
      :error -> {:error, "non-scalar body is outside the U32 fragment"}
    end
  end

  defp bin(:add), do: "+"
  defp bin(:sub), do: "-"
  defp bin(:mul), do: "*"
  defp bin(:and), do: "&"
  defp bin(:or), do: "|"
  defp bin(:xor), do: "^"

  defp f32_bitcast(bits) do
    hex =
      bits
      |> rem(0x1_0000_0000)
      |> Integer.to_string(16)
      |> String.pad_leading(8, "0")

    "bitcast<f32>(0x#{hex}u)"
  end

  defp f32_un(op, x, env) do
    with {:ok, xe, :f32} <- compile(x, env) do
      {:ok, f32_un_src(op, xe), :f32}
    else
      {:ok, _, _} -> {:error, "non-scalar body is outside the U32 fragment"}
      other -> other
    end
  end

  defp f32_un_src(:fneg, xe), do: "(-(#{xe}))"
  defp f32_un_src(:frsqrt, xe), do: "inverseSqrt(#{xe})"

  defp f32_bin(op, x, y, env) do
    with {:ok, xe, :f32} <- compile(x, env),
         {:ok, ye, :f32} <- compile(y, env) do
      {:ok, f32_bin_src(op, xe, ye), f32_bin_kind(op)}
    else
      {:ok, _, _} -> {:error, "non-scalar body is outside the U32 fragment"}
      other -> other
    end
  end

  defp f32_bin_kind(op) when op in [:flt, :fle], do: :bool
  defp f32_bin_kind(_), do: :f32

  defp f32_bin_src(:fadd, x, y), do: "(#{x} + #{y})"
  defp f32_bin_src(:fsub, x, y), do: "(#{x} - #{y})"
  defp f32_bin_src(:fmul, x, y), do: "(#{x} * #{y})"
  defp f32_bin_src(:fdiv, x, y), do: "(#{x} / #{y})"
  defp f32_bin_src(:fmin, x, y), do: "min(#{x}, #{y})"
  defp f32_bin_src(:fmax, x, y), do: "max(#{x}, #{y})"
  defp f32_bin_src(:flt, x, y), do: "(#{x} < #{y})"
  defp f32_bin_src(:fle, x, y), do: "(#{x} <= #{y})"

  defp cmp(:eq), do: "=="
  defp cmp(:lt), do: "<"
  defp cmp(:le), do: "<="

  defp same(k, k), do: :ok
  defp same(_, _), do: {:error, "non-scalar body is outside the U32 fragment"}

  defp modulus(:u8), do: 256
  defp modulus(:u32), do: 4_294_967_296

  # A Fin expression built from the index variable, fzero, and fsuc.
  # fin32 of that expression is the same number.
  defp fin_expr(term, index, defs, seen) do
    case spine(term) do
      {^index, []} when is_binary(index) ->
        {:ok, "muro_ix"}

      {"fzero", _} ->
        {:ok, "0u"}

      {"fsuc", [_, j]} ->
        case fin_expr(j, index, defs, seen) do
          {:ok, e} -> {:ok, "(#{e} + 1u)"}
          :error -> :error
        end

      {"fin32", [_, j]} ->
        fin_expr(j, index, defs, seen)

      {name, args} when is_binary(name) ->
        if is_map_key(defs, name) and name not in seen do
          case beta(defs[name].body, args, beta_env(defs, seen)) do
            {:ok, body, _} -> fin_expr(body, index, defs, [name | seen])
            _ -> :error
          end
        else
          :error
        end

      _ ->
        :error
    end
  end

  # ---------------------------------------------------------------------
  # Terms.
  # ---------------------------------------------------------------------

  defp root_form(body, defs, stack) do
    case spine(body) do
      {name, args} when name in @combinators ->
        {:ok, name, args}

      {name, args} ->
        cond do
          name in stack ->
            {:error, "recursion is outside the U32 fragment"}

          not is_map_key(defs, name) ->
            {:error, "not a combinator kernel"}

          true ->
            case beta(defs[name].body, args, beta_env(defs, stack)) do
              {:ok, body2, _} -> root_form(body2, defs, [name | stack])
              {:error, reason} -> {:error, reason}
              :error -> {:error, "not a combinator kernel"}
            end
        end

      nil ->
        {:error, "not a combinator kernel"}
    end
  end

  # Clone the callee, then substitute. Every binder of this clone gets a
  # fresh name that is not in the caller env, the arguments, or the
  # callee. Only uses that binder owns are rewritten. A free name that
  # is a definition becomes {:open, name} before the arguments are
  # inserted, so a caller local with the same spelling stays a {:var}.
  # A free name that is not a definition, and that the caller also uses,
  # cannot be given a separate identity. That inline is refused.
  defp beta(body, args, env) when is_list(args) and is_map(env) do
    {clone, env} = next_clone(env)
    taken = clone_taken(body, args, env)

    with {:ok, fresh} <- freshen(body, taken, clone),
         {:ok, sealed} <- seal_free(fresh, args, env),
         {:ok, out} <- subst_beta(sealed, args) do
      {:ok, out, env}
    end
  end

  defp subst_beta(body, []), do: {:ok, body}

  defp subst_beta({:lam, _, _, name, body}, [arg | rest]) do
    subst_beta(subst(body, name, arg), rest)
  end

  defp subst_beta(_, _), do: :error

  defp beta_env(defs, seen) do
    %{defs: defs, stack: seen, clone_counter: :counters.new(1, [:atomics])}
  end

  defp next_clone(env) do
    ctr = Map.get(env, :clone_counter) || :counters.new(1, [:atomics])
    id = :counters.get(ctr, 1)
    :counters.add(ctr, 1, 1)
    {id, Map.put(env, :clone_counter, ctr)}
  end

  defp clone_taken(body, args, env) do
    taken =
      Enum.reduce(args, all_names(body), fn arg, acc ->
        MapSet.union(acc, all_names(arg))
      end)

    taken =
      Enum.reduce(env, taken, fn
        {name, _}, acc when is_binary(name) -> MapSet.put(acc, name)
        _, acc -> acc
      end)

    defs = Map.get(env, :defs, %{})
    Enum.reduce(Map.keys(defs), taken, &MapSet.put(&2, &1))
  end

  defp freshen(term, taken, clone) do
    case freshen1(term, taken, %{}, 0, clone) do
      {:ok, term, _} -> {:ok, term}
      other -> other
    end
  end

  defp freshen1({:var, name}, _taken, scope, n, _clone) do
    case Map.fetch(scope, name) do
      {:ok, fresh} -> {:ok, {:var, fresh}, n}
      :error -> {:ok, {:var, name}, n}
    end
  end

  defp freshen1({:def, name}, _taken, _scope, n, _clone), do: {:ok, {:def, name}, n}
  defp freshen1({:open, name}, _taken, _scope, n, _clone), do: {:ok, {:open, name}, n}

  defp freshen1({:lam, q, ty, name, body}, taken, scope, n, clone) do
    with {:ok, ty2, n} <- freshen1(ty, taken, scope, n, clone),
         {:ok, fresh, n} <- alloc_name(taken, n, clone),
         {:ok, body2, n} <- freshen1(body, taken, Map.put(scope, name, fresh), n, clone) do
      {:ok, {:lam, q, ty2, fresh, body2}, n}
    end
  end

  defp freshen1({:pi, q, ty, name, body}, taken, scope, n, clone) do
    with {:ok, ty2, n} <- freshen1(ty, taken, scope, n, clone),
         {:ok, fresh, n} <- alloc_name(taken, n, clone),
         {:ok, body2, n} <- freshen1(body, taken, Map.put(scope, name, fresh), n, clone) do
      {:ok, {:pi, q, ty2, fresh, body2}, n}
    end
  end

  defp freshen1({:letp, e, a, b, body}, taken, scope, n, clone) do
    with {:ok, e2, n} <- freshen1(e, taken, scope, n, clone),
         {:ok, a2, n} <- alloc_name(taken, n, clone),
         {:ok, b2, n} <- alloc_name(taken, n, clone),
         {:ok, body2, n} <-
           freshen1(body, taken, scope |> Map.put(a, a2) |> Map.put(b, b2), n, clone) do
      {:ok, {:letp, e2, a2, b2, body2}, n}
    end
  end

  defp freshen1({:nu, name, body}, taken, scope, n, clone) do
    with {:ok, fresh, n} <- alloc_name(taken, n, clone),
         {:ok, body2, n} <- freshen1(body, taken, Map.put(scope, name, fresh), n, clone) do
      {:ok, {:nu, fresh, body2}, n}
    end
  end

  defp freshen1({:mnat, e, x, p, z, y, s}, taken, scope, n, clone) do
    with {:ok, e2, n} <- freshen1(e, taken, scope, n, clone),
         {:ok, x2, n} <- alloc_name(taken, n, clone),
         {:ok, p2, n} <- freshen1(p, taken, Map.put(scope, x, x2), n, clone),
         {:ok, z2, n} <- freshen1(z, taken, scope, n, clone),
         {:ok, y2, n} <- alloc_name(taken, n, clone),
         {:ok, s2, n} <- freshen1(s, taken, Map.put(scope, y, y2), n, clone) do
      {:ok, {:mnat, e2, x2, p2, z2, y2, s2}, n}
    end
  end

  defp freshen1({tag, e, x, p, bs}, taken, scope, n, clone)
       when tag in [:mdata, :mwbool, :mopt] do
    with {:ok, e2, n} <- freshen1(e, taken, scope, n, clone),
         {:ok, x2, n} <- alloc_name(taken, n, clone),
         {:ok, p2, n} <- freshen1(p, taken, Map.put(scope, x, x2), n, clone),
         {:ok, bs2, n} <- freshen_arms(bs, taken, scope, n, clone) do
      {:ok, {tag, e2, x2, p2, bs2}, n}
    end
  end

  defp freshen1({:memp, e, x, p}, taken, scope, n, clone) do
    with {:ok, e2, n} <- freshen1(e, taken, scope, n, clone),
         {:ok, x2, n} <- alloc_name(taken, n, clone),
         {:ok, p2, n} <- freshen1(p, taken, Map.put(scope, x, x2), n, clone) do
      {:ok, {:memp, e2, x2, p2}, n}
    end
  end

  defp freshen1({:munit, e, x, p, u}, taken, scope, n, clone) do
    with {:ok, e2, n} <- freshen1(e, taken, scope, n, clone),
         {:ok, x2, n} <- alloc_name(taken, n, clone),
         {:ok, p2, n} <- freshen1(p, taken, Map.put(scope, x, x2), n, clone),
         {:ok, u2, n} <- freshen1(u, taken, scope, n, clone) do
      {:ok, {:munit, e2, x2, p2, u2}, n}
    end
  end

  defp freshen1({:rwt, e, x, p, t}, taken, scope, n, clone) do
    with {:ok, e2, n} <- freshen1(e, taken, scope, n, clone),
         {:ok, x2, n} <- alloc_name(taken, n, clone),
         {:ok, p2, n} <- freshen1(p, taken, Map.put(scope, x, x2), n, clone),
         {:ok, t2, n} <- freshen1(t, taken, scope, n, clone) do
      {:ok, {:rwt, e2, x2, p2, t2}, n}
    end
  end

  defp freshen1({:matom, e, x, p, bs}, taken, scope, n, clone) do
    with {:ok, e2, n} <- freshen1(e, taken, scope, n, clone),
         {:ok, x2, n} <- alloc_name(taken, n, clone),
         {:ok, p2, n} <- freshen1(p, taken, Map.put(scope, x, x2), n, clone),
         {:ok, bs2, n} <- freshen_matom(bs, taken, scope, n, clone) do
      {:ok, {:matom, e2, x2, p2, bs2}, n}
    end
  end

  defp freshen1({:pathp, x, ty, a, b}, taken, scope, n, clone) do
    with {:ok, x2, n} <- alloc_name(taken, n, clone),
         {:ok, ty2, n} <- freshen1(ty, taken, Map.put(scope, x, x2), n, clone),
         {:ok, a2, n} <- freshen1(a, taken, scope, n, clone),
         {:ok, b2, n} <- freshen1(b, taken, scope, n, clone) do
      {:ok, {:pathp, x2, ty2, a2, b2}, n}
    end
  end

  defp freshen1({:plam, x, body}, taken, scope, n, clone) do
    with {:ok, x2, n} <- alloc_name(taken, n, clone),
         {:ok, body2, n} <- freshen1(body, taken, Map.put(scope, x, x2), n, clone) do
      {:ok, {:plam, x2, body2}, n}
    end
  end

  defp freshen1({:coe, r, s, i, a, e}, taken, scope, n, clone) do
    with {:ok, r2, n} <- freshen1(r, taken, scope, n, clone),
         {:ok, s2, n} <- freshen1(s, taken, scope, n, clone),
         {:ok, i2, n} <- alloc_name(taken, n, clone),
         {:ok, a2, n} <- freshen1(a, taken, Map.put(scope, i, i2), n, clone),
         {:ok, e2, n} <- freshen1(e, taken, scope, n, clone) do
      {:ok, {:coe, r2, s2, i2, a2, e2}, n}
    end
  end

  defp freshen1({:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, taken, scope, n, clone) do
    with {:ok, r2, n} <- freshen1(r, taken, scope, n, clone),
         {:ok, s2, n} <- freshen1(s, taken, scope, n, clone),
         {:ok, j2, n} <- alloc_name(taken, n, clone),
         {:ok, a2, n} <- freshen1(a, taken, Map.put(scope, j, j2), n, clone),
         {:ok, x2, n} <- freshen1(x, taken, scope, n, clone),
         {:ok, k02, n} <- alloc_name(taken, n, clone),
         {:ok, u02, n} <- freshen1(u0, taken, Map.put(scope, k0, k02), n, clone),
         {:ok, k12, n} <- alloc_name(taken, n, clone),
         {:ok, u12, n} <- freshen1(u1, taken, Map.put(scope, k1, k12), n, clone),
         {:ok, jc2, n} <- alloc_name(taken, n, clone),
         {:ok, c2, n} <- freshen1(c, taken, Map.put(scope, jc, jc2), n, clone) do
      {:ok, {:hcom, r2, s2, j2, a2, x2, k02, u02, k12, u12, jc2, c2}, n}
    end
  end

  defp freshen1(t, taken, scope, n, clone) when is_tuple(t) do
    case freshen_list(Tuple.to_list(t), taken, scope, n, clone, []) do
      {:ok, elems, n} -> {:ok, List.to_tuple(elems), n}
      other -> other
    end
  end

  defp freshen1(t, taken, scope, n, clone) when is_list(t) do
    freshen_list(t, taken, scope, n, clone, [])
  end

  defp freshen1(t, _taken, _scope, n, _clone), do: {:ok, t, n}

  defp freshen_list([], _taken, _scope, n, _clone, acc), do: {:ok, Enum.reverse(acc), n}

  defp freshen_list([head | tail], taken, scope, n, clone, acc) do
    case freshen1(head, taken, scope, n, clone) do
      {:ok, head, n} -> freshen_list(tail, taken, scope, n, clone, [head | acc])
      other -> other
    end
  end

  defp freshen_arms([], _taken, _scope, n, _clone), do: {:ok, [], n}

  defp freshen_arms([{ctor, binders, body} | rest], taken, scope, n, clone) do
    with {:ok, binders2, arm_scope, n} <- bind_fresh(binders, taken, scope, n, clone),
         {:ok, body2, n} <- freshen1(body, taken, arm_scope, n, clone),
         {:ok, rest2, n} <- freshen_arms(rest, taken, scope, n, clone) do
      {:ok, [{ctor, binders2, body2} | rest2], n}
    end
  end

  defp freshen_arms(_bs, _taken, _scope, _n, _clone), do: {:error, @capture_reason}

  defp freshen_matom([], _taken, _scope, n, _clone), do: {:ok, [], n}

  defp freshen_matom([{ctor, body} | rest], taken, scope, n, clone) do
    with {:ok, body, n} <- freshen1(body, taken, scope, n, clone),
         {:ok, rest, n} <- freshen_matom(rest, taken, scope, n, clone) do
      {:ok, [{ctor, body} | rest], n}
    end
  end

  defp freshen_matom(_bs, _taken, _scope, _n, _clone), do: {:error, @capture_reason}

  defp bind_fresh([], _taken, scope, n, _clone), do: {:ok, [], scope, n}

  defp bind_fresh([name | rest], taken, scope, n, clone) when is_binary(name) do
    with {:ok, fresh, n} <- alloc_name(taken, n, clone),
         {:ok, rest, scope, n} <- bind_fresh(rest, taken, Map.put(scope, name, fresh), n, clone) do
      {:ok, [fresh | rest], scope, n}
    end
  end

  defp bind_fresh(_binders, _taken, _scope, _n, _clone), do: {:error, @capture_reason}

  defp alloc_name(taken, n, clone, guard \\ 0)

  defp alloc_name(_taken, _n, _clone, guard) when guard > 10_000, do: {:error, @capture_reason}

  defp alloc_name(taken, n, clone, guard) do
    cand = "v_#{clone}_#{n}"

    if MapSet.member?(taken, cand) do
      alloc_name(taken, n + 1, clone, guard + 1)
    else
      {:ok, cand, n + 1}
    end
  end

  # Value-position free names. A name in function position is a call.
  # A domain is a type. Neither is an identity the caller can shadow.
  defp seal_free(term, args, env) do
    defs = Map.get(env, :defs, %{})
    locals = env_locals(env)

    arg_free =
      Enum.reduce(args, MapSet.new(), fn arg, acc ->
        MapSet.union(acc, value_free(arg))
      end)

    clash =
      Enum.find(value_free(term), fn name ->
        not is_map_key(defs, name) and
          (MapSet.member?(locals, name) or MapSet.member?(arg_free, name))
      end)

    if clash == nil do
      {:ok, seal(term, defs)}
    else
      {:error, @capture_reason}
    end
  end

  defp env_locals(env) do
    Enum.reduce(env, MapSet.new(), fn
      {name, {:word, _, _}}, acc when is_binary(name) -> MapSet.put(acc, name)
      {name, :index}, acc when is_binary(name) -> MapSet.put(acc, name)
      _, acc -> acc
    end)
  end

  defp value_free(term), do: value_free(term, MapSet.new(), false)

  defp value_free({:var, name}, bound, false) do
    if MapSet.member?(bound, name), do: MapSet.new(), else: MapSet.new([name])
  end

  defp value_free({:var, _}, _bound, true), do: MapSet.new()
  defp value_free({:def, _}, _bound, _head?), do: MapSet.new()
  defp value_free({:open, _}, _bound, _head?), do: MapSet.new()

  defp value_free({:app, f, a}, bound, _head?) do
    MapSet.union(value_free(f, bound, true), value_free(a, bound, false))
  end

  defp value_free({:lam, _, _ty, name, body}, bound, _head?) do
    value_free(body, MapSet.put(bound, name), false)
  end

  defp value_free({:pi, _, _, _, _}, _bound, _head?), do: MapSet.new()
  defp value_free({:pathp, _, _, _, _}, _bound, _head?), do: MapSet.new()
  defp value_free({:trunc, _}, _bound, _head?), do: MapSet.new()
  defp value_free({:quot, _, _}, _bound, _head?), do: MapSet.new()

  defp value_free({:plam, name, body}, bound, _head?) do
    value_free(body, MapSet.put(bound, name), false)
  end

  defp value_free({:coe, r, s, _i, _a, e}, bound, _head?) do
    [value_free(r, bound, false), value_free(s, bound, false), value_free(e, bound, false)]
    |> Enum.reduce(MapSet.new(), &MapSet.union/2)
  end

  defp value_free({:hcom, r, s, _j, _a, x, k0, u0, k1, u1, jc, c}, bound, _head?) do
    [
      value_free(r, bound, false),
      value_free(s, bound, false),
      value_free(x, bound, false),
      value_free(u0, MapSet.put(bound, k0), false),
      value_free(u1, MapSet.put(bound, k1), false),
      value_free(c, MapSet.put(bound, jc), false)
    ]
    |> Enum.reduce(MapSet.new(), &MapSet.union/2)
  end

  defp value_free({:letp, e, a, b, body}, bound, _head?) do
    inner = bound |> MapSet.put(a) |> MapSet.put(b)

    MapSet.union(value_free(e, bound, false), value_free(body, inner, false))
  end

  defp value_free({:nu, name, body}, bound, _head?) do
    value_free(body, MapSet.put(bound, name), false)
  end

  defp value_free({:ann, e, _ty}, bound, head?), do: value_free(e, bound, head?)

  defp value_free({:mnat, e, x, p, z, y, s}, bound, _head?) do
    [
      value_free(e, bound, false),
      value_free(p, MapSet.put(bound, x), false),
      value_free(z, bound, false),
      value_free(s, MapSet.put(bound, y), false)
    ]
    |> union_free()
  end

  defp value_free({tag, e, x, p, bs}, bound, _head?) when tag in [:mdata, :mwbool, :mopt] do
    base =
      MapSet.union(value_free(e, bound, false), value_free(p, MapSet.put(bound, x), false))

    Enum.reduce(bs, base, fn {_ctor, binders, body}, acc ->
      inner = bind_set(binders, bound)
      MapSet.union(acc, value_free(body, inner, false))
    end)
  end

  defp value_free({:memp, e, x, p}, bound, _head?) do
    MapSet.union(value_free(e, bound, false), value_free(p, MapSet.put(bound, x), false))
  end

  defp value_free({:munit, e, x, p, u}, bound, _head?) do
    [
      value_free(e, bound, false),
      value_free(p, MapSet.put(bound, x), false),
      value_free(u, bound, false)
    ]
    |> union_free()
  end

  defp value_free({:rwt, e, x, p, t}, bound, _head?) do
    [
      value_free(e, bound, false),
      value_free(p, MapSet.put(bound, x), false),
      value_free(t, bound, false)
    ]
    |> union_free()
  end

  defp value_free({:matom, e, x, p, bs}, bound, _head?) do
    base =
      MapSet.union(value_free(e, bound, false), value_free(p, MapSet.put(bound, x), false))

    Enum.reduce(bs, base, fn {_ctor, body}, acc ->
      MapSet.union(acc, value_free(body, bound, false))
    end)
  end

  defp value_free(t, bound, _head?) when is_tuple(t) do
    t
    |> Tuple.to_list()
    |> Enum.reduce(MapSet.new(), &MapSet.union(value_free(&1, bound, false), &2))
  end

  defp value_free(t, bound, _head?) when is_list(t) do
    Enum.reduce(t, MapSet.new(), &MapSet.union(value_free(&1, bound, false), &2))
  end

  defp value_free(_t, _bound, _head?), do: MapSet.new()

  defp union_free(sets), do: Enum.reduce(sets, MapSet.new(), &MapSet.union/2)

  defp bind_set(binders, bound) when is_list(binders) do
    Enum.reduce(binders, bound, fn
      name, acc when is_binary(name) -> MapSet.put(acc, name)
      _, acc -> acc
    end)
  end

  defp bind_set(_binders, bound), do: bound

  defp seal(term, defs), do: seal(term, defs, false)

  defp seal({:var, name}, _defs, true), do: {:var, name}

  defp seal({:var, name}, defs, false) do
    if is_map_key(defs, name), do: {:open, name}, else: {:var, name}
  end

  defp seal({:def, name}, _defs, true), do: {:def, name}
  defp seal({:def, name}, _defs, false), do: {:open, name}
  defp seal({:open, name}, _defs, _head?), do: {:open, name}

  defp seal({:app, f, a}, defs, _head?) do
    {:app, seal(f, defs, true), seal(a, defs, false)}
  end

  defp seal({:lam, q, ty, name, body}, defs, _head?) do
    {:lam, q, ty, name, seal(body, defs, false)}
  end

  defp seal({:pi, q, ty, name, body}, _defs, _head?), do: {:pi, q, ty, name, body}
  defp seal({:pathp, name, ty, a, b}, _defs, _head?), do: {:pathp, name, ty, a, b}
  defp seal({:trunc, a}, _defs, _head?), do: {:trunc, a}
  defp seal({:quot, a, r}, _defs, _head?), do: {:quot, a, r}
  defp seal({:plam, name, body}, defs, _head?), do: {:plam, name, seal(body, defs, false)}

  defp seal({:coe, r, s, i, a, e}, defs, _head?),
    do: {:coe, seal(r, defs, false), seal(s, defs, false), i, a, seal(e, defs, false)}

  defp seal({:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, defs, _head?) do
    {:hcom, seal(r, defs, false), seal(s, defs, false), j, a, seal(x, defs, false), k0,
     seal(u0, defs, false), k1, seal(u1, defs, false), jc, seal(c, defs, false)}
  end

  defp seal({:letp, e, a, b, body}, defs, _head?) do
    {:letp, seal(e, defs, false), a, b, seal(body, defs, false)}
  end

  defp seal({:nu, name, body}, defs, _head?), do: {:nu, name, seal(body, defs, false)}
  defp seal({:ann, e, ty}, defs, head?), do: {:ann, seal(e, defs, head?), ty}

  defp seal({:mnat, e, x, p, z, y, s}, defs, _head?) do
    {:mnat, seal(e, defs, false), x, seal(p, defs, false), seal(z, defs, false), y,
     seal(s, defs, false)}
  end

  defp seal({tag, e, x, p, bs}, defs, _head?) when tag in [:mdata, :mwbool, :mopt] do
    bs =
      Enum.map(bs, fn {ctor, binders, body} ->
        {ctor, binders, seal(body, defs, false)}
      end)

    {tag, seal(e, defs, false), x, seal(p, defs, false), bs}
  end

  defp seal({:memp, e, x, p}, defs, _head?) do
    {:memp, seal(e, defs, false), x, seal(p, defs, false)}
  end

  defp seal({:munit, e, x, p, u}, defs, _head?) do
    {:munit, seal(e, defs, false), x, seal(p, defs, false), seal(u, defs, false)}
  end

  defp seal({:rwt, e, x, p, t}, defs, _head?) do
    {:rwt, seal(e, defs, false), x, seal(p, defs, false), seal(t, defs, false)}
  end

  defp seal({:matom, e, x, p, bs}, defs, _head?) do
    bs = Enum.map(bs, fn {ctor, body} -> {ctor, seal(body, defs, false)} end)
    {:matom, seal(e, defs, false), x, seal(p, defs, false), bs}
  end

  defp seal(t, defs, _head?) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&seal(&1, defs, false)) |> List.to_tuple()
  end

  defp seal(t, defs, _head?) when is_list(t), do: Enum.map(t, &seal(&1, defs, false))
  defp seal(t, _defs, _head?), do: t

  # Capture-avoiding substitution for every binder of the named FOAS.
  # Beta freshens the clone first. This walk still renames a binder that
  # is free in the substitute, and a binder that is the name being
  # replaced still shadows the body. Domains and scrutinees stay outside
  # their binders.
  defp subst(term, name, arg) do
    subst1(term, name, arg, free_names(arg))
  end

  defp subst1({:var, name}, name, arg, _free), do: arg
  defp subst1({:var, other}, _name, _arg, _free), do: {:var, other}

  defp subst1({:lam, q, ty, bname, body}, name, arg, free) do
    ty2 = subst1(ty, name, arg, free)
    {bname2, body2} = under([bname], body, name, arg, free)
    {:lam, q, ty2, bname2, body2}
  end

  defp subst1({:pi, q, ty, bname, body}, name, arg, free) do
    ty2 = subst1(ty, name, arg, free)
    {bname2, body2} = under([bname], body, name, arg, free)
    {:pi, q, ty2, bname2, body2}
  end

  defp subst1({:letp, e, a, b, body}, name, arg, free) do
    e2 = subst1(e, name, arg, free)
    {[a2, b2], body2} = under_many([a, b], body, name, arg, free)
    {:letp, e2, a2, b2, body2}
  end

  defp subst1({:nu, bname, body}, name, arg, free) do
    {bname2, body2} = under([bname], body, name, arg, free)
    {:nu, bname2, body2}
  end

  defp subst1({:mnat, e, x, p, z, y, s}, name, arg, free) do
    e2 = subst1(e, name, arg, free)
    {x2, p2} = under([x], p, name, arg, free)
    z2 = subst1(z, name, arg, free)
    {y2, s2} = under([y], s, name, arg, free)
    {:mnat, e2, x2, p2, z2, y2, s2}
  end

  defp subst1({:mdata, e, x, p, bs}, name, arg, free) do
    bind_data(:mdata, e, x, p, bs, name, arg, free)
  end

  defp subst1({:mwbool, e, x, p, bs}, name, arg, free) do
    bind_data(:mwbool, e, x, p, bs, name, arg, free)
  end

  defp subst1({:mopt, e, x, p, bs}, name, arg, free) do
    bind_data(:mopt, e, x, p, bs, name, arg, free)
  end

  defp subst1({:memp, e, x, p}, name, arg, free) do
    e2 = subst1(e, name, arg, free)
    {x2, p2} = under([x], p, name, arg, free)
    {:memp, e2, x2, p2}
  end

  defp subst1({:munit, e, x, p, u}, name, arg, free) do
    e2 = subst1(e, name, arg, free)
    {x2, p2} = under([x], p, name, arg, free)
    {:munit, e2, x2, p2, subst1(u, name, arg, free)}
  end

  defp subst1({:rwt, e, x, p, t}, name, arg, free) do
    e2 = subst1(e, name, arg, free)
    {x2, p2} = under([x], p, name, arg, free)
    {:rwt, e2, x2, p2, subst1(t, name, arg, free)}
  end

  defp subst1({:matom, e, x, p, bs}, name, arg, free) do
    e2 = subst1(e, name, arg, free)
    {x2, p2} = under([x], p, name, arg, free)

    bs2 =
      Enum.map(bs, fn {ctor, body} ->
        {ctor, subst1(body, name, arg, free)}
      end)

    {:matom, e2, x2, p2, bs2}
  end

  defp subst1({:pathp, x, ty, a, b}, name, arg, free) do
    {x2, ty2} = under([x], ty, name, arg, free)
    {:pathp, x2, ty2, subst1(a, name, arg, free), subst1(b, name, arg, free)}
  end

  defp subst1({:plam, x, body}, name, arg, free) do
    {x2, body2} = under([x], body, name, arg, free)
    {:plam, x2, body2}
  end

  defp subst1({:coe, r, s, i, a, e}, name, arg, free) do
    {i2, a2} = under([i], a, name, arg, free)

    {:coe, subst1(r, name, arg, free), subst1(s, name, arg, free), i2, a2,
     subst1(e, name, arg, free)}
  end

  defp subst1({:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, name, arg, free) do
    {j2, a2} = under([j], a, name, arg, free)
    {k02, u02} = under([k0], u0, name, arg, free)
    {k12, u12} = under([k1], u1, name, arg, free)
    {jc2, c2} = under([jc], c, name, arg, free)

    {:hcom, subst1(r, name, arg, free), subst1(s, name, arg, free), j2, a2,
     subst1(x, name, arg, free), k02, u02, k12, u12, jc2, c2}
  end

  defp subst1(t, name, arg, free) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&subst1(&1, name, arg, free)) |> List.to_tuple()
  end

  defp subst1(t, name, arg, free) when is_list(t), do: Enum.map(t, &subst1(&1, name, arg, free))
  defp subst1(t, _name, _arg, _free), do: t

  defp bind_data(tag, e, x, p, bs, name, arg, free) do
    e2 = subst1(e, name, arg, free)
    {x2, p2} = under([x], p, name, arg, free)

    bs2 =
      Enum.map(bs, fn {ctor, binders, body} ->
        {binders2, body2} = under_many(binders, body, name, arg, free)
        {ctor, binders2, body2}
      end)

    {tag, e2, x2, p2, bs2}
  end

  defp under([bname], body, name, arg, free) do
    {[bname2], body2} = under_many([bname], body, name, arg, free)
    {bname2, body2}
  end

  defp under_many(binders, body, name, arg, free) do
    if is_list(binders) and name in binders do
      {binders, body}
    else
      {binders2, body2} = rename_clashing(binders, body, free, name, arg)
      {binders2, subst1(body2, name, arg, free)}
    end
  end

  defp rename_clashing(binders, body, free, name, arg) do
    Enum.reduce(Enum.with_index(binders), {[], body}, fn {bname, i}, {acc, body} ->
      if MapSet.member?(free, bname) do
        fresh = fresh_name(bname, i, body, arg, name, free, acc)
        {acc ++ [fresh], rename(body, bname, fresh)}
      else
        {acc ++ [bname], body}
      end
    end)
  end

  defp fresh_name(base, i, body, arg, name, free, taken) do
    used =
      free
      |> MapSet.union(all_names(body))
      |> MapSet.union(all_names(arg))
      |> MapSet.put(name)
      |> MapSet.union(MapSet.new(taken))

    Stream.iterate(0, &(&1 + 1))
    |> Enum.find_value(fn n ->
      cand = base <> "__" <> Integer.to_string(i) <> "_" <> Integer.to_string(n)
      if MapSet.member?(used, cand), do: nil, else: cand
    end)
  end

  defp rename({:var, name}, name, fresh), do: {:var, fresh}
  defp rename({:var, other}, _name, _fresh), do: {:var, other}

  defp rename({:lam, q, ty, name, body}, name, fresh) do
    {:lam, q, rename(ty, name, fresh), name, body}
  end

  defp rename({:lam, q, ty, bname, body}, name, fresh) do
    {:lam, q, rename(ty, name, fresh), bname, rename(body, name, fresh)}
  end

  defp rename({:pi, q, ty, name, body}, name, fresh) do
    {:pi, q, rename(ty, name, fresh), name, body}
  end

  defp rename({:pi, q, ty, bname, body}, name, fresh) do
    {:pi, q, rename(ty, name, fresh), bname, rename(body, name, fresh)}
  end

  defp rename({:letp, e, a, b, body}, name, fresh) do
    e2 = rename(e, name, fresh)

    cond do
      a == name or b == name -> {:letp, e2, a, b, body}
      true -> {:letp, e2, a, b, rename(body, name, fresh)}
    end
  end

  defp rename({:nu, name, body}, name, _fresh), do: {:nu, name, body}
  defp rename({:nu, bname, body}, name, fresh), do: {:nu, bname, rename(body, name, fresh)}

  defp rename({:mnat, e, x, p, z, y, s}, name, fresh) do
    e2 = rename(e, name, fresh)
    p2 = if(x == name, do: p, else: rename(p, name, fresh))
    z2 = rename(z, name, fresh)
    s2 = if(y == name, do: s, else: rename(s, name, fresh))
    {:mnat, e2, x, p2, z2, y, s2}
  end

  defp rename({tag, e, x, p, bs}, name, fresh) when tag in [:mdata, :mwbool, :mopt] do
    e2 = rename(e, name, fresh)
    p2 = if(x == name, do: p, else: rename(p, name, fresh))

    bs2 =
      Enum.map(bs, fn {ctor, binders, body} ->
        body2 =
          if(is_list(binders) and name in binders, do: body, else: rename(body, name, fresh))

        {ctor, binders, body2}
      end)

    {tag, e2, x, p2, bs2}
  end

  defp rename({:memp, e, x, p}, name, fresh) do
    {:memp, rename(e, name, fresh), x, if(x == name, do: p, else: rename(p, name, fresh))}
  end

  defp rename({:munit, e, x, p, u}, name, fresh) do
    {:munit, rename(e, name, fresh), x, if(x == name, do: p, else: rename(p, name, fresh)),
     rename(u, name, fresh)}
  end

  defp rename({:rwt, e, x, p, t}, name, fresh) do
    {:rwt, rename(e, name, fresh), x, if(x == name, do: p, else: rename(p, name, fresh)),
     rename(t, name, fresh)}
  end

  defp rename({:matom, e, x, p, bs}, name, fresh) do
    e2 = rename(e, name, fresh)
    p2 = if(x == name, do: p, else: rename(p, name, fresh))
    bs2 = Enum.map(bs, fn {ctor, body} -> {ctor, rename(body, name, fresh)} end)
    {:matom, e2, x, p2, bs2}
  end

  defp rename({:pathp, x, ty, a, b}, name, fresh) do
    ty2 = if(x == name, do: ty, else: rename(ty, name, fresh))
    {:pathp, x, ty2, rename(a, name, fresh), rename(b, name, fresh)}
  end

  defp rename({:plam, name, body}, name, _fresh), do: {:plam, name, body}
  defp rename({:plam, bname, body}, name, fresh), do: {:plam, bname, rename(body, name, fresh)}

  defp rename({:coe, r, s, i, a, e}, name, fresh) do
    a2 = if(i == name, do: a, else: rename(a, name, fresh))
    {:coe, rename(r, name, fresh), rename(s, name, fresh), i, a2, rename(e, name, fresh)}
  end

  defp rename({:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, name, fresh) do
    a2 = if(j == name, do: a, else: rename(a, name, fresh))
    u02 = if(k0 == name, do: u0, else: rename(u0, name, fresh))
    u12 = if(k1 == name, do: u1, else: rename(u1, name, fresh))
    c2 = if(jc == name, do: c, else: rename(c, name, fresh))

    {:hcom, rename(r, name, fresh), rename(s, name, fresh), j, a2, rename(x, name, fresh), k0,
     u02, k1, u12, jc, c2}
  end

  defp rename(t, name, fresh) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&rename(&1, name, fresh)) |> List.to_tuple()
  end

  defp rename(t, name, fresh) when is_list(t), do: Enum.map(t, &rename(&1, name, fresh))
  defp rename(t, _name, _fresh), do: t

  defp free_names(term), do: free_names(term, MapSet.new())

  defp free_names({:var, name}, bound) do
    if MapSet.member?(bound, name), do: MapSet.new(), else: MapSet.new([name])
  end

  defp free_names({:lam, _, a, x, t}, bound) do
    MapSet.union(free_names(a, bound), free_names(t, MapSet.put(bound, x)))
  end

  defp free_names({:pi, _, a, x, b}, bound) do
    MapSet.union(free_names(a, bound), free_names(b, MapSet.put(bound, x)))
  end

  defp free_names({:letp, e, a, b, t}, bound) do
    MapSet.union(
      free_names(e, bound),
      free_names(t, bound |> MapSet.put(a) |> MapSet.put(b))
    )
  end

  defp free_names({:nu, x, t}, bound), do: free_names(t, MapSet.put(bound, x))

  defp free_names({:mnat, e, x, p, z, y, s}, bound) do
    [
      free_names(e, bound),
      free_names(p, MapSet.put(bound, x)),
      free_names(z, bound),
      free_names(s, MapSet.put(bound, y))
    ]
    |> Enum.reduce(MapSet.new(), &MapSet.union/2)
  end

  defp free_names({:matom, e, x, p, bs}, bound) do
    Enum.reduce(
      bs,
      MapSet.union(free_names(e, bound), free_names(p, MapSet.put(bound, x))),
      fn {_c, body}, acc ->
        MapSet.union(acc, free_names(body, bound))
      end
    )
  end

  defp free_names({tag, e, x, p, bs}, bound) when tag in [:mdata, :mwbool, :mopt] do
    base = MapSet.union(free_names(e, bound), free_names(p, MapSet.put(bound, x)))

    Enum.reduce(bs, base, fn {_c, binders, body}, acc ->
      inner = Enum.reduce(binders, bound, &MapSet.put(&2, &1))
      MapSet.union(acc, free_names(body, inner))
    end)
  end

  defp free_names({:memp, e, x, p}, bound) do
    MapSet.union(free_names(e, bound), free_names(p, MapSet.put(bound, x)))
  end

  defp free_names({:munit, e, x, p, u}, bound) do
    [free_names(e, bound), free_names(p, MapSet.put(bound, x)), free_names(u, bound)]
    |> Enum.reduce(MapSet.new(), &MapSet.union/2)
  end

  defp free_names({:rwt, e, x, p, t}, bound) do
    [free_names(e, bound), free_names(p, MapSet.put(bound, x)), free_names(t, bound)]
    |> Enum.reduce(MapSet.new(), &MapSet.union/2)
  end

  defp free_names({:pathp, x, ty, a, b}, bound) do
    [free_names(ty, MapSet.put(bound, x)), free_names(a, bound), free_names(b, bound)]
    |> Enum.reduce(MapSet.new(), &MapSet.union/2)
  end

  defp free_names({:plam, x, t}, bound), do: free_names(t, MapSet.put(bound, x))

  defp free_names({:coe, r, s, i, a, e}, bound) do
    [
      free_names(r, bound),
      free_names(s, bound),
      free_names(a, MapSet.put(bound, i)),
      free_names(e, bound)
    ]
    |> Enum.reduce(MapSet.new(), &MapSet.union/2)
  end

  defp free_names({:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, bound) do
    [
      free_names(r, bound),
      free_names(s, bound),
      free_names(a, MapSet.put(bound, j)),
      free_names(x, bound),
      free_names(u0, MapSet.put(bound, k0)),
      free_names(u1, MapSet.put(bound, k1)),
      free_names(c, MapSet.put(bound, jc))
    ]
    |> Enum.reduce(MapSet.new(), &MapSet.union/2)
  end

  defp free_names(t, bound) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(MapSet.new(), &MapSet.union(free_names(&1, bound), &2))
  end

  defp free_names(t, bound) when is_list(t) do
    Enum.reduce(t, MapSet.new(), &MapSet.union(free_names(&1, bound), &2))
  end

  defp free_names(_t, _bound), do: MapSet.new()

  defp all_names(term) do
    all_names(term, MapSet.new())
  end

  defp all_names(s, acc) when is_binary(s), do: MapSet.put(acc, s)

  defp all_names(t, acc) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(acc, &all_names/2)
  end

  defp all_names(t, acc) when is_list(t), do: Enum.reduce(t, acc, &all_names/2)
  defp all_names(_t, acc), do: acc

  defp lams(term, acc \\ [])
  defp lams({:lam, q, ty, name, body}, acc), do: lams(body, [{q, ty, name} | acc])
  defp lams(body, acc), do: {Enum.reverse(acc), body}

  defp one_lam({:lam, _, _, name, body}), do: {:ok, name, body}
  defp one_lam(_), do: :error

  defp two_lam({:lam, _, _, x, {:lam, _, _, y, body}}), do: {:ok, x, y, body}
  defp two_lam(_), do: :error

  defp five_lam(
         {:lam, _, _, a, {:lam, _, _, b, {:lam, _, _, c, {:lam, _, _, d, {:lam, _, _, e, body}}}}}
       ),
       do: {:ok, a, b, c, d, e, body}

  defp five_lam(_), do: :error

  defp spine(term, acc \\ [])
  defp spine({:app, f, a}, acc), do: spine(f, [a | acc])
  defp spine({:var, name}, acc), do: {name, acc}
  defp spine({:def, name}, acc), do: {name, acc}
  defp spine({:open, name}, acc), do: {name, acc}
  defp spine(_, _), do: nil

  defp var_name({:var, name}), do: {:ok, name}
  defp var_name(_), do: :error

  defp as_kind({:word, {:ty, :u32}, []}), do: {:ok, :u32}
  defp as_kind({:word, {:ty, :u8}, []}), do: {:ok, :u8}
  defp as_kind({:word, {:ty, :u64}, []}), do: {:error, "U64 is outside the U32 fragment"}
  defp as_kind({:word, {:ty, :i64}, []}), do: {:error, "I64 is outside the U32 fragment"}
  defp as_kind(:i64), do: {:error, "I64 is outside the U32 fragment"}
  defp as_kind(:f32ty), do: {:ok, :f32}
  defp as_kind({:var, "U32"}), do: {:ok, :u32}
  defp as_kind({:var, "U8"}), do: {:ok, :u8}
  defp as_kind({:var, "U64"}), do: {:error, "U64 is outside the U32 fragment"}
  defp as_kind({:var, "I64"}), do: {:error, "I64 is outside the U32 fragment"}
  defp as_kind({:var, "F32"}), do: {:ok, :f32}
  defp as_kind(_), do: {:error, "non-scalar body is outside the U32 fragment"}

  defp word_const({:word, {:of, k}, [n]}) when k in [:u8, :u32] do
    case nat_lit(n) do
      {:ok, v} -> {:ok, rem(v, modulus(k))}
      :error -> :error
    end
  end

  defp word_const({:word, {:lit, k, n}, []}) when k in [:u8, :u32] and is_integer(n),
    do: {:ok, n}

  defp word_const(_), do: :error

  defp nat_lit(:ze), do: {:ok, 0}
  defp nat_lit(n) when is_integer(n) and n >= 0, do: {:ok, n}
  defp nat_lit({:nat, n}) when is_integer(n) and n >= 0, do: {:ok, n}

  defp nat_lit({:su, n}) do
    case nat_lit(n) do
      {:ok, k} -> {:ok, k + 1}
      :error -> :error
    end
  end

  defp nat_lit(_), do: :error

  defp shift_uses(spec, defs) do
    term = spec |> spec_term() |> expand_term(defs)
    %{shr: uses_op_term?(term, :shr), shl: uses_op_term?(term, :shl)}
  end

  defp spec_term(%{fun: {:map, _, body}}), do: body
  defp spec_term(%{fun: {:zip, _, _, body}}), do: body
  defp spec_term(%{fun: {:gen, _, body}}), do: body
  defp spec_term(%{fun: {:fold, _, _, _, _, _, body, zero}}), do: {:pair, body, zero}
  defp spec_term(%{fun: :gather, index: ix}), do: ix
  defp spec_term(%{monoid: {lam, _}}), do: lam
  defp spec_term(_), do: nil

  # Inline every called helper so a shift hidden in a definition is visible.
  # The same beta as the compiler. Recursion stops at the seen stack.
  defp expand_term(nil, _defs), do: nil
  defp expand_term(term, defs), do: expand_term(term, defs, [])

  defp expand_term({:open, name}, defs, seen), do: expand_def(name, defs, seen)
  defp expand_term({:def, name}, defs, seen), do: expand_def(name, defs, seen)

  defp expand_term({:app, _, _} = app, defs, seen) do
    case spine(app) do
      {name, args} when is_binary(name) and is_map_key(defs, name) ->
        if name in seen do
          expand_children(app, defs, seen)
        else
          args = Enum.map(args, &expand_term(&1, defs, seen))

          case beta(defs[name].body, args, beta_env(defs, seen)) do
            {:ok, body, _} -> expand_term(body, defs, [name | seen])
            _ -> expand_children(app, defs, seen)
          end
        end

      _ ->
        expand_children(app, defs, seen)
    end
  end

  defp expand_term(t, defs, seen) when is_tuple(t), do: expand_children(t, defs, seen)
  defp expand_term(t, defs, seen) when is_list(t), do: Enum.map(t, &expand_term(&1, defs, seen))
  defp expand_term(t, _defs, _seen), do: t

  defp expand_def(name, defs, seen) do
    if is_map_key(defs, name) and name not in seen do
      case beta(defs[name].body, [], beta_env(defs, seen)) do
        {:ok, body, _} -> expand_term(body, defs, [name | seen])
        _ -> {:open, name}
      end
    else
      {:open, name}
    end
  end

  defp expand_children(t, defs, seen) do
    t |> Tuple.to_list() |> Enum.map(&expand_term(&1, defs, seen)) |> List.to_tuple()
  end

  defp uses_op_term?({:word, op, _args}, op), do: true

  defp uses_op_term?(t, op) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.any?(&uses_op_term?(&1, op))

  defp uses_op_term?(t, op) when is_list(t), do: Enum.any?(t, &uses_op_term?(&1, op))
  defp uses_op_term?(_, _), do: false

  defp mentions?(name, {:var, name}), do: true
  defp mentions?(name, {:lam, _, _, name, _}), do: false
  defp mentions?(name, {:lam, _, _, _, body}), do: mentions?(name, body)

  defp mentions?(name, t) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.any?(&mentions?(name, &1))

  defp mentions?(name, t) when is_list(t), do: Enum.any?(t, &mentions?(name, &1))
  defp mentions?(_, _), do: false

  defp forbidden(term), do: forbidden(term, nil)

  defp forbidden(:i64, _), do: "I64 is outside the U32 fragment"
  defp forbidden(:f32ty, _), do: "F32 is outside the U32 fragment"
  defp forbidden(:addt, _), do: "F32 is outside the U32 fragment"
  defp forbidden({:ty, :u64}, _), do: "U64 is outside the U32 fragment"
  defp forbidden({:ty, :i64}, _), do: "I64 is outside the U32 fragment"
  defp forbidden({:of, :u64}, _), do: "U64 is outside the U32 fragment"
  defp forbidden({:of, :i64}, _), do: "I64 is outside the U32 fragment"
  defp forbidden({:var, "U64"}, _), do: "U64 is outside the U32 fragment"
  defp forbidden({:var, "I64"}, _), do: "I64 is outside the U32 fragment"
  defp forbidden({:var, "F32"}, _), do: "F32 is outside the U32 fragment"
  defp forbidden({:toi64, _}, _), do: "I64 is outside the U32 fragment"
  defp forbidden({:tensor, _, _}, _), do: "F32 is outside the U32 fragment"
  defp forbidden({:addt, _, _}, _), do: "F32 is outside the U32 fragment"
  defp forbidden({:packi, _, _}, _), do: "F32 is outside the U32 fragment"
  defp forbidden({:bufty, _}, _), do: "Buf is outside the U32 fragment"
  defp forbidden({:withbuf, _, _, _, _, _}, _), do: "Buf is outside the U32 fragment"
  defp forbidden({:buflen, _}, _), do: "Buf is outside the U32 fragment"
  defp forbidden({:bufget, _, _}, _), do: "Buf is outside the U32 fragment"
  defp forbidden({:bufset, _, _, _}, _), do: "Buf is outside the U32 fragment"
  defp forbidden({:bufswap, _, _, _}, _), do: "Buf is outside the U32 fragment"

  defp forbidden({:word, op, _}, _)
       when op in [:div, :rem, :cadd, :csub, :cmul, :ton, :link, :law] do
    "#{op_name(op)} is outside the U32 fragment"
  end

  defp forbidden(t, acc) when is_tuple(t) do
    Enum.find_value(Tuple.to_list(t), acc, &forbidden(&1, nil))
  end

  defp forbidden(t, acc) when is_list(t) do
    Enum.find_value(t, acc, &forbidden(&1, nil))
  end

  defp forbidden(_, acc), do: acc

  # Scalar F32 is not hard: an element combinator may carry it. Tensor,
  # addt, packi, and the non-U32 word forms still are.
  defp hard_forbidden?(term), do: hard_forbidden?(term, false)
  defp hard_forbidden?(:f32ty, acc), do: acc
  defp hard_forbidden?({:var, "F32"}, acc), do: acc
  defp hard_forbidden?({:f32, _, args}, acc), do: hard_forbidden?(args, acc)
  defp hard_forbidden?(:i64, _), do: true
  defp hard_forbidden?(:addt, _), do: true
  defp hard_forbidden?({:ty, k}, _) when k in [:u64, :i64], do: true
  defp hard_forbidden?({:of, k}, _) when k in [:u64, :i64], do: true
  defp hard_forbidden?({:var, "U64"}, _), do: true
  defp hard_forbidden?({:var, "I64"}, _), do: true
  defp hard_forbidden?({:toi64, _}, _), do: true
  defp hard_forbidden?({:tensor, _, _}, _), do: true
  defp hard_forbidden?({:addt, _, _}, _), do: true
  defp hard_forbidden?({:packi, _, _}, _), do: true

  defp hard_forbidden?({:word, op, _}, _)
       when op in [:div, :rem, :cadd, :csub, :cmul, :ton, :link, :law],
       do: true

  defp hard_forbidden?(t, acc) when is_tuple(t) do
    Enum.any?(Tuple.to_list(t), &hard_forbidden?/1) or acc
  end

  defp hard_forbidden?(t, acc) when is_list(t), do: Enum.any?(t, &hard_forbidden?/1) or acc
  defp hard_forbidden?(_, acc), do: acc

  defp f32_mention?(term), do: f32_mention?(term, false)
  defp f32_mention?(:f32ty, _), do: true
  defp f32_mention?({:var, "F32"}, _), do: true
  defp f32_mention?({:f32, _, _}, _), do: true

  defp f32_mention?(t, acc) when is_tuple(t) do
    Enum.any?(Tuple.to_list(t), &f32_mention?/1) or acc
  end

  defp f32_mention?(t, acc) when is_list(t), do: Enum.any?(t, &f32_mention?/1) or acc
  defp f32_mention?(_, acc), do: acc

  defp op_name(:div), do: "divi"
  defp op_name(:rem), do: "remi"
  defp op_name(:cadd), do: "addc"
  defp op_name(:csub), do: "subc"
  defp op_name(:cmul), do: "mulc"
  defp op_name(:ton), do: "toNat"
  defp op_name(:link), do: "wlink"
  defp op_name(:law), do: "wlaw"

  @wgsl_kw ~w(
    array atomic bool f32 i32 mat2x2 mat2x3 mat2x4 mat3x2 mat3x3 mat3x4
    mat4x2 mat4x3 mat4x4 ptr sampler texture_1d u32 vec2 vec3 vec4 fn
    struct if else loop switch case default return var let const override
    fallthrough continuing break discard enable diagnostic requires
    alias while for true false as
  )

  # WGSL forbids a lone `_` and any identifier starting with `__`.
  defp wgsl_ident(name, fallback) do
    ok =
      is_binary(name) and
        name =~ ~r/\A[A-Za-z_][A-Za-z0-9_]*\z/ and
        name != "_" and
        not String.starts_with?(name, "__") and
        name not in @wgsl_kw

    if ok, do: name, else: fallback
  end

  # A buffer name is a WGSL identifier. `as` is reserved, so the binding
  # becomes buf_as. A plain name such as xs stays xs.
  defp wgsl_buf_raw(name) do
    case wgsl_ident(name, "") do
      "" ->
        "buf_" <> String.replace(name, ~r/[^A-Za-z0-9_]/, "_")

      kept ->
        kept
    end
  end

  # Names the element and fold shaders declare beside the storage
  # bindings. A binding must not reuse one of these, or another binding.
  @shader_names ~w(
    Params params out main muro_groups
    muro_shr_8 muro_shr_32 muro_shl_8 muro_shl_32
    group lid muro_g muro_ix muro_acc muro_j
  )

  # WGSL reserved words and predeclared names (naga 31.0.1). A fold let,
  # a storage binding, or a reduce parameter that uses one is freshened.
  # A keyword in @wgsl_kw still falls back through wgsl_ident first.
  # Scalar fields are struct members and are not in this set.
  @wgsl_avoid ~w(
    alias break case const const_assert continue continuing default diagnostic discard
    else enable false fn for if let loop override requires return struct switch true
    var while NULL Self abstract active alignas alignof as asm asm_fragment async
    attribute auto await become cast catch class co_await co_return co_yield coherent
    column_major common compile compile_fragment concept const_cast consteval constexpr
    constinit crate debugger decltype delete demote demote_to_helper do dynamic_cast
    enum explicit export extends extern external fallthrough filter final finally
    friend from fxgroup get goto groupshared highp impl implements import inline
    instanceof interface layout lowp macro macro_rules match mediump meta mod module
    move mut mutable namespace new nil noexcept noinline nointerpolation non_coherent
    noncoherent noperspective null nullptr of operator package packoffset partition
    pass patch pixelfragment precise precision premerge priv protected pub public
    readonly ref regardless register reinterpret_cast require resource restrict self
    set shared sizeof smooth snorm static static_assert static_cast std subroutine
    super target template this thread_local throw trait try type typedef typeid
    typename typeof union unless unorm unsafe unsized use using varying virtual
    volatile wgsl where with writeonly yield bool i32 u32 f32 f16 array atomic vec2
    vec3 vec4 mat2x2 mat2x3 mat2x4 mat3x2 mat3x3 mat3x4 mat4x2 mat4x3 mat4x4 ptr
    sampler sampler_comparison texture_1d texture_2d texture_2d_array texture_3d
    texture_cube texture_cube_array texture_multisampled_2d
    texture_depth_multisampled_2d texture_external texture_storage_1d
    texture_storage_2d texture_storage_2d_array texture_storage_3d texture_depth_2d
    texture_depth_2d_array texture_depth_cube texture_depth_cube_array read write
    read_write function private workgroup uniform storage rgba8unorm rgba8snorm
    rgba8uint rgba8sint rgba16unorm rgba16snorm rgba16uint rgba16sint rgba16float
    rg8unorm rg8snorm rg8uint rg8sint rg16unorm rg16snorm rg16uint rg16sint rg16float
    r32uint r32sint r32float rg32uint rg32sint rg32float rgba32uint rgba32sint
    rgba32float bgra8unorm r8unorm r8snorm r8uint r8sint r16unorm r16snorm r16uint
    r16sint r16float rgb10a2unorm rgb10a2uint rg11b10ufloat bitcast all any select
    arrayLength abs acos acosh asin asinh atan atanh atan2 ceil clamp cos cosh
    countLeadingZeros countOneBits countTrailingZeros cross degrees determinant
    distance dot dot4U8Packed dot4I8Packed exp exp2 extractBits faceForward
    firstLeadingBit firstTrailingBit floor fma fract frexp insertBits inverseSqrt ldexp
    length log log2 max min mix modf normalize pow quantizeToF16 radians reflect
    refract reverseBits round saturate sign sin sinh smoothstep sqrt step tan tanh
    transpose trunc dpdx dpdxCoarse dpdxFine dpdy dpdyCoarse dpdyFine fwidth
    fwidthCoarse fwidthFine textureDimensions textureGather textureGatherCompare
    textureLoad textureNumLayers textureNumLevels textureNumSamples textureSample
    textureSampleBias textureSampleCompare textureSampleCompareLevel textureSampleGrad
    textureSampleLevel textureSampleBaseClampToEdge textureStore atomicLoad atomicStore
    atomicAdd atomicSub atomicMax atomicMin atomicAnd atomicOr atomicXor atomicExchange
    atomicCompareExchangeWeak pack4x8snorm pack4x8unorm pack4xI8 pack4xU8 pack4xI8Clamp
    pack4xU8Clamp pack2x16snorm pack2x16unorm pack2x16float unpack4x8snorm
    unpack4x8unorm unpack4xI8 unpack4xU8 unpack2x16snorm unpack2x16unorm
    unpack2x16float storageBarrier textureBarrier workgroupBarrier workgroupUniformLoad
    subgroupAdd subgroupExclusiveAdd subgroupInclusiveAdd subgroupAll subgroupAnd
    subgroupAny subgroupBallot subgroupBroadcast subgroupBroadcastFirst subgroupElect
    subgroupMax subgroupMin subgroupMul subgroupExclusiveMul subgroupInclusiveMul
    subgroupOr subgroupShuffle subgroupShuffleDown subgroupShuffleUp subgroupShuffleXor
    subgroupXor quadBroadcast quadSwapDiagonal quadSwapX quadSwapY debugPrintf i64 u64
    f64 push_constant r64uint
  )

  defp decl_taken do
    MapSet.union(MapSet.new(@shader_names), MapSet.new(@wgsl_avoid))
  end

  # A predeclared name would hide a call or a type the shader writes,
  # such as `min`, `array`, `storage`, or `read`.
  defp buffer_renames(names) do
    {pairs, _} =
      Enum.map_reduce(names, decl_taken(), fn name, taken ->
        fresh = fresh_fold(wgsl_buf_raw(name), 0, taken)
        {{name, fresh}, MapSet.put(taken, fresh)}
      end)

    Map.new(pairs)
  end

  # The two parameters of `fn op` are locals of that function. A name
  # the body calls, or a name the other parameter already took, is freshened.
  defp take_op_names(px, py) do
    taken = decl_taken()
    xn = fresh_fold(wgsl_ident(px, "a"), 0, taken)
    yn = fresh_fold(wgsl_ident(py, "b"), 0, MapSet.put(taken, xn))
    {xn, yn}
  end

  # This is only the spelling of the WGSL binding that parameter is uploaded to.
  # The host function keeps source parameter names except when freshened.
  defp buf_name(name, env) do
    case Map.get(env, :bufs) do
      %{^name => fresh} -> fresh
      _ -> wgsl_buf_raw(name)
    end
  end
end
