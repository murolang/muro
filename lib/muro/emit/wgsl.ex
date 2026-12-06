defmodule Muro.Emit.Wgsl do
  @moduledoc """
  WGSL compute kernels for the U32 fragment of `std:gpu`.

  A run whose body is `gmap`, `gzip`, `ggen`, `ggather`, `greduce`, or
  `gscan` of a scalar `U32` or `U8` expression becomes one compute
  shader. The host crate (`Muro.Emit.WgslHost`) binds that shader to
  the `device` session. Anything outside the fragment is a comment that
  names the definition and the reason. It is not approximated.

  Workgroup size is 64. Reduce and scan are the tree schedules proved
  in `Muro.Gpu`: `op(left, right)`, right-padding with the monoid
  identity, Hillis-Steele inside a tile, then an exclusive prefix of
  the tile sums added on the left. The only comparison on element
  traffic is `gid.x >= n`. A U8 load is masked with 255, and so is
  every combine. A shift at or past the width yields the guarded
  value, which WGSL's masked shift does not.

  `emit_schedule_for_test/2` is the test entry for a non-commutative
  operator. It is not a language rule and not a kernel of any book.
  """

  alias Muro.Emit.Rust.Session
  alias Muro.Emit.WgslHost

  @wg 64
  @combinators ~w(gmap gzip ggen ggather greduce gscan gscan8)

  @doc """
  The shader text of every run, refused runs as comments, then the
  Rust session image. `{:ok, text}`.
  """
  def render(book, stem) when is_list(book) and is_binary(stem) do
    body = book |> kernels() |> Enum.map_join("\n", &image/1)
    {:ok, body <> "\n" <> Session.render(book, stem)}
  end

  @doc """
  Write `DIR/kernels/<name>.wgsl` and a wgpu crate at `DIR`.
  Refused runs are comments in `src/lib.rs`, not shader files.
  """
  def write(book, stem, dir) when is_list(book) and is_binary(stem) and is_binary(dir) do
    ks = kernels(book)
    kdir = Path.join(dir, "kernels")
    File.mkdir_p!(kdir)
    src = Path.join(dir, "src")
    File.mkdir_p!(src)

    paths =
      for %{status: :ok, name: name, wgsl: wgsl} = k <- ks do
        path = Path.join(kdir, name <> ".wgsl")
        File.write!(path, wgsl)

        case k.wgsl_add do
          nil ->
            [path]

          add ->
            extra = Path.join(kdir, name <> "_add.wgsl")
            File.write!(extra, add)
            [path, extra]
        end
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
    {tile, add} = scan_parts("schedule_test", op_fn, identity, :u32)

    %{
      reduce: reduce_shader("schedule_test", op_fn, identity, :u32),
      scan: tile <> "\n" <> add
    }
  end

  @doc false
  def kernels(book) when is_list(book) do
    defs = Map.new(Muro.Emit.run_defs(book), &{&1.name, &1})

    book
    |> Muro.Emit.run_defs()
    |> Enum.map(&classify(&1, defs))
  end

  defp image(%{status: :refused, name: name, reason: reason}) do
    "// refused #{one(name)}: #{one(reason)}"
  end

  defp image(%{status: :ok, name: name, wgsl: wgsl, wgsl_add: add}) do
    extra = if add, do: "\n" <> add, else: ""
    "// kernel #{one(name)}\n#{wgsl}#{extra}"
  end

  defp one(s), do: s |> to_string() |> String.replace(~r/\s+/, " ") |> String.trim()

  # ---------------------------------------------------------------------
  # One run.
  # ---------------------------------------------------------------------

  defp classify(defn, defs) do
    name = defn.name

    cond do
      reason = forbidden(defn.type) || forbidden(defn.body) ->
        refused(name, reason)

      true ->
        case build(defn, defs) do
          {:ok, kernel} -> kernel
          {:error, reason} -> refused(name, reason)
        end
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
         shifts = %{shr: uses_op?(spec, :shr), shl: uses_op?(spec, :shl)},
         {:ok, wgsl, wgsl_add} <- shader(name, spec, host, shifts, defs) do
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

  defp spec("ggen", [a, _n, f], _defs) do
    with {:ok, ak} <- as_kind(a),
         {:ok, pname, body} <- one_lam(f) do
      {:ok,
       %{
         form: :element,
         out: :vec,
         elem: ak,
         inputs: [],
         index: pname,
         fun: {:gen, pname, body},
         monoid: nil
       }}
    else
      {:error, _} = err -> err
      :error -> {:error, "non-scalar body is outside the U32 fragment"}
    end
  end

  defp spec("ggather", [_n, _m, xs, p], defs) do
    with {:ok, x} <- var_name(xs),
         {:ok, pname, body} <- one_lam(p),
         {:ok, ix} <- fin_expr(body, pname, defs, []) do
      {:ok,
       %{
         form: :element,
         out: :vec,
         elem: :u32,
         inputs: [{x, :u32}],
         index: ix,
         fun: :gather,
         monoid: nil
       }}
    else
      {:error, _} = err -> err
      :error -> {:error, "non-scalar body is outside the U32 fragment"}
    end
  end

  defp spec("greduce", [a, _n, monoid, xs], defs) do
    with {:ok, ak} <- as_kind(a),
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

  defp spec(scan, [_n, monoid, xs], defs) when scan in ["gscan", "gscan8"] do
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

  defp spec(_, _, _), do: {:error, "not a combinator kernel"}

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
    live = Enum.reject(params, fn {qty, _, _} -> qty == :erased end)
    lengths = length_vars(live)

    {scalars, inputs, nats} =
      Enum.reduce(live, {[], [], []}, fn {_, ty, name}, {sc, inp, nat} ->
        cond do
          match?({:ok, _}, as_kind(ty)) ->
            {:ok, k} = as_kind(ty)
            {sc ++ [{name, k}], inp, nat}

          vec_elem(ty) ->
            {:ok, k} = as_kind(vec_elem(ty))
            {sc, inp ++ [{name, k}], nat}

          ty == :nat and name in lengths ->
            {sc, inp, nat}

          ty == :nat ->
            {sc, inp, nat ++ [name]}

          true ->
            {sc, inp, nat}
        end
      end)

    spec_inputs = Enum.map(spec.inputs, &elem(&1, 0))

    cond do
      Enum.any?(live, fn {_, ty, _} -> not host_ty?(ty, lengths) end) ->
        {:error, "non-scalar body is outside the U32 fragment"}

      Enum.sort(spec_inputs) != Enum.sort(Enum.map(inputs, &elem(&1, 0))) ->
        {:error, "not a combinator kernel"}

      true ->
        dispatch = dispatch_of(spec, nats, inputs)

        if dispatch == :missing do
          {:error, "not a combinator kernel"}
        else
          {:ok,
           %{
             form: spec.form,
             out: spec.out,
             elem: spec.elem,
             scalars: scalars,
             inputs: inputs,
             extra_nats: nats,
             sig: sig_of(live, lengths),
             identity: identity_of(spec),
             dispatch: dispatch
           }}
        end
    end
  end

  defp sig_of(live, lengths) do
    Enum.flat_map(live, fn {_, ty, name} ->
      cond do
        match?({:ok, _}, as_kind(ty)) -> [{:word, name}]
        vec_elem(ty) -> [{:vec, name}]
        ty == :nat and name in lengths -> []
        ty == :nat -> [{:nat, name}]
        true -> []
      end
    end)
  end

  defp host_ty?(ty, _lengths) do
    word? = match?({:ok, _}, as_kind(ty))

    vec? =
      case vec_elem(ty) do
        nil -> false
        elem -> match?({:ok, _}, as_kind(elem))
      end

    word? or vec? or ty == :nat
  end

  defp length_vars(params) do
    Enum.flat_map(params, fn {_, ty, _} ->
      case vec_len(ty) do
        {:var, n} -> [n]
        _ -> []
      end
    end)
  end

  defp dispatch_of(%{fun: :gather}, [n | _], _), do: {:nat, n}
  defp dispatch_of(%{fun: :gather}, [], [{name, _} | _]), do: {:input, name}
  defp dispatch_of(%{form: :element, inputs: []}, [n | _], _), do: {:nat, n}
  defp dispatch_of(_spec, _nats, [{name, _} | _]), do: {:input, name}
  defp dispatch_of(_, [n | _], _), do: {:nat, n}
  defp dispatch_of(_, _, _), do: :missing

  defp identity_of(%{monoid: {_op, n}}), do: n
  defp identity_of(_), do: nil

  defp vec_elem({:app, {:app, {:var, "Vec"}, elem}, _}), do: elem
  defp vec_elem(_), do: nil

  defp vec_len({:app, {:app, {:var, "Vec"}, _}, len}), do: len
  defp vec_len(_), do: nil

  # ---------------------------------------------------------------------
  # Shaders.
  # ---------------------------------------------------------------------

  defp shader(name, spec, host, shifts, defs) do
    case spec.form do
      :element ->
        case element_shader(name, spec, host, shifts, defs) do
          {:ok, src} -> {:ok, src, nil}
          {:error, _} = err -> err
        end

      :reduce ->
        case op_src(spec, host, defs) do
          {:ok, src} -> {:ok, reduce_shader(name, src, ident_src(spec), spec.elem), nil}
          {:error, _} = err -> err
        end

      :scan ->
        case op_src(spec, host, defs) do
          {:ok, src} ->
            {tile, add} = scan_parts(name, src, ident_src(spec), spec.elem)
            {:ok, tile, add}

          {:error, _} = err ->
            err
        end
    end
  end

  defp op_src(%{monoid: {lam, _ident}, elem: elem}, host, defs) do
    with {:ok, px, py, body} <- two_lam(lam) do
      env =
        host
        |> scalar_env(defs)
        |> Map.put(px, {:word, wgsl_ident(px, "a"), elem})
        |> Map.put(py, {:word, wgsl_ident(py, "b"), elem})

      case compile(body, env) do
        {:ok, expr, ^elem} ->
          px = wgsl_ident(px, "a")
          py = wgsl_ident(py, "b")

          {:ok,
           """
           fn op(#{px}: u32, #{py}: u32) -> u32 {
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
    env = scalar_env(host, defs)

    with {:ok, expr, binds} <- element_expr(spec, env) do
      fields = param_fields(host, nil)
      input_bs = input_bindings(spec, 1)
      out_at = 1 + length(spec.inputs)

      {:ok,
       """
       // #{name}: element kernel. Workgroup 64. Guard: gid.x >= n.
       #{shift_helpers(shifts)}
       #{params_struct(fields)}
       @group(0) @binding(0) var<uniform> params: Params;
       #{input_decls(input_bs)}
       @group(0) @binding(#{out_at}) var<storage, read_write> out: array<u32>;

       @compute @workgroup_size(#{@wg})
       fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
           if (gid.x >= params.n) { return; }
       #{binds}
           out[gid.x] = #{expr};
       }
       """}
    end
  end

  defp element_expr(%{fun: {:map, pname, body}, inputs: [{x, k}]}, env) do
    src = load_u8("#{x}[gid.x]", k)
    env = Map.put(env, pname, {:word, src, k})

    case compile(body, env) do
      {:ok, expr, rk} when rk in [:u8, :u32] -> {:ok, mask(expr, rk), ""}
      {:ok, _, _} -> {:error, "non-scalar body is outside the U32 fragment"}
      {:error, _} = err -> err
    end
  end

  defp element_expr(%{fun: {:zip, px, py, body}, inputs: [{x, kx}, {y, ky}]}, env) do
    env =
      env
      |> Map.put(px, {:word, load_u8("#{x}[gid.x]", kx), kx})
      |> Map.put(py, {:word, load_u8("#{y}[gid.x]", ky), ky})

    case compile(body, env) do
      {:ok, expr, rk} when rk in [:u8, :u32] -> {:ok, mask(expr, rk), ""}
      {:ok, _, _} -> {:error, "non-scalar body is outside the U32 fragment"}
      {:error, _} = err -> err
    end
  end

  defp element_expr(%{fun: {:gen, pname, body}, elem: _k}, env) do
    env = Map.put(env, pname, :index)

    case compile(body, env) do
      {:ok, expr, rk} when rk in [:u8, :u32] -> {:ok, mask(expr, rk), ""}
      {:ok, _, _} -> {:error, "non-scalar body is outside the U32 fragment"}
      {:error, _} = err -> err
    end
  end

  defp element_expr(%{fun: :gather, index: ix, inputs: [{x, _}]}, _env) do
    {:ok, "#{x}[#{ix}]", ""}
  end

  defp element_expr(_, _), do: {:error, "non-scalar body is outside the U32 fragment"}

  defp reduce_shader(name, op_fn, ident, elem) do
    load = load_u8("xs[gid.x]", elem)

    """
    // #{name}: tree reduction. Workgroup 64.
    // Pad with the identity. Thread lid writes op(smem[lid], smem[lid + offset]).
    // Offsets are 1, 2, 4, ... and double by multiplication, not by a shift.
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
        @builtin(global_invocation_id) gid: vec3<u32>,
        @builtin(local_invocation_id) lid: vec3<u32>,
        @builtin(workgroup_id) group: vec3<u32>,
    ) {
        var mine: u32 = params.identity;
        if (gid.x < params.n) {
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
            partials[group.x] = smem[0];
        }
    }
    """
    |> put_identity(ident)
  end

  defp scan_parts(name, op_fn, ident, elem) do
    {scan_tile(name, op_fn, ident, elem), scan_add(name, op_fn, ident)}
  end

  defp scan_tile(name, op_fn, ident, elem) do
    load = load_u8("xs[gid.x]", elem)

    """
    // #{name}: Hillis-Steele scan. Workgroup 64.
    // Each step writes op(earlier, here): the value offset lanes to the left,
    // then the lane's own value. Right padding is the identity.
    // Tile sums are lane 63. The add-back is op(prefix, element).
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
        @builtin(global_invocation_id) gid: vec3<u32>,
        @builtin(local_invocation_id) lid: vec3<u32>,
        @builtin(workgroup_id) group: vec3<u32>,
    ) {
        var mine: u32 = params.identity;
        if (gid.x < params.n) {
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
        if (gid.x < params.n) {
            out[gid.x] = a[lid.x];
        }
        if (lid.x == 0u) {
            sums[group.x] = a[#{@wg - 1}];
        }
    }
    """
    |> put_identity(ident)
  end

  defp scan_add(name, op_fn, ident) do
    """
    // #{name}: add the exclusive tile prefix on the left. op(prefix, element).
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
    fn scan_add(@builtin(global_invocation_id) gid: vec3<u32>) {
        if (gid.x >= params_add.n) { return; }
        let tile: u32 = gid.x / #{@wg}u;
        var pref: u32 = params_add.identity;
        if (tile != 0u) {
            pref = prefixes[tile - 1u];
        }
        vals[gid.x] = op(pref, vals[gid.x]);
    }
    """
    |> put_identity(ident)
  end

  # The schedule test passes an identity token. Book kernels bake the
  # number into the host uniform, and the shader reads `params.identity`.
  # `put_identity` is a no-op for book shaders: the uniform carries it.
  # For the test entry the operator source already closes over nothing,
  # and the identity stays a uniform too. The argument is accepted so
  # the two call sites share a shape.
  defp put_identity(src, _ident), do: src

  defp params_struct(fields) do
    rows = Enum.map_join(fields, "\n", fn {n, _} -> "    #{n}: u32," end)
    "struct Params {\n#{rows}\n};"
  end

  defp param_fields(host, identity?) do
    base = [{"n", :n}]
    base = if identity?, do: base ++ [{"identity", :identity}], else: base

    scalars =
      Enum.map(host.scalars, fn {name, _} -> {"s_#{wgsl_ident(name, "s")}", {:scalar, name}} end)

    pad(base ++ scalars)
  end

  defp pad(fields) do
    extra = rem(4 - rem(length(fields), 4), 4)
    fields ++ Enum.map(0..(extra - 1)//1, fn i -> {"_pad#{i}", :pad} end)
  end

  defp input_bindings(spec, start) do
    spec.inputs
    |> Enum.with_index(start)
    |> Enum.map(fn {{name, _k}, i} -> {i, name} end)
  end

  defp input_decls(bs) do
    Enum.map_join(bs, "\n", fn {i, name} ->
      "@group(0) @binding(#{i}) var<storage, read> #{name}: array<u32>;"
    end)
  end

  defp scalar_env(host, defs) do
    host.scalars
    |> Map.new(fn {name, k} ->
      {name, {:word, "params.s_#{wgsl_ident(name, "s")}", k}}
    end)
    |> Map.put(:defs, defs)
    |> Map.put(:stack, [])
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

  defp load_u8(src, :u8), do: "(#{src} & 255u)"
  defp load_u8(src, _), do: src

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
          :index -> {:ok, "gid.x", :u32}
          _ -> {:error, "non-scalar body is outside the U32 fragment"}
        end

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

      {:let, n, _q, _ty, val, body} ->
        with {:ok, ve, vk} <- compile(val, env) do
          compile(body, Map.put(env, n, {:word, ve, vk}))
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
        case beta(defs[name].body, args) do
          {:ok, body} -> compile(body, Map.put(env, :stack, [name | stack]))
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
      {:ok, v} -> {:ok, "#{v}u"}
      :error -> {:error, "non-scalar body is outside the U32 fragment"}
    end
  end

  defp bin(:add), do: "+"
  defp bin(:sub), do: "-"
  defp bin(:mul), do: "*"
  defp bin(:and), do: "&"
  defp bin(:or), do: "|"
  defp bin(:xor), do: "^"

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
        {:ok, "gid.x"}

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
          case beta(defs[name].body, args) do
            {:ok, body} -> fin_expr(body, index, defs, [name | seen])
            :error -> :error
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
            case beta(defs[name].body, args) do
              {:ok, body2} -> root_form(body2, defs, [name | stack])
              :error -> {:error, "not a combinator kernel"}
            end
        end

      nil ->
        {:error, "not a combinator kernel"}
    end
  end

  defp beta(body, []), do: {:ok, body}

  defp beta({:lam, _, _, name, body}, [arg | rest]) do
    beta(subst(body, name, arg), rest)
  end

  defp beta(_, _), do: :error

  defp subst({:var, name}, name, arg), do: arg
  defp subst({:var, name}, _name, _arg), do: {:var, name}
  defp subst({:lam, q, ty, name, body}, name, _arg), do: {:lam, q, ty, name, body}

  defp subst({:lam, q, ty, name, body}, bound, arg),
    do: {:lam, q, ty, name, subst(body, bound, arg)}

  defp subst(t, name, arg) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&subst(&1, name, arg)) |> List.to_tuple()
  end

  defp subst(t, name, arg) when is_list(t), do: Enum.map(t, &subst(&1, name, arg))
  defp subst(t, _, _), do: t

  defp lams(term, acc \\ [])
  defp lams({:lam, q, ty, name, body}, acc), do: lams(body, [{q, ty, name} | acc])
  defp lams(body, acc), do: {Enum.reverse(acc), body}

  defp one_lam({:lam, _, _, name, body}), do: {:ok, name, body}
  defp one_lam(_), do: :error

  defp two_lam({:lam, _, _, x, {:lam, _, _, y, body}}), do: {:ok, x, y, body}
  defp two_lam(_), do: :error

  defp spine(term, acc \\ [])
  defp spine({:app, f, a}, acc), do: spine(f, [a | acc])
  defp spine({:var, name}, acc), do: {name, acc}
  defp spine(_, _), do: nil

  defp var_name({:var, name}), do: {:ok, name}
  defp var_name(_), do: :error

  defp as_kind({:word, {:ty, :u32}, []}), do: {:ok, :u32}
  defp as_kind({:word, {:ty, :u8}, []}), do: {:ok, :u8}
  defp as_kind({:word, {:ty, :u64}, []}), do: {:error, "U64 is outside the U32 fragment"}
  defp as_kind({:word, {:ty, :i64}, []}), do: {:error, "I64 is outside the U32 fragment"}
  defp as_kind(:i64), do: {:error, "I64 is outside the U32 fragment"}
  defp as_kind(:f32ty), do: {:error, "F32 is outside the U32 fragment"}
  defp as_kind({:var, "U32"}), do: {:ok, :u32}
  defp as_kind({:var, "U8"}), do: {:ok, :u8}
  defp as_kind({:var, "U64"}), do: {:error, "U64 is outside the U32 fragment"}
  defp as_kind({:var, "I64"}), do: {:error, "I64 is outside the U32 fragment"}
  defp as_kind({:var, "F32"}), do: {:error, "F32 is outside the U32 fragment"}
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

  defp uses_op?(spec, op), do: uses_op_term?(spec_term(spec), op)

  defp spec_term(%{fun: {:map, _, body}}), do: body
  defp spec_term(%{fun: {:zip, _, _, body}}), do: body
  defp spec_term(%{fun: {:gen, _, body}}), do: body
  defp spec_term(%{monoid: {lam, _}}), do: lam
  defp spec_term(_), do: nil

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
    alias while for true false
  )

  defp wgsl_ident(name, fallback) do
    ok = name =~ ~r/^[A-Za-z_][A-Za-z0-9_]*$/ and name not in @wgsl_kw
    if ok, do: name, else: fallback
  end
end
