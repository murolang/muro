defmodule Muro.Emit.Rust do
  @moduledoc """
  Emit a closed run book to Rust. Specs and evidence are omitted.
  Run bodies are the image from `Muro.IR`. A session in the book is
  also a typed step, written by `Muro.Emit.Rust.Session` into
  `pub mod muro__sessions`. Each resting position of an end is its own
  type. A step consumes the state and returns the next one. A session
  the state machine cannot represent is omitted, and the runs of the
  book are emitted either way. A choreography in the book is also one
  typed machine for each role, written by `Muro.Emit.Rust.Choreo` into
  `pub mod muro__choreographies`. A role follows the whole choreography
  with every peer. A message is a `send` of its sender and a `recv` of
  its receiver, and a choice is a `choose` of its chooser and a `branch`
  of every other role. The states have the invariants of the session
  states.

  The text is what `rustc` translates. A refusal is the elaboration's,
  and the line names the run: `c:lambda: run <name>`, and the same
  shape for `c:machine`, `c:stream`, `c:erased`, and `c:unsupported`.
  A detail after the name is the construct that has no lowering.
  A string is `muro__str`, a `str` that is
  `'static` or shared through `Arc<str>`. A byte view is `muro__slice`, a
  `'static` or `Arc<[u8]>` buffer with an offset and a length. Neither
  holds a raw pointer, and the runtime has no `unsafe`. A data type
  whose constructors are all nullary is a plain `Copy` enum. It is not
  wrapped in `Arc`. An `unboxed data` value with fields is also the
  enum, still not wrapped in `Arc`, and it is `Copy` unless a field
  holds a `muro__slice`. An `Opt` of that value is `Option` of the
  enum. A pair or a stream may hold it. `Nat` is `muro__Nat`, a `u64`.
  `suc` and a library `plus` panic with `muro Nat overflow` when the
  value is already 2^64−1. A numeral that does not fit is refused.
  Boxed data, a pair, a stream, and an erased value are held in `Arc`,
  and they are `Send` and `Sync`. A recursive boxed data type whose
  SCC is never cloned or shared in the book is instead held in
  `Option<Box<...>>` (with a unique fieldless constructor collapsed to
  `None` and zero heap allocation), keeping `Send`, `Sync`, and
  iterative `Drop`, `Clone`, `PartialEq`, and `Debug`. When a match on
  such an unshared recursive value consumes a boxed node and an arm
  rebuilds a node of the same type, the emitter reuses the `Box`
  allocation in place. A `Nat` stored in a pair is the
  integer inside that `Arc`. Session states are also `Send` and `Sync`.

  A binder the run reads at most once on every path is moved, so a
  unique `Arc` stays unique. `muro__bytes_cat` then grows its
  accumulator in place when that buffer is uniquely held at offset 0;
  otherwise it copies. A `Copy` value is read as itself. Any other
  read clones.

  A length, an index, an equality, and a narrowing under one of them
  read a borrowed `&[u8]` or `&str`: a binder is read in place and a
  literal is a byte string, so none of them takes a share of a buffer.
  A `sliceFold` step borrows its `Slice` captures and the rest of the
  input. A run that only reads a `Slice` or `String` parameter keeps
  its by-value signature and lends the parameter to a private
  `muro__ref_` function that takes it by reference; calls within the
  book call that function.

  `render/3` takes `runtime: path` for a shared runtime module, a Rust
  path such as `crate::muro_rt` or `other_crate::muro_rt`. The book is
  `use path::*;` in place of its own copy of the runtime, so
  `muro__slice` and the other runtime types are one type across those
  books and a value passes from one book to another without a copy.
  The types and helpers in `runtime_source/0` are `pub`, so a path in
  another crate is visible. Absent, the file is self-contained.

  Identifiers come from `Muro.Emit.Name`. A source name is spelled there.
  A helper, a step, a constructor argument, and a temporary are generated
  there. The two spellings share no identifier. A binder is claimed there
  against every name visible in its scope, including type names.
  """

  alias Muro.{Ast, Emit, IR}
  alias Muro.Emit.Name

  @rust_keywords ~w(
    as async await break const continue crate dyn else enum extern false
    fn for if impl in let loop match mod move mut pub ref return self Self
    static struct super trait true type unsafe use where while abstract
    become box do final macro override priv typeof unsized virtual yield try
    gen
  ) |> MapSet.new()

  # Primitive types. A `struct` of one of these names shadows the primitive
  # in the type namespace, which is where `muro__from_u64` reads `u64`.
  @primitives ~w(
    bool char str
    i8 i16 i32 i64 i128 isize
    u8 u16 u32 u64 u128 usize
    f16 f32 f64 f128
  ) |> MapSet.new()

  # Prelude names the runtime spells. Derives and `dyn Fn` are written
  # with a full path; reserving the name keeps a source struct off them.
  @prelude ~w(Clone Copy PartialEq Eq Fn) |> MapSet.new()

  @forbidden @rust_keywords |> MapSet.union(@primitives) |> MapSet.union(@prelude)

  @doc false
  def source_id(name) when is_binary(name), do: spell(name)

  @doc false
  def generated_samples do
    tags = ~w(
      Nat NatNode Unit Erased Pair Stream Atom
      zero suc erase reveal from_u64 to_u64
      pair pair_raw pair_eq pair_eq_raw pair_fmt
      erase_opaque erased_eq erased_id erased_same erased_debug erased_hidden erased_fmt
      try_reveal f
      field_seed field_step tag_zero tag_suc
      seed n p k s t c x e rc v box hole
    )

    Enum.map(tags, &Name.gen/1) ++ [Name.gen("step", 0), Name.gen("a", 0), Name.gen("node_List")]
  end

  @doc false
  def keyword?(name) when is_binary(name), do: MapSet.member?(@rust_keywords, name)

  # `r#crate`, `r#self`, `r#super`, and `r#Self` are not identifiers.
  @doc false
  def raw_forbidden?(name) when is_binary(name), do: name in ~w(crate self super Self)

  @doc false
  def word_lit(k, n) when k in [:u8, :u32, :u64, :i64] and is_integer(n), do: r_lit(k, n)

  @doc false
  def unboxed?(book, name) when is_list(book), do: unboxed_name?(book, name)

  # True when `muro__pair` can name `lay`: the Rust type implements
  # `PartialEq` and `Debug`. A pair does when both halves do. A raw pair
  # still implements `PartialEq`, through the comparison stored on each
  # erased component. A recursive data type is comparable when its fields
  # are, counting the type itself as already decided.
  @doc false
  def comparable?(book, lay) when is_list(book), do: comparable_lay?(book, lay, MapSet.new())

  # Names `render/2` would allocate for this book, before step symbols.
  # A test printer closes over this so a constructor spelling is the one
  # the image calls.
  @doc false
  def glossary(book) when is_list(book) do
    spell = &spell/1
    {types, taken} = type_names(book, MapSet.new(), spell)
    {ctor_fns, taken} = ctor_fn_names(book, taken, spell)
    variants = variant_names(book)
    atoms = atom_variants(book)
    {names, taken} = names_of(book, taken, spell)

    %{
      types: types,
      ctor_fns: ctor_fns,
      variants: variants,
      atoms: atoms,
      names: names,
      taken: taken
    }
  end

  defp spell(name), do: Name.spell(name, @forbidden)
  defp g(tag), do: Name.gen(tag)
  defp g(tag, n), do: Name.gen(tag, n)
  defp claim(base, used), do: Name.claim(base, used)

  @doc """
  Render `book` as one Rust source file for a stem such as `half_ok`.
  `opts` may hold the `Muro.IR.Share.funs/2` options `share:`, `inline:`,
  `inline_max:`, `grow_max:`, `cost:`, `spec:`, `dup_max:`, and
  `inline_small:`. `runtime: path` writes the book as `use path::*;`
  in place of its own copy of the runtime. Absent, the file is
  self-contained.
  """
  def render(book, stem, opts \\ []) when is_list(book) and is_binary(stem) and is_list(opts) do
    render_f32(book, stem, opts)
  end

  defp render_f32(book, stem, opts) do
    gfold2_plans = Muro.Emit.Gfold2.plans(book)

    case Muro.Emit.F32Refuse.prepare(book, :rust) do
      {:error, msg} ->
        {:error, msg}

      {:ok, book, notes} ->
        case render_book(book, stem, opts, gfold2_plans) do
          {:ok, src} -> {:ok, Muro.Emit.F32Refuse.banner(:rust, notes) <> src}
          other -> other
        end
    end
  end

  defp render_book(book, stem, opts, gfold2_plans)
       when is_list(book) and is_binary(stem) and is_list(opts) do
    book = Muro.Emit.Gfold2.filter_book(book, gfold2_plans)

    case IR.elaborate(book,
           refuse_f32: true,
           gfold2: gfold2_plans
         ) do
      {:ok, funs} ->
        with :ok <- check_ir(funs, book),
             :ok <- Emit.refuse_may_fail(book),
             {:ok, runtime} <- runtime_opt(opts) do
          shared =
            Muro.IR.Share.funs(funs, Keyword.put_new(Muro.IR.Share.opts(opts), :book, book))

          with :ok <- check_ir(shared, book) do
            compile(book, shared, stem, runtime)
          end
        end

      {:error, reason} ->
        {:error, reason}
    end
  end

  defp check_ir(funs, book) do
    if Muro.Emit.BufRefuse.offender(book) != nil or has_buf_ir?(funs, book) do
      case Muro.IR.Check.check(funs, book: book, closures: false) do
        :ok -> :ok
        {:error, [msg | _]} -> {:error, "c:ir: #{msg}"}
      end
    else
      :ok
    end
  end

  defp has_buf_ir?(funs, book) do
    ctx = %{book: book}

    Enum.any?(funs, fn fun ->
      Muro.IR.Check.contains_buf_lay?(fun.ret, ctx) or
        Enum.any?(fun.params, &Muro.IR.Check.contains_buf_lay?(Muro.IR.param_lay(&1), ctx)) or
        ir_mentions_buf?(fun.body)
    end)
  end

  defp ir_mentions_buf?({tag, _}) when tag in [:buf_len, :buf], do: true
  defp ir_mentions_buf?({:buf_get, _, _}), do: true
  defp ir_mentions_buf?({tag, _, _, _}) when tag in [:buf_set, :buf_swap], do: true
  defp ir_mentions_buf?({:with_buf, _, _, _, _, _, _}), do: true

  defp ir_mentions_buf?(t) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.any?(&ir_mentions_buf?/1)

  defp ir_mentions_buf?(t) when is_list(t), do: Enum.any?(t, &ir_mentions_buf?/1)
  defp ir_mentions_buf?(_), do: false

  @doc """
  Names, signatures, layouts, and clause heads of the Rust file
  `render/2` writes. Each head is the one `fun_open/2` places in front
  of that run's body. No source is written.
  """
  def outline(book, stem) when is_list(book) do
    gfold2_plans = Muro.Emit.Gfold2.plans(book)

    case Muro.Emit.F32Refuse.prepare(book, :rust) do
      {:error, msg} ->
        {:error, msg}

      {:ok, book, _notes} ->
        outline_kept(book, stem, gfold2_plans)
    end
  end

  defp outline_kept(book, _stem, gfold2_plans) do
    book = Muro.Emit.Gfold2.filter_book(book, gfold2_plans)

    case IR.elaborate(book,
           refuse_f32: true,
           gfold2: gfold2_plans
         ) do
      {:ok, funs} ->
        funs = Muro.Emit.NatPrim.refine_funs(funs, book)

        with :ok <- check_ir(funs, book),
             :ok <- Emit.refuse_may_fail(book),
             {:ok, st0, groups} <- image(book, funs) do
          user = Enum.map(groups, fn {fun, _} -> fun end)

          signatures =
            Enum.map(user, fn fun ->
              {head, _env, st, params} = fun_open(fun, st0)

              %{
                source: fun.name,
                name: emitted_name(fun, st),
                layout: fun.ret,
                param_layouts: Enum.map(fun.params, &Muro.IR.param_lay/1),
                params: Enum.map(params, fn {_src, rn, _lay} -> rn end),
                ret: rty(fun.ret, st),
                export: fun.export,
                head: head
              }
            end)

          {:ok,
           %{
             names:
               signatures |> Enum.flat_map(fn sig -> [sig.name | sig.params] end) |> Enum.uniq(),
             elixir: Emit.elixir_names(book),
             signatures: Enum.map(signatures, &Map.delete(&1, :head)),
             layouts:
               Enum.map(
                 signatures,
                 &%{name: &1.source, layout: &1.layout, params: &1.param_layouts}
               ) ++ data_layouts(book),
             clauses: Enum.map(signatures, & &1.head)
           }}
        end

      {:error, reason} ->
        {:error, reason}
    end
  end

  defp compile(book, funs, stem, runtime) do
    funs = Muro.Emit.NatPrim.refine_funs(funs, book)

    with {:ok, st0, _groups} <- image(book, funs) do
      compile_book(book, funs, st0, stem, runtime)
    end
  end

  defp runtime_opt(opts) do
    case Keyword.get(opts, :runtime) do
      nil -> {:ok, nil}
      path -> if runtime_path?(path), do: {:ok, path}, else: {:error, runtime_path_msg(path)}
    end
  end

  @doc """
  True when `path` can name the shared runtime module: a Rust path such
  as `crate::muro_rt`, whose segments are identifiers, `r#` identifiers,
  or path keywords.
  """
  def runtime_path?(path) do
    Muro.Emit.RustTest.module_path?(path) and
      List.last(String.split(path, "::")) not in ~w(crate self super Self)
  end

  @doc false
  def runtime_path_msg(path),
    do:
      "the Rust runtime module must be a Rust path such as crate::muro_rt, got: #{inspect(path)}"

  @doc """
  The Rust runtime as one module, for books rendered with
  `runtime: path`. Each such book is `use path::*;` in place of its own
  copy, so `muro__slice`, `muro__Nat`, `muro__Erased`, `muro__Pair`,
  `muro__Stream`, and `muro__str` are one type across those books and a
  value passes from one book to another without a copy. The types,
  helpers, and fields are `pub`, so a path such as `other_crate::muro_rt`
  is visible outside that crate. The module is the same for every book.
  It has no `unsafe`.
  """
  @allow_attr """
              #![allow(
                  dead_code,
                  unused_variables,
                  non_snake_case,
                  non_camel_case_types,
                  unused_parens
              )]
              """
              |> String.trim_trailing()

  def runtime_source do
    join([
      "// generated by muro — do not edit",
      @allow_attr,
      exported(runtime("pub ")),
      exported(bytes_helpers("pub ")),
      exported(string_helpers(true, "pub "))
    ])
  end

  # A top-level item a book called within its own file is called from
  # the book's module now, including from another crate.
  defp exported(text), do: Regex.replace(~r/^(fn|enum) /m, text, "pub \\1 ")
  # The file the runtime module is written to, beside the book: the last
  # segment of the path, as `crate::muro_rt` is `muro_rt.rs`.
  @doc false
  def runtime_file(path) do
    seg = path |> String.split("::") |> List.last() |> String.replace_prefix("r#", "")
    seg <> ".rs"
  end

  defp image(book, funs) do
    with {:ok, groups, step_map} <- Emit.partition_funs(funs, Emit.run_defs(book)) do
      user_funs = Enum.map(groups, fn {fun, _} -> fun end)
      steps = Enum.flat_map(groups, fn {_fun, ss} -> ss end)
      gloss = glossary(book)
      {step_names, taken} = name_steps(steps, gloss.taken)
      borrows = borrow_sets(user_funs)
      {ref_names, taken} = name_refs(user_funs, borrows, gloss.names, taken)
      file_scope = Name.open(taken)
      fold_steps = fold_only_steps(funs)
      step_ids = MapSet.new(steps)
      cyclic_sccs = all_cyclic_sccs(book)
      scc_map = scc_map_of(cyclic_sccs)
      owned_cyclic = owned_cyclic_types(book, funs, cyclic_sccs, borrows, fold_steps, step_ids)
      collapsed_nil = collapsed_nil_map(book, owned_cyclic)
      reused_types = find_reused_types(funs, book, owned_cyclic, collapsed_nil, step_ids)

      st0 = %{
        book: book,
        names: gloss.names,
        step_names: step_names,
        funs: Map.new(user_funs, &{&1.name, &1}),
        steps: step_map,
        step_ids: step_ids,
        fold_steps: fold_steps,
        borrows: borrows,
        ref_names: ref_names,
        types: gloss.types,
        ctor_fns: gloss.ctor_fns,
        variants: gloss.variants,
        atoms: gloss.atoms,
        file_scope: file_scope,
        cyclic_sccs: cyclic_sccs,
        scc_map: scc_map,
        owned_cyclic: owned_cyclic,
        collapsed_nil: collapsed_nil,
        reused_types: reused_types
      }

      {:ok, st0, groups}
    end
  end

  defp compile_book(book, funs, st0, stem, runtime) do
    atoms = st0.atoms

    with {:ok, fns} <- emit_funs(funs, st0) do
      parts = [
        "// generated by muro — do not edit",
        @allow_attr,
        runtime_items(runtime, book, funs),
        rustfmt_skip_top_items(f32_runtime(funs)),
        rustfmt_skip_top_items(atom_enum(atoms)),
        rustfmt_skip_top_items(data_items(st0)),
        rustfmt_skip_top_items(Enum.join(fns, "\n\n")),
        rustfmt_skip_top_items(Muro.Emit.Rust.Session.render(book, stem)),
        rustfmt_skip_top_items(Muro.Emit.Rust.Choreo.render(book, stem))
      ]

      {:ok, join(parts)}
    end
  end

  # Attach stable outer `#[rustfmt::skip]` to each dynamically generated
  # top-level item so `cargo fmt` / `rustfmt --check` (both 2021 and 2024
  # editions, which disagree on constructs such as short `if`/`else`) is
  # a no-op on generated `.rs` files without touching the public API or
  # inner `#![allow(...)]` / shared runtime formatting.
  defp rustfmt_skip_top_items(""), do: ""

  defp rustfmt_skip_top_items(src) when is_binary(src) do
    {lines, _depth, _in_item, _prev_blank} =
      src
      |> String.split("\n")
      |> Enum.reduce({[], 0, false, false}, fn line, {acc, depth, in_item?, prev_blank?} ->
        if depth > 0 do
          next_depth = max(depth + brace_delta(line), 0)
          {[line | acc], next_depth, next_depth > 0, false}
        else
          trimmed = String.trim_leading(line)

          cond do
            trimmed == "" ->
              if prev_blank? or acc == [] do
                {acc, 0, false, prev_blank?}
              else
                {["" | acc], 0, false, true}
              end

            String.starts_with?(trimmed, "//") and not String.starts_with?(trimmed, "///") ->
              {[line | acc], 0, false, false}

            true ->
              acc =
                if not in_item? and trimmed != "#[rustfmt::skip]" do
                  [line, "#[rustfmt::skip]" | acc]
                else
                  [line | acc]
                end

              next_depth = max(brace_delta(line), 0)

              next_in_item? =
                cond do
                  next_depth > 0 ->
                    true

                  String.starts_with?(trimmed, "#[") or String.starts_with?(trimmed, "///") ->
                    true

                  String.ends_with?(trimmed, ";") or String.ends_with?(trimmed, "}") ->
                    false

                  true ->
                    true
                end

              {acc, next_depth, next_in_item?, false}
          end
        end
      end)

    lines
    |> Enum.drop_while(&(&1 == ""))
    |> Enum.reverse()
    |> Enum.join("\n")
  end

  defp brace_delta(line), do: scan_braces(line, 0)

  defp scan_braces(<<>>, delta), do: delta
  defp scan_braces(<<"//", _::binary>>, delta), do: delta
  defp scan_braces(<<?", rest::binary>>, delta), do: scan_str(rest, delta)
  defp scan_braces(<<?', ?\\, _, ?', rest::binary>>, delta), do: scan_braces(rest, delta)
  defp scan_braces(<<?', _, ?', rest::binary>>, delta), do: scan_braces(rest, delta)
  defp scan_braces(<<?{, rest::binary>>, delta), do: scan_braces(rest, delta + 1)
  defp scan_braces(<<?}, rest::binary>>, delta), do: scan_braces(rest, delta - 1)
  defp scan_braces(<<_, rest::binary>>, delta), do: scan_braces(rest, delta)

  defp scan_str(<<>>, delta), do: delta
  defp scan_str(<<?\\, _, rest::binary>>, delta), do: scan_str(rest, delta)
  defp scan_str(<<?", rest::binary>>, delta), do: scan_braces(rest, delta)
  defp scan_str(<<_, rest::binary>>, delta), do: scan_str(rest, delta)

  defp emit_funs(funs, st0) do
    Enum.reduce_while(funs, {:ok, []}, fn fun, {:ok, acc} ->
      case emit_fun(fun, st0) do
        {:ok, text} -> {:cont, {:ok, acc ++ [text]}}
        {:error, msg} when is_binary(msg) -> {:halt, {:error, IR.attach_run(msg, fun.name)}}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp emit_fun(fun, st0) do
    case nat_op(fun, st0) do
      {:ok, op} -> emit_nat_fun(op, fun, st0)
      :error -> emit_fun_ir(fun, st0)
    end
  end

  # A stream step keeps its step signature. A library `Nat` run is the
  # host integer operation, with the run's own signature.
  defp nat_op(fun, st) do
    if MapSet.member?(st.step_ids, fun) or Map.get(fun, :fold) == true do
      :error
    else
      Muro.Emit.NatPrim.op_of(fun.name, st.book)
    end
  end

  defp emit_nat_fun(op, fun, st0) do
    {head, _env, _st, params} = fun_open(fun, st0)
    args = Enum.map(params, fn {_src, rn, _lay} -> rn end)
    {:ok, "#{head} {\n#{nat_prim_rust(op, args, st0)}\n}"}
  end

  defp nat_prim_rust(:pred, [x], _st), do: "    if #{x} == 0 { 0 } else { #{x} - 1 }"

  defp nat_prim_rust(:plus, [x, y], _st) do
    r = g("n")

    """
        match #{x}.checked_add(#{y}) {
            ::std::option::Option::Some(#{r}) => #{r},
            ::std::option::Option::None => panic!("muro Nat overflow"),
        }\
    """
  end

  defp nat_prim_rust(:max, [x, y], _st), do: "    if #{x} > #{y} { #{x} } else { #{y} }"
  defp nat_prim_rust(:min, [x, y], _st), do: "    if #{x} < #{y} { #{x} } else { #{y} }"
  defp nat_prim_rust(:minus, [x, y], _st), do: "    if #{x} > #{y} { #{x} - #{y} } else { 0 }"

  defp nat_prim_rust(:times, [x, y], _st) do
    r = g("n")

    """
        match #{x}.checked_mul(#{y}) {
            ::std::option::Option::Some(#{r}) => #{r},
            ::std::option::Option::None => panic!("muro Nat overflow"),
        }\
    """
  end

  defp nat_prim_rust(:quot, [x, y], _st),
    do: "    if #{y} == 0 { 0 } else { #{x} / #{y} }"

  defp nat_prim_rust(:rem, [x, y], _st),
    do: "    if #{y} == 0 { 0 } else { #{x} % #{y} }"

  defp nat_prim_rust(:compare, [x, y], st) do
    lt = Map.fetch!(st.ctor_fns, {"Ordering", "lt"})
    eq = Map.fetch!(st.ctor_fns, {"Ordering", "eq"})
    gt = Map.fetch!(st.ctor_fns, {"Ordering", "gt"})
    "    if #{x} < #{y} { #{lt}() } else if #{x} == #{y} { #{eq}() } else { #{gt}() }"
  end

  defp emit_fun_ir(fun, st0) do
    tco? =
      not MapSet.member?(st0.step_ids, fun) and Map.get(fun, :fold) != true and
        has_self_tail_call?(fun.body, fun.name, length(fun.params))

    case ref_fun(fun, st0) do
      nil ->
        param_modes = tco_param_modes(fun, List.duplicate(false, length(fun.params)), tco?)
        mut_flags = Enum.map(param_modes, &(&1 == :mut_val))
        {head, env, st, params} = fun_open(fun, st0, mut_params: mut_flags)

        tco =
          if tco? do
            %{
              name: fun.name,
              params: Enum.zip(params, param_modes),
              ret: fun.ret,
              lifetime: nil,
              cow_inits: []
            }
          else
            nil
          end

        emit_def(head, fun, env, st |> Map.put(:fun_params, params) |> Map.put(:tco, tco))

      {ref, borrowed} ->
        # The run's body reads its borrowed parameters through `ref`. The
        # run itself keeps its by-value signature and lends them to `ref`.
        param_modes = tco_param_modes(fun, borrowed, tco?)
        mut_flags = Enum.map(param_modes, &(&1 == :mut_val))
        lt = if Enum.any?(param_modes, &(&1 == :cow_ref)), do: "'#{g("a")}", else: nil

        {head, env, st, params} =
          fun_open(fun, st0,
            borrowed: borrowed,
            name: ref,
            vis: "",
            mut_params: mut_flags,
            lifetime: lt,
            cow_flags: Enum.map(param_modes, &(&1 == :cow_ref))
          )

        {whead, _env, _st, wparams} = fun_open(fun, st0)

        args =
          wparams
          |> Enum.zip(borrowed)
          |> Enum.map_join(", ", fn
            {{_src, rn, _lay}, true} -> "&#{rn}"
            {{_src, rn, _lay}, false} -> rn
          end)

        cow_inits =
          params
          |> Enum.zip(param_modes)
          |> Enum.flat_map(fn
            {{_src, rn, lay}, :cow_ref} ->
              [
                "let mut #{rn}: ::std::borrow::Cow<#{lt}, #{rty(lay, st)}> = ::std::borrow::Cow::Borrowed(#{rn});"
              ]

            _ ->
              []
          end)

        tco =
          if tco? do
            %{
              name: fun.name,
              params: Enum.zip(params, param_modes),
              ret: fun.ret,
              lifetime: lt,
              cow_inits: cow_inits
            }
          else
            nil
          end

        with {:ok, inner} <-
               emit_def(head, fun, env, st |> Map.put(:fun_params, params) |> Map.put(:tco, tco)) do
          {:ok, "#{whead} {\n    #{ref}(#{args})\n}\n\n#{inner}"}
        end
    end
  end

  defp tco_param_modes(fun, _borrowed, false),
    do: List.duplicate(:normal, length(fun.params))

  defp tco_param_modes(fun, borrowed, true) do
    arity = length(fun.params)

    fun.params
    |> Enum.zip(borrowed)
    |> Enum.with_index()
    |> Enum.map(fn {{{pname, _lay, _g}, by_ref}, idx} ->
      later = fun.params |> Enum.drop(idx + 1) |> Enum.map(&elem(&1, 0)) |> MapSet.new()
      used? = not MapSet.member?(later, pname) and rust_used?(fun.body, pname)

      cond do
        not by_ref and used? ->
          :mut_val

        not by_ref ->
          :unused_val

        not used? ->
          :unused_ref

        param_tco_invariant?(fun.body, fun.name, arity, idx, pname, later) ->
          :invariant_ref

        true ->
          :cow_ref
      end
    end)
  end

  defp param_tco_invariant?({:call, name, args}, name, arity, idx, pname, bound)
       when is_list(args) and length(args) == arity do
    Enum.at(args, idx) == {:var, pname} and not MapSet.member?(bound, pname)
  end

  defp param_tco_invariant?({:let, n, _, _, _, body}, name, arity, idx, pname, bound)
       when body != :abort do
    param_tco_invariant?(body, name, arity, idx, pname, MapSet.put(bound, n))
  end

  defp param_tco_invariant?({:letp, a, b, _, body}, name, arity, idx, pname, bound) do
    bound1 = bound |> MapSet.put(a) |> MapSet.put(b)
    param_tco_invariant?(body, name, arity, idx, pname, bound1)
  end

  defp param_tco_invariant?({:match, _, arms}, name, arity, idx, pname, bound)
       when is_list(arms) do
    Enum.all?(arms, fn {:arm, _, binders, body} ->
      bound1 = Enum.reduce(binders, bound, &MapSet.put(&2, &1))
      param_tco_invariant?(body, name, arity, idx, pname, bound1)
    end)
  end

  defp param_tco_invariant?(_, _, _, _, _, _), do: true

  defp emit_def(head, fun, env, st) do
    st = st |> Map.put(:uses, use_counts(fun.body)) |> Map.put(:f32_def, fun.name)
    tco = Map.get(st, :tco)

    with {:ok, {lines, expr, lay, _st}} <- emit_tm(fun.body, env, st) do
      body =
        if tco != nil do
          ret_line =
            if lay == :never,
              do: "#{expr};",
              else: "return #{coerce(expr, lay, fun.ret, st)};"

          inner = indent(Enum.join(lines ++ [ret_line], "\n"), 4)
          loop_block = "'muro__tco: loop {\n#{inner}\n}"
          pre = Map.get(tco, :cow_inits, [])
          indent(Enum.join(pre ++ [loop_block], "\n"), 4)
        else
          fn_body(lines, coerce(expr, lay, fun.ret, st))
        end

      {:ok, "#{head} {\n#{body}\n}"}
    end
  end

  defp has_self_tail_call?({:call, name, args}, name, arity) when is_list(args),
    do: length(args) == arity

  defp has_self_tail_call?({:let, _, _, _, _, body}, name, arity) when body != :abort,
    do: has_self_tail_call?(body, name, arity)

  defp has_self_tail_call?({:letp, _, _, _, body}, name, arity),
    do: has_self_tail_call?(body, name, arity)

  defp has_self_tail_call?({:match, _, arms}, name, arity) when is_list(arms),
    do: Enum.any?(arms, fn {:arm, _, _, body} -> has_self_tail_call?(body, name, arity) end)

  defp has_self_tail_call?(_, _, _), do: false

  defp tco_call?(name, args, %{tco: %{name: name, params: params}})
       when is_list(args) and length(args) == length(params),
       do: true

  defp tco_call?(_, _, _), do: false

  defp non_tail(st), do: Map.put(st, :tco, nil)
  defp restore_tco(st, tco), do: Map.put(st, :tco, tco)

  defp emit_tco_call(args, env, %{tco: %{params: params, lifetime: lt} = tco} = st) do
    st0 = non_tail(st)

    params
    |> Enum.zip(args)
    |> Enum.reduce_while({:ok, [], [], st0}, fn {{{_src, rn, to}, mode}, arg},
                                                {:ok, lines, assigns, st} ->
      case emit_tco_arg(arg, rn, to, mode, lt, env, st) do
        {:ok, {ls, as, st}} -> {:cont, {:ok, lines ++ ls, assigns ++ as, st}}
        {:error, _} = err -> {:halt, err}
      end
    end)
    |> case do
      {:ok, lines, assigns, st} ->
        {:ok, {lines ++ assigns, "continue 'muro__tco", :never, restore_tco(st, tco)}}

      err ->
        err
    end
  end

  defp emit_tco_arg(arg, rn, to, :mut_val, _lt, env, st) do
    with {:ok, {ls, ex, from, st}} <- emit_tm(arg, env, st) do
      coerced = coerce(ex, from, to, st)
      {tmp, st} = local(st, nil)
      {:ok, {ls ++ ["let #{tmp}: #{rty(to, st)} = #{coerced};"], ["#{rn} = #{tmp};"], st}}
    end
  end

  defp emit_tco_arg(arg, _rn, to, :unused_val, _lt, env, st) do
    with {:ok, {ls, ex, from, st}} <- emit_tm(arg, env, st) do
      coerced = coerce(ex, from, to, st)
      {:ok, {ls ++ ["let _ = #{coerced};"], [], st}}
    end
  end

  defp emit_tco_arg(_arg, _rn, _to, :invariant_ref, _lt, _env, st) do
    {:ok, {[], [], st}}
  end

  defp emit_tco_arg(arg, _rn, to, :unused_ref, _lt, env, st) do
    with {:ok, {ls, ex, st}} <- lend_arg(arg, to, true, env, st) do
      {:ok, {ls ++ ["let _ = #{ex};"], [], st}}
    end
  end

  defp emit_tco_arg(arg, rn, to, :cow_ref, lt, env, st) do
    cow_ty = "::std::borrow::Cow<#{lt}, #{rty(to, st)}>"

    case arg do
      {:var, aname} ->
        case lookup(env, aname) do
          {^rn, ^to} ->
            {:ok, {[], [], st}}

          {arn, ^to} ->
            cond do
              MapSet.member?(Map.get(st, :cows, MapSet.new()), arn) ->
                {tmp, st} = local(st, nil)
                {:ok, {["let #{tmp}: #{cow_ty} = #{arn}.clone();"], ["#{rn} = #{tmp};"], st}}

              MapSet.member?(Map.get(st, :refs, MapSet.new()), arn) ->
                {tmp, st} = local(st, nil)

                {:ok,
                 {["let #{tmp}: #{cow_ty} = ::std::borrow::Cow::Borrowed(#{arn});"],
                  ["#{rn} = #{tmp};"], st}}

              true ->
                emit_tco_cow_owned(arg, rn, to, cow_ty, env, st)
            end

          _ ->
            emit_tco_cow_owned(arg, rn, to, cow_ty, env, st)
        end

      _ ->
        emit_tco_cow_owned(arg, rn, to, cow_ty, env, st)
    end
  end

  defp emit_tco_cow_owned(arg, rn, to, cow_ty, env, st) do
    with {:ok, {ls, ex, from, st}} <- emit_tm(arg, env, st) do
      coerced = coerce(ex, from, to, st)
      {tmp, st} = local(st, nil)

      {:ok,
       {ls ++ ["let #{tmp}: #{cow_ty} = ::std::borrow::Cow::Owned(#{coerced});"],
        ["#{rn} = #{tmp};"], st}}
    end
  end

  # A run with a borrowed parameter: the name of the function that takes
  # it by reference, and which parameters it borrows.
  defp ref_fun(fun, st) do
    if MapSet.member?(st.step_ids, fun) do
      nil
    else
      case Map.fetch(Map.get(st, :ref_names, %{}), fun.name) do
        {:ok, ref} -> {ref, Map.fetch!(st.borrows, fun.name)}
        :error -> nil
      end
    end
  end

  defp fun_open(fun, st0, opts \\ []) do
    {params, scope} =
      Enum.reduce(fun.params, {[], st0.file_scope}, fn {pname, lay, _g}, {acc, scope} ->
        {rn, scope} = Name.bind(spell(pname), scope)
        {acc ++ [{pname, rn, lay}], scope}
      end)

    borrowed = Keyword.get_lazy(opts, :borrowed, fn -> borrowed_params(fun, st0) end)
    mut_params = Keyword.get(opts, :mut_params, List.duplicate(false, length(params)))
    cow_flags = Keyword.get(opts, :cow_flags, List.duplicate(false, length(params)))
    lt = Keyword.get(opts, :lifetime, nil)

    cows =
      params
      |> Enum.zip(cow_flags)
      |> Enum.flat_map(fn {{_src, rn, _lay}, cow?} -> if cow?, do: [rn], else: [] end)
      |> MapSet.new()

    refs =
      params
      |> Enum.zip(borrowed)
      |> Enum.flat_map(fn {{_src, rn, _lay}, by_ref} ->
        if by_ref and not MapSet.member?(cows, rn), do: [rn], else: []
      end)
      |> MapSet.new()

    env = Enum.reduce(params, [], fn {src, rn, lay}, env -> [{src, rn, lay} | env] end)
    st = Map.merge(st0, %{n: 0, scope: scope, refs: refs, cows: cows})

    ref_prefix = if lt != nil, do: "&#{lt} ", else: "&"

    args =
      [params, borrowed, mut_params]
      |> Enum.zip()
      |> Enum.map_join(", ", fn
        {{_src, rn, lay}, true, _mut?} -> "#{rn}: #{ref_prefix}#{rty(lay, st)}"
        {{_src, rn, lay}, false, true} -> "mut #{rn}: #{rty(lay, st)}"
        {{_src, rn, lay}, false, false} -> "#{rn}: #{rty(lay, st)}"
      end)

    vis = Keyword.get(opts, :vis, if(fun.export, do: "pub ", else: ""))
    ret = rty(fun.ret, st)
    name = Keyword.get_lazy(opts, :name, fn -> emitted_name(fun, st) end)
    generics = if lt != nil, do: "<#{lt}>", else: ""
    {"#{vis}fn #{name}#{generics}(#{args}) -> #{ret}", env, st, params}
  end

  defp emitted_name(fun, st) do
    map = if MapSet.member?(st.step_ids, fun), do: st.step_names, else: st.names
    Map.fetch!(map, fun.name)
  end

  # Which parameters of `fun` are taken by reference. A step only a
  # `sliceFold` calls runs once per byte: it borrows each `Slice` capture
  # and the rest of the input, so the loop takes no share of a buffer on
  # each pass. The accumulator, the last parameter, stays by value. Every
  # other function takes its parameters by value.
  defp borrowed_params(fun, st) do
    n = length(fun.params)

    if n >= 3 and MapSet.member?(st.step_ids, fun) and
         MapSet.member?(Map.get(st, :fold_steps, MapSet.new()), fun.name) do
      fun.params
      |> Enum.with_index()
      |> Enum.map(fn {p, i} -> i < n - 1 and Muro.IR.param_lay(p) == :slice end)
    else
      List.duplicate(false, n)
    end
  end

  # The generated steps that only a `bfold` names. A step a stream also
  # names keeps by-value parameters.
  @doc false
  def fold_only_steps(funs) do
    {fold, other} =
      Enum.reduce(funs, {MapSet.new(), MapSet.new()}, fn fun, acc -> step_refs(fun.body, acc) end)

    MapSet.difference(fold, other)
  end

  defp step_refs({:bfold, step, caps, z, s}, {fold, other}),
    do: step_refs([caps, z, s], {MapSet.put(fold, step), other})

  defp step_refs({:stream, seed, caps, step}, {fold, other}),
    do: step_refs([seed, caps], {fold, MapSet.put(other, step)})

  defp step_refs(t, acc) when is_tuple(t), do: step_refs(Tuple.to_list(t), acc)
  defp step_refs(t, acc) when is_list(t), do: Enum.reduce(t, acc, &step_refs/2)
  defp step_refs(_t, acc), do: acc

  # For each run, which of its parameters it only reads. A `Slice` or
  # `String` parameter is borrowed when every read of it is a length, an
  # index, an equality, a narrowing under one of those, an `uncons`, or
  # an argument another run borrows. This is the greatest such choice,
  # so a run that passes a parameter on to itself keeps borrowing it.
  # A read the emitter makes some other way clones the reference, so a
  # borrowed parameter is never moved.
  defp borrow_sets(funs) do
    funs
    |> Map.new(fn f ->
      {f.name, Enum.map(f.params, &(Muro.IR.param_lay(&1) in [:slice, :string]))}
    end)
    |> fix_borrows(funs)
  end

  defp fix_borrows(b, funs) do
    next =
      Map.new(funs, fn f ->
        owned = owned_reads(f.body, b, MapSet.new())

        flags =
          f.params
          |> Enum.zip(Map.fetch!(b, f.name))
          |> Enum.map(fn {{pname, _lay, _g}, ok} -> ok and not MapSet.member?(owned, pname) end)

        {f.name, flags}
      end)

    if next == b, do: b, else: fix_borrows(next, funs)
  end

  # Names `tm` reads by value.
  defp owned_reads({:var, n}, _b, acc), do: MapSet.put(acc, n)
  defp owned_reads({op, a}, b, acc) when op in [:blen, :slen], do: view_reads(a, b, acc)

  defp owned_reads({op, x, y}, b, acc) when op in [:beq, :seq],
    do: view_reads(y, b, view_reads(x, b, acc))

  defp owned_reads({:bget, s, i}, b, acc), do: owned_reads(i, b, view_reads(s, b, acc))
  defp owned_reads({:bunc, {:var, _}}, _b, acc), do: acc

  defp owned_reads({:call, f, args}, b, acc) when is_list(args) do
    flags = Map.get(b, f, [])

    args
    |> Enum.with_index()
    |> Enum.reduce(acc, fn {a, i}, acc ->
      case {a, Enum.at(flags, i, false)} do
        {{:var, _}, true} -> acc
        _ -> owned_reads(a, b, acc)
      end
    end)
  end

  defp owned_reads(t, b, acc) when is_tuple(t), do: owned_reads(Tuple.to_list(t), b, acc)
  defp owned_reads(t, b, acc) when is_list(t), do: Enum.reduce(t, acc, &owned_reads(&1, b, &2))
  defp owned_reads(_t, _b, acc), do: acc

  # Names a view of `tm` reads by value; see `bytes_view/3`.
  defp view_reads({:var, _}, _b, acc), do: acc
  defp view_reads({:byt, _}, _b, acc), do: acc
  defp view_reads({:str, _}, _b, acc), do: acc
  defp view_reads({:bsub, s, o, l}, b, acc), do: owned_reads([o, l], b, view_reads(s, b, acc))

  defp view_reads({op, s, x}, b, acc) when op in [:btil, :baft],
    do: owned_reads(x, b, view_reads(s, b, acc))

  defp view_reads({:sbytes, s}, b, acc), do: view_reads(s, b, acc)
  defp view_reads(t, b, acc), do: owned_reads(t, b, acc)

  # A function name for each run that borrows a parameter: `muro__ref_`
  # and the run's name, or `muro__ref` where that is not an identifier.
  defp name_refs(funs, borrows, names, taken) do
    Enum.reduce(funs, {%{}, taken}, fn fun, {map, used} ->
      if Enum.any?(Map.fetch!(borrows, fun.name)) do
        base = Map.fetch!(names, fun.name)

        tag =
          if String.match?(base, ~r/^[A-Za-z][A-Za-z0-9_]*$/) and not String.contains?(base, "__") and
               not String.ends_with?(base, "_"),
             do: "ref_" <> base,
             else: "ref"

        {rn, used} = claim(g(tag), used)
        {Map.put(map, fun.name, rn), used}
      else
        {map, used}
      end
    end)
  end

  defp emit_tm({:var, name}, env, st) do
    case lookup(env, name) do
      {rn, lay} -> {:ok, {[], read_var(name, rn, lay, st), lay, st}}
      nil -> {:error, "c:unsupported: unbound variable"}
    end
  end

  defp emit_tm(:ze, _env, st), do: {:ok, {[], "#{g("zero")}()", :nat, st}}
  defp emit_tm(:tt, _env, st), do: {:ok, {[], g("Unit"), :unit, st}}
  defp emit_tm(:abort, _env, st), do: {:ok, {[], "::std::process::abort()", :never, st}}

  defp emit_tm({:nat, n}, _env, st) when is_integer(n) and n >= 0 do
    if n > Muro.Emit.NatPrim.u64_max() do
      {:error, Muro.Emit.NatPrim.numeral_error()}
    else
      {:ok, {[], "#{n}u64", :nat, st}}
    end
  end

  defp emit_tm({:su, u}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {lines, ex, lay, st}} <- emit_tm(u, env, non_tail(st)) do
      {:ok, {lines, "#{g("suc")}(#{coerce(ex, lay, :nat, st)})", :nat, restore_tco(st, tco)}}
    end
  end

  defp emit_tm({:call, name, args}, env, st) do
    if tco_call?(name, args, st) do
      emit_tco_call(args, env, st)
    else
      tco = Map.get(st, :tco)
      st0 = non_tail(st)

      case Map.fetch(st0.funs, name) do
        :error ->
          {:error, "c:unsupported: call of an unknown run"}

        {:ok, fun} ->
          params = Enum.map(fun.params, &Muro.IR.param_lay/1)

          case Map.fetch(Map.get(st0, :ref_names, %{}), name) do
            {:ok, ref} when length(params) == length(args) ->
              borrowed = Map.fetch!(st0.borrows, name)

              with {:ok, {lines, exprs, st}} <- lend_args(args, params, borrowed, env, st0) do
                {:ok, {lines, "#{ref}(#{Enum.join(exprs, ", ")})", fun.ret, restore_tco(st, tco)}}
              end

            _ ->
              with {:ok, {lines, exprs, lays, st}} <- emit_list(args, env, st0) do
                if length(params) != length(exprs) do
                  {:error, "c:unsupported: call has the wrong number of arguments"}
                else
                  coerced =
                    Enum.map(Enum.zip([exprs, lays, params]), fn {ex, from, to} ->
                      coerce(ex, from, to, st)
                    end)

                  call = "#{Map.fetch!(st.names, name)}(#{Enum.join(coerced, ", ")})"
                  {:ok, {lines, call, fun.ret, restore_tco(st, tco)}}
                end
              end
          end
      end
    end
  end

  defp emit_tm({:con, "Atom", name, []}, _env, st) do
    case Map.fetch(st.atoms, name) do
      {:ok, variant} -> {:ok, {[], "#{g("Atom")}::#{variant}", {:data, "Atom"}, st}}
      :error -> {:error, "c:unsupported: atom is not in the book"}
    end
  end

  defp emit_tm({:con, dname, cname, args}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {lines, exprs, lays, st}} <- emit_list(args, env, non_tail(st)) do
      fields = ctor_fields(st.book, cname)
      fn_name = Map.get(st.ctor_fns, {dname, cname})

      cond do
        fn_name == nil ->
          {:error, "c:unsupported: constructor is not of the data type"}

        length(fields) != length(exprs) ->
          {:error, "c:unsupported: constructor has the wrong number of arguments"}

        true ->
          coerced =
            Enum.map(Enum.zip([exprs, lays, fields]), fn {ex, from, to} ->
              coerce(ex, from, to, st)
            end)

          {:ok,
           {lines, "#{fn_name}(#{Enum.join(coerced, ", ")})", {:data, dname},
            restore_tco(st, tco)}}
      end
    end
  end

  defp emit_tm({:reuse_con, box_var, dname, cname, args}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {lines, exprs, lays, st}} <- emit_list(args, env, non_tail(st)) do
      fields = ctor_fields(st.book, cname)
      variant = Map.get(st.variants, {dname, cname})
      type = Map.fetch!(st.types, dname)
      node = node_name(dname, st)

      cond do
        variant == nil ->
          {:error, "c:unsupported: constructor is not of the data type"}

        length(fields) != length(exprs) ->
          {:error, "c:unsupported: constructor has the wrong number of arguments"}

        true ->
          coerced =
            Enum.map(Enum.zip([exprs, lays, fields]), fn {ex, from, to} ->
              coerce(ex, from, to, st)
            end)

          build =
            if fields == [] do
              "#{node}::#{variant}"
            else
              "#{node}::#{variant}(#{Enum.join(coerced, ", ")})"
            end

          assign = "*#{box_var} = #{build};"
          out = "#{type}(::std::option::Option::Some(#{box_var}))"
          {:ok, {[], nest(lines ++ [assign], out), {:data, dname}, restore_tco(st, tco)}}
      end
    end
  end

  # An erased constructor field, marked `:erased`. The placeholder is
  # unit, and the payload is ignored. A zero passed under a spec alias
  # is bound at the argument's layout, so this clause does not see it.
  defp emit_tm({:let, name, :erased, _g, _val, body}, env, st) do
    {rn, st} = local(st, spell(name))

    with {:ok, {lines, ex, lay, st}} <- emit_tm(body, [{name, rn, :opaque} | env], st) do
      {:ok, {["let #{rn} = #{g("erase")}(());" | lines], ex, lay, st}}
    end
  end

  defp emit_tm({:let, _name, _lay, _g, val, :abort}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {lines, ex, _lay, st}} <- emit_tm(val, env, non_tail(st)) do
      {:ok,
       {lines ++ ["let _ = #{ex};"], "::std::process::abort()", :never, restore_tco(st, tco)}}
    end
  end

  defp emit_tm({:let, name, lay, _g, val, body}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {vlines, vex, vlay, st}} <- emit_tm(val, env, non_tail(st)) do
      {rn, st} = local(restore_tco(st, tco), spell(name))
      bound = coerce(vex, vlay, lay, st)

      with {:ok, {blines, bex, blay, st}} <- emit_tm(body, [{name, rn, lay} | env], st) do
        {:ok, {vlines ++ ["let #{rn} = #{bound};"] ++ blines, bex, blay, st}}
      end
    end
  end

  defp emit_tm({:pair, a, b}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {al, ae, alay, st}} <- emit_tm(a, env, non_tail(st)),
         {:ok, {bl, be, blay, st}} <- emit_tm(b, env, st) do
      cond do
        comparable?(st.book, alay) and comparable?(st.book, blay) ->
          expr = "#{g("pair")}(#{coerce(ae, alay, alay, st)}, #{coerce(be, blay, blay, st)})"
          {:ok, {al ++ bl, expr, {:pair, alay, blay}, restore_tco(st, tco)}}

        true ->
          expr =
            "#{g("pair_raw")}(#{coerce(ae, alay, :opaque, st)}, #{coerce(be, blay, :opaque, st)})"

          {:ok, {al ++ bl, expr, {:pair, alay, blay}, restore_tco(st, tco)}}
      end
    end
  end

  # Fused `letp` on `bufLen`, `bufGet`, and `bufSwap`: avoid allocating a
  # `muro__Pair` on every buffer read or swap.
  defp emit_tm({:letp, a, b, {:buf_len, buf}, body}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {blines, bex, blay, st}} <- emit_tm(buf, env, non_tail(st)),
         {:ok, ek} <- rust_buf_elem(blay) do
      st = restore_tco(st, tco)
      {rb, st} = local(st, spell(b))
      {ra, st} = local(st, spell(a))
      env1 = [{b, rb, {:buf, ek}}, {a, ra, :u64} | env]

      with {:ok, {body_lines, bex2, blay2, st}} <- emit_tm(body, env1, st) do
        lines =
          blines ++
            [
              "let #{rb}: #{rty({:buf, ek}, st)} = #{coerce(bex, blay, {:buf, ek}, st)};",
              "let #{ra}: u64 = #{rb}.len() as u64;"
            ] ++ body_lines

        {:ok, {lines, bex2, blay2, st}}
      end
    end
  end

  defp emit_tm({:letp, a, b, {:buf_get, buf, idx}, body}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {blines, bex, blay, st}} <- emit_tm(buf, env, non_tail(st)),
         {:ok, ek} <- rust_buf_elem(blay),
         {:ok, {ilines, iex, ilay, st}} <- emit_tm(idx, env, st) do
      st = restore_tco(st, tco)
      {rb, st} = local(st, spell(b))
      {ti, st} = local(st, nil)
      {k_idx, st} = local(st, nil)
      {ra, st} = local(st, spell(a))
      env1 = [{b, rb, {:buf, ek}}, {a, ra, {:opt, ek}} | env]

      with {:ok, {body_lines, bex2, blay2, st}} <- emit_tm(body, env1, st) do
        lines =
          blines ++
            ilines ++
            [
              "let #{rb}: #{rty({:buf, ek}, st)} = #{coerce(bex, blay, {:buf, ek}, st)};",
              "let #{ti}: u64 = #{coerce(iex, ilay, :u64, st)};",
              "let #{ra}: #{rty({:opt, ek}, st)} = match ::std::primitive::usize::try_from(#{ti}) { ::std::result::Result::Ok(#{k_idx}) => #{rb}.get(#{k_idx}).copied(), ::std::result::Result::Err(_) => ::std::option::Option::None };"
            ] ++ body_lines

        {:ok, {lines, bex2, blay2, st}}
      end
    end
  end

  defp emit_tm({:letp, a, b, {:buf_swap, buf, idx, val}, body}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {blines, bex, blay, st}} <- emit_tm(buf, env, non_tail(st)),
         {:ok, ek} <- rust_buf_elem(blay),
         {:ok, {ilines, iex, ilay, st}} <- emit_tm(idx, env, st),
         {:ok, {vlines, vex, vlay, st}} <- emit_tm(val, env, st) do
      st = restore_tco(st, tco)
      {tb, st} = local(st, nil)
      {ti, st} = local(st, nil)
      {tv, st} = local(st, nil)
      {k_idx, st} = local(st, nil)
      {slot, st} = local(st, nil)
      {ra, st} = local(st, spell(a))
      {rb, st} = local(st, spell(b))
      env1 = [{b, rb, {:buf, ek}}, {a, ra, {:opt, ek}} | env]

      with {:ok, {body_lines, bex2, blay2, st}} <- emit_tm(body, env1, st) do
        lines =
          blines ++
            ilines ++
            vlines ++
            [
              "let mut #{tb}: #{rty({:buf, ek}, st)} = #{coerce(bex, blay, {:buf, ek}, st)};",
              "let #{ti}: u64 = #{coerce(iex, ilay, :u64, st)};",
              "let #{tv}: #{rty(ek, st)} = #{coerce(vex, vlay, ek, st)};",
              "let #{ra}: #{rty({:opt, ek}, st)} = match ::std::primitive::usize::try_from(#{ti}) { ::std::result::Result::Ok(#{k_idx}) => match #{tb}.get_mut(#{k_idx}) { ::std::option::Option::Some(#{slot}) => ::std::option::Option::Some(::std::mem::replace(#{slot}, #{tv})), ::std::option::Option::None => ::std::option::Option::None }, ::std::result::Result::Err(_) => ::std::option::Option::None };",
              "let #{rb}: #{rty({:buf, ek}, st)} = #{tb};"
            ] ++ body_lines

        {:ok, {lines, bex2, blay2, st}}
      end
    end
  end

  defp emit_tm({:letp, a, b, e, body}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {elines, eex, elay, st}} <- emit_tm(e, env, non_tail(st)) do
      st = restore_tco(st, tco)
      {s, st} = local(st, g("p"))
      {ra, st} = local(st, spell(a))
      {rb, st} = local(st, spell(b))
      {la, lb} = pair_halves(elay)
      env1 = [{b, rb, lb}, {a, ra, la} | env]

      with {:ok, {blines, bex, blay, st}} <- emit_tm(body, env1, st) do
        lines =
          elines ++
            [
              "let #{s} = #{as_pair(eex, elay, st)};",
              bind_half(ra, "#{s}.0", la, st),
              bind_half(rb, "#{s}.1", lb, st)
            ] ++ blines

        {:ok, {lines, bex, blay, st}}
      end
    end
  end

  defp emit_tm({:uncons, e}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {lines, ex, elay, st}} <- emit_tm(e, env, non_tail(st)) do
      {s, st} = local(st, g("s"))
      {p, st} = local(st, g("p"))
      {t, st} = local(st, g("t"))

      more = [
        "let #{s} = #{as_stream(ex, elay, st)};",
        "let #{p} = (#{s}.#{g("field_step")})(#{s}.#{g("field_seed")}.clone());",
        "let #{t} = #{g("Stream")} { #{g("field_seed")}: #{p}.1.clone(), #{g("field_step")}: #{s}.#{g("field_step")}.clone() };"
      ]

      expr = "#{g("pair_raw")}(#{p}.0.clone(), #{g("erase_opaque")}(#{t}))"
      {:ok, {lines ++ more, expr, uncons_lay(elay), restore_tco(st, tco)}}
    end
  end

  defp emit_tm({:stream, seed, caps, step_name}, env, st) do
    tco = Map.get(st, :tco)
    st0 = non_tail(st)

    case Map.fetch(st0.steps, step_name) do
      :error ->
        {:error, "c:unsupported: stream step has no lowering"}

      {:ok, step} ->
        with {:ok, {slines, sex, slay, st}} <- emit_tm(seed, env, st0),
             {:ok, {clines, cexs, clays, st}} <- emit_caps(caps, env, st) do
          {cap_lays, seed_lays} =
            Enum.split(Enum.map(step.params, &elem(&1, 1)), length(caps))

          {cap_locals, cap_binds, st} =
            Enum.reduce(cexs, {[], [], st}, fn ex, {locs, binds, st} ->
              {loc, st} = local(st, g("c"))
              {locs ++ [loc], binds ++ ["let #{loc} = #{ex};"], st}
            end)

          call = step_call(step_name, cap_locals, clays, cap_lays, seed_lays, st)
          expr = stream_expr(coerce(sex, slay, :opaque, st), call)

          lay =
            case seed_lays do
              [dlay] -> {:stream, dlay}
              _ -> {:stream, slay}
            end

          {:ok, {slines ++ clines ++ cap_binds, expr, lay, restore_tco(st, tco)}}
        end
    end
  end

  defp emit_tm({:match, scrut, arms}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {lines, ex, lay, st}} <- emit_tm(scrut, env, non_tail(st)) do
      st = restore_tco(st, tco)
      kind = match_kind(lay, arms, st.book)
      ex = shown_scrut(ex, lay, kind, st)

      with {:ok, expr, rlay, st} <- emit_match(scrut_lay(kind), ex, arms, env, st) do
        {:ok, {lines, expr, rlay, restore_tco(st, tco)}}
      end
    end
  end

  defp emit_tm({:wrd, k, op, args}, env, st) do
    tco = Map.get(st, :tco)
    st0 = non_tail(st)

    case const_word_shift(k, op, args) do
      {:ok, x, n} ->
        with {:ok, {lines, ex, _lay, st}} <- emit_tm(x, env, st0) do
          {:ok, {lines, r_shift_const(op, ex, n), k, restore_tco(st, tco)}}
        end

      :no ->
        with {:ok, {lines, exprs, lays, st}} <- emit_list(args, env, st0) do
          case word_rust(k, op, exprs, lays, st) do
            {:ok, {more, expr, lay, st}} ->
              {:ok, {lines ++ more, expr, lay, restore_tco(st, tco)}}

            {:error, _} = err ->
              err
          end
        end
    end
  end

  defp emit_tm({:byt, bin}, _env, st) when is_binary(bin) do
    if bin == "" do
      {:ok, {[], "#{g("slice_empty")}()", :slice, st}}
    else
      {tmp, st} = local(st, g("lit"))
      bytes = bin |> :binary.bin_to_list() |> Enum.map_join(", ", &Integer.to_string/1)
      lines = ["let #{tmp}: &'static [u8] = &[#{bytes}];"]
      expr = "#{g("slice_static")}(#{tmp})"
      {:ok, {lines, expr, :slice, st}}
    end
  end

  defp emit_tm({:bcat, a, b}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {la, ea, _, st}} <- emit_tm(a, env, non_tail(st)),
         {:ok, {lb, eb, _, st}} <- emit_tm(b, env, st) do
      {:ok, {la ++ lb, "#{g("bytes_cat")}(#{ea}, #{eb})", :slice, restore_tco(st, tco)}}
    end
  end

  defp emit_tm({:blen, a}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {ls, va, st}} <- bytes_view(a, env, non_tail(st)) do
      {:ok, {ls, "(#{va}.len() as u64)", :u64, restore_tco(st, tco)}}
    end
  end

  defp emit_tm({:beq, a, b}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {la, va, st}} <- bytes_view(a, env, non_tail(st)),
         {:ok, {lb, vb, st}} <- bytes_view(b, env, st) do
      {:ok, {la ++ lb, "#{g("slice_eq")}(#{va}, #{vb})", :wbool, restore_tco(st, tco)}}
    end
  end

  defp emit_tm({:bsub, s, off, len}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {ls, es, _, st}} <- emit_tm(s, env, non_tail(st)),
         {:ok, {lo, eo, _, st}} <- emit_tm(off, env, st),
         {:ok, {ln, en, _, st}} <- emit_tm(len, env, st) do
      {:ok,
       {ls ++ lo ++ ln, "#{g("slice_sub")}(#{es}, #{eo}, #{en})", :slice, restore_tco(st, tco)}}
    end
  end

  defp emit_tm({:bget, s, i}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {ls, vs, st}} <- bytes_view(s, env, non_tail(st)),
         {:ok, {li, ei, _, st}} <- emit_tm(i, env, st) do
      {:ok, {ls ++ li, "#{g("slice_get")}(#{vs}, #{ei})", {:opt, :u8}, restore_tco(st, tco)}}
    end
  end

  defp emit_tm({:btil, s, b}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {ls, es, _, st}} <- emit_tm(s, env, non_tail(st)),
         {:ok, {lb, eb, _, st}} <- emit_tm(b, env, st) do
      {:ok, {ls ++ lb, "#{g("slice_until")}(#{es}, #{eb})", :slice, restore_tco(st, tco)}}
    end
  end

  defp emit_tm({:baft, s, b}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {ls, es, _, st}} <- emit_tm(s, env, non_tail(st)),
         {:ok, {lb, eb, _, st}} <- emit_tm(b, env, st) do
      {:ok, {ls ++ lb, "#{g("slice_after")}(#{es}, #{eb})", :slice, restore_tco(st, tco)}}
    end
  end

  defp emit_tm({:sbytes, s}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {ls, ex, lay, st}} <- emit_tm(s, env, non_tail(st)) do
      {:ok, {ls, "#{g("str_bytes")}(#{as_str(ex, lay, st)})", :slice, restore_tco(st, tco)}}
    end
  end

  defp emit_tm({:bunc, s}, env, st) do
    tco = Map.get(st, :tco)
    nothing = Map.get(st.ctor_fns, {"Maybe", "nothing"})
    just = Map.get(st.ctor_fns, {"Maybe", "just"})

    if nothing == nil or just == nil do
      {:error, "c:unsupported: sliceUncons needs the Maybe constructors"}
    else
      with {:ok, {lines, arg, st}} <- uncons_arg(s, env, non_tail(st)) do
        {byte, st} = local(st, nil)
        {rest, st} = local(st, nil)
        pair = g("pair")
        erase = g("erase")

        expr = """
        match #{g("slice_uncons")}(#{arg}) {
            ::std::option::Option::None => #{nothing}(),
            ::std::option::Option::Some((#{byte}, #{rest})) => #{just}(#{erase}(#{pair}(#{byte}, #{rest}))),
        }
        """

        {:ok, {lines, String.trim(expr), {:data, "Maybe"}, restore_tco(st, tco)}}
      end
    end
  end

  defp emit_tm({:bfold, step, caps, z, s}, env, st) do
    tco = Map.get(st, :tco)
    cap_terms = Enum.map(caps, fn {_name, tm} -> tm end)

    with {:ok, {cl, ces, clays, st}} <- emit_list(cap_terms, env, non_tail(st)),
         {:ok, {zl, ze, zlay, st}} <- emit_tm(z, env, st),
         {:ok, {sl, se, _, st}} <- emit_tm(s, env, st) do
      {acc, st} = local(st, nil)
      {cur, st} = local(st, nil)
      {byte, st} = local(st, nil)
      {rest, st} = local(st, nil)
      fname = Map.fetch!(st.step_names, step)

      borrowed =
        case Map.fetch(st.steps, step) do
          {:ok, fun} -> borrowed_params(fun, st)
          :error -> []
        end

      borrowed =
        if length(borrowed) == length(ces) + 3,
          do: borrowed,
          else: List.duplicate(false, length(ces) + 3)

      # A capture is read once, before the loop. A step that borrows it
      # takes a reference; otherwise each step takes a clone of it: a
      # read that moves would be spent after one pass.
      {cap_binds, cap_args, st} =
        [ces, clays, Enum.take(borrowed, length(ces))]
        |> Enum.zip()
        |> Enum.reduce({[], [], st}, fn {ce, clay, by_ref}, {binds, args, st} ->
          {loc, st} = local(st, g("c"))

          arg =
            cond do
              by_ref and clay == :slice -> "&#{loc}"
              by_ref -> "&#{coerce("#{loc}.clone()", clay, :slice, st)}"
              copy_value?(clay, st) -> loc
              true -> "#{loc}.clone()"
            end

          {binds ++ ["let #{loc} = #{ce};"], args ++ [arg], st}
        end)

      # The rest of the input is the loop's own view after the pop. A
      # step that borrows it reads it in place.
      {rest_bind, rest_arg} =
        if Enum.at(borrowed, length(ces) + 1),
          do: {[], "&#{cur}"},
          else: {["    let #{rest} = #{cur}.clone();"], rest}

      args = Enum.join(cap_args ++ [byte, rest_arg, acc], ", ")

      more =
        [
          "let mut #{acc} = #{ze};",
          "let mut #{cur} = #{se};",
          "while let ::std::option::Option::Some(#{byte}) = #{g("slice_pop")}(&mut #{cur}) {"
        ] ++
          rest_bind ++
          [
            "    #{acc} = #{fname}(#{args});",
            "}"
          ]

      {:ok, {cl ++ cap_binds ++ zl ++ sl ++ more, acc, zlay, restore_tco(st, tco)}}
    end
  end

  defp emit_tm({:str, bin}, _env, st) when is_binary(bin) do
    cond do
      bin == "" ->
        {:ok, {[], "#{g("str_empty")}()", :string, st}}

      String.valid?(bin) ->
        {:ok, {[], "#{g("str_static")}(#{str_literal(bin)})", :string, st}}

      true ->
        {:error, "c:unsupported: string is not UTF-8"}
    end
  end

  defp emit_tm({:scat, a, b}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {la, ea, laya, st}} <- emit_tm(a, env, non_tail(st)),
         {:ok, {lb, eb, layb, st}} <- emit_tm(b, env, st) do
      expr = "#{g("str_cat")}(#{as_str(ea, laya, st)}, #{as_str(eb, layb, st)})"
      {:ok, {la ++ lb, expr, :string, restore_tco(st, tco)}}
    end
  end

  defp emit_tm({:slen, a}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {ls, va, st}} <- str_view(a, env, non_tail(st)) do
      {:ok, {ls, "#{g("str_len")}(#{va})", :nat, restore_tco(st, tco)}}
    end
  end

  defp emit_tm({:f32, op, _}, _env, st) do
    {:error, Muro.Emit.F32Refuse.line(:c, {Map.get(st, :f32_def, "run"), op})}
  end

  defp emit_tm({:gfold2, plan}, _env, st) do
    emit_gfold2(plan, st)
  end

  defp emit_tm({:seq, a, b}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {la, va, st}} <- str_view(a, env, non_tail(st)),
         {:ok, {lb, vb, st}} <- str_view(b, env, st) do
      {:ok, {la ++ lb, "#{g("str_eq")}(#{va}, #{vb})", :wbool, restore_tco(st, tco)}}
    end
  end

  defp emit_tm({:with_buf, elem, len, init, bname, _grade, body}, env, st)
       when elem in [:u8, :u32, :u64, :i64] do
    tco = Map.get(st, :tco)
    st0 = non_tail(st)

    with {:ok, {llines, lex, llay, st}} <- emit_tm(len, env, st0),
         {:ok, {ilines, iex, ilay, st}} <- emit_tm(init, env, st) do
      {t_len, st} = local(st, nil)
      {t_init, st} = local(st, nil)
      {t_cap, st} = local(st, nil)
      {k_n, st} = local(st, nil)
      {rb, st} = local(st, spell(bname))
      env1 = [{bname, rb, {:buf, elem}} | env]

      with {:ok, {blines, bex, blay, st}} <- emit_tm(body, env1, st) do
        setup =
          llines ++
            ilines ++
            [
              "let #{t_len}: u64 = #{coerce(lex, llay, :u64, st)};",
              "let #{t_init}: #{rty(elem, st)} = #{coerce(iex, ilay, elem, st)};",
              "let #{t_cap}: usize = match ::std::primitive::usize::try_from(#{t_len}) { ::std::result::Result::Ok(#{k_n}) => #{k_n}, ::std::result::Result::Err(_) => ::std::process::abort() };",
              "let #{rb}: #{rty({:buf, elem}, st)} = ::std::vec![#{t_init}; #{t_cap}];"
            ] ++ blines

        {:ok, {[], nest(setup, bex), blay, restore_tco(st, tco)}}
      end
    end
  end

  defp emit_tm({:buf_set, buf, idx, val}, env, st) do
    tco = Map.get(st, :tco)
    st0 = non_tail(st)

    with {:ok, {blines, bex, blay, st}} <- emit_tm(buf, env, st0),
         {:ok, ek} <- rust_buf_elem(blay),
         {:ok, {ilines, iex, ilay, st}} <- emit_tm(idx, env, st),
         {:ok, {vlines, vex, vlay, st}} <- emit_tm(val, env, st) do
      {tb, st} = local(st, nil)
      {ti, st} = local(st, nil)
      {tv, st} = local(st, nil)
      {k_idx, st} = local(st, nil)
      {slot, st} = local(st, nil)

      lines =
        blines ++
          ilines ++
          vlines ++
          [
            "let mut #{tb}: #{rty({:buf, ek}, st)} = #{coerce(bex, blay, {:buf, ek}, st)};",
            "let #{ti}: u64 = #{coerce(iex, ilay, :u64, st)};",
            "let #{tv}: #{rty(ek, st)} = #{coerce(vex, vlay, ek, st)};",
            "if let ::std::result::Result::Ok(#{k_idx}) = ::std::primitive::usize::try_from(#{ti}) { if let ::std::option::Option::Some(#{slot}) = #{tb}.get_mut(#{k_idx}) { *#{slot} = #{tv}; } }"
          ]

      {:ok, {lines, tb, {:buf, ek}, restore_tco(st, tco)}}
    end
  end

  defp emit_tm({:buf_len, buf}, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {blines, bex, blay, st}} <- emit_tm(buf, env, non_tail(st)),
         {:ok, ek} <- rust_buf_elem(blay) do
      {tb, st} = local(st, nil)
      {tlen, st} = local(st, nil)

      lines =
        blines ++
          [
            "let #{tb}: #{rty({:buf, ek}, st)} = #{coerce(bex, blay, {:buf, ek}, st)};",
            "let #{tlen}: u64 = #{tb}.len() as u64;"
          ]

      {:ok,
       {lines, "#{g("pair")}(#{tlen}, #{tb})", {:pair, :u64, {:buf, ek}}, restore_tco(st, tco)}}
    end
  end

  defp emit_tm({:buf_get, buf, idx}, env, st) do
    tco = Map.get(st, :tco)
    st0 = non_tail(st)

    with {:ok, {blines, bex, blay, st}} <- emit_tm(buf, env, st0),
         {:ok, ek} <- rust_buf_elem(blay),
         {:ok, {ilines, iex, ilay, st}} <- emit_tm(idx, env, st) do
      {tb, st} = local(st, nil)
      {ti, st} = local(st, nil)
      {k_idx, st} = local(st, nil)
      {tval, st} = local(st, nil)

      lines =
        blines ++
          ilines ++
          [
            "let #{tb}: #{rty({:buf, ek}, st)} = #{coerce(bex, blay, {:buf, ek}, st)};",
            "let #{ti}: u64 = #{coerce(iex, ilay, :u64, st)};",
            "let #{tval}: #{rty({:opt, ek}, st)} = match ::std::primitive::usize::try_from(#{ti}) { ::std::result::Result::Ok(#{k_idx}) => #{tb}.get(#{k_idx}).copied(), ::std::result::Result::Err(_) => ::std::option::Option::None };"
          ]

      {:ok,
       {lines, "#{g("pair")}(#{tval}, #{tb})", {:pair, {:opt, ek}, {:buf, ek}},
        restore_tco(st, tco)}}
    end
  end

  defp emit_tm({:buf_swap, buf, idx, val}, env, st) do
    tco = Map.get(st, :tco)
    st0 = non_tail(st)

    with {:ok, {blines, bex, blay, st}} <- emit_tm(buf, env, st0),
         {:ok, ek} <- rust_buf_elem(blay),
         {:ok, {ilines, iex, ilay, st}} <- emit_tm(idx, env, st),
         {:ok, {vlines, vex, vlay, st}} <- emit_tm(val, env, st) do
      {tb, st} = local(st, nil)
      {ti, st} = local(st, nil)
      {tv, st} = local(st, nil)
      {k_idx, st} = local(st, nil)
      {slot, st} = local(st, nil)
      {told, st} = local(st, nil)

      lines =
        blines ++
          ilines ++
          vlines ++
          [
            "let mut #{tb}: #{rty({:buf, ek}, st)} = #{coerce(bex, blay, {:buf, ek}, st)};",
            "let #{ti}: u64 = #{coerce(iex, ilay, :u64, st)};",
            "let #{tv}: #{rty(ek, st)} = #{coerce(vex, vlay, ek, st)};",
            "let #{told}: #{rty({:opt, ek}, st)} = match ::std::primitive::usize::try_from(#{ti}) { ::std::result::Result::Ok(#{k_idx}) => match #{tb}.get_mut(#{k_idx}) { ::std::option::Option::Some(#{slot}) => ::std::option::Option::Some(::std::mem::replace(#{slot}, #{tv})), ::std::option::Option::None => ::std::option::Option::None }, ::std::result::Result::Err(_) => ::std::option::Option::None };"
          ]

      {:ok,
       {lines, "#{g("pair")}(#{told}, #{tb})", {:pair, {:opt, ek}, {:buf, ek}},
        restore_tco(st, tco)}}
    end
  end

  defp emit_tm(other, _env, _st), do: {:error, no_rust(other)}

  defp rust_buf_elem({:buf, ek}) when ek in [:u8, :u32, :u64, :i64], do: {:ok, ek}
  defp rust_buf_elem(:opaque), do: {:error, "c:unboxed: buffer in a polymorphic slot"}
  defp rust_buf_elem(_), do: {:error, "c:unsupported: Buf"}

  defp no_rust(tm) when is_tuple(tm), do: "c:unsupported: #{elem(tm, 0)} has no Rust lowering"
  defp no_rust(tm) when is_atom(tm), do: "c:unsupported: #{tm} has no Rust lowering"
  defp no_rust(_tm), do: "c:unsupported: term has no Rust lowering"

  # A read-only view of a `Slice` term, an expression of type `&[u8]`.
  # A binder is borrowed in place, a literal is a byte string, and a
  # sub-slice, `sliceUntil`, or `sliceAfter` of a view narrows the view.
  # None of them takes a share of a buffer or allocates. Any other term
  # is built as before and viewed for the rest of the statement.
  defp bytes_view({:var, name} = tm, env, st) do
    case lookup(env, name) do
      {rn, :slice} -> {:ok, {[], "#{rn}.as_bytes()", st}}
      _ -> owned_view(tm, env, st)
    end
  end

  defp bytes_view({:byt, bin}, _env, st) when is_binary(bin),
    do: {:ok, {[], bytes_literal(bin), st}}

  defp bytes_view({:bsub, s, off, len}, env, st) do
    with {:ok, {ls, vs, st}} <- bytes_view(s, env, st),
         {:ok, {lo, eo, _, st}} <- emit_tm(off, env, st),
         {:ok, {ln, en, _, st}} <- emit_tm(len, env, st) do
      {:ok, {ls ++ lo ++ ln, "#{g("bytes_sub")}(#{vs}, #{eo}, #{en})", st}}
    end
  end

  defp bytes_view({:btil, s, b}, env, st) do
    with {:ok, {ls, vs, st}} <- bytes_view(s, env, st),
         {:ok, {lb, eb, _, st}} <- emit_tm(b, env, st) do
      {:ok, {ls ++ lb, "#{g("bytes_until")}(#{vs}, #{eb})", st}}
    end
  end

  defp bytes_view({:baft, s, b}, env, st) do
    with {:ok, {ls, vs, st}} <- bytes_view(s, env, st),
         {:ok, {lb, eb, _, st}} <- emit_tm(b, env, st) do
      {:ok, {ls ++ lb, "#{g("bytes_after")}(#{vs}, #{eb})", st}}
    end
  end

  defp bytes_view({:sbytes, s}, env, st) do
    with {:ok, {ls, vs, st}} <- str_view(s, env, st) do
      {:ok, {ls, "#{vs}.as_bytes()", st}}
    end
  end

  defp bytes_view(tm, env, st), do: owned_view(tm, env, st)

  defp owned_view(tm, env, st) do
    with {:ok, {ls, ex, _, st}} <- emit_tm(tm, env, st) do
      {:ok, {ls, "(#{ex}).as_bytes()", st}}
    end
  end

  # A read-only view of a `String` term, an expression of type `&str`.
  defp str_view({:var, name} = tm, env, st) do
    case lookup(env, name) do
      {rn, :string} -> {:ok, {[], "#{rn}.as_str()", st}}
      _ -> owned_str_view(tm, env, st)
    end
  end

  defp str_view({:str, bin} = tm, env, st) when is_binary(bin) do
    if String.valid?(bin),
      do: {:ok, {[], str_literal(bin), st}},
      else: owned_str_view(tm, env, st)
  end

  defp str_view(tm, env, st), do: owned_str_view(tm, env, st)

  defp owned_str_view(tm, env, st) do
    with {:ok, {ls, ex, lay, st}} <- emit_tm(tm, env, st) do
      {:ok, {ls, "(#{as_str(ex, lay, st)}).as_str()", st}}
    end
  end

  # The argument `muro__slice_uncons` borrows. A `Slice` binder is
  # borrowed in place; any other term is bound to a local first.
  defp uncons_arg({:var, name} = tm, env, st) do
    case lookup(env, name) do
      {rn, :slice} ->
        cond do
          MapSet.member?(Map.get(st, :cows, MapSet.new()), rn) -> {:ok, {[], "&*#{rn}", st}}
          MapSet.member?(Map.get(st, :refs, MapSet.new()), rn) -> {:ok, {[], rn, st}}
          true -> {:ok, {[], "&#{rn}", st}}
        end

      _ ->
        bound_arg(tm, env, st)
    end
  end

  defp uncons_arg(tm, env, st), do: bound_arg(tm, env, st)

  defp bound_arg(tm, env, st) do
    with {:ok, {lines, ex, _, st}} <- emit_tm(tm, env, st) do
      {cur, st} = local(st, nil)
      {:ok, {lines ++ ["let #{cur} = #{ex};"], "&#{cur}", st}}
    end
  end

  @doc false
  # A Rust byte string literal for `bin`. Printable ASCII other than `"`
  # and `\\` is itself; every other octet is `\\xNN`.
  def bytes_literal(bin) when is_binary(bin) do
    body =
      bin
      |> :binary.bin_to_list()
      |> Enum.map_join(fn
        c when c >= 0x20 and c < 0x7F and c not in [?", ?\\] -> <<c>>
        c -> "\\x" <> String.pad_leading(Integer.to_string(c, 16), 2, "0")
      end)

    "b\"" <> body <> "\""
  end

  # A read of a binder. A `Copy` value is read as itself. A value the run
  # reads at most once on every path is moved, so a unique `Arc` stays
  # unique: `muro__bytes_cat` then grows its accumulator in place. Any
  # other read clones.
  # A parameter taken by reference is cloned wherever a value is needed.
  defp read_var(name, rn, lay, st) do
    cond do
      MapSet.member?(Map.get(st, :cows, MapSet.new()), rn) -> "(*#{rn}).clone()"
      MapSet.member?(Map.get(st, :refs, MapSet.new()), rn) -> "#{rn}.clone()"
      Muro.IR.Check.contains_buf_lay?(lay, %{book: st.book}) -> rn
      copy_value?(lay, st) or Map.get(Map.get(st, :uses, %{}), name, 2) <= 1 -> rn
      true -> "#{rn}.clone()"
    end
  end

  defp copy_value?(lay, _st) when lay in [:nat, :u8, :u32, :u64, :i64, :wbool, :unit], do: true
  defp copy_value?({:buf, _}, _st), do: false
  defp copy_value?({:data, "Atom"}, _st), do: true
  defp copy_value?({:opt, pay}, st), do: copy_value?(pay, st)

  defp copy_value?({:data, name}, st) do
    unboxed_name?(st.book, name) and copy_data?(st.book, name, MapSet.new())
  end

  defp copy_value?({:data, name, args}, st) do
    not Muro.IR.Check.contains_buf_lay?({:data, name, args}, %{book: st.book}) and
      copy_value?({:data, name}, st)
  end

  defp copy_value?(_lay, _st), do: false

  # How many times each name is read on the path through `tm` that reads
  # it most. A match adds its scrutinee to its busiest arm. Names are
  # counted over the whole run, so a binder that reuses a name only ever
  # raises the count, and a raised count only clones.
  defp use_counts({:var, n}), do: %{n => 1}

  defp use_counts({:match, s, arms}) when is_list(arms) do
    busiest =
      Enum.reduce(arms, %{}, fn
        {:arm, _c, _binders, body}, acc ->
          Map.merge(acc, use_counts(body), fn _k, a, b -> max(a, b) end)

        other, acc ->
          add_counts(acc, use_counts(other))
      end)

    add_counts(use_counts(s), busiest)
  end

  defp use_counts(tm) when is_tuple(tm), do: tm |> Tuple.to_list() |> use_counts()
  defp use_counts(tm) when is_list(tm), do: Enum.reduce(tm, %{}, &add_counts(use_counts(&1), &2))
  defp use_counts(_tm), do: %{}

  defp add_counts(a, b), do: Map.merge(a, b, fn _k, x, y -> x + y end)

  defp as_str(ex, :string, _st), do: ex
  defp as_str(ex, _lay, st), do: coerce(ex, :opaque, :string, st)

  # The arguments of a call to a run that borrows some parameters. A
  # binder of the parameter's layout is lent in place; any other term is
  # built and lent for the rest of the statement.
  defp lend_args(args, params, borrowed, env, st) do
    [args, params, borrowed]
    |> Enum.zip()
    |> Enum.reduce_while({:ok, [], [], st}, fn {a, to, by_ref}, {:ok, lines, exprs, st} ->
      case lend_arg(a, to, by_ref, env, st) do
        {:ok, {ls, ex, st}} -> {:cont, {:ok, lines ++ ls, exprs ++ [ex], st}}
        {:error, _} = err -> {:halt, err}
      end
    end)
    |> case do
      {:ok, lines, exprs, st} -> {:ok, {lines, exprs, st}}
      err -> err
    end
  end

  defp lend_arg({:var, name} = a, to, true, env, st) do
    case lookup(env, name) do
      {rn, ^to} ->
        cond do
          MapSet.member?(Map.get(st, :cows, MapSet.new()), rn) -> {:ok, {[], "&*#{rn}", st}}
          MapSet.member?(Map.get(st, :refs, MapSet.new()), rn) -> {:ok, {[], rn, st}}
          true -> {:ok, {[], "&#{rn}", st}}
        end

      _ ->
        lend_built(a, to, env, st)
    end
  end

  defp lend_arg(a, to, true, env, st), do: lend_built(a, to, env, st)

  defp lend_arg(a, to, false, env, st) do
    with {:ok, {ls, ex, from, st}} <- emit_tm(a, env, st) do
      {:ok, {ls, coerce(ex, from, to, st), st}}
    end
  end

  defp lend_built(a, to, env, st) do
    with {:ok, {ls, ex, from, st}} <- emit_tm(a, env, st) do
      {:ok, {ls, "&(#{coerce(ex, from, to, st)})", st}}
    end
  end

  defp emit_list(ts, env, st) do
    Enum.reduce_while(ts, {:ok, [], [], [], st}, fn t, {:ok, lines, exprs, lays, st} ->
      case emit_tm(t, env, st) do
        {:ok, {ls, ex, lay, st}} -> {:cont, {:ok, lines ++ ls, exprs ++ [ex], lays ++ [lay], st}}
        {:error, _} = err -> {:halt, err}
      end
    end)
    |> case do
      {:ok, lines, exprs, lays, st} -> {:ok, {lines, exprs, lays, st}}
      err -> err
    end
  end

  defp emit_caps(caps, env, st) do
    emit_list(Enum.map(caps, fn {_name, tm} -> tm end), env, st)
  end

  defp emit_match(:nat, ex, [{:arm, "zero", [], z}, {:arm, "suc", [y], s}], env, st) do
    {scrut, bind, st} =
      if rust_place?(ex) do
        {ex, [], st}
      else
        {name, st} = local(st, g("n"))
        {name, ["let #{name}: #{g("Nat")} = #{ex};"], st}
      end

    {senv, succ, st} =
      if rust_used?(s, y) do
        {yname, st} = local(st, spell(y))
        {[{y, yname, :nat} | env], "let #{yname}: #{g("Nat")} = #{scrut} - 1;\n    ", st}
      else
        {env, "", st}
      end

    with {:ok, zarm, zlay, st} <- arm_expr(z, env, st),
         {:ok, sarm, slay, st} <- arm_expr(s, senv, st) do
      target = join_lay([zlay, slay])
      zarm = coerce(zarm, zlay, target, st)
      sarm = coerce(sarm, slay, target, st)

      else_arm = """
      {
          #{succ}#{sarm}
      }\
      """

      expr =
        nest(
          bind,
          "if #{scrut} == 0 #{rust_brace(zarm)} else #{else_arm}"
        )

      {:ok, expr, target, st}
    end
  end

  defp emit_match({:data, "Atom"}, ex, arms, env, st) do
    with {:ok, rendered, st} <-
           reduce_arms(arms, st, fn {:arm, name, _binders, body}, st ->
             case Map.fetch(st.atoms, name) do
               {:ok, variant} ->
                 with {:ok, arm, lay, st} <- arm_expr(body, env, st) do
                   {:ok, {"#{g("Atom")}::#{variant}", arm, lay}, st}
                 end

               :error ->
                 {:error, "c:unsupported: atom is not in the book"}
             end
           end) do
      {expr, lay} = finish_match("(#{ex})", rendered, st)
      {:ok, expr, lay, st}
    end
  end

  defp emit_match({:data, dname}, ex, arms, env, st) do
    if MapSet.member?(Map.get(st, :owned_cyclic, MapSet.new()), dname) do
      emit_owned_match(dname, ex, arms, env, st)
    else
      emit_standard_match(dname, ex, arms, env, st)
    end
  end

  # WBool is bool. The match does not build an Arc.
  defp emit_match(:wbool, ex, [{:arm, "wtrue", [], t}, {:arm, "wfalse", [], f}], env, st) do
    with {:ok, tarm, tlay, st} <- arm_expr(t, env, st),
         {:ok, farm, flay, st} <- arm_expr(f, env, st) do
      {expr, lay} =
        finish_match("(#{ex})", [{"true", tarm, tlay}, {"false", farm, flay}], st)

      {:ok, expr, lay, st}
    end
  end

  # Opt is Option. An unused payload is `_`, which rustc does not warn on.
  defp emit_match({:opt, pay}, ex, [{:arm, "wsome", [y], s}, {:arm, "wnone", [], n}], env, st) do
    {pat, env1, st} =
      if rust_used?(s, y) do
        {rn, st} = local(st, spell(y))
        {"::std::option::Option::Some(#{rn})", [{y, rn, pay} | env], st}
      else
        {"::std::option::Option::Some(_)", env, st}
      end

    with {:ok, sarm, slay, st} <- arm_expr(s, env1, st),
         {:ok, narm, nlay, st} <- arm_expr(n, env, st) do
      {expr, lay} =
        finish_match(
          "(#{ex})",
          [{pat, sarm, slay}, {"::std::option::Option::None", narm, nlay}],
          st
        )

      {:ok, expr, lay, st}
    end
  end

  defp emit_match(_lay, _ex, _arms, _env, _st),
    do: {:error, "c:unsupported: match has no Rust lowering"}

  defp emit_standard_match(dname, ex, arms, env, st) do
    by_value = unboxed_name?(st.book, dname)
    node = if by_value, do: Map.fetch!(st.types, dname), else: node_name(dname, st)
    scrut = if by_value, do: "(#{ex})", else: owned_data_node(ex, dname, st)

    with {:ok, rendered, st} <-
           reduce_arms(arms, st, fn {:arm, cname, binders, body}, st ->
             fields = ctor_fields(st.book, cname)
             variant = Map.get(st.variants, {dname, cname})

             cond do
               variant == nil or length(fields) != length(binders) ->
                 {:error, "c:unsupported: match arm does not bind the constructor"}

               true ->
                 {pats, env1, st} = bind_owned(binders, fields, env, st)

                 with {:ok, arm, lay, st} <- arm_expr(body, env1, st) do
                   pat =
                     if pats == [] do
                       "#{node}::#{variant}"
                     else
                       "#{node}::#{variant}(#{Enum.join(pats, ", ")})"
                     end

                   {:ok, {pat, arm, lay}, st}
                 end
             end
           end) do
      extra = if needs_hole?(st.book, dname), do: ["_ => ::std::process::abort()"], else: []
      {expr, lay} = finish_match(scrut, rendered, st, extra)
      {:ok, expr, lay, st}
    end
  end

  # Match on an unshared cyclic type held in `Option<Box<muro__node_T>>`.
  # A collapsed fieldless constructor sits in `None`. When any boxed arm
  # rebuilds a boxed constructor of `dname`, the `Box` allocation is
  # reused in place through `std::mem::replace` with `muro__hole`.
  defp emit_owned_match(dname, ex, arms, env, st) do
    nil_cname = Map.get(st.collapsed_nil, dname)
    node = node_name(dname, st)
    take = g("take_" <> Map.fetch!(st.types, dname))

    {nil_arms, box_arms} =
      if nil_cname == nil do
        {[], arms}
      else
        Enum.split_with(arms, fn
          {:arm, ^nil_cname, [], _body} -> true
          _ -> false
        end)
      end

    {box_var, st} = local(st, g("box"))

    {planned_box_arms, any_reuse?} =
      Enum.map_reduce(box_arms, false, fn {:arm, cname, binders, body}, acc ->
        {body2, used?} = place_reuse(body, dname, box_var, nil_cname)
        {{:arm, cname, binders, body2}, acc or used?}
      end)

    with {:ok, nil_res, st} <- emit_owned_nil_arm(nil_arms, env, st),
         {:ok, rendered_box, st} <-
           reduce_arms(planned_box_arms, st, fn {:arm, cname, binders, body}, st ->
             fields = ctor_fields(st.book, cname)
             variant = Map.get(st.variants, {dname, cname})

             cond do
               variant == nil or length(fields) != length(binders) ->
                 {:error, "c:unsupported: match arm does not bind the constructor"}

               true ->
                 {pats, env1, st} = bind_owned(binders, fields, env, st)

                 with {:ok, arm, lay, st} <- arm_expr(body, env1, st) do
                   pat =
                     if pats == [] do
                       "#{node}::#{variant}"
                     else
                       "#{node}::#{variant}(#{Enum.join(pats, ", ")})"
                     end

                   {:ok, {pat, arm, lay}, st}
                 end
             end
           end) do
      nil_lays =
        case nil_res do
          nil -> []
          {_arm, lay} -> [lay]
        end

      all_lays = nil_lays ++ Enum.map(rendered_box, fn {_, _, lay} -> lay end)
      target = join_lay(all_lays)

      none_rhs =
        case nil_res do
          nil -> "::std::process::abort()"
          {arm, lay} -> coerce(arm, lay, target, st)
        end

      some_arm =
        if rendered_box == [] do
          "::std::option::Option::Some(_) => ::std::process::abort()"
        else
          hole? = MapSet.member?(st.reused_types, dname)

          {some_pat, inner_scrut} =
            if any_reuse? do
              {"::std::option::Option::Some(mut #{box_var})",
               "::std::mem::replace(&mut *#{box_var}, #{node}::#{g("hole")})"}
            else
              {"::std::option::Option::Some(#{box_var})", "*#{box_var}"}
            end

          box_lines =
            Enum.map(rendered_box, fn {pat, body, lay} ->
              "#{pat} => #{coerce(body, lay, target, st)}"
            end) ++
              if(hole?, do: ["#{node}::#{g("hole")} => ::std::process::abort()"], else: [])

          inner_body = Enum.join(box_lines, ",\n")

          """
          #{some_pat} => match #{inner_scrut} {
          #{indent(inner_body, 4)},
          }
          """
          |> String.trim()
        end

      outer =
        """
        match #{take}(#{ex}) {
            ::std::option::Option::None => #{none_rhs},
        #{indent(some_arm, 4)},
        }
        """
        |> String.trim()

      {:ok, outer, target, st}
    end
  end

  defp emit_owned_nil_arm([], _env, st), do: {:ok, nil, st}

  defp emit_owned_nil_arm([{:arm, _cname, [], body} | _], env, st) do
    with {:ok, arm, lay, st} <- arm_expr(body, env, st) do
      {:ok, {arm, lay}, st}
    end
  end

  # Rewrite at most one eligible constructor of `dname` on each path of
  # `tm` to reuse `box_var` in place. Never moves `box_var` into a stream
  # closure or a `sliceFold` loop.
  defp place_reuse({:con, dname, cname, args}, dname, box_var, nil_cname)
       when cname != nil_cname do
    {{:reuse_con, box_var, dname, cname, args}, true}
  end

  defp place_reuse({:con, other_d, cname, args}, dname, box_var, nil_cname) do
    {args2, used?} = place_reuse_one(args, dname, box_var, nil_cname)
    {{:con, other_d, cname, args2}, used?}
  end

  defp place_reuse({:reuse_con, other_box, other_d, cname, args}, dname, box_var, nil_cname) do
    {args2, used?} = place_reuse_one(args, dname, box_var, nil_cname)
    {{:reuse_con, other_box, other_d, cname, args2}, used?}
  end

  defp place_reuse({:call, f, args}, dname, box_var, nil_cname) do
    {args2, used?} = place_reuse_one(args, dname, box_var, nil_cname)
    {{:call, f, args2}, used?}
  end

  defp place_reuse({:pair, a, b}, dname, box_var, nil_cname) do
    case place_reuse(a, dname, box_var, nil_cname) do
      {a2, true} ->
        {{:pair, a2, b}, true}

      {_, false} ->
        {b2, used?} = place_reuse(b, dname, box_var, nil_cname)
        {{:pair, a, b2}, used?}
    end
  end

  defp place_reuse({:let, x, :erased, g, val, body}, dname, box_var, nil_cname) do
    {body2, used?} = place_reuse(body, dname, box_var, nil_cname)
    {{:let, x, :erased, g, val, body2}, used?}
  end

  defp place_reuse({:let, _x, _lay, _g, _val, :abort} = tm, _dname, _box_var, _nil_cname) do
    {tm, false}
  end

  defp place_reuse({:let, x, lay, g, val, body}, dname, box_var, nil_cname) do
    case place_reuse(val, dname, box_var, nil_cname) do
      {val2, true} ->
        {{:let, x, lay, g, val2, body}, true}

      {_, false} ->
        {body2, used?} = place_reuse(body, dname, box_var, nil_cname)
        {{:let, x, lay, g, val, body2}, used?}
    end
  end

  defp place_reuse({:letp, a, b, e, body}, dname, box_var, nil_cname) do
    case place_reuse(e, dname, box_var, nil_cname) do
      {e2, true} ->
        {{:letp, a, b, e2, body}, true}

      {_, false} ->
        {body2, used?} = place_reuse(body, dname, box_var, nil_cname)
        {{:letp, a, b, e, body2}, used?}
    end
  end

  defp place_reuse({:match, scrut, arms}, dname, box_var, nil_cname) when is_list(arms) do
    case place_reuse(scrut, dname, box_var, nil_cname) do
      {scrut2, true} ->
        {{:match, scrut2, arms}, true}

      {_, false} ->
        {arms2, used?} =
          Enum.map_reduce(arms, false, fn {:arm, c, bs, b}, acc ->
            {b2, u} = place_reuse(b, dname, box_var, nil_cname)
            {{:arm, c, bs, b2}, acc or u}
          end)

        {{:match, scrut, arms2}, used?}
    end
  end

  defp place_reuse({:wrd, k, :some, [x]}, dname, box_var, nil_cname) do
    {x2, used?} = place_reuse(x, dname, box_var, nil_cname)
    {{:wrd, k, :some, [x2]}, used?}
  end

  defp place_reuse(other, _dname, _box_var, _nil_cname), do: {other, false}

  defp place_reuse_one([], _dname, _box_var, _nil_cname), do: {[], false}

  defp place_reuse_one([h | t], dname, box_var, nil_cname) do
    case place_reuse(h, dname, box_var, nil_cname) do
      {h2, true} ->
        {[h2 | t], true}

      {_, false} ->
        {t2, used?} = place_reuse_one(t, dname, box_var, nil_cname)
        {[h | t2], used?}
    end
  end

  defp rust_used?(tm, name), do: rust_used?(tm, name, MapSet.new())
  defp rust_used?({:var, n}, name, bound), do: n == name and not MapSet.member?(bound, name)

  defp rust_used?({:let, n, _, _, v, b}, name, bound) do
    rust_used?(v, name, bound) or rust_used?(b, name, MapSet.put(bound, n))
  end

  defp rust_used?({:letp, a, b, e, body}, name, bound) do
    rust_used?(e, name, bound) or
      rust_used?(body, name, bound |> MapSet.put(a) |> MapSet.put(b))
  end

  defp rust_used?({:with_buf, _ek, len, init, bname, _g, body}, name, bound) do
    rust_used?(len, name, bound) or
      rust_used?(init, name, bound) or
      rust_used?(body, name, MapSet.put(bound, bname))
  end

  defp rust_used?({:match, s, arms}, name, bound) do
    rust_used?(s, name, bound) or
      Enum.any?(arms, fn {:arm, _, binders, body} ->
        inner = Enum.reduce(binders, bound, &MapSet.put(&2, &1))
        rust_used?(body, name, inner)
      end)
  end

  defp rust_used?(tm, name, bound) when is_tuple(tm) do
    tm |> Tuple.to_list() |> Enum.any?(&rust_used?(&1, name, bound))
  end

  defp rust_used?(tm, name, bound) when is_list(tm) do
    Enum.any?(tm, &rust_used?(&1, name, bound))
  end

  defp rust_used?(_tm, _name, _bound), do: false

  defp rust_place?(ex), do: String.match?(ex, ~r/^[A-Za-z_][A-Za-z0-9_]*$/)

  defp rust_brace(expr) do
    if String.starts_with?(String.trim_leading(expr), "{"), do: expr, else: "{ #{expr} }"
  end

  # An alias is Erased. The arms still say Nat, Atom, or a data type,
  # the same way the C emitter's match_kind does. Reveal before the match.
  defp match_kind(:nat, _arms, _book), do: :nat
  defp match_kind(:wbool, _arms, _book), do: :wbool
  defp match_kind({:opt, pay}, _arms, _book), do: {:opt, pay}
  defp match_kind({:data, "Atom"}, _arms, _book), do: :atom
  defp match_kind({:data, name}, _arms, _book), do: {:data, name}
  defp match_kind({:data, name, _args}, _arms, _book), do: {:data, name}
  defp match_kind(_lay, [{:arm, "zero", [], _}, {:arm, "suc", [_], _}], _book), do: :nat
  defp match_kind(_lay, [{:arm, "wtrue", [], _}, {:arm, "wfalse", [], _}], _book), do: :wbool

  defp match_kind(_lay, [{:arm, "wsome", [_], _}, {:arm, "wnone", [], _}], _book),
    do: {:opt, :opaque}

  defp match_kind(_lay, arms, book) do
    cond do
      atom_arms?(arms, book) -> :atom
      name = ctor_data(arms, book) -> {:data, name}
      true -> :unknown
    end
  end

  defp atom_arms?(arms, book) do
    atoms = Ast.atoms(book)

    atoms != [] and
      Enum.all?(arms, fn
        {:arm, name, [], _} -> name in atoms
        _ -> false
      end)
  end

  defp ctor_data([{:arm, cname, _, _} | _], book) do
    case data_of_ctor(book, cname) do
      %{name: name} -> name
      _ -> nil
    end
  end

  defp ctor_data(_, _), do: nil

  defp data_of_ctor(book, name) do
    Enum.find(book, fn
      %{kind: :data, ctors: cs} -> Enum.any?(cs, &(&1.name == name))
      _ -> false
    end)
  end

  defp scrut_lay(:nat), do: :nat
  defp scrut_lay(:wbool), do: :wbool
  defp scrut_lay({:opt, pay}), do: {:opt, pay}
  defp scrut_lay(:atom), do: {:data, "Atom"}
  defp scrut_lay({:data, _} = lay), do: lay
  defp scrut_lay(:unknown), do: :unknown

  defp shown_scrut(ex, _lay, :unknown, _st), do: ex
  defp shown_scrut(ex, lay, kind, st), do: coerce(ex, lay, scrut_lay(kind), st)

  defp arm_expr(body, env, st) do
    tco = Map.get(st, :tco)

    with {:ok, {lines, expr, lay, st}} <- emit_tm(body, env, st) do
      {:ok, nest(lines, expr), lay, restore_tco(st, tco)}
    end
  end

  defp bind_owned(binders, lays, env, st) do
    Enum.reduce(Enum.zip(binders, lays), {[], env, st}, fn {bname, lay}, {pats, env, st} ->
      {rn, st} = local(st, spell(bname))
      {pats ++ [rn], [{bname, rn, lay} | env], st}
    end)
  end

  defp owned_node(ex), do: "(*((#{ex}).0)).clone()"

  # Boxed data outside a cycle has no `Drop`, so the scrutinee's node can
  # be moved out. A node no one else holds is taken whole, and its fields
  # stay unique. A shared node is cloned, as `owned_node/1` does.
  defp owned_data_node(ex, dname, st) do
    if cyclic_boxed?(st.book, dname) do
      owned_node(ex)
    else
      v = g("v")
      rc = g("rc")

      "match ::std::sync::Arc::try_unwrap((#{ex}).0) { ::std::result::Result::Ok(#{v}) => #{v}, ::std::result::Result::Err(#{rc}) => (*#{rc}).clone() }"
    end
  end

  defp finish_match(scrut, arms, st, extra \\ []) do
    target = join_lay(Enum.map(arms, fn {_, _, lay} -> lay end))

    rendered =
      Enum.map_join(arms, ",\n", fn {pat, body, lay} ->
        "#{pat} => #{coerce(body, lay, target, st)}"
      end)

    body =
      [rendered | extra]
      |> Enum.reject(&(&1 == ""))
      |> Enum.join(",\n")

    expr =
      """
      match (#{scrut}) {
      #{indent(body, 4)},
      }
      """
      |> String.trim()

    {expr, target}
  end

  defp join_lay(lays) do
    case lays |> Enum.reject(&(&1 == :never)) |> Enum.map(&norm_lay/1) |> Enum.uniq() do
      [] -> :never
      [one] -> one
      _many -> :opaque
    end
  end

  defp norm_lay({:data, name, _args}), do: {:data, name}
  defp norm_lay({:opt, pay}), do: {:opt, norm_lay(pay)}
  defp norm_lay({:pair, a, b}), do: {:pair, norm_lay(a), norm_lay(b)}
  defp norm_lay({:stream, a}), do: {:stream, norm_lay(a)}
  defp norm_lay(other), do: other

  defp reduce_arms(arms, st, fun) do
    Enum.reduce_while(arms, {:ok, [], st}, fn arm, {:ok, acc, st} ->
      case fun.(arm, st) do
        {:ok, text, st} -> {:cont, {:ok, acc ++ [text], st}}
        {:error, _} = err -> {:halt, err}
      end
    end)
    |> case do
      {:ok, acc, st} -> {:ok, acc, st}
      err -> err
    end
  end

  defp step_call(step_name, cap_locals, from_lays, cap_lays, seed_lays, st) do
    fname = Map.fetch!(st.step_names, step_name)

    caps =
      [cap_locals, from_lays, cap_lays]
      |> Enum.zip()
      |> Enum.map(fn {loc, from, to} -> coerce("#{loc}.clone()", from, to, st) end)

    seed =
      case seed_lays do
        [] -> []
        [:opaque] -> [g("seed")]
        [lay] -> ["#{g("reveal")}::<#{rty(lay, st)}>(#{g("seed")})"]
      end

    "#{fname}(#{Enum.join(caps ++ seed, ", ")})"
  end

  defp stream_expr(seed_ex, call) do
    "#{g("Stream")} { #{g("field_seed")}: #{seed_ex}, #{g("field_step")}: ::std::sync::Arc::new(move |#{g("seed")}: #{g("Erased")}| -> #{g("Pair")} { #{call} }) }"
  end

  defp bind_half(rn, slot, :opaque, _st), do: "let #{rn} = #{slot};"

  defp bind_half(rn, slot, lay, st),
    do: "let #{rn} = #{g("reveal")}::<#{rty(lay, st)}>(#{slot});"

  defp coerce(ex, :never, _to, _st), do: ex

  defp coerce(ex, from, to, st) do
    from_n = norm_lay(from)
    to_n = norm_lay(to)

    cond do
      from_n == to_n ->
        ex

      ex == "None" and match?({{:opt, _}, {:opt, _}}, {from_n, to_n}) ->
        {:opt, pay} = to_n
        "::std::option::Option::<#{rty(pay, st)}>::None"

      to_n == :opaque ->
        erase_expr(ex, from_n, st)

      from_n == :opaque ->
        "#{g("reveal")}::<#{rty(to_n, st)}>(#{ex})"

      true ->
        "#{g("reveal")}::<#{rty(to_n, st)}>(#{erase_expr(ex, from_n, st)})"
    end
  end

  # `muro__erase` requires `PartialEq` and `Debug`. A stream, a function,
  # or data whose fields are not comparable has no such implementation,
  # so it is erased with allocation identity and prints `..`.
  defp erase_expr(ex, from, st) do
    fun = if comparable?(st.book, from), do: g("erase"), else: g("erase_opaque")
    "#{fun}(#{ex})"
  end

  defp pair_halves({:pair, a, b}), do: {a, b}
  defp pair_halves(_), do: {:opaque, :opaque}

  defp as_pair(ex, {:pair, _, _}, _st), do: ex
  defp as_pair(ex, from, st), do: coerce(ex, from, {:pair, :opaque, :opaque}, st)

  defp as_stream(ex, {:stream, _}, _st), do: ex
  defp as_stream(ex, from, st), do: coerce(ex, from, {:stream, :opaque}, st)

  defp uncons_lay({:stream, s}), do: {:pair, :opaque, {:stream, s}}
  defp uncons_lay(_), do: {:pair, :opaque, :opaque}

  # Words are `Copy` and passed by value. `checked_div` / `checked_rem`
  # already return None for zero and for `i64::MIN / -1`. Shifts use the
  # operator only when the amount is below the width; `wrapping_shl`
  # would mask the count.
  defp word_rust(k, {:lit, k, n}, [], _lays, st) do
    {:ok, {[], r_lit(k, n), k, st}}
  end

  defp word_rust(_k, true, [], _lays, st), do: {:ok, {[], "true", :wbool, st}}
  defp word_rust(_k, false, [], _lays, st), do: {:ok, {[], "false", :wbool, st}}
  defp word_rust(_k, :none, [], _lays, st), do: {:ok, {[], "None", {:opt, :opaque}, st}}

  defp word_rust(k, {:of, k}, [nat], _lays, st) do
    acc = "#{g("to_u64")}(&#{nat})"

    expr =
      case k do
        :u8 -> "(#{acc} as u8)"
        :u32 -> "(#{acc} as u32)"
        :u64 -> acc
        :i64 -> "(#{acc} as i64)"
      end

    {:ok, {[], expr, k, st}}
  end

  defp word_rust(_k, :ton, [x], _lays, st) do
    {:ok, {[], "#{g("from_u64")}(#{x} as u64)", :nat, st}}
  end

  defp word_rust(k, op, [x, y], _lays, st) when op in [:add, :sub, :mul] do
    name = %{add: "wrapping_add", sub: "wrapping_sub", mul: "wrapping_mul"}
    {:ok, {[], "#{x}.#{name[op]}(#{y})", k, st}}
  end

  defp word_rust(k, op, [x, y], _lays, st) when op in [:and, :or, :xor] do
    sym = %{and: "&", or: "|", xor: "^"}
    {:ok, {[], "(#{x} #{sym[op]} #{y})", k, st}}
  end

  defp word_rust(k, :not, [x], _lays, st), do: {:ok, {[], "(!#{x})", k, st}}

  defp word_rust(_k, op, [x, y], _lays, st) when op in [:eq, :lt, :le] do
    sym = %{eq: "==", lt: "<", le: "<="}
    {:ok, {[], "(#{x} #{sym[op]} #{y})", :wbool, st}}
  end

  defp word_rust(k, op, [x, y], _lays, st) when op in [:cadd, :csub, :cmul] do
    name = %{cadd: "checked_add", csub: "checked_sub", cmul: "checked_mul"}
    {:ok, {[], "#{x}.#{name[op]}(#{y})", {:opt, k}, st}}
  end

  defp word_rust(k, :div, [x, y], _lays, st) do
    {:ok, {[], "#{x}.checked_div(#{y})", {:opt, k}, st}}
  end

  defp word_rust(k, :rem, [x, y], _lays, st) do
    {:ok, {[], "#{x}.checked_rem(#{y})", {:opt, k}, st}}
  end

  defp word_rust(k, op, [x, amt], _lays, st) when op in [:shl, :shr] do
    r_shift(k, op, x, amt, st)
  end

  defp word_rust(k, {:cast, k}, [x], [src | _], st) do
    {:ok, {[], r_cast(k, src, x), k, st}}
  end

  defp word_rust(k, :some, [x], _lays, st) do
    {:ok, {[], "::std::option::Option::Some(#{x})", {:opt, k}, st}}
  end

  defp word_rust(_k, _op, _args, _lays, _st),
    do: {:error, "c:unsupported: word operation has no Rust lowering"}

  defp r_lit(:i64, n) do
    n = rem(n, 18_446_744_073_709_551_616)

    if n >= 9_223_372_036_854_775_808,
      do: "(#{n}u64 as i64)",
      else: "#{n}i64"
  end

  defp r_lit(k, n) do
    mod =
      case k do
        :u8 -> 256
        :u32 -> 4_294_967_296
        _ -> 18_446_744_073_709_551_616
      end

    "#{rem(n, mod)}#{k}"
  end

  defp r_shift(k, op, x, amt, st) do
    {sh, st} = local(st, g("s"))
    {out, st} = local(st, g("t"))
    w = r_width(k)

    lines = [
      "let #{sh}: u64 = #{amt};",
      "let #{out}: #{rty(k, st)} = if #{sh} >= #{w} { #{r_shift_oob(k, op, x)} } else { #{r_shift_in(op, x, "(#{sh} as u32)")} };"
    ]

    {:ok, {lines, out, k, st}}
  end

  defp r_width(:u8), do: 8
  defp r_width(:u32), do: 32
  defp r_width(_), do: 64

  defp r_shift_oob(k, :shl, _x), do: "0#{k}"
  defp r_shift_oob(k, :shr, _x) when k != :i64, do: "0#{k}"
  defp r_shift_oob(:i64, :shr, x), do: "if #{x} < 0 { -1i64 } else { 0i64 }"

  defp r_shift_in(:shl, x, sh), do: "#{x} << #{sh}"
  defp r_shift_in(:shr, x, sh), do: "#{x} >> #{sh}"

  # `>>` on `i64` is arithmetic. A closed amount below the width needs
  # no width test. An open amount, or one at or above the width, keeps
  # `r_shift`.
  defp const_word_shift(k, op, [x, amt])
       when op in [:shl, :shr] and k in [:u8, :u32, :u64, :i64] do
    case Muro.Word.nat_closed(amt) do
      {:ok, n} when is_integer(n) and n >= 0 ->
        if n < r_width(k), do: {:ok, x, n}, else: :no

      _ ->
        :no
    end
  end

  defp const_word_shift(_, _, _), do: :no

  defp r_shift_const(:shl, x, n), do: "(#{x} << #{n})"
  defp r_shift_const(:shr, x, n), do: "(#{x} >> #{n})"

  defp r_cast(k, src, x), do: r_from_u64(k, r_as_u64(src, x))
  defp r_as_u64(:u64, x), do: "(#{x})"
  defp r_as_u64(_src, x), do: "(#{x} as u64)"
  defp r_from_u64(:u64, bits), do: "(#{bits})"
  defp r_from_u64(k, bits), do: "(#{bits} as #{k})"

  defp rty(:u8, _st), do: "u8"
  defp rty(:u32, _st), do: "u32"
  defp rty(:u64, _st), do: "u64"
  defp rty(:i64, _st), do: "i64"
  defp rty(:f32, _st), do: "f32"
  defp rty(:wbool, _st), do: "bool"
  defp rty({:buf, k}, st) when k in [:u8, :u32, :u64, :i64], do: "::std::vec::Vec<#{rty(k, st)}>"
  defp rty({:opt, pay}, st), do: "::std::option::Option<#{rty(pay, st)}>"
  defp rty(:slice, _st), do: g("slice")
  defp rty(:string, _st), do: g("str")
  defp rty(:nat, _st), do: g("Nat")
  defp rty(:unit, _st), do: g("Unit")
  defp rty(:opaque, _st), do: g("Erased")
  defp rty(:never, _st), do: "()"
  defp rty({:pair, _, _}, _st), do: g("Pair")
  defp rty({:stream, _}, _st), do: g("Stream")
  defp rty({:data, "Atom"}, _st), do: g("Atom")
  defp rty({:data, name}, st), do: Map.fetch!(st.types, name)
  defp rty({:data, name, _args}, st), do: rty({:data, name}, st)

  defp data_layouts(book) do
    book
    |> Enum.filter(&(Map.get(&1, :kind) == :data))
    |> Enum.map(fn d ->
      ctors =
        d.ctors
        |> Enum.with_index()
        |> Enum.map(fn {ctor, tag} ->
          %{name: ctor.name, tag: tag, fields: ctor_fields(book, ctor.name)}
        end)

      %{name: d.name, layout: {:data, d.name}, constructors: ctors}
    end)
  end

  defp ctor_fields(book, cname) do
    case find_ctor(book, cname) do
      nil ->
        []

      ctor ->
        telescope(ctor.type)
        |> Enum.flat_map(fn
          {:erased, _, _} -> []
          {_, a, _} -> [type_layout(book, a)]
        end)
    end
  end

  defp type_layout(_book, :nat), do: :nat
  defp type_layout(_book, :unit), do: :unit
  defp type_layout(_book, :atom), do: {:data, "Atom"}
  defp type_layout(book, {:stream, a}), do: {:stream, type_layout(book, a)}

  defp type_layout(book, {:var, name}) do
    if data?(book, name) do
      {:data, name}
    else
      case Muro.IR.buf_alias_layout_in(book, {:var, name}) do
        {:ok, lay} -> lay
        :none -> :opaque
      end
    end
  end

  defp type_layout(book, {:def, name}), do: type_layout(book, {:var, name})

  defp type_layout(book, {:app, _, _} = t) do
    {head, args} = app_spine(t, [])

    case head do
      {tag, name} when tag in [:var, :def] and is_binary(name) ->
        if data?(book, name) do
          arg_lays = Enum.map(args, &type_layout(book, &1))

          if Enum.any?(arg_lays, &Muro.IR.Check.contains_buf_lay?(&1, %{book: book})) do
            {:data, name, arg_lays}
          else
            {:data, name}
          end
        else
          case Muro.IR.buf_alias_layout_in(book, t) do
            {:ok, lay} -> lay
            :none -> :opaque
          end
        end

      _ ->
        case Muro.IR.buf_alias_layout_in(book, t) do
          {:ok, lay} -> lay
          :none -> :opaque
        end
    end
  end

  defp type_layout(book, {:prod, a, b}) do
    {:pair, type_layout(book, a), type_layout(book, b)}
  end

  defp type_layout(book, {:ann, e, _}), do: type_layout(book, e)
  defp type_layout(_book, :i64), do: :i64
  defp type_layout(_book, :f32ty), do: :f32
  defp type_layout(_book, {:word, {:ty, :u8}, []}), do: :u8
  defp type_layout(_book, {:word, {:ty, :u32}, []}), do: :u32
  defp type_layout(_book, {:word, {:ty, :u64}, []}), do: :u64
  defp type_layout(_book, {:word, :bool, []}), do: :wbool
  defp type_layout(_book, {:word, {:optk, :u8}, []}), do: {:opt, :u8}
  defp type_layout(_book, {:word, {:optk, :u32}, []}), do: {:opt, :u32}
  defp type_layout(_book, {:word, {:optk, :u64}, []}), do: {:opt, :u64}
  defp type_layout(_book, {:word, {:optk, :i64}, []}), do: {:opt, :i64}
  defp type_layout(book, {:word, :opt, [a]}), do: {:opt, type_layout(book, a)}

  defp type_layout(book, {:bufty, _} = t) do
    case Muro.IR.buf_alias_layout_in(book, t) do
      {:ok, lay} -> lay
      :none -> :opaque
    end
  end

  defp type_layout(_book, :bytes), do: :slice
  defp type_layout(_book, :slice), do: :slice
  defp type_layout(_book, :string), do: :string
  defp type_layout(_book, _), do: :opaque

  defp app_spine({:app, f, a}, acc), do: app_spine(f, [a | acc])
  defp app_spine({:ann, t, _}, acc), do: app_spine(t, acc)
  defp app_spine(head, acc), do: {head, acc}

  defp telescope(t), do: telescope(t, [])
  defp telescope({:pi, q, a, x, b}, acc), do: telescope(b, [{q, a, x} | acc])
  defp telescope(_t, acc), do: Enum.reverse(acc)

  defp find_ctor(book, name) do
    Enum.find_value(book, fn
      %{kind: :data, ctors: cs} -> Enum.find(cs, &(&1.name == name))
      _ -> nil
    end)
  end

  defp data?(book, name) do
    Enum.any?(book, &(Map.get(&1, :kind) == :data and &1.name == name))
  end

  defp unboxed_name?(book, name) when is_binary(name) do
    case Enum.find(book, &(Map.get(&1, :kind) == :data and &1.name == name)) do
      nil -> false
      d -> by_value_decl?(d)
    end
  end

  defp unboxed_name?(_book, _name), do: false

  # A declared `unboxed data` type is a value. So is a type whose every
  # constructor has no live field, boxed or not: the value is the tag, a
  # plain `Copy` enum, and no `Arc` is allocated.
  defp by_value_decl?(d), do: Map.get(d, :unboxed) == true or Muro.IR.Rep.enum_data?(d)

  defp enum_name?(book, name) when is_binary(name) do
    case Enum.find(book, &(Map.get(&1, :kind) == :data and &1.name == name)) do
      nil -> false
      d -> Muro.IR.Rep.enum_data?(d)
    end
  end

  defp comparable_lay?(_book, lay, _seen)
       when lay in [:nat, :unit, :u8, :u32, :u64, :i64, :f32, :wbool, :slice, :string, :never],
       do: true

  defp comparable_lay?(_book, {:buf, k}, _seen) when k in [:u8, :u32, :u64, :i64], do: true
  defp comparable_lay?(_book, {:data, "Atom"}, _seen), do: true

  defp comparable_lay?(book, {:opt, pay}, seen), do: comparable_lay?(book, pay, seen)

  # `muro__pair` names both halves, so a pair field is comparable exactly
  # when both halves are. `muro__pair_raw` still compares.
  defp comparable_lay?(book, {:pair, a, b}, seen) do
    comparable_lay?(book, a, seen) and comparable_lay?(book, b, seen)
  end

  defp comparable_lay?(book, {:data, name}, seen) do
    if MapSet.member?(seen, name) do
      true
    else
      comparable_data?(book, name, seen)
    end
  end

  defp comparable_lay?(book, {:data, name, _args}, seen),
    do: comparable_lay?(book, {:data, name}, seen)

  defp comparable_lay?(_book, _lay, _seen), do: false

  defp comparable_data?(book, name, seen) do
    seen = MapSet.put(seen, name)

    case Enum.find(data_decls(book), &(&1.name == name)) do
      nil ->
        false

      d ->
        Enum.all?(d.ctors, fn c ->
          Enum.all?(ctor_fields(book, c.name), &comparable_lay?(book, &1, seen))
        end)
    end
  end

  # A boxed type that reaches itself through a boxed field does not
  # derive `PartialEq` or `Debug`. Those walks, and `Drop`, are emitted
  # as a heap stack. `Debug` also prints each field outside the cycle.
  # The text keeps the longest prefix that fits in 1024 bytes and ends
  # on a character boundary, then `...`. A field of the cycle that stores
  # the cycle inside a pair is walked on that same stack. `Opt` of the
  # type being defined is not strictly positive, so it does not check.
  # A cycle reached only through a pair keeps the derived `Drop`,
  # `PartialEq`, and `Debug`. A cycle that goes out through a boxed
  # field and back only through a pair does too: `direct_boxed_refs`
  # does not follow pairs, so neither type is cyclic in the boxed-ref
  # SCC graph. Unboxed data cannot be recursive.
  defp boxed_derives(book, name) do
    cond do
      cyclic_boxed?(book, name) ->
        "#[derive(::std::clone::Clone)]"

      comparable?(book, {:data, name}) ->
        "#[derive(::std::clone::Clone, ::std::cmp::PartialEq, ::std::fmt::Debug)]"

      true ->
        "#[derive(::std::clone::Clone)]"
    end
  end

  defp unboxed_derives(book, name) do
    copy = if copy_data?(book, name, MapSet.new()), do: ", ::std::marker::Copy", else: ""

    cond do
      enum_name?(book, name) ->
        "#[derive(::std::clone::Clone, ::std::marker::Copy, ::std::cmp::PartialEq, ::std::cmp::Eq, ::std::hash::Hash, ::std::fmt::Debug)]"

      comparable?(book, {:data, name}) ->
        "#[derive(::std::clone::Clone#{copy}, ::std::cmp::PartialEq, ::std::fmt::Debug)]"

      true ->
        "#[derive(::std::clone::Clone#{copy})]"
    end
  end

  # An unboxed value is `Copy` when no field, through nested unboxed data
  # and `Opt`, is a `muro__slice`: the view owns a share of its buffer.
  defp copy_data?(book, name, seen) do
    if MapSet.member?(seen, name) do
      true
    else
      seen = MapSet.put(seen, name)

      case Enum.find(data_decls(book), &(&1.name == name)) do
        nil ->
          true

        d ->
          Enum.all?(d.ctors, fn c ->
            Enum.all?(ctor_fields(book, c.name), &copy_lay?(book, &1, seen))
          end)
      end
    end
  end

  defp copy_lay?(_book, :slice, _seen), do: false
  defp copy_lay?(_book, :string, _seen), do: false
  defp copy_lay?(_book, {:buf, _}, _seen), do: false
  defp copy_lay?(_book, :opaque, _seen), do: false
  defp copy_lay?(_book, {:pair, _, _}, _seen), do: false
  defp copy_lay?(_book, {:stream, _}, _seen), do: false
  defp copy_lay?(_book, {:data, "Atom"}, _seen), do: true
  defp copy_lay?(book, {:opt, a}, seen), do: copy_lay?(book, a, seen)

  defp copy_lay?(book, {:data, name}, seen),
    do: unboxed_name?(book, name) and copy_data?(book, name, seen)

  defp copy_lay?(book, {:data, name, args}, seen) do
    not Muro.IR.Check.contains_buf_lay?({:data, name, args}, %{book: book}) and
      unboxed_name?(book, name) and copy_data?(book, name, seen)
  end

  defp copy_lay?(_book, _lay, _seen), do: true

  defp lookup(env, name) do
    Enum.find_value(env, fn
      {^name, rn, lay} -> {rn, lay}
      _ -> nil
    end)
  end

  defp local(st, base) do
    base = if base in [nil, ""], do: g("s"), else: base
    {name, scope} = Name.bind_n(base, st.n, st.scope)
    {name, %{st | n: st.n + 1, scope: scope}}
  end

  defp fn_body(lines, expr) do
    indent(Enum.join(lines ++ [expr], "\n"), 4)
  end

  defp nest([], expr), do: expr

  defp nest(lines, expr) do
    "{\n#{indent(Enum.join(lines ++ [expr], "\n"), 4)}\n}"
  end

  defp indent(s, n) do
    pad = String.duplicate(" ", n)
    s |> String.split("\n") |> Enum.map_join("\n", &(pad <> &1))
  end

  defp join(parts) do
    parts
    |> Enum.reject(&(&1 == ""))
    |> Enum.join("\n\n")
    |> Kernel.<>("\n")
  end

  defp names_of(book, taken, spell) do
    names = Emit.def_names(book, spell, taken)
    {names, MapSet.union(taken, MapSet.new(Map.values(names)))}
  end

  # A step symbol is generated, so a source spelling cannot be one.
  defp name_steps(steps, taken) do
    Enum.reduce(steps, {%{}, taken}, fn fun, {map, used} ->
      {rn, used} = claim(step_symbol(fun.name), used)
      {Map.put(map, fun.name, rn), used}
    end)
  end

  defp step_symbol("step" <> n) do
    if String.match?(n, ~r/^[0-9]+$/), do: g("step", String.to_integer(n)), else: g("step")
  end

  defp ctor_fn_names(book, taken, spell) do
    Enum.reduce(data_decls(book), {%{}, taken}, fn d, {map, used} ->
      Enum.reduce(d.ctors, {map, used}, fn c, {map, used} ->
        {rn, used} = claim(spell.(c.name), used)
        {Map.put(map, {d.name, c.name}, rn), used}
      end)
    end)
  end

  defp type_names(book, taken, spell) do
    Enum.reduce(data_decls(book), {%{}, taken}, fn d, {map, used} ->
      {rn, used} = claim(spell.(d.name), used)
      {Map.put(map, d.name, rn), used}
    end)
  end

  defp variant_names(book) do
    Enum.reduce(data_decls(book), %{}, fn d, map ->
      {inner, _} =
        Enum.reduce(d.ctors, {%{}, MapSet.new()}, fn c, {acc, used} ->
          {rn, used} = claim(spell(c.name), used)
          {Map.put(acc, {d.name, c.name}, rn), used}
        end)

      Map.merge(map, inner)
    end)
  end

  defp atom_variants(book) do
    {map, _} =
      Enum.reduce(Ast.atoms(book), {%{}, MapSet.new()}, fn name, {map, used} ->
        {rn, used} = claim(spell(name), used)
        {Map.put(map, name, rn), used}
      end)

    map
  end

  defp node_name(dname, st), do: g("node_" <> Map.fetch!(st.types, dname))

  defp data_items(st) do
    Enum.map_join(data_decls(st.book), "\n\n", fn d ->
      cond do
        by_value_decl?(d) ->
          unboxed_data_item(d, st.book, st.types, st.variants, st.ctor_fns, st.file_scope)

        MapSet.member?(st.owned_cyclic, d.name) ->
          owned_boxed_data_item(d, st)

        true ->
          boxed_data_item(d, st.book, st.types, st.variants, st.ctor_fns, st.file_scope)
      end
    end)
  end

  # An unshared recursive boxed type: `Option<Box<muro__node_T>>`.
  # A unique fieldless constructor collapses to `None` with zero heap
  # allocation. `Drop`, `Clone`, and (when comparable) `PartialEq` and
  # `Debug` walk the SCC iteratively on a heap stack, with no `Arc`.
  defp owned_boxed_data_item(d, st) do
    book = st.book
    types = st.types
    variants = st.variants
    ctor_fns = st.ctor_fns
    file_scope = st.file_scope
    type = Map.fetch!(types, d.name)
    node = g("node_" <> type)
    take = g("take_" <> type)
    nil_cname = Map.get(st.collapsed_nil, d.name)
    node_ctors = Enum.reject(d.ctors, &(&1.name == nil_cname))

    variants_txt =
      Enum.map_join(node_ctors, "\n", fn c ->
        v = Map.fetch!(variants, {d.name, c.name})
        fields = ctor_fields(book, c.name)

        if fields == [] do
          "    #{v},"
        else
          tys = Enum.map_join(fields, ", ", &rty(&1, %{types: types}))
          "    #{v}(#{tys}),"
        end
      end)

    ctors =
      Enum.map_join(d.ctors, "\n\n", fn c ->
        fn_name = Map.fetch!(ctor_fns, {d.name, c.name})
        v = Map.fetch!(variants, {d.name, c.name})
        fields = ctor_fields(book, c.name)

        if c.name == nil_cname do
          "pub fn #{fn_name}() -> #{type} {\n    #{type}(::std::option::Option::None)\n}"
        else
          {bound, _} =
            fields
            |> Enum.with_index()
            |> Enum.map_reduce(file_scope, fn {lay, i}, scope ->
              {rn, scope} = Name.bind(g("a", i), scope)
              {{rn, lay}, scope}
            end)

          args =
            Enum.map_join(bound, ", ", fn {rn, lay} -> "#{rn}: #{rty(lay, %{types: types})}" end)

          build =
            if fields == [] do
              "#{node}::#{v}"
            else
              inner = Enum.map_join(bound, ", ", fn {rn, _lay} -> rn end)
              "#{node}::#{v}(#{inner})"
            end

          "pub fn #{fn_name}(#{args}) -> #{type} {\n    #{type}(::std::option::Option::Some(::std::boxed::Box::new(#{build})))\n}"
        end
      end)

    hole = if MapSet.member?(st.reused_types, d.name), do: "\n    #{g("hole")},", else: ""

    dname = d.name

    walks =
      case Map.get(st.scc_map, dname) do
        [^dname | _] -> owned_cycle_walks(dname, st)
        _ -> ""
      end

    """
    pub struct #{type}(::std::option::Option<::std::boxed::Box<#{node}>>);
    enum #{node} {
    #{variants_txt}#{hole}
    }

    fn #{take}(mut #{g("x")}: #{type}) -> ::std::option::Option<::std::boxed::Box<#{node}>> {
        #{g("x")}.0.take()
    }

    #{ctors}
    #{walks}
    """
    |> String.trim()
  end

  defp all_cyclic_sccs(book) do
    graph = boxed_graph(book)

    graph
    |> sccs()
    |> Enum.filter(&nontrivial_scc?(&1, graph))
    |> Enum.map(&in_book_order(book, &1))
  end

  defp scc_map_of(cyclic_sccs) do
    Enum.reduce(cyclic_sccs, %{}, fn scc, acc ->
      Enum.reduce(scc, acc, &Map.put(&2, &1, scc))
    end)
  end

  # Determine which cyclic boxed SCCs are never cloned or shared by any run
  # in `funs`. An SCC stays `Arc` if any layout that transitively reaches it
  # is cloned (a binder read more than once, a stream seed or capture, or a
  # non-Copy, non-borrowed `sliceFold` capture), or if the SCC is erased to
  # `:opaque` while any `:opaque`-carrying value is cloned.
  defp owned_cyclic_types(_book, _funs, [], _borrows, _fold_steps, _step_ids), do: MapSet.new()

  defp owned_cyclic_types(book, funs, cyclic_sccs, borrows, fold_steps, step_ids) do
    fun_map = Map.new(funs, fn f -> {f.name, f} end)

    {cloned, erased} =
      Enum.reduce(funs, {MapSet.new(), MapSet.new()}, fn fun, {cloned, erased} ->
        if Muro.Emit.NatPrim.op_of(fun.name, book) != :error and
             not MapSet.member?(step_ids, fun) and Map.get(fun, :fold) != true do
          {cloned, erased}
        else
          uses = use_counts(fun.body)
          borrowed = fun_borrowed_names(fun, borrows, fold_steps, step_ids)
          env = Map.new(fun.params, fn p -> {IR.param_name(p), IR.param_lay(p)} end)

          ctx = %{
            book: book,
            funs: fun_map,
            uses: uses,
            borrowed: borrowed,
            fold_steps: fold_steps,
            step_ids: step_ids
          }

          {body_lay, cloned, erased} = collect_sharing(fun.body, env, ctx, cloned, erased)
          erased = note_coercion(body_lay, fun.ret, erased)
          {cloned, erased}
        end
      end)

    opaque_cloned? = Enum.any?(cloned, &contains_opaque?(book, &1, MapSet.new()))

    Enum.reduce(cyclic_sccs, MapSet.new(), fn scc, acc ->
      shared? =
        Enum.any?(cloned, &contains_scc?(book, &1, scc, MapSet.new())) or
          (opaque_cloned? and Enum.any?(erased, &contains_scc?(book, &1, scc, MapSet.new())))

      if shared? do
        acc
      else
        Enum.reduce(scc, acc, &MapSet.put(&2, &1))
      end
    end)
  end

  defp fun_borrowed_names(fun, borrows, fold_steps, step_ids) do
    flags =
      if MapSet.member?(step_ids, fun) do
        borrowed_params(fun, %{step_ids: step_ids, fold_steps: fold_steps})
      else
        Map.get(borrows, fun.name, List.duplicate(false, length(fun.params)))
      end

    fun.params
    |> Enum.zip(flags)
    |> Enum.flat_map(fn {p, by_ref} -> if by_ref, do: [IR.param_name(p)], else: [] end)
    |> MapSet.new()
  end

  defp collect_sharing({:var, name}, env, ctx, cloned, erased) do
    lay = Map.get(env, name, :opaque)

    cloned =
      if not copy_value?(lay, %{book: ctx.book}) and
           not Muro.IR.Check.contains_buf_lay?(lay, %{book: ctx.book}) and
           (MapSet.member?(ctx.borrowed, name) or Map.get(ctx.uses, name, 2) > 1) do
        MapSet.put(cloned, lay)
      else
        cloned
      end

    {lay, cloned, erased}
  end

  defp collect_sharing(:ze, _env, _ctx, cloned, erased), do: {:nat, cloned, erased}
  defp collect_sharing({:nat, _}, _env, _ctx, cloned, erased), do: {:nat, cloned, erased}
  defp collect_sharing(:tt, _env, _ctx, cloned, erased), do: {:unit, cloned, erased}
  defp collect_sharing(:abort, _env, _ctx, cloned, erased), do: {:never, cloned, erased}
  defp collect_sharing({:byt, _}, _env, _ctx, cloned, erased), do: {:slice, cloned, erased}
  defp collect_sharing({:str, _}, _env, _ctx, cloned, erased), do: {:string, cloned, erased}

  defp collect_sharing({:con, "Atom", _name, []}, _env, _ctx, cloned, erased),
    do: {{:data, "Atom"}, cloned, erased}

  defp collect_sharing({:su, u}, env, ctx, cloned, erased) do
    {ulay, cloned, erased} = collect_sharing(u, env, ctx, cloned, erased)
    {:nat, cloned, note_coercion(ulay, :nat, erased)}
  end

  defp collect_sharing({:call, name, args}, env, ctx, cloned, erased) do
    {arg_lays, cloned, erased} = collect_sharing_list(args, env, ctx, cloned, erased)

    case Map.get(ctx.funs, name) do
      nil ->
        {:opaque, cloned, erased}

      callee ->
        param_lays = Enum.map(callee.params, &IR.param_lay/1)

        erased =
          Enum.zip(arg_lays, param_lays)
          |> Enum.reduce(erased, fn {from, to}, acc -> note_coercion(from, to, acc) end)

        {callee.ret, cloned, erased}
    end
  end

  defp collect_sharing({:con, dname, cname, args}, env, ctx, cloned, erased) do
    {arg_lays, cloned, erased} = collect_sharing_list(args, env, ctx, cloned, erased)
    fields = ctor_fields(ctx.book, cname)

    erased =
      Enum.zip(arg_lays, fields)
      |> Enum.reduce(erased, fn {from, to}, acc -> note_coercion(from, to, acc) end)

    {{:data, dname}, cloned, erased}
  end

  defp collect_sharing({:let, name, :erased, _g, _val, body}, env, ctx, cloned, erased) do
    collect_sharing(body, Map.put(env, name, :opaque), ctx, cloned, erased)
  end

  defp collect_sharing({:let, _name, _lay, _g, val, :abort}, env, ctx, cloned, erased) do
    {_vlay, cloned, erased} = collect_sharing(val, env, ctx, cloned, erased)
    {:never, cloned, erased}
  end

  defp collect_sharing({:let, name, lay, _g, val, body}, env, ctx, cloned, erased) do
    {vlay, cloned, erased} = collect_sharing(val, env, ctx, cloned, erased)
    erased = note_coercion(vlay, lay, erased)
    collect_sharing(body, Map.put(env, name, lay), ctx, cloned, erased)
  end

  defp collect_sharing({:pair, a, b}, env, ctx, cloned, erased) do
    {alay, cloned, erased} = collect_sharing(a, env, ctx, cloned, erased)
    {blay, cloned, erased} = collect_sharing(b, env, ctx, cloned, erased)
    erased = erased |> MapSet.put(alay) |> MapSet.put(blay)
    {{:pair, alay, blay}, cloned, erased}
  end

  defp collect_sharing({:letp, a, b, e, body}, env, ctx, cloned, erased) do
    {elay, cloned, erased} = collect_sharing(e, env, ctx, cloned, erased)
    {la, lb} = pair_halves(elay)
    env1 = env |> Map.put(a, la) |> Map.put(b, lb)
    collect_sharing(body, env1, ctx, cloned, erased)
  end

  defp collect_sharing({:uncons, e}, env, ctx, cloned, erased) do
    {elay, cloned, erased} = collect_sharing(e, env, ctx, cloned, erased)

    cloned =
      case elay do
        {:stream, s} -> cloned |> MapSet.put(s) |> MapSet.put(:opaque)
        other -> cloned |> MapSet.put(other) |> MapSet.put(:opaque)
      end

    {uncons_lay(elay), cloned, erased}
  end

  defp collect_sharing({:stream, seed, caps, step_name}, env, ctx, cloned, erased) do
    {slay, cloned, erased} = collect_sharing(seed, env, ctx, cloned, erased)
    cap_terms = Enum.map(caps, fn {_n, tm} -> tm end)
    {clays, cloned, erased} = collect_sharing_list(cap_terms, env, ctx, cloned, erased)
    cloned = MapSet.put(cloned, slay)
    erased = MapSet.put(erased, slay)

    {cap_lays, seed_lays} =
      case Map.get(ctx.funs, step_name) do
        nil -> {[], []}
        step -> Enum.split(Enum.map(step.params, &IR.param_lay/1), length(caps))
      end

    cloned =
      Enum.reduce(clays ++ cap_lays, cloned, fn lay, acc ->
        if copy_value?(lay, %{book: ctx.book}), do: acc, else: MapSet.put(acc, lay)
      end)

    erased =
      Enum.zip(clays, cap_lays)
      |> Enum.reduce(erased, fn {from, to}, acc -> note_coercion(from, to, acc) end)

    lay =
      case seed_lays do
        [dlay] -> {:stream, dlay}
        _ -> {:stream, slay}
      end

    {lay, cloned, erased}
  end

  defp collect_sharing({:match, scrut, arms}, env, ctx, cloned, erased) when is_list(arms) do
    {slay, cloned, erased} = collect_sharing(scrut, env, ctx, cloned, erased)
    kind = match_kind(slay, arms, ctx.book)
    erased = note_coercion(slay, scrut_lay(kind), erased)

    {arm_lays, cloned, erased} =
      Enum.reduce(arms, {[], cloned, erased}, fn {:arm, cname, binders, body},
                                                 {lays, cloned, erased} ->
        env1 = bind_arm_lays(env, kind, cname, binders, ctx.book)
        {alay, cloned, erased} = collect_sharing(body, env1, ctx, cloned, erased)
        {lays ++ [alay], cloned, erased}
      end)

    target = join_lay(arm_lays)

    erased =
      Enum.reduce(arm_lays, erased, fn alay, acc -> note_coercion(alay, target, acc) end)

    {target, cloned, erased}
  end

  defp collect_sharing({:bfold, step, caps, z, s}, env, ctx, cloned, erased) do
    cap_terms = Enum.map(caps, fn {_n, tm} -> tm end)
    {clays, cloned, erased} = collect_sharing_list(cap_terms, env, ctx, cloned, erased)
    {zlay, cloned, erased} = collect_sharing(z, env, ctx, cloned, erased)
    {_slay, cloned, erased} = collect_sharing(s, env, ctx, cloned, erased)

    borrowed =
      case Map.get(ctx.funs, step) do
        nil ->
          List.duplicate(false, length(clays))

        fun ->
          borrowed_params(fun, %{step_ids: ctx.step_ids, fold_steps: ctx.fold_steps})
          |> Enum.take(length(clays))
      end

    cloned =
      Enum.zip(clays, borrowed)
      |> Enum.reduce(cloned, fn {clay, by_ref}, acc ->
        if by_ref or copy_value?(clay, %{book: ctx.book}), do: acc, else: MapSet.put(acc, clay)
      end)

    {zlay, cloned, erased}
  end

  defp collect_sharing({:wrd, k, op, args}, env, ctx, cloned, erased) do
    {arg_lays, cloned, erased} = collect_sharing_list(args, env, ctx, cloned, erased)
    {word_result_lay(k, op, arg_lays), cloned, erased}
  end

  defp collect_sharing({op, a}, env, ctx, cloned, erased)
       when op in [:blen, :sbytes, :bunc, :slen] do
    {_lay, cloned, erased} = collect_sharing(a, env, ctx, cloned, erased)

    out =
      case op do
        :blen -> :u64
        :sbytes -> :slice
        :bunc -> {:data, "Maybe"}
        :slen -> :nat
      end

    {out, cloned, erased}
  end

  defp collect_sharing({op, a, b}, env, ctx, cloned, erased)
       when op in [:bcat, :beq, :bget, :btil, :baft, :scat, :seq] do
    {_, cloned, erased} = collect_sharing_list([a, b], env, ctx, cloned, erased)

    out =
      case op do
        :bcat -> :slice
        :beq -> :wbool
        :bget -> {:opt, :u8}
        :btil -> :slice
        :baft -> :slice
        :scat -> :string
        :seq -> :wbool
      end

    {out, cloned, erased}
  end

  defp collect_sharing({:bsub, s, off, len}, env, ctx, cloned, erased) do
    {_, cloned, erased} = collect_sharing_list([s, off, len], env, ctx, cloned, erased)
    {:slice, cloned, erased}
  end

  defp collect_sharing({:gfold2, _plan}, _env, _ctx, cloned, erased),
    do: {{:data, "Vec"}, cloned, erased}

  defp collect_sharing({:with_buf, ek, len, init, bname, _g, body}, env, ctx, cloned, erased) do
    {_llay, cloned, erased} = collect_sharing(len, env, ctx, cloned, erased)
    {_ilay, cloned, erased} = collect_sharing(init, env, ctx, cloned, erased)
    collect_sharing(body, Map.put(env, bname, {:buf, ek}), ctx, cloned, erased)
  end

  defp collect_sharing({:buf_len, buf}, env, ctx, cloned, erased) do
    {blay, cloned, erased} = collect_sharing(buf, env, ctx, cloned, erased)
    {{:pair, :u64, blay}, cloned, erased}
  end

  defp collect_sharing({:buf_get, buf, idx}, env, ctx, cloned, erased) do
    {blay, cloned, erased} = collect_sharing(buf, env, ctx, cloned, erased)
    {_ilay, cloned, erased} = collect_sharing(idx, env, ctx, cloned, erased)

    ek =
      case blay do
        {:buf, k} -> k
        _ -> :opaque
      end

    {{:pair, {:opt, ek}, blay}, cloned, erased}
  end

  defp collect_sharing({:buf_set, buf, idx, val}, env, ctx, cloned, erased) do
    {blay, cloned, erased} = collect_sharing(buf, env, ctx, cloned, erased)
    {_ilay, cloned, erased} = collect_sharing(idx, env, ctx, cloned, erased)
    {_vlay, cloned, erased} = collect_sharing(val, env, ctx, cloned, erased)
    {blay, cloned, erased}
  end

  defp collect_sharing({:buf_swap, buf, idx, val}, env, ctx, cloned, erased) do
    {blay, cloned, erased} = collect_sharing(buf, env, ctx, cloned, erased)
    {_ilay, cloned, erased} = collect_sharing(idx, env, ctx, cloned, erased)
    {_vlay, cloned, erased} = collect_sharing(val, env, ctx, cloned, erased)

    ek =
      case blay do
        {:buf, k} -> k
        _ -> :opaque
      end

    {{:pair, {:opt, ek}, blay}, cloned, erased}
  end

  defp collect_sharing(_other, _env, _ctx, cloned, erased), do: {:opaque, cloned, erased}

  defp collect_sharing_list(ts, env, ctx, cloned, erased) do
    Enum.reduce(ts, {[], cloned, erased}, fn t, {lays, cloned, erased} ->
      {lay, cloned, erased} = collect_sharing(t, env, ctx, cloned, erased)
      {lays ++ [lay], cloned, erased}
    end)
  end

  defp word_result_lay(k, {:lit, k, _}, _), do: k
  defp word_result_lay(_k, b, _) when is_boolean(b), do: :wbool
  defp word_result_lay(_k, :none, _), do: {:opt, :opaque}
  defp word_result_lay(k, {:of, k}, _), do: k
  defp word_result_lay(_k, :ton, _), do: :nat

  defp word_result_lay(k, op, _) when op in [:add, :sub, :mul, :and, :or, :xor, :not, :shl, :shr],
    do: k

  defp word_result_lay(_k, op, _) when op in [:eq, :lt, :le], do: :wbool
  defp word_result_lay(k, op, _) when op in [:cadd, :csub, :cmul, :div, :rem], do: {:opt, k}
  defp word_result_lay(k, {:cast, k}, _), do: k
  defp word_result_lay(k, :some, _), do: {:opt, k}
  defp word_result_lay(_k, _op, _), do: :opaque

  defp bind_arm_lays(env, :nat, "suc", [y], _book), do: Map.put(env, y, :nat)
  defp bind_arm_lays(env, {:opt, pay}, "wsome", [y], _book), do: Map.put(env, y, pay)

  defp bind_arm_lays(env, {:data, _dname}, cname, binders, book) do
    fields = ctor_fields(book, cname)

    if length(fields) == length(binders) do
      Enum.zip(binders, fields)
      |> Enum.reduce(env, fn {b, lay}, acc -> Map.put(acc, b, lay) end)
    else
      env
    end
  end

  defp bind_arm_lays(env, _kind, _cname, _binders, _book), do: env

  defp note_coercion(:never, _to, erased), do: erased
  defp note_coercion(:opaque, _to, erased), do: erased

  defp note_coercion(from, to, erased) do
    if norm_lay(from) == norm_lay(to), do: erased, else: MapSet.put(erased, from)
  end

  defp contains_scc?(book, {:opt, inner}, scc, seen), do: contains_scc?(book, inner, scc, seen)

  defp contains_scc?(book, {:pair, a, b}, scc, seen),
    do: contains_scc?(book, a, scc, seen) or contains_scc?(book, b, scc, seen)

  defp contains_scc?(book, {:stream, a}, scc, seen), do: contains_scc?(book, a, scc, seen)

  defp contains_scc?(book, {:data, name, args}, scc, seen) do
    contains_scc?(book, {:data, name}, scc, seen) or
      Enum.any?(args, &contains_scc?(book, &1, scc, seen))
  end

  defp contains_scc?(book, {:data, name}, scc, seen) do
    cond do
      name in scc ->
        true

      MapSet.member?(seen, name) ->
        false

      true ->
        seen = MapSet.put(seen, name)

        case data_by(book, name) do
          nil ->
            false

          d ->
            Enum.any?(d.ctors, fn c ->
              Enum.any?(ctor_fields(book, c.name), &contains_scc?(book, &1, scc, seen))
            end)
        end
    end
  end

  defp contains_scc?(_book, _lay, _scc, _seen), do: false

  defp contains_opaque?(_book, :opaque, _seen), do: true
  defp contains_opaque?(_book, {:stream, _}, _seen), do: true
  defp contains_opaque?(book, {:opt, a}, seen), do: contains_opaque?(book, a, seen)

  defp contains_opaque?(book, {:pair, a, b}, seen),
    do: contains_opaque?(book, a, seen) or contains_opaque?(book, b, seen)

  defp contains_opaque?(book, {:data, name, args}, seen) do
    contains_opaque?(book, {:data, name}, seen) or
      Enum.any?(args, &contains_opaque?(book, &1, seen))
  end

  defp contains_opaque?(book, {:data, name}, seen) do
    if MapSet.member?(seen, name) do
      false
    else
      seen = MapSet.put(seen, name)

      case data_by(book, name) do
        nil ->
          false

        d ->
          Enum.any?(d.ctors, fn c ->
            Enum.any?(ctor_fields(book, c.name), &contains_opaque?(book, &1, seen))
          end)
      end
    end
  end

  defp contains_opaque?(_book, _lay, _seen), do: false

  defp collapsed_nil_map(book, owned_cyclic) do
    Enum.reduce(owned_cyclic, %{}, fn name, acc ->
      case Enum.filter(data_by(book, name).ctors, fn c -> ctor_fields(book, c.name) == [] end) do
        [only] -> Map.put(acc, name, only.name)
        _ -> acc
      end
    end)
  end

  defp find_reused_types(funs, book, owned_cyclic, collapsed_nil, step_ids) do
    if MapSet.size(owned_cyclic) == 0 do
      MapSet.new()
    else
      Enum.reduce(funs, MapSet.new(), fn fun, acc ->
        if Muro.Emit.NatPrim.op_of(fun.name, book) != :error and
             not MapSet.member?(step_ids, fun) and Map.get(fun, :fold) != true do
          acc
        else
          scan_reuse(fun.body, book, owned_cyclic, collapsed_nil, acc)
        end
      end)
    end
  end

  defp scan_reuse({:match, scrut, arms}, book, owned, nil_map, acc) when is_list(arms) do
    acc = scan_reuse(scrut, book, owned, nil_map, acc)

    {arms, acc} =
      case ctor_data(arms, book) do
        nil ->
          {arms, acc}

        dname ->
          if MapSet.member?(owned, dname) do
            nil_cname = Map.get(nil_map, dname)

            {arms2, reused?} =
              Enum.map_reduce(arms, false, fn {:arm, cname, binders, body}, hit ->
                if cname == nil_cname do
                  {{:arm, cname, binders, body}, hit}
                else
                  {body2, u} = place_reuse(body, dname, :box, nil_cname)
                  {{:arm, cname, binders, body2}, hit or u}
                end
              end)

            {arms2, if(reused?, do: MapSet.put(acc, dname), else: acc)}
          else
            {arms, acc}
          end
      end

    Enum.reduce(arms, acc, fn {:arm, _c, _bs, body}, acc ->
      scan_reuse(body, book, owned, nil_map, acc)
    end)
  end

  defp scan_reuse(t, book, owned, nil_map, acc) when is_tuple(t),
    do: scan_reuse(Tuple.to_list(t), book, owned, nil_map, acc)

  defp scan_reuse(t, book, owned, nil_map, acc) when is_list(t),
    do: Enum.reduce(t, acc, &scan_reuse(&1, book, owned, nil_map, &2))

  defp scan_reuse(_t, _book, _owned, _nil_map, acc), do: acc

  defp owned_cycle_walks(leader, st) do
    scc = Map.fetch!(st.scc_map, leader)
    eq? = Enum.all?(scc, &comparable?(st.book, {:data, &1}))

    [
      owned_drop_walk(scc, st),
      owned_clone_walk(scc, st),
      if(eq?, do: owned_eq_walk(scc, st), else: ""),
      if(eq?, do: owned_fmt_walk(scc, st), else: "")
    ]
    |> Enum.reject(&(&1 == ""))
    |> Enum.join("\n\n")
  end

  defp owned_drop_walk(scc, st) do
    types = st.types
    leader = hd(scc)
    frame = g("drop_frame_" <> rust_type(types, leader))
    fun = g("drop_" <> rust_type(types, leader))

    enum_vars =
      Enum.map_join(scc, "\n", fn name ->
        "    #{rust_type(types, name)}(::std::boxed::Box<#{node_of(types, name)}>),"
      end)

    arms = Enum.map_join(scc, "\n", &owned_drop_frame_arm(&1, scc, frame, st))
    has_stack? = String.contains?(arms, "stack.push(")

    impls =
      Enum.map_join(scc, "\n\n", fn name ->
        type = rust_type(types, name)

        """
        impl ::std::ops::Drop for #{type} {
            fn drop(&mut self) {
                if let ::std::option::Option::Some(n) = self.0.take() {
                    #{fun}(#{frame}::#{type}(n));
                }
            }
        }
        """
        |> String.trim()
      end)

    loop_fn =
      if has_stack? do
        """
        fn #{fun}(start: #{frame}) {
            let mut stack = ::std::vec::Vec::<#{frame}>::new();
            let mut cur = start;
            loop {
                match cur {
        #{indent(arms, 12)}
                }
                match stack.pop() {
                    ::std::option::Option::Some(next) => cur = next,
                    ::std::option::Option::None => return,
                }
            }
        }
        """
        |> String.trim()
      else
        """
        fn #{fun}(start: #{frame}) {
            let mut cur = start;
            loop {
                match cur {
        #{indent(arms, 12)}
                }
                return;
            }
        }
        """
        |> String.trim()
      end

    """
    // This cycle is walked on a heap stack. A derived impl would take one call per node.
    enum #{frame} {
    #{enum_vars}
    }

    #{loop_fn}

    #{impls}
    """
    |> String.trim()
  end

  defp owned_drop_frame_arm(name, scc, frame, st) do
    book = st.book
    types = st.types
    variants = st.variants
    type = rust_type(types, name)
    node = node_of(types, name)
    d = data_by(book, name)
    nil_cname = Map.get(st.collapsed_nil, name)
    node_ctors = Enum.reject(d.ctors, &(&1.name == nil_cname))

    ctor_arms =
      Enum.map(node_ctors, fn c ->
        fields = ctor_fields(book, c.name)
        variant = Map.fetch!(variants, {name, c.name})
        pat = drop_pat(node, variant, fields, scc)
        body = owned_drop_body(fields, scc, types, frame)
        "    #{pat} => {\n#{body}    }"
      end)

    hole_arm =
      if MapSet.member?(st.reused_types, name) do
        ["    #{node}::#{g("hole")} => {}"]
      else
        []
      end

    inner = Enum.join(ctor_arms ++ hole_arm, "\n")

    """
    #{frame}::#{type}(n) => {
        match *n {
    #{inner}
        }
    }
    """
    |> String.trim()
  end

  defp owned_drop_body(fields, scc, types, frame) do
    scc_fields =
      fields
      |> Enum.with_index()
      |> Enum.filter(fn {lay, _i} -> reaches_scc?(lay, scc) end)

    {push_fields, tail_field} =
      case List.last(scc_fields) do
        {{:data, target}, idx} ->
          if target in scc do
            {Enum.drop(scc_fields, -1), {target, idx}}
          else
            {scc_fields, nil}
          end

        _ ->
          {scc_fields, nil}
      end

    push_lines =
      Enum.map(push_fields, fn {lay, i} ->
        owned_drop_known(lay, g("a", i), scc, types, frame)
      end)

    tail_lines =
      case tail_field do
        nil ->
          []

        {target, idx} ->
          var = g("a", idx)
          rust = rust_type(types, target)

          [
            """
            if let ::std::option::Option::Some(next) = #{var}.0.take() {
                cur = #{frame}::#{rust}(next);
                continue;
            }
            """
            |> String.trim()
          ]
      end

    lines = push_lines ++ tail_lines

    case lines do
      [] -> ""
      _ -> Enum.map_join(lines, "\n", &indent(&1, 8)) <> "\n"
    end
  end

  defp owned_drop_known(lay, var, scc, types, frame) do
    {opts, core} = peel_opts(lay)
    inner = owned_drop_core(core, var, scc, types, frame)
    wrap_opts_drop(opts, var, inner)
  end

  defp owned_drop_core({:data, name}, var, scc, types, frame) do
    if name in scc do
      rust = rust_type(types, name)

      """
      if let ::std::option::Option::Some(next) = #{var}.0.take() {
          stack.push(#{frame}::#{rust}(next));
      }
      """
      |> String.trim()
    else
      ""
    end
  end

  defp owned_drop_core({:pair, x, y}, var, scc, types, frame) do
    [x, y]
    |> Enum.with_index()
    |> Enum.map(fn {lay, i} ->
      slot = if i == 0, do: "l", else: "r"
      owned_drop_component(lay, "#{var}.#{i}", "#{var}#{slot}", scc, types, frame)
    end)
    |> Enum.reject(&(&1 == ""))
    |> Enum.join("\n")
  end

  defp owned_drop_core(_core, _var, _scc, _types, _frame), do: ""

  defp owned_drop_component(lay, expr, bind, scc, types, frame) do
    if reaches_scc?(lay, scc) do
      rust = rty(lay, %{types: types})
      {opts, _} = peel_opts(lay)
      owned = if opts == 0, do: "mut #{bind}", else: bind
      inner = owned_drop_known(lay, bind, scc, types, frame)

      """
      {
          let #{bind}_slot: ::std::sync::Arc<dyn ::std::any::Any + ::std::marker::Send + ::std::marker::Sync> = ::std::sync::Arc::new(());
          let #{bind}_payload = ::std::mem::replace(&mut #{expr}.0, #{bind}_slot);
          match ::std::sync::Arc::downcast::<#{rust}>(#{bind}_payload) {
              ::std::result::Result::Ok(#{bind}_rc) => {
                  if ::std::sync::Arc::strong_count(&#{bind}_rc) == 1 {
                      match ::std::sync::Arc::try_unwrap(#{bind}_rc) {
                          ::std::result::Result::Ok(#{owned}) => {
                              #{inner}
                          }
                          ::std::result::Result::Err(_) => {}
                      }
                  }
              }
              ::std::result::Result::Err(#{bind}_payload) => {
                  ::std::mem::drop(#{bind}_payload);
              }
          }
      }
      """
      |> String.trim()
    else
      ""
    end
  end

  # Iterative deep clone for an unshared cyclic SCC so cloning deep values
  # stays stack-safe even on a small thread stack.
  defp owned_clone_walk(scc, st) do
    book = st.book
    types = st.types
    variants = st.variants
    leader = hd(scc)
    val_enum = g("clone_val_" <> rust_type(types, leader))
    task_enum = g("clone_task_" <> rust_type(types, leader))
    fun = g("clone_" <> rust_type(types, leader))
    scc_idx = scc |> Enum.with_index() |> Map.new()

    val_vars =
      scc
      |> Enum.with_index()
      |> Enum.map_join("\n", fn {name, i} -> "    V#{i}(#{rust_type(types, name)})," end)

    visit_vars =
      scc
      |> Enum.with_index()
      |> Enum.map_join("\n", fn {name, i} -> "    V#{i}(&'a #{rust_type(types, name)})," end)

    {builds, _next_bi} =
      Enum.reduce(scc, {[], 0}, fn name, {acc, bi} ->
        d = data_by(book, name)
        nil_cname = Map.get(st.collapsed_nil, name)
        node_ctors = Enum.reject(d.ctors, &(&1.name == nil_cname))

        Enum.reduce(node_ctors, {acc, bi}, fn c, {acc, bi} ->
          fields = ctor_fields(book, c.name)

          classified =
            Enum.with_index(fields)
            |> Enum.map(fn {lay, i} -> {i, lay, classify_clone_field(lay, scc_idx)} end)

          has_child? = Enum.any?(classified, fn {_, _, kind} -> kind != :leaf end)

          if has_child? do
            {acc ++ [%{bi: bi, name: name, cname: c.name, fields: classified}], bi + 1}
          else
            {acc, bi}
          end
        end)
      end)

    build_map = Map.new(builds, fn b -> {{b.name, b.cname}, b} end)

    build_vars =
      Enum.map_join(builds, "\n", fn b ->
        payload_tys =
          Enum.flat_map(b.fields, fn
            {_i, lay, :leaf} -> [rty(lay, %{types: types})]
            {_i, _lay, {:opt_child, _opts, _ti}} -> ["::std::primitive::u8"]
            {_i, _lay, {:direct, _ti}} -> []
          end)

        if payload_tys == [] do
          "    B#{b.bi},"
        else
          "    B#{b.bi}(#{Enum.join(payload_tys, ", ")}),"
        end
      end)

    visit_arms =
      scc
      |> Enum.with_index()
      |> Enum.map_join("\n", fn {name, ti} ->
        owned_clone_visit_arm(name, ti, build_map, val_enum, task_enum, st)
      end)

    build_arms =
      Enum.map_join(builds, "\n", fn b ->
        ti = Map.fetch!(scc_idx, b.name)
        owned_clone_build_arm(b, ti, val_enum, task_enum, types, variants)
      end)

    all_vars =
      [visit_vars, build_vars]
      |> Enum.reject(&(&1 == ""))
      |> Enum.join("\n")

    all_arms =
      [visit_arms, build_arms]
      |> Enum.reject(&(&1 == ""))
      |> Enum.join("\n")

    impls =
      scc
      |> Enum.with_index()
      |> Enum.map_join("\n\n", fn {name, ti} ->
        type = rust_type(types, name)

        extract =
          if length(scc) == 1 do
            "let #{val_enum}::V#{ti}(v) = #{fun}(#{task_enum}::V#{ti}(self));\n        v"
          else
            """
            match #{fun}(#{task_enum}::V#{ti}(self)) {
                #{val_enum}::V#{ti}(v) => v,
                _ => ::std::process::abort(),
            }
            """
            |> String.trim()
            |> indent(8)
            |> String.trim_leading()
          end

        """
        impl ::std::clone::Clone for #{type} {
            fn clone(&self) -> Self {
                #{extract}
            }
        }
        """
        |> String.trim()
      end)

    """
    enum #{val_enum} {
    #{val_vars}
    }

    enum #{task_enum}<'a> {
    #{all_vars}
    }

    fn #{fun}<'a>(start: #{task_enum}<'a>) -> #{val_enum} {
        let mut tasks = ::std::vec::Vec::<#{task_enum}<'a>>::new();
        let mut vals = ::std::vec::Vec::<#{val_enum}>::new();
        tasks.push(start);
        while let ::std::option::Option::Some(task) = tasks.pop() {
            match task {
    #{indent(all_arms, 12)}
            }
        }
        match vals.pop() {
            ::std::option::Option::Some(v) => v,
            ::std::option::Option::None => ::std::process::abort(),
        }
    }

    #{impls}
    """
    |> String.trim()
  end

  defp classify_clone_field(lay, scc_idx) do
    {opts, core} = peel_opts(lay)

    case core do
      {:data, target} ->
        case Map.fetch(scc_idx, target) do
          {:ok, ti} -> if opts == 0, do: {:direct, ti}, else: {:opt_child, opts, ti}
          :error -> :leaf
        end

      _ ->
        :leaf
    end
  end

  defp owned_clone_visit_arm(name, ti, build_map, val_enum, task_enum, st) do
    book = st.book
    types = st.types
    variants = st.variants
    type = rust_type(types, name)
    node = node_of(types, name)
    d = data_by(book, name)
    nil_cname = Map.get(st.collapsed_nil, name)
    node_ctors = Enum.reject(d.ctors, &(&1.name == nil_cname))

    none_rhs =
      if nil_cname != nil do
        "vals.push(#{val_enum}::V#{ti}(#{type}(::std::option::Option::None)));"
      else
        "::std::process::abort()"
      end

    ctor_arms =
      Enum.map(node_ctors, fn c ->
        fields = ctor_fields(book, c.name)
        variant = Map.fetch!(variants, {name, c.name})
        pat = fmt_pat(node, variant, fields)

        case Map.get(build_map, {name, c.name}) do
          nil ->
            build =
              if fields == [] do
                "#{node}::#{variant}"
              else
                cloned_args =
                  Enum.map_join(0..(length(fields) - 1), ", ", &"#{g("a", &1)}.clone()")

                "#{node}::#{variant}(#{cloned_args})"
              end

            "    #{pat} => {\n        vals.push(#{val_enum}::V#{ti}(#{type}(::std::option::Option::Some(::std::boxed::Box::new(#{build})))));\n    }"

          b ->
            peel_lines =
              Enum.flat_map(b.fields, fn
                {i, _lay, {:opt_child, opts, _child_ti}} ->
                  var = g("a", i)
                  ["let (d_#{i}, opt_#{i}) = #{peel_opt_clone(opts, var, 0)};"]

                _ ->
                  []
              end)

            payload_exprs =
              Enum.flat_map(b.fields, fn
                {i, _lay, :leaf} -> ["#{g("a", i)}.clone()"]
                {i, _lay, {:opt_child, _opts, _child_ti}} -> ["d_#{i}"]
                {_i, _lay, {:direct, _child_ti}} -> []
              end)

            build_task =
              if payload_exprs == [] do
                "#{task_enum}::B#{b.bi}"
              else
                "#{task_enum}::B#{b.bi}(#{Enum.join(payload_exprs, ", ")})"
              end

            push_children =
              Enum.flat_map(b.fields, fn
                {i, _lay, {:direct, child_ti}} ->
                  ["tasks.push(#{task_enum}::V#{child_ti}(#{g("a", i)}));"]

                {i, _lay, {:opt_child, _opts, child_ti}} ->
                  [
                    "if let ::std::option::Option::Some(inner) = opt_#{i} { tasks.push(#{task_enum}::V#{child_ti}(inner)); }"
                  ]

                _ ->
                  []
              end)

            lines = peel_lines ++ ["tasks.push(#{build_task});"] ++ push_children
            body = Enum.map_join(lines, "\n", &indent(&1, 8)) <> "\n"
            "    #{pat} => {\n#{body}    }"
        end
      end)

    hole_arm =
      if MapSet.member?(st.reused_types, name) do
        ["    #{node}::#{g("hole")} => ::std::process::abort(),"]
      else
        []
      end

    inner = Enum.join(ctor_arms ++ hole_arm, "\n")

    """
    #{task_enum}::V#{ti}(n) => {
        match &n.0 {
            ::std::option::Option::None => { #{none_rhs} }
            ::std::option::Option::Some(b) => match &**b {
    #{indent(inner, 8)}
            }
        }
    }
    """
    |> String.trim()
  end

  defp owned_clone_build_arm(b, ti, val_enum, task_enum, types, variants) do
    type = rust_type(types, b.name)
    node = node_of(types, b.name)
    variant = Map.fetch!(variants, {b.name, b.cname})

    pat_binders =
      Enum.flat_map(b.fields, fn
        {i, _lay, :leaf} -> [g("a", i)]
        {i, _lay, {:opt_child, _opts, _child_ti}} -> ["d_#{i}"]
        {_i, _lay, {:direct, _child_ti}} -> []
      end)

    pat =
      if pat_binders == [] do
        "#{task_enum}::B#{b.bi}"
      else
        "#{task_enum}::B#{b.bi}(#{Enum.join(pat_binders, ", ")})"
      end

    pop_lines =
      Enum.flat_map(b.fields, fn
        {i, _lay, {:direct, child_ti}} ->
          [
            "let #{g("a", i)} = match vals.pop() { ::std::option::Option::Some(#{val_enum}::V#{child_ti}(v)) => v, _ => ::std::process::abort() };"
          ]

        {i, _lay, {:opt_child, opts, child_ti}} ->
          pop_val =
            "match vals.pop() { ::std::option::Option::Some(#{val_enum}::V#{child_ti}(v)) => v, _ => ::std::process::abort() }"

          ["let #{g("a", i)} = #{rebuild_opt_clone(opts, "d_#{i}", pop_val)};"]

        _ ->
          []
      end)

    args = Enum.map_join(b.fields, ", ", fn {i, _lay, _kind} -> g("a", i) end)

    push_val =
      "vals.push(#{val_enum}::V#{ti}(#{type}(::std::option::Option::Some(::std::boxed::Box::new(#{node}::#{variant}(#{args}))))));"

    body = Enum.map_join(pop_lines ++ [push_val], "\n", &indent(&1, 4))

    """
    #{pat} => {
    #{body}
    }
    """
    |> String.trim()
  end

  defp peel_opt_clone(0, var, depth), do: "(#{depth}u8, ::std::option::Option::Some(#{var}))"

  defp peel_opt_clone(n, var, depth) do
    inner = peel_opt_clone(n - 1, "v", depth + 1)

    "match #{var} { ::std::option::Option::Some(v) => #{inner}, ::std::option::Option::None => (#{depth}u8, ::std::option::Option::None) }"
  end

  defp rebuild_opt_clone(1, d_var, pop_val) do
    "if #{d_var} == 1u8 { ::std::option::Option::Some(#{pop_val}) } else { ::std::option::Option::None }"
  end

  defp rebuild_opt_clone(opts, d_var, pop_val) when opts > 1 do
    full = wrap_some_expr(opts, pop_val)

    arms =
      ["#{opts}u8 => #{full}"] ++
        Enum.map((opts - 1)..1//-1, fn d ->
          "#{d}u8 => #{wrap_some_expr(d, "::std::option::Option::None")}"
        end) ++ ["_ => ::std::option::Option::None"]

    "match #{d_var} { #{Enum.join(arms, ", ")} }"
  end

  defp wrap_some_expr(0, expr), do: expr
  defp wrap_some_expr(n, expr), do: "::std::option::Option::Some(#{wrap_some_expr(n - 1, expr)})"

  defp owned_eq_walk(scc, st) do
    types = st.types
    leader = hd(scc)
    frame = g("eq_frame_" <> rust_type(types, leader))
    fun = g("eq_" <> rust_type(types, leader))

    enum_vars =
      Enum.map_join(scc, "\n", fn name ->
        t = rust_type(types, name)
        "    #{t}(&'a #{t}, &'a #{t}),"
      end)

    arms = Enum.map_join(scc, "\n", &owned_eq_frame_arm(&1, scc, frame, st))
    has_stack? = String.contains?(arms, "stack.push(")

    impls =
      Enum.map_join(scc, "\n\n", fn name ->
        type = rust_type(types, name)

        """
        impl ::std::cmp::PartialEq for #{type} {
            fn eq(&self, other: &Self) -> bool {
                #{fun}(#{frame}::#{type}(self, other))
            }
        }
        """
        |> String.trim()
      end)

    loop_fn =
      if has_stack? do
        """
        fn #{fun}<'a>(start: #{frame}<'a>) -> bool {
            let mut stack = ::std::vec::Vec::<#{frame}<'a>>::new();
            let mut cur = start;
            loop {
                match cur {
        #{indent(arms, 12)}
                }
                match stack.pop() {
                    ::std::option::Option::Some(next) => cur = next,
                    ::std::option::Option::None => return true,
                }
            }
        }
        """
        |> String.trim()
      else
        """
        fn #{fun}<'a>(start: #{frame}<'a>) -> bool {
            let mut cur = start;
            loop {
                match cur {
        #{indent(arms, 12)}
                }
                return true;
            }
        }
        """
        |> String.trim()
      end

    """
    // Unshared recursive data is compared iteratively by reference.
    enum #{frame}<'a> {
    #{enum_vars}
    }

    #{loop_fn}

    #{impls}
    """
    |> String.trim()
  end

  defp owned_eq_frame_arm(name, scc, frame, st) do
    book = st.book
    types = st.types
    variants = st.variants
    type = rust_type(types, name)
    node = node_of(types, name)
    d = data_by(book, name)
    nil_cname = Map.get(st.collapsed_nil, name)
    node_ctors = Enum.reject(d.ctors, &(&1.name == nil_cname))

    total_variants =
      length(node_ctors) + if(MapSet.member?(st.reused_types, name), do: 1, else: 0)

    ctor_arms =
      Enum.map(node_ctors, fn c ->
        fields = ctor_fields(book, c.name)
        variant = Map.fetch!(variants, {name, c.name})
        left = eq_pat(node, variant, fields, "a")
        right = eq_pat(node, variant, fields, "b")
        body = owned_eq_body(fields, scc, types, frame)
        "    (#{left}, #{right}) => {\n#{body}    }"
      end)

    fallback = if total_variants > 1, do: ["    _ => return false,"], else: []
    inner = Enum.join(ctor_arms ++ fallback, "\n")

    """
    #{frame}::#{type}(a, b) => {
        match (&a.0, &b.0) {
            (::std::option::Option::None, ::std::option::Option::None) => {}
            (::std::option::Option::Some(a), ::std::option::Option::Some(b)) => {
                match (&**a, &**b) {
    #{indent(inner, 8)}
                }
            }
            _ => return false,
        }
    }
    """
    |> String.trim()
  end

  defp owned_eq_body(fields, scc, types, frame) do
    indexed = Enum.with_index(fields)

    {scc_fields, non_scc_fields} =
      Enum.split_with(indexed, fn {lay, _i} -> reaches_scc?(lay, scc) end)

    non_scc_lines =
      Enum.map(non_scc_fields, fn {_lay, i} ->
        "if #{g("a", i)} != #{g("b", i)} { return false; }"
      end)

    {push_fields, tail_field} =
      case List.last(scc_fields) do
        {{:data, target}, idx} ->
          if target in scc do
            {Enum.drop(scc_fields, -1), {target, idx}}
          else
            {scc_fields, nil}
          end

        _ ->
          {scc_fields, nil}
      end

    push_lines =
      Enum.map(push_fields, fn {lay, i} ->
        owned_eq_known(lay, g("a", i), g("b", i), scc, types, frame)
      end)

    tail_lines =
      case tail_field do
        nil ->
          []

        {target, idx} ->
          [
            "cur = #{frame}::#{rust_type(types, target)}(#{g("a", idx)}, #{g("b", idx)});\ncontinue;"
          ]
      end

    lines = non_scc_lines ++ push_lines ++ tail_lines

    case lines do
      [] -> ""
      _ -> Enum.map_join(lines, "\n", &indent(&1, 8)) <> "\n"
    end
  end

  defp owned_eq_known(lay, an, bn, scc, types, frame) do
    {opts, core} = peel_opts(lay)

    inner =
      case core do
        {:data, name} ->
          if name in scc do
            "stack.push(#{frame}::#{rust_type(types, name)}(#{an}, #{bn}));"
          else
            "if #{an} != #{bn} { return false; }"
          end

        {:pair, x, y} ->
          owned_eq_pair(x, y, an, bn, scc, types, frame)

        _ ->
          "if #{an} != #{bn} { return false; }"
      end

    wrap_opts_eq(opts, an, bn, inner)
  end

  defp owned_eq_pair(x, y, an, bn, scc, types, frame) do
    left = owned_eq_component(x, "#{an}.0", "#{bn}.0", "#{an}l", "#{bn}l", scc, types, frame)
    right = owned_eq_component(y, "#{an}.1", "#{bn}.1", "#{an}r", "#{bn}r", scc, types, frame)
    left <> "\n" <> right
  end

  defp owned_eq_component(lay, a_expr, b_expr, an, bn, scc, types, frame) do
    if reaches_scc?(lay, scc) do
      rust = rty(lay, %{types: types})
      inner = owned_eq_known(lay, an, bn, scc, types, frame)

      """
      match (
          #{a_expr}.0.downcast_ref::<#{rust}>(),
          #{b_expr}.0.downcast_ref::<#{rust}>(),
      ) {
          (::std::option::Option::Some(#{an}), ::std::option::Option::Some(#{bn})) => {
              #{inner}
          }
          _ => {
              if !#{g("erased_same")}(&#{a_expr}, &#{b_expr}) { return false; }
          }
      }
      """
      |> String.trim()
    else
      "if !#{g("erased_same")}(&#{a_expr}, &#{b_expr}) { return false; }"
    end
  end

  defp owned_fmt_walk(scc, st) do
    types = st.types
    leader = hd(scc)
    frame = g("fmt_frame_" <> rust_type(types, leader))
    job = g("fmt_job_" <> rust_type(types, leader))
    fun = g("fmt_" <> rust_type(types, leader))
    keep = g("fmt_keep_" <> rust_type(types, leader))

    enum_vars =
      Enum.map_join(scc, "\n", fn name ->
        t = rust_type(types, name)
        "    #{t}(&'a #{t}),"
      end)

    arms = Enum.map_join(scc, "\n", &owned_fmt_frame_arm(&1, scc, frame, job, st))

    impls =
      Enum.map_join(scc, "\n\n", fn name ->
        type = rust_type(types, name)

        """
        impl ::std::fmt::Debug for #{type} {
            fn fmt(&self, f: &mut ::std::fmt::Formatter<'_>) -> ::std::fmt::Result {
                let mut body = ::std::string::String::new();
                let k = #{fun}(#{frame}::#{type}(self), &mut body);
                ::std::write!(f, "#{type}({}: {})", k, body)
            }
        }
        """
        |> String.trim()
      end)

    """
    // The cycle is walked on a heap stack by reference.
    enum #{frame}<'a> {
    #{enum_vars}
    }

    enum #{job}<'a> {
        Node(#{frame}<'a>),
        Text(&'static str),
        Owned(::std::boxed::Box<dyn ::std::ops::FnOnce() -> ::std::string::String + 'a>),
    }

    fn #{keep}(out: &mut ::std::string::String, stopped: &mut bool, s: &str) {
        if *stopped {
            return;
        }
        let room = 1024usize.saturating_sub(out.len());
        if s.len() <= room {
            out.push_str(s);
        } else {
            let mut end = room;
            while end > 0 && !s.is_char_boundary(end) {
                end -= 1;
            }
            if end > 0 {
                out.push_str(&s[..end]);
            }
            out.push_str("...");
            *stopped = true;
        }
    }

    fn #{fun}<'a>(start: #{frame}<'a>, out: &mut ::std::string::String) -> ::std::primitive::u64 {
        let mut stack = ::std::vec::Vec::<#{job}<'a>>::new();
        stack.push(#{job}::Node(start));
        let mut stopped = false;
        let mut k: ::std::primitive::u64 = 0;
        loop {
            let job = match stack.pop() {
                ::std::option::Option::Some(job) => job,
                ::std::option::Option::None => return k,
            };
            match job {
                #{job}::Text(s) => #{keep}(out, &mut stopped, s),
                #{job}::Owned(render) => {
                    if !stopped {
                        let rendered = render();
                        #{keep}(out, &mut stopped, &rendered);
                    }
                }
                #{job}::Node(kept) => {
                    match kept {
    #{indent(arms, 20)}
                    }
                }
            }
        }
    }

    #{impls}
    """
    |> String.trim()
  end

  defp owned_fmt_frame_arm(name, scc, frame, job, st) do
    book = st.book
    types = st.types
    variants = st.variants
    type = rust_type(types, name)
    node = node_of(types, name)
    d = data_by(book, name)
    nil_cname = Map.get(st.collapsed_nil, name)
    node_ctors = Enum.reject(d.ctors, &(&1.name == nil_cname))

    none_text =
      if nil_cname != nil do
        "#{type}::#{Map.fetch!(variants, {name, nil_cname})}"
      else
        "#{type}::#{g("hole")}"
      end

    ctor_arms =
      Enum.map(node_ctors, fn c ->
        fields = ctor_fields(book, c.name)
        variant = Map.fetch!(variants, {name, c.name})
        pat = fmt_pat(node, variant, fields)
        body = owned_fmt_ctor_push(type, variant, fields, scc, types, frame, job)
        "    #{pat} => {\n#{body}    }"
      end)

    hole_arm =
      if MapSet.member?(st.reused_types, name) do
        hole = g("hole")

        [
          "    #{node}::#{hole} => {\n        stack.push(#{job}::Text(\"#{type}::#{hole}\"));\n    }"
        ]
      else
        []
      end

    inner = Enum.join(ctor_arms ++ hole_arm, "\n")

    """
    #{frame}::#{type}(n) => {
        if k == ::std::primitive::u64::MAX {
            return k;
        }
        k += 1;
        match &n.0 {
            ::std::option::Option::None => {
                stack.push(#{job}::Text("#{none_text}"));
            }
            ::std::option::Option::Some(b) => match &**b {
    #{indent(inner, 8)}
            }
        }
    }
    """
    |> String.trim()
  end

  defp owned_fmt_ctor_push(type, variant, [], _scc, _types, _frame, job) do
    "        stack.push(#{job}::Text(\"#{type}::#{variant}\"));\n"
  end

  defp owned_fmt_ctor_push(type, variant, fields, scc, types, frame, job) do
    field_lines =
      fields
      |> Enum.with_index()
      |> Enum.reverse()
      |> Enum.map(fn {lay, i} -> owned_fmt_field_push(lay, g("a", i), scc, types, frame, job) end)
      |> Enum.intersperse("stack.push(#{job}::Text(\", \"));")

    lines =
      ["stack.push(#{job}::Text(\")\"));"] ++
        field_lines ++
        ["stack.push(#{job}::Text(\"#{type}::#{variant}(\"));"]

    Enum.map_join(lines, "\n", &indent(&1, 8)) <> "\n"
  end

  defp owned_fmt_field_push(lay, var, scc, types, frame, job) do
    if reaches_scc?(lay, scc) do
      owned_fmt_scc(lay, var, scc, types, frame, job)
    else
      owned_fmt_leaf_push(var, job)
    end
  end

  defp owned_fmt_scc(lay, var, scc, types, frame, job) do
    {opts, core} = peel_opts(lay)

    inner =
      case core do
        {:data, name} ->
          "stack.push(#{job}::Node(#{frame}::#{rust_type(types, name)}(#{var})));"

        {:pair, x, y} ->
          owned_fmt_pair(x, y, var, scc, types, frame, job)
      end

    wrap_opts_push(opts, var, inner, job)
  end

  defp owned_fmt_pair(x, y, var, scc, types, frame, job) do
    pair = g("Pair")
    right = owned_fmt_erased(y, "#{var}.1", "#{var}r", scc, types, frame, job)
    left = owned_fmt_erased(x, "#{var}.0", "#{var}l", scc, types, frame, job)

    [
      "stack.push(#{job}::Text(\")\"));",
      right,
      "stack.push(#{job}::Text(\", \"));",
      left,
      "stack.push(#{job}::Text(\"#{pair}(\"));"
    ]
    |> Enum.join("\n")
  end

  defp owned_fmt_erased(lay, expr, bind, scc, types, frame, job) do
    rust = rty(lay, %{types: types})

    if reaches_scc?(lay, scc) do
      inner = owned_fmt_scc(lay, bind, scc, types, frame, job)

      """
      match #{expr}.0.downcast_ref::<#{rust}>() {
          ::std::option::Option::Some(#{bind}) => {
              #{inner}
          }
          ::std::option::Option::None => {
              stack.push(#{job}::Text(".."));
          }
      }
      """
      |> String.trim()
    else
      """
      if !stopped {
          match #{expr}.0.downcast_ref::<#{rust}>() {
              ::std::option::Option::Some(#{bind}) => {
                  stack.push(#{job}::Owned(::std::boxed::Box::new(move || ::std::format!("{:?}", #{bind}))));
              }
              ::std::option::Option::None => {
                  stack.push(#{job}::Text(".."));
              }
          }
      }
      """
      |> String.trim()
    end
  end

  defp owned_fmt_leaf_push(var, job) do
    """
    if !stopped {
        stack.push(#{job}::Owned(::std::boxed::Box::new(move || ::std::format!("{:?}", #{var}))));
    }
    """
    |> String.trim()
  end

  defp boxed_data_item(d, book, types, variants, ctor_fns, file_scope) do
    type = Map.fetch!(types, d.name)
    node = g("node_" <> type)

    variants_txt =
      Enum.map_join(d.ctors, "\n", fn c ->
        v = Map.fetch!(variants, {d.name, c.name})
        fields = ctor_fields(book, c.name)

        if fields == [] do
          "    #{v},"
        else
          tys = Enum.map_join(fields, ", ", &rty(&1, %{types: types}))
          "    #{v}(#{tys}),"
        end
      end)

    ctors =
      Enum.map_join(d.ctors, "\n\n", fn c ->
        fn_name = Map.fetch!(ctor_fns, {d.name, c.name})
        v = Map.fetch!(variants, {d.name, c.name})
        fields = ctor_fields(book, c.name)

        {bound, _} =
          fields
          |> Enum.with_index()
          |> Enum.map_reduce(file_scope, fn {lay, i}, scope ->
            {rn, scope} = Name.bind(g("a", i), scope)
            {{rn, lay}, scope}
          end)

        args =
          Enum.map_join(bound, ", ", fn {rn, lay} -> "#{rn}: #{rty(lay, %{types: types})}" end)

        build =
          if fields == [] do
            "#{node}::#{v}"
          else
            inner = Enum.map_join(bound, ", ", fn {rn, _lay} -> rn end)
            "#{node}::#{v}(#{inner})"
          end

        "pub fn #{fn_name}(#{args}) -> #{type} {\n    #{type}(::std::sync::Arc::new(#{build}))\n}"
      end)

    derives = boxed_derives(book, d.name)
    hole = if needs_hole?(book, d.name), do: "\n    #{g("hole")},", else: ""

    walks =
      if cycle_leader?(book, d.name), do: cycle_walks(book, d.name, types, variants), else: ""

    """
    #{derives}
    pub struct #{type}(::std::sync::Arc<#{node}>);
    #{derives}
    enum #{node} {
    #{variants_txt}#{hole}
    }

    #{ctors}
    #{walks}
    """
    |> String.trim()
  end

  # A boxed type is cyclic when a boxed field reaches the type again,
  # including under `Opt`. Two types that contain each other are one
  # cycle. `Opt` of the type being defined does not check. A pair does
  # not make the cycle. A field of a cycle that stores the cycle inside
  # a pair is still walked here, on the heap stack. A cycle reached only
  # through a pair keeps the derived `Drop`, `PartialEq`, and `Debug`.
  # A cycle that goes out through a boxed field and back only through a
  # pair keeps them too. `direct_boxed_refs` does not follow pairs, so
  # neither type is in a boxed-ref SCC. Unboxed data cannot be recursive.
  defp cyclic_boxed?(book, name), do: scc_of(book, name) != nil

  defp cycle_leader?(book, name) do
    case scc_of(book, name) do
      nil -> false
      scc -> hd(scc) == name
    end
  end

  defp needs_hole?(book, name) do
    case scc_of(book, name) do
      nil -> false
      _scc -> fieldless_ctor(book, name) == nil
    end
  end

  defp scc_of(book, name) do
    graph = boxed_graph(book)

    graph
    |> sccs()
    |> Enum.filter(&nontrivial_scc?(&1, graph))
    |> Enum.find(fn scc -> name in scc end)
    |> case do
      nil -> nil
      scc -> in_book_order(book, scc)
    end
  end

  defp boxed_graph(book) do
    decls = Enum.reject(data_decls(book), &by_value_decl?/1)
    names = MapSet.new(Enum.map(decls, & &1.name))

    Map.new(decls, fn d ->
      edges =
        d.ctors
        |> Enum.flat_map(fn c -> ctor_fields(book, c.name) end)
        |> Enum.flat_map(&direct_boxed_refs(&1, names))
        |> Enum.uniq()

      {d.name, edges}
    end)
  end

  # A pair is not an edge. `R` with a boxed field of `S`, and `S` with a
  # field of `R × Nat`, is not a cycle in this graph. Both types keep the
  # derived `Drop`, `PartialEq`, and `Debug`. A deep value of either type
  # can overflow the stack. This function does not follow pairs.
  defp direct_boxed_refs(lay, names) do
    case peel_opts(lay) do
      {_n, {:data, name}} -> if MapSet.member?(names, name), do: [name], else: []
      _ -> []
    end
  end

  defp peel_opts(lay), do: peel_opts(lay, 0)
  defp peel_opts({:opt, inner}, n), do: peel_opts(inner, n + 1)
  defp peel_opts(lay, n), do: {n, norm_lay(lay)}

  # A pair does not put a type in the cycle. Once the type is in the
  # cycle, a component that reaches it is still part of the heap walk.
  defp reaches_scc?(lay, scc) do
    {_opts, core} = peel_opts(lay)

    case core do
      {:data, name} -> name in scc
      {:pair, a, b} -> reaches_scc?(a, scc) or reaches_scc?(b, scc)
      _ -> false
    end
  end

  defp sccs(graph) do
    start = %{i: 0, stack: [], on: MapSet.new(), ix: %{}, low: %{}, out: [], seen: MapSet.new()}

    graph
    |> Map.keys()
    |> Enum.reduce(start, fn n, st ->
      if MapSet.member?(st.seen, n), do: st, else: connect(n, graph, st)
    end)
    |> Map.fetch!(:out)
  end

  defp connect(v, graph, st) do
    i = st.i

    st = %{
      st
      | i: st.i + 1,
        ix: Map.put(st.ix, v, i),
        low: Map.put(st.low, v, i),
        stack: [v | st.stack],
        on: MapSet.put(st.on, v),
        seen: MapSet.put(st.seen, v)
    }

    st =
      Enum.reduce(Map.get(graph, v, []), st, fn w, st ->
        cond do
          not Map.has_key?(graph, w) ->
            st

          not MapSet.member?(st.seen, w) ->
            st = connect(w, graph, st)
            %{st | low: Map.put(st.low, v, min(Map.fetch!(st.low, v), Map.fetch!(st.low, w)))}

          MapSet.member?(st.on, w) ->
            %{st | low: Map.put(st.low, v, min(Map.fetch!(st.low, v), Map.fetch!(st.ix, w)))}

          true ->
            st
        end
      end)

    if Map.fetch!(st.low, v) == Map.fetch!(st.ix, v) do
      {comp, stack, on} = pop_scc(st.stack, st.on, v, [])
      %{st | stack: stack, on: on, out: [comp | st.out]}
    else
      st
    end
  end

  defp pop_scc([v | stack], on, v, acc),
    do: {Enum.reverse([v | acc]), stack, MapSet.delete(on, v)}

  defp pop_scc([h | stack], on, v, acc),
    do: pop_scc(stack, MapSet.delete(on, h), v, [h | acc])

  defp nontrivial_scc?([one], graph), do: one in Map.get(graph, one, [])
  defp nontrivial_scc?(scc, _graph) when length(scc) > 1, do: true

  defp in_book_order(book, names) do
    order = book |> data_decls() |> Enum.with_index() |> Map.new(fn {d, i} -> {d.name, i} end)
    Enum.sort_by(names, &Map.fetch!(order, &1))
  end

  defp data_by(book, name), do: Enum.find(data_decls(book), &(&1.name == name))

  defp fieldless_ctor(book, name) do
    name
    |> then(&data_by(book, &1))
    |> Map.fetch!(:ctors)
    |> Enum.find(fn c -> ctor_fields(book, c.name) == [] end)
  end

  defp fieldless_variant(book, name, variants) do
    case fieldless_ctor(book, name) do
      nil -> nil
      c -> Map.fetch!(variants, {name, c.name})
    end
  end

  defp sentinel_variant(book, name, variants) do
    case fieldless_variant(book, name, variants) do
      nil -> g("hole")
      variant -> variant
    end
  end

  defp rust_type(types, name), do: Map.fetch!(types, name)
  defp node_of(types, name), do: g("node_" <> rust_type(types, name))
  defp hole_var(types, name), do: "hole_" <> rust_type(types, name)

  defp cycle_walks(book, leader, types, variants) do
    scc = scc_of(book, leader)
    eq? = Enum.all?(scc, &comparable?(book, {:data, &1}))

    [
      drop_walk(book, scc, types, variants),
      if(eq?, do: eq_walk(book, scc, types, variants), else: ""),
      if(eq?, do: fmt_walk(book, scc, types, variants), else: "")
    ]
    |> Enum.reject(&(&1 == ""))
    |> Enum.join("\n\n")
  end

  defp drop_walk(book, scc, types, variants) do
    leader = hd(scc)
    frame = g("drop_frame_" <> rust_type(types, leader))
    fun = g("drop_" <> rust_type(types, leader))

    enum_vars =
      Enum.map_join(scc, "\n", fn name ->
        "    #{rust_type(types, name)}(::std::sync::Arc<#{node_of(types, name)}>),"
      end)

    holes =
      Enum.map_join(scc, "\n", fn name ->
        "let #{hole_var(types, name)} = ::std::sync::Arc::new(#{node_of(types, name)}::#{sentinel_variant(book, name, variants)});"
      end)

    arms = Enum.map_join(scc, "\n", &drop_frame_arm(book, &1, scc, types, variants, frame))

    impls =
      Enum.map_join(scc, "\n\n", &drop_impl(book, &1, types, variants, frame, fun))

    """
    // This cycle is walked on a heap stack. A derived impl would take one call per node.
    enum #{frame} {
    #{enum_vars}
    }

    fn #{fun}(start: #{frame}) {
        let mut stack = ::std::vec::Vec::new();
        stack.push(start);
    #{indent(holes, 4)}
        loop {
            let frame = match stack.pop() {
                ::std::option::Option::Some(frame) => frame,
                ::std::option::Option::None => return,
            };
            match frame {
    #{indent(arms, 4)}
            }
        }
    }

    #{impls}
    """
    |> String.trim()
  end

  defp drop_impl(book, name, types, variants, frame, fun) do
    type = rust_type(types, name)

    """
    impl ::std::ops::Drop for #{type} {
        fn drop(&mut self) {
            if ::std::sync::Arc::strong_count(&self.0) != 1 {
                return;
            }
            let hole = ::std::sync::Arc::new(#{node_of(types, name)}::#{sentinel_variant(book, name, variants)});
            let rc = ::std::mem::replace(&mut self.0, hole);
            #{fun}(#{frame}::#{type}(rc));
        }
    }
    """
    |> String.trim()
  end

  defp drop_frame_arm(book, name, scc, types, variants, frame) do
    type = rust_type(types, name)
    node = node_of(types, name)
    d = data_by(book, name)

    ctor_arms =
      Enum.map(d.ctors, fn c ->
        fields = ctor_fields(book, c.name)
        variant = Map.fetch!(variants, {name, c.name})
        pat = drop_pat(node, variant, fields, scc)
        body = drop_body(fields, scc, types, frame)
        "    ::std::result::Result::Ok(#{pat}) => {\n#{body}    }"
      end)

    hole_arm =
      if fieldless_variant(book, name, variants) == nil do
        ["    ::std::result::Result::Ok(#{node}::#{g("hole")}) => {}"]
      else
        []
      end

    inner =
      (ctor_arms ++ hole_arm ++ ["    ::std::result::Result::Err(_) => {}"])
      |> Enum.join("\n")

    """
    #{frame}::#{type}(n) => {
        if ::std::sync::Arc::strong_count(&n) != 1 {
            continue;
        }
        match ::std::sync::Arc::try_unwrap(n) {
    #{inner}
        }
    }
    """
    |> String.trim()
  end

  defp drop_pat(node, variant, [], _scc), do: "#{node}::#{variant}"

  defp drop_pat(node, variant, fields, scc) do
    binders =
      fields
      |> Enum.with_index()
      |> Enum.map_join(", ", fn {lay, i} -> drop_binder(lay, i, scc) end)

    "#{node}::#{variant}(#{binders})"
  end

  defp drop_binder(lay, i, scc) do
    {opts, _core} = peel_opts(lay)
    name = g("a", i)

    cond do
      not reaches_scc?(lay, scc) -> "_"
      opts == 0 -> "mut #{name}"
      true -> name
    end
  end

  defp drop_body(fields, scc, types, frame) do
    lines =
      fields
      |> Enum.with_index()
      |> Enum.flat_map(fn {lay, i} -> drop_steal(lay, g("a", i), scc, types, frame) end)

    case lines do
      [] -> ""
      _ -> Enum.map_join(lines, "\n", &indent(&1, 8)) <> "\n"
    end
  end

  defp drop_steal(lay, var, scc, types, frame) do
    if reaches_scc?(lay, scc) do
      [drop_known(lay, var, scc, types, frame)]
    else
      []
    end
  end

  defp drop_known(lay, var, scc, types, frame) do
    {opts, core} = peel_opts(lay)
    inner = drop_core(core, var, scc, types, frame)
    wrap_opts_drop(opts, var, inner)
  end

  defp drop_core({:data, name}, var, scc, types, frame) do
    if name in scc do
      hole = hole_var(types, name)
      rust = rust_type(types, name)

      """
      if ::std::sync::Arc::strong_count(&#{var}.0) == 1 {
          stack.push(#{frame}::#{rust}(::std::mem::replace(&mut #{var}.0, #{hole}.clone())));
      }
      """
      |> String.trim()
    else
      ""
    end
  end

  defp drop_core({:pair, x, y}, var, scc, types, frame) do
    [x, y]
    |> Enum.with_index()
    |> Enum.map(fn {lay, i} ->
      slot = if i == 0, do: "l", else: "r"
      drop_component(lay, "#{var}.#{i}", "#{var}#{slot}", scc, types, frame)
    end)
    |> Enum.reject(&(&1 == ""))
    |> Enum.join("\n")
  end

  defp drop_core(_core, _var, _scc, _types, _frame), do: ""

  # The component is an erased value inside a pair. Take it out before the
  # pair drops, or the component's `Drop` runs on the call stack.
  defp drop_component(lay, expr, bind, scc, types, frame) do
    if reaches_scc?(lay, scc) do
      rust = rty(lay, %{types: types})
      {opts, _} = peel_opts(lay)
      owned = if opts == 0, do: "mut #{bind}", else: bind
      inner = drop_known(lay, bind, scc, types, frame)

      """
      {
          let #{bind}_slot: ::std::sync::Arc<dyn ::std::any::Any + ::std::marker::Send + ::std::marker::Sync> = ::std::sync::Arc::new(());
          let #{bind}_payload = ::std::mem::replace(&mut #{expr}.0, #{bind}_slot);
          match ::std::sync::Arc::downcast::<#{rust}>(#{bind}_payload) {
              ::std::result::Result::Ok(#{bind}_rc) => {
                  if ::std::sync::Arc::strong_count(&#{bind}_rc) == 1 {
                      match ::std::sync::Arc::try_unwrap(#{bind}_rc) {
                          ::std::result::Result::Ok(#{owned}) => {
                              #{inner}
                          }
                          ::std::result::Result::Err(_) => {}
                      }
                  }
              }
              ::std::result::Result::Err(#{bind}_payload) => {
                  ::std::mem::drop(#{bind}_payload);
              }
          }
      }
      """
      |> String.trim()
    else
      ""
    end
  end

  defp wrap_opts_drop(0, _var, inner), do: inner

  defp wrap_opts_drop(n, var, inner) do
    nested = wrap_opts_drop(n - 1, var, inner)

    """
    match #{var} {
        ::std::option::Option::Some(mut #{var}) => {
            #{nested}
        }
        ::std::option::Option::None => {}
    }
    """
    |> String.trim()
  end

  defp eq_walk(book, scc, types, variants) do
    leader = hd(scc)
    frame = g("eq_frame_" <> rust_type(types, leader))
    fun = g("eq_" <> rust_type(types, leader))

    enum_vars =
      Enum.map_join(scc, "\n", fn name ->
        node = node_of(types, name)
        "    #{rust_type(types, name)}(::std::sync::Arc<#{node}>, ::std::sync::Arc<#{node}>),"
      end)

    arms = Enum.map_join(scc, "\n", &eq_frame_arm(book, &1, scc, types, variants, frame))

    impls =
      Enum.map_join(scc, "\n\n", fn name ->
        eq_impl(name, types, frame, fun)
      end)

    """
    // A value this image builds is a DAG: each constructor allocates a
    // fresh node. A clone shares a node, and this walk visits that node
    // again. Sharing is not a cycle, so this walk has no visited set.
    // A host-built cycle is outside the image. `Debug` records its path.
    enum #{frame} {
    #{enum_vars}
    }

    fn #{fun}(start: #{frame}) -> bool {
        let mut stack = ::std::vec::Vec::new();
        stack.push(start);
        loop {
            let frame = match stack.pop() {
                ::std::option::Option::Some(frame) => frame,
                ::std::option::Option::None => return true,
            };
            match frame {
    #{indent(arms, 4)}
            }
        }
    }

    #{impls}
    """
    |> String.trim()
  end

  defp eq_impl(name, types, frame, fun) do
    type = rust_type(types, name)

    """
    impl ::std::cmp::PartialEq for #{type} {
        fn eq(&self, other: &Self) -> bool {
            #{fun}(#{frame}::#{type}(self.0.clone(), other.0.clone()))
        }
    }
    """
    |> String.trim()
  end

  defp eq_frame_arm(book, name, scc, types, variants, frame) do
    type = rust_type(types, name)
    node = node_of(types, name)
    d = data_by(book, name)

    ctor_arms =
      Enum.map(d.ctors, fn c ->
        fields = ctor_fields(book, c.name)
        variant = Map.fetch!(variants, {name, c.name})
        left = eq_pat(node, variant, fields, "a")
        right = eq_pat(node, variant, fields, "b")
        body = eq_body(fields, scc, types, frame)
        "    (#{left}, #{right}) => {\n#{body}    }"
      end)

    inner = Enum.join(ctor_arms ++ ["    _ => return false,"], "\n")

    """
    #{frame}::#{type}(a, b) => {
        match (&*a, &*b) {
    #{inner}
        }
    }
    """
    |> String.trim()
  end

  defp eq_pat(node, variant, [], _side), do: "#{node}::#{variant}"

  defp eq_pat(node, variant, fields, side) do
    binders = Enum.map_join(0..(length(fields) - 1), ", ", &g(side, &1))
    "#{node}::#{variant}(#{binders})"
  end

  defp eq_body(fields, scc, types, frame) do
    lines =
      fields
      |> Enum.with_index()
      |> Enum.map(fn {lay, i} -> eq_field(lay, g("a", i), g("b", i), scc, types, frame) end)

    case lines do
      [] -> ""
      _ -> Enum.map_join(lines, "\n", &indent(&1, 8)) <> "\n"
    end
  end

  defp eq_field(lay, ae, be, scc, types, frame) do
    if reaches_scc?(lay, scc) do
      eq_known(lay, ae, be, scc, types, frame)
    else
      "if #{ae} != #{be} { return false; }"
    end
  end

  defp eq_known(lay, an, bn, scc, types, frame) do
    {opts, core} = peel_opts(lay)

    inner =
      case core do
        {:data, name} ->
          if name in scc do
            "stack.push(#{frame}::#{rust_type(types, name)}(#{an}.0.clone(), #{bn}.0.clone()));"
          else
            "if #{an} != #{bn} { return false; }"
          end

        {:pair, x, y} ->
          eq_pair(x, y, an, bn, scc, types, frame)

        _ ->
          "if #{an} != #{bn} { return false; }"
      end

    wrap_opts_eq(opts, an, bn, inner)
  end

  defp eq_pair(x, y, an, bn, scc, types, frame) do
    left = eq_component(x, "#{an}.0", "#{bn}.0", "#{an}l", "#{bn}l", scc, types, frame)
    right = eq_component(y, "#{an}.1", "#{bn}.1", "#{an}r", "#{bn}r", scc, types, frame)
    left <> "\n" <> right
  end

  # `a_expr` is an erased component. Reveal it before walking a part of
  # the cycle, so the pair's `PartialEq` does not re-enter this walk.
  defp eq_component(lay, a_expr, b_expr, an, bn, scc, types, frame) do
    if reaches_scc?(lay, scc) do
      rust = rty(lay, %{types: types})
      inner = eq_known(lay, an, bn, scc, types, frame)

      """
      match (
          #{g("try_reveal")}::<#{rust}>(&#{a_expr}),
          #{g("try_reveal")}::<#{rust}>(&#{b_expr}),
      ) {
          (::std::option::Option::Some(#{an}), ::std::option::Option::Some(#{bn})) => {
              #{inner}
          }
          _ => {
              if !#{g("erased_same")}(&#{a_expr}, &#{b_expr}) { return false; }
          }
      }
      """
      |> String.trim()
    else
      "if !#{g("erased_same")}(&#{a_expr}, &#{b_expr}) { return false; }"
    end
  end

  defp wrap_opts_eq(0, _ae, _be, inner), do: inner

  defp wrap_opts_eq(n, ae, be, inner) do
    nested = wrap_opts_eq(n - 1, ae, be, inner)

    """
    match (#{ae}, #{be}) {
        (::std::option::Option::Some(#{ae}), ::std::option::Option::Some(#{be})) => {
            #{nested}
        }
        (::std::option::Option::None, ::std::option::Option::None) => {}
        _ => return false,
    }
    """
    |> String.trim()
  end

  defp fmt_walk(book, scc, types, variants) do
    leader = hd(scc)
    frame = g("fmt_frame_" <> rust_type(types, leader))
    job = g("fmt_job_" <> rust_type(types, leader))
    fun = g("fmt_" <> rust_type(types, leader))
    keep = g("fmt_keep_" <> rust_type(types, leader))

    enum_vars =
      Enum.map_join(scc, "\n", fn name ->
        "    #{rust_type(types, name)}(::std::sync::Arc<#{node_of(types, name)}>),"
      end)

    arms =
      Enum.map_join(
        scc,
        "\n",
        &fmt_frame_arm(book, &1, scc, types, variants, frame, job, keep)
      )

    leave =
      Enum.map_join(scc, "\n", fn name ->
        type = rust_type(types, name)
        "    #{frame}::#{type}(n) => ::std::sync::Arc::as_ptr(n) as *const (),"
      end)

    impls = Enum.map_join(scc, "\n\n", &fmt_impl(&1, types, frame, fun))

    """
    // The cycle is walked on a heap stack. A field outside the cycle is
    // printed. The text keeps the longest prefix that fits in 1024 bytes
    // and ends on a character boundary, then `...`. A field that crosses
    // that boundary contributes the bytes that fit. Once that prefix is
    // full, a later field is not formatted. The node count still includes
    // every node. A node still on the path is a cycle and is printed as `...`.
    enum #{frame} {
    #{enum_vars}
    }

    enum #{job} {
        Node(#{frame}),
        Text(&'static str),
        Owned(::std::boxed::Box<dyn ::std::ops::FnOnce() -> ::std::string::String>),
        Leave(#{frame}),
    }

    fn #{keep}(out: &mut ::std::string::String, stopped: &mut bool, s: &str) {
        if *stopped {
            return;
        }
        let room = 1024usize.saturating_sub(out.len());
        if s.len() <= room {
            out.push_str(s);
        } else {
            let mut end = room;
            while end > 0 && !s.is_char_boundary(end) {
                end -= 1;
            }
            if end > 0 {
                out.push_str(&s[..end]);
            }
            out.push_str("...");
            *stopped = true;
        }
    }

    fn #{fun}(start: #{frame}, out: &mut ::std::string::String) -> ::std::primitive::u64 {
        let mut stack = ::std::vec::Vec::new();
        stack.push(#{job}::Node(start));
        let mut path = ::std::collections::HashSet::<*const ()>::new();
        let mut stopped = false;
        let mut k: ::std::primitive::u64 = 0;
        loop {
            let job = match stack.pop() {
                ::std::option::Option::Some(job) => job,
                ::std::option::Option::None => return k,
            };
            match job {
                #{job}::Text(s) => #{keep}(out, &mut stopped, s),
                #{job}::Owned(render) => {
                    if !stopped {
                        let rendered = render();
                        #{keep}(out, &mut stopped, &rendered);
                    }
                }
                #{job}::Leave(kept) => {
                    let p = match &kept {
    #{leave}
                    };
                    let _ = path.remove(&p);
                }
                #{job}::Node(kept) => {
                    match kept {
    #{indent(arms, 4)}
                    }
                }
            }
        }
    }

    #{impls}
    """
    |> String.trim()
  end

  defp fmt_impl(name, types, frame, fun) do
    type = rust_type(types, name)

    """
    impl ::std::fmt::Debug for #{type} {
        fn fmt(&self, f: &mut ::std::fmt::Formatter<'_>) -> ::std::fmt::Result {
            let mut body = ::std::string::String::new();
            let k = #{fun}(#{frame}::#{type}(self.0.clone()), &mut body);
            ::std::write!(f, "#{type}({}: {})", k, body)
        }
    }
    """
    |> String.trim()
  end

  defp fmt_frame_arm(book, name, scc, types, variants, frame, job, keep) do
    type = rust_type(types, name)
    node = node_of(types, name)
    d = data_by(book, name)

    ctor_arms =
      Enum.map(d.ctors, fn c ->
        fields = ctor_fields(book, c.name)
        variant = Map.fetch!(variants, {name, c.name})
        pat = fmt_pat(node, variant, fields)
        body = fmt_ctor_push(type, variant, fields, scc, types, frame, job)
        "    #{pat} => {\n#{body}    }"
      end)

    hole_arm =
      if fieldless_variant(book, name, variants) == nil do
        hole = g("hole")

        [
          "    #{node}::#{hole} => {\n        stack.push(#{job}::Text(\"#{type}::#{hole}\"));\n    }"
        ]
      else
        []
      end

    inner = Enum.join(ctor_arms ++ hole_arm, "\n")

    """
    #{frame}::#{type}(n) => {
        let p = ::std::sync::Arc::as_ptr(&n) as *const ();
        if path.contains(&p) {
            #{keep}(out, &mut stopped, "...");
            continue;
        }
        if k == ::std::primitive::u64::MAX {
            return k;
        }
        let _ = path.insert(p);
        k += 1;
        stack.push(#{job}::Leave(#{frame}::#{type}(n.clone())));
        match &*n {
    #{inner}
        }
    }
    """
    |> String.trim()
  end

  defp fmt_pat(node, variant, []), do: "#{node}::#{variant}"

  defp fmt_pat(node, variant, fields) do
    binders = Enum.map_join(0..(length(fields) - 1), ", ", &g("a", &1))
    "#{node}::#{variant}(#{binders})"
  end

  # Jobs are pushed so the first field is printed first. A field in the
  # cycle is another node on the heap stack. Any other field is its
  # `Debug`, which is how a payload difference shows up.
  defp fmt_ctor_push(type, variant, [], _scc, _types, _frame, job) do
    "        stack.push(#{job}::Text(\"#{type}::#{variant}\"));\n"
  end

  defp fmt_ctor_push(type, variant, fields, scc, types, frame, job) do
    field_lines =
      fields
      |> Enum.with_index()
      |> Enum.reverse()
      |> Enum.map(fn {lay, i} -> fmt_field_push(lay, g("a", i), scc, types, frame, job) end)
      |> Enum.intersperse("stack.push(#{job}::Text(\", \"));")

    lines =
      ["stack.push(#{job}::Text(\")\"));"] ++
        field_lines ++
        ["stack.push(#{job}::Text(\"#{type}::#{variant}(\"));"]

    Enum.map_join(lines, "\n", &indent(&1, 8)) <> "\n"
  end

  defp fmt_field_push(lay, var, scc, types, frame, job) do
    if reaches_scc?(lay, scc) do
      fmt_scc(lay, var, scc, types, frame, job)
    else
      fmt_owned_push(var, job)
    end
  end

  defp fmt_scc(lay, var, scc, types, frame, job) do
    {opts, core} = peel_opts(lay)

    inner =
      case core do
        {:data, name} ->
          "stack.push(#{job}::Node(#{frame}::#{rust_type(types, name)}(#{var}.0.clone())));"

        {:pair, x, y} ->
          fmt_pair(x, y, var, scc, types, frame, job)
      end

    wrap_opts_push(opts, var, inner, job)
  end

  # Jobs are pushed so the first component is printed first. A component
  # in the cycle is another node. Any other component is its `Debug`, or
  # `..` when the erased value has no printer for that type.
  defp fmt_pair(x, y, var, scc, types, frame, job) do
    pair = g("Pair")
    right = fmt_erased(y, "#{var}.1", "#{var}r", scc, types, frame, job)
    left = fmt_erased(x, "#{var}.0", "#{var}l", scc, types, frame, job)

    [
      "stack.push(#{job}::Text(\")\"));",
      right,
      "stack.push(#{job}::Text(\", \"));",
      left,
      "stack.push(#{job}::Text(\"#{pair}(\"));"
    ]
    |> Enum.join("\n")
  end

  defp fmt_erased(lay, expr, bind, scc, types, frame, job) do
    rust = rty(lay, %{types: types})

    if reaches_scc?(lay, scc) do
      inner = fmt_scc(lay, bind, scc, types, frame, job)

      """
      match #{g("try_reveal")}::<#{rust}>(&#{expr}) {
          ::std::option::Option::Some(#{bind}) => {
              #{inner}
          }
          ::std::option::Option::None => {
              stack.push(#{job}::Text(".."));
          }
      }
      """
      |> String.trim()
    else
      """
      if !stopped {
          match #{g("try_reveal")}::<#{rust}>(&#{expr}) {
              ::std::option::Option::Some(#{bind}) => {
                  stack.push(#{job}::Owned(::std::boxed::Box::new(move || ::std::format!("{:?}", #{bind}))));
              }
              ::std::option::Option::None => {
                  stack.push(#{job}::Text(".."));
              }
          }
      }
      """
      |> String.trim()
    end
  end

  defp fmt_owned_push(var, job) do
    """
    if !stopped {
        let #{var}_shown = #{var}.clone();
        stack.push(#{job}::Owned(::std::boxed::Box::new(move || ::std::format!("{:?}", #{var}_shown))));
    }
    """
    |> String.trim()
  end

  defp wrap_opts_push(0, _var, inner, _job), do: inner

  defp wrap_opts_push(n, var, inner, job) do
    nested = wrap_opts_push(n - 1, var, inner, job)

    """
    match #{var} {
        ::std::option::Option::Some(#{var}) => {
            stack.push(#{job}::Text(")"));
            #{nested}
            stack.push(#{job}::Text("Some("));
        }
        ::std::option::Option::None => {
            stack.push(#{job}::Text("None"));
        }
    }
    """
    |> String.trim()
  end

  # By value. `Copy` is derived unless a field holds a `muro__slice`.
  defp unboxed_data_item(d, book, types, variants, ctor_fns, file_scope) do
    type = Map.fetch!(types, d.name)

    variants_txt =
      Enum.map_join(d.ctors, "\n", fn c ->
        v = Map.fetch!(variants, {d.name, c.name})
        fields = ctor_fields(book, c.name)

        if fields == [] do
          "    #{v},"
        else
          tys = Enum.map_join(fields, ", ", &rty(&1, %{types: types}))
          "    #{v}(#{tys}),"
        end
      end)

    ctors =
      Enum.map_join(d.ctors, "\n\n", fn c ->
        fn_name = Map.fetch!(ctor_fns, {d.name, c.name})
        v = Map.fetch!(variants, {d.name, c.name})
        fields = ctor_fields(book, c.name)

        {bound, _} =
          fields
          |> Enum.with_index()
          |> Enum.map_reduce(file_scope, fn {lay, i}, scope ->
            {rn, scope} = Name.bind(g("a", i), scope)
            {{rn, lay}, scope}
          end)

        args =
          Enum.map_join(bound, ", ", fn {rn, lay} -> "#{rn}: #{rty(lay, %{types: types})}" end)

        build =
          if fields == [] do
            "#{type}::#{v}"
          else
            inner = Enum.map_join(bound, ", ", fn {rn, _lay} -> rn end)
            "#{type}::#{v}(#{inner})"
          end

        "pub fn #{fn_name}(#{args}) -> #{type} {\n    #{build}\n}"
      end)

    """
    #{unboxed_derives(book, d.name)}
    pub enum #{type} {
    #{variants_txt}
    }

    #{ctors}
    """
    |> String.trim()
  end

  defp atom_enum(atoms) when map_size(atoms) == 0, do: ""

  defp atom_enum(atoms) do
    vars = Enum.map_join(atoms, "\n", fn {_name, v} -> "    #{v}," end)

    """
    #[derive(::std::clone::Clone, ::std::marker::Copy, ::std::cmp::PartialEq, ::std::cmp::Eq, ::std::fmt::Debug)]
    pub enum #{g("Atom")} {
    #{vars}
    }
    """
    |> String.trim()
  end

  defp data_decls(book) do
    Enum.filter(book, &(Map.get(&1, :kind) == :data))
  end

  defp runtime(fv \\ "") do
    erased = g("Erased")
    nat = g("Nat")
    unit = g("Unit")
    pair = g("Pair")
    stream = g("Stream")
    x = g("x")
    e = g("e")
    rc = g("rc")
    v = g("v")
    a = g("a")
    f = g("f")

    """
    #[derive(::std::clone::Clone)]
    pub struct #{erased}(
        #{fv}::std::sync::Arc<dyn ::std::any::Any + ::std::marker::Send + ::std::marker::Sync>,
        #{fv}fn(&(dyn ::std::any::Any), &(dyn ::std::any::Any)) -> bool,
        #{fv}fn(&(dyn ::std::any::Any), &mut ::std::fmt::Formatter<'_>) -> ::std::fmt::Result,
    );

    fn #{g("erased_eq")}<T: ::std::cmp::PartialEq + 'static>(
        #{g("a")}: &(dyn ::std::any::Any),
        #{g("b")}: &(dyn ::std::any::Any),
    ) -> bool {
        match (#{g("a")}.downcast_ref::<T>(), #{g("b")}.downcast_ref::<T>()) {
            (::std::option::Option::Some(#{g("a")}), ::std::option::Option::Some(#{g("b")})) => {
                #{g("a")} == #{g("b")}
            }
            _ => false,
        }
    }

    fn #{g("erased_id")}<T: 'static>(
        #{g("a")}: &(dyn ::std::any::Any),
        #{g("b")}: &(dyn ::std::any::Any),
    ) -> bool {
        match (#{g("a")}.downcast_ref::<T>(), #{g("b")}.downcast_ref::<T>()) {
            (::std::option::Option::Some(#{g("a")}), ::std::option::Option::Some(#{g("b")})) => {
                ::std::ptr::eq(#{g("a")}, #{g("b")})
            }
            _ => false,
        }
    }

    fn #{g("erased_same")}(#{g("a")}: &#{erased}, #{g("b")}: &#{erased}) -> bool {
        (#{g("a")}.1)(#{g("a")}.0.as_ref(), #{g("b")}.0.as_ref())
            && (#{g("b")}.1)(#{g("b")}.0.as_ref(), #{g("a")}.0.as_ref())
    }

    fn #{g("erased_debug")}<T: ::std::fmt::Debug + 'static>(
        #{a}: &(dyn ::std::any::Any),
        #{f}: &mut ::std::fmt::Formatter<'_>,
    ) -> ::std::fmt::Result {
        match #{a}.downcast_ref::<T>() {
            ::std::option::Option::Some(#{a}) => ::std::fmt::Debug::fmt(#{a}, #{f}),
            ::std::option::Option::None => #{f}.write_str(".."),
        }
    }

    fn #{g("erased_hidden")}(
        _: &(dyn ::std::any::Any),
        #{f}: &mut ::std::fmt::Formatter<'_>,
    ) -> ::std::fmt::Result {
        #{f}.write_str("..")
    }

    fn #{g("erased_fmt")}(
        #{e}: &#{erased},
        #{f}: &mut ::std::fmt::Formatter<'_>,
    ) -> ::std::fmt::Result {
        (#{e}.2)(#{e}.0.as_ref(), #{f})
    }

    pub fn #{g("erase")}<
        T: ::std::cmp::PartialEq + ::std::fmt::Debug + ::std::marker::Send + ::std::marker::Sync + 'static,
    >(
        #{x}: T,
    ) -> #{erased} {
        #{erased}(
            ::std::sync::Arc::new(#{x}),
            #{g("erased_eq")}::<T>,
            #{g("erased_debug")}::<T>,
        )
    }

    pub fn #{g("erase_opaque")}<T: ::std::marker::Send + ::std::marker::Sync + 'static>(
        #{x}: T,
    ) -> #{erased} {
        #{erased}(
            ::std::sync::Arc::new(#{x}),
            #{g("erased_id")}::<T>,
            #{g("erased_hidden")},
        )
    }

    fn #{g("try_reveal")}<T: 'static + ::std::clone::Clone>(
        #{e}: &#{erased},
    ) -> ::std::option::Option<T> {
        #{e}.0.downcast_ref::<T>().cloned()
    }

    pub fn #{g("reveal")}<
        T: ::std::marker::Send + ::std::marker::Sync + 'static + ::std::clone::Clone,
    >(
        #{e}: #{erased},
    ) -> T {
        match ::std::sync::Arc::downcast::<T>(#{e}.0) {
            ::std::result::Result::Ok(#{rc}) => match ::std::sync::Arc::try_unwrap(#{rc}) {
                ::std::result::Result::Ok(#{v}) => #{v},
                ::std::result::Result::Err(#{rc}) => (*#{rc}).clone(),
            },
            ::std::result::Result::Err(_) => ::std::process::abort(),
        }
    }

    pub type #{nat} = ::std::primitive::u64;

    fn #{g("zero")}() -> #{nat} {
        0
    }

    fn #{g("suc")}(#{g("n")}: #{nat}) -> #{nat} {
        match #{g("n")}.checked_add(1) {
            ::std::option::Option::Some(#{g("k")}) => #{g("k")},
            ::std::option::Option::None => panic!("muro Nat overflow"),
        }
    }

    pub fn #{g("from_u64")}(#{g("k")}: ::std::primitive::u64) -> #{nat} {
        #{g("k")}
    }

    pub fn #{g("to_u64")}(#{g("n")}: &#{nat}) -> ::std::primitive::u64 {
        *#{g("n")}
    }

    #[derive(::std::clone::Clone, ::std::marker::Copy, ::std::cmp::PartialEq, ::std::fmt::Debug)]
    pub struct #{unit};

    #[derive(::std::clone::Clone)]
    pub struct #{pair}(
        #{fv}#{erased},
        #{fv}#{erased},
        #{fv}fn(&#{pair}, &#{pair}) -> bool,
        #{fv}fn(&#{pair}, &mut ::std::fmt::Formatter<'_>) -> ::std::fmt::Result,
    );

    fn #{g("pair_eq")}<
        A: ::std::cmp::PartialEq + ::std::clone::Clone + 'static,
        B: ::std::cmp::PartialEq + ::std::clone::Clone + 'static,
    >(
        #{g("a")}: &#{pair},
        #{g("b")}: &#{pair},
    ) -> bool {
        match (
            #{g("try_reveal")}::<A>(&#{g("a")}.0),
            #{g("try_reveal")}::<A>(&#{g("b")}.0),
            #{g("try_reveal")}::<B>(&#{g("a")}.1),
            #{g("try_reveal")}::<B>(&#{g("b")}.1),
        ) {
            (
                ::std::option::Option::Some(#{g("a")}),
                ::std::option::Option::Some(#{g("b")}),
                ::std::option::Option::Some(#{g("x")}),
                ::std::option::Option::Some(#{g("y")}),
            ) => #{g("a")} == #{g("b")} && #{g("x")} == #{g("y")},
            _ => false,
        }
    }

    // Compares the comparison each component carries. A component erased
    // with `PartialEq` compares by that. A component with none compares
    // by allocation. Either way the pair equals itself.
    fn #{g("pair_eq_raw")}(#{g("a")}: &#{pair}, #{g("b")}: &#{pair}) -> bool {
        #{g("erased_same")}(&#{g("a")}.0, &#{g("b")}.0) && #{g("erased_same")}(&#{g("a")}.1, &#{g("b")}.1)
    }

    // Each component prints through the printer stored on the erased value.
    // A component with `Debug` prints as that. A component with none prints
    // `..`. One hidden component does not hide the other.
    fn #{g("pair_fmt")}(
        #{g("p")}: &#{pair},
        #{f}: &mut ::std::fmt::Formatter<'_>,
    ) -> ::std::fmt::Result {
        #{f}.write_str("#{pair}(")?;
        #{g("erased_fmt")}(&#{g("p")}.0, #{f})?;
        #{f}.write_str(", ")?;
        #{g("erased_fmt")}(&#{g("p")}.1, #{f})?;
        #{f}.write_str(")")
    }

    pub fn #{g("pair")}<
        A: ::std::cmp::PartialEq
            + ::std::fmt::Debug
            + ::std::clone::Clone
            + ::std::marker::Send
            + ::std::marker::Sync
            + 'static,
        B: ::std::cmp::PartialEq
            + ::std::fmt::Debug
            + ::std::clone::Clone
            + ::std::marker::Send
            + ::std::marker::Sync
            + 'static,
    >(
        #{g("a")}: A,
        #{g("b")}: B,
    ) -> #{pair} {
        #{pair}(
            #{g("erase")}(#{g("a")}),
            #{g("erase")}(#{g("b")}),
            #{g("pair_eq")}::<A, B>,
            #{g("pair_fmt")},
        )
    }

    pub fn #{g("pair_raw")}(#{g("a")}: #{erased}, #{g("b")}: #{erased}) -> #{pair} {
        #{pair}(#{g("a")}, #{g("b")}, #{g("pair_eq_raw")}, #{g("pair_fmt")})
    }

    impl ::std::cmp::PartialEq for #{pair} {
        fn eq(&self, other: &Self) -> bool {
            (self.2)(self, other) && (other.2)(other, self)
        }
    }

    impl ::std::fmt::Debug for #{pair} {
        fn fmt(&self, f: &mut ::std::fmt::Formatter<'_>) -> ::std::fmt::Result {
            (self.3)(self, f)
        }
    }

    #[derive(::std::clone::Clone)]
    pub struct #{stream} {
        #{fv}#{g("field_seed")}: #{erased},
        #{fv}#{g("field_step")}: ::std::sync::Arc<
            dyn ::std::ops::Fn(#{erased}) -> #{pair} + ::std::marker::Send + ::std::marker::Sync,
        >,
    }
    """
    |> String.trim()
  end

  defp runtime_items(nil, book, funs) do
    join([runtime(), bytes_runtime(book, funs), string_runtime(book, funs)]) |> String.trim()
  end

  defp runtime_items(path, _book, _funs) do
    "#[allow(unused_imports)]\nuse #{path}::*;"
  end

  defp bytes_runtime(book, funs) do
    if bytes_image?(book, funs), do: bytes_helpers(), else: ""
  end

  defp string_runtime(book, funs) do
    if string_image?(book, funs), do: string_helpers(bytes_image?(book, funs)), else: ""
  end

  # Minimal binary32 helpers for lowered `gfold2` loops, matching `Muro.F32`.
  defp f32_runtime(funs) do
    if Muro.Emit.Gfold2.any_in_funs?(funs) do
      """
      fn muro__f32_canon(a: f32) -> f32 {
          if (a.to_bits() & 0x7FFF_FFFFu32) > 0x7F80_0000u32 {
              f32::from_bits(0x7FC0_0000u32)
          } else {
              a
          }
      }

      fn muro__f32_neg(a: f32) -> f32 {
          f32::from_bits(a.to_bits() ^ 0x8000_0000u32)
      }

      fn muro__f32_add(a: f32, b: f32) -> f32 {
          muro__f32_canon(a + b)
      }

      fn muro__f32_sub(a: f32, b: f32) -> f32 {
          muro__f32_canon(a - b)
      }

      fn muro__f32_mul(a: f32, b: f32) -> f32 {
          muro__f32_canon(a * b)
      }

      fn muro__f32_div(a: f32, b: f32) -> f32 {
          muro__f32_canon(a / b)
      }

      fn muro__f32_min(a: f32, b: f32) -> f32 {
          let ab = a.to_bits();
          let bb = b.to_bits();
          let a_nan = (ab & 0x7FFF_FFFFu32) > 0x7F80_0000u32;
          let b_nan = (bb & 0x7FFF_FFFFu32) > 0x7F80_0000u32;
          if a_nan && b_nan {
              f32::from_bits(0x7FC0_0000u32)
          } else if a_nan {
              b
          } else if b_nan {
              a
          } else if a < b {
              a
          } else if b < a {
              b
          } else if (ab >> 31) == 1 {
              a
          } else {
              b
          }
      }

      fn muro__f32_max(a: f32, b: f32) -> f32 {
          let ab = a.to_bits();
          let bb = b.to_bits();
          let a_nan = (ab & 0x7FFF_FFFFu32) > 0x7F80_0000u32;
          let b_nan = (bb & 0x7FFF_FFFFu32) > 0x7F80_0000u32;
          if a_nan && b_nan {
              f32::from_bits(0x7FC0_0000u32)
          } else if a_nan {
              b
          } else if b_nan {
              a
          } else if a > b {
              a
          } else if b > a {
              b
          } else if (ab >> 31) == 0 {
              a
          } else {
              b
          }
      }

      fn muro__f32_rsqrt(a: f32) -> f32 {
          let bits = a.to_bits();
          let mag = bits & 0x7FFF_FFFFu32;
          if mag > 0x7F80_0000u32 {
              f32::from_bits(0x7FC0_0000u32)
          } else if mag == 0 {
              if (bits >> 31) == 1 {
                  f32::from_bits(0xFF80_0000u32)
              } else {
                  f32::from_bits(0x7F80_0000u32)
              }
          } else if (bits >> 31) == 1 {
              f32::from_bits(0x7FC0_0000u32)
          } else if mag == 0x7F80_0000u32 {
              f32::from_bits(0u32)
          } else {
              muro__f32_canon((1.0_f64 / (a as f64).sqrt()) as f32)
          }
      }
      """
      |> String.trim()
    else
      ""
    end
  end

  defp emit_gfold2(plan, st) do
    params = Map.fetch!(st, :fun_params)

    param_vars =
      params
      |> Enum.with_index()
      |> Map.new(fn {{_src, rn, _lay}, idx} -> {idx, rn} end)

    xs_rn = Map.fetch!(param_vars, plan.xs_idx)
    ys_rn = Map.fetch!(param_vars, plan.ys_idx)
    same_vec? = plan.xs_idx == plan.ys_idx

    vec_ty = Map.fetch!(st.types, "Vec")
    node_ty = node_of(st.types, "Vec")
    vnil_fn = Map.fetch!(st.ctor_fns, {"Vec", "vnil"})
    vcons_fn = Map.fetch!(st.ctor_fns, {"Vec", "vcons"})
    vnil_var = Map.fetch!(st.variants, {"Vec", "vnil"})
    vcons_var = Map.fetch!(st.variants, {"Vec", "vcons"})
    owned_vec? = MapSet.member?(st.owned_cyclic, "Vec")
    collapsed_vnil? = owned_vec? and Map.get(st.collapsed_nil, "Vec") == "vnil"
    reused_vec? = MapSet.member?(st.reused_types, "Vec")

    extract_xs =
      rust_extract_vec(
        xs_rn,
        "muro__xs",
        vec_ty,
        node_ty,
        vnil_var,
        vcons_var,
        owned_vec?,
        collapsed_vnil?,
        reused_vec?
      )

    extract_ys =
      if same_vec? do
        []
      else
        rust_extract_vec(
          ys_rn,
          "muro__ys",
          vec_ty,
          node_ty,
          vnil_var,
          vcons_var,
          owned_vec?,
          collapsed_vnil?,
          reused_vec?
        )
      end

    ys_arr = if same_vec?, do: "muro__xs", else: "muro__ys"

    len_line =
      if same_vec? do
        "let muro__n: usize = muro__xs.len();"
      else
        "let muro__n: usize = ::std::cmp::min(muro__xs.len(), muro__ys.len());"
      end

    xi_v = rust_gf_var(plan.xi_id, param_vars)
    yi_v = rust_gf_var(plan.yi_id, param_vars)
    xj_v = rust_gf_var(plan.xj_id, param_vars)
    yj_v = rust_gf_var(plan.yj_id, param_vars)
    acc_v = rust_gf_var(plan.acc_id, param_vars)

    zero_expr = rust_gf_expr(plan.zero, param_vars)
    step_expr = rust_gf_expr(plan.step, param_vars)

    loop_lines = [
      len_line,
      "let mut muro__out: ::std::vec::Vec<f32> = ::std::vec::Vec::with_capacity(muro__n);",
      "for muro__i in 0..muro__n {",
      "    let #{xi_v}: f32 = muro__xs[muro__i];",
      "    let #{yi_v}: f32 = #{ys_arr}[muro__i];",
      "    let mut #{acc_v}: f32 = #{zero_expr};",
      "    for muro__j in 0..muro__n {",
      "        let #{xj_v}: f32 = muro__xs[muro__j];",
      "        let #{yj_v}: f32 = #{ys_arr}[muro__j];",
      "        #{acc_v} = #{step_expr};",
      "    }",
      "    muro__out.push(#{acc_v});",
      "}",
      "let mut muro__res: #{vec_ty} = #{vnil_fn}();",
      "for muro__k in 0..muro__n {",
      "    let muro__val: f32 = muro__out[muro__n - 1 - muro__k];",
      "    muro__res = #{vcons_fn}(muro__k as #{g("Nat")}, #{g("erase")}(muro__val), muro__res);",
      "}"
    ]

    {:ok, {extract_xs ++ extract_ys ++ loop_lines, "muro__res", {:data, "Vec"}, st}}
  end

  defp rust_extract_vec(
         src_rn,
         dst,
         vec_ty,
         node_ty,
         vnil_var,
         vcons_var,
         owned_vec?,
         collapsed_vnil?,
         reused_vec?
       ) do
    hole_arm =
      if reused_vec?,
        do: ["            #{node_ty}::#{g("hole")} => ::std::process::abort(),"],
        else: []

    body_arm = [
      "            #{node_ty}::#{vcons_var}(_, muro__elem, muro__next) => {",
      "                let muro__val: f32 = match #{g("try_reveal")}::<f32>(muro__elem) {",
      "                    ::std::option::Option::Some(muro__v) => muro__v,",
      "                    ::std::option::Option::None => ::std::process::abort(),",
      "                };",
      "                #{dst}.push(muro__val);",
      "                muro__cur = muro__next;",
      "            }"
    ]

    cond do
      collapsed_vnil? ->
        [
          "let mut #{dst}: ::std::vec::Vec<f32> = ::std::vec::Vec::new();",
          "{",
          "    let mut muro__cur: &#{vec_ty} = &#{src_rn};",
          "    while let ::std::option::Option::Some(muro__node) = &muro__cur.0 {",
          "        match &**muro__node {"
        ] ++
          body_arm ++
          hole_arm ++
          [
            "        }",
            "    }",
            "}"
          ]

      owned_vec? ->
        [
          "let mut #{dst}: ::std::vec::Vec<f32> = ::std::vec::Vec::new();",
          "{",
          "    let mut muro__cur: &#{vec_ty} = &#{src_rn};",
          "    while let ::std::option::Option::Some(muro__node) = &muro__cur.0 {",
          "        match &**muro__node {",
          "            #{node_ty}::#{vnil_var} => break,"
        ] ++
          body_arm ++
          hole_arm ++
          [
            "        }",
            "    }",
            "}"
          ]

      true ->
        [
          "let mut #{dst}: ::std::vec::Vec<f32> = ::std::vec::Vec::new();",
          "{",
          "    let mut muro__cur: &#{vec_ty} = &#{src_rn};",
          "    loop {",
          "        match &*muro__cur.0 {",
          "            #{node_ty}::#{vnil_var} => break,"
        ] ++
          body_arm ++
          [
            "        }",
            "    }",
            "}"
          ]
    end
  end

  defp rust_gf_var(id, param_vars) do
    case Map.fetch(param_vars, id) do
      {:ok, rn} -> rn
      :error -> "muro__gf_#{id}"
    end
  end

  defp rust_gf_ty(:f32), do: "f32"
  defp rust_gf_ty(:wbool), do: "bool"
  defp rust_gf_ty(:u8), do: "u8"
  defp rust_gf_ty(:u32), do: "u32"
  defp rust_gf_ty(:u64), do: "u64"
  defp rust_gf_ty(:i64), do: "i64"

  defp rust_gf_expr({:var, id, _ty}, pv), do: rust_gf_var(id, pv)

  defp rust_gf_expr({:flit, bits}, _pv) do
    hex = bits |> Integer.to_string(16) |> String.pad_leading(8, "0")
    "f32::from_bits(0x#{hex}u32)"
  end

  defp rust_gf_expr({:fop1, :fneg, a}, pv), do: "muro__f32_neg(#{rust_gf_expr(a, pv)})"
  defp rust_gf_expr({:fop1, :frsqrt, a}, pv), do: "muro__f32_rsqrt(#{rust_gf_expr(a, pv)})"

  defp rust_gf_expr({:fop2, op, a, b}, pv) do
    fn_name =
      case op do
        :fadd -> "muro__f32_add"
        :fsub -> "muro__f32_sub"
        :fmul -> "muro__f32_mul"
        :fdiv -> "muro__f32_div"
        :fmin -> "muro__f32_min"
        :fmax -> "muro__f32_max"
      end

    "#{fn_name}(#{rust_gf_expr(a, pv)}, #{rust_gf_expr(b, pv)})"
  end

  defp rust_gf_expr({:fcmp, :flt, a, b}, pv),
    do: "(#{rust_gf_expr(a, pv)} < #{rust_gf_expr(b, pv)})"

  defp rust_gf_expr({:fcmp, :fle, a, b}, pv),
    do: "(#{rust_gf_expr(a, pv)} <= #{rust_gf_expr(b, pv)})"

  defp rust_gf_expr({:wbool, true}, _pv), do: "true"
  defp rust_gf_expr({:wbool, false}, _pv), do: "false"

  defp rust_gf_expr({:wlit, k, n}, _pv), do: r_lit(k, n)

  defp rust_gf_expr({:wop1, _k, :not, a}, pv), do: "(!(#{rust_gf_expr(a, pv)}))"

  defp rust_gf_expr({:wop2, _k, :add, a, b}, pv),
    do: "(#{rust_gf_expr(a, pv)}).wrapping_add(#{rust_gf_expr(b, pv)})"

  defp rust_gf_expr({:wop2, _k, :sub, a, b}, pv),
    do: "(#{rust_gf_expr(a, pv)}).wrapping_sub(#{rust_gf_expr(b, pv)})"

  defp rust_gf_expr({:wop2, _k, :mul, a, b}, pv),
    do: "(#{rust_gf_expr(a, pv)}).wrapping_mul(#{rust_gf_expr(b, pv)})"

  defp rust_gf_expr({:wop2, _k, op, a, b}, pv) when op in [:and, :or, :xor] do
    sym =
      case op do
        :and -> "&"
        :or -> "|"
        :xor -> "^"
      end

    "((#{rust_gf_expr(a, pv)}) #{sym} (#{rust_gf_expr(b, pv)}))"
  end

  defp rust_gf_expr({:wcmp, _k, op, a, b}, pv) do
    ae = rust_gf_expr(a, pv)
    be = rust_gf_expr(b, pv)

    case op do
      :eq -> "((#{ae}) == (#{be}))"
      :lt -> "({ let muro__a = #{ae}; let muro__b = #{be}; muro__a < muro__b })"
      :le -> "({ let muro__a = #{ae}; let muro__b = #{be}; muro__a <= muro__b })"
    end
  end

  defp rust_gf_expr({:wshift, k, op, a, amt}, pv) do
    w = Muro.Emit.Gfold2.word_width(k)

    if amt >= w and not (op == :shr and k == :i64) do
      r_lit(k, 0)
    else
      ae = rust_gf_expr(a, pv)

      cond do
        amt < w and op == :shl -> "((#{ae}) << #{amt})"
        amt < w and op == :shr -> "((#{ae}) >> #{amt})"
        true -> "(if (#{ae}) < 0i64 { -1i64 } else { 0i64 })"
      end
    end
  end

  defp rust_gf_expr({:if, c, t, f, _ty}, pv) do
    "(if #{rust_gf_expr(c, pv)} { #{rust_gf_expr(t, pv)} } else { #{rust_gf_expr(f, pv)} })"
  end

  defp rust_gf_expr({:let, id, ty, rhs, body}, pv) do
    if MapSet.member?(Muro.Emit.Gfold2.used_ids(body), id) do
      "{ let muro__gf_#{id}: #{rust_gf_ty(ty)} = #{rust_gf_expr(rhs, pv)}; #{rust_gf_expr(body, pv)} }"
    else
      rust_gf_expr(body, pv)
    end
  end

  defp bytes_image?(book, funs) do
    Enum.any?(funs, fn fun ->
      fun.ret == :slice or Enum.any?(fun.params, fn p -> Muro.IR.param_lay(p) == :slice end) or
        ir_bytes?(fun.body)
    end) or
      Enum.any?(data_decls(book), fn d ->
        Enum.any?(d.ctors, fn c -> Enum.any?(ctor_fields(book, c.name), &(&1 == :slice)) end)
      end)
  end

  defp ir_bytes?(t) when is_tuple(t) do
    case t do
      {:byt, _} -> true
      {:bcat, _, _} -> true
      {:blen, _} -> true
      {:beq, _, _} -> true
      {:bsub, _, _, _} -> true
      {:bget, _, _} -> true
      {:bunc, _} -> true
      {:btil, _, _} -> true
      {:baft, _, _} -> true
      {:bfold, _, _, _, _} -> true
      {:sbytes, _} -> true
      other -> other |> Tuple.to_list() |> Enum.any?(&ir_bytes?/1)
    end
  end

  defp ir_bytes?(t) when is_list(t), do: Enum.any?(t, &ir_bytes?/1)
  defp ir_bytes?(:slice), do: true
  defp ir_bytes?(_), do: false

  defp bytes_helpers(fv \\ "") do
    sl = g("slice")
    buf = g("bytes_buf")
    emp = g("slice_empty")
    stat = g("slice_static")
    shared = g("slice_shared")
    wrap = g("slice_of")
    sub = g("slice_sub")
    eq = g("slice_eq")
    cat = g("bytes_cat")
    get = g("slice_get")
    til = g("slice_until")
    aft = g("slice_after")
    unc = g("slice_uncons")
    pop = g("slice_pop")

    """
    // `Grown` is the buffer `#{cat}` writes. A view that holds the only
    // share of it, from its start, grows it in place. Every other view
    // copies, so a buffer another view reads is never written.
    #[derive(::std::clone::Clone)]
    enum #{buf} {
        Static(&'static [u8]),
        Shared(::std::sync::Arc<[u8]>),
        Grown(::std::sync::Arc<::std::vec::Vec<u8>>),
    }

    #[derive(::std::clone::Clone)]
    pub struct #{sl} {
        #{fv}buf: #{buf},
        #{fv}off: usize,
        #{fv}n: usize,
    }

    impl #{sl} {
        pub fn as_bytes(&self) -> &[u8] {
            let all: &[u8] = match &self.buf {
                #{buf}::Static(b) => b,
                #{buf}::Shared(b) => b,
                #{buf}::Grown(b) => b.as_slice(),
            };
            &all[self.off..self.off + self.n]
        }

        pub fn len(&self) -> usize {
            self.n
        }

        pub fn is_empty(&self) -> bool {
            self.n == 0
        }
    }

    impl ::std::cmp::PartialEq for #{sl} {
        fn eq(&self, other: &Self) -> bool {
            self.as_bytes() == other.as_bytes()
        }
    }

    impl ::std::cmp::Eq for #{sl} {}

    impl ::std::hash::Hash for #{sl} {
        fn hash<H: ::std::hash::Hasher>(&self, state: &mut H) {
            ::std::hash::Hash::hash(self.as_bytes(), state)
        }
    }

    impl ::std::fmt::Debug for #{sl} {
        fn fmt(&self, f: &mut ::std::fmt::Formatter<'_>) -> ::std::fmt::Result {
            ::std::fmt::Debug::fmt(self.as_bytes(), f)
        }
    }

    fn #{emp}() -> #{sl} {
        #{stat}(&[])
    }

    pub fn #{stat}(b: &'static [u8]) -> #{sl} {
        #{sl} {
            buf: #{buf}::Static(b),
            off: 0,
            n: b.len(),
        }
    }

    pub fn #{shared}(b: ::std::sync::Arc<[u8]>) -> #{sl} {
        let n = b.len();
        #{sl} {
            buf: #{buf}::Shared(b),
            off: 0,
            n: n,
        }
    }

    pub fn #{wrap}(b: &[u8]) -> #{sl} {
        if b.is_empty() {
            #{emp}()
        } else {
            #{shared}(::std::sync::Arc::from(b))
        }
    }

    fn #{sub}(s: #{sl}, off: u64, len: u64) -> #{sl} {
        if off > s.n as u64 || len > (s.n as u64) - off {
            #{emp}()
        } else {
            #{sl} {
                buf: s.buf,
                off: s.off + off as usize,
                n: len as usize,
            }
        }
    }

    // Equality, indexing, and narrowing read a borrowed view, so they
    // take no share of a buffer.
    fn #{eq}(a: &[u8], b: &[u8]) -> bool {
        a == b
    }

    fn #{g("bytes_sub")}(s: &[u8], off: u64, len: u64) -> &[u8] {
        if off > s.len() as u64 || len > (s.len() as u64) - off {
            &[]
        } else {
            &s[off as usize..(off + len) as usize]
        }
    }

    fn #{g("bytes_until")}(s: &[u8], b: u8) -> &[u8] {
        match s.iter().position(|&c| c == b) {
            ::std::option::Option::Some(i) => &s[..i],
            ::std::option::Option::None => s,
        }
    }

    fn #{g("bytes_after")}(s: &[u8], b: u8) -> &[u8] {
        match s.iter().position(|&c| c == b) {
            ::std::option::Option::Some(i) => &s[i + 1..],
            ::std::option::Option::None => &[],
        }
    }

    fn #{cat}(a: #{sl}, b: #{sl}) -> #{sl} {
        let n = match a.n.checked_add(b.n) {
            ::std::option::Option::Some(n) => n,
            ::std::option::Option::None => ::std::process::abort(),
        };
        if n == 0 {
            return #{emp}();
        }
        if b.n == 0 {
            return a;
        }
        let #{sl} { buf, off, n: an } = a;
        if let #{buf}::Grown(mut g) = buf {
            if off == 0 {
                // `b` cannot view this buffer here: it would hold a share.
                if let ::std::option::Option::Some(v) = ::std::sync::Arc::get_mut(&mut g) {
                    v.truncate(an);
                    v.extend_from_slice(b.as_bytes());
                    return #{sl} {
                        buf: #{buf}::Grown(g),
                        off: 0,
                        n: n,
                    };
                }
            }
            return #{g("bytes_fresh")}(&g[off..off + an], b.as_bytes(), n);
        }
        let a = #{sl} {
            buf: buf,
            off: off,
            n: an,
        };
        #{g("bytes_fresh")}(a.as_bytes(), b.as_bytes(), n)
    }

    fn #{g("bytes_fresh")}(a: &[u8], b: &[u8], n: usize) -> #{sl} {
        let mut v = ::std::vec::Vec::<u8>::with_capacity(n);
        v.extend_from_slice(a);
        v.extend_from_slice(b);
        #{sl} {
            buf: #{buf}::Grown(::std::sync::Arc::new(v)),
            off: 0,
            n: n,
        }
    }

    fn #{get}(s: &[u8], i: u64) -> ::std::option::Option<u8> {
        if i >= s.len() as u64 {
            ::std::option::Option::None
        } else {
            ::std::option::Option::Some(s[i as usize])
        }
    }

    fn #{til}(s: #{sl}, b: u8) -> #{sl} {
        match s.as_bytes().iter().position(|&c| c == b) {
            ::std::option::Option::Some(i) => #{sl} {
                buf: s.buf,
                off: s.off,
                n: i,
            },
            ::std::option::Option::None => s,
        }
    }

    fn #{aft}(s: #{sl}, b: u8) -> #{sl} {
        match s.as_bytes().iter().position(|&c| c == b) {
            ::std::option::Option::Some(i) => #{sl} {
                buf: s.buf,
                off: s.off + i + 1,
                n: s.n - i - 1,
            },
            ::std::option::Option::None => #{emp}(),
        }
    }

    fn #{unc}(s: &#{sl}) -> ::std::option::Option<(u8, #{sl})> {
        match s.as_bytes().first() {
            ::std::option::Option::Some(&c) => ::std::option::Option::Some((
                c,
                #{sl} {
                    buf: s.buf.clone(),
                    off: s.off + 1,
                    n: s.n - 1,
                },
            )),
            ::std::option::Option::None => ::std::option::Option::None,
        }
    }

    fn #{pop}(s: &mut #{sl}) -> ::std::option::Option<u8> {
        let c = *s.as_bytes().first()?;
        s.off += 1;
        s.n -= 1;
        ::std::option::Option::Some(c)
    }
    """
    |> String.trim()
  end

  defp string_image?(book, funs) do
    Enum.any?(funs, fn fun ->
      string_lay?(fun.ret) or Enum.any?(fun.params, fn p -> string_lay?(Muro.IR.param_lay(p)) end) or
        ir_string?(fun.body)
    end) or
      Enum.any?(data_decls(book), fn d ->
        Enum.any?(d.ctors, fn c -> Enum.any?(ctor_fields(book, c.name), &string_lay?/1) end)
      end)
  end

  defp string_lay?(:string), do: true
  defp string_lay?({:opt, a}), do: string_lay?(a)
  defp string_lay?({:pair, a, b}), do: string_lay?(a) or string_lay?(b)
  defp string_lay?({:stream, a}), do: string_lay?(a)
  defp string_lay?(_), do: false

  defp ir_string?(t) when is_tuple(t) do
    case t do
      {:str, _} -> true
      {:scat, _, _} -> true
      {:slen, _} -> true
      {:seq, _, _} -> true
      {:sbytes, _} -> true
      other -> other |> Tuple.to_list() |> Enum.any?(&ir_string?/1)
    end
  end

  defp ir_string?(t) when is_list(t), do: Enum.any?(t, &ir_string?/1)
  defp ir_string?(:string), do: true
  defp ir_string?(_), do: false

  defp string_helpers(bytes?, fv \\ "") do
    ty = g("str")
    buf = g("str_buf")
    emp = g("str_empty")
    stat = g("str_static")
    shared = g("str_shared")
    wrap = g("str_of")
    eq = g("str_eq")
    cat = g("str_cat")
    len = g("str_len")

    """
    #[derive(::std::clone::Clone)]
    enum #{buf} {
        Static(&'static str),
        Shared(::std::sync::Arc<str>),
    }

    #[derive(::std::clone::Clone)]
    pub struct #{ty} {
        #{fv}buf: #{buf},
    }

    impl #{ty} {
        pub fn as_str(&self) -> &str {
            match &self.buf {
                #{buf}::Static(s) => s,
                #{buf}::Shared(s) => s,
            }
        }

        pub fn as_bytes(&self) -> &[u8] {
            self.as_str().as_bytes()
        }

        pub fn len(&self) -> usize {
            self.as_str().len()
        }

        pub fn is_empty(&self) -> bool {
            self.as_str().is_empty()
        }
    }

    impl ::std::cmp::PartialEq for #{ty} {
        fn eq(&self, other: &Self) -> bool {
            self.as_str() == other.as_str()
        }
    }

    impl ::std::cmp::Eq for #{ty} {}

    impl ::std::hash::Hash for #{ty} {
        fn hash<H: ::std::hash::Hasher>(&self, state: &mut H) {
            ::std::hash::Hash::hash(self.as_str(), state)
        }
    }

    impl ::std::fmt::Debug for #{ty} {
        fn fmt(&self, f: &mut ::std::fmt::Formatter<'_>) -> ::std::fmt::Result {
            ::std::fmt::Debug::fmt(self.as_str(), f)
        }
    }

    impl ::std::fmt::Display for #{ty} {
        fn fmt(&self, f: &mut ::std::fmt::Formatter<'_>) -> ::std::fmt::Result {
            f.write_str(self.as_str())
        }
    }

    fn #{emp}() -> #{ty} {
        #{stat}("")
    }

    pub fn #{stat}(s: &'static str) -> #{ty} {
        #{ty} {
            buf: #{buf}::Static(s),
        }
    }

    pub fn #{shared}(s: ::std::sync::Arc<str>) -> #{ty} {
        #{ty} {
            buf: #{buf}::Shared(s),
        }
    }

    pub fn #{wrap}(s: &str) -> #{ty} {
        if s.is_empty() {
            #{emp}()
        } else {
            #{shared}(::std::sync::Arc::from(s))
        }
    }

    fn #{eq}(a: &str, b: &str) -> bool {
        a == b
    }

    fn #{cat}(a: #{ty}, b: #{ty}) -> #{ty} {
        let n = match a.len().checked_add(b.len()) {
            ::std::option::Option::Some(n) => n,
            ::std::option::Option::None => ::std::process::abort(),
        };
        if n == 0 {
            return #{emp}();
        }
        let mut s = ::std::string::String::with_capacity(n);
        s.push_str(a.as_str());
        s.push_str(b.as_str());
        #{shared}(::std::sync::Arc::from(s))
    }

    // Counts Unicode scalars. A `#{ty}` holds a `str`, so it is well-formed UTF-8.
    fn #{len}(s: &str) -> #{g("Nat")} {
        match ::std::primitive::u64::try_from(s.chars().count()) {
            ::std::result::Result::Ok(#{g("k")}) => #{g("k")},
            ::std::result::Result::Err(_) => panic!("muro Nat overflow"),
        }
    }
    """
    |> String.trim()
    |> then(fn body -> if bytes?, do: body <> "\n\n" <> rust_str_bytes(), else: body end)
  end

  defp rust_str_bytes do
    ty = g("str")
    buf = g("str_buf")
    sl = g("slice")

    """
    fn #{g("str_bytes")}(s: #{ty}) -> #{sl} {
        match s.buf {
            #{buf}::Static(t) => #{g("slice_static")}(t.as_bytes()),
            #{buf}::Shared(t) => #{g("slice_shared")}(::std::sync::Arc::<[u8]>::from(t)),
        }
    }
    """
    |> String.trim()
  end

  @doc false
  # A Rust string literal for the UTF-8 octets `bin`. Printable ASCII
  # other than `"` and `\\` is itself; every other scalar is `\\u{…}`.
  def str_literal(bin) when is_binary(bin) do
    body =
      bin
      |> String.to_charlist()
      |> Enum.map_join(fn
        c when c >= 0x20 and c < 0x7F and c not in [?", ?\\] -> <<c>>
        c -> "\\u{" <> Integer.to_string(c, 16) <> "}"
      end)

    "\"" <> body <> "\""
  end
end
