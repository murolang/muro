defmodule Muro.Emit.FSharpTest do
  @moduledoc """
  Emit a book's closed equations as one F# xUnit file.

  The candidates and the structural skips are `Muro.Emit.Equations`.
  Each candidate is one `[<Fact>]`, in book order. A skip is a `[<Fact>]`
  with `Skip` set, and it is also returned in `skips`. Nothing is
  dropped. A comment above the fact is `"<file>:<line> <def-name>"`,
  the same text as `DisplayName`.

  With no `impl:`, a fact that reduces on both sides compares the two
  normal forms, and that file compiles in a project that references
  xUnit and nothing else. A param equation, or a side that does not
  reduce to a value, still names a host module (the file stem, unless
  `impl:` names one). There is no F# image beside the file. `impl:`
  names a module and the left-hand side is a call of that module. Every
  framework reference and every `impl:` call is written with `global.`,
  so neither `MuroValues` nor a test binding can shadow `Xunit`,
  `System`, or the implementation module. The path is fixed when the
  file is written. There is no environment override.

  Output matches default Fantomas 6 and 7 formatting, so running
  `fantomas` leaves generated files unchanged and keeps `muro gen
  --check` passing.

  The value helpers live in a nested `module MuroValues`. The name is
  reserved, so a constructor or a test binding that would take it is
  rewritten.

  `print_value/2` is the one place a value becomes an F# expression.

  `Nat` is `bigint`. A `Nat` is unbounded, and a fixed-width integer
  would wrap. The digits are parsed with
  `global.System.Globalization.NumberStyles.None` and
  `global.System.Globalization.CultureInfo.InvariantCulture`, so the
  literal does not depend on the host culture and the file needs no
  `open` declarations. Machine words are the matching F# integers:
  `byte`, `uint32`, `uint64`, and `int64`. `I64` is the signed
  residue. `global.System.Int64.MinValue` is that constant. F# accepts
  `-9223372036854775808L`. The name is the clearer spelling, and it
  is the constant the C# suite prints as `long.MinValue`.

  `WBool` is the F# `bool` `true` or `false`. `global.Xunit.Assert.Equal`
  compares those values. The xUnit analyzer diagnostic xUnit2004, which
  rejects `Assert.Equal` on two raw `bool`s, runs on C# and does not
  run on F#.

  A constructor is a single-case discriminated union. Equality is
  structural, which is what `Assert.Equal` uses. A union that held a
  `byte[]` would compare that field by reference, so bytes are a
  union of a lowercase hex `string`. Strings and atoms are strings
  inside a union for an atom, so an atom does not equal a string of
  the same characters. A pair is a tuple. `tt` is a nullary case,
  not `null`.

  A case whose spelling does not start with an uppercase letter is
  declared with `[<RequireQualifiedAccess>]`. `red` is
  `MuroValues.red.red`. `_red` is `MuroValues._red._red`. `_Red` is
  `MuroValues._Red._Red`. Without that attribute the F# compiler
  rejects the case (FS0053). An uppercase case is the value itself:
  `MuroValues.Unit`. A keyword is written in double backticks, and so
  is a bare `_`, because `_` is not an identifier (FS0010). `class`
  is ```class```. `_` is ```_```. `record` is not a keyword, so it
  stays `record`.

  A test binding named `Equals`, `GetHashCode`, `GetType`,
  `ToString`, `Finalize`, or `MemberwiseClone` hides `obj` and xUnit
  refuses the first four by name. Each gains a trailing `_`.
  Backticks do not rename them.
  """

  alias Muro.{Ast, Check, Emit, Word}
  alias Muro.Emit.{Equations, Name}

  @i64_mod 18_446_744_073_709_551_616
  @i64_half 9_223_372_036_854_775_808
  @i64_min -9_223_372_036_854_775_808

  # Default Fantomas 6 and 7 width thresholds.
  @max_line_length 120
  @max_fn_binding_width 40

  # F# keywords, including the operator keywords, the words the
  # language reserves for later (such as `params`), and compiler
  # generated literals (`__LINE__`, `__SOURCE_FILE__`,
  # `__SOURCE_DIRECTORY__`). A double-backticked spelling is that
  # identifier. `record`, `field`, `extension`, and `allows` are not
  # keywords here. `_` is included because a bare underscore is the
  # wildcard, not an identifier (FS0010).
  @keywords MapSet.new(~w(
    _ __LINE__ __SOURCE_DIRECTORY__ __SOURCE_FILE__
    abstract and as assert asr atomic base begin break checked class
    component const constraint constructor continue default delegate do
    done downcast downto eager elif else end event exception extern
    external false finally fixed for fun function functor global if in
    include inherit inline interface internal land lazy let lor lsl lsr
    lxor match member method mixin mod module mutable namespace new not
    null object of open or override parallel params private process
    protected public pure rec return sealed sig static struct tailcall
    then to trait true try type upcast use val virtual void volatile
    when while with yield
  ))

  # Bindings that hide `obj`, or that xUnit rejects as test names.
  # Backticks are the same identifier, so the suffix is a different name.
  @object_methods MapSet.new(~w(
    Equals GetHashCode GetType ToString Finalize MemberwiseClone
  ))

  # Nested in the test module. A constructor or a test binding that
  # folds to one of these takes the next free spelling. The helper
  # module is `MuroValues`, not `Values`, so an impl or stem named
  # `Values` is not the helper module.
  @helper_types MapSet.new(~w(
    Unit MuroBytes MuroAtom MuroNone MuroSome MuroNat MuroValues
  ))

  @reserved_methods MapSet.new(["MURO_BOOK", "MuroValues"])

  @doc """
  `{:ok, %{source: source, skips: skips, tests: n}}` or
  `{:error, message}` when the book does not check, or when `impl:`
  is not an F# module name.

  `book` is the checked book from `Muro.Load.file/2`, without the
  prelude. `opts` accepts `:fuel`, `:root`, `:book`, `:imports`,
  `:impl` (an F# module), and `:namespace` (an F# namespace prefix so
  the emitted declaration is `module <Namespace>.<stem>Tests`). `tests`
  counts the equations that run. Skips are separate, and every
  candidate is one or the other.

  `Ast.book_to_db/2` is called with `params: :open`.
  """
  def render(path, book, opts \\ []) when is_binary(path) and is_list(book) and is_list(opts) do
    {impl, explicit?} = impl_of(path, opts)
    namespace = Keyword.get(opts, :namespace)

    with :ok <- impl_error(impl),
         :ok <- namespace_error(namespace) do
      render_noted(path, book, opts, impl, explicit?, namespace)
    end
  end

  @doc """
  Print one closed normal form as an F# expression.

  `{:ok, source}` or `{:error, reason}`. `reason` is `:function`,
  `:stream`, `:machine`, `:open`, `:shape`, or `{:text, message}`.
  `book` is the named book, so declared constructors are recognized.
  """
  def print_value(term, book) when is_list(book) do
    gloss = glossary(book)

    case typed(peel(term), book, gloss) do
      {:ok, expr, _ty, _used} -> {:ok, flat_expr(expr)}
      {:error, _} = err -> err
    end
  end

  @doc """
  F# identifier of one source name, before a collision suffix.

  A hyphen folds to `_`. Any other character outside `[A-Za-z0-9_]`
  becomes `_`. An empty result, or one that starts with a digit, gains
  the prefix `muro_`. A name that hides `obj` gains a trailing `_`.
  A keyword is written in double backticks, and so is a bare `_`.
  `red` stays `red`. `_red` stays `_red`.
  """
  def ident(name) when is_binary(name), do: finish_method(fold_plain(name))

  @doc """
  Type identifier of one source name, before a collision suffix.

  The fold is `ident/1`. A keyword is written in double backticks,
  and so is a bare `_`. A type does not gain the trailing `_` of an
  `obj` method, so `Equals` stays `Equals`. A name that does not
  start with an uppercase letter stays as folded: `red` is `red`,
  `_red` is `_red`, `_Red` is `_Red`. The declaration then carries
  `RequireQualifiedAccess`.
  """
  def type_ident(name) when is_binary(name), do: finish_type(fold_plain(name))

  @doc """
  Test module for `path`. The stem is folded, then `Tests` is appended.
  `rounding.muro` is `roundingTests`. `word-kind.muro` is
  `word_kindTests`. `class.muro` is `classTests`. When `namespace` is
  set, it prefixes the module name: `Acme.Billing` and `rounding.muro`
  produce `Acme.Billing.roundingTests`.
  """
  def module_name(path, namespace \\ nil)

  def module_name(path, nil) when is_binary(path) do
    path |> Path.basename(".muro") |> fold_plain() |> then(&finish_keyword(&1 <> "Tests"))
  end

  def module_name(path, namespace) when is_binary(path) and is_binary(namespace) do
    namespace <> "." <> module_name(path, nil)
  end

  @doc """
  Default module the tests call when an equation does not reduce to a
  value. `rounding.muro` is `rounding`. `class.muro` is ```class```.
  `2nd.muro` is `muro_2nd`.
  """
  def impl_type(path) when is_binary(path) do
    path |> Path.basename(".muro") |> fold_plain() |> finish_keyword()
  end

  @doc """
  True when `name` is an F# module name. Each segment is an identifier
  that is not a keyword, or a double-backticked identifier. A bare
  keyword is refused. An empty segment is refused. `Host.Rounding` and
  ```class``` are accepted. `class`, `let`, `1bad`, `.Rounding`, and
  `Rounding.` are not.
  """
  def module_name?(name) when is_binary(name) and name != "" do
    case split_module(name) do
      {:ok, segs} -> Enum.all?(segs, &module_segment?/1)
      :error -> false
    end
  end

  def module_name?(_other), do: false

  @doc """
  True when `name` is an F# namespace name. Segments are split on `.`
  outside double backticks. Each segment is an identifier that is not
  a keyword, or a double-backticked identifier. A bare keyword is
  refused. An empty segment is refused. `Acme.Billing` and
  `Acme.``class``` are accepted. `class`, `let`, `1bad`, `.Billing`,
  and `Billing.` are not.
  """
  def namespace_name?(name) when is_binary(name) and name != "", do: module_name?(name)
  def namespace_name?(_other), do: false

  defp render_noted(path, book, opts, impl, explicit?, namespace) do
    gloss = glossary(book)

    with {:ok, collected} <-
           Equations.collect(path, book, collect_opts(opts, gloss)) do
      items =
        if explicit?,
          do: collected.items,
          else: oracle_items(collected.items, book, collected.ctx)

      items = assign_funs(items)
      {tests, skips} = partition(items)
      used = collect_used(tests)

      source =
        source(collected.ctx, impl, explicit?, module_name(path, namespace), items, used, gloss)

      {:ok, %{source: source, skips: skips, tests: length(tests)}}
    end
  end

  defp collect_opts(opts, gloss) do
    Keyword.merge(opts,
      print: fn term, scope ->
        case typed(peel(term), scope, gloss) do
          {:ok, expr, _ty, used} -> {:ok, {expr, used}}
          {:error, _} = err -> err
        end
      end,
      names: &method_names/1,
      words: true
    )
  end

  defp impl_of(path, opts) do
    case Keyword.get(opts, :impl) do
      name when is_binary(name) and name != "" -> {name, true}
      _other -> {impl_type(path), false}
    end
  end

  defp impl_error(impl) do
    if module_name?(impl) do
      :ok
    else
      {:error, "impl must be an F# module name, got: #{inspect(impl)}"}
    end
  end

  defp namespace_error(nil), do: :ok

  defp namespace_error(namespace) do
    if namespace_name?(namespace) do
      :ok
    else
      {:error, "namespace must be an F# namespace name, got: #{inspect(namespace)}"}
    end
  end

  # The collector's left-hand side is a call. Print the normal form of
  # the whole left-hand side when it has one, so the fact names no host
  # module. A param, or a term this printer cannot write, keeps the call.
  defp oracle_items(items, book, ctx) do
    Enum.map(items, fn
      {:test, test} = item ->
        case evidence_lhs(book, ctx, test) do
          nil ->
            item

          lhs ->
            case normalize_print(lhs, ctx) do
              {:ok, source} -> {:test, %{test | lhs: {:value, source}}}
              :error -> item
            end
        end

      other ->
        other
    end)
  end

  defp evidence_lhs(book, ctx, test) do
    Enum.find_value(book, fn d ->
      if evidence?(d) and d.name == test.name and line_of(d) == test.line and
           Equations.display_for(d, ctx) == test.file do
        case Map.get(d, :type) do
          {:idt, _ty, lhs, _rhs} -> lhs
          _other -> nil
        end
      end
    end)
  end

  defp evidence?(d) do
    Map.get(d, :kind, :def) == :def and Map.get(d, :mode) == :evidence
  end

  defp normalize_print(term, ctx) do
    with {:ok, db} <- Ast.to_db(term),
         {:ok, nf} <- Check.normalize(ctx.db, db, ctx.fuel),
         {:ok, source} <- ctx.print.(nf, ctx.scope) do
      {:ok, source}
    else
      _other -> :error
    end
  end

  defp line_of(%{loc: {line, _col}}), do: line
  defp line_of(_other), do: 0

  defp method_names(book) do
    {map, _} =
      Enum.reduce(Emit.run_defs(book), {%{}, MapSet.new()}, fn %{name: name}, {map, used} ->
        {emitted, used} = claim_method(name, used, MapSet.new())
        {Map.put(map, name, emitted), used}
      end)

    map
  end

  defp assign_funs(items) do
    {rev, _used} =
      Enum.reduce(items, {[], @reserved_methods}, fn {tag, row}, {acc, used} ->
        {fun, used} = claim_method(row.name, used, @reserved_methods)
        {[{tag, Map.put(row, :fs_fun, fun)} | acc], used}
      end)

    Enum.reverse(rev)
  end

  defp claim_method(name, used, reserved) do
    claim_free(fold_plain(name), used, &finish_method/1, reserved)
  end

  defp claim_type(name, used) do
    claim_free(fold_plain(name), used, &finish_type/1, @helper_types)
  end

  # `Name.claim` records the folded spelling. `finish_method` then
  # rewrites `Equals` to `Equals_` and `class` to ```class```. Record
  # that finished spelling, or the next evidence takes the same identifier.
  defp claim_free(base, used, finish, reserved) do
    {chosen, used} = Name.claim(base, used)
    finished = finish.(chosen)

    if MapSet.member?(reserved, finished) or
         (finished != chosen and MapSet.member?(used, finished)) do
      claim_free(base, MapSet.put(used, finished), finish, reserved)
    else
      {finished, MapSet.put(used, finished)}
    end
  end

  defp fold_plain(name) do
    folded =
      name
      |> String.replace("-", "_")
      |> String.replace(~r/[^A-Za-z0-9_]/u, "_")

    cond do
      folded == "" -> "muro_"
      String.match?(folded, ~r/\A[0-9]/) -> "muro_" <> folded
      true -> folded
    end
  end

  defp finish_method(name) do
    name = if MapSet.member?(@object_methods, name), do: name <> "_", else: name
    finish_keyword(name)
  end

  defp finish_type(name), do: finish_keyword(name)

  defp finish_keyword(name) do
    if keyword?(name), do: "``" <> name <> "``", else: name
  end

  defp keyword?(name), do: MapSet.member?(@keywords, name)

  # FS0053: a case whose name does not start with an uppercase letter
  # needs RequireQualifiedAccess. `_red` and `_Red` both qualify.
  # The value is then `Type.case`. `Unit` does not.
  defp rqa?(name) do
    bare = String.trim(name, "`")

    case bare do
      <<c, _::binary>> when c in ?A..?Z -> false
      _ -> true
    end
  end

  defp split_module(name), do: split_module(name, [], [], false)

  defp split_module(<<>>, acc, segs, false) do
    seg = iodata_seg(acc)
    if seg == "", do: :error, else: {:ok, Enum.reverse([seg | segs])}
  end

  defp split_module(<<>>, _acc, _segs, true), do: :error

  defp split_module(<<".", rest::binary>>, acc, segs, false) do
    seg = iodata_seg(acc)

    if seg == "" do
      :error
    else
      split_module(rest, [], [seg | segs], false)
    end
  end

  defp split_module(<<"``", rest::binary>>, acc, segs, in_tick) do
    split_module(rest, ["``" | acc], segs, not in_tick)
  end

  defp split_module(<<c::utf8, rest::binary>>, acc, segs, in_tick) do
    split_module(rest, [<<c::utf8>> | acc], segs, in_tick)
  end

  defp iodata_seg(acc) do
    acc |> Enum.reverse() |> IO.iodata_to_binary()
  end

  defp module_segment?(seg) do
    cond do
      String.starts_with?(seg, "``") ->
        String.match?(seg, ~r/\A``[A-Za-z_][A-Za-z0-9_]*``\z/)

      true ->
        identifier?(seg) and not keyword?(seg)
    end
  end

  defp identifier?(name), do: String.match?(name, ~r/\A[A-Za-z_][A-Za-z0-9_]*\z/)

  defp partition(items) do
    {tests, skips} =
      Enum.reduce(items, {[], []}, fn
        {:test, test}, {tests, skips} -> {[test | tests], skips}
        {:skip, skip}, {tests, skips} -> {tests, [skip | skips]}
      end)

    {Enum.reverse(tests), Enum.reverse(skips)}
  end

  defp source(ctx, impl, explicit?, mod, items, used, gloss) do
    parts =
      [header(ctx, impl, explicit?), module_src(ctx, mod, impl, items, used, gloss)]
      |> Enum.reject(&(&1 == ""))

    Enum.join(parts, "\n\n") <> "\n"
  end

  defp header(ctx, impl, explicit?) do
    display = one_line(ctx.display)

    call =
      if explicit? do
        "Each fact calls #{impl}."
      else
        "Each fact compares the two normal forms. A call names #{impl}."
      end

    """
    // Closed equations of #{display} as F# tests.
    // #{call}
    // A skipped fact records an equation this encoding does not write.
    """
    |> String.trim_trailing("\n")
  end

  # A file in a multi-file project starts with `module Name` and no `=`.
  # FS0222 rejects the equals form there. Declarations of that module
  # sit at column 0. A nested module still uses `=`.
  defp module_src(ctx, mod, impl, items, used, gloss) do
    body =
      [const_src(ctx), values_src(used, gloss), tests_src(items, impl)]
      |> Enum.reject(&(&1 == ""))
      |> Enum.join("\n\n")

    "module #{mod}\n\n" <> body
  end

  defp const_src(ctx) do
    "let MURO_BOOK = #{fs_str(ctx.hash)}"
  end

  defp values_src(used, gloss) do
    rows = helper_rows(used) ++ ctor_rows(used, gloss)

    if rows == [] do
      ""
    else
      body = Enum.join(rows, "\n\n")

      "module MuroValues =\n" <> indent(body, 4)
    end
  end

  defp helper_rows(used) do
    rows =
      []
      |> add_row(used.unit, "type Unit = | Unit")
      |> add_row(used.bytes, "type MuroBytes = MuroBytes of string")
      |> add_row(used.atom, "type MuroAtom = MuroAtom of string")
      |> add_row(used.none, "type MuroNone = | MuroNone")
      |> add_row(used.some, "type MuroSome<'T0> = MuroSome of 'T0")

    if used.nat do
      rows ++
        [
          """
          let MuroNat (digits: string) : bigint =
              bigint.Parse(
                  digits,
                  global.System.Globalization.NumberStyles.None,
                  global.System.Globalization.CultureInfo.InvariantCulture
              )
          """
          |> String.trim_trailing("\n")
        ]
    else
      rows
    end
  end

  defp add_row(rows, true, row), do: rows ++ [row]
  defp add_row(rows, false, _row), do: rows

  defp ctor_rows(used, gloss) do
    gloss.order
    |> Enum.filter(&MapSet.member?(used.ctors, &1))
    |> Enum.map(fn name ->
      info = Map.fetch!(gloss.ctors, name)
      union_decl(info.fs, info.live)
    end)
  end

  defp union_decl(name, 0) do
    head = if rqa?(name), do: "[<RequireQualifiedAccess>]\n", else: ""
    flat = "type #{name} = | #{name}"

    body =
      if 4 + String.length(flat) <= @max_line_length do
        flat
      else
        "type #{name} =\n    | #{name}"
      end

    head <> body
  end

  defp union_decl(name, n) when n > 0 do
    head = if rqa?(name), do: "[<RequireQualifiedAccess>]\n", else: ""
    params = Enum.map_join(0..(n - 1), ", ", &"'T#{&1}")
    fields = Enum.map_join(0..(n - 1), " * ", &"'T#{&1}")
    flat = "type #{name}<#{params}> = #{name} of #{fields}"

    body =
      if 4 + String.length(flat) <= @max_line_length do
        flat
      else
        "type #{name}<#{params}> =\n    | #{name} of #{fields}"
      end

    head <> body
  end

  defp tests_src([], _impl), do: ""
  defp tests_src(items, impl), do: Enum.map_join(items, "\n\n", &test_clause(&1, impl))

  defp test_clause({:test, test}, impl) do
    {_id, message} = Equations.label(test)

    assert_call =
      {:call, "global.Xunit.Assert.Equal", false,
       [side_expr(test.rhs, impl), side_expr(test.lhs, impl)]}

    flat_body = flat_expr(assert_call)
    single_line = "let #{test.fs_fun} () = #{flat_body}"

    binding =
      if String.length(flat_body) < @max_fn_binding_width and
           String.length(single_line) <= @max_line_length do
        single_line
      else
        "let #{test.fs_fun} () =\n    " <> format_expr(assert_call, 4, 4)
      end

    """
    // #{one_line(message)}
    [<global.Xunit.Fact(DisplayName = #{fs_str(message)})>]
    #{binding}
    """
    |> String.trim_trailing("\n")
  end

  defp test_clause({:skip, skip}, _impl) do
    {_id, message} = Equations.label(skip)
    reason = "#{skip.name} (#{skip.file}:#{skip.line}): #{skip.reason}"

    disp = fs_str(message)
    skip_str = fs_str(reason)
    flat_attr = "[<global.Xunit.Fact(DisplayName = #{disp}, Skip = #{skip_str})>]"

    attr =
      if String.length(flat_attr) <= @max_line_length + 3 do
        flat_attr
      else
        disp_arg = format_named_attr("DisplayName", disp, 20)
        skip_arg = format_named_attr("Skip", skip_str, 20)
        "[<global.Xunit.Fact(#{disp_arg},\n                    #{skip_arg})>]"
      end

    single_skip = "let #{skip.fs_fun} () = ()"

    binding =
      if String.length(single_skip) <= @max_line_length do
        single_skip
      else
        "let #{skip.fs_fun} () =\n    ()"
      end

    """
    // #{one_line(message)}
    #{attr}
    #{binding}
    """
    |> String.trim_trailing("\n")
  end

  # The right-hand side is the expected value. `Assert.Equal` takes
  # that argument first. A call is tupled, so it is an F# function of
  # one tuple or a .NET method. Every impl path is written `global.T`,
  # so neither `MuroValues` nor a test binding matching the root segment
  # can shadow it.
  defp side_expr({:call, fun, args}, impl) do
    {:call, "#{qualify_impl(impl)}.#{fun}", space_before_paren?(fun),
     Enum.map(args, &elem(&1, 0))}
  end

  defp side_expr({:value, {expr, _used}}, _impl), do: expr

  defp qualify_impl(impl), do: "global." <> impl

  # Fantomas default `fsharp_space_before_lowercase_invocation = true`
  # omits the space before `(` only for an unbackticked identifier that
  # starts with an ASCII uppercase letter.
  defp space_before_paren?(<<c, _::binary>>) when c in ?A..?Z, do: false
  defp space_before_paren?(_name), do: true

  defp flat_expr({:lit, text}), do: text

  defp flat_expr({:call, head, space?, []}) do
    sep = if space?, do: " ", else: ""
    "#{head}#{sep}()"
  end

  defp flat_expr({:call, head, space?, args}) do
    sep = if space?, do: " ", else: ""
    "#{head}#{sep}(#{Enum.map_join(args, ", ", &flat_expr/1)})"
  end

  defp flat_expr({:pair, a, b}) do
    "(#{flat_expr(a)}, #{flat_expr(b)})"
  end

  defp format_expr({:lit, text}, _col, _indent), do: text

  defp format_expr({:call, _head, _space?, []} = call, _col, _indent), do: flat_expr(call)

  defp format_expr({:call, head, space?, args} = call, col, indent) do
    flat = flat_expr(call)

    if col + String.length(flat) <= @max_line_length do
      flat
    else
      sep = if space?, do: " ", else: ""
      arg_indent = indent + 4
      arg_pad = String.duplicate(" ", arg_indent)
      close_pad = String.duplicate(" ", col)

      formatted_args =
        args
        |> Enum.map(fn arg -> arg_pad <> format_expr(arg, arg_indent, arg_indent) end)
        |> Enum.join(",\n")

      "#{head}#{sep}(\n#{formatted_args}\n#{close_pad})"
    end
  end

  defp format_expr({:pair, a, b} = pair, col, indent) do
    flat = flat_expr(pair)

    # Fantomas checks parenthesized tuple width before emitting the closing `)`.
    if col + String.length(flat) - 1 <= @max_line_length do
      flat
    else
      inner_col = col + 1
      second_pad = String.duplicate(" ", inner_col)
      first = format_expr(a, inner_col, indent)
      second = format_expr(b, inner_col, inner_col)
      "(#{first},\n#{second_pad}#{second})"
    end
  end

  defp format_named_attr(name, val_str, col) do
    flat = "#{name} = #{val_str}"

    if col + String.length(flat) <= @max_line_length do
      flat
    else
      "#{name} =\n" <> String.duplicate(" ", col + 4) <> val_str
    end
  end

  defp one_line(text) do
    text |> to_string() |> String.replace(~r/[\r\n\x{0085}\x{2028}\x{2029}]/u, " ")
  end

  defp indent(text, n) do
    pad = String.duplicate(" ", n)

    text
    |> String.split("\n")
    |> Enum.map_join("\n", fn
      "" -> ""
      line -> pad <> line
    end)
  end

  defp empty_used do
    %{
      nat: false,
      bytes: false,
      atom: false,
      unit: false,
      none: false,
      some: false,
      ctors: MapSet.new()
    }
  end

  defp used_flag(flag) when is_atom(flag), do: Map.put(empty_used(), flag, true)

  defp used_ctor(name) when is_binary(name), do: %{empty_used() | ctors: MapSet.new([name])}

  defp merge_used(a, b) do
    %{
      nat: a.nat or b.nat,
      bytes: a.bytes or b.bytes,
      atom: a.atom or b.atom,
      unit: a.unit or b.unit,
      none: a.none or b.none,
      some: a.some or b.some,
      ctors: MapSet.union(a.ctors, b.ctors)
    }
  end

  defp collect_used(tests) do
    Enum.reduce(tests, empty_used(), fn test, acc ->
      acc
      |> merge_used(used_of_side(test.lhs))
      |> merge_used(used_of_side(test.rhs))
    end)
  end

  defp used_of_side({:value, {_expr, used}}), do: used

  defp used_of_side({:call, _fun, args}) do
    Enum.reduce(args, empty_used(), fn {_expr, used}, acc -> merge_used(acc, used) end)
  end

  defp glossary(book) do
    {ctors, _amb, _used, order} =
      Enum.reduce(book, {%{}, MapSet.new(), @helper_types, []}, fn
        %{kind: :data, name: data, ctors: declared}, {ctors, amb, used, order} ->
          Enum.reduce(declared, {ctors, amb, used, order}, fn ctor, {ctors, amb, used, order} ->
            add_ctor(ctors, amb, used, order, ctor, data)
          end)

        _other, acc ->
          acc
      end)

    %{ctors: ctors, order: Enum.reverse(order)}
  end

  defp add_ctor(ctors, amb, used, order, ctor, data) do
    name = ctor.name

    cond do
      MapSet.member?(amb, name) ->
        {ctors, amb, used, order}

      Map.has_key?(ctors, name) ->
        {Map.delete(ctors, name), MapSet.put(amb, name), used, List.delete(order, name)}

      true ->
        qtys = qty_list(ctor.type)
        {fs, used} = claim_type(name, used)
        live = Enum.count(qtys, &(&1 != :erased))
        info = %{fs: fs, qtys: qtys, live: live, data: data}
        {Map.put(ctors, name, info), amb, used, [name | order]}
    end
  end

  defp qty_list({:pi, qty, _a, _x, b}), do: [qty | qty_list(b)]
  defp qty_list({:ann, t, _}), do: qty_list(t)
  defp qty_list(_other), do: []

  defp peel({:ann, term, _ty}), do: peel(term)
  defp peel({:rwt, _a, _b, term}), do: peel(term)
  defp peel(term), do: term

  defp typed(:ze, _book, _gloss), do: nat_src(0)

  defp typed({:nat, n}, _book, _gloss) when is_integer(n) and n >= 0, do: nat_src(n)

  defp typed({:su, _} = term, _book, _gloss) do
    case Word.nat_closed(term) do
      {:ok, n} -> nat_src(n)
      :error -> {:error, :shape}
    end
  end

  defp typed(:one, _book, _gloss) do
    {:ok, {:lit, "MuroValues.Unit"}, "MuroValues.Unit", used_flag(:unit)}
  end

  defp typed({:pair, a, b}, book, gloss) do
    with {:ok, x, tx, ux} <- typed(peel(a), book, gloss),
         {:ok, y, ty, uy} <- typed(peel(b), book, gloss) do
      {:ok, {:pair, x, y}, "(#{tx} * #{ty})", merge_used(ux, uy)}
    end
  end

  defp typed({:word, {:lit, k, n}, []}, _book, _gloss)
       when k in [:u8, :u32, :u64, :i64] and is_integer(n) do
    word_src(k, n)
  end

  defp typed({:word, {:of, k}, [term]}, _book, _gloss) when k in [:u8, :u32, :u64, :i64] do
    case Word.nat_closed(term) do
      {:ok, n} -> word_src(k, n)
      :error -> {:error, {:text, "normal form is a word that is not a literal"}}
    end
  end

  defp typed({:word, true, []}, _book, _gloss), do: wbool_src(true)
  defp typed({:word, false, []}, _book, _gloss), do: wbool_src(false)

  defp typed({:word, :none, []}, _book, _gloss) do
    {:ok, {:lit, "MuroValues.MuroNone"}, "MuroValues.MuroNone", used_flag(:none)}
  end

  defp typed({:word, :some, [payload]}, book, gloss) do
    case typed(peel(payload), book, gloss) do
      {:ok, expr, ty, used} ->
        {:ok, {:call, "MuroValues.MuroSome", false, [expr]}, "MuroValues.MuroSome<#{ty}>",
         merge_used(used, used_flag(:some))}

      {:error, _} = err ->
        err
    end
  end

  defp typed({:word, _, _}, _book, _gloss),
    do: {:error, {:text, "normal form is a word that is not a literal"}}

  defp typed({:slit, bin}, _book, _gloss) when is_binary(bin), do: text_literal(bin)
  defp typed({:scat, _, _} = term, _book, _gloss), do: text_term(term)
  defp typed({:sbytes, _} = term, _book, _gloss), do: text_term(term)
  defp typed({:blit, bin}, _book, _gloss) when is_binary(bin), do: bytes_literal(bin)
  defp typed({:bcat, _, _} = term, _book, _gloss), do: bytes_term(term)

  defp typed({:atom, name}, _book, _gloss) when is_binary(name) do
    {:ok, {:call, "MuroValues.MuroAtom", false, [{:lit, fs_str(name)}]}, "MuroValues.MuroAtom",
     used_flag(:atom)}
  end

  defp typed({:lam, _, _, _, _}, _book, _gloss), do: {:error, :function}
  defp typed({:pi, _, _, _, _}, _book, _gloss), do: {:error, :function}
  defp typed({:unf, _, _}, _book, _gloss), do: {:error, :stream}
  defp typed({:ucons, _}, _book, _gloss), do: {:error, :stream}
  defp typed({:nu, _}, _book, _gloss), do: {:error, :stream}
  defp typed({:nu, _, _}, _book, _gloss), do: {:error, :stream}
  defp typed({:bisim, _, _}, _book, _gloss), do: {:error, :stream}
  defp typed({:var, _}, _book, _gloss), do: {:error, :open}
  defp typed(:erased, _book, _gloss), do: {:error, {:text, "normal form is erased"}}
  defp typed({:erased, _}, _book, _gloss), do: {:error, {:text, "normal form is erased"}}
  defp typed({:toi64, _}, _book, _gloss), do: {:error, :machine}
  defp typed({:addi, _, _}, _book, _gloss), do: {:error, :machine}
  defp typed({:muli, _, _}, _book, _gloss), do: {:error, :machine}
  defp typed({:addt, _, _}, _book, _gloss), do: {:error, :machine}
  defp typed({:packi, _, _}, _book, _gloss), do: {:error, :machine}
  defp typed({:tensor, _, _}, _book, _gloss), do: {:error, :machine}
  defp typed(:i64, _book, _gloss), do: {:error, :machine}
  defp typed(:f32ty, _book, _gloss), do: {:error, :machine}
  defp typed({:f32, _, _}, _book, _gloss), do: {:error, :machine}

  defp typed({:def, name}, book, gloss), do: print_ctor(name, [], book, gloss)

  defp typed({:con, _data, name, args}, book, gloss), do: print_ctor(name, args, book, gloss)

  defp typed({:app, _, _} = term, book, gloss) do
    {head, args} = spine(term, [])

    case head do
      {:def, name} -> print_ctor(name, args, book, gloss)
      {:con, _data, name, inner} -> print_ctor(name, inner ++ args, book, gloss)
      _other -> {:error, :shape}
    end
  end

  defp typed(_other, _book, _gloss), do: {:error, :shape}

  defp nat_src(n) when is_integer(n) and n >= 0 do
    {:ok, {:call, "MuroValues.MuroNat", false, [{:lit, fs_str(Integer.to_string(n))}]}, "bigint",
     used_flag(:nat)}
  end

  defp wbool_src(value) when is_boolean(value) do
    lit = if value, do: "true", else: "false"
    {:ok, {:lit, lit}, "bool", empty_used()}
  end

  defp word_src(k, n) do
    n = Word.residue(k, n)

    case k do
      :u8 -> {:ok, {:lit, "#{n}uy"}, "byte", empty_used()}
      :u32 -> {:ok, {:lit, "#{n}u"}, "uint32", empty_used()}
      :u64 -> {:ok, {:lit, "#{n}UL"}, "uint64", empty_used()}
      :i64 -> i64_src(signed_i64(n))
    end
  end

  defp i64_src(@i64_min), do: {:ok, {:lit, "global.System.Int64.MinValue"}, "int64", empty_used()}
  defp i64_src(n) when is_integer(n), do: {:ok, {:lit, "#{n}L"}, "int64", empty_used()}

  defp signed_i64(n) do
    n = Word.residue(:i64, n)
    if n < @i64_half, do: n, else: n - @i64_mod
  end

  defp print_ctor(name, args, book, gloss) do
    case Map.fetch(gloss.ctors, name) do
      :error ->
        {:error, :open}

      {:ok, info} ->
        case live_args(info, args) do
          {:ok, live} ->
            case print_many(live, book, gloss) do
              {:ok, exprs, tys, used} ->
                ctor_src(info.fs, exprs, tys, merge_used(used, used_ctor(name)))

              {:error, _} = err ->
                err
            end

          :partial ->
            {:error, :function}

          :error ->
            {:error, :shape}
        end
    end
  end

  defp ctor_src(name, exprs, tys, used) do
    ty =
      if tys == [] do
        "MuroValues.#{name}"
      else
        "MuroValues.#{name}<#{Enum.join(tys, ", ")}>"
      end

    {:ok, case_expr(name, exprs), ty, used}
  end

  defp case_expr(name, []) do
    head = if rqa?(name), do: "MuroValues.#{name}.#{name}", else: "MuroValues.#{name}"
    {:lit, head}
  end

  defp case_expr(name, exprs) do
    head = if rqa?(name), do: "MuroValues.#{name}.#{name}", else: "MuroValues.#{name}"
    {:call, head, space_before_paren?(name), exprs}
  end

  defp live_args(info, args) do
    qtys = info.qtys
    live = info.live
    n = length(args)

    cond do
      qtys != [] and n == length(qtys) ->
        kept =
          args
          |> Enum.zip(qtys)
          |> Enum.reject(fn {_arg, qty} -> qty == :erased end)
          |> Enum.map(&elem(&1, 0))

        if length(kept) == live, do: {:ok, kept}, else: :error

      n == live ->
        {:ok, args}

      n < live ->
        :partial

      true ->
        :error
    end
  end

  defp print_many(args, book, gloss) do
    Enum.reduce_while(args, {:ok, [], [], empty_used()}, fn arg, {:ok, exprs, tys, used} ->
      case typed(peel(arg), book, gloss) do
        {:ok, expr, ty, arg_used} ->
          {:cont, {:ok, exprs ++ [expr], tys ++ [ty], merge_used(used, arg_used)}}

        {:error, _} = err ->
          {:halt, err}
      end
    end)
  end

  defp text_term(term) do
    case flatten_text(term) do
      {:ok, bin} -> text_literal(bin)
      :invalid -> {:error, {:text, "normal form is a string that is not valid UTF-8"}}
      :error -> {:error, {:text, "normal form is a string that is not a literal"}}
    end
  end

  defp text_literal(bin) do
    if String.valid?(bin) do
      {:ok, {:lit, fs_str(bin)}, "string", empty_used()}
    else
      {:error, {:text, "normal form is a string that is not valid UTF-8"}}
    end
  end

  defp bytes_term(term) do
    case flatten_bytes(term) do
      {:ok, bin} -> bytes_literal(bin)
      :error -> {:error, {:text, "normal form is bytes that are not a literal"}}
    end
  end

  defp bytes_literal(bin) do
    hex = Base.encode16(bin, case: :lower)

    {:ok, {:call, "MuroValues.MuroBytes", false, [{:lit, fs_str(hex)}]}, "MuroValues.MuroBytes",
     used_flag(:bytes)}
  end

  defp flatten_text({:slit, bin}) when is_binary(bin) do
    if String.valid?(bin), do: {:ok, bin}, else: :invalid
  end

  defp flatten_text({:scat, a, b}) do
    with {:ok, x} <- flatten_text(a), {:ok, y} <- flatten_text(b), do: {:ok, x <> y}
  end

  defp flatten_text({:sbytes, term}) do
    case flatten_bytes(term) do
      {:ok, bin} -> if String.valid?(bin), do: {:ok, bin}, else: :invalid
      :error -> :error
    end
  end

  defp flatten_text(_other), do: :error

  defp flatten_bytes({:blit, bin}) when is_binary(bin), do: {:ok, bin}

  defp flatten_bytes({:bcat, a, b}) do
    with {:ok, x} <- flatten_bytes(a), {:ok, y} <- flatten_bytes(b), do: {:ok, x <> y}
  end

  defp flatten_bytes(_other), do: :error

  defp spine({:app, fun, arg}, acc), do: spine(fun, [arg | acc])
  defp spine(head, acc), do: {head, acc}

  defp fs_str(text) when is_binary(text) do
    "\"" <> fs_str_body(text) <> "\""
  end

  defp fs_str_body(<<>>), do: ""

  defp fs_str_body(<<char::utf8, rest::binary>>) do
    fs_char(char) <> fs_str_body(rest)
  end

  defp fs_str_body(<<byte, rest::binary>>) do
    "\\u" <> hex4(byte) <> fs_str_body(rest)
  end

  defp fs_char(?"), do: "\\\""
  defp fs_char(?\\), do: "\\\\"
  defp fs_char(?\n), do: "\\n"
  defp fs_char(?\r), do: "\\r"
  defp fs_char(?\t), do: "\\t"
  defp fs_char(char) when char < 32 or char == 127, do: "\\u" <> hex4(char)
  defp fs_char(char), do: <<char::utf8>>

  defp hex4(n) do
    n |> Integer.to_string(16) |> String.pad_leading(4, "0") |> String.downcase()
  end
end
