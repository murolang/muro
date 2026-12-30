defmodule Muro.Emit.Go.Repr do
  @moduledoc """
  Go decode and encode for the `repr` declarations of a book.

  The plan is `Muro.Repr.plans/2`, the same analysis the Elixir and
  JavaScript codecs render. The value side is the Go image of
  `Muro.Emit.Go.Pure`: a sealed interface per data type and `*big.Int`
  for `Nat`. The wire side is a Go value: `nil`, `bool`, any Go integer,
  `*big.Int`, or an integral `json.Number` for an integer, `string`,
  `ReprAtom` for an atom, `ReprTuple` for a tuple, a slice for a list,
  and a map for a map. Decode returns the value, the table, and an
  error. Encode returns the wire value and an error. Neither panics.

  Every `Decode<T>` and `Encode<T>` takes a `*ReprTable`. A nil table is
  the empty table. A table is never changed: decode returns a new table
  when it interns a name, and the fallback of `S else v` drops the names
  the failed `S` interned, as the Elixir codec does.
  """

  alias Muro.Emit
  alias Muro.Emit.Go
  alias Muro.Emit.Go.Pure
  alias Muro.Emit.Go.Session
  alias Muro.Emit.Name
  alias Muro.Repr

  @runtime_path Path.join(__DIR__, "go_repr_runtime.go")
  @external_resource @runtime_path

  # Functions after `// muro:repr-extra` are spliced only when a book uses
  # them, so a book that does not stays byte-identical. Functions after
  # `// muro:repr-number` are spliced only for `wide`, `to`, `decimal`,
  # and `signed`. `// muro:repr-round` is spliced only for `decimal rounded`.
  @runtime_text File.read!(@runtime_path)

  @runtime_parts (
                   [_, body] = String.split(@runtime_text, "\n)\n", parts: 2)
                   body = String.trim_leading(body, "\n")

                   {base, rest} =
                     case String.split(body, "\n// muro:repr-extra\n", parts: 2) do
                       [base, extra] -> {base <> "\n", extra}
                       [base] -> {base, ""}
                     end

                   {extra, number} =
                     case String.split(rest, "\n// muro:repr-number\n", parts: 2) do
                       [head, number] -> {head <> "\n", number}
                       [only] -> {only, ""}
                     end

                   {number, round} =
                     case String.split(number, "\n// muro:repr-round\n", parts: 2) do
                       [head, round] -> {head <> "\n", round}
                       [only] -> {only, ""}
                     end

                   {base, extra, number, round}
                 )

  @runtime elem(@runtime_parts, 0)
  @runtime_extra elem(@runtime_parts, 1)
  @runtime_number elem(@runtime_parts, 2)
  @runtime_round elem(@runtime_parts, 3)

  @pkgs ~w(encoding/json errors fmt math/big reflect sort strconv strings unicode/utf8)

  @doc false
  def runtime_idents do
    scan_idents(@runtime) ++
      scan_idents(@runtime_extra) ++
      scan_idents(@runtime_number) ++
      scan_idents(@runtime_round)
  end

  defp scan_idents(text) do
    text
    |> String.split("\n")
    |> Enum.flat_map(fn line ->
      case Regex.run(~r/^(?:func|type|var|const) ([A-Za-z_][A-Za-z0-9_]*)/, line) do
        [_, name] -> [name]
        _ -> []
      end
    end)
    |> Enum.uniq()
  end

  defp claimed_idents(plans) do
    parts =
      [@runtime] ++
        if(extra_runtime?(plans), do: [@runtime_extra], else: []) ++
        if(number_runtime?(plans), do: [@runtime_number], else: []) ++
        if(round_runtime?(plans), do: [@runtime_round], else: [])

    parts |> Enum.flat_map(&scan_idents/1) |> Enum.uniq()
  end

  defp extra_runtime?(plans) do
    Enum.any?(plans, fn {_, codec} -> extra_codec?(codec) end)
  end

  defp extra_codec?({:timestamp}), do: true
  defp extra_codec?({:timestamp_minutes}), do: true
  defp extra_codec?({:integer_string}), do: true
  defp extra_codec?({:str}), do: true
  defp extra_codec?({:with_le, _, _}), do: true
  defp extra_codec?(t) when is_tuple(t), do: extra_codec?(Tuple.to_list(t))
  defp extra_codec?(t) when is_list(t), do: Enum.any?(t, &extra_codec?/1)
  defp extra_codec?(_), do: false

  defp number_runtime?(plans) do
    Enum.any?(plans, fn {_, codec} -> number_codec?(codec) end)
  end

  # `{:num, n}` is the else fallback, a 2-tuple. A number codec is the 4-tuple.
  defp number_codec?({:num, wire, scale, max})
       when wire in [:int, :str, :dec, :dec_str, :dec_round] and is_integer(scale) and
              (max == :wide or (is_integer(max) and max >= 1)),
       do: true

  defp number_codec?({:signed_num, _, _, inner}), do: number_codec?(inner)
  defp number_codec?(t) when is_tuple(t), do: number_codec?(Tuple.to_list(t))
  defp number_codec?(t) when is_list(t), do: Enum.any?(t, &number_codec?/1)
  defp number_codec?(_), do: false

  defp round_runtime?(plans) do
    Enum.any?(plans, fn {_, codec} -> round_codec?(codec) end)
  end

  defp round_codec?({:num, :dec_round, _, _}), do: true
  defp round_codec?({:signed_num, _, _, inner}), do: round_codec?(inner)
  defp round_codec?(t) when is_tuple(t), do: round_codec?(Tuple.to_list(t))
  defp round_codec?(t) when is_list(t), do: Enum.any?(t, &round_codec?/1)
  defp round_codec?(_), do: false

  @doc false
  def packages, do: @pkgs

  @doc """
  The repr plans of `book`, or `:none`. `{:error, msg}` when a repr does
  not check.
  """
  def plans(book) when is_list(book) do
    if Enum.any?(book, &(Map.get(&1, :kind) == :repr)) do
      case Repr.plans(book, Emit.elixir_names(book)) do
        {:ok, []} -> :none
        {:ok, plans} -> {:ok, plans}
        {:error, msg} -> {:error, msg}
      end
    else
      :none
    end
  end

  @doc """
  Claim every package-level name the codecs define, after the names the
  runs and data already hold. Returns the claim map and `used`.
  """
  def claim(plans, data_list, used) when is_list(data_list) do
    data = Map.new(data_list, &{&1.name, &1})

    {rename, used} =
      Enum.reduce(claimed_idents(plans), {%{}, used}, fn name, {map, used} ->
        {go, used} = Name.claim(name, used)
        {Map.put(map, name, go), used}
      end)

    {funs, used} =
      Enum.reduce(plans, {%{}, used}, fn {d, codec}, {map, used} ->
        base = Go.camel(d.name)
        {pub_dec, used} = Name.claim("Decode" <> base, used)
        {pub_enc, used} = Name.claim("Encode" <> base, used)
        {dec, used} = Name.claim("muroReprDec" <> base, used)
        {enc, used} = Name.claim("muroReprEnc" <> base, used)

        lay =
          cond do
            Map.has_key?(data, d.name) -> {:data, d.name, []}
            d.name == "String" -> :string
            true -> :nat
          end

        row = %{
          name: d.name,
          codec: codec,
          lay: lay,
          pub_dec: pub_dec,
          pub_enc: pub_enc,
          dec: dec,
          enc: enc
        }

        {Map.put(map, Repr.snake_ident(d.name), row), used}
      end)

    bin_types =
      plans
      |> Enum.flat_map(fn {d, codec} -> bins(codec, d, data_list) end)
      |> Enum.uniq()

    {bins, used} =
      Enum.reduce(bin_types, {%{}, used}, fn name, {map, used} ->
        base = Go.camel(name)
        {build, used} = Name.claim("muroReprBin" <> base, used)
        {index, used} = Name.claim("muroReprBinIndex" <> base, used)
        {Map.put(map, name, %{build: build, index: index}), used}
      end)

    order = Enum.map(plans, fn {d, _} -> Repr.snake_ident(d.name) end)
    {%{rename: rename, funs: funs, order: order, bins: bins, plans: plans}, used}
  end

  # The binary-numeral types an interned name targets, found by walking the
  # codec against the subject's fields. `data_list` is source order: the same
  # constructor name on two data types must claim Go names stably.
  defp bins(codec, _d, data_list) do
    codec
    |> interned_kinds([])
    |> Enum.flat_map(fn {:bin, z, _d1, _d2} ->
      zname = Atom.to_string(z)

      Enum.flat_map(data_list, fn decl ->
        if Enum.any?(decl.ctors, &(&1.name == zname)), do: [decl.name], else: []
      end)
    end)
  end

  defp interned_kinds({:interned, {:bin, _, _, _} = k, _}, acc), do: [k | acc]
  defp interned_kinds(t, acc) when is_tuple(t), do: interned_kinds(Tuple.to_list(t), acc)
  defp interned_kinds(t, acc) when is_list(t), do: Enum.reduce(t, acc, &interned_kinds/2)
  defp interned_kinds(_, acc), do: acc

  @doc """
  The Go source of the codecs and the packages they import.
  """
  def render(env, claims) do
    c = %{env: env, funs: claims.funs, bins: claims.bins, atom: "ReprAtom"}

    funs =
      Enum.map_join(claims.order, "\n", fn key ->
        render_type(c, Map.fetch!(claims.funs, key))
      end)

    bins =
      claims.bins
      |> Enum.sort()
      |> Enum.map_join("\n", fn {name, row} -> render_bin(c, name, row) end)

    runtime =
      Enum.join(
        [@runtime] ++
          if(extra_runtime?(claims.plans), do: [@runtime_extra], else: []) ++
          if(number_runtime?(claims.plans), do: [@runtime_number], else: []) ++
          if(round_runtime?(claims.plans), do: [@runtime_round], else: []),
        "\n"
      )

    source =
      [section_comment(), runtime, funs, bins]
      |> Enum.reject(&(&1 == ""))
      |> Enum.join("\n")
      |> rename(claims.rename)

    pkgs = if round_runtime?(claims.plans), do: @pkgs ++ ["math"], else: @pkgs
    {source, pkgs}
  end

  defp rename(source, map) do
    Enum.reduce(map, source, fn
      {same, same}, acc -> acc
      {from, to}, acc -> Regex.replace(~r/\b#{Regex.escape(from)}\b/, acc, to)
    end)
  end

  defp section_comment do
    """
    // Host representations.
    // Decode<T> reads a wire value and Encode<T> writes one, as the book's repr
    // says. A nil table is the empty table. Neither changes the table it is
    // given, and neither panics. A refusal is a *ReprError.
    """
  end

  # -- one type ---------------------------------------------------------------

  defp render_type(c, row) do
    ty = go_type(c, row.lay)
    {dec_lines, _} = dec_body(c, row.codec, row.lay, 0)
    enc_lines = enc_body(c, row.codec, row.lay)

    """
    // #{row.pub_dec} decodes a wire value as #{row.name}. The returned table is the
    // given table with every name the value interned. A nil table is empty.
    func #{row.pub_dec}(value any, table *ReprTable) (#{ty}, *ReprTable, error) {
    \tst := muroReprBegin(table)
    \tgot, err := #{row.dec}(value, nil, st)
    \tif err != nil {
    \t\terr.Fun = #{golit(row.pub_dec)}
    \t\treturn nil, nil, err
    \t}
    \treturn got, st.done(), nil
    }

    // #{row.pub_enc} encodes #{row.name} as a wire value with the names in table.
    func #{row.pub_enc}(value #{ty}, table *ReprTable) (any, error) {
    \tgot, err := #{row.enc}(value, table)
    \tif err != nil {
    \t\terr.Fun = #{golit(row.pub_enc)}
    \t\treturn nil, err
    \t}
    \treturn got, nil
    }

    func #{row.dec}(value any, path []any, st *muroReprNames) (#{ty}, *ReprError) {
    \tvalue = muroReprNorm(value)
    #{block(dec_lines, 1)}
    }

    func #{row.enc}(value #{ty}, tab *ReprTable) (any, *ReprError) {
    #{block(enc_lines, 1)}
    }
    """
  end

  defp render_bin(c, name, row) do
    {z, d1, d2} = bin_ctors(c, name)
    lay = {:data, name, []}
    ty = go_type(c, lay)
    zl = ctor_lit(c, lay, z, [])
    t1 = ctor_ty(c, lay, d1)
    t2 = ctor_ty(c, lay, d2)
    [f1] = field_names(c, lay, d1)
    [f2] = field_names(c, lay, d2)

    """
    // #{row.build} is the #{name} term of a name index.
    func #{row.build}(i int) #{ty} {
    \tds := muroReprBinDigits(i)
    \tvar out #{ty} = #{zl}
    \tfor j := len(ds) - 1; j >= 0; j-- {
    \t\tif ds[j] {
    \t\t\tout = #{t1}{#{f1}: out}
    \t\t} else {
    \t\t\tout = #{t2}{#{f2}: out}
    \t\t}
    \t}
    \treturn out
    }

    // #{row.index} is the name index of a #{name} term.
    func #{row.index}(v #{ty}) (*big.Int, bool) {
    \tvar ds []bool
    \tfor {
    \t\tswitch x := v.(type) {
    \t\tcase #{ctor_ty(c, lay, z)}:
    \t\t\treturn muroReprBinFold(ds), true
    \t\tcase #{t1}:
    \t\t\tds = append(ds, true)
    \t\t\tv = x.#{f1}
    \t\tcase #{t2}:
    \t\t\tds = append(ds, false)
    \t\t\tv = x.#{f2}
    \t\tdefault:
    \t\t\treturn nil, false
    \t\t}
    \t}
    }
    """
  end

  # The nullary and the two unary constructors, in declaration order.
  defp bin_ctors(c, name) do
    d = Map.fetch!(c.env.data, name)

    {[z], unary} =
      Enum.split_with(d.ctors, fn ctor ->
        field_names(c, {:data, name, []}, String.to_atom(ctor.name)) == []
      end)

    [d1, d2] = unary
    {String.to_atom(z.name), String.to_atom(d1.name), String.to_atom(d2.name)}
  end

  # -- decode: the body of one type --------------------------------------------

  defp dec_body(c, {:const, lit, ctor}, lay, n) do
    lines = [
      "if !muroReprLitEq(value, #{lit_go(c, lit)}) {",
      "\treturn nil, muroReprFail(path, \"expected\", #{lit_go(c, lit)}, value)",
      "}",
      "return #{ctor_lit(c, lay, ctor, [])}, nil"
    ]

    {lines, n}
  end

  defp dec_body(c, {tag, ctor, inner}, lay, n) when tag in [:wrap, :unwrap] do
    [flay] = field_lays(c, lay, ctor)
    {lines, v, n} = dec(c, inner, flay, "value", "path", n)
    {lines ++ ["return #{ctor_lit(c, lay, ctor, [v])}, nil"], n}
  end

  defp dec_body(c, {:tuple, ctor, comps}, lay, n), do: tuple_body(c, ctor, comps, lay, n, nil)

  defp dec_body(c, {:map, open?, ctor, entries}, lay, n),
    do: map_body(c, open?, ctor, entries, lay, n, nil)

  defp dec_body(c, {:with_le, {:const, lit, ctor}, layout}, lay, n) do
    lines = [
      "if !muroReprLitEq(value, #{lit_go(c, lit)}) {",
      "\treturn nil, muroReprFail(path, \"expected\", #{lit_go(c, lit)}, value)",
      "}"
    ]

    {checks, ev_exprs, n} = le_checks(c, lay, ctor, layout, [], [], n)
    {lines ++ checks ++ ["return #{ctor_lit_le(c, lay, ctor, [], ev_exprs, layout)}, nil"], n}
  end

  defp dec_body(c, {:with_le, {tag, ctor, inner}, layout}, lay, n) when tag in [:wrap, :unwrap] do
    [flay] = host_flays(c, lay, ctor, layout)
    {lines, v, n} = dec(c, inner, flay, "value", "path", n)
    {checks, ev_exprs, n} = le_checks(c, lay, ctor, layout, [v], [flay], n)
    {lines ++ checks ++ ["return #{ctor_lit_le(c, lay, ctor, [v], ev_exprs, layout)}, nil"], n}
  end

  defp dec_body(c, {:with_le, {:tuple, ctor, comps}, layout}, lay, n),
    do: tuple_body(c, ctor, comps, lay, n, layout)

  defp dec_body(c, {:with_le, {:map, open?, ctor, entries}, layout}, lay, n),
    do: map_body(c, open?, ctor, entries, lay, n, layout)

  defp dec_body(c, {:choice, arms}, lay, n) do
    {clauses, n} =
      Enum.map_reduce(arms, n, fn arm, n ->
        guard = class_guard(c, arm, MapSet.new())
        {body, n} = arm_body(c, arm, lay, n)
        {["case #{guard}:" | indent(body)], n}
      end)

    names = Enum.map_join(arms, ", ", fn arm -> lit_go(c, arm_ctor(arm)) end)

    lines =
      ["switch {"] ++
        List.flatten(clauses) ++
        [
          "}",
          "return nil, muroReprFail(path, \"no_variant\", []any{#{names}}, value)"
        ]

    {lines, n}
  end

  defp dec_body(c, codec, lay, n) do
    {lines, v, n} = dec(c, codec, lay, "value", "path", n)
    {lines ++ ["return #{v}, nil"], n}
  end

  defp arm_body(c, {:const, _lit, ctor}, lay, n),
    do: {["return #{ctor_lit(c, lay, ctor, [])}, nil"], n}

  defp arm_body(c, {:unwrap, ctor, inner}, lay, n),
    do: dec_body(c, {:unwrap, ctor, inner}, lay, n)

  defp arm_body(c, {:tuple, ctor, comps}, lay, n), do: tuple_body(c, ctor, comps, lay, n, nil)

  defp arm_body(c, {:map, open?, ctor, entries}, lay, n),
    do: map_body(c, open?, ctor, entries, lay, n, nil)

  defp arm_body(c, {:with_le, inner, layout}, lay, n),
    do: dec_body(c, {:with_le, inner, layout}, lay, n)

  defp arm_ctor({:const, _, ctor}), do: ctor
  defp arm_ctor({:unwrap, ctor, _}), do: ctor
  defp arm_ctor({:wrap, ctor, _}), do: ctor
  defp arm_ctor({:tuple, ctor, _}), do: ctor
  defp arm_ctor({:map, _, ctor, _}), do: ctor
  defp arm_ctor({:with_le, inner, _}), do: arm_ctor(inner)

  defp tuple_body(c, ctor, comps, lay, n, le) do
    size = length(comps)
    tv = "tv#{n}"
    ok = "ok#{n}"
    n = n + 1
    flays = if(le == nil, do: field_lays(c, lay, ctor), else: host_flays(c, lay, ctor, le))

    head = [
      "#{tv}, #{ok} := muroReprTuple(value)",
      "if !#{ok} {",
      "\treturn nil, muroReprFail(path, \"not_tuple\", value)",
      "}",
      "if len(#{tv}) != #{size} {",
      "\treturn nil, muroReprFail(path, \"wrong_tuple_size\", #{size}, value)",
      "}"
    ]

    {lines, vars, _flays, n} =
      comps
      |> Enum.with_index()
      |> Enum.reduce({[], [], flays, n}, fn
        {{:tag, lit}, i}, {lines, vars, flays, n} ->
          l = [
            "if !muroReprLitEq(#{tv}[#{i}], #{lit_go(c, lit)}) {",
            "\treturn nil, muroReprFail(muroReprAt(path, #{i}), \"expected\", #{lit_go(c, lit)}, muroReprNorm(#{tv}[#{i}]))",
            "}"
          ]

          {lines ++ l, vars, flays, n}

        {{:field, codec}, i}, {lines, vars, [flay | flays], n} ->
          p = "p#{n}"
          n = n + 1
          {l, v, n} = dec(c, codec, flay, "#{tv}[#{i}]", p, n)
          {lines ++ ["#{p} := muroReprAt(path, #{i})" | l], vars ++ [v], flays, n}
      end)

    {checks, ret, n} =
      if le == nil do
        {[], ctor_lit(c, lay, ctor, vars), n}
      else
        {ch, ev_exprs, n1} = le_checks(c, lay, ctor, le, vars, flays, n)
        {ch, ctor_lit_le(c, lay, ctor, vars, ev_exprs, le), n1}
      end

    {head ++ lines ++ checks ++ ["return #{ret}, nil"], n}
  end

  defp map_body(c, open?, ctor, entries, lay, n, le) do
    es = "es#{n}"
    ok = "ok#{n}"
    n = n + 1
    flays = if(le == nil, do: field_lays(c, lay, ctor), else: host_flays(c, lay, ctor, le))
    keys = Enum.map(entries, &entry_key/1)
    key_list = "[]any{" <> Enum.map_join(keys, ", ", &lit_go(c, &1)) <> "}"

    head = [
      "#{es}, #{ok} := muroReprEntries(value)",
      "if !#{ok} {",
      "\treturn nil, muroReprFail(path, \"not_map\", value)",
      "}"
    ]

    head =
      if open? and keys != [] do
        head ++
          [
            "if e := muroReprAmbiguous(#{es}, path, #{key_list}); e != nil {",
            "\treturn nil, e",
            "}"
          ]
      else
        head
      end

    {lines, vars, _flays, n} =
      Enum.reduce(entries, {[], [], flays, n}, fn
        {:tag, key, lit}, {lines, vars, flays, n} ->
          l = [
            "if e := muroReprTag(#{es}, path, #{lit_go(c, key)}, #{lit_go(c, lit)}); e != nil {",
            "\treturn nil, e",
            "}"
          ]

          {lines ++ l, vars, flays, n}

        {:field, key, codec}, {lines, vars, [flay | flays], n} ->
          g = "g#{n}"
          gok = "gok#{n}"
          p = "p#{n}"
          n = n + 1
          {l, v, n} = dec(c, codec, flay, g, p, n)

          pre = [
            "#{g}, #{gok} := muroReprLookup(#{es}, #{lit_go(c, key)})",
            "if !#{gok} {",
            "\treturn nil, muroReprFail(path, \"missing_key\", #{lit_go(c, key)})",
            "}",
            "#{p} := muroReprAt(path, #{lit_go(c, key)})"
          ]

          {lines ++ pre ++ l, vars ++ [v], flays, n}

        {:opt, key, nothing, just, codec, mode}, {lines, vars, [flay | flays], n} ->
          {l, v, n} = opt_dec(c, es, key, nothing, just, codec, mode, flay, n)
          {lines ++ l, vars ++ [v], flays, n}
      end)

    tail =
      if open? do
        []
      else
        [
          "if e := muroReprNoExtra(#{es}, path, #{key_list}); e != nil {",
          "\treturn nil, e",
          "}"
        ]
      end

    {checks, ret, n} =
      if le == nil do
        {[], ctor_lit(c, lay, ctor, vars), n}
      else
        {ch, ev_exprs, n1} = le_checks(c, lay, ctor, le, vars, flays, n)
        {ch, ctor_lit_le(c, lay, ctor, vars, ev_exprs, le), n1}
      end

    {head ++ lines ++ tail ++ checks ++ ["return #{ret}, nil"], n}
  end

  defp entry_key({:tag, key, _}), do: key
  defp entry_key({:field, key, _}), do: key
  defp entry_key({:opt, key, _, _, _, _}), do: key

  # `mode` nil is `optional nullable S`: a present nil is the nullary
  # constructor. `:drop` refuses a present nil. `:pass` hands it to the
  # inner shape, whose fallback decides.
  defp opt_dec(c, es, key, nothing, just, codec, mode, lay, n) do
    v = "v#{n}"
    g = "g#{n}"
    gok = "gok#{n}"
    p = "p#{n}"
    n = n + 1
    [ilay] = field_lays(c, lay, just)
    {inner, iv, n} = dec(c, codec, ilay, g, p, n)
    k = lit_go(c, key)

    cond_line =
      if mode == nil,
        do: "if #{g}, #{gok} := muroReprLookup(#{es}, #{k}); #{gok} && !muroReprIsNil(#{g}) {",
        else: "if #{g}, #{gok} := muroReprLookup(#{es}, #{k}); #{gok} {"

    nil_check =
      if mode == :drop do
        [
          "\tif muroReprIsNil(#{g}) {",
          "\t\treturn nil, muroReprFail(#{p}, \"nil_not_allowed\", nil)",
          "\t}"
        ]
      else
        []
      end

    lines =
      [
        "var #{v} #{go_type(c, lay)} = #{ctor_lit(c, lay, nothing, [])}",
        cond_line,
        "\t#{p} := muroReprAt(path, #{k})"
      ] ++
        nil_check ++
        indent(inner) ++
        ["\t#{v} = #{ctor_lit(c, lay, just, [iv])}", "}"]

    {lines, v, n}
  end

  # -- decode: one position ------------------------------------------------------

  # Lines that decode `src` at `path` into a fresh variable of the Go type of
  # `lay`. An error returns from the enclosing decoder.
  defp dec(_c, {:nat}, _lay, src, path, n) do
    v = "v#{n}"
    e = "e#{n}"

    {[
       "#{v}, #{e} := muroReprDecNat(#{src}, #{path})",
       "if #{e} != nil {",
       "\treturn nil, #{e}",
       "}"
     ], v, n + 1}
  end

  defp dec(_c, {:str}, _lay, src, path, n), do: dec_call("muroReprDecStr", src, path, n)

  defp dec(_c, {:timestamp}, _lay, src, path, n),
    do: dec_call("muroReprDecTimestamp", src, path, n)

  defp dec(_c, {:timestamp_minutes}, _lay, src, path, n),
    do: dec_call("muroReprDecTimestampMinutes", src, path, n)

  defp dec(_c, {:integer_string}, _lay, src, path, n),
    do: dec_call("muroReprDecIntegerString", src, path, n)

  defp dec(_c, {:num, :dec_round, scale, max}, _lay, src, path, n) do
    v = "v#{n}"
    e = "e#{n}"

    {[
       "#{v}, _, #{e} := muroReprDecRounded(#{src}, #{path}, #{scale}, #{max_go(max)}, false)",
       "if #{e} != nil {",
       "\treturn nil, #{e}",
       "}"
     ], v, n + 1}
  end

  defp dec(c, {:signed_num, neg, pos, {:num, :dec_round, scale, max}}, lay, src, path, n) do
    mag = "mag#{n}"
    negb = "neg#{n}"
    e = "e#{n}"
    v = "v#{n}"

    {[
       "#{mag}, #{negb}, #{e} := muroReprDecRounded(#{src}, #{path}, #{scale}, #{max_go(max)}, true)",
       "if #{e} != nil {",
       "\treturn nil, #{e}",
       "}",
       "var #{v} #{go_type(c, lay)} = #{ctor_lit(c, lay, pos, [mag])}",
       "if #{negb} {",
       "\t#{v} = #{ctor_lit(c, lay, neg, [mag])}",
       "}"
     ], v, n + 1}
  end

  defp dec(_c, {:num, wire, scale, max}, _lay, src, path, n) do
    v = "v#{n}"
    e = "e#{n}"

    {[
       "#{v}, _, #{e} := muroReprDecNum(#{src}, #{path}, #{golit(num_wire(wire))}, #{scale}, #{max_go(max)}, false)",
       "if #{e} != nil {",
       "\treturn nil, #{e}",
       "}"
     ], v, n + 1}
  end

  defp dec(c, {:signed_num, neg, pos, {:num, wire, scale, max}}, lay, src, path, n) do
    mag = "mag#{n}"
    negb = "neg#{n}"
    e = "e#{n}"
    v = "v#{n}"

    {[
       "#{mag}, #{negb}, #{e} := muroReprDecNum(#{src}, #{path}, #{golit(num_wire(wire))}, #{scale}, #{max_go(max)}, true)",
       "if #{e} != nil {",
       "\treturn nil, #{e}",
       "}",
       "var #{v} #{go_type(c, lay)} = #{ctor_lit(c, lay, pos, [mag])}",
       "if #{negb} {",
       "\t#{v} = #{ctor_lit(c, lay, neg, [mag])}",
       "}"
     ], v, n + 1}
  end

  defp dec(c, {:bool}, lay, src, path, n) do
    b = "b#{n}"
    e = "e#{n}"
    v = "v#{n}"

    {[
       "#{b}, #{e} := muroReprDecBool(#{src}, #{path})",
       "if #{e} != nil {",
       "\treturn nil, #{e}",
       "}",
       "var #{v} #{go_type(c, lay)} = #{ctor_lit(c, lay, false, [])}",
       "if #{b} {",
       "\t#{v} = #{ctor_lit(c, lay, true, [])}",
       "}"
     ], v, n + 1}
  end

  defp dec(c, {:call, fun}, _lay, src, path, n) do
    row = Map.fetch!(c.funs, fun)
    v = "v#{n}"
    e = "e#{n}"

    {[
       "#{v}, #{e} := #{row.dec}(#{src}, #{path}, st)",
       "if #{e} != nil {",
       "\treturn nil, #{e}",
       "}"
     ], v, n + 1}
  end

  defp dec(c, {:list, nil_c, cons_c, el}, lay, src, path, n) do
    xs = "xs#{n}"
    ok = "ok#{n}"
    items = "items#{n}"
    i = "i#{n}"
    x = "x#{n}"
    j = "j#{n}"
    v = "v#{n}"
    n = n + 1
    [elay, _] = field_lays(c, lay, cons_c)
    p = "p#{n}"
    n = n + 1
    {inner, iv, n} = dec(c, el, elay, x, p, n)

    lines =
      [
        "#{xs}, #{ok} := muroReprList(#{src})",
        "if !#{ok} {",
        "\treturn nil, muroReprFail(#{path}, \"not_list\", muroReprNorm(#{src}))",
        "}",
        "#{items} := make([]#{go_type(c, elay)}, 0, len(#{xs}))",
        "for #{i}, #{x} := range #{xs} {",
        "\t#{p} := muroReprAt(#{path}, #{i})"
      ] ++
        indent(inner) ++
        [
          "\t#{items} = append(#{items}, #{iv})",
          "}"
        ] ++ pack(c, lay, nil_c, cons_c, items, j, v)

    {lines, v, n}
  end

  defp dec(c, {:nullable, nothing, just, inner}, lay, src, path, n) do
    v = "v#{n}"
    n = n + 1
    [ilay] = field_lays(c, lay, just)
    {lines, iv, n} = dec(c, inner, ilay, src, path, n)

    {[
       "var #{v} #{go_type(c, lay)} = #{ctor_lit(c, lay, nothing, [])}",
       "if !muroReprIsNil(#{src}) {"
     ] ++
       indent(lines) ++
       [
         "\t#{v} = #{ctor_lit(c, lay, just, [iv])}",
         "}"
       ], v, n}
  end

  defp dec(c, {:interned, kind, reserved}, lay, src, path, n) do
    i = "i#{n}"
    e = "e#{n}"
    v = "v#{n}"

    term =
      case kind do
        :nat ->
          "#{v} := big.NewInt(int64(#{i}))"

        {:bin, _, _, _} ->
          {:data, name, _} = lay
          "#{v} := #{Map.fetch!(c.bins, name).build}(#{i})"
      end

    {[
       "#{i}, #{e} := muroReprIntern(#{src}, #{path}, st, #{reserved_go(reserved)})",
       "if #{e} != nil {",
       "\treturn nil, #{e}",
       "}",
       term
     ], v, n + 1}
  end

  defp dec(c, {:map_of, kc, vc, mode}, lay, src, path, n) do
    es = "es#{n}"
    ok = "ok#{n}"
    items = "items#{n}"
    seen = "seen#{n}"
    kv = "kv#{n}"
    j = "j#{n}"
    v = "v#{n}"
    pk = "pk#{n}"
    pv = "pv#{n}"
    id = "id#{n}"
    prev = "prev#{n}"
    dup = "dup#{n}"
    n = n + 1
    {nil_c, cons_c} = map_list(mode)
    [elay, _] = field_lays(c, lay, cons_c)
    {klay, vlay} = elem_halves(c, elay, mode)
    {klines, kvar, n} = dec(c, kc, klay, "#{kv}.k", pk, n)
    {vlines, vvar, n} = dec(c, vc, vlay, "#{kv}.v", pv, n)
    elem = elem_lit(c, elay, mode, kvar, vvar)

    lines =
      [
        "#{es}, #{ok} := muroReprEntries(#{src})",
        "if !#{ok} {",
        "\treturn nil, muroReprFail(#{path}, \"not_map\", muroReprNorm(#{src}))",
        "}",
        "muroReprWireSort(#{es})",
        "#{items} := make([]#{go_type(c, elay)}, 0, len(#{es}))",
        "#{seen} := make(map[string]any, len(#{es}))",
        "for _, #{kv} := range #{es} {",
        "\t#{pk} := muroReprAt(#{path}, ReprKey{Key: #{kv}.k})"
      ] ++
        indent(klines) ++
        [
          "\t#{id} := muroReprValueKey(#{kvar})",
          "\tif #{prev}, #{dup} := #{seen}[#{id}]; #{dup} {",
          "\t\ta, b := muroReprWireOrder(#{prev}, #{kv}.k)",
          "\t\treturn nil, muroReprFail(#{path}, \"keys_collide\", a, b)",
          "\t}",
          "\t#{seen}[#{id}] = #{kv}.k",
          "\t#{pv} := muroReprAt(#{path}, #{kv}.k)"
        ] ++
        indent(vlines) ++
        [
          "\t#{items} = append(#{items}, #{elem})",
          "}"
        ] ++ pack(c, lay, nil_c, cons_c, items, j, v)

    {lines, v, n}
  end

  defp dec(c, {:else, inner, fb}, lay, src, path, n) do
    v = "v#{n}"
    e = "e#{n}"
    cut = "c#{n}"
    fbv = fallback_go(c, lay, fb)

    case inner do
      {:nat} ->
        {[
           "#{v}, #{e} := muroReprDecNat(#{src}, #{path})",
           "if #{e} != nil {",
           "\tif !muroReprFallback(#{e}, #{path}) {",
           "\t\treturn nil, #{e}",
           "\t}",
           "\t#{v} = #{fbv}",
           "}"
         ], v, n + 1}

      {:bool} ->
        b = "b#{n}"

        {[
           "#{b}, #{e} := muroReprDecBool(#{src}, #{path})",
           "var #{v} #{go_type(c, lay)} = #{ctor_lit(c, lay, false, [])}",
           "if #{e} != nil {",
           "\tif !muroReprFallback(#{e}, #{path}) {",
           "\t\treturn nil, #{e}",
           "\t}",
           "\t#{v} = #{fbv}",
           "} else if #{b} {",
           "\t#{v} = #{ctor_lit(c, lay, true, [])}",
           "}"
         ], v, n + 1}

      {:call, fun} ->
        row = Map.fetch!(c.funs, fun)

        {[
           "#{cut} := st.size()",
           "#{v}, #{e} := #{row.dec}(#{src}, #{path}, st)",
           "if #{e} != nil {",
           "\tif !muroReprFallback(#{e}, #{path}) {",
           "\t\treturn nil, #{e}",
           "\t}",
           "\tst.cut(#{cut})",
           "\t#{v} = #{fbv}",
           "}"
         ], v, n + 1}
    end
  end

  defp dec(c, {:wrap, ctor, inner}, lay, src, path, n) do
    [flay] = field_lays(c, lay, ctor)
    {lines, iv, n} = dec(c, inner, flay, src, path, n)
    v = "v#{n}"
    {lines ++ ["var #{v} #{go_type(c, lay)} = #{ctor_lit(c, lay, ctor, [iv])}"], v, n + 1}
  end

  defp dec_call(fun, src, path, n) do
    v = "v#{n}"
    e = "e#{n}"

    {[
       "#{v}, #{e} := #{fun}(#{src}, #{path})",
       "if #{e} != nil {",
       "\treturn nil, #{e}",
       "}"
     ], v, n + 1}
  end

  defp pack(c, lay, nil_c, cons_c, items, j, v) do
    [
      "var #{v} #{go_type(c, lay)} = #{ctor_lit(c, lay, nil_c, [])}",
      "for #{j} := len(#{items}) - 1; #{j} >= 0; #{j}-- {",
      "\t#{v} = #{ctor_lit(c, lay, cons_c, ["#{items}[#{j}]", v])}",
      "}"
    ]
  end

  defp map_list({:pair, nil_c, cons_c}), do: {nil_c, cons_c}
  defp map_list({:record, _ctor, nil_c, cons_c}), do: {nil_c, cons_c}

  defp elem_halves(_c, {:pair, a, b}, {:pair, _, _}), do: {a, b}

  defp elem_halves(c, elay, {:record, ctor, _, _}) do
    [a, b] = field_lays(c, elay, ctor)
    {a, b}
  end

  defp elem_lit(c, elay, {:pair, _, _}, k, v),
    do: "#{go_type(c, elay)}{Fst: #{k}, Snd: #{v}}"

  defp elem_lit(c, elay, {:record, ctor, _, _}, k, v), do: ctor_lit(c, elay, ctor, [k, v])

  defp fallback_go(c, lay, {:atom, atom}), do: ctor_lit(c, lay, atom, [])

  defp fallback_go(_c, _lay, {:num, n}) when is_integer(n) and n >= 0 do
    if n <= 9_223_372_036_854_775_807 do
      "big.NewInt(#{n})"
    else
      "func() *big.Int { n, _ := new(big.Int).SetString(\"#{n}\", 10); return n }()"
    end
  end

  # -- choice guards ----------------------------------------------------------------

  defp class_guard(c, codec, seen) do
    case codec do
      {:bool} ->
        "muroReprIsBool(value)"

      {:nat} ->
        "muroReprIsInt(value)"

      {:str} ->
        "muroReprIsStr(value, nil)"

      {:timestamp} ->
        "muroReprIsStr(value, nil)"

      {:timestamp_minutes} ->
        "muroReprIsStr(value, nil)"

      {:integer_string} ->
        "muroReprIsStr(value, nil)"

      {:num, wire, _, _} ->
        num_guard(wire)

      {:signed_num, _, _, inner} ->
        class_guard(c, inner, seen)

      {:with_le, inner, _} ->
        class_guard(c, inner, seen)

      {:const, lit, _} ->
        "muroReprLitEq(value, #{lit_go(c, lit)})"

      {:interned, _, reserved} ->
        "muroReprIsStr(value, #{reserved_go(reserved)})"

      {:map_of, _, _, _} ->
        "muroReprIsMap(value)"

      {:else, inner, _} ->
        class_guard(c, inner, seen)

      {:call, fun} ->
        if MapSet.member?(seen, fun) do
          "true"
        else
          class_guard(c, Map.fetch!(c.funs, fun).codec, MapSet.put(seen, fun))
        end

      {:list, _, _, _} ->
        "muroReprIsList(value)"

      {:nullable, _, _, inner} ->
        "(muroReprIsNil(value) || (#{class_guard(c, inner, seen)}))"

      {:wrap, _, inner} ->
        class_guard(c, inner, seen)

      {:unwrap, _, inner} ->
        class_guard(c, inner, seen)

      {:tuple, _, comps} ->
        comps
        |> Enum.with_index()
        |> Enum.reduce("muroReprTupleIs(value, #{length(comps)})", fn
          {{:tag, lit}, i}, acc ->
            acc <> " && muroReprLitEq(muroReprTupleAt(value, #{i}), #{lit_go(c, lit)})"

          _, acc ->
            acc
        end)

      {:map, _, _, entries} ->
        Enum.reduce(entries, "muroReprIsMap(value)", fn
          {:tag, key, lit}, acc ->
            acc <> " && muroReprMapTag(value, #{lit_go(c, key)}, #{lit_go(c, lit)})"

          _, acc ->
            acc
        end)

      {:choice, arms} ->
        Enum.map_join(arms, " || ", fn arm -> "(" <> class_guard(c, arm, seen) <> ")" end)
    end
  end

  # -- encode -----------------------------------------------------------------------

  defp enc_body(c, {:bool}, lay) do
    [
      "switch value.(type) {",
      "case #{ctor_ty(c, lay, true)}:",
      "\treturn true, nil",
      "case #{ctor_ty(c, lay, false)}:",
      "\treturn false, nil",
      "}",
      "return nil, muroReprBad()"
    ]
  end

  defp enc_body(_c, {:nat}, :nat), do: ["return muroReprEncNat(value)"]
  defp enc_body(_c, {:str}, :string), do: ["return muroReprEncStr(value)"]

  defp enc_body(c, {:with_le, _, _} = codec, lay),
    do: type_switch([enc_clause(c, codec, lay)], "value") ++ ["return nil, muroReprBad()"]

  defp enc_body(c, {:choice, arms}, lay) do
    clauses = Enum.map(arms, &enc_clause(c, &1, lay))
    type_switch(clauses, "value") ++ ["return nil, muroReprBad()"]
  end

  defp enc_body(c, {tag, _, _} = codec, lay) when tag in [:const, :wrap, :unwrap, :tuple],
    do: type_switch([enc_clause(c, codec, lay)], "value") ++ ["return nil, muroReprBad()"]

  defp enc_body(c, {:map, _, _, _} = codec, lay),
    do: type_switch([enc_clause(c, codec, lay)], "value") ++ ["return nil, muroReprBad()"]

  defp enc_body(c, codec, lay) do
    {lines, w, _n} = enc(c, codec, lay, "value", 0)
    lines ++ ["return #{w}, nil"]
  end

  # A clause is `{type, uses_binding?, lines}`.
  defp enc_clause(c, {:const, lit, ctor}, lay),
    do: {ctor_ty(c, lay, ctor), false, ["return #{lit_go(c, lit)}, nil"]}

  defp enc_clause(c, {tag, ctor, inner}, lay) when tag in [:wrap, :unwrap] do
    [flay] = field_lays(c, lay, ctor)
    [f] = field_names(c, lay, ctor)
    {lines, w, _} = enc(c, inner, flay, "x.#{f}", 0)
    {ctor_ty(c, lay, ctor), true, lines ++ ["return #{w}, nil"]}
  end

  defp enc_clause(c, {:tuple, ctor, comps}, lay),
    do: enc_fields(c, {:tuple, ctor, comps}, lay, nil)

  defp enc_clause(c, {:map, open?, ctor, entries}, lay),
    do: enc_fields(c, {:map, open?, ctor, entries}, lay, nil)

  defp enc_clause(c, {:with_le, {:const, _, _} = inner, _layout}, lay),
    do: enc_clause(c, inner, lay)

  defp enc_clause(c, {:with_le, {:tuple, ctor, comps}, layout}, lay),
    do: enc_fields(c, {:tuple, ctor, comps}, lay, layout)

  defp enc_clause(c, {:with_le, {:map, _, ctor, entries}, layout}, lay),
    do: enc_fields(c, {:map, false, ctor, entries}, lay, layout)

  defp enc_clause(c, {:with_le, {tag, ctor, inner}, layout}, lay) when tag in [:wrap, :unwrap] do
    [flay] = host_flays(c, lay, ctor, layout)
    [f] = host_names(c, lay, ctor, layout)
    {lines, w, _} = enc(c, inner, flay, "x.#{f}", 0)
    {ctor_ty(c, lay, ctor), true, lines ++ ["return #{w}, nil"]}
  end

  defp enc_fields(c, {:tuple, ctor, comps}, lay, le) do
    flays = if(le == nil, do: field_lays(c, lay, ctor), else: host_flays(c, lay, ctor, le))
    fnames = if(le == nil, do: field_names(c, lay, ctor), else: host_names(c, lay, ctor, le))

    {lines, parts, _, _} =
      Enum.reduce(comps, {[], [], Enum.zip(fnames, flays), 0}, fn
        {:tag, lit}, {lines, parts, fs, n} ->
          {lines, parts ++ [lit_go(c, lit)], fs, n}

        {:field, codec}, {lines, parts, [{f, flay} | fs], n} ->
          {l, w, n} = enc(c, codec, flay, "x.#{f}", n)
          {lines ++ l, parts ++ [w], fs, n}
      end)

    uses = fnames != []
    {ctor_ty(c, lay, ctor), uses, lines ++ ["return ReprTuple{#{Enum.join(parts, ", ")}}, nil"]}
  end

  defp enc_fields(c, {:map, _open, ctor, entries}, lay, le) do
    flays = if(le == nil, do: field_lays(c, lay, ctor), else: host_flays(c, lay, ctor, le))
    fnames = if(le == nil, do: field_names(c, lay, ctor), else: host_names(c, lay, ctor, le))
    keys = Enum.map(entries, &entry_key/1)
    map_ty = if Enum.all?(keys, &is_binary/1), do: "map[string]any", else: "map[any]any"

    {lines, base, opts, _, _} =
      Enum.reduce(entries, {[], [], [], Enum.zip(fnames, flays), 0}, fn
        {:tag, key, lit}, {lines, base, opts, fs, n} ->
          {lines, base ++ ["#{lit_go(c, key)}: #{lit_go(c, lit)}"], opts, fs, n}

        {:field, key, codec}, {lines, base, opts, [{f, flay} | fs], n} ->
          {l, w, n} = enc(c, codec, flay, "x.#{f}", n)
          {lines ++ l, base ++ ["#{lit_go(c, key)}: #{w}"], opts, fs, n}

        {:opt, key, nothing, just, codec, _mode}, {lines, base, opts, [{f, flay} | fs], n} ->
          o = "o#{n}"
          n = n + 1
          [ilay] = field_lays(c, flay, just)
          {l, w, n} = enc(c, codec, ilay, "#{o}.#{hd(field_names(c, flay, just))}", n)

          opt = [
            "switch #{o} := x.#{f}.(type) {",
            "case #{ctor_ty(c, flay, nothing)}:",
            "case #{ctor_ty(c, flay, just)}:"
          ]

          opt =
            opt ++
              indent(l) ++
              [
                "\tm[#{lit_go(c, key)}] = #{w}",
                "default:",
                "\treturn nil, muroReprBad()",
                "}"
              ]

          {lines, base, opts ++ opt, fs, n}
      end)

    uses = fnames != []

    {ctor_ty(c, lay, ctor), uses,
     lines ++ ["m := #{map_ty}{#{Enum.join(base, ", ")}}"] ++ opts ++ ["return m, nil"]}
  end

  defp type_switch(clauses, subject) do
    bind = Enum.any?(clauses, fn {_, uses, _} -> uses end)
    head = if bind, do: "switch x := #{subject}.(type) {", else: "switch #{subject}.(type) {"

    [head] ++
      Enum.flat_map(clauses, fn {ty, _uses, lines} -> ["case #{ty}:" | indent(lines)] end) ++
      ["}"]
  end

  # Lines that encode `src` into a fresh `any` variable.
  defp enc(_c, {:nat}, _lay, src, n), do: enc_call("muroReprEncNat", src, n)
  defp enc(_c, {:str}, _lay, src, n), do: enc_call("muroReprEncStr", src, n)
  defp enc(_c, {:timestamp}, _lay, src, n), do: enc_call("muroReprEncTimestamp", src, n)

  defp enc(_c, {:timestamp_minutes}, _lay, src, n),
    do: enc_call("muroReprEncTimestampMinutes", src, n)

  defp enc(_c, {:integer_string}, _lay, src, n),
    do: enc_call("muroReprEncIntegerString", src, n)

  defp enc(_c, {:num, :dec_round, scale, _max}, _lay, src, n) do
    w = "w#{n}"
    e = "e#{n}"

    {[
       "#{w}, #{e} := muroReprEncRounded(false, #{src}, #{scale})",
       "if #{e} != nil {",
       "\treturn nil, #{e}",
       "}"
     ], w, n + 1}
  end

  defp enc(_c, {:num, wire, scale, _max}, _lay, src, n) do
    w = "w#{n}"
    e = "e#{n}"

    {[
       "#{w}, #{e} := muroReprEncNum(false, #{src}, #{golit(encode_wire(wire))}, #{scale})",
       "if #{e} != nil {",
       "\treturn nil, #{e}",
       "}"
     ], w, n + 1}
  end

  defp enc(c, {:signed_num, neg, pos, {:num, :dec_round, scale, _max}}, lay, src, n) do
    w = "w#{n}"
    e = "e#{n}"
    [nf] = field_names(c, lay, neg)
    [pf] = field_names(c, lay, pos)

    {[
       "var #{w} any",
       "var #{e} *ReprError",
       "switch x := #{src}.(type) {",
       "case #{ctor_ty(c, lay, neg)}:",
       "\t#{w}, #{e} = muroReprEncRounded(true, x.#{nf}, #{scale})",
       "\tif #{e} != nil {",
       "\t\treturn nil, #{e}",
       "\t}",
       "case #{ctor_ty(c, lay, pos)}:",
       "\t#{w}, #{e} = muroReprEncRounded(false, x.#{pf}, #{scale})",
       "\tif #{e} != nil {",
       "\t\treturn nil, #{e}",
       "\t}",
       "default:",
       "\treturn nil, muroReprBad()",
       "}"
     ], w, n + 1}
  end

  defp enc(c, {:signed_num, neg, pos, {:num, wire, scale, _max}}, lay, src, n) do
    w = "w#{n}"
    e = "e#{n}"
    [nf] = field_names(c, lay, neg)
    [pf] = field_names(c, lay, pos)

    {[
       "var #{w} any",
       "var #{e} *ReprError",
       "switch x := #{src}.(type) {",
       "case #{ctor_ty(c, lay, neg)}:",
       "\t#{w}, #{e} = muroReprEncNum(true, x.#{nf}, #{golit(encode_wire(wire))}, #{scale})",
       "\tif #{e} != nil {",
       "\t\treturn nil, #{e}",
       "\t}",
       "case #{ctor_ty(c, lay, pos)}:",
       "\t#{w}, #{e} = muroReprEncNum(false, x.#{pf}, #{golit(encode_wire(wire))}, #{scale})",
       "\tif #{e} != nil {",
       "\t\treturn nil, #{e}",
       "\t}",
       "default:",
       "\treturn nil, muroReprBad()",
       "}"
     ], w, n + 1}
  end

  defp enc(c, {:bool}, lay, src, n) do
    w = "w#{n}"

    {[
       "var #{w} any",
       "switch #{src}.(type) {",
       "case #{ctor_ty(c, lay, true)}:",
       "\t#{w} = true",
       "case #{ctor_ty(c, lay, false)}:",
       "\t#{w} = false",
       "default:",
       "\treturn nil, muroReprBad()",
       "}"
     ], w, n + 1}
  end

  defp enc(c, {:call, fun}, _lay, src, n) do
    row = Map.fetch!(c.funs, fun)
    w = "w#{n}"
    e = "e#{n}"

    {["#{w}, #{e} := #{row.enc}(#{src}, tab)", "if #{e} != nil {", "\treturn nil, #{e}", "}"], w,
     n + 1}
  end

  defp enc(c, {:else, inner, _}, lay, src, n), do: enc(c, inner, lay, src, n)

  defp enc(c, {:list, nil_c, cons_c, el}, lay, src, n) do
    w = "w#{n}"
    node = "node#{n}"
    done = "done#{n}"
    x = "x#{n}"
    n = n + 1
    [elay, _] = field_lays(c, lay, cons_c)
    [hf, tf] = field_names(c, lay, cons_c)
    {inner, iw, n} = enc(c, el, elay, "#{x}.#{hf}", n)

    lines =
      [
        "#{w} := []any{}",
        "#{node} := #{src}",
        "for #{done} := false; !#{done}; {",
        "\tswitch #{x} := #{node}.(type) {",
        "\tcase #{ctor_ty(c, lay, nil_c)}:",
        "\t\t#{done} = true",
        "\tcase #{ctor_ty(c, lay, cons_c)}:"
      ] ++
        indent(indent(inner)) ++
        [
          "\t\t#{w} = append(#{w}, #{iw})",
          "\t\t#{node} = #{x}.#{tf}",
          "\tdefault:",
          "\t\treturn nil, muroReprBad()",
          "\t}",
          "}"
        ]

    {lines, w, n}
  end

  defp enc(c, {:nullable, nothing, just, inner}, lay, src, n) do
    w = "w#{n}"
    x = "x#{n}"
    n = n + 1
    [ilay] = field_lays(c, lay, just)
    [f] = field_names(c, lay, just)
    {lines, iw, n} = enc(c, inner, ilay, "#{x}.#{f}", n)

    {[
       "var #{w} any",
       "switch #{x} := #{src}.(type) {",
       "case #{ctor_ty(c, lay, nothing)}:",
       "case #{ctor_ty(c, lay, just)}:"
     ] ++
       indent(lines) ++
       [
         "\t#{w} = #{iw}",
         "default:",
         "\treturn nil, muroReprBad()",
         "}"
       ], w, n}
  end

  defp enc(c, {:interned, kind, reserved}, lay, src, n) do
    w = "w#{n}"
    e = "e#{n}"

    case kind do
      :nat ->
        {[
           "#{w}, #{e} := muroReprName(tab, #{src}, #{reserved_go(reserved)})",
           "if #{e} != nil {",
           "\treturn nil, #{e}",
           "}"
         ], w, n + 1}

      {:bin, _, _, _} ->
        {:data, name, _} = lay
        ix = "ix#{n}"
        ok = "ok#{n}"

        {[
           "#{ix}, #{ok} := #{Map.fetch!(c.bins, name).index}(#{src})",
           "if !#{ok} {",
           "\treturn nil, muroReprBad()",
           "}",
           "#{w}, #{e} := muroReprName(tab, #{ix}, #{reserved_go(reserved)})",
           "if #{e} != nil {",
           "\treturn nil, #{e}",
           "}"
         ], w, n + 1}
    end
  end

  defp enc(c, {:map_of, kc, vc, mode}, lay, src, n) do
    w = "w#{n}"
    e = "e#{n}"
    kvs = "kvs#{n}"
    node = "node#{n}"
    done = "done#{n}"
    x = "x#{n}"
    r = "r#{n}"
    rok = "rok#{n}"
    n = n + 1
    {nil_c, cons_c} = map_list(mode)
    [elay, _] = field_lays(c, lay, cons_c)
    [hf, tf] = field_names(c, lay, cons_c)
    {klay, vlay} = elem_halves(c, elay, mode)

    {split, ksrc, vsrc} =
      case mode do
        {:pair, _, _} ->
          {[], "#{x}.#{hf}.Fst", "#{x}.#{hf}.Snd"}

        {:record, ctor, _, _} ->
          [kf, vf] = field_names(c, elay, ctor)

          {[
             "#{r}, #{rok} := #{x}.#{hf}.(#{ctor_ty(c, elay, ctor)})",
             "if !#{rok} {",
             "\treturn nil, muroReprBad()",
             "}"
           ], "#{r}.#{kf}", "#{r}.#{vf}"}
      end

    {klines, kw, n} = enc(c, kc, klay, ksrc, n)
    {vlines, vw, n} = enc(c, vc, vlay, vsrc, n)

    lines =
      [
        "#{kvs} := []muroReprKV{}",
        "#{node} := #{src}",
        "for #{done} := false; !#{done}; {",
        "\tswitch #{x} := #{node}.(type) {",
        "\tcase #{ctor_ty(c, lay, nil_c)}:",
        "\t\t#{done} = true",
        "\tcase #{ctor_ty(c, lay, cons_c)}:"
      ] ++
        indent(indent(split ++ klines ++ vlines)) ++
        [
          "\t\t#{kvs} = append(#{kvs}, muroReprKV{k: #{kw}, v: #{vw}})",
          "\t\t#{node} = #{x}.#{tf}",
          "\tdefault:",
          "\t\treturn nil, muroReprBad()",
          "\t}",
          "}",
          "#{w}, #{e} := muroReprBuildMap(#{kvs})",
          "if #{e} != nil {",
          "\treturn nil, #{e}",
          "}"
        ]

    {lines, w, n}
  end

  defp enc_call(fun, src, n) do
    w = "w#{n}"
    e = "e#{n}"

    {["#{w}, #{e} := #{fun}(#{src})", "if #{e} != nil {", "\treturn nil, #{e}", "}"], w, n + 1}
  end

  # -- Go spelling -------------------------------------------------------------------

  defp go_type(c, lay), do: Pure.type_of(c.env, lay)

  defp ctor_info(c, {:data, name}, ctor), do: ctor_info(c, {:data, name, []}, ctor)

  defp ctor_info(c, {:data, name, _args}, ctor) do
    Map.fetch!(c.env.ctor, {name, ctor_key(c, name, ctor)})
  end

  # Constructor maps are keyed by the source name (`below-zero`). A constraint
  # atom is the Elixir spelling (`:below_zero`). `source_ctor/2` is the inverse.
  defp ctor_key(c, data_name, ctor) do
    label = ctor_name(ctor)

    names =
      for {{name, source}, _} <- c.env.ctor, name == data_name, do: source

    case Emit.source_ctor(names, label) do
      {:ok, source} -> source
      :error -> label
    end
  end

  defp ctor_name(atom) when is_atom(atom), do: Atom.to_string(atom)
  defp ctor_name(name) when is_binary(name), do: name

  defp targs(c, {:data, name, _} = lay) do
    full = go_type(c, lay)
    base = Map.fetch!(c.env.type_go, name)
    String.replace_prefix(full, base, "")
  end

  defp ctor_ty(c, lay, ctor), do: ctor_info(c, lay, ctor).struct <> targs(c, lay)

  defp ctor_lit(c, lay, ctor, exprs) do
    info = ctor_info(c, lay, ctor)

    fields =
      info.fields
      |> Enum.zip(exprs)
      |> Enum.map_join(", ", fn {f, e} -> "#{f.go}: #{e}" end)

    "#{info.struct}#{targs(c, lay)}{#{fields}}"
  end

  defp runtime_layout(layout) do
    Enum.reject(layout, &match?({:check, _, _, true, _}, &1))
  end

  # Host expressions are in host-slot order. Non-erased evidence fields get
  # `nil` (for `Le`) or the computed proof expression (e.g. `OrLeft`/`OrRight`).
  # Erased constraints are omitted from `runtime_layout(layout)` so it pairs
  # 1-to-1 with Go's `info.fields`.
  defp ctor_lit_le(c, lay, ctor, exprs, ev_exprs, layout) do
    info = ctor_info(c, lay, ctor)

    fields =
      info.fields
      |> slots(layout)
      |> Enum.map_join(", ", fn {f, slot} ->
        expr =
          case slot do
            {:host, i} -> Enum.at(exprs, i)
            {:check, idx, _, false, _} -> Map.get(ev_exprs, idx, "nil")
            _ -> "nil"
          end

        "#{f.go}: #{expr}"
      end)

    "#{info.struct}#{targs(c, lay)}{#{fields}}"
  end

  defp host_ordered(c, lay, ctor, layout) do
    info = ctor_info(c, lay, ctor)

    info.fields
    |> slots(layout)
    |> Enum.flat_map(fn
      {f, {:host, i}} -> [{i, f}]
      _ -> []
    end)
    |> Enum.sort_by(&elem(&1, 0))
    |> Enum.map(&elem(&1, 1))
  end

  # Pairs each non-erased Go struct field with its non-erased `layout` entry.
  defp slots(fields, layout) do
    rt = runtime_layout(layout)

    if length(fields) != length(rt) do
      raise ArgumentError,
            "go repr: constructor has #{length(fields)} fields but its layout has #{length(rt)} slots"
    end

    Enum.zip(fields, rt)
  end

  defp host_flays(c, {:data, name, args} = lay, ctor, layout) do
    Enum.map(host_ordered(c, lay, ctor, layout), fn f ->
      Pure.inst(c.env, name, args, f.lay)
    end)
  end

  defp host_names(c, lay, ctor, layout) do
    Enum.map(host_ordered(c, lay, ctor, layout), & &1.go)
  end

  defp check_field_lays(c, {:data, name, args} = lay, ctor, layout) do
    info = ctor_info(c, lay, ctor)

    info.fields
    |> slots(layout)
    |> Enum.reduce(%{}, fn
      {f, {:check, idx, _, false, _}}, acc ->
        Map.put(acc, idx, Pure.inst(c.env, name, args, f.lay))

      _, acc ->
        acc
    end)
  end

  defp le_checks(c, lay, ctor, layout, vars, flays, n) do
    c_lays = check_field_lays(c, lay, ctor, layout)

    Enum.reduce(layout, {[], %{}, n}, fn
      {:check, idx, name, _erased?, {:le, left, right}}, {lines, evs, n} ->
        l = [
          "if e := muroReprLe(path, #{lit_go(c, ctor)}, #{idx}, #{lit_go(c, name)}, #{go_nat_end(left, vars)}, #{go_nat_end(right, vars)}); e != nil {",
          "\treturn nil, e",
          "}"
        ]

        {lines ++ l, evs, n}

      {:check, idx, name, erased?, constraint}, {lines, evs, n} ->
        flay = if erased?, do: :opaque, else: Map.get(c_lays, idx, :opaque)
        ret_ty = go_type(c, flay)
        cv = "c#{n}"
        cok = "cok#{n}"
        lhs = if erased?, do: "_, #{cok}", else: "#{cv}, #{cok}"
        body = go_constraint_body(c, constraint, flay, vars, flays, %{})

        l =
          ["#{lhs} := func() (#{ret_ty}, bool) {"] ++
            ["\tvar _z #{ret_ty}"] ++
            indent(body) ++
            [
              "}()",
              "if e := muroReprConstraint(path, #{lit_go(c, ctor)}, #{idx}, #{lit_go(c, name)}, #{cok}); e != nil {",
              "\treturn nil, e",
              "}"
            ]

        evs1 = if erased?, do: evs, else: Map.put(evs, idx, cv)
        {lines ++ l, evs1, n + 1}

      _, acc ->
        acc
    end)
  end

  defp go_constraint_body(_c, :unit, _flay, _vars, _flays, _locals), do: ["return _z, true"]
  defp go_constraint_body(_c, :empty, _flay, _vars, _flays, _locals), do: ["return _z, false"]

  defp go_constraint_body(_c, {:le, left, right}, _flay, vars, _flays, _locals) do
    ["return _z, muroReprCheckLe(#{go_nat_end(left, vars)}, #{go_nat_end(right, vars)})"]
  end

  defp go_constraint_body(_c, {:str_eq, a, b, true}, _flay, vars, _flays, _locals) do
    ["return _z, #{go_str_end(a, vars)} == #{go_str_end(b, vars)}"]
  end

  defp go_constraint_body(_c, {:str_eq, a, b, false}, _flay, vars, _flays, _locals) do
    ["return _z, #{go_str_end(a, vars)} != #{go_str_end(b, vars)}"]
  end

  defp go_constraint_body(_c, {:str_prefix, ref, pfx, true}, _flay, vars, _flays, _locals) do
    ["return _z, strings.HasPrefix(#{go_ref(ref, vars)}, #{golit(pfx)})"]
  end

  defp go_constraint_body(_c, {:str_prefix, ref, pfx, false}, _flay, vars, _flays, _locals) do
    ["return _z, !strings.HasPrefix(#{go_ref(ref, vars)}, #{golit(pfx)})"]
  end

  defp go_constraint_body(
         c,
         {:maybe, {:host, hi}, nothing_c, just_c, local_id, cn, cj},
         flay,
         vars,
         flays,
         locals
       ) do
    mlay = Enum.at(flays, hi)
    [jf] = field_names(c, mlay, just_c)
    bn = go_constraint_body(c, cn, flay, vars, flays, locals)
    bj = go_constraint_body(c, cj, flay, vars, flays, locals)

    [
      "switch mv := #{Enum.at(vars, hi)}.(type) {",
      "case #{ctor_ty(c, mlay, nothing_c)}:"
    ] ++
      indent(bn) ++
      [
        "case #{ctor_ty(c, mlay, just_c)}:",
        "\tl#{local_id} := mv.#{jf}",
        "\t_ = l#{local_id}"
      ] ++
      indent(bj) ++
      [
        "default:",
        "\treturn _z, false",
        "}"
      ]
  end

  defp go_constraint_body(c, {:cases, ref, arms}, flay, vars, flays, locals) do
    scrut = scrut_lay(ref, flays, locals)
    sw = scrut_var(ref)
    src = go_ref(ref, vars)

    clauses =
      Enum.flat_map(arms, fn {ctor, binders, body} ->
        info = ctor_info(c, scrut, ctor)
        {:data, name, args} = scrut
        lays = Enum.map(info.fields, &Pure.inst(c.env, name, args, &1.lay))

        binds =
          binders
          |> Enum.with_index()
          |> Enum.flat_map(fn {{id, _kind}, i} ->
            field = Enum.at(info.fields, i)
            ["l#{id} := #{sw}.#{field.go}", "_ = l#{id}"]
          end)

        locals2 =
          binders
          |> Enum.with_index()
          |> Enum.reduce(locals, fn {{id, _kind}, i}, acc ->
            Map.put(acc, id, Enum.at(lays, i))
          end)

        body_lines = go_constraint_body(c, body, flay, vars, flays, locals2)

        ["case #{ctor_ty(c, scrut, ctor)}:", "\t_ = #{sw}"] ++ indent(binds) ++ indent(body_lines)
      end)

    ["switch #{sw} := #{src}.(type) {"] ++
      clauses ++ ["default:", "\t_ = #{sw}", "\treturn _z, false", "}"]
  end

  defp go_constraint_body(c, {:or, lc, rc, ca, cb}, flay, vars, flays, locals) do
    {la, lb, build_l, build_r} =
      case flay do
        {:data, _name, [a, b]} ->
          {a, b, fn v -> ctor_lit(c, flay, lc, [v]) end, fn v -> ctor_lit(c, flay, rc, [v]) end}

        _ ->
          {:opaque, :opaque, fn _ -> "_z" end, fn _ -> "_z" end}
      end

    ty_a = go_type(c, la)
    ty_b = go_type(c, lb)
    ba = go_constraint_body(c, ca, la, vars, flays, locals)
    bb = go_constraint_body(c, cb, lb, vars, flays, locals)

    [
      "if _va, _oka := func() (#{ty_a}, bool) {",
      "\tvar _z #{ty_a}"
    ] ++
      indent(ba) ++
      [
        "}(); _oka {",
        "\t_ = _va",
        "\treturn #{build_l.("_va")}, true",
        "}",
        "if _vb, _okb := func() (#{ty_b}, bool) {",
        "\tvar _z #{ty_b}"
      ] ++
      indent(bb) ++
      [
        "}(); _okb {",
        "\t_ = _vb",
        "\treturn #{build_r.("_vb")}, true",
        "}",
        "return _z, false"
      ]
  end

  defp scrut_lay({:host, i}, flays, _locals), do: Enum.at(flays, i) |> norm_data_lay()
  defp scrut_lay({:local, id}, _flays, locals), do: Map.fetch!(locals, id) |> norm_data_lay()

  defp norm_data_lay({:data, name}), do: {:data, name, []}
  defp norm_data_lay({:data, name, args}) when is_list(args), do: {:data, name, args}
  defp norm_data_lay(other), do: other

  defp scrut_var({:host, i}), do: "sc#{i}"
  defp scrut_var({:local, id}), do: "scL#{id}"

  defp go_ref({:host, i}, vars), do: Enum.at(vars, i)
  defp go_ref({:local, id}, _vars), do: "l#{id}"

  defp go_nat_end({:n, n}, _vars)
       when is_integer(n) and n >= 0 and n <= 9_223_372_036_854_775_807,
       do: "big.NewInt(#{n})"

  defp go_nat_end({:n, n}, _vars) when is_integer(n) and n >= 0 do
    "func() *big.Int { n, _ := new(big.Int).SetString(\"#{n}\", 10); return n }()"
  end

  defp go_nat_end({:v, ref}, vars), do: go_ref(ref, vars)

  defp go_nat_end({:v, ref, k}, vars) when is_integer(k) and k > 0 do
    "new(big.Int).Add(#{go_ref(ref, vars)}, #{go_nat_end({:n, k}, [])})"
  end

  defp go_nat_end({:slen, ref}, vars), do: "muroReprStrLen(#{go_ref(ref, vars)})"

  defp go_nat_end({:slen, ref, k}, vars) when is_integer(k) and k > 0 do
    "new(big.Int).Add(muroReprStrLen(#{go_ref(ref, vars)}), #{go_nat_end({:n, k}, [])})"
  end

  defp go_str_end({:lit, bin}, _vars), do: golit(bin)
  defp go_str_end({:v, ref}, vars), do: go_ref(ref, vars)

  defp field_lays(c, {:data, name, args} = lay, ctor) do
    info = ctor_info(c, lay, ctor)
    Enum.map(info.fields, &Pure.inst(c.env, name, args, &1.lay))
  end

  defp field_names(c, lay, ctor), do: Enum.map(ctor_info(c, lay, ctor).fields, & &1.go)

  defp lit_go(_c, nil), do: "nil"
  defp lit_go(_c, true), do: "true"
  defp lit_go(_c, false), do: "false"
  defp lit_go(c, atom) when is_atom(atom), do: "#{c.atom}(#{golit(Atom.to_string(atom))})"
  defp lit_go(_c, bin) when is_binary(bin), do: golit(bin)
  defp lit_go(_c, n) when is_integer(n), do: Integer.to_string(n)

  defp reserved_go([]), do: "nil"
  defp reserved_go(list), do: "[]string{" <> Enum.map_join(list, ", ", &golit/1) <> "}"

  defp golit(s), do: Session.string_lit(s)

  defp num_wire(:int), do: "int"
  defp num_wire(:str), do: "str"
  defp num_wire(:dec), do: "dec"
  defp num_wire(:dec_str), do: "dec_str"

  defp encode_wire(wire), do: num_wire(wire)

  defp num_guard(:int), do: "muroReprIsExactInt(value)"
  defp num_guard(:str), do: "muroReprIsStr(value, nil)"
  defp num_guard(wire) when wire in [:dec, :dec_round], do: "muroReprIsDecimal(value)"
  defp num_guard(:dec_str), do: "muroReprIsStr(value, nil)"

  defp max_go(:wide), do: "nil"

  defp max_go(n) when is_integer(n) and n <= 9_223_372_036_854_775_807, do: "big.NewInt(#{n})"

  defp max_go(n) when is_integer(n) do
    "func() *big.Int { n, _ := new(big.Int).SetString(\"#{n}\", 10); return n }()"
  end

  defp indent(lines), do: Enum.map(lines, &("\t" <> &1))

  defp block(lines, depth) do
    pad = String.duplicate("\t", depth)
    Enum.map_join(lines, "\n", &(pad <> &1))
  end
end
