defmodule Muro.Print do
  @moduledoc """
  Surface syntax for de Bruijn terms and source locations.

  Names are newest-first, like the checker's context: index 0 is the
  nearest binder. Binder names stored on Π / λ are used when printing
  those binders; free variables use the supplied environment.
  """

  @type loc :: {pos_integer(), pos_integer()}

  @doc "1-based `{line, column}` for a UTF-8 byte offset into `src`."
  def offset_to_loc(src, offset) when is_binary(src) and is_integer(offset) do
    n = min(max(offset, 0), byte_size(src))

    # A trailing newline is the end of the last line, not a line past it.
    n =
      if n == byte_size(src) and n > 0 and binary_part(src, n - 1, 1) == "\n",
        do: n - 1,
        else: n

    # The parser asks for a location at every token. Index the line
    # starts once; splitting the prefix on every call is quadratic.
    starts = line_starts(src)
    idx = line_index(starts, n)
    {idx + 1, n - :erlang.element(idx + 1, starts) + 1}
  end

  @doc """
  1-based `{line, column}` for a UTF-8 byte offset.

  Column is the byte offset within the line, plus one, the same column
  `offset_to_loc/2` prints. An offset equal to `byte_size(src)` is the
  position after the last byte. When the file ends in a newline, that
  position is column 1 of the following line. `offset_to_loc/2` reports
  the end of a file that ends in a newline as the end of the last line.
  This function does not: an exclusive end sits on the following line.
  """
  def byte_to_pos(src, offset) when is_binary(src) and is_integer(offset) do
    n = min(max(offset, 0), byte_size(src))
    starts = line_starts(src)
    idx = line_index(starts, n)
    {idx + 1, n - :erlang.element(idx + 1, starts) + 1}
  end

  @doc """
  Byte offset of a 1-based `{line, column}`.

  Column is a byte offset within the line, plus one. Returns `nil` when
  the position is outside the file. The position just after the last
  byte is that byte's offset, one past the end, and is accepted.
  """
  def pos_to_byte(src, line, col)
      when is_binary(src) and is_integer(line) and line >= 1 and is_integer(col) and col >= 1 do
    starts = line_starts(src)

    if line > tuple_size(starts) do
      nil
    else
      start = :erlang.element(line, starts)

      next =
        if line == tuple_size(starts),
          do: byte_size(src) + 1,
          else: :erlang.element(line + 1, starts)

      off = start + col - 1
      if off >= start and off < next and off <= byte_size(src), do: off, else: nil
    end
  end

  @line_key {__MODULE__, :line_starts}

  # A hit is the same binary, not equal bytes. `=:=` walks the bytes
  # of two refc binaries, and that walk is C: it barely moves the
  # reduction counter. One parse passes one binary, so the compare
  # stops at the pointer. The next check reads the file into a new
  # binary with the same bytes, and the old hit then walked the whole
  # source at every token. `erts_debug:same/2` is pointer identity.
  # Erlang has no BIF for it. The module is part of kernel, which
  # every release starts. A new binary misses once and the index is
  # built again.
  defp line_starts(src) do
    case Process.get(@line_key) do
      {cached, starts} ->
        if :erts_debug.same(cached, src), do: starts, else: store_line_starts(src)

      _ ->
        store_line_starts(src)
    end
  end

  defp store_line_starts(src) do
    starts = build_line_starts(src)
    Process.put(@line_key, {src, starts})
    starts
  end

  # Run `fun` with no line index, then put the previous index back.
  # The parse builds an index for its own source. A parse that starts
  # during another one puts the outer index back when it returns.
  # The source of the finished parse is not left on the process.
  @doc false
  def isolate_line_index(fun) when is_function(fun, 0) do
    prev = Process.get(@line_key)
    Process.delete(@line_key)

    try do
      fun.()
    after
      restore_line_index(prev)
    end
  end

  defp restore_line_index(nil), do: Process.delete(@line_key)
  defp restore_line_index(prev), do: Process.put(@line_key, prev)

  defp build_line_starts(src) do
    {starts, _off} =
      Enum.map_reduce(String.split(src, "\n"), 0, fn part, off ->
        {off, off + byte_size(part) + 1}
      end)

    List.to_tuple(starts)
  end

  # Rightmost line whose start is at or before `n`. Line starts are
  # 1-based tuple indexes; the first line starts at byte 0.
  defp line_index(starts, n), do: line_index(starts, n, 0, tuple_size(starts) - 1)

  defp line_index(_starts, _n, lo, hi) when lo >= hi, do: lo

  defp line_index(starts, n, lo, hi) do
    mid = div(lo + hi + 1, 2)

    if :erlang.element(mid + 1, starts) <= n do
      line_index(starts, n, mid, hi)
    else
      line_index(starts, n, lo, mid - 1)
    end
  end

  def loc_prefix({line, col}) when is_integer(line) and is_integer(col), do: "#{line}:#{col}: "

  def loc_prefix({file, line, col}) when is_binary(file) and is_integer(line) and is_integer(col),
    do: "#{file}:#{line}:#{col}: "

  def loc_prefix(_), do: ""

  @doc "Pretty-print a de Bruijn term. `names` is newest-first."
  def term(t, names \\ []), do: fmt(t, names, :none)

  @doc """
  One line per context entry, oldest first: `n : Nat`.
  `gamma` and `names` are newest-first and the same length.
  """
  def context(gamma, names) do
    Enum.zip(names, gamma)
    |> Enum.reverse()
    |> Enum.map(fn
      {name, {:reuse, :ivl}} -> "#{name} : I"
      {name, {q, ty}} -> "#{qty_mark(q)}#{name} : #{term(ty, names)}"
    end)
  end

  def hole_message(loc, gamma, names, expected) do
    ctx =
      case context(gamma, names) do
        [] -> "context: (empty)"
        lines -> "context:\n" <> Enum.map_join(lines, "\n", &("  " <> &1))
      end

    goal =
      case expected do
        nil -> "expected: (none; infer)"
        ty -> "expected: #{term(ty, names)}"
      end

    loc_prefix(loc) <> "unsolved hole\n#{goal}\n#{ctx}"
  end

  @doc "A bytes literal. See `Muro.Bytes.quote_bytes/1`."
  def quote_bytes(bin) when is_binary(bin), do: Muro.Bytes.quote_bytes(bin)

  @doc "Number of Unicode scalars in a UTF-8 binary. Not grapheme clusters."
  def scalar_count(bin) when is_binary(bin) do
    length(:unicode.characters_to_list(bin))
  end

  @doc """
  A string literal. `\\\\`, `\\\"`, and a newline are escaped. Other
  controls and DEL are `\\\\u{hex}`. Every other scalar is itself.
  """
  def quote_string(bin) when is_binary(bin) do
    body =
      bin
      |> :unicode.characters_to_list()
      |> Enum.map_join(&quote_scalar/1)

    "\"" <> body <> "\""
  end

  defp quote_scalar(?\\), do: "\\\\"
  defp quote_scalar(?"), do: "\\\""
  defp quote_scalar(?\n), do: "\\n"

  defp quote_scalar(n) when n < 0x20 or n == 0x7F,
    do: "\\u{" <> Integer.to_string(n, 16) <> "}"

  defp quote_scalar(n), do: <<n::utf8>>

  # -- format ----------------------------------------------------------------

  defp fmt({:hole, _}, _, _), do: "?"
  defp fmt(:hole, _, _), do: "?"
  defp fmt(:typ, _, _), do: "Type"
  defp fmt(:nat, _, _), do: "Nat"
  defp fmt(:ze, _, _), do: "0"
  defp fmt({:nat, n}, _, _) when is_integer(n), do: Integer.to_string(n)
  defp fmt(:unit, _, _), do: "Unit"
  defp fmt(:one, _, _), do: "tt"
  defp fmt(:empty, _, _), do: "Empty"
  defp fmt(:atom, _, _), do: "Atom"
  defp fmt({:atom, n}, _, _), do: ":#{n}"
  defp fmt(:string, _, _), do: "String"
  defp fmt({:slit, bin}, _, _), do: quote_string(bin)
  defp fmt({:scat, a, b}, names, _), do: "strCat #{fmt(a, names, :app)} #{fmt(b, names, :app)}"
  defp fmt({:slen, a}, names, _), do: "strLen #{fmt(a, names, :app)}"
  defp fmt({:seq, a, b}, names, _), do: "strEq #{fmt(a, names, :app)} #{fmt(b, names, :app)}"
  defp fmt(:bytes, _, _), do: "Bytes"
  defp fmt(:slice, _, _), do: "Slice"
  defp fmt({:blit, bin}, _, _), do: Muro.Bytes.quote_bytes(bin)

  defp fmt({:bcat, a, b}, names, _),
    do: "bytesCat #{fmt(a, names, :app)} #{fmt(b, names, :app)}"

  defp fmt({:blen, a}, names, _), do: "bytesLen #{fmt(a, names, :app)}"
  defp fmt({:beq, a, b}, names, _), do: "bytesEq #{fmt(a, names, :app)} #{fmt(b, names, :app)}"
  defp fmt({:xlen, a}, names, _), do: "sliceLen #{fmt(a, names, :app)}"
  defp fmt({:xeq, a, b}, names, _), do: "sliceEq #{fmt(a, names, :app)} #{fmt(b, names, :app)}"
  defp fmt({:bget, a, b}, names, _), do: "sliceGet #{fmt(a, names, :app)} #{fmt(b, names, :app)}"
  defp fmt({:aget, a, b}, names, _), do: "bytesGet #{fmt(a, names, :app)} #{fmt(b, names, :app)}"
  defp fmt({:bunc, a}, names, _), do: "sliceUncons #{fmt(a, names, :app)}"
  defp fmt({:sbytes, a}, names, _), do: "strBytes #{fmt(a, names, :app)}"

  defp fmt({:btil, a, b}, names, _),
    do: "sliceUntil #{fmt(a, names, :app)} #{fmt(b, names, :app)}"

  defp fmt({:baft, a, b}, names, _),
    do: "sliceAfter #{fmt(a, names, :app)} #{fmt(b, names, :app)}"

  defp fmt({:bsub, a, b, c}, names, _) do
    "slice #{fmt(a, names, :app)} #{fmt(b, names, :app)} #{fmt(c, names, :app)}"
  end

  defp fmt({:bfold, ty, z, f, s}, names, _) do
    "sliceFold #{fmt(ty, names, :app)} #{fmt(z, names, :app)} #{fmt(f, names, :app)} #{fmt(s, names, :app)}"
  end

  defp fmt({:afold, ty, z, f, s}, names, _) do
    "bytesFold #{fmt(ty, names, :app)} #{fmt(z, names, :app)} #{fmt(f, names, :app)} #{fmt(s, names, :app)}"
  end

  defp fmt({:bufty, e}, names, _), do: "Buf #{fmt(e, names, :app)}"
  defp fmt({:buflit, k, vs}, _, _), do: "Buf<#{word_kind(k)}>[#{tuple_size(vs)}]"

  defp fmt({:withbuf, e, n, init, r, f}, names, _) do
    "withBuf #{fmt(e, names, :app)} #{fmt(n, names, :app)} #{fmt(init, names, :app)} #{fmt(r, names, :app)} #{fmt(f, names, :app)}"
  end

  defp fmt({:buflen, b}, names, _), do: "bufLen #{fmt(b, names, :app)}"
  defp fmt({:bufget, b, i}, names, _), do: "bufGet #{fmt(b, names, :app)} #{fmt(i, names, :app)}"

  defp fmt({:bufset, b, i, v}, names, _),
    do: "bufSet #{fmt(b, names, :app)} #{fmt(i, names, :app)} #{fmt(v, names, :app)}"

  defp fmt({:bufswap, b, i, v}, names, _),
    do: "bufSwap #{fmt(b, names, :app)} #{fmt(i, names, :app)} #{fmt(v, names, :app)}"

  defp fmt(:blaw, _, _), do: "blaw"

  defp fmt(:rfl, _, _), do: "refl"
  defp fmt(:ivl, _, _), do: "I"
  defp fmt(:i0, _, _), do: "i0"
  defp fmt(:i1, _, _), do: "i1"
  defp fmt(:i64, _, _), do: "I64"
  defp fmt(:f32ty, _, _), do: "F32"

  defp fmt({:var, i}, names, _) when is_integer(i) do
    case Enum.at(names, i) do
      nil -> "##{i}"
      name -> name
    end
  end

  defp fmt({:def, n}, _, _), do: n

  defp fmt({:su, t}, names, _) do
    "suc(#{fmt(t, names, :none)})"
  end

  defp fmt({:pi, q, a, x, b}, names, prec) do
    wrap(
      prec,
      :arrow,
      "Π (#{qty_mark(q)}#{x} : #{fmt(a, names, :none)}) → #{fmt(b, [x | names], :arrow)}"
    )
  end

  defp fmt({:lam, q, a, x, t}, names, prec) do
    wrap(
      prec,
      :arrow,
      "λ (#{qty_mark(q)}#{x} : #{fmt(a, names, :none)}) → #{fmt(t, [x | names], :arrow)}"
    )
  end

  defp fmt({:app, f, a}, names, prec) do
    {h, args} = spine(f, [a])
    printed = Enum.map_join([h | args], " ", &fmt(&1, names, :app))
    wrap(prec, :app, printed)
  end

  defp fmt({:prod, a, b}, names, prec) do
    wrap(prec, :prod, "#{fmt(a, names, :prod)} × #{fmt(b, names, :prod)}")
  end

  defp fmt({:pair, a, b}, names, _) do
    "(#{fmt(a, names, :none)}, #{fmt(b, names, :none)})"
  end

  defp fmt({:letp, e, t}, names, _) do
    "let (a, b) = #{fmt(e, names, :none)} in #{fmt(t, ["b", "a" | names], :none)}"
  end

  defp fmt({:idt, a, l, r}, names, _) do
    "{#{fmt(l, names, :none)} ≡ #{fmt(r, names, :none)} : #{fmt(a, names, :none)}}"
  end

  defp fmt({:pathp, x, a, l, r}, names, _) do
    "{#{fmt(l, names, :none)} ≡ #{fmt(r, names, :none)} : (#{x} : I) → #{fmt(a, [x | names], :none)}}"
  end

  defp fmt({:plam, x, t}, names, prec) do
    wrap(prec, :arrow, "λ (#{x} : I) → #{fmt(t, [x | names], :arrow)}")
  end

  defp fmt({:papp, p, r}, names, prec) do
    wrap(prec, :app, "#{fmt(p, names, :app)} @ #{fmt(r, names, :app)}")
  end

  defp fmt({:coe, r, s, i, a, e}, names, prec) do
    wrap(
      prec,
      :app,
      "coe #{fmt(r, names, :app)} #{fmt(s, names, :app)} (λ (#{i} : I) → #{fmt(a, [i | names], :none)}) #{fmt(e, names, :app)}"
    )
  end

  defp fmt({:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, names, prec) do
    wrap(
      prec,
      :app,
      "hcom #{fmt(r, names, :app)} #{fmt(s, names, :app)} (λ (#{j} : I) → #{fmt(a, [j | names], :none)}) #{fmt(x, names, :app)} (λ (#{k0} : I) → #{fmt(u0, [k0 | names], :none)}) (λ (#{k1} : I) → #{fmt(u1, [k1 | names], :none)}) (λ (#{jc} : I) → #{fmt(c, [jc | names], :none)})"
    )
  end

  defp fmt({:trunc, a}, names, prec), do: wrap(prec, :app, "Trunc #{fmt(a, names, :app)}")
  defp fmt({:tinc, a}, names, prec), do: wrap(prec, :app, "tinc #{fmt(a, names, :app)}")

  defp fmt({:tsquash, x, y, r}, names, prec) do
    wrap(
      prec,
      :app,
      "tsquash #{fmt(x, names, :app)} #{fmt(y, names, :app)} #{fmt(r, names, :app)}"
    )
  end

  defp fmt({:trec, a, b, h, f, e}, names, prec) do
    wrap(
      prec,
      :app,
      "trec #{fmt(a, names, :app)} #{fmt(b, names, :app)} #{fmt(h, names, :app)} #{fmt(f, names, :app)} #{fmt(e, names, :app)}"
    )
  end

  defp fmt({:quot, a, r}, names, prec) do
    wrap(prec, :app, "Quot #{fmt(a, names, :app)} #{fmt(r, names, :app)}")
  end

  defp fmt({:qcls, a}, names, prec), do: wrap(prec, :app, "qcls #{fmt(a, names, :app)}")

  defp fmt({:qeq, a, b, rel, r}, names, prec) do
    wrap(
      prec,
      :app,
      "qeq #{fmt(a, names, :app)} #{fmt(b, names, :app)} #{fmt(rel, names, :app)} #{fmt(r, names, :app)}"
    )
  end

  defp fmt({:qsquash, p, q, r}, names, prec) do
    wrap(
      prec,
      :app,
      "qsquash #{fmt(p, names, :app)} #{fmt(q, names, :app)} #{fmt(r, names, :app)}"
    )
  end

  defp fmt({:qind, a, r, b, h, f, resp, e}, names, prec) do
    wrap(
      prec,
      :app,
      "qind #{fmt(a, names, :app)} #{fmt(r, names, :app)} #{fmt(b, names, :app)} #{fmt(h, names, :app)} #{fmt(f, names, :app)} #{fmt(resp, names, :app)} #{fmt(e, names, :app)}"
    )
  end

  defp fmt({:pdiscr, b, p}, names, prec) do
    wrap(prec, :app, "pdiscr #{fmt(b, names, :app)} #{fmt(p, names, :app)}")
  end

  defp fmt({:rwt, e, p, t}, names, _) do
    "rewrite #{fmt(e, names, :none)} motive (λ z → #{fmt(p, ["z" | names], :none)}) in #{fmt(t, names, :none)}"
  end

  defp fmt({:ann, e, a}, names, _) do
    "{#{fmt(e, names, :none)} : #{fmt(a, names, :none)}}"
  end

  defp fmt({:mnat, e, p, z, s}, names, _) do
    "match #{fmt(e, names, :none)} motive (λ x → #{fmt(p, ["x" | names], :none)}) | 0 => #{fmt(z, names, :none)} | suc n => #{fmt(s, ["n" | names], :none)}"
  end

  defp fmt({:memp, e, p}, names, _) do
    "matchEmpty #{fmt(e, names, :none)} motive (λ x → #{fmt(p, ["x" | names], :none)})"
  end

  defp fmt({:munit, e, p, u}, names, _) do
    "match #{fmt(e, names, :none)} motive (λ x → #{fmt(p, ["x" | names], :none)}) | tt => #{fmt(u, names, :none)}"
  end

  defp fmt({:matom, e, p, bs}, names, _) do
    branches =
      Enum.map_join(bs, " ", fn {name, body} ->
        "| :#{name} => #{fmt(body, names, :none)}"
      end)

    "match #{fmt(e, names, :none)} motive (λ x → #{fmt(p, ["x" | names], :none)}) #{branches}"
  end

  defp fmt({tag, e, p, bs}, names, _) when tag in [:mwbool, :mopt] do
    branches =
      Enum.map_join(bs, " ", fn {cname, ar, body} ->
        xs = for i <- 0..(ar - 1)//1, do: "x#{i}"
        env = Enum.reverse(xs) ++ names
        binders = if xs == [], do: "", else: " " <> Enum.join(xs, " ")
        "| #{cname}#{binders} => #{fmt(body, env, :none)}"
      end)

    "match #{fmt(e, names, :none)} motive (λ x → #{fmt(p, ["x" | names], :none)}) #{branches}"
  end

  defp fmt({:mdata, e, p, bs}, names, _) do
    branches =
      Enum.map_join(bs, " ", fn {cname, ar, body} ->
        xs = for i <- 0..(ar - 1)//1, do: "x#{i}"
        env = Enum.reverse(xs) ++ names
        "| #{cname} #{Enum.join(xs, " ")} => #{fmt(body, env, :none)}"
      end)

    "match #{fmt(e, names, :none)} motive (λ x → #{fmt(p, ["x" | names], :none)}) #{branches}"
  end

  defp fmt({:nu, f}, names, _) do
    "ν (x : _) → #{fmt(f, ["x" | names], :none)}"
  end

  defp fmt({:unf, s, f}, names, _) do
    "unfold #{fmt(s, names, :app)} #{fmt(f, names, :app)}"
  end

  defp fmt({:ucons, s}, names, _) do
    "uncons #{fmt(s, names, :app)}"
  end

  defp fmt({:bisim, s, t}, names, _) do
    "#{fmt(s, names, :none)} ~ #{fmt(t, names, :none)}"
  end

  defp fmt({:tensor, d, s}, names, _) do
    "Tensor #{fmt(d, names, :app)} #{fmt(s, names, :app)}"
  end

  defp fmt({:addi, x, y}, names, _), do: "addi #{fmt(x, names, :app)} #{fmt(y, names, :app)}"
  defp fmt({:muli, x, y}, names, _), do: "muli #{fmt(x, names, :app)} #{fmt(y, names, :app)}"
  defp fmt({:addt, t, u}, names, _), do: "addt #{fmt(t, names, :app)} #{fmt(u, names, :app)}"
  defp fmt({:toi64, t}, names, _), do: "toI64 #{fmt(t, names, :app)}"
  defp fmt({:packi, x, y}, names, _), do: "packI #{fmt(x, names, :app)} #{fmt(y, names, :app)}"

  defp fmt({:f32, op, args}, names, _) do
    head = f32_head(op)

    case args do
      [] -> head
      _ -> Enum.map_join([head | Enum.map(args, &fmt(&1, names, :app))], " ", & &1)
    end
  end

  defp fmt({:word, op, args}, names, _) do
    head = word_head(op)

    case args do
      [] -> head
      _ -> Enum.map_join([head | Enum.map(args, &fmt(&1, names, :app))], " ", & &1)
    end
  end

  defp fmt(other, _, _), do: inspect(other)

  defp f32_head({:flit, bits}), do: "f32 " <> Muro.F32.format(bits)
  defp f32_head(:fneg), do: "fneg"
  defp f32_head(:frsqrt), do: "frsqrt"
  defp f32_head(:fadd), do: "fadd"
  defp f32_head(:fsub), do: "fsub"
  defp f32_head(:fmul), do: "fmul"
  defp f32_head(:fdiv), do: "fdiv"
  defp f32_head(:fmin), do: "fmin"
  defp f32_head(:fmax), do: "fmax"
  defp f32_head(:flt), do: "flt"
  defp f32_head(:fle), do: "fle"

  defp word_head({:ty, :u8}), do: "U8"
  defp word_head({:ty, :u32}), do: "U32"
  defp word_head({:ty, :u64}), do: "U64"
  defp word_head({:lit, k, n}), do: "#{word_kind(k)}##{n}"
  defp word_head({:of, :u8}), do: "toU8"
  defp word_head({:of, :u32}), do: "toU32"
  defp word_head({:of, :u64}), do: "toU64"
  defp word_head({:of, :i64}), do: "toI64"
  defp word_head(:ton), do: "toNat"
  defp word_head(:add), do: "addi"
  defp word_head(:sub), do: "subi"
  defp word_head(:mul), do: "muli"
  defp word_head(:cadd), do: "addc"
  defp word_head(:csub), do: "subc"
  defp word_head(:cmul), do: "mulc"
  defp word_head(:div), do: "divi"
  defp word_head(:rem), do: "remi"
  defp word_head(:eq), do: "eqi"
  defp word_head(:lt), do: "lti"
  defp word_head(:le), do: "lei"
  defp word_head(:and), do: "andi"
  defp word_head(:or), do: "ori"
  defp word_head(:xor), do: "xori"
  defp word_head(:not), do: "noti"
  defp word_head(:shl), do: "shli"
  defp word_head(:shr), do: "shri"
  defp word_head({:cast, :u8}), do: "asU8"
  defp word_head({:cast, :u32}), do: "asU32"
  defp word_head({:cast, :u64}), do: "asU64"
  defp word_head({:cast, :i64}), do: "asI64"
  defp word_head(:bool), do: "WBool"
  defp word_head(true), do: "wtrue"
  defp word_head(false), do: "wfalse"
  defp word_head(:opt), do: "Opt"
  defp word_head({:optk, k}), do: "Opt #{word_kind(k)}"
  defp word_head(:some), do: "wsome"
  defp word_head(:none), do: "wnone"
  defp word_head(:link), do: "wlink"
  defp word_head(:law), do: "wlaw"

  defp word_kind(:u8), do: "U8"
  defp word_kind(:u32), do: "U32"
  defp word_kind(:u64), do: "U64"
  defp word_kind(:i64), do: "I64"

  defp spine({:app, f, a}, acc), do: spine(f, [a | acc])
  defp spine(h, acc), do: {h, acc}

  defp qty_mark({:grade, c, t}), do: "(#{Muro.Grade.show(c)}, #{Muro.Grade.show(t)}) "
  defp qty_mark(:erased), do: "-"
  defp qty_mark(:reuse), do: "+"
  defp qty_mark(:linear), do: "%1 "
  defp qty_mark(_), do: ""

  defp wrap(:none, _, s), do: s
  defp wrap(:arrow, :arrow, s), do: s
  defp wrap(:app, :app, s), do: "(#{s})"
  defp wrap(:prod, :prod, s), do: "(#{s})"
  defp wrap(_, _, s), do: "(#{s})"
end
