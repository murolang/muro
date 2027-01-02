defmodule Muro.Parser do
  @moduledoc """
  Tiny .muro parser. Agda-looking: Π, λ, match, explicit types.
  """

  alias Muro.{Print, Words}

  @src_key {__MODULE__, :src}
  @noting_key {__MODULE__, :noting_proc}
  @notes_key {__MODULE__, :proc_notes}
  @span_key {__MODULE__, :span_on}
  @span_stack {__MODULE__, :span_stack}
  @span_bad {__MODULE__, :span_bad}
  # Set only while a constructor type is parsed, so `doc "` ends that
  # type and is not an argument. It is cleared before the doc is read.
  @ctor_doc_key {__MODULE__, :ctor_doc}

  # `parse_atom` classifies one scanned word. The key is the whole word,
  # so `matchEmpty` is not `match` and `sliceLen` is not `slice`.
  @atom_words %{
    "Atom" => {:leaf, :atom},
    "String" => {:leaf, :string},
    "strCat" => {:bin, :scat},
    "strLen" => {:una, :slen},
    "strEq" => {:bin, :seq},
    "Bytes" => {:leaf, :bytes},
    "Slice" => {:leaf, :slice},
    "bytesCat" => {:bin, :bcat},
    "bytesLen" => {:una, :blen},
    "sliceLen" => {:una, :xlen},
    "bytesEq" => {:bin, :beq},
    "sliceEq" => {:bin, :xeq},
    "bytesGet" => {:bin, :aget},
    "sliceGet" => {:bin, :bget},
    "sliceUncons" => {:una, :bunc},
    "strBytes" => {:una, :sbytes},
    "sliceUntil" => {:bin, :btil},
    "sliceAfter" => {:bin, :baft},
    "bytesFold" => {:fold, :afold},
    "sliceFold" => {:fold, :bfold},
    "slice" => {:tern, :bsub},
    "Buf" => {:una, :bufty},
    "withBuf" => :withbuf,
    "bufLen" => {:una, :buflen},
    "bufGet" => {:bin, :bufget},
    "bufSet" => {:tern, :bufset},
    "bufSwap" => {:tern, :bufswap},
    "Type" => {:leaf, :typ},
    "Nat" => {:leaf, :nat},
    "I64" => {:leaf, :i64},
    "U8" => {:wleaf, {:ty, :u8}},
    "U32" => {:wleaf, {:ty, :u32}},
    "U64" => {:wleaf, {:ty, :u64}},
    "WBool" => {:wleaf, :bool},
    "wtrue" => {:wleaf, true},
    "wfalse" => {:wleaf, false},
    "wnone" => {:wleaf, :none},
    "Opt" => {:wuna, :opt},
    "wsome" => {:wuna, :some},
    "wlink" => {:wuna, :link},
    "wlaw" => {:wleaf, :law},
    "F32" => {:leaf, :f32ty},
    "f32" => :f32,
    "fneg" => {:f32u, :fneg},
    "frsqrt" => {:f32u, :frsqrt},
    "fadd" => {:f32b, :fadd},
    "fsub" => {:f32b, :fsub},
    "fmul" => {:f32b, :fmul},
    "fdiv" => {:f32b, :fdiv},
    "fmin" => {:f32b, :fmin},
    "fmax" => {:f32b, :fmax},
    "flt" => {:f32b, :flt},
    "fle" => {:f32b, :fle},
    "Tensor" => {:bin, :tensor},
    "addi" => {:wbin, :add},
    "subi" => {:wbin, :sub},
    "muli" => {:wbin, :mul},
    "addc" => {:wbin, :cadd},
    "subc" => {:wbin, :csub},
    "mulc" => {:wbin, :cmul},
    "divi" => {:wbin, :div},
    "remi" => {:wbin, :rem},
    "eqi" => {:wbin, :eq},
    "lti" => {:wbin, :lt},
    "lei" => {:wbin, :le},
    "andi" => {:wbin, :and},
    "ori" => {:wbin, :or},
    "xori" => {:wbin, :xor},
    "noti" => {:wuna, :not},
    "shli" => {:wbin, :shl},
    "shri" => {:wbin, :shr},
    "addt" => {:bin, :addt},
    "toU8" => {:wuna, {:of, :u8}},
    "toU32" => {:wuna, {:of, :u32}},
    "toU64" => {:wuna, {:of, :u64}},
    "toI64" => {:wuna, {:of, :i64}},
    "toNat" => {:wuna, :ton},
    "asU8" => {:wuna, {:cast, :u8}},
    "asU32" => {:wuna, {:cast, :u32}},
    "asU64" => {:wuna, {:cast, :u64}},
    "asI64" => {:wuna, {:cast, :i64}},
    "packI" => {:bin, :packi},
    "Unit" => {:leaf, :unit},
    "Empty" => {:leaf, :empty},
    "refl" => {:leaf, :rfl},
    "tt" => {:leaf, :one},
    "suc" => :suc,
    "Stream" => :stream,
    "Always" => :always,
    "bisim" => :bisim,
    "unfold" => :unfold,
    "uncons" => :uncons,
    "let" => :let,
    "fst" => :fst,
    "snd" => :snd,
    "head" => :head,
    "tail" => :tail,
    "Pi" => :pi,
    "lam" => :lam,
    "matchEmpty" => :match_empty,
    "match" => :match,
    "rewrite" => :rewrite,
    "coe" => :coe,
    "hcom" => :hcom,
    "Trunc" => {:una, :trunc},
    "tinc" => {:una, :tinc},
    "tsquash" => {:tern, :tsquash},
    "trec" => :trec,
    "Quot" => {:bin, :quot},
    "qcls" => {:una, :qcls},
    "qeq" => :qeq,
    "qsquash" => {:tern, :qsquash},
    "qind" => :qind,
    "pdiscr" => {:bin, :pdiscr}
  }

  def parse(src) when is_binary(src) do
    Print.isolate_line_index(fn ->
      prev_src = Process.get(@src_key)
      Process.put(@src_key, src)

      try do
        case parse_book(skip(src)) do
          {:ok, book, rest} ->
            rest = skip(rest)

            if rest == "" do
              {:ok, book}
            else
              {:error, err(rest, "trailing input: #{String.slice(rest, 0, 40)}")}
            end

          other ->
            other
        end
      after
        restore_src(prev_src)
      end
    end)
  end

  defp restore_src(nil), do: Process.delete(@src_key)
  defp restore_src(prev), do: Process.put(@src_key, prev)

  defp here(rest) do
    src = Process.get(@src_key, "")
    Print.offset_to_loc(src, max(0, byte_size(src) - byte_size(rest)))
  end

  # Source spans for one definition body, parallel to `Muro.Ast.children/1`.
  # Off except while that body is parsed. A mismatch drops the span; the
  # body itself is unchanged.
  defp span_on?, do: Process.get(@span_key) == true

  # `n` is how many children were just pushed. They are the front of the
  # stack. The tail is the ancestors still open. A right-nested term
  # makes that tail as deep as the term, so `length` on every node is
  # quadratic in the depth. Take `n` and leave the tail.
  defp push_span(loc, n) when is_integer(n) and n >= 0 do
    if span_on?() do
      stack = Process.get(@span_stack, [])

      case take_spans(stack, n, []) do
        {:ok, kids, rest} ->
          Process.put(@span_stack, [{loc, kids} | rest])

        :short ->
          Process.put(@span_bad, true)
          Process.put(@span_stack, [{loc, []} | stack])
      end
    end

    :ok
  end

  # Children were pushed most recently first. The accumulator puts them
  # back in source order, as `Enum.reverse` of `Enum.split` did.
  defp take_spans(rest, 0, acc), do: {:ok, acc, rest}
  defp take_spans([head | tail], n, acc) when n > 0, do: take_spans(tail, n - 1, [head | acc])
  defp take_spans([], n, _acc) when n > 0, do: :short

  defp push_node(node) do
    if span_on?(), do: Process.put(@span_stack, [node | Process.get(@span_stack, [])])
    :ok
  end

  defp pop_span do
    case Process.get(@span_stack, []) do
      [top | rest] ->
        Process.put(@span_stack, rest)
        top

      [] ->
        Process.put(@span_bad, true)
        {{1, 1}, []}
    end
  end

  defp ok_leaf(loc, term, rest) do
    push_span(loc, 0)
    {:ok, term, rest}
  end

  defp ok_node(loc, term, n, rest) do
    push_span(loc, n)
    {:ok, term, rest}
  end

  defp without_span(fun) do
    old = Process.get(@span_key)
    Process.put(@span_key, false)

    try do
      fun.()
    after
      Process.put(@span_key, old)
    end
  end

  defp parse_body_term(s) do
    Process.put(@span_key, true)
    Process.put(@span_stack, [])
    Process.put(@span_bad, false)

    try do
      case parse_term(s, 0) do
        {:ok, term, rest} ->
          span =
            case {Process.get(@span_bad), Process.get(@span_stack)} do
              {false, [one]} -> if(span_match?(term, one), do: one, else: nil)
              _ -> nil
            end

          {:ok, term, span, rest}

        {:error, _} = err ->
          err
      end
    after
      Process.delete(@span_key)
      Process.delete(@span_stack)
      Process.delete(@span_bad)
    end
  end

  defp span_match?(term, {_loc, kids}) do
    cs = Muro.Ast.children(term)

    length(cs) == length(kids) and
      Enum.all?(Enum.zip(cs, kids), fn {c, k} -> span_match?(c, k) end)
  end

  defp span_match?(_, _), do: false

  # An error with nothing left names the last line of the file.
  defp err(rest, msg) do
    src = Process.get(@src_key, "")

    if skip(rest) == "" do
      "#{Print.loc_prefix(Print.offset_to_loc(src, byte_size(src)))}#{eof_msg(msg)}"
    else
      "#{Print.loc_prefix(here(rest))}#{msg}"
    end
  end

  defp eof_msg("expected " <> what), do: "unexpected end of file, expected #{what}"
  defp eof_msg(msg), do: msg

  # Locations of process steps, in preorder, while a conform or a read is parsed.
  # A parenthesis is not a step. A protocol `rec` is not one either.
  defp note(s) do
    if Process.get(@noting_key) do
      Process.put(@notes_key, [here(s) | Process.get(@notes_key, [])])
    end

    :ok
  end

  defp with_steps(s, bound \\ MapSet.new()) do
    Process.put(@noting_key, true)
    Process.put(@notes_key, [])

    try do
      case parse_proc(s, bound) do
        {:ok, proc, rest} ->
          notes = Enum.reverse(Process.get(@notes_key, []))
          {:ok, proc, zip_steps(proc, notes), rest}

        other ->
          other
      end
    after
      Process.delete(@noting_key)
      Process.delete(@notes_key)
    end
  end

  defp zip_steps(proc, notes) do
    case take_span(proc, notes) do
      {:ok, span, []} -> span
      _ -> nil
    end
  end

  defp take_span(:done, [at | rest]), do: {:ok, %{at: at, down: []}, rest}
  defp take_span(:stop, [at | rest]), do: {:ok, %{at: at, down: []}, rest}
  defp take_span({:call, _}, [at | rest]), do: {:ok, %{at: at, down: []}, rest}

  defp take_span({:put, _, _, p}, [at | rest]), do: take_one(at, p, rest)
  defp take_span({:get, _, _, p}, [at | rest]), do: take_one(at, p, rest)
  defp take_span({:pick0, p}, [at | rest]), do: take_one(at, p, rest)
  defp take_span({:pick1, p}, [at | rest]), do: take_one(at, p, rest)
  defp take_span({:rec, _, p}, [at | rest]), do: take_one(at, p, rest)

  defp take_span({:cover, p, q}, [at | rest]), do: take_two(at, p, q, rest)
  defp take_span({:iget, _, p, q}, [at | rest]), do: take_two(at, p, q, rest)

  defp take_span({:on_fail, recv, _, arm}, notes) do
    with {:ok, a, rest} <- take_span(recv, notes),
         {:ok, b, rest} <- take_span(arm, rest) do
      {:ok, %{at: a.at, down: a.down ++ [b]}, rest}
    end
  end

  defp take_span({:match, _, arms}, [at | rest]) do
    with {:ok, cs, rest} <- take_many(arms, rest) do
      {:ok, %{at: at, down: cs}, rest}
    end
  end

  # A named arm is the process it stores. A product arm is the same.
  # The `|` line is not a step of its own.
  defp take_span({:arm, _, _, p}, notes), do: take_span(p, notes)
  defp take_span({:prod, _, p}, notes), do: take_span(p, notes)

  defp take_span(_, _), do: :error

  defp take_one(at, p, rest) do
    with {:ok, c, rest} <- take_span(p, rest) do
      {:ok, %{at: at, down: [c]}, rest}
    end
  end

  defp take_two(at, p, q, rest) do
    with {:ok, a, rest} <- take_span(p, rest),
         {:ok, b, rest} <- take_span(q, rest) do
      {:ok, %{at: at, down: [a, b]}, rest}
    end
  end

  defp take_many([], rest), do: {:ok, [], rest}

  defp take_many([p | ps], rest) do
    with {:ok, s, rest} <- take_span(p, rest),
         {:ok, ss, rest} <- take_many(ps, rest) do
      {:ok, [s | ss], rest}
    end
  end

  defp parse_book(s), do: parse_book(s, [])

  defp parse_book(s, acc) do
    s = skip(s)

    cond do
      s == "" ->
        {:ok, Enum.reverse(acc), ""}

      nu_start?(s) ->
        case parse_nu(s) do
          {:ok, rest} -> parse_book(rest, acc)
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end

      import_start?(s) ->
        case parse_import(s) do
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end

      param_start?(s) ->
        case parse_param(s) do
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end

      data_start?(s) ->
        case parse_data(s) do
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end

      quotient_start?(s) ->
        case parse_quotient(s) do
          {:ok, ds, rest} -> noted_many(ds, rest, acc)
          err -> err
        end

      session_start?(s) ->
        case parse_session(s) do
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end

      conform_start?(s) ->
        case parse_conform(s) do
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end

      prefix_start?(s) ->
        case parse_prefix(s) do
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end

      place_start?(s) ->
        case parse_place(s) do
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end

      scheme_start?(s) ->
        case parse_scheme(s) do
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end

      move_start?(s) ->
        case parse_move(s) do
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end

      endpoint_start?(s) ->
        case parse_endpoint(s) do
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end

      read_start?(s) ->
        case parse_read(s) do
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end

      meet_start?(s) ->
        case parse_meet(s) do
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end

      temporal_start?(s) ->
        case parse_temporal(s) do
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end

      family_start?(s) ->
        case parse_family(s) do
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end

      contract_start?(s) ->
        case parse_contract(s) do
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end

      talk_start?(s) ->
        case parse_talk(s) do
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end

      choreography_start?(s) ->
        case parse_choreography(s) do
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end

      repr_start?(s) ->
        case parse_repr(s) do
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end

      seat_start?(s) ->
        case parse_seat(s) do
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end

      link_start?(s) ->
        case parse_link(s) do
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end

      axiom_start?(s) ->
        case parse_axiom(s) do
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end

      may_revert_mark?(s) ->
        {:error, err(s, revert_only())}

      may_redeliver_mark?(s) ->
        {:error, err(s, redeliver_only())}

      may_fail_mark?(s) ->
        {:error, err(s, may_fail_only())}

      word_kw?(s, "doc") ->
        case parse_doc_clause(s) do
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end

      true ->
        case parse_def(s) do
          {:ok, d, rest} -> noted(s, d, rest, acc)
          err -> err
        end
    end
  end

  # `doc name "…"`. The string is the constructor doc's string.
  # `def doc` is still a definition: it starts with `def`.
  defp parse_doc_clause(s) do
    loc = here(s)

    with {:ok, rest} <- kw(s, "doc"),
         {:ok, name, rest} <- ident(rest),
         {:ok, text, rest} <- doc_clause_string(skip(rest)) do
      {:ok, %{kind: :doc, name: name, text: text, loc: loc}, rest}
    end
  end

  defp doc_clause_string("\"" <> body) do
    case read_doc_string(body, []) do
      {:ok, bin, rest} -> {:ok, bin, rest}
      {:error, msg, here} -> {:error, err(here, msg)}
    end
  end

  defp doc_clause_string(s), do: {:error, err(s, "expected string")}

  # `doc name "…"`, and not `doc "…"` (a constructor or once-step doc)
  # and not `doc` followed by a payload word (`send doc end`).
  defp doc_clause_start?(s) do
    s = skip(s)

    if word_kw?(s, "doc") do
      rest = s |> after_kw("doc") |> skip()

      case ident(rest) do
        {:ok, _name, rest} -> has_prefix?(skip(rest), "\"")
        _ -> false
      end
    else
      false
    end
  end

  defp noted(start, decl, rest, acc) do
    decl = Map.put(decl, :extent, {byte_off(start), byte_off(rest)})
    parse_book(rest, [decl | acc])
  end

  defp noted_many(decls, rest, acc) do
    parse_book(rest, Enum.reverse(decls) ++ acc)
  end

  defp byte_off(rest) do
    src = Process.get(@src_key, "")
    max(0, byte_size(src) - byte_size(rest))
  end

  defp nu_start?(s), do: Enum.any?(Words.nu_words(), &word_kw?(s, &1))

  defp import_start?(s), do: word_kw?(s, "import")

  defp parse_import(s) do
    loc = here(s)

    with {:ok, rest} <- kw(s, "import"),
         {:ok, path, rest} <- parse_string(skip(rest)) do
      {:ok, %{kind: :import, path: path, loc: loc}, rest}
    end
  end

  defp param_start?(s), do: word_kw?(s, "param")

  defp parse_param(s) do
    loc = here(s)

    with {:ok, rest} <- kw(s, "param"),
         {:ok, name, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":"),
         {:ok, tag, rest} <- parse_mode(skip(rest)),
         {:ok, ty, rest} <- parse_term(skip(rest), 0) do
      {:ok, Map.merge(%{kind: :param, name: name, type: ty, loc: loc}, tag), rest}
    end
  end

  defp parse_string(s) do
    case s do
      "\"" <> rest -> read_string(rest, "")
      _ -> {:error, err(s, "expected a string")}
    end
  end

  defp read_string("\"" <> rest, acc), do: {:ok, acc, rest}
  defp read_string("\n" <> _ = s, _acc), do: {:error, err(s, "unclosed string")}
  defp read_string("", _acc), do: {:error, err("", "unclosed string")}

  defp read_string(s, acc) do
    {c, rest} = String.split_at(s, 1)
    read_string(rest, acc <> c)
  end

  # A core string is a term. Escapes are `\\`, `\"`, `\n`, and `\u{…}`.
  # A `repr` string and an import path stay on `read_string/2`: a quote
  # ends them and a backslash is a character.
  defp parse_core_string(s) do
    "\"" <> rest = s

    case read_core_string(rest, []) do
      {:ok, bin, rest} -> leaf(s, {:slit, bin}, rest)
      {:error, msg, at} -> {:error, err(at, msg)}
    end
  end

  defp read_core_string("\"" <> rest, acc), do: {:ok, finish_string(acc), rest}
  defp read_core_string("\n" <> _ = s, _acc), do: {:error, "unclosed string", s}
  defp read_core_string("", _acc), do: {:error, "unclosed string", ""}
  defp read_core_string("\\" <> _ = s, acc), do: read_escape(s, acc)

  defp read_core_string(<<c::utf8, rest::binary>>, acc),
    do: read_core_string(rest, [c | acc])

  defp read_core_string(s, _acc), do: {:error, "bad string", s}

  # A bytes literal is raw octets. Escapes are `\\`, `\"`, `\n`, `\r`,
  # `\t`, and `\xHH` (exactly two hex digits). `\u{…}` is a string escape.
  defp parse_bytes(s) do
    "b\"" <> rest = s

    case read_bytes(rest, []) do
      {:ok, bin, rest} -> leaf(s, {:blit, bin}, rest)
      {:error, msg, at} -> {:error, err(at, msg)}
    end
  end

  defp read_bytes("\"" <> rest, acc), do: {:ok, IO.iodata_to_binary(Enum.reverse(acc)), rest}
  defp read_bytes("\n" <> _ = s, _acc), do: {:error, "unclosed bytes", s}
  defp read_bytes("", _acc), do: {:error, "unclosed bytes", ""}
  defp read_bytes("\\\\" <> rest, acc), do: read_bytes(rest, ["\\" | acc])
  defp read_bytes("\\\"" <> rest, acc), do: read_bytes(rest, ["\"" | acc])
  defp read_bytes("\\n" <> rest, acc), do: read_bytes(rest, ["\n" | acc])
  defp read_bytes("\\r" <> rest, acc), do: read_bytes(rest, ["\r" | acc])
  defp read_bytes("\\t" <> rest, acc), do: read_bytes(rest, ["\t" | acc])

  defp read_bytes(<<"\\x", a, b, rest::binary>>, acc) do
    case {hex_digit(a), hex_digit(b)} do
      {{:ok, hi}, {:ok, lo}} -> read_bytes(rest, [<<hi * 16 + lo>> | acc])
      _ -> {:error, "bad escape", "\\x" <> <<a, b>> <> rest}
    end
  end

  defp read_bytes("\\" <> _ = s, _acc), do: {:error, "bad escape", s}
  defp read_bytes(<<byte, rest::binary>>, acc), do: read_bytes(rest, [<<byte>> | acc])

  defp hex_digit(c) when c in ?0..?9, do: {:ok, c - ?0}
  defp hex_digit(c) when c in ?a..?f, do: {:ok, c - ?a + 10}
  defp hex_digit(c) when c in ?A..?F, do: {:ok, c - ?A + 10}
  defp hex_digit(_), do: :error

  defp read_escape("\\\\" <> rest, acc), do: read_core_string(rest, [?\\ | acc])
  defp read_escape("\\\"" <> rest, acc), do: read_core_string(rest, [?" | acc])
  defp read_escape("\\n" <> rest, acc), do: read_core_string(rest, [?\n | acc])
  defp read_escape("\\u{" <> rest, acc), do: read_scalar(rest, acc)
  defp read_escape(s, _acc), do: {:error, "bad escape", s}

  defp read_scalar(s, acc) do
    case take_hex(s, 0, 0) do
      {:ok, n, k, rest} when k > 0 -> close_scalar(rest, n, acc)
      _ -> {:error, "bad unicode scalar", s}
    end
  end

  defp take_hex(<<c, rest::binary>>, n, k) when k < 6 and c in ?0..?9,
    do: take_hex(rest, n * 16 + (c - ?0), k + 1)

  defp take_hex(<<c, rest::binary>>, n, k) when k < 6 and c in ?a..?f,
    do: take_hex(rest, n * 16 + (c - ?a + 10), k + 1)

  defp take_hex(<<c, rest::binary>>, n, k) when k < 6 and c in ?A..?F,
    do: take_hex(rest, n * 16 + (c - ?A + 10), k + 1)

  defp take_hex(s, n, k), do: {:ok, n, k, s}

  defp close_scalar("}" <> rest, n, acc) do
    if scalar?(n) do
      read_core_string(rest, [n | acc])
    else
      {:error, "bad unicode scalar", rest}
    end
  end

  defp close_scalar(<<c, _::binary>> = s, _n, _acc)
       when c in ?0..?9 or c in ?a..?f or c in ?A..?F,
       do: {:error, "bad unicode scalar", s}

  defp close_scalar(s, _n, _acc), do: {:error, "unclosed unicode escape", s}

  defp scalar?(n) when is_integer(n) and n >= 0 and n <= 0x10FFFF,
    do: n < 0xD800 or n > 0xDFFF

  defp scalar?(_), do: false

  defp finish_string(acc) do
    acc |> Enum.reverse() |> :unicode.characters_to_binary()
  end

  # `ν Stream (A : Type) : Type where uncons : Stream A → A × Stream A`
  # is checked for shape and dropped: Stream is primitive. Any other name
  # declares a family over its indices,
  #
  #   ν Name (x₁ : A₁) … (xₙ : Aₙ) : Type where uncons : Name x₁ … xₙ → B
  #
  # and is the spec definition `Name : Π (x₁ : A₁) … → Type` whose body
  # is `ν Name. λ x₁ … xₙ → B`: inside B, Name is the ν-bound family.
  defp parse_nu(s) do
    loc = here(s)
    rest = s |> skip() |> eat_kw(Words.nu_words())

    with {:ok, name, rest} <- ident(skip(rest)) do
      if name == "Stream", do: parse_nu_stream(rest), else: parse_nu_family(name, loc, rest)
    end
  end

  defp parse_nu_family(name, loc, s) do
    with {:ok, binders, rest} <- parse_param_binders(skip(s)),
         :ok <-
           if(binders == [],
             do: {:error, err(rest, "a ν family takes at least one index")},
             else: :ok
           ),
         {:ok, rest} <- tok(skip(rest), ":"),
         {:ok, sort, rest} <- parse_term(skip(rest), 0),
         :ok <- if(sort == :typ, do: :ok, else: {:error, err(rest, "a ν family is a Type")}),
         {:ok, rest} <- kw(skip(rest), "where"),
         {:ok, ctor, rest} <- ident(skip(rest)),
         :ok <- if(ctor == "uncons", do: :ok, else: {:error, err(rest, "expected uncons")}),
         {:ok, rest} <- tok(skip(rest), ":"),
         {:ok, ctor_ty, rest} <- parse_term(skip(rest), 0),
         {:ok, body} <- nu_family_body(name, binders, ctor_ty, rest) do
      ty = List.foldr(binders, :typ, fn {q, x, a}, acc -> {:pi, q, a, x, acc} end)
      fam = List.foldr(binders, body, fn {q, x, a}, acc -> {:lam, q, a, x, acc} end)
      {:ok, %{name: name, mode: :spec, type: ty, body: {:nu, name, fam}, loc: loc}, rest}
    end
  end

  defp nu_family_body(name, binders, {:pi, _, dom, _, body}, rest) do
    self = Enum.reduce(binders, {:var, name}, fn {_, x, _}, acc -> {:app, acc, {:var, x}} end)

    if dom == self,
      do: {:ok, body},
      else: {:error, err(rest, "uncons must take #{name} applied to its indices in order")}
  end

  defp nu_family_body(name, _binders, _ty, rest),
    do: {:error, err(rest, "uncons must be a function from #{name} applied to its indices")}

  defp parse_nu_stream(rest) do
    with {:ok, {_q, _x, a}, rest} <- parse_binder(rest),
         {:ok, rest} <- tok(skip(rest), ":"),
         {:ok, ty, rest} <- parse_term(skip(rest), 0),
         {:ok, rest} <- kw(skip(rest), "where"),
         {:ok, ctor, rest} <- ident(skip(rest)),
         :ok <- if(ctor == "uncons", do: :ok, else: {:error, "expected uncons"}),
         {:ok, rest} <- tok(skip(rest), ":"),
         {:ok, _ctor_ty, rest} <- parse_term(skip(rest), 0) do
      _ = {a, ty}
      {:ok, rest}
    end
  end

  defp session_start?(s), do: word_kw?(s, "session")

  defp conform_start?(s), do: word_kw?(s, "conform")

  defp prefix_start?(s), do: word_kw?(s, "prefix")

  # session ping := recv Nat (send Nat end)
  # session %1 ping-done := recv Nat (send Nat end)
  # session back := dual ping
  # %0 is affine, and it is the default. %1 must finish.
  # A dual session with no mark takes the named session's mark.
  # `dual` is a keyword only in that form. Neither mark is a quantity
  # on a Π binder. Keywords here are not term keywords.
  defp parse_session(s) do
    loc = here(s)

    with {:ok, rest} <- kw(s, "session"),
         {:ok, mult, stated, rest} <- parse_session_mult(skip(rest)),
         {:ok, name, rest} <- ident(skip(rest)),
         {:ok, params, rest} <- parse_session_params(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":="),
         {:ok, proto, rest} <- parse_session_proto(skip(rest)) do
      mult =
        case proto do
          {:dual, _} -> if stated, do: mult, else: :inherit
          _ -> mult
        end

      {:ok,
       %{
         kind: :session,
         name: name,
         mode: :spec,
         mult: mult,
         params: params,
         proto: proto,
         loc: loc
       }, rest}
    end
  end

  # `(k : Nat)` before `:=`. A parameter is a nat. The name is in scope
  # in the protocol, as a length or as an argument of a later session.
  defp parse_session_params(s) do
    s = skip(s)

    if has_prefix?(s, "(") do
      with {:ok, name, rest} <- parse_session_param(s),
           {:ok, more, rest} <- parse_session_params(rest) do
        {:ok, [name | more], rest}
      end
    else
      {:ok, [], s}
    end
  end

  defp parse_session_param(s) do
    with {:ok, rest} <- tok(s, "("),
         {:ok, name, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":"),
         {:ok, rest} <- session_param_type(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ")") do
      {:ok, String.to_atom(name), rest}
    end
  end

  defp session_param_type(s) do
    if word_kw?(s, "Nat") do
      {:ok, after_kw(s, "Nat")}
    else
      {:error, err(s, "a session parameter is a nat")}
    end
  end

  defp parse_session_mult("%" <> _ = s) do
    with {:ok, mult, rest} <- parse_mult(s), do: {:ok, mult, true, rest}
  end

  defp parse_session_mult(s), do: {:ok, :affine, false, s}

  # session back := dual ping
  # The other end of ping. The mark stays on ping.
  # session ping := seen pong with peer in ping-exchange
  # The session pong has with peer in that description. The mark is
  # the mark written here. `seen` is a keyword only in this form.
  defp parse_session_proto(s) do
    cond do
      word_kw?(s, "dual") ->
        with {:ok, rest} <- kw(s, "dual"),
             {:ok, ref, rest} <- parse_dual_ref(skip(rest)) do
          {:ok, {:dual, ref}, rest}
        end

      word_kw?(s, "seen") ->
        parse_seen(s)

      true ->
        parse_proto(s)
    end
  end

  defp parse_seen(s) do
    with {:ok, rest} <- kw(s, "seen"),
         {:ok, p, rest} <- ident(skip(rest)),
         {:ok, rest} <- kw(skip(rest), "with"),
         {:ok, q, rest} <- ident(skip(rest)),
         {:ok, rest} <- kw(skip(rest), "in"),
         {:ok, talk, rest} <- ident(skip(rest)) do
      {:ok, {:seen, p, q, talk}, rest}
    end
  end

  # %1 is a whole token. %10 is not %1 followed by 0.
  defp parse_mult("%" <> rest = s) do
    case take_mult(rest) do
      {:ok, mult, more} -> {:ok, mult, more}
      :error -> {:error, err(s, "expected %0 or %1")}
    end
  end

  defp parse_mult(s), do: {:ok, :affine, s}

  defp take_mult("0" <> more), do: close_mult(:affine, more)
  defp take_mult("1" <> more), do: close_mult(:linear, more)
  defp take_mult(_), do: :error

  defp close_mult(mult, more) do
    if more == "" or not ident_char?(more),
      do: {:ok, mult, more},
      else: :error
  end

  # conform pong : ping := get Nat (put 1 done)
  # The process is evidence that it conforms to the named session.
  defp parse_conform(s) do
    loc = here(s)

    with {:ok, rest} <- kw(s, "conform"),
         {:ok, name, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":"),
         {:ok, session, rest} <- parse_session_use(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":="),
         {:ok, proc, steps, rest} <- with_steps(skip(rest)) do
      {:ok,
       %{
         kind: :conform,
         name: name,
         mode: :evidence,
         session: session,
         proc: proc,
         steps: steps,
         loc: loc
       }, rest}
    end
  end

  # prefix admit : conn at 4 :=
  #   send pick b0
  #   recv piece-req
  # A list of directed moves. Evidence that the list is a legal prefix
  # of the session from that position. `at` ends the session use. It is
  # not an argument. An omitted position is the start.
  defp parse_prefix(s) do
    loc = here(s)

    with {:ok, rest} <- kw(s, "prefix"),
         {:ok, name, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":"),
         {:ok, session, rest} <- parse_prefix_use(skip(rest)),
         {:ok, at, rest} <- parse_prefix_at(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":="),
         {:ok, moves, rest} <- parse_pmoves(skip(rest)) do
      {:ok,
       %{
         kind: :prefix,
         name: name,
         mode: :evidence,
         session: session,
         at: at,
         moves: moves,
         loc: loc
       }, rest}
    end
  end

  # `at` and `:=` end the use. `parse_sarg` would take `at` as a name.
  defp parse_prefix_use(s) do
    s = skip(s)

    if word_kw?(s, "dual") do
      with {:ok, rest} <- kw(s, "dual"),
           {:ok, ref, rest} <- parse_prefix_dual(skip(rest)) do
        {:ok, {:dual, ref}, rest}
      end
    else
      parse_prefix_session(s)
    end
  end

  defp parse_prefix_dual(s) do
    s = skip(s)

    if has_prefix?(s, "(") do
      with {:ok, rest} <- tok(s, "("),
           {:ok, ref, rest} <- parse_prefix_session(skip(rest)),
           {:ok, rest} <- tok(skip(rest), ")") do
        {:ok, ref, rest}
      end
    else
      parse_prefix_session(s)
    end
  end

  defp parse_prefix_session(s) do
    with {:ok, name, rest} <- ident(skip(s)) do
      if reserved_session?(name) do
        {:error, err(s, "expected a session")}
      else
        with {:ok, args, rest} <- parse_prefix_sargs(skip(rest)) do
          if args == [] do
            {:ok, name, rest}
          else
            {:ok, {:sess, name, args}, rest}
          end
        end
      end
    end
  end

  defp parse_prefix_sargs(s) do
    s = skip(s)

    cond do
      word_kw?(s, "at") or has_prefix?(s, ":=") ->
        {:ok, [], s}

      true ->
        case parse_sarg(s) do
          {:ok, arg, rest} ->
            with {:ok, more, rest} <- parse_prefix_sargs(rest) do
              {:ok, [arg | more], rest}
            end

          :no ->
            {:ok, [], s}

          {:error, _} = err ->
            err
        end
    end
  end

  defp parse_prefix_at(s) do
    s = skip(s)

    if word_kw?(s, "at") do
      rest = skip(after_kw(s, "at"))

      cond do
        number?(rest) ->
          {digits, more} = take_digits(rest, "")
          {:ok, {:num, String.to_integer(digits)}, more}

        word_kw?(rest, "start") ->
          {:ok, {:name, "start"}, after_kw(rest, "start")}

        true ->
          with {:ok, name, more} <- ident(rest) do
            {:ok, {:name, name}, more}
          end
      end
    else
      {:ok, :start, s}
    end
  end

  defp parse_pmoves(s) do
    s = skip(s)

    cond do
      s == "" or decl_boundary?(s) ->
        {:ok, [], s}

      interaction_start?(s) ->
        with {:ok, move, rest} <- parse_gmove(s),
             {:ok, more, rest} <- parse_pmoves(rest) do
          {:ok, [move | more], rest}
        end

      word_kw?(s, "send") or word_kw?(s, "recv") ->
        with {:ok, move, rest} <- parse_pmove(s),
             {:ok, more, rest} <- parse_pmoves(rest) do
          {:ok, [move | more], rest}
        end

      true ->
        {:error,
         err(s, "expected send or recv, or a choreography move a -> b : label or p chooses label")}
    end
  end

  # A move of a choreography prefix is written as the choreography
  # writes it: `a -> b : label`, with the payload when it is not Unit,
  # or `p chooses label`.
  defp parse_gmove(s) do
    loc = here(s)

    with {:ok, name, rest} <- ident(s) do
      rest = skip(rest)

      if word_kw?(rest, "chooses") do
        with {:ok, label, rest} <- ident(skip(after_kw(rest, "chooses"))) do
          {:ok, {:global, :pick, {name, label}, loc}, rest}
        end
      else
        with {:ok, rest} <- eat_arrow(rest),
             {:ok, to, rest} <- ident(skip(rest)),
             {:ok, rest} <- colon(skip(rest)),
             {:ok, label, rest} <- ident(skip(rest)),
             {:ok, ty, rest} <- parse_msg_pay(skip(rest)) do
          {:ok, {:global, :msg, {name, to, label, ty}, loc}, rest}
        end
      end
    end
  end

  defp parse_pmove(s) do
    loc = here(s)

    with {:ok, dir, rest} <- parse_pmove_dir(s) do
      rest = skip(rest)

      cond do
        word_kw?(rest, "pick") ->
          rest = skip(after_kw(rest, "pick"))

          cond do
            word_kw?(rest, "b0") ->
              {:ok, {dir, :pick, :b0, loc}, after_kw(rest, "b0")}

            word_kw?(rest, "b1") ->
              {:ok, {dir, :pick, :b1, loc}, after_kw(rest, "b1")}

            true ->
              {:error, err(rest, "expected b0 or b1")}
          end

        true ->
          case parse_pval(rest, MapSet.new()) do
            {:ok, {_ty, val}, more} -> {:ok, {dir, :data, val, loc}, more}
            err -> err
          end
      end
    end
  end

  defp parse_pmove_dir(s) do
    cond do
      word_kw?(s, "send") -> {:ok, :send, after_kw(s, "send")}
      word_kw?(s, "recv") -> {:ok, :recv, after_kw(s, "recv")}
      true -> {:error, err(s, "expected send or recv")}
    end
  end

  defp place_start?(s), do: word_kw?(s, "place")

  defp scheme_start?(s), do: word_kw?(s, "scheme")

  defp move_start?(s), do: word_kw?(s, "move")

  # place home := ambient
  # place away := node a
  # `ambient` and `node` are keywords only on this right-hand side.
  defp parse_place(s) do
    loc = here(s)

    with {:ok, rest} <- kw(s, "place"),
         {:ok, name, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":="),
         {:ok, place, rest} <- parse_place_rhs(skip(rest)) do
      {:ok, %{kind: :place, name: name, mode: :spec, place: place, loc: loc}, rest}
    end
  end

  defp parse_place_rhs(s) do
    cond do
      word_kw?(s, "ambient") ->
        {:ok, :ambient, after_kw(s, "ambient")}

      word_kw?(s, "node") ->
        with {:ok, name, rest} <- ident(skip(after_kw(s, "node"))) do
          {:ok, {:node, name}, rest}
        end

      true ->
        {:error, err(s, "expected ambient or node")}
    end
  end

  # scheme local := fixed home
  # scheme poly := any
  defp parse_scheme(s) do
    loc = here(s)

    with {:ok, rest} <- kw(s, "scheme"),
         {:ok, name, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":="),
         {:ok, scheme, rest} <- parse_scheme_rhs(skip(rest)) do
      {:ok, %{kind: :scheme, name: name, mode: :spec, scheme: scheme, loc: loc}, rest}
    end
  end

  defp parse_scheme_rhs(s) do
    cond do
      word_kw?(s, "any") ->
        {:ok, :any, after_kw(s, "any")}

      word_kw?(s, "fixed") ->
        with {:ok, name, rest} <- ident(skip(after_kw(s, "fixed"))) do
          {:ok, {:fixed, name}, rest}
        end

      true ->
        {:error, err(s, "expected any or fixed")}
    end
  end

  # move stay local : home
  # move cross local : away
  # The mark is evidence. `stay` and `cross` are keywords only here.
  defp parse_move(s) do
    loc = here(s)

    with {:ok, rest} <- kw(s, "move"),
         {:ok, mark, rest} <- parse_mark(skip(rest)),
         {:ok, scheme, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":"),
         {:ok, place, rest} <- ident(skip(rest)) do
      {:ok, %{kind: :move, mode: :evidence, mark: mark, scheme: scheme, place: place, loc: loc},
       rest}
    end
  end

  defp parse_mark(s) do
    cond do
      word_kw?(s, "stay") -> {:ok, :stay, after_kw(s, "stay")}
      word_kw?(s, "cross") -> {:ok, :cross, after_kw(s, "cross")}
      true -> {:error, err(s, "expected stay or cross")}
    end
  end

  defp endpoint_start?(s), do: word_kw?(s, "endpoint")

  defp read_start?(s), do: word_kw?(s, "read")

  # endpoint ping-home := ping at local
  # The session's mark is the endpoint's mark. `at` is a keyword only here.
  defp parse_endpoint(s) do
    loc = here(s)

    with {:ok, rest} <- kw(s, "endpoint"),
         {:ok, name, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":="),
         {:ok, _} <- refuse_stray_may_fail(rest),
         {:ok, session, rest} <- ident(skip(rest)),
         {:ok, rest} <- kw(skip(rest), "at"),
         {:ok, scheme, rest} <- ident(skip(rest)) do
      {:ok,
       %{
         kind: :endpoint,
         name: name,
         mode: :spec,
         session: session,
         scheme: scheme,
         loc: loc
       }, rest}
    end
  end

  # read stay pong : ping-home at home := get Nat (put 1 done)
  # read cross pong : ping-home at away := get Nat (put 1 done)
  # The process conforms to the session. The mark is the move.
  defp parse_read(s) do
    loc = here(s)

    with {:ok, rest} <- kw(s, "read"),
         {:ok, mark, rest} <- parse_mark(skip(rest)),
         {:ok, name, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":"),
         {:ok, endpoint, rest} <- ident(skip(rest)),
         {:ok, rest} <- kw(skip(rest), "at"),
         {:ok, place, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":="),
         {:ok, proc, steps, rest} <- with_steps(skip(rest)) do
      {:ok,
       %{
         kind: :read,
         name: name,
         mode: :evidence,
         mark: mark,
         endpoint: endpoint,
         place: place,
         proc: proc,
         steps: steps,
         loc: loc
       }, rest}
    end
  end

  # A place or scheme entry is `name := …`. A constructor `place : Box`
  # is not one. A move entry starts `move stay` or `move cross`.
  defp assign_entry?(s, word) do
    if word_kw?(s, word) do
      rest = s |> after_kw(word) |> skip()

      case ident(rest) do
        {:ok, _, rest} -> has_prefix?(skip(rest), ":=")
        _ -> false
      end
    else
      false
    end
  end

  defp place_entry?(s), do: assign_entry?(s, "place")

  defp scheme_entry?(s), do: assign_entry?(s, "scheme")

  defp move_entry?(s) do
    if word_kw?(s, "move") do
      rest = s |> after_kw("move") |> skip()
      word_kw?(rest, "stay") or word_kw?(rest, "cross")
    else
      false
    end
  end

  defp endpoint_entry?(s), do: assign_entry?(s, "endpoint")

  defp read_entry?(s) do
    if word_kw?(s, "read") do
      rest = s |> after_kw("read") |> skip()
      word_kw?(rest, "stay") or word_kw?(rest, "cross")
    else
      false
    end
  end

  defp meet_start?(s), do: meet_entry?(s)

  # `temporal name :` is an entry. `def temporal` and `temporal : Box` are not.
  defp temporal_start?(s), do: temporal_entry?(s)

  # `family name :` is an entry. `def family` and `family : Box` are not.
  defp family_start?(s), do: family_entry?(s)

  # `contract name :` is an entry. `def contract` and `contract : Box` are not.
  defp contract_start?(s), do: contract_entry?(s)

  # meet wire : pong with peer
  # meet wire : server with task may fail buffer 1
  # `meet` and `with` are keywords only in this form. `may fail` is a
  # mark on the party it follows, and only here. `buffer` is a keyword
  # only here, and only with a numeral, and it stays last. Absent, the
  # meeting is the rendezvous.
  defp parse_meet(s) do
    loc = here(s)

    with {:ok, rest} <- kw(s, "meet"),
         {:ok, name, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":"),
         {:ok, left, rest} <- ident(skip(rest)),
         {:ok, left_fail, rest} <- parse_party_fail(skip(rest)),
         {:ok, rest} <- kw(skip(rest), "with"),
         {:ok, right, rest} <- ident(skip(rest)),
         {:ok, right_fail, rest} <- parse_party_fail(skip(rest)),
         {:ok, buffer, rest} <- parse_buffer(skip(rest)) do
      {:ok,
       %{
         kind: :meet,
         name: name,
         mode: :evidence,
         left: left,
         right: right,
         buffer: buffer,
         may_fail: %{left: left_fail, right: right_fail},
         loc: loc
       }, rest}
    end
  end

  # `may` followed by `fail` marks that party. `may` alone is refused:
  # the two words are the mark, and they are not a party name here.
  defp parse_party_fail(s) do
    s = skip(s)

    if word_kw?(s, "may") do
      rest = s |> after_kw("may") |> skip()

      cond do
        word_kw?(rest, "fail") ->
          {:ok, true, after_kw(rest, "fail")}

        word_kw?(rest, "redeliver") ->
          {:error, err(s, redeliver_only())}

        word_kw?(rest, "revert") ->
          {:error, err(s, revert_only())}

        true ->
          {:error, err(s, may_fail_only())}
      end
    else
      {:ok, false, s}
    end
  end

  defp may_fail_mark?(s) do
    s = skip(s)
    word_kw?(s, "may") and word_kw?(skip(after_kw(s, "may")), "fail")
  end

  defp may_fail_only, do: "may fail is only a mark on a party of a meet"

  defp may_redeliver_mark?(s) do
    s = skip(s)
    word_kw?(s, "may") and word_kw?(skip(after_kw(s, "may")), "redeliver")
  end

  defp may_revert_mark?(s) do
    s = skip(s)
    word_kw?(s, "may") and word_kw?(skip(after_kw(s, "may")), "revert")
  end

  defp redeliver_only, do: "may redeliver is only a mark on a family"

  defp revert_only, do: "may revert is only a mark on a family"

  defp family_marks_only, do: "may redeliver and may revert are the marks on a family"

  defp refuse_stray_may_fail(s) do
    cond do
      may_revert_mark?(s) ->
        {:error, err(skip(s), revert_only())}

      may_redeliver_mark?(s) ->
        {:error, err(skip(s), redeliver_only())}

      may_fail_mark?(s) ->
        {:error, err(skip(s), may_fail_only())}

      true ->
        {:ok, s}
    end
  end

  defp parse_buffer(s) do
    if word_kw?(s, "buffer") do
      rest = s |> after_kw("buffer") |> skip()

      if number?(rest) do
        {digits, rest} = take_digits(rest, "")
        {:ok, String.to_integer(digits), rest}
      else
        {:error, err(rest, "buffer bound is a nat")}
      end
    else
      {:ok, nil, s}
    end
  end

  # temporal echo-answered : echo-wire := (inbox echo-b head 0) leads_to (inbox echo-a head 0)
  # `temporal` is a keyword only as `temporal name :`. Inside the entry,
  # `always`, `eventually`, `leads_to`, and the proposition words are
  # keywords. `always (P implies eventually Q)` is `P leads_to Q`.
  defp parse_temporal(s) do
    loc = here(s)

    with {:ok, rest} <- kw(s, "temporal"),
         {:ok, name, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":"),
         {:ok, meeting, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":="),
         {:ok, formula, rest} <- parse_formula(skip(rest)),
         {:ok, relies, rest} <- parse_relies(skip(rest)) do
      {:ok,
       %{
         kind: :temporal,
         name: name,
         mode: :evidence,
         meeting: meeting,
         formula: formula,
         relies: relies,
         loc: loc
       }, rest}
    end
  end

  # family slots : slot per key of Event
  #   init never held
  #   signal held while earlier unresolved
  # `family` is a keyword only as `family name :`. A constructor
  # `family : Box` is not one, and neither is `def family`.
  # `family rollout : plan per key` has no kind: `plan` is a
  # choreography, and the key is nil. The checker decides which.
  defp parse_family(s) do
    loc = here(s)

    with {:ok, rest} <- kw(s, "family"),
         {:ok, name, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":"),
         {:ok, meeting, rest} <- ident(skip(rest)),
         {:ok, rest} <- kw(skip(rest), "per"),
         {:ok, rest} <- kw(skip(rest), "key"),
         {:ok, key, rest} <- parse_family_kind(skip(rest)),
         {:ok, marks, rest} <- parse_family_marks(skip(rest)),
         {:ok, rules, rest} <- parse_family_rules(skip(rest)) do
      {:ok,
       %{
         kind: :family,
         name: name,
         mode: :spec,
         meeting: meeting,
         key: key,
         redeliver: marks.redeliver,
         revert: marks.revert,
         rules: rules,
         loc: loc
       }, rest}
    end
  end

  defp parse_family_kind(s) do
    if word_kw?(s, "of") do
      with {:ok, rest} <- kw(s, "of"),
           {:ok, key, rest} <- ident(skip(rest)) do
        {:ok, key, rest}
      end
    else
      {:ok, nil, s}
    end
  end

  # `may redeliver` and `may revert` sit after the kind and before the
  # rules, in either order, each at most once. On a family with no kind
  # they sit after `per key`. `may fail` stays the meeting mark. Any
  # other `may` here is still a family mark.
  defp parse_family_marks(s), do: parse_family_marks(skip(s), false, false)

  defp parse_family_marks(s, redeliver, revert) do
    s = skip(s)

    if word_kw?(s, "may") do
      rest = s |> after_kw("may") |> skip()

      cond do
        word_kw?(rest, "redeliver") ->
          if redeliver do
            {:error, err(s, "duplicate family mark may redeliver")}
          else
            case mark_tail(after_kw(rest, "redeliver"), "redeliver") do
              {:ok, rest} -> parse_family_marks(rest, true, revert)
              {:error, _} = err -> err
            end
          end

        word_kw?(rest, "revert") ->
          if revert do
            {:error, err(s, "duplicate family mark may revert")}
          else
            case mark_tail(after_kw(rest, "revert"), "revert") do
              {:ok, rest} -> parse_family_marks(rest, redeliver, true)
              {:error, _} = err -> err
            end
          end

        word_kw?(rest, "fail") ->
          {:error, err(s, may_fail_only())}

        true ->
          {:error, err(s, family_marks_only())}
      end
    else
      {:ok, %{redeliver: redeliver, revert: revert}, s}
    end
  end

  defp mark_tail(rest, word) do
    skipped = skip(rest)

    if word_kw?(skipped, "skip") do
      {:error, err(skipped, "skip is a mark on a contract entry, not on may #{word}")}
    else
      {:ok, rest}
    end
  end

  # contract slots : idempotent init
  # contract slots : idempotent init skip
  # `contract` is a keyword only as `contract name :`. The entry is one
  # name from a closed list. `skip` is a keyword only after that entry.
  defp parse_contract(s) do
    loc = here(s)

    with {:ok, rest} <- kw(s, "contract"),
         {:ok, family, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":"),
         {:ok, entry, rest} <- parse_closed_entry(skip(rest)),
         {:ok, skip?, rest} <- parse_contract_skip(skip(rest)) do
      {:ok, %{kind: :contract, family: family, entry: entry, skip: skip?, loc: loc}, rest}
    end
  end

  defp parse_contract_skip(s) do
    if word_kw?(s, "skip") do
      {:ok, true, after_kw(s, "skip")}
    else
      {:ok, false, s}
    end
  end

  # relies idempotent init
  # Only after a formula. `skip` stays on the contract entry.
  defp parse_relies(s) do
    s = skip(s)

    if word_kw?(s, "relies") do
      rest = s |> after_kw("relies") |> skip()

      cond do
        may_revert_mark?(rest) ->
          {:error, err(rest, "may revert is a mark, not a contract a formula relies on")}

        may_redeliver_mark?(rest) ->
          {:error, err(rest, "may redeliver is a mark, not a contract a formula relies on")}

        true ->
          with {:ok, entry, rest} <- parse_closed_entry(rest) do
            rest = skip(rest)

            if word_kw?(rest, "skip") do
              {:error, err(rest, "skip is a mark on a contract entry")}
            else
              {:ok, entry, rest}
            end
          end
      end
    else
      {:ok, nil, s}
    end
  end

  # The closed list. `idempotent init`, `in order`, and `dense` return.
  # `dedupe` is refused here, so a later version can accept the same word.
  defp parse_closed_entry(s) do
    s = skip(s)

    cond do
      may_revert_mark?(s) ->
        {:error, err(s, "may revert is a mark on a family, not a contract entry")}

      may_redeliver_mark?(s) ->
        {:error, err(s, "may redeliver is a mark on a family, not a contract entry")}

      may_fail_mark?(s) ->
        {:error, err(s, may_fail_only())}

      word_kw?(s, "idempotent") ->
        rest = s |> after_kw("idempotent") |> skip()

        case ident(rest) do
          {:ok, "init", rest} -> {:ok, :idempotent_init, rest}
          _ -> {:error, err(rest, "expected init")}
        end

      word_kw?(s, "in") ->
        rest = s |> after_kw("in") |> skip()

        case ident(rest) do
          {:ok, "order", rest} -> {:ok, :in_order, rest}
          _ -> {:error, err(s, "unknown contract entry in")}
        end

      word_kw?(s, "dense") ->
        {:ok, :dense, after_kw(s, "dense")}

      word_kw?(s, "dedupe") ->
        {:error, err(s, "dedupe is not in this version")}

      true ->
        case ident(s) do
          {:ok, word, _} -> {:error, err(s, "unknown contract entry #{word}")}
          _ -> {:error, err(s, "expected a contract entry")}
        end
    end
  end

  defp parse_family_rules(s) do
    s = skip(s)

    if s == "" or family_rule_stop?(s) do
      {:ok, [], s}
    else
      with {:ok, rule, rest} <- parse_family_rule(s),
           {:ok, rules, rest} <- parse_family_rules(rest) do
        {:ok, [rule | rules], rest}
      end
    end
  end

  # The next book entry ends the rule list. The same boundary ends a
  # constructor list and a choreography.
  defp family_rule_stop?(s), do: choreo_boundary?(s)

  defp parse_family_rule(s) do
    s = skip(s)

    cond do
      may_revert_mark?(s) ->
        {:error, err(s, revert_only())}

      may_redeliver_mark?(s) ->
        {:error, err(s, redeliver_only())}

      may_fail_mark?(s) ->
        {:error, err(s, may_fail_only())}

      true ->
        parse_family_rule_ctor(s)
    end
  end

  # `loc` is the constructor token. The explorer opens the rule from it.
  # A named kind keeps its own token in `at`.
  defp parse_family_rule_ctor(s) do
    case ident(s) do
      {:ok, ctor, rest} ->
        loc = here(s)
        rest = skip(rest)

        cond do
          word_kw?(rest, "once") ->
            parse_once_rule(ctor, loc, rest)

          word_kw?(rest, "never") ->
            rest = rest |> after_kw("never") |> skip()

            cond do
              word_kw?(rest, "held") ->
                attach_one_way(%{ctor: ctor, hold: :never, loc: loc}, after_kw(rest, "held"))

              word_kw?(rest, "reverted") ->
                {:error, err(rest, "never reverted follows a hold rule")}

              true ->
                {:error, err(rest, hold_rule())}
            end

          word_kw?(rest, "held") ->
            case hold_body(skip(after_kw(rest, "held"))) do
              {:ok, fields, rest} ->
                attach_one_way(Map.merge(%{ctor: ctor, loc: loc}, fields), rest)

              {:error, _} = err ->
                err
            end

          true ->
            {:error, err(rest, hold_rule())}
        end

      {:error, _} = err ->
        err
    end
  end

  # `<name> once, held until <kind> resolved for every key`. The comma
  # is required. The name is not a constructor of the kind. `doc "…"`
  # sits between `once` and that comma. The string is erased.
  #
  # `<name> once` with no hold is one step for the family, open from the
  # start. Its `until` is `nil` and `at` is empty. It may end
  # `, never reverted`. `held` with no comma is the held form missing it.
  defp parse_once_rule(ctor, loc, s) do
    rest = skip(after_kw(s, "once"))

    with {:ok, doc, rest} <- parse_once_doc(rest) do
      cond do
        one_way_trailer?(rest) ->
          rule = %{ctor: ctor, hold: {:once, %{until: nil}}, at: [], loc: loc}
          close_one_way(put_surface_doc(rule, doc), trailer_at(rest))

        word_kw?(skip(rest), "held") ->
          {:error, err(skip(rest), hold_rule())}

        not comma?(rest) ->
          rule = %{ctor: ctor, hold: {:once, %{until: nil}}, at: [], loc: loc}
          {:ok, put_surface_doc(rule, doc), rest}

        true ->
          parse_held_once(ctor, loc, doc, rest)
      end
    end
  end

  defp parse_held_once(ctor, loc, doc, rest) do
    rest = rest |> after_kw(",") |> skip()

    with :ok <- expect_kw(rest, "held"),
         rest = rest |> after_kw("held") |> skip(),
         :ok <- expect_kw(rest, "until"),
         kind_at = rest |> after_kw("until") |> skip(),
         {:ok, kind, rest} <- ident(kind_at) do
      kind_loc = here(kind_at)
      rest = skip(rest)

      with :ok <- expect_kw(rest, "resolved"),
           rest = rest |> after_kw("resolved") |> skip(),
           :ok <- expect_kw(rest, "for"),
           rest = rest |> after_kw("for") |> skip(),
           :ok <- expect_kw(rest, "every"),
           rest = rest |> after_kw("every") |> skip(),
           :ok <- expect_kw(rest, "key") do
        rest = after_kw(rest, "key")

        if one_way_trailer?(rest) do
          {:error,
           err(trailer_at(rest), "never reverted marks a constructor or a once step with no hold")}
        else
          rule = %{
            ctor: ctor,
            hold: {:once, %{until: kind}},
            at: [{:until, kind, kind_loc}],
            loc: loc
          }

          {:ok, put_surface_doc(rule, doc), rest}
        end
      end
    end
  end

  # `once doc "` is the doc. `once doc` with no string is refused here.
  # `once,` has no doc. A second `doc "` is refused at that word.
  defp parse_once_doc(s) do
    s = skip(s)

    cond do
      doc_lit?(s) ->
        with {:ok, text, rest} <- take_doc(s) do
          rest = skip(rest)

          cond do
            doc_lit?(rest) ->
              {:error, err(rest, "a once step has one doc")}

            word_kw?(rest, "doc") ->
              {:error, err(rest, "expected a string")}

            true ->
              {:ok, text, rest}
          end
        end

      word_kw?(s, "doc") ->
        {:error, err(s, "expected a string")}

      true ->
        {:ok, nil, s}
    end
  end

  defp expect_kw(s, word) do
    if word_kw?(s, word), do: :ok, else: {:error, err(s, hold_rule())}
  end

  # `while earlier` and `while any` stay the old complete rules. A comma
  # after either is not a named-kind list. A kind named `earlier` or
  # `any` cannot be a `while` target, because that spelling is the old
  # rule. An `until` rule may name those constructors.
  defp hold_body(s) do
    s = skip(s)

    cond do
      word_kw?(s, "while") ->
        rest = s |> after_kw("while") |> skip()

        cond do
          word_kw?(rest, "earlier") -> span_simple(rest, :earlier)
          word_kw?(rest, "any") -> span_simple(rest, :any)
          true -> named_span(rest, :while, [])
        end

      word_kw?(s, "until") ->
        named_span(skip(after_kw(s, "until")), :until, [])

      true ->
        {:error, err(s, hold_rule())}
    end
  end

  defp span_simple(s, hold) do
    word = if hold == :earlier, do: "earlier", else: "any"
    rest = s |> after_kw(word) |> skip()

    if word_kw?(rest, "unresolved") do
      rest = rest |> after_kw("unresolved") |> skip()

      # A comma continues only as the one-way trailer. `attach_one_way`
      # reads it. Any other comma is still not a named-kind list.
      if comma?(rest) and not one_way_trailer?(rest) do
        {:error, err(rest, hold_rule())}
      else
        {:ok, %{hold: hold}, rest}
      end
    else
      {:error, err(rest, "expected unresolved")}
    end
  end

  # `at` keeps every mention, in source order, so an unknown kind points
  # at its token. The runtime hold stores each name once, while then until.
  defp named_span(s, mode, acc) do
    s = skip(s)

    cond do
      mode == :while and (word_kw?(s, "earlier") or word_kw?(s, "any")) ->
        {:error, err(s, hold_rule())}

      true ->
        case ident(s) do
          {:ok, name, rest} ->
            loc = here(s)
            rest = skip(rest)
            word = if mode == :while, do: "unresolved", else: "resolved"

            if word_kw?(rest, word) do
              rest = rest |> after_kw(word) |> skip()
              acc = acc ++ [{mode, name, loc}]

              if comma?(rest) do
                more_spans(skip(after_kw(rest, ",")), mode, acc)
              else
                {:ok, finish_named(acc), rest}
              end
            else
              {:error, err(rest, "expected #{word}")}
            end

          {:error, _} = err ->
            err
        end
    end
  end

  # A repeated `held while` or `held until` switches mode. Any other word,
  # including a constructor named `until`, stays in the current mode.
  defp more_spans(s, mode, acc) do
    s = skip(s)

    cond do
      never_reverted?(s) ->
        close_one_way(finish_named(acc), s)

      word_kw?(s, "held") ->
        rest = s |> after_kw("held") |> skip()

        cond do
          word_kw?(rest, "while") ->
            rest = rest |> after_kw("while") |> skip()

            if word_kw?(rest, "earlier") or word_kw?(rest, "any") do
              {:error, err(rest, hold_rule())}
            else
              named_span(rest, :while, acc)
            end

          word_kw?(rest, "until") ->
            named_span(skip(after_kw(rest, "until")), :until, acc)

          true ->
            {:error, err(rest, hold_rule())}
        end

      true ->
        named_span(s, mode, acc)
    end
  end

  # `, never reverted` is a mark on the constructor, after the hold.
  # `never` is already reserved in a rule, so this is not a kind named
  # `never`. The mark ends the rule.
  defp attach_one_way(rule, s) do
    if one_way_trailer?(s) do
      close_one_way(rule, trailer_at(s))
    else
      {:ok, rule, s}
    end
  end

  defp close_one_way(rule, s) do
    rest = s |> after_never_reverted() |> skip()

    cond do
      one_way_trailer?(rest) ->
        {:error, err(trailer_at(rest), "duplicate rule mark never reverted")}

      comma?(rest) ->
        {:error, err(skip(rest), "never reverted ends the rule")}

      true ->
        {:ok, Map.merge(rule, %{one_way: true, one_way_loc: here(s)}), rest}
    end
  end

  defp one_way_trailer?(s) do
    s = skip(s)
    comma?(s) and never_reverted?(skip(after_kw(s, ",")))
  end

  defp trailer_at(s), do: skip(s) |> after_kw(",") |> skip()

  defp never_reverted?(s) do
    s = skip(s)
    word_kw?(s, "never") and word_kw?(skip(after_kw(s, "never")), "reverted")
  end

  defp after_never_reverted(s) do
    s |> skip() |> after_kw("never") |> skip() |> after_kw("reverted")
  end

  defp finish_named(acc) do
    %{
      hold: {:named, %{while: uniq_mode(acc, :while), until: uniq_mode(acc, :until)}},
      at: acc
    }
  end

  defp uniq_mode(acc, mode) do
    acc
    |> Enum.filter(&match?({^mode, _, _}, &1))
    |> Enum.map(&elem(&1, 1))
    |> Enum.uniq()
  end

  defp comma?(s), do: has_prefix?(skip(s), ",")

  defp hold_rule do
    "expected never held, held while earlier unresolved, held while any unresolved, held while <kind> unresolved, held until <kind> resolved, <name> once, or <name> once, held until <kind> resolved for every key"
  end

  defp parse_formula(s) do
    s = skip(s)

    cond do
      word_kw?(s, "forall") ->
        parse_forall(s)

      word_kw?(s, "always") ->
        parse_t_always(s)

      word_kw?(s, "eventually") ->
        with {:ok, rest} <- kw(s, "eventually"),
             {:ok, p, rest} <- parse_prop(skip(rest)) do
          {:ok, {:eventually, p}, rest}
        end

      nested_temporal?(s) ->
        {:error, err(s, "nested temporal operator")}

      true ->
        with {:ok, p, rest} <- parse_prop(s) do
          rest = skip(rest)

          if word_kw?(rest, "leads_to") do
            with {:ok, rest} <- kw(rest, "leads_to"),
                 {:ok, q, rest} <- parse_prop(skip(rest)) do
              {:ok, {:leads_to, p, q}, rest}
            end
          else
            {:error, err(rest, "expected leads_to")}
          end
        end
    end
  end

  defp parse_forall(s) do
    with {:ok, rest} <- kw(s, "forall"),
         {:ok, rest} <- tok(skip(rest), "("),
         {:ok, name, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":"),
         {:ok, ty, rest} <- parse_pay(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ")"),
         {:ok, rest} <- tok(skip(rest), "."),
         {:ok, formula, rest} <- parse_formula(skip(rest)) do
      {:ok, {:forall, name, ty, formula}, rest}
    end
  end

  defp parse_t_always(s) do
    with {:ok, rest} <- kw(s, "always") do
      rest = skip(rest)

      if has_prefix?(rest, "(") do
        case parse_t_always_paren(rest) do
          {:sugar, p, q, rest} -> {:ok, {:leads_to, p, q}, rest}
          {:prop, p, rest} -> {:ok, {:always, p}, rest}
          {:error, _} = err -> err
        end
      else
        with {:ok, p, rest} <- parse_prop(rest) do
          {:ok, {:always, p}, rest}
        end
      end
    end
  end

  # `always (P implies eventually Q)` stops the left proposition before
  # `implies eventually`. Any other `eventually` inside a proposition is
  # a nested operator.
  defp parse_t_always_paren(s) do
    with {:ok, rest} <- tok(s, "(") do
      case parse_imp(skip(rest), true) do
        {:stop, p, at} ->
          with {:ok, rest} <- kw(at, "implies"),
               {:ok, rest} <- kw(skip(rest), "eventually"),
               {:ok, q, rest} <- parse_prop(skip(rest)),
               {:ok, rest} <- tok(skip(rest), ")") do
            {:sugar, p, q, rest}
          end

        {:ok, p, rest} ->
          with {:ok, rest} <- tok(skip(rest), ")") do
            {:prop, p, rest}
          end

        {:error, _} = err ->
          err
      end
    end
  end

  defp parse_prop(s), do: parse_imp(s, false)

  defp parse_imp(s, stop?) do
    case parse_or(s) do
      {:ok, left, rest} ->
        rest = skip(rest)

        if word_kw?(rest, "implies") do
          after_imp = rest |> after_kw("implies") |> skip()

          cond do
            stop? and word_kw?(after_imp, "eventually") ->
              {:stop, left, rest}

            # `always` is a proposition atom, so `P implies always Q` is
            # `P implies (always Q)`. `eventually`, `leads_to`, and
            # `forall` stay nested operators. The stop above still turns
            # `always (P implies eventually Q)` into `leads_to`.
            nested_temporal?(after_imp) and not word_kw?(after_imp, "always") ->
              {:error, err(after_imp, "nested temporal operator")}

            true ->
              case parse_imp(after_imp, stop?) do
                {:ok, right, rest} -> {:ok, {:imp, left, right}, rest}
                {:stop, right, at} -> {:stop, {:imp, left, right}, at}
                {:error, _} = err -> err
              end
          end
        else
          {:ok, left, rest}
        end

      {:error, _} = err ->
        err
    end
  end

  defp parse_or(s) do
    with {:ok, left, rest} <- parse_and(s) do
      parse_or_rest(left, rest)
    end
  end

  defp parse_or_rest(left, s) do
    s = skip(s)

    if word_kw?(s, "or") do
      with {:ok, rest} <- kw(s, "or"),
           {:ok, right, rest} <- parse_and(skip(rest)) do
        parse_or_rest({:or, left, right}, rest)
      end
    else
      {:ok, left, s}
    end
  end

  defp parse_and(s) do
    with {:ok, left, rest} <- parse_not_prop(s) do
      parse_and_rest(left, rest)
    end
  end

  defp parse_and_rest(left, s) do
    s = skip(s)

    if word_kw?(s, "and") do
      with {:ok, rest} <- kw(s, "and"),
           {:ok, right, rest} <- parse_not_prop(skip(rest)) do
        parse_and_rest({:and, left, right}, rest)
      end
    else
      {:ok, left, s}
    end
  end

  defp parse_not_prop(s) do
    s = skip(s)

    if word_kw?(s, "not") do
      with {:ok, rest} <- kw(s, "not"),
           {:ok, p, rest} <- parse_not_prop(skip(rest)) do
        {:ok, {:not, p}, rest}
      end
    else
      parse_atom_prop(s)
    end
  end

  defp parse_atom_prop(s) do
    s = skip(s)

    cond do
      word_kw?(s, "true") ->
        {:ok, true, after_kw(s, "true")}

      word_kw?(s, "false") ->
        {:ok, false, after_kw(s, "false")}

      word_kw?(s, "inbox") ->
        parse_inbox(s)

      # A family formula may nest `always` inside a proposition.
      # `eventually`, `leads_to`, and `forall` stay nested operators.
      # A meeting formula still refuses the nested `always` when it is
      # checked. The top-level `always` is the formula, not this atom.
      word_kw?(s, "always") ->
        parse_nested_always(s)

      nested_temporal?(s) ->
        {:error, err(s, "nested temporal operator")}

      has_prefix?(s, "(") ->
        parse_paren(s, &parse_prop/1)

      # `some_resolved k front` is one resolved instance, not every one.
      word_kw?(s, "some_resolved") ->
        parse_family_atom(s)

      # `earlier_resolved k command` is the instances before the one opening.
      word_kw?(s, "earlier_resolved") ->
        parse_family_atom(s)

      # `opened done` stays a role atom. `opened k signal` is an instance.
      # `opened publish` is the family-level step.
      word_kw?(s, "opened") or word_kw?(s, "held") or word_kw?(s, "resolved") ->
        if role_verb?(skip(after_atom_word(s))) do
          parse_role_atom(s)
        else
          parse_family_atom(s)
        end

      # `member k` is a key of the closed set. It is not `arrived`.
      word_kw?(s, "member") ->
        parse_member(s)

      # `done k (a -> b : label)` is an interaction of a choreography
      # family. `done done` stays the role atom.
      word_kw?(s, "done") and done_interaction?(s) ->
        parse_done_atom(s)

      ident_start?(s) ->
        parse_role_atom(s)

      true ->
        {:error, err(s, "expected a state proposition")}
    end
  end

  # Same tightness as `not`: an atom, `not`, or a parenthesised
  # proposition. `always P and Q` is `(always P) and Q`, and
  # `always P implies Q` is `(always P) implies Q`.
  # `always (P and Q)` is the wide form. The formula `always` above
  # still takes a whole proposition.
  defp parse_nested_always(s) do
    with {:ok, rest} <- kw(s, "always"),
         {:ok, p, rest} <- parse_not_prop(skip(rest)) do
      {:ok, {:always, p}, rest}
    end
  end

  defp nested_temporal?(s) do
    word_kw?(s, "always") or word_kw?(s, "eventually") or word_kw?(s, "leads_to") or
      word_kw?(s, "forall")
  end

  defp parse_inbox(s) do
    with {:ok, rest} <- kw(s, "inbox"),
         {:ok, role, rest} <- ident(skip(rest)) do
      rest = skip(rest)

      cond do
        word_kw?(rest, "is") ->
          rest = rest |> after_kw("is") |> skip()

          cond do
            word_kw?(rest, "empty") -> {:ok, {:empty, role}, after_kw(rest, "empty")}
            word_kw?(rest, "full") -> {:ok, {:full, role}, after_kw(rest, "full")}
            true -> {:error, err(rest, "expected empty or full")}
          end

        word_kw?(rest, "head") ->
          with {:ok, val, rest} <- parse_tval(skip(after_kw(rest, "head"))) do
            {:ok, {:head, role, val}, rest}
          end

        true ->
          {:error, err(rest, "expected is or head")}
      end
    end
  end

  defp done_interaction?(s) do
    case ident(skip(after_kw(s, "done"))) do
      {:ok, _key, rest} -> has_prefix?(skip(rest), "(")
      _ -> false
    end
  end

  # The interaction is written as the choreography writes it, in
  # parentheses: `(a -> b : label)`, with the payload when it is not
  # Unit, or `(p chooses label)`.
  defp parse_done_atom(s) do
    with {:ok, key, rest} <- ident(skip(after_kw(s, "done"))),
         {:ok, rest} <- tok(skip(rest), "("),
         {:ok, move, rest} <- parse_done_move(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ")") do
      {:ok, {:did, key, move}, rest}
    end
  end

  defp parse_done_move(s) do
    if interaction_start?(s) do
      case parse_gmove(s) do
        {:ok, {:global, :msg, {a, b, label, ty}, _loc}, rest} ->
          {:ok, {:msg, a, b, label, ty}, rest}

        {:ok, {:global, :pick, {p, label}, _loc}, rest} ->
          {:ok, {:pick, p, label}, rest}

        {:error, _} = err ->
          err
      end
    else
      {:error, err(s, "expected an interaction a -> b : label or p chooses label")}
    end
  end

  defp after_atom_word(s) do
    cond do
      word_kw?(s, "opened") -> after_kw(s, "opened")
      word_kw?(s, "held") -> after_kw(s, "held")
      word_kw?(s, "resolved") -> after_kw(s, "resolved")
    end
  end

  defp role_verb?(s) do
    word_kw?(s, "done") or word_kw?(s, "stopped") or word_kw?(s, "dead") or word_kw?(s, "at") or
      word_kw?(s, "has")
  end

  # Two names: the key, then the constructor. `opened` and `resolved`
  # with one name are the family-level step. `held`, `some_resolved`,
  # and `earlier_resolved` still need both. A role atom (`opened done`)
  # never reaches this clause.
  defp parse_family_atom(s) do
    word =
      cond do
        word_kw?(s, "some_resolved") -> "some_resolved"
        word_kw?(s, "earlier_resolved") -> "earlier_resolved"
        word_kw?(s, "opened") -> "opened"
        word_kw?(s, "held") -> "held"
        word_kw?(s, "resolved") -> "resolved"
      end

    rest = s |> after_kw(word) |> skip()

    case ident(rest) do
      {:ok, key, rest} ->
        rest = skip(rest)

        case ident(rest) do
          {:ok, kind, rest} ->
            {:ok, {family_atom(word), key, kind}, rest}

          _ ->
            if word in ["opened", "resolved"] do
              {:ok, {keyless_atom(word), key}, rest}
            else
              {:error, err(rest, "expected a key and a kind")}
            end
        end

      _ ->
        {:error, err(rest, "expected a key and a kind")}
    end
  end

  defp parse_member(s) do
    rest = s |> after_kw("member") |> skip()

    case ident(rest) do
      {:ok, key, rest} -> {:ok, {:member, key}, rest}
      _ -> {:error, err(rest, "expected a key")}
    end
  end

  defp family_atom("some_resolved"), do: :some_resolved
  defp family_atom("earlier_resolved"), do: :earlier_resolved
  defp family_atom("opened"), do: :opened
  defp family_atom("held"), do: :held
  defp family_atom("resolved"), do: :resolved

  defp keyless_atom("opened"), do: :opened_once
  defp keyless_atom("resolved"), do: :resolved_once

  defp parse_role_atom(s) do
    with {:ok, role, rest} <- ident(s) do
      rest = skip(rest)

      cond do
        word_kw?(rest, "done") ->
          {:ok, {:done, role}, after_kw(rest, "done")}

        word_kw?(rest, "stopped") ->
          {:ok, {:stopped, role}, after_kw(rest, "stopped")}

        word_kw?(rest, "dead") ->
          {:ok, {:dead, role}, after_kw(rest, "dead")}

        word_kw?(rest, "at") ->
          parse_at(role, after_kw(rest, "at"))

        word_kw?(rest, "has") ->
          parse_has(role, after_kw(rest, "has"))

        true ->
          {:error, err(rest, "expected done, stopped, dead, at, or has")}
      end
    end
  end

  defp parse_at(role, s) do
    with {:ok, n, rest} <- parse_ordinal(skip(s)),
         {:ok, verb, rest} <- parse_verb(skip(rest)) do
      {:ok, {:at, role, n, verb}, rest}
    end
  end

  defp parse_ordinal(s) do
    s = skip(s)

    cond do
      word_kw?(s, "first") ->
        {:ok, 1, after_kw(s, "first")}

      word_kw?(s, "second") ->
        {:ok, 2, after_kw(s, "second")}

      word_kw?(s, "third") ->
        {:ok, 3, after_kw(s, "third")}

      number?(s) ->
        {digits, rest} = take_digits(s, "")
        n = String.to_integer(digits)
        suf = ordinal_suffix(n)

        if word_kw?(rest, suf) do
          {:ok, n, after_kw(rest, suf)}
        else
          {:error, err(s, "expected an ordinal")}
        end

      true ->
        {:error, err(s, "expected an ordinal")}
    end
  end

  defp ordinal_suffix(n) when rem(n, 100) in 11..13, do: "th"

  defp ordinal_suffix(n) do
    case rem(n, 10) do
      1 -> "st"
      2 -> "nd"
      3 -> "rd"
      _ -> "th"
    end
  end

  defp parse_verb(s) do
    s = skip(s)

    cond do
      word_kw?(s, "put") -> {:ok, :put, after_kw(s, "put")}
      word_kw?(s, "get") -> {:ok, :get, after_kw(s, "get")}
      word_kw?(s, "pick0") -> {:ok, :pick0, after_kw(s, "pick0")}
      word_kw?(s, "pick1") -> {:ok, :pick1, after_kw(s, "pick1")}
      word_kw?(s, "cover") -> {:ok, :cover, after_kw(s, "cover")}
      true -> {:error, err(s, "expected put, get, pick0, pick1, or cover")}
    end
  end

  defp parse_has(role, s) do
    with {:ok, name, rest} <- ident(skip(s)) do
      rest = skip(rest)

      cond do
        Enum.any?(Words.le_words(), &has_prefix?(rest, &1)) or has_prefix?(rest, "<") ->
          parse_has_cmp(role, name, rest)

        word_kw?(rest, "is") ->
          with {:ok, ctor, rest} <- ident(skip(after_kw(rest, "is"))) do
            {:ok, {:is, role, name, ctor}, rest}
          end

        has_prefix?(rest, "=") ->
          parse_has_eq(role, name, after_kw(rest, "="))

        true ->
          {:ok, {:bound, role, name}, rest}
      end
    end
  end

  defp parse_has_cmp(role, name, s) do
    s = skip(s)

    {tag, rest} =
      case Enum.find(Words.le_words(), &has_prefix?(s, &1)) do
        nil -> {:lt, after_kw(s, "<")}
        word -> {:le, after_kw(s, word)}
      end

    with {:ok, n, rest} <- parse_numeral(rest) do
      {:ok, {tag, role, name, n}, rest}
    end
  end

  defp parse_has_eq(role, name, s) do
    case try_eq2(skip(s)) do
      {:ok, role2, name2, rest} ->
        {:ok, {:eq2, role, name, role2, name2}, rest}

      :no ->
        with {:ok, val, rest} <- parse_tval(s) do
          {:ok, {:eq, role, name, val}, rest}
        end
    end
  end

  defp try_eq2(s) do
    case ident(s) do
      {:ok, role2, rest} ->
        rest = skip(rest)

        if word_kw?(rest, "has") do
          case ident(skip(after_kw(rest, "has"))) do
            {:ok, name2, rest} -> {:ok, role2, name2, rest}
            _ -> :no
          end
        else
          :no
        end

      _ ->
        :no
    end
  end

  defp parse_numeral(s) do
    s = skip(s)

    if number?(s) do
      {digits, rest} = take_digits(s, "")
      {:ok, String.to_integer(digits), rest}
    else
      {:error, err(s, "expected a numeral")}
    end
  end

  defp parse_tval(s) do
    s = skip(s)

    cond do
      number?(s) ->
        {digits, rest} = take_digits(s, "")
        {:ok, {:nat, String.to_integer(digits)}, rest}

      word_kw?(s, "b0") ->
        {:ok, :b0, after_kw(s, "b0")}

      word_kw?(s, "b1") ->
        {:ok, :b1, after_kw(s, "b1")}

      word_kw?(s, "pick0") ->
        {:ok, :pick0, after_kw(s, "pick0")}

      word_kw?(s, "pick1") ->
        {:ok, :pick1, after_kw(s, "pick1")}

      ident_start?(s) ->
        with {:ok, name, rest} <- ident(s) do
          {:ok, {:var, name}, rest}
        end

      true ->
        {:error, err(s, "expected a value")}
    end
  end

  # talk ping-exchange := say peer pong Nat (say pong peer Nat over)
  # The description is spec. `talk`, `over`, `say`, and `offer` are
  # keywords only in this form. A constructor `talk : Box` is not one.
  defp talk_start?(s), do: assign_entry?(s, "talk")

  # choreography two-phase-commit
  #   roles coordinator, alice, bob
  #   coordinator -> alice : prepare
  # `choreography` is a keyword only when a name follows. A constructor
  # `choreography : Box` is not one. `roles` and `chooses` are keywords
  # only inside the body. Indentation does not structure it.
  defp choreography_start?(s) do
    if word_kw?(s, "choreography") do
      rest = s |> after_kw("choreography") |> skip()
      match?({:ok, _, _}, ident(rest))
    else
      false
    end
  end

  # `repr Name := …` is a host representation. `repr` is a keyword only
  # in this form. A constructor `repr : Box` and `def repr` stay names.
  defp repr_start?(s), do: assign_entry?(s, "repr")

  defp parse_repr(s) do
    loc = here(s)

    with {:ok, rest} <- kw(s, "repr"),
         {:ok, name, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":="),
         {:ok, body, rest} <- parse_repr_body(skip(rest)) do
      {:ok, %{kind: :repr, name: name, mode: :spec, body: body, loc: loc}, rest}
    end
  end

  # A variant is `ctor => shape`. `nil => …` names the constructor `nil`.
  # Anywhere else `nil` is the host nil.
  defp parse_repr_body(s) do
    if repr_variant_start?(s) do
      parse_repr_choice(s, [])
    else
      parse_repr_shape(s)
    end
  end

  defp repr_variant_start?(s) do
    case ident(skip(s)) do
      {:ok, _, rest} -> has_prefix?(skip(rest), "=>")
      _ -> false
    end
  end

  defp parse_repr_choice(s, acc) do
    with {:ok, name, rest} <- ident(skip(s)),
         {:ok, rest} <- tok(skip(rest), "=>"),
         {:ok, shape, rest} <- parse_repr_shape(skip(rest)) do
      acc = [{name, shape} | acc]
      looked = skip(rest)

      if has_prefix?(looked, "|") and not repr_boundary?(looked) do
        with {:ok, rest} <- tok(looked, "|") do
          parse_repr_choice(skip(rest), acc)
        end
      else
        {:ok, {:choice, Enum.reverse(acc)}, rest}
      end
    end
  end

  # `else` binds looser than `list`, `optional`, `nullable`, and `map_of`.
  # `list boolean else false` is a fallback on the list. Parentheses put the
  # fallback inside: `optional (boolean else false)`.
  defp parse_repr_shape(s) do
    with {:ok, shape, rest} <- parse_repr_shape_tight(skip(s)) do
      parse_repr_else(shape, rest)
    end
  end

  defp parse_repr_else(shape, s) do
    looked = skip(s)

    if word_kw?(looked, "else") do
      rest = looked |> after_kw("else") |> skip()

      with {:ok, value, rest} <- parse_repr_fallback(rest) do
        parse_repr_else({:else, shape, value}, rest)
      end
    else
      {:ok, shape, s}
    end
  end

  defp parse_repr_fallback(s) do
    s = skip(s)

    cond do
      s == "" or repr_boundary?(s) or has_prefix?(s, "|") or has_prefix?(s, ",") or
        has_prefix?(s, "}") or has_prefix?(s, ")") ->
        {:error, err(s, "expected a fallback")}

      number?(s) ->
        {digits, rest} = take_digits(s, "")
        {:ok, {:numeral, String.to_integer(digits)}, rest}

      true ->
        with {:ok, name, rest} <- ident(s) do
          {:ok, {:ctor, name}, rest}
        end
    end
  end

  defp parse_repr_shape_tight(s) do
    s = skip(s)

    cond do
      s == "" or repr_boundary?(s) ->
        {:error, err(s, "expected a shape")}

      word_kw?(s, "boolean") ->
        {:ok, {:boolean}, after_kw(s, "boolean")}

      word_kw?(s, "string") ->
        {:ok, {:text}, after_kw(s, "string")}

      word_kw?(s, "integer") ->
        parse_repr_integer(s)

      word_kw?(s, "decimal") ->
        parse_repr_decimal(s)

      word_kw?(s, "signed") ->
        parse_repr_signed(s)

      word_kw?(s, "timestamp") ->
        parse_repr_timestamp(s)

      word_kw?(s, "nil") ->
        {:ok, {nil}, after_kw(s, "nil")}

      word_kw?(s, "interned") ->
        parse_repr_interned(s)

      word_kw?(s, "list") ->
        parse_repr_wrapped(s, "list", :list)

      word_kw?(s, "optional") ->
        parse_repr_wrapped(s, "optional", :optional)

      word_kw?(s, "nullable") ->
        parse_repr_wrapped(s, "nullable", :nullable)

      word_kw?(s, "tuple") ->
        parse_repr_tuple(s)

      word_kw?(s, "map_of") ->
        parse_repr_map_of(s)

      word_kw?(s, "map") ->
        parse_repr_map(s)

      has_prefix?(s, "(") ->
        parse_repr_paren(s)

      atom_lit?(s) ->
        with {:ok, {:atom, name}, rest} <- parse_atom_lit(s), do: {:ok, {:atom, name}, rest}

      has_prefix?(s, "\"") ->
        with {:ok, text, rest} <- parse_string(s), do: {:ok, {:string, text}, rest}

      true ->
        with {:ok, name, rest} <- ident(s), do: {:ok, {:ref, name}, rest}
    end
  end

  # `integer string` is one shape. `integer` alone stays the integer shape,
  # so `integer else 0` is unchanged. `wide` and `to N` are a bound on that
  # shape. They are not shape words, and `string` comes before the bound.
  defp parse_repr_integer(s) do
    rest = after_kw(s, "integer")
    looked = skip(rest)

    if word_kw?(looked, "string") do
      parse_repr_bound(after_kw(looked, "string"), :integer_string)
    else
      parse_repr_bound(rest, :integer)
    end
  end

  # `decimal 3` counts units of 10^-3. `decimal string 3` is the string form.
  # The scale is a numeral. `rounded` is the host-number reading, and it
  # comes after the scale and before the bound. The bound is the same one
  # an integer takes.
  defp parse_repr_decimal(s) do
    rest = after_kw(s, "decimal")
    looked = skip(rest)

    if word_kw?(looked, "string") do
      parse_repr_scale(after_kw(looked, "string"), :decimal_string)
    else
      parse_repr_scale(rest, :decimal)
    end
  end

  # `signed` takes the words an integer or a decimal would take after its
  # own keyword: `signed`, `signed string wide`, `signed decimal 2 to 10`.
  defp parse_repr_signed(s) do
    rest = after_kw(s, "signed")
    looked = skip(rest)

    cond do
      word_kw?(looked, "decimal") ->
        with {:ok, inner, tail} <- parse_repr_decimal(looked) do
          {:ok, {:signed, inner}, tail}
        end

      word_kw?(looked, "string") ->
        with {:ok, inner, tail} <- parse_repr_bound(after_kw(looked, "string"), :integer_string) do
          {:ok, {:signed, inner}, tail}
        end

      true ->
        with {:ok, inner, tail} <- parse_repr_bound(rest, :integer) do
          {:ok, {:signed, inner}, tail}
        end
    end
  end

  defp parse_repr_scale(rest, tag) do
    with {:ok, scale, tail} <- parse_numeral(rest) do
      {mode, after_mode} = take_repr_rounded(tail)

      case rounded_on_string(tag, mode, tail) do
        {:error, _} = err ->
          err

        :ok ->
          case parse_repr_bound_only(after_mode) do
            {:ok, bound, after_b} ->
              case rounded_after_bound(tag, mode, bound, after_b) do
                :ok -> {:ok, decimal_ast(tag, scale, bound || :cap, mode), after_b}
                {:error, _} = err -> err
              end

            {:error, _} = err ->
              err
          end
      end
    end
  end

  # `rounded` is a word of `decimal`, in the same place `wide` is a word of
  # the bound: after the scale. A second `rounded`, or one after the bound,
  # is an error here so the message names the word.
  defp take_repr_rounded(rest) do
    looked = skip(rest)

    if word_kw?(looked, "rounded") do
      {:rounded, after_kw(looked, "rounded")}
    else
      {:exact, rest}
    end
  end

  defp rounded_on_string(:decimal_string, :rounded, tail),
    do: {:error, err(skip(tail), "rounded is for a host number; a decimal string is exact")}

  defp rounded_on_string(_tag, _mode, _tail), do: :ok

  defp rounded_after_bound(tag, mode, bound, after_b) do
    looked = skip(after_b)

    cond do
      not word_kw?(looked, "rounded") ->
        :ok

      tag == :decimal_string ->
        {:error, err(looked, "rounded is for a host number; a decimal string is exact")}

      mode == :rounded ->
        {:error, err(looked, "rounded is written once, after the scale")}

      bound == :wide ->
        {:error, err(looked, "rounded comes before wide")}

      match?({:to, _}, bound) ->
        {:error, err(looked, "rounded comes before to")}

      true ->
        :ok
    end
  end

  defp decimal_ast(:decimal, scale, bound, :exact), do: {:decimal, scale, bound}
  defp decimal_ast(:decimal, scale, bound, :rounded), do: {:decimal_rounded, scale, bound}
  defp decimal_ast(:decimal_string, scale, bound, :exact), do: {:decimal_string, scale, bound}

  # No bound returns the unskipped rest, so `integer else 0` is unchanged.
  defp parse_repr_bound(rest, tag) do
    case parse_repr_bound_only(rest) do
      {:ok, nil, tail} -> {:ok, plain_num_shape(tag), tail}
      {:ok, bound, tail} -> {:ok, bound_num_shape(tag, bound), tail}
      {:error, _} = err -> err
    end
  end

  defp parse_repr_bound_only(rest) do
    looked = skip(rest)

    cond do
      word_kw?(looked, "wide") ->
        tail = after_kw(looked, "wide")
        looked_tail = skip(tail)

        cond do
          word_kw?(looked_tail, "to") ->
            {:error, err(looked_tail, "wide and to are not combined")}

          word_kw?(looked_tail, "string") ->
            {:error, err(looked_tail, "string comes before wide")}

          true ->
            {:ok, :wide, tail}
        end

      word_kw?(looked, "to") ->
        tail = looked |> after_kw("to") |> skip()

        with {:ok, n, after_n} <- parse_numeral(tail) do
          looked_after = skip(after_n)

          cond do
            word_kw?(looked_after, "wide") ->
              {:error, err(looked_after, "wide and to are not combined")}

            word_kw?(looked_after, "string") ->
              {:error, err(looked_after, "string comes before to")}

            true ->
              {:ok, {:to, n}, after_n}
          end
        end

      true ->
        {:ok, nil, rest}
    end
  end

  defp plain_num_shape(:integer), do: {:integer}
  defp plain_num_shape(:integer_string), do: {:integer_string}

  defp bound_num_shape(:integer, bound), do: {:integer, bound}
  defp bound_num_shape(:integer_string, bound), do: {:integer_string, bound}

  # `timestamp minutes` is one shape. `timestamp` alone is the seconds shape.
  # Both words are shapes only here. Outside a repr body they are names.
  defp parse_repr_timestamp(s) do
    rest = after_kw(s, "timestamp")
    looked = skip(rest)

    if word_kw?(looked, "minutes") do
      {:ok, {:timestamp_minutes}, after_kw(looked, "minutes")}
    else
      {:ok, {:timestamp}, rest}
    end
  end

  defp parse_repr_interned(s) do
    rest = s |> after_kw("interned") |> skip()

    if word_kw?(rest, "string") do
      {:ok, {:interned}, after_kw(rest, "string")}
    else
      {:error, err(rest, "interned needs string")}
    end
  end

  defp parse_repr_paren(s) do
    with {:ok, rest} <- tok(s, "("),
         {:ok, shape, rest} <- parse_repr_shape(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ")") do
      {:ok, shape, rest}
    end
  end

  defp parse_repr_map_of(s) do
    rest = s |> after_kw("map_of") |> skip()

    if repr_shape_start?(rest) do
      with {:ok, key, rest} <- parse_repr_shape_tight(rest),
           {:ok, rest} <- tok(skip(rest), "=>"),
           {:ok, val, rest} <- parse_repr_shape_tight(skip(rest)) do
        {:ok, {:map_of, key, val}, rest}
      end
    else
      {:error, err(rest, "map_of needs a shape")}
    end
  end

  defp parse_repr_wrapped(s, word, tag) do
    rest = s |> after_kw(word) |> skip()

    if repr_shape_start?(rest) do
      with {:ok, shape, rest} <- parse_repr_shape_tight(rest), do: {:ok, {tag, shape}, rest}
    else
      {:error, err(rest, "#{word} needs a shape")}
    end
  end

  defp parse_repr_tuple(s) do
    rest = s |> after_kw("tuple") |> skip()

    if has_prefix?(rest, "{") do
      with {:ok, rest} <- tok(rest, "{"),
           {:ok, shapes, rest} <- parse_repr_shapes(skip(rest)),
           {:ok, rest} <- tok(skip(rest), "}") do
        {:ok, {:tuple, shapes}, rest}
      end
    else
      {:error, err(rest, "tuple needs {")}
    end
  end

  defp parse_repr_shapes(s) do
    s = skip(s)

    if has_prefix?(s, "}") do
      {:ok, [], s}
    else
      with {:ok, shape, rest} <- parse_repr_shape(s) do
        parse_repr_shape_tail(rest, [shape])
      end
    end
  end

  defp parse_repr_shape_tail(s, acc) do
    s = skip(s)

    if has_prefix?(s, ",") do
      with {:ok, rest} <- tok(s, ","),
           {:ok, shape, rest} <- parse_repr_shape(skip(rest)) do
        parse_repr_shape_tail(rest, [shape | acc])
      end
    else
      {:ok, Enum.reverse(acc), s}
    end
  end

  defp parse_repr_map(s) do
    rest = s |> after_kw("map") |> skip()

    {open?, rest} =
      if word_kw?(rest, "open") do
        {true, rest |> after_kw("open") |> skip()}
      else
        {false, rest}
      end

    if has_prefix?(rest, "{") do
      with {:ok, rest} <- tok(rest, "{"),
           {:ok, entries, rest} <- parse_repr_entries(skip(rest)),
           {:ok, rest} <- tok(skip(rest), "}") do
        {:ok, {:map, open?, entries}, rest}
      end
    else
      {:error, err(rest, "map needs {")}
    end
  end

  defp parse_repr_entries(s) do
    s = skip(s)

    if has_prefix?(s, "}") do
      {:ok, [], s}
    else
      with {:ok, key, rest} <- parse_repr_key(s),
           {:ok, rest} <- tok(skip(rest), "=>"),
           {:ok, shape, rest} <- parse_repr_shape(skip(rest)) do
        parse_repr_entry_tail(rest, [{key, shape}])
      end
    end
  end

  defp parse_repr_entry_tail(s, acc) do
    s = skip(s)

    if has_prefix?(s, ",") do
      with {:ok, rest} <- tok(s, ","),
           {:ok, key, rest} <- parse_repr_key(skip(rest)),
           {:ok, rest} <- tok(skip(rest), "=>"),
           {:ok, shape, rest} <- parse_repr_shape(skip(rest)) do
        parse_repr_entry_tail(rest, [{key, shape} | acc])
      end
    else
      {:ok, Enum.reverse(acc), s}
    end
  end

  defp parse_repr_key(s) do
    s = skip(s)

    cond do
      atom_lit?(s) ->
        <<":", rest::binary>> = s
        {name, rest} = take_ident(rest, "")
        {:ok, String.to_atom(name), rest}

      has_prefix?(s, "\"") ->
        parse_string(s)

      true ->
        {:error, err(s, "expected a string or atom key")}
    end
  end

  defp repr_shape_start?(s) do
    s = skip(s)

    cond do
      s == "" or repr_boundary?(s) -> false
      word_kw?(s, "boolean") or word_kw?(s, "integer") or word_kw?(s, "nil") -> true
      word_kw?(s, "decimal") or word_kw?(s, "signed") -> true
      word_kw?(s, "interned") or word_kw?(s, "map_of") -> true
      word_kw?(s, "list") or word_kw?(s, "optional") or word_kw?(s, "nullable") -> true
      word_kw?(s, "tuple") or word_kw?(s, "map") -> true
      has_prefix?(s, "(") -> true
      atom_lit?(s) or has_prefix?(s, "\"") -> true
      true -> match?(<<c, _::binary>> when c in ?a..?z or c in ?A..?Z or c == ?_, s)
    end
  end

  # The next book entry ends a repr body. Shape words stay available as shapes.
  defp repr_boundary?(s) do
    s = skip(s)

    unboxed_data?(s) or doc_clause_start?(s) or word_kw?(s, "def") or word_kw?(s, "data") or
      quotient_entry?(s) or
      word_kw?(s, "param") or word_kw?(s, "import") or word_kw?(s, "session") or
      word_kw?(s, "conform") or nu_start?(s) or place_entry?(s) or scheme_entry?(s) or
      move_entry?(s) or endpoint_entry?(s) or read_entry?(s) or meet_entry?(s) or
      temporal_entry?(s) or family_entry?(s) or contract_entry?(s) or talk_start?(s) or
      choreography_start?(s) or seat_start?(s) or link_start?(s) or repr_start?(s)
  end

  defp parse_talk(s) do
    loc = here(s)

    with {:ok, rest} <- kw(s, "talk"),
         {:ok, name, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":="),
         {:ok, body, rest} <- parse_talk_term(skip(rest)) do
      {:ok, %{kind: :talk, name: name, mode: :spec, body: body, loc: loc}, rest}
    end
  end

  # The body is one global type. A choice ends its sequence: the
  # continuations are the branches. `end` closes a choice, so a nested
  # choice can sit in a branch that is not the last one. A message
  # payload is optional and defaults to Unit.
  defp parse_choreography(s) do
    loc = here(s)

    with {:ok, rest} <- kw(s, "choreography"),
         {:ok, name, rest} <- ident(skip(rest)),
         {:ok, {roles, shared, role_at}, rest} <- parse_roles(skip(rest)),
         {:ok, body, rest} <- parse_global(skip(rest)) do
      {:ok,
       %{
         kind: :choreography,
         name: name,
         mode: :spec,
         roles: roles,
         shared: shared,
         role_at: role_at,
         body: body,
         loc: loc
       }, rest}
    end
  end

  # `roles release shared, front, worker`. `shared` after a role marks
  # it as one party for every key of a family. It is a mark only there:
  # `shared -> a : x` is a role named shared sending.
  # `role_at` is each role name's byte extent. The name is the token
  # `ident/1` consumed. A role name has no escapes, so the extent is
  # that token and not the shared mark or the comma.
  defp parse_roles(s) do
    with {:ok, rest} <- kw(s, "roles"),
         {:ok, name, at, rest} <- ident_span(skip(rest)),
         {:ok, shared, rest} <- parse_shared_mark(skip(rest), name, []),
         {:ok, names, shared, ats, rest} <- parse_role_tail(skip(rest), [name], shared, [at]) do
      {:ok, {names, shared, ats}, rest}
    end
  end

  defp parse_role_tail(s, acc, shared, ats) do
    s = skip(s)

    if has_prefix?(s, ",") do
      with {:ok, rest} <- tok(s, ","),
           {:ok, name, at, rest} <- ident_span(skip(rest)),
           {:ok, shared, rest} <- parse_shared_mark(skip(rest), name, shared) do
        parse_role_tail(rest, acc ++ [name], shared, ats ++ [at])
      end
    else
      {:ok, acc, shared, ats, s}
    end
  end

  defp ident_span(s) do
    case ident(s) do
      {:ok, name, rest} ->
        stop = byte_off(rest)
        {:ok, name, %{name: name, extent: {stop - byte_size(name), stop}}, rest}

      err ->
        err
    end
  end

  defp parse_shared_mark(s, name, shared) do
    if word_kw?(s, "shared") and not interaction_start?(s) and not branch_start?(s) do
      {:ok, shared ++ [name], after_kw(s, "shared")}
    else
      {:ok, shared, s}
    end
  end

  defp parse_global(s) do
    s = skip(s)

    cond do
      may_revert_mark?(s) ->
        {:error, err(s, revert_only())}

      may_redeliver_mark?(s) ->
        {:error, err(s, redeliver_only())}

      may_fail_mark?(s) ->
        {:error, err(s, may_fail_only())}

      s == "" or global_stop?(s) ->
        {:ok, :end, s}

      true ->
        case ident(s) do
          {:ok, name, rest} ->
            rest = skip(rest)

            cond do
              word_kw?(rest, "chooses") -> parse_choice(name, rest)
              arrow_tok?(rest) -> parse_comm(name, rest)
              true -> {:ok, :end, s}
            end

          _ ->
            {:ok, :end, s}
        end
    end
  end

  defp parse_comm(sender, s) do
    with {:ok, rest} <- eat_arrow(s),
         {:ok, recv, rest} <- ident(skip(rest)),
         {:ok, rest} <- colon(skip(rest)),
         {:ok, label, rest} <- ident(skip(rest)),
         {:ok, ty, rest} <- parse_msg_pay(skip(rest)),
         {:ok, cont, rest} <- parse_global(skip(rest)) do
      {:ok, {:comm, sender, recv, label, ty, cont}, rest}
    end
  end

  defp parse_choice(role, s) do
    with {:ok, rest} <- kw(s, "chooses"),
         {:ok, branches, rest} <- parse_branches(skip(rest)) do
      {:ok, {:choice, role, branches}, rest}
    end
  end

  defp parse_branches(s) do
    with {:ok, label, g, rest} <- parse_one_branch(s) do
      parse_branch_tail(rest, [{label, g}])
    end
  end

  defp parse_branch_tail(s, acc) do
    s = skip(s)

    cond do
      branch_start?(s) ->
        with {:ok, label, g, rest} <- parse_one_branch(s) do
          parse_branch_tail(rest, acc ++ [{label, g}])
        end

      choice_closer?(s) ->
        {:ok, acc, after_kw(s, "end")}

      true ->
        {:ok, acc, s}
    end
  end

  defp parse_one_branch(s) do
    with {:ok, label, rest} <- ident(skip(s)),
         {:ok, rest} <- colon(skip(rest)),
         {:ok, g, rest} <- parse_branch_body(skip(rest)) do
      {:ok, label, g, rest}
    end
  end

  # `label: end` is the empty global type. The `end` that closes a
  # nested choice stands after a finished branch, where `parse_global`
  # leaves it, and `parse_branch_tail` consumes it.
  defp parse_branch_body(s) do
    s = skip(s)

    if choice_closer?(s) do
      {:ok, :end, after_kw(s, "end")}
    else
      parse_global(s)
    end
  end

  defp branch_start?(s) do
    case ident(skip(s)) do
      {:ok, _, rest} -> colon_tok?(skip(rest))
      _ -> false
    end
  end

  # A payload starts only when the next token is a payload. A declaration,
  # a role continuation, a protocol word, a closer, or the end of the
  # book is Unit, and the token stays for what follows.
  defp parse_msg_pay(s) do
    s = skip(s)

    if pay_head?(s) do
      parse_pay(s)
    else
      {:ok, :unit, s}
    end
  end

  # The next token starts another interaction, a branch, or a choice
  # closer, so it is not a payload.
  defp role_cont?(s) do
    case ident(skip(s)) do
      {:ok, _, rest} ->
        rest = skip(rest)
        arrow_tok?(rest) or word_kw?(rest, "chooses") or colon_tok?(rest)

      _ ->
        false
    end
  end

  # `bound` is the recursion variables in scope. A choreography message
  # has none. The same boundary decides an argument of a payload.
  defp pay_head?(s, bound \\ MapSet.new()) do
    s = skip(s)

    not pay_ends?(s, bound) and
      (word_kw?(s, "Nat") or word_kw?(s, "Bit") or word_kw?(s, "Unit") or word_kw?(s, "Vec") or
         has_prefix?(s, "(") or has_prefix?(s, "{") or ident_start?(s))
  end

  defp colon(s) do
    s = skip(s)

    if colon_tok?(s) do
      {:ok, after_kw(s, ":")}
    else
      {:error, err(s, "expected :")}
    end
  end

  defp colon_tok?(s) do
    has_prefix?(s, ":") and not has_prefix?(s, ":=") and not has_prefix?(s, "::")
  end

  # `end` closes a choice. `end ->` is a role named end sending, and
  # `end:` is a branch label, so neither of those closes the choice.
  defp choice_closer?(s) do
    s = skip(s)
    word_kw?(s, "end") and not branch_start?(s) and not interaction_start?(s)
  end

  defp interaction_start?(s) do
    case ident(skip(s)) do
      {:ok, _, rest} ->
        rest = skip(rest)
        arrow_tok?(rest) or word_kw?(rest, "chooses")

      _ ->
        false
    end
  end

  defp global_stop?(s) do
    s = skip(s)
    s == "" or choice_closer?(s) or choreo_boundary?(s) or has_prefix?(s, ")")
  end

  defp choreo_boundary?(s) do
    s = skip(s)

    unboxed_data?(s) or doc_clause_start?(s) or Enum.any?(Words.book_words(), &word_kw?(s, &1)) or
      nu_start?(s) or place_entry?(s) or scheme_entry?(s) or move_entry?(s) or
      endpoint_entry?(s) or read_entry?(s) or meet_entry?(s) or temporal_entry?(s) or
      family_entry?(s) or contract_entry?(s) or quotient_entry?(s) or talk_start?(s) or
      choreography_start?(s) or seat_start?(s) or link_start?(s) or repr_start?(s)
  end

  defp parse_talk_term(s) do
    s = skip(s)

    cond do
      may_revert_mark?(s) ->
        {:error, err(s, revert_only())}

      may_redeliver_mark?(s) ->
        {:error, err(s, redeliver_only())}

      may_fail_mark?(s) ->
        {:error, err(s, may_fail_only())}

      word_kw?(s, "over") ->
        {:ok, :over, after_kw(s, "over")}

      word_kw?(s, "say") ->
        parse_say(s)

      word_kw?(s, "offer") ->
        parse_talk2(s, "offer", :offer)

      has_prefix?(s, "(") ->
        parse_paren(s, &parse_talk_term/1)

      true ->
        with {:ok, name, rest} <- ident(s) do
          {:ok, {:ref, name}, rest}
        end
    end
  end

  # say peer pong Nat (say pong peer Nat over)
  # One payload type, then one continuation.
  defp parse_say(s) do
    with {:ok, rest} <- kw(s, "say"),
         {:ok, a, rest} <- parse_party(skip(rest)),
         {:ok, b, rest} <- parse_party(skip(rest)),
         {:ok, ty, rest} <- parse_pay(skip(rest)),
         {:ok, t, rest} <- parse_talk_term(skip(rest)) do
      {:ok, {:say, a, b, ty, t}, rest}
    end
  end

  defp parse_talk2(s, word, tag) do
    with {:ok, rest} <- kw(s, word),
         {:ok, a, rest} <- parse_party(skip(rest)),
         {:ok, b, rest} <- parse_party(skip(rest)),
         {:ok, t0, rest} <- parse_talk_term(skip(rest)),
         {:ok, t1, rest} <- parse_talk_term(skip(rest)) do
      {:ok, {tag, a, b, t0, t1}, rest}
    end
  end

  # A party is a name. `over`, `say`, and `offer` stay the description words.
  defp parse_party(s) do
    s = skip(s)

    cond do
      word_kw?(s, "over") or word_kw?(s, "say") or word_kw?(s, "offer") ->
        {:error, err(s, "expected a party")}

      true ->
        ident(s)
    end
  end

  # seat pong-home : pong at home in ping-exchange
  # Where a party of a description sits. `seat`, `at`, and `in` are
  # keywords only in this form. A constructor `seat : Box` is not one.
  defp seat_start?(s), do: colon_entry?(s, "seat")

  defp parse_seat(s) do
    loc = here(s)

    with {:ok, rest} <- kw(s, "seat"),
         {:ok, name, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":"),
         {:ok, _} <- refuse_stray_may_fail(rest),
         {:ok, party, rest} <- parse_party(skip(rest)),
         {:ok, rest} <- kw(skip(rest), "at"),
         {:ok, place, rest} <- ident(skip(rest)),
         {:ok, rest} <- kw(skip(rest), "in"),
         {:ok, talk, rest} <- ident(skip(rest)) do
      {:ok,
       %{
         kind: :seat,
         name: name,
         mode: :spec,
         party: party,
         place: place,
         talk: talk,
         loc: loc
       }, rest}
    end
  end

  # link go : cross pong-home with peer-away in ping-exchange
  # The boundary between two seatings. `link` is a keyword only in
  # this form. `stay` and `cross` name the boundary. A constructor
  # `link : Box` is not one.
  defp link_start?(s), do: colon_entry?(s, "link")

  defp parse_link(s) do
    loc = here(s)

    with {:ok, rest} <- kw(s, "link"),
         {:ok, name, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":"),
         {:ok, _} <- refuse_stray_may_fail(rest),
         {:ok, mark, rest} <- parse_link_mark(skip(rest)),
         {:ok, left, rest} <- ident(skip(rest)),
         {:ok, rest} <- kw(skip(rest), "with"),
         {:ok, right, rest} <- ident(skip(rest)),
         {:ok, rest} <- kw(skip(rest), "in"),
         {:ok, talk, rest} <- ident(skip(rest)) do
      {:ok,
       %{
         kind: :link,
         name: name,
         mode: :evidence,
         mark: mark,
         left: left,
         right: right,
         talk: talk,
         loc: loc
       }, rest}
    end
  end

  defp parse_link_mark(s) do
    cond do
      word_kw?(s, "stay") -> {:ok, :stay, after_kw(s, "stay")}
      word_kw?(s, "cross") -> {:ok, :cross, after_kw(s, "cross")}
      true -> {:error, err(s, "expected stay or cross")}
    end
  end

  # `name :` and not `:=` or `::`. A constructor `word : Box` is not one.
  defp colon_entry?(s, word) do
    if word_kw?(s, word) do
      rest = s |> after_kw(word) |> skip()

      case ident(rest) do
        {:ok, _, rest} ->
          rest = skip(rest)
          has_prefix?(rest, ":") and not has_prefix?(rest, ":=") and not has_prefix?(rest, "::")

        _ ->
          false
      end
    else
      false
    end
  end

  # A temporal declaration is `temporal name :`. A constructor `temporal : Box` is not one.
  defp temporal_entry?(s), do: colon_entry?(s, "temporal")

  # A family is `family name :`. A constructor `family : Box` is not one.
  defp family_entry?(s), do: colon_entry?(s, "family")

  # A contract is `contract name :`. A constructor `contract : Box` is not one.
  defp contract_entry?(s), do: colon_entry?(s, "contract")

  # A meeting is `meet name :`. A constructor `meet : Box` is not one.
  defp meet_entry?(s) do
    if word_kw?(s, "meet") do
      rest = s |> after_kw("meet") |> skip()

      case ident(rest) do
        {:ok, _, rest} ->
          rest = skip(rest)
          has_prefix?(rest, ":") and not has_prefix?(rest, ":=") and not has_prefix?(rest, "::")

        _ ->
          false
      end
    else
      false
    end
  end

  defp parse_proto(s, bound \\ MapSet.new()) do
    s = skip(s)

    cond do
      may_revert_mark?(s) ->
        {:error, err(s, revert_only())}

      may_redeliver_mark?(s) ->
        {:error, err(s, redeliver_only())}

      may_fail_mark?(s) ->
        {:error, err(s, may_fail_only())}

      word_kw?(s, "end") ->
        {:ok, :end, after_kw(s, "end")}

      word_kw?(s, "send") ->
        parse_comm_proto(s, "send", :send, bound)

      word_kw?(s, "recv") ->
        parse_comm_proto(s, "recv", :recv, bound)

      word_kw?(s, "choose") ->
        parse_proto2(s, "choose", :choose, bound)

      word_kw?(s, "branch") ->
        parse_proto2(s, "branch", :branch, bound)

      word_kw?(s, "rec") ->
        parse_rec(s, &parse_proto/2, bound)

      word_kw?(s, "case") ->
        parse_case_proto(s, bound)

      has_prefix?(s, "(") ->
        parse_paren(s, fn body -> parse_proto(body, bound) end)

      ident_start?(s) ->
        parse_proto_name(s, bound)

      true ->
        {:error, err(s, "expected a protocol")}
    end
  end

  # `recv (n : Nat)` binds `n` for the continuation. `recv (Nat)` and
  # `recv (Vec Nat n)` are payload types and do not bind.
  # `send (d : Nat) {d ≤ w}` is an evidence payload: the sender owes
  # `d ≤ w`. The name is in scope in its bound only.
  defp parse_comm_proto(s, word, tag, bound) do
    with {:ok, rest} <- kw(s, word) do
      rest = skip(rest)

      case try_binder(rest, bound) do
        {:ok, name, ty, rest} ->
          rest = skip(rest)

          cond do
            has_prefix?(rest, "{") ->
              with {:ok, e, rest} <- parse_bound(rest, name, ty),
                   {:ok, p, rest} <- parse_proto(skip(rest), bound) do
                {:ok, {ev_tag(tag), name, e, p}, rest}
              end

            word_kw?(rest, "on") ->
              parse_index_proto(rest, tag, name, ty, bound)

            true ->
              with {:ok, p, rest} <- parse_proto(rest, bound) do
                {:ok, {dep_tag(tag), name, ty, p}, rest}
              end
          end

        :not_binder ->
          with {:ok, ty, rest} <- parse_pay(rest, bound) do
            rest = skip(rest)

            # The continuation is written. A missing `end` at the end of
            # the book, or where the next declaration starts, is an error
            # at that point. `send Reply` then `def kept` fails at `def`
            # and leaves the declaration. A binder still writes its
            # continuation, and a written `end` is still consumed.
            if end_missing?(rest) do
              {:error, err(rest, "expected end")}
            else
              with {:ok, p, rest} <- parse_proto(rest, bound) do
                {:ok, {tag, ty, p}, rest}
              end
            end
          end

        {:error, _} = err ->
          err
      end
    end
  end

  defp dep_tag(:send), do: :dsend
  defp dep_tag(:recv), do: :drecv

  defp ev_tag(:send), do: :esend
  defp ev_tag(:recv), do: :erecv

  # The protocol did not continue. The book is over, a declaration
  # starts, or a closer ends the surrounding form. The token stays.
  defp end_missing?(s) do
    s = skip(s)

    s == "" or choreo_boundary?(s) or has_prefix?(s, ")") or has_prefix?(s, "}")
  end

  # `recv (b : Bit) on S T` receives a bit. `b0` continues as `S` and
  # `b1` continues as `T`. A nat does not choose the arm.
  defp parse_index_proto(s, tag, name, :bit, bound) do
    with {:ok, rest} <- kw(s, "on"),
         {:ok, a, rest} <- parse_proto(skip(rest), bound),
         {:ok, b, rest} <- parse_proto(skip(rest), bound) do
      {:ok, {ix_tag(tag), name, a, b}, rest}
    end
  end

  defp parse_index_proto(s, _tag, _name, _ty, _bound) do
    {:error, err(s, "a next action is chosen by a bit")}
  end

  defp ix_tag(:send), do: :isend
  defp ix_tag(:recv), do: :irecv

  # `case f | data => S | headers => T` is one protocol per constructor
  # of the value just bound. `case (late f) | true => S | false => T`
  # is one protocol per constructor of what `late` returns. The arms
  # are written in declaration order. The case is the continuation of
  # the `send` or `recv` that bound the name.
  defp parse_case_proto(s, bound) do
    with {:ok, rest} <- kw(s, "case"),
         {:ok, scrut, rest} <- parse_case_scrut(skip(rest)),
         {:ok, rest} <- tok(skip(rest), "|"),
         {:ok, arms, rest} <- parse_case_arms(skip(rest), [], bound) do
      {:ok, {:case, scrut, arms}, rest}
    end
  end

  defp parse_case_scrut(s) do
    s = skip(s)

    if has_prefix?(s, "(") do
      with {:ok, rest} <- tok(s, "("),
           {:ok, fname, rest} <- ident(skip(rest)),
           {:ok, args, rest} <- parse_scrut_args(skip(rest), []),
           {:ok, rest} <- tok(skip(rest), ")") do
        cond do
          args == [] or reserved_session?(fname) or Enum.any?(args, &reserved_session?/1) ->
            {:error, err(s, "expected a name")}

          length(args) == 1 ->
            {:ok, {:run, fname, String.to_atom(hd(args))}, rest}

          true ->
            atoms = Enum.map(args, &String.to_atom/1)
            {:ok, {:run, fname, List.last(atoms), Enum.drop(atoms, -1)}, rest}
        end
      end
    else
      with {:ok, name, rest} <- ident(s) do
        if reserved_session?(name) do
          {:error, err(s, "expected a name")}
        else
          {:ok, {:name, String.to_atom(name)}, rest}
        end
      end
    end
  end

  defp parse_scrut_args(s, acc) do
    s = skip(s)

    cond do
      has_prefix?(s, ")") ->
        {:ok, Enum.reverse(acc), s}

      ident_start?(s) ->
        with {:ok, name, rest} <- ident(s) do
          parse_scrut_args(rest, [name | acc])
        end

      true ->
        {:error, err(s, "expected a name")}
    end
  end

  defp parse_case_arms(s, acc, bound) do
    with {:ok, cname, rest} <- arm_label(skip(s)),
         {:ok, rest} <- tok(skip(rest), "=>"),
         {:ok, proto, rest} <- parse_proto(skip(rest), bound) do
      acc = [{cname, proto} | acc]
      looked = skip(rest)

      if has_prefix?(looked, "|") do
        with {:ok, rest} <- tok(looked, "|") do
          parse_case_arms(skip(rest), acc, bound)
        end
      else
        {:ok, Enum.reverse(acc), rest}
      end
    end
  end

  # `get (b : Bit) on P Q` offers both arms. The name is bound in each.
  defp parse_index_proc(s, name, :bit, bound) do
    with {:ok, rest} <- kw(s, "on"),
         {:ok, p, rest} <- parse_proc(skip(rest), bound),
         {:ok, q, rest} <- parse_proc(skip(rest), bound) do
      with_fail({:ok, {:iget, name, p, q}, rest}, bound)
    end
  end

  defp parse_index_proc(s, _name, _ty, _bound) do
    {:error, err(s, "a next action is chosen by a bit")}
  end

  # `{d ≤ w}` or `{d <= w}`. The left side is the name just bound. The
  # bound is a numeral or a name. The payload is a nat.
  defp parse_bound(s, name, :nat) do
    with {:ok, rest} <- tok(s, "{"),
         rest = skip(rest),
         {:ok, left, rest} <- ident(rest),
         :ok <- bound_left(left, name, s),
         rest = skip(rest),
         {:ok, rest} <- either_tok(rest, ["≤", "<="]),
         {:ok, e, rest} <- parse_bound_exp(skip(rest)),
         {:ok, rest} <- tok(skip(rest), "}") do
      {:ok, e, rest}
    end
  end

  defp parse_bound(s, _name, _ty), do: {:error, err(s, "an evidence payload is a nat")}

  defp bound_left(left, name, s) do
    if String.to_atom(left) == name do
      :ok
    else
      {:error, err(s, "the bound names the nat that is sent")}
    end
  end

  defp parse_bound_exp(s) do
    cond do
      number?(s) ->
        {digits, rest} = take_digits(s, "")
        {:ok, {:lit, String.to_integer(digits)}, rest}

      ident_start?(s) ->
        case ident(s) do
          {:ok, name, rest} -> {:ok, {:var, String.to_atom(name)}, rest}
          err -> err
        end

      true ->
        {:error, err(s, "expected a bound")}
    end
  end

  defp try_binder(s, bound) do
    if has_prefix?(s, "(") do
      case tok(s, "(") do
        {:ok, rest} ->
          rest = skip(rest)

          case ident(rest) do
            {:ok, name, rest} ->
              rest = skip(rest)

              if has_prefix?(rest, ":") and not has_prefix?(rest, ":=") and
                   not has_prefix?(rest, "::") do
                with {:ok, rest} <- tok(rest, ":"),
                     {:ok, ty, rest} <- parse_pay(skip(rest), bound),
                     {:ok, rest} <- tok(skip(rest), ")") do
                  {:ok, String.to_atom(name), ty, rest}
                end
              else
                :not_binder
              end

            _ ->
              :not_binder
          end

        _ ->
          :not_binder
      end
    else
      :not_binder
    end
  end

  # `rec X. S`. The variable is a continuation. `rec` is a keyword only
  # inside a protocol or a process. The dot separates the name.
  # `bound` is the recursion variables in scope. One of those names is
  # the continuation, so a payload does not take it as an argument:
  # `send Bool X` is `Bool`, then `X`, and `put n X` is `n`, then `X`.
  defp parse_rec(s, parse_body, bound) do
    note(skip(s))

    with {:ok, rest} <- kw(s, "rec"),
         {:ok, name, rest} <- rec_name(skip(rest)),
         {:ok, rest} <- tok(skip(rest), "."),
         {:ok, body, rest} <- parse_body.(skip(rest), MapSet.put(bound, Atom.to_string(name))) do
      {:ok, {:rec, name, body}, rest}
    end
  end

  defp rec_name(s) do
    with {:ok, name, rest} <- ident(s) do
      if reserved_session?(name) do
        {:error, err(s, "expected a session variable")}
      else
        {:ok, String.to_atom(name), rest}
      end
    end
  end

  # A name in the `rec` bound is that variable. Any other name is a
  # session declared earlier, applied to the arguments that follow.
  # A parenthesis whose body is a protocol is the next protocol, not
  # an argument: `choose ack (send Nat end)`.
  defp parse_proto_name(s, bound) do
    s0 = skip(s)

    with {:ok, name, rest} <- ident(s0) do
      cond do
        reserved_session?(name) ->
          {:error, err(s0, "expected a protocol")}

        MapSet.member?(bound, name) ->
          {:ok, {:svar, String.to_atom(name)}, rest}

        true ->
          with {:ok, args, rest} <- parse_sargs(skip(rest)) do
            {:ok, {:sess, name, args}, rest}
          end
      end
    end
  end

  # `dual ping` keeps the bare name. `dual (stream 0)` carries the arguments.
  defp parse_dual_ref(s) do
    s = skip(s)

    if has_prefix?(s, "(") do
      with {:ok, rest} <- tok(s, "("),
           {:ok, ref, rest} <- parse_session_use(skip(rest)),
           {:ok, rest} <- tok(skip(rest), ")") do
        {:ok, ref, rest}
      end
    else
      parse_session_use(s)
    end
  end

  # No arguments stays a string, so a use that names a session is the
  # name it always was. Arguments are the application.
  defp parse_session_use(s) do
    with {:ok, name, rest} <- ident(skip(s)) do
      if reserved_session?(name) do
        {:error, err(s, "expected a session")}
      else
        # A declaration word is a legal session name (`relay`). It is not
        # an argument: `parse_sarg` stops before the next entry.
        with {:ok, args, rest} <- parse_sargs(skip(rest)) do
          if args == [] do
            {:ok, name, rest}
          else
            {:ok, {:sess, name, args}, rest}
          end
        end
      end
    end
  end

  defp parse_sargs(s) do
    case parse_sarg(skip(s)) do
      {:ok, arg, rest} ->
        with {:ok, more, rest} <- parse_sargs(rest) do
          {:ok, [arg | more], rest}
        end

      :no ->
        {:ok, [], s}

      {:error, _} = err ->
        err
    end
  end

  defp parse_sarg(s) do
    s = skip(s)

    cond do
      number?(s) ->
        {digits, rest} = take_digits(s, "")
        {:ok, {:lit, String.to_integer(digits)}, rest}

      word_kw?(s, "suc") ->
        case parse_sarg(skip(after_kw(s, "suc"))) do
          {:ok, arg, rest} -> {:ok, {:suc, arg}, rest}
          :no -> {:error, err(s, "expected a session argument")}
          {:error, _} = err -> err
        end

      has_prefix?(s, "(") ->
        parse_sarg_paren(s)

      ident_start?(s) ->
        case ident(s) do
          {:ok, name, rest} ->
            if reserved_session?(name) or decl_word?(name) do
              :no
            else
              {:ok, {:var, String.to_atom(name)}, rest}
            end

          _ ->
            :no
        end

      true ->
        :no
    end
  end

  # `(send …)` is a protocol. `(suc n)` and `(bump 0)` are arguments.
  defp parse_sarg_paren(s) do
    with {:ok, rest} <- tok(s, "(") do
      inner = skip(rest)

      if proto_head?(inner) do
        :no
      else
        with {:ok, arg, rest} <- parse_sexpr(inner),
             {:ok, rest} <- tok(skip(rest), ")") do
          {:ok, arg, rest}
        end
      end
    end
  end

  defp proto_head?(s) do
    Enum.any?(Words.proto_head_words(), &word_kw?(s, &1))
  end

  defp parse_sexpr(s) do
    s = skip(s)

    cond do
      number?(s) ->
        {digits, rest} = take_digits(s, "")
        {:ok, {:lit, String.to_integer(digits)}, rest}

      word_kw?(s, "suc") ->
        case parse_sarg(skip(after_kw(s, "suc"))) do
          {:ok, arg, rest} -> {:ok, {:suc, arg}, rest}
          :no -> {:error, err(s, "expected a session argument")}
          {:error, _} = err -> err
        end

      has_prefix?(s, "(") ->
        parse_sarg_paren(s)

      ident_start?(s) ->
        with {:ok, name, rest} <- ident(s) do
          if reserved_session?(name) or decl_word?(name) do
            {:error, err(s, "expected a session argument")}
          else
            parse_sexpr_args(skip(rest), name, [])
          end
        end

      true ->
        {:error, err(s, "expected a session argument")}
    end
  end

  defp parse_sexpr_args(s, name, acc) do
    case parse_sexpr_atom(skip(s)) do
      {:ok, arg, rest} ->
        parse_sexpr_args(rest, name, [arg | acc])

      :no ->
        args = Enum.reverse(acc)

        if args == [] do
          {:ok, {:var, String.to_atom(name)}, s}
        else
          {:ok, {:con, name, args}, s}
        end

      {:error, _} = err ->
        err
    end
  end

  # One atom of an application. An identifier is not itself an application:
  # `bump 0` is `bump` applied to `0`.
  defp parse_sexpr_atom(s) do
    s = skip(s)

    cond do
      number?(s) ->
        {digits, rest} = take_digits(s, "")
        {:ok, {:lit, String.to_integer(digits)}, rest}

      word_kw?(s, "suc") ->
        case parse_sarg(skip(after_kw(s, "suc"))) do
          {:ok, arg, rest} -> {:ok, {:suc, arg}, rest}
          :no -> {:error, err(s, "expected a session argument")}
          {:error, _} = err -> err
        end

      has_prefix?(s, "(") ->
        parse_sarg_paren(s)

      ident_start?(s) ->
        case ident(s) do
          {:ok, name, rest} ->
            if reserved_session?(name) or decl_word?(name) do
              :no
            else
              {:ok, {:var, String.to_atom(name)}, rest}
            end

          _ ->
            :no
        end

      true ->
        :no
    end
  end

  defp parse_name_cont(s, tag, what) do
    s0 = skip(s)
    note(s0)

    with {:ok, name, rest} <- ident(s0) do
      if reserved_session?(name) do
        {:error, err(s0, "expected a #{what}")}
      else
        {:ok, {tag, String.to_atom(name)}, rest}
      end
    end
  end

  defp reserved_session?(name), do: Words.reserved_session?(name)

  defp parse_proto2(s, word, tag, bound) do
    with {:ok, rest} <- kw(s, word),
         {:ok, a, rest} <- parse_proto(skip(rest), bound),
         {:ok, b, rest} <- parse_proto(skip(rest), bound) do
      {:ok, {tag, a, b}, rest}
    end
  end

  defp parse_proc(s, bound) do
    s = skip(s)

    cond do
      may_revert_mark?(s) ->
        {:error, err(s, revert_only())}

      may_redeliver_mark?(s) ->
        {:error, err(s, redeliver_only())}

      may_fail_mark?(s) ->
        {:error, err(s, may_fail_only())}

      word_kw?(s, "done") ->
        note(s)
        {:ok, :done, after_kw(s, "done")}

      word_kw?(s, "stop") ->
        note(s)
        {:ok, :stop, after_kw(s, "stop")}

      word_kw?(s, "put") ->
        parse_comm(s, "put", :put, bound)

      word_kw?(s, "get") ->
        parse_comm(s, "get", :get, bound)

      word_kw?(s, "pick0") ->
        parse_proc1(s, "pick0", :pick0, bound)

      word_kw?(s, "pick1") ->
        parse_proc1(s, "pick1", :pick1, bound)

      word_kw?(s, "cover") ->
        parse_proc2(s, "cover", :cover, bound)

      word_kw?(s, "match") ->
        parse_match(s, bound)

      word_kw?(s, "rec") ->
        parse_rec(s, &parse_proc/2, bound)

      has_prefix?(s, "(") ->
        parse_paren(s, fn body -> parse_proc(body, bound) end)

      ident_start?(s) ->
        parse_name_cont(s, :call, "process")

      true ->
        {:error, err(s, "expected a process")}
    end
  end

  defp parse_comm(s, "put", :put, bound) do
    note(skip(s))

    with {:ok, rest} <- kw(s, "put"),
         {:ok, {ty, val}, rest} <- parse_pval(skip(rest), bound),
         {:ok, p, rest} <- parse_proc(skip(rest), bound) do
      {:ok, {:put, ty, val, p}, rest}
    end
  end

  defp parse_comm(s, "get", :get, bound) do
    note(skip(s))

    with {:ok, rest} <- kw(s, "get") do
      rest = skip(rest)

      # Try parsing with binding: get (name : Type) proc
      if has_prefix?(rest, "(") do
        case tok(rest, "(") do
          {:ok, after_paren} ->
            after_paren = skip(after_paren)

            # Check if this is a binder (identifier followed by :)
            case ident(after_paren) do
              {:ok, name, after_name} ->
                after_name = skip(after_name)

                if has_prefix?(after_name, ":") do
                  # This is get (name : Type) proc, or get (b : Bit) on P Q.
                  with {:ok, rest} <- tok(after_name, ":"),
                       {:ok, ty, rest} <- parse_pay(skip(rest), bound),
                       {:ok, rest} <- tok(skip(rest), ")") do
                    rest = skip(rest)

                    if word_kw?(rest, "on") do
                      parse_index_proc(rest, String.to_atom(name), ty, bound)
                    else
                      with {:ok, p, rest} <- parse_proc(rest, bound) do
                        with_fail({:ok, {:get, ty, String.to_atom(name), p}, rest}, bound)
                      end
                    end
                  end
                else
                  # Not a binder, fall back to old syntax: get Type proc
                  parse_get_no_binding(s, bound)
                end

              _ ->
                # Couldn't parse identifier, fall back
                parse_get_no_binding(s, bound)
            end

          _ ->
            parse_get_no_binding(s, bound)
        end
      else
        # No opening paren, must be old syntax: get Type proc
        parse_get_no_binding(s, bound)
      end
    end
  end

  defp parse_get_no_binding(s, bound) do
    with {:ok, rest} <- kw(s, "get"),
         {:ok, ty, rest} <- parse_pay(skip(rest), bound) do
      rest = skip(rest)

      if word_kw?(rest, "on") do
        {:error, err(rest, "a bit index is bound")}
      else
        with {:ok, p, rest} <- parse_proc(rest, bound) do
          # Use a generated anonymous variable name
          with_fail({:ok, {:get, ty, :_, p}, rest}, bound)
        end
      end
    end
  end

  defp parse_proc1(s, word, tag, bound) do
    note(skip(s))

    with {:ok, rest} <- kw(s, word),
         {:ok, p, rest} <- parse_proc(skip(rest), bound) do
      {:ok, {tag, p}, rest}
    end
  end

  defp parse_proc2(s, word, tag, bound) do
    note(skip(s))

    with {:ok, rest} <- kw(s, word),
         {:ok, p, rest} <- parse_proc(skip(rest), bound),
         {:ok, q, rest} <- parse_proc(skip(rest), bound) do
      with_fail({:ok, {tag, p, q}, rest}, bound)
    end
  end

  # `fail` is an arm only after a receive continuation. `get Nat fail`
  # is still a call of a process named `fail`. `fail (r : Reason)` binds
  # a reason in the arm. `fail (done)` is the parenthesised process.
  defp with_fail({:ok, recv, rest}, bound) do
    looked = skip(rest)

    if word_kw?(looked, "fail") do
      parse_fail_arm(recv, after_kw(looked, "fail"), bound)
    else
      {:ok, recv, rest}
    end
  end

  defp parse_fail_arm(recv, s, bound) do
    with {:ok, reason, s} <- parse_fail_reason(skip(s), bound),
         {:ok, arm, rest} <- parse_proc(skip(s), bound) do
      {:ok, {:on_fail, recv, reason, arm}, rest}
    end
  end

  defp parse_fail_reason(s, bound) do
    if fail_binder?(s) do
      with {:ok, rest} <- tok(s, "("),
           {:ok, name, rest} <- ident(skip(rest)),
           {:ok, rest} <- tok(skip(rest), ":"),
           {:ok, ty, rest} <- parse_pay(skip(rest), bound),
           {:ok, rest} <- tok(skip(rest), ")") do
        {:ok, {ty, String.to_atom(name)}, rest}
      end
    else
      {:ok, nil, s}
    end
  end

  defp fail_binder?(s) do
    case tok(skip(s), "(") do
      {:ok, rest} ->
        case ident(skip(rest)) do
          {:ok, _, rest} -> has_prefix?(skip(rest), ":")
          _ -> false
        end

      _ ->
        false
    end
  end

  # `match b P Q` is one process per constructor of the value `get` just
  # bound, in declaration order. A bit is `b0` then `b1`. The arms stop
  # before the next declaration.
  # `| just b => P` names that constructor and binds its fields.
  # `| (a, b) => P` binds the two components of a received pair.
  # `| { f = a, ... } => P` binds the fields of a received record, in
  # the order written. A pattern is one level. The old positional form
  # stays a list of processes.
  defp parse_match(s, bound) do
    note(skip(s))

    with {:ok, rest} <- kw(s, "match"),
         {:ok, name, rest} <- match_name(skip(rest)) do
      rest = skip(rest)

      if has_prefix?(rest, "|") do
        with {:ok, rest} <- tok(rest, "|"),
             {:ok, arms, rest} <- parse_named_arms(skip(rest), [], bound) do
          {:ok, {:match, name, arms}, rest}
        end
      else
        with {:ok, arms, rest} <- parse_match_arms(rest, [], bound) do
          {:ok, {:match, name, arms}, rest}
        end
      end
    end
  end

  defp match_name(s) do
    with {:ok, name, rest} <- ident(s) do
      if reserved_session?(name) or decl_word?(name) do
        {:error, err(s, "expected a name")}
      else
        {:ok, String.to_atom(name), rest}
      end
    end
  end

  # A positional arm stops before a bare `fail`, so `with_fail` can take
  # that word as the receive's failure arm. An empty list is still
  # "expected a process". `(fail)` and `| … => fail` are processes named
  # `fail`, and they are parsed by the parenthesis and the named-arm forms.
  defp parse_match_arms(s, acc, bound) do
    s = skip(s)

    cond do
      word_kw?(s, "fail") ->
        if acc == [] do
          {:error, err(s, "expected a process")}
        else
          {:ok, Enum.reverse(acc), s}
        end

      proc_start?(s) ->
        case parse_proc(s, bound) do
          {:ok, p, rest} -> parse_match_arms(rest, [p | acc], bound)
          err -> err
        end

      acc == [] ->
        {:error, err(s, "expected a process")}

      true ->
        {:ok, Enum.reverse(acc), s}
    end
  end

  # `| (a, b) =>` is a pair. `| { f = a } =>` is a record. Anything else
  # is a constructor arm. A component that is itself a pattern is refused:
  # the component is bound whole.
  defp parse_named_arms(s, acc, bound) do
    s = skip(s)

    cond do
      has_prefix?(s, "(") ->
        with {:ok, pat, rest} <- parse_pair_pat(s),
             {:ok, body, rest} <- parse_arm_body(rest, bound) do
          finish_named({:prod, pat, body}, rest, acc, bound)
        end

      has_prefix?(s, "{") ->
        with {:ok, pat, rest} <- parse_rec_pat(s),
             {:ok, body, rest} <- parse_arm_body(rest, bound) do
          finish_named({:prod, pat, body}, rest, acc, bound)
        end

      number?(s) ->
        {digits, rest} = take_digits(s, "")

        with {:ok, body, rest} <- parse_arm_body(rest, bound) do
          finish_named({:arm, digits, [], body}, rest, acc, bound)
        end

      true ->
        with {:ok, cname, rest} <- ident(s),
             {:ok, binders, rest} <- parse_proc_binders(skip(rest)),
             {:ok, body, rest} <- parse_arm_body(rest, bound) do
          binders = Enum.map(binders, &String.to_atom/1)
          finish_named({:arm, cname, binders, body}, rest, acc, bound)
        end
    end
  end

  # A session arm label is a constructor or the decimal spelling of a
  # numeral. `| 0 =>` keeps the digits that were written, so `| 00 =>`
  # is the label `"00"`.
  defp arm_label(s) do
    cond do
      number?(s) ->
        {digits, rest} = take_digits(s, "")
        {:ok, digits, rest}

      true ->
        ident(s)
    end
  end

  defp parse_arm_body(s, bound) do
    with {:ok, rest} <- tok(skip(s), "=>"),
         {:ok, body, rest} <- parse_proc(skip(rest), bound) do
      {:ok, body, rest}
    end
  end

  defp finish_named(arm, rest, acc, bound) do
    acc = [arm | acc]
    looked = skip(rest)

    if has_prefix?(looked, "|") do
      with {:ok, rest} <- tok(looked, "|") do
        parse_named_arms(skip(rest), acc, bound)
      end
    else
      {:ok, Enum.reverse(acc), rest}
    end
  end

  # Exactly the names written. The checker refuses a count other than two.
  defp parse_pair_pat(s) do
    with {:ok, rest} <- tok(s, "(") do
      parse_pair_names(skip(rest), [])
    end
  end

  defp parse_pair_names(s, acc) do
    s = skip(s)

    cond do
      has_prefix?(s, ")") ->
        {:ok, {:pair, Enum.reverse(acc)}, after_kw(s, ")")}

      has_prefix?(s, "(") or has_prefix?(s, "{") ->
        {:error, err(s, "a pattern is one level")}

      true ->
        with {:ok, name, rest} <- pat_name(s) do
          rest = skip(rest)

          cond do
            has_prefix?(rest, ",") ->
              parse_pair_names(after_kw(rest, ","), [name | acc])

            has_prefix?(rest, ")") ->
              {:ok, {:pair, Enum.reverse([name | acc])}, after_kw(rest, ")")}

            has_prefix?(rest, "(") or has_prefix?(rest, "{") ->
              {:error, err(rest, "a pattern is one level")}

            true ->
              {:error, err(rest, "expected , or )")}
          end
        end
    end
  end

  # Field name, then the binder. Duplicate fields are the checker's refusal.
  defp parse_rec_pat(s) do
    with {:ok, rest} <- tok(s, "{"),
         {:ok, bs, rest} <- parse_rec_binds(skip(rest), []) do
      {:ok, {:rec, bs}, rest}
    end
  end

  defp parse_rec_binds(s, acc) do
    s = skip(s)

    if has_prefix?(s, "}") do
      {:ok, Enum.reverse(acc), after_kw(s, "}")}
    else
      with {:ok, field, rest} <- ident(s),
           {:ok, rest} <- field_eq(skip(rest)) do
        rest = skip(rest)

        cond do
          has_prefix?(rest, "(") or has_prefix?(rest, "{") ->
            {:error, err(rest, "a pattern is one level")}

          true ->
            with {:ok, binder, rest} <- pat_name(rest),
                 {:ok, more, rest} <- field_sep(skip(rest)) do
              pair = {field, binder}

              case more do
                :end -> {:ok, Enum.reverse([pair | acc]), rest}
                :next -> parse_rec_binds(rest, [pair | acc])
              end
            end
        end
      end
    end
  end

  defp pat_name(s) do
    case ident(s) do
      {:ok, name, rest} ->
        if proc_word?(name) or reserved_session?(name) or decl_word?(name) do
          {:error, err(s, "expected a name")}
        else
          {:ok, String.to_atom(name), rest}
        end

      _ ->
        {:error, err(s, "expected a name")}
    end
  end

  # Binders are names, innermost last. A process keyword is not a field.
  defp parse_proc_binders(s) do
    s = skip(s)

    if has_prefix?(s, "=>") do
      {:ok, [], s}
    else
      case ident(s) do
        {:ok, x, rest} ->
          if proc_word?(x) or reserved_session?(x) or decl_word?(x) do
            {:error, err(s, "expected =>")}
          else
            with {:ok, xs, rest} <- parse_proc_binders(rest) do
              {:ok, [x | xs], rest}
            end
          end

        _ ->
          {:error, err(s, "expected =>")}
      end
    end
  end

  defp proc_start?(s) do
    s = skip(s)

    cond do
      Enum.any?(Words.proc_start_words(), &word_kw?(s, &1)) ->
        true

      has_prefix?(s, "(") ->
        true

      ident_start?(s) ->
        case ident(s) do
          {:ok, name, _} -> not reserved_session?(name) and not decl_word?(name)
          _ -> false
        end

      true ->
        false
    end
  end

  defp decl_word?(name), do: Words.decl_word?(name)

  # A payload type. `Nat`, `Bit`, and `Unit` are those types. A name is
  # a declared data type, applied to the payload types written after it.
  # `*` is a pair, and a pair is a tuple. `{ name : type }` is a record,
  # and a record is a map whose keys are fixed in that order. A key
  # chosen at run time is not a type.
  defp parse_pay(s, bound \\ MapSet.new()) do
    with {:ok, ty, rest} <- parse_pay_atom(skip(s), bound) do
      parse_pay_rest(ty, rest, bound)
    end
  end

  # A component whose type is not known here (a constructor, a bound
  # name) makes the whole pair or record unknown. The checker reads the
  # value against the protocol type.
  defp ann_pay(ty) do
    if known_pay?(ty), do: ty, else: :unknown
  end

  defp known_pay?(:nat), do: true
  defp known_pay?(:bit), do: true
  defp known_pay?(:unit), do: true
  defp known_pay?({:pair, a, b}), do: known_pay?(a) and known_pay?(b)

  defp known_pay?({:rec, fields}) when is_list(fields),
    do: Enum.all?(fields, fn {_, t} -> known_pay?(t) end)

  defp known_pay?({:vec, elem, _}), do: known_pay?(elem)
  defp known_pay?({:dat, _, _}), do: true
  defp known_pay?(_), do: false

  # `*` is the payload pair. `×` is the same operator.
  defp pair_tok?(s) do
    Enum.any?(Words.times_words(), fn
      "*" -> has_prefix?(s, "*") and not has_prefix?(s, "**")
      word -> has_prefix?(s, word)
    end)
  end

  defp drop_pair(s) do
    if has_prefix?(s, "×"), do: after_kw(s, "×"), else: after_kw(s, "*")
  end

  defp parse_pay_rest(ty, s, bound) do
    s = skip(s)

    if pair_tok?(s) do
      with {:ok, right, rest} <- parse_pay(drop_pair(s), bound) do
        {:ok, {:pair, ty, right}, rest}
      end
    else
      {:ok, ty, s}
    end
  end

  defp parse_pay_atom(s, bound) do
    s = skip(s)

    cond do
      word_kw?(s, "Nat") -> {:ok, :nat, after_kw(s, "Nat")}
      word_kw?(s, "Bit") -> {:ok, :bit, after_kw(s, "Bit")}
      word_kw?(s, "Unit") -> {:ok, :unit, after_kw(s, "Unit")}
      word_kw?(s, "Vec") -> parse_vec(s, bound)
      has_prefix?(s, "(") -> parse_paren(s, fn body -> parse_pay(body, bound) end)
      has_prefix?(s, "{") -> parse_pay_rec(s, bound)
      ident_start?(s) and not pay_ends?(s, bound) -> parse_dat(s, bound)
      true -> {:error, err(s, "expected a payload")}
    end
  end

  # `Maybe Nat` is that data type applied to `Nat`. An argument stops
  # where `pay_ends?/2` says the next token begins something else:
  # `send Bool end` stops before `end`, and `send Bool X` leaves the
  # recursion variable as the continuation.
  defp parse_dat(s, bound) do
    with {:ok, name, rest} <- ident(s),
         {:ok, args, rest} <- take_pay_args(rest, [], bound) do
      {:ok, {:dat, name, args}, rest}
    end
  end

  defp take_pay_args(s, acc, bound) do
    s = skip(s)

    if pay_arg?(s, bound) do
      case parse_pay_atom(s, bound) do
        {:ok, ty, rest} -> take_pay_args(rest, [ty | acc], bound)
        _ -> {:ok, Enum.reverse(acc), s}
      end
    else
      {:ok, Enum.reverse(acc), s}
    end
  end

  defp pay_arg?(s, bound) do
    s = skip(s)

    cond do
      pay_ends?(s, bound) ->
        false

      word_kw?(s, "Nat") or word_kw?(s, "Bit") or word_kw?(s, "Unit") or word_kw?(s, "Vec") ->
        true

      has_prefix?(s, "(") or has_prefix?(s, "{") ->
        true

      ident_start?(s) ->
        true

      true ->
        false
    end
  end

  # The next token begins something other than a payload argument.
  # Declaration words and entry forms, a role continuation (`name ->`,
  # `name chooses`, `name:`), a protocol word, a talk word (`over`,
  # `say`, `offer`), a choice closer, a closer (`)` or `}`), or a
  # recursion variable in scope. `(` and `{` still open a payload.
  defp pay_ends?(s, bound) do
    s = skip(s)

    cond do
      s == "" ->
        true

      has_prefix?(s, ")") or has_prefix?(s, "}") ->
        true

      choice_closer?(s) ->
        true

      decl_boundary?(s) ->
        true

      pay_stop?(s) ->
        true

      talk_word?(s) ->
        true

      role_cont?(s) ->
        true

      true ->
        bound_var?(s, bound)
    end
  end

  # A declaration word, or the form that starts a book entry. A bare
  # `place` or `relay` is included, so a payload does not take it.
  defp decl_boundary?(s) do
    s = skip(s)
    choreo_boundary?(s) or decl_word_at?(s)
  end

  defp decl_word_at?(s) do
    case ident(skip(s)) do
      {:ok, name, _} -> decl_word?(name)
      _ -> false
    end
  end

  defp talk_word?(s) do
    Enum.any?(Words.talk_stop_words(), &word_kw?(s, &1))
  end

  defp bound_var?(s, bound) do
    case ident(skip(s)) do
      {:ok, name, _} -> MapSet.member?(bound, name)
      _ -> false
    end
  end

  defp pay_stop?(s) do
    Enum.any?(Words.pay_stop_words(), &word_kw?(s, &1))
  end

  # `Vec Nat n` and `Vec Nat 2`. The length is a numeral or a name.
  # A successor, a missing length, or a token that ends a payload is
  # not a length. A recursion variable is the continuation.
  defp parse_vec(s, bound) do
    with {:ok, rest} <- kw(s, "Vec"),
         {:ok, elem, rest} <- parse_pay_atom(skip(rest), bound) do
      rest = skip(rest)

      cond do
        number?(rest) ->
          {digits, rest} = take_digits(rest, "")
          {:ok, {:vec, elem, {:lit, String.to_integer(digits)}}, rest}

        ident_start?(rest) and not pay_ends?(rest, bound) ->
          case ident(rest) do
            {:ok, name, rest} -> {:ok, {:vec, elem, {:var, String.to_atom(name)}}, rest}
            err -> err
          end

        true ->
          {:error, err(rest, "expected a vector length")}
      end
    end
  end

  defp parse_pay_rec(s, bound) do
    with {:ok, rest} <- tok(s, "{"),
         {:ok, fields, rest} <- parse_pay_fields(skip(rest), [], bound) do
      {:ok, {:rec, fields}, rest}
    end
  end

  defp parse_pay_fields(s, acc, bound) do
    s = skip(s)

    if has_prefix?(s, "}") do
      {:ok, Enum.reverse(acc), after_kw(s, "}")}
    else
      with {:ok, name, rest} <- ident(s),
           {:ok, rest} <- tok(skip(rest), ":"),
           {:ok, ty, rest} <- parse_pay(skip(rest), bound),
           :ok <- fresh_field(name, acc, s),
           {:ok, more, rest} <- field_sep(skip(rest)) do
        case more do
          :end -> {:ok, Enum.reverse([{name, ty} | acc]), rest}
          :next -> parse_pay_fields(rest, [{name, ty} | acc], bound)
        end
      end
    end
  end

  # A payload value. A numeral is a nat. `tt` is unit. `b0` and `b1`
  # are bits. `(v, w)` is a pair. `{ name = v }` is a record. A name
  # with arguments is a constructor (`just 0`, `node leaf leaf`). A
  # name alone is a variable or a nullary constructor. The type is the
  # type of that value. `get` names a type and does not bind.
  defp parse_pval(s, bound) do
    parse_pval_atom(skip(s), bound)
  end

  defp parse_pval_atom(s, bound) do
    s = skip(s)

    cond do
      number?(s) ->
        parse_nat_val(s)

      word_kw?(s, "tt") ->
        {:ok, {:unit, :tt}, after_kw(s, "tt")}

      word_kw?(s, "b0") ->
        {:ok, {:bit, :b0}, after_kw(s, "b0")}

      word_kw?(s, "b1") ->
        {:ok, {:bit, :b1}, after_kw(s, "b1")}

      word_kw?(s, "rep") ->
        parse_rep(s, bound)

      has_prefix?(s, "(") ->
        parse_pval_paren(s, bound)

      has_prefix?(s, "{") ->
        parse_val_rec(s, bound)

      ident_start?(s) ->
        # A name with no arguments is a variable or a nullary constructor.
        # The binding wins; the checker decides which. Arguments make it
        # a constructor. A process keyword is not a value. A recursion
        # variable is the continuation, so it is not an argument.
        case ident(s) do
          {:ok, name, rest} ->
            if proc_word?(name) do
              {:error, err(s, "expected a value")}
            else
              case take_val_args(rest, [], bound) do
                {:ok, [], rest} -> {:ok, {:unknown, {:var, String.to_atom(name)}}, rest}
                {:ok, args, rest} -> {:ok, {:unknown, {:con, name, args}}, rest}
              end
            end

          err ->
            err
        end

      true ->
        {:error, err(s, "expected a value")}
    end
  end

  defp ident_start?(<<c, _::binary>>) when c in ?a..?z or c in ?A..?Z or c == ?_, do: true
  defp ident_start?(_), do: false

  # An argument is one value: a name does not take arguments of its own.
  # `node leaf leaf` is `node` applied to `leaf` and `leaf`.
  # `rep n 0` keeps `n` and `0` as two operands. A nested application
  # is parenthesized: `cons 0 (cons 0 nil)`.
  defp take_val_args(s, acc, bound) do
    s = skip(s)

    if val_arg?(s, bound) do
      case parse_pval_atomic(s, bound) do
        {:ok, {_ty, val}, rest} -> take_val_args(rest, [val | acc], bound)
        _ -> {:ok, Enum.reverse(acc), s}
      end
    else
      {:ok, Enum.reverse(acc), s}
    end
  end

  defp parse_pval_atomic(s, bound) do
    s = skip(s)

    cond do
      number?(s) ->
        parse_nat_val(s)

      word_kw?(s, "tt") ->
        {:ok, {:unit, :tt}, after_kw(s, "tt")}

      word_kw?(s, "b0") ->
        {:ok, {:bit, :b0}, after_kw(s, "b0")}

      word_kw?(s, "b1") ->
        {:ok, {:bit, :b1}, after_kw(s, "b1")}

      word_kw?(s, "rep") ->
        parse_rep(s, bound)

      has_prefix?(s, "(") ->
        parse_pval_paren(s, bound)

      has_prefix?(s, "{") ->
        parse_val_rec(s, bound)

      ident_start?(s) ->
        case ident(s) do
          {:ok, name, rest} ->
            if proc_word?(name) do
              {:error, err(s, "expected a value")}
            else
              {:ok, {:unknown, {:var, String.to_atom(name)}}, rest}
            end

          err ->
            err
        end

      true ->
        {:error, err(s, "expected a value")}
    end
  end

  defp val_arg?(s, bound) do
    s = skip(s)

    cond do
      number?(s) or word_kw?(s, "tt") or word_kw?(s, "b0") or word_kw?(s, "b1") or
          word_kw?(s, "rep") ->
        true

      has_prefix?(s, "(") or has_prefix?(s, "{") ->
        true

      ident_start?(s) ->
        case ident(s) do
          {:ok, name, _} ->
            not proc_word?(name) and not decl_word?(name) and not MapSet.member?(bound, name)

          _ ->
            false
        end

      true ->
        false
    end
  end

  defp proc_word?(name), do: Words.proc_word?(name)

  defp number?(<<c, _::binary>>) when c in ?0..?9, do: true
  defp number?(_), do: false

  # The token `0` stays the constructor. Any longer digit run is a closed
  # numeral, so a word equation can name a residue without a successor chain.
  defp parse_nat_literal(s) do
    {digits, rest} = take_digits(s, "")

    if digits == "0" do
      leaf(s, :ze, rest)
    else
      leaf(s, {:nat, String.to_integer(digits)}, rest)
    end
  end

  defp parse_nat_val(s) do
    {digits, rest} = take_digits(s, "")
    {:ok, {:nat, {:nat, String.to_integer(digits)}}, rest}
  end

  # `rep n 0` is a vector of that length. The length is a numeral or a name.
  defp parse_rep(s, bound) do
    with {:ok, rest} <- kw(s, "rep"),
         {:ok, {_ity, ix}, rest} <- parse_pval_atomic(skip(rest), bound),
         {:ok, {ety, elem}, rest} <- parse_pval_atomic(skip(rest), bound),
         {:ok, ixexp} <- length_exp(ix, s) do
      {:ok, {{:vec, ety, ixexp}, {:rep, ix, elem}}, rest}
    end
  end

  defp length_exp({:nat, n}, _s) when is_integer(n) and n >= 0, do: {:ok, {:lit, n}}
  defp length_exp({:var, name}, _s), do: {:ok, {:var, name}}
  defp length_exp(_ix, s), do: {:error, err(s, "vector length is not a nat")}

  defp take_digits(<<c, r::binary>>, acc) when c in ?0..?9, do: take_digits(r, acc <> <<c>>)
  defp take_digits(s, acc), do: {acc, s}

  defp parse_pval_paren(s, bound) do
    with {:ok, rest} <- tok(s, "("),
         {:ok, {ty, val}, rest} <- parse_pval(skip(rest), bound) do
      rest = skip(rest)

      cond do
        has_prefix?(rest, ",") ->
          with {:ok, {ty2, val2}, rest} <- parse_pval(after_kw(rest, ","), bound),
               {:ok, rest} <- tok(skip(rest), ")") do
            {:ok, {ann_pay({:pair, ty, ty2}), {:tup, val, val2}}, rest}
          end

        has_prefix?(rest, ")") ->
          {:ok, {ty, val}, after_kw(rest, ")")}

        true ->
          {:error, err(rest, "expected , or )")}
      end
    end
  end

  defp parse_val_rec(s, bound) do
    with {:ok, rest} <- tok(s, "{"),
         {:ok, fields, rest} <- parse_val_fields(skip(rest), [], bound) do
      tys = Enum.map(fields, fn {name, ty, _} -> {name, ty} end)
      vals = Enum.map(fields, fn {name, _, val} -> {name, val} end)
      {:ok, {ann_pay({:rec, tys}), {:rec, vals}}, rest}
    end
  end

  defp parse_val_fields(s, acc, bound) do
    s = skip(s)

    if has_prefix?(s, "}") do
      {:ok, Enum.reverse(acc), after_kw(s, "}")}
    else
      with {:ok, name, rest} <- ident(s),
           {:ok, rest} <- field_eq(skip(rest)),
           {:ok, {ty, val}, rest} <- parse_pval(skip(rest), bound),
           :ok <- fresh_field(name, acc, s),
           {:ok, more, rest} <- field_sep(skip(rest)) do
        case more do
          :end -> {:ok, Enum.reverse([{name, ty, val} | acc]), rest}
          :next -> parse_val_fields(rest, [{name, ty, val} | acc], bound)
        end
      end
    end
  end

  defp field_sep(s) do
    cond do
      has_prefix?(s, ",") -> {:ok, :next, after_kw(s, ",")}
      has_prefix?(s, "}") -> {:ok, :end, after_kw(s, "}")}
      true -> {:error, err(s, "expected , or }")}
    end
  end

  defp field_eq(s) do
    if has_prefix?(s, "=") and not has_prefix?(s, "==") and not has_prefix?(s, "=>") do
      {:ok, after_kw(s, "=")}
    else
      {:error, err(s, "expected =")}
    end
  end

  defp fresh_field(name, acc, s) do
    if Enum.any?(acc, fn
         {n, _, _} -> n == name
         {n, _} -> n == name
       end) do
      {:error, err(s, "duplicate field #{name}")}
    else
      :ok
    end
  end

  defp parse_paren(s, parse) do
    with {:ok, rest} <- tok(s, "("),
         {:ok, x, rest} <- parse.(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ")") do
      {:ok, x, rest}
    end
  end

  # `unboxed` is a keyword only as the word before `data`. A constructor
  # or a definition may still be named `unboxed`. The spelling is built
  # here so it is not a lexicon keyword, which would be a keyword everywhere.
  defp data_start?(s), do: unboxed_data?(s) or word_kw?(s, "data")

  defp unboxed_data?(s) do
    s = skip(s)
    unboxed_word?(s) and word_kw?(skip(after_kw(s, unboxed_spelling())), "data")
  end

  defp unboxed_word?(s) do
    w = unboxed_spelling()
    has_prefix?(s, w) and not ident_continue?(s, w)
  end

  defp unboxed_spelling, do: "un" <> "boxed"

  defp take_unboxed(s) do
    if unboxed_data?(s) do
      {true, after_kw(skip(s), unboxed_spelling())}
    else
      {false, s}
    end
  end

  # Parameters before `:`. Index telescope after `:` before Type.
  defp parse_data(s) do
    loc = here(s)
    {unboxed, s} = take_unboxed(s)

    with {:ok, rest} <- kw(s, "data"),
         {:ok, name, rest} <- ident(skip(rest)),
         {:ok, params, rest} <- parse_param_binders(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":"),
         {:ok, sort, rest} <- parse_term(skip(rest), 0),
         {:ok, indices} <- peel_indices(sort),
         {:ok, rest} <- kw(skip(rest), "where"),
         {:ok, ctors, rest} <- parse_ctors(skip(rest), []) do
      row = %{kind: :data, name: name, params: params, indices: indices, ctors: ctors, loc: loc}
      row = if unboxed, do: Map.put(row, :unboxed, true), else: row
      {:ok, row, rest}
    end
  end

  defp quotient_start?(s), do: word_kw?(s, "quotient")

  # `quotient name (p : P) ... :=` or `quotient name (p : P) ... :` is a
  # book entry. `def quotient`, `quotient : Box`, and a multi-line argument
  # `f\n  quotient` are not.
  defp quotient_entry?(s) do
    if word_kw?(s, "quotient") do
      rest = s |> after_kw("quotient") |> skip()

      case ident(rest) do
        {:ok, _, rest} ->
          case without_span(fn -> parse_param_binders(skip(rest)) end) do
            {:ok, _, rest} ->
              rest = skip(rest)
              has_prefix?(rest, ":") and not has_prefix?(rest, "::")

            _ ->
              false
          end

        _ ->
          false
      end
    else
      false
    end
  end

  # Two surface quotient presentations:
  #   Form A: `quotient Name (p1 : P1) ... := Carrier / Rel`
  #   Form B: `quotient Name (p1 : P1) ... : Type where ...`
  defp parse_quotient(s) do
    loc = here(s)
    start_off = byte_off(s)

    with {:ok, rest} <- kw(s, "quotient"),
         {:ok, name, rest} <- ident(skip(rest)),
         {:ok, params, rest} <- parse_param_binders(skip(rest)) do
      rest = skip(rest)

      cond do
        has_prefix?(rest, ":=") ->
          parse_set_quotient(name, params, loc, start_off, rest)

        has_prefix?(rest, ":") ->
          parse_algebraic_quotient(name, params, loc, start_off, rest)

        true ->
          {:error, err(rest, "expected := Carrier / Rel or : Type where")}
      end
    end
  end

  defp parse_set_quotient(name, params, loc, start_off, s) do
    with {:ok, rest} <- tok(s, ":="),
         {:ok, carrier, rest} <- parse_term(skip(rest), 0),
         {:ok, rest} <- slash_tok(skip(rest)),
         {:ok, rel, rest} <- parse_term(skip(rest), 0) do
      extent = {start_off, byte_off(rest)}

      case Muro.Quotient.expand_set_quotient(name, params, carrier, rel, loc, extent) do
        {:ok, decls} -> {:ok, decls, rest}
        {:error, eloc, msg} -> {:error, "#{elem(eloc, 0)}:#{elem(eloc, 1)}: #{msg}"}
      end
    end
  end

  defp slash_tok("/" <> rest), do: {:ok, rest}
  defp slash_tok(s), do: {:error, err(s, "expected / after quotient carrier")}

  defp parse_algebraic_quotient(name, params, loc, start_off, s) do
    with {:ok, rest} <- tok(s, ":"),
         {:ok, sort, rest} <- parse_term(skip(rest), 0),
         :ok <-
           if(sort == :typ,
             do: :ok,
             else: {:error, err(rest, "a quotient sort must be Type")}
           ),
         {:ok, rest} <- kw(skip(rest), "where"),
         {:ok, clauses, rest} <- parse_quotient_clauses(skip(rest), []) do
      extent = {start_off, byte_off(rest)}

      case Muro.Quotient.expand_algebraic_quotient(name, params, clauses, loc, extent) do
        {:ok, decls} -> {:ok, decls, rest}
        {:error, eloc, msg} -> {:error, "#{elem(eloc, 0)}:#{elem(eloc, 1)}: #{msg}"}
      end
    end
  end

  defp parse_quotient_clauses(s, acc) do
    s = skip(s)

    cond do
      s == "" or choreo_boundary?(s) ->
        {:ok, Enum.reverse(acc), s}

      true ->
        clause_start = byte_off(s)

        s_after_bar =
          if has_prefix?(s, "|") and not has_prefix?(s, "||") do
            skip(binary_part(s, 1, byte_size(s) - 1))
          else
            s
          end

        cloc = here(s_after_bar)

        with {:ok, cname, rest} <- ident(s_after_bar),
             {:ok, rest} <- tok(skip(rest), ":"),
             {:ok, ty, bounds, rest} <- parse_ctor_type(skip(rest)),
             :ok <-
               if(bounds == %{},
                 do: :ok,
                 else: {:error, err(rest, "quotient constructors do not take nat bounds")}
               ),
             {:ok, doc, rest} <- parse_ctor_doc(rest) do
          clause =
            %{
              name: cname,
              type: ty,
              loc: cloc,
              extent: {clause_start, byte_off(rest)}
            }
            |> put_surface_doc(doc)

          parse_quotient_clauses(rest, [clause | acc])
        end
    end
  end

  defp peel_indices(:typ), do: {:ok, []}

  defp peel_indices({:pi, q, a, x, b}) do
    with {:ok, rest} <- peel_indices(b), do: {:ok, [{q, x, a} | rest]}
  end

  defp peel_indices(_), do: {:error, "data sort must end in Type"}

  defp parse_param_binders(s) do
    s = skip(s)

    if has_prefix?(s, "(") do
      with {:ok, b, rest} <- parse_binder(s),
           {:ok, bs, rest} <- parse_param_binders(rest) do
        {:ok, [b | bs], rest}
      end
    else
      {:ok, [], s}
    end
  end

  defp parse_ctors(s, acc) do
    s = skip(s)

    cond do
      s == "" or choreo_boundary?(s) ->
        {:ok, Enum.reverse(acc), s}

      true ->
        with {:ok, cname, rest} <- ident(s),
             {:ok, rest} <- tok(skip(rest), ":"),
             {:ok, ty, bounds, rest} <- parse_ctor_type(skip(rest)),
             {:ok, doc, rest} <- parse_ctor_doc(rest) do
          ctor = %{name: cname, type: ty}
          ctor = if bounds == %{}, do: ctor, else: Map.put(ctor, :bounds, bounds)
          parse_ctors(rest, [put_surface_doc(ctor, doc) | acc])
        end
    end
  end

  # A constructor telescope. `(slot : Nat) {slot ≤ 3}` is a nat field
  # whose split is `0` … `3`. The bound is not part of the core type.
  # The right side is a numeral, and the left side is that field.
  defp parse_ctor_type(s) do
    Process.put(@ctor_doc_key, true)

    try do
      parse_ctor_pis(skip(s), %{})
    after
      Process.delete(@ctor_doc_key)
    end
  end

  # `doc "` after the type. A second one is refused at that word. A
  # constructor named `doc` on the next line is not a second doc.
  defp parse_ctor_doc(s) do
    s = skip(s)

    if doc_lit?(s) do
      with {:ok, text, rest} <- take_doc(s) do
        rest = skip(rest)

        if doc_lit?(rest) do
          {:error, err(rest, "a constructor has one doc")}
        else
          {:ok, text, rest}
        end
      end
    else
      {:ok, nil, s}
    end
  end

  defp put_surface_doc(row, text) when is_binary(text), do: Map.put(row, :doc, text)
  defp put_surface_doc(row, _), do: row

  # The whole word `doc` followed by a string. `document` is not one,
  # and neither is `doc` with no quote.
  defp doc_lit?(s) do
    s = skip(s)
    word_kw?(s, "doc") and has_prefix?(skip(after_kw(s, "doc")), "\"")
  end

  defp ctor_doc_boundary?(s) do
    Process.get(@ctor_doc_key) == true and doc_lit?(s)
  end

  defp take_doc(s) do
    at = s |> skip() |> after_kw("doc") |> skip()
    "\"" <> body = at

    case read_doc_string(body, []) do
      {:ok, bin, rest} -> {:ok, bin, rest}
      {:error, msg, here} -> {:error, err(here, msg)}
    end
  end

  # A doc is one line. `#{` is refused. A line break is LF, CR, NEL
  # (U+0085), U+2028, or U+2029, raw or as any spelling of `\u{…}`.
  # `\n` is that break, not a character. Every other core escape is
  # kept, including tab and `\u{0}`: a core string keeps those scalars,
  # and this reader uses that set. A core string is not this reader.
  defp read_doc_string("\"" <> rest, acc), do: {:ok, finish_string(acc), rest}
  defp read_doc_string("\n" <> _ = s, _acc), do: {:error, "a doc is one line", s}
  defp read_doc_string("\r" <> _ = s, _acc), do: {:error, "a doc is one line", s}
  defp read_doc_string("", _acc), do: {:error, "unclosed string", ""}

  defp read_doc_string(<<?#, ?{, _::binary>> = s, _acc),
    do: {:error, "a doc has no interpolation", s}

  defp read_doc_string("\\" <> _ = s, acc), do: read_doc_escape(s, acc)

  defp read_doc_string(<<c::utf8, rest::binary>> = s, acc) do
    if doc_line_break?(c) do
      {:error, "a doc is one line", s}
    else
      read_doc_string(rest, [c | acc])
    end
  end

  defp read_doc_string(s, _acc), do: {:error, "bad string", s}

  defp read_doc_escape("\\\\" <> rest, acc), do: read_doc_string(rest, [?\\ | acc])
  defp read_doc_escape("\\\"" <> rest, acc), do: read_doc_string(rest, [?" | acc])
  defp read_doc_escape("\\n" <> _ = s, _acc), do: {:error, "a doc is one line", s}
  defp read_doc_escape("\\u{" <> rest = s, acc), do: read_doc_scalar(rest, acc, s)
  defp read_doc_escape(s, _acc), do: {:error, "bad escape", s}

  defp read_doc_scalar(s, acc, start) do
    case take_hex(s, 0, 0) do
      {:ok, n, k, rest} when k > 0 -> close_doc_scalar(rest, n, acc, start)
      _ -> {:error, "bad unicode scalar", s}
    end
  end

  defp close_doc_scalar("}" <> rest, n, acc, start) do
    cond do
      doc_line_break?(n) -> {:error, "a doc is one line", start}
      scalar?(n) -> read_doc_string(rest, [n | acc])
      true -> {:error, "bad unicode scalar", rest}
    end
  end

  defp close_doc_scalar(<<c, _::binary>> = s, _n, _acc, _start)
       when c in ?0..?9 or c in ?a..?f or c in ?A..?F,
       do: {:error, "bad unicode scalar", s}

  defp close_doc_scalar(s, _n, _acc, _start), do: {:error, "unclosed unicode escape", s}

  # Unicode newline characters (Standard, chapter 5.8). The check is the
  # decoded code point, so `\u{a}` and `\u{000A}` are the same refusal.
  defp doc_line_break?(n) when n in [0x0A, 0x0D, 0x85, 0x2028, 0x2029], do: true
  defp doc_line_break?(_), do: false

  defp parse_ctor_pis(s, bounds) do
    s = skip(s)

    # `(slot : Nat)` and `Π (slot : Nat)` are field binders. A parenthesis
    # that only groups a type, `(Nat → Nat)`, stays a term.
    if named_telescope?(s) do
      rest = eat_kw(s, Words.pi_words())

      with {:ok, {q, x, a}, rest} <- parse_binder(rest),
           {:ok, bounds, rest} <- take_field_bound(skip(rest), x, a, bounds),
           {:ok, rest} <- either_tok(skip(rest), Words.arrow_words()),
           {:ok, body, bounds, rest} <- parse_ctor_pis(rest, bounds) do
        {:ok, {:pi, q, a, x, body}, bounds, rest}
      end
    else
      with {:ok, ty, rest} <- parse_term(s, 0), do: {:ok, ty, bounds, rest}
    end
  end

  defp named_telescope?(s) do
    s = skip(s)

    cond do
      Enum.any?(Words.pi_words(), &word_kw?(s, &1)) -> true
      has_prefix?(s, "(") -> binder_shape?(after_kw(s, "("))
      true -> false
    end
  end

  defp binder_shape?(s) do
    case parse_qty(skip(s)) do
      {:ok, _, rest} ->
        case ident(skip(rest)) do
          {:ok, _, rest} -> has_prefix?(skip(rest), ":")
          _ -> false
        end

      _ ->
        false
    end
  end

  defp take_field_bound(s, field, domain, bounds) do
    if has_prefix?(skip(s), "{") do
      with {:ok, n, rest} <- field_bound(s, field, domain) do
        {:ok, Map.put(bounds, field, n), rest}
      end
    else
      {:ok, bounds, s}
    end
  end

  defp field_bound(s, field, domain) do
    with {:ok, rest} <- tok(skip(s), "{"),
         {:ok, left, rest} <- ident(skip(rest)),
         {:ok, rest} <- either_tok(skip(rest), Words.le_words()),
         {:ok, n, rest} <- field_numeral(skip(rest)),
         {:ok, rest} <- tok(skip(rest), "}") do
      cond do
        left != field ->
          {:error, err(s, "a field bound is a numeral")}

        domain != :nat ->
          {:error, err(s, "a field bound is on a nat")}

        true ->
          {:ok, n, rest}
      end
    else
      _ -> {:error, err(s, "a field bound is a numeral")}
    end
  end

  defp field_numeral(s) do
    if number?(s) do
      {digits, rest} = take_digits(s, "")

      if digits == "0" or not String.starts_with?(digits, "0") do
        {:ok, String.to_integer(digits), rest}
      else
        {:error, err(s, "a field bound is a numeral")}
      end
    else
      {:error, err(s, "a field bound is a numeral")}
    end
  end

  # `def name : run|spec|evidence …` is a core definition.
  # `def name : (s : session) ⊸ …` is an endpoint function. The type
  # starts with `(`, which a tagged definition does not.
  defp axiom_start?(s), do: word_kw?(s, "axiom")

  # A type and no body. The checker requires the evidence tag.
  defp parse_axiom(s) do
    loc = here(s)

    with {:ok, rest} <- kw(s, "axiom"),
         {:ok, name, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":"),
         {:ok, tag, rest} <- parse_mode(skip(rest)),
         {:ok, ty, type_span, rest} <- parse_body_term(skip(rest)) do
      base = %{
        kind: :axiom,
        name: name,
        type: ty,
        loc: loc,
        type_span: type_span
      }

      {:ok, Map.merge(base, tag), rest}
    end
  end

  defp parse_def(s) do
    loc = here(s)

    with {:ok, rest} <- kw(s, "def"),
         {:ok, name, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":") do
      rest = skip(rest)

      if has_prefix?(rest, "("),
        do: parse_relay(loc, name, rest),
        else: parse_tagged_def(loc, name, rest)
    end
  end

  defp parse_tagged_def(loc, name, s) do
    with {:ok, tag, rest} <- parse_mode(s),
         {:ok, ty, type_span, rest} <- parse_body_term(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":="),
         {:ok, body, span, rest} <- parse_body_term(skip(rest)) do
      base = %{
        name: name,
        type: ty,
        body: body,
        loc: loc,
        type_span: type_span,
        body_span: span
      }

      {:ok, Map.merge(base, tag), rest}
    end
  end

  # Evidence. The arrow's multiplicity is the binder's obligation.
  # `⊸` (`-o`) accepts or returns a linear endpoint. `→` is affine.
  defp parse_relay(loc, name, s) do
    with {:ok, ty, rest} <- parse_etype(s, :aff),
         {:ok, rest} <- tok(skip(rest), ":="),
         {:ok, body, rest} <- parse_eterm(skip(rest)) do
      {:ok, %{kind: :relay, name: name, mode: :evidence, type: ty, body: body, loc: loc}, rest}
    end
  end

  # A bare session name takes `bare`. `done` is the meeting, not a session.
  defp parse_etype(s, bare) do
    s = skip(s)

    cond do
      has_prefix?(s, "(") ->
        with {:ok, _x, sess, rest} <- parse_ebinder(s),
             {:ok, q, rest} <- eat_earrow(rest),
             {:ok, cod, rest} <- parse_etype(rest, q) do
          {:ok, {:arr, q, {:sess, q, sess}, cod}, rest}
        end

      word_kw?(s, "done") ->
        {:ok, {:done}, after_kw(s, "done")}

      true ->
        with {:ok, name, rest} <- ident(s) do
          {:ok, {:sess, bare, name}, rest}
        end
    end
  end

  # `+`, `-`, and `%` are term quantities. An endpoint is affine or linear.
  defp parse_ebinder(s) do
    with {:ok, rest} <- tok(skip(s), "(") do
      rest = skip(rest)

      cond do
        has_prefix?(rest, "+") or has_prefix?(rest, "-") or has_prefix?(rest, "%") ->
          {:error, err(rest, "a session endpoint is affine or linear")}

        true ->
          with {:ok, name, rest} <- ident(rest),
               {:ok, rest} <- tok(skip(rest), ":"),
               {:ok, sess, rest} <- ident(skip(rest)),
               {:ok, rest} <- tok(skip(rest), ")") do
            {:ok, name, sess, rest}
          end
      end
    end
  end

  # `λ¹` (`lam1`) is linear. `λ` (`lam`) is affine. The arrow after the
  # binder may be `→` or `⊸`. The multiplicity is the lambda's.
  defp parse_eterm(s) do
    with {:ok, left, rest} <- parse_eatom(skip(s)) do
      parse_eapp(rest, left)
    end
  end

  defp parse_eapp(s, left) do
    s0 = skip(s)

    cond do
      s0 == "" or eboundary?(s0) or not eatom_start?(s0) ->
        {:ok, left, s}

      true ->
        with {:ok, arg, rest} <- parse_eatom(s0) do
          parse_eapp(rest, {:app, left, arg})
        end
    end
  end

  defp parse_eatom(s) do
    s = skip(s)

    cond do
      may_revert_mark?(s) ->
        {:error, err(s, revert_only())}

      may_redeliver_mark?(s) ->
        {:error, err(s, redeliver_only())}

      may_fail_mark?(s) ->
        {:error, err(s, may_fail_only())}

      has_prefix?(s, "(") ->
        with {:ok, rest} <- tok(s, "("),
             {:ok, t, rest} <- parse_eterm(rest),
             {:ok, rest} <- tok(skip(rest), ")") do
          {:ok, t, rest}
        end

      word_kw?(s, "λ¹") || word_kw?(s, "lam1") || word_kw?(s, "λ") || word_kw?(s, "lam") ->
        parse_elam(s)

      word_kw?(s, "dual") ->
        parse_edual(s)

      word_kw?(s, "meet") ->
        parse_emeet(s)

      true ->
        with {:ok, name, rest} <- ident(s) do
          {:ok, {:var, name}, rest}
        end
    end
  end

  defp parse_elam(s) do
    s = skip(s)

    {q, rest} =
      cond do
        word_kw?(s, "λ¹") -> {:lin, after_kw(s, "λ¹")}
        word_kw?(s, "lam1") -> {:lin, after_kw(s, "lam1")}
        word_kw?(s, "λ") -> {:aff, after_kw(s, "λ")}
        word_kw?(s, "lam") -> {:aff, after_kw(s, "lam")}
      end

    with {:ok, name, sess, rest} <- parse_ebinder(rest),
         {:ok, _arrow, rest} <- eat_earrow(rest),
         {:ok, body, rest} <- parse_eterm(rest) do
      {:ok, {:lam, q, name, {:sess, q, sess}, body}, rest}
    end
  end

  defp parse_edual(s) do
    with {:ok, rest} <- kw(s, "dual"),
         {:ok, t, rest} <- parse_eatom(skip(rest)) do
      {:ok, {:dual, t}, rest}
    end
  end

  defp parse_emeet(s) do
    with {:ok, rest} <- kw(s, "meet"),
         {:ok, a, rest} <- parse_eatom(skip(rest)),
         {:ok, b, rest} <- parse_eatom(skip(rest)) do
      {:ok, {:meet, a, b}, rest}
    end
  end

  defp eat_earrow(s) do
    s = skip(s)

    case Enum.find(Words.earrow_forms(), fn {word, _qty} ->
           has_prefix?(s, word) and not (word == "->" and has_prefix?(s, "=>"))
         end) do
      {word, qty} -> {:ok, qty, after_kw(s, word)}
      nil -> {:error, err(s, "expected ⊸")}
    end
  end

  # A following book entry is not an argument. `meet s t` is the term.
  # `meet name :` is the next entry. `motive` and `in` stay term keywords.
  defp eboundary?(s) do
    s = skip(s)
    choreo_boundary?(s) or word_kw?(s, "motive") or word_kw?(s, "in")
  end

  defp eatom_start?(s) do
    s = skip(s)

    cond do
      eboundary?(s) ->
        false

      has_prefix?(s, "(") ->
        true

      word_kw?(s, "λ¹") || word_kw?(s, "lam1") || word_kw?(s, "λ") || word_kw?(s, "lam") ->
        true

      word_kw?(s, "dual") or word_kw?(s, "meet") ->
        true

      true ->
        case s do
          <<c, _::binary>> when c in ?a..?z or c in ?A..?Z or c == ?_ -> true
          _ -> false
        end
    end
  end

  # tag ::= "run" "internal"? | "spec" | "evidence"
  defp parse_mode(s) do
    s = skip(s)

    cond do
      word_kw?(s, "spec") ->
        {:ok, %{mode: :spec}, after_kw(s, "spec")}

      word_kw?(s, "evidence") ->
        {:ok, %{mode: :evidence}, after_kw(s, "evidence")}

      word_kw?(s, "run") ->
        rest = after_kw(s, "run")
        rest_s = skip(rest)

        if word_kw?(rest_s, "internal") do
          {:ok, %{mode: :run, export: false}, after_kw(rest_s, "internal")}
        else
          {:ok, %{mode: :run, export: true}, rest}
        end

      true ->
        {:error, "expected run, run internal, spec, or evidence"}
    end
  end

  # A different first byte is not this keyword. The parse asks this of
  # many words at each book boundary, and the miss is the common case.
  defp word_kw?(<<c, _::binary>> = s, <<c, _::binary>> = w) do
    has_prefix?(s, w) and not ident_continue?(s, w)
  end

  defp word_kw?(s, w) when is_binary(s) and is_binary(w), do: false

  defp ident_continue?(s, w) do
    rest = after_kw(s, w)
    rest != "" and ident_char?(rest) and not String.starts_with?(rest, "->")
  end

  # Pratt-ish: apps are juxtaposition, arrows bind looser via Π/λ.
  defp parse_term(s, min_bp) do
    s = skip(s)

    with {:ok, left, rest} <- parse_atom(s) do
      parse_infix(rest, left, min_bp, here(s))
    end
  end

  defp parse_infix(s, left, min_bp, start_loc) do
    s0 = skip(s)

    cond do
      infix_done?(s0) ->
        {:ok, left, s}

      arrow_tok?(s0) and min_bp <= 5 ->
        with {:ok, rest} <- eat_arrow(s0),
             {:ok, right, rest} <- parse_term(skip(rest), 5) do
          push_span(start_loc, 2)
          parse_infix(rest, {:pi, :affine, left, "_", right}, min_bp, start_loc)
        end

      times_tok?(s0) and min_bp <= 15 ->
        with {:ok, rest} <- eat_times(s0),
             {:ok, right, rest} <- parse_term(skip(rest), 16) do
          push_span(start_loc, 2)
          parse_infix(rest, {:prod, left, right}, min_bp, start_loc)
        end

      sum_tok?(s0) and min_bp <= 12 ->
        with {:ok, rest} <- eat_sum(s0),
             {:ok, right, rest} <- parse_term(skip(rest), 13) do
          finish_bin_app(start_loc, here(s0), "Either", left, right, rest, min_bp)
        end

      cons_tok?(s0) and min_bp <= 18 ->
        with {:ok, rest} <- eat_cons(s0),
             {:ok, right, rest} <- parse_term(skip(rest), 18) do
          finish_bin_app(start_loc, here(s0), "cons", left, right, rest, min_bp)
        end

      bisim_tok?(s0) and min_bp <= 10 ->
        with {:ok, rest} <- eat_bisim(s0),
             {:ok, right, rest} <- parse_term(skip(rest), 11) do
          push_span(start_loc, 2)
          parse_infix(rest, {:bisim, left, right}, min_bp, start_loc)
        end

      has_prefix?(s0, "@") and min_bp <= 20 ->
        rest = after_kw(s0, "@")

        with {:ok, arg, rest} <- parse_atom(skip(rest)) do
          push_span(start_loc, 2)
          parse_infix(rest, {:papp, left, arg}, min_bp, start_loc)
        end

      starts_atom?(s0) and min_bp <= 20 and not ctor_decl_start?(s, s0) and
        not session_line?(s, s0) and not ctor_doc_boundary?(s0) ->
        with {:ok, arg, rest} <- parse_atom(s0) do
          push_span(start_loc, 2)
          parse_infix(rest, {:app, left, arg}, min_bp, start_loc)
        end

      true ->
        {:ok, left, s}
    end
  end

  # `A ⊎ B` and `A :: B` are applications of a name that is not written.
  # The span tree matches that term: (head left) right.
  defp finish_bin_app(start_loc, op_loc, head, left, right, rest, min_bp) do
    if span_on?() do
      right_s = pop_span()
      left_s = pop_span()
      var = {op_loc, []}
      inner = {op_loc, [var, left_s]}
      push_node({start_loc, [inner, right_s]})
    end

    parse_infix(rest, {:app, {:app, {:var, head}, left}, right}, min_bp, start_loc)
  end

  defp arrow_tok?(s) do
    Enum.any?(Words.arrow_words(), &has_prefix?(s, &1)) and not has_prefix?(s, "=>")
  end

  defp eat_arrow(s) do
    case Enum.find(Words.arrow_words(), &has_prefix?(s, &1)) do
      nil -> {:error, "expected →"}
      word -> {:ok, after_kw(s, word)}
    end
  end

  defp times_tok?(s), do: Enum.any?(Words.times_words(), &has_prefix?(s, &1))

  defp eat_times(s) do
    case Enum.find(Words.times_words(), &has_prefix?(s, &1)) do
      nil -> {:error, "expected ×"}
      word -> {:ok, after_kw(s, word)}
    end
  end

  defp sum_tok?(s), do: Enum.any?(Words.sum_words(), &has_prefix?(s, &1))

  defp eat_sum(s) do
    case Enum.find(Words.sum_words(), &has_prefix?(s, &1)) do
      nil -> {:error, "expected ⊎"}
      word -> {:ok, after_kw(s, word)}
    end
  end

  defp bisim_tok?(s), do: has_prefix?(s, "~")

  defp eat_bisim(s) do
    if bisim_tok?(s), do: {:ok, after_kw(s, "~")}, else: {:error, "expected ~"}
  end

  defp cons_tok?(s), do: Enum.any?(Words.cons_words(), &has_prefix?(s, &1))

  defp eat_cons(s) do
    case Enum.find(Words.cons_words(), &has_prefix?(s, &1)) do
      nil -> {:error, "expected ::"}
      word -> {:ok, after_kw(s, word)}
    end
  end

  # Next constructor in a data block: `name : type`, not `:=` or `::`.
  # `ident :` at the start of a line ends an application: it is the next
  # constructor declaration of a data block. On the same line it is an
  # argument (`{0 == f x : Nat}`).
  defp ctor_decl_start?(s, s0) do
    skipped = binary_part(s, 0, byte_size(s) - byte_size(s0))

    String.contains?(skipped, "\n") and
      case ident(s0) do
        {:ok, _, rest} ->
          rest = skip(rest)
          has_prefix?(rest, ":") and not has_prefix?(rest, ":=") and not has_prefix?(rest, "::")

        _ ->
          false
      end
  end

  # `session` and `conform` use `:=`, so ctor_decl_start? does not see
  # them. A new line that starts a book entry ends the constructor's
  # type. On the same line the word is an argument (`w : place`).
  defp session_line?(s, s0) do
    skipped = binary_part(s, 0, byte_size(s) - byte_size(s0))
    String.contains?(skipped, "\n") and choreo_boundary?(s0)
  end

  defp starts_atom?(s) do
    s = skip(s)

    case s do
      <<c, _::binary>> when c in ?a..?z or c in ?A..?Z or c == ?_ ->
        not term_boundary?(s) and not unboxed_data?(s)

      <<c, _::binary>> when c in ?0..?9 or c == ?( or c == ?{ or c == ?[ or c == ?? or c == ?" ->
        true

      <<?:, c, _::binary>> when c in ?a..?z or c in ?A..?Z or c == ?_ ->
        true

      _ ->
        false
    end
  end

  # These words end a term. They are not arguments of the term before them.
  defp term_boundary?(s) do
    word_kw?(s, "motive") or word_kw?(s, "in") or word_kw?(s, "def") or word_kw?(s, "where") or
      word_kw?(s, "data") or word_kw?(s, "param") or doc_clause_start?(s)
  end

  # A closer is not an operator and not an argument.
  defp infix_done?(<<c, _::binary>>) when c in [?), ?,, ?|, ?}, ?]], do: true
  defp infix_done?(""), do: true
  defp infix_done?(_), do: false

  # One scan of the word, then a map lookup. Trying every keyword at
  # every atom was a walk of the keyword list per atom.
  defp parse_atom(s) do
    s = skip(s)

    cond do
      atom_lit?(s) ->
        parse_atom_lit(s)

      has_prefix?(s, "b\"") ->
        parse_bytes(s)

      has_prefix?(s, "\"") ->
        parse_core_string(s)

      has_prefix?(s, "?") ->
        leaf(s, {:hole, here(s)}, after_kw(s, "?"))

      number?(s) ->
        parse_nat_literal(s)

      has_prefix?(s, "[]") ->
        leaf(s, {:var, "nil"}, after_kw(s, "[]"))

      first_char(s) == ?{ ->
        parse_idt(s)

      first_char(s) == ?( ->
        parse_paren(s)

      true ->
        parse_word_or_other(s)
    end
    |> resolve_name()
  end

  defp parse_word_or_other(s) do
    case s do
      <<c, _::binary>> when c in ?a..?z or c in ?A..?Z or c == ?_ ->
        parse_scanned_word(s)

      _ ->
        cond do
          word_kw?(s, "Π") -> parse_pi(s)
          word_kw?(s, "λ") -> parse_lam(s)
          true -> {:error, err(s, "expected term")}
        end
    end
  end

  defp parse_scanned_word(s) do
    {raw, rest} = take_ident(s, "")

    case cut_keyword(raw, rest) do
      {:kw, name} -> dispatch_word(name, s)
      :var -> leaf(s, {:var_or_def, raw}, rest)
    end
  end

  # `Nat->Bool` is the keyword `Nat` and then an arrow. `-` continues a
  # name, and `->` does not, which is what `word_kw?` already decided.
  # A name that is not a keyword keeps the hyphen (`board-same`).
  # `board->` is the name `board-` and then `>`.
  defp cut_keyword(raw, rest) do
    cond do
      Map.has_key?(@atom_words, raw) ->
        {:kw, raw}

      String.ends_with?(raw, "-") and has_prefix?(rest, ">") ->
        stem = binary_part(raw, 0, byte_size(raw) - 1)

        if Map.has_key?(@atom_words, stem) do
          {:kw, stem}
        else
          :var
        end

      true ->
        :var
    end
  end

  defp dispatch_word(name, s) do
    case Map.fetch!(@atom_words, name) do
      {:leaf, tag} ->
        leaf(s, tag, after_kw(s, name))

      {:bin, tag} ->
        parse_binary(s, name, tag)

      {:una, tag} ->
        parse_unary(s, name, tag)

      {:tern, tag} ->
        parse_ternary(s, name, tag)

      {:fold, tag} ->
        parse_fold(s, name, tag)

      :withbuf ->
        parse_withbuf(s)

      {:wleaf, op} ->
        parse_word_leaf(s, name, op)

      {:wuna, op} ->
        parse_word_unary(s, name, op)

      {:wbin, op} ->
        parse_word_binary(s, name, op)

      {:f32u, op} ->
        parse_f32_unary(s, name, op)

      {:f32b, op} ->
        parse_f32_binary(s, name, op)

      :f32 ->
        if f32_literal?(s) do
          parse_f32_lit(s)
        else
          {raw, rest} = take_ident(s, "")
          leaf(s, {:var_or_def, raw}, rest)
        end

      :suc ->
        parse_suc(s)

      :stream ->
        parse_stream(s)

      :always ->
        parse_always(s)

      :bisim ->
        parse_bisim(s)

      :unfold ->
        parse_unf(s)

      :uncons ->
        parse_ucons(s)

      :let ->
        parse_letp(s)

      :fst ->
        parse_proj(s, "fst", :fst)

      :snd ->
        parse_proj(s, "snd", :snd)

      :head ->
        parse_proj(s, "head", :head)

      :tail ->
        parse_proj(s, "tail", :tail)

      :pi ->
        parse_pi(s)

      :lam ->
        parse_lam(s)

      :match_empty ->
        parse_memp(s)

      :match ->
        parse_match(s)

      :rewrite ->
        parse_rwt(s)

      :coe ->
        parse_coe(s)

      :hcom ->
        parse_hcom(s)

      :trec ->
        parse_trec(s)

      :qeq ->
        parse_qeq(s)

      :qind ->
        parse_qind(s)
    end
  end

  defp leaf(s, term, rest), do: ok_leaf(here(s), term, rest)

  # A parenthesis is not a node. A pair is.
  defp parse_paren(s) do
    loc = here(s)

    with {:ok, rest} <- tok(s, "("),
         {:ok, t, rest} <- parse_term(skip(rest), 0) do
      rest1 = skip(rest)

      if has_prefix?(rest1, ",") do
        with {:ok, rest} <- tok(rest1, ","),
             {:ok, u, rest} <- parse_term(skip(rest), 0),
             {:ok, rest} <- tok(skip(rest), ")") do
          ok_node(loc, {:pair, t, u}, 2, rest)
        end
      else
        with {:ok, rest} <- tok(rest1, ")") do
          {:ok, t, rest}
        end
      end
    end
  end

  defp resolve_name({:ok, {:var_or_def, name}, rest}) do
    # defs vs vars are distinguished at to_db / check time: unknown names
    # become {:def, name} if not bound. Parser emits {:var, name}; Check
    # treats free names as defs when converting.
    {:ok, {:var, name}, rest}
  end

  defp resolve_name(other), do: other

  defp parse_suc(s) do
    loc = here(skip(s))

    with {:ok, rest} <- kw(s, "suc") do
      rest = skip(rest)

      if has_prefix?(rest, "(") do
        with {:ok, rest} <- tok(rest, "("),
             {:ok, t, rest} <- parse_term(skip(rest), 0),
             {:ok, rest} <- tok(skip(rest), ")") do
          ok_node(loc, {:su, t}, 1, rest)
        end
      else
        with {:ok, t, rest} <- parse_atom(rest) do
          ok_node(loc, {:su, t}, 1, rest)
        end
      end
    end
  end

  defp parse_stream(s) do
    loc = here(skip(s))

    with {:ok, rest} <- kw(s, "Stream"),
         {:ok, a, rest} <- parse_atom(skip(rest)) do
      ok_node(loc, {:stream, a}, 1, rest)
    end
  end

  defp parse_always(s) do
    loc = here(skip(s))

    with {:ok, rest} <- kw(s, "Always"),
         {:ok, a, rest} <- parse_atom(skip(rest)),
         {:ok, p, rest} <- parse_atom(skip(rest)),
         {:ok, st, rest} <- parse_atom(skip(rest)) do
      ok_node(loc, {:always, a, p, st}, 3, rest)
    end
  end

  defp parse_bisim(s) do
    loc = here(skip(s))

    with {:ok, rest} <- kw(s, "bisim"),
         {:ok, a, rest} <- parse_atom(skip(rest)),
         {:ok, b, rest} <- parse_atom(skip(rest)) do
      ok_node(loc, {:bisim, a, b}, 2, rest)
    end
  end

  defp parse_unf(s) do
    loc = here(skip(s))

    with {:ok, rest} <- kw(s, "unfold"),
         {:ok, seed, rest} <- parse_atom(skip(rest)),
         {:ok, f, rest} <- parse_atom(skip(rest)) do
      ok_node(loc, {:unf, seed, f}, 2, rest)
    end
  end

  defp parse_ucons(s) do
    parse_unary(s, "uncons", :ucons)
  end

  defp parse_unary(s, w, tag) do
    loc = here(skip(s))

    with {:ok, e, rest} <- parse_unary_arg(s, w) do
      ok_node(loc, {tag, e}, 1, rest)
    end
  end

  # `f32 1.0` is a literal. A bare name `f32` is an identifier, which a
  # field list uses. `nan` and `inf` stay errors, not names.
  defp f32_literal?(s) do
    rest = s |> after_kw("f32") |> skip()
    literal_head?(rest)
  end

  defp literal_head?(<<c, _::binary>>) when c in ?0..?9 or c in [?+, ?-, ?.], do: true

  defp literal_head?(s) when is_binary(s) do
    Enum.any?(["nan", "inf", "infinity"], &special_head?(s, &1))
  end

  defp special_head?(s, word) do
    n = byte_size(word)
    size = byte_size(s)

    size >= n and String.downcase(binary_part(s, 0, n)) == word and
      (size == n or not ident_char?(binary_part(s, n, 1)))
  end

  defp parse_f32_lit(s) do
    with {:ok, rest} <- kw(s, "f32") do
      case Muro.F32.take_literal(skip(rest)) do
        {:ok, bits, rest1} ->
          if f32_junk?(rest1),
            do: {:error, err(rest1, "trailing junk")},
            else: leaf(s, {:f32, {:flit, bits}, []}, rest1)

        {:error, msg} ->
          {:error, err(skip(rest), msg)}
      end
    end
  end

  # A second dot, or an identifier character, is not part of the literal.
  # `-` continues an identifier, so `1-2` is junk. `1e-2` is consumed first.
  defp f32_junk?(<<c, _::binary>>), do: c == ?. or ident_char?(<<c>>)
  defp f32_junk?(_), do: false

  defp parse_f32_unary(s, w, op) do
    loc = here(skip(s))

    with {:ok, e, rest} <- parse_unary_arg(s, w) do
      ok_node(loc, {:f32, op, [e]}, 1, rest)
    end
  end

  defp parse_f32_binary(s, w, op) do
    loc = here(skip(s))

    with {:ok, rest} <- kw(s, w),
         {:ok, a, rest} <- parse_atom(skip(rest)),
         {:ok, b, rest} <- parse_atom(skip(rest)) do
      ok_node(loc, {:f32, op, [a, b]}, 2, rest)
    end
  end

  defp parse_word_leaf(s, w, op), do: leaf(s, {:word, op, []}, after_kw(s, w))

  defp parse_word_unary(s, w, op) do
    loc = here(skip(s))

    with {:ok, e, rest} <- parse_unary_arg(s, w) do
      ok_node(loc, {:word, op, [e]}, 1, rest)
    end
  end

  defp parse_word_binary(s, w, op) do
    loc = here(skip(s))

    with {:ok, rest} <- kw(s, w),
         {:ok, a, rest} <- parse_atom(skip(rest)),
         {:ok, b, rest} <- parse_atom(skip(rest)) do
      ok_node(loc, {:word, op, [a, b]}, 2, rest)
    end
  end

  defp parse_binary(s, w, tag) do
    loc = here(skip(s))

    with {:ok, rest} <- kw(s, w),
         {:ok, a, rest} <- parse_atom(skip(rest)),
         {:ok, b, rest} <- parse_atom(skip(rest)) do
      ok_node(loc, {tag, a, b}, 2, rest)
    end
  end

  defp parse_ternary(s, w, tag) do
    loc = here(skip(s))

    with {:ok, rest} <- kw(s, w),
         {:ok, a, rest} <- parse_atom(skip(rest)),
         {:ok, b, rest} <- parse_atom(skip(rest)),
         {:ok, c, rest} <- parse_atom(skip(rest)) do
      ok_node(loc, {tag, a, b, c}, 3, rest)
    end
  end

  defp parse_fold(s, w, tag) do
    loc = here(skip(s))

    with {:ok, rest} <- kw(s, w),
         {:ok, ty, rest} <- parse_atom(skip(rest)),
         {:ok, z, rest} <- parse_atom(skip(rest)),
         {:ok, f, rest} <- parse_atom(skip(rest)),
         {:ok, xs, rest} <- parse_atom(skip(rest)) do
      ok_node(loc, {tag, ty, z, f, xs}, 4, rest)
    end
  end

  defp parse_withbuf(s) do
    loc = here(skip(s))

    with {:ok, rest} <- kw(s, "withBuf"),
         {:ok, e, rest} <- parse_atom(skip(rest)),
         {:ok, n, rest} <- parse_atom(skip(rest)),
         {:ok, init, rest} <- parse_atom(skip(rest)),
         {:ok, r, rest} <- parse_atom(skip(rest)),
         {:ok, f, rest} <- parse_atom(skip(rest)) do
      ok_node(loc, {:withbuf, e, n, init, r, f}, 5, rest)
    end
  end

  defp parse_unary_arg(s, w) do
    with {:ok, rest} <- kw(s, w),
         {:ok, e, rest} <- parse_atom(skip(rest)) do
      {:ok, e, rest}
    end
  end

  # fst/snd/head/tail are sugar. The span follows the term they become.
  defp parse_proj(s, w, which) do
    loc = here(skip(s))

    with {:ok, e, rest} <- parse_unary_arg(s, w) do
      case which do
        :fst -> finish_let_sugar(loc, e, "a", fst_sugar(e), rest)
        :snd -> finish_let_sugar(loc, e, "b", snd_sugar(e), rest)
        :head -> finish_uncons_sugar(loc, e, "a", fst_sugar({:ucons, e}), rest)
        :tail -> finish_uncons_sugar(loc, e, "b", snd_sugar({:ucons, e}), rest)
      end
    end
  end

  defp finish_let_sugar(loc, _e, _var, term, rest) do
    push_span(loc, 0)
    ok_node(loc, term, 2, rest)
  end

  defp finish_uncons_sugar(loc, _e, _var, term, rest) do
    push_span(loc, 1)
    push_span(loc, 0)
    ok_node(loc, term, 2, rest)
  end

  defp parse_binder(s) do
    with {:ok, rest} <- tok(skip(s), "("),
         {:ok, q, rest} <- parse_qty(skip(rest)),
         {:ok, x, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":"),
         {:ok, q, a, rest} <- parse_graded_type(q, skip(rest)),
         {:ok, rest} <- tok(skip(rest), ")") do
      {:ok, {q, x, a}, rest}
    end
  end

  # `(c, t)` is a grade pair only when a type follows the closing
  # parenthesis. `(x : (0, 1))` stays a pair. A mark and a grade pair
  # are not written together.
  defp parse_graded_type(q, s) do
    case try_grade_pair(s) do
      {:grade, c, t, rest} ->
        if q == :affine do
          case parse_term(skip(rest), 0) do
            {:ok, a, rest} -> {:ok, {:grade, c, t}, a, rest}
            err -> err
          end
        else
          {:error, err(s, "a grade pair is written on an unmarked binder")}
        end

      :not_grade ->
        with {:ok, a, rest} <- parse_term(s, 0), do: {:ok, q, a, rest}

      {:error, _} = err ->
        err
    end
  end

  defp try_grade_pair(s) do
    s = skip(s)

    case tok_soft(s, "(") do
      :no ->
        :not_grade

      {:ok, rest} ->
        case parse_grade(skip(rest)) do
          :not_grade ->
            :not_grade

          {:error, _} = err ->
            err

          {:ok, c, rest} ->
            case tok_soft(skip(rest), ",") do
              :no ->
                :not_grade

              {:ok, rest} ->
                case parse_grade(skip(rest)) do
                  :not_grade ->
                    :not_grade

                  {:error, _} = err ->
                    err

                  {:ok, t, rest} ->
                    case tok_soft(skip(rest), ")") do
                      :no ->
                        :not_grade

                      {:ok, rest} ->
                        close_grade_pair(c, t, rest)
                    end
                end
            end
        end
    end
  end

  defp close_grade_pair(c, t, rest) do
    nxt = skip(rest)

    cond do
      nxt == "" -> {:error, err(rest, "a grade pair needs a type")}
      String.starts_with?(nxt, ")") -> :not_grade
      true -> {:grade, c, t, rest}
    end
  end

  defp parse_grade(s) do
    s = skip(s)

    cond do
      String.starts_with?(s, "[") -> parse_grade_interval(s)
      true -> parse_grade_point(s)
    end
  end

  defp parse_grade_point("ω" <> rest), do: {:ok, :w, rest}

  defp parse_grade_point(s) do
    cond do
      word_kw?(s, "omega") ->
        {:ok, :w, after_kw(s, "omega")}

      true ->
        parse_grade_nat(s)
    end
  end

  defp parse_grade_nat(<<c, _::binary>> = s) when c in ?0..?9 do
    {digits, rest} = take_digits(s, "")

    cond do
      digits == "0" -> {:ok, 0, rest}
      String.starts_with?(digits, "0") -> {:error, err(s, "a grade does not have a leading zero")}
      true -> {:ok, String.to_integer(digits), rest}
    end
  end

  defp parse_grade_nat(_s), do: :not_grade

  defp parse_grade_interval("[" <> rest = s) do
    case parse_grade_point(skip(rest)) do
      :not_grade ->
        :not_grade

      {:error, _} = err ->
        err

      {:ok, lo, rest} ->
        case tok_soft(skip(rest), ",") do
          :no ->
            :not_grade

          {:ok, rest} ->
            case parse_grade_point(skip(rest)) do
              :not_grade ->
                {:error, err(s, "a grade interval needs two grades")}

              {:error, _} = err ->
                err

              {:ok, hi, rest} ->
                case tok_soft(skip(rest), "]") do
                  :no ->
                    {:error, err(s, "a grade interval needs two grades")}

                  {:ok, rest} ->
                    if grade_le(lo, hi),
                      do: {:ok, {:iv, lo, hi}, rest},
                      else: {:error, err(s, "a grade interval is empty")}
                end
            end
        end
    end
  end

  defp grade_le(a, b) when is_integer(a) and is_integer(b), do: a <= b
  defp grade_le(a, :w) when is_integer(a), do: true
  defp grade_le(:w, :w), do: true
  defp grade_le(:w, b) when is_integer(b), do: false

  defp tok_soft(s, t) do
    s = skip(s)
    if has_prefix?(s, t), do: {:ok, after_kw(s, t)}, else: :no
  end

  defp parse_qty(<<"+", rest::binary>>), do: {:ok, :reuse, rest}
  defp parse_qty(<<"-", rest::binary>>), do: {:ok, :erased, rest}

  # %0 is affine. %1 is the affine quantity that must be used.
  # Both are whole tokens. %10 is not %1 followed by 0.
  defp parse_qty("%" <> _ = s) do
    case parse_mult(s) do
      {:ok, :linear, rest} -> {:ok, :linear, rest}
      {:ok, :affine, rest} -> {:ok, :affine, rest}
      {:error, _} = err -> err
    end
  end

  defp parse_qty(s), do: {:ok, :affine, s}

  defp parse_pi(s) do
    loc = here(skip(s))
    rest = s |> skip() |> eat_kw(Words.pi_words())

    with {:ok, {q, x, a}, rest} <- parse_binder(rest),
         {:ok, rest} <- either_tok(skip(rest), Words.arrow_words()),
         {:ok, b, rest} <- parse_term(skip(rest), 0) do
      ok_node(loc, {:pi, q, a, x, b}, 2, rest)
    end
  end

  defp parse_lam(s) do
    loc = here(skip(s))
    rest = s |> skip() |> eat_kw(Words.lam_words())

    with {:ok, {q, x, a}, rest} <- parse_binder(rest),
         {:ok, rest} <- either_tok(skip(rest), Words.arrow_words()),
         {:ok, t, rest} <- parse_term(skip(rest), 0) do
      ok_node(loc, {:lam, q, a, x, t}, 2, rest)
    end
  end

  defp parse_match(s) do
    loc = here(skip(s))

    with {:ok, rest} <- kw(s, "match"),
         {:ok, e, rest} <- parse_term(skip(rest), 0),
         {:ok, rest} <- kw(skip(rest), "motive"),
         {:ok, rest} <- tok(skip(rest), "("),
         {:ok, rest} <- eat_lam(skip(rest)),
         {:ok, x, rest} <- parse_motive_binder(skip(rest)),
         {:ok, rest} <- either_tok(skip(rest), Words.arrow_words()),
         {:ok, p, rest} <- parse_term(skip(rest), 0),
         {:ok, rest} <- tok(skip(rest), ")"),
         {:ok, rest} <- tok(skip(rest), "|") do
      rest = skip(rest)

      cond do
        word_kw?(rest, "0") -> parse_mnat_cases(loc, e, x, p, rest)
        atom_lit?(rest) -> parse_matom_cases(loc, e, x, p, rest)
        word_head?(rest, ["wtrue", "wfalse"]) -> parse_word_cases(loc, e, x, p, rest, :mwbool)
        word_head?(rest, ["wsome", "wnone"]) -> parse_word_cases(loc, e, x, p, rest, :mopt)
        true -> parse_mdata_cases(loc, e, x, p, rest)
      end
    end
  end

  # `(x : A)` in a motive names x. A is not a child of the match.
  defp parse_motive_binder(s) do
    s = skip(s)

    if has_prefix?(s, "(") do
      without_span(fn ->
        with {:ok, {_q, x, _a}, rest} <- parse_binder(s), do: {:ok, x, rest}
      end)
    else
      ident(s)
    end
  end

  defp parse_mnat_cases(loc, e, x, p, rest) do
    with {:ok, rest} <- kw(rest, "0"),
         {:ok, rest} <- tok(skip(rest), "=>"),
         {:ok, z, rest} <- parse_term(skip(rest), 0),
         {:ok, rest} <- tok(skip(rest), "|"),
         {:ok, rest} <- kw(skip(rest), "suc"),
         {:ok, y, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), "=>"),
         {:ok, sc, rest} <- parse_term(skip(rest), 0) do
      ok_node(loc, {:mnat, e, x, p, z, y, sc}, 4, rest)
    end
  end

  # The colon is glued to the name. `: List` is the colon of an identity type.
  defp atom_lit?(s) do
    case skip(s) do
      <<":", c, _::binary>> when c in ?a..?z or c in ?A..?Z or c == ?_ -> true
      _ -> false
    end
  end

  defp parse_atom_lit(s) do
    s = skip(s)
    <<":", rest::binary>> = s

    case rest do
      <<c, _::binary>> when c in ?a..?z or c in ?A..?Z or c == ?_ ->
        {name, rest} = take_ident(rest, "")
        leaf(s, {:atom, name}, rest)

      _ ->
        {:error, err(s, "expected atom")}
    end
  end

  defp parse_matom_cases(loc, e, x, p, rest) do
    with {:ok, branches, rest} <- parse_matom_branches(rest, []) do
      ok_node(loc, {:matom, e, x, p, branches}, 2 + length(branches), rest)
    end
  end

  defp parse_matom_branches(s, acc) do
    with {:ok, {:atom, name}, rest} <- without_span(fn -> parse_atom_lit(skip(s)) end),
         {:ok, rest} <- tok(skip(rest), "=>"),
         {:ok, body, rest} <- parse_term(skip(rest), 0) do
      acc = [{name, body} | acc]
      # Keep the newline. A following `session` or `conform` is not an argument.
      looked = skip(rest)

      if has_prefix?(looked, "|") do
        with {:ok, rest} <- tok(looked, "|") do
          parse_matom_branches(skip(rest), acc)
        end
      else
        {:ok, Enum.reverse(acc), rest}
      end
    end
  end

  # `tt` is the reserved kernel `Unit` value in term position, so a single
  # nullary `| tt => u` arm always parses as `:munit` (matching how
  # `wtrue`/`wfalse` and `wsome`/`wnone` choose the kernel word matches).
  # Two or more arms, or a `tt` arm carrying field binders, stay `:mdata`.
  defp parse_mdata_cases(loc, e, x, p, rest) do
    with {:ok, branches, rest} <- parse_mdata_branches(rest, []) do
      case branches do
        [{"tt", [], u}] -> ok_node(loc, {:munit, e, x, p, u}, 3, rest)
        _ -> ok_node(loc, {:mdata, e, x, p, branches}, 2 + length(branches), rest)
      end
    end
  end

  # wtrue / wfalse and wsome / wnone are kernel constructors. ident/1
  # accepts them as data names, so the word head is chosen first.
  defp word_head?(s, heads), do: Enum.any?(heads, &word_kw?(s, &1))

  defp parse_word_cases(loc, e, x, p, rest, tag) do
    with {:ok, branches, rest} <- parse_mdata_branches(rest, []) do
      ok_node(loc, {tag, e, x, p, branches}, 2 + length(branches), rest)
    end
  end

  defp parse_mdata_branches(s, acc) do
    with {:ok, cname, rest} <- ident(skip(s)),
         {:ok, binders, rest} <- parse_branch_binders(skip(rest)),
         {:ok, rest} <- tok(skip(rest), "=>"),
         {:ok, body, rest} <- parse_term(skip(rest), 0) do
      acc = [{cname, binders, body} | acc]
      # Keep the newline. A following `session` or `conform` is not an argument.
      looked = skip(rest)

      if has_prefix?(looked, "|") do
        with {:ok, rest} <- tok(looked, "|") do
          parse_mdata_branches(skip(rest), acc)
        end
      else
        {:ok, Enum.reverse(acc), rest}
      end
    end
  end

  defp parse_branch_binders(s) do
    s = skip(s)

    if has_prefix?(s, "=>") do
      {:ok, [], s}
    else
      case ident(s) do
        {:ok, x, rest} ->
          with {:ok, xs, rest} <- parse_branch_binders(rest) do
            {:ok, [x | xs], rest}
          end

        _ ->
          {:ok, [], s}
      end
    end
  end

  defp parse_memp(s) do
    loc = here(skip(s))

    with {:ok, rest} <- kw(s, "matchEmpty"),
         {:ok, e, rest} <- parse_term(skip(rest), 0),
         {:ok, rest} <- kw(skip(rest), "motive"),
         {:ok, rest} <- tok(skip(rest), "("),
         {:ok, rest} <- eat_lam(skip(rest)),
         {:ok, x, rest} <- ident(skip(rest)),
         {:ok, rest} <- either_tok(skip(rest), Words.arrow_words()),
         {:ok, p, rest} <- parse_term(skip(rest), 0),
         {:ok, rest} <- tok(skip(rest), ")") do
      ok_node(loc, {:memp, e, x, p}, 2, rest)
    end
  end

  defp parse_rwt(s) do
    loc = here(skip(s))

    with {:ok, rest} <- kw(s, "rewrite"),
         {:ok, eq, rest} <- parse_term(skip(rest), 0),
         {:ok, rest} <- kw(skip(rest), "motive"),
         {:ok, rest} <- tok(skip(rest), "("),
         {:ok, rest} <- eat_lam(skip(rest)),
         {:ok, x, rest} <- ident(skip(rest)),
         {:ok, rest} <- either_tok(skip(rest), Words.arrow_words()),
         {:ok, p, rest} <- parse_term(skip(rest), 0),
         {:ok, rest} <- tok(skip(rest), ")"),
         {:ok, rest} <- kw(skip(rest), "in"),
         {:ok, t, rest} <- parse_term(skip(rest), 0) do
      ok_node(loc, {:rwt, eq, x, p, t}, 3, rest)
    end
  end

  defp parse_ivl_line(s) do
    with {:ok, rest} <- tok(skip(s), "("),
         {:ok, rest} <- req_lam(skip(rest)),
         {:ok, x, rest} <- parse_ivl_binder(skip(rest)),
         {:ok, rest} <- either_tok(skip(rest), Words.arrow_words()),
         {:ok, body, rest} <- parse_term(skip(rest), 0),
         {:ok, rest} <- tok(skip(rest), ")") do
      {:ok, x, body, rest}
    end
  end

  defp req_lam(s) do
    cond do
      word_kw?(s, "λ") -> {:ok, after_kw(s, "λ")}
      word_kw?(s, "lam") -> {:ok, after_kw(s, "lam")}
      true -> {:error, err(s, "expected λ")}
    end
  end

  defp parse_ivl_binder(s) do
    s = skip(s)

    if has_prefix?(s, "(") do
      with {:ok, rest} <- tok(s, "("),
           {:ok, x, rest} <- ident(skip(rest)),
           {:ok, rest} <- tok(skip(rest), ":"),
           {:ok, rest} <- parse_ivl_sort(skip(rest)),
           {:ok, rest} <- tok(skip(rest), ")") do
        {:ok, x, rest}
      end
    else
      ident(s)
    end
  end

  defp parse_ivl_sort(s) do
    case ident(s) do
      {:ok, "I", rest} -> {:ok, rest}
      _ -> {:error, err(s, "expected I")}
    end
  end

  defp parse_coe(s) do
    loc = here(skip(s))

    with {:ok, rest} <- kw(s, "coe"),
         {:ok, r, rest} <- parse_atom(skip(rest)),
         {:ok, s1, rest} <- parse_atom(skip(rest)),
         {:ok, i, a, rest} <- parse_ivl_line(rest),
         {:ok, e, rest} <- parse_atom(skip(rest)) do
      ok_node(loc, {:coe, r, s1, i, a, e}, 4, rest)
    end
  end

  defp parse_trec(s) do
    loc = here(skip(s))

    with {:ok, rest} <- kw(s, "trec"),
         {:ok, a, rest} <- parse_atom(skip(rest)),
         {:ok, b, rest} <- parse_atom(skip(rest)),
         {:ok, h, rest} <- parse_atom(skip(rest)),
         {:ok, f, rest} <- parse_atom(skip(rest)),
         {:ok, e, rest} <- parse_atom(skip(rest)) do
      ok_node(loc, {:trec, a, b, h, f, e}, 5, rest)
    end
  end

  defp parse_qeq(s) do
    loc = here(skip(s))

    with {:ok, rest} <- kw(s, "qeq"),
         {:ok, a, rest} <- parse_atom(skip(rest)),
         {:ok, b, rest} <- parse_atom(skip(rest)),
         {:ok, rel, rest} <- parse_atom(skip(rest)),
         {:ok, r, rest} <- parse_atom(skip(rest)) do
      ok_node(loc, {:qeq, a, b, rel, r}, 4, rest)
    end
  end

  defp parse_qind(s) do
    loc = here(skip(s))

    with {:ok, rest} <- kw(s, "qind"),
         {:ok, a, rest} <- parse_atom(skip(rest)),
         {:ok, r, rest} <- parse_atom(skip(rest)),
         {:ok, b, rest} <- parse_atom(skip(rest)),
         {:ok, h, rest} <- parse_atom(skip(rest)),
         {:ok, f, rest} <- parse_atom(skip(rest)),
         {:ok, resp, rest} <- parse_atom(skip(rest)),
         {:ok, e, rest} <- parse_atom(skip(rest)) do
      ok_node(loc, {:qind, a, r, b, h, f, resp, e}, 7, rest)
    end
  end

  defp parse_hcom(s) do
    loc = here(skip(s))

    with {:ok, rest} <- kw(s, "hcom"),
         {:ok, r, rest} <- parse_atom(skip(rest)),
         {:ok, s1, rest} <- parse_atom(skip(rest)),
         {:ok, j, a, rest} <- parse_ivl_line(rest),
         {:ok, x, rest} <- parse_atom(skip(rest)),
         {:ok, k0, u0, rest} <- parse_ivl_line(rest),
         {:ok, k1, u1, rest} <- parse_ivl_line(rest),
         {:ok, jc, c, rest} <- parse_ivl_line(rest) do
      ok_node(loc, {:hcom, r, s1, j, a, x, k0, u0, k1, u1, jc, c}, 7, rest)
    end
  end

  defp fst_sugar(e), do: {:letp, e, "a", "b", {:var, "a"}}
  defp snd_sugar(e), do: {:letp, e, "a", "b", {:var, "b"}}

  # let (a, b) = e in t
  defp parse_letp(s) do
    loc = here(skip(s))

    with {:ok, rest} <- kw(s, "let"),
         {:ok, rest} <- tok(skip(rest), "("),
         {:ok, a, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ","),
         {:ok, b, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ")"),
         {:ok, rest} <- tok(skip(rest), "="),
         {:ok, e, rest} <- parse_term(skip(rest), 0),
         {:ok, rest} <- kw(skip(rest), "in"),
         {:ok, t, rest} <- parse_term(skip(rest), 0) do
      ok_node(loc, {:letp, e, a, b, t}, 2, rest)
    end
  end

  # Written `{a ≡ b : ty}` or `{a ≡ b : (i : I) → ty}`, stored with the type first.
  defp parse_idt(s) do
    loc = here(skip(s))

    with {:ok, rest} <- tok(s, "{"),
         {:ok, a, rest} <- parse_term(skip(rest), 0),
         {:ok, rest} <- either_tok(skip(rest), Words.equiv_words()),
         {:ok, b, rest} <- parse_term(skip(rest), 0),
         {:ok, rest} <- tok(skip(rest), ":") do
      case try_path_binder(skip(rest)) do
        {:ok, x, rest} ->
          with {:ok, ty, rest} <- parse_term(skip(rest), 0),
               {:ok, rest} <- tok(skip(rest), "}") do
            push_idt(loc)
            {:ok, {:pathp, x, ty, a, b}, rest}
          end

        :none ->
          with {:ok, ty, rest} <- parse_term(skip(rest), 0),
               {:ok, rest} <- tok(skip(rest), "}") do
            push_idt(loc)
            {:ok, {:idt, ty, a, b}, rest}
          end
      end
    end
  end

  @ivl_sort "I"

  defp try_path_binder(s) do
    with {:ok, rest} <- tok(s, "("),
         {:ok, x, rest} <- ident(skip(rest)),
         {:ok, rest} <- tok(skip(rest), ":"),
         {:ok, sort, rest} <- ident(skip(rest)),
         true <- sort == @ivl_sort,
         {:ok, rest} <- tok(skip(rest), ")"),
         {:ok, rest} <- either_tok(skip(rest), Words.arrow_words()) do
      {:ok, x, rest}
    else
      _ -> :none
    end
  end

  defp push_idt(loc) do
    if span_on?() do
      ty = pop_span()
      b = pop_span()
      a = pop_span()
      push_node({loc, [ty, a, b]})
    end

    :ok
  end

  defp eat_lam(s) do
    cond do
      word_kw?(s, "λ") -> {:ok, after_kw(s, "λ")}
      word_kw?(s, "lam") -> {:ok, after_kw(s, "lam")}
      true -> {:ok, s}
    end
  end

  defp eat_kw(s, [k | ks]) do
    if word_kw?(s, k), do: after_kw(s, k), else: eat_kw(s, ks)
  end

  defp eat_kw(s, []), do: s

  # -- tokens ----------------------------------------------------------------

  defp skip(<<" ", r::binary>>), do: skip(r)
  defp skip(<<"\n", r::binary>>), do: skip(r)
  defp skip(<<"\t", r::binary>>), do: skip(r)
  defp skip(<<"\r", r::binary>>), do: skip(r)
  defp skip(<<"--", r::binary>>), do: skip(skip_line(r))
  defp skip(s), do: s

  defp skip_line(<<"\n", r::binary>>), do: r
  defp skip_line(<<_, r::binary>>), do: skip_line(r)
  defp skip_line(""), do: ""

  defp has_prefix?(s, kw), do: String.starts_with?(s, kw)

  # A range ending at -1 counts graphemes in the remainder, once per token.
  defp after_kw(s, kw) do
    b = byte_size(kw)
    bs = byte_size(s)

    if bs >= b do
      binary_part(s, b, bs - b)
    else
      ""
    end
  end

  defp kw(s, w) do
    s = skip(s)

    if has_prefix?(s, w) do
      rest = after_kw(s, w)

      if rest == "" or not ident_char?(rest) do
        {:ok, rest}
      else
        {:error, err(s, "expected #{w}")}
      end
    else
      {:error, err(s, "expected #{w}")}
    end
  end

  defp tok(s, t) do
    s = skip(s)

    if has_prefix?(s, t),
      do: {:ok, after_kw(s, t)},
      else: {:error, err(s, "expected #{t}")}
  end

  defp ident(s) do
    s = skip(s)

    case s do
      <<c, _::binary>> when c in ?a..?z or c in ?A..?Z or c == ?_ ->
        {n, rest} = take_ident(s, "")
        {:ok, n, rest}

      _ ->
        {:error, err(s, "expected identifier")}
    end
  end

  defp take_ident(<<c, r::binary>>, acc)
       when c in ?a..?z or c in ?A..?Z or c in ?0..?9 or c == ?_ or c == ?- or c == ?' do
    take_ident(r, acc <> <<c>>)
  end

  defp take_ident(s, acc), do: {acc, s}

  defp ident_char?(nil), do: false
  defp ident_char?(""), do: false

  defp ident_char?(<<c, _::binary>>),
    do: c in ?a..?z or c in ?A..?Z or c in ?0..?9 or c == ?_ or c == ?- or c == ?'

  defp first_char(<<c, _::binary>>), do: c
  defp first_char(_), do: nil

  defp either_tok(s, [t | ts]) do
    case tok(s, t) do
      {:ok, rest} -> {:ok, rest}
      _ -> either_tok(s, ts)
    end
  end

  defp either_tok(_, []), do: {:error, "expected token"}
end
