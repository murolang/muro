defmodule Muro.Emit.AsmProto do
  alias Muro.Emit.AsmAlloc

  @moduledoc """
  The zero-heap protocol image of `Muro.Emit.Asm`: Cortex-M0 Thumb for a
  closed run whose layouts are words (including `I64`), `Nat` as a
  checked 64-bit word, all-nullary data, `Opt` of a one-word payload
  or of `U64` or `I64`, byte slices,
  single-constructor `unboxed data` of those, and a non-recursive
  single-constructor boxed type whose fields are all live and have
  those layouts.
  Nothing here allocates, calls libc, or uses semihosting.

  Layouts, in words:

    * `U8`, `U32`, `WBool`, and an all-nullary data tag are one word.
      `U8` is zero-extended. A tag is the constructor's index in book
      order.
    * `U64` and `I64` are two words, low then high. A parameter is
      8-byte aligned (an even register, or an 8-byte-aligned stack
      slot) and the result is `r0`/`r1`, as AAPCS passes `uint64_t`
      and `int64_t`. `I64` add, sub, mul, bitwise ops, equality, and
      `shli` are the bit-pattern operations. `lti` and `lei` are
      signed. `shri` is an arithmetic shift. `divi` and `remi` are
      `wnone` for a zero divisor and for the minimum over -1. `addc`,
      `subc`, and `mulc` are `wnone` when the signed result is outside
      [-2^63, 2^63-1]. Negation is `subi` of zero, so the minimum
      negates to itself.
    * `Nat` uses that same two-word layout. `suc`, the library `plus`,
      and the standard `times` trap through `muro_trap` when the result
      does not fit in 64 bits. `zero` and `suc` are a compare of both
      words with zero and a decrement with borrow. A book that stays in
      the Nat fragment is still the Peano arena, not this image.
    * `Slice` is `(p, n)`, the C image's `muro__slice`. `p` is never
      null. An empty literal, an out-of-range view, and a missed
      `sliceAfter` point at the one-byte `muro_empty_bytes`. An in-range
      empty view is `{p + off, 0}`, so a host keys off `n == 0`, not the
      pointer. A slice result is `r0`/`r1`.
    * `Opt` of a one-word payload is `(tag, value)`: `wnone` is tag 0,
      `wsome` is tag 1. A result is `r0`/`r1`. `Opt U64` and `Opt I64`
      are four words: the tag, a zero pad, then the 64-bit value on
      an even word. Each is returned through the hidden result
      pointer, like a struct of that size. `divi` and `remi` of `U8`,
      `U32`, and `U64` call `muro_udiv64` or `muro_urem64`. A zero
      divisor is `wnone`. `divi` and `remi` of `I64` call
      `muro_sdiv64` or `muro_srem64`.
    * A single-constructor `unboxed data`, and a non-recursive
      single-constructor boxed type with the same kind of fields, is
      its live fields in order,
      each at least one word (a field is a word, not a packed byte), a
      `U64`, `I64`, or `Nat` field at an even word, and its size rounded
      up to 8 bytes when it holds a `U64`, an `I64`, or a `Nat`. Padding
      words are zero. It is passed by
      value as AAPCS passes a composite (registers, then the stack,
      split when it starts in registers). A composite of 4 bytes or
      less, which here is a struct of one one-word field, is passed and
      returned in `r0`. A larger one is returned through a hidden
      result pointer in `r0`, which is also the result. A slice and an
      `Opt` result are the two-register convention above, not a
      composite return.

  Every live value is a word slot in the frame. Outgoing stack
  arguments sit at the bottom of the frame. A jump to a block inside a
  function is written as a `muro_join` marker, and
  `AsmAlloc.resolve_joins/1` turns it into `b` when the function span is
  within the narrow range (2000 bytes) and keeps it `bl` otherwise, so
  an arm may be any distance away. A
  constant is built with `movs`/`lsls`/`adds` and an address is an
  inline literal, so a long function never outruns a literal pool.

  Anything else is thrown as `{:scope, reason}` and returned as
  `asm:scope: run NAME: REASON`.
  """

  import Bitwise

  alias Muro.Emit.{AsmBcat, AsmScope, NatPrim}
  alias Muro.IR.Rep

  @helpers ~w(muro_umul64 muro_nmul64 muro_nmul_wide muro_trap muro_udiv64 muro_urem64 muro_neg64 muro_slt64 muro_sle64 muro_sdiv64 muro_srem64 muro_scadd64 muro_scsub64 muro_scmul64 muro_slice_eq muro_slice_until muro_slice_after muro_bytes_put muro_empty_bytes)

  @doc "Labels this image may define. `Muro.Emit.Asm` reserves them."
  def helpers, do: @helpers

  @doc false
  # One body per function helper. `muro_udiv64` and `muro_urem64` include
  # the shared division loop, which is where that routine writes r7.
  # `muro_empty_bytes` is rodata, not a function.
  def helper_bodies do
    Enum.flat_map(@helpers, fn
      "muro_empty_bytes" ->
        []

      name when name in ["muro_udiv64", "muro_urem64"] ->
        [{name, String.trim(helper(name)) <> "\n" <> String.trim(div_body())}]

      name ->
        [{name, String.trim(helper(name))}]
    end)
  end

  @doc false
  def fragment(used, rod) when is_struct(used, MapSet) and is_list(rod) do
    helper_texts(used) ++ rodata_text(%{used: used, rod: rod})
  end

  @doc """
  The text blocks of the protocol image of `funs`, or
  `{:error, "asm:scope: run NAME: REASON"}`. `names` maps each run to its label.
  """
  def compile(book, funs, names) do
    ctx = %{reps: Rep.of_book(book), names: names, sigs: %{}, faults: %{}, book: book}
    {ctx, first} = bind_sigs(funs, ctx)

    if first do
      {:error, first}
    else
      try do
        st = %{
          ctx: ctx,
          l: 0,
          rod: [],
          used: MapSet.new(),
          env: %{},
          n: 0,
          hi: 0,
          out: 0,
          cur: nil
        }

        {texts, st} =
          Enum.map_reduce(funs, st, fn fun, st ->
            try do
              emit_fun(fun, st)
            catch
              kind, reason ->
                case AsmScope.scope_throw(kind, reason) do
                  {:ok, thrown} -> throw({:asm_named, fun.name, thrown})
                  :no -> :erlang.raise(kind, reason, __STACKTRACE__)
                end
            end
          end)

        {:ok, texts ++ helper_texts(st.used) ++ rodata_text(st)}
      catch
        {:asm_named, name, thrown} ->
          {:error, AsmScope.line(name, AsmScope.reason(thrown))}

        {:nat_range, msg} ->
          {:error, msg}
      end
    end
  end

  @doc false
  # `{ctx, nil}` when every signature fits. `{ctx, line}` names the first
  # signature that does not, in book order, and `ctx.faults` keeps every
  # such reason. A later signature is still recorded.
  def bind_sigs(funs, ctx) when is_list(funs) and is_map(ctx) do
    bcat = AsmBcat.plan(funs, ctx.names, @helpers, ctx.reps)
    ctx = Map.merge(%{sigs: %{}, faults: %{}}, ctx) |> Map.put(:bcat, bcat)

    Enum.reduce(funs, {ctx, nil}, fn fun, {ctx, first} ->
      try do
        {%{ctx | sigs: Map.put(ctx.sigs, fun.name, sig(fun, ctx))}, first}
      catch
        kind, reason ->
          case AsmScope.scope_throw(kind, reason) do
            {:ok, thrown} ->
              detail = AsmScope.reason(thrown)
              faults = Map.put(ctx.faults, fun.name, detail)
              {%{ctx | faults: faults}, first || AsmScope.line(fun.name, detail)}

            :no ->
              :erlang.raise(kind, reason, __STACKTRACE__)
          end
      end
    end)
  end

  @doc false
  # `:ok` when `fun` is in this image. `{:error, line}` when it is not.
  # The line is `asm:scope: run NAME: REASON`. `{:ref, name}` when the
  # signature fits and the body names `name`, which has no signature in
  # `ctx`. That is a call the image would emit, not a reason to drop `fun`.
  def fun_status(fun, ctx) when is_map(fun) and is_map(ctx) do
    if Map.has_key?(ctx.sigs, fun.name) do
      try do
        st = %{
          ctx: ctx,
          l: 0,
          rod: [],
          used: MapSet.new(),
          env: %{},
          n: 0,
          hi: 0,
          out: 0,
          cur: nil
        }

        _ = emit_fun(fun, st)
        :ok
      catch
        {:scope, {:call, name}} when is_binary(name) ->
          {:ref, name}

        :scope ->
          {:error, AsmScope.line(fun.name, AsmScope.reason(:scope))}

        {:scope, thrown} ->
          {:error, AsmScope.line(fun.name, AsmScope.reason(thrown))}

        {:nat_range, msg} ->
          {:error, msg}
      end
    else
      detail = ctx |> Map.get(:faults, %{}) |> Map.get(fun.name, AsmScope.reason(:scope))
      {:error, AsmScope.line(fun.name, detail)}
    end
  end

  @doc false
  # The body this image emits. The library `plus` and the standard
  # `times` (the body in `std:word.muro`, under any name) become one
  # checked machine operation. A different body stays the term, and so
  # does `times` when a global it reaches is no longer pinned.
  def machine_term(fun, ctx) when is_map(fun) and is_map(ctx) do
    case machine_op(fun, ctx) do
      {:ok, op} ->
        case Enum.map(fun.params, fn {name, _, _} -> name end) do
          [a, b] -> {:nchk, op, {:var, a}, {:var, b}}
          _ -> fun.body
        end

      :error ->
        fun.body
    end
  end

  defp machine_op(fun, ctx) do
    book = Map.get(ctx, :book, [])

    case NatPrim.op_of(fun.name, book) do
      {:ok, :plus} ->
        {:ok, :plus}

      {:ok, :times} ->
        {:ok, :times}

      _ ->
        case Enum.find(book, fn d ->
               Map.get(d, :name) == fun.name and is_map_key(d, :type) and is_map_key(d, :body)
             end) do
          nil ->
            :error

          decl ->
            case NatPrim.pinned_as(decl, book, "times") do
              {:ok, :times} -> {:ok, :times}
              _ -> :error
            end
        end
    end
  end

  # -- layouts ------------------------------------------------------------

  # {words, align in bytes, class}. :r1 is r0, :r2 is r0/r1, :mem is a
  # frame region.
  def shape(lay, _ctx) when lay in [:u8, :u32, :wbool], do: {1, 4, :r1}
  def shape(k, _ctx) when k in [:u64, :i64, :nat], do: {2, 8, :r2}
  def shape(:slice, _ctx), do: {2, 4, :r2}
  def shape({:opt, :opaque}, _ctx), do: {2, 4, :r2}

  def shape({:opt, p}, ctx) do
    try do
      case shape(p, ctx) do
        {1, _, :r1} ->
          {2, 4, :r2}

        # U64, I64, and Nat share this two-word register class. The pad
        # keeps the value on an even word, and the four words return
        # through memory. The IR does not build `wsome` of a Nat.
        {2, 8, :r2} ->
          {4, 8, :mem}

        _ ->
          throw(:asm_opt_bad)
      end
    catch
      :asm_opt_bad -> throw({:scope, opt_sentence(p)})
      :scope -> throw({:scope, opt_sentence(p)})
      {:scope, _} -> throw({:scope, opt_sentence(p)})
    end
  end

  def shape({:data, name}, ctx) do
    case Map.get(ctx.reps, name) do
      {:enum, ctors} when length(ctors) <= 256 ->
        {1, 4, :r1}

      {:enum, ctors} ->
        throw({:scope, "type #{name} has #{length(ctors)} constructors"})

      {kind, [{_ctor, _fields}]} when kind in [:value, :boxed] ->
        case struct_of(name, ctx) do
          # A composite of 4 bytes or less is one register, in and out,
          # as AAPCS passes and returns it.
          {_fields, 1, 4} -> {1, 4, :r1}
          {_fields, words, align} -> {words, align, :mem}
        end

      {kind, ctors} when kind in [:value, :boxed] ->
        throw({:scope, "type #{name} has #{length(ctors)} constructors"})

      _ ->
        throw({:scope, "type #{name} has no protocol layout"})
    end
  end

  def shape(lay, _ctx), do: throw({:scope, AsmScope.layout(lay)})

  defp opt_sentence(p),
    do: "has Opt of #{AsmScope.layout_name(p)}, which has no protocol layout"

  defp words(lay, ctx), do: elem(shape(lay, ctx), 0)
  defp class(lay, ctx), do: elem(shape(lay, ctx), 2)

  # The live fields of a single-constructor unboxed type, or of a
  # non-recursive single-constructor boxed type with the same fields.
  # Each field has its word offset. A cycle, a second constructor, or
  # an erased field is `asm:scope`.
  def struct_of(name, ctx) do
    case Map.fetch!(ctx.reps, name) do
      {kind, [{_ctor, fields}]} when kind in [:value, :boxed] ->
        if cyclic_struct?(name, ctx), do: throw({:scope, "type #{name} is recursive"})
        place_struct(name, fields, ctx)

      _ ->
        throw({:scope, "type #{name} has no single-constructor protocol layout"})
    end
  end

  defp place_struct(name, fields, ctx) do
    {placed, {words, align}} =
      Enum.map_reduce(fields, {0, 4}, fn
        {fname, lay, :live}, {off, al} ->
          if lay == {:data, name}, do: throw({:scope, "type #{name} is recursive"})
          {w, a, _} = shape_field(name, fname, lay, ctx)
          off = if a == 8, do: round_up(off, 2), else: off
          {{fname, lay, off}, {off + w, max(al, a)}}

        {fname, _lay, :erased}, _acc ->
          throw({:scope, "type #{name} has an erased field #{fname}"})
      end)

    words = if align == 8, do: round_up(words, 2), else: words
    {placed, words, align}
  end

  defp shape_field(name, fname, lay, ctx) do
    try do
      shape(lay, ctx)
    catch
      :scope ->
        throw({:scope, "field #{fname} of #{name} is outside the Cortex-M0 fragment"})

      {:scope, reason} ->
        throw({:scope, "field #{fname} of #{name} #{AsmScope.clause(reason)}"})
    end
  end

  # Walk data names and `Opt` payloads. Enums stop the walk. This does
  # not call `shape`, so a cycle cannot recurse forever.
  defp cyclic_struct?(name, ctx), do: cycle?(name, MapSet.new(), ctx)

  defp cycle?(name, seen, ctx) do
    if MapSet.member?(seen, name) do
      true
    else
      case Map.get(ctx.reps, name) do
        {kind, [{_ctor, fields}]} when kind in [:value, :boxed] ->
          seen = MapSet.put(seen, name)

          Enum.any?(fields, fn
            {_fname, lay, :live} -> lay_cycle?(lay, seen, ctx)
            _ -> false
          end)

        _ ->
          false
      end
    end
  end

  defp lay_cycle?({:data, name}, seen, ctx), do: cycle?(name, seen, ctx)
  defp lay_cycle?({:opt, p}, seen, ctx), do: lay_cycle?(p, seen, ctx)
  defp lay_cycle?(_lay, _seen, _ctx), do: false

  @doc false
  def div_helper(:div), do: "muro_udiv64"
  def div_helper(:rem), do: "muro_urem64"

  @doc false
  # The helper that returns `Opt` of a 64-bit word: tag in r0, low in
  # r1, high in r2. Unsigned division stays `muro_udiv64`.
  def opt_helper(:u64, :div), do: "muro_udiv64"
  def opt_helper(:u64, :rem), do: "muro_urem64"
  def opt_helper(:i64, :div), do: "muro_sdiv64"
  def opt_helper(:i64, :rem), do: "muro_srem64"
  def opt_helper(:i64, :cadd), do: "muro_scadd64"
  def opt_helper(:i64, :csub), do: "muro_scsub64"
  def opt_helper(:i64, :cmul), do: "muro_scmul64"

  # Word offset of the payload in an `Opt`. `Opt` of `U64` or `I64` is
  # tag, pad, value.
  @doc false
  def opt_payload_off(lay, ctx) do
    case shape(lay, ctx) do
      {4, 8, :mem} -> 2
      _ -> 1
    end
  end

  def ctor_index(ctx, data, ctor) do
    case Map.get(ctx.reps, data) do
      {:enum, ctors} ->
        case Enum.find_index(ctors, &(&1 == ctor)) do
          nil -> throw({:scope, "constructor #{ctor} is not of #{data}"})
          i -> i
        end

      _ ->
        throw({:scope, "type #{data} is not an enum"})
    end
  end

  # -- signatures and AAPCS ----------------------------------------------

  def sig(fun, ctx) do
    params =
      Enum.map(fun.params, fn p ->
        name = elem(p, 0)
        {name, demand(ctx, Muro.IR.param_lay(p), "parameter #{name}")}
      end)

    ret = demand(ctx, fun.ret, "result")
    bcat = Map.get(ctx, :bcat)

    if bcat != nil and MapSet.member?(bcat.refused, fun.name) do
      throw({:scope, AsmBcat.non_bytes_reason()})
    end

    hidden = class(ret, ctx) == :mem
    lays = Enum.map(params, &elem(&1, 1))
    uses_buf = bcat != nil and MapSet.member?(bcat.funs, fun.name)

    cond do
      not uses_buf ->
        {locs, stack} = aapcs(lays, if(hidden, do: 1, else: 0), ctx)

        %{
          params: params,
          ret: ret,
          hidden: hidden,
          locs: locs,
          stack: stack,
          buf: :none,
          buf_label: nil,
          buf_locs: locs,
          buf_stack: stack
        }

      not fun.export ->
        ncrn0 = if hidden, do: 2, else: 1
        {locs, stack} = aapcs(lays, ncrn0, ctx)
        buf_label = Map.fetch!(bcat.buf_labels, fun.name)

        %{
          params: params,
          ret: ret,
          hidden: hidden,
          locs: locs,
          stack: stack,
          buf: :ptr,
          buf_label: buf_label,
          buf_locs: locs,
          buf_stack: stack
        }

      MapSet.member?(bcat.called, fun.name) ->
        {locs, stack} = aapcs(lays, 2, ctx)
        {buf_locs, buf_stack} = aapcs(lays, 1, ctx)
        buf_label = Map.fetch!(bcat.buf_labels, fun.name)

        %{
          params: params,
          ret: ret,
          hidden: false,
          locs: locs,
          stack: stack,
          buf: :wrap,
          buf_label: buf_label,
          buf_locs: buf_locs,
          buf_stack: buf_stack
        }

      true ->
        {locs, stack} = aapcs(lays, 2, ctx)

        %{
          params: params,
          ret: ret,
          hidden: false,
          locs: locs,
          stack: stack,
          buf: :slice,
          buf_label: nil,
          buf_locs: locs,
          buf_stack: stack
        }
    end
  end

  @doc false
  def callee_stack(sig), do: if(sig.buf == :none, do: sig.stack, else: sig.buf_stack)

  @doc false
  def callee_locs(sig), do: if(sig.buf == :none, do: sig.locs, else: sig.buf_locs)

  @doc false
  def callee_label(sig, f, names),
    do: if(sig.buf == :none, do: Map.fetch!(names, f), else: sig.buf_label)

  defp demand(ctx, lay, where) do
    try do
      _ = shape(lay, ctx)
      lay
    catch
      :scope ->
        throw({:scope, "#{where} is outside the Cortex-M0 fragment"})

      {:scope, reason} ->
        throw({:scope, "#{where} #{AsmScope.clause(reason)}"})
    end
  end

  # Stage C of the AAPCS base standard: an 8-byte-aligned argument
  # starts at an even register; an argument that fits goes in
  # registers; one that starts in registers before any stack argument
  # is split; the rest go on the stack, 8-byte aligned when needed.
  defp aapcs(lays, ncrn0, ctx) do
    {locs, {_ncrn, nsaa}} =
      Enum.map_reduce(lays, {ncrn0, 0}, fn lay, {ncrn, nsaa} ->
        {w, a, _} = shape(lay, ctx)
        ncrn = if a == 8 and ncrn < 4, do: round_up(ncrn, 2), else: ncrn

        cond do
          w <= 4 - ncrn ->
            {for(i <- 0..(w - 1), do: {:reg, ncrn + i}), {ncrn + w, nsaa}}

          ncrn < 4 and nsaa == 0 ->
            rn = 4 - ncrn
            regs = for i <- 0..(rn - 1), do: {:reg, ncrn + i}
            stack = for i <- 0..(w - rn - 1), do: {:stack, 4 * i}
            {regs ++ stack, {4, 4 * (w - rn)}}

          true ->
            nsaa = if a == 8, do: round_up(nsaa, 8), else: nsaa
            {for(i <- 0..(w - 1), do: {:stack, nsaa + 4 * i}), {4, nsaa + 4 * w}}
        end
      end)

    {locs, round_up(nsaa, 8)}
  end

  defp sig!(st, f) do
    case Map.fetch(st.ctx.sigs, f) do
      {:ok, sig} -> sig
      :error -> throw({:scope, {:call, f}})
    end
  end

  # -- functions ----------------------------------------------------------

  defp emit_fun(fun, st) do
    sig = sig!(st, fun.name)

    case sig.buf do
      :wrap ->
        {wrap_text, st} = emit_buf_wrapper(fun, sig, st)
        {inner_text, st} = emit_fun_body(fun, sig, :ptr, sig.buf_label, false, nil, st)
        {wrap_text <> "\n\n" <> inner_text, st}

      :slice ->
        note = AsmBcat.buffer_comment(fun.name, st.ctx.bcat)
        name = Map.fetch!(st.ctx.names, fun.name)
        emit_fun_body(fun, sig, :slice, name, fun.export, note, st)

      :ptr ->
        emit_fun_body(fun, sig, :ptr, sig.buf_label, false, nil, st)

      :none ->
        name = Map.fetch!(st.ctx.names, fun.name)
        emit_fun_body(fun, sig, :none, name, fun.export, nil, st)
    end
  end

  defp emit_buf_wrapper(fun, sig, st) do
    st = %{st | env: %{}, n: 0, hi: 0, out: sig.buf_stack, cur: nil}
    {cur_slot, st} = alloc(st, 2)

    {pslots, st} =
      Enum.map_reduce(sig.params, st, fn {name, lay}, st ->
        {slot, st} = alloc(st, words(lay, st.ctx))
        {{name, slot, lay}, st}
      end)

    st = %{st | cur: {:local, cur_slot}}
    {body, st} = call_slots(fun.name, Enum.map(pslots, &elem(&1, 1)), nil, st)
    frame = frame_bytes(st)

    saves =
      str("r0", off(st, cur_slot)) ++
        str("r1", off(st, cur_slot + 1)) ++
        param_saves(st, pslots, sig.locs, frame)

    name = Map.fetch!(st.ctx.names, fun.name)
    note = AsmBcat.buffer_comment(fun.name, st.ctx.bcat)
    {finish_fun_text(name, true, note, frame, saves, body), %{st | cur: nil}}
  end

  defp emit_fun_body(fun, sig, buf_mode, name, export?, note, st) do
    body_tm = machine_term(fun, st.ctx)
    plocs = if buf_mode == :ptr, do: sig.buf_locs, else: sig.locs
    st = %{st | env: %{}, n: 0, hi: 0, out: out_area(body_tm, st), cur: nil}
    {rp, st} = if sig.hidden, do: alloc(st, 1), else: {nil, st}

    {cur_info, st} =
      case buf_mode do
        :none ->
          {nil, st}

        :slice ->
          {slot, st} = alloc(st, 2)
          {{:local, slot}, st}

        :ptr ->
          {slot, st} = alloc(st, 1)
          {{:ptr, slot}, st}
      end

    {pslots, st} =
      Enum.map_reduce(sig.params, st, fn {pname, lay}, st ->
        {slot, st} = alloc(st, words(lay, st.ctx))
        {{pname, slot, lay}, st}
      end)

    st = %{
      st
      | env: Map.new(pslots, fn {pname, slot, lay} -> {pname, {slot, lay}} end),
        cur: cur_info
    }

    stream? = buf_mode != :none and MapSet.member?(st.ctx.bcat.stream, fun.name)

    {body, st} =
      cond do
        sig.hidden ->
          w = words(sig.ret, st.ctx)
          {res, st} = alloc(st, w)
          {lines, st} = emit_into(body_tm, sig.ret, res, st)
          {lines ++ copy_out(st, rp, res, w), st}

        stream? ->
          emit_stream_body(body_tm, st)

        true ->
          emit(body_tm, st)
      end

    frame = frame_bytes(st)

    cur_saves =
      case cur_info do
        nil -> []
        {:local, slot} -> str("r0", off(st, slot)) ++ str("r1", off(st, slot + 1))
        {:ptr, slot} -> str(if(sig.hidden, do: "r1", else: "r0"), off(st, slot))
      end

    saves =
      if(rp, do: str("r0", off(st, rp)), else: []) ++
        cur_saves ++
        param_saves(st, pslots, plocs, frame)

    {finish_fun_text(name, export?, note, frame, saves, body), %{st | cur: nil}}
  end

  defp param_saves(st, pslots, locs_list, frame) do
    Enum.flat_map(Enum.zip(pslots, locs_list), fn {{_name, slot, _lay}, locs} ->
      locs
      |> Enum.with_index()
      |> Enum.flat_map(fn
        {{:reg, r}, i} -> str("r#{r}", off(st, slot + i))
        {{:stack, _}, _i} -> []
      end)
    end) ++
      Enum.flat_map(Enum.zip(pslots, locs_list), fn {{_name, slot, _lay}, locs} ->
        locs
        |> Enum.with_index()
        |> Enum.flat_map(fn
          {{:stack, s}, i} -> ldr("r4", frame + 20 + s) ++ str("r4", off(st, slot + i))
          {{:reg, _}, _i} -> []
        end)
      end)
  end

  defp finish_fun_text(name, export?, note, frame, saves, body) do
    glob = if export?, do: [".global #{name}"], else: []
    lead = if note, do: [note], else: []

    (lead ++
       [".text", ".align 1"] ++
       glob ++
       [
         ".type #{name}, %function",
         ".thumb_func",
         "#{name}:",
         "  push {r4, r5, r6, r7, lr}"
       ] ++
       sp_adjust("sub", frame) ++
       saves ++
       body ++
       sp_adjust("add", frame) ++
       ["  pop {r4, r5, r6, r7, pc}", ".size #{name}, .-#{name}"])
    |> AsmAlloc.resolve_joins()
    |> Enum.join("\n")
  end

  defp copy_out(st, rp, res, w) do
    copies =
      0..(w - 1)
      |> Enum.chunk_every(32)
      |> Enum.with_index()
      |> Enum.flat_map(fn {chunk, ci} ->
        bump = if ci > 0, do: ["  adds r1, #128"], else: []

        bump ++
          Enum.flat_map(chunk, fn i ->
            ldr("r0", off(st, res + i)) ++ ["  str r0, [r1, ##{4 * (i - 32 * ci)}]"]
          end)
      end)

    ldr("r1", off(st, rp)) ++ copies ++ ldr("r0", off(st, rp))
  end

  # The outgoing stack-argument area: the widest stack part of any call
  # in the body.
  defp out_area(body, st) do
    body
    |> callees([])
    |> Enum.map(fn f -> callee_stack(sig!(st, f)) end)
    |> Enum.max(fn -> 0 end)
  end

  defp callees({:call, f, args}, acc), do: callees(args, [f | acc])
  defp callees({:bfold, step, caps, z, s}, acc), do: callees([caps, z, s], [step | acc])
  defp callees(t, acc) when is_tuple(t), do: callees(Tuple.to_list(t), acc)
  defp callees(l, acc) when is_list(l), do: Enum.reduce(l, acc, &callees/2)
  defp callees(_, acc), do: acc

  # push of five registers is 20 bytes, so the frame is 4 (mod 8) and a
  # `bl` sees an 8-byte-aligned sp.
  defp frame_bytes(st) do
    raw = st.out + 4 * st.hi
    if rem(raw, 8) == 4, do: raw, else: raw + 4
  end

  # `sub sp, #imm` and `add sp, #imm` take at most 508. A wider frame
  # is several of them.
  defp sp_adjust(op, bytes) do
    full = div(bytes, 508)
    part = rem(bytes, 508)

    List.duplicate("  #{op} sp, #508", full) ++
      if(part > 0, do: ["  #{op} sp, ##{part}"], else: [])
  end

  # -- frame access ------------------------------------------------------

  defp alloc(st, w) do
    base = st.n
    n = base + w
    {base, %{st | n: n, hi: max(st.hi, n)}}
  end

  defp off(st, slot), do: st.out + 4 * slot

  # `ldr`/`str [sp, #imm]` reach 1020. Past that the address is built
  # in r7, which never holds a value.
  defp ldr(r, off) when off <= 1020, do: ["  ldr #{r}, [sp, ##{off}]"]
  defp ldr(r, off), do: far(off) ++ ["  ldr #{r}, [r7]"]
  defp str(r, off) when off <= 1020, do: ["  str #{r}, [sp, ##{off}]"]
  defp str(r, off), do: far(off) ++ ["  str #{r}, [r7]"]
  defp far(off), do: load32("r7", off) ++ ["  add r7, sp, r7"]

  defp addr(r, off) when off <= 1020, do: ["  add #{r}, sp, ##{off}"]
  defp addr(r, off), do: load32(r, off) ++ ["  add #{r}, sp, #{r}"]

  defp load_regs(st, slot, w), do: Enum.flat_map(0..(w - 1), &ldr("r#{&1}", off(st, slot + &1)))
  defp store_regs(st, slot, w), do: Enum.flat_map(0..(w - 1), &str("r#{&1}", off(st, slot + &1)))

  defp load32(r, n) when n >= 0 and n <= 255, do: ["  movs #{r}, ##{n}"]

  defp load32(r, n) when n > 255 and n < 4_294_967_296 do
    [first | rest] =
      [n >>> 24 &&& 255, n >>> 16 &&& 255, n >>> 8 &&& 255, n &&& 255]
      |> Enum.drop_while(&(&1 == 0))

    ["  movs #{r}, ##{first}"] ++
      Enum.flat_map(rest, fn b ->
        ["  lsls #{r}, #{r}, #8"] ++ if(b > 0, do: ["  adds #{r}, ##{b}"], else: [])
      end)
  end

  defp load_addr(r, label, st) do
    {lw, st} = fresh(st)
    {lj, st} = fresh(st)
    {["  ldr #{r}, #{lw}", "  b #{lj}", "  .align 2", "#{lw}:", "  .word #{label}", "#{lj}:"], st}
  end

  defp fresh(st), do: {".L#{st.l}", %{st | l: st.l + 1}}

  defp need(st, helper), do: %{st | used: MapSet.put(st.used, helper)}

  defp lookup!(st, x) do
    case Map.fetch(st.env, x) do
      {:ok, v} -> v
      :error -> throw({:scope, "unbound variable #{x}"})
    end
  end

  defp bind(st, x, slot, lay), do: %{st | env: Map.put(st.env, x, {slot, lay})}

  # -- terms --------------------------------------------------------------

  # A one- or two-word value into r0 (and r1). Slots used inside are
  # free again afterwards.
  defp emit(tm, st) do
    {n, env} = {st.n, st.env}
    {lines, st} = emit0(tm, st)
    {lines, %{st | n: n, env: env}}
  end

  # A struct value into the frame region at `base`.
  defp emit_into(tm, lay, base, st) do
    {n, env} = {st.n, st.env}
    {lines, st} = into0(tm, lay, base, st)
    {lines, %{st | n: n, env: env}}
  end

  # A value in fresh slots (a variable is its own slots). The slots stay
  # reserved until the caller's scope ends.
  defp to_slots({:var, x}, st) do
    {slot, lay} = lookup!(st, x)
    {[], slot, lay, st}
  end

  defp to_slots(tm, st) do
    lay = lay_of(tm, st)
    {w, _a, cls} = shape(lay, st.ctx)

    case cls do
      :mem ->
        {base, st} = alloc(st, w)
        {lines, st} = emit_into(tm, lay, base, st)
        {lines, base, lay, st}

      _ ->
        {lines, st} = emit(tm, st)
        {base, st} = alloc(st, w)
        {lines ++ store_regs(st, base, w), base, lay, st}
    end
  end

  defp emit0({:var, x}, st) do
    {slot, lay} = lookup!(st, x)

    case shape(lay, st.ctx) do
      {w, _, cls} when cls in [:r1, :r2] -> {load_regs(st, slot, w), st}
      _ -> throw({:scope, "variable #{x} is a memory value"})
    end
  end

  defp emit0({:wrd, _k, true, []}, st), do: {["  movs r0, #1"], st}
  defp emit0({:wrd, _k, false, []}, st), do: {["  movs r0, #0"], st}

  defp emit0({:wrd, _k, {:lit, k, n}, []}, st) when k in [:u8, :u32], do: {load32("r0", n), st}

  defp emit0({:wrd, _k, {:lit, k, n}, []}, st) when k in [:u64, :i64] do
    {load32("r0", n &&& 0xFFFFFFFF) ++ load32("r1", n >>> 32), st}
  end

  # Quotient or remainder in r0 (tag) and r1 (value). The helper takes
  # a zero-extended 64-bit pair, so the high halves are zero.
  defp emit0({:wrd, k, op, [a, b]}, st) when k in [:u8, :u32] and op in [:div, :rem] do
    helper = div_helper(op)
    {la, sa, _, st} = to_slots(a, st)
    {lb, st} = emit(b, st)
    narrow = if k == :u8, do: ["  uxtb r1, r1"], else: []

    lines =
      la ++
        lb ++
        ["  movs r2, r0", "  movs r3, #0"] ++
        load_regs(st, sa, 1) ++
        ["  movs r1, #0", "  bl #{helper}"] ++
        narrow

    {lines, need(st, helper)}
  end

  # Signed order. High words decide when they differ; equal high words
  # fall through to an unsigned compare of the low words.
  defp emit0({:wrd, :i64, op, [a, b]}, st) when op in [:lt, :le] do
    helper = if op == :lt, do: "muro_slt64", else: "muro_sle64"
    {la, sa, _, st} = to_slots(a, st)
    {lb, st} = emit(b, st)

    lines =
      la ++
        lb ++
        ["  movs r2, r0", "  movs r3, r1"] ++
        load_regs(st, sa, 2) ++
        ["  bl #{helper}"]

    {lines, need(st, helper)}
  end

  defp emit0({:wrd, :i64, op, [a, b]}, st)
       when op in [:add, :sub, :mul, :and, :or, :xor, :eq] do
    {la, sa, _lay, st} = to_slots(a, st)
    {lb, st} = emit(b, st)
    {lop, st} = word_op(:i64, op, st)

    {la ++ lb ++ ["  movs r2, r0", "  movs r3, r1"] ++ load_regs(st, sa, 2) ++ lop, st}
  end

  defp emit0({:wrd, k, op, [a, b]}, st)
       when k in [:u8, :u32, :u64] and
              op in [:add, :sub, :mul, :and, :or, :xor, :eq, :lt, :le] do
    w = if k == :u64, do: 2, else: 1
    {la, sa, _lay, st} = to_slots(a, st)
    {lb, st} = emit(b, st)
    move = if w == 2, do: ["  movs r2, r0", "  movs r3, r1"], else: ["  movs r2, r0"]
    {lop, st} = word_op(k, op, st)
    {la ++ lb ++ move ++ load_regs(st, sa, w) ++ lop, st}
  end

  defp emit0({:wrd, k, :not, [a]}, st) when k in [:u8, :u32, :u64, :i64] do
    {la, st} = emit(a, st)

    lop =
      case k do
        :u8 -> ["  mvns r0, r0", "  uxtb r0, r0"]
        :u32 -> ["  mvns r0, r0"]
        k when k in [:u64, :i64] -> ["  mvns r0, r0", "  mvns r1, r1"]
      end

    {la ++ lop, st}
  end

  defp emit0({:wrd, k, {:cast, k}, [a]}, st) when k in [:u8, :u32, :u64, :i64] do
    src = lay_of(a, st)
    {la, st} = emit(a, st)

    lop =
      case {src, k} do
        {s, :u8} when s in [:u8] -> []
        {s, :u8} when s in [:u32, :u64, :i64] -> ["  uxtb r0, r0"]
        {s, :u32} when s in [:u8, :u32, :u64, :i64] -> []
        {s, dest} when s in [:u8, :u32] and dest in [:u64, :i64] -> ["  movs r1, #0"]
        {s, dest} when s in [:u64, :i64] and dest in [:u64, :i64] -> []
        _ -> throw({:scope, AsmScope.cast_reason(src, k)})
      end

    {la ++ lop, st}
  end

  # toU8 / toU32 / toU64 / toI64 of a Nat. A closed numeral is the
  # residue. An open Nat is the checked word for U8, U32, and U64: the
  # low bits, with the high word discarded, or both words for U64.
  # toI64 of an open Nat stays outside this image.
  defp emit0({:wrd, k, {:of, k}, [t]}, st) when k in [:u8, :u32, :u64, :i64] do
    case Muro.Word.nat_closed(t) do
      {:ok, n} ->
        emit0({:wrd, k, {:lit, k, Muro.Word.residue(k, n)}, []}, st)

      :error ->
        if k != :i64 and lay_of(t, st) == :nat do
          nat_to_word(k, t, st)
        else
          throw({:scope, AsmScope.open_nat(k)})
        end
    end
  end

  defp emit0({:wrd, k, :ton, [t]}, st) when k in [:u8, :u32, :u64] do
    {lt, st} = emit(t, st)

    case k do
      :u64 ->
        {lt, st}

      :u8 ->
        {lt ++ ["  uxtb r0, r0", "  movs r1, #0"], st}

      :u32 ->
        {lt ++ ["  movs r1, #0"], st}
    end
  end

  defp emit0({:wrd, k, op, [a, amt]}, st)
       when k in [:u8, :u32, :u64, :i64] and op in [:shl, :shr] do
    case Muro.Word.nat_closed(amt) do
      {:ok, s} ->
        {la, st} = emit(a, st)
        {la ++ shift(k, op, s), st}

      :error ->
        throw({:scope, AsmScope.open_shift(k)})
    end
  end

  defp emit0({:wrd, _k, :some, [t]}, st) do
    case class(lay_of(t, st), st.ctx) do
      :r1 ->
        {lt, st} = emit(t, st)
        {lt ++ ["  movs r1, r0", "  movs r0, #1"], st}

      _ ->
        throw({:scope, "wsome payload is not a one-word value"})
    end
  end

  defp emit0({:wrd, _k, :none, []}, st), do: {["  movs r0, #0", "  movs r1, #0"], st}

  defp emit0({:con, data, ctor, []}, st) do
    {load32("r0", ctor_index(st.ctx, data, ctor)), st}
  end

  # A struct of one one-word field is that word.
  defp emit0({:con, data, _ctor, [arg]}, st) do
    case shape({:data, data}, st.ctx) do
      {1, 4, :r1} -> emit(arg, st)
      _ -> throw({:scope, "constructor of #{data} is not a one-word value"})
    end
  end

  defp emit0({:call, f, args}, st) do
    sig = sig!(st, f)
    if sig.hidden, do: throw({:scope, "call of #{f} returns a memory value"})
    call(f, args, nil, st)
  end

  defp emit0({:let, x, lay, _g, val, body}, st) do
    {lv, slot, st} = bind_let(val, lay, st)
    {lb, st} = emit(body, bind(st, x, slot, lay))
    {lv ++ lb, st}
  end

  defp emit0({:match, s, arms}, st), do: match(s, arms, :reg, st)

  defp emit0({:byt, ""}, st) do
    {la, st} = load_addr("r0", "muro_empty_bytes", need(st, "muro_empty_bytes"))
    {la ++ ["  movs r1, #0"], st}
  end

  defp emit0({:byt, bin}, st) when is_binary(bin) do
    {lab, st} = rod_put(st, bin)
    {la, st} = load_addr("r0", lab, st)
    {la ++ load32("r1", byte_size(bin)), st}
  end

  defp emit0({:bcat, _, _} = tm, st) do
    if is_nil(st.cur), do: throw({:scope, AsmScope.term(tm)})
    pieces = AsmBcat.flatten(tm)

    case AsmBcat.last_non_stream(pieces, st.ctx.bcat) do
      nil ->
        {start_slot, st} = alloc(st, 1)
        lstart = load_cur_p("r0", st) ++ str("r0", off(st, start_slot))

        {lbody, st} =
          Enum.reduce(pieces, {[], st}, fn p, {acc, st} ->
            {lp, st} = emit_append(p, st)
            {acc ++ lp, st}
          end)

        {lstart ++ lbody ++ finish_slice(start_slot, st), st}

      last_ns ->
        {prefix, suffix} = Enum.split(pieces, last_ns + 1)

        {lpre, items, st} =
          Enum.reduce(prefix, {[], [], st}, fn p, {acc, items, st} ->
            case p do
              {:byt, _} ->
                {acc, items ++ [{:defer, p}], st}

              {:var, _} ->
                {acc, items ++ [{:defer, p}], st}

              _ ->
                {lp, slot, _lay, st} = to_slots(p, st)
                {acc ++ lp, items ++ [{:slot, slot}], st}
            end
          end)

        {start_slot, st} = alloc(st, 1)
        lstart = load_cur_p("r0", st) ++ str("r0", off(st, start_slot))

        {lput, st} =
          Enum.reduce(items, {[], st}, fn
            {:defer, p}, {acc, st} ->
              {lp, st} = emit_append(p, st)
              {acc ++ lp, st}

            {:slot, slot}, {acc, st} ->
              lp =
                ldr("r1", off(st, slot)) ++
                  ldr("r2", off(st, slot + 1)) ++
                  load_cur_ptr("r0", st) ++
                  ["  bl muro_bytes_put"]

              {acc ++ lp, need(st, "muro_bytes_put")}
          end)

        {lsuf, st} =
          Enum.reduce(suffix, {[], st}, fn p, {acc, st} ->
            {lp, st} = emit_append(p, st)
            {acc ++ lp, st}
          end)

        {lpre ++ lstart ++ lput ++ lsuf ++ finish_slice(start_slot, st), st}
    end
  end

  defp emit0({:blen, s}, st) do
    {ls, st} = emit(s, st)
    {ls ++ ["  movs r0, r1", "  movs r1, #0"], st}
  end

  defp emit0({:bget, s, i}, st) do
    {ls, ss, _lay, st} = to_slots(s, st)
    {li, st} = emit(i, st)
    {lnone, st} = fresh(st)
    {ldone, st} = fresh(st)

    lines =
      ls ++
        li ++
        ldr("r2", off(st, ss)) ++
        ldr("r3", off(st, ss + 1)) ++
        [
          "  cmp r1, #0",
          "  bne #{lnone}",
          "  cmp r0, r3",
          "  bhs #{lnone}",
          "  ldrb r1, [r2, r0]",
          "  movs r0, #1",
          "  b #{ldone}",
          "#{lnone}:",
          "  movs r0, #0",
          "  movs r1, #0",
          "#{ldone}:"
        ]

    {lines, st}
  end

  defp emit0({:bsub, s, o, n}, st) do
    {ls, ss, _, st} = to_slots(s, st)
    {lo, so, _, st} = to_slots(o, st)
    {ln, st} = emit(n, st)
    {lempty, st} = fresh(st)
    {ldone, st} = fresh(st)
    {le, st} = load_addr("r0", "muro_empty_bytes", need(st, "muro_empty_bytes"))

    lines =
      ls ++
        lo ++
        ln ++
        ldr("r2", off(st, so)) ++
        ldr("r3", off(st, so + 1)) ++
        [
          "  orrs r3, r1",
          "  cmp r3, #0",
          "  bne #{lempty}"
        ] ++
        ldr("r3", off(st, ss + 1)) ++
        [
          "  cmp r2, r3",
          "  bhi #{lempty}",
          "  subs r3, r3, r2",
          "  cmp r0, r3",
          "  bhi #{lempty}"
        ] ++
        ldr("r3", off(st, ss)) ++
        [
          "  adds r3, r3, r2",
          "  movs r1, r0",
          "  movs r0, r3",
          "  b #{ldone}",
          "#{lempty}:"
        ] ++ le ++ ["  movs r1, #0", "#{ldone}:"]

    {lines, st}
  end

  defp emit0({:beq, a, b}, st) do
    {la, sa, _, st} = to_slots(a, st)
    {lb, st} = emit(b, st)

    {la ++
       lb ++
       ["  movs r2, r0", "  movs r3, r1"] ++
       load_regs(st, sa, 2) ++ ["  bl muro_slice_eq"], need(st, "muro_slice_eq")}
  end

  defp emit0({tag, s, b}, st) when tag in [:btil, :baft] do
    helper = if tag == :btil, do: "muro_slice_until", else: "muro_slice_after"
    st = if tag == :baft, do: need(st, "muro_empty_bytes"), else: st
    {ls, ss, _, st} = to_slots(s, st)
    {lb, st} = emit(b, st)

    {ls ++ lb ++ ["  movs r2, r0"] ++ load_regs(st, ss, 2) ++ ["  bl #{helper}"],
     need(st, helper)}
  end

  # sliceFold: a counted loop over the host buffer. Each octet is
  # loaded, (p, n) advances, and the step runs on the captures, the
  # octet, the rest, and the accumulator. Nothing is allocated.
  defp emit0({:bfold, step, caps, z, s}, st) do
    lay = sig!(st, step).ret
    {aw, _, cls} = shape(lay, st.ctx)
    if cls == :mem, do: throw({:scope, "sliceFold step #{step} returns a memory value"})
    {acc, st} = alloc(st, aw)
    {lines, st} = fold(step, caps, z, s, acc, st)
    {lines ++ load_regs(st, acc, aw), st}
  end

  defp emit0(:ze, st), do: {["  movs r0, #0", "  movs r1, #0"], st}

  defp emit0({:nat, n}, st) when is_integer(n) and n >= 0 do
    if n > NatPrim.u64_max() do
      throw({:nat_range, NatPrim.numeral_error()})
    else
      lo = n &&& 0xFFFFFFFF
      hi = n >>> 32 &&& 0xFFFFFFFF
      {load32("r0", lo) ++ load32("r1", hi), st}
    end
  end

  defp emit0({:su, t}, st) do
    {lt, st} = emit(t, st)
    {lok, st} = fresh(st)

    lines =
      lt ++
        [
          "  movs r2, #1",
          "  movs r3, #0",
          "  adds r0, r0, r2",
          "  adcs r1, r1, r3",
          "  bcc #{lok}",
          "  bl muro_trap",
          "#{lok}:"
        ]

    {lines, need(st, "muro_trap")}
  end

  defp emit0({:nchk, :plus, a, b}, st) do
    {la, sa, _, st} = to_slots(a, st)
    {lb, st} = emit(b, st)
    {lok, st} = fresh(st)

    lines =
      la ++
        lb ++
        ["  movs r2, r0", "  movs r3, r1"] ++
        load_regs(st, sa, 2) ++
        [
          "  adds r0, r0, r2",
          "  adcs r1, r1, r3",
          "  bcc #{lok}",
          "  bl muro_trap",
          "#{lok}:"
        ]

    {lines, need(st, "muro_trap")}
  end

  defp emit0({:nchk, :times, a, b}, st) do
    {la, sa, _, st} = to_slots(a, st)
    {lb, st} = emit(b, st)

    lines =
      la ++
        lb ++
        ["  movs r2, r0", "  movs r3, r1"] ++
        load_regs(st, sa, 2) ++
        ["  bl muro_nmul64"]

    {lines, st |> need("muro_nmul64") |> need("muro_nmul_wide") |> need("muro_trap")}
  end

  defp emit0(tm, _st), do: throw({:scope, AsmScope.term(tm)})

  defp nat_to_word(:u64, t, st), do: emit(t, st)

  defp nat_to_word(:u32, t, st) do
    {lt, st} = emit(t, st)
    {lt, st}
  end

  defp nat_to_word(:u8, t, st) do
    {lt, st} = emit(t, st)
    {lt ++ ["  uxtb r0, r0"], st}
  end

  # The accumulator lives at `acc`. A struct step writes it in place:
  # the callee has copied its by-value arguments before it writes.
  defp fold(step, caps, z, s, acc, st) do
    sig = sig!(st, step)
    lay = sig.ret
    {aw, _, cls} = shape(lay, st.ctx)

    {lcaps, cslots, st} =
      Enum.reduce(caps, {[], [], st}, fn c, {ls, cs, st} ->
        {lc, sc, _, st} = to_slots(cap_term(c), st)
        {ls ++ lc, cs ++ [sc], st}
      end)

    {lz, st} =
      if cls == :mem do
        emit_into(z, lay, acc, st)
      else
        {lz, st} = emit(z, st)
        {lz ++ store_regs(st, acc, aw), st}
      end

    {ls, st} = emit(s, st)
    {cur, st} = alloc(st, 2)
    {bslot, st} = alloc(st, 1)
    {lloop, st} = fresh(st)
    {lbody, st} = fresh(st)
    {ldone, st} = fresh(st)
    dest = if cls == :mem, do: acc, else: nil
    {lcall, st} = call_slots(step, cslots ++ [bslot, cur, acc], dest, st)
    keep = if cls == :mem, do: [], else: store_regs(st, acc, aw)

    lines =
      lcaps ++
        lz ++
        ls ++
        store_regs(st, cur, 2) ++
        ["#{lloop}:"] ++
        ldr("r1", off(st, cur + 1)) ++
        ["  cmp r1, #0", "  bne #{lbody}", join_to(ldone), "#{lbody}:"] ++
        ldr("r0", off(st, cur)) ++
        ["  ldrb r2, [r0]", "  adds r0, #1", "  subs r1, #1"] ++
        store_regs(st, cur, 2) ++
        str("r2", off(st, bslot)) ++
        lcall ++
        keep ++
        [join_to(lloop), "#{ldone}:"]

    {lines, st}
  end

  defp cap_term({_name, tm}), do: tm
  defp cap_term(tm), do: tm

  # A struct into the region at base.
  defp into0({:var, x}, _lay, base, st) do
    {slot, lay} = lookup!(st, x)
    w = words(lay, st.ctx)

    lines =
      Enum.flat_map(0..(w - 1), fn i ->
        ldr("r0", off(st, slot + i)) ++ str("r0", off(st, base + i))
      end)

    {lines, st}
  end

  defp into0({:con, data, _ctor, args}, {:data, data}, base, st) do
    {fields, _w, _a} = struct_of(data, st.ctx)

    if length(fields) != length(args),
      do: throw({:scope, "constructor of #{data} has #{length(args)} arguments"})

    {_f, words, _a} = struct_of(data, st.ctx)

    covered =
      Enum.flat_map(fields, fn {_f, flay, foff} ->
        Enum.to_list(foff..(foff + words(flay, st.ctx) - 1))
      end)

    pad =
      case for(i <- 0..(words - 1), i not in covered, do: i) do
        [] -> []
        ws -> ["  movs r0, #0"] ++ Enum.flat_map(ws, &str("r0", off(st, base + &1)))
      end

    {lines, st} = into_fields(fields, args, base, st)
    {lines ++ pad, st}
  end

  defp into0({:call, f, args}, _lay, base, st) do
    unless sig!(st, f).hidden, do: throw({:scope, "call of #{f} returns a register value"})
    call(f, args, base, st)
  end

  # `divi` and `remi` of `U64` are `Opt U64`. The same shape holds an
  # `I64` quotient, remainder, or checked result. Tag 0 is the empty
  # option: a zero divisor, the signed minimum over -1, or a checked
  # result outside [-2^63, 2^63-1].
  defp into0({:wrd, k, op, [a, b]}, {:opt, k}, base, st)
       when (k == :u64 and op in [:div, :rem]) or
              (k == :i64 and op in [:div, :rem, :cadd, :csub, :cmul]) do
    helper = opt_helper(k, op)
    {la, sa, _, st} = to_slots(a, st)
    {lb, sb, _, st} = to_slots(b, st)

    lines =
      la ++
        lb ++
        ldr("r2", off(st, sb)) ++
        ldr("r3", off(st, sb + 1)) ++
        load_regs(st, sa, 2) ++
        ["  bl #{helper}"] ++
        str("r0", off(st, base)) ++
        ["  movs r3, #0"] ++
        str("r3", off(st, base + 1)) ++
        str("r1", off(st, base + 2)) ++
        str("r2", off(st, base + 3))

    {lines, need(st, helper)}
  end

  defp into0({:wrd, _, :some, [t]}, {:opt, k}, base, st) when k in [:u64, :i64] do
    {lt, st} = emit(t, st)

    lines =
      lt ++
        ["  movs r2, #1", "  movs r3, #0"] ++
        str("r2", off(st, base)) ++
        str("r3", off(st, base + 1)) ++
        str("r0", off(st, base + 2)) ++
        str("r1", off(st, base + 3))

    {lines, st}
  end

  defp into0({:wrd, _, :none, []}, {:opt, k}, base, st) when k in [:u64, :i64] do
    lines = ["  movs r0, #0"] ++ Enum.flat_map(0..3, &str("r0", off(st, base + &1)))
    {lines, st}
  end

  defp into0({:let, x, lay, _g, val, body}, rlay, base, st) do
    {lv, slot, st} = bind_let(val, lay, st)
    {lb, st} = emit_into(body, rlay, base, bind(st, x, slot, lay))
    {lv ++ lb, st}
  end

  defp into0({:match, s, arms}, lay, base, st), do: match(s, arms, {:into, lay, base}, st)

  defp into0({:bfold, step, caps, z, s}, _lay, base, st) do
    if class(sig!(st, step).ret, st.ctx) != :mem,
      do: throw({:scope, "sliceFold step #{step} returns a register value"})

    fold(step, caps, z, s, base, st)
  end

  defp into0(tm, _lay, _base, _st), do: throw({:scope, AsmScope.term(tm)})

  # A `let` whose annotation is a composite uses that layout. `wnone`
  # on its own is the two-word opaque option, which is narrower than
  # `Opt U64` or `Opt I64`.
  defp bind_let(val, lay, st) do
    _ = shape(lay, st.ctx)

    if class(lay, st.ctx) == :mem do
      {w, _, _} = shape(lay, st.ctx)
      {base, st} = alloc(st, w)
      {lines, st} = emit_into(val, lay, base, st)
      {lines, base, st}
    else
      {lines, slot, _, st} = to_slots(val, st)
      {lines, slot, st}
    end
  end

  defp into_fields(fields, args, base, st) do
    Enum.zip(fields, args)
    |> Enum.reduce({[], st}, fn {{_f, flay, foff}, arg}, {acc, st} ->
      {fw, _, fcls} = shape(flay, st.ctx)

      if fcls == :mem do
        {lines, st} = emit_into(arg, flay, base + foff, st)
        {acc ++ lines, st}
      else
        {lines, st} = emit(arg, st)
        {acc ++ lines ++ store_regs(st, base + foff, fw), st}
      end
    end)
  end

  # -- calls --------------------------------------------------------------

  defp call(f, args, dest, st) do
    sig = sig!(st, f)

    if length(args) != length(sig.params),
      do: throw({:scope, "call of #{f} has #{length(args)} arguments"})

    {largs, slots, st} =
      Enum.zip(args, sig.params)
      |> Enum.reduce({[], [], st}, fn {a, {_name, lay}}, {ls, ss, st} ->
        {la, sa, st} = bind_let(a, lay, st)
        {ls ++ la, ss ++ [sa], st}
      end)

    {lcall, st} = call_slots(f, slots, dest, st)
    {largs ++ lcall, st}
  end

  defp emit_stream_body(tm, st) do
    {n, env} = {st.n, st.env}
    {start_slot, st} = alloc(st, 1)
    lstart = load_cur_p("r0", st) ++ str("r0", off(st, start_slot))
    {lbody, st} = emit_append(tm, st)
    lines = lstart ++ lbody ++ finish_slice(start_slot, st)
    {lines, %{st | n: n, env: env}}
  end

  defp emit_append(tm, st) do
    {n, env} = {st.n, st.env}
    {lines, st} = append0(tm, st)
    {lines, %{st | n: n, env: env}}
  end

  defp append0({:byt, ""}, st), do: {[], st}

  defp append0({:bcat, a, b}, st) do
    {la, st} = emit_append(a, st)
    {lb, st} = emit_append(b, st)
    {la ++ lb, st}
  end

  defp append0({:call, f, args} = tm, st) do
    if MapSet.member?(st.ctx.bcat.stream, f) and
         not Enum.any?(args, &AsmBcat.term_uses_bcat?(&1, st.ctx.bcat.funs)) do
      call(f, args, nil, st)
    else
      append_slice(tm, st)
    end
  end

  defp append0({:let, x, lay, _g, val, body} = tm, st) do
    if not AsmBcat.term_uses_bcat?(val, st.ctx.bcat.funs) and
         AsmBcat.pure_stream_tm?(body, st.ctx.bcat) do
      {lv, slot, st} = bind_let(val, lay, st)
      {lb, st} = emit_append(body, bind(st, x, slot, lay))
      {lv ++ lb, st}
    else
      append_slice(tm, st)
    end
  end

  defp append0({:match, scrut, arms} = tm, st) do
    if not AsmBcat.term_uses_bcat?(scrut, st.ctx.bcat.funs) and
         Enum.all?(arms, fn {:arm, _, _, b} -> AsmBcat.pure_stream_tm?(b, st.ctx.bcat) end) do
      match(scrut, arms, :append, st)
    else
      append_slice(tm, st)
    end
  end

  defp append0(tm, st), do: append_slice(tm, st)

  defp append_slice(tm, st) do
    {lt, st} = emit(tm, st)

    lines =
      lt ++
        ["  movs r2, r1", "  movs r1, r0"] ++
        load_cur_ptr("r0", st) ++
        ["  bl muro_bytes_put"]

    {lines, need(st, "muro_bytes_put")}
  end

  defp load_cur_ptr(r, %{cur: {:local, slot}} = st), do: addr(r, off(st, slot))
  defp load_cur_ptr(r, %{cur: {:ptr, slot}} = st), do: ldr(r, off(st, slot))

  defp load_cur_p(r, %{cur: {:local, slot}} = st), do: ldr(r, off(st, slot))

  defp load_cur_p(r, %{cur: {:ptr, slot}} = st) do
    ldr(r, off(st, slot)) ++ ["  ldr #{r}, [#{r}]"]
  end

  defp finish_slice(start_slot, st) do
    load_cur_p("r1", st) ++ ldr("r0", off(st, start_slot)) ++ ["  subs r1, r1, r0"]
  end

  defp call_slots(f, slots, dest, st) do
    sig = sig!(st, f)
    fname = callee_label(sig, f, st.ctx.names)
    clocs = callee_locs(sig)
    pairs = Enum.zip(clocs, slots)

    stack =
      Enum.flat_map(pairs, fn {locs, slot} ->
        locs
        |> Enum.with_index()
        |> Enum.flat_map(fn
          {{:stack, s}, i} -> ldr("r0", off(st, slot + i)) ++ str("r0", s)
          _ -> []
        end)
      end)

    regs =
      Enum.flat_map(pairs, fn {locs, slot} ->
        locs
        |> Enum.with_index()
        |> Enum.flat_map(fn
          {{:reg, r}, i} -> ldr("r#{r}", off(st, slot + i))
          _ -> []
        end)
      end)

    cur =
      if sig.buf != :none do
        if is_nil(st.cur), do: throw({:scope, AsmBcat.non_bytes_reason()})
        load_cur_ptr(if(sig.hidden, do: "r1", else: "r0"), st)
      else
        []
      end

    hidden = if sig.hidden, do: addr("r0", off(st, dest)), else: []
    {stack ++ regs ++ cur ++ hidden ++ ["  bl #{fname}"], st}
  end

  # -- match --------------------------------------------------------------

  defp arm_body(tm, :reg, st), do: emit(tm, st)
  defp arm_body(tm, {:into, lay, base}, st), do: emit_into(tm, lay, base, st)
  defp arm_body(tm, :append, st), do: emit_append(tm, st)

  defp match(s, arms, mode, st) do
    case lay_of(s, st) do
      :wbool ->
        {ls, st} = emit(s, st)
        idx = fn {:arm, c, [], _} -> Map.get(%{"wfalse" => 0, "wtrue" => 1}, c) end
        dispatch(ls, arms, idx, mode, st)

      {:opt, _} = olay ->
        idx = fn {:arm, c, _bs, _} -> Map.get(%{"wnone" => 0, "wsome" => 1}, c) end

        case shape(olay, st.ctx) do
          {2, _, :r2} ->
            {ls, st} = emit(s, st)
            payload = opt_payload(olay)

            {bind_lines, st} =
              case Enum.find(arms, &match?({:arm, "wsome", [_], _}, &1)) do
                {:arm, "wsome", [b], _} ->
                  {slot, st} = alloc(st, 1)
                  {str("r1", off(st, slot)), bind(st, b, slot, payload)}

                nil ->
                  {[], st}
              end

            dispatch(ls ++ bind_lines, arms, idx, mode, st)

          {4, 8, :mem} ->
            {ls, base, _, st} = to_slots(s, st)
            payload = opt_payload(olay)
            poff = opt_payload_off(olay, st.ctx)

            st =
              case Enum.find(arms, &match?({:arm, "wsome", [_], _}, &1)) do
                {:arm, "wsome", [b], _} -> bind(st, b, base + poff, payload)
                nil -> st
              end

            dispatch(ls ++ ldr("r0", off(st, base)), arms, idx, mode, st)
        end

      {:data, name} ->
        case Map.get(st.ctx.reps, name) do
          {:enum, _} ->
            {ls, st} = emit(s, st)
            idx = fn {:arm, c, [], _} -> ctor_index(st.ctx, name, c) end
            dispatch(ls, arms, idx, mode, st)

          {kind, [{ctor, _}]} when kind in [:value, :boxed] ->
            {fields, _w, _a} = struct_of(name, st.ctx)

            case arms do
              [{:arm, ^ctor, bs, body}] when length(bs) == length(fields) ->
                {ls, base, _, st} = to_slots(s, st)

                st =
                  Enum.zip(bs, fields)
                  |> Enum.reduce(st, fn {b, {_f, flay, foff}}, st ->
                    bind(st, b, base + foff, flay)
                  end)

                {lb, st} = arm_body(body, mode, st)
                {ls ++ lb, st}

              _ ->
                throw({:scope, "match on #{name} is not one constructor arm"})
            end

          _ ->
            throw({:scope, "match on #{name} has no protocol layout"})
        end

      :nat ->
        nat_match(s, arms, mode, st)

      lay ->
        throw({:scope, "match on #{AsmScope.layout_name(lay)} has no Cortex-M0 lowering"})
    end
  end

  # zero, then suc. The nonzero arm decrements with a 64-bit borrow.
  # `beq` only reaches a nearby label, so the zero arm is a join.
  defp nat_match(scrut, [{:arm, "zero", [], zbody}, {:arm, "suc", [pred], sbody}], mode, st) do
    {ls, st} = emit(scrut, st)
    {pslot, st} = alloc(st, 2)
    {lzero, st} = fresh(st)
    {lsuc, st} = fresh(st)
    {ljoin, st} = fresh(st)
    env = st.env

    pre =
      ls ++
        [
          "  movs r2, r0",
          "  orrs r2, r1",
          "  bne #{lsuc}",
          join_to(lzero),
          "#{lsuc}:",
          "  movs r2, #0",
          "  subs r0, r0, #1",
          "  sbcs r1, r1, r2"
        ] ++ store_regs(st, pslot, 2)

    {lb_suc, st} = arm_body(sbody, mode, bind(st, pred, pslot, :nat))
    {lb_zero, st} = arm_body(zbody, mode, %{st | env: env})

    {pre ++ lb_suc ++ [join_to(ljoin), "#{lzero}:"] ++ lb_zero ++ [join_to(ljoin), "#{ljoin}:"],
     st}
  end

  defp nat_match(_scrut, _arms, _mode, _st),
    do: throw({:scope, "match on Nat is not zero then suc"})

  defp opt_payload({:opt, :opaque}), do: :u8
  defp opt_payload({:opt, p}), do: p

  # The scrutinee is in r0. Each arm but the last is a compare and a
  # jump to that arm (a `muro_join` marker, resolved below). The last
  # arm falls through.
  # A jump to a block of this function. The marker becomes `b`, or `bl`
  # when the function is too long for the narrow branch (see
  # `AsmAlloc.resolve_joins/1`). The block is left by another jump or by
  # the function epilogue (`pop {..., pc}`), never through the `lr` that
  # a `bl` would set.
  defp join_to(label), do: "  #{AsmAlloc.join_marker()} #{label}"

  defp dispatch(pre, arms, idx, mode, st) do
    Enum.each(arms, fn arm ->
      if idx.(arm) == nil, do: throw({:scope, "match arm is not a constructor of the scrutinee"})
    end)

    {join, st} = fresh(st)
    {init, [last]} = Enum.split(arms, -1)

    {tests, labelled, st} =
      Enum.reduce(init, {[], [], st}, fn arm, {ts, lb, st} ->
        {lab, st} = fresh(st)
        {skip, st} = fresh(st)
        i = idx.(arm)
        t = ["  cmp r0, ##{i}", "  bne #{skip}", join_to(lab), "#{skip}:"]
        {ts ++ t, lb ++ [{lab, arm}], st}
      end)

    {:arm, _, _, lbody} = last
    {llast, st} = arm_body(lbody, mode, st)

    {rest, st} =
      Enum.reduce(labelled, {[], st}, fn {lab, {:arm, _, _, body}}, {acc, st} ->
        {lines, st} = arm_body(body, mode, st)
        {acc ++ ["#{lab}:"] ++ lines ++ [join_to(join)], st}
      end)

    {pre ++ tests ++ llast ++ [join_to(join)] ++ rest ++ ["#{join}:"], st}
  end

  # -- word operations ----------------------------------------------------

  # a in r0 (r1), b in r2 (r3). `I64` add, sub, mul, bitwise ops, and
  # equality are the same bit patterns as `U64`. Signed order is
  # `muro_slt64` / `muro_sle64`, not this sequence.
  defp word_op(k, op, st) do
    w = if k in [:u64, :i64], do: 2, else: 1
    narrow = if k == :u8, do: ["  uxtb r0, r0"], else: []

    case {op, w} do
      {:add, 1} ->
        {["  adds r0, r0, r2"] ++ narrow, st}

      {:add, 2} ->
        {["  adds r0, r0, r2", "  adcs r1, r1, r3"], st}

      {:sub, 1} ->
        {["  subs r0, r0, r2"] ++ narrow, st}

      {:sub, 2} ->
        {["  subs r0, r0, r2", "  sbcs r1, r1, r3"], st}

      {:mul, 1} ->
        {["  muls r0, r2, r0"] ++ narrow, st}

      {:mul, 2} ->
        {["  bl muro_umul64"], need(st, "muro_umul64")}

      {:and, 1} ->
        {["  ands r0, r2"], st}

      {:and, 2} ->
        {["  ands r0, r2", "  ands r1, r3"], st}

      {:or, 1} ->
        {["  orrs r0, r2"], st}

      {:or, 2} ->
        {["  orrs r0, r2", "  orrs r1, r3"], st}

      {:xor, 1} ->
        {["  eors r0, r2"], st}

      {:xor, 2} ->
        {["  eors r0, r2", "  eors r1, r3"], st}

      {:eq, 1} ->
        {["  subs r0, r0, r2"] ++ is_zero(), st}

      {:eq, 2} ->
        {["  eors r0, r2", "  eors r1, r3", "  orrs r0, r1"] ++ is_zero(), st}

      # C is set when there is no borrow: a >= b.
      {:lt, 1} ->
        {["  cmp r0, r2"] ++ carry() ++ ["  movs r1, #1", "  eors r0, r1"], st}

      {:lt, 2} ->
        {["  subs r0, r0, r2", "  sbcs r1, r1, r3"] ++
           carry() ++ ["  movs r1, #1", "  eors r0, r1"], st}

      {:le, 1} ->
        {["  cmp r2, r0"] ++ carry(), st}

      {:le, 2} ->
        {["  subs r2, r2, r0", "  sbcs r3, r3, r1"] ++ carry(), st}
    end
  end

  # r0 := 1 when r0 is 0. `negs` leaves C set exactly then.
  defp is_zero, do: ["  negs r1, r0"] ++ carry()
  defp carry, do: ["  movs r0, #0", "  adcs r0, r0"]

  defp shift(:i64, :shr, s), do: ashr64(s)
  defp shift(k, op, s) when k in [:u64, :i64], do: shift64(op, s)

  defp shift(k, op, s) do
    bits = if k == :u8, do: 8, else: 32
    narrow = if k == :u8 and op == :shl, do: ["  uxtb r0, r0"], else: []

    cond do
      s == 0 -> []
      s >= bits -> ["  movs r0, #0"]
      op == :shl -> ["  lsls r0, r0, ##{s}"] ++ narrow
      true -> ["  lsrs r0, r0, ##{s}"]
    end
  end

  defp shift64(_op, 0), do: []
  defp shift64(_op, s) when s >= 64, do: ["  movs r0, #0", "  movs r1, #0"]

  defp shift64(:shl, s) when s < 32,
    do: [
      "  lsls r1, r1, ##{s}",
      "  lsrs r2, r0, ##{32 - s}",
      "  orrs r1, r2",
      "  lsls r0, r0, ##{s}"
    ]

  defp shift64(:shl, 32), do: ["  movs r1, r0", "  movs r0, #0"]
  defp shift64(:shl, s), do: ["  lsls r1, r0, ##{s - 32}", "  movs r0, #0"]

  defp shift64(:shr, s) when s < 32,
    do: [
      "  lsrs r0, r0, ##{s}",
      "  lsls r2, r1, ##{32 - s}",
      "  orrs r0, r2",
      "  lsrs r1, r1, ##{s}"
    ]

  defp shift64(:shr, 32), do: ["  movs r0, r1", "  movs r1, #0"]
  defp shift64(:shr, s), do: ["  lsrs r0, r1, ##{s - 32}", "  movs r1, #0"]

  # Arithmetic shift of the `I64` in r0:r1. The amount is a closed
  # numeral. At or past 64 the result is 0 when the sign bit is clear
  # and all-ones when it is set, matching `Muro.Word.shr/3`.
  @doc false
  def ashr64(0), do: []

  def ashr64(s) when s >= 64 do
    ["  lsrs r2, r1, #31", "  negs r0, r2", "  movs r1, r0"]
  end

  def ashr64(32) do
    ["  lsrs r2, r1, #31", "  movs r0, r1", "  negs r1, r2"]
  end

  def ashr64(s) when s < 32 do
    [
      "  lsrs r3, r1, #31",
      "  lsrs r0, r0, ##{s}",
      "  lsls r2, r1, ##{32 - s}",
      "  orrs r0, r2",
      "  lsrs r1, r1, ##{s}",
      "  negs r3, r3",
      "  movs r2, #1",
      "  lsls r2, r2, ##{32 - s}",
      "  negs r2, r2",
      "  ands r2, r3",
      "  orrs r1, r2"
    ]
  end

  def ashr64(s) when s > 32 and s < 64 do
    k = s - 32

    [
      "  lsrs r3, r1, #31",
      "  lsrs r0, r1, ##{k}",
      "  negs r1, r3",
      "  negs r2, r3",
      "  movs r3, #1",
      "  lsls r3, r3, ##{32 - k}",
      "  negs r3, r3",
      "  ands r2, r3",
      "  orrs r0, r2"
    ]
  end

  # -- layouts of terms ---------------------------------------------------

  defp lay_of(:ze, _st), do: :nat
  defp lay_of({:nat, n}, _st) when is_integer(n) and n >= 0, do: :nat
  defp lay_of({:su, _}, _st), do: :nat
  defp lay_of({:nchk, op, _, _}, _st) when op in [:plus, :times], do: :nat
  defp lay_of({:wrd, _, :ton, _}, _st), do: :nat
  defp lay_of({:var, x}, st), do: elem(lookup!(st, x), 1)
  defp lay_of({:wrd, _, op, _}, _st) when op in [true, false, :eq, :lt, :le], do: :wbool
  defp lay_of({:wrd, _, {:lit, k, _}, []}, _st), do: k
  defp lay_of({:wrd, _, {:cast, k}, _}, _st), do: k
  defp lay_of({:wrd, _, {:of, k}, _}, _st), do: k
  defp lay_of({:wrd, k, :some, _}, _st), do: {:opt, k}
  defp lay_of({:wrd, _, :none, _}, _st), do: {:opt, :opaque}

  defp lay_of({:wrd, k, op, _}, _st)
       when k in [:u8, :u32, :u64] and op in [:div, :rem],
       do: {:opt, k}

  defp lay_of({:wrd, :i64, op, _}, _st)
       when op in [:div, :rem, :cadd, :csub, :cmul],
       do: {:opt, :i64}

  defp lay_of({:wrd, k, op, _}, _st)
       when op in [:add, :sub, :mul, :and, :or, :xor, :not, :shl, :shr],
       do: k

  defp lay_of({:con, d, _c, _}, _st), do: {:data, d}
  defp lay_of({:call, f, _}, st), do: sig!(st, f).ret
  defp lay_of({:bfold, step, _, _, _}, st), do: sig!(st, step).ret
  defp lay_of({:let, x, l, _g, _v, b}, st), do: lay_of(b, bind(st, x, -1, l))
  defp lay_of({:blen, _}, _st), do: :u64
  defp lay_of({:bget, _, _}, _st), do: {:opt, :u8}
  defp lay_of({:beq, _, _}, _st), do: :wbool
  defp lay_of({t, _}, _st) when t in [:byt], do: :slice
  defp lay_of({t, _, _}, _st) when t in [:bcat, :btil, :baft], do: :slice
  defp lay_of({:bsub, _, _, _}, _st), do: :slice

  defp lay_of({:match, s, arms}, st) do
    slay = lay_of(s, st)

    Enum.find_value(arms, {:opt, :opaque}, fn {:arm, c, bs, body} ->
      case lay_of(body, bind_arm(st, slay, c, bs)) do
        {:opt, :opaque} -> nil
        l -> l
      end
    end)
  end

  defp lay_of(tm, _st), do: throw({:scope, AsmScope.term(tm)})

  defp bind_arm(st, :nat, "suc", [b]), do: bind(st, b, -1, :nat)
  defp bind_arm(st, {:opt, _} = olay, "wsome", [b]), do: bind(st, b, -1, opt_payload(olay))

  defp bind_arm(st, {:data, name}, _c, bs) when bs != [] do
    {fields, _, _} = struct_of(name, st.ctx)

    Enum.zip(bs, fields)
    |> Enum.reduce(st, fn {b, {_f, flay, _}}, st -> bind(st, b, -1, flay) end)
  end

  defp bind_arm(st, _lay, _c, _bs), do: st

  defp round_up(n, m), do: div(n + m - 1, m) * m

  # -- runtime ------------------------------------------------------------

  defp helper_texts(used) do
    used = expand_helpers(used)

    head =
      ~w(muro_umul64 muro_nmul64 muro_nmul_wide muro_trap muro_udiv64 muro_urem64 muro_neg64 muro_slt64 muro_sle64 muro_sdiv64 muro_srem64 muro_scadd64 muro_scsub64 muro_scmul64)

    tail = ~w(muro_slice_eq muro_slice_until muro_slice_after muro_bytes_put)
    take = fn names -> for h <- names, MapSet.member?(used, h), do: String.trim(helper(h)) end

    div =
      if MapSet.member?(used, "muro_udiv64") or MapSet.member?(used, "muro_urem64"),
        do: [String.trim(div_body())],
        else: []

    AsmAlloc.resolve_joins(take.(head) ++ div ++ take.(tail))
  end

  # A signed helper calls the unsigned routine it wraps. Recording the
  # wrapper is enough at the call site; the callee is emitted here.
  defp expand_helpers(used) do
    used
    |> pull("muro_nmul64", ~w(muro_nmul_wide muro_trap))
    |> pull("muro_scmul64", ~w(muro_umul64 muro_sdiv64))
    |> pull("muro_sdiv64", ~w(muro_udiv64 muro_neg64))
    |> pull("muro_srem64", ~w(muro_urem64 muro_neg64))
    |> pull("muro_bytes_put", ~w(muro_trap))
  end

  defp pull(used, name, deps) do
    if MapSet.member?(used, name) do
      Enum.reduce(deps, used, &MapSet.put(&2, &1))
    else
      used
    end
  end

  defp rodata_text(st) do
    lits =
      st.rod
      |> Enum.reverse()
      |> Enum.map(fn {lab, bin} ->
        bytes = bin |> :binary.bin_to_list() |> Enum.join(", ")
        rodata_piece(lab, "  .byte #{bytes}", byte_size(bin))
      end)

    empty =
      if MapSet.member?(st.used, "muro_empty_bytes"),
        do: [rodata_piece("muro_empty_bytes", "  .byte 0", 1)],
        else: []

    lits ++ empty
  end

  # A group per literal. `--gc-sections` drops a group nobody calls,
  # and two objects that emit the same bytes keep one copy.
  defp rodata_piece(lab, body, size) do
    Enum.join(
      [
        ".section .rodata.#{lab},\"aG\",%progbits,#{lab},comdat",
        ".weak #{lab}",
        ".align 2",
        "#{lab}:",
        body,
        ".size #{lab}, #{size}"
      ],
      "\n"
    )
  end

  defp rod_put(st, bin) do
    case Enum.find(st.rod, fn {_lab, have} -> have == bin end) do
      {lab, _} ->
        {lab, st}

      nil ->
        digest =
          :crypto.hash(:sha256, bin)
          |> Base.encode16(case: :lower)

        lab = "muro_b_#{digest}"

        if Enum.any?(st.rod, fn {have, _} -> have == lab end) do
          raise "asm rodata label collision #{lab}"
        else
          {lab, %{st | rod: [{lab, bin} | st.rod]}}
        end
    end
  end

  # r0:r1 * r2:r3 mod 2^64 into r0:r1. The low words' full product is
  # four 16x16 partial products; the cross terms only reach the high word.
  defp helper("muro_umul64") do
    """
    .text
    .align 1
    .type muro_umul64, %function
    .thumb_func
    muro_umul64:
      push {r4, r5, r6, r7, lr}
      muls r1, r2, r1
      muls r3, r0, r3
      adds r1, r1, r3
      uxth r4, r0
      lsrs r5, r0, #16
      uxth r6, r2
      lsrs r7, r2, #16
      movs r0, r4
      muls r0, r6, r0
      muls r4, r7, r4
      muls r6, r5, r6
      muls r5, r7, r5
      movs r2, #0
      adds r4, r4, r6
      adcs r2, r2
      lsls r2, r2, #16
      adds r5, r5, r2
      lsls r6, r4, #16
      lsrs r4, r4, #16
      adds r0, r0, r6
      adcs r5, r4
      adds r1, r1, r5
      pop {r4, r5, r6, r7, pc}
    .size muro_umul64, .-muro_umul64
    """
  end

  # Checked (r0:r1) * (r2:r3) into r0:r1. A product that does not fit
  # in 64 bits branches to muro_trap. Cortex-M0 has no widening
  # multiply: muro_nmul_wide builds one 32x32 product from 16-bit
  # partials. Both high halves nonzero is an overflow, and so is a
  # carry out of the high word of the cross terms. (2^32-1)^2 fits.
  defp helper("muro_nmul64") do
    """
    .text
    .align 1
    .type muro_nmul64, %function
    .thumb_func
    muro_nmul64:
      push {r4, r5, r6, r7, lr}
      sub sp, #20
      str r0, [sp, #0]
      str r1, [sp, #4]
      str r2, [sp, #8]
      str r3, [sp, #12]
      cmp r1, #0
      beq .Lnmul_lo
      cmp r3, #0
      beq .Lnmul_lo
      bl muro_trap
    .Lnmul_lo:
      ldr r0, [sp, #0]
      ldr r1, [sp, #8]
      bl muro_nmul_wide
      movs r4, r0
      movs r5, r1
      ldr r0, [sp, #4]
      cmp r0, #0
      beq .Lnmul_bhi
      ldr r1, [sp, #8]
      bl muro_nmul_wide
      cmp r1, #0
      beq .Lnmul_add_a
      bl muro_trap
    .Lnmul_add_a:
      adds r5, r5, r0
      bcc .Lnmul_bhi
      bl muro_trap
    .Lnmul_bhi:
      ldr r1, [sp, #12]
      cmp r1, #0
      beq .Lnmul_done
      ldr r0, [sp, #0]
      bl muro_nmul_wide
      cmp r1, #0
      beq .Lnmul_add_b
      bl muro_trap
    .Lnmul_add_b:
      adds r5, r5, r0
      bcc .Lnmul_done
      bl muro_trap
    .Lnmul_done:
      movs r0, r4
      movs r1, r5
      add sp, #20
      pop {r4, r5, r6, r7, pc}
    .size muro_nmul64, .-muro_nmul64
    """
  end

  # (r0 * r1) as a 64-bit product in r0:r1. r4 and r5 are preserved.
  defp helper("muro_nmul_wide") do
    """
    .text
    .align 1
    .type muro_nmul_wide, %function
    .thumb_func
    muro_nmul_wide:
      push {r6, r7, lr}
      uxth r2, r0
      lsrs r3, r0, #16
      uxth r6, r1
      lsrs r7, r1, #16
      movs r0, r2
      muls r0, r6, r0
      movs r1, r2
      muls r1, r7, r1
      movs r2, r3
      muls r2, r6, r2
      muls r3, r7, r3
      lsrs r6, r0, #16
      uxth r7, r1
      adds r6, r6, r7
      uxth r7, r2
      adds r6, r6, r7
      uxth r0, r0
      lsls r7, r6, #16
      orrs r0, r7
      lsrs r6, r6, #16
      lsrs r1, r1, #16
      adds r6, r6, r1
      lsrs r2, r2, #16
      adds r6, r6, r2
      adds r6, r6, r3
      movs r1, r6
      pop {r6, r7, pc}
    .size muro_nmul_wide, .-muro_nmul_wide
    """
  end

  # The breakpoint trap. A HardFault handler in the harness
  # observes it. The body does not return.
  defp helper("muro_trap") do
    """
    .text
    .align 1
    .type muro_trap, %function
    .thumb_func
    muro_trap:
      bkpt #0
      b muro_trap
    .size muro_trap, .-muro_trap
    """
  end

  # (r0:r1) / (r2:r3) into r0 = tag, r1 = low, r2 = high. Tag 0 is a
  # zero divisor. The shared loop is `.Ludiv_go`.
  defp helper("muro_udiv64") do
    """
    .text
    .align 1
    .type muro_udiv64, %function
    .thumb_func
    muro_udiv64:
      push {r4, r5, r6, r7, lr}
      sub sp, #4
      movs r4, #0
      str r4, [sp, #0]
      b .Ludiv_go
    .size muro_udiv64, .-muro_udiv64
    """
  end

  defp helper("muro_urem64") do
    """
    .text
    .align 1
    .type muro_urem64, %function
    .thumb_func
    muro_urem64:
      push {r4, r5, r6, r7, lr}
      sub sp, #4
      movs r4, #1
      str r4, [sp, #0]
      b .Ludiv_go
    .size muro_urem64, .-muro_urem64
    """
  end

  # (r0, r1) == (r2, r3) into r0.
  defp helper("muro_slice_eq") do
    """
    .text
    .align 1
    .type muro_slice_eq, %function
    .thumb_func
    muro_slice_eq:
      cmp r1, r3
      bne .Lseq_no
      push {r4, r5}
      movs r3, #0
    .Lseq_loop:
      cmp r3, r1
      bhs .Lseq_yes
      ldrb r4, [r0, r3]
      ldrb r5, [r2, r3]
      adds r3, #1
      cmp r4, r5
      beq .Lseq_loop
      pop {r4, r5}
    .Lseq_no:
      movs r0, #0
      bx lr
    .Lseq_yes:
      pop {r4, r5}
      movs r0, #1
      bx lr
    .size muro_slice_eq, .-muro_slice_eq
    """
  end

  # (r0, r1) up to the first octet r2, or the whole slice.
  defp helper("muro_slice_until") do
    """
    .text
    .align 1
    .type muro_slice_until, %function
    .thumb_func
    muro_slice_until:
      push {r4}
      movs r3, #0
    .Lsu_loop:
      cmp r3, r1
      bhs .Lsu_done
      ldrb r4, [r0, r3]
      cmp r4, r2
      beq .Lsu_hit
      adds r3, #1
      b .Lsu_loop
    .Lsu_hit:
      movs r1, r3
    .Lsu_done:
      pop {r4}
      bx lr
    .size muro_slice_until, .-muro_slice_until
    """
  end

  # (r0, r1) after the first octet r2, or the empty slice.
  defp helper("muro_slice_after") do
    """
    .text
    .align 1
    .type muro_slice_after, %function
    .thumb_func
    muro_slice_after:
      push {r4}
      movs r3, #0
    .Lsa_loop:
      cmp r3, r1
      bhs .Lsa_none
      ldrb r4, [r0, r3]
      cmp r4, r2
      beq .Lsa_hit
      adds r3, #1
      b .Lsa_loop
    .Lsa_hit:
      adds r3, #1
      adds r0, r0, r3
      subs r1, r1, r3
      pop {r4}
      bx lr
    .Lsa_none:
      ldr r0, =muro_empty_bytes
      movs r1, #0
      pop {r4}
      bx lr
      .ltorg
    .size muro_slice_after, .-muro_slice_after
    """
  end

  # Append `r2` octets from `r1` into the caller cursor `r0 = {p, rem}`.
  # Traps via `muro_trap` when `r2 > rem`. Updates `p` and `rem` in place.
  defp helper("muro_bytes_put") do
    """
    .text
    .align 1
    .type muro_bytes_put, %function
    .thumb_func
    muro_bytes_put:
      push {r4, lr}
      ldr r3, [r0, #4]
      cmp r2, r3
      bls .Lbput_fit
      bl muro_trap
    .Lbput_fit:
      subs r3, r3, r2
      str r3, [r0, #4]
      ldr r3, [r0, #0]
      adds r4, r3, r2
      str r4, [r0, #0]
    .Lbput_loop:
      cmp r2, #0
      beq .Lbput_done
      ldrb r4, [r1]
      strb r4, [r3]
      adds r1, #1
      adds r3, #1
      subs r2, #1
      b .Lbput_loop
    .Lbput_done:
      pop {r4, pc}
    .size muro_bytes_put, .-muro_bytes_put
    """
  end

  # r0:r1 = -r0:r1, wrapping. r2 and r3 are preserved. The minimum
  # negates to itself.
  defp helper("muro_neg64") do
    """
    .text
    .align 1
    .type muro_neg64, %function
    .thumb_func
    muro_neg64:
      push {r2}
      mvns r0, r0
      mvns r1, r1
      movs r2, #1
      adds r0, r0, r2
      movs r2, #0
      adcs r1, r1, r2
      pop {r2}
      bx lr
    .size muro_neg64, .-muro_neg64
    """
  end

  # Signed less-than of r0:r1 and r2:r3 into r0. High words are compared
  # as signed; equal high words compare the low words as unsigned.
  defp helper("muro_slt64") do
    """
    .text
    .align 1
    .type muro_slt64, %function
    .thumb_func
    muro_slt64:
      cmp r1, r3
      blt .Lslt64_yes
      bgt .Lslt64_no
      cmp r0, r2
      blo .Lslt64_yes
    .Lslt64_no:
      movs r0, #0
      bx lr
    .Lslt64_yes:
      movs r0, #1
      bx lr
    .size muro_slt64, .-muro_slt64
    """
  end

  defp helper("muro_sle64") do
    """
    .text
    .align 1
    .type muro_sle64, %function
    .thumb_func
    muro_sle64:
      cmp r1, r3
      blt .Lsle64_yes
      bgt .Lsle64_no
      cmp r0, r2
      bls .Lsle64_yes
    .Lsle64_no:
      movs r0, #0
      bx lr
    .Lsle64_yes:
      movs r0, #1
      bx lr
    .size muro_sle64, .-muro_sle64
    """
  end

  # (r0:r1) / (r2:r3) into r0 = tag, r1 = low, r2 = high. Tag 0 is a
  # zero divisor or the minimum over -1. The quotient is truncated
  # toward zero.
  defp helper("muro_sdiv64") do
    """
    .text
    .align 1
    .type muro_sdiv64, %function
    .thumb_func
    muro_sdiv64:
      push {r4, r5, r6, lr}
      lsrs r4, r1, #31
      lsrs r5, r3, #31
      movs r6, r2
      orrs r6, r3
      beq .Lsdiv64_bad
      movs r6, r2
      adds r6, #1
      bne .Lsdiv64_abs
      movs r6, r3
      adds r6, #1
      bne .Lsdiv64_abs
      cmp r0, #0
      bne .Lsdiv64_abs
      lsrs r6, r1, #31
      beq .Lsdiv64_abs
      lsls r6, r1, #1
      bne .Lsdiv64_abs
      b .Lsdiv64_bad
    .Lsdiv64_abs:
      movs r6, r4
      eors r6, r5
      cmp r5, #0
      beq .Lsdiv64_an
      push {r0, r1}
      movs r0, r2
      movs r1, r3
      bl muro_neg64
      movs r2, r0
      movs r3, r1
      pop {r0, r1}
    .Lsdiv64_an:
      cmp r4, #0
      beq .Lsdiv64_go
      bl muro_neg64
    .Lsdiv64_go:
      bl muro_udiv64
      cmp r6, #0
      beq .Lsdiv64_out
      push {r0, r3}
      movs r0, r1
      movs r1, r2
      bl muro_neg64
      movs r2, r1
      movs r1, r0
      pop {r0, r3}
    .Lsdiv64_out:
      pop {r4, r5, r6, pc}
    .Lsdiv64_bad:
      movs r0, #0
      movs r1, #0
      movs r2, #0
      pop {r4, r5, r6, pc}
    .size muro_sdiv64, .-muro_sdiv64
    """
  end

  # Same calling convention as `muro_sdiv64`. The remainder takes the
  # sign of the dividend.
  defp helper("muro_srem64") do
    """
    .text
    .align 1
    .type muro_srem64, %function
    .thumb_func
    muro_srem64:
      push {r4, r5, r6, lr}
      lsrs r4, r1, #31
      lsrs r5, r3, #31
      movs r6, r2
      orrs r6, r3
      beq .Lsrem64_bad
      movs r6, r2
      adds r6, #1
      bne .Lsrem64_abs
      movs r6, r3
      adds r6, #1
      bne .Lsrem64_abs
      cmp r0, #0
      bne .Lsrem64_abs
      lsrs r6, r1, #31
      beq .Lsrem64_abs
      lsls r6, r1, #1
      bne .Lsrem64_abs
      b .Lsrem64_bad
    .Lsrem64_abs:
      cmp r5, #0
      beq .Lsrem64_an
      push {r0, r1}
      movs r0, r2
      movs r1, r3
      bl muro_neg64
      movs r2, r0
      movs r3, r1
      pop {r0, r1}
    .Lsrem64_an:
      cmp r4, #0
      beq .Lsrem64_go
      bl muro_neg64
    .Lsrem64_go:
      bl muro_urem64
      cmp r4, #0
      beq .Lsrem64_out
      push {r0, r3}
      movs r0, r1
      movs r1, r2
      bl muro_neg64
      movs r2, r1
      movs r1, r0
      pop {r0, r3}
    .Lsrem64_out:
      pop {r4, r5, r6, pc}
    .Lsrem64_bad:
      movs r0, #0
      movs r1, #0
      movs r2, #0
      pop {r4, r5, r6, pc}
    .size muro_srem64, .-muro_srem64
    """
  end

  # r0:r1 + r2:r3 into tag r0, low r1, high r2. Tag 0 when the signed
  # sum is outside [-2^63, 2^63-1]: the operand signs match and the
  # result sign does not.
  defp helper("muro_scadd64") do
    """
    .text
    .align 1
    .type muro_scadd64, %function
    .thumb_func
    muro_scadd64:
      push {r4, r5}
      lsrs r4, r1, #31
      lsrs r5, r3, #31
      adds r0, r0, r2
      adcs r1, r1, r3
      lsrs r2, r1, #31
      cmp r4, r5
      bne .Lscadd64_ok
      cmp r4, r2
      beq .Lscadd64_ok
      movs r0, #0
      movs r1, #0
      movs r2, #0
      pop {r4, r5}
      bx lr
    .Lscadd64_ok:
      movs r2, r1
      movs r1, r0
      movs r0, #1
      pop {r4, r5}
      bx lr
    .size muro_scadd64, .-muro_scadd64
    """
  end

  # Overflow when the operand signs differ and the result sign differs
  # from the minuend.
  defp helper("muro_scsub64") do
    """
    .text
    .align 1
    .type muro_scsub64, %function
    .thumb_func
    muro_scsub64:
      push {r4, r5}
      lsrs r4, r1, #31
      lsrs r5, r3, #31
      subs r0, r0, r2
      sbcs r1, r1, r3
      lsrs r2, r1, #31
      cmp r4, r5
      beq .Lscsub64_ok
      cmp r4, r2
      beq .Lscsub64_ok
      movs r0, #0
      movs r1, #0
      movs r2, #0
      pop {r4, r5}
      bx lr
    .Lscsub64_ok:
      movs r2, r1
      movs r1, r0
      movs r0, #1
      pop {r4, r5}
      bx lr
    .size muro_scsub64, .-muro_scsub64
    """
  end

  # The low 64 bits of the product fit the signed range exactly when
  # dividing that product by the second operand returns the first.
  # A zero second operand is `wsome` of zero. `muro_sdiv64` reports the
  # minimum over -1 as empty, which is the one product that does not fit.
  defp helper("muro_scmul64") do
    """
    .text
    .align 1
    .type muro_scmul64, %function
    .thumb_func
    muro_scmul64:
      push {r4, r5, r6, lr}
      movs r4, r2
      orrs r4, r3
      beq .Lscmul64_zero
      sub sp, #16
      str r0, [sp, #0]
      str r1, [sp, #4]
      str r2, [sp, #8]
      str r3, [sp, #12]
      bl muro_umul64
      movs r4, r0
      movs r5, r1
      ldr r2, [sp, #8]
      ldr r3, [sp, #12]
      movs r0, r4
      movs r1, r5
      bl muro_sdiv64
      cmp r0, #0
      beq .Lscmul64_bad
      ldr r3, [sp, #0]
      cmp r1, r3
      bne .Lscmul64_bad
      ldr r3, [sp, #4]
      cmp r2, r3
      bne .Lscmul64_bad
      movs r0, #1
      movs r1, r4
      movs r2, r5
      add sp, #16
      b .Lscmul64_out
    .Lscmul64_bad:
      movs r0, #0
      movs r1, #0
      movs r2, #0
      add sp, #16
      b .Lscmul64_out
    .Lscmul64_zero:
      movs r0, #1
      movs r1, #0
      movs r2, #0
    .Lscmul64_out:
      pop {r4, r5, r6, pc}
    .size muro_scmul64, .-muro_scmul64
    """
  end

  # Restoring division, 64 rounds. Before each shift the remainder is
  # below 2^63, so the shift fits in two words. Mode 0 at [sp] returns
  # the quotient. Mode 1 returns the remainder. lr is the counter.
  defp div_body do
    """
    .text
    .align 1
    .Ludiv_go:
      movs r4, r2
      orrs r4, r3
      beq .Ludiv_zero
      movs r4, r0
      movs r5, r1
      movs r0, #0
      movs r1, #0
      movs r6, #0
      movs r7, #0
      push {r0}
      movs r0, #64
      mov lr, r0
      pop {r0}
    .Ludiv_loop:
      lsls r4, r4, #1
      adcs r5, r5
      adcs r0, r0
      adcs r1, r1
      lsls r6, r6, #1
      adcs r7, r7
      push {r0, r1}
      subs r0, r0, r2
      sbcs r1, r1, r3
      pop {r0, r1}
      bcc .Ludiv_nosub
      subs r0, r0, r2
      sbcs r1, r1, r3
      adds r6, #1
    .Ludiv_nosub:
      push {r0}
      mov r0, lr
      subs r0, #1
      mov lr, r0
      pop {r0}
      bne .Ludiv_loop
      ldr r3, [sp, #0]
      cmp r3, #0
      bne .Ludiv_rem
      movs r0, #1
      movs r1, r6
      movs r2, r7
      b .Ludiv_out
    .Ludiv_rem:
      movs r2, r1
      movs r1, r0
      movs r0, #1
      b .Ludiv_out
    .Ludiv_zero:
      movs r0, #0
      movs r1, #0
      movs r2, #0
    .Ludiv_out:
      add sp, #4
      pop {r4, r5, r6, r7, pc}
    """
  end
end
