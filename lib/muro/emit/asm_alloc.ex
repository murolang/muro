defmodule Muro.Emit.AsmAlloc do
  @moduledoc """
  Linear scan for Cortex-M0 Thumb.

  A virtual register is assigned one of `r0`–`r6`, then `r12`, then
  `r8`–`r11`. `r7` is only a scratch: it is the base for a frame slot
  past 1020 bytes, and it breaks a copy cycle. `r6` is reserved the
  same way when the frame is too far for one scratch. A slot at or
  below 1020 is `ldr`/`str [sp, #imm]`. A farther slot reuses `r7`
  when it already holds `sp` plus the 128-byte window that contains
  the slot (`add r7, sp, #1020` covers 1024..1144 in one instruction).
  `r7` is callee-saved, so a call leaves that base in place, and so
  does a fixed sequence that does not write `r7`. A `bl` keeps it
  when the callee is one of the audited helpers (`r7_preserving_helpers/0`).
  A label clears it, because the block can be reached from more than
  one place. On a far frame a load or store of `r8`–`r12` uses `r6`,
  so the window in `r7` stays. `r0`–`r3` and `r12` are caller-saved.
  `r4`–`r6` and `r8`–`r11`
  are callee-saved, so a value that is live across a call takes one of
  those, and a high register is moved with `mov`. Anything that still
  does not fit is spilled. A spilled value defined only by an incoming
  stack argument keeps that incoming slot as its home and is read from
  there. An outgoing stack word that already holds the value is not
  stored again. A call leaves it in place only when the callee is a
  function this image lowers, or a runtime helper that takes register
  arguments only. Any other call stores the word again.

  The prologue pushes the low callee-saved registers it actually uses,
  plus `lr` when the body calls, or when it jumps with `bl` inside a
  function too long for the narrow `b`. Each callee-saved high register
  the function uses is then moved into one of those low registers and
  pushed. Thumb-1 `push` cannot name `r8`–`r11`. `r12` is caller-saved
  and is not saved. A leaf that does not call or jump with `bl` returns
  with `bx lr`.
  """

  import Bitwise

  @scratch 7
  @aux 6
  @low_caller [0, 1, 2, 3]
  @low_callee [4, 5, 6]
  @high_caller [12]
  @high_callee [8, 9, 10, 11]
  @prefer_free @low_caller ++ @low_callee ++ @high_caller ++ @high_callee
  @prefer_call @low_callee ++ @high_callee
  @s_caller Enum.to_list(0..15)
  @s_callee Enum.to_list(16..31)
  @s_prefer_free @s_caller ++ @s_callee
  @s_prefer_call @s_callee

  # Helpers a `{:fx, ...}` sequence may `bl` without dropping the r7
  # window. A `{:call, name, ...}` already keeps the window: r7 is
  # callee-saved, and a generated callee that uses r7 pushes it. The
  # allow-list is only for `bl` inside a fixed sequence, where the
  # helper body may write r7. Each listed helper either never writes
  # r7, or pushes r7 and pops it before returning.
  # `preserves_r7?/1` checks that on the text
  # `AsmProto.helper_bodies/0` and `Asm.runtime_bodies/0` return, and
  # the names there are this set. The same names are `@outgoing_safe`:
  # a helper that preserves r7 is not automatically safe for outgoing
  # words, and the test that the two sets match is the reminder to
  # check both.
  #
  #   muro_umul64 pushes {r4, r5, r6, r7, lr}, writes r7, pops it.
  #   muro_nmul64 pushes the same set, writes r7, and pops it.
  #   muro_nmul_wide pushes {r6, r7, lr}, writes r7, and pops it.
  #   muro_udiv64 and muro_urem64 push the same set and branch to the
  #   shared division loop, which writes r7 and pops it.
  #   muro_neg64, muro_slt64, muro_sle64, muro_sdiv64, muro_srem64,
  #   muro_scadd64, muro_scsub64, and muro_scmul64 do not write r7.
  #   muro_slice_eq, muro_slice_until, muro_slice_after, and
  #   muro_bytes_put do not write r7.
  #   muro_alloc and muro_arena_init do not write r7.
  #   muro_suc, muro_from_u64, muro_to_u64, muro_reset, and muro_trap
  #   do not write r7.
  #
  # muro_empty_bytes and muro_zero_obj are rodata, not functions.
  # A generated run and a session stepper are reached by a call, which
  # already keeps the base. A stepper that uses r7 pushes it.
  @r7_preserving MapSet.new(~w(
    muro_umul64 muro_nmul64 muro_nmul_wide muro_udiv64 muro_urem64
    muro_neg64 muro_slt64 muro_sle64 muro_sdiv64 muro_srem64
    muro_scadd64 muro_scsub64 muro_scmul64
    muro_f32_min muro_f32_max muro_f32_rsqrt
    muro_slice_eq muro_slice_until muro_slice_after muro_bytes_put
    muro_alloc muro_arena_init
    muro_suc muro_from_u64 muro_to_u64 muro_reset muro_trap
  ))

  # A call of one of these does not clear outgoing slots. Each takes
  # register arguments only. Bodies: `AsmProto.helper_bodies/0` and
  # `Asm.runtime_bodies/0`.
  #
  #   muro_umul64 pushes, then stays in registers.
  #   muro_nmul64 pushes, subtracts 20, and stores its arguments inside
  #   that frame. muro_nmul_wide pushes r6 and r7 around the 16-bit
  #   partial products. Neither stores at or above the entry sp.
  #   muro_udiv64 and muro_urem64 push, subtract 4, and store the mode
  #   at `[sp, #0]` inside that frame. The shared loop pushes and pops
  #   registers and loads the mode. It has no other store.
  #   muro_neg64, muro_slt64, and muro_sle64 push at most one register
  #   and do not store otherwise. muro_sdiv64 and muro_srem64 push,
  #   then call muro_neg64 and muro_udiv64 or muro_urem64.
  #   muro_scadd64 and muro_scsub64 push two registers and stay in
  #   registers. muro_scmul64 pushes, subtracts 16, and stores the
  #   operands in that frame, then calls muro_umul64 and muro_sdiv64.
  #   muro_slice_eq, muro_slice_until, and muro_slice_after push and
  #   load bytes through their pointer arguments. They do not store
  #   through those pointers.
  #   muro_bytes_put pushes {r4, lr}, updates the caller's two-word
  #   cursor (a local frame region above the outgoing area) and copies
  #   into the caller-provided output buffer. It never stores at or
  #   above the outgoing stack slots.
  #   muro_alloc and muro_arena_init update the arena cursors through
  #   literal addresses and do not store to the stack.
  #   muro_suc stores into the arena, not the stack.
  #   muro_from_u64 pushes and calls muro_suc.
  #   muro_to_u64 loads through its pointer and does not store.
  #   muro_reset stores the arena cursor through a literal address.
  #   muro_trap does not store.
  #
  # The caller's outgoing words are at or above the sp the helper is
  # entered with. Every stack store here is a push, or a store after
  # that sp has been lowered, so it sits below those words.
  @outgoing_safe MapSet.new(~w(
    muro_umul64 muro_nmul64 muro_nmul_wide muro_udiv64 muro_urem64
    muro_neg64 muro_slt64 muro_sle64 muro_sdiv64 muro_srem64
    muro_scadd64 muro_scsub64 muro_scmul64
    muro_f32_min muro_f32_max muro_f32_rsqrt
    muro_slice_eq muro_slice_until muro_slice_after muro_bytes_put
    muro_alloc muro_arena_init
    muro_suc muro_from_u64 muro_to_u64 muro_reset muro_trap
  ))

  # The narrow `b` reaches -2048..+2046 bytes from the branch. A
  # function whose whole text is bounded by this span can use `b` for
  # every jump, because no jump can be longer than the function.
  @near_span 2000

  @doc """
  Lower one function to assembly text.

  `spec` is `%{name, export, prefix, ops, mems, out_bytes}`. `mems`
  is `%{id, words, align}`. `ops` are the instructions `liveness/1`
  names. `prefix` makes local labels unique in the file. Optional
  `known` is the set of callees this image lowers with this allocator;
  an absent set clears outgoing slots at every call. Optional
  `reserved` is a list of registers the allocator leaves unused.
  """
  def lower(spec) when is_map(spec) do
    ops = simplify(spec.ops)
    {live_in, live_out} = liveness(ops)

    # A jump inside the function is a plain `b` while the whole
    # function fits the narrow branch range. Past that, the jump is a
    # `bl` and the function keeps `lr` for it.
    {frame, body} =
      case refine(spec, ops, live_in, live_out, true) do
        {frame, body} = near ->
          if span_bound(frame, body) <= @near_span,
            do: near,
            else: refine(spec, ops, live_in, live_out, false)
      end

    {:ok, fun_text(spec, frame, body)}
  end

  @doc "A register immediate, the `movs`/`lsls`/`adds` sequence."
  def load32(r, 0), do: ["  movs r#{r}, #0"]
  def load32(r, n) when n >= 1 and n <= 255, do: ["  movs r#{r}, ##{n}"]

  def load32(r, n) when n > 255 and n < 4_294_967_296 do
    [first | rest] =
      [n >>> 24 &&& 255, n >>> 16 &&& 255, n >>> 8 &&& 255, n &&& 255]
      |> Enum.drop_while(&(&1 == 0))

    ["  movs r#{r}, ##{first}"] ++
      Enum.flat_map(rest, fn b ->
        ["  lsls r#{r}, r#{r}, #8"] ++ if(b > 0, do: ["  adds r#{r}, ##{b}"], else: [])
      end)
  end

  # -- jumps --------------------------------------------------------------

  # A jump to a block label. Inside a function that fits the narrow
  # branch range it is `b`: two bytes, and it leaves `lr` alone. In a
  # longer function it is `bl`, which reaches 16 MiB on every Thumb
  # target and so also on Thumb-1, where `b` has no wide form.
  defp jump(%{near: true}, name), do: "  b #{name}"
  defp jump(_frame, name), do: "  bl #{name}"

  # An upper bound, in bytes, on the text of one function. Each line
  # is costed at its widest. A directive whose size is not known costs
  # more than any span, so the function takes the `bl` form.
  defp span_bound(frame, body) do
    push = frame.push
    span_bound(prologue(push, frame) ++ body ++ epilogue(push, frame))
  end

  @doc false
  # The same bound over the lines of one function, as text.
  def span_bound(lines) when is_list(lines) do
    lines
    |> Enum.flat_map(&String.split(&1, "\n"))
    |> Enum.reduce(0, fn line, acc -> acc + line_bound(String.trim(line)) end)
  end

  @join_marker "muro_join"

  @doc false
  # The marker a generator writes in front of a join label. It is not
  # assembly: `resolve_joins/1` turns it into `b` or `bl`.
  def join_marker, do: @join_marker

  @doc """
  Resolve the join markers of finished function texts.

  A function is the run of lines from its `.thumb_func` to its `.size`.
  A line `#{@join_marker} label` is a jump to a block of that function
  that the generator marked as a join. It becomes `b` when the function
  text is bounded by the narrow branch range, and `bl` otherwise (`bl`
  reaches 16 MiB on every Thumb target). A `bl` that a generator wrote
  itself, such as a call or a local subroutine call, is never changed.
  A marker outside every function is left as it is, so the assembler
  rejects it (`muro_join` is not an instruction) instead of a silent
  `bl`.
  """
  def resolve_joins(lines) when is_list(lines) do
    lines
    |> Enum.flat_map(&String.split(&1, "\n"))
    |> split_functions([], [])
    |> Enum.flat_map(fn
      {:fun, chunk} -> resolve_chunk(chunk)
      {:other, chunk} -> chunk
    end)
  end

  defp split_functions([], other, done) do
    Enum.reverse(if other == [], do: done, else: [{:other, Enum.reverse(other)} | done])
  end

  defp split_functions([line | rest], other, done) do
    if String.trim(line) == ".thumb_func" do
      done = if other == [], do: done, else: [{:other, Enum.reverse(other)} | done]
      {fun, rest} = take_function([line | rest], [])
      split_functions(rest, [], [{:fun, fun} | done])
    else
      split_functions(rest, [line | other], done)
    end
  end

  defp take_function([], acc), do: {Enum.reverse(acc), []}

  defp take_function([line | rest], acc) do
    if String.starts_with?(String.trim(line), ".size ") do
      {Enum.reverse([line | acc]), rest}
    else
      take_function(rest, [line | acc])
    end
  end

  defp resolve_chunk(chunk) do
    branch = if span_bound(chunk) <= @near_span, do: "b", else: "bl"
    Enum.map(chunk, &resolve_marker(&1, branch))
  end

  defp resolve_marker(line, branch) do
    Regex.replace(~r/^(\s*)#{Regex.escape(@join_marker)}(\s)/, line, "\\1#{branch}\\2")
  end

  @unknown 1_000_000
  # Directives that place no bytes.
  @no_bytes [".size ", ".type ", ".global ", ".globl ", ".weak "]
  @narrow ~w(movs mov adds subs add sub ldr str ldrb strb ldrh strh ldrsb ldrsh cmp cmn tst
             lsls lsrs asrs rors ands orrs eors bics mvns negs muls adcs sbcs
             sxtb sxth uxtb uxth rev rev16 revsh push pop bx blx nop bkpt svc
             beq bne bcs bhs bcc blo bmi bpl bvs bvc bhi bls bge blt bgt ble b
             cpsid cpsie)

  defp line_bound(line) do
    cond do
      line == "" -> 0
      String.starts_with?(line, "@") -> 0
      String.ends_with?(line, ":") -> 0
      String.starts_with?(line, ".align") -> 2
      String.starts_with?(line, ".word") -> 4
      line in [".thumb_func", ".text"] -> 0
      Enum.any?(@no_bytes, &String.starts_with?(line, &1)) -> 0
      String.starts_with?(line, ".") -> @unknown
      true -> instruction_bound(line)
    end
  end

  defp instruction_bound(line) do
    [mnemonic | _] = String.split(line, ~r/\s+/, parts: 2)
    if mnemonic in @narrow, do: 2, else: 4
  end

  # -- block simplification -----------------------------------------------

  # Jumps are threaded through blocks that only jump on, a jump or a
  # test to the block that follows is dropped, a block no jump
  # reaches is dropped, and so is code that follows a jump with no
  # label in between. The passes repeat until nothing changes.
  @doc false
  def simplify(ops) do
    next = ops |> thread() |> drop_to_next() |> drop_unreferenced() |> drop_dead()
    if next == ops, do: ops, else: simplify(next)
  end

  defp skippable?({:label, _}), do: true
  defp skippable?({:comment, _}), do: true
  defp skippable?(_), do: false

  # Where a jump to `name` ends up when the block it names does
  # nothing but jump on.
  defp thread(ops) do
    onward =
      ops
      |> Enum.with_index()
      |> Enum.reduce(%{}, fn
        {{:label, name}, i}, acc ->
          case ops |> Enum.drop(i + 1) |> Enum.drop_while(&skippable?/1) do
            [{:br, :al, to} | _] -> Map.put(acc, name, to)
            _ -> acc
          end

        _, acc ->
          acc
      end)

    Enum.map(ops, fn
      {:br, c, name} -> {:br, c, final(name, onward, MapSet.new())}
      {:cbr, u, c, name, f} -> {:cbr, u, c, final(name, onward, MapSet.new()), f}
      op -> op
    end)
  end

  defp final(name, onward, seen) do
    case Map.fetch(onward, name) do
      {:ok, to} ->
        if MapSet.member?(seen, name),
          do: name,
          else: final(to, onward, MapSet.put(seen, name))

      :error ->
        name
    end
  end

  defp drop_to_next(ops), do: drop_to_next(ops, [])

  defp drop_to_next([], acc), do: Enum.reverse(acc)

  defp drop_to_next([{:br, :al, name} = op | rest], acc),
    do: drop_to_next(rest, if(label_ahead?(rest, name), do: acc, else: [op | acc]))

  defp drop_to_next([{:cbr, _, _, name, _} = op | rest], acc),
    do: drop_to_next(rest, if(label_ahead?(rest, name), do: acc, else: [op | acc]))

  defp drop_to_next([op | rest], acc), do: drop_to_next(rest, [op | acc])

  defp label_ahead?(rest, name) do
    rest |> Enum.take_while(&skippable?/1) |> Enum.member?({:label, name})
  end

  defp drop_unreferenced(ops) do
    used =
      Enum.reduce(ops, MapSet.new(), fn
        {:br, _, name}, acc ->
          MapSet.put(acc, name)

        {:cbr, _, _, name, _}, acc ->
          MapSet.put(acc, name)

        {:fx, _, _, _, _, _, lines}, acc ->
          Enum.reduce(lines, acc, fn line, acc ->
            line |> String.split(~r/[^A-Za-z0-9_.$]+/, trim: true) |> Enum.into(acc)
          end)

        _, acc ->
          acc
      end)

    Enum.reject(ops, fn
      {:label, name} -> not MapSet.member?(used, name)
      _ -> false
    end)
  end

  defp drop_dead(ops), do: drop_dead(ops, [])

  defp drop_dead([], acc), do: Enum.reverse(acc)

  defp drop_dead([{:br, :al, _} = op | rest], acc),
    do: drop_dead(Enum.drop_while(rest, &(not match?({:label, _}, &1))), [op | acc])

  defp drop_dead([op | rest], acc), do: drop_dead(rest, [op | acc])

  # -- passes -------------------------------------------------------------

  # A far frame needs `r6` as a second scratch, and any use of `r7`
  # has to push it. Each pass is cheap; three is enough for the frame
  # to stop growing.
  # Re-emit when `r7` joins the push: that changes `push_bytes`, and
  # incoming stack arguments are addressed from it. The body from the
  # pass that built this push is the one that is kept.
  defp refine(spec, ops, live_in, live_out, near) do
    {scratch, _push_r7, done} =
      Enum.reduce_while(1..4, {false, false, nil}, fn _, {scratch, push_r7, _} ->
        {assign, frame} = lay(spec, ops, live_in, live_out, scratch, push_r7, near)

        {assign, frame, scratch, push_r7} =
          if frame.far and not scratch do
            {a, f} = lay(spec, ops, live_in, live_out, true, true, near)
            {a, f, true, true}
          else
            {assign, frame, scratch, push_r7}
          end

        body = emit_ops(ops, assign, frame, live_in, live_out, spec)
        want_r7 = push_r7 or frame.highs != [] or frame.scratch or uses_r7?(body)
        pushed = push_of(frame, want_r7)

        if pushed == frame.push do
          {:halt, {scratch, push_r7, {frame, body}}}
        else
          {:cont, {scratch, true, nil}}
        end
      end)

    case done do
      {frame, body} ->
        {frame, body}

      nil ->
        {assign, frame} = lay(spec, ops, live_in, live_out, scratch, true, near)
        {frame, emit_ops(ops, assign, frame, live_in, live_out, spec)}
    end
  end

  defp reserved_of(spec, scratch) do
    extra = Map.get(spec, :reserved, [])
    regs = if scratch, do: [@aux | extra], else: extra
    Enum.uniq(regs)
  end

  defp known_of(spec) do
    case Map.get(spec, :known, MapSet.new()) do
      %MapSet{} = set -> set
      names when is_list(names) -> MapSet.new(names)
    end
  end

  defp lay(spec, ops, live_in, live_out, scratch, push_r7, near) do
    reserved = reserved_of(spec, scratch)
    fvars = Map.get(spec, :fvars, MapSet.new())
    assign = allocate(ops, live_in, live_out, reserved, fvars)
    frame = frame(spec, ops, assign, scratch, push_r7, near)
    {assign, frame}
  end

  defp uses_r7?(lines) do
    Enum.any?(lines, &Regex.match?(~r/\br7\b/, &1))
  end

  defp push_of(frame, true) do
    regs = Enum.reject(frame.push, &(&1 == @scratch))
    lows = Enum.filter(regs, &is_integer/1)
    rest = Enum.reject(regs, &is_integer/1)
    Enum.sort(lows) ++ [@scratch | rest]
  end

  defp push_of(frame, false), do: frame.push

  # -- liveness -----------------------------------------------------------

  # `{:bind, v, {:reg, n} | {:in, bytes}}`
  # `{:ret, [{v, reg}]}`
  # `{:call, name, [{v, {:reg, n} | {:out, bytes}}], [{v, {:reg, n}}]}`
  # `{:op, defs, uses, ntemp, fun}` fun.(def_regs, use_regs, temps) :: lines
  # `{:fx, defs, uses, in_regs, out_regs, clobber, lines}` fixed regs
  # `{:cbr, uses, cond, label, fun}` fun.(regs) is the compare
  # `{:mldr, dst, mem, word}` `{:mstr, src, mem, word}` `{:madr, dst, mem, word}`
  # `{:sout, src, byte_off}` stores one outgoing stack word at `sp + off`
  # `{:label, name}` `{:br, cond, name}` `{:comment, text}`
  @doc false
  def liveness(ops) when is_list(ops) do
    n = length(ops)
    indexed = Enum.with_index(ops)

    labels =
      indexed
      |> Enum.flat_map(fn
        {{:label, name}, i} -> [{name, i}]
        _ -> []
      end)
      |> Map.new()

    succs = Map.new(indexed, fn {op, i} -> {i, successors(op, i, n, labels)} end)
    uses = Map.new(indexed, fn {op, i} -> {i, MapSet.new(uses_of(op))} end)
    defs = Map.new(indexed, fn {op, i} -> {i, MapSet.new(defs_of(op))} end)
    live = if n == 0, do: %{}, else: Map.new(0..(n - 1), &{&1, MapSet.new()})
    live = fixpoint(n, succs, uses, defs, live, 0)

    live_out =
      Map.new(live, fn {i, _} ->
        out =
          Enum.reduce(Map.fetch!(succs, i), MapSet.new(), fn s, acc ->
            MapSet.union(acc, Map.fetch!(live, s))
          end)

        {i, out}
      end)

    {live, live_out}
  end

  defp successors({:br, :al, name}, _i, _n, labels), do: [Map.fetch!(labels, name)]

  defp successors({:br, _cond, name}, i, n, labels) do
    [Map.fetch!(labels, name) | fall(i, n)]
  end

  defp successors({:cbr, _, _, name, _}, i, n, labels) do
    [Map.fetch!(labels, name) | fall(i, n)]
  end

  defp successors({:ret, _}, _i, _n, _labels), do: []
  defp successors(_op, i, n, _labels), do: fall(i, n)

  defp fall(i, n), do: if(i + 1 < n, do: [i + 1], else: [])

  defp uses_of({:bind, _, _}), do: []
  defp uses_of({:ret, pairs}), do: Enum.map(pairs, &elem(&1, 0))
  defp uses_of({:call, _, args, _}), do: Enum.map(args, &elem(&1, 0))
  defp uses_of({:op, _, uses, _, _}), do: uses
  defp uses_of({:fop, _, fuses, _, guses, _, _}), do: fuses ++ guses
  defp uses_of({:mov, _, src}), do: [src]
  defp uses_of({:fx, _, uses, _, _, _, _}), do: uses
  defp uses_of({:cbr, uses, _, _, _}), do: uses
  defp uses_of({:mstr, src, _, _}), do: [src]
  defp uses_of({:sout, src, _}), do: [src]
  defp uses_of(_), do: []

  defp defs_of({:bind, v, _}), do: [v]
  defp defs_of({:call, _, _, rets}), do: Enum.map(rets, &elem(&1, 0))
  defp defs_of({:op, defs, _, _, _}), do: defs
  defp defs_of({:fop, fdefs, _, gdefs, _, _, _}), do: fdefs ++ gdefs
  defp defs_of({:mov, dst, _}), do: [dst]
  defp defs_of({:fx, defs, _, _, _, _, _}), do: defs
  defp defs_of({:mldr, dst, _, _}), do: [dst]
  defp defs_of({:madr, dst, _, _}), do: [dst]
  defp defs_of(_), do: []

  defp fixpoint(n, succs, uses, defs, live, pass) when n > 0 do
    {live, changed} =
      Enum.reduce((n - 1)..0//-1, {live, false}, fn i, {live, changed} ->
        out =
          Enum.reduce(Map.fetch!(succs, i), MapSet.new(), fn s, acc ->
            MapSet.union(acc, Map.fetch!(live, s))
          end)

        inn = MapSet.union(Map.fetch!(uses, i), MapSet.difference(out, Map.fetch!(defs, i)))

        if Map.fetch!(live, i) == inn do
          {live, changed}
        else
          {Map.put(live, i, inn), true}
        end
      end)

    cond do
      not changed -> live
      pass > n + 2 -> raise "asm alloc liveness did not converge"
      true -> fixpoint(n, succs, uses, defs, live, pass + 1)
    end
  end

  defp fixpoint(_n, _succs, _uses, _defs, live, _pass), do: live

  # -- allocation ---------------------------------------------------------

  # The interval is the instructions where the value is live on entry.
  # A definition does not overlap a source that dies there, so a
  # successor chain stays in one register. A value still live after a
  # call is marked and takes a callee-saved register.
  @doc false
  def allocate(ops, reserved \\ [], fvars \\ MapSet.new()) when is_list(ops) do
    {live_in, live_out} = liveness(ops)
    allocate(ops, live_in, live_out, reserved, fvars)
  end

  defp allocate(ops, live_in, live_out, reserved, fvars) do
    calls =
      ops
      |> Enum.with_index()
      |> Enum.flat_map(fn
        {{:call, _, _, _}, i} -> [i]
        _ -> []
      end)
      |> MapSet.new()

    ivs =
      live_in
      |> Enum.flat_map(fn {i, set} -> Enum.map(set, &{&1, i}) end)
      |> Enum.group_by(&elem(&1, 0), &elem(&1, 1))
      |> Enum.map(fn {v, is} ->
        crosses =
          Enum.any?(is, fn i ->
            MapSet.member?(calls, i) and MapSet.member?(Map.fetch!(live_out, i), v)
          end)

        %{v: v, start: Enum.min(is), end: Enum.max(is), call: crosses}
      end)
      |> Enum.sort_by(&{&1.start, &1.end, &1.v})

    {f_ivs, g_ivs} = Enum.split_with(ivs, &MapSet.member?(fvars, &1.v))
    g_assign = assign_bank(g_ivs, :reg, &pool(&1, reserved), %{})
    f_assign = assign_bank(f_ivs, :sreg, &spool/1, f_hints(ops, fvars))

    Map.merge(g_assign, f_assign)
    |> spill_index()
    |> pin_incoming(ops)
  end

  defp assign_bank([], _tag, _pool_fn, _hints), do: %{}

  defp assign_bank(ivs, tag, pool_fn, hints) do
    ivs
    |> Enum.reduce({%{}, []}, fn iv, {assign, active} ->
      active = Enum.reject(active, fn a -> a.end < iv.start end)
      pool = pool_fn.(iv.call)
      used = MapSet.new(active, & &1.reg)
      hint = Map.get(hints, iv.v)

      picked =
        if hint != nil and hint in pool and not MapSet.member?(used, hint) do
          hint
        else
          Enum.find(pool, &(not MapSet.member?(used, &1)))
        end

      case picked do
        nil -> spill_one(iv, active, assign, pool, tag)
        reg -> {Map.put(assign, iv.v, {tag, reg}), [Map.put(iv, :reg, reg) | active]}
      end
    end)
    |> elem(0)
  end

  defp spool(true), do: @s_prefer_call
  defp spool(false), do: @s_prefer_free

  defp f_hints(ops, fvars) do
    if MapSet.size(fvars) == 0 do
      %{}
    else
      Enum.reduce(ops, %{}, fn
        {:bind, v, {:sreg, k}}, acc ->
          if MapSet.member?(fvars, v), do: Map.put_new(acc, v, k), else: acc

        {:ret, pairs}, acc ->
          Enum.reduce(pairs, acc, fn
            {v, {:sreg, k}}, a ->
              if MapSet.member?(fvars, v), do: Map.put_new(a, v, k), else: a

            _, a ->
              a
          end)

        _, acc ->
          acc
      end)
    end
  end

  # A spilled virtual whose only definition is one incoming stack slot
  # lives in that slot. The bind copy would write a second copy in the
  # frame and every later read would load the copy. Reads use the
  # incoming address. The slot is not written: a generated callee does
  # not modify the caller's outgoing arguments.
  defp pin_incoming(assign, ops) do
    homes = incoming_homes(ops)

    assign =
      Map.new(assign, fn
        {v, {:spill, _}} = pair ->
          case Map.fetch(homes, v) do
            {:ok, off} -> {v, {:in, off}}
            :error -> pair
          end

        pair ->
          pair
      end)

    reindex_spills(assign)
  end

  defp incoming_homes(ops) do
    {good, bad} =
      Enum.reduce(ops, {%{}, MapSet.new()}, fn op, {good, bad} ->
        case op do
          {:bind, v, {:in, off}} ->
            cond do
              MapSet.member?(bad, v) ->
                {good, bad}

              Map.get(good, v) == off ->
                {good, bad}

              Map.has_key?(good, v) ->
                {Map.delete(good, v), MapSet.put(bad, v)}

              true ->
                {Map.put(good, v, off), bad}
            end

          {:bind, v, _} ->
            {Map.delete(good, v), MapSet.put(bad, v)}

          _ ->
            defs = defs_of(op)
            bad = Enum.reduce(defs, bad, &MapSet.put(&2, &1))
            {Map.drop(good, defs), bad}
        end
      end)

    Map.drop(good, MapSet.to_list(bad))
  end

  defp reindex_spills(assign) do
    spilled = for({v, {:spill, s}} <- assign, do: {s, v}) |> Enum.sort()
    at = spilled |> Enum.with_index() |> Map.new(fn {{_s, v}, i} -> {v, i} end)

    Map.new(assign, fn
      {v, {:spill, _}} -> {v, {:spill, Map.fetch!(at, v)}}
      other -> other
    end)
  end

  defp pool(true, reserved), do: Enum.reject(@prefer_call, &(&1 in reserved))
  defp pool(false, reserved), do: Enum.reject(@prefer_free, &(&1 in reserved))

  defp spill_one(iv, active, assign, pool, tag) do
    victim =
      active
      |> Enum.filter(&(&1.reg in pool and &1.end > iv.end))
      |> Enum.max_by(& &1.end, fn -> nil end)

    if victim do
      active = Enum.reject(active, &(&1.v == victim.v))
      assign = assign |> Map.delete(victim.v) |> Map.put(iv.v, {tag, victim.reg})
      assign = Map.put(assign, victim.v, :spill)
      {assign, [Map.put(iv, :reg, victim.reg) | active]}
    else
      {Map.put(assign, iv.v, :spill), active}
    end
  end

  defp spill_index(assign) do
    spilled = for({v, :spill} <- assign, do: v) |> Enum.sort()
    at = spilled |> Enum.with_index() |> Map.new()

    Map.new(assign, fn
      {v, :spill} -> {v, {:spill, Map.fetch!(at, v)}}
      other -> other
    end)
  end

  # -- frame --------------------------------------------------------------

  defp frame(spec, ops, assign, scratch, push_r7, near) do
    spills = for {_, {:spill, s}} <- assign, do: s
    spill_n = if spills == [], do: 0, else: Enum.max(spills) + 1
    # r12 is caller-saved. Saving it would preserve a value the caller
    # does not expect back, and Thumb-1 push cannot name it either.
    highs =
      for({_, {:reg, r}} <- assign, r in @high_callee, do: r) |> Enum.uniq() |> Enum.sort()

    s_push =
      for({_, {:sreg, s}} <- assign, s in @s_callee, do: s) |> Enum.uniq() |> Enum.sort()

    # r4–r6 are callee-saved. An assigned r6 is saved like r4 and r5.
    # A fixed sequence that writes one of them must save it too, even
    # when the allocator never homes a value there. r6 is also the far
    # scratch, and that path pushes it on its own.
    clobbered = fx_clobber(ops)
    low_saved = for({_, {:reg, r}} <- assign, r in @low_callee, do: r)
    low_saved = low_saved ++ for(r <- clobbered, r in @low_callee, do: r)
    low_saved = Enum.uniq(low_saved)
    low_saved = if scratch, do: Enum.uniq([@aux | low_saved]), else: low_saved
    ntemp = ops |> Enum.map(&ntemp_of/1) |> Enum.max(fn -> 0 end)
    need_lr = need_lr?(ops, near)
    push_r7 = push_r7 or highs != [] or scratch
    # A pinned incoming word is read from outside the frame. An op that
    # uses several of them still needs a low temporary per use, and those
    # temps park in the emergency region. The spill slots that used to
    # force that region are gone. `r12` is not saved, but it is still a
    # high register: materializing it parks a low register the same way,
    # and that park used to be reserved because `r12` shared the save set.
    incoming? = Enum.any?(assign, &match?({_, {:in, _}}, &1))

    high_reg? =
      Enum.any?(assign, fn
        {_, {:reg, r}} -> r > 7
        _ -> false
      end)

    # A fixed sequence may park every low register it clobbers. An :fop
    # that needs a VFP or GPR temporary (for a dead or colliding def or a
    # non-home operand) may evict a live register into an emergency slot.
    emerg =
      cond do
        spill_n > 0 or incoming? or high_reg? or ntemp > 0 or fx?(ops) or
            fop_emerg?(ops, assign) ->
          8

        true ->
          0
      end

    push = Enum.sort(low_saved) ++ if(push_r7, do: [@scratch], else: [])
    push = if need_lr, do: push ++ [:lr], else: push
    # High registers and callee-saved VFP registers are pushed, not
    # stored in the frame. `push_bytes` counts all pushes, so an
    # incoming address stays `frame + push + off`.
    laid = layout(spec, spill_n, emerg, 0, (length(push) + length(highs) + length(s_push)) * 4)
    far = far?(laid, ops)

    %{
      laid
      | highs: highs,
        s_push: s_push,
        push: push,
        scratch: scratch,
        far: far,
        need_lr: need_lr,
        near: near
    }
  end

  defp ntemp_of({:op, _, _, n, _}), do: n
  defp ntemp_of({:fop, _, _, _, _, n, _}), do: n
  defp ntemp_of(_), do: 0

  defp fx?(ops), do: Enum.any?(ops, &match?({:fx, _, _, _, _, _, _}, &1))

  defp fop_emerg?(ops, assign) do
    Enum.any?(ops, fn
      {:fop, fdefs, fuses, gdefs, guses, _ntemp, _fun} ->
        live_fdefs = Enum.filter(fdefs, &Map.has_key?(assign, &1))
        live_gdefs = Enum.filter(gdefs, &Map.has_key?(assign, &1))

        if (fdefs != [] or gdefs != []) and live_fdefs == [] and live_gdefs == [] do
          false
        else
          fuse_regs =
            for v <- Enum.uniq(fuses) do
              case Map.get(assign, v) do
                {:sreg, s} -> s
                _ -> :temp
              end
            end

          fdef_regs =
            for v <- fdefs do
              case Map.get(assign, v) do
                {:sreg, s} -> s
                _ -> :temp
              end
            end

          guse_regs =
            for v <- Enum.uniq(guses) do
              case Map.get(assign, v) do
                {:reg, r} when r <= 6 -> r
                _ -> :temp
              end
            end

          gdef_regs =
            for v <- gdefs do
              case Map.get(assign, v) do
                {:reg, r} when r <= 6 -> r
                _ -> :temp
              end
            end

          :temp in fuse_regs or
            length(Enum.uniq(fuse_regs)) != length(fuse_regs) or
            :temp in fdef_regs or
            length(Enum.uniq(fdef_regs)) != length(fdef_regs) or
            :temp in guse_regs or
            length(Enum.uniq(guse_regs)) != length(guse_regs) or
            :temp in gdef_regs or
            length(Enum.uniq(guse_regs ++ gdef_regs)) != length(guse_regs) + length(gdef_regs)
        end

      _ ->
        false
    end)
  end

  defp fx_clobber(ops) do
    Enum.flat_map(ops, fn
      {:fx, _, _, _, _, clobber, _} -> clobber
      _ -> []
    end)
  end

  defp need_lr?(ops, near) do
    Enum.any?(ops, fn
      {:call, _, _, _} ->
        true

      {:br, _, _} ->
        not near

      {:cbr, _, _, _, _} ->
        not near

      {:fx, _, _, _, _, _, lines} ->
        Enum.any?(lines, &(String.contains?(&1, "\n  bl ") or match?("  bl " <> _, &1)))

      _ ->
        false
    end)
  end

  defp layout(spec, spill_n, emerg, high_n, push_bytes) do
    out = spec.out_bytes
    spill_at = out
    high_at = spill_at + 4 * spill_n
    emerg_at = high_at + 4 * high_n
    mem_at = align_up(emerg_at + 4 * emerg, 8)
    {mem_off, mem_end} = place_mems(spec.mems, mem_at)
    raw = mem_end
    raw = if rem(push_bytes + raw, 8) == 0, do: raw, else: raw + 4

    %{
      out: out,
      spill_at: spill_at,
      high_at: high_at,
      emerg_at: emerg_at,
      emerg: emerg,
      mem_off: mem_off,
      bytes: raw,
      push_bytes: push_bytes,
      highs: [],
      s_push: [],
      push: [],
      scratch: false,
      far: false,
      need_lr: false,
      near: false
    }
  end

  defp place_mems(mems, at) do
    Enum.reduce(mems, {%{}, at}, fn mem, {map, at} ->
      at = if mem.align == 8, do: align_up(at, 8), else: at
      {Map.put(map, mem.id, at), at + 4 * mem.words}
    end)
  end

  defp align_up(n, m), do: div(n + m - 1, m) * m

  # True when any address the body can form is past the `ldr`/`str`
  # [sp, #imm] range. Local slots are not enough: an incoming stack
  # word is at `sp + frame.bytes + push_bytes + off`, and a `{:sout, _, off}`
  # or a call `{:out, off}` is at `sp + off`. r6 is reserved whenever
  # any of those exceeds 1020.
  defp far?(frame, ops) do
    Enum.any?(formed_offsets(frame, ops), &(&1 > 1020))
  end

  defp formed_offsets(frame, ops) do
    local =
      [frame.spill_at, frame.high_at, frame.emerg_at, max(frame.bytes - 4, 0)] ++
        Map.values(frame.mem_off) ++
        for(n <- 0..max(frame.out - 4, 0)//4, do: n)

    body =
      Enum.flat_map(ops, fn
        {:bind, _, {:in, off}} ->
          [frame.bytes + frame.push_bytes + off]

        {:sout, _, off} ->
          [off]

        {:call, _, args, _} ->
          for {_, {:out, off}} <- args, do: off

        _ ->
          []
      end)

    local ++ body
  end

  # -- emission -----------------------------------------------------------

  defp fun_text(spec, frame, body) do
    push = frame.push
    glob = if spec.export, do: [".global #{spec.name}"], else: []
    pool = if Enum.any?(body, &String.contains?(&1, ", =")), do: ["  .ltorg"], else: []

    ([".text", ".align 1"] ++
       glob ++
       [
         ".type #{spec.name}, %function",
         ".thumb_func",
         "#{spec.name}:"
       ] ++
       prologue(push, frame) ++
       body ++
       epilogue(push, frame) ++
       pool ++
       [".size #{spec.name}, .-#{spec.name}"])
    |> Enum.join("\n")
  end

  # A leaf that pushes nothing still owns its local frame. Skipping
  # the subtraction stores spills and result words over the caller.
  # High registers are saved after the low push and before the frame
  # subtraction, and restored after the frame is dropped. The low
  # registers used as the staging temps were saved by the first push.
  # An empty push has no low register to stage a high register through.
  # A high register forces r7 into the push, so this clause does not
  # save one.
  defp prologue([], frame) do
    if frame.highs != [] do
      raise "asm alloc saves a high register with an empty push"
    end

    save_vfp(frame) ++ sp_adjust("sub", frame.bytes)
  end

  defp prologue(push, frame) do
    ["  push {#{reg_list(push)}}"] ++
      save_high(frame) ++ save_vfp(frame) ++ sp_adjust("sub", frame.bytes)
  end

  defp epilogue([], frame),
    do: sp_adjust("add", frame.bytes) ++ restore_vfp(frame) ++ restore_high(frame) ++ ["  bx lr"]

  defp epilogue(push, frame) do
    pop =
      if :lr in push do
        ["  pop {#{reg_list(pop_of(push))}}"]
      else
        ["  pop {#{reg_list(push)}}", "  bx lr"]
      end

    sp_adjust("add", frame.bytes) ++ restore_vfp(frame) ++ restore_high(frame) ++ pop
  end

  defp save_vfp(%{s_push: []}), do: []

  defp save_vfp(%{s_push: regs}) do
    Enum.map(vfp_runs(regs), fn {a, b} -> "  vpush {#{vfp_range(a, b)}}" end)
  end

  defp restore_vfp(%{s_push: []}), do: []

  defp restore_vfp(%{s_push: regs}) do
    regs
    |> vfp_runs()
    |> Enum.reverse()
    |> Enum.map(fn {a, b} -> "  vpop {#{vfp_range(a, b)}}" end)
  end

  defp vfp_runs([h | t]) do
    {runs, cur} =
      Enum.reduce(t, {[], {h, h}}, fn x, {runs, {a, b}} ->
        if x == b + 1, do: {runs, {a, x}}, else: {[{a, b} | runs], {x, x}}
      end)

    Enum.reverse([cur | runs])
  end

  defp vfp_range(a, a), do: "s#{a}"
  defp vfp_range(a, b), do: "s#{a}-s#{b}"

  defp pop_of(push),
    do:
      Enum.map(push, fn
        :lr -> :pc
        r -> r
      end)

  defp reg_list(regs) do
    Enum.map_join(regs, ", ", fn
      :lr -> "lr"
      :pc -> "pc"
      n -> "r#{n}"
    end)
  end

  # Thumb-1 `push`/`pop` name only `r0`–`r7` and `lr`. A high register
  # is moved into a low register the first push already saved, then that
  # low register is pushed. One push takes as many highs as there are
  # such lows. `r12` is not in `frame.highs`.
  defp save_high(%{highs: []}), do: []

  defp save_high(frame) do
    temps = high_temps(frame)

    frame.highs
    |> Enum.chunk_every(length(temps))
    |> Enum.flat_map(fn batch ->
      used = Enum.take(temps, length(batch))
      moves = Enum.map(Enum.zip(used, batch), fn {t, h} -> mov_rr(t, h) end)
      moves ++ ["  push {#{reg_list(Enum.sort(used))}}"]
    end)
  end

  defp restore_high(%{highs: []}), do: []

  defp restore_high(frame) do
    temps = high_temps(frame)

    frame.highs
    |> Enum.chunk_every(length(temps))
    |> Enum.reverse()
    |> Enum.flat_map(fn batch ->
      used = Enum.take(temps, length(batch))
      moves = Enum.map(Enum.zip(used, batch), fn {t, h} -> mov_rr(h, t) end)
      ["  pop {#{reg_list(Enum.sort(used))}}"] ++ moves
    end)
  end

  defp high_temps(frame) do
    lows = frame.push |> Enum.filter(&is_integer/1) |> Enum.sort()
    k = min(length(frame.highs), length(lows))

    if k == 0 do
      raise "asm alloc has no low register for a high-register save"
    else
      Enum.take(lows, k)
    end
  end

  defp sp_adjust(_op, 0), do: []

  defp sp_adjust(op, bytes) do
    full = div(bytes, 508)
    part = rem(bytes, 508)

    List.duplicate("  #{op} sp, #508", full) ++
      if(part > 0, do: ["  #{op} sp, ##{part}"], else: [])
  end

  # Outgoing stack slots live below `spill_at` (`spec.out_bytes`). Spill
  # stores, emergency stores, and memory stores are at or above that, so
  # they do not alias an outgoing word. A `{:sout, v, off}` or a call
  # `{:out, off}` is redundant when every predecessor stored `v` at that
  # offset and `v` has not been defined again since. A call keeps the
  # slots when its name is in `spec.known` (a function this image lowers
  # here, which does not write its incoming stack words) or in
  # `@outgoing_safe` (a register-only helper whose frame lies below the
  # sp it was entered with). Any other call clears every slot, including
  # an unknown name and a `bl`, `blx`, or register `bx` inside a fixed
  # sequence. A fixed sequence keeps a slot only when every line is
  # proved not to write it. A line that is not proved safe clears every
  # slot, including an instruction that can move sp and a store this
  # scan does not model. Joins keep a word
  # only when every predecessor stored the same virtual.
  defp redundant_outgoing(ops, known) do
    n = length(ops)

    if n == 0 do
      MapSet.new()
    else
      preds = block_preds(ops)
      out = avail_fix(ops, preds, Map.new(0..(n - 1), &{&1, :uninit}), 0, n, known)

      ops
      |> Enum.with_index()
      |> Enum.flat_map(fn {op, i} ->
        store_skips(op, i, avail_in(i, preds, out))
      end)
      |> MapSet.new()
    end
  end

  defp block_preds(ops) do
    n = length(ops)
    indexed = Enum.with_index(ops)

    labels =
      indexed
      |> Enum.flat_map(fn
        {{:label, name}, i} -> [{name, i}]
        _ -> []
      end)
      |> Map.new()

    succs = Map.new(indexed, fn {op, i} -> {i, successors(op, i, n, labels)} end)

    Enum.reduce(succs, %{}, fn {i, ss}, preds ->
      Enum.reduce(ss, preds, fn s, preds ->
        Map.update(preds, s, [i], &[i | &1])
      end)
    end)
  end

  defp avail_fix(_ops, _preds, _out, pass, n, _known) when pass > n + 2 do
    raise "asm alloc outgoing availability did not converge"
  end

  defp avail_fix(ops, preds, out, pass, n, known) do
    {out, changed} =
      Enum.reduce(Enum.with_index(ops), {out, false}, fn {op, i}, {out, changed} ->
        new_out = xfer_slots(op, avail_in(i, preds, out), known)

        if new_out == Map.get(out, i) do
          {out, changed}
        else
          {Map.put(out, i, new_out), true}
        end
      end)

    if changed, do: avail_fix(ops, preds, out, pass + 1, n, known), else: out
  end

  defp avail_in(i, preds, out) do
    maps =
      for p <- Map.get(preds, i, []),
          m = Map.get(out, p),
          m != :uninit,
          do: m

    case maps do
      [] -> %{}
      [one] -> one
      [head | tail] -> Enum.reduce(tail, head, &intersect_slots/2)
    end
  end

  defp intersect_slots(map, acc) do
    Map.filter(acc, fn {off, v} -> Map.get(map, off) == v end)
  end

  defp xfer_slots(op, map, known) do
    map =
      Enum.reduce(outgoing_stores(op), map, fn {v, off}, map ->
        Map.put(map, off, v)
      end)

    # A slot holds the value a virtual had when it was stored. Defining
    # the virtual again makes the slot stale for it.
    defs = defs_of(op)
    map = Map.reject(map, fn {_off, v} -> v in defs end)

    cond do
      match?({:call, _, _, _}, op) and not call_keeps_outgoing?(op, known) ->
        %{}

      match?({:fx, _, _, _, _, _, _}, op) ->
        fx_outgoing(elem(op, 6), map)

      true ->
        map
    end
  end

  # `spec.known` is the set of functions this image lowers with this
  # allocator. Those functions do not write their incoming stack words.
  # `@outgoing_safe` is the register-only helpers proved above. A call
  # of anything else, including a non-binary name, clears every slot.
  defp call_keeps_outgoing?({:call, name, _, _}, known) when is_binary(name) do
    MapSet.member?(known, name) or MapSet.member?(@outgoing_safe, name)
  end

  defp call_keeps_outgoing?(_, _), do: false

  # An fx line keeps an outgoing slot only when this scan proves the
  # line cannot write that slot. Anything that is not proved safe kills
  # every outgoing slot. An instruction that can move sp, and any
  # instruction this scan does not model exactly, clears the slot map
  # and the register facts and marks sp unknown, so a later register
  # address never trusts a stale fact.
  #
  # Mnemonics and register names are matched in either case. A
  # conditional suffix or a `.w` / `.n` width suffix is a different
  # mnemonic, so it is not a modeled form and it kills every slot. A
  # call (`bl`, `blx`, or `bx`) kills every slot and every register
  # fact: the target is not a `{:call, name}` this pass can classify,
  # and it may clobber any caller-saved register.
  #
  # The scan is linear, and a label can be reached by a branch that
  # skipped or repeated earlier lines. At a label the register facts
  # are dropped. The sp fact holds only when no line in the sequence
  # marks sp unknown.
  defp fx_outgoing(lines, map) do
    all = Enum.flat_map(lines, &String.split(&1, "\n"))
    sp_stable = not Enum.any?(all, &moves_sp?/1)

    all
    |> Enum.reduce({map, %{}, true}, fn line, {map, derived, sp_known} ->
      fx_line(map, derived, sp_known, line, sp_stable)
    end)
    |> elem(0)
  end

  # True when `fx_line/5` marks sp unknown, so the label rule and the
  # per-line rule cannot disagree.
  defp moves_sp?(line) do
    {_map, _derived, sp_known} = fx_line(%{}, %{}, true, line, true)
    not sp_known
  end

  defp fx_line(map, derived, sp_known, line, sp_stable) do
    text = fx_text(line)

    cond do
      String.ends_with?(text, ":") ->
        {map, %{}, sp_known and sp_stable}

      text == "" or String.starts_with?(text, ".") ->
        {map, derived, sp_known}

      true ->
        case Regex.run(~r/^([a-z][a-z0-9.]*)\s*(.*)$/, text) do
          [_, op, rest] -> fx_op(map, derived, sp_known, op, String.trim(rest))
          _ -> fx_kill()
        end
    end
  end

  defp fx_text(line) do
    line |> String.split("@", parts: 2) |> hd() |> String.trim() |> String.downcase()
  end

  # Slots die, register facts die, and sp is no longer the entry sp.
  defp fx_kill, do: {%{}, %{}, false}

  defp fx_op(map, derived, sp_known, op, rest) do
    cond do
      op in ["bl", "blx", "bx"] ->
        {%{}, %{}, sp_known}

      sp_mover?(op, rest) ->
        fx_kill()

      true ->
        fx_instr(map, derived, sp_known, op, rest)
    end
  end

  # Instructions with no destination and no memory write. `svc` and
  # `bkpt` are not here: each raises an exception whose handler is not
  # part of this image, so it may clobber any caller-saved register.
  # They fall through to `fx_kill/0`. The barriers only order accesses.
  @fx_no_dest ~w(
    cmp cmn tst nop dmb dsb isb
    b beq bne bcs bcc bhs blo bmi bpl bvs bvc bhi bls bge blt bgt ble bal
  )

  # Data-processing mnemonics that write one register and no memory.
  # `add` / `sub` and `mov` are handled on their own, because those
  # forms can record an sp displacement. A destination that is not a
  # low or high GPR, including sp, is not handled here.
  @fx_alu ~w(
    adc adcs sbc sbcs rsb rsbs
    mul muls
    and ands orr orrs eor eors bic bics
    mvn mvns neg negs
    lsl lsls lsr lsrs asr asrs ror rors
    sxtb sxth uxtb uxth
    rev rev16 revsh
    clz
  )

  @fx_sp_dest ~w(
    add adds sub subs mov movs
    adc adcs sbc sbcs rsb rsbs
    mul muls
    and ands orr orrs eor eors bic bics
    mvn mvns neg negs
    lsl lsls lsr lsrs asr asrs ror rors
  )

  @fx_load ~w(ldr ldrb ldrh ldrsb ldrsh)

  @fx_ldm ~w(ldm ldmia ldmfd ldmdb ldmea ldmda ldmfa ldmed ldmib)

  @fx_stm ~w(stm stmia stmea stmdb stmfd stmda stmed stmib stmfa)

  defp sp_mover?("push", _rest), do: true
  defp sp_mover?("pop", _rest), do: true
  defp sp_mover?(op, rest) when op in @fx_sp_dest, do: dest_is_sp?(rest)

  defp sp_mover?(op, rest) when op in @fx_ldm do
    Regex.match?(~r/^sp!?\s*,/, rest) or sp_in_reg_list?(rest)
  end

  defp sp_mover?(op, rest) when op in @fx_stm, do: Regex.match?(~r/^sp!\s*,/, rest)

  defp sp_mover?(op, rest) when op in @fx_load do
    dest_is_sp?(rest) or Regex.match?(~r/\[sp[^\]]*\]!/, rest)
  end

  defp sp_mover?(_op, rest), do: Regex.match?(~r/\[sp[^\]]*\]!/, rest)

  defp dest_is_sp?(rest), do: Regex.match?(~r/^sp\s*,/, rest)

  defp sp_in_reg_list?(rest) do
    case Regex.run(~r/\{([^}]*)\}/, rest) do
      [_, regs] ->
        Enum.any?(String.split(regs, ","), fn item ->
          String.contains?(String.trim(item), "sp")
        end)

      _ ->
        false
    end
  end

  defp fx_instr(map, derived, sp_known, op, _rest) when op in @fx_no_dest,
    do: {map, derived, sp_known}

  defp fx_instr(map, derived, sp_known, op, rest) when op in ["str", "strb", "strh"] do
    width = %{"str" => 4, "strb" => 1, "strh" => 2} |> Map.fetch!(op)
    fx_store(map, derived, sp_known, rest, width)
  end

  defp fx_instr(map, derived, sp_known, "vstr", rest) do
    case vstr_width(rest) do
      {:ok, width} -> fx_store(map, derived, sp_known, rest, width)
      :error -> fx_kill()
    end
  end

  defp fx_instr(map, derived, sp_known, op, rest) when op in @fx_stm do
    case stm_effect(rest, derived) do
      :unmodeled -> fx_kill()
      {effect, derived} -> {apply_effect(map, effect), derived, sp_known}
    end
  end

  defp fx_instr(map, derived, sp_known, op, rest) when op in @fx_load do
    fx_load(map, derived, sp_known, rest)
  end

  defp fx_instr(map, derived, sp_known, op, rest) when op in @fx_ldm do
    fx_ldm(map, derived, sp_known, rest)
  end

  defp fx_instr(map, derived, sp_known, op, rest) when op in ["add", "adds", "sub", "subs"] do
    {map, alu_def(derived, op, rest), sp_known}
  end

  defp fx_instr(map, derived, sp_known, op, rest) when op in ["mov", "movs"] do
    {map, mov_def(derived, rest), sp_known}
  end

  defp fx_instr(map, derived, sp_known, op, rest) when op in @fx_alu do
    fx_alu(map, derived, sp_known, rest)
  end

  defp fx_instr(_map, _derived, _sp_known, _op, _rest), do: fx_kill()

  # A data-processing instruction writes its first register and no
  # memory. The new value is not tracked, so that register's fact is
  # dropped. A form whose destination is not a GPR is not this case.
  defp fx_alu(map, derived, sp_known, rest) do
    if Regex.match?(~r/^r\d+\b/, rest) do
      {map, forget_first_reg(derived, rest), sp_known}
    else
      fx_kill()
    end
  end

  # A load writes its destination register, not memory. Writeback
  # replaces the base, so that fact is dropped too.
  defp fx_load(map, derived, sp_known, rest) do
    if Regex.match?(~r/^r\d+\b/, rest) do
      derived = derived |> forget_first_reg(rest) |> forget_writeback_base(rest)
      {map, derived, sp_known}
    else
      fx_kill()
    end
  end

  defp fx_ldm(map, derived, sp_known, rest) do
    if Regex.match?(~r/^r\d+!?\s*,\s*\{/, rest) do
      derived = derived |> forget_list(rest) |> forget_writeback_base(rest)
      {map, derived, sp_known}
    else
      fx_kill()
    end
  end

  defp fx_store(map, derived, sp_known, rest, width) do
    case store_effect(rest, derived, sp_known, width) do
      :unmodeled ->
        fx_kill()

      effect ->
        {apply_effect(map, effect), forget_writeback_base(derived, rest), sp_known}
    end
  end

  # `s` is 4 bytes, `d` is 8, `q` is 16. Anything else is not a width
  # this scan can name.
  defp vstr_width(rest) do
    cond do
      Regex.match?(~r/^s\d+\b/, rest) -> {:ok, 4}
      Regex.match?(~r/^d\d+\b/, rest) -> {:ok, 8}
      Regex.match?(~r/^q\d+\b/, rest) -> {:ok, 16}
      true -> :error
    end
  end

  defp store_effect(rest, derived, sp_known, width) do
    cond do
      m = Regex.run(~r/^[a-z]\d+\s*,\s*\[(sp|r\d+)\s*,\s*(#-?\d+|r\d+)\](!)?$/, rest) ->
        [_, base, index | bang] = m
        addr_effect(base, index, bang == ["!"], derived, sp_known, width)

      m = Regex.run(~r/^[a-z]\d+\s*,\s*\[(sp|r\d+)\](!)?$/, rest) ->
        [_, base | bang] = m
        addr_effect(base, nil, bang == ["!"], derived, sp_known, width)

      true ->
        :unmodeled
    end
  end

  defp addr_effect("sp", _index, true, _derived, _sp_known, _width), do: :all
  defp addr_effect("sp", _index, _bang, _derived, false, _width), do: :all
  defp addr_effect("sp", nil, false, _derived, true, width), do: word_kills(0, width)

  defp addr_effect("sp", "#" <> n, false, _derived, true, width) do
    word_kills(String.to_integer(n), width)
  end

  defp addr_effect("sp", "r" <> _, false, _derived, true, _width), do: :all

  # A register base is safe only together with its index. Either one
  # being sp, an sp-derived register, or an unknown register can name
  # an outgoing slot. Writeback does not change the address that is
  # stored to; the base fact is dropped by the caller.
  defp addr_effect("r" <> n, index, _bang, derived, sp_known, width) do
    r = String.to_integer(n)

    cond do
      r in [@aux, @scratch] ->
        :all

      match?({:sp, _}, Map.get(derived, r)) ->
        if sp_known do
          case Map.get(derived, r) do
            {:sp, :unk} -> :all
            {:sp, disp} -> indexed_kills(disp, index, width)
          end
        else
          :all
        end

      Map.get(derived, r) == :clean and index_non_sp?(index, derived) ->
        :keep

      true ->
        :all
    end
  end

  defp index_non_sp?(nil, _derived), do: true
  defp index_non_sp?("#" <> _n, _derived), do: true

  defp index_non_sp?("r" <> n, derived) do
    Map.get(derived, String.to_integer(n)) == :clean
  end

  defp index_non_sp?(_index, _derived), do: false

  defp indexed_kills(disp, nil, width), do: word_kills(disp, width)

  defp indexed_kills(disp, "#" <> n, width), do: word_kills(disp + String.to_integer(n), width)

  # A register index has no proved displacement, even when the register
  # is known not to be sp.
  defp indexed_kills(_disp, "r" <> _, _width), do: :all

  defp word_kills(off, width) when off + width <= 0, do: :keep

  defp word_kills(off, width) do
    last = off + width - 1
    first = max(off, 0)
    {:words, Enum.to_list((div(first, 4) * 4)..(div(last, 4) * 4)//4)}
  end

  defp apply_effect(map, :keep), do: map
  defp apply_effect(_map, :all), do: %{}

  defp apply_effect(map, {:words, offs}) do
    Enum.reduce(offs, map, fn off, map -> Map.put(map, off, :clobber) end)
  end

  # A store through a base proved not to be sp misses the outgoing
  # words. sp as the base, an unknown base, and a base this pattern
  # does not parse all clear every slot. An unparsed form is
  # `:unmodeled`, which also drops register facts and the sp fact.
  defp stm_effect(rest, derived) do
    cond do
      Regex.match?(~r/^sp!?\s*,/, rest) ->
        {:all, derived}

      m = Regex.run(~r/^r(\d+)(!)?\s*,\s*\{/, rest) ->
        [_, n | bang] = m
        r = String.to_integer(n)
        writeback = bang == ["!"]

        effect =
          cond do
            r in [@aux, @scratch] -> :all
            Map.get(derived, r) == :clean -> :keep
            true -> :all
          end

        derived = if writeback, do: Map.delete(derived, r), else: derived
        {effect, derived}

      true ->
        :unmodeled
    end
  end

  # Writeback replaces the base. The new value is unknown. A `!` whose
  # base this scan cannot name drops every fact.
  defp forget_writeback_base(derived, rest) do
    cond do
      not String.contains?(rest, "!") ->
        derived

      m = Regex.run(~r/\[(r\d+)\b[^\]]*\]!/, rest) ->
        [_, "r" <> n] = m
        Map.delete(derived, String.to_integer(n))

      m = Regex.run(~r/^(r\d+)\s*!/, rest) ->
        [_, "r" <> n] = m
        Map.delete(derived, String.to_integer(n))

      true ->
        %{}
    end
  end

  defp alu_def(derived, op, rest) do
    cond do
      m = Regex.run(~r/^r(\d+)\s*,\s*sp\s*,\s*#(-?\d+)$/, rest) ->
        [_, rd, n] = m
        put_reg(derived, int(rd), {:sp, String.to_integer(n)})

      m = Regex.run(~r/^r(\d+)\s*,\s*sp\s*,\s*r\d+$/, rest) ->
        [_, rd] = m
        put_reg(derived, int(rd), {:sp, :unk})

      m = Regex.run(~r/^r(\d+)\s*,\s*#(-?\d+)$/, rest) ->
        [_, rd, n] = m
        shift_imm(derived, int(rd), signed_imm(op, n))

      m = Regex.run(~r/^r(\d+)\s*,\s*r(\d+)\s*,\s*#(-?\d+)$/, rest) ->
        [_, rd, rs, n] = m
        shift_from(derived, int(rd), int(rs), signed_imm(op, n))

      m = Regex.run(~r/^r(\d+)\s*,\s*r(\d+)\s*,\s*r(\d+)$/, rest) ->
        [_, rd, rs, rt] = m
        combine_regs(derived, int(rd), int(rs), int(rt))

      m = Regex.run(~r/^r(\d+)\s*,\s*r(\d+)$/, rest) ->
        [_, rd, rs] = m
        two_reg(derived, int(rd), int(rs))

      true ->
        forget_first_reg(derived, rest)
    end
  end

  defp signed_imm(op, n) when op in ["sub", "subs"], do: -String.to_integer(n)
  defp signed_imm(_op, n), do: String.to_integer(n)

  defp mov_def(derived, rest) do
    cond do
      m = Regex.run(~r/^r(\d+)\s*,\s*#(-?\d+)$/, rest) ->
        [_, rd, _] = m
        put_reg(derived, int(rd), :clean)

      m = Regex.run(~r/^r(\d+)\s*,\s*sp$/, rest) ->
        [_, rd] = m
        put_reg(derived, int(rd), {:sp, 0})

      m = Regex.run(~r/^r(\d+)\s*,\s*r(\d+)$/, rest) ->
        [_, rd, rs] = m
        copy_reg(derived, int(rd), int(rs))

      true ->
        forget_first_reg(derived, rest)
    end
  end

  # r6 and r7 are the far-frame scratch registers. A store through
  # either of them is treated as a possible write of the outgoing area,
  # so they are never recorded as a known address.
  defp put_reg(derived, rd, _info) when rd in [6, 7], do: Map.delete(derived, rd)
  defp put_reg(derived, rd, info), do: Map.put(derived, rd, info)

  defp copy_reg(derived, rd, _rs) when rd in [6, 7], do: Map.delete(derived, rd)

  defp copy_reg(derived, rd, rs) do
    case Map.get(derived, rs) do
      nil -> Map.delete(derived, rd)
      info -> Map.put(derived, rd, info)
    end
  end

  defp shift_imm(derived, rd, delta) do
    case Map.get(derived, rd) do
      :clean -> put_reg(derived, rd, :clean)
      {:sp, :unk} -> put_reg(derived, rd, {:sp, :unk})
      {:sp, n} when is_integer(n) -> put_reg(derived, rd, {:sp, n + delta})
      _ -> Map.delete(derived, rd)
    end
  end

  defp shift_from(derived, rd, rs, delta) do
    case Map.get(derived, rs) do
      :clean -> put_reg(derived, rd, :clean)
      {:sp, :unk} -> put_reg(derived, rd, {:sp, :unk})
      {:sp, n} when is_integer(n) -> put_reg(derived, rd, {:sp, n + delta})
      _ -> Map.delete(derived, rd)
    end
  end

  defp combine_regs(derived, rd, rs, rt) do
    a = Map.get(derived, rs)
    b = Map.get(derived, rt)

    cond do
      a == :clean and b == :clean -> put_reg(derived, rd, :clean)
      sp_info?(a) or sp_info?(b) -> put_reg(derived, rd, {:sp, :unk})
      true -> Map.delete(derived, rd)
    end
  end

  defp two_reg(derived, rd, rs) do
    a = Map.get(derived, rd)
    b = Map.get(derived, rs)

    cond do
      a == :clean and b == :clean -> put_reg(derived, rd, :clean)
      sp_info?(a) or sp_info?(b) -> put_reg(derived, rd, {:sp, :unk})
      true -> Map.delete(derived, rd)
    end
  end

  defp sp_info?({:sp, _}), do: true
  defp sp_info?(_), do: false

  defp forget_first_reg(derived, rest) do
    case Regex.run(~r/^r(\d+)\b/, rest) do
      [_, n] -> Map.delete(derived, String.to_integer(n))
      _ -> derived
    end
  end

  defp forget_list(derived, rest) do
    case Regex.run(~r/\{([^}]*)\}/, rest) do
      [_, regs] ->
        Enum.reduce(String.split(regs, ","), derived, fn item, derived ->
          forget_span(derived, String.trim(item))
        end)

      _ ->
        derived
    end
  end

  defp forget_span(derived, item) do
    case Regex.run(~r/^r(\d+)(?:\s*-\s*r(\d+))?$/, item) do
      [_, a, b] ->
        Enum.reduce(String.to_integer(a)..String.to_integer(b), derived, &Map.delete(&2, &1))

      [_, a] ->
        Map.delete(derived, String.to_integer(a))

      _ ->
        derived
    end
  end

  defp int(n), do: String.to_integer(n)

  defp outgoing_stores({:sout, v, off}), do: [{v, off}]

  defp outgoing_stores({:call, _, args, _}) do
    for {v, {:out, off}} <- args, do: {v, off}
  end

  defp outgoing_stores(_), do: []

  defp store_skips(op, i, map) do
    {_, skips} =
      Enum.reduce(outgoing_stores(op), {map, []}, fn {v, off}, {map, skips} ->
        skips = if slot_holds?(map, off, v), do: [{i, off} | skips], else: skips
        {Map.put(map, off, v), skips}
      end)

    skips
  end

  defp slot_holds?(map, off, v) do
    case Map.get(map, off, :missing) do
      ^v -> true
      _ -> false
    end
  end

  defp emit_ops(ops, assign, frame, live_in, live_out, spec) do
    indexed = Enum.with_index(ops)
    skip = redundant_outgoing(ops, known_of(spec))

    {lines, _} =
      Enum.reduce(
        indexed,
        {[],
         %{emerg_used: 0, evicted: [], labels: 0, prefix: spec.prefix, base: nil, skip: skip}},
        fn
          {op, i}, {acc, st} ->
            {more, st} = emit_op(op, i, assign, frame, live_in, live_out, st, ops)
            {acc ++ more, st}
        end
      )

    lines
  end

  defp emit_op({:comment, text}, _i, _as, _fr, _li, _lo, st, _ops), do: {["  @ #{text}"], st}

  defp emit_op({:label, name}, _i, _as, _fr, _li, _lo, st, _ops),
    do: {["#{name}:"], %{st | base: nil}}

  defp emit_op({:br, :al, name}, _i, _as, fr, _li, _lo, st, _ops),
    do: {[jump(fr, name)], st}

  defp emit_op({:br, cond, name}, _i, _as, fr, _li, _lo, st, _ops) do
    {skip, st} = fresh(st)
    {["  #{cond_op(invert(cond))} #{skip}", jump(fr, name), "#{skip}:"], st}
  end

  defp emit_op({:bind, _, _}, i, assign, frame, _li, _lo, st, ops) do
    if i > 0 and match?({:bind, _, _}, Enum.at(ops, i - 1)) do
      {[], st}
    else
      binds = Enum.take_while(Enum.drop(ops, i), &match?({:bind, _, _}, &1))

      pairs =
        for {:bind, v, src} <- binds,
            Map.has_key?(assign, v) do
          {home(v, assign, frame), src_loc(src, frame)}
        end

      {lines, st} = pcopy(pairs, frame, st)
      {lines, %{st | emerg_used: 0}}
    end
  end

  defp emit_op({:ret, pairs}, _i, assign, frame, _li, _lo, st, _ops) do
    {lines, st} =
      pcopy(
        for {v, reg} <- pairs do
          {reg_loc(reg), home(v, assign, frame)}
        end,
        frame,
        st
      )

    {lines, %{st | emerg_used: 0}}
  end

  defp emit_op({:call, name, args, rets}, i, assign, frame, _li, _lo, st, _ops) do
    {stack, regs} =
      Enum.split_with(args, fn
        {_, {:out, _}} -> true
        _ -> false
      end)

    {stack_lines, st} =
      Enum.reduce(stack, {[], st}, fn {v, {:out, off}}, {ls, st} ->
        if MapSet.member?(st.skip, {i, off}) do
          {ls, st}
        else
          {more, st} = move({:abs, off}, home(v, assign, frame), frame, st)
          {ls ++ more, st}
        end
      end)

    {reg_lines, st} =
      pcopy(
        for({v, dst} <- regs, do: {reg_loc(dst), home(v, assign, frame)}),
        frame,
        st
      )

    {ret_lines, st} =
      pcopy(
        for(
          {v, src} <- rets,
          Map.has_key?(assign, v),
          do: {home(v, assign, frame), reg_loc(src)}
        ),
        frame,
        st
      )

    {stack_lines ++ reg_lines ++ ["  bl #{name}"] ++ ret_lines, %{st | emerg_used: 0}}
  end

  defp emit_op({:mov, dst, src}, _i, assign, frame, _li, _lo, st, _ops) do
    if Map.has_key?(assign, dst) do
      {lines, st} = move(home(dst, assign, frame), home(src, assign, frame), frame, st)
      {lines, %{st | emerg_used: 0}}
    else
      {[], st}
    end
  end

  defp emit_op(
         {:fop, fdefs, fuses, gdefs, guses, ntemp, fun},
         i,
         assign,
         frame,
         live_in,
         live_out,
         st,
         _ops
       ) do
    live_fdefs = Enum.filter(fdefs, &Map.has_key?(assign, &1))
    live_gdefs = Enum.filter(gdefs, &Map.has_key?(assign, &1))

    if (fdefs != [] or gdefs != []) and live_fdefs == [] and live_gdefs == [] do
      {[], st}
    else
      emit_fop(
        fdefs,
        fuses,
        gdefs,
        guses,
        ntemp,
        fun,
        assign,
        frame,
        Map.fetch!(live_in, i),
        Map.fetch!(live_out, i),
        st
      )
    end
  end

  defp emit_op({:op, defs, uses, ntemp, fun}, i, assign, frame, live_in, live_out, st, _ops) do
    live_defs = Enum.filter(defs, &Map.has_key?(assign, &1))

    if defs != [] and live_defs == [] do
      {[], st}
    else
      emit_generic(
        live_defs,
        uses,
        ntemp,
        fun,
        assign,
        frame,
        Map.fetch!(live_in, i),
        Map.fetch!(live_out, i),
        st
      )
    end
  end

  defp emit_op(
         {:fx, defs, uses, in_regs, out_regs, clobber, lines},
         i,
         assign,
         frame,
         live_in,
         live_out,
         st,
         _
       ) do
    live_defs = Enum.filter(defs, &Map.has_key?(assign, &1))

    if defs != [] and live_defs == [] do
      {[], st}
    else
      emit_fx(
        defs,
        uses,
        in_regs,
        out_regs,
        clobber,
        lines,
        assign,
        frame,
        Map.fetch!(live_in, i),
        Map.fetch!(live_out, i),
        st
      )
    end
  end

  defp emit_op({:cbr, uses, cond, name, fun}, i, assign, frame, live_in, live_out, st, _) do
    emit_cbr(
      uses,
      cond,
      name,
      fun,
      assign,
      frame,
      Map.fetch!(live_in, i),
      Map.fetch!(live_out, i),
      st
    )
  end

  defp emit_op({:mldr, dst, id, word}, _i, assign, frame, _li, _lo, st, _ops) do
    if Map.has_key?(assign, dst) do
      move(home(dst, assign, frame), {:abs, mem_at(frame, id, word)}, frame, st)
    else
      {[], st}
    end
  end

  defp emit_op({:mstr, src, id, word}, _i, assign, frame, _li, _lo, st, _ops) do
    move({:abs, mem_at(frame, id, word)}, home(src, assign, frame), frame, st)
  end

  defp emit_op({:madr, dst, id, word}, _i, assign, frame, _li, _lo, st, _ops) do
    if Map.has_key?(assign, dst) do
      lines = addr_into(home(dst, assign, frame), mem_at(frame, id, word), frame)
      {lines, clobber_base(lines, st)}
    else
      {[], st}
    end
  end

  defp emit_op({:sout, src, off}, i, assign, frame, _li, _lo, st, _ops) do
    if MapSet.member?(st.skip, {i, off}) do
      {[], st}
    else
      move({:abs, off}, home(src, assign, frame), frame, st)
    end
  end

  defp reg_loc({:reg, r}), do: {:reg, r}
  defp reg_loc({:sreg, s}), do: {:sreg, s}
  defp reg_loc(r) when is_integer(r), do: {:reg, r}

  defp fresh(st), do: {"#{st.prefix}#{st.labels}", %{st | labels: st.labels + 1}}

  defp home(v, assign, frame) do
    case Map.fetch!(assign, v) do
      {:reg, r} -> {:reg, r}
      {:sreg, s} -> {:sreg, s}
      {:spill, s} -> {:abs, frame.spill_at + 4 * s}
      {:in, off} -> {:abs, incoming_at(frame, off)}
    end
  end

  defp incoming_at(frame, off), do: frame.bytes + frame.push_bytes + off

  defp src_loc({:reg, n}, _frame), do: {:reg, n}
  defp src_loc({:sreg, s}, _frame), do: {:sreg, s}
  defp src_loc({:in, off}, frame), do: {:abs, incoming_at(frame, off)}

  defp mem_at(frame, id, word), do: Map.fetch!(frame.mem_off, id) + 4 * word

  # -- generic op ---------------------------------------------------------

  defp emit_generic(defs, uses, ntemp, fun, assign, frame, live_in, live_out, st) do
    keep = MapSet.new(uses)

    {use_regs, setup, taken, st} =
      Enum.reduce(uses, {[], [], MapSet.new(), st}, fn v, {regs, setup, taken, st} ->
        {reg, more, st} = materialize(v, assign, frame, taken, live_in, live_out, keep, st)
        {regs ++ [reg], setup ++ more, MapSet.put(taken, reg), st}
      end)

    {def_regs, def_setup, def_homes, taken, st} =
      Enum.reduce(defs, {[], [], [], taken, st}, fn v, {regs, setup, homes, taken, st} ->
        case home(v, assign, frame) do
          {:reg, r} when r <= 6 ->
            {regs ++ [r], setup, homes, MapSet.put(taken, r), st}

          loc ->
            {t, more, st} = take_temp(taken, assign, frame, live_in, live_out, keep, st)

            {regs ++ [t], setup ++ more, homes ++ [{loc, t}], MapSet.put(taken, t), st}
        end
      end)

    {temps, temp_setup, st} =
      if ntemp == 0 do
        {[], [], st}
      else
        Enum.reduce(1..ntemp, {[], [], taken, st}, fn _, {regs, setup, taken, st} ->
          {t, more, st} = take_temp(taken, assign, frame, live_in, live_out, keep, st)
          {regs ++ [t], setup ++ more, MapSet.put(taken, t), st}
        end)
        |> then(fn {regs, setup, _taken, st} -> {regs, setup, st} end)
      end

    lines = fun.(def_regs, use_regs, temps)
    st = clobber_base(lines, st)

    {def_copy, st} =
      Enum.reduce(def_homes, {[], st}, fn {loc, t}, {acc, st} ->
        {more, st} = move(loc, {:reg, t}, frame, st)
        {acc ++ more, st}
      end)

    {restore, st} = restore_evict(st, frame)

    {setup ++ def_setup ++ temp_setup ++ lines ++ def_copy ++ restore, clear_evict(st)}
  end

  defp materialize(v, assign, frame, taken, live_in, live_out, keep, st) do
    case home(v, assign, frame) do
      {:reg, r} when r <= 6 ->
        if MapSet.member?(taken, r) do
          {t, more, st} = take_temp(taken, assign, frame, live_in, live_out, keep, st)
          {t, more ++ [mov_rr(t, r)], st}
        else
          {r, [], st}
        end

      {:reg, r} ->
        {t, more, st} = take_temp(taken, assign, frame, live_in, live_out, keep, st)
        {t, more ++ [mov_rr(t, r)], st}

      {:abs, off} ->
        {t, more, st} = take_temp(taken, assign, frame, live_in, live_out, keep, st)
        {ls, st} = mem_ld(t, off, frame, st)
        {t, more ++ ls, st}
    end
  end

  # A temporary may be r0–r3, or a callee-saved low register this
  # function already pushes. r6 stays out of that pool on a far frame,
  # where it is the second scratch.
  defp temp_ok?(r, frame) do
    cond do
      r <= 3 -> true
      frame.scratch and r == @aux -> false
      r in frame.push -> true
      true -> false
    end
  end

  defp take_temp(taken, assign, frame, live_in, live_out, keep, st) do
    free =
      Enum.find(0..6, fn r ->
        temp_ok?(r, frame) and not MapSet.member?(taken, r) and
          not blocked?(r, assign, live_in, live_out, keep)
      end)

    case free do
      nil ->
        evict_one(taken, assign, frame, live_in, live_out, keep, st)

      r ->
        {r, [], st}
    end
  end

  defp blocked?(r, assign, live_in, live_out, keep) do
    Enum.any?(live_in, fn v ->
      case Map.get(assign, v) do
        {:reg, ^r} -> MapSet.member?(live_out, v) or MapSet.member?(keep, v)
        _ -> false
      end
    end)
  end

  defp evict_one(taken, assign, frame, live_in, live_out, keep, st) do
    r =
      Enum.find(0..6, fn r ->
        temp_ok?(r, frame) and not MapSet.member?(taken, r) and
          blocked?(r, assign, live_in, live_out, keep)
      end) ||
        Enum.find(0..6, &(temp_ok?(&1, frame) and not MapSet.member?(taken, &1)))

    case r do
      nil ->
        raise "asm alloc ran out of low registers"

      r ->
        {off, st} = take_emerg(st, frame)
        st = %{st | evicted: [{r, off} | st.evicted]}
        {ls, st} = mem_st(r, off, frame, st)
        {r, ls, st}
    end
  end

  defp emit_fop(fdefs, fuses, gdefs, guses, ntemp, fun, assign, frame, live_in, live_out, st) do
    fkeep = MapSet.new(fuses)
    gkeep = MapSet.new(guses)

    {fseen0, ftaken0} =
      Enum.reduce(fuses, {%{}, MapSet.new()}, fn v, {seen, taken} ->
        if Map.has_key?(seen, v) do
          {seen, taken}
        else
          case home(v, assign, frame) do
            {:sreg, s} ->
              if MapSet.member?(taken, s),
                do: {seen, taken},
                else: {Map.put(seen, v, s), MapSet.put(taken, s)}

            _ ->
              {seen, taken}
          end
        end
      end)

    {fuse_regs, fsetup, ftaken, _fseen, st} =
      Enum.reduce(fuses, {[], [], ftaken0, fseen0, st}, fn v, {regs, setup, taken, seen, st} ->
        case Map.fetch(seen, v) do
          {:ok, sreg} ->
            {regs ++ [sreg], setup, taken, seen, st}

          :error ->
            {sreg, more, st} =
              materialize_s(v, assign, frame, taken, live_in, live_out, fkeep, st)

            {regs ++ [sreg], setup ++ more, MapSet.put(taken, sreg), Map.put(seen, v, sreg), st}
        end
      end)

    {fdef_regs, fdef_setup, fdef_homes, _fdef_taken, st} =
      Enum.reduce(fdefs, {[], [], [], MapSet.new(), st}, fn v, {regs, setup, homes, dtaken, st} ->
        case Map.get(assign, v) do
          {:sreg, s} ->
            if not MapSet.member?(dtaken, s) do
              {regs ++ [s], setup, homes, MapSet.put(dtaken, s), st}
            else
              {t, more, st} =
                take_s_temp(
                  MapSet.union(ftaken, dtaken),
                  assign,
                  frame,
                  live_in,
                  live_out,
                  fkeep,
                  st
                )

              {regs ++ [t], setup ++ more, homes ++ [{{:sreg, s}, t}], MapSet.put(dtaken, t), st}
            end

          nil ->
            {t, more, st} =
              take_s_temp(
                MapSet.union(ftaken, dtaken),
                assign,
                frame,
                live_in,
                live_out,
                fkeep,
                st
              )

            {regs ++ [t], setup ++ more, homes, MapSet.put(dtaken, t), st}

          _ ->
            loc = home(v, assign, frame)

            {t, more, st} =
              take_s_temp(
                MapSet.union(ftaken, dtaken),
                assign,
                frame,
                live_in,
                live_out,
                fkeep,
                st
              )

            {regs ++ [t], setup ++ more, homes ++ [{loc, t}], MapSet.put(dtaken, t), st}
        end
      end)

    {gseen0, gtaken0} =
      Enum.reduce(guses, {%{}, MapSet.new()}, fn v, {seen, taken} ->
        if Map.has_key?(seen, v) do
          {seen, taken}
        else
          case home(v, assign, frame) do
            {:reg, r} when r <= 6 ->
              if MapSet.member?(taken, r),
                do: {seen, taken},
                else: {Map.put(seen, v, r), MapSet.put(taken, r)}

            _ ->
              {seen, taken}
          end
        end
      end)

    {guse_regs, gsetup, gtaken, _gseen, st} =
      Enum.reduce(guses, {[], [], gtaken0, gseen0, st}, fn v, {regs, setup, taken, seen, st} ->
        case Map.fetch(seen, v) do
          {:ok, reg} ->
            {regs ++ [reg], setup, taken, seen, st}

          :error ->
            {reg, more, st} = materialize(v, assign, frame, taken, live_in, live_out, gkeep, st)
            {regs ++ [reg], setup ++ more, MapSet.put(taken, reg), Map.put(seen, v, reg), st}
        end
      end)

    {gdef_regs, gdef_setup, gdef_homes, gtaken, st} =
      Enum.reduce(gdefs, {[], [], [], gtaken, st}, fn v, {regs, setup, homes, taken, st} ->
        case Map.get(assign, v) do
          {:reg, r} when r <= 6 ->
            if not MapSet.member?(taken, r) do
              {regs ++ [r], setup, homes, MapSet.put(taken, r), st}
            else
              {t, more, st} = take_temp(taken, assign, frame, live_in, live_out, gkeep, st)
              {regs ++ [t], setup ++ more, homes ++ [{{:reg, r}, t}], MapSet.put(taken, t), st}
            end

          nil ->
            {t, more, st} = take_temp(taken, assign, frame, live_in, live_out, gkeep, st)
            {regs ++ [t], setup ++ more, homes, MapSet.put(taken, t), st}

          _ ->
            loc = home(v, assign, frame)
            {t, more, st} = take_temp(taken, assign, frame, live_in, live_out, gkeep, st)
            {regs ++ [t], setup ++ more, homes ++ [{loc, t}], MapSet.put(taken, t), st}
        end
      end)

    {temps, temp_setup, st} =
      if ntemp == 0 do
        {[], [], st}
      else
        Enum.reduce(1..ntemp, {[], [], gtaken, st}, fn _, {regs, setup, taken, st} ->
          {t, more, st} = take_temp(taken, assign, frame, live_in, live_out, gkeep, st)
          {regs ++ [t], setup ++ more, MapSet.put(taken, t), st}
        end)
        |> then(fn {regs, setup, _taken, st} -> {regs, setup, st} end)
      end

    lines = fun.(fdef_regs, fuse_regs, gdef_regs, guse_regs, temps)
    st = clobber_base(lines, st)

    {fdef_copy, st} =
      Enum.reduce(fdef_homes, {[], st}, fn {loc, t}, {acc, st} ->
        {more, st} = move(loc, {:sreg, t}, frame, st)
        {acc ++ more, st}
      end)

    {gdef_copy, st} =
      Enum.reduce(gdef_homes, {[], st}, fn {loc, t}, {acc, st} ->
        {more, st} = move(loc, {:reg, t}, frame, st)
        {acc ++ more, st}
      end)

    {restore, st} = restore_evict(st, frame)

    {fsetup ++
       fdef_setup ++
       gsetup ++ gdef_setup ++ temp_setup ++ lines ++ fdef_copy ++ gdef_copy ++ restore,
     clear_evict(st)}
  end

  defp materialize_s(v, assign, frame, taken, live_in, live_out, keep, st) do
    case home(v, assign, frame) do
      {:sreg, s} ->
        if MapSet.member?(taken, s) do
          {t, more, st} = take_s_temp(taken, assign, frame, live_in, live_out, keep, st)
          {t, more ++ ["  vmov.f32 s#{t}, s#{s}"], st}
        else
          {s, [], st}
        end

      {:reg, r} ->
        {t, more, st} = take_s_temp(taken, assign, frame, live_in, live_out, keep, st)
        {t, more ++ ["  vmov s#{t}, r#{r}"], st}

      {:abs, off} ->
        {t, more, st} = take_s_temp(taken, assign, frame, live_in, live_out, keep, st)
        {ls, st} = vmem_ld(t, off, frame, st)
        {t, more ++ ls, st}
    end
  end

  defp s_temp_ok?(s, frame) do
    s <= 15 or s in frame.s_push
  end

  defp take_s_temp(taken, assign, frame, live_in, live_out, keep, st) do
    free =
      Enum.find(0..31, fn s ->
        s_temp_ok?(s, frame) and not MapSet.member?(taken, s) and
          not s_blocked?(s, assign, live_in, live_out, keep)
      end)

    case free do
      nil -> evict_one_s(taken, assign, frame, live_in, live_out, keep, st)
      s -> {s, [], st}
    end
  end

  defp s_blocked?(s, assign, live_in, live_out, keep) do
    Enum.any?(live_in, fn v ->
      case Map.get(assign, v) do
        {:sreg, ^s} -> MapSet.member?(live_out, v) or MapSet.member?(keep, v)
        _ -> false
      end
    end)
  end

  defp evict_one_s(taken, assign, frame, live_in, live_out, keep, st) do
    s =
      Enum.find(0..31, fn s ->
        s_temp_ok?(s, frame) and not MapSet.member?(taken, s) and
          s_blocked?(s, assign, live_in, live_out, keep)
      end) ||
        Enum.find(0..31, &(s_temp_ok?(&1, frame) and not MapSet.member?(taken, &1)))

    case s do
      nil ->
        raise "asm alloc ran out of VFP registers"

      s ->
        {off, st} = take_emerg(st, frame)
        st = %{st | evicted: [{:s, s, off} | st.evicted]}
        {ls, st} = vmem_st(s, off, frame, st)
        {s, ls, st}
    end
  end

  defp restore_evict(%{evicted: []} = st, _frame), do: {[], st}

  defp restore_evict(st, frame) do
    # A reload that is spliced onto two arms starts from an unknown
    # base. Rematerialize, then keep whatever the last slot left.
    # An empty evict list must not drop a live r7 window: a later
    # instruction, including a `{:call, ...}` that preserves r7, should
    # still see it.
    Enum.reduce(Enum.reverse(st.evicted), {[], %{st | base: nil}}, fn
      {:s, s, off}, {ls, st} ->
        {more, st} = vmem_ld(s, off, frame, st)
        {ls ++ more, st}

      {r, off}, {ls, st} ->
        {more, st} = mem_ld(r, off, frame, st)
        {ls ++ more, st}
    end)
  end

  defp clear_evict(st), do: %{st | evicted: [], emerg_used: 0}

  # -- fixed sequence and compare-branch ---------------------------------

  defp emit_fx(
         defs,
         uses,
         in_regs,
         out_regs,
         clobber,
         lines,
         assign,
         frame,
         live_in,
         live_out,
         st
       ) do
    clobber = MapSet.new(clobber)
    defset = MapSet.new(defs)
    used0 = st.emerg_used

    # Saves and pcopy share one bump allocator so a break slot cannot
    # land on a still-live save. copy_in slots are free before copy_out.
    {save_lines, saves, st} =
      Enum.reduce(live_out, {[], [], st}, fn v, {ls, sv, st} ->
        if MapSet.member?(defset, v) or not MapSet.member?(live_in, v) do
          {ls, sv, st}
        else
          case Map.get(assign, v) do
            {:reg, r} when r <= 6 ->
              if MapSet.member?(clobber, r) do
                {off, st} = take_emerg(st, frame)
                {more, st} = mem_st(r, off, frame, st)
                {ls ++ more, [{r, off} | sv], st}
              else
                {ls, sv, st}
              end

            _ ->
              {ls, sv, st}
          end
        end
      end)

    save_offs = MapSet.new(saves, &elem(&1, 1))

    {copy_in, st} =
      pcopy(
        for({v, r} <- Enum.zip(uses, in_regs), do: {{:reg, r}, home(v, assign, frame)}),
        frame,
        st
      )

    # Keep the window when every fixed line leaves r7 alone. A `bl` to
    # an audited helper does: the helper preserves r7. Any other write,
    # including a `bl` the audit does not cover, drops the base so the
    # copies after the sequence rebuild it.
    st = %{st | emerg_used: used0 + length(saves)}
    st = if lines_keep_base?(lines), do: st, else: %{st | base: nil}

    {copy_out, st} =
      pcopy(
        for(
          {v, r} <- Enum.zip(defs, out_regs),
          Map.has_key?(assign, v),
          do: {home(v, assign, frame), {:reg, r}}
        ),
        frame,
        st
      )

    refuse_emerg_overlap!(copy_in, save_offs)
    refuse_emerg_overlap!(copy_out, save_offs)

    {restore, st} =
      Enum.reduce(Enum.reverse(saves), {[], st}, fn {r, off}, {ls, st} ->
        {more, st} = mem_ld(r, off, frame, st)
        {ls ++ more, st}
      end)

    {save_lines ++ copy_in ++ lines ++ copy_out ++ restore, %{st | emerg_used: used0}}
  end

  defp emit_cbr(uses, cond, name, fun, assign, frame, live_in, live_out, st) do
    keep = MapSet.new(uses)

    {regs, setup, st} =
      Enum.reduce(uses, {[], [], st}, fn v, {regs, setup, st} ->
        {reg, more, st} =
          materialize(v, assign, frame, MapSet.new(regs), live_in, live_out, keep, st)

        {regs ++ [reg], setup ++ more, st}
      end)

    {skip, st} = fresh(st)
    # Both arms run this reload. It must not assume the base the
    # straight path left in r7, and running it twice must agree.
    {restore, st} = restore_evict(%{st | base: nil}, frame)
    st = clear_evict(st)

    lines =
      setup ++
        fun.(regs) ++
        ["  #{cond_op(invert(cond))} #{skip}"] ++
        restore ++
        [jump(frame, name), "#{skip}:"] ++
        restore

    {lines, st}
  end

  # -- copies -------------------------------------------------------------

  defp pcopy(pairs, frame, st) do
    pairs = Enum.reject(pairs, fn {dst, src} -> dst == src end)
    pcopy_loop(pairs, frame, st, [], 0, length(pairs) + 8)
  end

  # A destination that is not also a source can be written now. A cycle
  # is broken by parking one source in `r7`. That source has to be a
  # destination of another pair: parking an outside source leaves the
  # cycle intact and the next step rewrites the pair to `{r7, r7}`.
  # Anything still stuck spills through an emergency slot.
  defp pcopy_loop([], _frame, st, acc, _spins, _limit), do: {acc, st}

  defp pcopy_loop(pairs, frame, st, acc, spins, limit) do
    pairs = Enum.reject(pairs, fn {dst, src} -> dst == src end)

    cond do
      pairs == [] ->
        {acc, st}

      spins > limit ->
        raise "asm alloc copy did not finish"

      true ->
        src_regs =
          for {_, src} <- pairs, match?({:reg, _}, src) or match?({:sreg, _}, src), do: src

        case Enum.find(pairs, fn {dst, _} -> not reg_in?(dst, src_regs) end) do
          {dst, src} ->
            {more, st} = move(dst, src, frame, st)

            pcopy_loop(
              List.delete(pairs, {dst, src}),
              frame,
              st,
              acc ++ more,
              spins,
              limit
            )

          nil ->
            break_cycle(pairs, frame, st, acc, spins, limit, src_regs)
        end
    end
  end

  defp break_cycle(pairs, frame, st, acc, spins, limit, src_regs) do
    r7_busy? = {:reg, @scratch} in src_regs

    cycle =
      if r7_busy? do
        nil
      else
        Enum.find(pairs, fn
          {{:reg, _}, {:reg, s}} ->
            s != @scratch and
              Enum.any?(pairs, fn
                {{:reg, d}, _} -> d == s
                _ -> false
              end)

          {{:sreg, _}, {:sreg, s}} ->
            Enum.any?(pairs, fn
              {{:sreg, d}, _} -> d == s
              _ -> false
            end)

          _ ->
            false
        end)
      end

    case cycle do
      {{:reg, _} = dst, {:reg, rs}} = pair ->
        rest = List.delete(pairs, pair)
        lines = [mov_rr(@scratch, rs)]
        st = %{st | base: nil}
        pcopy_loop([{dst, {:reg, @scratch}} | rest], frame, st, acc ++ lines, spins + 1, limit)

      {{:sreg, _} = dst, {:sreg, ss}} = pair ->
        rest = List.delete(pairs, pair)
        lines = ["  vmov r#{@scratch}, s#{ss}"]
        st = %{st | base: nil}
        pcopy_loop([{dst, {:reg, @scratch}} | rest], frame, st, acc ++ lines, spins + 1, limit)

      _ ->
        break_slot(pairs, frame, st, acc, spins, limit)
    end
  end

  defp break_slot([{dst, src} | rest], frame, st, acc, spins, limit) do
    {off, st} = take_emerg(st, frame)
    {lines, st} = move({:abs, off}, src, frame, st)
    pcopy_loop([{dst, {:abs, off}} | rest], frame, st, acc ++ lines, spins + 1, limit)
  end

  defp reg_in?({tag, _} = reg, src_regs) when tag in [:reg, :sreg], do: reg in src_regs
  defp reg_in?(_, _), do: false

  defp move(dst, src, _frame, st) when dst == src, do: {[], st}

  defp move({:reg, rd}, {:reg, rs}, _frame, st) do
    line = mov_rr(rd, rs)
    st = if rd == @scratch, do: %{st | base: nil}, else: st
    {[line], st}
  end

  defp move({:sreg, sd}, {:sreg, ss}, _frame, st) do
    {["  vmov.f32 s#{sd}, s#{ss}"], st}
  end

  defp move({:sreg, sd}, {:reg, rs}, _frame, st) do
    {["  vmov s#{sd}, r#{rs}"], st}
  end

  defp move({:reg, rd}, {:sreg, ss}, _frame, st) do
    st = if rd == @scratch, do: %{st | base: nil}, else: st
    {["  vmov r#{rd}, s#{ss}"], st}
  end

  defp move({:sreg, sd}, {:abs, off}, frame, st) do
    vmem_ld(sd, off, frame, st)
  end

  defp move({:abs, off}, {:sreg, ss}, frame, st) do
    vmem_st(ss, off, frame, st)
  end

  defp move({:reg, rd}, {:abs, off}, frame, st) when rd <= 7 do
    mem_ld(rd, off, frame, st)
  end

  # A high register has no Thumb load. On a far frame r6 is reserved,
  # so the word moves through r6 and the r7 window stays. A near frame
  # still stages the word in r7.
  defp move({:reg, rd}, {:abs, off}, frame, st) do
    tmp = if frame.scratch, do: @aux, else: @scratch
    {ls, st} = mem_ld(tmp, off, frame, st)
    st = if tmp == @scratch, do: %{st | base: nil}, else: st
    {ls ++ [mov_rr(rd, tmp)], st}
  end

  defp move({:abs, off}, {:reg, rs}, frame, st) when rs <= 7 do
    mem_st(rs, off, frame, st)
  end

  defp move({:abs, off}, {:reg, rs}, frame, st) do
    tmp = if frame.scratch, do: @aux, else: @scratch
    line = mov_rr(tmp, rs)
    st = if tmp == @scratch, do: %{st | base: nil}, else: st
    {ls, st} = mem_st(tmp, off, frame, st)
    {[line | ls], st}
  end

  defp move({:abs, dst}, {:abs, src}, frame, st) do
    # On a far frame r6 is reserved, so a near copy can use it and
    # leave the r7 window in place. A near frame still uses r7.
    tmp = if frame.scratch, do: @aux, else: @scratch
    {ls, st} = mem_ld(tmp, src, frame, st)
    {ss, st} = mem_st(tmp, dst, frame, st)
    {ls ++ ss, st}
  end

  # A word slot. Offsets past 1020 share an r7 base for one 128-byte
  # window. `st.base` is that `sp` displacement, or nil.
  defp mem_ld(r, off, _frame, st) when off <= 1020 and rem(off, 4) == 0 do
    st = if r == @scratch, do: %{st | base: nil}, else: st
    {["  ldr r#{r}, [sp, ##{off}]"], st}
  end

  defp mem_ld(r, off, frame, st) when r == @scratch do
    if not frame.scratch, do: raise("asm alloc far load of r7 without a scratch register")
    {ls, st, disp} = ensure_base(off, %{st | base: nil})
    lines = ls ++ ["  ldr r#{@aux}, [r#{@scratch}, ##{disp}]", mov_rr(@scratch, @aux)]
    {lines, %{st | base: nil}}
  end

  defp mem_ld(r, off, _frame, st) do
    {ls, st, disp} = ensure_base(off, st)
    {ls ++ ["  ldr r#{r}, [r#{@scratch}, ##{disp}]"], st}
  end

  defp mem_st(r, off, _frame, st) when off <= 1020 and rem(off, 4) == 0 do
    st = if r == @scratch, do: %{st | base: nil}, else: st
    {["  str r#{r}, [sp, ##{off}]"], st}
  end

  defp mem_st(r, off, frame, st) when r == @scratch do
    if not frame.scratch, do: raise("asm alloc far store of r7 without a scratch register")
    {ls, st, disp} = ensure_base(off, %{st | base: nil})
    lines = [mov_rr(@aux, @scratch)] ++ ls ++ ["  str r#{@aux}, [r#{@scratch}, ##{disp}]"]
    {lines, st}
  end

  defp mem_st(r, off, _frame, st) do
    {ls, st, disp} = ensure_base(off, st)
    {ls ++ ["  str r#{r}, [r#{@scratch}, ##{disp}]"], st}
  end

  defp vmem_ld(s, off, _frame, st) when off <= 1020 and rem(off, 4) == 0 do
    {["  vldr.32 s#{s}, [sp, ##{off}]"], st}
  end

  defp vmem_ld(s, off, _frame, st) do
    {ls, st, disp} = ensure_base(off, st)
    {ls ++ ["  vldr.32 s#{s}, [r#{@scratch}, ##{disp}]"], st}
  end

  defp vmem_st(s, off, _frame, st) when off <= 1020 and rem(off, 4) == 0 do
    {["  vstr.32 s#{s}, [sp, ##{off}]"], st}
  end

  defp vmem_st(s, off, _frame, st) do
    {ls, st, disp} = ensure_base(off, st)
    {ls ++ ["  vstr.32 s#{s}, [r#{@scratch}, ##{disp}]"], st}
  end

  defp ensure_base(off, _st) when rem(off, 4) != 0 do
    raise "asm alloc unaligned frame offset #{off}"
  end

  defp ensure_base(off, st) do
    {kind, at} = base_of(off)
    disp = off - at

    if disp < 0 or disp > 124 or rem(disp, 4) != 0 do
      raise "asm alloc window #{at}+#{disp} for #{off}"
    end

    if st.base == at do
      {[], st, disp}
    else
      lines =
        case kind do
          :add -> ["  add r#{@scratch}, sp, ##{at}"]
          :mat -> load32(@scratch, at) ++ ["  add r#{@scratch}, sp, r#{@scratch}"]
        end

      {lines, %{st | base: at}, disp}
    end
  end

  # 1024..1144 sit on `add r7, sp, #1020`. Farther slots use a
  # 128-byte aligned window, which is exactly the Thumb immediate.
  defp base_of(off) when off > 1020 and off <= 1144, do: {:add, 1020}

  defp base_of(off) do
    at = off - rem(off, 128)

    if off - at <= 124 do
      {:mat, at}
    else
      at = off - 124
      {:mat, at - rem(at, 4)}
    end
  end

  defp clobber_base(lines, st) do
    if Enum.any?(lines, &writes_r7?/1), do: %{st | base: nil}, else: st
  end

  @doc false
  def r7_preserving_helpers, do: @r7_preserving

  @doc false
  def outgoing_safe_helpers, do: @outgoing_safe

  # A `bl` keeps the window only when its target is an audited helper.
  # A `blx` always drops it: the target is a register or a name this
  # list does not cover. Every other line keeps it when it does not
  # write r7. A label inside the sequence is one of those lines: no
  # instruction on any path through the sequence writes r7, so the
  # window is the same afterwards.
  defp lines_keep_base?(lines) do
    Enum.all?(lines, fn line ->
      cond do
        blx?(line) -> false
        (name = bl_target(line)) != nil -> MapSet.member?(@r7_preserving, name)
        true -> not writes_r7?(line)
      end
    end)
  end

  defp blx?(line), do: Regex.match?(~r/^\s+blx(\s|$)/, line)

  defp bl_target(line) do
    case Regex.run(~r/^\s+bl\s+(\S+)/, line) do
      [_, name] -> name
      _ -> nil
    end
  end

  @doc false
  # True when every write of r7 sits inside a push that saved r7 and a
  # later pop that restores it, and the pushes and pops balance.
  def preserves_r7?(text) when is_binary(text) do
    {saved, ok} =
      text
      |> String.split("\n")
      |> Enum.reduce_while({0, true}, fn line, {saved, true} ->
        cond do
          list_has_r7?(line, "push") ->
            {:cont, {saved + 1, true}}

          list_has_r7?(line, "pop") ->
            if saved == 0, do: {:halt, {0, false}}, else: {:cont, {saved - 1, true}}

          writes_r7?(line) and saved == 0 ->
            {:halt, {0, false}}

          true ->
            {:cont, {saved, true}}
        end
      end)

    ok and saved == 0
  end

  defp list_has_r7?(line, op) do
    case Regex.run(~r/^\s+#{op}\s+\{([^}]*)\}/, line) do
      [_, regs] ->
        regs
        |> String.split(",")
        |> Enum.any?(&reg_range_has_r7?(String.trim(&1)))

      _ ->
        false
    end
  end

  # Instructions with no destination register. Every other Thumb
  # instruction writes its first operand, so the check does not depend
  # on knowing each mnemonic that can write r7.
  @no_dest ~w(str strb strh vstr vstr.32 push vpush vpop cmp cmn tst vcmp.f32 it itt ite b bl bx blx bkpt nop svc dmb dsb isb cpsid cpsie)
  @branches ~w(beq bne bcs bcc bhs blo bmi bpl bvs bvc bhi bls bge blt bgt ble bal)

  @doc false
  # True when the instruction on `line` can leave a new value in r7:
  # r7 as the destination, r7 in a `pop`/`ldm` list, or r7 as a
  # written-back `ldm`/`stm` base. Labels, directives, and comments
  # write nothing.
  def writes_r7?(line) do
    case Regex.run(~r/^\s+([a-z][a-z0-9.]*)(?:\s+(.*))?$/, line) do
      [_, op | rest] -> op_writes_r7?(op, operands(rest))
      _ -> false
    end
  end

  defp operands([]), do: ""
  defp operands([text]), do: text |> String.split("@", parts: 2) |> hd() |> String.trim()

  defp op_writes_r7?(op, text) when op in ["pop", "ldm", "ldmia", "ldmfd"] do
    in_list?(text) or writeback_r7?(text)
  end

  defp op_writes_r7?(op, text) when op in ["stm", "stmia", "stmea"], do: writeback_r7?(text)
  defp op_writes_r7?(op, _text) when op in @no_dest or op in @branches, do: false
  defp op_writes_r7?(_op, text), do: Regex.match?(~r/^r7\b/, text)

  defp in_list?(text) do
    case Regex.run(~r/\{([^}]*)\}/, text) do
      [_, regs] -> regs |> String.split(",") |> Enum.any?(&reg_range_has_r7?(String.trim(&1)))
      _ -> false
    end
  end

  defp reg_range_has_r7?(item) do
    case Regex.run(~r/^r(\d+)(?:\s*-\s*r(\d+))?$/, item) do
      [_, a] -> a == "7"
      [_, a, b] -> String.to_integer(a) <= 7 and 7 <= String.to_integer(b)
      _ -> false
    end
  end

  defp writeback_r7?(text), do: Regex.match?(~r/^r7\s*!/, text)

  # `r7` is a low register. The clause that builds an address in a
  # high register calls this with `r7`, so `r7` has to be handled here.
  # Leaving it to the high-register clause recurses forever.
  defp addr_into({:reg, r}, off, _frame) when r <= 7 and off <= 1020 and rem(off, 4) == 0 do
    ["  add r#{r}, sp, ##{off}"]
  end

  defp addr_into({:reg, r}, off, _frame) when r <= 7 do
    load32(r, off) ++ ["  add r#{r}, sp, r#{r}"]
  end

  defp addr_into({:reg, r}, off, frame) do
    addr_into({:reg, @scratch}, off, frame) ++ [mov_rr(r, @scratch)]
  end

  defp addr_into({:abs, dest}, off, frame) do
    addr_into({:reg, @scratch}, off, frame) ++ str_sp(@scratch, dest, frame)
  end

  defp str_sp(r, off, _frame) when off <= 1020 and rem(off, 4) == 0,
    do: ["  str r#{r}, [sp, ##{off}]"]

  defp str_sp(r, off, frame) when r == @scratch do
    if frame.scratch do
      [mov_rr(@aux, @scratch)] ++ addr_r7(off) ++ ["  str r#{@aux}, [r#{@scratch}]"]
    else
      raise "asm alloc far store of r7 without a scratch register"
    end
  end

  defp str_sp(r, off, _frame) do
    addr_r7(off) ++ ["  str r#{r}, [r#{@scratch}]"]
  end

  defp addr_r7(off), do: load32(@scratch, off) ++ ["  add r#{@scratch}, sp, r#{@scratch}"]

  # ARMv6-M: `movs Rd, Rs` is encoding T1 (LSL #0) and is the only
  # defined low-to-low register copy. `mov Rd, Rs` is T2, and T2 is
  # unpredictable when both registers are r0–r7. T1 sets N and Z and
  # leaves C and V unchanged, so it is only emitted where the flags
  # are dead. T2 is used when at least one register is high.
  @doc false
  def mov_rr(rd, rs) when rd <= 7 and rs <= 7, do: "  movs r#{rd}, r#{rs}"
  def mov_rr(rd, rs), do: "  mov r#{rd}, r#{rs}"

  defp take_emerg(st, frame) do
    n = st.emerg_used
    if n >= frame.emerg, do: raise("asm alloc ran out of emergency slots")
    {frame.emerg_at + 4 * n, %{st | emerg_used: n + 1}}
  end

  # Shared take_emerg already prevents overlap. This refuses a
  # store into a still-live save, including a future pcopy path
  # that bypasses the bump, rather than silently miscompiling.
  defp refuse_emerg_overlap!(lines, save_offs) do
    Enum.each(lines, fn line ->
      case Regex.run(~r/(?:str r|vstr\.32 s)\d+, \[sp, #(\d+)\]/, line) do
        [_, off] ->
          if String.to_integer(off) in save_offs do
            raise "asm alloc emergency save overlapped a copy slot"
          end

        _ ->
          :ok
      end
    end)
  end

  defp cond_op(:eq), do: "beq"
  defp cond_op(:ne), do: "bne"
  defp cond_op(:hs), do: "bhs"
  defp cond_op(:lo), do: "blo"
  defp cond_op(:hi), do: "bhi"
  defp cond_op(:ls), do: "bls"

  defp invert(:eq), do: :ne
  defp invert(:ne), do: :eq
  defp invert(:hs), do: :lo
  defp invert(:lo), do: :hs
  defp invert(:hi), do: :ls
  defp invert(:ls), do: :hi
end
