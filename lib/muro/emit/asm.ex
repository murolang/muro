defmodule Muro.Emit.Asm do
  @moduledoc """
  Emit a closed run as Cortex-M0 Thumb. Specs and evidence are omitted.
  Run bodies are the image from `Muro.IR`.

  The text is what the assembler translates. A book that stays in the
  Nat fragment is the boxed Peano arena this file already emits: a
  closed numeral is the successor chain for `suc`. A book whose live
  layouts are words, all-nullary data, `Opt` of a one-word payload or
  of `U64`, slices, unboxed products, and flat single-constructor
  boxed data is the zero-heap protocol image in `Muro.Emit.AsmProto`. Each session
  the stepper fragment covers is a zero-heap step function after the
  runs (`Muro.Emit.AsmSession`); a session outside it is omitted with a
  comment, and never refuses the book. A refusal is
  the elaboration's, `c:string` when the image carries a string, or
  `asm:scope` when the image is outside both fragments. `asm:scope`
  leaves the image well formed.
  """

  alias Muro.{Emit, IR}
  alias Muro.Emit.{AsmNat, AsmProto, AsmSel, AsmSession}

  @runtime ~w(
    muro_zero_obj muro_suc muro_reset muro_from_u64 muro_to_u64 muro_trap
    arena arena_at arena_end main Reset_Handler
  ) ++ AsmProto.helpers()

  @reserved MapSet.new(
              @runtime ++
                ~w(
                  r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15
                  sp lr pc ip sl fp sb
                  text data bss global type word align syntax cpu thumb
                  section ltorg thumb_func
                )
            )

  # `sub sp, #imm` encodes an imm7, in units of 4, so at most 508.
  # `ldr`/`str [sp, #imm]` reach further. The frame check uses the sub.
  @max_sub 508

  @doc """
  Render `book` as one Cortex-M0 assembly file.

  `lowering: :alloc` keeps a live value in a register and spills what
  does not fit. `lowering: :slots` stores every live value in the frame.
  """
  def render(book, stem, opts \\ []) when is_list(book) and is_binary(stem) and is_list(opts) do
    {:ok, kept, notes} = Muro.Emit.F32Refuse.prepare(book, :asm)
    banner = Muro.Emit.F32Refuse.banner(:asm, notes)

    # A book that is only operators has nothing else to emit. Trying the
    # image would report the lambda around the operator, or the runs an
    # import brought in. The comment is the whole file.
    if notes != [] and not Muro.Emit.F32Refuse.carry?(book) do
      {:ok, banner}
    else
      case render_book(kept, stem, opts) do
        {:ok, src} -> {:ok, banner <> src}
        other -> other
      end
    end
  end

  defp render_book(book, stem, opts) when is_list(book) and is_binary(stem) and is_list(opts) do
    mode = Keyword.get(opts, :lowering, :alloc)

    case Emit.refuse_may_fail(book) do
      {:error, _} = err ->
        err

      :ok ->
        case IR.elaborate(book, refuse_f32: true) do
          {:ok, funs} ->
            # A generated fold is `stepN` in the run image. A source run
            # may have that name. Rename the fold before either image
            # builds its label map, and retarget only the fold reference.
            funs = disambiguate_steps(funs)
            # A book of sessions and no run is the zero-heap image, not
            # the Nat arena.
            sessions_only? = funs == [] and Enum.any?(book, &(Map.get(&1, :kind) == :session))

            cond do
              string_image?(funs) ->
                {:error, "c:string"}

              scope_ok?(funs) and not sessions_only? ->
                compile(book, funs, stem, mode)

              true ->
                compile_proto(book, funs, stem, mode)
            end

          {:error, reason} ->
            {:error, reason}
        end
    end
  end

  defp compile(book, funs, stem, :slots) do
    names = names_of(book, funs)

    with {:ok, texts} <- emit_funs(funs, names) do
      finish(book, funs, names, stem, false, [header(stem), runtime() | texts])
    end
  end

  defp compile(book, funs, stem, :alloc) do
    names = names_of(book, funs)

    with {:ok, texts} <- AsmNat.compile(funs, names) do
      finish(book, funs, names, stem, false, [header(stem), runtime() | texts])
    end
  end

  # A run outside the Nat fragment is the zero-heap protocol image or
  # asm:scope. That image has no arena and no Nat runtime.
  defp compile_proto(book, funs, stem, :slots) do
    names = names_of(book, funs)

    with {:ok, texts} <- AsmProto.compile(book, funs, names) do
      finish(book, funs, names, stem, true, [header(stem) | texts])
    end
  end

  defp compile_proto(book, funs, stem, :alloc) do
    names = names_of(book, funs)

    with {:ok, texts} <- AsmSel.compile(book, funs, names) do
      finish(book, funs, names, stem, true, [header(stem) | texts])
    end
  end

  defp finish(book, funs, names, stem, proto?, parts) do
    sess = sessions(book, funs, names, stem, proto?)
    {:ok, Enum.join(parts ++ sess, "\n\n") <> "\n"}
  end

  # The session steppers of the book, after the runs. A label is claimed
  # against every run label and the runtime.
  defp sessions(book, funs, names, stem, proto?) do
    used = MapSet.new(@runtime ++ Map.values(names))
    AsmSession.compile(book, stem <> ".muro", funs, names, used, proto?)
  end

  @doc """
  The sessions `render/2` emits for `book`, `[%{name, base, machine}]`,
  and the ones it omits, `[{name, reason}]`, as `{:ok, {kept, omitted}}`.
  """
  def session_layout(book, stem) when is_list(book) and is_binary(stem) do
    with {:ok, funs} <- IR.elaborate(book, refuse_f32: true) do
      names = names_of(book, funs)
      sessions_only? = funs == [] and Enum.any?(book, &(Map.get(&1, :kind) == :session))
      proto? = not (scope_ok?(funs) and not sessions_only?)
      used = MapSet.new(@runtime ++ Map.values(names))
      {:ok, AsmSession.layout(book, stem <> ".muro", funs, names, used, proto?)}
    end
  end

  defp emit_funs(funs, names) do
    case Enum.reduce_while(funs, {:ok, [], 0}, fn fun, {:ok, acc, l} ->
           case emit_fun(fun, names, l) do
             {:ok, text, l} -> {:cont, {:ok, acc ++ [text], l}}
             {:error, _} = err -> {:halt, err}
           end
         end) do
      {:ok, texts, _l} -> {:ok, texts}
      {:error, _} = err -> err
    end
  end

  defp emit_fun(fun, names, l) do
    env = Enum.with_index(fun.params, fn {pname, _lay, _g}, i -> {pname, i} end)
    st = %{env: env, n: length(env), l: l, names: names}

    with {:ok, body, st} <- emit_tm(fun.body, st) do
      sub = stack_sub(st.n)

      if sub > @max_sub do
        {:error, "asm:scope"}
      else
        name = Map.fetch!(names, fun.name)

        stores =
          Enum.map(env, fn {_pname, i} -> "  str r#{i}, [sp, ##{i * 4}]" end)

        {:ok, fun_text(fun.export, name, sub, stores, body), st.l}
      end
    end
  end

  defp emit_tm({:var, name}, st) do
    case lookup(st.env, name) do
      nil -> {:error, "asm:scope"}
      slot -> {:ok, ["  ldr r0, [sp, ##{slot * 4}]"], st}
    end
  end

  defp emit_tm(:ze, st), do: {:ok, ["  ldr r0, =muro_zero_obj"], st}

  defp emit_tm({:nat, n}, st) when is_integer(n) and n >= 0 do
    emit_tm(nat_spine(n), st)
  end

  defp emit_tm({:su, u}, st) do
    with {:ok, lines, st} <- emit_tm(u, st) do
      {:ok, lines ++ ["  bl muro_suc"], st}
    end
  end

  defp emit_tm({:call, name, args}, st) do
    with {:ok, saved, slots, st} <- save_args(args, st) do
      case Map.fetch(st.names, name) do
        :error ->
          {:error, "asm:scope"}

        {:ok, fname} ->
          loads =
            slots
            |> Enum.with_index()
            |> Enum.map(fn {slot, i} -> "  ldr r#{i}, [sp, ##{slot * 4}]" end)

          {:ok, saved ++ loads ++ ["  bl #{fname}"], st}
      end
    end
  end

  defp emit_tm({:let, name, :nat, _g, val, body}, st) do
    outer = st.env

    with {:ok, vlines, st} <- emit_tm(val, st) do
      slot = st.n
      st = %{st | n: slot + 1, env: [{name, slot} | outer]}

      with {:ok, blines, st} <- emit_tm(body, st) do
        lines = vlines ++ ["  str r0, [sp, ##{slot * 4}]"] ++ blines
        {:ok, lines, %{st | env: outer}}
      end
    end
  end

  defp emit_tm({:match, scrut, [{:arm, "zero", [], z}, {:arm, "suc", [y], s}]}, st) do
    outer = st.env
    {lzero, st} = fresh(st)
    {ljoin, st} = fresh(st)

    with {:ok, slines, st} <- emit_tm(scrut, st) do
      bslot = st.n
      st = %{st | n: bslot + 1}

      with {:ok, zlines, st} <- emit_tm(z, st),
           {:ok, sbody, st} <- emit_tm(s, %{st | env: [{y, bslot} | outer]}) do
        lines =
          slines ++
            [
              "  ldr r1, [r0]",
              "  cmp r1, #0",
              "  beq #{lzero}",
              "  ldr r0, [r0, #4]",
              "  str r0, [sp, ##{bslot * 4}]"
            ] ++
            sbody ++
            [
              "  b #{ljoin}",
              "#{lzero}:"
            ] ++
            zlines ++
            ["#{ljoin}:"]

        {:ok, lines, %{st | env: outer}}
      end
    end
  end

  defp emit_tm(_other, _st), do: {:error, "asm:scope"}

  defp save_args(args, st) do
    Enum.reduce_while(args, {:ok, [], [], st}, fn arg, {:ok, lines, slots, st} ->
      case emit_tm(arg, st) do
        {:ok, alines, st} ->
          slot = st.n
          st = %{st | n: slot + 1}
          store = "  str r0, [sp, ##{slot * 4}]"
          {:cont, {:ok, lines ++ alines ++ [store], slots ++ [slot], st}}

        {:error, _} = err ->
          {:halt, err}
      end
    end)
  end

  defp fun_text(export, name, sub, stores, body) do
    glob = if export, do: [".global #{name}"], else: []

    head = [
      ".text",
      ".align 2"
    ]

    sig = [
      ".type #{name}, %function",
      ".thumb_func",
      "#{name}:",
      "  push {r4, r5, r6, r7, lr}",
      "  sub sp, ##{sub}"
    ]

    tail = [
      "  add sp, ##{sub}",
      "  pop {r4, r5, r6, r7, pc}",
      "  .ltorg"
    ]

    (head ++ glob ++ sig ++ stores ++ body ++ tail)
    |> Enum.join("\n")
  end

  # push of five registers leaves sp 4 bytes off an 8-byte boundary.
  # The adjustment covers the slots and is 4 (mod 8), so a `bl` sees
  # an 8-byte-aligned sp. The result is at most 508.
  defp stack_sub(slots) do
    bytes = slots * 4
    if rem(bytes, 8) == 4, do: bytes, else: bytes + 4
  end

  defp fresh(st) do
    {".L#{st.l}", %{st | l: st.l + 1}}
  end

  defp lookup(env, name) do
    Enum.find_value(env, fn
      {^name, slot} -> slot
      _ -> nil
    end)
  end

  # The Nat fragment has no string register. A length-carrying string is
  # the C, Rust, and Zig image. This backend keeps the refusal.
  defp string_image?(funs) do
    Enum.any?(funs, fn fun ->
      string_lay?(fun.ret) or Enum.any?(fun.params, fn p -> string_lay?(Muro.IR.param_lay(p)) end) or
        string_tm?(fun.body)
    end)
  end

  defp string_lay?(:string), do: true
  defp string_lay?({:opt, a}), do: string_lay?(a)
  defp string_lay?({:pair, a, b}), do: string_lay?(a) or string_lay?(b)
  defp string_lay?({:stream, a}), do: string_lay?(a)
  defp string_lay?(_), do: false

  defp string_tm?({:str, _}), do: true
  defp string_tm?({:scat, _, _}), do: true
  defp string_tm?({:slen, _}), do: true
  defp string_tm?({:seq, _, _}), do: true
  defp string_tm?({:sbytes, _}), do: true
  defp string_tm?(tm) when is_tuple(tm), do: Enum.any?(Tuple.to_list(tm), &string_tm?/1)
  defp string_tm?(tm) when is_list(tm), do: Enum.any?(tm, &string_tm?/1)
  defp string_tm?(_), do: false

  defp scope_ok?(funs) do
    Enum.all?(funs, fn fun ->
      fun.ret == :nat and length(fun.params) <= 4 and
        Enum.all?(fun.params, fn p -> Muro.IR.param_lay(p) == :nat end) and
        nat_tm?(fun.body)
    end)
  end

  defp nat_tm?({:var, name}) when is_binary(name), do: true
  defp nat_tm?(:ze), do: true
  defp nat_tm?({:nat, n}) when is_integer(n) and n >= 0, do: true
  defp nat_tm?({:su, u}), do: nat_tm?(u)

  defp nat_tm?({:call, name, args}) when is_binary(name) and length(args) <= 4 do
    Enum.all?(args, &nat_tm?/1)
  end

  defp nat_tm?({:let, name, :nat, _g, val, body}) when is_binary(name) do
    nat_tm?(val) and nat_tm?(body)
  end

  defp nat_tm?({:match, scrut, [{:arm, "zero", [], z}, {:arm, "suc", [y], s}]})
       when is_binary(y) do
    nat_tm?(scrut) and nat_tm?(z) and nat_tm?(s)
  end

  defp nat_tm?(_other), do: false

  # `stepN` is the run image's name for a generated fold or stream step.
  # A source run may be called the same thing. The fold takes
  # `muro_fold_stepN` so the signature and the label stay the fold's.
  # A call of the source run is left on that run.
  defp disambiguate_steps(funs) do
    user = MapSet.new(for fun <- funs, not generated_step?(fun), do: fun.name)

    {rev, renames} =
      Enum.reduce(funs, {[], %{}}, fn fun, {acc, renames} ->
        if generated_step?(fun) and MapSet.member?(user, fun.name) do
          fresh = fresh_step(fun.name, user, renames)
          {[%{fun | name: fresh} | acc], Map.put(renames, fun.name, fresh)}
        else
          {[fun | acc], renames}
        end
      end)

    funs = Enum.reverse(rev)
    if renames == %{}, do: funs, else: Enum.map(funs, &rewrite_step_refs(&1, renames))
  end

  defp generated_step?(fun), do: Map.get(fun, :generated) == true

  defp fresh_step(name, user, renames) do
    base = "muro_fold_" <> name
    taken = MapSet.union(user, MapSet.new(Map.values(renames)))
    claim_step(base, 1, taken)
  end

  defp claim_step(base, 1, taken) do
    if MapSet.member?(taken, base), do: claim_step(base, 2, taken), else: base
  end

  defp claim_step(base, n, taken) do
    name = "#{base}_#{n}"
    if MapSet.member?(taken, name), do: claim_step(base, n + 1, taken), else: name
  end

  defp rewrite_step_refs(fun, renames), do: %{fun | body: rewrite_tm(fun.body, renames)}

  defp rewrite_tm({:bfold, step, caps, z, s}, renames) do
    {:bfold, Map.get(renames, step, step), rewrite_tm(caps, renames), rewrite_tm(z, renames),
     rewrite_tm(s, renames)}
  end

  defp rewrite_tm({:stream, seed, caps, step}, renames) when is_binary(step) do
    {:stream, rewrite_tm(seed, renames), rewrite_tm(caps, renames), Map.get(renames, step, step)}
  end

  defp rewrite_tm(tm, renames) when is_tuple(tm) do
    tm |> Tuple.to_list() |> Enum.map(&rewrite_tm(&1, renames)) |> List.to_tuple()
  end

  defp rewrite_tm(tm, renames) when is_list(tm), do: Enum.map(tm, &rewrite_tm(&1, renames))
  defp rewrite_tm(tm, _renames), do: tm

  defp names_of(book, funs) do
    names = Emit.def_names(book, &asm_base/1, MapSet.new(@runtime))

    {names, _used} =
      Enum.reduce(funs, {names, MapSet.new(@runtime ++ Map.values(names))}, fn fun,
                                                                               {names, used} ->
        if Map.has_key?(names, fun.name) do
          {names, used}
        else
          {rn, used} = claim(asm_base(fun.name), used)
          {Map.put(names, fun.name, rn), used}
        end
      end)

    names
  end

  defp asm_base(name) do
    n =
      name
      |> String.replace("-", "_")
      |> String.replace("'", "_")

    cond do
      n == "" or n == "_" -> "x"
      String.match?(n, ~r/^[0-9]/) -> "muro_" <> n
      String.starts_with?(n, "_") -> "muro_" <> n
      MapSet.member?(@reserved, n) -> "muro_" <> n
      true -> n
    end
  end

  defp claim(base, used) do
    name = if MapSet.member?(used, base), do: bump(base, 2, used), else: base
    {name, MapSet.put(used, name)}
  end

  defp bump(base, i, used) do
    n = "#{base}_#{i}"
    if MapSet.member?(used, n), do: bump(base, i + 1, used), else: n
  end

  defp header(stem) do
    """
    @ generated by muro — do not edit
    @ #{stem}.s
    .syntax unified
    .arch armv6-m
    .cpu cortex-m0
    .thumb
    """
    |> String.trim()
  end

  @doc false
  # Each Nat runtime function the image emits, as `{name, text}`.
  # `muro_zero_obj` is rodata and is not included.
  def runtime_bodies do
    text = runtime()

    Regex.scan(~r/^\.thumb_func\n([A-Za-z0-9_]+):/m, text)
    |> Enum.map(fn [_, name] ->
      {:ok, re} = Regex.compile("(?s)#{name}:\\n(.*?)(?=\\n\\.thumb_func|\\n\\.section|\\z)")
      [_, body] = Regex.run(re, text)
      {name, "#{name}:\n#{body}"}
    end)
  end

  defp runtime do
    """
    .text
    .align 2
    .global muro_suc
    .type muro_suc, %function
    .thumb_func
    muro_suc:
      ldr r1, =arena_at
      ldr r2, [r1]
      cmp r2, #0
      bne .Lsuc_ready
      ldr r2, =arena
      str r2, [r1]
    .Lsuc_ready:
      ldr r3, =arena_end
      subs r3, r3, r2
      cmp r3, #8
      blo muro_trap
      movs r3, #1
      str r3, [r2]
      str r0, [r2, #4]
      movs r0, r2
      adds r2, #8
      str r2, [r1]
      bx lr
      .ltorg

    .align 2
    .global muro_from_u64
    .type muro_from_u64, %function
    .thumb_func
    muro_from_u64:
      push {r4, lr}
      movs r4, r0
      ldr r0, =muro_zero_obj
    .Lfrom:
      cmp r4, #0
      beq .Lfrom_done
      bl muro_suc
      subs r4, #1
      b .Lfrom
    .Lfrom_done:
      pop {r4, pc}
      .ltorg

    .align 2
    .global muro_to_u64
    .type muro_to_u64, %function
    .thumb_func
    muro_to_u64:
      movs r1, #0
    .Lto:
      ldr r2, [r0]
      cmp r2, #0
      beq .Lto_done
      ldr r0, [r0, #4]
      adds r1, #1
      b .Lto
    .Lto_done:
      movs r0, r1
      bx lr

    .align 2
    .global muro_reset
    .type muro_reset, %function
    .thumb_func
    muro_reset:
      ldr r0, =arena
      ldr r1, =arena_at
      str r0, [r1]
      bx lr
      .ltorg

    .align 2
    .type muro_trap, %function
    .thumb_func
    muro_trap:
      bkpt #0
      b muro_trap

    .section .rodata
    .align 2
    muro_zero_obj:
      .word 0
      .word 0

    .section .bss
    .align 2
    arena_at:
      .space 4
    arena:
      .space 8192
    arena_end:
    """
    |> String.trim()
  end

  defp nat_spine(0), do: :ze
  defp nat_spine(n) when is_integer(n) and n > 0, do: {:su, nat_spine(n - 1)}
end
