defmodule Muro.Emit.Asm do
  @moduledoc """
  Emit a closed run as Cortex-M Thumb (Cortex-M0 by default; `cpu:`
  selects `:cortex_m0`, `:cortex_m4`, `:cortex_m4f`, or `:cortex_m7`,
  with hard-float VFPv4-SP scalar `F32` on `:cortex_m4f` and `:cortex_m7`).
  Specs and evidence are omitted. Run bodies are the image from `Muro.IR`.

  The text is what the assembler translates. A book that stays in the
  Nat fragment is the boxed Peano arena this file already emits: a
  closed numeral is the successor chain for `suc`. A book whose live
  layouts are words (including `I64`), `Nat` as a checked 64-bit word,
  all-nullary data, `Opt` of a one-word payload or of `U64` or `I64`,
  slices, unboxed products, and flat single-constructor boxed data is
  the zero-heap protocol image in `Muro.Emit.AsmProto`. Each session
  the stepper fragment covers is a zero-heap step function after the
  runs (`Muro.Emit.AsmSession`); a session outside it is omitted with a
  comment, and never refuses the book. A refusal is
  the elaboration's, `c:string` when the image carries a string, or
  `asm:scope: run NAME: REASON` when the image is outside both
  fragments. The reason is the check that failed. `explain: true`
  lists every such run, in book order. The refusal leaves the image
  well formed. `skip_unsupported: true` omits each
  run outside the fragment instead, and still refuses when an emitted
  run or an emitted session calls an omitted one. `prefix:` prepends
  that text to every symbol this file defines.
  """

  alias Muro.{Emit, IR}
  alias Muro.Emit.{AsmBcat, AsmNat, AsmProto, AsmScope, AsmSel, AsmSession}
  alias Muro.IR.Rep
  alias Muro.IR.Session, as: IRSession

  @runtime ~w(
    muro_zero_obj muro_suc muro_reset muro_from_u64 muro_to_u64 muro_trap
    arena arena_at arena_lim arena_end main Reset_Handler
  ) ++ AsmProto.helpers()

  @reserved MapSet.new(
              @runtime ++
                ~w(
                  r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15
                  sp lr pc ip sl fp sb
                  s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15
                  s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29 s30 s31
                  d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
                  fpscr apsr_nzcv
                  text data bss global type word align syntax cpu fpu eabi_attribute thumb
                  section ltorg thumb_func
                )
            )

  # `sub sp, #imm` encodes an imm7, in units of 4, so at most 508.
  # `ldr`/`str [sp, #imm]` reach further. The frame check uses the sub.
  @max_sub 508

  @prefix_re ~r/^[A-Za-z_][A-Za-z0-9_]*$/

  @cpus %{
    "cortex-m0" => :cortex_m0,
    "cortex-m4" => :cortex_m4,
    "cortex-m4f" => :cortex_m4f,
    "cortex-m7" => :cortex_m7
  }

  @cpu_atoms [:cortex_m0, :cortex_m4, :cortex_m4f, :cortex_m7]

  @doc """
  Render `book` as one Cortex-M assembly file (Cortex-M0 by default).

  `cpu:` selects `:cortex_m0` (default), `:cortex_m4`, `:cortex_m4f`, or
  `:cortex_m7` (or the matching hyphenated string). `:cortex_m4f` and
  `:cortex_m7` target ARMv7E-M VFPv4-SP (`fpv4-sp-d16`, AAPCS-VFP
  hard-float ABI) and emit scalar `F32` runs; `:cortex_m0` and
  `:cortex_m4` cleanly refuse scalar `F32` without a soft-float library.
  `lowering: :alloc` keeps a live value in a register and spills what
  does not fit. `lowering: :slots` stores every live value in the frame.
  `skip_unsupported: true` omits a run outside the fragment. `prefix`
  is prepended to every symbol this file defines, a local `.Lname`
  becomes `.L<prefix>name`, and the weak COMDAT literals
  `muro_b_<digest>` and `muro_empty_bytes` keep their shared names. A
  symbol is renamed only where a symbol stands, never a mnemonic or
  another directive operand. The join is literal: pass `"ws_"` to get `ws_has`. Absent, the text is
  the same bytes as `render/2`.
  """
  def render(book, stem, opts \\ []) when is_list(book) and is_binary(stem) and is_list(opts) do
    render_kept(book, stem, opts)
  end

  defp render_kept(book, stem, opts) when is_list(book) and is_binary(stem) and is_list(opts) do
    prefix = Keyword.get(opts, :prefix)
    cpu_opt = Keyword.get(opts, :cpu)

    with :ok <- prefix_error(prefix),
         :ok <- cpu_error(cpu_opt) do
      cpu = parse_cpu(cpu_opt)
      mode = Keyword.get(opts, :lowering, :alloc)
      explain? = Keyword.get(opts, :explain, false) == true

      if Keyword.get(opts, :skip_unsupported, false) do
        render_skip(book, stem, mode, prefix, cpu)
      else
        case render_strict(book, stem, mode, explain?, cpu) do
          {:ok, source} -> {:ok, apply_prefix(source, prefix)}
          other -> other
        end
      end
    end
  end

  @doc false
  def cpu_error(nil), do: :ok
  def cpu_error(cpu) when cpu in @cpu_atoms, do: :ok
  def cpu_error(cpu) when is_binary(cpu) and is_map_key(@cpus, cpu), do: :ok
  def cpu_error(cpu), do: {:error, cpu_message(cpu)}

  @doc false
  def cpu_message(cpu) do
    "asm: cpu must be one of cortex-m0, cortex-m4, cortex-m4f, cortex-m7, got #{inspect(cpu)}"
  end

  @doc false
  def parse_cpu(nil), do: :cortex_m0
  def parse_cpu(cpu) when cpu in @cpu_atoms, do: cpu
  def parse_cpu(cpu) when is_binary(cpu), do: Map.fetch!(@cpus, cpu)

  @doc false
  def fpu?(cpu), do: cpu in [:cortex_m4f, :cortex_m7]

  @doc false
  def buffer_notes(source) when is_binary(source), do: AsmBcat.buffer_notes(source)

  @doc false
  # `nil` is the absent prefix. Anything else must be an identifier.
  def prefix_error(nil), do: :ok

  def prefix_error(prefix) when is_binary(prefix) do
    if Regex.match?(@prefix_re, prefix) do
      :ok
    else
      {:error, prefix_message(prefix)}
    end
  end

  def prefix_error(prefix), do: {:error, prefix_message(prefix)}

  @doc false
  def prefix_message(prefix) do
    "asm: prefix must match ^[A-Za-z_][A-Za-z0-9_]*$, got #{inspect(prefix)}"
  end

  # The path a book takes when every run is required. A prefix is applied
  # by the caller. Do not print, and do not drop a run, on this path.
  defp render_strict(book, stem, mode, explain?, cpu) do
    case Emit.refuse_may_fail(book) do
      {:error, _} = err ->
        err

      :ok ->
        case IR.elaborate(book, refuse_f32: false) do
          {:ok, funs} ->
            book = Muro.Emit.QuotientRaw.prune(book, funs: funs)
            # A generated fold is `stepN` in the run image. A source run
            # may have that name. Rename the fold before either image
            # builds its label map, and retarget only the fold reference.
            funs = disambiguate_steps(funs)
            # A book of sessions and no run is the zero-heap image, not
            # the Nat arena.
            sessions_only? = funs == [] and Enum.any?(book, &(Map.get(&1, :kind) == :session))

            cond do
              # Name `Buf` before a string refusal or another scope
              # failure. `--asm-skip-unsupported` does not take this path.
              buf_fun = Enum.find(funs, &buf_image?(&1, book)) ->
                {:error, AsmScope.line(buf_fun.name, "Buf")}

              string_image?(funs) ->
                {:error, string_refusal(funs)}

              scope_ok?(funs) and not sessions_only? ->
                compile(book, funs, stem, mode, cpu)
                |> finish_scope(book, funs, mode, false, explain?, cpu)

              true ->
                compile_proto(book, funs, stem, mode, cpu: cpu)
                |> finish_scope(book, funs, mode, true, explain?, cpu)
            end

          {:error, reason} ->
            {:error, reason}
        end
    end
  end

  defp finish_scope({:ok, source}, _book, _funs, _mode, _proto?, _explain?, _cpu),
    do: {:ok, source}

  defp finish_scope({:error, msg}, book, funs, mode, proto?, explain?, cpu) do
    if scope_error?(msg) do
      case scope_lines(book, funs, mode, proto?, explain?, cpu) do
        nil -> {:error, msg}
        lines -> {:error, lines}
      end
    else
      {:error, msg}
    end
  end

  defp scope_error?(msg) when is_binary(msg), do: String.starts_with?(msg, "asm:scope")
  defp scope_error?(_), do: false

  # Failure path only. Success stays the one compile above. Offenders are
  # runs whose own signature or body is outside the image, in book order.
  # A caller of a run with no signature is a reference, not an offender.
  defp scope_lines(book, funs, mode, proto?, explain?, cpu) do
    msgs =
      if proto? do
        ctx = proto_ctx(book, funs, probe_names(funs, []), :auto, cpu)

        for fun <- funs,
            {:error, msg} <- [proto_status(fun, mode, ctx)],
            do: msg
      else
        names = names_of(book, funs)

        for fun <- funs,
            {:error, msg} <- [nat_status(fun, mode, names)],
            do: msg
      end

    case msgs do
      [] -> nil
      [first | _] when not explain? -> first
      many -> Enum.join(many, "\n")
    end
  end

  defp compile(book, funs, stem, :slots, cpu) do
    names = names_of(book, funs)

    with {:ok, texts} <- emit_funs(funs, names) do
      finish(book, funs, names, stem, false, [header(stem, cpu), runtime() | texts])
    end
  end

  defp compile(book, funs, stem, :alloc, cpu) do
    names = names_of(book, funs)

    with {:ok, texts} <- AsmNat.compile(funs, names) do
      finish(book, funs, names, stem, false, [header(stem, cpu), runtime() | texts])
    end
  end

  # A run outside the Nat fragment is the protocol image (zero-heap when
  # no boxed/pair/opaque values are used, or arena-backed otherwise) or
  # asm:scope.
  defp compile_proto(book, funs, stem, mode, opts)

  defp compile_proto(book, funs, stem, :slots, opts) do
    names = names_of(book, funs)
    cpu = Keyword.get(opts, :cpu, :cortex_m0)

    with {:ok, texts} <- AsmProto.compile(book, funs, names, opts) do
      finish(book, funs, names, stem, true, [header(stem, cpu) | texts])
    end
  end

  defp compile_proto(book, funs, stem, :alloc, opts) do
    names = names_of(book, funs)
    cpu = Keyword.get(opts, :cpu, :cortex_m0)

    with {:ok, texts} <- AsmSel.compile(book, funs, names, opts) do
      finish(book, funs, names, stem, true, [header(stem, cpu) | texts])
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

  `opts` are the same as `render/3`. A prefix is applied to `base`.
  `skip_unsupported: true` plans the sessions of the runs that file
  would emit, and returns that render's error when the book is refused.
  """
  def session_layout(book, stem, opts \\ [])
      when is_list(book) and is_binary(stem) and is_list(opts) do
    prefix = Keyword.get(opts, :prefix)
    cpu_opt = Keyword.get(opts, :cpu)

    with :ok <- prefix_error(prefix),
         :ok <- cpu_error(cpu_opt) do
      cpu = parse_cpu(cpu_opt)

      if Keyword.get(opts, :skip_unsupported, false) do
        session_layout_skip(book, stem, Keyword.get(opts, :lowering, :alloc), prefix, cpu)
      else
        with {:ok, {kept, omitted}} <- session_layout_strict(book, stem) do
          {:ok, {prefix_layouts(kept, prefix), omitted}}
        end
      end
    end
  end

  defp session_layout_strict(book, stem) do
    with {:ok, funs} <- IR.elaborate(book, refuse_f32: false) do
      book = Muro.Emit.QuotientRaw.prune(book, funs: funs)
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

    case emit_tm(fun.body, st) do
      {:ok, body, st} ->
        sub = stack_sub(st.n)

        if sub > @max_sub do
          {:error, AsmScope.line(fun.name, "frame is #{sub} bytes, past #{@max_sub}")}
        else
          name = Map.fetch!(names, fun.name)

          stores =
            Enum.map(env, fn {_pname, i} -> "  str r#{i}, [sp, ##{i * 4}]" end)

          {:ok, fun_text(fun.export, name, sub, stores, body), st.l}
        end

      {:error, detail} ->
        {:error, AsmScope.line(fun.name, detail)}
    end
  end

  defp emit_tm({:var, name}, st) do
    case lookup(st.env, name) do
      nil -> {:error, "unbound variable #{name}"}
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
          {:error, "call of #{name} is outside the fragment"}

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

  defp emit_tm(other, _st), do: {:error, AsmScope.term(other)}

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
      ".align 1"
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
  defp string_image?(funs), do: Enum.any?(funs, &string_fun?/1)

  defp string_refusal(funs) do
    case Enum.find(funs, &string_fun?/1) do
      %{name: name} -> "c:string: run #{name}"
      _ -> "c:string"
    end
  end

  defp string_fun?(fun) do
    string_lay?(fun.ret) or Enum.any?(fun.params, fn p -> string_lay?(Muro.IR.param_lay(p)) end) or
      string_tm?(fun.body)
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

  defp buf_image?(fun, book) do
    ctx = %{book: book}

    Muro.IR.Check.contains_buf_lay?(fun.ret, ctx) or
      Enum.any?(fun.params, fn p ->
        Muro.IR.Check.contains_buf_lay?(Muro.IR.param_lay(p), ctx)
      end) or
      buf_tm?(fun.body)
  end

  defp buf_tm?({:with_buf, _, _, _, _, _, _}), do: true
  defp buf_tm?({:buf_len, _}), do: true
  defp buf_tm?({:buf_get, _, _}), do: true
  defp buf_tm?({:buf_set, _, _, _}), do: true
  defp buf_tm?({:buf_swap, _, _, _}), do: true
  defp buf_tm?(tm) when is_tuple(tm), do: Enum.any?(Tuple.to_list(tm), &buf_tm?/1)
  defp buf_tm?(tm) when is_list(tm), do: Enum.any?(tm, &buf_tm?/1)
  defp buf_tm?(_), do: false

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
  # `reserved` is the name of a run that did not elaborate and is skipped.
  # No emitted label is that name, and no generated step takes it.
  defp disambiguate_steps(funs, reserved \\ []) do
    user =
      MapSet.new(for fun <- funs, not generated_step?(fun), do: fun.name)
      |> MapSet.union(MapSet.new(reserved))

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

  defp header(stem, :cortex_m0) do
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

  defp header(stem, :cortex_m4) do
    """
    @ generated by muro - do not edit
    @ #{stem}.s
    .syntax unified
    .arch armv7e-m
    .cpu cortex-m4
    .thumb
    """
    |> String.trim()
  end

  defp header(stem, :cortex_m4f) do
    """
    @ generated by muro - do not edit
    @ #{stem}.s
    .syntax unified
    .arch armv7e-m
    .cpu cortex-m4
    .fpu fpv4-sp-d16
    .eabi_attribute 28, 1
    .thumb
    """
    |> String.trim()
  end

  defp header(stem, :cortex_m7) do
    """
    @ generated by muro - do not edit
    @ #{stem}.s
    .syntax unified
    .arch armv7e-m
    .cpu cortex-m7
    .fpu fpv4-sp-d16
    .eabi_attribute 28, 1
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
    .align 1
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

    .align 1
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

    .align 1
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

    .align 1
    .global muro_reset
    .type muro_reset, %function
    .thumb_func
    muro_reset:
      ldr r0, =arena
      ldr r1, =arena_at
      str r0, [r1]
      bx lr
      .ltorg

    .align 1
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

  # -- partial books ------------------------------------------------------

  # One run outside the fragment is omitted. The image (Nat arena or
  # protocol) is chosen from the runs that stay, so a Nat run beside a
  # word or a slice stays on the protocol image, and a string does not
  # refuse a Nat book. A run that would call an omitted run refuses
  # the book. Nothing is printed until the file is produced.
  defp render_skip(book, stem, mode, prefix, cpu) do
    case decide(book, stem, mode, cpu) do
      {:error, _} = err ->
        err

      :strict ->
        case render_strict(book, stem, mode, false, cpu) do
          {:ok, source} -> {:ok, apply_prefix(source, prefix)}
          other -> other
        end

      {:ok, %{book: book, kept: kept, skips: skips, proto?: proto?, heap?: heap?}} ->
        case compile_kept(book, kept, stem, mode, proto?, heap?, cpu) do
          {:ok, source} ->
            source = source |> apply_prefix(prefix) |> insert_skips(skips)
            report_skips(skips)
            {:ok, source}

          {:error, _} = err ->
            err
        end
    end
  end

  defp session_layout_skip(book, stem, mode, prefix, cpu) do
    case decide(book, stem, mode, cpu) do
      {:error, _} = err ->
        err

      :strict ->
        with {:ok, {kept, omitted}} <- session_layout_strict(book, stem) do
          {:ok, {prefix_layouts(kept, prefix), omitted}}
        end

      {:ok, %{book: book, kept: kept, proto?: proto?}} ->
        names = names_of(book, kept)
        used = MapSet.new(@runtime ++ Map.values(names))
        {plans, omitted} = AsmSession.layout(book, stem <> ".muro", kept, names, used, proto?)
        {:ok, {prefix_layouts(plans, prefix), omitted}}
    end
  end

  # `:strict` when there is nothing to omit and nothing was omitted, so
  # the ordinary renderer keeps a sessions-only book byte for byte.
  # `{:ok, plan}` is the runs that stay. `skips` is `{name, reason}` in
  # book order, then a generated step that is not a source run.
  defp decide(book, stem, mode, cpu) do
    case Emit.refuse_may_fail(book) do
      {:error, _} = err ->
        err

      :ok ->
        {:ok, funs, elab_skipped} =
          IR.elaborate_partial(book, refuse_f32: false)

        book = Muro.Emit.QuotientRaw.prune(book, funs: funs)
        funs = disambiguate_steps(funs, Enum.map(elab_skipped, &elem(&1, 0)))
        skipped = Map.new(elab_skipped)
        names = probe_names(funs, elab_skipped)
        ctx_zero = proto_ctx(book, funs, names, false, cpu)
        ctx_heap = proto_ctx(book, funs, names, true, cpu)

        {kept, more, proto?, heap?} =
          funs
          |> Enum.map(&{&1, fun_class(&1, book, mode, names, ctx_zero, ctx_heap)})
          |> choose_image()

        skipped =
          Enum.reduce(more, skipped, fn {name, reason}, acc ->
            Map.put_new(acc, name, reason)
          end)

        cond do
          kept == [] and skipped == %{} ->
            :strict

          kept == [] ->
            {:error, "asm: nothing to emit"}

          true ->
            case closure_error(kept, skipped) || session_closure(book, stem, skipped) do
              {:error, _} = err ->
                err

              nil ->
                pruned = Muro.Emit.QuotientRaw.prune(book, funs: kept)

                {:ok,
                 %{
                   book: pruned,
                   kept: kept,
                   skips: ordered_skips(pruned, funs, skipped),
                   proto?: proto?,
                   heap?: heap?
                 }}
            end
        end
    end
  end

  # The image follows the source runs. A generated step of a skipped run
  # does not vote, and it is emitted only when a run that stays calls it.
  # An unreachable step is dropped. It is not a skipped run: its parent
  # is the run the comment names. A reached step that does not fit this
  # image is skipped, and the caller is refused.
  defp choose_image(tagged) do
    heap? =
      Enum.any?(tagged, fn {fun, class} ->
        not generated_step?(fun) and match?({:proto_heap, _}, class)
      end)

    proto? =
      heap? or
        Enum.any?(tagged, fn {fun, class} ->
          not generated_step?(fun) and match?({:proto, _, _}, class)
        end)

    img = {proto?, heap?}

    {source_kept, source_skip} =
      Enum.reduce(tagged, {[], []}, fn {fun, class}, {kept, skips} ->
        cond do
          generated_step?(fun) ->
            {kept, skips}

          image_fit?(img, class) ->
            {kept ++ [fun], skips}

          true ->
            {kept, skips ++ [{fun.name, class_reason(img, class)}]}
        end
      end)

    generated = for {fun, class} <- tagged, generated_step?(fun), do: {fun, class}
    {gen_kept, gen_skip} = reachable_generated(source_kept, generated, img)
    keep? = MapSet.new(source_kept ++ gen_kept, & &1.name)
    kept = for {fun, _} <- tagged, MapSet.member?(keep?, fun.name), do: fun
    {kept, source_skip ++ gen_skip, proto?, heap?}
  end

  defp image_fit?({true, true}, {:proto_heap, _}), do: true
  defp image_fit?({true, true}, {:proto, _, heap}), do: proto_keep?(heap)
  defp image_fit?({true, true}, {:both, _}), do: true
  defp image_fit?({true, false}, {:proto, _, _}), do: true
  defp image_fit?({true, false}, {:both, _}), do: true
  defp image_fit?({false, _}, :nat), do: true
  defp image_fit?({false, _}, {:nat, reason}) when is_binary(reason), do: true
  defp image_fit?({false, _}, {:both, _}), do: true
  defp image_fit?(_, _), do: false

  # A zero-heap run that the heap image refuses keeps that refusal. The
  # boolean used to drop the sentence, so the skip comment named only
  # the generic fragment.
  defp class_reason({true, true}, {:proto, _, heap}), do: error_reason(heap)
  defp class_reason(_img, {:skip, reason}) when is_binary(reason), do: reason
  defp class_reason(_img, {:nat, reason}) when is_binary(reason), do: reason
  defp class_reason(_img, _), do: "asm:scope: outside the Cortex-M0 fragment"

  # `kept` is the generated steps a surviving run reaches, in discovery
  # order. `skipped` is a reached step that does not fit the image.
  defp reachable_generated(roots, generated, img) do
    by_name = Map.new(generated, fn {fun, class} -> {fun.name, {fun, class}} end)
    seen = MapSet.new(roots, & &1.name)
    walk_generated(roots, by_name, img, seen, [], [])
  end

  defp walk_generated([], _by_name, _img, _seen, kept, skipped) do
    {Enum.reverse(kept), Enum.reverse(skipped)}
  end

  defp walk_generated([fun | rest], by_name, img, seen, kept, skipped) do
    {rest, seen, kept, skipped} =
      Enum.reduce(term_refs(fun.body), {rest, seen, kept, skipped}, fn name, acc ->
        {rest, seen, kept, skipped} = acc

        cond do
          MapSet.member?(seen, name) ->
            acc

          not Map.has_key?(by_name, name) ->
            acc

          true ->
            {gfun, class} = Map.fetch!(by_name, name)
            seen = MapSet.put(seen, name)

            if image_fit?(img, class) do
              {rest ++ [gfun], seen, [gfun | kept], skipped}
            else
              {rest, seen, kept, skipped ++ [{name, class_reason(img, class)}]}
            end
        end
      end)

    walk_generated(rest, by_name, img, seen, kept, skipped)
  end

  defp fun_class(fun, book, mode, names, ctx_zero, ctx_heap) do
    cond do
      buf_image?(fun, book) ->
        {:skip, AsmScope.line(fun.name, "Buf")}

      string_image?([fun]) ->
        {:skip, string_refusal([fun])}

      true ->
        zero = proto_status(fun, mode, ctx_zero)
        heap = proto_status(fun, mode, ctx_heap)

        nat =
          if scope_ok?([fun]),
            do: nat_status(fun, mode, names),
            else: {:error, AsmScope.line(fun.name, "outside the Nat fragment")}

        cond do
          # A Nat run the protocol image can also lower stays `:both`.
          # A book of only those runs keeps the arena. One protocol run
          # keeps the Nat runs on the protocol image.
          proto_keep?(zero) and nat == :ok ->
            {:both, zero}

          proto_keep?(zero) ->
            {:proto, zero, heap}

          proto_keep?(heap) ->
            {:proto_heap, heap}

          nat == :ok ->
            {:nat, error_reason(zero)}

          scope_ok?([fun]) ->
            {:skip, error_reason(nat)}

          true ->
            proto_err = if AsmProto.needs_heap?([fun], ctx_zero.reps), do: heap, else: zero
            {:skip, error_reason(proto_err)}
        end
    end
  end

  defp proto_keep?(:ok), do: true
  defp proto_keep?({:ref, name}) when is_binary(name), do: true
  defp proto_keep?(_), do: false

  defp error_reason({:error, reason}) when is_binary(reason), do: reason
  defp error_reason(_), do: "asm:scope: outside the Cortex-M0 fragment"

  defp proto_status(fun, :slots, ctx), do: AsmProto.fun_status(fun, ctx)
  defp proto_status(fun, :alloc, ctx), do: AsmSel.fun_status(fun, ctx)

  defp nat_status(fun, :slots, names) do
    case emit_funs([fun], names) do
      {:ok, _} -> :ok
      {:error, reason} -> {:error, reason}
    end
  end

  defp nat_status(fun, :alloc, names) do
    case AsmNat.compile([fun], names) do
      {:ok, _} -> :ok
      {:error, reason} -> {:error, reason}
    end
  end

  # Every elaborated run, plus a run whose elaboration failed, so a
  # missing callee is a call to probe and not an intrinsic `asm:scope`.
  defp probe_names(funs, extra) do
    names = Map.new(funs, fn fun -> {fun.name, "probe_" <> asm_base(fun.name)} end)

    Enum.reduce(extra, names, fn {name, _reason}, acc ->
      Map.put_new(acc, name, "probe_" <> asm_base(name))
    end)
  end

  defp proto_ctx(book, funs, names, heap?, cpu) do
    base = %{
      reps: Rep.of_book(book),
      names: names,
      sigs: %{},
      faults: %{},
      book: book,
      cpu: cpu,
      fpu?: fpu?(cpu)
    }

    base = if is_boolean(heap?), do: Map.put(base, :heap?, heap?), else: base
    {ctx, _first} = AsmProto.bind_sigs(funs, base)
    ctx
  end

  defp compile_kept(book, funs, stem, mode, true, heap?, cpu),
    do: compile_proto(book, funs, stem, mode, heap?: heap?, cpu: cpu)

  defp compile_kept(book, funs, stem, mode, false, _heap?, cpu),
    do: compile(book, funs, stem, mode, cpu)

  defp closure_error(kept, skipped) do
    Enum.find_value(kept, fn fun ->
      Enum.find_value(term_refs(fun.body), fn name ->
        case Map.fetch(skipped, name) do
          {:ok, reason} -> {:error, "asm: #{fun.name} uses #{name}, skipped: #{reason}"}
          :error -> nil
        end
      end)
    end)
  end

  defp term_refs(tm), do: term_refs(tm, []) |> Enum.reverse()

  defp term_refs({:call, name, args}, acc) when is_binary(name) do
    Enum.reduce(args, [name | acc], &term_refs/2)
  end

  defp term_refs({:bfold, step, caps, z, s}, acc) when is_binary(step) do
    acc = [step | acc]
    acc = term_refs(caps, acc)
    acc = term_refs(z, acc)
    term_refs(s, acc)
  end

  defp term_refs({:stream, seed, caps, step}, acc) when is_binary(step) do
    acc = term_refs(seed, acc)
    acc = term_refs(caps, acc)
    [step | acc]
  end

  defp term_refs(tm, acc) when is_tuple(tm), do: Enum.reduce(Tuple.to_list(tm), acc, &term_refs/2)
  defp term_refs(tm, acc) when is_list(tm), do: Enum.reduce(tm, acc, &term_refs/2)

  defp term_refs(tm, acc) when is_map(tm) and not is_struct(tm) do
    Enum.reduce(tm, acc, fn {k, v}, acc ->
      acc = term_refs(k, acc)
      term_refs(v, acc)
    end)
  end

  defp term_refs(_tm, acc), do: acc

  # A session the machine can build, and that names a skipped run, is a
  # caller. A machine that does not build is omitted, as it is today.
  # A session with parameters is omitted before the machine is built.
  defp session_closure(book, stem, skipped) do
    case IRSession.lower(book, stem <> ".muro") do
      {:error, _} ->
        nil

      {:ok, ir} ->
        Enum.find_value(ir.sessions, fn sess ->
          if sess.params != [] do
            nil
          else
            session_hit(sess, ir, skipped)
          end
        end)
    end
  end

  defp session_hit(sess, ir, skipped) do
    case IRSession.machine(sess,
           prefix: "asm",
           scrut: :run,
           templates: IRSession.protocols(ir),
           duals: ir.duals
         ) do
      {:error, _} ->
        nil

      {:ok, machine} ->
        machine.states
        |> Enum.flat_map(&state_runs/1)
        |> Enum.find_value(fn name ->
          case Map.fetch(skipped, name) do
            {:ok, reason} -> {:error, "asm: #{sess.name} uses #{name}, skipped: #{reason}"}
            :error -> nil
          end
        end)
    end
  end

  defp state_runs(st), do: Enum.flat_map([st.dest, st.left, st.right], &dest_runs/1)

  defp dest_runs(nil), do: []

  defp dest_runs({:case, {:run, name, _}, arms, _}) when is_binary(name) do
    [name | Enum.flat_map(arms, fn {_tag, dest} -> dest_runs(dest) end)]
  end

  defp dest_runs({:case, _scrut, arms, _}) do
    Enum.flat_map(arms, fn {_tag, dest} -> dest_runs(dest) end)
  end

  defp dest_runs(_), do: []

  defp ordered_skips(book, funs, skipped) do
    source =
      for %{name: name} <- Emit.run_defs(book),
          {:ok, reason} <- [Map.fetch(skipped, name)],
          do: {name, reason}

    taken = MapSet.new(source, &elem(&1, 0))

    generated =
      for %{name: name, generated: true} <- funs,
          name not in taken,
          {:ok, reason} <- [Map.fetch(skipped, name)],
          do: {name, reason}

    source ++ generated
  end

  defp insert_skips(source, []), do: source

  defp insert_skips(source, skips) do
    block =
      Enum.map_join(skips, "\n", fn {name, reason} ->
        "@ skipped: #{name}: #{one_line(reason)}"
      end)

    String.replace(source, ".thumb\n", ".thumb\n" <> block <> "\n", global: false)
  end

  defp one_line(text) do
    text |> to_string() |> String.replace(~r/\s+/, " ") |> String.trim()
  end

  defp report_skips(skips) do
    Enum.each(skips, fn {name, reason} ->
      IO.puts(:stderr, "asm: skipped #{name}: #{one_line(reason)}")
    end)
  end

  defp prefix_layouts(rows, nil), do: rows

  defp prefix_layouts(rows, prefix) do
    Enum.map(rows, fn row -> %{row | base: prefix <> row.base} end)
  end

  # `nil` returns the same binary. A set prefix renames the symbols this
  # file defines, and only in the places a symbol can stand:
  #
  #   * a label at the start of a line;
  #   * the operands of `.global`, `.globl`, `.weak`, and `.local`;
  #   * the first operand of `.type` and of `.size`, and the symbol terms
  #     in the second operand of `.size` (`.-name`);
  #   * the symbol terms of `.word` and `.long`;
  #   * the section name `.<kind>.<symbol>` and the comdat group of
  #     `.section`;
  #   * the target of a branch (`b`, `bl`, `b<cond>`, `cbz`, `cbnz`);
  #   * the symbol terms after `=` in an operand, and the label operand of
  #     `ldr rN, name` and `adr rN, name`.
  #
  # Every other word is left as written: a mnemonic, a register, a
  # directive and its operands (`.syntax unified`, `.cpu cortex-m0`,
  # `%progbits`, `%function`, `comdat`), and a quoted string. So a run
  # named after an assembler keyword keeps the directives intact.
  #
  # A local `.Lname` becomes `.L<prefix>name`, so it stays out of the
  # symbol table. A symbol the file declares `.weak` is a shared
  # COMDAT literal, `muro_b_<64 hex digits>` or `muro_empty_bytes`, and
  # keeps its name so books that carry the same bytes share one copy.
  # The file defines every symbol it mentions. `Reset_Handler` and the
  # vector table are the host's, and this file does not name them.
  @doc false
  def prefix_source(source, prefix), do: apply_prefix(source, prefix)

  defp apply_prefix(source, nil), do: source

  defp apply_prefix(source, prefix) do
    lines = String.split(source, "\n")
    shared = shared_symbols(lines)

    renames =
      lines
      |> defined_labels()
      |> Enum.reject(&MapSet.member?(shared, &1))
      |> Map.new(&{&1, prefixed_label(&1, prefix)})

    Enum.map_join(lines, "\n", &prefix_line(&1, renames))
  end

  # The symbols the file declares `.weak`.
  defp shared_symbols(lines) do
    lines
    |> Enum.flat_map(fn line ->
      case Regex.run(~r/^\s*\.weak\s+(.*)$/, line) do
        [_, rest] -> split_operands(rest)
        _ -> []
      end
    end)
    |> MapSet.new()
  end

  defp prefixed_label(".L" <> rest, prefix), do: ".L" <> prefix <> rest
  defp prefixed_label(name, prefix), do: prefix <> name

  @branch ~r/^(b|bl|b(eq|ne|cs|hs|cc|lo|mi|pl|vs|vc|hi|ls|ge|lt|gt|le)|cbz|cbnz)(\.[nw])?$/

  defp prefix_line(line, renames) do
    {code, comment} = split_comment(line)
    lead = leading_space(code)
    body = String.trim(code)

    trail =
      binary_part(
        code,
        byte_size(lead) + byte_size(body),
        byte_size(code) - byte_size(lead) - byte_size(body)
      )

    renamed =
      case Regex.run(~r/^([A-Za-z_.$][A-Za-z0-9_.$]*):(.*)$/s, body) do
        [_, label, rest] ->
          rename_name(label, renames) <> ":" <> prefix_stmt(String.trim(rest), renames)

        _ ->
          prefix_stmt(body, renames)
      end

    lead <> renamed <> trail <> comment
  end

  # `@` starts a comment, outside a quoted string.
  defp split_comment(line) do
    case Regex.run(~r/^((?:[^@"]|"(?:[^"\\]|\\.)*")*)(@.*)?$/s, line) do
      [_, code] -> {code, ""}
      [_, code, comment] -> {code, comment}
      _ -> {line, ""}
    end
  end

  defp leading_space(text) do
    [lead] = Regex.run(~r/^\s*/, text)
    lead
  end

  defp prefix_stmt("", _renames), do: ""

  defp prefix_stmt(stmt, renames) do
    case Regex.run(~r/^(\S+)(\s*)(.*)$/s, stmt) do
      [_, head, sep, args] -> head <> sep <> prefix_args(String.downcase(head), args, renames)
      _ -> stmt
    end
  end

  # The operand text of one statement, with its own spacing and commas.
  defp prefix_args(low, args, renames) when low in ~w(.global .globl .weak .local) do
    map_operands(args, fn op, _ -> rename_name(op, renames) end)
  end

  defp prefix_args(".type", args, renames) do
    map_operands(args, fn op, i -> if i == 0, do: rename_name(op, renames), else: op end)
  end

  defp prefix_args(".size", args, renames) do
    map_operands(args, fn
      op, 0 -> rename_name(op, renames)
      op, _ -> rename_expr(op, renames)
    end)
  end

  defp prefix_args(low, args, renames) when low in ~w(.word .long .4byte .int) do
    map_operands(args, fn op, _ -> rename_expr(op, renames) end)
  end

  # Operand 0 is the section name, `.<kind>.<symbol>`. With a flags,
  # type, group, and `comdat` tail, operand 3 is the group symbol.
  defp prefix_args(".section", args, renames) do
    group? = length(split_operands(args)) >= 5

    map_operands(args, fn
      op, 0 -> rename_section(op, renames)
      op, 3 when group? -> rename_name(op, renames)
      op, _ -> op
    end)
  end

  defp prefix_args(low, args, renames) do
    cond do
      Regex.match?(@branch, low) ->
        last = length(split_operands(args)) - 1
        map_operands(args, fn op, i -> if i == last, do: rename_expr(op, renames), else: op end)

      String.starts_with?(low, ".") ->
        args

      true ->
        map_operands(args, fn op, i -> instruction_operand(low, op, i, renames) end)
    end
  end

  # `ldr rN, name` and `adr rN, name` name a label. Any operand that
  # starts with `=` is a literal-pool expression. A register, a `#`
  # immediate, a `[...]` address, and a `{...}` list are never symbols.
  defp instruction_operand(low, op, i, renames) do
    cond do
      String.starts_with?(op, "=") -> "=" <> rename_expr(String.slice(op, 1..-1//1), renames)
      i == 1 and low in ~w(ldr adr) and bare_symbol?(op) -> rename_expr(op, renames)
      true -> op
    end
  end

  defp bare_symbol?(op), do: Regex.match?(~r/^[A-Za-z_.$][A-Za-z0-9_.$+\-\s]*$/, op)

  # Rebuild `args` with `fun.(operand, index)` applied to each top-level
  # operand. The commas and the space around each operand are kept.
  defp map_operands(args, fun) do
    args
    |> do_split([], "", 0, false)
    |> Enum.with_index()
    |> Enum.map_join(",", fn {raw, i} ->
      core = String.trim(raw)

      if core == "" do
        raw
      else
        [lead] = Regex.run(~r/^\s*/, raw)
        [trail] = Regex.run(~r/\s*$/, raw)
        lead <> fun.(core, i) <> trail
      end
    end)
  end

  # Operands split at top-level commas, outside quotes, brackets and braces.
  defp split_operands(args) do
    args
    |> String.trim()
    |> do_split([], "", 0, false)
    |> Enum.map(&String.trim/1)
    |> Enum.reject(&(&1 == ""))
  end

  defp do_split("", acc, cur, _depth, _q), do: Enum.reverse([cur | acc])

  defp do_split("\\" <> <<c::utf8, rest::binary>>, acc, cur, d, true),
    do: do_split(rest, acc, cur <> "\\" <> <<c::utf8>>, d, true)

  defp do_split("\"" <> rest, acc, cur, d, q), do: do_split(rest, acc, cur <> "\"", d, not q)

  defp do_split(<<c::utf8, rest::binary>>, acc, cur, d, true),
    do: do_split(rest, acc, cur <> <<c::utf8>>, d, true)

  defp do_split("," <> rest, acc, cur, 0, false), do: do_split(rest, [cur | acc], "", 0, false)

  defp do_split(<<c::utf8, rest::binary>>, acc, cur, d, false) when c in [?[, ?{, ?(],
    do: do_split(rest, acc, cur <> <<c::utf8>>, d + 1, false)

  defp do_split(<<c::utf8, rest::binary>>, acc, cur, d, false) when c in [?], ?}, ?)],
    do: do_split(rest, acc, cur <> <<c::utf8>>, max(d - 1, 0), false)

  defp do_split(<<c::utf8, rest::binary>>, acc, cur, d, false),
    do: do_split(rest, acc, cur <> <<c::utf8>>, d, false)

  defp rename_name(name, renames), do: Map.get(renames, name, name)

  @expr_token ~r/"(?:[^"\\]|\\.)*"|(?<![A-Za-z0-9_.$%])[A-Za-z_.$][A-Za-z0-9_.$]*/

  # Symbol terms inside an expression such as `name`, `.-name`, or
  # `name+4`. A quoted string and a `%word` are skipped.
  # A quoted span, `"..."`, is left as written.
  defp rename_expr(expr, renames) do
    Regex.replace(@expr_token, expr, fn
      "\"" <> _ = quoted -> quoted
      tok -> rename_name(tok, renames)
    end)
  end

  # `.rodata.<symbol>` and `.text.<symbol>`: the symbol follows the second
  # dot. A name that is not of that form is kept.
  defp rename_section(name, renames) do
    case Regex.run(~r/^(\.[A-Za-z_]+\.)(.+)$/, name) do
      [_, kind, sym] -> kind <> rename_name(sym, renames)
      _ -> name
    end
  end

  defp defined_labels(lines) do
    lines
    |> Enum.flat_map(fn line ->
      case Regex.run(~r/^([A-Za-z_.$][A-Za-z0-9_.$]*):/, String.trim(line)) do
        [_, name] -> [name]
        _ -> []
      end
    end)
    |> Enum.uniq()
  end
end
