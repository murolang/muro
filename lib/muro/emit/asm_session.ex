defmodule Muro.Emit.AsmSession do
  alias Muro.Emit.AsmAlloc

  @moduledoc """
  Session steppers for `Muro.Emit.Asm`: Cortex-M0 Thumb, zero-heap.

  The states are the checked machine of `Muro.IR.Session.machine/2`,
  the lowering the Rust stepper and the choreography monitors read. A
  session `s` is three labels:

    * `muro_sess_s_init(st)` writes the start into the host-owned state
      word and returns 0.
    * `muro_sess_s_step(st, dir, kind, word)` takes one event and returns
      a status. A refusal leaves the state word unchanged.
    * `muro_sess_s_expect(st)` is what the state takes next:
      `dir | kind << 8 | count << 16`, or 0 when the session is done.

  The state is one word: 0 when done, else the state id plus one.
  `dir`, `kind`, and the status are the numbers of the C stepper
  (`Muro.Emit.C.Session`): send 1, recv 2; Nat 1, Bit 2, Unit 3, Pick 4,
  Data 8; ok 0, unexpected 1, bad 2. A data word is the constructor's
  index in its own type, the tag a run of the image takes and returns,
  and `count` is the number of constructors. A Bit and a Pick word is 0
  (left) or 1 (right), and `count` is 2. A Nat and a Unit word is not
  read. Nothing here allocates, calls libc, or uses semihosting.

  A `case` follows the value just exchanged (the session checker
  requires it), so it compares the step's own word, or the result of a
  run of that word. The run must take that data type and return
  all-nullary data.

  A session outside this fragment is omitted, as the Rust stepper omits
  one: the file carries `@ session s is not emitted: reason`, and the
  runs and the other sessions are emitted. That covers a session with
  parameters, a jump that rebinds one, an evidence (bounded Nat) action,
  a payload that is not Nat, Bit, Unit, or all-nullary data, an
  unguarded recursion, and a run case the image cannot call.
  """

  import Bitwise

  alias Muro.IR.Rep
  alias Muro.IR.Session, as: IRSession

  @send 1
  @recv 2
  @k_nat 1
  @k_bit 2
  @k_unit 3
  @k_pick 4
  @k_data 8

  @doc "The event and status numbers, for a host and for tests."
  def abi do
    %{
      send: @send,
      recv: @recv,
      nat: @k_nat,
      bit: @k_bit,
      unit: @k_unit,
      pick: @k_pick,
      data: @k_data,
      ok: 0,
      unexpected: 1,
      bad: 2
    }
  end

  @doc """
  The text blocks of the sessions of `book` (`[]` when there is none).
  `funs` are the runs of the image, `names` their labels, `used` every
  label already taken, and `proto?` whether the runs are the protocol
  image (a run case needs it).
  """
  def compile(book, path, funs, names, used, proto?) do
    {plans, omitted} = plans(book, path, funs, names, used, proto?)

    comments =
      Enum.map(omitted, fn {name, why} ->
        "@ session #{one_line(name)} is not emitted: #{one_line(why)}"
      end)

    texts =
      plans
      |> Enum.with_index()
      |> Enum.flat_map(fn {plan, k} -> emit(plan, k) end)

    if comments == [], do: texts, else: [Enum.join(comments, "\n") | texts]
  end

  @doc """
  The sessions `compile/6` emits, `[%{name, base, machine}]`, and the
  ones it omits, `[{name, reason}]`.
  """
  def layout(book, path, funs, names, used, proto?) do
    {plans, omitted} = plans(book, path, funs, names, used, proto?)
    {Enum.map(plans, &Map.take(&1, [:name, :base, :machine])), omitted}
  end

  defp plans(book, path, funs, names, used, proto?) do
    declared =
      for %{kind: :session, name: name} <- book, is_binary(name), uniq: true, do: name

    cond do
      declared == [] ->
        {[], []}

      true ->
        case IRSession.lower(book, path) do
          {:ok, ir} ->
            ctx = %{
              reps: Rep.of_book(book),
              funs: Map.new(funs, &{&1.name, &1}),
              names: names,
              proto?: proto?
            }

            kept = MapSet.new(ir.sessions, & &1.name)
            pruned = for n <- declared, not MapSet.member?(kept, n), do: {n, "not lowered"}

            {plans, omitted, _used} =
              Enum.reduce(ir.sessions, {[], pruned, used}, fn sess, {ps, om, used} ->
                case plan(sess, ir, ctx) do
                  {:ok, plan} ->
                    {base, used} = claim("muro_sess_" <> base_of(sess.name), used)
                    {ps ++ [Map.put(plan, :base, base)], om, used}

                  {:omit, why} ->
                    {ps, om ++ [{sess.name, why}], used}
                end
              end)

            {plans, omitted}

          {:error, why} ->
            {[], Enum.map(declared, &{&1, why})}
        end
    end
  end

  # -- planning -----------------------------------------------------------

  defp plan(sess, ir, ctx) do
    if sess.params != [], do: throw({:omit, "it takes parameters"})

    m =
      case IRSession.machine(sess,
             prefix: "asm",
             scrut: :run,
             templates: IRSession.protocols(ir),
             duals: ir.duals
           ) do
        {:ok, m} -> m
        {:error, why} -> throw({:omit, why})
      end

    entry =
      case m.entry do
        {:at, id, jumps} -> jumps!(jumps) && id + 1
        {:done, jumps} -> jumps!(jumps) && 0
        _ -> throw({:omit, "it starts in an unguarded recursion"})
      end

    states = Enum.map(m.states, &state_plan(&1, ctx))
    plan = %{name: sess.name, machine: m, states: states, entry: entry, ctx: ctx}

    Enum.each(m.states, fn st ->
      Enum.each(dests(st), &check_dest(&1, st, plan))
    end)

    {:ok, plan}
  catch
    {:omit, why} -> {:omit, why}
  end

  defp dests(st), do: Enum.reject([st.dest, st.left, st.right], &is_nil/1)

  defp state_plan(st, ctx) do
    {kind, count} =
      case st.kind do
        k when k in [:send, :recv, :dsend, :drecv] -> payload(st.ty, ctx)
        k when k in [:isend, :irecv] -> {@k_bit, 2}
        k when k in [:choose, :branch] -> {@k_pick, 2}
        k -> throw({:omit, "#{k} is an evidence action"})
      end

    dir = if IRSession.dir(st.kind) == :send, do: @send, else: @recv
    %{id: st.id, kind: kind, count: count, dir: dir, st: st}
  end

  defp payload(:nat, _ctx), do: {@k_nat, 0}
  defp payload(:bit, _ctx), do: {@k_bit, 2}
  defp payload(:unit, _ctx), do: {@k_unit, 0}

  defp payload({:dat, name, []} = ty, ctx) when is_binary(name) do
    case Map.get(ctx.reps, name) do
      {:enum, [_ | _] = ctors} -> {@k_data, length(ctors)}
      _ -> bad_payload(ty)
    end
  end

  defp payload(ty, _ctx), do: bad_payload(ty)

  defp bad_payload(ty) do
    throw({:omit, "payload #{inspect(ty)} is not Nat, Bit, Unit, or all-nullary data"})
  end

  defp jumps!(jumps) do
    Enum.all?(jumps, fn
      {[], []} -> true
      _ -> throw({:omit, "a jump rebinds a parameter"})
    end)
  end

  defp check_dest({:at, _id, jumps}, _st, _plan), do: jumps!(jumps)
  defp check_dest({:done, jumps}, _st, _plan), do: jumps!(jumps)

  defp check_dest({:case, scrut, arms, jumps}, st, plan) do
    jumps!(jumps)
    _ = arm_tags(scrut, arms, st, plan)
    Enum.each(arms, fn {_tag, d} -> check_dest(d, st, plan) end)
  end

  defp check_dest(_, _st, _plan), do: throw({:omit, "an unguarded recursion"})

  defp scrut_name({:name, n}) when is_binary(n) or is_atom(n), do: to_string(n)
  defp scrut_name(n) when is_binary(n), do: n
  defp scrut_name({:run, _f, n}) when is_binary(n) or is_atom(n), do: to_string(n)
  defp scrut_name(_), do: nil

  # The type of the word this step was given, when the state binds it.
  defp own_type(%{binder: b, kind: k}, _ctx) when is_binary(b) and k in [:isend, :irecv],
    do: :bit

  defp own_type(%{binder: b, kind: k, ty: ty}, ctx) when is_binary(b) and k in [:dsend, :drecv] do
    case ty do
      :bit ->
        :bit

      {:dat, name, []} ->
        case Map.get(ctx.reps, name) do
          {:enum, _} -> {:data, name}
          _ -> nil
        end

      _ ->
        nil
    end
  end

  defp own_type(_st, _ctx), do: nil

  # Each arm's tag in the type the case compares. The checker puts a
  # case right after the value it reads; the guard keeps that so.
  defp arm_tags(scrut, arms, st, plan) do
    ty = own_type(st, plan.ctx)

    if is_nil(ty) or scrut_name(scrut) != st.binder do
      throw({:omit, "a case reads a value other than the one just exchanged"})
    end

    result =
      case scrut do
        {:run, f, _} -> run_result(to_string(f), ty, plan.ctx)
        _ -> ty
      end

    tags =
      Enum.map(arms, fn {tag, _d} ->
        case result do
          :bit ->
            bit_tag(tag)

          {:data, d} ->
            {:enum, ctors} = Map.fetch!(plan.ctx.reps, d)
            Enum.find_index(ctors, &(&1 == tag)) || throw({:omit, "unknown arm #{tag}"})
        end
      end)

    tags
  end

  @doc false
  # A Bit arm is b0 or b1; any other tag omits the session.
  def bit_tag("b0"), do: 0
  def bit_tag("b1"), do: 1
  def bit_tag(tag), do: throw({:omit, "unknown arm #{tag}"})

  # A run case calls a protocol-image run of one data word that returns
  # all-nullary data.
  defp run_result(f, {:data, d}, %{proto?: true} = ctx) do
    with %{} = fun <- Map.get(ctx.funs, f),
         [p] <- fun.params,
         {:data, ^d} <- Muro.IR.param_lay(p),
         {:data, r} <- fun.ret,
         {:enum, [_ | _]} <- Map.get(ctx.reps, r),
         {:ok, _label} <- Map.fetch(ctx.names, f) do
      {:data, r}
    else
      _ -> bad_run(f)
    end
  end

  defp run_result(f, _ty, _ctx), do: bad_run(f)

  defp bad_run(f) do
    throw({:omit, "run #{f} is not a protocol-image run from that data word to all-nullary data"})
  end

  # -- emission -----------------------------------------------------------

  defp emit(plan, k) do
    plan = Map.put(plan, :l, ".Lms#{k}")
    b = plan.base

    [
      "@ session #{one_line(plan.name)}: one state word\n" <> init_text(plan, b),
      step_text(plan, b),
      expect_text(plan, b)
    ]
  end

  defp one_line(s), do: s |> to_string() |> String.replace(~r/\s+/, " ") |> String.trim()

  defp fun_head(name) do
    [
      ".text",
      ".align 1",
      ".global #{name}",
      ".type #{name}, %function",
      ".thumb_func",
      "#{name}:"
    ]
  end

  defp init_text(plan, b) do
    name = b <> "_init"

    (fun_head(name) ++
       load32("r1", plan.entry) ++
       ["  str r1, [r0]", "  movs r0, #0", "  bx lr", ".size #{name}, .-#{name}"])
    |> Enum.join("\n")
  end

  defp expect_text(plan, b) do
    name = b <> "_expect"
    table = b <> "_table"
    l = plan.l
    states = Enum.sort_by(plan.states, & &1.id)
    n = length(states)

    # A state id is its index, so the table is dense.
    true = Enum.map(states, & &1.id) == Enum.to_list(0..(n - 1)//1)
    words = [0 | Enum.map(states, fn s -> s.dir ||| s.kind <<< 8 ||| s.count <<< 16 end)]

    (fun_head(name) ++
       ["  ldr r1, [r0]"] ++
       load32("r2", n) ++
       [
         "  cmp r1, r2",
         "  bhi #{l}_none",
         "  lsls r1, r1, #2",
         "  ldr r2, =#{table}",
         "  ldr r0, [r2, r1]",
         "  bx lr",
         "#{l}_none:",
         "  movs r0, #0",
         "  bx lr",
         "  .ltorg",
         ".size #{name}, .-#{name}",
         ".section .rodata",
         ".align 2",
         "#{table}:"
       ] ++ Enum.map(words, &"  .word #{&1}"))
    |> Enum.join("\n")
  end

  # r4 the state pointer, r5 the state word, r6 the event word, r7
  # scratch; r1 the direction and r2 the kind until a state is chosen. A
  # jump to a block of this stepper is written as a `muro_join` marker.
  # `AsmAlloc.resolve_joins/1` turns the marker into `b` when the
  # stepper's text is bounded by the narrow branch range, and into `bl`
  # otherwise, so a stepper too long for the narrow `b` keeps `bl`.
  defp step_text(plan, b) do
    name = b <> "_step"
    l = plan.l

    gate = [
      "  cmp r2, ##{@k_bit}",
      "  beq #{l}_kbit",
      "  cmp r2, ##{@k_pick}",
      "  beq #{l}_kbit",
      "  cmp r2, ##{@k_nat}",
      "  beq #{l}_kok",
      "  cmp r2, ##{@k_unit}",
      "  beq #{l}_kok",
      "  cmp r2, ##{@k_data}",
      "  beq #{l}_kok",
      join(l <> "_bad"),
      "#{l}_kbit:",
      "  cmp r6, #1",
      "  bls #{l}_kok",
      join(l <> "_bad"),
      "#{l}_kok:",
      "  ldr r5, [r4]"
    ]

    dispatch =
      Enum.flat_map(plan.states, fn s ->
        load32("r7", s.id + 1) ++
          ["  cmp r5, r7", "  bne #{l}_n#{s.id}", join("#{l}_s#{s.id}"), "#{l}_n#{s.id}:"]
      end) ++ [join(l <> "_unexp")]

    bodies = Enum.flat_map(plan.states, &state_text(&1, plan))

    exits =
      Enum.flat_map([{"ok", 0}, {"unexp", 1}, {"bad", 2}], fn {tag, code} ->
        ["#{l}_#{tag}:", "  movs r0, ##{code}", "  add sp, #4", "  pop {r4, r5, r6, r7, pc}"]
      end)

    (fun_head(name) ++
       ["  push {r4, r5, r6, r7, lr}", "  sub sp, #4", "  movs r4, r0", "  movs r6, r3"] ++
       gate ++ dispatch ++ bodies ++ exits ++ [".size #{name}, .-#{name}"])
    |> AsmAlloc.resolve_joins()
    |> Enum.join("\n")
  end

  defp state_text(s, plan) do
    l = plan.l
    p = "#{l}_s#{s.id}"

    guard =
      [
        "#{p}:",
        "  cmp r1, ##{s.dir}",
        "  beq #{p}_d",
        join(l <> "_unexp"),
        "#{p}_d:",
        "  cmp r2, ##{s.kind}",
        "  beq #{p}_k",
        join(l <> "_unexp"),
        "#{p}_k:"
      ] ++
        if s.kind == @k_data do
          load32("r7", s.count) ++ ["  cmp r6, r7", "  blo #{p}_w", join(l <> "_bad"), "#{p}_w:"]
        else
          []
        end

    body =
      if s.st.kind in [:choose, :branch, :isend, :irecv] do
        {lt, c} = trans(s.st.left, s.st, plan, "#{p}_l", 0)
        {rt, _c} = trans(s.st.right, s.st, plan, "#{p}_r", c)
        ["  cmp r6, #0", "  bne #{p}_right"] ++ lt ++ ["#{p}_right:"] ++ rt
      else
        {t, _c} = trans(s.st.dest, s.st, plan, "#{p}_t", 0)
        t
      end

    guard ++ body
  end

  defp trans({:at, id, _jumps}, _st, plan, _p, c), do: {commit(id + 1, plan), c}
  defp trans({:done, _jumps}, _st, plan, _p, c), do: {commit(0, plan), c}

  # The case compares the step's own word (r6), or what the run returns
  # for it. A run preserves r4-r7.
  defp trans({:case, scrut, arms, _jumps}, st, plan, p, c) do
    tags = arm_tags(scrut, arms, st, plan)

    head =
      case scrut do
        {:run, f, _} -> ["  movs r0, r6", "  bl #{Map.fetch!(plan.ctx.names, to_string(f))}"]
        _ -> ["  movs r0, r6"]
      end

    {arms_code, c} =
      arms
      |> Enum.zip(tags)
      |> Enum.reduce({[], c}, fn {{_tag, d}, t}, {acc, c} ->
        q = "#{p}_c#{c}"
        {code, c2} = trans(d, st, plan, q, c + 1)
        {acc ++ load32("r7", t) ++ ["  cmp r0, r7", "  bne #{q}_no"] ++ code ++ ["#{q}_no:"], c2}
      end)

    {head ++ arms_code ++ [join(plan.l <> "_bad")], c}
  end

  # A jump to a block of this stepper. The marker becomes `b`, or `bl`
  # when the stepper is too long for the narrow branch (see
  # `AsmAlloc.resolve_joins/1`). Every such block ends by leaving the
  # stepper through its epilogue (`pop {..., pc}`), never through the
  # `lr` that a `bl` would set.
  defp join(label), do: "  #{AsmAlloc.join_marker()} #{label}"

  defp commit(at, plan), do: load32("r7", at) ++ ["  str r7, [r4]", join(plan.l <> "_ok")]

  defp load32(r, n) when n >= 0 and n <= 255, do: ["  movs #{r}, ##{n}"]

  defp load32(r, n) when n > 255 and n < 4_294_967_296 do
    [first | rest] =
      [n >>> 24 &&& 255, n >>> 16 &&& 255, n >>> 8 &&& 255, n &&& 255]
      |> Enum.drop_while(&(&1 == 0))

    ["  movs #{r}, ##{first}"] ++
      Enum.flat_map(rest, fn byte ->
        ["  lsls #{r}, #{r}, #8"] ++ if(byte > 0, do: ["  adds #{r}, ##{byte}"], else: [])
      end)
  end

  # -- names --------------------------------------------------------------

  defp base_of(name) do
    n = name |> to_string() |> String.replace(~r/[^A-Za-z0-9_]/, "_")
    if n == "", do: "x", else: n
  end

  @suffixes ~w(_init _step _expect _table)

  defp claim(base, used) do
    name = if taken?(base, used), do: bump(base, 2, used), else: base
    used = Enum.reduce(@suffixes, used, &MapSet.put(&2, name <> &1))
    {name, MapSet.put(used, name)}
  end

  defp taken?(base, used), do: Enum.any?(["" | @suffixes], &MapSet.member?(used, base <> &1))

  defp bump(base, i, used) do
    n = "#{base}_#{i}"
    if taken?(n, used), do: bump(base, i + 1, used), else: n
  end
end
