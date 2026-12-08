defmodule Muro.EmitAsmAllocTest do
  use ExUnit.Case, async: false

  import Bitwise

  alias Muro.Emit.AsmAlloc

  describe "liveness/1" do
    test "a loop fixpoint keeps a value live on the back edge" do
      ops = [
        {:bind, :e, {:reg, 0}},
        {:label, "L"},
        {:op, [], [:e], 0, fn _, [r], _ -> ["  cmp r#{r}, #0"] end},
        {:br, :al, "L"}
      ]

      {live_in, live_out} = AsmAlloc.liveness(ops)

      # A single backward pass leaves the back-edge `br` with an empty
      # live-in, because the loop header has not been updated yet.
      assert MapSet.member?(live_in[1], :e)
      assert MapSet.member?(live_in[2], :e)
      assert MapSet.member?(live_in[3], :e)
      assert MapSet.member?(live_out[0], :e)
      assert MapSet.member?(live_out[3], :e)
      refute MapSet.member?(live_in[0], :e)
    end
  end

  describe "allocate/1" do
    test "spills when more values are live than registers" do
      binds = for v <- 0..12, do: {:bind, v, {:reg, rem(v, 4)}}

      ops =
        binds ++
          [
            {:op, [99], Enum.to_list(0..12), 0, fn [d], _, _ -> ["  movs r#{d}, #0"] end},
            {:ret, [{99, 0}]}
          ]

      assign = AsmAlloc.allocate(ops)
      regs = for {v, {:reg, r}} <- assign, v in 0..12, do: r
      spills = for {v, {:spill, _}} <- assign, v in 0..12, do: v

      assert length(regs) + length(spills) == 13
      assert spills != []
      assert Enum.all?(regs, &(&1 in [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]))
      refute 7 in regs
    end

    test "a value live across a call is in a callee-saved register" do
      ops = [
        {:bind, :x, {:reg, 0}},
        {:call, "foo", [], []},
        {:ret, [{:x, 0}]}
      ]

      assign = AsmAlloc.allocate(ops)
      assert {:reg, r} = assign[:x]
      assert r in [4, 5, 6, 8, 9, 10, 11]
    end
  end

  describe "emergency slots around a fixed sequence" do
    test "saves and pcopy share one allocation, and a live value survives a clobbering fx" do
      # `keep` is live across an fx that clobbers every low register.
      # `a` and `b` are swapped into r0/r1 (a cycle, broken in r7).
      # A break slot is not reachable here: emit_fx copy destinations
      # are argument or result registers, so a permutation is parked
      # in r7, and an abs destination is always free to write. Overlap
      # with a save is refused rather than silently miscompiled.
      ops = [
        {:bind, :keep, {:reg, 0}},
        {:bind, :a, {:reg, 1}},
        {:bind, :b, {:reg, 2}},
        {:fx, [:c], [:a, :b], [1, 0], [0], [0, 1, 2, 3, 4, 5], ["  adds r0, r0, r1"]},
        {:op, [:sum], [:keep, :c], 0,
         fn [d], [k, c], _ ->
           ["  adds r#{d}, r#{k}, r#{c}"]
         end},
        {:ret, [{:sum, 0}]}
      ]

      {:ok, body} = AsmAlloc.lower(spec(ops))
      {saves, copies} = fx_save_and_copy_stores(body)
      assert saves != [], body
      save_offs = MapSet.new(Enum.map(saves, & &1.off))
      copy_offs = MapSet.new(Enum.map(copies, & &1.off))
      assert MapSet.disjoint?(save_offs, copy_offs), inspect({saves, copies})

      # Every saved register is reloaded from the same slot after the fx.
      Enum.each(saves, fn %{reg: r, off: off} ->
        assert body =~ ~r/str r#{r}, \[sp, ##{off}\]/
        assert body =~ ~r/ldr r#{r}, \[sp, ##{off}\]/
      end)
    end
  end

  describe "ARMv6-M register copies" do
    test "low-to-low copies assemble as movs T1, not the unpredictable mov T2" do
      dump =
        assemble_dump!("""
          .syntax unified
          .arch armv6-m
          .cpu cortex-m0
          .thumb
          .text
          .thumb_func
          t:
            movs r0, r1
            movs r7, r2
            movs r3, r4
            mov r8, r0
            mov r0, r8
            mov r12, r4
            bx lr
        """)

      assert encoding(dump, "movs", "r0, r1") == 0x0008
      assert encoding(dump, "movs", "r7, r2") == 0x0017
      assert encoding(dump, "movs", "r3, r4") == 0x0023
      assert encoding(dump, "mov", "r8, r0") == 0x4680
      assert encoding(dump, "mov", "r0, r8") == 0x4640
      assert encoding(dump, "mov", "ip, r4") == 0x46A4

      # gas will also accept `mov r0, r1` and emit T2, which is
      # unpredictable on Cortex-M0. The emitter must not do that.
      bad =
        assemble_dump!("""
          .syntax unified
          .arch armv6-m
          .cpu cortex-m0
          .thumb
          .text
          .thumb_func
          t:
            mov r0, r1
            bx lr
        """)

      assert encoding(bad, "mov", "r0, r1") == 0x4608
    end

    test "the allocated image uses movs for low-to-low copies and keeps flags dead across them" do
      ops = [
        {:bind, :keep, {:reg, 0}},
        {:bind, :a, {:reg, 1}},
        {:bind, :b, {:reg, 2}},
        {:fx, [:c], [:a, :b], [1, 0], [0], [0, 1, 2, 3, 4, 5], ["  adds r0, r0, r1"]},
        {:op, [:sum], [:keep, :c], 0,
         fn [d], [k, c], _ ->
           ["  adds r#{d}, r#{k}, r#{c}"]
         end},
        {:ret, [{:sum, 0}]}
      ]

      {:ok, body} = AsmAlloc.lower(spec(ops))
      refute_lo_lo_mov(body)
      assert_flags_not_fed_by_reg_movs(body)

      source = file_text("examples/half_ok.muro", "half_ok")
      refute_lo_lo_mov(source)
      assert_flags_not_fed_by_reg_movs(source)

      dump = assemble_dump!(header() <> body)
      assert_objdump_copy_encodings(dump)
    end

    test "a frame slot past 1020 reuses one r7 window" do
      ops = [
        {:mldr, :v, 0, 300},
        {:mstr, :v, 0, 301},
        {:mstr, :v, 0, 302},
        {:ret, [{:v, 0}]}
      ]

      {:ok, body} =
        AsmAlloc.lower(%{
          name: "far",
          export: true,
          prefix: ".Lf",
          ops: ops,
          mems: [%{id: 0, words: 400, align: 4}],
          out_bytes: 0
        })

      assert length(Regex.scan(~r/add r7, sp, r7/, body)) == 1
      assert length(Regex.scan(~r/\[r7, #/, body)) >= 2
    end

    test "the r7 base for 1024..1144 is one add from sp" do
      body = far_body([{:mldr, :v, 0, 256}, {:mstr, :v, 0, 286}, {:ret, [{:v, 0}]}])

      assert insts(body, "add r7") == ["add r7, sp, #1020"]
      assert "ldr r0, [r7, #4]" in insts(body)
      assert "str r0, [r7, #124]" in insts(body)
      assemble_dump!(header() <> body)
    end

    test "a returning bl keeps the far r7 base" do
      body =
        far_body([
          {:mldr, :v, 0, 300},
          {:call, "g", [], []},
          {:mstr, :v, 0, 301},
          {:ret, [{:v, 0}]}
        ])

      assert length(Regex.scan(~r/add r7, sp, r7/, body)) == 1
      after_call = insts(body) |> Enum.drop_while(&(&1 != "bl g")) |> tl()
      first_r7 = Enum.find(after_call, &(&1 =~ "r7"))
      assert first_r7 =~ ~r/^str r\d+, \[r7, #52\]$/
      assemble_dump!(header() <> body)
    end

    test "a label rematerializes the far r7 base" do
      body =
        far_body([
          {:mldr, :v, 0, 300},
          {:cbr, [:v], :eq, ".Lf_join", fn [r] -> ["  cmp r#{r}, #0"] end},
          {:mstr, :v, 0, 302},
          {:label, ".Lf_join"},
          {:mstr, :v, 0, 301},
          {:ret, [{:v, 0}]}
        ])

      assert length(Regex.scan(~r/add r7, sp, r7/, body)) >= 2
      [_, tail] = String.split(body, ".Lf_join:\n", parts: 2)
      assert tail =~ ~r/add r7, sp, r7\n\s+str r\d+, \[r7, #52\]/
      assemble_dump!(header() <> body)
    end

    test "a window change rematerializes the far r7 base" do
      body =
        far_body([
          {:mldr, :v, 0, 286},
          {:mstr, :v, 0, 288},
          {:mstr, :v, 0, 286},
          {:ret, [{:v, 0}]}
        ])

      # 1144 sits on sp+1020, 1152 on sp+1152, then back to sp+1020.
      assert insts(body, "add r7") == [
               "add r7, sp, #1020",
               "add r7, sp, r7",
               "add r7, sp, #1020"
             ]

      assert ["ldr r0, [r7, #124]", "str r0, [r7, #0]", "str r0, [r7, #124]"] ==
               Enum.filter(insts(body), &(&1 =~ ~r/\[r7, #/))

      assert ["movs r7, #4", "lsls r7, r7, #8", "adds r7, #128", "add r7, sp, r7"] ==
               insts(body)
               |> Enum.drop_while(&(&1 != "ldr r0, [r7, #124]"))
               |> Enum.slice(1, 4)

      assemble_dump!(header() <> body)
    end
  end

  describe "writes_r7?/1" do
    test "any instruction with r7 as its destination or in a load list writes it" do
      for line <- [
            "  movs r7, #4",
            "  mov r7, r8",
            "  mvns r7, r1",
            "  bics r7, r2",
            "  rors r7, r1",
            "  sxth r7, r0",
            "  add r7, sp, #1020",
            "  add r7, sp, r7",
            "  ldr r7, [sp, #4]",
            "  ldr r7, =muro_b_0",
            "  pop {r4, r7}",
            "  pop {r4-r7, pc}",
            "  ldm r0!, {r6, r7}",
            "  ldm r7!, {r0, r1}",
            "  stm r7!, {r0}"
          ] do
        assert AsmAlloc.writes_r7?(line), line
      end
    end

    test "a fixed sequence that does not write r7 keeps the far base" do
      body =
        far_body([
          {:mldr, :v, 0, 300},
          {:fx, [:d], [:v], [0], [0], [0], ["  adds r0, r0, #1"]},
          {:mstr, :d, 0, 301},
          {:ret, [{:d, 0}]}
        ])

      assert length(Regex.scan(~r/add r7, sp, r7/, body)) == 1
      assemble_dump!(header() <> body)
    end

    test "a fixed call of an audited helper keeps the far base" do
      body =
        far_body([
          {:mldr, :v, 0, 300},
          {:fx, [], [], [], [], [], ["  bl muro_umul64"]},
          {:mstr, :v, 0, 301},
          {:ret, [{:v, 0}]}
        ])

      assert length(Regex.scan(~r/add r7, sp, r7/, body)) == 1
      tail = insts(body) |> Enum.drop_while(&(&1 != "bl muro_umul64")) |> tl()
      first_r7 = Enum.find(tail, &(&1 =~ "r7"))
      assert first_r7 =~ ~r/^str r\d+, \[r7, #\d+\]$/
      assemble_dump!(header() <> body)
    end

    test "a fixed line that writes r7 drops the far base" do
      body =
        far_body([
          {:mldr, :v, 0, 300},
          {:fx, [], [], [], [], [], ["  movs r7, #0"]},
          {:mstr, :v, 0, 301},
          {:ret, [{:v, 0}]}
        ])

      assert length(Regex.scan(~r/add r7, sp, r7/, body)) == 2
      assemble_dump!(header() <> body)
    end

    test "a fixed call outside the audited helpers drops the far base" do
      body =
        far_body([
          {:mldr, :v, 0, 300},
          {:fx, [], [], [], [], [], ["  bl muro_not_a_helper"]},
          {:mstr, :v, 0, 301},
          {:ret, [{:v, 0}]}
        ])

      assert length(Regex.scan(~r/add r7, sp, r7/, body)) == 2
      assemble_dump!(header() <> body)
    end

    test "a fixed blx drops the far r7 base" do
      body =
        far_body([
          {:mldr, :v, 0, 300},
          {:fx, [], [], [], [], [0], ["  blx r0"]},
          {:mstr, :v, 0, 301},
          {:ret, [{:v, 0}]}
        ])

      assert length(Regex.scan(~r/add r7, sp, r7/, body)) == 2
      assemble_dump!(header() <> body)
    end

    test "a far load of a high register uses r6 and keeps the r7 window" do
      ops =
        Enum.map(0..7, fn i -> {:mldr, :"v#{i}", 0, 256 + i} end) ++
          Enum.map(0..7, fn i -> {:mstr, :"v#{i}", 0, 264 + i} end) ++
          [{:ret, []}]

      body = far_body(ops)
      assert "mov r12, r6" in insts(body)
      assert "mov r8, r6" in insts(body)
      refute "movs r7, r6" in insts(body)
      assert "mov r6, r12" in insts(body)
      assert "mov r6, r8" in insts(body)
      assert length(Regex.scan(~r/add r7, sp/, body)) == 1
      assemble_dump!(header() <> body)
    end

    test "a near load of a high register still uses r7" do
      ops =
        Enum.map(0..7, fn i -> {:mldr, :"v#{i}", 0, i} end) ++
          Enum.map(0..7, fn i -> {:mstr, :"v#{i}", 0, i} end) ++
          [{:ret, []}]

      {:ok, body} =
        AsmAlloc.lower(%{
          name: "near",
          export: true,
          prefix: ".Ln",
          ops: ops,
          mems: [%{id: 0, words: 8, align: 4}],
          out_bytes: 0
        })

      assert "mov r12, r7" in insts(body)
      refute "mov r12, r6" in insts(body)
      assemble_dump!(header() <> body)
    end

    test "a far incoming stack argument reserves r6 when a high register is live" do
      # Local slots stay near. The incoming word at 1024 is past 1020
      # once the frame and the push are added. Nine other live values
      # force a high register, so the load must stage through r6.
      binds =
        for(i <- 0..3, do: {:bind, :"r#{i}", {:reg, i}}) ++
          for(i <- 0..4, do: {:bind, :"s#{i}", {:in, 4 * i}}) ++
          [{:bind, :far, {:in, 1024}}]

      uses = Enum.map(0..3, &:"r#{&1}") ++ Enum.map(0..4, &:"s#{&1}") ++ [:far]

      # Store each value so they are all live at the binds. A single
      # generic op would need one low temporary per use and would run
      # out once r6 is reserved.
      ops =
        binds ++
          Enum.with_index(uses, fn v, i -> {:mstr, v, 0, rem(i, 2)} end) ++
          [{:ret, [{:far, 0}]}]

      {:ok, body} =
        AsmAlloc.lower(%{
          name: "in_far",
          export: true,
          prefix: ".Li",
          ops: ops,
          mems: [%{id: 0, words: 2, align: 4}],
          out_bytes: 0
        })

      assert Enum.any?(insts(body), &(&1 =~ ~r/^push \{.*r6.*\}$/))
      assert Enum.any?(insts(body), &(&1 =~ ~r/^mov r(8|9|10|11|12), r6$/))
      refute "movs r7, r6" in insts(body)
      assemble_dump!(header() <> body)
    end

    test "reads of r7, other destinations, and non-instructions do not" do
      for line <- [
            "  str r7, [sp, #4]",
            "  push {r4, r7, lr}",
            "  cmp r7, #0",
            "  tst r7, r1",
            "  bl g",
            "  beq .L7",
            "  bx lr",
            "  ldr r0, [r7, #4]",
            "  movs r0, r7",
            "  mov r8, r7",
            "  bics r1, r7",
            "  pop {r4, r5, pc}",
            "  stm r0!, {r7}",
            ".L7:",
            "r7:",
            "  @ r7 is free",
            ".word r7"
          ] do
        refute AsmAlloc.writes_r7?(line), line
      end
    end
  end

  describe "runtime helpers preserve r7" do
    test "every emitted helper saves r7 around a write and the allow-list matches" do
      bodies = Muro.Emit.AsmProto.helper_bodies() ++ Muro.Emit.Asm.runtime_bodies()
      names = MapSet.new(bodies, &elem(&1, 0))
      assert names == AsmAlloc.r7_preserving_helpers()

      for {name, text} <- bodies do
        assert AsmAlloc.preserves_r7?(text), name
      end

      refute AsmAlloc.preserves_r7?("  movs r7, #1\n")

      assert AsmAlloc.preserves_r7?(
               "  push {r4, r7, lr}\n  lsrs r7, r0, #16\n  pop {r4, r7, pc}\n"
             )

      refute AsmAlloc.preserves_r7?("  push {r7}\n  movs r7, #1\n")
    end
  end

  defp far_body(ops) do
    {:ok, body} =
      AsmAlloc.lower(%{
        name: "far",
        export: true,
        prefix: ".Lf",
        ops: ops,
        mems: [%{id: 0, words: 400, align: 4}],
        out_bytes: 0
      })

    body
  end

  defp insts(body) do
    body
    |> String.split("\n")
    |> Enum.filter(&String.starts_with?(&1, "  "))
    |> Enum.map(&String.trim/1)
  end

  defp insts(body, prefix), do: Enum.filter(insts(body), &String.starts_with?(&1, prefix))

  defp spec(ops) do
    %{
      name: "t",
      export: true,
      prefix: ".Lt",
      ops: ops,
      mems: [],
      out_bytes: 0
    }
  end

  defp header do
    """
    .syntax unified
    .arch armv6-m
    .cpu cortex-m0
    .thumb
    """
  end

  defp file_text(path, stem) do
    {:ok, book} = Muro.Load.file(path, [])
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, source} = Muro.Emit.Asm.render(book, stem, lowering: :alloc)
    source
  end

  # Saves are the first `str rN, [sp, #off]` of each offset that has a
  # later matching `ldr`. Copy stores are later `str` to other offsets
  # in the emergency region, before those reloads.
  defp fx_save_and_copy_stores(source) do
    insts = inst_lines(source)

    strs =
      for {line, i} <- Enum.with_index(insts),
          [_, r, off] <- [Regex.run(~r/^str r(\d+), \[sp, #(\d+)\]$/, line)] do
        %{i: i, reg: String.to_integer(r), off: String.to_integer(off)}
      end

    ldrs =
      for {line, i} <- Enum.with_index(insts),
          [_, r, off] <- [Regex.run(~r/^ldr r(\d+), \[sp, #(\d+)\]$/, line)] do
        %{i: i, reg: String.to_integer(r), off: String.to_integer(off)}
      end

    saves =
      Enum.filter(strs, fn s ->
        Enum.any?(ldrs, fn l -> l.off == s.off and l.reg == s.reg and l.i > s.i end)
      end)

    first_restore =
      case saves do
        [] ->
          length(insts)

        _ ->
          saves
          |> Enum.map(fn s ->
            ldrs
            |> Enum.filter(&(&1.off == s.off and &1.reg == s.reg and &1.i > s.i))
            |> Enum.map(& &1.i)
            |> Enum.min()
          end)
          |> Enum.min()
      end

    copies = Enum.filter(strs, fn s -> s.i < first_restore and s not in saves end)
    {saves, copies}
  end

  defp refute_lo_lo_mov(source) do
    Enum.each(inst_lines(source), fn line ->
      case Regex.run(~r/^mov r(\d+), r(\d+)$/, line) do
        [_, a, b] ->
          a = String.to_integer(a)
          b = String.to_integer(b)

          assert a > 7 or b > 7,
                 "unpredictable ARMv6-M mov T2 of two low registers: #{line}"

        _ ->
          :ok
      end
    end)
  end

  # Conditional branches that read N/Z must not see a register-form
  # `movs` as the most recent flag setter. `movs Rd, Rs` writes N and Z.
  defp assert_flags_not_fed_by_reg_movs(source) do
    nz_set =
      ~r/^(adds|subs|movs|ands|orrs|eors|lsls|lsrs|asrs|rors|muls|cmp|cmps|cmn|tst|negs|adcs|sbcs)\b/

    nz_use = ~r/^b(eq|ne|mi|pl|vs|vc|hi|ls|hs|lo|cs|cc|ge|lt|gt|le)\b/
    reg_movs? = ~r/^movs r[0-7], r[0-7]$/

    insts = inst_lines(source)

    {_, last} =
      Enum.reduce(insts, {nil, nil}, fn line, {last, _} ->
        last =
          cond do
            Regex.match?(reg_movs?, line) -> {:reg_movs, line}
            Regex.match?(nz_set, line) -> {:other, line}
            true -> last
          end

        if Regex.match?(nz_use, line) do
          refute match?({:reg_movs, _}, last),
                 "flags for #{line} came from register movs (#{inspect(last)})"
        end

        {last, last}
      end)

    _ = last
    :ok
  end

  defp inst_lines(source) do
    source
    |> String.split("\n")
    |> Enum.map(&String.trim/1)
    |> Enum.reject(fn line ->
      line == "" or String.starts_with?(line, ".") or String.starts_with?(line, "@") or
        String.ends_with?(line, ":")
    end)
  end

  defp assemble_dump!(text) do
    dir = tmp_dir()
    File.write!(Path.join(dir, "t.s"), text)

    {out, status} =
      System.cmd(
        tool!("arm-none-eabi-as"),
        ["-mcpu=cortex-m0", "-mthumb", "-o", "t.o", "t.s"],
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out

    {dump, status} =
      System.cmd(tool!("arm-none-eabi-objdump"), ["-d", "t.o"],
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, dump
    dump
  end

  defp encoding(dump, op, args) do
    matches =
      for [_, hex, ^op, got] <-
            Regex.scan(~r/^\s+[0-9a-f]+:\s+([0-9a-f]+)\s+(\S+)\s+(.*)$/m, dump),
          String.trim(got) == args,
          do: String.to_integer(hex, 16)

    case matches do
      [word] -> word
      other -> flunk("expected one #{op} #{args}, got #{inspect(other)}\n#{dump}")
    end
  end

  defp assert_objdump_copy_encodings(dump) do
    Enum.each(Regex.scan(~r/^\s+[0-9a-f]+:\s+([0-9a-f]+)\s+(movs?)\s+(\S+), (\S+)$/m, dump), fn
      [_, hex, "movs", da, sa] ->
        word = String.to_integer(hex, 16)
        a = parse_reg(da)
        b = parse_reg(sa)
        assert a <= 7 and b <= 7, dump
        # T1 LSL #0: bits 15–6 are clear, Rd in 2–0, Rm in 5–3.
        assert word == (b <<< 3 ||| a), "bad movs encoding #{hex} for #{da}, #{sa}"

      [_, hex, "mov", da, sa] ->
        word = String.to_integer(hex, 16)
        a = parse_reg(da)
        b = parse_reg(sa)
        assert a > 7 or b > 7, "T2 mov of two low registers: #{hex}"
        # T2: 01000110 D Rm Rd[2:0]
        d_hi = a >>> 3
        rd = a &&& 7
        assert word == (0x4600 ||| d_hi <<< 7 ||| b <<< 3 ||| rd), "bad mov encoding #{hex}"

      _ ->
        :ok
    end)
  end

  defp parse_reg("ip"), do: 12
  defp parse_reg("sp"), do: 13
  defp parse_reg("lr"), do: 14
  defp parse_reg("pc"), do: 15
  defp parse_reg("r" <> n), do: String.to_integer(n)

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_asm_alloc_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end

  defp tool!(name) do
    path =
      System.find_executable(name) ||
        Enum.find_value(["/opt/homebrew/bin", "/usr/local/bin"], fn dir ->
          candidate = Path.join(dir, name)
          if File.regular?(candidate), do: candidate
        end)

    assert is_binary(path) and File.regular?(path), "#{name} not found"
    path
  end
end
