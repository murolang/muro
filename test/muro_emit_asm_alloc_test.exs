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
      assert AsmAlloc.outgoing_safe_helpers() == AsmAlloc.r7_preserving_helpers()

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

  describe "spilled incoming stack arguments" do
    test "a spilled incoming word is read from the slot where it arrived" do
      regs = for i <- 0..3, do: :"r#{i}"
      stack = for i <- 0..9, do: :"s#{i}"

      binds =
        for({v, i} <- Enum.with_index(regs), do: {:bind, v, {:reg, i}}) ++
          for({v, i} <- Enum.with_index(stack), do: {:bind, v, {:in, 4 * i}})

      ops =
        binds ++
          Enum.with_index(regs ++ stack, fn v, i -> {:mstr, v, 0, rem(i, 2)} end) ++
          [{:ret, []}]

      assign = AsmAlloc.allocate(ops)
      pinned = for {v, {:in, off}} <- assign, v in stack, do: {v, off}
      assert pinned != []
      refute Enum.any?(regs, &match?({:in, _}, assign[&1]))

      {:ok, body} = AsmAlloc.lower(mem_spec(ops))
      {push_bytes, frame} = prologue_span(body)

      Enum.each(pinned, fn {_v, off} ->
        addr = frame + push_bytes + off
        assert body =~ ~r/ldr r[0-9]+, \[sp, ##{addr}\]/, body
        refute reloaded_copy?(body, addr, frame), body
      end)

      assemble_dump!(header() <> body)
    end

    test "materializing r12 still has an emergency slot" do
      # Eight values fill r0–r6 and r12. r12 is not saved, and r8–r11
      # are free. The op names r12 first, so that word parks a live low
      # register. The park needs an emergency slot.
      regs = for i <- 0..7, do: :"v#{i}"

      ops =
        for({v, i} <- Enum.with_index(regs), do: {:bind, v, {:reg, rem(i, 4)}}) ++
          [
            {:op, [], [:v7], 0, fn _, [h], _ -> ["  cmp r#{h}, #0"] end}
          ] ++
          Enum.map(0..6, fn i ->
            {:op, [], [:"v#{i}"], 0, fn _, [r], _ -> ["  cmp r#{r}, #0"] end}
          end) ++
          [{:ret, [{:v0, 0}]}]

      assign = AsmAlloc.allocate(ops)
      assert {:reg, 12} = assign[:v7]

      refute Enum.any?(assign, fn
               {_, {:reg, r}} -> r in 8..11
               _ -> false
             end)

      {:ok, body} = AsmAlloc.lower(spec(ops))
      assemble_dump!(header() <> body)
    end

    test "an incoming word kept in a register is still copied into that register" do
      ops = [
        {:bind, :x, {:in, 0}},
        {:call, "foo", [], []},
        {:ret, [{:x, 0}]}
      ]

      assign = AsmAlloc.allocate(ops)
      assert {:reg, r} = assign[:x]
      assert r in [4, 5, 6, 8, 9, 10, 11]

      {:ok, body} = AsmAlloc.lower(spec(ops))
      {push_bytes, frame} = prologue_span(body)
      assert "ldr r#{r}, [sp, ##{frame + push_bytes}]" in insts(body)
      assemble_dump!(header() <> body)
    end
  end

  describe "outgoing stack arguments" do
    test "a repeated outgoing word is stored once, including across a call" do
      ops = [
        {:bind, :a, {:reg, 0}},
        {:bind, :b, {:reg, 1}},
        {:sout, :a, 0},
        {:sout, :b, 4},
        {:call, "f", [{:a, {:reg, 0}}, {:b, {:reg, 1}}], []},
        {:sout, :a, 0},
        {:sout, :b, 4},
        {:call, "g", [{:a, {:reg, 0}}, {:b, {:reg, 1}}], []},
        {:ret, []}
      ]

      {:ok, body} = AsmAlloc.lower(spec(ops, 8, ["f", "g"]))
      assert count_sp_str(body, 0) == 1
      assert count_sp_str(body, 4) == 1

      via_call = [
        {:bind, :a, {:reg, 0}},
        {:call, "f", [{:a, {:out, 0}}], []},
        {:call, "g", [{:a, {:out, 0}}], []},
        {:ret, []}
      ]

      {:ok, call_body} = AsmAlloc.lower(spec(via_call, 8, ["f", "g"]))
      assert count_sp_str(call_body, 0) == 1
      assemble_dump!(header() <> body)
      assemble_dump!(header() <> call_body)
    end

    test "a store is repeated after the virtual is defined again" do
      ops = [
        {:bind, :a, {:reg, 0}},
        {:sout, :a, 0},
        {:call, "f", [{:a, {:reg, 0}}], []},
        {:op, [:a], [:a], 0, fn [d], [s], _ -> ["  adds r#{d}, r#{s}, #1"] end},
        {:sout, :a, 0},
        {:call, "g", [{:a, {:reg, 0}}], []},
        {:ret, []}
      ]

      {:ok, body} = AsmAlloc.lower(spec(ops, 4, ["f", "g"]))
      assert count_sp_str(body, 0) == 2

      call_args = [
        {:bind, :a, {:reg, 0}},
        {:call, "f", [{:a, {:out, 0}}], []},
        {:op, [:a], [:a], 0, fn [d], [s], _ -> ["  adds r#{d}, r#{s}, #1"] end},
        {:call, "g", [{:a, {:out, 0}}], []},
        {:ret, []}
      ]

      {:ok, call_body} = AsmAlloc.lower(spec(call_args, 4, ["f", "g"]))
      assert count_sp_str(call_body, 0) == 2
      assemble_dump!(header() <> body)
      assemble_dump!(header() <> call_body)
    end

    test "a join stores when one predecessor did not, and a loop header keeps its store" do
      ops = [
        {:bind, :a, {:reg, 0}},
        {:bind, :p, {:reg, 1}},
        {:op, [], [:p], 0, fn _, [r], _ -> ["  cmp r#{r}, #0"] end},
        {:br, :eq, "Lyes"},
        {:sout, :a, 0},
        {:br, :al, "Join"},
        {:label, "Lyes"},
        {:label, "Join"},
        {:sout, :a, 0},
        {:call, "f", [{:a, {:reg, 0}}], []},
        {:ret, []}
      ]

      {:ok, body} = AsmAlloc.lower(spec(ops, 8))
      assert count_sp_str(body, 0) == 2

      differ = [
        {:bind, :a, {:reg, 0}},
        {:bind, :b, {:reg, 1}},
        {:sout, :a, 0},
        {:sout, :b, 0},
        {:call, "f", [{:b, {:reg, 0}}], []},
        {:ret, []}
      ]

      {:ok, both} = AsmAlloc.lower(spec(differ, 8))
      assert count_sp_str(both, 0) == 2

      loop = [
        {:bind, :a, {:reg, 0}},
        {:label, "L"},
        {:sout, :a, 0},
        {:call, "f", [{:a, {:reg, 0}}], []},
        {:br, :al, "L"}
      ]

      {:ok, loop_body} = AsmAlloc.lower(spec(loop, 8))
      assert count_sp_str(loop_body, 0) == 1
      assert str_before_bl?(loop_body, 0)
      assemble_dump!(header() <> body)
      assemble_dump!(header() <> both)
      assemble_dump!(header() <> loop_body)
    end

    test "a join skips the store when both predecessors stored the same virtual" do
      ops = [
        {:bind, :a, {:reg, 0}},
        {:bind, :p, {:reg, 1}},
        {:op, [], [:p], 0, fn _, [r], _ -> ["  cmp r#{r}, #0"] end},
        {:br, :eq, "Lyes"},
        {:sout, :a, 0},
        {:br, :al, "Join"},
        {:label, "Lyes"},
        {:sout, :a, 0},
        {:label, "Join"},
        {:sout, :a, 0},
        {:ret, []}
      ]

      {:ok, body} = AsmAlloc.lower(spec(ops, 4))
      assert count_sp_str(body, 0) == 2
      assemble_dump!(header() <> body)
    end

    test "a store before a loop is not repeated on an agreeing back edge" do
      ops = [
        {:bind, :a, {:reg, 0}},
        {:sout, :a, 0},
        {:label, "L"},
        {:sout, :a, 0},
        {:br, :al, "L"}
      ]

      {:ok, body} = AsmAlloc.lower(spec(ops, 4))
      assert count_sp_str(body, 0) == 1
      assemble_dump!(header() <> body)
    end

    test "a redefinition on one arm of a join stores after the join" do
      ops = [
        {:bind, :a, {:reg, 0}},
        {:sout, :a, 0},
        {:bind, :p, {:reg, 1}},
        {:op, [], [:p], 0, fn _, [r], _ -> ["  cmp r#{r}, #0"] end},
        {:br, :eq, "Lyes"},
        {:br, :al, "Join"},
        {:label, "Lyes"},
        {:op, [:a], [:a], 0, fn [d], [s], _ -> ["  adds r#{d}, r#{s}, #1"] end},
        {:label, "Join"},
        {:sout, :a, 0},
        {:ret, []}
      ]

      {:ok, body} = AsmAlloc.lower(spec(ops, 4))
      assert count_sp_str(body, 0) == 2
      assemble_dump!(header() <> body)
    end

    test "an fx store of an outgoing slot is stored again afterwards" do
      ops = [
        {:bind, :a, {:reg, 0}},
        {:sout, :a, 0},
        {:fx, [], [], [], [], [], ["  str r0, [sp, #0]"]},
        {:sout, :a, 0},
        {:ret, []}
      ]

      {:ok, body} = AsmAlloc.lower(spec(ops, 4))
      # The fixed line is itself one store, and the slot is stored again after it.
      assert count_sp_str(body, 0) == 3
      assemble_dump!(header() <> body)
    end

    test "an unknown call stores again and a known call does not" do
      ops = [
        {:bind, :a, {:reg, 0}},
        {:sout, :a, 0},
        {:call, "elsewhere", [{:a, {:reg, 0}}], []},
        {:sout, :a, 0},
        {:ret, []}
      ]

      {:ok, unknown} = AsmAlloc.lower(spec(ops, 4))
      assert count_sp_str(unknown, 0) == 2

      {:ok, known} = AsmAlloc.lower(spec(ops, 4, ["elsewhere"]))
      assert count_sp_str(known, 0) == 1
      assemble_dump!(header() <> unknown)
      assemble_dump!(header() <> known)
    end

    test "a register-only helper keeps the slot and a call hidden in an fx line does not" do
      ops = [
        {:bind, :a, {:reg, 0}},
        {:sout, :a, 0},
        {:call, "muro_suc", [{:a, {:reg, 0}}], []},
        {:sout, :a, 0},
        {:ret, []}
      ]

      {:ok, helper} = AsmAlloc.lower(spec(ops, 4))
      assert count_sp_str(helper, 0) == 1

      hidden = [
        {:bind, :a, {:reg, 0}},
        {:sout, :a, 0},
        {:fx, [], [], [], [], [], ["  bl muro_suc"]},
        {:sout, :a, 0},
        {:ret, []}
      ]

      {:ok, raw} = AsmAlloc.lower(spec(hidden, 4, ["muro_suc"]))
      assert count_sp_str(raw, 0) == 2

      for line <- ["  blx r0", "  bx r1", "  bl elsewhere"] do
        killed = [
          {:bind, :a, {:reg, 0}},
          {:sout, :a, 0},
          {:fx, [], [], [], [], [0], [line]},
          {:sout, :a, 0},
          {:ret, []}
        ]

        {:ok, body} = AsmAlloc.lower(spec(killed, 4, ["elsewhere"]))
        assert count_sp_str(body, 0) == 2, line
      end

      assemble_dump!(header() <> helper)
      assemble_dump!(header() <> raw)
    end

    test "a pinned or spilled home is still stored to an outgoing slot" do
      regs = for i <- 0..3, do: :"r#{i}"
      stack = for i <- 0..9, do: :"s#{i}"

      binds =
        for({v, i} <- Enum.with_index(regs), do: {:bind, v, {:reg, i}}) ++
          for({v, i} <- Enum.with_index(stack), do: {:bind, v, {:in, 4 * i}})

      ops =
        binds ++
          [{:sout, :s9, 0}] ++
          Enum.with_index(regs ++ stack, fn v, i -> {:mstr, v, 0, rem(i, 2)} end) ++
          [{:ret, []}]

      assign = AsmAlloc.allocate(ops)
      assert {:in, _} = assign[:s9]

      {:ok, body} =
        AsmAlloc.lower(%{
          name: "t",
          export: true,
          prefix: ".Lt",
          ops: ops,
          mems: [%{id: 0, words: 2, align: 4}],
          out_bytes: 4
        })

      assert count_sp_str(body, 0) == 1
      assemble_dump!(header() <> body)
    end
  end

  describe "fx lines and outgoing slots" do
    test "a plain register instruction and a load keep the slots" do
      assert slot_counts(["  adds r0, r0, #1", "  movs r1, r2", "  uxtb r0, r0"]) == {1, 1}
      assert slot_counts(["  ldr r0, [r1, #4]", "  ldrb r2, [r3]"]) == {1, 1}
      assert slot_counts(["  movs r3, #0", "  str r0, [r3]"]) == {1, 1}
    end

    test "an sp-relative store clears the word it writes" do
      # A `str [sp, #imm]` in the fixed lines is counted with the stores
      # the lowering emits around it.
      assert slot_counts(["  str r0, [sp, #0]"]) == {3, 1}
      assert slot_counts(["  str r1, [sp, #4]"]) == {1, 3}
      # Thumb-1 has no strb or strh with sp as the base. The analysis
      # still clears the word those forms would write.
      assert slot_counts(["  strb r0, [sp, #1]"], assemble: false) == {2, 1}
      assert slot_counts(["  strh r0, [sp, #2]"], assemble: false) == {2, 1}
      assert slot_counts(["  str r0, [sp]"], assemble: false) == {2, 1}
    end

    test "a register offset from sp, and r6 or r7, clears every slot" do
      assert slot_counts(["  str r0, [sp, r1]"], assemble: false) == {2, 2}
      assert slot_counts(["  str r0, [r7, #0]"]) == {2, 2}
      assert slot_counts(["  strb r0, [r6, #4]"]) == {2, 2}
      assert slot_counts(["  strh r1, [r7, #0]"]) == {2, 2}
    end

    test "an address built from sp clears the slot, and an unknown base clears every slot" do
      assert slot_counts(["  add r2, sp, #4", "  str r0, [r2]"]) == {1, 2}
      assert slot_counts(["  add r2, sp, #0", "  str r0, [r2, #4]"]) == {1, 2}
      assert slot_counts(["  add r2, sp, r3", "  str r0, [r2]"], assemble: false) == {2, 2}
      assert slot_counts(["  str r0, [r2, #0]"]) == {2, 2}
    end

    test "stm, push, and vstr clear the slots they might write" do
      assert slot_counts(["  stmia r0!, {r1, r2}"]) == {2, 2}
      assert slot_counts(["  stmia sp!, {r0, r1}"], assemble: false) == {2, 2}
      assert slot_counts(["  stm sp, {r0}"], assemble: false) == {2, 2}
      assert slot_counts(["  push {r0, r1}"]) == {2, 2}
      assert slot_counts(["  vstr s0, [sp, #4]"], assemble: false) == {1, 2}
      assert slot_counts(["  vstr d0, [r3]"], assemble: false) == {2, 2}
    end

    test "a label drops what the scan knew about registers and sp" do
      # r2 is sp plus 0 on the branch path and a constant on the
      # fall-through path, so the store after the label may hit word 0.
      lines = [
        "  add r2, sp, #0",
        "  cmp r0, #0",
        "  beq 1f",
        "  movs r2, #0",
        "1:",
        "  str r0, [r2]"
      ]

      assert slot_counts(lines) == {2, 2}

      # A backward branch repeats the store with r2 rebuilt from sp.
      loop = [
        "  movs r2, #0",
        "2:",
        "  str r0, [r2]",
        "  add r2, sp, #0",
        "  cmp r0, #0",
        "  bne 2b"
      ]

      assert slot_counts(loop) == {2, 2}

      # A sequence that moves sp after the label makes an sp-relative
      # store at the label unknown on the repeated pass.
      moved = ["  6:", "  str r0, [sp, #8]", "  pop {r4}", "  cmp r0, #0", "  bne 6b"]
      assert slot_counts(moved) == {2, 2}

      # Constants and loads across a label keep the slots.
      assert slot_counts(["  movs r2, #0", "4:", "  ldr r1, [r2]", "  adds r0, r0, #1"]) == {1, 1}
    end

    test "an unparseable memory write clears every slot" do
      assert slot_counts(["  str r0, [sp, #0, lsl #2]"], assemble: false) == {2, 2}
      assert slot_counts(["  strex r2, r0, [sp]"], assemble: false) == {2, 2}
    end

    test "an indexed store through a clean base and an sp index clears every slot" do
      # r3 is a constant. r1 is sp. The store address is the sum, so
      # neither word is proved safe.
      lines = ["  movs r3, #0", "  add r1, sp, #0", "  str r0, [r3, r1]"]
      assert slot_counts(lines, assemble: false) == {2, 2}

      # The index was never given a fact, so it is not proved non-sp.
      unknown = ["  movs r3, #0", "  str r0, [r3, r1]"]
      assert slot_counts(unknown, assemble: false) == {2, 2}

      # Both registers are constants. The address is not sp.
      clean = ["  movs r3, #0", "  movs r1, #4", "  str r0, [r3, r1]"]
      assert slot_counts(clean, assemble: false) == {1, 1}
    end

    test "an sp move clears the slots and drops the old sp register" do
      # The store uses the register that held sp before the move. Keeping
      # that fact would clear only word 0.
      for move <- [
            "  pop {r4}",
            "  ldmia sp!, {r0}",
            "  ldm r0, {sp}",
            "  ldmdb sp!, {r0}",
            "  ldmda sp!, {r0}",
            "  mov sp, r2",
            "  movs sp, r2",
            "  add sp, r2",
            "  adds sp, r2",
            "  sub sp, r2",
            "  ldr sp, [r0]",
            "  POP {R4}",
            "  MOV SP, R2"
          ] do
        lines = ["  add r1, sp, #0", move, "  str r0, [r1]"]
        assert slot_counts(lines, assemble: false) == {2, 2}, move
      end

      # Writeback replaces the base. The displacement from before the
      # load is not the address of the later store.
      stale = ["  add r2, sp, #0", "  ldr r0, [r2, #4]!", "  str r1, [r2]"]
      assert slot_counts(stale, assemble: false) == {2, 2}

      kept = ["  add r2, sp, #0", "  ldr r0, [r2, #4]", "  str r1, [r2]"]
      assert slot_counts(kept, assemble: false) == {2, 1}
    end

    test "an uppercase call clears every slot" do
      for line <- ["  BL foo", "  BX r0", "  BLX r1", "  BL muro_suc"] do
        assert slot_counts([line], assemble: false) == {2, 2}, line
      end
    end

    test "an unmodeled or wider store clears every slot" do
      # `d0` is 8 bytes at sp, so both outgoing words are in the footprint.
      assert slot_counts(["  vstr d0, [sp, #0]"], assemble: false) == {2, 2}
      # The same width at #8 covers neither word.
      assert slot_counts(["  vstr d0, [sp, #8]"], assemble: false) == {1, 1}
      assert slot_counts(["  vstr q0, [sp, #0]"], assemble: false) == {2, 2}
      assert slot_counts(["  VSTR D0, [SP, #0]"], assemble: false) == {2, 2}

      # A modeled 8-byte store at #8 would leave both words. These forms
      # are not given a footprint, so both words die. A conditional or a
      # width suffix is not parsed as `str`.
      for line <- [
            "  strd r2, r3, [sp, #8]",
            "  stmdb sp!, {r0, r1}",
            "  stmfd sp!, {r0}",
            "  stmda sp!, {r0}",
            "  stmed sp!, {r0}",
            "  streq r0, [sp, #4]",
            "  strne r0, [r3]",
            "  str.w r0, [sp, #4]",
            "  str.n r0, [sp, #0]"
          ] do
        lines = ["  movs r3, #0", line]
        assert slot_counts(lines, assemble: false) == {2, 2}, line
      end
    end

    test "a proved non-sp base keeps the slots in either case" do
      assert slot_counts(["  movs r3, #0", "  str r0, [r3]"]) == {1, 1}
      assert slot_counts(["  MOVS R3, #0", "  STR R0, [R3]"]) == {1, 1}
      assert slot_counts(["  movs r3, #0", "  stmdb r3, {r0}"], assemble: false) == {1, 1}
      assert slot_counts(["  adds r0, r0, #1", "  uxtb r0, r0", "  lsls r1, r1, #2"]) == {1, 1}

      # Upper case is the same `str [sp, #imm]` footprint. The fixed
      # line is not itself a lower-case `str`, so only the re-store is
      # counted.
      assert slot_counts(["  STR R0, [SP, #0]"]) == {2, 1}
    end

    test "svc and bkpt drop the slots and the register facts" do
      # An exception handler is not part of this image and may clobber
      # any caller-saved register, so r3 is not proved non-sp after it.
      for trap <- ["  svc 0", "  bkpt 0", "  SVC 0", "  BKPT 0"] do
        lines = ["  movs r3, #0", trap, "  str r0, [r3]"]
        assert slot_counts(lines, assemble: false) == {2, 2}, trap
      end

      # With no later store, the trap itself already clears the slots.
      assert slot_counts(["  svc 0"], assemble: false) == {2, 2}
    end

    test "a call drops the register facts as well as the slots" do
      # `bl`, `blx`, and `bx` clear the slots, and the callee may clobber
      # any caller-saved register, so a register that was proved non-sp
      # before the call is not proved non-sp after it.
      for call <- ["  bl foo", "  blx r1", "  bx r2", "  BL foo", "  BX lr"] do
        lines = ["  movs r3, #0", call, "  str r0, [r3]"]
        assert slot_counts(lines, assemble: false) == {2, 2}, call
      end
    end

    test "a compare, a hint, a barrier, or a branch keeps a proved non-sp base" do
      for safe <- [
            "  cmp r0, #0",
            "  cmn r0, r1",
            "  tst r0, r1",
            "  nop",
            "  dmb sy",
            "  dsb sy",
            "  isb sy",
            "  b 1f",
            "  beq 1f",
            "  bne 1f"
          ] do
        lines = ["  movs r3, #0", safe, "  str r0, [r3]", "1:"]
        assert slot_counts(lines, assemble: false) == {1, 1}, safe
      end

      # The same lines with no trap in between keep the slots too.
      assert slot_counts(["  movs r3, #0", "  str r0, [r3]"]) == {1, 1}
    end
  end

  describe "callee-saved high registers" do
    test "r8 and r9 are saved with mov and push, and restored with pop and mov" do
      ops = [
        {:bind, :a, {:reg, 0}},
        {:bind, :b, {:reg, 1}},
        {:bind, :c, {:reg, 2}},
        {:bind, :d, {:reg, 3}},
        {:bind, :e, {:in, 0}},
        {:call, "foo", [], []},
        {:op, [:s], [:a, :b, :c, :d, :e], 0,
         fn [d], [a, b, c, e, f], _ ->
           [
             "  adds r#{d}, r#{a}, r#{b}",
             "  adds r#{d}, r#{c}",
             "  adds r#{d}, r#{e}",
             "  adds r#{d}, r#{f}"
           ]
         end},
        {:ret, [{:s, 0}]}
      ]

      {:ok, body} = AsmAlloc.lower(spec(ops))

      assert body =~
               ~r/push \{r4, r5, r6, r7, lr\}\n  mov r4, r8\n  mov r5, r9\n  push \{r4, r5\}\n/

      assert body =~
               ~r/pop \{r4, r5\}\n  mov r8, r4\n  mov r9, r5\n  pop \{r4, r5, r6, r7, pc\}/

      refute body =~ ~r/str r7, \[sp/
      refute body =~ "r12"
      assemble_dump!(header() <> body)
    end

    test "one high register is one extra push, and a function with none pushes once" do
      ops = [
        {:bind, :a, {:reg, 0}},
        {:bind, :b, {:reg, 1}},
        {:bind, :c, {:reg, 2}},
        {:bind, :d, {:reg, 3}},
        {:call, "foo", [], []},
        {:ret, [{:a, 0}, {:b, 1}, {:c, 2}, {:d, 3}]}
      ]

      {:ok, one} = AsmAlloc.lower(spec(ops))
      assert one =~ ~r/push \{r4, r5, r6, r7, lr\}\n  mov r4, r8\n  push \{r4\}\n/
      assert one =~ ~r/pop \{r4\}\n  mov r8, r4\n  pop \{r4, r5, r6, r7, pc\}/
      assemble_dump!(header() <> one)

      leaf = [
        {:bind, :x, {:reg, 0}},
        {:call, "foo", [], []},
        {:ret, [{:x, 0}]}
      ]

      {:ok, none} = AsmAlloc.lower(spec(leaf))
      assert length(insts(none, "push")) == 1
      refute none =~ "r8"
      assemble_dump!(header() <> none)
    end

    test "r12 is used and is not saved in the prologue" do
      # Eight values fill r0–r6 and then r12. Each of the first seven is
      # stored on its own, so the eighth stays live and is returned from
      # r12. The prologue does not mention r12.
      binds = for i <- 0..7, do: {:bind, :"v#{i}", {:reg, rem(i, 4)}}

      ops =
        binds ++
          Enum.with_index(0..6, fn i, n -> {:mstr, :"v#{i}", 0, rem(n, 2)} end) ++
          [{:ret, [{:v7, 0}]}]

      {:ok, body} = AsmAlloc.lower(mem_spec(ops))
      pro = prologue_insts(body)
      refute Enum.any?(pro, &String.contains?(&1, "r12")), inspect(pro)
      assert "mov r0, r12" in insts(body)
      refute body =~ "mov r7, r12"
      assemble_dump!(header() <> body)
    end

    test "high registers saved in more than one batch are restored in reverse" do
      # r4 and r5 are reserved, so five values live across a call take
      # r6 and then r8–r11. The push has two low registers (r6 and r7),
      # and four highs, so the prologue pushes two batches.
      ops = [
        {:bind, :v0, {:reg, 0}},
        {:bind, :v1, {:reg, 1}},
        {:bind, :v2, {:reg, 2}},
        {:bind, :v3, {:reg, 3}},
        {:bind, :v4, {:in, 0}},
        {:call, "foo", [], []},
        {:op, [:s], [:v0, :v1, :v2, :v3, :v4], 0,
         fn [d], [a, b, c, e, f], _ ->
           [
             "  adds r#{d}, r#{a}, r#{b}",
             "  adds r#{d}, r#{c}",
             "  adds r#{d}, r#{e}",
             "  adds r#{d}, r#{f}"
           ]
         end},
        {:ret, [{:s, 0}]}
      ]

      {:ok, body} =
        AsmAlloc.lower(%{
          name: "batches",
          export: true,
          prefix: ".Lb",
          ops: ops,
          mems: [],
          out_bytes: 0,
          reserved: [4, 5]
        })

      assert body =~
               ~r/push \{r6, r7, lr\}\n  mov r6, r8\n  mov r7, r9\n  push \{r6, r7\}\n  mov r6, r10\n  mov r7, r11\n  push \{r6, r7\}\n/

      assert body =~
               ~r/pop \{r6, r7\}\n  mov r10, r6\n  mov r11, r7\n  pop \{r6, r7\}\n  mov r8, r6\n  mov r9, r7\n  pop \{r6, r7, pc\}/

      assemble_dump!(header() <> body)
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

  defp spec(ops, out_bytes \\ 0, known \\ []) do
    %{
      name: "t",
      export: true,
      prefix: ".Lt",
      ops: ops,
      mems: [],
      out_bytes: out_bytes,
      known: MapSet.new(known)
    }
  end

  defp mem_spec(ops) do
    %{
      name: "t",
      export: true,
      prefix: ".Lt",
      ops: ops,
      mems: [%{id: 0, words: 2, align: 4}],
      out_bytes: 0
    }
  end

  # Bytes pushed before the frame subtraction, and the frame itself.
  # The high-register save is a push between the two.
  defp prologue_span(body) do
    pro = prologue_insts(body)

    push_bytes =
      pro
      |> Enum.filter(&String.starts_with?(&1, "push "))
      |> Enum.map(fn "push {" <> rest ->
        rest |> String.trim_trailing("}") |> String.split(",") |> length()
      end)
      |> Enum.sum()
      |> Kernel.*(4)

    frame =
      pro
      |> Enum.filter(&String.starts_with?(&1, "sub sp, #"))
      |> Enum.map(fn "sub sp, #" <> n -> String.to_integer(n) end)
      |> Enum.sum()

    {push_bytes, frame}
  end

  defp prologue_insts(body) do
    {pushed, rest} =
      Enum.split_while(insts(body), fn line ->
        String.starts_with?(line, "push ") or
          Regex.match?(~r/^mov r[0-7], r(8|9|10|11)$/, line)
      end)

    {subs, _} = Enum.split_while(rest, &String.starts_with?(&1, "sub sp, #"))
    pushed ++ subs
  end

  defp count_sp_str(body, off) do
    Enum.count(insts(body), &Regex.match?(~r/^str r\d+, \[sp, ##{off}\]$/, &1))
  end

  # Two outgoing words, then the fixed lines, then the same two stores.
  # The pair is how many `str [sp, #off]` the lowering emitted.
  defp slot_counts(lines, opts \\ []) do
    ops = [
      {:bind, :a, {:reg, 0}},
      {:bind, :b, {:reg, 1}},
      {:sout, :a, 0},
      {:sout, :b, 4},
      {:fx, [], [], [], [], [], lines},
      {:sout, :a, 0},
      {:sout, :b, 4},
      {:ret, []}
    ]

    {:ok, body} = AsmAlloc.lower(spec(ops, 8))
    if Keyword.get(opts, :assemble, true), do: assemble_dump!(header() <> body)
    {count_sp_str(body, 0), count_sp_str(body, 4)}
  end

  defp str_before_bl?(body, off) do
    lines = insts(body)
    str = Enum.find_index(lines, &Regex.match?(~r/^str r\d+, \[sp, ##{off}\]$/, &1))
    bl = Enum.find_index(lines, &String.starts_with?(&1, "bl "))
    str != nil and bl != nil and str < bl
  end

  # A bind copy of an incoming word stores it into the frame and a later
  # use loads that frame slot. A use that stores the word and never
  # loads it back is not a copy.
  defp reloaded_copy?(body, addr, frame) do
    lines = insts(body)

    Enum.any?(Enum.zip(lines, tl(lines)), fn {load, store} ->
      with [_, reg, src] <- Regex.run(~r/^ldr r(\d+), \[sp, #(\d+)\]$/, load),
           [_, ^reg, dest] <- Regex.run(~r/^str r(\d+), \[sp, #(\d+)\]$/, store),
           true <- String.to_integer(src) == addr and String.to_integer(dest) < frame do
        Enum.any?(lines, &Regex.match?(~r/^ldr r\d+, \[sp, ##{dest}\]$/, &1))
      else
        _ -> false
      end
    end)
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
