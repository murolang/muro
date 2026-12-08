defmodule Muro.EmitAsmJoinTest do
  use ExUnit.Case, async: false

  alias Muro.Emit.AsmAlloc

  defp op(lines), do: {:op, [], [], 0, fn _, _, _ -> lines end}
  defp test_cbr(l), do: {:cbr, [:v], :eq, l, fn [r] -> ["  cmp r#{r}, #0"] end}

  defp lower!(ops) do
    {:ok, text} =
      AsmAlloc.lower(%{name: "j", export: true, prefix: ".Lj", ops: ops, mems: [], out_bytes: 0})

    text
  end

  defp insts(text) do
    text
    |> String.split("\n")
    |> Enum.filter(&String.starts_with?(&1, "  "))
    |> Enum.map(&String.trim/1)
  end

  defp assemble(text) do
    dir = Path.join(System.tmp_dir!(), "muro_asm_join_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)

    File.write!(
      Path.join(dir, "t.s"),
      ".syntax unified\n.arch armv6-m\n.cpu cortex-m0\n.thumb\n" <> text <> "\n"
    )

    System.cmd(
      System.find_executable("arm-none-eabi-as"),
      ["-mcpu=cortex-m0", "-mthumb", "-o", "t.o", "t.s"],
      cd: dir,
      stderr_to_stdout: true
    )
  end

  # Two arms that meet at a join, then return the tested value.
  defp diamond(pad) do
    [
      {:bind, :v, {:reg, 0}},
      test_cbr(".Lj_else"),
      op(["  movs r1, #1"] ++ pad),
      {:br, :al, ".Lj_join"},
      {:label, ".Lj_else"},
      op(["  movs r1, #2"]),
      {:label, ".Lj_join"},
      op(["  movs r2, #3"]),
      {:ret, [{:v, 0}]}
    ]
  end

  describe "join branches" do
    test "a jump inside a short function is a narrow b and the function stays a leaf" do
      text = lower!(diamond([]))

      assert "b .Lj_join" in insts(text)
      refute Enum.any?(insts(text), &String.starts_with?(&1, "bl "))
      refute text =~ "lr}"
      assert "bx lr" in insts(text)
      assert {_, 0} = assemble(text)
    end

    test "a function that calls keeps lr and still jumps with b" do
      ops = [{:call, "g", [], []} | diamond([])]
      text = lower!(ops)

      assert Enum.any?(insts(text), &(String.starts_with?(&1, "push {") and &1 =~ "lr"))
      assert "bl g" in insts(text)
      assert "b .Lj_join" in insts(text)
      refute Enum.any?(insts(text), &(&1 =~ ~r/^bl \.L/))
      assert {_, 0} = assemble(text)
    end

    test "a function too long for the narrow b keeps bl and saves lr" do
      long = List.duplicate("  movs r3, #1", 1200)
      text = lower!(diamond(long))

      assert "bl .Lj_join" in insts(text)
      assert "bl .Lj_else" in insts(text)
      refute "b .Lj_join" in insts(text)
      assert Enum.any?(insts(text), &(String.starts_with?(&1, "push {") and &1 =~ "lr"))
      assert {_, 0} = assemble(text)

      # The same text with a narrow b does not assemble, so the limit
      # is needed.
      narrow = String.replace(text, "  bl .Lj_", "  b .Lj_")
      assert {out, status} = assemble(narrow)
      assert status != 0
      assert out =~ "out of range"
    end

    test "functions start on a halfword, so no padding nop sits before the next one" do
      text = lower!(diamond([]))
      assert text =~ ".text\n.align 1\n.global j\n"
    end
  end

  describe "simplify/1" do
    test "a jump to the next block is dropped" do
      ops = [
        {:bind, :v, {:reg, 0}},
        {:br, :al, "L"},
        {:comment, "c"},
        {:label, "L"},
        {:ret, [{:v, 0}]}
      ]

      assert AsmAlloc.simplify(ops) == [
               {:bind, :v, {:reg, 0}},
               {:comment, "c"},
               {:ret, [{:v, 0}]}
             ]
    end

    test "a test whose target is the next block is dropped" do
      cbr = test_cbr("L")
      ops = [{:bind, :v, {:reg, 0}}, cbr, {:label, "L"}, {:ret, [{:v, 0}]}]
      assert AsmAlloc.simplify(ops) == [{:bind, :v, {:reg, 0}}, {:ret, [{:v, 0}]}]
    end

    test "a jump through blocks that only jump on goes straight to the end" do
      ops = [
        {:bind, :v, {:reg, 0}},
        test_cbr("A"),
        op(["  movs r1, #1"]),
        {:br, :al, "Z"},
        {:label, "A"},
        {:br, :al, "B"},
        {:label, "B"},
        {:br, :al, "Z"},
        {:label, "Z"},
        {:ret, [{:v, 0}]}
      ]

      out = AsmAlloc.simplify(ops)
      # `A` and `B` only jump on to `Z`. The test goes to `Z`, the arm
      # falls into it, and no other block is left.
      assert Enum.map(out, &elem(&1, 0)) == [:bind, :cbr, :op, :label, :ret]
      assert {:label, "Z"} in out
      assert match?({:cbr, _, :eq, "Z", _}, Enum.at(out, 1))
    end

    test "code after a jump with no label before it is dropped" do
      ops = [
        {:bind, :v, {:reg, 0}},
        test_cbr("L"),
        {:br, :al, "M"},
        op(["  movs r1, #9"]),
        {:label, "L"},
        op(["  movs r1, #1"]),
        {:label, "M"},
        {:ret, [{:v, 0}]}
      ]

      out = AsmAlloc.simplify(ops)
      refute Enum.any?(out, &(match?({:op, _, _, _, _}, &1) and &1 == op(["  movs r1, #9"])))
      assert length(for({:op, _, _, _, _} = o <- out, do: o)) == 1
    end

    test "a loop keeps its back edge and its labels" do
      ops = [
        {:bind, :v, {:reg, 0}},
        {:label, "top"},
        test_cbr("done"),
        op(["  subs r0, r0, #1"]),
        {:br, :al, "top"},
        {:label, "done"},
        {:ret, [{:v, 0}]}
      ]

      assert AsmAlloc.simplify(ops) == ops
    end

    test "a jump cycle between empty blocks terminates" do
      ops = [
        {:bind, :v, {:reg, 0}},
        test_cbr("A"),
        {:ret, [{:v, 0}]},
        {:label, "A"},
        {:br, :al, "B"},
        {:label, "B"},
        {:br, :al, "A"}
      ]

      assert is_list(AsmAlloc.simplify(ops))
    end
  end

  describe "resolve_joins/1 on finished function texts" do
    @marker Muro.Emit.AsmAlloc.join_marker()

    defp text(lines), do: AsmAlloc.resolve_joins(lines)

    test "a marked join in a short function becomes b" do
      lines = [
        ".thumb_func",
        "f:",
        "  cmp r0, #0",
        "  #{@marker} .Lf_end",
        "  movs r0, #1",
        ".Lf_end:",
        "  pop {r4, pc}",
        ".size f, .-f"
      ]

      assert "  b .Lf_end" in text(lines)
    end

    test "a marked join in a function too long for the narrow b becomes bl" do
      lines =
        [".thumb_func", "f:", "  #{@marker} .Lf_end"] ++
          List.duplicate("  movs r3, #1", 1200) ++ [".Lf_end:", "  pop {r4, pc}", ".size f, .-f"]

      out = text(lines)
      assert "  bl .Lf_end" in out
      refute "  b .Lf_end" in out
    end

    test "a local subroutine call written as bl stays bl" do
      # .Lf_sub returns through the lr that the bl sets, so it is a
      # subroutine, not a join, and the generator does not mark it.
      lines = [
        ".thumb_func",
        "f:",
        "  push {lr}",
        "  bl .Lf_sub",
        "  movs r0, #1",
        "  pop {pc}",
        ".Lf_sub:",
        "  adds r1, #1",
        "  bx lr",
        ".size f, .-f"
      ]

      assert text(lines) == lines
    end

    test "no marker inside a function survives" do
      out =
        text([
          ".thumb_func",
          "f:",
          "  #{@marker} .Lf_x",
          ".Lf_x:",
          ".size f, .-f"
        ])

      refute Enum.any?(out, &String.contains?(&1, @marker))
    end

    test "a marker outside every function is left unchanged" do
      lines = [
        "  #{@marker} .Lbefore",
        ".text",
        ".thumb_func",
        "f:",
        "  #{@marker} .Lf_x",
        ".Lf_x:",
        "  bx lr",
        ".size f, .-f",
        "  #{@marker} .Lafter"
      ]

      out = text(lines)
      assert "  #{@marker} .Lbefore" in out
      assert "  #{@marker} .Lafter" in out
      assert "  b .Lf_x" in out
      assert {asm_out, status} = assemble(Enum.join(out, "\n"))
      assert status != 0
      assert asm_out =~ "bad instruction"
    end

    test "an unresolved marker is not a comment: the assembler rejects it" do
      unresolved = """
      .thumb_func
      f:
        #{@marker} .Lf_end
      .Lf_end:
        bx lr
      .size f, .-f
      """

      assert {out, status} = assemble(unresolved)
      assert status != 0
      assert out =~ "bad instruction"
      assert out =~ @marker

      resolved = text(String.split(unresolved, "\n")) |> Enum.join("\n")
      assert {_, 0} = assemble(resolved)
    end
  end
end
