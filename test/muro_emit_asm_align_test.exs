defmodule Muro.EmitAsmAlignTest do
  use ExUnit.Case, async: false

  # Cortex-M0 faults on an unaligned word access. Word data (.word in
  # .rodata, the arena words in .bss) and literal pools must be 4-byte
  # aligned, both inside the object and after the linker places it.
  @books ~w(ping half_ok fnv_slice)

  defp tool!(name) do
    path = System.find_executable(name)
    assert is_binary(path), "#{name} not found"
    path
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_asm_align_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end

  defp emit!(stem) do
    {:ok, book} = Muro.Load.file("examples/#{stem}.muro")
    {:ok, s} = Muro.Emit.Asm.render(Muro.Prelude.for_emit(book), stem)
    s
  end

  defp assemble!(dir, stem, source) do
    File.write!(Path.join(dir, "#{stem}.s"), source)

    {out, status} =
      System.cmd(
        tool!("arm-none-eabi-as"),
        ["-mcpu=cortex-m0", "-mthumb", "-o", "#{stem}.o", "#{stem}.s"],
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
    "#{stem}.o"
  end

  # [{name, alignment}] from `readelf -S`.
  # [{name, size, alignment}] from `readelf -SW`. The columns after the
  # section name are Type, Address, Off, Size, ES, Flg, Lk, Inf, Al.
  defp section_alignments(dir, obj) do
    {out, 0} = System.cmd(tool!("arm-none-eabi-readelf"), ["-SW", obj], cd: dir)

    out
    |> String.split("\n", trim: true)
    |> Enum.flat_map(fn line ->
      case Regex.run(
             ~r/^\s*\[\s*\d+\]\s+(\S+)\s+\S+\s+[0-9a-f]+\s+[0-9a-f]+\s+([0-9a-f]+)\s+.*\s(\d+)\s*$/,
             line
           ) do
        [_, name, size, al] -> [{name, String.to_integer(size, 16), String.to_integer(al)}]
        _ -> []
      end
    end)
  end

  defp symbol_addresses(dir, obj) do
    {out, 0} = System.cmd(tool!("arm-none-eabi-nm"), ["-n", obj], cd: dir)

    out
    |> String.split("\n", trim: true)
    |> Enum.flat_map(fn line ->
      case String.split(line) do
        [addr, _type, name] -> [{name, String.to_integer(addr, 16)}]
        _ -> []
      end
    end)
  end

  for stem <- @books do
    @stem stem

    test "#{stem}: .rodata and .bss sections are 4-byte aligned" do
      dir = tmp_dir()
      obj = assemble!(dir, @stem, emit!(@stem))
      # An empty section holds no word, so its alignment does not matter.
      data =
        for {name, size, al} <- section_alignments(dir, obj),
            size > 0,
            String.starts_with?(name, ".rodata") or name == ".bss",
            do: {name, al}

      for {name, al} <- data do
        assert al >= 4, "#{name} has alignment #{al}"
      end
    end

    test "#{stem}: word data and literal pools sit on 4-byte addresses" do
      dir = tmp_dir()
      source = emit!(@stem)
      obj = assemble!(dir, @stem, source)
      syms = Map.new(symbol_addresses(dir, obj))

      # Labels of explicit word data: the line after a `.word` block's label.
      data_labels =
        source
        |> String.split("\n")
        |> Enum.chunk_every(2, 1, :discard)
        |> Enum.flat_map(fn [a, b] ->
          if Regex.match?(~r/^\S+:$/, a) and
               String.trim_leading(b) |> String.starts_with?(".word"),
             do: [String.trim_trailing(a, ":")],
             else: []
        end)

      for lab <- data_labels, Map.has_key?(syms, lab) do
        assert rem(syms[lab], 4) == 0, "#{lab} is at #{syms[lab]}"
      end

      # Literal pools: every `ldr rX, [pc, #N]` in the disassembly must
      # read a word-aligned address.
      {dump, 0} = System.cmd(tool!("arm-none-eabi-objdump"), ["-d", obj], cd: dir)

      pools =
        Regex.scan(~r/ldr\s+r\d+, \[pc, #\d+\]\s+@ \(([0-9a-f]+) </, dump)
        |> Enum.map(fn [_, a] -> String.to_integer(a, 16) end)

      for a <- pools, do: assert(rem(a, 4) == 0, "literal pool at #{a}")
    end
  end

  test "the check fails when a data section is only halfword aligned" do
    dir = tmp_dir()

    source = """
    .syntax unified
    .arch armv6-m
    .cpu cortex-m0
    .thumb
    .section .rodata
    .align 1
    odd_obj:
      .word 0
    .section .bss
    .align 1
    odd_bss:
      .space 4
    """

    obj = assemble!(dir, "odd", source)
    aligns = Map.new(section_alignments(dir, obj), fn {n, _size, al} -> {n, al} end)
    assert aligns[".rodata"] < 4
    assert aligns[".bss"] < 4
  end
end
