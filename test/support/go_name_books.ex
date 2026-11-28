defmodule Muro.GoNameBooks do
  @moduledoc false

  # 253 sends are 256 constants (invalid, each send, done, stuck).
  # 254 sends are 257 and overflow uint8. A chain of 300 is the reported book.
  def send_chain(n) when is_integer(n) and n >= 1 do
    "session chain := #{nest_sends(n)}\n"
  end

  # 254 messages are 256 constants (invalid, each message, done).
  # 255 messages are 257. A choreography of 300 is the reported book.
  def message_chain(n) when is_integer(n) and n >= 1 do
    lines = Enum.map_join(1..n, "\n", &"  a -> b : m#{&1}")

    """
    choreography talk
      roles a, b
    #{lines}
    """
  end

  defp nest_sends(1), do: "send Nat end"
  defp nest_sends(n) when n > 1, do: "send Nat (#{nest_sends(n - 1)})"

  def labels do
    """
    session s := send Nat (send (n : Nat) (send (m : Nat) {m ≤ n} end))
    """
  end

  def ping_state do
    """
    session ping := recv Nat end
    session ping-state := recv Nat end
    """
  end

  def new_slots do
    File.read!("examples/keyed-slots.muro") <> "\nsession new-slots := recv Nat end\n"
  end

  def kind_init do
    File.read!("examples/keyed-slots.muro") <> "\nsession slots-kind-init := recv Nat end\n"
  end

  def deep do
    nested = Enum.reduce(1..10, "k", fn _, acc -> "suc (#{acc})" end)
    "session deep (k : Nat) (m : Nat) := send Nat (deep (#{nested}) m)\n"
  end

  def box_param do
    """
    choreography plan
      roles a, b
      a -> b : go

    family box : plan per key

    session s (Box : Nat) := send Nat end
    """
  end

  def continuing_fail do
    """
    session task-work := send Nat end
    session server-wait := recv Nat end

    conform task : task-work := put 0 done

    conform server : server-wait :=
      get (r : Nat) done
      fail
        put 0 done

    meet slot : server with task may fail buffer 1
    """
  end

  def dual_jump do
    """
    session loop := send Nat loop
    session back := dual loop
    """
  end

  def wide_family do
    ctors = Enum.map_join(0..255, "\n", &"  c#{&1} : Key")
    rules = Enum.map_join(0..255, "\n", &"  c#{&1} never held")

    """
    session task-work := send Nat end
    session server-wait := recv Nat end

    conform task : task-work := put 0 done

    conform server : server-wait :=
      get (r : Nat) done
      fail
        done

    meet slot : server with task may fail buffer 1

    data Key : Type where
    #{ctors}

    family wide : slot per key of Key
    #{rules}
    """
  end

  def seed do
    """
    data Report : Type where
      ok : Report

    session task-work := send Report end
    session server-wait := recv Report end

    conform task : task-work := put ok done

    conform server : server-wait :=
      get (r : Report) done
      fail
        done

    meet slot : server with task may fail buffer 1

    family slots : slot per key of Report
      ok never held

    choreography plan
      roles release, front
      release -> front : deploy
      front -> release : deployed

    family box : plan per key

    #{String.trim(labels())}

    #{String.trim(deep())}
    """
  end

  def stress do
    text = seed()
    idents = text |> render_src() |> package_idents() |> Enum.uniq()
    lexicon = MapSet.new(Enum.map(Muro.Words.lexicon(), &elem(&1, 0)))

    taken =
      text
      |> declared()
      |> MapSet.union(lexicon)
      |> MapSet.union(MapSet.new(~w(Crash crash crowd)))

    usable =
      idents
      |> Enum.filter(&(&1 =~ ~r/^[A-Za-z][A-Za-z0-9_]*$/))
      |> Enum.reject(&MapSet.member?(taken, &1))

    sessions = Enum.filter(usable, &(Muro.Emit.Go.camel(&1) == &1))
    ctors = usable |> Enum.reject(&(&1 in sessions)) |> Enum.take(30)

    session_lines = Enum.map_join(sessions, "\n", &"session #{&1} := recv Nat end")
    params = Enum.map_join(usable, " ", &"(#{&1} : Nat)")
    ctor_lines = Enum.map_join(ctors, "\n", &"  #{&1} : Crash")
    rule_lines = Enum.map_join(ctors, "\n", &"  #{&1} never held")

    """
    #{text}
    #{session_lines}

    data Crash : Type where
    #{ctor_lines}

    family crash : slot per key of Crash
    #{rule_lines}

    session crowd #{params} := send Nat end
    """
  end

  def package_idents(src) do
    {names, _} =
      src
      |> String.split("\n")
      |> Enum.reduce({[], :code}, fn line, {names, mode} ->
        cond do
          Regex.match?(~r/^func\s+\(/, line) ->
            {names, :code}

          name = line_ident(line, ~r/^func\s+([A-Za-z_][A-Za-z0-9_]*)\b/) ->
            {[name | names], :code}

          name = line_ident(line, ~r/^type\s+([A-Za-z_][A-Za-z0-9_]*)\b/) ->
            {[name | names], :code}

          Regex.match?(~r/^(?:const|var)\s+\(/, line) ->
            {names, :group}

          name = line_ident(line, ~r/^(?:const|var)\s+([A-Za-z_][A-Za-z0-9_]*)\b/) ->
            {[name | names], :code}

          mode == :group and Regex.match?(~r/^\)/, line) ->
            {names, :code}

          name = group_member(line, mode) ->
            {[name | names], :group}

          true ->
            {names, mode}
        end
      end)

    Enum.reverse(names)
  end

  def constructor_params(src) do
    Regex.scan(~r/^func New[A-Za-z0-9_]*\(([^)]*)\)/m, src)
    |> Enum.flat_map(fn [_, args] ->
      args
      |> String.split(",")
      |> Enum.map(&String.trim/1)
      |> Enum.reject(&(&1 == ""))
      |> Enum.map(fn arg -> arg |> String.split(~r/\s+/, parts: 2) |> hd() end)
    end)
  end

  defp group_member(line, :group), do: line_ident(line, ~r/^\t([A-Za-z_][A-Za-z0-9_]*)\b/)
  defp group_member(_line, _mode), do: nil

  defp line_ident(line, regex) do
    case Regex.run(regex, line) do
      [_, name] -> name
      _ -> nil
    end
  end

  defp declared(text) do
    decls =
      Regex.scan(
        ~r/^(?:data|session|conform|meet|family|choreography)\s+([A-Za-z_][A-Za-z0-9_-]*)/m,
        text
      )

    ctors = Regex.scan(~r/^\s+([A-Za-z_][A-Za-z0-9_]*)\s*:/m, text)
    MapSet.new(Enum.map(decls ++ ctors, fn [_, name] -> name end))
  end

  defp render_src(text) do
    dir = Path.join(System.tmp_dir!(), "muro-go-names-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "seed.muro")
    File.write!(path, text)
    {:ok, book} = Muro.Load.file(path)
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, src} = Muro.Emit.Go.render(book, path, [])
    src
  end
end
