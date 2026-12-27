defmodule Muro.EmitGoFamilyOnceTest do
  use ExUnit.Case, async: false

  alias Muro.Family.Step
  alias Muro.GoOnceBooks, as: Books

  # The Go dispatcher of a family with `for every key` steps. The Go side
  # runs in `muro_emit_go_live_test.exs`, where `go vet`, `gofmt`, and
  # `go test -race` read the same books. These tests need no Go: they read
  # the emitted text, and they replay every trace through `Muro.Family.Step`
  # and the Elixir order-check dispatcher to show the two agree on the traces
  # the Go tests replay.

  setup_all do
    dir = Path.join(System.tmp_dir!(), "muro-go-once-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    %{dir: dir}
  end

  defp emit!(dir, file, text) do
    path = Path.join(dir, file)
    File.write!(path, text)
    assert {:ok, [out]} = Muro.emit_go(path, package: "roll")
    File.read!(out)
  end

  defp method(src, name) do
    [_, body] = String.split(src, "func (s *Rollout) #{name}(", parts: 2)
    [body | _] = String.split(body, "\n}\n", parts: 2)
    body
  end

  test "go emits a family that has a for every key step" do
    assert {:ok, [file]} = Muro.emit_go("examples/keyed-publish.muro")
    src = File.read!(file)
    File.rm!(file)
    assert src =~ "type Rollout struct"
    assert src =~ "func (s *Rollout) CloseKeys() ([]Released, error)"
    assert src =~ "RolloutOncePublish = iota"
    assert src =~ "func (s *Rollout) ResolveOnce(id int) ([]Released, error)"
    assert src =~ "func (s *Rollout) WaitingOnce(id int) (bool, []string, error)"
    assert src =~ "func (s *Rollout) DropKey(key string) ([]Released, error)"
    refute src =~ "panic("
  end

  test "an unheld once step adds ResolveOnce and nothing that needs a key set", %{dir: dir} do
    src = emit!(dir, "unheld.muro", Books.unheld())
    assert src =~ "func (s *Rollout) ResolveOnce(id int) ([]Released, error)"
    assert src =~ "RolloutOnceReleased = iota"
    assert src =~ "next: 1, once: []famOnce{{until: -1, phase: PhaseOpen}}"
    refute src =~ "CloseKeys()"
    refute src =~ "func (s *Rollout) WaitingOnce("
    # No key set to close, so dropping a key opens nothing and keeps its signature.
    assert src =~ "func (s *Rollout) DropKey(key string) error {"
    refute src =~ "ErrOneWay"
    assert src =~ "return []string{\"front\", \"worker\", \"released\"}"
    assert src =~ "{mode: holdNamed, until: []uint8{0, 2}}"
  end

  test "an unheld once step marked never reverted refuses its revert before the hold check",
       %{dir: dir} do
    src = emit!(dir, "unheld_one_way.muro", Books.unheld_one_way())
    assert src =~ "var rolloutErrOneWay = muroSentinel(ErrFamily, \"muro: one way\")"
    assert src =~ "next: 1, once: []famOnce{{until: -1, phase: PhaseOpen, never: true}}"
    revert = method(src, "Revert")
    assert revert =~ "muroFamOnceNever(st, id)"
    refute revert =~ "rolloutOneWay("
    refute src =~ "func rolloutOneWay("

    assert :binary.match(revert, "rolloutErrOneWay") |> elem(0) <
             :binary.match(revert, "muroFamRevert") |> elem(0)

    plain = emit!(dir, "unheld.muro", Books.unheld())
    refute plain =~ "muroFamOnceNever(st, id) {"

    # An unmarked family has no revert to guard.
    unmarked = emit!(dir, "unheld_plain.muro", Books.unheld_plain())
    refute unmarked =~ "muroFamOnceNever(st, id) {"
  end

  test "a held once step adds CloseKeys, WaitingOnce, and a DropKey that returns what opened",
       %{dir: dir} do
    src = emit!(dir, "held.muro", Books.held())
    assert src =~ "func (s *Rollout) CloseKeys() ([]Released, error)"
    assert src =~ "func (s *Rollout) WaitingOnce(id int) (bool, []string, error)"
    assert src =~ "func (s *Rollout) ResolveOnce(id int) ([]Released, error)"
    assert src =~ "func (s *Rollout) DropKey(key string) ([]Released, error)"
    assert src =~ "next: 1, once: []famOnce{{until: 0, phase: PhaseHeld}}"
    assert src =~ "ErrClosed"
    assert src =~ "{mode: holdNamed, until: []uint8{2}}"
  end

  test "a mixed family has both kinds of step in source order", %{dir: dir} do
    src = emit!(dir, "mixed.muro", Books.mixed())
    assert src =~ "RolloutOnceReleased = iota"
    assert src =~ "RolloutOncePublish\n"

    assert src =~
             "once: []famOnce{{until: -1, phase: PhaseOpen}, {until: 1, phase: PhaseHeld}}"

    assert src =~ "return []string{\"front\", \"worker\", \"released\", \"publish\"}"
    assert src =~ "func (s *Rollout) CloseKeys()"
    assert src =~ "func (s *Rollout) DropKey(key string) ([]Released, error)"
  end

  test "a family with no once step emits none of the once surface", %{dir: dir} do
    src = emit!(dir, "plain.muro", Books.plain())
    refute src =~ "func (s *Rollout) ResolveOnce("
    refute src =~ "func (s *Rollout) CloseKeys("
    refute src =~ "func (s *Rollout) WaitingOnce("
    refute src =~ "RolloutOnce"
    refute src =~ "once: []famOnce"
    assert src =~ "func (s *Rollout) DropKey(key string) error {"
    assert src =~ "return &Rollout{st: famState{ready: true, floor: -1}}"
  end

  test "the emitted text is deterministic and has no panic or init", %{dir: dir} do
    for {file, text} <- Books.books() do
      a = emit!(dir, file, text)
      b = emit!(dir, file, text)
      assert a == b
      refute a =~ "panic("
      refute a =~ "func init("
      refute a =~ "recover()"
      refute a =~ "github.com"
      assert a =~ "import (\n\t\"errors\"\n\t\"fmt\"\n\t\"sort\"\n)"
    end
  end

  test "a once step's constants take names no other emitted name has", %{dir: dir} do
    src =
      emit!(
        dir,
        "collide.muro",
        String.replace(Books.mixed(), "released", "kind") |> String.replace("publish", "mut")
      )

    names =
      ~r/^\t(\w+)(?: = iota| RolloutKind = iota)?$/m
      |> Regex.scan(src, capture: :all_but_first)
      |> List.flatten()

    assert "RolloutOnceKind" in names
    assert "RolloutOnceMut" in names
    assert names -- Enum.uniq(names) == []
  end

  # Step and the fsm dispatcher agree on the traces the Go tests replay.
  setup_all do
    dir = Path.join(System.tmp_dir!(), "muro-go-once-fsm-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)

    mods =
      for {file, text} <- Books.books(), into: %{} do
        path = Path.join(dir, file)
        File.write!(path, text)
        parent = Module.concat(["GoOnceFsm#{System.unique_integer([:positive])}"])
        assert {:ok, src} = Muro.emit_file(path, parent)
        Code.compile_string(src)
        {file, {Module.concat(parent, Rollout), path}}
      end

    %{mods: mods}
  end

  test "the scripted traces", %{mods: mods} do
    scripts = [
      {"unheld.muro", Books.unheld_script()},
      {"unheld_one_way.muro", Books.one_way_script()},
      {"unheld_plain.muro", Books.unheld_script()},
      {"held.muro", Books.held_script()},
      {"held_revert.muro", Books.held_script()},
      {"held.muro", Books.drop_opens_script()},
      {"mixed.muro", Books.mixed_script()},
      {"mixed_one_way.muro", Books.mixed_script()}
    ]

    for {file, ops} <- scripts do
      replay(mods, file, ops)
    end
  end

  test "seeded traces", %{mods: mods} do
    for {file, text} <- Books.books(), seed <- 1..6 do
      assert text != ""
      {:ok, book} = Muro.Load.file(elem(Map.fetch!(mods, file), 1))
      {_name, ctors, _rules, once} = Books.rules_of(book)
      ops = Books.fuzz(ctors, once, 80, {354, seed, String.length(file)})
      replay(mods, file, ops)
    end
  end

  defp replay(mods, file, ops) do
    {disp, path} = Map.fetch!(mods, file)
    {:ok, book} = Muro.Load.file(path)
    {_name, _ctors, rules, once} = Books.rules_of(book)
    st = if once == [], do: Step.empty(), else: Step.boot(once)
    dst = disp.new()

    Enum.reduce(ops, {st, dst}, fn op, {st, dst} ->
      if match?({:rerun, _}, op) do
        {st, dst}
      else
        {st2, outcome} = on_step(op, st, rules)
        {dst2, fsm} = on_fsm(disp, op, dst)

        assert same?(outcome, fsm),
               "#{file}: #{inspect(op)}\nstep: #{inspect(outcome)}\nfsm:  #{inspect(fsm)}"

        assert Step.snapshot(st2, rules) == disp.snapshot(dst2),
               "#{file}: snapshot after #{inspect(op)}"

        {st2, dst2}
      end
    end)
  end

  # An arrival that is both after a departure and after the close: Step
  # checks the departure first, and the fsm dispatcher checks the close
  # first. The Go dispatcher follows Step. Both refuse and neither changes.
  defp same?({:error, {:departed, key, _}}, {:error, {:closed, key}}), do: true
  defp same?(a, b), do: a == b

  defp on_step({:arrive, key, kind, index}, st, rules) do
    case Step.arrive(st, key, String.to_atom(kind), index, rules) do
      {:ok, phase, id, st} -> {st, {:arrive, phase, id}}
      {:error, reason} -> {st, {:error, reason}}
    end
  end

  defp on_step({tag, id}, st, rules) when tag in [:resolve, :resolve_once] do
    rel(st, Step.resolve(st, id, rules))
  end

  defp on_step({:withdraw, id}, st, rules), do: rel(st, Step.withdraw(st, id, rules))

  defp on_step({tag, id}, st, rules) when tag in [:waiting, :wait_once] do
    {st, Step.waiting_on(st, id, rules)}
  end

  defp on_step({:skip, key, index}, st, _rules), do: ok(st, Step.skip(st, key, index))
  defp on_step({:drop, key}, st, _rules), do: rel(st, Step.drop_key(st, key))
  defp on_step({:below, index}, st, _rules), do: ok(st, Step.skip_below(st, index))
  defp on_step({:revert, id}, st, rules), do: ok(st, Step.revert(st, id, rules))
  defp on_step({:close}, st, rules), do: rel(st, Step.close_keys(st, rules))

  defp on_fsm(disp, {:arrive, key, kind, index}, dst) do
    case disp.arrive(dst, key, String.to_atom(kind), index) do
      {phase, id, dst} -> {dst, {:arrive, phase, id}}
      {:error, reason} -> {dst, {:error, reason}}
    end
  end

  defp on_fsm(disp, {tag, id}, dst) when tag in [:resolve, :resolve_once] do
    rel(dst, disp.resolved(dst, id))
  end

  defp on_fsm(disp, {:withdraw, id}, dst), do: rel(dst, disp.withdraw(dst, id))

  defp on_fsm(disp, {tag, id}, dst) when tag in [:waiting, :wait_once] do
    {dst, disp.waiting_on(dst, id)}
  end

  defp on_fsm(disp, {:skip, key, index}, dst), do: ok(dst, disp.skip(dst, key, index))
  defp on_fsm(disp, {:drop, key}, dst), do: rel(dst, disp.drop_key(dst, key))
  defp on_fsm(disp, {:below, index}, dst), do: ok(dst, disp.skip_below(dst, index))
  # A family that may not revert has no `revert/2`: Step says why.
  defp on_fsm(disp, {:revert, id}, dst) do
    if function_exported?(disp, :revert, 2) do
      ok(dst, disp.revert(dst, id))
    else
      {dst, {:error, {:unmarked, :revert}}}
    end
  end

  defp on_fsm(disp, {:close}, dst), do: rel(dst, disp.close_keys(dst))

  # `{:ok, state}` and `{:ok, released, state}` are one outcome: nothing released.
  defp rel(_st, {:ok, st2}), do: {st2, {:rel, []}}
  defp rel(_st, {:ok, rel, st2}), do: {st2, {:rel, rel}}
  defp rel(st, {:error, reason}), do: {st, {:error, reason}}

  defp ok(_st, {:ok, st2}), do: {st2, :ok}
  defp ok(st, {:error, reason}), do: {st, {:error, reason}}
end
