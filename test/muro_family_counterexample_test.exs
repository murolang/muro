defmodule Muro.FamilyCounterexampleTest do
  use ExUnit.Case, async: false

  alias Muro.{Check, Parser}
  alias Muro.Family.Graph

  # Issue 357: a once-step family whose failing temporal path closes
  # the key set used to crash in `step_name/4` instead of printing.
  @rollout """
  data Step : Type where
    first : Step
    second : Step

  data Report : Type where
    deployed : Report

  session operator-work := send Report end
  session gate-wait := recv Report end

  conform operator : operator-work := put deployed done

  conform gate : gate-wait :=
    get (r : Report) done

  meet deploy : gate with operator buffer 1

  family rollout : deploy per key of Step may revert
    first never held
    second held until first resolved
    release once, held until first resolved for every key

  temporal release-after-second : rollout :=
    forall (k : key). always (((opened release) and (member k)) implies (some_resolved k second))
  """

  @rollout_redeliver """
  data Step : Type where
    first : Step
    second : Step

  data Report : Type where
    deployed : Report

  session operator-work := send Report end
  session gate-wait := recv Report end

  conform operator : operator-work := put deployed done

  conform gate : gate-wait :=
    get (r : Report) done

  meet deploy : gate with operator buffer 1

  family rollout : deploy per key of Step may revert may redeliver
    first never held
    second held until first resolved
    release once, held until first resolved for every key
  """

  @mayfail """
  data Step : Type where
    drained : Step

  data Report : Type where
    ok : Report

  session task-work := send Report end
  session server-wait := recv Report end

  conform task : task-work := put ok done

  conform server : server-wait :=
    get (r : Report) done
    fail
      done

  meet deploy : server with task may fail buffer 1

  family rollout : deploy per key of Step
    drained never held
    publish once, held until drained resolved for every key
  """

  @tag_shapes MapSet.new([
                :open,
                :hold,
                :resolve,
                :retry,
                :give_up,
                :revert,
                :stay,
                :redeliver,
                :meet,
                :close_keys,
                :drop_key,
                :resolve_once
              ])

  test "a formula that fails after the key set closes prints the counterexample" do
    assert {:error, msg} = check(@rollout)
    assert msg =~ "release-after-second:"
    assert msg =~ "fails in rollout after"
    assert msg =~ "the key set closes"
    refute msg =~ "FunctionClauseError"
  end

  test "the same book holds when release waits only for first" do
    src = String.replace(@rollout, "some_resolved k second", "some_resolved k first")
    assert check(src) == :ok

    assert Enum.any?(Check.temporal_lines(), fn line ->
             line ==
               "temporal release-after-second: holds by the hold rule (Muro.Family.Unified.once-every-open)"
           end)
  end

  test "every graph transition tag has a dedicated step name" do
    {shapes, samples} = collect([@rollout, @rollout_redeliver, @mayfail])

    unexpected = MapSet.difference(shapes, @tag_shapes)
    missing = MapSet.difference(@tag_shapes, shapes)
    assert unexpected == MapSet.new(), "unlisted transition tags: #{inspect(unexpected)}"
    assert missing == MapSet.new(), "transition tags never emitted: #{inspect(missing)}"

    Enum.each(samples, fn {g, src, dest, tag} ->
      name = Graph.step_name(g, src, dest, tag)
      assert name != ""
      refute String.starts_with?(name, "the family steps (")
      assert dedicated?(tag, name)
    end)
  end

  test "an unknown tag still prints rather than crashing" do
    assert {:ok, search} = prepare(@rollout)
    state = search.g.start

    assert Graph.step_name(search.g, state, state, {:not_a_real_tag}) ==
             "the family steps ({:not_a_real_tag})"
  end

  defp check(src) do
    assert {:ok, book} = Parser.parse(src)
    Check.check_sig(book)
  end

  defp prepare(src) do
    {:ok, book} = Parser.parse(src)
    family = Enum.find(book, &(&1.kind == :family))
    Graph.prepare(book, family)
  end

  defp collect(srcs) do
    Enum.reduce(srcs, {MapSet.new(), []}, fn src, acc ->
      assert {:ok, search} = prepare(src)
      g = search.g

      Enum.reduce(Graph.edge_table(search), acc, fn {src_state, steps}, acc ->
        Enum.reduce(steps, acc, fn {tag, dest}, {shapes, samples} ->
          {MapSet.put(shapes, tag_shape(tag)), [{g, src_state, dest, tag} | samples]}
        end)
      end)
    end)
  end

  defp tag_shape({:open, _id}), do: :open
  defp tag_shape({:hold, _id}), do: :hold
  defp tag_shape({:resolve, _id}), do: :resolve
  defp tag_shape({:retry, _id}), do: :retry
  defp tag_shape({:give_up, _id}), do: :give_up
  defp tag_shape({:revert, _id}), do: :revert
  defp tag_shape({:meet, _id, _who}), do: :meet
  defp tag_shape({:close_keys}), do: :close_keys
  defp tag_shape({:drop_key, _key}), do: :drop_key
  defp tag_shape({:resolve_once, _name}), do: :resolve_once
  defp tag_shape(:stay), do: :stay
  defp tag_shape(:redeliver), do: :redeliver
  defp tag_shape(other), do: {:unknown, other}

  defp dedicated?({:open, _}, name), do: String.ends_with?(name, " opens")
  defp dedicated?({:hold, _}, name), do: String.ends_with?(name, " held")
  defp dedicated?({:resolve, _}, name), do: String.ends_with?(name, " resolves")
  defp dedicated?({:retry, _}, name), do: String.ends_with?(name, " retries")
  defp dedicated?({:give_up, _}, name), do: String.ends_with?(name, " gives up")
  defp dedicated?({:revert, _}, name), do: String.ends_with?(name, " reverts")
  defp dedicated?({:close_keys}, name), do: name == "the key set closes"
  defp dedicated?({:drop_key, key}, name), do: name == "#{key} leaves the key set"
  defp dedicated?({:resolve_once, step}, name), do: name == "#{step} resolves"
  defp dedicated?(:stay, name), do: name == "the family has finished"
  defp dedicated?(:redeliver, name), do: name == "a message is redelivered"

  defp dedicated?({:meet, _, _}, name),
    do: name != "" and not String.starts_with?(name, "the family steps (")

  defp dedicated?(tag, name) do
    flunk("no dedicated step name for #{inspect(tag)} (got #{inspect(name)})")
  end
end
