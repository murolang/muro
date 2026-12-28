defmodule Muro.ChoreoLiveTest do
  use ExUnit.Case, async: true

  alias Muro.{Choreo, Parser}

  test "local types from ChoreoLive: ping, an independent message, the chain, a choice, an untold choice" do
    ping = {:comm, "a", "b", "ping", :unit, :end}
    assert Choreo.local(ping, "a") == {:ok, {:send, "b", "ping", :unit, :end}}
    assert Choreo.local(ping, "b") == {:ok, {:recv, "a", "ping", :unit, :end}}
    assert Choreo.local(ping, "c") == {:ok, :end}

    assert Choreo.local({:comm, "a", "a", "x", :unit, :end}, "b") ==
             {:error, "self-interaction a"}

    {:ok, ping_a} = Choreo.local(ping, "a")
    assert Choreo.restrict(ping_a, "b", "a") == Choreo.project(ping, "a", "b")
    assert Choreo.restrict(ping_a, "c", "a") == {:ok, :end}

    indep = {:comm, "a", "b", "m", :unit, {:comm, "c", "d", "n", :unit, :end}}
    assert Choreo.local(indep, "c") == {:ok, {:send, "d", "n", :unit, :end}}
    assert Choreo.local(indep, "d") == {:ok, {:recv, "c", "n", :unit, :end}}
    assert Choreo.local(indep, "a") == {:ok, {:send, "b", "m", :unit, :end}}

    chain =
      {:comm, "a", "b", "ab", :unit,
       {:comm, "b", "c", "bc", :unit, {:comm, "c", "a", "ca", :unit, :end}}}

    assert Choreo.local(chain, "a") ==
             {:ok, {:send, "b", "ab", :unit, {:recv, "c", "ca", :unit, :end}}}

    assert Choreo.local(chain, "a") !=
             {:ok, {:recv, "c", "ca", :unit, {:send, "b", "ab", :unit, :end}}}

    pick =
      {:choice, "a", [{"l", :end}, {"r", {:comm, "a", "b", "x", :unit, :end}}]}

    assert Choreo.local(pick, "a") ==
             {:ok, {:sel, [{"l", :end}, {"r", {:send, "b", "x", :unit, :end}}]}}

    assert Choreo.local(pick, "b") ==
             {:ok, {:bra, "a", [{"l", :end}, {"r", {:recv, "a", "x", :unit, :end}}]}}

    {:ok, pick_b} = Choreo.local(pick, "b")
    assert Choreo.restrict(pick_b, "a", "b") == Choreo.project(pick, "b", "a")

    one = {:choice, "a", [{"only", :end}]}
    assert Choreo.local(one, "b") == {:error, "a choice has two branches"}

    untold =
      {:choice, "coordinator",
       [
         {"commit", {:comm, "alice", "bob", "go", :unit, :end}},
         {"abort", {:comm, "bob", "alice", "stop", :unit, :end}}
       ]}

    assert Choreo.project(untold, "alice", "bob") ==
             {:error, "alice: branches commit and abort disagree"}

    assert {:ok, {:bra, "coordinator", _}} = Choreo.local(untold, "alice")
    assert {:ok, {:sel, _}} = Choreo.local(untold, "coordinator")
    {:ok, alice} = Choreo.local(untold, "alice")
    assert Choreo.restrict(alice, "bob", "alice") == Choreo.project(untold, "alice", "bob")
  end

  test "every choreography in examples/ keeps its verdict, and local restriction is project" do
    paths =
      "examples/**/*.muro"
      |> Path.wildcard()
      |> Enum.sort()
      |> Enum.filter(&choreography?/1)

    assert paths == [
             "examples/release-plan.muro",
             "examples/release-rollout.muro",
             "examples/two-nodes.muro",
             "examples/two-phase-commit.muro"
           ]

    for path <- paths do
      assert Muro.check_file(path) == :ok
      {:ok, book} = Parser.parse(File.read!(path))

      for %{kind: :choreography, name: name, roles: roles, body: body} <- book do
        for r <- roles do
          assert {:ok, loc} = Choreo.local(body, r), "#{path} #{name} local #{r}"

          for s <- roles, s != r do
            assert Choreo.restrict(loc, s, r) == Choreo.project(body, r, s),
                   "#{path} #{name} #{r} with #{s}"
          end
        end
      end
    end
  end

  defp choreography?(path), do: File.read!(path) =~ ~r/^choreography /m
end
